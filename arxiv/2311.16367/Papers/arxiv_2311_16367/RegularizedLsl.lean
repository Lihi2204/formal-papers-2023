module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Elena Cherkaev, Vladimir
   Druskin, Shari Moskow, Mikhail Zaslavsky, "Regularized Reduced Order
   Lippman-Schwinger-Lanczos Method for Inverse Scattering Problems in the Frequency Domain",
   arXiv:2311.16367 (v1), https://arxiv.org/abs/2311.16367. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2311_16367.SisoRom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Regularized SISO Lippmann-Schwinger-Lanczos Method

Formalizes Section 5 of Baker, Cherkaev, Druskin, Moskow, and Zaslavsky (`arXiv:2311.16367v1`)
on Gramian eigenvalue truncation, breakdown-free $\tilde{M}$-symmetric Lanczos orthogonalization,
background model projection, internal snapshot recovery, and the regularized
Lippmann-Schwinger-Lanczos (RegLSL) forward system.

## Main declarations

- `Papers.arxiv_2311_16367.gramianTruncBasis`,
  `Papers.arxiv_2311_16367.gramianTruncBasis_transpose_mul_self`: Orthonormal matrix
  $Z = [z_1, \dots, z_l] \in \mathbb{R}^{m \times l}$ of dominant eigenvectors of $M$.
- `Papers.arxiv_2311_16367.truncMass`, `Papers.arxiv_2311_16367.truncStiff`,
  `Papers.arxiv_2311_16367.truncRhs`, `Papers.arxiv_2311_16367.truncSnapshots`,
  `Papers.arxiv_2311_16367.truncRomState`: Truncated ROM matrices $\tilde{M} = Z^\top M Z$,
  $\tilde{S} = Z^\top S Z$, right-hand side $\tilde{b} = Z^\top b$, projected snapshots
  $\tilde{V} = V Z$, and truncated Galerkin state $\tilde{u}(\lambda)$.
- `Papers.arxiv_2311_16367.truncMass_eq_diagonal`, `Papers.arxiv_2311_16367.truncMass_posDef`:
  Diagonalization and strict positive definiteness of $\tilde{M}$ above threshold $\alpha > 0$.
- `Papers.arxiv_2311_16367.posDefSqrt`, `Papers.arxiv_2311_16367.posDefInvSqrt`,
  `Papers.arxiv_2311_16367.stdLanczosMatrix`,
  `Papers.arxiv_2311_16367.mLanczos_iff_stdLanczos`,
  `Papers.arxiv_2311_16367.exists_symm_tridiag_of_unit`,
  `Papers.arxiv_2311_16367.exists_mLanczos_of_posDef`: Spectral square roots $\tilde{M}^{1/2}$,
  $\tilde{M}^{-1/2}$, exact isomorphism between $\tilde{M}$-Lanczos and standard symmetric
  Lanczos on $\tilde{M}^{-1/2} \tilde{S} \tilde{M}^{-1/2}$, and breakdown-free existence.
- `Papers.arxiv_2311_16367.trunc_snapshot_recovery_exact`,
  `Papers.arxiv_2311_16367.regLslInternalSnapshots`,
  `Papers.arxiv_2311_16367.regLslKernel`, `Papers.arxiv_2311_16367.regLslForward`:
  Exact subspace snapshot recovery and the $l$-dimensional regularized LSL forward operator.

## Source correspondence

- `version-1.0.tex`, Section 5 (`\label{reg-LSL}`, lines 405–488): Equations `(20)`–`(27)` and
  Remark `\ref{rem:mpoints}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2311_16367

open scoped Interval Matrix

public section

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Gramian truncation and projected ROM -/

/-- Matrix $Z = [z_1, \dots, z_l] \in \mathbb{R}^{m \times l}$ whose columns are the selected
eigenvectors of a symmetric matrix $M \in \mathbb{R}^{m \times m}$ indexed by `idx`. -/
@[expose] noncomputable def gramianTruncBasis {m l : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (idx : Fin l → Fin m) : Matrix (Fin m) (Fin l) ℝ :=
  Matrix.of fun i k ↦ (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (idx k)

theorem gramianTruncBasis_def {m l : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (idx : Fin l → Fin m) :
    gramianTruncBasis hM idx =
      Matrix.of fun i k ↦ (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (idx k) := rfl

@[simp]
theorem gramianTruncBasis_apply {m l : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (idx : Fin l → Fin m) (i : Fin m) (k : Fin l) :
    gramianTruncBasis hM idx i k =
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (idx k) := rfl

theorem gramianTruncBasis_col {m l : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (idx : Fin l → Fin m) (k : Fin l) :
    (gramianTruncBasis hM idx).col k =
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).col (idx k) := by
  ext i
  rfl

private lemma eigenvectorUnitary_real_transpose_mul_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  have hunit := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hunit

private lemma eigenvectorUnitary_real_mul_transpose_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  have hunit := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hunit

/-- Orthonormality of the Gramian truncation basis $Z^\top Z = I_l$ for any injective selection
of eigenindices. -/
theorem gramianTruncBasis_transpose_mul_self {m l : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) {idx : Fin l → Fin m} (hidx : Function.Injective idx) :
    (gramianTruncBasis hM idx)ᵀ * gramianTruncBasis hM idx = 1 := by
  ext j k
  have horth := congrFun (congrFun (eigenvectorUnitary_real_transpose_mul_self hM) (idx j)) (idx k)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, gramianTruncBasis_apply,
    Matrix.one_apply, hidx.eq_iff] using horth

/-- Truncated Galerkin mass matrix $\tilde{M} = Z^\top M Z \in \mathbb{R}^{l \times l}$. -/
@[expose] def truncMass {m l : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  Zᵀ * M * Z

theorem truncMass_def {m l : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) :
    truncMass M Z = Zᵀ * M * Z := rfl

/-- Truncated Galerkin stiffness matrix $\tilde{S} = Z^\top S Z \in \mathbb{R}^{l \times l}$. -/
@[expose] def truncStiff {m l : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  Zᵀ * S * Z

theorem truncStiff_def {m l : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) :
    truncStiff S Z = Zᵀ * S * Z := rfl

/-- Truncated Galerkin right-hand side vector $\tilde{b} = Z^\top b \in \mathbb{R}^l$. -/
@[expose] def truncRhs {m l : ℕ} (b : Fin m → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) : Fin l → ℝ :=
  Zᵀ *ᵥ b

theorem truncRhs_def {m l : ℕ} (b : Fin m → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) :
    truncRhs b Z = Zᵀ *ᵥ b := rfl

@[simp]
theorem truncRhs_apply {m l : ℕ} (b : Fin m → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) (j : Fin l) :
    truncRhs b Z j = (Zᵀ *ᵥ b) j := rfl

/-- Projected snapshot family $\tilde{V} = V Z$, i.e.,
$\tilde{u}_j(x) = \sum_{i=1}^m Z_{ij} u_i(x)$. -/
@[expose] def truncSnapshots {m l : ℕ} (u : Fin m → ℝ → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ)
    (j : Fin l) (x : ℝ) : ℝ :=
  ∑ i : Fin m, Z i j * u i x

theorem truncSnapshots_def {m l : ℕ} (u : Fin m → ℝ → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) :
    truncSnapshots u Z = fun j x ↦ ∑ i : Fin m, Z i j * u i x := rfl

@[simp]
theorem truncSnapshots_apply {m l : ℕ} (u : Fin m → ℝ → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ)
    (j : Fin l) (x : ℝ) :
    truncSnapshots u Z j x = ∑ i : Fin m, Z i j * u i x := rfl

theorem truncMass_isSymm {m l : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (Z : Matrix (Fin m) (Fin l) ℝ) :
    (truncMass M Z).IsSymm := by
  rw [Matrix.IsSymm, truncMass_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]

theorem truncStiff_isSymm {m l : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsSymm)
    (Z : Matrix (Fin m) (Fin l) ℝ) :
    (truncStiff S Z).IsSymm := by
  rw [Matrix.IsSymm, truncStiff_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]

/-- Diagonalization of the truncated mass matrix: $\tilde{M} = Z^\top M Z$ equals the diagonal
matrix of selected eigenvalues $\mathrm{diag}(\sigma_{i_1}, \dots, \sigma_{i_l})$. -/
theorem truncMass_eq_diagonal {m l : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    {idx : Fin l → Fin m} (hidx : Function.Injective idx) :
    truncMass M (gramianTruncBasis hM idx) =
      Matrix.diagonal (fun k ↦ hM.eigenvalues (idx k)) := by
  have hdiag := hM.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hdiag
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] at hdiag
  ext j k
  have hentry := congrFun (congrFun hdiag (idx j)) (idx k)
  simpa only [truncMass_def, Matrix.mul_apply, Matrix.transpose_apply, gramianTruncBasis_apply,
    Matrix.diagonal_apply, hidx.eq_iff] using hentry

/-- Strict positive definiteness of $\tilde{M} = Z^\top M Z$ when all selected eigenvalues satisfy
$\sigma_{i_k} \ge \alpha > 0$, even when $M$ itself is singular or indefinite. -/
theorem truncMass_posDef {m l : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    {idx : Fin l → Fin m} (hidx : Function.Injective idx) {α : ℝ} (hα : 0 < α)
    (heig : ∀ k : Fin l, α ≤ hM.eigenvalues (idx k)) :
    (truncMass M (gramianTruncBasis hM idx)).PosDef := by
  rw [truncMass_eq_diagonal hM hidx, Matrix.posDef_diagonal_iff]
  intro k
  exact lt_of_lt_of_le hα (heig k)

/-- Consistency of the truncated mass matrix with the Galerkin mass matrix of the projected
snapshots: $Z^\top M(V) Z = M(V Z)$. -/
theorem truncMass_eq_galerkin {m l : ℕ} {L : ℝ} (hL : 0 ≤ L) {u : Fin m → ℝ → ℝ}
    (hu : ∀ i : Fin m, ContinuousOn (u i) (Set.Icc 0 L)) (Z : Matrix (Fin m) (Fin l) ℝ) :
    truncMass (galerkinMass1D L u) Z = galerkinMass1D L (truncSnapshots u Z) := by
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  ext a b
  rw [truncMass_def, galerkinMass1D_apply, l2Inner1D_def]
  have hint : ∀ i j : Fin m,
      IntervalIntegrable (fun x ↦ Z i a * (Z j b * (u i x * u j x))) MeasureTheory.volume 0 L :=
    fun i j ↦ (((hIcc ▸ hu i).mul (hIcc ▸ hu j)).const_mul (Z j b)).const_mul (Z i a)
      |>.intervalIntegrable
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun x ↦ ∑ j : Fin m, Z i a * (Z j b * (u i x * u j x)))
        MeasureTheory.volume 0 L := by
    intro i _
    convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
    simp
  have hfun : (fun x ↦ truncSnapshots u Z a x * truncSnapshots u Z b x) =
      fun x ↦ ∑ i : Fin m, ∑ j : Fin m, Z i a * (Z j b * (u i x * u j x)) := by
    ext x
    simp only [truncSnapshots_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, intervalIntegral_finset_sum Finset.univ hint_i]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ (fun j _ ↦ hint i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [galerkinMass1D_apply, l2Inner1D_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma schrodingerOp1D_truncSnapshots_eq_on_Ioo {m l : ℕ} {L : ℝ} {p : ℝ → ℝ}
    {u : Fin m → ℝ → ℝ} (hu : ∀ j : Fin m, IsRegNeumann1D L (u j))
    (Z : Matrix (Fin m) (Fin l) ℝ) (b : Fin l) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) L) :
    schrodingerOp1D p (truncSnapshots u Z b) x =
      ∑ j : Fin m, Z j b * schrodingerOp1D p (u j) x := by
  simp only [isRegNeumann1D_def] at hu
  have hxIcc : x ∈ Set.Icc (0 : ℝ) L := Set.Ioo_subset_Icc_self hx
  have hfirst : Set.EqOn (deriv (truncSnapshots u Z b))
      (fun y ↦ ∑ j : Fin m, Z j b * deriv (u j) y) (Set.Ioo (0 : ℝ) L) := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) L := Set.Ioo_subset_Icc_self hy
    have hsum : deriv (fun z ↦ ∑ j : Fin m, Z j b * u j z) y =
        ∑ j : Fin m, deriv (fun z ↦ Z j b * u j z) y :=
      deriv_fun_sum fun j _ ↦ ((hu j).1 y hyIcc).const_mul (Z j b)
    rw [truncSnapshots_def, hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_const_mul (Z j b) ((hu j).1 y hyIcc)]
  have hev : Filter.EventuallyEq (nhds x) (deriv (truncSnapshots u Z b))
      (fun y ↦ ∑ j : Fin m, Z j b * deriv (u j) y) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hfirst
  have hsecond : deriv (deriv (truncSnapshots u Z b)) x =
      ∑ j : Fin m, Z j b * deriv (deriv (u j)) x := by
    rw [hev.deriv_eq]
    have hsum : deriv (fun y ↦ ∑ j : Fin m, Z j b * deriv (u j) y) x =
        ∑ j : Fin m, deriv (fun y ↦ Z j b * deriv (u j) y) x :=
      deriv_fun_sum fun j _ ↦ ((hu j).2.1 x hxIcc).const_mul (Z j b)
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_const_mul (Z j b) ((hu j).2.1 x hxIcc)]
  simp only [schrodingerOp1D_def, truncSnapshots_apply, hsecond, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Consistency of the truncated stiffness matrix with the Galerkin stiffness matrix of the
projected snapshots: $Z^\top S(V) Z = S(V Z)$. -/
theorem truncStiff_eq_galerkin {m l : ℕ} {L : ℝ} (hL : 0 ≤ L) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {u : Fin m → ℝ → ℝ}
    (hu : ∀ i : Fin m, IsRegNeumann1D L (u i)) (Z : Matrix (Fin m) (Fin l) ℝ) :
    truncStiff (galerkinStiff1D L p u) Z = galerkinStiff1D L p (truncSnapshots u Z) := by
  have hu' := hu
  simp only [isRegNeumann1D_def] at hu'
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hu_cont : ∀ i : Fin m, ContinuousOn (u i) [[(0 : ℝ), L]] :=
    fun i ↦ hIcc ▸ fun x hx ↦ ((hu' i).1 x hx).continuousAt.continuousWithinAt
  have hLu_cont : ∀ j : Fin m, ContinuousOn (schrodingerOp1D p (u j)) [[(0 : ℝ), L]] := by
    intro j
    have h1 : ContinuousOn (deriv (deriv (u j))) (Set.Icc 0 L) := (hu' j).2.2.1
    have h2 : ContinuousOn (u j) (Set.Icc 0 L) :=
      fun x hx ↦ ((hu' j).1 x hx).continuousAt.continuousWithinAt
    have hfun : schrodingerOp1D p (u j) = fun x ↦ -deriv (deriv (u j)) x + p x * u j x := by
      ext x; exact schrodingerOp1D_def p (u j) x
    rw [hfun]
    exact hIcc ▸ (h1.neg.add (hp.mul h2))
  ext a b
  rw [truncStiff_def, galerkinStiff1D_apply, l2Inner1D_def]
  have hint : ∀ i j : Fin m,
      IntervalIntegrable (fun x ↦ Z i a * (Z j b * (u i x * schrodingerOp1D p (u j) x)))
        MeasureTheory.volume 0 L :=
    fun i j ↦ (((hu_cont i).mul (hLu_cont j)).const_mul (Z j b)).const_mul (Z i a)
      |>.intervalIntegrable
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable
        (fun x ↦ ∑ j : Fin m, Z i a * (Z j b * (u i x * schrodingerOp1D p (u j) x)))
        MeasureTheory.volume 0 L := by
    intro i _
    convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
    simp
  have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) L →
      truncSnapshots u Z a x * schrodingerOp1D p (truncSnapshots u Z b) x =
        ∑ i : Fin m, ∑ j : Fin m, Z i a * (Z j b * (u i x * schrodingerOp1D p (u j) x)) := by
    have hopen : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioc (0 : ℝ) L → x ∈ Set.Ioo (0 : ℝ) L := by
      rw [MeasureTheory.ae_iff]
      have hdiff : {x : ℝ | ¬(x ∈ Set.Ioc (0 : ℝ) L → x ∈ Set.Ioo (0 : ℝ) L)} ⊆ {L} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Ioc, Set.mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with ⟨⟨hx0, hxL⟩, h | h⟩
        · linarith
        · exact Set.mem_singleton_iff.mpr (le_antisymm hxL h)
      exact MeasureTheory.measure_mono_null hdiff (MeasureTheory.measure_singleton L)
    filter_upwards [hopen] with x hx_open hx_uIoc
    have hxIoc : x ∈ Set.Ioc (0 : ℝ) L := by rwa [Set.uIoc_of_le hL] at hx_uIoc
    rw [schrodingerOp1D_truncSnapshots_eq_on_Ioo hu Z b (hx_open hxIoc)]
    simp only [truncSnapshots_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral_finset_sum Finset.univ hint_i]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ (fun j _ ↦ hint i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [galerkinStiff1D_apply, l2Inner1D_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Truncated frequency-domain ROM state
$\tilde{u}(\lambda, x) = \sum_{j=1}^l ((\tilde{S} + \lambda \tilde{M})^{-1} \tilde{b})_j
\tilde{V}_j(x)$. -/
@[expose] noncomputable def truncRomState {m l : ℕ} (tM tS : Matrix (Fin l) (Fin l) ℝ)
    (tb : Fin l → ℝ) (u : Fin m → ℝ → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) (lam x : ℝ) : ℝ :=
  ∑ j : Fin l, ((tS + lam • tM)⁻¹ *ᵥ tb) j * truncSnapshots u Z j x

theorem truncRomState_def {m l : ℕ} (tM tS : Matrix (Fin l) (Fin l) ℝ) (tb : Fin l → ℝ)
    (u : Fin m → ℝ → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) :
    truncRomState tM tS tb u Z = fun lam x ↦
      ∑ j : Fin l, ((tS + lam • tM)⁻¹ *ᵥ tb) j * truncSnapshots u Z j x := rfl

@[simp]
theorem truncRomState_apply {m l : ℕ} (tM tS : Matrix (Fin l) (Fin l) ℝ) (tb : Fin l → ℝ)
    (u : Fin m → ℝ → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) (lam x : ℝ) :
    truncRomState tM tS tb u Z lam x =
      ∑ j : Fin l, ((tS + lam • tM)⁻¹ *ᵥ tb) j * truncSnapshots u Z j x := rfl

/-- The truncated coordinate vector $\tilde{c}(\lambda) = (\tilde{S} + \lambda \tilde{M})^{-1}
\tilde{b}$ solves $(\tilde{S} + \lambda \tilde{M}) \tilde{c}(\lambda) = \tilde{b}$ whenever
$\tilde{S} + \lambda \tilde{M}$ is invertible (`eq:ROMt`). -/
theorem trunc_galerkin_coeff_spec {m l : ℕ} (M S : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) {lam : ℝ}
    (hunit : IsUnit (truncStiff S Z + lam • truncMass M Z)) :
    (truncStiff S Z + lam • truncMass M Z) *ᵥ
      ((truncStiff S Z + lam • truncMass M Z)⁻¹ *ᵥ truncRhs b Z) = truncRhs b Z := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Expansion of the truncated ROM state in the original snapshot basis:
$\tilde{u}(\lambda, x) = \sum_{i=1}^m (Z \tilde{c}(\lambda))_i u_i(x)$. -/
theorem truncRomState_eq_sum_orig {m l : ℕ} (tM tS : Matrix (Fin l) (Fin l) ℝ) (tb : Fin l → ℝ)
    (u : Fin m → ℝ → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) (lam x : ℝ) :
    truncRomState tM tS tb u Z lam x =
      ∑ i : Fin m, (Z *ᵥ ((tS + lam • tM)⁻¹ *ᵥ tb)) i * u i x := by
  simp only [truncRomState_apply, truncSnapshots_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### $\tilde{M}$-symmetric Lanczos isomorphism and breakdown-free existence -/

/-- Symmetrized Lanczos matrix $\tilde{M}^{-1/2} \tilde{S} \tilde{M}^{-1/2}$ associated with the
pencil $(\tilde{S}, \tilde{M})$. -/
@[expose] noncomputable def stdLanczosMatrix {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ}
    (hM : tM.PosDef) (tS : Matrix (Fin l) (Fin l) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  posDefInvSqrt hM * tS * posDefInvSqrt hM

theorem stdLanczosMatrix_def {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef)
    (tS : Matrix (Fin l) (Fin l) ℝ) :
    stdLanczosMatrix hM tS = posDefInvSqrt hM * tS * posDefInvSqrt hM := rfl

theorem stdLanczosMatrix_isSymm {l : ℕ} {tM tS : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef)
    (hS : tS.IsSymm) :
    (stdLanczosMatrix hM tS).IsSymm := by
  rw [Matrix.IsSymm, stdLanczosMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (posDefInvSqrt_isSymm hM).eq, hS.eq, Matrix.mul_assoc]

/-- Exact isomorphism between the $\tilde{M}$-symmetric Lanczos decomposition for
$(\tilde{M}^{-1} \tilde{S}, \tilde{M}^{-1} \tilde{b})$ and the standard real symmetric Lanczos
decomposition for $(\tilde{M}^{-1/2} \tilde{S} \tilde{M}^{-1/2}, \tilde{M}^{-1/2} \tilde{b})$
under $Q = \tilde{M}^{-1/2} W$. -/
theorem mLanczos_iff_stdLanczos {l : ℕ} [NeZero l] {tM tS Q W T : Matrix (Fin l) (Fin l) ℝ}
    {tb : Fin l → ℝ} (hM : tM.PosDef) (hQW : Q = posDefInvSqrt hM * W) :
    ((tM⁻¹ * tS) * Q = Q * T ∧ Qᵀ * tM * Q = 1 ∧
      Q.col 0 = (1 / Real.sqrt (tb ⬝ᵥ (tM⁻¹ *ᵥ tb))) • (tM⁻¹ *ᵥ tb)) ↔
    (stdLanczosMatrix hM tS * W = W * T ∧ Wᵀ * W = 1 ∧
      W.col 0 = (1 / Real.sqrt ((posDefInvSqrt hM *ᵥ tb) ⬝ᵥ (posDefInvSqrt hM *ᵥ tb))) •
        (posDefInvSqrt hM *ᵥ tb)) := by
  set S₁₂ := posDefSqrt hM
  set Sᵢ₁₂ := posDefInvSqrt hM
  have h1 : S₁₂ * Sᵢ₁₂ = 1 := posDefSqrt_mul_posDefInvSqrt hM
  have h2 : Sᵢ₁₂ * S₁₂ = 1 := posDefInvSqrt_mul_posDefSqrt hM
  have hsq : S₁₂ * S₁₂ = tM := posDefSqrt_mul_self hM
  have hisq : Sᵢ₁₂ * Sᵢ₁₂ = tM⁻¹ := posDefInvSqrt_mul_self hM
  have hsym1 : S₁₂ᵀ = S₁₂ := (posDefSqrt_isSymm hM).eq
  have hsym2 : Sᵢ₁₂ᵀ = Sᵢ₁₂ := (posDefInvSqrt_isSymm hM).eq
  have hWQ : W = S₁₂ * Q := by
    rw [hQW, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have heq_rec : (tM⁻¹ * tS) * Q = Q * T ↔ stdLanczosMatrix hM tS * W = W * T := by
    rw [hQW, ← hisq, stdLanczosMatrix_def]
    constructor
    · intro h
      calc
        (Sᵢ₁₂ * tS * Sᵢ₁₂) * W
          = S₁₂ * ((Sᵢ₁₂ * Sᵢ₁₂ * tS) * (Sᵢ₁₂ * W)) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc S₁₂ Sᵢ₁₂, h1, Matrix.one_mul]
        _ = S₁₂ * ((Sᵢ₁₂ * W) * T) := by rw [h]
        _ = W * T := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc S₁₂ Sᵢ₁₂, h1, Matrix.one_mul]
    · intro h
      calc
        (Sᵢ₁₂ * Sᵢ₁₂ * tS) * (Sᵢ₁₂ * W)
          = Sᵢ₁₂ * ((Sᵢ₁₂ * tS * Sᵢ₁₂) * W) := by simp only [Matrix.mul_assoc]
        _ = Sᵢ₁₂ * (W * T) := by rw [h]
        _ = (Sᵢ₁₂ * W) * T := by simp only [Matrix.mul_assoc]
  have heq_orth : Qᵀ * tM * Q = Wᵀ * W := by
    calc
      Qᵀ * tM * Q = (Sᵢ₁₂ * W)ᵀ * (S₁₂ * S₁₂) * (Sᵢ₁₂ * W) := by rw [hQW, hsq]
      _ = Wᵀ * (Sᵢ₁₂ᵀ * S₁₂) * (S₁₂ * Sᵢ₁₂) * W := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * W := by rw [hsym2, h2, h1, Matrix.mul_one, Matrix.mul_one]
  have hMinvb : tM⁻¹ *ᵥ tb = Sᵢ₁₂ *ᵥ (Sᵢ₁₂ *ᵥ tb) := by
    rw [← hisq, Matrix.mulVec_mulVec]
  have hquad : tb ⬝ᵥ (tM⁻¹ *ᵥ tb) = (Sᵢ₁₂ *ᵥ tb) ⬝ᵥ (Sᵢ₁₂ *ᵥ tb) := by
    rw [hMinvb, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym2]
  have heq_init :
      Q.col 0 = (1 / Real.sqrt (tb ⬝ᵥ (tM⁻¹ *ᵥ tb))) • (tM⁻¹ *ᵥ tb) ↔
      W.col 0 = (1 / Real.sqrt ((Sᵢ₁₂ *ᵥ tb) ⬝ᵥ (Sᵢ₁₂ *ᵥ tb))) • (Sᵢ₁₂ *ᵥ tb) := by
    rw [hquad]
    set c := 1 / Real.sqrt ((Sᵢ₁₂ *ᵥ tb) ⬝ᵥ (Sᵢ₁₂ *ᵥ tb))
    have hQcol : Q.col 0 = Sᵢ₁₂ *ᵥ (W.col 0) := by
      ext i
      simp [hQW, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hWcol : W.col 0 = S₁₂ *ᵥ (Q.col 0) := by
      ext i
      simp [hWQ, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hQcol, hMinvb]
    constructor
    · intro h
      calc
        W.col 0 = S₁₂ *ᵥ (Q.col 0) := hWcol
        _ = S₁₂ *ᵥ (Sᵢ₁₂ *ᵥ (W.col 0)) := by rw [hQcol]
        _ = S₁₂ *ᵥ (c • (Sᵢ₁₂ *ᵥ (Sᵢ₁₂ *ᵥ tb))) := by rw [h]
        _ = c • ((S₁₂ * Sᵢ₁₂) *ᵥ (Sᵢ₁₂ *ᵥ tb)) := by
              rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
        _ = c • (Sᵢ₁₂ *ᵥ tb) := by rw [h1, Matrix.one_mulVec]
    · intro h
      rw [h, Matrix.mulVec_smul]
  rw [heq_rec, heq_orth, heq_init]

private noncomputable def realHouseholder {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v

private lemma realHouseholder_isSymm {n : ℕ} (v : Fin n → ℝ) :
    (realHouseholder v).IsSymm := by
  ext i j
  simp only [realHouseholder, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm]

private lemma vecMulVec_mul_vecMulVec {n : ℕ} (v : Fin n → ℝ) :
    Matrix.vecMulVec v v * Matrix.vecMulVec v v = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma realHouseholder_mul_self {n : ℕ} (v : Fin n → ℝ) :
    realHouseholder v * realHouseholder v = 1 := by
  by_cases hv : v = 0
  · subst hv
    simp [realHouseholder]
  · have hpos : 0 < v ⬝ᵥ v := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hne : v ⬝ᵥ v ≠ 0 := hpos.ne'
    set c : ℝ := 2 / (v ⬝ᵥ v)
    have halg : (1 - c • Matrix.vecMulVec v v) * (1 - c • Matrix.vecMulVec v v) =
        1 + (c * c * (v ⬝ᵥ v) - (c + c)) • Matrix.vecMulVec v v := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
        mul_smul_comm, vecMulVec_mul_vecMulVec v, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hc : c * c * (v ⬝ᵥ v) - (c + c) = 0 := by
      simp only [c]
      field_simp [hne]
      ring
    rw [realHouseholder, halg, hc, zero_smul, add_zero]

private lemma realHouseholder_mulVec {n : ℕ} (v x : Fin n → ℝ) :
    realHouseholder v *ᵥ x = x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v := by
  ext i
  simp only [realHouseholder, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, div_mul_eq_mul_div,
    Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_realHouseholder_to_single_zero {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      Qᵀ * Q = 1 ∧ Q.IsSymm ∧ Q *ᵥ x = Real.sqrt (x ⬝ᵥ x) • Pi.single 0 1 := by
  have hx_nonneg : 0 ≤ x ⬝ᵥ x :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  set s : ℝ := Real.sqrt (x ⬝ᵥ x)
  have hs_sq : s * s = x ⬝ᵥ x := Real.mul_self_sqrt hx_nonneg
  set v : Fin (m + 1) → ℝ := x - s • Pi.single 0 1
  by_cases hv : v = 0
  · refine ⟨1, by simp, Matrix.isSymm_one, ?_⟩
    rw [Matrix.one_mulVec]
    exact sub_eq_zero.mp hv
  · have hpos : 0 < v ⬝ᵥ v := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hv_dot_x : v ⬝ᵥ x = x ⬝ᵥ x - s * x 0 := by
      simp only [v, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    have hv_dot_v : v ⬝ᵥ v = 2 * (v ⬝ᵥ x) := by
      have hvv : v ⬝ᵥ v = x ⬝ᵥ x - 2 * (s * x 0) + s * s := by
        simp only [v, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_single, single_dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
          one_mul, mul_one, smul_eq_mul]
        ring
      linarith [hs_sq, hv_dot_x, hvv]
    have hvx_ne : 2 * (v ⬝ᵥ x) ≠ 0 := by linarith [hpos, hv_dot_v]
    refine ⟨realHouseholder v, ?_, realHouseholder_isSymm v, ?_⟩
    · rw [(realHouseholder_isSymm v).eq, realHouseholder_mul_self v]
    · rw [realHouseholder_mulVec, hv_dot_v, div_self hvx_ne, one_smul]
      ext i
      simp [v]

private def liftRealOrth {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftRealOrth_zero_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    liftRealOrth U 0 0 = 1 := rfl
@[simp] private lemma liftRealOrth_zero_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    liftRealOrth U 0 j.succ = 0 := rfl
@[simp] private lemma liftRealOrth_succ_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    liftRealOrth U i.succ 0 = 0 := rfl
@[simp] private lemma liftRealOrth_succ_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    liftRealOrth U i.succ j.succ = U i j := rfl

private lemma liftRealOrth_transpose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    (liftRealOrth U)ᵀ = liftRealOrth Uᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftRealOrth_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    liftRealOrth U * liftRealOrth V = liftRealOrth (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftRealOrth_one {m : ℕ} : liftRealOrth (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftRealOrth_orth {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) :
    (liftRealOrth U)ᵀ * liftRealOrth U = 1 := by
  rw [liftRealOrth_transpose, liftRealOrth_mul, hU, liftRealOrth_one]

private lemma exists_real_hessenberg_fixing_first (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Qᵀ * Q = 1 ∧
      (∀ h : 0 < n, Q *ᵥ Pi.single ⟨0, h⟩ 1 = Pi.single ⟨0, h⟩ 1) ∧
      ∀ i j : Fin n, (j : ℕ) + 1 < (i : ℕ) → (Qᵀ * A * Q) i j = 0 := by
  match n, A with
  | 0, A =>
    exact ⟨1, by simp, fun h ↦ absurd h (Nat.not_lt_zero 0), fun i _ _ ↦ Fin.elim0 i⟩
  | 1, A =>
    exact ⟨1, by simp, fun _ ↦ Matrix.one_mulVec _, fun i j hij ↦ by omega⟩
  | m + 2, A =>
    let u : Fin (m + 1) → ℝ := fun i ↦ A i.succ 0
    obtain ⟨H₁, hH₁_orth, hH₁_symm, hH₁_u⟩ := exists_realHouseholder_to_single_zero u
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
    obtain ⟨Q₁, hQ₁_orth, hQ₁_e0, hQ₁_hess⟩ :=
      exists_real_hessenberg_fixing_first (m + 1) (H₁ᵀ * B * H₁)
    let W := H₁ * Q₁
    have hW_orth : Wᵀ * W = 1 := by
      calc
        (H₁ * Q₁)ᵀ * (H₁ * Q₁) = Q₁ᵀ * (H₁ᵀ * H₁) * Q₁ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hH₁_orth, Matrix.mul_one, hQ₁_orth]
    let Q := liftRealOrth W
    refine ⟨Q, liftRealOrth_orth hW_orth, ?_, ?_⟩
    · intro _; ext i
      cases i using Fin.cases <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · have he0 : Q₁ *ᵥ Pi.single (0 : Fin (m + 1)) 1 = Pi.single 0 1 := hQ₁_e0 (Nat.succ_pos m)
      have hQ₁_adj_e0 : Q₁ᵀ *ᵥ Pi.single (0 : Fin (m + 1)) 1 = Pi.single 0 1 := by
        calc Q₁ᵀ *ᵥ Pi.single 0 1 = Q₁ᵀ *ᵥ (Q₁ *ᵥ Pi.single 0 1) := by rw [he0]
          _ = (Q₁ᵀ * Q₁) *ᵥ Pi.single 0 1 := by rw [Matrix.mulVec_mulVec]
          _ = Pi.single 0 1 := by rw [hQ₁_orth, Matrix.one_mulVec]
      have hW_u : Wᵀ *ᵥ u = Real.sqrt (u ⬝ᵥ u) • Pi.single 0 1 := by
        rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hH₁_symm.eq, hH₁_u,
          Matrix.mulVec_smul, hQ₁_adj_e0]
      intro i j hji
      cases i using Fin.cases with
      | zero => simp at hji
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hi'_ne : i' ≠ 0 := Fin.ne_of_gt (by simp at hji; omega : 0 < (i' : ℕ))
          have hentry : (Qᵀ * A * Q) i'.succ 0 = (Wᵀ *ᵥ u) i' := by
            simp only [Q, liftRealOrth_transpose, Matrix.mul_assoc]
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [liftRealOrth_succ_zero, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [u]
          rw [hentry, hW_u]; simp [hi'_ne]
        | succ j' =>
          have hentry : (Qᵀ * A * Q) i'.succ j'.succ = (Q₁ᵀ * (H₁ᵀ * B * H₁) * Q₁) i' j' := by
            have hassoc : Q₁ᵀ * (H₁ᵀ * B * H₁) * Q₁ = Wᵀ * (B * W) := by
              simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
            rw [hassoc]; simp only [Q, liftRealOrth_transpose, Matrix.mul_assoc]
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [liftRealOrth_succ_zero, zero_mul, zero_add, liftRealOrth_succ_succ]
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [B, Matrix.mul_apply]
          rw [hentry]
          exact hQ₁_hess i' j' (by simp at hji ⊢; omega)

/-- Existence of orthogonal tridiagonalization starting from any unit vector $w_0$: for every real
symmetric matrix $H \in \mathbb{R}^{l \times l}$ and unit vector $w_0 \in \mathbb{R}^l$, there exist
an orthogonal matrix $W$ with first column $w_0$ and a symmetric tridiagonal matrix $T$ satisfying
$H W = W T$. -/
theorem exists_symm_tridiag_of_unit {l : ℕ} [NeZero l] {H : Matrix (Fin l) (Fin l) ℝ}
    (hH : H.IsSymm) {w₀ : Fin l → ℝ} (hw₀ : w₀ ⬝ᵥ w₀ = 1) :
    ∃ W T : Matrix (Fin l) (Fin l) ℝ,
      Wᵀ * W = 1 ∧ W.col 0 = w₀ ∧ H * W = W * T ∧ T.IsSymm ∧
      ∀ i j : Fin l, 1 < ((i : ℤ) - (j : ℤ)).natAbs → T i j = 0 := by
  have hl_pos : 0 < l := NeZero.pos l
  revert ‹NeZero l›
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl_pos.ne'
  intro _
  obtain ⟨Q₀, hQ₀_orth, hQ₀_symm, hQ₀_w₀⟩ := exists_realHouseholder_to_single_zero w₀
  rw [hw₀, Real.sqrt_one, one_smul] at hQ₀_w₀
  have hQ₀_col : Q₀ *ᵥ Pi.single 0 1 = w₀ := by
    have hQ₀_sq : Q₀ * Q₀ = 1 := by
      calc
        Q₀ * Q₀ = Q₀ᵀ * Q₀ := by rw [hQ₀_symm.eq]
        _ = 1 := hQ₀_orth
    calc
      Q₀ *ᵥ Pi.single 0 1 = Q₀ *ᵥ (Q₀ *ᵥ w₀) := by rw [hQ₀_w₀]
      _ = (Q₀ * Q₀) *ᵥ w₀ := by rw [Matrix.mulVec_mulVec]
      _ = w₀ := by rw [hQ₀_sq, Matrix.one_mulVec]
  obtain ⟨Q₁, hQ₁_orth, hQ₁_e0, hQ₁_hess⟩ :=
    exists_real_hessenberg_fixing_first (m + 1) (Q₀ᵀ * H * Q₀)
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Q₀ * Q₁
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Wᵀ * H * W
  have hW_orth : Wᵀ * W = 1 := by
    calc
      (Q₀ * Q₁)ᵀ * (Q₀ * Q₁) = Q₁ᵀ * (Q₀ᵀ * Q₀) * Q₁ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ₀_orth, Matrix.mul_one, hQ₁_orth]
  have hW_orth' : W * Wᵀ = 1 := by
    rw [mul_eq_one_comm]
    exact hW_orth
  have hT_symm : T.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]
  have hT_eq : T = Q₁ᵀ * (Q₀ᵀ * H * Q₀) * Q₁ := by
    simp only [T, W, Matrix.transpose_mul, Matrix.mul_assoc]
  have he0 : Q₁ *ᵥ Pi.single (0 : Fin (m + 1)) 1 = Pi.single 0 1 := hQ₁_e0 (Nat.succ_pos m)
  refine ⟨W, T, hW_orth, ?_, ?_, hT_symm, ?_⟩
  · have hcol : W.col 0 = W *ᵥ Pi.single 0 1 := by
      ext i; simp [Matrix.col_apply, Matrix.mulVec_single]
    rw [hcol, ← Matrix.mulVec_mulVec, he0, hQ₀_col]
  · simp only [T, ← Matrix.mul_assoc, hW_orth', Matrix.one_mul]
  · intro i j hij
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · have hsub : (i : ℕ) + 1 < (j : ℕ) := by omega
      have hji := hQ₁_hess j i hsub
      rw [← hT_eq] at hji
      have hsym := congrFun (congrFun hT_symm.eq i) j
      simp only [Matrix.transpose_apply] at hsym
      rw [← hsym, hji]
    · omega
    · have hsub : (j : ℕ) + 1 < (i : ℕ) := by omega
      have hij' := hQ₁_hess i j hsub
      rwa [← hT_eq] at hij'

/-- Breakdown-free existence of the $\tilde{M}$-symmetric Lanczos tridiagonalization whenever
$\tilde{M} \succ 0$, $\tilde{S}$ is symmetric, and $\tilde{b} \ne 0$. -/
theorem exists_mLanczos_of_posDef {l : ℕ} [NeZero l] {tM tS : Matrix (Fin l) (Fin l) ℝ}
    {tb : Fin l → ℝ} (hM : tM.PosDef) (hS : tS.IsSymm) (htb : tb ≠ 0) :
    ∃ Q T : Matrix (Fin l) (Fin l) ℝ,
      (tM⁻¹ * tS) * Q = Q * T ∧ Qᵀ * tM * Q = 1 ∧
      Q.col 0 = (1 / Real.sqrt (tb ⬝ᵥ (tM⁻¹ *ᵥ tb))) • (tM⁻¹ *ᵥ tb) ∧
      T.IsSymm ∧ ∀ i j : Fin l, 1 < ((i : ℤ) - (j : ℤ)).natAbs → T i j = 0 := by
  set Sᵢ₁₂ := posDefInvSqrt hM
  have hSᵢ₁₂_pos : Sᵢ₁₂.PosDef := posDefInvSqrt_posDef hM
  have hSᵢ₁₂_symm : Sᵢ₁₂.IsSymm := posDefInvSqrt_isSymm hM
  set v := Sᵢ₁₂ *ᵥ tb
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply htb
    have hmul1 : posDefSqrt hM *ᵥ (Sᵢ₁₂ *ᵥ tb) = 0 := by
      simpa only [v, Matrix.mulVec_zero] using congrArg (posDefSqrt hM *ᵥ ·) hv0
    rw [Matrix.mulVec_mulVec, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mulVec] at hmul1
    exact hmul1
  have hv_pos : 0 < v ⬝ᵥ v := by
    have hpos := hM.inv.re_dotProduct_pos htb
    simp only [RCLike.re_to_real, star_trivial] at hpos
    have hMinvb : tM⁻¹ *ᵥ tb = Sᵢ₁₂ *ᵥ (Sᵢ₁₂ *ᵥ tb) := by
      rw [← posDefInvSqrt_mul_self hM, Matrix.mulVec_mulVec]
    have hquad : tb ⬝ᵥ (tM⁻¹ *ᵥ tb) = v ⬝ᵥ v := by
      rw [hMinvb, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSᵢ₁₂_symm.eq]
    rwa [← hquad]
  set w₀ := (1 / Real.sqrt (v ⬝ᵥ v)) • v
  have hw₀ : w₀ ⬝ᵥ w₀ = 1 := by
    simp only [w₀, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v := Real.mul_self_sqrt hv_pos.le
    field_simp [hv_pos.ne']
    linarith
  obtain ⟨W, T, hW_orth, hW_col, hHW, hT_symm, hT_tri⟩ :=
    exists_symm_tridiag_of_unit (stdLanczosMatrix_isSymm hM hS) hw₀
  refine ⟨Sᵢ₁₂ * W, T, ?_, ?_, ?_, hT_symm, hT_tri⟩
  · exact ((mLanczos_iff_stdLanczos hM rfl).mpr ⟨hHW, hW_orth, hW_col⟩).1
  · exact ((mLanczos_iff_stdLanczos hM rfl).mpr ⟨hHW, hW_orth, hW_col⟩).2.1
  · exact ((mLanczos_iff_stdLanczos hM rfl).mpr ⟨hHW, hW_orth, hW_col⟩).2.2

/-! ### Internal snapshot recovery and regularized Lippmann-Schwinger-Lanczos system -/

/-- Exact subspace recovery of the internal snapshots (`eq:snaps`): if the perturbed snapshots
satisfy $V Z Z^\top = V$, the projected Lanczos bases align ($V Z Q = V_0 Z Q_0$), and $Q$ is
invertible, then $V = V_0 Z Q_0 Q^{-1} Z^\top$. -/
theorem trunc_snapshot_recovery_exact {m l : ℕ} {u u₀ : Fin m → ℝ → ℝ}
    {Z : Matrix (Fin m) (Fin l) ℝ} {Q Q₀ : Matrix (Fin l) (Fin l) ℝ}
    (hproj : ∀ (k : Fin m) (x : ℝ), ∑ i : Fin m, (Z * Zᵀ) k i * u i x = u k x)
    (halign : ∀ (r : Fin l) (x : ℝ),
      ∑ i : Fin m, (Z * Q) i r * u i x = ∑ i : Fin m, (Z * Q₀) i r * u₀ i x)
    (hQ : IsUnit Q) (k : Fin m) (x : ℝ) :
    u k x = ∑ i : Fin m, (Z * Q₀ * Q⁻¹ * Zᵀ) i k * u₀ i x := by
  have hQQinv : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  have hZZt : Z * Zᵀ = (Z * Q) * (Q⁻¹ * Zᵀ) := by
    calc
      Z * Zᵀ = Z * ((1 : Matrix (Fin l) (Fin l) ℝ) * Zᵀ) := by rw [Matrix.one_mul]
      _ = Z * ((Q * Q⁻¹) * Zᵀ) := by rw [hQQinv]
      _ = (Z * Q) * (Q⁻¹ * Zᵀ) := by simp only [Matrix.mul_assoc]
  have hZZt_symm : (Z * Zᵀ)ᵀ = Z * Zᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    u k x = ∑ i : Fin m, (Z * Zᵀ) k i * u i x := (hproj k x).symm
    _ = ∑ i : Fin m, ((Z * Q) * (Q⁻¹ * Zᵀ)) i k * u i x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsym := congrFun (congrFun hZZt_symm k) i
          simp only [Matrix.transpose_apply] at hsym
          rw [← hsym, hZZt]
    _ = ∑ r : Fin l, (Q⁻¹ * Zᵀ) r k * (∑ i : Fin m, (Z * Q) i r * u i x) := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ by ring
    _ = ∑ r : Fin l, (Q⁻¹ * Zᵀ) r k * (∑ i : Fin m, (Z * Q₀) i r * u₀ i x) := by
          simp_rw [halign]
    _ = ∑ i : Fin m, ((Z * Q₀) * (Q⁻¹ * Zᵀ)) i k * u₀ i x := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ by ring
    _ = ∑ i : Fin m, (Z * Q₀ * Q⁻¹ * Zᵀ) i k * u₀ i x := by
          simp only [Matrix.mul_assoc]

/-- Data-driven internal snapshots $\mathbf{u}_j(x) = \sum_{k=1}^m (Z Q_0 Q^{-1} Z^\top)_{kj}
u^0_k(x)$ for $j = 1, \dots, l$ (`eq:LSL`). -/
@[expose] noncomputable def regLslInternalSnapshots {m l : ℕ} (hl : l ≤ m) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    (j : Fin l) (x : ℝ) : ℝ :=
  ∑ k : Fin m, (Z * Q₀ * Q⁻¹ * Zᵀ) k (Fin.castLE hl j) * u₀ k x

theorem regLslInternalSnapshots_def {m l : ℕ} (hl : l ≤ m) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ) :
    regLslInternalSnapshots hl u₀ Z Q₀ Q = fun j x ↦
      ∑ k : Fin m, (Z * Q₀ * Q⁻¹ * Zᵀ) k (Fin.castLE hl j) * u₀ k x := rfl

@[simp]
theorem regLslInternalSnapshots_apply {m l : ℕ} (hl : l ≤ m) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    (j : Fin l) (x : ℝ) :
    regLslInternalSnapshots hl u₀ Z Q₀ Q j x =
      ∑ k : Fin m, (Z * Q₀ * Q⁻¹ * Zᵀ) k (Fin.castLE hl j) * u₀ k x := rfl

/-- Regularized Lippmann-Schwinger-Lanczos sensitivity kernel
$W^{\mathrm{reg}}_j(x) = \mathbf{u}_j(x) u^0_j(x)$ (`eq:oper`). -/
@[expose] noncomputable def regLslKernel {m l : ℕ} (hl : l ≤ m) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    (j : Fin l) (x : ℝ) : ℝ :=
  regLslInternalSnapshots hl u₀ Z Q₀ Q j x * u₀ (Fin.castLE hl j) x

theorem regLslKernel_def {m l : ℕ} (hl : l ≤ m) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ) :
    regLslKernel hl u₀ Z Q₀ Q = fun j x ↦
      regLslInternalSnapshots hl u₀ Z Q₀ Q j x * u₀ (Fin.castLE hl j) x := rfl

@[simp]
theorem regLslKernel_apply {m l : ℕ} (hl : l ≤ m) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    (j : Fin l) (x : ℝ) :
    regLslKernel hl u₀ Z Q₀ Q j x =
      regLslInternalSnapshots hl u₀ Z Q₀ Q j x * u₀ (Fin.castLE hl j) x := rfl

/-- Regularized Lippmann-Schwinger-Lanczos forward operator mapping a potential perturbation $p$
to the $l$-dimensional residual vector $j \mapsto \langle W^{\mathrm{reg}}_j, p \rangle$
(`eq:oper`). -/
@[expose] noncomputable def regLslForward {m l : ℕ} (hl : l ≤ m) (L : ℝ) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    (p : ℝ → ℝ) : Fin l → ℝ :=
  fun j ↦ l2Inner1D L (regLslKernel hl u₀ Z Q₀ Q j) p

theorem regLslForward_def {m l : ℕ} (hl : l ≤ m) (L : ℝ) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ) (p : ℝ → ℝ) :
    regLslForward hl L u₀ Z Q₀ Q p =
      fun j ↦ l2Inner1D L (regLslKernel hl u₀ Z Q₀ Q j) p := rfl

@[simp]
theorem regLslForward_apply {m l : ℕ} (hl : l ≤ m) (L : ℝ) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    (p : ℝ → ℝ) (j : Fin l) :
    regLslForward hl L u₀ Z Q₀ Q p j = l2Inner1D L (regLslKernel hl u₀ Z Q₀ Q j) p := rfl

/-- Additivity of the regularized LSL forward operator in the potential perturbation $p$. -/
theorem regLslForward_add {m l : ℕ} (hl : l ≤ m) {L : ℝ} (hL : 0 ≤ L) {u₀ : Fin m → ℝ → ℝ}
    (hu₀ : ∀ k : Fin m, ContinuousOn (u₀ k) (Set.Icc 0 L))
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    {p₁ p₂ : ℝ → ℝ} (hp₁ : ContinuousOn p₁ (Set.Icc 0 L))
    (hp₂ : ContinuousOn p₂ (Set.Icc 0 L)) :
    regLslForward hl L u₀ Z Q₀ Q (p₁ + p₂) =
      regLslForward hl L u₀ Z Q₀ Q p₁ + regLslForward hl L u₀ Z Q₀ Q p₂ := by
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  ext j
  simp only [Pi.add_apply, regLslForward_apply, l2Inner1D_def]
  have hW_cont : ContinuousOn (regLslKernel hl u₀ Z Q₀ Q j) [[(0 : ℝ), L]] := by
    have h1 : ContinuousOn (fun x ↦ regLslInternalSnapshots hl u₀ Z Q₀ Q j x) (Set.Icc 0 L) := by
      classical
      simp only [regLslInternalSnapshots_apply]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact (continuousOn_const.mul (hu₀ k)).add ih
    exact hIcc ▸ (h1.mul (hu₀ (Fin.castLE hl j)))
  have hint1 : IntervalIntegrable (fun x ↦ regLslKernel hl u₀ Z Q₀ Q j x * p₁ x)
      MeasureTheory.volume 0 L :=
    (hW_cont.mul (hIcc ▸ hp₁)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x ↦ regLslKernel hl u₀ Z Q₀ Q j x * p₂ x)
      MeasureTheory.volume 0 L :=
    (hW_cont.mul (hIcc ▸ hp₂)).intervalIntegrable
  have hfun : (fun x ↦ regLslKernel hl u₀ Z Q₀ Q j x * (p₁ x + p₂ x)) =
      fun x ↦ regLslKernel hl u₀ Z Q₀ Q j x * p₁ x + regLslKernel hl u₀ Z Q₀ Q j x * p₂ x := by
    ext x; ring
  rw [hfun, intervalIntegral.integral_add hint1 hint2]

/-- Homogeneity of the regularized LSL forward operator in the potential perturbation $p$. -/
theorem regLslForward_smul {m l : ℕ} (hl : l ≤ m) (L : ℝ) (u₀ : Fin m → ℝ → ℝ)
    (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    (c : ℝ) (p : ℝ → ℝ) :
    regLslForward hl L u₀ Z Q₀ Q (c • p) = c • regLslForward hl L u₀ Z Q₀ Q p := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, regLslForward_apply, l2Inner1D_def]
  have hfun : (fun x ↦ regLslKernel hl u₀ Z Q₀ Q j x * (c * p x)) =
      fun x ↦ c * (regLslKernel hl u₀ Z Q₀ Q j x * p x) := by
    ext x; ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Exact data reproduction by the regularized LSL forward operator when the subspace recovery
conditions hold (`eq:LSL`):
$\langle W^{\mathrm{reg}}_j, p \rangle = F_0(\lambda_j) - F(\lambda_j)$ for $j = 1, \dots, l$. -/
theorem regLslForward_eq_transfer_diff_of_exact {m l : ℕ} (hl : l ≤ m) {L : ℝ} (hL : 0 ≤ L)
    {p g : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 L)) {lam : Fin m → ℝ}
    {u u₀ : Fin m → ℝ → ℝ}
    (hsol0 : ∀ k : Fin m, IsSchrodingerSol1D L (fun _ ↦ 0) g (lam k) (u₀ k))
    (hsolp : ∀ k : Fin m, IsSchrodingerSol1D L p g (lam k) (u k))
    {Z : Matrix (Fin m) (Fin l) ℝ} {Q Q₀ : Matrix (Fin l) (Fin l) ℝ}
    (hproj : ∀ (k : Fin m) (x : ℝ), ∑ i : Fin m, (Z * Zᵀ) k i * u i x = u k x)
    (halign : ∀ (r : Fin l) (x : ℝ),
      ∑ i : Fin m, (Z * Q) i r * u i x = ∑ i : Fin m, (Z * Q₀) i r * u₀ i x)
    (hQ : IsUnit Q) (j : Fin l) :
    regLslForward hl L u₀ Z Q₀ Q p j =
      transfer1D L g (u₀ (Fin.castLE hl j)) - transfer1D L g (u (Fin.castLE hl j)) := by
  rw [regLslForward_apply, l2Inner1D_def,
    siso_lippmann_schwinger hL hp (hsol0 (Fin.castLE hl j)) (hsolp (Fin.castLE hl j))]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsnap : regLslInternalSnapshots hl u₀ Z Q₀ Q j x = u (Fin.castLE hl j) x :=
    (trunc_snapshot_recovery_exact hproj halign hQ (Fin.castLE hl j) x).symm
  rw [regLslKernel_apply, hsnap]
  ring

/-- Dimensional reduction from the $2m$-equation unregularized LSL system (`sisoLslForward`)
to the $l$-equation regularized LSL system (`Remark \ref{rem:mpoints}`): when the first $l$
kernels of $W_{\mathrm{full}}$ match $W^{\mathrm{reg}}$, `regLslForward` coincides with the
$l$-component prefix of `sisoLslForward`. -/
theorem regLslForward_eq_sisoLslForward_prefix {m l : ℕ} (hl : l ≤ m) (L : ℝ)
    (u₀ : Fin m → ℝ → ℝ) (Z : Matrix (Fin m) (Fin l) ℝ) (Q₀ Q : Matrix (Fin l) (Fin l) ℝ)
    (W_full : Fin (2 * m) → ℝ → ℝ)
    (hW : ∀ j : Fin l, W_full ⟨j.1, by omega⟩ = regLslKernel hl u₀ Z Q₀ Q j)
    (p : ℝ → ℝ) (j : Fin l) :
    regLslForward hl L u₀ Z Q₀ Q p j = sisoLslForward L W_full p ⟨j.1, by omega⟩ := by
  rw [regLslForward_apply, sisoLslForward_apply, hW j]

end

end Papers.arxiv_2311_16367
