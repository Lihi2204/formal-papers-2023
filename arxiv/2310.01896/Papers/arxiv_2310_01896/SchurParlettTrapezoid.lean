module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João R. Cardoso, "Computing the
   Mittag-Leffler Function of a Matrix Argument", arXiv:2310.01896,
   https://arxiv.org/abs/2310.01896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2310_01896.ContourBounds
public import «Papers».arxiv_2310_01896.Defs
public import PaperLib.Analysis.Matrix.OrderedSchur
public import PaperLib.NumericalAnalysis.LinearAlgebra.CoupledSylvester
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Blocked Schur-Parlett Method, Trapezoidal Rule, and Numerical Experiments

Formalizes the blocked Schur-Parlett method with eigenvalue clustering, the composite
trapezoidal rule on $[0, 2\pi]$ together with its doubling recurrence, real-matrix conjugate
symmetry reduction, $O(m^{-2})$ Frobenius error bound, unitary Schur reconstruction, and the
Section 6 relative error metrics and Table 1 benchmark spectra.

## Main declarations

- `Papers.«arxiv-2310.01896».IsBlockUpperTriangular`: block upper-triangular predicate for a
  $q \times q$ block matrix.
- `Papers.«arxiv-2310.01896».IsWellSeparatedBlockSpectrum`: inter-block spectral separation
  $>\delta$ and intra-block clustering $\le \delta$.
- `Papers.«arxiv-2310.01896».exists_ordered_schur_triangular`: unitary Schur triangularization
  $A = U T U^\ast$ realizing any prescribed ordering of the characteristic roots.
- `Papers.«arxiv-2310.01896».block_parlett_recurrence`: off-diagonal Sylvester recurrence for
  block upper-triangular commuting matrices ($FT = TF$).
- `Papers.«arxiv-2310.01896».existsUnique_sylvester_iff_disjoint_spectrum`: unique solvability of
  $XM - NX = P$ if and only if $\sigma(M) \cap \sigma(N) = \emptyset$.
- `Papers.«arxiv-2310.01896».trapezoidalSum`, `Papers.«arxiv-2310.01896».trapezoidalSum_two_mul`,
  `Papers.«arxiv-2310.01896».halfTrapezoidalSum`,
  `Papers.«arxiv-2310.01896».trapezoidalSum_two_mul_eq_add_conj`,
  `Papers.«arxiv-2310.01896».real_cauchyIntegrand_conj_symm`: composite trapezoidal rule,
  node-doubling recurrence, and real-matrix half-grid conjugate reduction.
- `Papers.«arxiv-2310.01896».frobenius_norm_integral_sub_trapezoidalSum_le`: $O(m^{-2})$
  Frobenius error bound for the composite trapezoidal rule on $[0, 2\pi]$.
- `Papers.«arxiv-2310.01896».schurReconstruct`, `Papers.«arxiv-2310.01896».schurReconstruct_exact`,
  `Papers.«arxiv-2310.01896».standardRelErr`, `Papers.«arxiv-2310.01896».gpRelErr`,
  `Papers.«arxiv-2310.01896».gpRelErr_le_standardRelErr`,
  `Papers.«arxiv-2310.01896».table1EigA₁`, `Papers.«arxiv-2310.01896».table1EigA₂`,
  `Papers.«arxiv-2310.01896».table1EigA₃`, `Papers.«arxiv-2310.01896».table1EigA₄`,
  `Papers.«arxiv-2310.01896».table1EigA₁_length`, `Papers.«arxiv-2310.01896».table1EigA₂_length`,
  `Papers.«arxiv-2310.01896».table1EigA₃_length`, `Papers.«arxiv-2310.01896».table1EigA₄_length`:
  unitary Schur reconstruction, relative error definitions, and Table 1 eigenvalue lists.

## Source correspondence

- `Cardoso_ML_function.tex` (`arXiv:2310.01896`):
  - Section 5.1 (`\label{schur-parlett}`, `\eqref{matrizT}`--`\eqref{delta}`):
    `IsBlockUpperTriangular`, `IsWellSeparatedBlockSpectrum`, `exists_ordered_schur_triangular`,
    `block_parlett_recurrence`, `existsUnique_sylvester_iff_disjoint_spectrum`.
  - Section 5.2 (`\label{algorithm2}`, `\eqref{trapez-1}`, `\eqref{err-1}`, `\eqref{T-2m}`):
    `trapezoidalSum`, `trapezoidalSum_eq_sum_zero_indexed`, `trapezoidalSum_two_mul`,
    `halfTrapezoidalSum`, `trapezoidalSum_two_mul_eq_add_conj`, `cauchyIntegrand`,
    `real_cauchyIntegrand_conj_symm`, `frobenius_norm_integral_sub_trapezoidalSum_le`.
  - Section 5.3 (`\label{alg-main}`, `\label{algorithm3}`): `schurReconstruct`,
    `schurReconstruct_exact`.
  - Section 6 (`\label{sec-experiments}`, Table `\label{tabela}`): `standardRelErr`, `gpRelErr`,
    `gpRelErr_le_standardRelErr`, `table1EigA₁`, `table1EigA₂`, `table1EigA₃`, `table1EigA₄`.
-/

public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2310_01896

section SchurParlett

/-- A $q \times q$ block matrix $T = (T_{ij})$ with block sizes $m_i \times m_j$ is block upper
triangular when $T_{ij} = 0$ for every $j < i$. -/
def IsBlockUpperTriangular {q : ℕ} {m : Fin q → ℕ}
    (T : ∀ i j : Fin q, Matrix (Fin (m i)) (Fin (m j)) ℂ) : Prop :=
  ∀ i j : Fin q, j < i → T i j = 0

/-- Unfolding lemma for `IsBlockUpperTriangular`. -/
@[simp]
theorem isBlockUpperTriangular_iff {q : ℕ} {m : Fin q → ℕ}
    (T : ∀ i j : Fin q, Matrix (Fin (m i)) (Fin (m j)) ℂ) :
    IsBlockUpperTriangular T ↔ ∀ i j : Fin q, j < i → T i j = 0 :=
  Iff.rfl

/-- Well-separated block spectrum condition with tolerance $\delta > 0$: eigenvalues in distinct
diagonal blocks $T_{ii}$ and $T_{jj}$ ($i \neq j$) are separated by strictly more than $\delta$,
while every eigenvalue of a block $T_{ii}$ of size $m_i > 1$ lies within distance $\le \delta$
of an eigenvalue of $T_{ii}$. -/
def IsWellSeparatedBlockSpectrum {q : ℕ} {m : Fin q → ℕ}
    (T : ∀ i j : Fin q, Matrix (Fin (m i)) (Fin (m j)) ℂ) (δ : ℝ) : Prop :=
  0 < δ ∧
    (∀ i j : Fin q, i ≠ j →
      ∀ lam ∈ spectrum ℂ (T i i), ∀ mu ∈ spectrum ℂ (T j j), δ < ‖lam - mu‖) ∧
    (∀ i : Fin q, 1 < m i →
      ∀ lam ∈ spectrum ℂ (T i i), ∃ mu ∈ spectrum ℂ (T i i), ‖lam - mu‖ ≤ δ)

/-- Unfolding lemma for `IsWellSeparatedBlockSpectrum`. -/
@[simp]
theorem isWellSeparatedBlockSpectrum_iff {q : ℕ} {m : Fin q → ℕ}
    (T : ∀ i j : Fin q, Matrix (Fin (m i)) (Fin (m j)) ℂ) (δ : ℝ) :
    IsWellSeparatedBlockSpectrum T δ ↔
      0 < δ ∧
      (∀ i j : Fin q, i ≠ j →
        ∀ lam ∈ spectrum ℂ (T i i), ∀ mu ∈ spectrum ℂ (T j j), δ < ‖lam - mu‖) ∧
      (∀ i : Fin q, 1 < m i →
        ∀ lam ∈ spectrum ℂ (T i i), ∃ mu ∈ spectrum ℂ (T i i), ‖lam - mu‖ ≤ δ) :=
  Iff.rfl

/-- Distinct diagonal blocks of a well-separated block matrix have disjoint spectra. -/
theorem IsWellSeparatedBlockSpectrum.disjoint_spectrum {q : ℕ} {m : Fin q → ℕ}
    {T : ∀ i j : Fin q, Matrix (Fin (m i)) (Fin (m j)) ℂ} {δ : ℝ}
    (hsep : IsWellSeparatedBlockSpectrum T δ) {i j : Fin q} (hij : i ≠ j) :
    Disjoint (spectrum ℂ (T i i)) (spectrum ℂ (T j j)) := by
  rw [Set.disjoint_left]
  intro lam hlam_i hlam_j
  have hgt := hsep.2.1 i j hij lam hlam_i lam hlam_j
  simp only [sub_self, norm_zero] at hgt
  linarith [hsep.1]

/-- Ordered complex Schur decomposition $A = U T U^\ast$: for any square complex matrix $A$ and
any list $L$ enumerating the roots of the characteristic polynomial of $A$ with multiplicity,
there exist $U \in U(d)$ and an upper-triangular matrix $T$ with $A = U T U^\ast$ and diagonal
entries $T_{ii} = L_i$. -/
theorem exists_ordered_schur_triangular {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {L : List ℂ} (hL : (L : Multiset ℂ) = A.charpoly.roots) :
    ∃ (U : Matrix.unitaryGroup (Fin d) ℂ) (T : Matrix (Fin d) (Fin d) ℂ),
      A = (U : Matrix (Fin d) (Fin d) ℂ) * T * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ ∧
      T.IsUpperTriangular ∧
      ∀ i : Fin d, T i i =
        L[i.val]'(i.isLt.trans_eq
          (Matrix.length_eq_of_coe_eq_roots_charpoly (IsAlgClosed.splits A.charpoly) hL).symm) := by
  obtain ⟨U₀, hU₀_mem, hU₀_tri, hU₀_diag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex A hL
  let U : Matrix.unitaryGroup (Fin d) ℂ := ⟨U₀, hU₀_mem⟩
  let T : Matrix (Fin d) (Fin d) ℂ := star U₀ * A * U₀
  have hU_left : U₀ * star U₀ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₀_mem
  have hA : A = (U : Matrix (Fin d) (Fin d) ℂ) * T * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    calc A = 1 * A * 1 := by simp
      _ = (U₀ * star U₀) * A * (U₀ * star U₀) := by rw [hU_left]
      _ = U₀ * (star U₀ * A * U₀) * star U₀ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℂ) * T * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := rfl
  exact ⟨U, T, hA, hU₀_tri, hU₀_diag⟩

private lemma block_upper_prod_eq_sum_Icc {q : ℕ} {m : Fin q → ℕ}
    {A B : ∀ i j : Fin q, Matrix (Fin (m i)) (Fin (m j)) ℂ}
    (hA : IsBlockUpperTriangular A) (hB : IsBlockUpperTriangular B)
    (i j : Fin q) :
    (∑ k : Fin q, A i k * B k j) = ∑ k ∈ Finset.Icc i j, A i k * B k j := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hki | hjk
  · rw [hA i k hki, Matrix.zero_mul]
  · rw [hB k j hjk, Matrix.mul_zero]

private lemma sum_Icc_split_of_lt {q : ℕ} {M : Type*} [AddCommMonoid M]
    {i j : Fin q} (hij : i < j) (f : Fin q → M) :
    (∑ k ∈ Finset.Icc i j, f k) = f i + (∑ k ∈ Finset.Ioo i j, f k) + f j := by
  have hi_mem : i ∈ Finset.Icc i j := Finset.left_mem_Icc.mpr hij.le
  have hj_mem : j ∈ Finset.Icc i j := Finset.right_mem_Icc.mpr hij.le
  have hj_not_Ioo : j ∉ Finset.Ioo i j := by simp
  have hi_not_Ico : i ∉ Finset.Ioc i j := by simp
  have hIcc : Finset.Icc i j = insert i (Finset.Ioc i j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨hik, hkj⟩
      rcases eq_or_lt_of_le hik with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hkj⟩
    · rintro (rfl | ⟨hlt, hkj⟩)
      · exact ⟨le_rfl, hij.le⟩
      · exact ⟨hlt.le, hkj⟩
  have hIoc : Finset.Ioc i j = insert j (Finset.Ioo i j) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro ⟨hik, hkj⟩
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hik, hlt⟩
    · rintro (rfl | ⟨hik, hlt⟩)
      · exact ⟨hij, le_rfl⟩
      · exact ⟨hik, hlt.le⟩
  rw [hIcc, Finset.sum_insert hi_not_Ico, hIoc, Finset.sum_insert hj_not_Ioo]
  abel

/-- **Block Parlett recurrence**: for $q \times q$ block upper-triangular matrices $T$ and $F$
commuting in block form ($FT = TF$), every strictly upper block $F_{ij}$ ($i < j$) satisfies
$$F_{ij} T_{jj} - T_{ii} F_{ij} = T_{ij} F_{jj} - F_{ii} T_{ij} +
\sum_{k=i+1}^{j-1} (T_{ik} F_{kj} - F_{ik} T_{kj}).$$ -/
theorem block_parlett_recurrence {q : ℕ} {m : Fin q → ℕ}
    {T F : ∀ i j : Fin q, Matrix (Fin (m i)) (Fin (m j)) ℂ}
    (hT : IsBlockUpperTriangular T) (hF : IsBlockUpperTriangular F)
    (hcomm : ∀ i j : Fin q,
      (∑ k : Fin q, F i k * T k j) = ∑ k : Fin q, T i k * F k j)
    {i j : Fin q} (hij : i < j) :
    F i j * T j j - T i i * F i j =
      T i j * F j j - F i i * T i j +
        ∑ k ∈ Finset.Ioo i j, (T i k * F k j - F i k * T k j) := by
  have h1 := hcomm i j
  rw [block_upper_prod_eq_sum_Icc hF hT i j, block_upper_prod_eq_sum_Icc hT hF i j,
    sum_Icc_split_of_lt hij, sum_Icc_split_of_lt hij] at h1
  rw [Finset.sum_sub_distrib]
  calc F i j * T j j - T i i * F i j
      = (F i i * T i j + (∑ k ∈ Finset.Ioo i j, F i k * T k j) + F i j * T j j) -
          (F i i * T i j + (∑ k ∈ Finset.Ioo i j, F i k * T k j) + T i i * F i j) := by abel
    _ = (T i i * F i j + (∑ k ∈ Finset.Ioo i j, T i k * F k j) + T i j * F j j) -
          (F i i * T i j + (∑ k ∈ Finset.Ioo i j, F i k * T k j) + T i i * F i j) := by rw [h1]
    _ = (T i j * F j j - F i i * T i j) +
          ((∑ k ∈ Finset.Ioo i j, T i k * F k j) - ∑ k ∈ Finset.Ioo i j, F i k * T k j) := by
        abel

/-- **Sylvester equation unique solvability**: for square complex matrices $M$ and $N$, the
Sylvester equation $X M - N X = P$ admits a unique solution $X$ for every right-hand side $P$
if and only if $\sigma(M) \cap \sigma(N) = \emptyset$. -/
theorem existsUnique_sylvester_iff_disjoint_spectrum
    {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (M : Matrix m m ℂ) (N : Matrix p p ℂ) :
    (∀ P : Matrix p m ℂ, ∃! X : Matrix p m ℂ, X * M - N * X = P) ↔
      Disjoint (spectrum ℂ M) (spectrum ℂ N) := by
  have hbij : (∀ P : Matrix p m ℂ, ∃! X : Matrix p m ℂ, X * M - N * X = P) ↔
      Function.Bijective (Matrix.sylvesterMap N M) := by
    constructor
    · intro h
      refine ⟨fun X₁ X₂ hX ↦ ?_, fun Q ↦ ?_⟩
      · obtain ⟨_, _, huniq⟩ := h (-(N * X₁ - X₁ * M))
        rw [Matrix.sylvesterMap_apply, Matrix.sylvesterMap_apply] at hX
        have h1 : X₁ * M - N * X₁ = -(N * X₁ - X₁ * M) := by abel
        have h2 : X₂ * M - N * X₂ = -(N * X₂ - X₂ * M) := by abel
        exact (huniq X₁ (by dsimp only; exact h1)).trans
          (huniq X₂ (by dsimp only; rw [h2, ← hX])).symm
      · obtain ⟨X, hX, _⟩ := h (-Q)
        refine ⟨X, ?_⟩
        rw [Matrix.sylvesterMap_apply]
        calc N * X - X * M = -(X * M - N * X) := by abel
          _ = -(-Q) := by rw [hX]
          _ = Q := neg_neg Q
    · intro h Q
      obtain ⟨X, hX⟩ := h.2 (-Q)
      refine ⟨X, ?_, fun Y hY ↦ h.1 ?_⟩
      · calc X * M - N * X = -(N * X - X * M) := by abel
          _ = -Matrix.sylvesterMap N M X := by rw [Matrix.sylvesterMap_apply]
          _ = -(-Q) := by rw [hX]
          _ = Q := neg_neg Q
      · rw [Matrix.sylvesterMap_apply]
        calc N * Y - Y * M = -(Y * M - N * Y) := by abel
          _ = -Q := by rw [hY]
          _ = Matrix.sylvesterMap N M X := hX.symm
  rw [hbij, Matrix.bijective_sylvesterMap_complex_iff_disjoint_spectrum, disjoint_comm]

end SchurParlett

section TrapezoidalRule

/-- Composite trapezoidal rule $\mathcal{T}_m(g) = \frac{2\pi}{m} \sum_{k=1}^{m} g(t_k)$ with
nodes $t_k = \frac{2\pi k}{m}$ on $[0, 2\pi]$. -/
@[expose] def trapezoidalSum {n : Type*} (g : ℝ → Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) •
    ∑ k ∈ Finset.range m, g (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ))

/-- Definitional unfolding of `trapezoidalSum`. -/
theorem trapezoidalSum_def {n : Type*} (g : ℝ → Matrix n n ℂ) (m : ℕ) :
    trapezoidalSum g m =
      ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.range m, g (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ)) :=
  rfl

/-- Entrywise evaluation of `trapezoidalSum`. -/
@[simp]
theorem trapezoidalSum_apply {n : Type*} (g : ℝ → Matrix n n ℂ) (m : ℕ) (i j : n) :
    trapezoidalSum g m i j =
      ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range m, g (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ)) i j := by
  simp [trapezoidalSum_def, Matrix.sum_apply]

/-- For a $2\pi$-periodic integrand $g(t + 2\pi) = g(t)$ and $m > 0$, the composite trapezoidal
sum $\mathcal{T}_m(g)$ equals the left-endpoint Riemann sum
$\frac{2\pi}{m} \sum_{k=0}^{m-1} g\left(\frac{2\pi k}{m}\right)$. -/
theorem trapezoidalSum_eq_sum_zero_indexed {n : Type*} {g : ℝ → Matrix n n ℂ}
    (hper : ∀ t : ℝ, g (t + 2 * Real.pi) = g t) {m : ℕ} (hm : 0 < m) :
    trapezoidalSum g m =
      ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.range m, g (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
  rw [trapezoidalSum_def]
  congr 1
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hm_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hend : g (2 * Real.pi * ((p + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) =
      g (2 * Real.pi * ((0 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) := by
    have h1 : 2 * Real.pi * ((p + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) = 0 + 2 * Real.pi := by
      field_simp [hm_ne]
      ring
    have h0 : 2 * Real.pi * ((0 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) = 0 := by simp
    rw [h1, h0, hper 0]
  rw [hend, add_comm]

private lemma sum_range_two_mul_split {M : Type*} [AddCommMonoid M] (m : ℕ) (s : ℕ → M) :
    (∑ j ∈ Finset.range (2 * m), s j) =
      (∑ k ∈ Finset.range m, s (2 * k)) + ∑ k ∈ Finset.range m, s (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

/-- **Node-doubling recurrence for the composite trapezoidal rule**:
$$\mathcal{T}_{2m}(g) = \frac{1}{2} \mathcal{T}_m(g) +
\frac{\pi}{m} \sum_{k=0}^{m-1} g\left(\frac{2\pi(2k+1)}{2m}\right).$$ -/
theorem trapezoidalSum_two_mul {n : Type*} (g : ℝ → Matrix n n ℂ) (m : ℕ) :
    trapezoidalSum g (2 * m) =
      ((1 / 2 : ℝ) : ℂ) • trapezoidalSum g m +
        ((Real.pi / (m : ℝ) : ℝ) : ℂ) •
          ∑ k ∈ Finset.range m,
            g (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) := by
  let f : ℕ → Matrix n n ℂ := fun j ↦
    g (2 * Real.pi * ((j + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))
  have heven : ∀ k : ℕ,
      f (2 * k + 1) = g (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    intro k
    dsimp only [f]
    congr 1
    push_cast
    ring_nf
  have hpref1 : ((2 * Real.pi / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) * ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) := by
    norm_cast
    push_cast
    ring
  have hpref2 : ((2 * Real.pi / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) =
      ((Real.pi / (m : ℝ) : ℝ) : ℂ) := by
    norm_cast
    push_cast
    ring
  rw [trapezoidalSum_def, trapezoidalSum_def]
  change ((2 * Real.pi / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) • ∑ j ∈ Finset.range (2 * m), f j = _
  rw [sum_range_two_mul_split m f, smul_add, Finset.sum_congr rfl fun k _ ↦ heven k]
  conv_lhs =>
    arg 1
    rw [hpref2]
  conv_lhs =>
    arg 2
    rw [hpref1, mul_smul]
  dsimp only [f]
  exact add_comm _ _

/-- Half-interval trapezoidal sum $\widetilde{\mathcal{T}}_p(g)$ on $[0, \pi]$ for an even node
count $m = 2p$:
$$\widetilde{\mathcal{T}}_p(g) = \frac{\pi}{2p}\left(g(0) + g(\pi) +
2 \sum_{k=1}^{p-1} g\left(\frac{2\pi k}{2p}\right)\right).$$ -/
@[expose] def halfTrapezoidalSum {n : Type*} (g : ℝ → Matrix n n ℂ) (p : ℕ) : Matrix n n ℂ :=
  ((Real.pi / ((2 * p : ℕ) : ℝ) : ℝ) : ℂ) •
    (g 0 + g Real.pi +
      (2 : ℂ) • ∑ k ∈ Finset.Ico 1 p, g (2 * Real.pi * (k : ℝ) / ((2 * p : ℕ) : ℝ)))

/-- Definitional unfolding of `halfTrapezoidalSum`. -/
theorem halfTrapezoidalSum_def {n : Type*} (g : ℝ → Matrix n n ℂ) (p : ℕ) :
    halfTrapezoidalSum g p =
      ((Real.pi / ((2 * p : ℕ) : ℝ) : ℝ) : ℂ) •
        (g 0 + g Real.pi +
          (2 : ℂ) • ∑ k ∈ Finset.Ico 1 p, g (2 * Real.pi * (k : ℝ) / ((2 * p : ℕ) : ℝ))) :=
  rfl

/-- Entrywise evaluation of `halfTrapezoidalSum`. -/
@[simp]
theorem halfTrapezoidalSum_apply {n : Type*} (g : ℝ → Matrix n n ℂ) (p : ℕ) (i j : n) :
    halfTrapezoidalSum g p i j =
      ((Real.pi / ((2 * p : ℕ) : ℝ) : ℝ) : ℂ) *
        (g 0 i j + g Real.pi i j +
          (2 : ℂ) * ∑ k ∈ Finset.Ico 1 p, g (2 * Real.pi * (k : ℝ) / ((2 * p : ℕ) : ℝ)) i j) := by
  simp [halfTrapezoidalSum_def, Matrix.sum_apply]

/-- **Conjugate-symmetry reduction of the composite trapezoidal rule**: if $g$ is $2\pi$-periodic
and satisfies $g(2\pi - t) = \overline{g(t)}$ for all $t \in \mathbb{R}$, then for any $p > 0$,
$$\mathcal{T}_{2p}(g) = \widetilde{\mathcal{T}}_p(g) + \overline{\widetilde{\mathcal{T}}_p(g)}.$$ -/
theorem trapezoidalSum_two_mul_eq_add_conj {n : Type*} {g : ℝ → Matrix n n ℂ}
    (hsymm : ∀ t : ℝ, g (2 * Real.pi - t) = (g t).map star)
    (hper : ∀ t : ℝ, g (t + 2 * Real.pi) = g t) {p : ℕ} (hp : 0 < p) :
    trapezoidalSum g (2 * p) =
      halfTrapezoidalSum g p + (halfTrapezoidalSum g p).map star := by
  have hp_ne : ((2 * p : ℕ) : ℝ) ≠ 0 := by positivity
  have h2pi0 : g (2 * Real.pi) = g 0 := by simpa using hper 0
  have h0_self : ∀ i j : n, star (g 0 i j) = g 0 i j := by
    intro i j
    have h := congr_fun (congr_fun (hsymm 0) i) j
    simpa [h2pi0] using h.symm
  have hpi_self : ∀ i j : n, star (g Real.pi i j) = g Real.pi i j := by
    intro i j
    have h := congr_fun (congr_fun (hsymm Real.pi) i) j
    have h2pi : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [h2pi] at h
    simpa using h.symm
  let u : ℕ → Matrix n n ℂ := fun k ↦ g (2 * Real.pi * (k : ℝ) / ((2 * p : ℕ) : ℝ))
  have hu0 : u 0 = g 0 := by simp [u]
  have hup : u p = g Real.pi := by
    dsimp only [u]
    congr 1
    push_cast
    field_simp [hp_ne]
  have hu_refl : ∀ k ∈ Finset.Ico 1 p, ∀ i j : n,
      star (u k i j) = u (2 * p - k) i j := by
    intro k hk i j
    have hk_le : k ≤ 2 * p := by
      have := (Finset.mem_Ico.mp hk).2
      omega
    have h := congr_fun (congr_fun (hsymm (2 * Real.pi * (k : ℝ) / ((2 * p : ℕ) : ℝ))) i) j
    simp only [Matrix.map_apply] at h
    dsimp only [u]
    rw [← h]
    congr 2
    rw [Nat.cast_sub hk_le]
    push_cast
    field_simp [hp_ne]
  rw [trapezoidalSum_eq_sum_zero_indexed hper (by omega)]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, halfTrapezoidalSum_apply,
    Matrix.sum_apply, smul_eq_mul, map_mul, map_add, map_sum, Complex.star_def,
    Complex.conj_ofReal, map_ofNat]
  simp only [Complex.star_def] at h0_self hpi_self hu_refl
  change ((2 * Real.pi / ((2 * p : ℕ) : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.range (2 * p), u k i j =
    ((Real.pi / ((2 * p : ℕ) : ℝ) : ℝ) : ℂ) *
      (g 0 i j + g Real.pi i j + (2 : ℂ) * ∑ k ∈ Finset.Ico 1 p, u k i j) +
    ((Real.pi / ((2 * p : ℕ) : ℝ) : ℝ) : ℂ) *
      ((starRingEnd ℂ) (g 0 i j) + (starRingEnd ℂ) (g Real.pi i j) +
        (2 : ℂ) * ∑ k ∈ Finset.Ico 1 p, (starRingEnd ℂ) (u k i j))
  rw [h0_self i j, hpi_self i j]
  have hsum_refl : (∑ k ∈ Finset.Ico 1 p, (starRingEnd ℂ) (u k i j)) =
      ∑ k ∈ Finset.Ico (p + 1) (2 * p), u k i j := by
    rw [Finset.sum_congr rfl fun k hk ↦ hu_refl k hk i j]
    refine Finset.sum_bij (fun k _ ↦ 2 * p - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h_eq
      have h1 := (Finset.mem_Ico.mp hk₁).2
      have h2 := (Finset.mem_Ico.mp hk₂).2
      omega
    · intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨hrp, hr2p⟩
      refine ⟨2 * p - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hsum_refl]
  have hsum_split : (∑ k ∈ Finset.range (2 * p), u k i j) =
      u 0 i j + (∑ k ∈ Finset.Ico 1 p, u k i j) + u p i j +
        ∑ k ∈ Finset.Ico (p + 1) (2 * p), u k i j := by
    have h01 : Finset.range (2 * p) = insert 0 (Finset.Ico 1 (2 * p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h12 : ∑ k ∈ Finset.Ico 1 (2 * p), u k i j =
        (∑ k ∈ Finset.Ico 1 p, u k i j) + ∑ k ∈ Finset.Ico p (2 * p), u k i j :=
      (Finset.sum_Ico_consecutive (fun k ↦ u k i j) hp (by omega)).symm
    have h23 : Finset.Ico p (2 * p) = insert p (Finset.Ico (p + 1) (2 * p)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [h01, Finset.sum_insert (by simp), h12, h23, Finset.sum_insert (by simp)]
    ring
  rw [hsum_split, hu0, hup]
  have hpref : ((2 * Real.pi / ((2 * p : ℕ) : ℝ) : ℝ) : ℂ) =
      ((Real.pi / ((2 * p : ℕ) : ℝ) : ℝ) : ℂ) * (2 : ℂ) := by
    norm_cast
    ring
  rw [hpref]
  ring

/-- $2\pi$-periodicity of `cauchyIntegrand`. -/
theorem cauchyIntegrand_periodic {n : ℕ} (α β : ℝ) (z₀ : ℂ) (r : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    cauchyIntegrand α β z₀ r T (t + 2 * Real.pi) = cauchyIntegrand α β z₀ r T t := by
  have hexp : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [cauchyIntegrand_def, hexp]

private lemma star_mittagLeffler_ofReal {α : ℝ} (hα : 0 < α) (β : ℝ) (z : ℂ) :
    star (Complex.mittagLeffler (α : ℂ) (β : ℂ) z) =
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (star z) := by
  rw [Complex.mittagLeffler_def, Complex.mittagLeffler_def]
  have hα_re : 0 < (α : ℂ).re := by simpa using hα
  have hnorm : Summable fun k : ℕ ↦ ‖z ^ k / Complex.Gamma ((α : ℂ) * k + (β : ℂ))‖ := by
    simpa [norm_div, norm_pow] using
      Complex.summable_pow_div_norm_Gamma hα_re (β : ℂ) (norm_nonneg z)
  have hsum : Summable fun k : ℕ ↦ z ^ k / Complex.Gamma ((α : ℂ) * k + (β : ℂ)) :=
    hnorm.of_norm
  have hcomp : (star ∘ fun s : Finset ℕ ↦
      ∑ b ∈ s, z ^ b / Complex.Gamma ((α : ℂ) * b + (β : ℂ))) =
      fun s : Finset ℕ ↦ ∑ b ∈ s, star (z ^ b / Complex.Gamma ((α : ℂ) * b + (β : ℂ))) :=
    funext fun s ↦ map_sum (starRingEnd ℂ) _ s
  have hstar : HasSum (fun k : ℕ ↦ star (z ^ k / Complex.Gamma ((α : ℂ) * k + (β : ℂ))))
      (star (∑' k : ℕ, z ^ k / Complex.Gamma ((α : ℂ) * k + (β : ℂ)))) := by
    rw [HasSum, ← hcomp]
    exact continuous_star.continuousAt.tendsto.comp hsum.hasSum
  rw [← hstar.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have harg : (α : ℂ) * (k : ℂ) + (β : ℂ) = ((α * (k : ℝ) + β : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Complex.star_def, map_div₀, map_pow, harg, Complex.Gamma_ofReal, Complex.conj_ofReal]

private lemma matrix_map_star_inv {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (M⁻¹).map star = (M.map star)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def]
  ext i j
  have hupd : (M.map (starRingEnd ℂ)).updateRow j (Pi.single i 1) =
      (M.updateRow j (Pi.single i 1)).map (starRingEnd ℂ) := by
    ext a b
    by_cases ha : a = j
    · subst ha
      by_cases hb : b = i <;> simp [Matrix.updateRow_apply, hb]
    · simp [Matrix.updateRow_apply, ha]
  simp [Matrix.adjugate_apply, hupd, RingHom.map_det, Ring.inverse_eq_inv']

/-- **Conjugate symmetry of the Cauchy integrand for real matrices**: when $T \in \mathbb{R}^{n
\times n}$, $z_0 \in \mathbb{R}$, $r \in \mathbb{R}$, and $\alpha > 0$, the Cauchy integrand
satisfies $g(2\pi - t) = \overline{g(t)}$ for all $t \in \mathbb{R}$. -/
theorem real_cauchyIntegrand_conj_symm {n : ℕ}
    {α : ℝ} (hα : 0 < α) (β z₀ r : ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    cauchyIntegrand α β (z₀ : ℂ) r (T.map Complex.ofReal) (2 * Real.pi - t) =
      (cauchyIntegrand α β (z₀ : ℂ) r (T.map Complex.ofReal) t).map star := by
  have hexp : Complex.exp (((2 * Real.pi - t : ℝ) : ℂ) * Complex.I) =
      star (Complex.exp ((t : ℂ) * Complex.I)) := by
    have h1 : (((2 * Real.pi - t : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I - (t : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg,
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  have hz : (z₀ : ℂ) + (r : ℂ) * Complex.exp (((2 * Real.pi - t : ℝ) : ℂ) * Complex.I) =
      star ((z₀ : ℂ) + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [hexp]
    simp [Complex.conj_ofReal]
  have hmat : (((z₀ : ℂ) + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) •
      (1 : Matrix (Fin n) (Fin n) ℂ) - T.map Complex.ofReal).map star =
      (star ((z₀ : ℂ) + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) •
        (1 : Matrix (Fin n) (Fin n) ℂ) - T.map Complex.ofReal := by
    ext i j
    simp [Matrix.one_apply, apply_ite]
  rw [cauchyIntegrand_def, cauchyIntegrand_def]
  have hinv := matrix_map_star_inv
    (((z₀ : ℂ) + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) •
      (1 : Matrix (Fin n) (Fin n) ℂ) - T.map Complex.ofReal)
  rw [hmat] at hinv
  ext i j
  have hinv_ij := congr_fun (congr_fun hinv i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hinv_ij ⊢
  rw [hz, ← hinv_ij]
  simp [Complex.conj_ofReal, ← hexp, star_mittagLeffler_ofReal hα β]

private lemma single_trapezoid_frobenius_error_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {g g' g'' : ℝ → E} {a b M₁ : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t)
    (hcont : ContinuousOn g'' (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, ‖g'' t‖ ≤ M₁) :
    ‖((b - a) / 2 : ℝ) • (g a + g b) - ∫ t in a..b, g t‖ ≤ (b - a) ^ 3 * M₁ / 12 := by
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht ↦
    (hderiv t ht).1.continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.Icc a b) := fun t ht ↦
    (hderiv t ht).2.continuousAt.continuousWithinAt
  let err : ℝ → E := fun t ↦ ((t - a) / 2 : ℝ) • (g a + g t) - ∫ x in a..t, g x
  let derr : ℝ → E := fun t ↦
    (1 / 2 : ℝ) • (g a + g t) + ((t - a) / 2 : ℝ) • g' t - g t
  let dderr : ℝ → E := fun t ↦ ((t - a) / 2 : ℝ) • g'' t
  have herr_deriv : ∀ y ∈ Set.Ioo a b, HasDerivAt err (derr y) y := by
    intro y hy
    have hy_icc : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) / 2) (1 / 2 : ℝ) y :=
      ((hasDerivAt_id y).sub_const a).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ g a + g t) (g' y) y :=
      (hderiv y hy_icc).1.const_add (g a)
    have h3 : HasDerivAt (fun t : ℝ ↦ ((t - a) / 2 : ℝ) • (g a + g t))
        ((1 / 2 : ℝ) • (g a + g y) + ((y - a) / 2 : ℝ) • g' y) y :=
      (h1.smul h2).congr_deriv (by module)
    have hcont_y : ContinuousAt g y := hg_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)
    have h4 : HasDerivAt (fun t : ℝ ↦ ∫ x in a..t, g x) (g y) y :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (Set.Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hg_cont.mono Set.Ioo_subset_Icc_self) y hy)
        hcont_y
    exact h3.sub h4
  have hderr_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt derr (dderr y) y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) • (g a + g t)) ((1 / 2 : ℝ) • g' y) y :=
      ((hderiv y hy).1.const_add (g a)).const_smul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ ((t - a) / 2 : ℝ) • g' t)
        ((1 / 2 : ℝ) • g' y + ((y - a) / 2 : ℝ) • g'' y) y :=
      ((((hasDerivAt_id y).sub_const a).div_const 2).smul (hderiv y hy).2).congr_deriv
        (by simp only [id]; module)
    exact ((h1.add h2).sub (hderiv y hy).1).congr_deriv (by dsimp only [dderr]; module)
  have hderr0 : derr a = 0 := by
    dsimp only [derr]
    rw [sub_self, zero_div, zero_smul, add_zero, ← two_smul ℝ, smul_smul]
    norm_num
  have herr0 : err a = 0 := by
    simp [err]
  have hderr_cont : ContinuousOn derr (Set.Icc a b) := by
    refine (((continuousOn_const.add hg_cont).const_smul (1 / 2 : ℝ)).add ?_).sub hg_cont
    exact ((continuousOn_id.sub continuousOn_const).div_const 2).smul hg'_cont
  have herr_cont : ContinuousOn err (Set.Icc a b) := by
    refine (((continuousOn_id.sub continuousOn_const).div_const 2).smul
      (continuousOn_const.add hg_cont)).sub ?_
    exact (intervalIntegral.continuousOn_primitive_interval'
      (hg_cont.intervalIntegrable_of_Icc hab.le) Set.left_mem_uIcc).mono
      (by rw [Set.uIcc_of_le hab.le])
  have hdderr_cont : ContinuousOn dderr (Set.Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).div_const 2).smul hcont
  have hderr_eq : ∀ t ∈ Set.Icc a b, derr t = ∫ x in a..t, dderr x := by
    intro t ht
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hderr_deriv x (hsub (Set.uIcc_of_le ht.1 ▸ hx)))
      ((hdderr_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
    rw [hftc, hderr0, sub_zero]
  have herr_eq : err b = ∫ t in a..b, derr t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hab.le herr_cont herr_deriv (hderr_cont.intervalIntegrable_of_Icc hab.le)
    rw [hftc, herr0, sub_zero]
  have hderr_bound : ∀ t ∈ Set.Icc a b, ‖derr t‖ ≤ (M₁ / 4) * (t - a) ^ 2 := by
    intro t ht
    rw [hderr_eq t ht]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (M₁ / 2) * (x - a)) MeasureTheory.volume a t :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a t
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Filter.Eventually.of_forall fun x hx ↦ by
        have hx_icc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.trans ht.2⟩
        have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1.le
        calc ‖dderr x‖ = ‖((x - a) / 2 : ℝ)‖ * ‖g'' x‖ := norm_smul _ _
          _ = ((x - a) / 2) * ‖g'' x‖ := by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          _ ≤ ((x - a) / 2) * M₁ := mul_le_mul_of_nonneg_left (hbound x hx_icc) (by positivity)
          _ = (M₁ / 2) * (x - a) := by ring)
      hint1
    have heval : (∫ x in a..t, (M₁ / 2) * (x - a)) = (M₁ / 4) * (t - a) ^ 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ by
          convert (((hasDerivAt_id x).sub_const a).pow 2).const_mul (M₁ / 4) using 1
          simp only [id, mul_one, Nat.cast_ofNat]
          ring)
        hint1
      rw [hftc]
      simp only [id, Pi.pow_apply]
      ring
    exact hle.trans_eq heval
  change ‖err b‖ ≤ (b - a) ^ 3 * M₁ / 12
  rw [herr_eq]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (M₁ / 4) * (t - a) ^ 2) MeasureTheory.volume a b :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable a b
  have hle2 := intervalIntegral.norm_integral_le_of_norm_le hab.le
    (Filter.Eventually.of_forall fun t ht ↦ hderr_bound t (Set.Ioc_subset_Icc_self ht)) hint2
  have heval2 : (∫ t in a..b, (M₁ / 4) * (t - a) ^ 2) = (b - a) ^ 3 * M₁ / 12 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by
        convert (((hasDerivAt_id t).sub_const a).pow 3).const_mul (M₁ / 12) using 1
        simp only [id, mul_one, Nat.cast_ofNat]
        ring)
      hint2
    rw [hftc]
    simp only [id, Pi.pow_apply]
    ring
  exact hle2.trans_eq heval2

/-- **$O(m^{-2})$ Frobenius error bound for the composite trapezoidal rule**: for $m > 0$, a
$2\pi$-periodic $C^2$ matrix-valued function $g : [0, 2\pi] \to \mathbb{C}^{n \times n}$ with
$\|g''(t)\|_F \le M_1$ on $[0, 2\pi]$ satisfies
$$\left\|\int_0^{2\pi} g(t)\,dt - \mathcal{T}_m(g)\right\|_F \le \frac{8\pi^3}{12 m^2} M_1.$$ -/
theorem frobenius_norm_integral_sub_trapezoidalSum_le {n : Type*} [Fintype n]
    {m : ℕ} (hm : 0 < m)
    {g g' g'' : ℝ → Matrix n n ℂ} (hper : g (2 * Real.pi) = g 0)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t)
    (hcont : ContinuousOn g'' (Set.Icc (0 : ℝ) (2 * Real.pi)))
    {M₁ : ℝ} (hbound : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖g'' t‖ ≤ M₁) :
    ‖(∫ t in (0 : ℝ)..(2 * Real.pi), g t) - trapezoidalSum g m‖ ≤
      8 * Real.pi ^ 3 / (12 * (m : ℝ) ^ 2) * M₁ := by
  let h : ℝ := 2 * Real.pi / (m : ℝ)
  let tk : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hh_pos : 0 < h := by
    have : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    exact div_pos (by positivity) this
  have htk0 : tk 0 = 0 := by simp [tk]
  have htkm : tk m = 2 * Real.pi := by
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    dsimp only [tk, h]
    field_simp [hm_ne]
  have hstep_eq : ∀ k : ℕ, tk (k + 1) - tk k = h := by
    intro k
    dsimp only [tk]
    push_cast
    ring
  have hsub_Icc : ∀ k ≤ m, tk k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro k hk
    refine ⟨?_, ?_⟩
    · dsimp only [tk]
      positivity
    · rw [← htkm]
      dsimp only [tk]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) := fun t ht ↦
    (hderiv t ht).1.continuousAt.continuousWithinAt
  have hint_split : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
      ∑ k ∈ Finset.range m, ∫ t in tk k..tk (k + 1), g t := by
    rw [← htk0, ← htkm]
    symm
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk_lt ↦ ?_
    have hle : tk k ≤ tk (k + 1) := by
      rw [← sub_nonneg, hstep_eq]
      exact hh_pos.le
    exact (hg_cont.mono (Set.Icc_subset_Icc (hsub_Icc k hk_lt.le).1
      (hsub_Icc (k + 1) hk_lt).2)).intervalIntegrable_of_Icc hle
  have htrap_split : trapezoidalSum g m =
      ∑ k ∈ Finset.range m, ((tk (k + 1) - tk k) / 2 : ℝ) • (g (tk k) + g (tk (k + 1))) := by
    have htele : ∑ k ∈ Finset.range m, (g (tk k) + g (tk (k + 1))) =
        (2 : ℂ) • ∑ k ∈ Finset.range m, g (tk (k + 1)) := by
      rw [Finset.sum_add_distrib]
      have hshift : ∑ k ∈ Finset.range m, g (tk k) = ∑ k ∈ Finset.range m, g (tk (k + 1)) := by
        obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        rw [Finset.sum_range_succ', Finset.sum_range_succ, htk0, htkm, hper, add_comm]
      rw [hshift, two_smul]
    have hpref : ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) =
        ((h / 2 : ℝ) : ℂ) * (2 : ℂ) := by
      dsimp only [h]
      norm_cast
      ring
    have hnode : ∀ k : ℕ, 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (m : ℝ) = tk (k + 1) := by
      intro k
      dsimp only [tk, h]
      ring
    simp_rw [hstep_eq, ← Finset.smul_sum, htele, trapezoidalSum_def, hnode, hpref, mul_smul]
    rfl
  rw [hint_split, htrap_split, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range m,
        ((∫ t in tk k..tk (k + 1), g t) -
          ((tk (k + 1) - tk k) / 2 : ℝ) • (g (tk k) + g (tk (k + 1))))‖
      ≤ ∑ k ∈ Finset.range m,
          ‖(∫ t in tk k..tk (k + 1), g t) -
            ((tk (k + 1) - tk k) / 2 : ℝ) • (g (tk k) + g (tk (k + 1)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range m, h ^ 3 * M₁ / 12 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hlt : tk k < tk (k + 1) := by
          rw [← sub_pos, hstep_eq]
          exact hh_pos
        have hsub : Set.Icc (tk k) (tk (k + 1)) ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          Set.Icc_subset_Icc (hsub_Icc k hk_lt.le).1 (hsub_Icc (k + 1) hk_lt).2
        rw [norm_sub_rev, ← hstep_eq k]
        exact single_trapezoid_frobenius_error_le hlt
          (fun t ht ↦ hderiv t (hsub ht)) (hcont.mono hsub) (fun t ht ↦ hbound t (hsub ht))
    _ = (m : ℝ) * (h ^ 3 * M₁ / 12) := by simp
    _ = 8 * Real.pi ^ 3 / (12 * (m : ℝ) ^ 2) * M₁ := by
        have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
        dsimp only [h]
        field_simp [hm_ne]
        ring

end TrapezoidalRule

section AlgorithmAndExperiments

/-- Unitary Schur reconstruction $U F U^\ast$ from a unitary matrix $U \in U(n)$ and an upper-
triangular function evaluation $F = E_{\alpha,\beta}(T)$. -/
@[expose] def schurReconstruct {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (F : Matrix n n ℂ) : Matrix n n ℂ :=
  (U : Matrix n n ℂ) * F * (U : Matrix n n ℂ)ᴴ

/-- Definitional unfolding of `schurReconstruct`. -/
theorem schurReconstruct_def {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (F : Matrix n n ℂ) :
    schurReconstruct U F = (U : Matrix n n ℂ) * F * (U : Matrix n n ℂ)ᴴ :=
  rfl

/-- Entrywise evaluation of `schurReconstruct`. -/
@[simp]
theorem schurReconstruct_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (F : Matrix n n ℂ) (i j : n) :
    schurReconstruct U F i j = ((U : Matrix n n ℂ) * F * (U : Matrix n n ℂ)ᴴ) i j :=
  rfl

/-- **Exactness of Schur-Parlett reconstruction**: if $A = U T U^\ast$ with $U \in U(n)$ and
$\alpha > 0$, then $U E_{\alpha,\beta}(T) U^\ast = E_{\alpha,\beta}(A)$. -/
theorem schurReconstruct_exact {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (β : ℝ) {U : Matrix.unitaryGroup n ℂ} {A T : Matrix n n ℂ}
    (hA : A = (U : Matrix n n ℂ) * T * (U : Matrix n n ℂ)ᴴ) :
    schurReconstruct U (matrixMittagLeffler α β T) = matrixMittagLeffler α β A := by
  rw [schurReconstruct_def, hA, matrixMittagLeffler_conj_unitary hα β U T]

/-- Standard Frobenius relative error
$\mathrm{rel\text{-}err} = \|E_{\alpha,\beta}(A) - \widetilde{E}_{\alpha,\beta}(A)\|_F /
\|E_{\alpha,\beta}(A)\|_F$. -/
@[expose] def standardRelErr {n : Type*} [Fintype n] (exact approx : Matrix n n ℂ) : ℝ :=
  ‖exact - approx‖ / ‖exact‖

/-- Definitional unfolding of `standardRelErr`. -/
theorem standardRelErr_def {n : Type*} [Fintype n] (exact approx : Matrix n n ℂ) :
    standardRelErr exact approx = ‖exact - approx‖ / ‖exact‖ :=
  rfl

/-- Garrappa-Popolizio shifted relative error
$\mathrm{err\text{-}GP} = \|E_{\alpha,\beta}(A) - \widetilde{E}_{\alpha,\beta}(A)\|_F /
(\|E_{\alpha,\beta}(A)\|_F + 1)$. -/
@[expose] def gpRelErr {n : Type*} [Fintype n] (exact approx : Matrix n n ℂ) : ℝ :=
  ‖exact - approx‖ / (‖exact‖ + 1)

/-- Definitional unfolding of `gpRelErr`. -/
theorem gpRelErr_def {n : Type*} [Fintype n] (exact approx : Matrix n n ℂ) :
    gpRelErr exact approx = ‖exact - approx‖ / (‖exact‖ + 1) :=
  rfl

/-- For every nonzero exact matrix $E_{\alpha,\beta}(A) \neq 0$, the shifted metric
$\mathrm{err\text{-}GP}$ underestimates the standard relative error $\mathrm{rel\text{-}err}$:
$\mathrm{err\text{-}GP} \le \mathrm{rel\text{-}err}$. -/
theorem gpRelErr_le_standardRelErr {n : Type*} [Fintype n]
    {exact : Matrix n n ℂ} (hexact : exact ≠ 0) (approx : Matrix n n ℂ) :
    gpRelErr exact approx ≤ standardRelErr exact approx := by
  rw [gpRelErr_def, standardRelErr_def]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hexact) (by linarith)

/-- Prescribed 40 eigenvalues of benchmark matrix $A_1$:
$\pm 1.0(5),\ \pm 1.0001(4),\ \pm 1.001(4),\ \pm 1.01(4),\ \pm 1.1(3)$. -/
def table1EigA₁ : List ℂ :=
  List.replicate 5 (1 : ℂ) ++ List.replicate 5 (-1 : ℂ) ++
  List.replicate 4 (1.0001 : ℂ) ++ List.replicate 4 (-1.0001 : ℂ) ++
  List.replicate 4 (1.001 : ℂ) ++ List.replicate 4 (-1.001 : ℂ) ++
  List.replicate 4 (1.01 : ℂ) ++ List.replicate 4 (-1.01 : ℂ) ++
  List.replicate 3 (1.1 : ℂ) ++ List.replicate 3 (-1.1 : ℂ)

/-- Prescribed 40 eigenvalues of benchmark matrix $A_2$:
$\pm 1.0(8),\ 2(8),\ -5(8),\ -10(8)$. -/
def table1EigA₂ : List ℂ :=
  List.replicate 8 (1 : ℂ) ++ List.replicate 8 (-1 : ℂ) ++
  List.replicate 8 (2 : ℂ) ++ List.replicate 8 (-5 : ℂ) ++
  List.replicate 8 (-10 : ℂ)

/-- Prescribed 40 eigenvalues of benchmark matrix $A_3$:
$-1(2),\ -5(2),\ 1 \pm 10i(6),\ -4 \pm 1.5i(6),\ \pm 5i(6)$. -/
def table1EigA₃ : List ℂ :=
  List.replicate 2 (-1 : ℂ) ++ List.replicate 2 (-5 : ℂ) ++
  List.replicate 6 (1 + 10 * Complex.I) ++ List.replicate 6 (1 - 10 * Complex.I) ++
  List.replicate 6 (-4 + 1.5 * Complex.I) ++ List.replicate 6 (-4 - 1.5 * Complex.I) ++
  List.replicate 6 (5 * Complex.I) ++ List.replicate 6 (-5 * Complex.I)

/-- Prescribed 40 eigenvalues of benchmark matrix $A_4$:
$1(4),\ 1.0001(4),\ 1.001(4),\ 1 \pm 10i(7),\ -4 \pm 1.5i(7)$. -/
def table1EigA₄ : List ℂ :=
  List.replicate 4 (1 : ℂ) ++ List.replicate 4 (1.0001 : ℂ) ++
  List.replicate 4 (1.001 : ℂ) ++
  List.replicate 7 (1 + 10 * Complex.I) ++ List.replicate 7 (1 - 10 * Complex.I) ++
  List.replicate 7 (-4 + 1.5 * Complex.I) ++ List.replicate 7 (-4 - 1.5 * Complex.I)

/-- Benchmark matrix $A_1$ has order 40. -/
theorem table1EigA₁_length : table1EigA₁.length = 40 := by decide

/-- Benchmark matrix $A_2$ has order 40. -/
theorem table1EigA₂_length : table1EigA₂.length = 40 := by decide

/-- Benchmark matrix $A_3$ has order 40. -/
theorem table1EigA₃_length : table1EigA₃.length = 40 := by decide

/-- Benchmark matrix $A_4$ has order 40. -/
theorem table1EigA₄_length : table1EigA₄.length = 40 := by decide

end AlgorithmAndExperiments

end Papers.arxiv_2310_01896
