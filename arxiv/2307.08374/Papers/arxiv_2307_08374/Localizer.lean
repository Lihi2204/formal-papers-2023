module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Wong, Terry A. Loring, Alexander
   Cerjan, "Probing topology in nonlinear topological materials using numerical $K$-theory",
   arXiv:2307.08374 (v1), https://arxiv.org/abs/2307.08374v1, DOI:
   https://doi.org/10.1103/PhysRevB.108.195142. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nonlinear Spectral Localizer and Local Chern Marker

This module formalizes the $d$-dimensional nonlinear spectral localizer, its localizer gap
(smallest singular value), the $2$-dimensional Pauli-matrix specialization, and the local Chern
marker.

## Main declarations

* `Papers.arxiv_2307_08374.IsCliffordMatrices`: finite family of anticommuting Hermitian
  involutory matrices forming a Clifford representation.
* `Papers.arxiv_2307_08374.spectralLocalizer`: $d$-dimensional spectral localizer
  $L_{\lambda}(X_1, \dots, X_d, H)$.
* `Papers.arxiv_2307_08374.isHermitian_spectralLocalizer`: Hermiticity of the spectral localizer
  when the position matrices, Hamiltonian, and Clifford generators are Hermitian.
* `Papers.arxiv_2307_08374.localizerGap`: localizer gap $\mu^C_{\lambda}$ defined as the
  minimum absolute eigenvalue of $L_{\lambda}$.
* `Papers.arxiv_2307_08374.chernLocalizer2D`: explicit $2 \times 2$ block spectral localizer
  for $2$-dimensional class A systems.
* `Papers.arxiv_2307_08374.chernLocalizer2D_eq_reindex_spectralLocalizer`: identification of the
  $2$-dimensional block localizer with the $d = 2$ Clifford localizer built from the Pauli
  matrices.
* `Papers.arxiv_2307_08374.tightBindingPositionMatrix`: diagonal tight-binding position
  operator $X_j = \mathrm{diag}(x_j^{(n)})$.
* `Papers.arxiv_2307_08374.chernLocalizerGap2D`: $2$-dimensional localizer gap
  $\mu^C_{(x,y,E)}(X, Y, H)$.
* `Papers.arxiv_2307_08374.localChernNumber`: local Chern marker
  $C^L_{(x,y,E)} = \frac{1}{2} \mathrm{sig}(L_{(x,y,E)})$, together with integrality when the
  localizer gap is positive.
* `Papers.arxiv_2307_08374.IsTopologicalNonlinearMode2D`: nonlinear eigenmode creating a change
  in the local Chern marker at its nonlinear eigenenergy relative to the unoccupied Hamiltonian.

## Source correspondence

* `manuscript_v0.tex`, `eq:dLoc` and Eq. (3) (lines 281–302),
  `eq:localizer_gap` (lines 317–322), `eq:localizer` (lines 337–350), `eq:local_chern_nb`
  (lines 354–359), lines 443–446, `arXiv:2307.08374v1`.

## Formalization Notes

* None in this module; see `README.md#formalization-notes` for global errata notes.
-/

@[expose] public section

open Matrix Complex
open scoped Kronecker

namespace Papers.arxiv_2307_08374

/-- A family `Γ : Fin k → Matrix m m ℂ` forms a `k`-dimensional Clifford matrix representation if
each `Γ j` is Hermitian, squares to the identity, and anticommutes with `Γ l` for `j ≠ l`. -/
structure IsCliffordMatrices {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (Γ : Fin k → Matrix m m ℂ) : Prop where
  isHermitian : ∀ j, (Γ j).IsHermitian
  mul_self : ∀ j, Γ j * Γ j = 1
  anticomm : ∀ j l, j ≠ l → Γ j * Γ l = -(Γ l * Γ j)

/-- The `d`-dimensional spectral localizer
`L_{(x, E)}(X, H) = ∑ j, κ (X j - x j I) ⊗ Γ j + (H - E I) ⊗ Γ d`
evaluated at spatial probe coordinates `x : Fin d → ℝ` and probe energy `E : ℝ` with scaling
parameter `κ : ℝ`. -/
def spectralLocalizer {ι m : Type*} [DecidableEq ι]
    {d : ℕ} (κ : ℝ) (X : Fin d → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (Γ : Fin (d + 1) → Matrix m m ℂ) (x : Fin d → ℝ) (E : ℝ) :
    Matrix (ι × m) (ι × m) ℂ :=
  (∑ j : Fin d, ((κ : ℂ) • (X j - (x j : ℂ) • (1 : Matrix ι ι ℂ))) ⊗ₖ Γ j.castSucc) +
    (H - (E : ℂ) • (1 : Matrix ι ι ℂ)) ⊗ₖ Γ (Fin.last d)

/-- Unfolding lemma for `spectralLocalizer`. -/
theorem spectralLocalizer_def {ι m : Type*} [DecidableEq ι] {d : ℕ} (κ : ℝ)
    (X : Fin d → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (Γ : Fin (d + 1) → Matrix m m ℂ) (x : Fin d → ℝ) (E : ℝ) :
    spectralLocalizer κ X H Γ x E =
      (∑ j : Fin d, ((κ : ℂ) • (X j - (x j : ℂ) • (1 : Matrix ι ι ℂ))) ⊗ₖ Γ j.castSucc) +
        (H - (E : ℂ) • (1 : Matrix ι ι ℂ)) ⊗ₖ Γ (Fin.last d) :=
  rfl

/-- Evaluating `spectralLocalizer` at a nonlinear Hamiltonian `H_NL ψ`. -/
def nonlinearSpectralLocalizer {ι m : Type*} [DecidableEq ι] {d : ℕ} (κ : ℝ)
    (X : Fin d → Matrix ι ι ℂ) (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (ψ : ι → ℂ)
    (Γ : Fin (d + 1) → Matrix m m ℂ) (x : Fin d → ℝ) (E : ℝ) :
    Matrix (ι × m) (ι × m) ℂ :=
  spectralLocalizer κ X (H_NL ψ) Γ x E

/-- Unfolding lemma for `nonlinearSpectralLocalizer`. -/
@[simp]
theorem nonlinearSpectralLocalizer_eq {ι m : Type*} [DecidableEq ι] {d : ℕ} (κ : ℝ)
    (X : Fin d → Matrix ι ι ℂ) (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (ψ : ι → ℂ)
    (Γ : Fin (d + 1) → Matrix m m ℂ) (x : Fin d → ℝ) (E : ℝ) :
    nonlinearSpectralLocalizer κ X H_NL ψ Γ x E =
      spectralLocalizer κ X (H_NL ψ) Γ x E :=
  rfl

private theorem isHermitian_kronecker_of_isHermitian {ι m : Type*}
    {A : Matrix ι ι ℂ} {B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [conjTranspose_apply, kroneckerMap_apply, star_mul']
  have h1 : star (A i₂ i₁) = A i₁ i₂ := congrFun₂ hA i₁ i₂
  have h2 : star (B j₂ j₁) = B j₁ j₂ := congrFun₂ hB j₁ j₂
  rw [h1, h2, mul_comm]

private theorem isHermitian_real_smul {ι : Type*} (c : ℝ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply]
  change star ((c : ℂ) * A j i) = (c : ℂ) * A i j
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have h1 : star (A j i) = A i j := congrFun₂ hA i j
  exact congrArg ((c : ℂ) * ·) h1

private theorem isHermitian_sum_finset {α ι : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The spectral localizer `L_{(x, E)}(X, H)` is Hermitian whenever the position matrices `X j`,
the Hamiltonian `H`, and the Clifford matrices `Γ j` are Hermitian. -/
theorem isHermitian_spectralLocalizer {ι m : Type*} [DecidableEq ι] [Fintype m]
    [DecidableEq m] {d : ℕ} (κ : ℝ) {X : Fin d → Matrix ι ι ℂ} {H : Matrix ι ι ℂ}
    {Γ : Fin (d + 1) → Matrix m m ℂ} (hX : ∀ j, (X j).IsHermitian) (hH : H.IsHermitian)
    (hΓ : IsCliffordMatrices Γ) (x : Fin d → ℝ) (E : ℝ) :
    (spectralLocalizer κ X H Γ x E).IsHermitian := by
  unfold spectralLocalizer
  refine IsHermitian.add ?_ ?_
  · refine isHermitian_sum_finset Finset.univ _ fun j _ ↦ ?_
    refine isHermitian_kronecker_of_isHermitian ?_ (hΓ.isHermitian j.castSucc)
    exact isHermitian_real_smul κ ((hX j).sub (isHermitian_real_smul (x j) isHermitian_one))
  · refine isHermitian_kronecker_of_isHermitian ?_ (hΓ.isHermitian (Fin.last d))
    exact hH.sub (isHermitian_real_smul E isHermitian_one)

/-- Varying only the Hamiltonian `H` in `spectralLocalizer` isolates
`(H₁ - H₂) ⊗ Γ (Fin.last d)`. -/
theorem spectralLocalizer_sub_hamiltonian {ι m : Type*} [DecidableEq ι]
    {d : ℕ} (κ : ℝ) (X : Fin d → Matrix ι ι ℂ) (H₁ H₂ : Matrix ι ι ℂ)
    (Γ : Fin (d + 1) → Matrix m m ℂ) (x : Fin d → ℝ) (E : ℝ) :
    spectralLocalizer κ X H₁ Γ x E - spectralLocalizer κ X H₂ Γ x E =
      (H₁ - H₂) ⊗ₖ Γ (Fin.last d) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [spectralLocalizer_def, kroneckerMap_apply]
  ring

/-- The minimum absolute eigenvalue (smallest singular value) of a Hermitian matrix on a nonempty
finite index type. -/
noncomputable def minAbsEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |hM.eigenvalues i|)

/-- Unfolding lemma for `minAbsEigenvalue`. -/
theorem minAbsEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    minAbsEigenvalue hM = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |hM.eigenvalues i|) :=
  rfl

/-- `minAbsEigenvalue` is always nonnegative. -/
theorem minAbsEigenvalue_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    0 ≤ minAbsEigenvalue hM := by
  rw [minAbsEigenvalue_def, Finset.le_inf'_iff]
  intro i _
  exact abs_nonneg _

/-- Every eigenvalue of a Hermitian matrix has absolute value at least `minAbsEigenvalue`. -/
theorem minAbsEigenvalue_le_abs_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (i : n) :
    minAbsEigenvalue hM ≤ |hM.eigenvalues i| :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- `minAbsEigenvalue` vanishes if and only if zero is an eigenvalue. -/
theorem minAbsEigenvalue_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    minAbsEigenvalue hM = 0 ↔ ∃ i, hM.eigenvalues i = 0 := by
  constructor
  · intro h0
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ |hM.eigenvalues i|)
    rw [← minAbsEigenvalue_def, h0] at hi
    exact ⟨i, abs_eq_zero.mp hi.symm⟩
  · rintro ⟨i, hi⟩
    apply le_antisymm _ (minAbsEigenvalue_nonneg hM)
    calc minAbsEigenvalue hM ≤ |hM.eigenvalues i| := minAbsEigenvalue_le_abs_eigenvalues hM i
      _ = 0 := by rw [hi, abs_zero]

/-- The Clifford localizer gap `μ^C_λ(X, H) = min |σ(L_λ(X, H))|` for a Hermitian spectral
localizer. -/
noncomputable def localizerGap {ι m : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype m] [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ) {X : Fin d → Matrix ι ι ℂ}
    {H : Matrix ι ι ℂ} {Γ : Fin (d + 1) → Matrix m m ℂ} (hX : ∀ j, (X j).IsHermitian)
    (hH : H.IsHermitian) (hΓ : IsCliffordMatrices Γ) (x : Fin d → ℝ) (E : ℝ) : ℝ :=
  minAbsEigenvalue (isHermitian_spectralLocalizer κ hX hH hΓ x E)

/-- Unfolding lemma for `localizerGap`. -/
theorem localizerGap_def {ι m : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype m] [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ) {X : Fin d → Matrix ι ι ℂ}
    {H : Matrix ι ι ℂ} {Γ : Fin (d + 1) → Matrix m m ℂ} (hX : ∀ j, (X j).IsHermitian)
    (hH : H.IsHermitian) (hΓ : IsCliffordMatrices Γ) (x : Fin d → ℝ) (E : ℝ) :
    localizerGap κ hX hH hΓ x E =
      minAbsEigenvalue (isHermitian_spectralLocalizer κ hX hH hΓ x E) :=
  rfl

/-- The three Pauli matrices `(σ_x, σ_y, σ_z)` packaged as `Fin 3 → Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliClifford : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => TauCeti.pauli ![1, 0, 0]
  | 1 => TauCeti.pauli ![0, 1, 0]
  | 2 => TauCeti.pauli ![0, 0, 1]

/-- The three Pauli matrices form a `(2 + 1)`-dimensional Clifford representation. -/
theorem isCliffordMatrices_pauli : IsCliffordMatrices pauliClifford where
  isHermitian j := by
    fin_cases j <;> exact TauCeti.isHermitian_pauli _
  mul_self j := by
    fin_cases j <;>
      simp [pauliClifford, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]
  anticomm j l hjl := by
    fin_cases j <;> fin_cases l
    · exact absurd rfl hjl
    · ext a b; fin_cases a <;> fin_cases b <;> simp [pauliClifford, TauCeti.pauli_apply]
    · ext a b; fin_cases a <;> fin_cases b <;> simp [pauliClifford, TauCeti.pauli_apply]
    · ext a b; fin_cases a <;> fin_cases b <;> simp [pauliClifford, TauCeti.pauli_apply]
    · exact absurd rfl hjl
    · ext a b; fin_cases a <;> fin_cases b <;> simp [pauliClifford, TauCeti.pauli_apply]
    · ext a b; fin_cases a <;> fin_cases b <;> simp [pauliClifford, TauCeti.pauli_apply]
    · ext a b; fin_cases a <;> fin_cases b <;> simp [pauliClifford, TauCeti.pauli_apply]
    · exact absurd rfl hjl

/-- The `2 × 2` block spectral localizer
`L_{(x,y,E)}(X, Y, H) = [[H - EI, κ(X - xI) - iκ(Y - yI)], [κ(X - xI) + iκ(Y - yI), -(H - EI)]]`
for `2`-dimensional class A systems. -/
def chernLocalizer2D {ι : Type*} [DecidableEq ι] (κ : ℝ) (X Y H : Matrix ι ι ℂ)
    (x y E : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let dX := (κ : ℂ) • (X - (x : ℂ) • (1 : Matrix ι ι ℂ))
  let dY := (κ : ℂ) • (Y - (y : ℂ) • (1 : Matrix ι ι ℂ))
  let dH := H - (E : ℂ) • (1 : Matrix ι ι ℂ)
  Matrix.fromBlocks dH (dX - Complex.I • dY) (dX + Complex.I • dY) (-dH)

/-- Unfolding lemma for `chernLocalizer2D`. -/
theorem chernLocalizer2D_def {ι : Type*} [DecidableEq ι] (κ : ℝ) (X Y H : Matrix ι ι ℂ)
    (x y E : ℝ) :
    chernLocalizer2D κ X Y H x y E =
      let dX := (κ : ℂ) • (X - (x : ℂ) • (1 : Matrix ι ι ℂ))
      let dY := (κ : ℂ) • (Y - (y : ℂ) • (1 : Matrix ι ι ℂ))
      let dH := H - (E : ℂ) • (1 : Matrix ι ι ℂ)
      Matrix.fromBlocks dH (dX - Complex.I • dY) (dX + Complex.I • dY) (-dH) :=
  rfl

/-- Canonical equivalence `(ι ⊕ ι) ≃ (ι × Fin 2)` identifying block `2 × 2` indices with Kronecker
product indices. -/
def sumEquivProdFinTwo (ι : Type*) : (ι ⊕ ι) ≃ (ι × Fin 2) where
  toFun
    | Sum.inl i => (i, 0)
    | Sum.inr i => (i, 1)
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv u := by cases u <;> simp
  right_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp

/-- The `2 × 2` block spectral localizer `chernLocalizer2D` is the `d = 2` Clifford localizer
built from `pauliClifford` after reindexing `(ι × Fin 2)` to `(ι ⊕ ι)`. -/
theorem chernLocalizer2D_eq_reindex_spectralLocalizer {ι : Type*} [DecidableEq ι]
    (κ : ℝ) (X Y H : Matrix ι ι ℂ) (x y E : ℝ) :
    chernLocalizer2D κ X Y H x y E =
      (spectralLocalizer κ ![X, Y] H pauliClifford ![x, y] E).submatrix
        (sumEquivProdFinTwo ι) (sumEquivProdFinTwo ι) := by
  ext u v
  rcases u with i | i <;> rcases v with j | j <;>
    simp [chernLocalizer2D, spectralLocalizer_def, sumEquivProdFinTwo, Fin.sum_univ_two,
      pauliClifford, TauCeti.pauli_apply, kroneckerMap_apply] <;> ring

/-- Hermiticity of the `2`-dimensional block spectral localizer `chernLocalizer2D`. -/
theorem isHermitian_chernLocalizer2D {ι : Type*} [DecidableEq ι] (κ : ℝ)
    {X Y H : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (x y E : ℝ) :
    (chernLocalizer2D κ X Y H x y E).IsHermitian := by
  rw [chernLocalizer2D_eq_reindex_spectralLocalizer]
  have hXY : ∀ j : Fin 2, (![X, Y] j).IsHermitian := fun j ↦ by
    fin_cases j
    · exact hX
    · exact hY
  exact (isHermitian_spectralLocalizer κ hXY hH isCliffordMatrices_pauli ![x, y] E).submatrix _

/-- The `2`-dimensional localizer gap `μ^C_{(x, y, E)}(X, Y, H)` defined as the smallest singular
value of `chernLocalizer2D`. -/
noncomputable def chernLocalizerGap2D {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y H : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (x y E : ℝ) : ℝ :=
  minAbsEigenvalue (isHermitian_chernLocalizer2D κ hX hY hH x y E)

/-- Unfolding lemma for `chernLocalizerGap2D`. -/
theorem chernLocalizerGap2D_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y H : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (x y E : ℝ) :
    chernLocalizerGap2D κ hX hY hH x y E =
      minAbsEigenvalue (isHermitian_chernLocalizer2D κ hX hY hH x y E) :=
  rfl

/-- The local Chern marker `C^L_{(x,y,E)}(X, Y, H) = (1 / 2) * sig(L_{(x,y,E)}(X, Y, H))`. -/
noncomputable def localChernNumber {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ)
    {X Y H : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (x y E : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((isHermitian_chernLocalizer2D κ hX hY hH x y E).signature : ℝ)

/-- Unfolding lemma for `localChernNumber`. -/
theorem localChernNumber_def {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ)
    {X Y H : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (x y E : ℝ) :
    localChernNumber κ hX hY hH x y E =
      (1 / 2 : ℝ) * ((isHermitian_chernLocalizer2D κ hX hY hH x y E).signature : ℝ) :=
  rfl

/-- Whenever `0` is not an eigenvalue of a Hermitian matrix on an even-cardinality index type,
its signature is an even integer. -/
theorem even_signature_of_zero_not_mem_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (heven : Even (Fintype.card n))
    (h0 : ∀ i, hM.eigenvalues i ≠ 0) :
    Even hM.signature := by
  rw [hM.signature_def]
  have hterm : ∀ i : n,
      (if 0 < hM.eigenvalues i then (1 : ℤ) else if hM.eigenvalues i < 0 then -1 else 0) =
        2 * (if 0 < hM.eigenvalues i then (1 : ℤ) else 0) - 1 := by
    intro i
    rcases lt_trichotomy (hM.eigenvalues i) 0 with hlt | heq | hgt
    · have hnot : ¬ 0 < hM.eigenvalues i := not_lt.mpr hlt.le
      simp [hnot, hlt]
    · exact absurd heq (h0 i)
    · simp [hgt]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  obtain ⟨k, hk⟩ := heven
  refine ⟨(∑ i : n, if 0 < hM.eigenvalues i then (1 : ℤ) else 0) - (k : ℤ), ?_⟩
  have hcard : (Fintype.card n : ℤ) = 2 * (k : ℤ) := by omega
  linarith

/-- When the `2`-dimensional localizer gap is strictly positive, the local Chern marker
`localChernNumber` is an exact integer. -/
theorem exists_int_localChernNumber_of_pos_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (κ : ℝ) {X Y H : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hH : H.IsHermitian) (x y E : ℝ)
    (hgap : 0 < minAbsEigenvalue (isHermitian_chernLocalizer2D κ hX hY hH x y E)) :
    ∃ c : ℤ, localChernNumber κ hX hY hH x y E = (c : ℝ) := by
  have h0 : ∀ i, (isHermitian_chernLocalizer2D κ hX hY hH x y E).eigenvalues i ≠ 0 := by
    intro i hi
    have hle :=
      minAbsEigenvalue_le_abs_eigenvalues (isHermitian_chernLocalizer2D κ hX hY hH x y E) i
    rw [hi, abs_zero] at hle
    linarith
  have heven_card : Even (Fintype.card (ι ⊕ ι)) := by
    rw [Fintype.card_sum]
    exact ⟨Fintype.card ι, rfl⟩
  obtain ⟨c, hc⟩ := even_signature_of_zero_not_mem_eigenvalues
    (isHermitian_chernLocalizer2D κ hX hY hH x y E) heven_card h0
  refine ⟨c, ?_⟩
  unfold localChernNumber
  rw [hc]
  push_cast
  ring

/-- Tight-binding position matrix `X_j = diag(n ↦ pos n j)` for lattice site coordinates
`pos : ι → Fin d → ℝ`. -/
def tightBindingPositionMatrix {ι : Type*} [DecidableEq ι] {d : ℕ} (pos : ι → Fin d → ℝ)
    (j : Fin d) : Matrix ι ι ℂ :=
  diagonal fun n ↦ (pos n j : ℂ)

/-- Every tight-binding diagonal position matrix `tightBindingPositionMatrix pos j` is
Hermitian. -/
theorem isHermitian_tightBindingPositionMatrix {ι : Type*} [DecidableEq ι] {d : ℕ}
    (pos : ι → Fin d → ℝ) (j : Fin d) :
    (tightBindingPositionMatrix pos j).IsHermitian := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [tightBindingPositionMatrix, conjTranspose_apply, Complex.conj_ofReal]
  · simp [tightBindingPositionMatrix, conjTranspose_apply, hab, Ne.symm hab]

/-- A nonlinear eigenmode `(ψ_NL, E_NL)` of `H_NL` is a `2`-dimensional class A topological
nonlinear mode if `ψ_NL ≠ 0`, `H_NL ψ_NL *ᵥ ψ_NL = E_NL • ψ_NL`, and there exists a spatial
probe coordinate `(x, y)` with positive localizer gaps for both the occupied Hamiltonian
`H_NL ψ_NL` and the unoccupied Hamiltonian `H_NL 0` where `localChernNumber` changes value. -/
def IsTopologicalNonlinearMode2D {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (hH0 : (H_NL 0).IsHermitian)
    (ψ_NL : ι → ℂ) (hHψ : (H_NL ψ_NL).IsHermitian) (E_NL : ℝ) : Prop :=
  ψ_NL ≠ 0 ∧
    H_NL ψ_NL *ᵥ ψ_NL = (E_NL : ℂ) • ψ_NL ∧
    ∃ x y : ℝ,
      0 < chernLocalizerGap2D κ hX hY hHψ x y E_NL ∧
      0 < chernLocalizerGap2D κ hX hY hH0 x y E_NL ∧
      localChernNumber κ hX hY hHψ x y E_NL ≠ localChernNumber κ hX hY hH0 x y E_NL

end Papers.arxiv_2307_08374
