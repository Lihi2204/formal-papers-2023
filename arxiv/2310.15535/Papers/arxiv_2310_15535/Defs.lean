module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "Integrable
   (3+1)-dimensional generalization for dispersionless Davey--Stewartson system",
   arXiv:2310.15535 (v1), https://arxiv.org/abs/2310.15535, DOI:
   https://doi.org/10.1007/s12346-024-01009-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ContactLaxPair
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dispersionless (3+1)D Davey--Stewartson Generalization: Definitions and API

Definitions, coordinate projections, spectral/dimensional lifts, matrix forms, Lax operators, and
reduction maps for Antonio J. Pan-Collantes, "Integrable (3+1)-dimensional generalization for
dispersionless Davey--Stewartson system" (`arXiv:2310.15535v1`), formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions
* `dropZ3`, `dropP3`, `spectralLift`, `spectralLift3`, `zLift4`: coordinate projections and
  spectral/dimensional lifts.
* `IsDispersionlessSystem4D`, `admissiblePolyF`, `admissiblePolyG`, `admissibleRatF`,
  `admissibleRatG`: dispersionless systems and Sergyeyev Lax classes.
* `IsDDSSystemOn`, `IsDDSOn`: $(2+1)$D dispersionless Davey--Stewartson systems.
* `nuevo4DState`, `nuevo4DMatrices`, `nuevo4DEvolMatrix`, `nuevo4DEvolDet`,
  `IsNuevo4DSolutionOn`: the $(3+1)$D system and evolutionary matrix.
* `nuevo4DF`, `nuevo4DG`, `nuevo4DLaxL`, `nuevo4DLaxM`, `IsCompatibleNuevo4DLaxPairOn`,
  `IsSergyeyevExample1SolutionOn`, `IsNuevo3DSolutionOn`, `IsSUWSolutionOn`, `subU`, `subV`,
  `subW`, `subQ`, `subS`, `nuevo3DF`, `nuevo3DG`: Lax pair, Example 1, and $(2+1)$D reductions.

## Source correspondence
- `arXiv:2310.15535v1`, Section 2, eq. (1): `IsDispersionlessSystem4D`.
- `arXiv:2310.15535v1`, Section 2, eqs. (6)--(7): `admissiblePolyF`, `admissiblePolyG`,
  `admissibleRatF`, `admissibleRatG`.
- `arXiv:2310.15535v1`, Section 2, eqs. (9)--(10): `IsDDSSystemOn`, `IsDDSOn`.
- `arXiv:2310.15535v1`, Section 3, eqs. (11)--(12): `nuevo4DState`, `nuevo4DMatrices`,
  `nuevo4DEvolMatrix`, `nuevo4DEvolDet`, `IsNuevo4DSolutionOn`.
- `arXiv:2310.15535v1`, Section 3, Theorem 1 & Remark 2, eqs. (13)--(14): `nuevo4DLaxL`,
  `nuevo4DLaxM`, `IsCompatibleNuevo4DLaxPairOn`, `IsSergyeyevExample1SolutionOn`.
- `arXiv:2310.15535v1`, Section 4, eqs. (15), (17)--(18): `nuevo4DF`, `nuevo4DG`,
  `IsNuevo3DSolutionOn`, `IsSUWSolutionOn`, `subU`, `subV`, `subW`, `subQ`, `subS`,
  `nuevo3DF`, `nuevo3DG`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_15535

open PaperLib

local notation "cS" => TauCeti.CoordinateSpace
local notation "cD" => TauCeti.coordinateDeriv

private def coordCLM (d : ℕ) (j : Fin d) : cS d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toContinuousLinearMap

private def mkCoordCLM {d₁ d₂ : ℕ} (L : Fin d₂ → cS d₁ →L[ℝ] ℝ) : cS d₁ →L[ℝ] cS d₂ :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d₂ ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)

/-! ### Coordinate projections and spectral/dimensional lifts -/

/-- Coordinate projection $(x, y, z, t) \mapsto (x, y, t)$ dropping the $z$-variable. -/
def dropZ3 : cS 4 →L[ℝ] cS 3 := mkCoordCLM ![coordCLM 4 0, coordCLM 4 1, coordCLM 4 3]
theorem dropZ3_def (ξ : cS 4) : dropZ3 ξ = WithLp.toLp 2 ![ξ 0, ξ 1, ξ 3] := by
  ext i; fin_cases i <;> rfl
theorem dropZ3_apply (ξ : cS 4) (i : Fin 3) : dropZ3 ξ i = ![ξ 0, ξ 1, ξ 3] i := by
  fin_cases i <;> rfl
@[simp] theorem dropZ3_apply_zero (ξ : cS 4) : dropZ3 ξ 0 = ξ 0 := (rfl)
@[simp] theorem dropZ3_apply_one (ξ : cS 4) : dropZ3 ξ 1 = ξ 1 := (rfl)
@[simp] theorem dropZ3_apply_two (ξ : cS 4) : dropZ3 ξ 2 = ξ 3 := (rfl)
theorem contDiff_dropZ3 {n : WithTop ℕ∞} : ContDiff ℝ n dropZ3 := dropZ3.contDiff
theorem dropZ3_single_zero : dropZ3 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [dropZ3_apply]
theorem dropZ3_single_one : dropZ3 (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [dropZ3_apply]
theorem dropZ3_single_two : dropZ3 (EuclideanSpace.single 2 1) = 0 := by
  ext i; fin_cases i <;> simp [dropZ3_apply]
theorem dropZ3_single_three :
    dropZ3 (EuclideanSpace.single 3 1) = EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [dropZ3_apply]

/-- Spectral-domain lift of $\Omega_4 \subseteq \mathbb{R}^4$ to $\mathbb{R}^5$ with
$p \neq 0$. -/
def spectralLift (Ω₄ : Set (cS 4)) : Set (cS 5) :=
  {ξ | ContactLaxPair.spacetimeProj ξ ∈ Ω₄ ∧ ξ 4 ≠ 0}
theorem spectralLift_def (Ω₄ : Set (cS 4)) :
    spectralLift Ω₄ = {ξ | ContactLaxPair.spacetimeProj ξ ∈ Ω₄ ∧ ξ 4 ≠ 0} := (rfl)
@[simp] theorem mem_spectralLift (Ω₄ : Set (cS 4)) (ξ : cS 5) :
    ξ ∈ spectralLift Ω₄ ↔ ContactLaxPair.spacetimeProj ξ ∈ Ω₄ ∧ ξ 4 ≠ 0 := Iff.rfl
theorem isOpen_spectralLift {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄) : IsOpen (spectralLift Ω₄) := by
  rw [spectralLift_def]
  exact (hΩ₄.preimage ContactLaxPair.spacetimeProj.continuous).inter
    (isOpen_ne.preimage (coordCLM 5 4).continuous)

/-- Coordinate projection $(x, y, t, p) \mapsto (x, y, t)$ dropping the spectral parameter $p$. -/
def dropP3 : cS 4 →L[ℝ] cS 3 := mkCoordCLM ![coordCLM 4 0, coordCLM 4 1, coordCLM 4 2]
theorem dropP3_def (η : cS 4) : dropP3 η = WithLp.toLp 2 ![η 0, η 1, η 2] := by
  ext i; fin_cases i <;> rfl
theorem dropP3_apply (η : cS 4) (i : Fin 3) : dropP3 η i = ![η 0, η 1, η 2] i := by
  fin_cases i <;> rfl
@[simp] theorem dropP3_apply_zero (η : cS 4) : dropP3 η 0 = η 0 := (rfl)
@[simp] theorem dropP3_apply_one (η : cS 4) : dropP3 η 1 = η 1 := (rfl)
@[simp] theorem dropP3_apply_two (η : cS 4) : dropP3 η 2 = η 2 := (rfl)
theorem contDiff_dropP3 {n : WithTop ℕ∞} : ContDiff ℝ n dropP3 := dropP3.contDiff
theorem dropP3_single_zero : dropP3 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [dropP3_apply]
theorem dropP3_single_one : dropP3 (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [dropP3_apply]
theorem dropP3_single_two : dropP3 (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [dropP3_apply]
theorem dropP3_single_three : dropP3 (EuclideanSpace.single 3 1) = 0 := by
  ext i; fin_cases i <;> simp [dropP3_apply]

/-- Spectral-domain lift of $\Omega_3 \subseteq \mathbb{R}^3$ to $(2+1)$D phase space
$\mathbb{R}^4$ with $p \neq 0$. -/
def spectralLift3 (Ω₃ : Set (cS 3)) : Set (cS 4) := {η | dropP3 η ∈ Ω₃ ∧ η 3 ≠ 0}
theorem spectralLift3_def (Ω₃ : Set (cS 3)) :
    spectralLift3 Ω₃ = {η | dropP3 η ∈ Ω₃ ∧ η 3 ≠ 0} := (rfl)
@[simp] theorem mem_spectralLift3 (Ω₃ : Set (cS 3)) (η : cS 4) :
    η ∈ spectralLift3 Ω₃ ↔ dropP3 η ∈ Ω₃ ∧ η 3 ≠ 0 := Iff.rfl
theorem isOpen_spectralLift3 {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃) : IsOpen (spectralLift3 Ω₃) := by
  rw [spectralLift3_def]
  exact (hΩ₃.preimage dropP3.continuous).inter (isOpen_ne.preimage (coordCLM 4 3).continuous)

/-- Cylinder lift of $\Omega_3 \subseteq \mathbb{R}^3$ to $(3+1)$D spacetime $\mathbb{R}^4$
along the $z$-coordinate. -/
def zLift4 (Ω₃ : Set (cS 3)) : Set (cS 4) := dropZ3 ⁻¹' Ω₃
theorem zLift4_def (Ω₃ : Set (cS 3)) : zLift4 Ω₃ = dropZ3 ⁻¹' Ω₃ := (rfl)
@[simp] theorem mem_zLift4 (Ω₃ : Set (cS 3)) (ξ : cS 4) :
    ξ ∈ zLift4 Ω₃ ↔ dropZ3 ξ ∈ Ω₃ := Iff.rfl
theorem isOpen_zLift4 {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃) : IsOpen (zLift4 Ω₃) :=
  hΩ₃.preimage dropZ3.continuous

theorem dropP3_dropZSpectralProj (ξ : cS 5) :
    dropP3 (ContactLaxPair.dropZSpectralProj ξ) = dropZ3 (ContactLaxPair.spacetimeProj ξ) := by
  ext i; fin_cases i <;> simp
theorem dropZSpectralProj_preimage_spectralLift3 (Ω₃ : Set (cS 3)) :
    ContactLaxPair.dropZSpectralProj ⁻¹' spectralLift3 Ω₃ = spectralLift (zLift4 Ω₃) := by
  ext ξ; simp [dropP3_dropZSpectralProj]

/-! ### Dispersionless systems and admissible Lax classes -/

/-- A $(3+1)$D quasilinear dispersionless PDE system with positive integer dimensions $1 \le N
\le M$. -/
def IsDispersionlessSystem4D (M N : ℕ) (A : Fin 4 → cS N → Matrix (Fin M) (Fin N) ℝ)
    (u : cS 4 → cS N) (Ω₄ : Set (cS 4)) : Prop :=
  1 ≤ N ∧ N ≤ M ∧ ContactLaxPair.IsDispersionlessSolutionOn A u Ω₄
theorem isDispersionlessSystem4D_def (M N : ℕ) (A : Fin 4 → cS N → Matrix (Fin M) (Fin N) ℝ)
    (u : cS 4 → cS N) (Ω₄ : Set (cS 4)) : IsDispersionlessSystem4D M N A u Ω₄ =
      (1 ≤ N ∧ N ≤ M ∧ ContactLaxPair.IsDispersionlessSolutionOn A u Ω₄) := (rfl)
@[simp] theorem isDispersionlessSystem4D_iff (M N : ℕ)
    (A : Fin 4 → cS N → Matrix (Fin M) (Fin N) ℝ) (u : cS 4 → cS N) (Ω₄ : Set (cS 4)) :
    IsDispersionlessSystem4D M N A u Ω₄ ↔
      1 ≤ N ∧ N ≤ M ∧ ContactLaxPair.IsDispersionlessSolutionOn A u Ω₄ := Iff.rfl

/-- Polynomial admissible first Lax function $p^{n+1} + \sum_{j=0}^{n} v_j p^j$. -/
def admissiblePolyF (n : ℕ) (v : Fin (n + 1) → ℝ) (p : ℝ) : ℝ :=
  p ^ (n + 1) + ∑ j : Fin (n + 1), v j * p ^ (j : ℕ)
theorem admissiblePolyF_def (n : ℕ) (v : Fin (n + 1) → ℝ) : admissiblePolyF n v = fun p ↦
    p ^ (n + 1) + ∑ j : Fin (n + 1), v j * p ^ (j : ℕ) := (rfl)
@[simp] theorem admissiblePolyF_apply (n : ℕ) (v : Fin (n + 1) → ℝ) (p : ℝ) :
    admissiblePolyF n v p = p ^ (n + 1) + ∑ j : Fin (n + 1), v j * p ^ (j : ℕ) := (rfl)

/-- Polynomial admissible second Lax function $p^{m+1} + \frac{m}{n} v_n p^m +
\sum_{k=0}^{m-1} w_k p^k$. -/
def admissiblePolyG (m n : ℕ) (vn : ℝ) (w : Fin m → ℝ) (p : ℝ) : ℝ :=
  p ^ (m + 1) + ((m : ℝ) / (n : ℝ)) * vn * p ^ m + ∑ k : Fin m, w k * p ^ (k : ℕ)
theorem admissiblePolyG_def (m n : ℕ) (vn : ℝ) (w : Fin m → ℝ) : admissiblePolyG m n vn w =
    fun p ↦ p ^ (m + 1) + ((m : ℝ) / (n : ℝ)) * vn * p ^ m + ∑ k : Fin m, w k * p ^ (k : ℕ) :=
  (rfl)
@[simp] theorem admissiblePolyG_apply (m n : ℕ) (vn : ℝ) (w : Fin m → ℝ) (p : ℝ) :
    admissiblePolyG m n vn w p =
      p ^ (m + 1) + ((m : ℝ) / (n : ℝ)) * vn * p ^ m + ∑ k : Fin m, w k * p ^ (k : ℕ) := (rfl)

/-- Rational admissible first Lax function $\sum_{j=1}^{m} \frac{a_j}{v_j - p}$. -/
def admissibleRatF (m : ℕ) (a v : Fin m → ℝ) (p : ℝ) : ℝ := ∑ j : Fin m, a j / (v j - p)
theorem admissibleRatF_def (m : ℕ) (a v : Fin m → ℝ) :
    admissibleRatF m a v = fun p ↦ ∑ j : Fin m, a j / (v j - p) := (rfl)
@[simp] theorem admissibleRatF_apply (m : ℕ) (a v : Fin m → ℝ) (p : ℝ) :
    admissibleRatF m a v p = ∑ j : Fin m, a j / (v j - p) := (rfl)

/-- Rational admissible second Lax function $\sum_{k=1}^{n} \frac{b_k}{w_k - p}$. -/
def admissibleRatG (n : ℕ) (b w : Fin n → ℝ) (p : ℝ) : ℝ := ∑ k : Fin n, b k / (w k - p)
theorem admissibleRatG_def (n : ℕ) (b w : Fin n → ℝ) :
    admissibleRatG n b w = fun p ↦ ∑ k : Fin n, b k / (w k - p) := (rfl)
@[simp] theorem admissibleRatG_apply (n : ℕ) (b w : Fin n → ℝ) (p : ℝ) :
    admissibleRatG n b w p = ∑ k : Fin n, b k / (w k - p) := (rfl)

/-! ### Dispersionless Davey--Stewartson `(2+1)`D systems -/

/-- Three-field $(2+1)$D dispersionless Davey--Stewartson system for $(U, S, \phi)$ on
$\Omega_3 \subseteq \mathbb{R}^3$. -/
def IsDDSSystemOn (δ : ℝ) (U S φ : cS 3 → ℝ) (Ω₃ : Set (cS 3)) : Prop :=
  δ ≠ 0 ∧ ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 2 S Ω₃ ∧ ContDiffOn ℝ 2 φ Ω₃ ∧ ∀ η ∈ Ω₃,
    (cD [2] U η + 2 * cD [0] (fun r ↦ U r * cD [0] S r) η +
      2 * cD [1] (fun r ↦ U r * cD [1] S r) η = 0) ∧
    (cD [2] S η + cD [0] S η ^ 2 + cD [1] S η ^ 2 - δ * φ η = 0) ∧
    (cD [0] (cD [1] φ) η - (1 / 2 : ℝ) * (cD [0] (cD [0] U) η + cD [1] (cD [1] U) η) = 0)
theorem isDDSSystemOn_def (δ : ℝ) (U S φ : cS 3 → ℝ) (Ω₃ : Set (cS 3)) :
    IsDDSSystemOn δ U S φ Ω₃ = (δ ≠ 0 ∧ ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 2 S Ω₃ ∧
      ContDiffOn ℝ 2 φ Ω₃ ∧ ∀ η ∈ Ω₃, (cD [2] U η + 2 * cD [0] (fun r ↦ U r * cD [0] S r) η +
        2 * cD [1] (fun r ↦ U r * cD [1] S r) η = 0) ∧
      (cD [2] S η + cD [0] S η ^ 2 + cD [1] S η ^ 2 - δ * φ η = 0) ∧
      (cD [0] (cD [1] φ) η - (1 / 2 : ℝ) * (cD [0] (cD [0] U) η + cD [1] (cD [1] U) η) = 0)) :=
  (rfl)
@[simp] theorem isDDSSystemOn_iff (δ : ℝ) (U S φ : cS 3 → ℝ) (Ω₃ : Set (cS 3)) :
    IsDDSSystemOn δ U S φ Ω₃ ↔ δ ≠ 0 ∧ ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 2 S Ω₃ ∧
      ContDiffOn ℝ 2 φ Ω₃ ∧ ∀ η ∈ Ω₃, (cD [2] U η + 2 * cD [0] (fun r ↦ U r * cD [0] S r) η +
        2 * cD [1] (fun r ↦ U r * cD [1] S r) η = 0) ∧
      (cD [2] S η + cD [0] S η ^ 2 + cD [1] S η ^ 2 - δ * φ η = 0) ∧
      (cD [0] (cD [1] φ) η - (1 / 2 : ℝ) * (cD [0] (cD [0] U) η + cD [1] (cD [1] U) η) = 0) :=
  Iff.rfl

/-- Reduced two-field $(2+1)$D dispersionless Davey--Stewartson system for $(U, S)$ on
$\Omega_3 \subseteq \mathbb{R}^3$. -/
def IsDDSOn (δ : ℝ) (U S : cS 3 → ℝ) (Ω₃ : Set (cS 3)) : Prop :=
  δ ≠ 0 ∧ ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 3 S Ω₃ ∧ ∀ η ∈ Ω₃,
    (cD [2] U η + 2 * cD [0] (fun r ↦ U r * cD [0] S r) η +
      2 * cD [1] (fun r ↦ U r * cD [1] S r) η = 0) ∧
    ((1 / δ) * cD [0] (cD [1] (fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) η -
      (1 / 2 : ℝ) * (cD [0] (cD [0] U) η + cD [1] (cD [1] U) η) = 0)
theorem isDDSOn_def (δ : ℝ) (U S : cS 3 → ℝ) (Ω₃ : Set (cS 3)) :
    IsDDSOn δ U S Ω₃ = (δ ≠ 0 ∧ ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 3 S Ω₃ ∧ ∀ η ∈ Ω₃,
      (cD [2] U η + 2 * cD [0] (fun r ↦ U r * cD [0] S r) η +
        2 * cD [1] (fun r ↦ U r * cD [1] S r) η = 0) ∧
      ((1 / δ) * cD [0] (cD [1] (fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) η -
        (1 / 2 : ℝ) * (cD [0] (cD [0] U) η + cD [1] (cD [1] U) η) = 0)) := (rfl)
@[simp] theorem isDDSOn_iff (δ : ℝ) (U S : cS 3 → ℝ) (Ω₃ : Set (cS 3)) :
    IsDDSOn δ U S Ω₃ ↔ δ ≠ 0 ∧ ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 3 S Ω₃ ∧ ∀ η ∈ Ω₃,
      (cD [2] U η + 2 * cD [0] (fun r ↦ U r * cD [0] S r) η +
        2 * cD [1] (fun r ↦ U r * cD [1] S r) η = 0) ∧
      ((1 / δ) * cD [0] (cD [1] (fun r ↦ cD [2] S r + cD [0] S r ^ 2 + cD [1] S r ^ 2)) η -
        (1 / 2 : ℝ) * (cD [0] (cD [0] U) η + cD [1] (cD [1] U) η) = 0) := Iff.rfl

/-! ### The `(3+1)`D system, matrix form, and evolutionary matrix -/

/-- Six-component state vector $(u, v, w, r, q, s)$ in $\mathbb{R}^6$. -/
def nuevo4DState (u v w r q s : cS 4 → ℝ) (ξ : cS 4) : cS 6 :=
  WithLp.toLp 2 ![u ξ, v ξ, w ξ, r ξ, q ξ, s ξ]
theorem nuevo4DState_def (u v w r q s : cS 4 → ℝ) :
    nuevo4DState u v w r q s = fun ξ ↦ WithLp.toLp 2 ![u ξ, v ξ, w ξ, r ξ, q ξ, s ξ] := (rfl)
theorem nuevo4DState_apply (u v w r q s : cS 4 → ℝ) (ξ : cS 4) (i : Fin 6) :
    nuevo4DState u v w r q s ξ i = ![u ξ, v ξ, w ξ, r ξ, q ξ, s ξ] i := by
  fin_cases i <;> rfl
@[simp] theorem nuevo4DState_apply_zero (u v w r q s : cS 4 → ℝ) (ξ : cS 4) :
    nuevo4DState u v w r q s ξ 0 = u ξ := (rfl)
@[simp] theorem nuevo4DState_apply_one (u v w r q s : cS 4 → ℝ) (ξ : cS 4) :
    nuevo4DState u v w r q s ξ 1 = v ξ := (rfl)
@[simp] theorem nuevo4DState_apply_two (u v w r q s : cS 4 → ℝ) (ξ : cS 4) :
    nuevo4DState u v w r q s ξ 2 = w ξ := (rfl)
@[simp] theorem nuevo4DState_apply_three (u v w r q s : cS 4 → ℝ) (ξ : cS 4) :
    nuevo4DState u v w r q s ξ 3 = r ξ := (rfl)
@[simp] theorem nuevo4DState_apply_four (u v w r q s : cS 4 → ℝ) (ξ : cS 4) :
    nuevo4DState u v w r q s ξ 4 = q ξ := (rfl)
@[simp] theorem nuevo4DState_apply_five (u v w r q s : cS 4 → ℝ) (ξ : cS 4) :
    nuevo4DState u v w r q s ξ 5 = s ξ := (rfl)
theorem contDiffOn_nuevo4DState {n : WithTop ℕ∞} {u v w r q s : cS 4 → ℝ} {Ω₄ : Set (cS 4)}
    (hu : ContDiffOn ℝ n u Ω₄) (hv : ContDiffOn ℝ n v Ω₄) (hw : ContDiffOn ℝ n w Ω₄)
    (hr : ContDiffOn ℝ n r Ω₄) (hq : ContDiffOn ℝ n q Ω₄) (hs : ContDiffOn ℝ n s Ω₄) :
    ContDiffOn ℝ n (nuevo4DState u v w r q s) Ω₄ := by
  have hpi : ContDiffOn ℝ n (fun ξ (i : Fin 6) ↦ ![u ξ, v ξ, w ξ, r ξ, q ξ, s ξ] i) Ω₄ := by
    rw [contDiffOn_pi]; intro i; fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 6 ↦ ℝ).symm.contDiff.comp_contDiffOn hpi

/-- Coefficient matrices $A_\mu(y)$ ($\mu = 0, 1, 2, 3$ for $x, y, z, t$) of the $(3+1)$D
dispersionless system in `(RHS) - (LHS) = 0` convention. -/
def nuevo4DMatrices (c : ℝ) (μ : Fin 4) (y : cS 6) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match μ, i, j with
    | 0, 0, 0 => y 2 | 0, 0, 1 => 2 * y 3 | 0, 0, 3 => y 1 | 0, 1, 1 => y 2 | 0, 1, 2 => y 1
    | 0, 2, 0 => -2 * y 3 | 0, 4, 0 => 2 * c * y 1 | 0, 4, 1 => y 4 / y 1 | 0, 4, 4 => -1
    | 0, 5, 0 => y 4 / y 1 | 0, 5, 5 => -1 | 1, 0, 5 => 1 | 1, 1, 4 => 1 | 1, 2, 2 => -1
    | 1, 3, 3 => -1 | 1, 5, 1 => -2 * c | 2, 0, 0 => y 5 | 2, 0, 2 => -2 * y 1
    | 2, 0, 5 => -y 0 | 2, 1, 0 => 2 * y 4 | 2, 1, 1 => y 5 | 2, 1, 4 => -y 0
    | 2, 1, 5 => -2 * y 1 | 2, 2, 1 => y 3 | 2, 2, 2 => y 0 | 2, 2, 3 => 2 * y 1
    | 2, 3, 0 => y 3 | 2, 3, 3 => y 0 | 2, 4, 1 => c * y 1 | 2, 5, 0 => -3 * c * y 1
    | 2, 5, 1 => (2 * c * y 0 * y 1 - 2 * y 4) / y 1 | 2, 5, 4 => 2 | 3, 0, 0 => -1
    | 3, 1, 1 => -1 | _, _, _ => 0
theorem nuevo4DMatrices_def (c : ℝ) (μ : Fin 4) (y : cS 6) :
    nuevo4DMatrices c μ y = Matrix.of fun i j ↦ match μ, i, j with
      | 0, 0, 0 => y 2 | 0, 0, 1 => 2 * y 3 | 0, 0, 3 => y 1 | 0, 1, 1 => y 2 | 0, 1, 2 => y 1
      | 0, 2, 0 => -2 * y 3 | 0, 4, 0 => 2 * c * y 1 | 0, 4, 1 => y 4 / y 1 | 0, 4, 4 => -1
      | 0, 5, 0 => y 4 / y 1 | 0, 5, 5 => -1 | 1, 0, 5 => 1 | 1, 1, 4 => 1 | 1, 2, 2 => -1
      | 1, 3, 3 => -1 | 1, 5, 1 => -2 * c | 2, 0, 0 => y 5 | 2, 0, 2 => -2 * y 1
      | 2, 0, 5 => -y 0 | 2, 1, 0 => 2 * y 4 | 2, 1, 1 => y 5 | 2, 1, 4 => -y 0
      | 2, 1, 5 => -2 * y 1 | 2, 2, 1 => y 3 | 2, 2, 2 => y 0 | 2, 2, 3 => 2 * y 1
      | 2, 3, 0 => y 3 | 2, 3, 3 => y 0 | 2, 4, 1 => c * y 1 | 2, 5, 0 => -3 * c * y 1
      | 2, 5, 1 => (2 * c * y 0 * y 1 - 2 * y 4) / y 1 | 2, 5, 4 => 2 | 3, 0, 0 => -1
      | 3, 1, 1 => -1 | _, _, _ => 0 := (rfl)
@[simp] theorem nuevo4DMatrices_apply (c : ℝ) (μ : Fin 4) (y : cS 6) (i j : Fin 6) :
    nuevo4DMatrices c μ y i j = match μ, i, j with
      | 0, 0, 0 => y 2 | 0, 0, 1 => 2 * y 3 | 0, 0, 3 => y 1 | 0, 1, 1 => y 2 | 0, 1, 2 => y 1
      | 0, 2, 0 => -2 * y 3 | 0, 4, 0 => 2 * c * y 1 | 0, 4, 1 => y 4 / y 1 | 0, 4, 4 => -1
      | 0, 5, 0 => y 4 / y 1 | 0, 5, 5 => -1 | 1, 0, 5 => 1 | 1, 1, 4 => 1 | 1, 2, 2 => -1
      | 1, 3, 3 => -1 | 1, 5, 1 => -2 * c | 2, 0, 0 => y 5 | 2, 0, 2 => -2 * y 1
      | 2, 0, 5 => -y 0 | 2, 1, 0 => 2 * y 4 | 2, 1, 1 => y 5 | 2, 1, 4 => -y 0
      | 2, 1, 5 => -2 * y 1 | 2, 2, 1 => y 3 | 2, 2, 2 => y 0 | 2, 2, 3 => 2 * y 1
      | 2, 3, 0 => y 3 | 2, 3, 3 => y 0 | 2, 4, 1 => c * y 1 | 2, 5, 0 => -3 * c * y 1
      | 2, 5, 1 => (2 * c * y 0 * y 1 - 2 * y 4) / y 1 | 2, 5, 4 => 2 | 3, 0, 0 => -1
      | 3, 1, 1 => -1 | _, _, _ => 0 := (rfl)

/-- Coefficient matrix of the $z$-derivatives $(u_z, v_z, w_z, q_z, r_z, s_z)$ in the $(3+1)$D
system. -/
def nuevo4DEvolMatrix (c u v q r s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => s | 0, 2 => -2 * v | 0, 5 => -u | 1, 0 => 2 * q | 1, 1 => s | 1, 3 => -u
    | 1, 5 => -2 * v | 2, 1 => r | 2, 2 => u | 2, 4 => 2 * v | 3, 0 => r | 3, 4 => u
    | 4, 1 => c * v | 5, 0 => -3 * c * v | 5, 1 => (2 * c * u * v - 2 * q) / v | 5, 3 => 2
    | _, _ => 0
theorem nuevo4DEvolMatrix_def (c u v q r s : ℝ) :
    nuevo4DEvolMatrix c u v q r s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => s | 0, 2 => -2 * v | 0, 5 => -u | 1, 0 => 2 * q | 1, 1 => s | 1, 3 => -u
      | 1, 5 => -2 * v | 2, 1 => r | 2, 2 => u | 2, 4 => 2 * v | 3, 0 => r | 3, 4 => u
      | 4, 1 => c * v | 5, 0 => -3 * c * v | 5, 1 => (2 * c * u * v - 2 * q) / v | 5, 3 => 2
      | _, _ => 0 := (rfl)
@[simp] theorem nuevo4DEvolMatrix_apply (c u v q r s : ℝ) (i j : Fin 6) :
    nuevo4DEvolMatrix c u v q r s i j = match i, j with
      | 0, 0 => s | 0, 2 => -2 * v | 0, 5 => -u | 1, 0 => 2 * q | 1, 1 => s | 1, 3 => -u
      | 1, 5 => -2 * v | 2, 1 => r | 2, 2 => u | 2, 4 => 2 * v | 3, 0 => r | 3, 4 => u
      | 4, 1 => c * v | 5, 0 => -3 * c * v | 5, 1 => (2 * c * u * v - 2 * q) / v | 5, 3 => 2
      | _, _ => 0 := (rfl)

/-- Polynomial determinant expression $cv(3cu^4 v - 4qu^3 - 16rv^3 + 4su^2 v)$ of the
$z$-evolutionary matrix. -/
def nuevo4DEvolDet (c u v r q s : ℝ) : ℝ :=
  c * v * (3 * c * u ^ 4 * v - 4 * q * u ^ 3 - 16 * r * v ^ 3 + 4 * s * u ^ 2 * v)
theorem nuevo4DEvolDet_def : nuevo4DEvolDet = fun c u v r q s ↦
    c * v * (3 * c * u ^ 4 * v - 4 * q * u ^ 3 - 16 * r * v ^ 3 + 4 * s * u ^ 2 * v) := (rfl)
@[simp] theorem nuevo4DEvolDet_apply (c u v r q s : ℝ) : nuevo4DEvolDet c u v r q s =
    c * v * (3 * c * u ^ 4 * v - 4 * q * u ^ 3 - 16 * r * v ^ 3 + 4 * s * u ^ 2 * v) := (rfl)

/-- Classical $C^2$ solution of the $(3+1)$D dispersionless PDE system with parameter $c$ and
nonvanishing $v$ on $\Omega_4 \subseteq \mathbb{R}^4$. -/
def IsNuevo4DSolutionOn (c : ℝ) (u v w r q s : cS 4 → ℝ) (Ω₄ : Set (cS 4)) : Prop :=
  ContDiffOn ℝ 2 u Ω₄ ∧ ContDiffOn ℝ 2 v Ω₄ ∧ ContDiffOn ℝ 2 w Ω₄ ∧ ContDiffOn ℝ 2 r Ω₄ ∧
    ContDiffOn ℝ 2 q Ω₄ ∧ ContDiffOn ℝ 2 s Ω₄ ∧ (∀ ξ ∈ Ω₄, v ξ ≠ 0) ∧ ∀ ξ ∈ Ω₄,
      (cD [3] u ξ = 2 * r ξ * cD [0] v ξ + v ξ * cD [0] r ξ + s ξ * cD [2] u ξ -
        u ξ * cD [2] s ξ + w ξ * cD [0] u ξ - 2 * v ξ * cD [2] w ξ + cD [1] s ξ) ∧
      (cD [3] v ξ = 2 * q ξ * cD [2] u ξ - u ξ * cD [2] q ξ + s ξ * cD [2] v ξ -
        2 * v ξ * cD [2] s ξ + v ξ * cD [0] w ξ + w ξ * cD [0] v ξ + cD [1] q ξ) ∧
      (cD [1] w ξ = -2 * r ξ * cD [0] u ξ + r ξ * cD [2] v ξ + 2 * v ξ * cD [2] r ξ +
        u ξ * cD [2] w ξ) ∧
      (cD [1] r ξ = r ξ * cD [2] u ξ + u ξ * cD [2] r ξ) ∧
      (cD [0] q ξ = 2 * c * v ξ * cD [0] u ξ + c * v ξ * cD [2] v ξ + (q ξ / v ξ) * cD [0] v ξ) ∧
      (cD [0] s ξ = (q ξ / v ξ) * cD [0] u ξ - 3 * c * v ξ * cD [2] u ξ - 2 * c * cD [1] v ξ +
        ((2 * c * u ξ * v ξ - 2 * q ξ) / v ξ) * cD [2] v ξ + 2 * cD [2] q ξ)
theorem isNuevo4DSolutionOn_def (c : ℝ) (u v w r q s : cS 4 → ℝ) (Ω₄ : Set (cS 4)) :
    IsNuevo4DSolutionOn c u v w r q s Ω₄ = (ContDiffOn ℝ 2 u Ω₄ ∧ ContDiffOn ℝ 2 v Ω₄ ∧
      ContDiffOn ℝ 2 w Ω₄ ∧ ContDiffOn ℝ 2 r Ω₄ ∧ ContDiffOn ℝ 2 q Ω₄ ∧ ContDiffOn ℝ 2 s Ω₄ ∧
      (∀ ξ ∈ Ω₄, v ξ ≠ 0) ∧ ∀ ξ ∈ Ω₄,
        (cD [3] u ξ = 2 * r ξ * cD [0] v ξ + v ξ * cD [0] r ξ + s ξ * cD [2] u ξ -
          u ξ * cD [2] s ξ + w ξ * cD [0] u ξ - 2 * v ξ * cD [2] w ξ + cD [1] s ξ) ∧
        (cD [3] v ξ = 2 * q ξ * cD [2] u ξ - u ξ * cD [2] q ξ + s ξ * cD [2] v ξ -
          2 * v ξ * cD [2] s ξ + v ξ * cD [0] w ξ + w ξ * cD [0] v ξ + cD [1] q ξ) ∧
        (cD [1] w ξ = -2 * r ξ * cD [0] u ξ + r ξ * cD [2] v ξ + 2 * v ξ * cD [2] r ξ +
          u ξ * cD [2] w ξ) ∧
        (cD [1] r ξ = r ξ * cD [2] u ξ + u ξ * cD [2] r ξ) ∧
        (cD [0] q ξ = 2 * c * v ξ * cD [0] u ξ + c * v ξ * cD [2] v ξ +
          (q ξ / v ξ) * cD [0] v ξ) ∧
        (cD [0] s ξ = (q ξ / v ξ) * cD [0] u ξ - 3 * c * v ξ * cD [2] u ξ - 2 * c * cD [1] v ξ +
          ((2 * c * u ξ * v ξ - 2 * q ξ) / v ξ) * cD [2] v ξ + 2 * cD [2] q ξ)) := (rfl)
@[simp] theorem isNuevo4DSolutionOn_iff (c : ℝ) (u v w r q s : cS 4 → ℝ) (Ω₄ : Set (cS 4)) :
    IsNuevo4DSolutionOn c u v w r q s Ω₄ ↔ ContDiffOn ℝ 2 u Ω₄ ∧ ContDiffOn ℝ 2 v Ω₄ ∧
      ContDiffOn ℝ 2 w Ω₄ ∧ ContDiffOn ℝ 2 r Ω₄ ∧ ContDiffOn ℝ 2 q Ω₄ ∧ ContDiffOn ℝ 2 s Ω₄ ∧
      (∀ ξ ∈ Ω₄, v ξ ≠ 0) ∧ ∀ ξ ∈ Ω₄,
        (cD [3] u ξ = 2 * r ξ * cD [0] v ξ + v ξ * cD [0] r ξ + s ξ * cD [2] u ξ -
          u ξ * cD [2] s ξ + w ξ * cD [0] u ξ - 2 * v ξ * cD [2] w ξ + cD [1] s ξ) ∧
        (cD [3] v ξ = 2 * q ξ * cD [2] u ξ - u ξ * cD [2] q ξ + s ξ * cD [2] v ξ -
          2 * v ξ * cD [2] s ξ + v ξ * cD [0] w ξ + w ξ * cD [0] v ξ + cD [1] q ξ) ∧
        (cD [1] w ξ = -2 * r ξ * cD [0] u ξ + r ξ * cD [2] v ξ + 2 * v ξ * cD [2] r ξ +
          u ξ * cD [2] w ξ) ∧
        (cD [1] r ξ = r ξ * cD [2] u ξ + u ξ * cD [2] r ξ) ∧
        (cD [0] q ξ = 2 * c * v ξ * cD [0] u ξ + c * v ξ * cD [2] v ξ +
          (q ξ / v ξ) * cD [0] v ξ) ∧
        (cD [0] s ξ = (q ξ / v ξ) * cD [0] u ξ - 3 * c * v ξ * cD [2] u ξ - 2 * c * cD [1] v ξ +
          ((2 * c * u ξ * v ξ - 2 * q ξ) / v ξ) * cD [2] v ξ + 2 * cD [2] q ξ) := Iff.rfl

/-! ### Explicit contact Lax pair, Example 1, `(2+1)`D reduction, and `SUW` -/

/-- First contact Lax function $f = u + v/p$ on $\mathbb{R}^5$. -/
def nuevo4DF (u v : cS 4 → ℝ) (ξ : cS 5) : ℝ :=
  u (ContactLaxPair.spacetimeProj ξ) + v (ContactLaxPair.spacetimeProj ξ) / ξ 4
theorem nuevo4DF_def (u v : cS 4 → ℝ) : nuevo4DF u v = fun ξ ↦
    u (ContactLaxPair.spacetimeProj ξ) + v (ContactLaxPair.spacetimeProj ξ) / ξ 4 := (rfl)
@[simp] theorem nuevo4DF_apply (u v : cS 4 → ℝ) (ξ : cS 5) : nuevo4DF u v ξ =
    u (ContactLaxPair.spacetimeProj ξ) + v (ContactLaxPair.spacetimeProj ξ) / ξ 4 := (rfl)
theorem contDiffOn_nuevo4DF {n : WithTop ℕ∞} {u v : cS 4 → ℝ} {Ω₄ : Set (cS 4)}
    (hu : ContDiffOn ℝ n u Ω₄) (hv : ContDiffOn ℝ n v Ω₄) :
    ContDiffOn ℝ n (nuevo4DF u v) (spectralLift Ω₄) := by
  have hst : Set.MapsTo ContactLaxPair.spacetimeProj (spectralLift Ω₄) Ω₄ := fun _ h ↦ h.1
  have hu' := hu.comp ContactLaxPair.spacetimeProj.contDiff.contDiffOn hst
  have hv' := hv.comp ContactLaxPair.spacetimeProj.contDiff.contDiffOn hst
  have hp : ContDiffOn ℝ n (fun ξ : cS 5 ↦ ξ 4) (spectralLift Ω₄) :=
    (coordCLM 5 4).contDiff.contDiffOn
  rw [nuevo4DF_def]; exact hu'.add (hv'.div hp fun _ hξ ↦ hξ.2)

/-- Second contact Lax function $g = r p^2 + w p + s + q/p + c v^2 / p^2$ on $\mathbb{R}^5$. -/
def nuevo4DG (c : ℝ) (v w r q s : cS 4 → ℝ) (ξ : cS 5) : ℝ :=
  r (ContactLaxPair.spacetimeProj ξ) * ξ 4 ^ 2 + w (ContactLaxPair.spacetimeProj ξ) * ξ 4 +
    s (ContactLaxPair.spacetimeProj ξ) + q (ContactLaxPair.spacetimeProj ξ) / ξ 4 +
    c * v (ContactLaxPair.spacetimeProj ξ) ^ 2 / ξ 4 ^ 2
theorem nuevo4DG_def (c : ℝ) (v w r q s : cS 4 → ℝ) : nuevo4DG c v w r q s = fun ξ ↦
    r (ContactLaxPair.spacetimeProj ξ) * ξ 4 ^ 2 + w (ContactLaxPair.spacetimeProj ξ) * ξ 4 +
      s (ContactLaxPair.spacetimeProj ξ) + q (ContactLaxPair.spacetimeProj ξ) / ξ 4 +
      c * v (ContactLaxPair.spacetimeProj ξ) ^ 2 / ξ 4 ^ 2 := (rfl)
@[simp] theorem nuevo4DG_apply (c : ℝ) (v w r q s : cS 4 → ℝ) (ξ : cS 5) :
    nuevo4DG c v w r q s ξ =
      r (ContactLaxPair.spacetimeProj ξ) * ξ 4 ^ 2 + w (ContactLaxPair.spacetimeProj ξ) * ξ 4 +
        s (ContactLaxPair.spacetimeProj ξ) + q (ContactLaxPair.spacetimeProj ξ) / ξ 4 +
        c * v (ContactLaxPair.spacetimeProj ξ) ^ 2 / ξ 4 ^ 2 := (rfl)
theorem contDiffOn_nuevo4DG {n : WithTop ℕ∞} {c : ℝ} {v w r q s : cS 4 → ℝ} {Ω₄ : Set (cS 4)}
    (hv : ContDiffOn ℝ n v Ω₄) (hw : ContDiffOn ℝ n w Ω₄) (hr : ContDiffOn ℝ n r Ω₄)
    (hq : ContDiffOn ℝ n q Ω₄) (hs : ContDiffOn ℝ n s Ω₄) :
    ContDiffOn ℝ n (nuevo4DG c v w r q s) (spectralLift Ω₄) := by
  have hst : Set.MapsTo ContactLaxPair.spacetimeProj (spectralLift Ω₄) Ω₄ := fun _ h ↦ h.1
  have hv' := hv.comp ContactLaxPair.spacetimeProj.contDiff.contDiffOn hst
  have hw' := hw.comp ContactLaxPair.spacetimeProj.contDiff.contDiffOn hst
  have hr' := hr.comp ContactLaxPair.spacetimeProj.contDiff.contDiffOn hst
  have hq' := hq.comp ContactLaxPair.spacetimeProj.contDiff.contDiffOn hst
  have hs' := hs.comp ContactLaxPair.spacetimeProj.contDiff.contDiffOn hst
  have hp : ContDiffOn ℝ n (fun ξ : cS 5 ↦ ξ 4) (spectralLift Ω₄) :=
    (coordCLM 5 4).contDiff.contDiffOn
  rw [nuevo4DG_def]
  exact ((((hr'.mul (hp.pow 2)).add (hw'.mul hp)).add hs').add
    (hq'.div hp fun _ hξ ↦ hξ.2)).add
    ((contDiffOn_const.mul (hv'.pow 2)).div (hp.pow 2) fun _ hξ ↦ pow_ne_zero 2 hξ.2)

/-- First explicit Lax operator $L(\chi)$ of the $(3+1)$D dispersionless system. -/
def nuevo4DLaxL (u v : cS 4 → ℝ) (χ : cS 5 → ℝ) (ξ : cS 5) : ℝ :=
  let st := ContactLaxPair.spacetimeProj ξ; let p := ξ 4
  cD [1] χ ξ + (v st / p ^ 2) * cD [0] χ ξ - (u st + 2 * v st / p) * cD [2] χ ξ -
    (cD [2] u st * p - cD [0] u st + cD [2] v st - cD [0] v st / p) * cD [4] χ ξ
theorem nuevo4DLaxL_def (u v : cS 4 → ℝ) (χ : cS 5 → ℝ) : nuevo4DLaxL u v χ = fun ξ ↦
    let st := ContactLaxPair.spacetimeProj ξ; let p := ξ 4
    cD [1] χ ξ + (v st / p ^ 2) * cD [0] χ ξ - (u st + 2 * v st / p) * cD [2] χ ξ -
      (cD [2] u st * p - cD [0] u st + cD [2] v st - cD [0] v st / p) * cD [4] χ ξ := (rfl)
@[simp] theorem nuevo4DLaxL_apply (u v : cS 4 → ℝ) (χ : cS 5 → ℝ) (ξ : cS 5) :
    nuevo4DLaxL u v χ ξ =
      let st := ContactLaxPair.spacetimeProj ξ; let p := ξ 4
      cD [1] χ ξ + (v st / p ^ 2) * cD [0] χ ξ - (u st + 2 * v st / p) * cD [2] χ ξ -
        (cD [2] u st * p - cD [0] u st + cD [2] v st - cD [0] v st / p) * cD [4] χ ξ := (rfl)

/-- Second explicit Lax operator $M(\chi)$ of the $(3+1)$D dispersionless system. -/
def nuevo4DLaxM (c : ℝ) (v w r q s : cS 4 → ℝ) (χ : cS 5 → ℝ) (ξ : cS 5) : ℝ :=
  let st := ContactLaxPair.spacetimeProj ξ; let p := ξ 4
  cD [3] χ ξ - (2 * r st * p + w st - q st / p ^ 2 - 2 * c * v st ^ 2 / p ^ 3) * cD [0] χ ξ +
    (r st * p ^ 2 - s st - 2 * q st / p - 3 * c * v st ^ 2 / p ^ 2) * cD [2] χ ξ -
    (cD [2] r st * p ^ 3 + (cD [2] w st - cD [0] r st) * p ^ 2 + (cD [2] s st - cD [0] w st) * p +
      cD [2] q st - cD [0] s st + (2 * c * v st * cD [2] v st - cD [0] q st) / p -
      2 * c * v st * cD [0] v st / p ^ 2) * cD [4] χ ξ
theorem nuevo4DLaxM_def (c : ℝ) (v w r q s : cS 4 → ℝ) (χ : cS 5 → ℝ) :
    nuevo4DLaxM c v w r q s χ = fun ξ ↦
      let st := ContactLaxPair.spacetimeProj ξ; let p := ξ 4
      cD [3] χ ξ - (2 * r st * p + w st - q st / p ^ 2 - 2 * c * v st ^ 2 / p ^ 3) * cD [0] χ ξ +
        (r st * p ^ 2 - s st - 2 * q st / p - 3 * c * v st ^ 2 / p ^ 2) * cD [2] χ ξ -
        (cD [2] r st * p ^ 3 + (cD [2] w st - cD [0] r st) * p ^ 2 +
          (cD [2] s st - cD [0] w st) * p + cD [2] q st - cD [0] s st +
          (2 * c * v st * cD [2] v st - cD [0] q st) / p -
          2 * c * v st * cD [0] v st / p ^ 2) * cD [4] χ ξ := (rfl)
@[simp] theorem nuevo4DLaxM_apply (c : ℝ) (v w r q s : cS 4 → ℝ) (χ : cS 5 → ℝ) (ξ : cS 5) :
    nuevo4DLaxM c v w r q s χ ξ =
      let st := ContactLaxPair.spacetimeProj ξ; let p := ξ 4
      cD [3] χ ξ - (2 * r st * p + w st - q st / p ^ 2 - 2 * c * v st ^ 2 / p ^ 3) * cD [0] χ ξ +
        (r st * p ^ 2 - s st - 2 * q st / p - 3 * c * v st ^ 2 / p ^ 2) * cD [2] χ ξ -
        (cD [2] r st * p ^ 3 + (cD [2] w st - cD [0] r st) * p ^ 2 +
          (cD [2] s st - cD [0] w st) * p + cD [2] q st - cD [0] s st +
          (2 * c * v st * cD [2] v st - cD [0] q st) / p -
          2 * c * v st * cD [0] v st / p ^ 2) * cD [4] χ ξ := (rfl)

/-- Local $C^2$ compatibility $[L, M]\chi = 0$ of the explicit $(3+1)$D Lax operators on the
spectral lift of $\Omega_4$. -/
def IsCompatibleNuevo4DLaxPairOn (c : ℝ) (u v w r q s : cS 4 → ℝ) (Ω₄ : Set (cS 4)) : Prop :=
  ∀ χ : cS 5 → ℝ, ContDiffOn ℝ 2 χ (spectralLift Ω₄) → ∀ ξ ∈ spectralLift Ω₄,
    nuevo4DLaxL u v (nuevo4DLaxM c v w r q s χ) ξ =
      nuevo4DLaxM c v w r q s (nuevo4DLaxL u v χ) ξ
theorem isCompatibleNuevo4DLaxPairOn_def (c : ℝ) (u v w r q s : cS 4 → ℝ) (Ω₄ : Set (cS 4)) :
    IsCompatibleNuevo4DLaxPairOn c u v w r q s Ω₄ =
      (∀ χ : cS 5 → ℝ, ContDiffOn ℝ 2 χ (spectralLift Ω₄) → ∀ ξ ∈ spectralLift Ω₄,
        nuevo4DLaxL u v (nuevo4DLaxM c v w r q s χ) ξ =
          nuevo4DLaxM c v w r q s (nuevo4DLaxL u v χ) ξ) := (rfl)
@[simp] theorem isCompatibleNuevo4DLaxPairOn_iff (c : ℝ) (u v w r q s : cS 4 → ℝ)
    (Ω₄ : Set (cS 4)) : IsCompatibleNuevo4DLaxPairOn c u v w r q s Ω₄ ↔
      ∀ χ : cS 5 → ℝ, ContDiffOn ℝ 2 χ (spectralLift Ω₄) → ∀ ξ ∈ spectralLift Ω₄,
        nuevo4DLaxL u v (nuevo4DLaxM c v w r q s χ) ξ =
          nuevo4DLaxM c v w r q s (nuevo4DLaxL u v χ) ξ := Iff.rfl

/-- Classical $C^2$ solution of Sergyeyev's $(3+1)$D four-component system on $\Omega_4$. -/
def IsSergyeyevExample1SolutionOn (u v w r : cS 4 → ℝ) (Ω₄ : Set (cS 4)) : Prop :=
  ContDiffOn ℝ 2 u Ω₄ ∧ ContDiffOn ℝ 2 v Ω₄ ∧ ContDiffOn ℝ 2 w Ω₄ ∧ ContDiffOn ℝ 2 r Ω₄ ∧
    ∀ ξ ∈ Ω₄,
      (cD [3] u ξ = 2 * r ξ * cD [0] v ξ + v ξ * cD [0] r ξ + w ξ * cD [0] u ξ -
        2 * v ξ * cD [2] w ξ) ∧
      (cD [3] v ξ = v ξ * cD [0] w ξ + w ξ * cD [0] v ξ) ∧
      (cD [1] w ξ = -2 * r ξ * cD [0] u ξ + r ξ * cD [2] v ξ + 2 * v ξ * cD [2] r ξ +
        u ξ * cD [2] w ξ) ∧ (cD [1] r ξ = r ξ * cD [2] u ξ + u ξ * cD [2] r ξ)
theorem isSergyeyevExample1SolutionOn_def (u v w r : cS 4 → ℝ) (Ω₄ : Set (cS 4)) :
    IsSergyeyevExample1SolutionOn u v w r Ω₄ = (ContDiffOn ℝ 2 u Ω₄ ∧ ContDiffOn ℝ 2 v Ω₄ ∧
      ContDiffOn ℝ 2 w Ω₄ ∧ ContDiffOn ℝ 2 r Ω₄ ∧ ∀ ξ ∈ Ω₄,
        (cD [3] u ξ = 2 * r ξ * cD [0] v ξ + v ξ * cD [0] r ξ + w ξ * cD [0] u ξ -
          2 * v ξ * cD [2] w ξ) ∧
        (cD [3] v ξ = v ξ * cD [0] w ξ + w ξ * cD [0] v ξ) ∧
        (cD [1] w ξ = -2 * r ξ * cD [0] u ξ + r ξ * cD [2] v ξ + 2 * v ξ * cD [2] r ξ +
          u ξ * cD [2] w ξ) ∧ (cD [1] r ξ = r ξ * cD [2] u ξ + u ξ * cD [2] r ξ)) := (rfl)
@[simp] theorem isSergyeyevExample1SolutionOn_iff (u v w r : cS 4 → ℝ) (Ω₄ : Set (cS 4)) :
    IsSergyeyevExample1SolutionOn u v w r Ω₄ ↔ ContDiffOn ℝ 2 u Ω₄ ∧ ContDiffOn ℝ 2 v Ω₄ ∧
      ContDiffOn ℝ 2 w Ω₄ ∧ ContDiffOn ℝ 2 r Ω₄ ∧ ∀ ξ ∈ Ω₄,
        (cD [3] u ξ = 2 * r ξ * cD [0] v ξ + v ξ * cD [0] r ξ + w ξ * cD [0] u ξ -
          2 * v ξ * cD [2] w ξ) ∧
        (cD [3] v ξ = v ξ * cD [0] w ξ + w ξ * cD [0] v ξ) ∧
        (cD [1] w ξ = -2 * r ξ * cD [0] u ξ + r ξ * cD [2] v ξ + 2 * v ξ * cD [2] r ξ +
          u ξ * cD [2] w ξ) ∧ (cD [1] r ξ = r ξ * cD [2] u ξ + u ξ * cD [2] r ξ) := Iff.rfl

/-- Classical $C^2$ solution of the $(2+1)$D reduced five-field system with $r = 1$ on
$\Omega_3 \subseteq \mathbb{R}^3$. -/
def IsNuevo3DSolutionOn (c : ℝ) (u v w q s : cS 3 → ℝ) (Ω₃ : Set (cS 3)) : Prop :=
  ContDiffOn ℝ 2 u Ω₃ ∧ ContDiffOn ℝ 2 v Ω₃ ∧ ContDiffOn ℝ 2 w Ω₃ ∧ ContDiffOn ℝ 2 q Ω₃ ∧
    ContDiffOn ℝ 2 s Ω₃ ∧ (∀ η ∈ Ω₃, v η ≠ 0) ∧ ∀ η ∈ Ω₃,
      (cD [2] u η = w η * cD [0] u η + cD [1] s η + 2 * cD [0] v η) ∧
      (cD [2] v η = v η * cD [0] w η + w η * cD [0] v η + cD [1] q η) ∧
      (cD [1] w η = -2 * cD [0] u η) ∧
      (cD [0] q η = 2 * c * v η * cD [0] u η + (q η / v η) * cD [0] v η) ∧
      (cD [0] s η = -2 * c * cD [1] v η + (q η / v η) * cD [0] u η)
theorem isNuevo3DSolutionOn_def (c : ℝ) (u v w q s : cS 3 → ℝ) (Ω₃ : Set (cS 3)) :
    IsNuevo3DSolutionOn c u v w q s Ω₃ = (ContDiffOn ℝ 2 u Ω₃ ∧ ContDiffOn ℝ 2 v Ω₃ ∧
      ContDiffOn ℝ 2 w Ω₃ ∧ ContDiffOn ℝ 2 q Ω₃ ∧ ContDiffOn ℝ 2 s Ω₃ ∧
      (∀ η ∈ Ω₃, v η ≠ 0) ∧ ∀ η ∈ Ω₃,
        (cD [2] u η = w η * cD [0] u η + cD [1] s η + 2 * cD [0] v η) ∧
        (cD [2] v η = v η * cD [0] w η + w η * cD [0] v η + cD [1] q η) ∧
        (cD [1] w η = -2 * cD [0] u η) ∧
        (cD [0] q η = 2 * c * v η * cD [0] u η + (q η / v η) * cD [0] v η) ∧
        (cD [0] s η = -2 * c * cD [1] v η + (q η / v η) * cD [0] u η)) := (rfl)
@[simp] theorem isNuevo3DSolutionOn_iff (c : ℝ) (u v w q s : cS 3 → ℝ) (Ω₃ : Set (cS 3)) :
    IsNuevo3DSolutionOn c u v w q s Ω₃ ↔ ContDiffOn ℝ 2 u Ω₃ ∧ ContDiffOn ℝ 2 v Ω₃ ∧
      ContDiffOn ℝ 2 w Ω₃ ∧ ContDiffOn ℝ 2 q Ω₃ ∧ ContDiffOn ℝ 2 s Ω₃ ∧
      (∀ η ∈ Ω₃, v η ≠ 0) ∧ ∀ η ∈ Ω₃,
        (cD [2] u η = w η * cD [0] u η + cD [1] s η + 2 * cD [0] v η) ∧
        (cD [2] v η = v η * cD [0] w η + w η * cD [0] v η + cD [1] q η) ∧
        (cD [1] w η = -2 * cD [0] u η) ∧
        (cD [0] q η = 2 * c * v η * cD [0] u η + (q η / v η) * cD [0] v η) ∧
        (cD [0] s η = -2 * c * cD [1] v η + (q η / v η) * cD [0] u η) := Iff.rfl

/-- Classical solution of the intermediate $(2+1)$D potential system for $(U, S, W)$ on
$\Omega_3 \subseteq \mathbb{R}^3$. -/
def IsSUWSolutionOn (δ : ℝ) (U S W : cS 3 → ℝ) (Ω₃ : Set (cS 3)) : Prop :=
  ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 3 S Ω₃ ∧ ContDiffOn ℝ 2 W Ω₃ ∧ ∀ η ∈ Ω₃,
    (cD [2] U η = -2 * cD [0] (fun r ↦ U r * cD [0] S r) η -
      2 * cD [1] (fun r ↦ U r * cD [1] S r) η) ∧ (cD [0] W η = cD [1] U η) ∧
    (cD [1] (cD [2] S) η = -2 * cD [0] S η * cD [1] (cD [0] S) η + (1 / 2 : ℝ) * δ * cD [1] W η -
      2 * cD [1] S η * cD [1] (cD [1] S) η + (1 / 2 : ℝ) * δ * cD [0] U η)
theorem isSUWSolutionOn_def (δ : ℝ) (U S W : cS 3 → ℝ) (Ω₃ : Set (cS 3)) :
    IsSUWSolutionOn δ U S W Ω₃ = (ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 3 S Ω₃ ∧
      ContDiffOn ℝ 2 W Ω₃ ∧ ∀ η ∈ Ω₃,
        (cD [2] U η = -2 * cD [0] (fun r ↦ U r * cD [0] S r) η -
          2 * cD [1] (fun r ↦ U r * cD [1] S r) η) ∧ (cD [0] W η = cD [1] U η) ∧
        (cD [1] (cD [2] S) η = -2 * cD [0] S η * cD [1] (cD [0] S) η +
          (1 / 2 : ℝ) * δ * cD [1] W η - 2 * cD [1] S η * cD [1] (cD [1] S) η +
          (1 / 2 : ℝ) * δ * cD [0] U η)) := (rfl)
@[simp] theorem isSUWSolutionOn_iff (δ : ℝ) (U S W : cS 3 → ℝ) (Ω₃ : Set (cS 3)) :
    IsSUWSolutionOn δ U S W Ω₃ ↔ ContDiffOn ℝ 2 U Ω₃ ∧ ContDiffOn ℝ 3 S Ω₃ ∧
      ContDiffOn ℝ 2 W Ω₃ ∧ ∀ η ∈ Ω₃,
        (cD [2] U η = -2 * cD [0] (fun r ↦ U r * cD [0] S r) η -
          2 * cD [1] (fun r ↦ U r * cD [1] S r) η) ∧ (cD [0] W η = cD [1] U η) ∧
        (cD [1] (cD [2] S) η = -2 * cD [0] S η * cD [1] (cD [0] S) η +
          (1 / 2 : ℝ) * δ * cD [1] W η - 2 * cD [1] S η * cD [1] (cD [1] S) η +
          (1 / 2 : ℝ) * δ * cD [0] U η) := Iff.rfl

/-- Substitution $u = S_y$ reducing the $(2+1)$D five-field system to $(U, S, W)$. -/
def subU (S : cS 3 → ℝ) (η : cS 3) : ℝ := cD [1] S η
theorem subU_def (S : cS 3 → ℝ) : subU S = fun η ↦ cD [1] S η := (rfl)
@[simp] theorem subU_apply (S : cS 3 → ℝ) (η : cS 3) : subU S η = cD [1] S η := (rfl)
theorem contDiffOn_subU {S : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hS : ContDiffOn ℝ 3 S Ω₃) : ContDiffOn ℝ 2 (subU S) Ω₃ :=
  ContactLaxPair.contDiffOn_coordinateDeriv_singleton hΩ₃
    ((by norm_num : ((2 : ℕ∞) + 1 : WithTop ℕ∞) = 3) ▸ hS) 1

/-- Substitution $v = \frac{1}{4}\delta U$ reducing the $(2+1)$D five-field system to $(U, S, W)$.
-/
def subV (δ : ℝ) (U : cS 3 → ℝ) (η : cS 3) : ℝ := (1 / 4 : ℝ) * δ * U η
theorem subV_def (δ : ℝ) (U : cS 3 → ℝ) : subV δ U = fun η ↦ (1 / 4 : ℝ) * δ * U η := (rfl)
@[simp] theorem subV_apply (δ : ℝ) (U : cS 3 → ℝ) (η : cS 3) :
    subV δ U η = (1 / 4 : ℝ) * δ * U η := (rfl)
theorem contDiffOn_subV {n : WithTop ℕ∞} {δ : ℝ} {U : cS 3 → ℝ} {Ω₃ : Set (cS 3)}
    (hU : ContDiffOn ℝ n U Ω₃) : ContDiffOn ℝ n (subV δ U) Ω₃ := contDiffOn_const.mul hU

/-- Substitution $w = -2 S_x$ reducing the $(2+1)$D five-field system to $(U, S, W)$. -/
def subW (S : cS 3 → ℝ) (η : cS 3) : ℝ := -2 * cD [0] S η
theorem subW_def (S : cS 3 → ℝ) : subW S = fun η ↦ -2 * cD [0] S η := (rfl)
@[simp] theorem subW_apply (S : cS 3 → ℝ) (η : cS 3) : subW S η = -2 * cD [0] S η := (rfl)
theorem contDiffOn_subW {S : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hS : ContDiffOn ℝ 3 S Ω₃) : ContDiffOn ℝ 2 (subW S) Ω₃ :=
  contDiffOn_const.mul <| ContactLaxPair.contDiffOn_coordinateDeriv_singleton hΩ₃
    ((by norm_num : ((2 : ℕ∞) + 1 : WithTop ℕ∞) = 3) ▸ hS) 0

/-- Substitution $q = -\frac{1}{2}\delta U S_y$ reducing the $(2+1)$D five-field system to
$(U, S, W)$. -/
def subQ (δ : ℝ) (U S : cS 3 → ℝ) (η : cS 3) : ℝ := -(1 / 2 : ℝ) * δ * U η * cD [1] S η
theorem subQ_def (δ : ℝ) (U S : cS 3 → ℝ) :
    subQ δ U S = fun η ↦ -(1 / 2 : ℝ) * δ * U η * cD [1] S η := (rfl)
@[simp] theorem subQ_apply (δ : ℝ) (U S : cS 3 → ℝ) (η : cS 3) :
    subQ δ U S η = -(1 / 2 : ℝ) * δ * U η * cD [1] S η := (rfl)
theorem contDiffOn_subQ {δ : ℝ} {U S : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hU : ContDiffOn ℝ 2 U Ω₃) (hS : ContDiffOn ℝ 3 S Ω₃) : ContDiffOn ℝ 2 (subQ δ U S) Ω₃ :=
  (contDiffOn_const.mul hU).mul <| ContactLaxPair.contDiffOn_coordinateDeriv_singleton hΩ₃
    ((by norm_num : ((2 : ℕ∞) + 1 : WithTop ℕ∞) = 3) ▸ hS) 1

/-- Substitution $s = \frac{1}{2}\delta W - S_y^2$ reducing the $(2+1)$D five-field system to
$(U, S, W)$. -/
def subS (δ : ℝ) (S W : cS 3 → ℝ) (η : cS 3) : ℝ := (1 / 2 : ℝ) * δ * W η - cD [1] S η ^ 2
theorem subS_def (δ : ℝ) (S W : cS 3 → ℝ) :
    subS δ S W = fun η ↦ (1 / 2 : ℝ) * δ * W η - cD [1] S η ^ 2 := (rfl)
@[simp] theorem subS_apply (δ : ℝ) (S W : cS 3 → ℝ) (η : cS 3) :
    subS δ S W η = (1 / 2 : ℝ) * δ * W η - cD [1] S η ^ 2 := (rfl)
theorem contDiffOn_subS {δ : ℝ} {S W : cS 3 → ℝ} {Ω₃ : Set (cS 3)} (hΩ₃ : IsOpen Ω₃)
    (hS : ContDiffOn ℝ 3 S Ω₃) (hW : ContDiffOn ℝ 2 W Ω₃) : ContDiffOn ℝ 2 (subS δ S W) Ω₃ :=
  (contDiffOn_const.mul hW).sub <| (ContactLaxPair.contDiffOn_coordinateDeriv_singleton hΩ₃
    ((by norm_num : ((2 : ℕ∞) + 1 : WithTop ℕ∞) = 3) ▸ hS) 1).pow 2

/-- First $(2+1)$D Hamiltonian Lax function $f_0 = u + v/p$ on $(x, y, t, p) \in \mathbb{R}^4$.
-/
def nuevo3DF (u v : cS 3 → ℝ) (η : cS 4) : ℝ := u (dropP3 η) + v (dropP3 η) / η 3
theorem nuevo3DF_def (u v : cS 3 → ℝ) :
    nuevo3DF u v = fun η ↦ u (dropP3 η) + v (dropP3 η) / η 3 := (rfl)
@[simp] theorem nuevo3DF_apply (u v : cS 3 → ℝ) (η : cS 4) :
    nuevo3DF u v η = u (dropP3 η) + v (dropP3 η) / η 3 := (rfl)
theorem contDiffOn_nuevo3DF {n : WithTop ℕ∞} {u v : cS 3 → ℝ} {Ω₃ : Set (cS 3)}
    (hu : ContDiffOn ℝ n u Ω₃) (hv : ContDiffOn ℝ n v Ω₃) :
    ContDiffOn ℝ n (nuevo3DF u v) (spectralLift3 Ω₃) := by
  have hdp : Set.MapsTo dropP3 (spectralLift3 Ω₃) Ω₃ := fun _ h ↦ h.1
  have hu' := hu.comp dropP3.contDiff.contDiffOn hdp
  have hv' := hv.comp dropP3.contDiff.contDiffOn hdp
  have hp : ContDiffOn ℝ n (fun η : cS 4 ↦ η 3) (spectralLift3 Ω₃) :=
    (coordCLM 4 3).contDiff.contDiffOn
  rw [nuevo3DF_def]; exact hu'.add (hv'.div hp fun _ hη ↦ hη.2)
theorem nuevo3DF_comp_dropZSpectralProj (u v : cS 3 → ℝ) (ξ : cS 5) :
    nuevo3DF u v (ContactLaxPair.dropZSpectralProj ξ) =
      nuevo4DF (fun x ↦ u (dropZ3 x)) (fun x ↦ v (dropZ3 x)) ξ := by
  simp [dropP3_dropZSpectralProj]

/-- Second $(2+1)$D Hamiltonian Lax function $g_0 = p^2 + wp + s + q/p + cv^2/p^2$ (with $r =
1$) on $(x, y, t, p) \in \mathbb{R}^4$. -/
def nuevo3DG (c : ℝ) (v w q s : cS 3 → ℝ) (η : cS 4) : ℝ :=
  η 3 ^ 2 + w (dropP3 η) * η 3 + s (dropP3 η) + q (dropP3 η) / η 3 +
    c * v (dropP3 η) ^ 2 / η 3 ^ 2
theorem nuevo3DG_def (c : ℝ) (v w q s : cS 3 → ℝ) : nuevo3DG c v w q s = fun η ↦
    η 3 ^ 2 + w (dropP3 η) * η 3 + s (dropP3 η) + q (dropP3 η) / η 3 +
      c * v (dropP3 η) ^ 2 / η 3 ^ 2 := (rfl)
@[simp] theorem nuevo3DG_apply (c : ℝ) (v w q s : cS 3 → ℝ) (η : cS 4) :
    nuevo3DG c v w q s η = η 3 ^ 2 + w (dropP3 η) * η 3 + s (dropP3 η) + q (dropP3 η) / η 3 +
      c * v (dropP3 η) ^ 2 / η 3 ^ 2 := (rfl)
theorem contDiffOn_nuevo3DG {n : WithTop ℕ∞} {c : ℝ} {v w q s : cS 3 → ℝ} {Ω₃ : Set (cS 3)}
    (hv : ContDiffOn ℝ n v Ω₃) (hw : ContDiffOn ℝ n w Ω₃) (hq : ContDiffOn ℝ n q Ω₃)
    (hs : ContDiffOn ℝ n s Ω₃) : ContDiffOn ℝ n (nuevo3DG c v w q s) (spectralLift3 Ω₃) := by
  have hdp : Set.MapsTo dropP3 (spectralLift3 Ω₃) Ω₃ := fun _ h ↦ h.1
  have hv' := hv.comp dropP3.contDiff.contDiffOn hdp
  have hw' := hw.comp dropP3.contDiff.contDiffOn hdp
  have hq' := hq.comp dropP3.contDiff.contDiffOn hdp
  have hs' := hs.comp dropP3.contDiff.contDiffOn hdp
  have hp : ContDiffOn ℝ n (fun η : cS 4 ↦ η 3) (spectralLift3 Ω₃) :=
    (coordCLM 4 3).contDiff.contDiffOn
  rw [nuevo3DG_def]
  exact (((((hp.pow 2).add (hw'.mul hp)).add hs').add (hq'.div hp fun _ hη ↦ hη.2)).add
    ((contDiffOn_const.mul (hv'.pow 2)).div (hp.pow 2) fun _ hη ↦ pow_ne_zero 2 hη.2))
theorem nuevo3DG_comp_dropZSpectralProj (c : ℝ) (v w q s : cS 3 → ℝ) (ξ : cS 5) :
    nuevo3DG c v w q s (ContactLaxPair.dropZSpectralProj ξ) =
      nuevo4DG c (fun x ↦ v (dropZ3 x)) (fun x ↦ w (dropZ3 x)) (fun _ ↦ 1)
        (fun x ↦ q (dropZ3 x)) (fun x ↦ s (dropZ3 x)) ξ := by
  simp [dropP3_dropZSpectralProj]

end Papers.arxiv_2310_15535
