module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng Xiong, Haiping Hu, "Graph
   Morphology of Non-Hermitian Bands", arXiv:2311.14921 (v1), https://arxiv.org/abs/2311.14921.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Shared Definitions for Non-Bloch Spectral Graphs, Potentials, and Edge Matrices

Core definitions and basic API for the algebraic framework of Yuncheng Xiong and Haiping Hu,
*Graph Morphology of Non-Hermitian Bands* (`arXiv:2311.14921v1`):

- Laurent characteristic polynomials (`chpLaurent`), sorted root moduli (`sortedRootNorms`,
  `nthRootNorm`), spectral graphs (`spectralGraph`), generalized Brillouin zones (`gbz`),
  and rescaled spectra (`rescaledSpectrum`, Eq. (2)).
- Integral and local spectral potentials (`integralPotential`, `localPotential`, Eq. (3),
  SM Sec. (I) `\label{eqSM:potential_local}`).
- One-sided normal directional derivatives and linear density of states (`HasOneSidedDeriv`,
  `HasLinearDOS`, SM Sec. (II) `\label{eqSM:lineDOS}`).
- Pauli matrices via `TauCeti.pauli` and the block edge matrix (`edgeMatrix`, `edgeMatrixOne`,
  Eq. (8), SM Sec. (IV) `\label{eqSM:Medge}`).
-/

public section

namespace Papers.arxiv_2311_14921

open Polynomial Complex Matrix
open scoped Real

/-! ### Characteristic Polynomials and Root Moduli -/

/-- The Laurent characteristic polynomial `f(E, β) = det(H(β) - E I)` of an `m`-band
1D Bloch Hamiltonian `H` over `LaurentPolynomial ℂ` (Eq. (1); SM Sec. (I) `\label{chp}`). -/
noncomputable def chpLaurent {m : ℕ}
    (H : Matrix (Fin m) (Fin m) (LaurentPolynomial ℂ)) (E : ℂ) : LaurentPolynomial ℂ :=
  (H - LaurentPolynomial.C E • (1 : Matrix (Fin m) (Fin m) (LaurentPolynomial ℂ))).det

lemma chpLaurent_def {m : ℕ}
    (H : Matrix (Fin m) (Fin m) (LaurentPolynomial ℂ)) (E : ℂ) :
    chpLaurent H E =
      (H - LaurentPolynomial.C E • (1 : Matrix (Fin m) (Fin m) (LaurentPolynomial ℂ))).det := by
  rfl

/-- The ascending list of moduli `|β₁| ≤ |β₂| ≤ ⋯ ≤ |β_{p+q}|` of the complex roots
(counted with multiplicity) of a polynomial `P : ℂ[X]`. -/
noncomputable def sortedRootNorms (P : ℂ[X]) : List ℝ :=
  let _ := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
  (P.roots.map fun z : ℂ => ‖z‖).sort (· ≤ ·)

lemma sortedRootNorms_def (P : ℂ[X]) :
    sortedRootNorms P =
      (let _ := Classical.decRel (· ≤ · : ℝ → ℝ → Prop)
       (P.roots.map fun z : ℂ => ‖z‖).sort (· ≤ ·)) := by
  rfl

/-- The multiset underlying `sortedRootNorms P` equals `P.roots.map (‖·‖)`. -/
@[simp]
lemma sortedRootNorms_coe (P : ℂ[X]) :
    (sortedRootNorms P : Multiset ℝ) = P.roots.map (fun z : ℂ => ‖z‖) := by
  classical
  simp [sortedRootNorms]

/-- `sortedRootNorms P` is sorted in non-decreasing order. -/
lemma sortedRootNorms_pairwise (P : ℂ[X]) : (sortedRootNorms P).Pairwise (· ≤ ·) := by
  classical
  exact Multiset.pairwise_sort (P.roots.map fun z : ℂ => ‖z‖) (· ≤ ·)

/-- For any complex polynomial `P`, `sortedRootNorms P` has length `P.natDegree`. -/
@[simp]
lemma length_sortedRootNorms (P : ℂ[X]) :
    (sortedRootNorms P).length = P.natDegree := by
  have hcard : ((sortedRootNorms P : Multiset ℝ)).card = (P.roots.map fun z : ℂ => ‖z‖).card := by
    rw [sortedRootNorms_coe]
  rw [Multiset.coe_card, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree (p := P)] at hcard
  exact hcard

/-- Every entry of `sortedRootNorms P` is non-negative. -/
lemma sortedRootNorms_nonneg (P : ℂ[X]) {r : ℝ} (hr : r ∈ sortedRootNorms P) : 0 ≤ r := by
  have hr' : r ∈ (sortedRootNorms P : Multiset ℝ) := hr
  rw [sortedRootNorms_coe, Multiset.mem_map] at hr'
  rcases hr' with ⟨z, _, rfl⟩
  exact norm_nonneg z

/-- Membership in `sortedRootNorms P` is equivalent to being the norm of a root of `P`. -/
lemma mem_sortedRootNorms_iff {P : ℂ[X]} (hP : P ≠ 0) {r : ℝ} :
    r ∈ sortedRootNorms P ↔ ∃ z : ℂ, P.IsRoot z ∧ ‖z‖ = r := by
  change r ∈ (sortedRootNorms P : Multiset ℝ) ↔ _
  rw [sortedRootNorms_coe, Multiset.mem_map]
  simp [Polynomial.mem_roots hP]

/-- The `k`-th smallest root modulus (0-indexed; defaults to `0` if `k ≥ deg P`).
Thus the paper's 1-indexed `|β_p|` and `|β_{p+1}|` are `nthRootNorm P (p - 1)` and
`nthRootNorm P p`. -/
noncomputable def nthRootNorm (P : ℂ[X]) (k : ℕ) : ℝ :=
  (sortedRootNorms P).getD k 0

lemma nthRootNorm_def (P : ℂ[X]) (k : ℕ) :
    nthRootNorm P k = (sortedRootNorms P).getD k 0 := by
  rfl

lemma nthRootNorm_eq_getElem {P : ℂ[X]} {k : ℕ} (hk : k < (sortedRootNorms P).length) :
    nthRootNorm P k = (sortedRootNorms P)[k] := by
  simp [nthRootNorm_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

lemma nthRootNorm_nonneg (P : ℂ[X]) (k : ℕ) : 0 ≤ nthRootNorm P k := by
  by_cases hk : k < (sortedRootNorms P).length
  · rw [nthRootNorm_eq_getElem hk]
    exact sortedRootNorms_nonneg P (List.getElem_mem hk)
  · simp [nthRootNorm_def, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

lemma nthRootNorm_mono (P : ℂ[X]) {i j : ℕ} (hij : i ≤ j)
    (hj : j < (sortedRootNorms P).length) :
    nthRootNorm P i ≤ nthRootNorm P j := by
  have hi : i < (sortedRootNorms P).length := lt_of_le_of_lt hij hj
  rw [nthRootNorm_eq_getElem hi, nthRootNorm_eq_getElem hj]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (sortedRootNorms_pairwise P) i j hi hj hlt

lemma nthRootNorm_mem_sortedRootNorms {P : ℂ[X]} {k : ℕ}
    (hk : k < (sortedRootNorms P).length) :
    nthRootNorm P k ∈ sortedRootNorms P := by
  rw [nthRootNorm_eq_getElem hk]
  exact List.getElem_mem hk

/-! ### Spectral Graph, Generalized Brillouin Zone, and Rescaled Spectra -/

/-- The non-Bloch spectral graph condition `|β_p| = |β_{p+1}|` for a shifted characteristic
polynomial `P(β) = β^p f(E, β)` with `1 ≤ p < deg P`. -/
def InSpectralGraph (p : ℕ) (P : ℂ[X]) : Prop :=
  1 ≤ p ∧ p < P.natDegree ∧ nthRootNorm P (p - 1) = nthRootNorm P p

lemma inSpectralGraph_iff (p : ℕ) (P : ℂ[X]) :
    InSpectralGraph p P ↔
      1 ≤ p ∧ p < P.natDegree ∧ nthRootNorm P (p - 1) = nthRootNorm P p := by
  rfl

/-- The continuum OBC spectral graph `G_H = {E ∈ ℂ | |β_p(E)| = |β_{p+1}(E)|}` associated to
a family of shifted characteristic polynomials `P E = β^p f(E, β)`. -/
def spectralGraph (p : ℕ) (P : ℂ → ℂ[X]) : Set ℂ :=
  {E : ℂ | InSpectralGraph p (P E)}

@[simp]
lemma mem_spectralGraph_iff (p : ℕ) (P : ℂ → ℂ[X]) (E : ℂ) :
    E ∈ spectralGraph p P ↔ InSpectralGraph p (P E) := by
  rfl

/-- The generalized Brillouin zone (GBZ): the locus of complex Bloch factors `β` satisfying
`P(E, β) = 0` and `|β| = |β_p(E)| = |β_{p+1}(E)|` for some `E ∈ G_H`. -/
def gbz (p : ℕ) (P : ℂ → ℂ[X]) : Set ℂ :=
  {β : ℂ | ∃ E ∈ spectralGraph p P, (P E).IsRoot β ∧ ‖β‖ = nthRootNorm (P E) p}

@[simp]
lemma mem_gbz_iff (p : ℕ) (P : ℂ → ℂ[X]) (β : ℂ) :
    β ∈ gbz p P ↔ ∃ E ∈ spectralGraph p P, (P E).IsRoot β ∧ ‖β‖ = nthRootNorm (P E) p := by
  rfl

/-- The rescaled spectrum `Sp(R)` at radius `R > 0`: the union of the rescaled spectral loop
`{E | ∃ |z| = R, P_E(z) = 0}` and the region of non-vanishing spectral winding number
`#{j : |β_j(E)| < R} ≠ p` (Eq. (2)). -/
def rescaledSpectrum (p : ℕ) (P : ℂ → ℂ[X]) (R : ℝ) : Set ℂ :=
  {E : ℂ | (∃ z ∈ Metric.sphere (0 : ℂ) R, (P E).eval z = 0) ∨
    (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) (P E).roots).card ≠ p}

lemma mem_rescaledSpectrum_iff (p : ℕ) (P : ℂ → ℂ[X]) (R : ℝ) (E : ℂ) :
    E ∈ rescaledSpectrum p P R ↔
      (∃ z ∈ Metric.sphere (0 : ℂ) R, (P E).eval z = 0) ∨
      (@Multiset.filter ℂ (fun z : ℂ => ‖z‖ < R) (Classical.decPred _) (P E).roots).card ≠ p := by
  rfl

/-! ### Integral and Local Spectral Potentials -/

/-- The integral form of the Coulomb spectral potential at radius `R`
(SM Sec. (I) `\label{eqSM:potential_rpbc}`):
`Φ_int(E, R) = (1 / 2π) ∫_0^{2π} log |f(E, R e^{iθ})| dθ`, where `f(E, z) = z^{-p} P(z)`. -/
noncomputable def integralPotential (p : ℕ) (P : ℂ[X]) (R : ℝ) : ℝ :=
  Real.circleAverage (fun z : ℂ => Real.log ‖z ^ (-(p : ℤ)) * P.eval z‖) 0 R

lemma integralPotential_def (p : ℕ) (P : ℂ[X]) (R : ℝ) :
    integralPotential p P R =
      Real.circleAverage (fun z : ℂ => Real.log ‖z ^ (-(p : ℤ)) * P.eval z‖) 0 R := by
  rfl

/-- The local spectral potential function (Eq. (3); SM Sec. (I) `\label{eqSM:potential_local}`):
`Φ(E) = log |f_q(E)| + ∑_{j=p+1}^{p+q} log |β_j(E)|`, summing over the `q` roots of largest
moduli. -/
noncomputable def localPotential (p : ℕ) (P : ℂ[X]) : ℝ :=
  Real.log ‖P.leadingCoeff‖ + (((sortedRootNorms P).drop p).map Real.log).sum

lemma localPotential_def (p : ℕ) (P : ℂ[X]) :
    localPotential p P =
      Real.log ‖P.leadingCoeff‖ + (((sortedRootNorms P).drop p).map Real.log).sum := by
  rfl

/-! ### Normal Directional Derivatives and Linear Density of States -/

/-- One-sided directional derivative `∂_v Φ(E) = lim_{ε → 0⁺} (Φ(E + ε v) - Φ(E)) / ε`. -/
def HasOneSidedDeriv (Φ : ℂ → ℝ) (E v : ℂ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun ε : ℝ => (Φ (E + (ε : ℂ) * v) - Φ E) / ε)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds d)

lemma hasOneSidedDeriv_iff (Φ : ℂ → ℝ) (E v : ℂ) (d : ℝ) :
    HasOneSidedDeriv Φ E v d ↔
      Filter.Tendsto (fun ε : ℝ => (Φ (E + (ε : ℂ) * v) - Φ E) / ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
  rfl

/-- Linear density of states along a spectral arc at `E` with opposing unit normal vectors
`nPlus` and `nMinus` (SM Sec. (II) `\label{eqSM:lineDOS}`, Fig. S1):
`dρ/dE = (1 / 2π) (∂Φ/∂n₊ + ∂Φ/∂n₋)`. -/
def HasLinearDOS (Φ : ℂ → ℝ) (E nPlus nMinus : ℂ) (val : ℝ) : Prop :=
  ∃ dPlus dMinus : ℝ,
    HasOneSidedDeriv Φ E nPlus dPlus ∧
    HasOneSidedDeriv Φ E nMinus dMinus ∧
    val = (1 / (2 * Real.pi)) * (dPlus + dMinus)

lemma hasLinearDOS_iff (Φ : ℂ → ℝ) (E nPlus nMinus : ℂ) (val : ℝ) :
    HasLinearDOS Φ E nPlus nMinus val ↔
      ∃ dPlus dMinus : ℝ,
        HasOneSidedDeriv Φ E nPlus dPlus ∧
        HasOneSidedDeriv Φ E nMinus dMinus ∧
        val = (1 / (2 * Real.pi)) * (dPlus + dMinus) := by
  rfl

/-! ### Pauli Matrices and the Isolated Edge-Mode Matrix `M_edge` -/

/-- The `2 × 2` identity matrix `σ₀`. -/
def pauli0 : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- The Pauli matrix `σ_x`, instantiated via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- The Pauli matrix `σ_y`, instantiated via `TauCeti.pauli`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- The Pauli matrix `σ_z`, instantiated via `TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

@[simp]
lemma pauli0_eq : pauli0 = !![(1 : ℂ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli0]

@[simp]
lemma pauliX_eq : pauliX = !![(0 : ℂ), 1; 1, 0] := by
  simp [pauliX, TauCeti.pauli_apply]

@[simp]
lemma pauliY_eq : pauliY = !![(0 : ℂ), -I; I, 0] := by
  simp [pauliY, TauCeti.pauli_apply]

@[simp]
lemma pauliZ_eq : pauliZ = !![(1 : ℂ), 0; 0, -1] := by
  simp [pauliZ, TauCeti.pauli_apply]

/-- The `ms × ms` block edge matrix `M_edge(E)` for an `m`-band Hamiltonian with right-hopping
range `s`, integrated counterclockwise along the circle `|β| = R`
(Eq. (8); SM Sec. (IV) `\label{eqSM:Medge}`):
`[M_edge]_{μν} = (1 / 2πi) ∮_{|β|=R} β^{μ - ν} (H(β) - E I_m)⁻¹ dβ / β`. -/
noncomputable def edgeMatrix (m s : ℕ) (H : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (E : ℂ) (R : ℝ) : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ :=
  Matrix.of fun (μ, a) (ν, b) =>
    (2 * Real.pi * I : ℂ)⁻¹ *
      ∮ β in C(0, R),
        β ^ ((μ : ℤ) - (ν : ℤ) - 1) *
          ((H β - E • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ a b)

lemma edgeMatrix_apply (m s : ℕ) (H : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (E : ℂ) (R : ℝ) (μ ν : Fin s) (a b : Fin m) :
    edgeMatrix m s H E R (μ, a) (ν, b) =
      (2 * Real.pi * I : ℂ)⁻¹ *
        ∮ β in C(0, R),
          β ^ ((μ : ℤ) - (ν : ℤ) - 1) *
            ((H β - E • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ a b) := by
  rfl

/-- The `s = 1` specialization of `edgeMatrix`: an `m × m` matrix whose `(a, b)` entry is
`(1 / 2πi) ∮_{|β|=R} β⁻¹ ((H(β) - E I_m)⁻¹)_{ab} dβ`
(SM `\label{eqSM:MedgeSSH}`). -/
noncomputable def edgeMatrixOne (m : ℕ) (H : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (E : ℂ) (R : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b =>
    (2 * Real.pi * I : ℂ)⁻¹ *
      ∮ β in C(0, R), β⁻¹ * ((H β - E • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ a b)

lemma edgeMatrixOne_apply (m : ℕ) (H : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (E : ℂ) (R : ℝ) (a b : Fin m) :
    edgeMatrixOne m H E R a b =
      (2 * Real.pi * I : ℂ)⁻¹ *
        ∮ β in C(0, R), β⁻¹ * ((H β - E • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ a b) := by
  rfl

/-- `edgeMatrix m 1 H E R` coincides with `edgeMatrixOne m H E R` under `Fin 1 × Fin m ≃ Fin m`. -/
lemma edgeMatrix_one_eq_reindex (m : ℕ) (H : ℂ → Matrix (Fin m) (Fin m) ℂ) (E : ℂ) (R : ℝ) :
    (edgeMatrix m 1 H E R).reindex (Equiv.uniqueProd (Fin m) (Fin 1))
      (Equiv.uniqueProd (Fin m) (Fin 1)) = edgeMatrixOne m H E R := by
  ext a b
  simp [Matrix.reindex_apply, edgeMatrix_apply, edgeMatrixOne_apply]

/-- Consequently, `det (edgeMatrix m 1 H E R) = det (edgeMatrixOne m H E R)`. -/
lemma det_edgeMatrix_one (m : ℕ) (H : ℂ → Matrix (Fin m) (Fin m) ℂ) (E : ℂ) (R : ℝ) :
    (edgeMatrix m 1 H E R).det = (edgeMatrixOne m H E R).det := by
  rw [← edgeMatrix_one_eq_reindex, Matrix.det_reindex_self]

end Papers.arxiv_2311_14921

end
