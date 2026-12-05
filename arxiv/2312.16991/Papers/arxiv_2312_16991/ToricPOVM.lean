module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2312_16991.ToricLattice

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Toric Code Computational-Basis Pauli Operators, Ancilla POVM, and `ℤ₂` Gauge Partition Sum

Formalizes the computational `Z`-eigenbasis bit-flip action `flipEdges`, Pauli string operators
`pauliZString` and `pauliXString`, stabilizer generators `plaquetteOp` and `vertexOp`, the
ancilla-mediated plaquette measurement circuit `ancillaMeasKraus` and multi-plaquette POVM
`toricPOVMKraus` with completeness, and the 2D `ℤ₂` gauge theory partition functions
`toricDefectZ` and `toricGaugeZ` with their exact closed-form evaluations on the `L × L` periodic
torus (`2 ≤ L`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.flipEdges`, `pauliZString`, `pauliXString`, `plaquetteOp`,
  `vertexOp`: computational `Z`-basis Pauli-`Z`/`X` strings and toric code stabilizers.
- `Papers.arxiv_2312_16991.ancillaPauliZ`, `ancillaMeasKraus`, `toricPOVMKraus`: ancilla
  measurement circuit Kraus operator, Fig. S2b equivalence, and complete multi-plaquette POVM.
- `Papers.arxiv_2312_16991.toricDefectZ`, `toricGaugeZ`, `toricDefectZ_eq`,
  `toricGaugeZ_eq_cosh_mul_one_add_tanh`, `toricGaugeZ_eq_cosh_add_sinh`: 2D `ℤ₂` gauge
  partition functions and exact closed-form evaluations.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eq. (12) and
Supplemental Information Sec. SIII, Eqs. (S66)–(S68), (S73)–(S75), and Fig. S2.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Computational `Z`-Basis Operators and Ancilla POVM Circuit -/

/-- Bit-flip action of an edge subset `c` on a computational basis configuration `σ`. -/
def flipEdges {L : ℕ} (c : Finset (ToricEdge L)) (σ : ToricConfig L) : ToricConfig L :=
  fun e ↦ if e ∈ c then !σ e else σ e

/-- Definitional expansion of `flipEdges`. -/
theorem flipEdges_def {L : ℕ} (c : Finset (ToricEdge L)) (σ : ToricConfig L) :
    flipEdges c σ = fun e ↦ if e ∈ c then !σ e else σ e := by rfl

/-- Coordinatewise evaluation of `flipEdges`. -/
@[simp, grind =]
theorem flipEdges_apply {L : ℕ} (c : Finset (ToricEdge L)) (σ : ToricConfig L)
    (e : ToricEdge L) :
    flipEdges c σ e = if e ∈ c then !σ e else σ e := by rfl

/-- Flipping along the empty edge set is the identity. -/
@[simp]
theorem flipEdges_empty {L : ℕ} (σ : ToricConfig L) :
    flipEdges (∅ : Finset (ToricEdge L)) σ = σ := by ext e; simp

/-- Composing two `flipEdges` actions corresponds to `symmDiff`. -/
theorem flipEdges_flipEdges {L : ℕ} (c₁ c₂ : Finset (ToricEdge L)) (σ : ToricConfig L) :
    flipEdges c₁ (flipEdges c₂ σ) = flipEdges (symmDiff c₁ c₂) σ := by
  ext e; by_cases h1 : e ∈ c₁ <;> by_cases h2 : e ∈ c₂ <;> simp [h1, h2, Finset.mem_symmDiff]

/-- `flipEdges c` is an involution on `ToricConfig L`. -/
@[simp]
theorem flipEdges_self {L : ℕ} (c : Finset (ToricEdge L)) (σ : ToricConfig L) :
    flipEdges c (flipEdges c σ) = σ := by
  rw [flipEdges_flipEdges, symmDiff_self, Finset.bot_eq_empty, flipEdges_empty]

/-- Effect of `flipEdges c` on any Ising spin product `isingSpinProd A`. -/
theorem isingSpinProd_flipEdges {L : ℕ} (A c : Finset (ToricEdge L)) (σ : ToricConfig L) :
    ProbabilityTheory.isingSpinProd A (flipEdges c σ) =
      (-1 : ℝ) ^ (c ∩ A).card * ProbabilityTheory.isingSpinProd A σ := by
  rw [ProbabilityTheory.isingSpinProd_def, ProbabilityTheory.isingSpinProd_def]
  have hterm : ∀ e : ToricEdge L,
      ProbabilityTheory.isingSpin (flipEdges c σ e) =
        (if e ∈ c then (-1 : ℝ) else 1) * ProbabilityTheory.isingSpin (σ e) := fun e ↦ by
    rw [flipEdges_apply]
    split_ifs with he <;> [rw [ProbabilityTheory.isingSpin_not, neg_one_mul]; rw [one_mul]]
  simp_rw [hterm, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : A.filter (fun e ↦ e ∈ c) = c ∩ A := by ext e; simp [and_comm]
  rw [hfilt]

/-- Effect of `flipEdges c` on a plaquette spin product. -/
theorem isingSpinProd_plaquetteBoundary_flipEdges {L : ℕ} [NeZero L]
    (p : ToricSite L) (c : Finset (ToricEdge L)) (σ : ToricConfig L) :
    ProbabilityTheory.isingSpinProd (plaquetteBoundary p) (flipEdges c σ) =
      (if p ∈ coboundary c then -1 else 1) *
        ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ := by
  rw [isingSpinProd_flipEdges]
  by_cases h : p ∈ coboundary c
  · have ho : Odd (c ∩ plaquetteBoundary p).card := (mem_coboundary_iff c p).mp h
    simp [h, ho.neg_one_pow]
  · have he : Even (c ∩ plaquetteBoundary p).card :=
      Nat.not_odd_iff_even.mp ((not_congr (mem_coboundary_iff c p)).mp h)
    simp [h, he.neg_one_pow]

/-- Diagonal Pauli-`Z` string operator `Z_A` on `ToricConfig L`. -/
def pauliZString {L : ℕ} [NeZero L] (A : Finset (ToricEdge L)) :
    Matrix (ToricConfig L) (ToricConfig L) ℂ :=
  Matrix.diagonal fun σ ↦ (ProbabilityTheory.isingSpinProd A σ : ℂ)

/-- Definitional expansion of `pauliZString`. -/
theorem pauliZString_def {L : ℕ} [NeZero L] (A : Finset (ToricEdge L)) :
    pauliZString A = Matrix.diagonal fun σ ↦ (ProbabilityTheory.isingSpinProd A σ : ℂ) := by rfl

/-- Entrywise evaluation of `pauliZString`. -/
@[simp, grind =]
theorem pauliZString_apply {L : ℕ} [NeZero L] (A : Finset (ToricEdge L))
    (σ τ : ToricConfig L) :
    pauliZString A σ τ = if σ = τ then (ProbabilityTheory.isingSpinProd A σ : ℂ) else 0 := by
  rw [pauliZString_def, Matrix.diagonal_apply]

/-- `pauliZString ∅` is the identity matrix. -/
@[simp]
theorem pauliZString_empty {L : ℕ} [NeZero L] :
    pauliZString (∅ : Finset (ToricEdge L)) = 1 := by
  ext σ τ; simp [pauliZString_apply, Matrix.one_apply]

/-- `pauliZString A` is Hermitian. -/
@[simp]
theorem conjTranspose_pauliZString {L : ℕ} [NeZero L] (A : Finset (ToricEdge L)) :
    (pauliZString A)ᴴ = pauliZString A := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, pauliZString_apply, pauliZString_apply]
  by_cases h : σ = τ
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Multiplication of `pauliZString` operators corresponds to `symmDiff`. -/
theorem pauliZString_mul_pauliZString {L : ℕ} [NeZero L]
    (A B : Finset (ToricEdge L)) :
    pauliZString A * pauliZString B = pauliZString (symmDiff A B) := by
  rw [pauliZString_def, pauliZString_def, pauliZString_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext σ
  rw [← Complex.ofReal_mul, ProbabilityTheory.isingSpinProd_mul_isingSpinProd]

/-- Every `pauliZString A` squares to the identity matrix. -/
@[simp]
theorem pauliZString_mul_self {L : ℕ} [NeZero L] (A : Finset (ToricEdge L)) :
    pauliZString A * pauliZString A = 1 := by
  rw [pauliZString_mul_pauliZString, symmDiff_self, Finset.bot_eq_empty, pauliZString_empty]

/-- Permutation Pauli-`X` string operator `X_c` on `ToricConfig L`. -/
def pauliXString {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    Matrix (ToricConfig L) (ToricConfig L) ℂ :=
  Matrix.of fun σ τ ↦ if τ = flipEdges c σ then 1 else 0

/-- Definitional expansion of `pauliXString`. -/
theorem pauliXString_def {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    pauliXString c = Matrix.of fun σ τ ↦ if τ = flipEdges c σ then 1 else 0 := by rfl

/-- Entrywise evaluation of `pauliXString`. -/
@[simp, grind =]
theorem pauliXString_apply {L : ℕ} [NeZero L] (c : Finset (ToricEdge L))
    (σ τ : ToricConfig L) :
    pauliXString c σ τ = if τ = flipEdges c σ then 1 else 0 := by rfl

/-- `pauliXString ∅` is the identity matrix. -/
@[simp]
theorem pauliXString_empty {L : ℕ} [NeZero L] :
    pauliXString (∅ : Finset (ToricEdge L)) = 1 := by
  ext σ τ; simp [pauliXString_apply, Matrix.one_apply, eq_comm]

/-- `pauliXString c` is Hermitian. -/
@[simp]
theorem conjTranspose_pauliXString {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    (pauliXString c)ᴴ = pauliXString c := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, pauliXString_apply, pauliXString_apply]
  by_cases h : σ = flipEdges c τ
  · subst h; simp
  · have h' : τ ≠ flipEdges c σ := fun hτ ↦ h (by rw [hτ, flipEdges_self])
    simp [h, h']

/-- Multiplication of `pauliXString` operators corresponds to `symmDiff`. -/
theorem pauliXString_mul_pauliXString {L : ℕ} [NeZero L]
    (c₁ c₂ : Finset (ToricEdge L)) :
    pauliXString c₁ * pauliXString c₂ = pauliXString (symmDiff c₁ c₂) := by
  ext σ τ
  rw [Matrix.mul_apply, pauliXString_apply]
  simp only [pauliXString_apply]
  rw [Finset.sum_eq_single (flipEdges c₁ σ)]
  · simp [flipEdges_flipEdges, symmDiff_comm]
  · intro ρ _ hρ; simp [hρ]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every `pauliXString c` squares to the identity matrix. -/
@[simp]
theorem pauliXString_mul_self {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    pauliXString c * pauliXString c = 1 := by
  rw [pauliXString_mul_pauliXString, symmDiff_self, Finset.bot_eq_empty, pauliXString_empty]

/-- Exact Pauli commutation relation `X_c Z_A = (-1)^{|c ∩ A|} Z_A X_c`. -/
theorem pauliXString_mul_pauliZString {L : ℕ} [NeZero L]
    (c A : Finset (ToricEdge L)) :
    pauliXString c * pauliZString A =
      ((-1 : ℂ) ^ (c ∩ A).card) • (pauliZString A * pauliXString c) := by
  ext σ τ
  rw [pauliZString_def, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul,
    pauliXString_apply, smul_eq_mul]
  by_cases h : τ = flipEdges c σ
  · subst h
    simp [isingSpinProd_flipEdges]
  · simp [h]

/-- Plaquette stabilizer generator `B_p = ∏_{e ∈ ∂p} Z_e` (SI Eq. S66). -/
def plaquetteOp {L : ℕ} [NeZero L] (p : ToricSite L) :
    Matrix (ToricConfig L) (ToricConfig L) ℂ :=
  pauliZString (plaquetteBoundary p)

/-- Definitional expansion of `plaquetteOp`. -/
theorem plaquetteOp_def {L : ℕ} [NeZero L] (p : ToricSite L) :
    plaquetteOp p = pauliZString (plaquetteBoundary p) := by rfl

/-- Vertex star stabilizer generator `A_v = ∏_{e ∈ star v} X_e` (SI Eq. S66). -/
def vertexOp {L : ℕ} [NeZero L] (v : ToricSite L) :
    Matrix (ToricConfig L) (ToricConfig L) ℂ :=
  pauliXString (vertexStar v)

/-- Definitional expansion of `vertexOp`. -/
theorem vertexOp_def {L : ℕ} [NeZero L] (v : ToricSite L) :
    vertexOp v = pauliXString (vertexStar v) := by rfl

/-- Every vertex stabilizer `A_v` commutes with every plaquette stabilizer `B_p` when `2 ≤ L`. -/
theorem vertexOp_mul_plaquetteOp {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (v p : ToricSite L) :
    vertexOp v * plaquetteOp p = plaquetteOp p * vertexOp v := by
  rw [vertexOp_def, plaquetteOp_def, pauliXString_mul_pauliZString]
  have hnot : p ∉ coboundary (vertexStar v) := by simp [coboundary_vertexStar hL]
  rw [mem_coboundary_iff, Nat.not_odd_iff_even] at hnot
  rw [hnot.neg_one_pow, one_smul]

/-- Matrix exponential of any linear combination `∑ p ∈ S, w p • plaquetteOp p` equals the
diagonal matrix of exponentials. -/
theorem exp_sum_smul_plaquetteOp {L : ℕ} [NeZero L] (S : Finset (ToricSite L))
    (w : ToricSite L → ℂ) :
    NormedSpace.exp (∑ p ∈ S, w p • plaquetteOp p) =
      Matrix.diagonal fun σ ↦
        Complex.exp (∑ p ∈ S,
          w p * (ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ : ℂ)) := by
  have hdiag : (∑ p ∈ S, w p • plaquetteOp p) =
      Matrix.diagonal fun σ ↦
        ∑ p ∈ S, w p * (ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ : ℂ) := by
    ext σ τ
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases h : σ = τ
    · subst h; simp [plaquetteOp_def, pauliZString_apply]
    · simp [plaquetteOp_def, pauliZString_apply, h]
  rw [hdiag, Matrix.exp_diagonal]
  congr 1; ext σ
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- Matrix exponential of `(z : ℂ) • plaquetteOp p`. -/
theorem exp_smul_plaquetteOp {L : ℕ} [NeZero L] (z : ℂ) (p : ToricSite L) :
    NormedSpace.exp (z • plaquetteOp p) =
      Matrix.diagonal fun σ ↦
        Complex.exp (z * (ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ : ℂ)) := by
  simpa using exp_sum_smul_plaquetteOp {p} (fun _ ↦ z)

/-- Commuting `pauliXString c` past `exp(∑_p (β/2) B_p)` flips the sign on `coboundary c`
(SI Eq. S73). -/
theorem pauliXString_mul_exp_sum_plaquetteOp {L : ℕ} [NeZero L] (β : ℝ)
    (c : Finset (ToricEdge L)) :
    pauliXString c *
        NormedSpace.exp (∑ p : ToricSite L, ((β / 2 : ℝ) : ℂ) • plaquetteOp p) =
      NormedSpace.exp
          (∑ p ∈ Finset.univ \ coboundary c, ((β / 2 : ℝ) : ℂ) • plaquetteOp p) *
        NormedSpace.exp (∑ p ∈ coboundary c, ((-(β / 2) : ℝ) : ℂ) • plaquetteOp p) *
        pauliXString c := by
  rw [exp_sum_smul_plaquetteOp, exp_sum_smul_plaquetteOp, exp_sum_smul_plaquetteOp,
    Matrix.diagonal_mul_diagonal]
  ext σ τ
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, pauliXString_apply]
  by_cases hτ : τ = flipEdges c σ
  · subst hτ
    simp only [↓reduceIte, one_mul, mul_one, ← Complex.exp_add]
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ (coboundary c))]
    congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [isingSpinProd_plaquetteBoundary_flipEdges]
      simp only [(Finset.mem_sdiff.mp hp).2, ↓reduceIte, one_mul]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [isingSpinProd_plaquetteBoundary_flipEdges]
      simp only [hp, ↓reduceIte]
      push_cast; ring
  · simp [hτ]

/-- Ancilla computational Pauli-`Z` matrix `diag(isingSpin)` on `Bool`. -/
def ancillaPauliZ : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ (ProbabilityTheory.isingSpin b : ℂ)

/-- Definitional expansion of `ancillaPauliZ`. -/
theorem ancillaPauliZ_def :
    ancillaPauliZ = Matrix.diagonal fun b ↦ (ProbabilityTheory.isingSpin b : ℂ) := by rfl

/-- Effective data-qubit Kraus operator from the Fig. S2b ancilla circuit: prepare ancilla in
`|+⟩ = 2^{-1/2}(|true⟩ + |false⟩)`, apply `exp(-i t (Z_anc ⊗ B))`, and project ancilla onto the
`Y`-eigenstate `|s_Y⟩ = 2^{-1/2}(|true⟩ + i · isingSpin s · |false⟩)`. -/
def ancillaMeasKraus {Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : Matrix Q Q ℂ) (t : ℝ) (s : Bool) : Matrix Q Q ℂ :=
  let U := NormedSpace.exp ((-Complex.I * (t : ℂ)) • (ancillaPauliZ ⊗ₖ B))
  Matrix.of fun x y ↦
    ((1 / 2 : ℝ) : ℂ) * ∑ a : Bool, ∑ b : Bool,
      star (if a then (1 : ℂ) else Complex.I * (ProbabilityTheory.isingSpin s : ℂ)) *
        U (a, x) (b, y)

/-- Definitional expansion of `ancillaMeasKraus`. -/
theorem ancillaMeasKraus_def {Q : Type*} [Fintype Q] [DecidableEq Q]
    (B : Matrix Q Q ℂ) (t : ℝ) (s : Bool) :
    ancillaMeasKraus B t s =
      let U := NormedSpace.exp ((-Complex.I * (t : ℂ)) • (ancillaPauliZ ⊗ₖ B))
      Matrix.of fun x y ↦
        ((1 / 2 : ℝ) : ℂ) * ∑ a : Bool, ∑ b : Bool,
          star (if a then (1 : ℂ) else Complex.I * (ProbabilityTheory.isingSpin s : ℂ)) *
            U (a, x) (b, y) := by rfl

/-- Exact Fig. S2b / SI Eq. (S68) equivalence: when `tanh(β/2) = tan t` with `|t| < π/4`, the
ancilla measurement Kraus operator on `plaquetteOp p` equals `(2 cosh β)^{-1/2} exp((β/2) s_p B_p)`
up to the unit global phase `(1 - i · s_p) / √2`. -/
theorem ancillaMeasKraus_plaquetteOp {L : ℕ} [NeZero L] {β t : ℝ}
    (ht : |t| < Real.pi / 4) (hβt : Real.tanh (β / 2) = Real.tan t)
    (p : ToricSite L) (s : Bool) :
    ancillaMeasKraus (plaquetteOp p) t s =
      (((1 : ℂ) - Complex.I * (ProbabilityTheory.isingSpin s : ℂ)) /
          ((Real.sqrt 2 : ℝ) : ℂ)) •
        ((((Real.sqrt (2 * Real.cosh β))⁻¹ : ℝ) : ℂ) •
          NormedSpace.exp (((β / 2 * ProbabilityTheory.isingSpin s : ℝ) : ℂ) • plaquetteOp p)) := by
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp ht).1, Real.pi_pos],
      by linarith [(abs_lt.mp ht).2, Real.pi_pos]⟩
  have hsinh : Real.sinh (β / 2) = Real.cosh (β / 2) * (Real.sin t / Real.cos t) := by
    rw [← Real.tan_eq_sin_div_cos, ← hβt, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (β / 2)).ne']
  have hcosh_rel : Real.cosh β = Real.cosh (β / 2) ^ 2 / Real.cos t ^ 2 := by
    have hcosh2 : Real.cosh β = Real.cosh (β / 2) ^ 2 + Real.sinh (β / 2) ^ 2 := by
      conv_lhs => rw [show β = 2 * (β / 2) by ring]
      linarith [Real.cosh_two_mul (β / 2), Real.cosh_sq_sub_sinh_sq (β / 2)]
    rw [hcosh2, hsinh, mul_pow, div_pow, ← mul_div_assoc,
      add_div' _ _ _ (pow_ne_zero 2 hcos_pos.ne')]
    congr 1
    linear_combination Real.cosh (β / 2) ^ 2 * Real.sin_sq_add_cos_sq t
  have hsqrt_cosh : Real.sqrt (2 * Real.cosh β) =
      Real.sqrt 2 * Real.cosh (β / 2) / Real.cos t := by
    rw [hcosh_rel, Real.sqrt_mul (by norm_num), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (Real.cosh_pos (β / 2)).le, Real.sqrt_sq hcos_pos.le, mul_div_assoc]
  have hdiagU : (-Complex.I * (t : ℂ)) • (ancillaPauliZ ⊗ₖ plaquetteOp p) =
      Matrix.diagonal fun q : Bool × ToricConfig L ↦
        (-Complex.I * (t : ℂ)) *
          ((ProbabilityTheory.isingSpin q.1 : ℂ) *
            (ProbabilityTheory.isingSpinProd (plaquetteBoundary p) q.2 : ℂ)) := by
    ext ⟨a₁, σ₁⟩ ⟨a₂, σ₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hσ : σ₁ = σ₂
    · subst ha; subst hσ
      simp [ancillaPauliZ_def, plaquetteOp_def, pauliZString_apply, mul_assoc]
    · simp [ancillaPauliZ_def, plaquetteOp_def, pauliZString_apply, hσ]
    · simp [ancillaPauliZ_def, plaquetteOp_def, pauliZString_apply, ha]
    · simp [ancillaPauliZ_def, plaquetteOp_def, pauliZString_apply, ha]
  rw [ancillaMeasKraus_def]; dsimp only
  rw [hdiagU, Matrix.exp_diagonal, exp_smul_plaquetteOp]
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    simp only [Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq, and_true,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ProbabilityTheory.isingSpin_true,
      ProbabilityTheory.isingSpin_false, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.star_def, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      mul_zero, add_zero, zero_add]
    set u := ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ
    set q := ProbabilityTheory.isingSpin s
    have hu : u = 1 ∨ u = -1 := sq_eq_one_iff.mp <| by
      rw [sq, ProbabilityTheory.isingSpinProd_mul_isingSpinProd, symmDiff_self,
        Finset.bot_eq_empty, ProbabilityTheory.isingSpinProd_empty]
    have hq : q = 1 ∨ q = -1 := sq_eq_one_iff.mp (ProbabilityTheory.isingSpin_sq s)
    have htrig : ∀ sgn : ℂ, sgn = 1 ∨ sgn = -1 →
        Complex.exp (-Complex.I * (t : ℂ) * (sgn * (u : ℂ))) =
          (Real.cos t : ℂ) - Complex.I * sgn * (u : ℂ) * (Real.sin t : ℂ) := by
      intro sgn hsgn
      rcases hsgn with rfl | rfl <;> rcases hu with hu1 | hu1 <;> rw [hu1]
      · rw [show -Complex.I * (t : ℂ) * (1 * ((1 : ℝ) : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      · rw [show -Complex.I * (t : ℂ) * (1 * ((-1 : ℝ) : ℂ)) = (t : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      · rw [show -Complex.I * (t : ℂ) * (-1 * ((1 : ℝ) : ℂ)) = (t : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      · rw [show -Complex.I * (t : ℂ) * (-1 * ((-1 : ℝ) : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
    have hexp_r : Complex.exp ((β / 2 * q : ℝ) * (u : ℂ)) =
        (Real.cosh (β / 2) : ℂ) *
          (1 + (q : ℂ) * (u : ℂ) * ((Real.sin t : ℂ) / (Real.cos t : ℂ))) := by
      have hr : q * u = 1 ∨ q * u = -1 := by
        rcases hq with hq1 | hq1 <;> rcases hu with hu1 | hu1 <;> rw [hq1, hu1] <;> norm_num
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
      have hreal : Real.exp (β / 2 * q * u) =
          Real.cosh (β / 2) * (1 + q * u * (Real.sin t / Real.cos t)) := by
        rw [mul_assoc]
        rcases hr with hr1 | hr1 <;> rw [hr1]
        · rw [mul_one, one_mul, mul_add, mul_one, ← hsinh, Real.cosh_add_sinh]
        · have hsub := Real.cosh_add_sinh (-(β / 2))
          rw [Real.cosh_neg, Real.sinh_neg] at hsub
          rw [show β / 2 * -1 = -(β / 2) by ring, ← hsub, hsinh]
          ring
      exact_mod_cast hreal
    rw [htrig 1 (Or.inl rfl), htrig (-1) (Or.inr rfl), hexp_r, hsqrt_cosh]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [sq]
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hq_sq : (q : ℂ) ^ 2 = 1 := by exact_mod_cast ProbabilityTheory.isingSpin_sq s
    have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hcosh_ne : (Real.cosh (β / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos (β / 2)).ne'
    have hcos_ne : (Real.cos t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    simp only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_mul,
      show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
    field_simp [hsqrt2_ne, hcosh_ne, hcos_ne]
    rw [hsq2]
    linear_combination
      (-2 * (q : ℂ) * (u : ℂ) * (Real.sin t : ℂ)) * Complex.I_sq +
        (2 * Complex.I * (u : ℂ) * (Real.sin t : ℂ)) * hq_sq
  · simp [Matrix.diagonal_apply, hστ]

/-- Multi-plaquette POVM Kraus operator `M(s) = (2 cosh β)^{-L²/2} exp(∑_p (β/2) s_p B_p)`
for outcome configuration `s : ToricSite L → Bool` (SI Eq. S68). -/
def toricPOVMKraus (L : ℕ) [NeZero L] (β : ℝ) (s : ToricSite L → Bool) :
    Matrix (ToricConfig L) (ToricConfig L) ℂ :=
  ((((Real.sqrt (2 * Real.cosh β))⁻¹ ^ (L ^ 2) : ℝ) : ℂ)) •
    NormedSpace.exp (∑ p : ToricSite L,
      (((β / 2 * ProbabilityTheory.isingSpin (s p) : ℝ) : ℂ) • plaquetteOp p))

/-- Definitional expansion of `toricPOVMKraus`. -/
theorem toricPOVMKraus_def (L : ℕ) [NeZero L] (β : ℝ) (s : ToricSite L → Bool) :
    toricPOVMKraus L β s =
      ((((Real.sqrt (2 * Real.cosh β))⁻¹ ^ (L ^ 2) : ℝ) : ℂ)) •
        NormedSpace.exp (∑ p : ToricSite L,
          (((β / 2 * ProbabilityTheory.isingSpin (s p) : ℝ) : ℂ) • plaquetteOp p)) := by rfl

/-- Diagonal matrix representation of `toricPOVMKraus L β s`. -/
theorem toricPOVMKraus_eq_diagonal (L : ℕ) [NeZero L] (β : ℝ) (s : ToricSite L → Bool) :
    toricPOVMKraus L β s =
      Matrix.diagonal fun σ ↦
        (((Real.sqrt (2 * Real.cosh β))⁻¹ ^ (L ^ 2) *
          Real.exp ((β / 2) * ∑ p : ToricSite L,
            ProbabilityTheory.isingSpin (s p) *
              ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) : ℝ) : ℂ) := by
  rw [toricPOVMKraus_def, exp_sum_smul_plaquetteOp]
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  · simp [h]

/-- POVM completeness relation `∑ s, M(s)ᴴ * M(s) = 1` across all plaquette outcomes
(SI Eq. S68). -/
theorem sum_conjTranspose_mul_toricPOVMKraus (L : ℕ) [NeZero L] (β : ℝ) :
    (∑ s : ToricSite L → Bool, (toricPOVMKraus L β s)ᴴ * toricPOVMKraus L β s) = 1 := by
  have hpos : 0 < 2 * Real.cosh β := by positivity [Real.cosh_pos β]
  have hterm : ∀ s : ToricSite L → Bool,
      (toricPOVMKraus L β s)ᴴ * toricPOVMKraus L β s =
        Matrix.diagonal fun σ ↦
          (((2 * Real.cosh β)⁻¹ ^ (L ^ 2) *
            ∏ p : ToricSite L,
              Real.exp (β * ProbabilityTheory.isingSpin (s p) *
                ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) : ℝ) : ℂ) := by
    intro s
    have hconj : (toricPOVMKraus L β s)ᴴ = toricPOVMKraus L β s := by
      rw [toricPOVMKraus_eq_diagonal]
      ext σ τ
      rw [Matrix.conjTranspose_apply]
      by_cases h : σ = τ
      · subst h
        simp only [Matrix.diagonal_apply, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
      · simp [h, Ne.symm h]
    rw [hconj, toricPOVMKraus_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext σ
    rw [← Complex.ofReal_mul]
    congr 1
    have hsq : ((Real.sqrt (2 * Real.cosh β))⁻¹ ^ (L ^ 2)) ^ 2 =
        (2 * Real.cosh β)⁻¹ ^ (L ^ 2) := by
      rw [sq, ← mul_pow, ← mul_inv, Real.mul_self_sqrt hpos.le]
    have hexp : Real.exp ((β / 2) * ∑ p : ToricSite L,
          ProbabilityTheory.isingSpin (s p) *
            ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) ^ 2 =
        ∏ p : ToricSite L,
          Real.exp (β * ProbabilityTheory.isingSpin (s p) *
            ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_sum]
      congr 1
      rw [← add_mul, add_halves, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    calc _ = ((Real.sqrt (2 * Real.cosh β))⁻¹ ^ (L ^ 2)) ^ 2 *
          Real.exp ((β / 2) * ∑ p : ToricSite L,
            ProbabilityTheory.isingSpin (s p) *
              ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) ^ 2 := by ring
      _ = _ := by rw [hsq, hexp]
  simp_rw [hterm]
  ext σ τ
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [Matrix.diagonal_apply, ↓reduceIte, ← Complex.ofReal_sum]
    rw [← Finset.mul_sum]
    have hpi : (∑ s : ToricSite L → Bool, ∏ p : ToricSite L,
        Real.exp (β * ProbabilityTheory.isingSpin (s p) *
          ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ)) =
        ∏ p : ToricSite L, ∑ b : Bool,
          Real.exp (β * ProbabilityTheory.isingSpin b *
            ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) :=
      (Fintype.prod_sum fun p b ↦
        Real.exp (β * ProbabilityTheory.isingSpin b *
          ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ)).symm
    have hfactor : ∀ p : ToricSite L,
        (∑ b : Bool, Real.exp (β * ProbabilityTheory.isingSpin b *
          ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ)) = 2 * Real.cosh β := fun p ↦ by
      rw [Fintype.sum_bool, ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false]
      have hu_sq : ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ ^ 2 = 1 := by
        rw [sq, ProbabilityTheory.isingSpinProd_mul_isingSpinProd, symmDiff_self,
          Finset.bot_eq_empty, ProbabilityTheory.isingSpinProd_empty]
      rcases sq_eq_one_iff.mp hu_sq with hu | hu <;> rw [hu]
      · rw [mul_one, mul_one, mul_neg_one, Real.cosh_eq]; ring
      · rw [show β * 1 * -1 = -β by ring, show β * -1 * -1 = β by ring, Real.cosh_eq]; ring
    rw [hpi, Finset.prod_congr rfl fun p _ ↦ hfactor p, Finset.prod_const, Finset.card_univ,
      card_toricSite, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne'), Complex.ofReal_one]
  · simp [hστ]

/-! ### Section 2: 2D `ℤ₂` Gauge Partition Function and Exact Closed Form -/

/-- Plaquette defect partition sum `∑ σ, exp(β ∑_{p ∉ P} U_p(σ))` on the `L × L` torus
(numerator of SI Eq. S74). -/
def toricDefectZ (L : ℕ) [NeZero L] (β : ℝ) (P : Finset (ToricSite L)) : ℝ :=
  ∑ σ : ToricConfig L,
    Real.exp (β * ∑ p ∈ Finset.univ \ P,
      ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ)

/-- Definitional expansion of `toricDefectZ`. -/
theorem toricDefectZ_def (L : ℕ) [NeZero L] (β : ℝ) (P : Finset (ToricSite L)) :
    toricDefectZ L β P =
      ∑ σ : ToricConfig L,
        Real.exp (β * ∑ p ∈ Finset.univ \ P,
          ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) := by rfl

/-- Partition function `Z_+ = ∑ σ, exp(β ∑_p ∏_{e ∈ ∂p} σ_e)` of 2D `ℤ₂` gauge theory on the
`L × L` torus (SI Eq. S75). -/
def toricGaugeZ (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∑ σ : ToricConfig L,
    Real.exp (β * ∑ p : ToricSite L,
      ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ)

/-- Definitional expansion of `toricGaugeZ`. -/
theorem toricGaugeZ_def (L : ℕ) [NeZero L] (β : ℝ) :
    toricGaugeZ L β =
      ∑ σ : ToricConfig L,
        Real.exp (β * ∑ p : ToricSite L,
          ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) := by rfl

/-- `toricGaugeZ L β` equals `toricDefectZ L β ∅`. -/
theorem toricGaugeZ_eq_toricDefectZ_empty (L : ℕ) [NeZero L] (β : ℝ) :
    toricGaugeZ L β = toricDefectZ L β ∅ := by simp [toricGaugeZ_def, toricDefectZ_def]

/-- Strict positivity `0 < toricGaugeZ L β` for every `L` (`[NeZero L]`) and `β : ℝ`. -/
theorem toricGaugeZ_pos (L : ℕ) [NeZero L] (β : ℝ) : 0 < toricGaugeZ L β := by
  rw [toricGaugeZ_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Strict positivity `0 < 1 + (tanh β)^n` for every `1 ≤ n` and `β : ℝ`. -/
theorem one_add_tanh_pow_pos {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    0 < 1 + Real.tanh β ^ n := by
  have habs_sinh : |Real.sinh β| < Real.cosh β := by
    rw [abs_lt]
    have h1 : 0 < Real.cosh β + Real.sinh β := by rw [Real.cosh_add_sinh]; exact Real.exp_pos β
    have h2 : 0 < Real.cosh β - Real.sinh β := by
      have hsub := Real.cosh_add_sinh (-β)
      rw [Real.cosh_neg, Real.sinh_neg] at hsub; linarith [Real.exp_pos (-β)]
    exact ⟨by linarith, by linarith⟩
  have habs_tanh : |Real.tanh β| < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos β)]
    exact (div_lt_one (Real.cosh_pos β)).mpr habs_sinh
  have hpow : |Real.tanh β ^ n| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) habs_tanh (by omega)
  linarith [(abs_lt.mp hpow).1]

/-- Exact closed-form evaluation of the defect partition sum `toricDefectZ L β P` for `2 ≤ L`
(numerator of SI Eq. S74). -/
theorem toricDefectZ_eq (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ)
    (P : Finset (ToricSite L)) :
    toricDefectZ L β P =
      (2 : ℝ) ^ (2 * L ^ 2) * Real.cosh β ^ (L ^ 2 - P.card) *
        (1 + Real.tanh β ^ (L ^ 2) * (if P = ∅ then 1 else 0)) := by
  let Q : Finset (ToricSite L) := Finset.univ \ P
  have hQ_card : Q.card = L ^ 2 - P.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, card_toricSite]
  have hexp_expand : ∀ σ : ToricConfig L,
      Real.exp (β * ∑ p ∈ Q, ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) =
        Real.cosh β ^ Q.card *
          ∑ S ∈ Q.powerset, Real.tanh β ^ S.card *
            ProbabilityTheory.isingSpinProd (plaquetteSetEdgeBoundary S) σ := fun σ ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
    have hfac : ∀ p : ToricSite L,
        Real.exp (β * ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) =
          Real.cosh β *
            (1 + Real.tanh β *
              ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) := fun p ↦ by
      have hu_sq : ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ ^ 2 = 1 := by
        rw [sq, ProbabilityTheory.isingSpinProd_mul_isingSpinProd, symmDiff_self,
          Finset.bot_eq_empty, ProbabilityTheory.isingSpinProd_empty]
      rw [Real.tanh_eq_sinh_div_cosh]
      rcases sq_eq_one_iff.mp hu_sq with hu | hu <;> rw [hu]
      · rw [mul_one, mul_one]; field_simp [(Real.cosh_pos β).ne']
        exact (Real.cosh_add_sinh β).symm
      · rw [mul_neg_one, mul_neg_one]
        have hsub := Real.cosh_add_sinh (-β)
        rw [Real.cosh_neg, Real.sinh_neg] at hsub
        field_simp [(Real.cosh_pos β).ne']; linarith
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1; rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, prod_isingSpinProd_plaquetteBoundary]
  rw [toricDefectZ_def]
  change (∑ σ : ToricConfig L,
    Real.exp (β * ∑ p ∈ Q, ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ)) = _
  simp_rw [hexp_expand, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ Q.powerset,
      (∑ σ : ToricConfig L,
        Real.tanh β ^ S.card *
          ProbabilityTheory.isingSpinProd (plaquetteSetEdgeBoundary S) σ) =
      if S = ∅ ∨ S = Finset.univ then Real.tanh β ^ S.card * (2 : ℝ) ^ (2 * L ^ 2) else 0 := by
    intro S _
    rw [← Finset.mul_sum, ProbabilityTheory.sum_isingSpinProd_univ, card_toricEdge]
    simp only [plaquetteSetEdgeBoundary_eq_empty_iff hL]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  have huniv_ne : (∅ : Finset (ToricSite L)) ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [Finset.card_empty, Finset.card_univ, card_toricSite] at hc
    have : 0 < L ^ 2 := by positivity
    omega
  by_cases hP : P = ∅
  · subst hP
    have hQ_univ : Q = Finset.univ := by simp [Q]
    rw [hQ_card, Finset.card_empty, Nat.sub_zero, hQ_univ]
    have hsum : (∑ S ∈ (Finset.univ : Finset (ToricSite L)).powerset,
        if S = ∅ ∨ S = Finset.univ then
          Real.tanh β ^ S.card * (2 : ℝ) ^ (2 * L ^ 2) else 0) =
        (1 + Real.tanh β ^ (L ^ 2)) * (2 : ℝ) ^ (2 * L ^ 2) := by
      rw [← Finset.sum_subset (show ({∅, Finset.univ} : Finset (Finset (ToricSite L))) ⊆
          (Finset.univ : Finset (ToricSite L)).powerset by intro S _; simp)]
      · rw [Finset.sum_pair huniv_ne]; simp; ring
      · intro S _ hS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        simp [hS.1, hS.2]
    rw [hsum]; simp only [↓reduceIte]; ring
  · have huniv_notMem : Finset.univ ∉ Q.powerset := by
      rw [Finset.mem_powerset]; intro hsub; apply hP; ext p
      simp only [Finset.notMem_empty, iff_false]
      exact fun hpP ↦ (Finset.mem_sdiff.mp (hsub (Finset.mem_univ p))).2 hpP
    have hsum : (∑ S ∈ Q.powerset,
        if S = ∅ ∨ S = Finset.univ then
          Real.tanh β ^ S.card * (2 : ℝ) ^ (2 * L ^ 2) else 0) =
        (2 : ℝ) ^ (2 * L ^ 2) := by
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro S hSQ hS0
        simp [hS0, show S ≠ Finset.univ from fun h ↦ huniv_notMem (h ▸ hSQ)]
      · simp
    rw [hQ_card, hsum]; simp only [hP, ↓reduceIte]; ring

/-- Exact closed-form evaluation of `toricGaugeZ L β` in terms of `cosh β` and `tanh β`
for `2 ≤ L` (SI Eqs. S74–S75). -/
theorem toricGaugeZ_eq_cosh_mul_one_add_tanh (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ) :
    toricGaugeZ L β =
      (2 : ℝ) ^ (2 * L ^ 2) * Real.cosh β ^ (L ^ 2) * (1 + Real.tanh β ^ (L ^ 2)) := by
  rw [toricGaugeZ_eq_toricDefectZ_empty, toricDefectZ_eq L hL β ∅]; simp

/-- Exact closed-form evaluation of `toricGaugeZ L β` in terms of `cosh^{L²} β + sinh^{L²} β`
for `2 ≤ L` (SI Eqs. S74–S75). -/
theorem toricGaugeZ_eq_cosh_add_sinh (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ) :
    toricGaugeZ L β =
      (2 : ℝ) ^ (2 * L ^ 2) * (Real.cosh β ^ (L ^ 2) + Real.sinh β ^ (L ^ 2)) := by
  rw [toricGaugeZ_eq_cosh_mul_one_add_tanh L hL β, Real.tanh_eq_sinh_div_cosh, div_pow,
    mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ (Real.cosh_pos β).ne')]

end Papers.arxiv_2312_16991
