module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2303_04323.TrussMechanics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity

/-!
# Topological Band Structure of the Alternating-Chirality Kresling Origami Chain

This module formalizes Section III (, Fig. 2(a)–(b)) and Appendix A
(Eqs. (16)–(20)) of Li, Miyazawa, Yamaguchi, Kevrekidis, and Yang (`arXiv:2303.04323v1`):

1. **Alternating-Chirality Bloch Dynamical Matrix (Eqs. (16)–(20))**: Derivation of the `4 × 4`
   Hermitian Bloch dynamical matrix `H(k) = -D̂(k)` on mass-normalized amplitudes
   `U = (√m u⁽¹⁾, √m u⁽²⁾, √j φ⁽¹⁾, √j φ⁽²⁾)ᵀ` from the linearized equations of motion of an
   opposite-chirality Kresling unit cell `(p, p.mirror)`, together with Brillouin-zone periodicity
   `H(k + π / h₀) = H(k)`, unitary chiral-sublattice block-diagonalization
   `V(k)ᴴ H(k) V(k) = diag(H_+(k), H_-(k))`, and equilibrium non-vacuity of `IsTrussChainMotion`.
2. **Closed-Form Four-Band Spectrum, Characteristic Factorization, and Band Gap**: Exact
   characteristic determinant factorization
   `det(μ I - H(k)) = ∏_{q=1}^4 (μ - ω_q²(k))`, complete eigenvalue classification, eigenfrequency
   ordering `ω₁²(k) ≤ ω₂²(k) ≤ ω₃²(k) ≤ ω₄²(k)`, acoustic zero-mode stability (`ω₁²(0) = 0`,
   `0 ≤ ω₁²(k)`), exact double degeneracy at the Brillouin zone boundaries `k = ±π / (2 h₀)`,
   and sharper quantitative global band-gap bounds `ω₂²(k) < 18000` and `1520000 < ω₃²(k)` on
   `paperChain`.

The non-Abelian two-band Wilson loop, periodic `U(2)` gauge invariance, quantized Zak phase
`φ_{1,2} = φ_{3,4} = π`, and literal Eq. (11) erratum disproof are formalized in
`Papers.arxiv_2303_04323.ZakPhase`.

## Main declarations

* `Papers.arxiv_2303_04323.AlternatingChainParams`,
  `Papers.arxiv_2303_04323.AlternatingChainParams.Admissible`,
  `Papers.arxiv_2303_04323.AlternatingChainParams.ofTrussCell`,
  `Papers.arxiv_2303_04323.AlternatingChainParams.admissible_ofTrussCell`,
  `Papers.arxiv_2303_04323.paperChain`, `Papers.arxiv_2303_04323.admissible_paperChain`,
  `Papers.arxiv_2303_04323.paperChain_gamma_ne_zero`: unit-cell parameters and Tables I–II
  instantiation.
* `Papers.arxiv_2303_04323.blochDynamicalMat`,
  `Papers.arxiv_2303_04323.blochDynamicalMat_isHermitian`,
  `Papers.arxiv_2303_04323.blochDynamicalMat_periodic`,
  `Papers.arxiv_2303_04323.bloch_reduction_iff`: `4 × 4` Hermitian Bloch dynamical matrix and
  exact equivalence with Eqs. (16)–(20).
* `Papers.arxiv_2303_04323.chiralBasisMat`, `Papers.arxiv_2303_04323.chiralBlockEvenMat`,
  `Papers.arxiv_2303_04323.chiralBlockOddMat`, `Papers.arxiv_2303_04323.chiralBlockDiagMat`,
  `Papers.arxiv_2303_04323.chiralBasisMat_conjTranspose_mul_self`,
  `Papers.arxiv_2303_04323.chiralBasisMat_mul_conjTranspose_self`,
  `Papers.arxiv_2303_04323.blochDynamicalMat_mul_chiralBasisMat`,
  `Papers.arxiv_2303_04323.chiralBasisMat_conj_blochDynamicalMat`: unitary chiral-sublattice
  block-diagonalization of `blochDynamicalMat`.
* `Papers.arxiv_2303_04323.chiralBlockEvenEig`, `Papers.arxiv_2303_04323.chiralBlockOddEig`,
  `Papers.arxiv_2303_04323.bandFreqSq₁`–`bandFreqSq₄`,
  `Papers.arxiv_2303_04323.chiralBlockEvenEig_isEigenvalue_pm`,
  `Papers.arxiv_2303_04323.chiralBlockOddEig_isEigenvalue_pm`,
  `Papers.arxiv_2303_04323.det_sub_blochDynamicalMat`,
  `Papers.arxiv_2303_04323.blochDynamicalMat_isEigenvalue_iff_mem_bands`,
  `Papers.arxiv_2303_04323.blochDynamicalMat_realEigenvalue_iff_mem_bands`,
  `Papers.arxiv_2303_04323.bandFreqSq_ordered`, `Papers.arxiv_2303_04323.bandFreqSq₁_nonneg`,
  `Papers.arxiv_2303_04323.bandFreqSq₁_zero`,
  `Papers.arxiv_2303_04323.bandFreqSq_bzEdge_degenerate`,
  `Papers.arxiv_2303_04323.bandGap_pos_at_bzEdge`,
  `Papers.arxiv_2303_04323.bandFreqSq₂_paperChain_lt`,
  `Papers.arxiv_2303_04323.bandFreqSq₃_paperChain_gt`,
  `Papers.arxiv_2303_04323.globalBandGap_pos_paperChain`,
  `Papers.arxiv_2303_04323.isTrussChainMotion_equilibrium`,
  `Papers.arxiv_2303_04323.isTrussChainMotion_paperTrussCell_equilibrium`: closed-form
  four-band spectrum, characteristic determinant factorization, BZ-boundary double degeneracy,
  quantitative stop-band bounds, and equilibrium motion witnesses.

## Source correspondence

* `arXiv:2303.04323v1`:
  - Appendix A (, Eqs. (12)–(13), (16)–(20)): `AlternatingChainParams`,
    `blochDynamicalMat`, `blochDynamicalMat_isHermitian`, `blochDynamicalMat_periodic`,
    `bloch_reduction_iff`, `isTrussChainMotion_equilibrium`.
  - Section III (, Fig. 2(a)–(b)): `chiralBasisMat`, `chiralBlockDiagMat`,
    `chiralBasisMat_conj_blochDynamicalMat`, `det_sub_blochDynamicalMat`,
    `blochDynamicalMat_isEigenvalue_iff_mem_bands`, `bandFreqSq₁`–`bandFreqSq₄`,
    `bandFreqSq_ordered`, `bandFreqSq₁_nonneg`, `bandFreqSq₁_zero`,
    `bandFreqSq_bzEdge_degenerate`, `bandGap_pos_at_bzEdge`, `bandFreqSq₂_paperChain_lt`,
    `bandFreqSq₃_paperChain_gt`, `globalBandGap_pos_paperChain`.
-/

public section

open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2303_04323

/-! ### Private Complex & Trigonometric Helpers -/

private lemma exp_two_pi_mul_I_eq_one :
    Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_two_pi, Real.sin_two_pi]
  simp

private lemma exp_neg_two_pi_mul_I_eq_one :
    Complex.exp ((-(2 * Real.pi) : ℝ) * Complex.I) = 1 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.cos_two_pi, Real.sin_neg, Real.sin_two_pi]
  simp

private lemma exp_two_I_mul_add_two_pi (θ : ℝ) :
    Complex.exp (2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by
  have h : 2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
      2 * Complex.I * (θ : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, exp_two_pi_mul_I_eq_one, mul_one]

private lemma exp_neg_two_I_mul_add_two_pi (θ : ℝ) :
    Complex.exp (-2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
  have h : -2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
      -2 * Complex.I * (θ : ℂ) + ((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, exp_neg_two_pi_mul_I_eq_one, mul_one]

private lemma exp_I_mul_add_exp_neg_I_mul (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]; ring

private lemma exp_I_mul_sub_exp_neg_I_mul (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]; ring
private lemma quadratic_roots_real (a b c : ℝ) :
    let disc := Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)
    let r₁ := (a + b - disc) / 2
    let r₂ := (a + b + disc) / 2
    r₁ ≤ r₂ ∧ r₁ + r₂ = a + b ∧ r₁ * r₂ = a * b - c ^ 2 ∧
      (0 ≤ a → 0 ≤ b → c ^ 2 ≤ a * b → 0 ≤ r₁) := by
  intro disc r₁ r₂
  have hdisc_nn : 0 ≤ (a - b) ^ 2 + 4 * c ^ 2 := by positivity
  have hdisc_sq : disc ^ 2 = (a - b) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt hdisc_nn
  have hdisc_ge : 0 ≤ disc := Real.sqrt_nonneg _
  refine ⟨by dsimp [r₁, r₂]; linarith, by dsimp [r₁, r₂]; ring, ?_, ?_⟩
  · dsimp [r₁, r₂]
    calc
      (a + b - disc) / 2 * ((a + b + disc) / 2)
        = ((a + b) ^ 2 - disc ^ 2) / 4 := by ring
      _ = ((a + b) ^ 2 - ((a - b) ^ 2 + 4 * c ^ 2)) / 4 := by rw [hdisc_sq]
      _ = a * b - c ^ 2 := by ring
  · intro ha hb hdet
    dsimp [r₁]
    have hsum_nn : 0 ≤ a + b := add_nonneg ha hb
    have hsq_le : disc ^ 2 ≤ (a + b) ^ 2 := by
      rw [hdisc_sq]
      nlinarith
    have hdisc_le : disc ≤ a + b := by
      nlinarith [sq_nonneg (a + b - disc)]
    linarith

/-! ### Alternating-Chirality Unit Cell and Bloch Dynamical Matrix (Eqs. (16)–(20)) -/

section BlochDynamicalMatrix

/-- Unit-cell parameters `(m, j, h₀, κ₁, γ, κ₂)` of an alternating-chirality Kresling origami
chain with separator mass `m`, rotational inertia `j`, cell height `h₀`, and linearized stiffness
coefficients `α₁₁ = β₁₁ = κ₁`, `α₁₂ = -β₁₂ = γ`, `α₂₂ = β₂₂ = κ₂`. -/
@[ext]
structure AlternatingChainParams where
  /-- Lumped translational mass `m` of each separator. -/
  m : ℝ
  /-- Lumped rotational moment of inertia `j` of each separator. -/
  j : ℝ
  /-- Undeformed single-cell height `h₀` (so unit-cell lattice spacing is `2 h₀`). -/
  h₀ : ℝ
  /-- Axial-axial stiffness coefficient `κ₁ = α₁₁ = β₁₁`. -/
  κ₁ : ℝ
  /-- Axial-rotational coupling stiffness `γ = α₁₂ = -β₁₂`. -/
  γ : ℝ
  /-- Rotational-rotational stiffness coefficient `κ₂ = α₂₂ = β₂₂`. -/
  κ₂ : ℝ

namespace AlternatingChainParams

/-- Physical admissibility of an alternating-chirality unit cell: positive inertia and height, and
strictly positive-definite `2 × 2` single-cell stiffness matrix (`κ₁ > 0`, `κ₂ > 0`,
`γ² < κ₁ κ₂`). -/
def Admissible (c : AlternatingChainParams) : Prop :=
  0 < c.m ∧ 0 < c.j ∧ 0 < c.h₀ ∧ 0 < c.κ₁ ∧ 0 < c.κ₂ ∧ c.γ ^ 2 < c.κ₁ * c.κ₂

/-- Construct alternating-chirality chain parameters directly from a single Kresling cell `p`
paired with its opposite-chirality mirror `p.mirror`. -/
@[expose] noncomputable def ofTrussCell (p : TrussCellParams) : AlternatingChainParams :=
  ⟨p.mass, p.inertia, p.design.initialHeight,
    p.stiffnessCoeff11, p.stiffnessCoeff12, p.stiffnessCoeff22⟩

/-- Definitional unfolding of `AlternatingChainParams.ofTrussCell`. -/
theorem ofTrussCell_def (p : TrussCellParams) :
    ofTrussCell p = ⟨p.mass, p.inertia, p.design.initialHeight,
      p.stiffnessCoeff11, p.stiffnessCoeff12, p.stiffnessCoeff22⟩ := rfl

@[simp] theorem ofTrussCell_m (p : TrussCellParams) : (ofTrussCell p).m = p.mass := rfl
@[simp] theorem ofTrussCell_j (p : TrussCellParams) : (ofTrussCell p).j = p.inertia := rfl
@[simp] theorem ofTrussCell_h₀ (p : TrussCellParams) :
    (ofTrussCell p).h₀ = p.design.initialHeight := rfl
@[simp] theorem ofTrussCell_κ₁ (p : TrussCellParams) :
    (ofTrussCell p).κ₁ = p.stiffnessCoeff11 := rfl
@[simp] theorem ofTrussCell_γ (p : TrussCellParams) :
    (ofTrussCell p).γ = p.stiffnessCoeff12 := rfl
@[simp] theorem ofTrussCell_κ₂ (p : TrussCellParams) :
    (ofTrussCell p).κ₂ = p.stiffnessCoeff22 := rfl

/-- Any strictly stiff Kresling cell with positive-definite stiffness matrix yields admissible
alternating-chirality chain parameters. -/
theorem admissible_ofTrussCell {p : TrussCellParams} (hp : p.StrictStiff)
    (hpos : p.stiffnessMatrix.PosDef) : (ofTrussCell p).Admissible := by
  have h00 : 0 < p.stiffnessCoeff11 := by
    simpa [Matrix.mulVec, dotProduct] using
      hpos.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ by simpa using congrFun h 0)
  have h11 : 0 < p.stiffnessCoeff22 := by
    simpa [Matrix.mulVec, dotProduct] using
      hpos.dotProduct_mulVec_pos (x := ![0, 1]) (fun h ↦ by simpa using congrFun h 1)
  have hdet : 0 < p.stiffnessCoeff11 * p.stiffnessCoeff22 - p.stiffnessCoeff12 ^ 2 := by
    let v : Fin 2 → ℝ := ![p.stiffnessCoeff12, -p.stiffnessCoeff11]
    have hv : v ≠ 0 := by
      intro h0
      have hv1 : v 1 = 0 := congrFun h0 1
      simp [v] at hv1
      linarith
    have hq := hpos.dotProduct_mulVec_pos hv
    have hcalc : star v ⬝ᵥ p.stiffnessMatrix.mulVec v =
        p.stiffnessCoeff11 *
          (p.stiffnessCoeff11 * p.stiffnessCoeff22 - p.stiffnessCoeff12 ^ 2) := by
      simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hcalc] at hq
    nlinarith
  dsimp [ofTrussCell]
  exact ⟨hp.admissible.mass_pos, hp.admissible.inertia_pos,
    hp.admissible.design_admissible.initialHeight_pos, h00, h11, by linarith⟩
end AlternatingChainParams

/-- Concrete alternating-chirality unit cell instantiated from Tables I–II (`paperTrussCell`). -/
@[expose] noncomputable def paperChain : AlternatingChainParams :=
  AlternatingChainParams.ofTrussCell paperTrussCell

/-- Definitional unfolding of `paperChain`. -/
theorem paperChain_def : paperChain = AlternatingChainParams.ofTrussCell paperTrussCell := rfl

theorem paperChain_m : paperChain.m = 588 / 10000 := rfl
theorem paperChain_j : paperChain.j = 677 / 10000000 := rfl
theorem paperChain_h₀ : paperChain.h₀ = 30 / 1000 := rfl
theorem paperChain_κ₁ : paperChain.κ₁ = paperTrussCell.stiffnessCoeff11 := rfl
theorem paperChain_γ : paperChain.γ = paperTrussCell.stiffnessCoeff12 := rfl
theorem paperChain_κ₂ : paperChain.κ₂ = paperTrussCell.stiffnessCoeff22 := rfl

/-- The Tables I–II alternating-chirality Kresling chain is physically admissible. -/
theorem admissible_paperChain : paperChain.Admissible :=
  AlternatingChainParams.admissible_ofTrussCell strictStiff_paperTrussCell
    stiffnessMatrix_posDef_paperTrussCell

/-- The axial-rotational coupling stiffness `paperChain.γ` is nonzero. -/
theorem paperChain_gamma_ne_zero : paperChain.γ ≠ 0 := by
  have h : paperChain.γ = paperTrussCell.stiffnessCoeff12 := rfl
  linarith [stiffnessCoeff12_paperTrussCell_mem.2]

/-- The `4 × 4` Bloch dynamical matrix `H(k) = -D̂(k)` in mass-normalized coordinates
`U = (√m u⁽¹⁾, √m u⁽²⁾, √j φ⁽¹⁾, √j φ⁽²⁾)ᵀ` (Appendix A, Eq. (20)), so `[D̂(k) + ω² I] U = 0`
corresponds to `H(k) U = ω² U`. -/
@[expose] noncomputable def blochDynamicalMat (c : AlternatingChainParams) (k : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let z : ℂ := Complex.exp (2 * Complex.I * ((k * c.h₀ : ℝ) : ℂ))
  let zbar : ℂ := Complex.exp (-2 * Complex.I * ((k * c.h₀ : ℝ) : ℂ))
  let du : ℂ := ((2 * c.κ₁ / c.m : ℝ) : ℂ)
  let dφ : ℂ := ((2 * c.κ₂ / c.j : ℝ) : ℂ)
  let ku : ℂ := ((c.κ₁ / c.m : ℝ) : ℂ)
  let kφ : ℂ := ((c.κ₂ / c.j : ℝ) : ℂ)
  let g : ℂ := ((c.γ / Real.sqrt (c.m * c.j) : ℝ) : ℂ)
  !![du, -ku * (1 + zbar), 0, -g * (1 - zbar);
     -ku * (1 + z), du, -g * (1 - z), 0;
     0, -g * (1 - zbar), dφ, -kφ * (1 + zbar);
     -g * (1 - z), 0, -kφ * (1 + z), dφ]

/-- Definitional unfolding of `blochDynamicalMat`. -/
theorem blochDynamicalMat_def (c : AlternatingChainParams) (k : ℝ) :
    blochDynamicalMat c k =
      let z : ℂ := Complex.exp (2 * Complex.I * ((k * c.h₀ : ℝ) : ℂ))
      let zbar : ℂ := Complex.exp (-2 * Complex.I * ((k * c.h₀ : ℝ) : ℂ))
      let du : ℂ := ((2 * c.κ₁ / c.m : ℝ) : ℂ)
      let dφ : ℂ := ((2 * c.κ₂ / c.j : ℝ) : ℂ)
      let ku : ℂ := ((c.κ₁ / c.m : ℝ) : ℂ)
      let kφ : ℂ := ((c.κ₂ / c.j : ℝ) : ℂ)
      let g : ℂ := ((c.γ / Real.sqrt (c.m * c.j) : ℝ) : ℂ)
      !![du, -ku * (1 + zbar), 0, -g * (1 - zbar);
         -ku * (1 + z), du, -g * (1 - z), 0;
         0, -g * (1 - zbar), dφ, -kφ * (1 + zbar);
         -g * (1 - z), 0, -kφ * (1 + z), dφ] := rfl

/-- For every real wave number `k`, `blochDynamicalMat c k` is Hermitian (`H(k)ᴴ = H(k)`). -/
theorem blochDynamicalMat_isHermitian (c : AlternatingChainParams) (k : ℝ) :
    (blochDynamicalMat c k).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochDynamicalMat, Matrix.conjTranspose_apply, ← Complex.exp_conj, mul_comm, map_ofNat]

/-- Brillouin-zone periodicity of the Bloch dynamical matrix: `H(k + π / h₀) = H(k)` whenever
`c.h₀ ≠ 0`. -/
theorem blochDynamicalMat_periodic (c : AlternatingChainParams) (hh : c.h₀ ≠ 0) (k : ℝ) :
    blochDynamicalMat c (k + Real.pi / c.h₀) = blochDynamicalMat c k := by
  have hk : (k + Real.pi / c.h₀) * c.h₀ = k * c.h₀ + Real.pi := by
    field_simp [hh]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [blochDynamicalMat, hk, exp_two_I_mul_add_two_pi, exp_neg_two_I_mul_add_two_pi]

private lemma bloch_component_iff {M J : ℝ} (hM : 0 < M) (hJ : 0 < J)
    (K G ω : ℝ) (z u₁ u₂ φ₁ φ₂ : ℂ) :
    (M : ℂ) * (-(ω : ℂ) ^ 2 * u₁) - (K : ℂ) * (u₂ - u₁) - (K : ℂ) * (u₂ * z - u₁) -
        (G : ℂ) * (φ₂ - φ₁) - (-(G : ℂ)) * (φ₂ * z - φ₁) = 0 ↔
      ((2 * K / M : ℝ) : ℂ) * ((Real.sqrt M : ℂ) * u₁) +
          (-((K / M : ℝ) : ℂ) * (1 + z)) * ((Real.sqrt M : ℂ) * u₂) +
          (-((G / Real.sqrt (M * J) : ℝ) : ℂ) * (1 - z)) * ((Real.sqrt J : ℂ) * φ₂) =
        ((ω ^ 2 : ℝ) : ℂ) * ((Real.sqrt M : ℂ) * u₁) := by
  have hsM : (Real.sqrt M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hsJ : (Real.sqrt J : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hJ).ne'
  have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hM_sq : (Real.sqrt M : ℂ) ^ 2 = (M : ℂ) := by exact_mod_cast Real.sq_sqrt hM.le
  have hMJ : (Real.sqrt (M * J) : ℂ) = (Real.sqrt M : ℂ) * (Real.sqrt J : ℂ) := by
    exact_mod_cast Real.sqrt_mul hM.le J
  have hid : (Real.sqrt M : ℂ) *
      (((2 * K / M : ℝ) : ℂ) * ((Real.sqrt M : ℂ) * u₁) +
        (-((K / M : ℝ) : ℂ) * (1 + z)) * ((Real.sqrt M : ℂ) * u₂) +
        (-((G / Real.sqrt (M * J) : ℝ) : ℂ) * (1 - z)) * ((Real.sqrt J : ℂ) * φ₂) -
        ((ω ^ 2 : ℝ) : ℂ) * ((Real.sqrt M : ℂ) * u₁)) =
      (M : ℂ) * (-(ω : ℂ) ^ 2 * u₁) - (K : ℂ) * (u₂ - u₁) - (K : ℂ) * (u₂ * z - u₁) -
        (G : ℂ) * (φ₂ - φ₁) - (-(G : ℂ)) * (φ₂ * z - φ₁) := by
    push_cast; rw [hMJ]; field_simp [hM_ne, hsM, hsJ]; rw [hM_sq]; ring
  rw [← hid, mul_eq_zero]
  simp [hsM, sub_eq_zero]

/-- **Exact Bloch Reduction (Appendix A, Eqs. (16)–(20))**: for positive `m, j` and Bloch wave
number `k`, harmonic amplitudes `(u₁, u₂, φ₁, φ₂)` satisfy the four linearized unit-cell equations
of motion under Bloch boundary conditions `u⁽²⁾_{n-1} = u₂ e^{-2 i k h₀}`,
`φ⁽²⁾_{n-1} = φ₂ e^{-2 i k h₀}`, `u⁽¹⁾_{n+1} = u₁ e^{2 i k h₀}`, `φ⁽¹⁾_{n+1} = φ₁ e^{2 i k h₀}`
if and only if `U = (√m u₁, √m u₂, √j φ₁, √j φ₂)ᵀ` satisfies `blochDynamicalMat c k *ᵥ U = ω² • U`
(i.e. `[D̂(k) + ω² I] U = 0`). -/
theorem bloch_reduction_iff (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (k ω : ℝ) (u₁ u₂ φ₁ φ₂ : ℂ) :
    let z : ℂ := Complex.exp (2 * Complex.I * ((k * c.h₀ : ℝ) : ℂ))
    let zbar : ℂ := Complex.exp (-2 * Complex.I * ((k * c.h₀ : ℝ) : ℂ))
    let U : Fin 4 → ℂ :=
      ![(Real.sqrt c.m : ℂ) * u₁, (Real.sqrt c.m : ℂ) * u₂,
        (Real.sqrt c.j : ℂ) * φ₁, (Real.sqrt c.j : ℂ) * φ₂]
    ((c.m : ℂ) * (-(ω : ℂ) ^ 2 * u₁) - (c.κ₁ : ℂ) * (u₂ - u₁) -
        (c.κ₁ : ℂ) * (u₂ * zbar - u₁) - (c.γ : ℂ) * (φ₂ - φ₁) -
        (-(c.γ : ℂ)) * (φ₂ * zbar - φ₁) = 0 ∧
      (c.m : ℂ) * (-(ω : ℂ) ^ 2 * u₂) - (c.κ₁ : ℂ) * (u₁ - u₂) -
        (c.κ₁ : ℂ) * (u₁ * z - u₂) - (c.γ : ℂ) * (φ₁ - φ₂) -
        (-(c.γ : ℂ)) * (φ₁ * z - φ₂) = 0 ∧
      (c.j : ℂ) * (-(ω : ℂ) ^ 2 * φ₁) - (c.γ : ℂ) * (u₂ - u₁) -
        (-(c.γ : ℂ)) * (u₂ * zbar - u₁) - (c.κ₂ : ℂ) * (φ₂ - φ₁) -
        (c.κ₂ : ℂ) * (φ₂ * zbar - φ₁) = 0 ∧
      (c.j : ℂ) * (-(ω : ℂ) ^ 2 * φ₂) - (c.γ : ℂ) * (u₁ - u₂) -
        (-(c.γ : ℂ)) * (u₁ * z - u₂) - (c.κ₂ : ℂ) * (φ₁ - φ₂) -
        (c.κ₂ : ℂ) * (φ₁ * z - φ₂) = 0) ↔
      blochDynamicalMat c k *ᵥ U = ((ω ^ 2 : ℝ) : ℂ) • U := by
  intro z zbar U
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [funext_iff, hfin4]
  have e0 := bloch_component_iff hm hj c.κ₁ c.γ ω zbar u₁ u₂ φ₁ φ₂
  have e1 := bloch_component_iff hm hj c.κ₁ c.γ ω z u₂ u₁ φ₂ φ₁
  have e2 := bloch_component_iff hj hm c.κ₂ c.γ ω zbar φ₁ φ₂ u₁ u₂
  have e3 := bloch_component_iff hj hm c.κ₂ c.γ ω z φ₂ φ₁ u₂ u₁
  rw [mul_comm c.j c.m] at e2 e3
  dsimp [U, z, zbar] at e0 e1 e2 e3 ⊢
  simp only [blochDynamicalMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
    Complex.ofReal_pow] at e0 e1 e2 e3 ⊢
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · convert e0 using 2; ring
  · convert e1 using 2; ring
  · convert e2 using 2 <;> ring
  · convert e3 using 2 <;> ring
end BlochDynamicalMatrix

/-! ### Unitary Chiral-Sublattice Block-Diagonalization -/

section ChiralBlockDiagonalization

private lemma chiral_trig_identities (θ : ℝ) :
    let e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let ebar : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    Complex.exp (2 * Complex.I * (θ : ℂ)) = e ^ 2 ∧
      Complex.exp (-2 * Complex.I * (θ : ℂ)) = ebar ^ 2 ∧
      (Real.cos θ : ℂ) = (e + ebar) / 2 ∧
      (Real.sin θ : ℂ) = (ebar - e) * Complex.I / 2 := by
  intro e ebar
  have hexp2 : Complex.exp (2 * Complex.I * (θ : ℂ)) = e ^ 2 := by
    dsimp [e]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp_neg2 : Complex.exp (-2 * Complex.I * (θ : ℂ)) = ebar ^ 2 := by
    dsimp [ebar]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hcos : (Real.cos θ : ℂ) = (e + ebar) / 2 := by
    linear_combination -(1 / 2 : ℂ) * exp_I_mul_add_exp_neg_I_mul θ
  have hsin : (Real.sin θ : ℂ) = (ebar - e) * Complex.I / 2 := by
    have h := exp_I_mul_sub_exp_neg_I_mul θ
    calc (Real.sin θ : ℂ)
        = -(Complex.I * Complex.I) * (Real.sin θ : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = -(2 * Complex.I * (Real.sin θ : ℂ)) * Complex.I / 2 := by ring
      _ = (ebar - e) * Complex.I / 2 := by dsimp [e, ebar]; rw [← h]; ring
  exact ⟨hexp2, hexp_neg2, hcos, hsin⟩

/-- Orthonormal chiral-sublattice basis matrix `V(k)` whose columns are the even- and
odd-sublattice Bloch basis vectors `v_{+,u}, v_{+,φ}, v_{-,u}, v_{-,φ}`. -/
@[expose] noncomputable def chiralBasisMat (c : AlternatingChainParams) (k : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let e : ℂ := Complex.exp (Complex.I * ((k * c.h₀ : ℝ) : ℂ))
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  !![s, 0, s, 0;
     s * e, 0, -(s * e), 0;
     0, -Complex.I * s, 0, Complex.I * s;
     0, Complex.I * s * e, 0, Complex.I * s * e]

/-- Definitional unfolding of `chiralBasisMat`. -/
theorem chiralBasisMat_def (c : AlternatingChainParams) (k : ℝ) :
    chiralBasisMat c k =
      let e : ℂ := Complex.exp (Complex.I * ((k * c.h₀ : ℝ) : ℂ))
      let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      !![s, 0, s, 0;
         s * e, 0, -(s * e), 0;
         0, -Complex.I * s, 0, Complex.I * s;
         0, Complex.I * s * e, 0, Complex.I * s * e] := rfl

/-- Even chiral-sublattice `2 × 2` real symmetric dynamical block `H_+(k)`. -/
@[expose] noncomputable def chiralBlockEvenMat (c : AlternatingChainParams) (k : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀)),
       2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀);
     2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀),
       2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀))]

/-- Definitional unfolding of `chiralBlockEvenMat`. -/
theorem chiralBlockEvenMat_def (c : AlternatingChainParams) (k : ℝ) :
    chiralBlockEvenMat c k =
      !![2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀)),
           2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀);
         2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀),
           2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀))] := rfl

/-- Odd chiral-sublattice `2 × 2` real symmetric dynamical block `H_-(k)`. -/
@[expose] noncomputable def chiralBlockOddMat (c : AlternatingChainParams) (k : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀)),
       2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀);
     2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀),
       2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀))]

/-- Definitional unfolding of `chiralBlockOddMat`. -/
theorem chiralBlockOddMat_def (c : AlternatingChainParams) (k : ℝ) :
    chiralBlockOddMat c k =
      !![2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀)),
           2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀);
         2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀),
           2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀))] := rfl

/-- Block-diagonal `4 × 4` dynamical matrix `diag(H_+(k), H_-(k))` in the chiral sublattice
basis. -/
@[expose] noncomputable def chiralBlockDiagMat (c : AlternatingChainParams) (k : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let E := chiralBlockEvenMat c k
  let O := chiralBlockOddMat c k
  !![(E 0 0 : ℂ), (E 0 1 : ℂ), 0, 0;
     (E 1 0 : ℂ), (E 1 1 : ℂ), 0, 0;
     0, 0, (O 0 0 : ℂ), (O 0 1 : ℂ);
     0, 0, (O 1 0 : ℂ), (O 1 1 : ℂ)]

/-- Definitional unfolding of `chiralBlockDiagMat`. -/
theorem chiralBlockDiagMat_def (c : AlternatingChainParams) (k : ℝ) :
    chiralBlockDiagMat c k =
      let E := chiralBlockEvenMat c k
      let O := chiralBlockOddMat c k
      !![(E 0 0 : ℂ), (E 0 1 : ℂ), 0, 0;
         (E 1 0 : ℂ), (E 1 1 : ℂ), 0, 0;
         0, 0, (O 0 0 : ℂ), (O 0 1 : ℂ);
         0, 0, (O 1 0 : ℂ), (O 1 1 : ℂ)] := rfl

private lemma chiralBasisMat_orth_aux (e s : ℂ) (hs_conj : starRingEnd ℂ s = s)
    (he_conj : starRingEnd ℂ e = e⁻¹) (hs2 : s ^ 2 = 1 / 2) (he_mul' : e * e⁻¹ = 1) :
    let V : Matrix (Fin 4) (Fin 4) ℂ :=
      !![s, 0, s, 0; s * e, 0, -(s * e), 0; 0, -Complex.I * s, 0, Complex.I * s;
         0, Complex.I * s * e, 0, Complex.I * s * e]
    Vᴴ * V = 1 := by
  intro V
  have he1 : ∀ x : ℂ, x * e * e⁻¹ = x := fun x ↦ by rw [mul_assoc, he_mul', mul_one]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
    simp [hs_conj, he_conj]
  all_goals
    ring_nf
    simp only [hs2, Complex.I_sq, he1]
    norm_num

/-- Orthonormality of the chiral basis columns: `V(k)ᴴ V(k) = I`. -/
theorem chiralBasisMat_conjTranspose_mul_self (c : AlternatingChainParams) (k : ℝ) :
    (chiralBasisMat c k)ᴴ * chiralBasisMat c k = 1 := by
  refine chiralBasisMat_orth_aux (Complex.exp (Complex.I * ((k * c.h₀ : ℝ) : ℂ)))
    ((1 / Real.sqrt 2 : ℝ) : ℂ) (Complex.conj_ofReal _) ?_ ?_
    (mul_inv_cancel₀ (Complex.exp_ne_zero _))
  · rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp [Complex.conj_ofReal]
  · rw [← Complex.ofReal_pow, one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Completeness of the chiral basis columns: `V(k) V(k)ᴴ = I`. -/
theorem chiralBasisMat_mul_conjTranspose_self (c : AlternatingChainParams) (k : ℝ) :
    chiralBasisMat c k * (chiralBasisMat c k)ᴴ = 1 :=
  mul_eq_one_comm.mp (chiralBasisMat_conjTranspose_mul_self c k)

private lemma blochDynamicalMat_mul_chiralBasisMat_col (c : AlternatingChainParams) (k : ℝ)
    (j : Fin 4) :
    ∀ i : Fin 4, (blochDynamicalMat c k * chiralBasisMat c k) i j =
      (chiralBasisMat c k * chiralBlockDiagMat c k) i j := by
  obtain ⟨hexp2, hexp_neg2, hcos, hsin⟩ := chiral_trig_identities (k * c.h₀)
  push_cast at hexp2 hexp_neg2 hcos hsin
  have he_inv : Complex.exp (-Complex.I * ((k : ℂ) * (c.h₀ : ℂ))) =
      (Complex.exp (Complex.I * ((k : ℂ) * (c.h₀ : ℂ))))⁻¹ := by
    rw [← Complex.exp_neg, show -(Complex.I * ((k : ℂ) * (c.h₀ : ℂ))) =
      -Complex.I * ((k : ℂ) * (c.h₀ : ℂ)) by ring]
  have he_ne : Complex.exp (Complex.I * ((k : ℂ) * (c.h₀ : ℂ))) ≠ 0 :=
    Complex.exp_ne_zero _
  intro i
  fin_cases j <;> fin_cases i <;>
    · dsimp only [blochDynamicalMat, chiralBasisMat, chiralBlockDiagMat,
        chiralBlockEvenMat, chiralBlockOddMat]
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      dsimp; push_cast
      try rw [hexp2]
      try rw [hexp_neg2]
      rw [hcos, hsin, he_inv]
      field_simp [he_ne]
      first | ring1 | (ring_nf; rw [Complex.I_sq]; ring1)

/-- Intertwining identity `H(k) V(k) = V(k) diag(H_+(k), H_-(k))`. -/
theorem blochDynamicalMat_mul_chiralBasisMat (c : AlternatingChainParams) (k : ℝ) :
    blochDynamicalMat c k * chiralBasisMat c k =
      chiralBasisMat c k * chiralBlockDiagMat c k := by
  ext i j
  exact blochDynamicalMat_mul_chiralBasisMat_col c k j i

/-- Unitary chiral-sublattice block-diagonalization:
`V(k)ᴴ H(k) V(k) = diag(H_+(k), H_-(k))`. -/
theorem chiralBasisMat_conj_blochDynamicalMat (c : AlternatingChainParams) (k : ℝ) :
    (chiralBasisMat c k)ᴴ * blochDynamicalMat c k * chiralBasisMat c k =
      chiralBlockDiagMat c k := by
  calc
    (chiralBasisMat c k)ᴴ * blochDynamicalMat c k * chiralBasisMat c k
      = (chiralBasisMat c k)ᴴ * (blochDynamicalMat c k * chiralBasisMat c k) :=
        Matrix.mul_assoc _ _ _
    _ = (chiralBasisMat c k)ᴴ * (chiralBasisMat c k * chiralBlockDiagMat c k) := by
        rw [blochDynamicalMat_mul_chiralBasisMat]
    _ = ((chiralBasisMat c k)ᴴ * chiralBasisMat c k) * chiralBlockDiagMat c k :=
        (Matrix.mul_assoc _ _ _).symm
    _ = 1 * chiralBlockDiagMat c k := by rw [chiralBasisMat_conjTranspose_mul_self]
    _ = chiralBlockDiagMat c k := Matrix.one_mul _

end ChiralBlockDiagonalization

/-! ### Closed-Form Four-Band Dispersion, BZ-Edge Degeneracy, and Band Gap -/

section BandStructure

/-- Even chiral-sublattice block eigenvalue `μ_{+, ±}(k)` of `blochDynamicalMat c k`. -/
@[expose] noncomputable def chiralBlockEvenEig (c : AlternatingChainParams) (s : ℝ) (k : ℝ) : ℝ :=
  let a := 2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀))
  let b := 2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀))
  let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)
  (a + b + s * Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)) / 2

/-- Definitional unfolding of `chiralBlockEvenEig`. -/
theorem chiralBlockEvenEig_def (c : AlternatingChainParams) (s : ℝ) (k : ℝ) :
    chiralBlockEvenEig c s k =
      let a := 2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀))
      let b := 2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀))
      let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)
      (a + b + s * Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)) / 2 := rfl

/-- Odd chiral-sublattice block eigenvalue `μ_{-, ±}(k)` of `blochDynamicalMat c k`. -/
@[expose] noncomputable def chiralBlockOddEig (c : AlternatingChainParams) (s : ℝ) (k : ℝ) : ℝ :=
  let a := 2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀))
  let b := 2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀))
  let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)
  (a + b + s * Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)) / 2

/-- Definitional unfolding of `chiralBlockOddEig`. -/
theorem chiralBlockOddEig_def (c : AlternatingChainParams) (s : ℝ) (k : ℝ) :
    chiralBlockOddEig c s k =
      let a := 2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀))
      let b := 2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀))
      let g := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)
      (a + b + s * Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)) / 2 := rfl

/-- First (lowest) squared eigenfrequency band `ω₁²(k)` of the Kresling origami chain. -/
@[expose] noncomputable def bandFreqSq₁ (c : AlternatingChainParams) (k : ℝ) : ℝ :=
  min (chiralBlockEvenEig c (-1) k) (chiralBlockOddEig c (-1) k)

/-- Second squared eigenfrequency band `ω₂²(k)` of the Kresling origami chain. -/
@[expose] noncomputable def bandFreqSq₂ (c : AlternatingChainParams) (k : ℝ) : ℝ :=
  max (chiralBlockEvenEig c (-1) k) (chiralBlockOddEig c (-1) k)

/-- Third squared eigenfrequency band `ω₃²(k)` of the Kresling origami chain. -/
@[expose] noncomputable def bandFreqSq₃ (c : AlternatingChainParams) (k : ℝ) : ℝ :=
  min (chiralBlockEvenEig c 1 k) (chiralBlockOddEig c 1 k)

/-- Fourth (highest) squared eigenfrequency band `ω₄²(k)` of the Kresling origami chain. -/
@[expose] noncomputable def bandFreqSq₄ (c : AlternatingChainParams) (k : ℝ) : ℝ :=
  max (chiralBlockEvenEig c 1 k) (chiralBlockOddEig c 1 k)

private lemma symm2_eigenvector_of_char (a b g μ : ℝ)
    (hchar : (μ - a) * (μ - b) = g ^ 2) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ !![a, g; g, b] *ᵥ v = μ • v := by
  by_cases hg : g = 0
  · rcases mul_eq_zero.mp (by rw [hchar, hg]; norm_num : (μ - a) * (μ - b) = 0) with h | h
    · refine ⟨![1, 0], fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_zero.mp h, hg]
    · refine ⟨![0, 1], fun h0 ↦ by simpa using congrFun h0 1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_zero.mp h, hg]
  · refine ⟨![g, μ - a], fun h0 ↦ hg (by simpa using congrFun h0 0), funext fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hchar

private lemma symm2_complex_eigenvector (a b g s : ℝ) (hs : s = 1 ∨ s = -1) :
    let μ := (a + b + s * Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2)) / 2
    ∃ v₀ v₁ : ℂ, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧
      (a : ℂ) * v₀ + (g : ℂ) * v₁ = (μ : ℂ) * v₀ ∧
      (g : ℂ) * v₀ + (b : ℂ) * v₁ = (μ : ℂ) * v₁ := by
  intro μ
  have hchar : (μ - a) * (μ - b) = g ^ 2 := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hdisc : Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2) ^ 2 = (a - b) ^ 2 + 4 * g ^ 2 :=
      Real.sq_sqrt (by positivity)
    calc (μ - a) * (μ - b)
        = (s ^ 2 * Real.sqrt ((a - b) ^ 2 + 4 * g ^ 2) ^ 2 - (a - b) ^ 2) / 4 := by
          dsimp [μ]; ring
      _ = g ^ 2 := by rw [hs2, hdisc]; ring
  obtain ⟨v, hv0, hv⟩ := symm2_eigenvector_of_char a b g μ hchar
  refine ⟨(v 0 : ℂ), (v 1 : ℂ), ?_, ?_, ?_⟩
  · by_contra h; push Not at h
    exact hv0 (funext fun i ↦ by fin_cases i <;> exact Complex.ofReal_eq_zero.mp (by tauto))
  · exact_mod_cast (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0)
  · exact_mod_cast (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1)

private lemma blochDynamicalMat_eigenvector_of_diag (c : AlternatingChainParams) (k : ℝ)
    (w : Fin 4 → ℂ) (hw : w ≠ 0) (μ : ℂ) (hdiag : chiralBlockDiagMat c k *ᵥ w = μ • w) :
    ∃ U : Fin 4 → ℂ, U ≠ 0 ∧ blochDynamicalMat c k *ᵥ U = μ • U := by
  refine ⟨chiralBasisMat c k *ᵥ w, fun h0 ↦ hw ?_, ?_⟩
  · calc w = ((chiralBasisMat c k)ᴴ * chiralBasisMat c k) *ᵥ w := by
          rw [chiralBasisMat_conjTranspose_mul_self, Matrix.one_mulVec]
      _ = (chiralBasisMat c k)ᴴ *ᵥ (chiralBasisMat c k *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · calc blochDynamicalMat c k *ᵥ (chiralBasisMat c k *ᵥ w)
        = (chiralBasisMat c k * chiralBlockDiagMat c k) *ᵥ w := by
          rw [Matrix.mulVec_mulVec, blochDynamicalMat_mul_chiralBasisMat]
      _ = μ • (chiralBasisMat c k *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]

/-- Each of the two even-block eigenvalues `μ_{+, ±}(k)` is an exact eigenvalue of
`blochDynamicalMat c k`. -/
theorem chiralBlockEvenEig_isEigenvalue_pm (c : AlternatingChainParams)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℝ) :
    ∃ U : Fin 4 → ℂ, U ≠ 0 ∧
      blochDynamicalMat c k *ᵥ U = ((chiralBlockEvenEig c s k : ℝ) : ℂ) • U := by
  obtain ⟨v₀, v₁, hv, h0, h1⟩ := symm2_complex_eigenvector
    (2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀))) (2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀)))
    (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)) s hs
  refine blochDynamicalMat_eigenvector_of_diag c k ![v₀, v₁, 0, 0]
    (fun hw ↦ hv.elim (fun h ↦ h (by simpa using congrFun hw 0))
      (fun h ↦ h (by simpa using congrFun hw 1)))
    ((chiralBlockEvenEig c s k : ℝ) : ℂ) (funext fun i ↦ ?_)
  fin_cases i
  · simpa [chiralBlockDiagMat, chiralBlockEvenMat, chiralBlockEvenEig, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] using h0
  · simpa [chiralBlockDiagMat, chiralBlockEvenMat, chiralBlockEvenEig, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] using h1
  · simp [chiralBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [chiralBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Each of the two odd-block eigenvalues `μ_{-, ±}(k)` is an exact eigenvalue of
`blochDynamicalMat c k`. -/
theorem chiralBlockOddEig_isEigenvalue_pm (c : AlternatingChainParams)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℝ) :
    ∃ U : Fin 4 → ℂ, U ≠ 0 ∧
      blochDynamicalMat c k *ᵥ U = ((chiralBlockOddEig c s k : ℝ) : ℂ) • U := by
  obtain ⟨v₀, v₁, hv, h0, h1⟩ := symm2_complex_eigenvector
    (2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀))) (2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀)))
    (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)) s hs
  refine blochDynamicalMat_eigenvector_of_diag c k ![0, 0, v₀, v₁]
    (fun hw ↦ hv.elim (fun h ↦ h (by simpa using congrFun hw 2))
      (fun h ↦ h (by simpa using congrFun hw 3)))
    ((chiralBlockOddEig c s k : ℝ) : ℂ) (funext fun i ↦ ?_)
  fin_cases i
  · simp [chiralBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [chiralBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simpa [chiralBlockDiagMat, chiralBlockOddMat, chiralBlockOddEig, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] using h0
  · simpa [chiralBlockDiagMat, chiralBlockOddMat, chiralBlockOddEig, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] using h1

private lemma det_blockDiag_four (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (!![A 0 0, A 0 1, 0, 0;
        A 1 0, A 1 1, 0, 0;
        0, 0, B 0 0, B 0 1;
        0, 0, B 1 0, B 1 1] : Matrix (Fin 4) (Fin 4) ℂ).det = A.det * B.det := by
  have h0 : (finSumFinEquiv.symm (0 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv.symm (1 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inl 1 := by decide
  have h2 : (finSumFinEquiv.symm (2 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inr 0 := by decide
  have h3 : (finSumFinEquiv.symm (3 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inr 1 := by decide
  have h : (!![A 0 0, A 0 1, 0, 0;
      A 1 0, A 1 1, 0, 0;
      0, 0, B 0 0, B 0 1;
      0, 0, B 1 0, B 1 1] : Matrix (Fin 4) (Fin 4) ℂ) =
      (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3]
  rw [h, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

private lemma det_sub_symm2 (a b g μ r₁ r₂ : ℂ)
    (hsum : r₁ + r₂ = a + b) (hprod : r₁ * r₂ = a * b - g ^ 2) :
    (!![μ - a, -g; -g, μ - b] : Matrix (Fin 2) (Fin 2) ℂ).det =
      (μ - r₁) * (μ - r₂) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (μ - a) * (μ - b) - -g * -g
      = μ ^ 2 - μ * (a + b) + (a * b - g ^ 2) := by ring
    _ = μ ^ 2 - μ * (r₁ + r₂) + r₁ * r₂ := by rw [hsum, hprod]
    _ = (μ - r₁) * (μ - r₂) := by ring

private lemma complex_mul_sub_min_max (μ : ℂ) (x y : ℝ) :
    (μ - ((min x y : ℝ) : ℂ)) * (μ - ((max x y : ℝ) : ℂ)) =
      (μ - (x : ℂ)) * (μ - (y : ℂ)) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; ring

/-- **Exact Characteristic Determinant Factorization**: for every parameter set `c`, wave number
`k`, and complex spectral parameter `μ`,
`det(μ I - H(k)) = (μ - ω₁²(k)) (μ - ω₂²(k)) (μ - ω₃²(k)) (μ - ω₄²(k))`. -/
theorem det_sub_blochDynamicalMat (c : AlternatingChainParams) (k : ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - blochDynamicalMat c k).det =
      (μ - (bandFreqSq₁ c k : ℂ)) * (μ - (bandFreqSq₂ c k : ℂ)) *
        (μ - (bandFreqSq₃ c k : ℂ)) * (μ - (bandFreqSq₄ c k : ℂ)) := by
  have hconj : (chiralBasisMat c k)ᴴ *
      (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - blochDynamicalMat c k) * chiralBasisMat c k =
      μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - chiralBlockDiagMat c k := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      chiralBasisMat_conjTranspose_mul_self, chiralBasisMat_conj_blochDynamicalMat]
  have hunit : (chiralBasisMat c k)ᴴ.det * (chiralBasisMat c k).det = 1 := by
    rw [← Matrix.det_mul, chiralBasisMat_conjTranspose_mul_self, Matrix.det_one]
  have hdet_eq : (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - blochDynamicalMat c k).det =
      (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - chiralBlockDiagMat c k).det := by
    calc (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - blochDynamicalMat c k).det
        = (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - blochDynamicalMat c k).det *
            ((chiralBasisMat c k)ᴴ.det * (chiralBasisMat c k).det) := by rw [hunit, mul_one]
      _ = ((chiralBasisMat c k)ᴴ * (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - blochDynamicalMat c k) *
            chiralBasisMat c k).det := by simp only [Matrix.det_mul]; ring
      _ = (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - chiralBlockDiagMat c k).det := by rw [hconj]
  set ae : ℝ := 2 * c.κ₁ / c.m * (1 - Real.cos (k * c.h₀))
  set be : ℝ := 2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀))
  set ao : ℝ := 2 * c.κ₁ / c.m * (1 + Real.cos (k * c.h₀))
  set bo : ℝ := 2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀))
  set g : ℝ := 2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![μ - (ae : ℂ), -(g : ℂ); -(g : ℂ), μ - (be : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![μ - (ao : ℂ), -(g : ℂ); -(g : ℂ), μ - (bo : ℂ)]
  have hmat : μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - chiralBlockDiagMat c k =
      !![A 0 0, A 0 1, 0, 0; A 1 0, A 1 1, 0, 0; 0, 0, B 0 0, B 0 1; 0, 0, B 1 0, B 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, chiralBlockDiagMat, chiralBlockEvenMat, chiralBlockOddMat, ae, be, ao, bo, g]
  have hqe := quadratic_roots_real ae be g; have hqo := quadratic_roots_real ao bo g
  have he_sum : (chiralBlockEvenEig c (-1) k : ℂ) + (chiralBlockEvenEig c 1 k : ℂ) =
      (ae : ℂ) + (be : ℂ) := by exact_mod_cast
    (by simpa [chiralBlockEvenEig, ae, be, g, sub_eq_add_neg, neg_one_mul] using hqe.2.1)
  have he_prod : (chiralBlockEvenEig c (-1) k : ℂ) * (chiralBlockEvenEig c 1 k : ℂ) =
      (ae : ℂ) * (be : ℂ) - (g : ℂ) ^ 2 := by exact_mod_cast
    (by simpa [chiralBlockEvenEig, ae, be, g, sub_eq_add_neg, neg_one_mul] using hqe.2.2.1)
  have ho_sum : (chiralBlockOddEig c (-1) k : ℂ) + (chiralBlockOddEig c 1 k : ℂ) =
      (ao : ℂ) + (bo : ℂ) := by exact_mod_cast
    (by simpa [chiralBlockOddEig, ao, bo, g, sub_eq_add_neg, neg_one_mul] using hqo.2.1)
  have ho_prod : (chiralBlockOddEig c (-1) k : ℂ) * (chiralBlockOddEig c 1 k : ℂ) =
      (ao : ℂ) * (bo : ℂ) - (g : ℂ) ^ 2 := by exact_mod_cast
    (by simpa [chiralBlockOddEig, ao, bo, g, sub_eq_add_neg, neg_one_mul] using hqo.2.2.1)
  have hm1 := complex_mul_sub_min_max μ (chiralBlockEvenEig c (-1) k) (chiralBlockOddEig c (-1) k)
  have hm2 := complex_mul_sub_min_max μ (chiralBlockEvenEig c 1 k) (chiralBlockOddEig c 1 k)
  calc (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - blochDynamicalMat c k).det
      = (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - chiralBlockDiagMat c k).det := hdet_eq
    _ = ((μ - (chiralBlockEvenEig c (-1) k : ℂ)) * (μ - (chiralBlockEvenEig c 1 k : ℂ))) *
          ((μ - (chiralBlockOddEig c (-1) k : ℂ)) * (μ - (chiralBlockOddEig c 1 k : ℂ))) := by
        rw [hmat, det_blockDiag_four, det_sub_symm2 ae be g μ _ _ he_sum he_prod,
          det_sub_symm2 ao bo g μ _ _ ho_sum ho_prod]
    _ = ((μ - (chiralBlockEvenEig c (-1) k : ℂ)) * (μ - (chiralBlockOddEig c (-1) k : ℂ))) *
          ((μ - (chiralBlockEvenEig c 1 k : ℂ)) * (μ - (chiralBlockOddEig c 1 k : ℂ))) := by ring
    _ = ((μ - ((min (chiralBlockEvenEig c (-1) k) (chiralBlockOddEig c (-1) k) : ℝ) : ℂ)) *
          (μ - ((max (chiralBlockEvenEig c (-1) k) (chiralBlockOddEig c (-1) k) : ℝ) : ℂ))) *
          ((μ - ((min (chiralBlockEvenEig c 1 k) (chiralBlockOddEig c 1 k) : ℝ) : ℂ)) *
          (μ - ((max (chiralBlockEvenEig c 1 k) (chiralBlockOddEig c 1 k) : ℝ) : ℂ))) := by
        rw [← hm1, ← hm2]
    _ = (μ - (bandFreqSq₁ c k : ℂ)) * (μ - (bandFreqSq₂ c k : ℂ)) *
          (μ - (bandFreqSq₃ c k : ℂ)) * (μ - (bandFreqSq₄ c k : ℂ)) := by
        dsimp only [bandFreqSq₁, bandFreqSq₂, bandFreqSq₃, bandFreqSq₄]; ring

/-- **Complete Spectrum Classification**: `μ : ℂ` is an eigenvalue of `blochDynamicalMat c k` if
and only if `μ` equals one of the four closed-form squared eigenfrequency bands
`ω₁²(k), ω₂²(k), ω₃²(k), ω₄²(k)`. -/
theorem blochDynamicalMat_isEigenvalue_iff_mem_bands (c : AlternatingChainParams) (k : ℝ)
    (μ : ℂ) :
    (∃ U : Fin 4 → ℂ, U ≠ 0 ∧ blochDynamicalMat c k *ᵥ U = μ • U) ↔
      μ = (bandFreqSq₁ c k : ℂ) ∨ μ = (bandFreqSq₂ c k : ℂ) ∨
        μ = (bandFreqSq₃ c k : ℂ) ∨ μ = (bandFreqSq₄ c k : ℂ) := by
  have heig : (∃ U : Fin 4 → ℂ, U ≠ 0 ∧ blochDynamicalMat c k *ᵥ U = μ • U) ↔
      (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - blochDynamicalMat c k).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  rw [heig, det_sub_blochDynamicalMat]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- Real-eigenvalue specialization of `blochDynamicalMat_isEigenvalue_iff_mem_bands`. -/
theorem blochDynamicalMat_realEigenvalue_iff_mem_bands (c : AlternatingChainParams) (k μ : ℝ) :
    (∃ U : Fin 4 → ℂ, U ≠ 0 ∧ blochDynamicalMat c k *ᵥ U = (μ : ℂ) • U) ↔
      μ = bandFreqSq₁ c k ∨ μ = bandFreqSq₂ c k ∨
        μ = bandFreqSq₃ c k ∨ μ = bandFreqSq₄ c k := by
  rw [blochDynamicalMat_isEigenvalue_iff_mem_bands]
  simp only [Complex.ofReal_inj]

/-- Non-decreasing ordering of the four closed-form squared eigenfrequency bands:
`ω₁²(k) ≤ ω₂²(k) ≤ ω₃²(k) ≤ ω₄²(k)` for every wave number `k`. -/
theorem bandFreqSq_ordered (c : AlternatingChainParams) (k : ℝ) :
    bandFreqSq₁ c k ≤ bandFreqSq₂ c k ∧
      bandFreqSq₂ c k ≤ bandFreqSq₃ c k ∧
      bandFreqSq₃ c k ≤ bandFreqSq₄ c k := by
  have he : chiralBlockEvenEig c (-1) k ≤ chiralBlockEvenEig c 1 k := by
    dsimp [chiralBlockEvenEig]; linarith [Real.sqrt_nonneg ((2 * c.κ₁ / c.m *
      (1 - Real.cos (k * c.h₀)) - 2 * c.κ₂ / c.j * (1 + Real.cos (k * c.h₀))) ^ 2 +
      4 * (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)) ^ 2)]
  have ho : chiralBlockOddEig c (-1) k ≤ chiralBlockOddEig c 1 k := by
    dsimp [chiralBlockOddEig]; linarith [Real.sqrt_nonneg ((2 * c.κ₁ / c.m *
      (1 + Real.cos (k * c.h₀)) - 2 * c.κ₂ / c.j * (1 - Real.cos (k * c.h₀))) ^ 2 +
      4 * (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)) ^ 2)]
  have hcross : chiralBlockEvenEig c (-1) k ≤ chiralBlockOddEig c 1 k ∧
      chiralBlockOddEig c (-1) k ≤ chiralBlockEvenEig c 1 k := by
    dsimp [chiralBlockEvenEig, chiralBlockOddEig]
    set u := 2 * c.κ₁ / c.m; set v := 2 * c.κ₂ / c.j; set x := Real.cos (k * c.h₀)
    have hx_lo : -1 ≤ x := Real.neg_one_le_cos _; have hx_hi : x ≤ 1 := Real.cos_le_one _
    set de := Real.sqrt ((u * (1 - x) - v * (1 + x)) ^ 2 +
      4 * (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)) ^ 2)
    set do' := Real.sqrt ((u * (1 + x) - v * (1 - x)) ^ 2 +
      4 * (2 * c.γ / Real.sqrt (c.m * c.j) * Real.sin (k * c.h₀)) ^ 2)
    have hde : |u * (1 - x) - v * (1 + x)| ≤ de :=
      Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hdo : |u * (1 + x) - v * (1 - x)| ≤ do' :=
      Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have habs_sum : |2 * (u - v)| ≤ de + do' := by
      have h := abs_add_le (u * (1 + x) - v * (1 - x)) (u * (1 - x) - v * (1 + x))
      rw [show (u * (1 + x) - v * (1 - x)) + (u * (1 - x) - v * (1 + x)) =
        2 * (u - v) by ring] at h
      linarith
    have hp1 : 2 * (u - v) * x ≤ |2 * (u - v)| := by
      nlinarith only [hx_lo, hx_hi, le_abs_self (2 * (u - v)), neg_le_abs (2 * (u - v))]
    have hp2 : -(2 * (u - v) * x) ≤ |2 * (u - v)| := by
      nlinarith only [hx_lo, hx_hi, le_abs_self (2 * (u - v)), neg_le_abs (2 * (u - v))]
    constructor <;> linarith
  refine ⟨min_le_max, max_le (le_min he hcross.1) (le_min hcross.2 ho), min_le_max⟩

private lemma block_lower_root_nonneg {m j κ₁ κ₂ γ c₁ c₂ s : ℝ}
    (hm : 0 < m) (hj : 0 < j) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hdet : γ ^ 2 < κ₁ * κ₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hs : s ^ 2 = c₁ * c₂) :
    0 ≤ (2 * κ₁ / m * c₁ + 2 * κ₂ / j * c₂ +
      (-1) * Real.sqrt ((2 * κ₁ / m * c₁ - 2 * κ₂ / j * c₂) ^ 2 +
        4 * (2 * γ / Real.sqrt (m * j) * s) ^ 2)) / 2 := by
  have hmj_pos : 0 < m * j := mul_pos hm hj
  have hsqrt_sq : Real.sqrt (m * j) ^ 2 = m * j := Real.sq_sqrt hmj_pos.le
  have h1 : (2 * γ / Real.sqrt (m * j) * s) ^ 2 = 4 * γ ^ 2 / (m * j) * (c₁ * c₂) := by
    rw [mul_pow, div_pow, mul_pow, hsqrt_sq, hs]; ring
  have h2 : (2 * κ₁ / m * c₁) * (2 * κ₂ / j * c₂) = 4 * (κ₁ * κ₂) / (m * j) * (c₁ * c₂) := by
    ring
  have hqr := (quadratic_roots_real (2 * κ₁ / m * c₁) (2 * κ₂ / j * c₂)
    (2 * γ / Real.sqrt (m * j) * s)).2.2.2 (by positivity) (by positivity) ?_
  · simpa [sub_eq_add_neg, neg_one_mul] using hqr
  · rw [h1, h2]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdet.le (by norm_num)) hmj_pos.le)
      (mul_nonneg hc₁ hc₂)

/-- Under admissibility, the lowest band `ω₁²(k)` is nonnegative for all `k` and vanishes at `k = 0`
(the acoustic zero mode at the Brillouin zone center). -/
theorem bandFreqSq₁_nonneg (c : AlternatingChainParams) (hc : c.Admissible) (k : ℝ) :
    0 ≤ bandFreqSq₁ c k := by
  obtain ⟨hm, hj, _, hκ₁, hκ₂, hdet⟩ := hc
  have hc1 : 0 ≤ 1 - Real.cos (k * c.h₀) := sub_nonneg.mpr (Real.cos_le_one _)
  have hc2 : 0 ≤ 1 + Real.cos (k * c.h₀) := by linarith [Real.neg_one_le_cos (k * c.h₀)]
  have hs1 : Real.sin (k * c.h₀) ^ 2 = (1 - Real.cos (k * c.h₀)) * (1 + Real.cos (k * c.h₀)) := by
    linarith [Real.sin_sq_add_cos_sq (k * c.h₀)]
  exact le_min (block_lower_root_nonneg hm hj hκ₁ hκ₂ hdet hc1 hc2 hs1)
    (block_lower_root_nonneg hm hj hκ₁ hκ₂ hdet hc2 hc1 (by linarith [hs1]))

/-- At the Brillouin zone center `k = 0`, the lowest band vanishes (`ω₁²(0) = 0`) whenever
`0 ≤ c.κ₁ / c.m` and `0 ≤ c.κ₂ / c.j`. -/
theorem bandFreqSq₁_zero (c : AlternatingChainParams) (hκ₁ : 0 ≤ c.κ₁ / c.m)
    (hκ₂ : 0 ≤ c.κ₂ / c.j) :
    bandFreqSq₁ c 0 = 0 := by
  have h1 : 0 ≤ 2 * c.κ₂ / c.j * (1 + 1) := by
    rw [show 2 * c.κ₂ / c.j * (1 + 1) = 4 * (c.κ₂ / c.j) by ring]; positivity
  have h2 : 0 ≤ 2 * c.κ₁ / c.m * (1 + 1) := by
    rw [show 2 * c.κ₁ / c.m * (1 + 1) = 4 * (c.κ₁ / c.m) by ring]; positivity
  have he : chiralBlockEvenEig c (-1) 0 = 0 := by
    simp only [chiralBlockEvenEig, zero_mul, Real.cos_zero, sub_self, mul_zero,
      Real.sin_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_sub, neg_sq,
      Real.sqrt_sq h1]; ring
  have ho : chiralBlockOddEig c (-1) 0 = 0 := by
    simp only [chiralBlockOddEig, zero_mul, Real.cos_zero, sub_self, mul_zero,
      Real.sin_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero,
      Real.sqrt_sq h2]; ring
  simp [bandFreqSq₁, he, ho]

/-- **Brillouin-Zone Edge Double Degeneracy (Section III, Fig. 2(b))**: at the first Brillouin
zone boundaries `k = ±π / (2 h₀)`, `cos(k h₀) = 0`, so the even and odd chiral blocks coincide
and both the lower two bands `(1, 2)` and the upper two bands `(3, 4)` form exact double
degeneracy points: `ω₁²(±π/(2h₀)) = ω₂²(±π/(2h₀))` and `ω₃²(±π/(2h₀)) = ω₄²(±π/(2h₀))`. -/
theorem bandFreqSq_bzEdge_degenerate (c : AlternatingChainParams) (hh : c.h₀ ≠ 0) :
    bandFreqSq₁ c (Real.pi / (2 * c.h₀)) = bandFreqSq₂ c (Real.pi / (2 * c.h₀)) ∧
      bandFreqSq₃ c (Real.pi / (2 * c.h₀)) = bandFreqSq₄ c (Real.pi / (2 * c.h₀)) ∧
      bandFreqSq₁ c (-(Real.pi / (2 * c.h₀))) = bandFreqSq₂ c (-(Real.pi / (2 * c.h₀))) ∧
      bandFreqSq₃ c (-(Real.pi / (2 * c.h₀))) = bandFreqSq₄ c (-(Real.pi / (2 * c.h₀))) := by
  have hp : ∀ s, chiralBlockEvenEig c s (Real.pi / (2 * c.h₀)) =
      chiralBlockOddEig c s (Real.pi / (2 * c.h₀)) := fun s ↦ by
    simp [chiralBlockEvenEig, chiralBlockOddEig, show Real.pi / (2 * c.h₀) * c.h₀ = Real.pi / 2 by
      field_simp [hh]]
  have hn : ∀ s, chiralBlockEvenEig c s (-(Real.pi / (2 * c.h₀))) =
      chiralBlockOddEig c s (-(Real.pi / (2 * c.h₀))) := fun s ↦ by
    simp [chiralBlockEvenEig, chiralBlockOddEig,
      show -(Real.pi / (2 * c.h₀)) * c.h₀ = -(Real.pi / 2) by field_simp [hh]]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [bandFreqSq₁, bandFreqSq₂, bandFreqSq₃, bandFreqSq₄, hp, hn]

/-- **Band Gap at the Brillouin Zone Boundary (Section III, Fig. 2(b))**: at `k = ±π / (2 h₀)`,
whenever `2 κ₁ / m ≠ 2 κ₂ / j` or `γ ≠ 0` (with `m, j > 0`), the degenerate lower pair is strictly
separated from the degenerate upper pair: `ω₂²(±π/(2h₀)) < ω₃²(±π/(2h₀))`. -/
theorem bandGap_pos_at_bzEdge (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hh : c.h₀ ≠ 0) (hne : 2 * c.κ₁ / c.m ≠ 2 * c.κ₂ / c.j ∨ c.γ ≠ 0) :
    bandFreqSq₂ c (Real.pi / (2 * c.h₀)) < bandFreqSq₃ c (Real.pi / (2 * c.h₀)) := by
  have hk : Real.pi / (2 * c.h₀) * c.h₀ = Real.pi / 2 := by field_simp [hh]
  have hcos : Real.cos (Real.pi / (2 * c.h₀) * c.h₀) = 0 := by rw [hk, Real.cos_pi_div_two]
  have hsin : Real.sin (Real.pi / (2 * c.h₀) * c.h₀) = 1 := by rw [hk, Real.sin_pi_div_two]
  have hdisc_pos : 0 < (2 * c.κ₁ / c.m - 2 * c.κ₂ / c.j) ^ 2 +
      4 * (2 * c.γ / Real.sqrt (c.m * c.j)) ^ 2 := by
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) (by positivity)
    · refine add_pos_of_nonneg_of_pos (sq_nonneg _) ?_
      have hs : 0 < Real.sqrt (c.m * c.j) := Real.sqrt_pos.mpr (mul_pos hm hj)
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero h2)
        hs.ne'))
  have hsq := Real.sqrt_pos.mpr hdisc_pos
  have he : chiralBlockEvenEig c (-1) (Real.pi / (2 * c.h₀)) <
      chiralBlockEvenEig c 1 (Real.pi / (2 * c.h₀)) := by
    simp only [chiralBlockEvenEig, hcos, hsin, sub_zero, add_zero, mul_one]; linarith
  have ho : chiralBlockOddEig c (-1) (Real.pi / (2 * c.h₀)) <
      chiralBlockOddEig c 1 (Real.pi / (2 * c.h₀)) := by
    simp only [chiralBlockOddEig, hcos, hsin, sub_zero, add_zero, mul_one]; linarith
  simp only [bandFreqSq₂, bandFreqSq₃, max_lt_iff, lt_min_iff]
  exact ⟨⟨he, by simpa [chiralBlockEvenEig, chiralBlockOddEig, hcos] using he⟩,
    ⟨by simpa [chiralBlockEvenEig, chiralBlockOddEig, hcos] using ho, ho⟩⟩

private lemma paperChain_gamma_lt : paperChain.γ < -(8196 / 10) := by
  have hpi := Real.pi_pos
  have hsqrt3 : Real.sqrt 3 ∈ Set.Ioo (173205 / 100000 : ℝ) (173206 / 100000) :=
    ⟨Real.lt_sqrt_of_sq_lt (by norm_num), by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hcubic : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₂ ≤ 1 / 2 → t₁ < t₂ →
      3 * t₁ - 4 * t₁ ^ 3 < 3 * t₂ - 4 * t₂ ^ 3 := fun {t₁ t₂} _ _ hlt ↦ by
    have hdiff : (3 * t₂ - 4 * t₂ ^ 3) - (3 * t₁ - 4 * t₁ ^ 3) =
        (t₂ - t₁) * (3 - 4 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)) := by ring
    have hsq : t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 < 3 / 4 := by nlinarith
    linarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 3 - 4 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2))]
  have hsin_pi9 : Real.sin (Real.pi / 9) ∈ Set.Ioo (34202 / 100000 : ℝ) (34203 / 100000) := by
    have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have hs1 : Real.sin (Real.pi / 9) ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact (Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : Real.pi / 9 < Real.pi / 6)).le
    have htr : 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 = Real.sqrt 3 / 2 := by
      rw [← Real.sin_three_mul, show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.sin_pi_div_three]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 3 / 2 := by positivity
    refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩ <;> push Not at hle
    · have hcub :=
        htr ▸ hle.eq_or_lt.elim (fun h ↦ by rw [h]) (fun h ↦ (hcubic hs0 (by norm_num) h).le)
      have : 3 ≤ 4 * (3 * (34202 / 100000 : ℝ) - 4 * (34202 / 100000) ^ 3) ^ 2 := by nlinarith
      norm_num at this
    · have hcub :=
        htr ▸ hle.eq_or_lt.elim (fun h ↦ by rw [h]) (fun h ↦ (hcubic (by norm_num) hs1 h).le)
      have : 4 * (3 * (34203 / 100000 : ℝ) - 4 * (34203 / 100000) ^ 3) ^ 2 ≤ 3 := by nlinarith
      norm_num at this
  have hcos_pi9 : Real.cos (Real.pi / 9) ∈ Set.Ioo (9396 / 10000 : ℝ) (9397 / 10000) := by
    have hc0 : 0 < Real.cos (Real.pi / 9) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcs : Real.cos (Real.pi / 9) ^ 2 = 1 - Real.sin (Real.pi / 9) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 9)]
    exact ⟨by nlinarith only [hc0, hcs, hsin_pi9.1, hsin_pi9.2],
      by nlinarith only [hc0, hcs, hsin_pi9.1, hsin_pi9.2]⟩
  have hc70 : Real.cos (70 * Real.pi / 180) = Real.sin (Real.pi / 9) := by
    rw [show (70 * Real.pi / 180 : ℝ) = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]
  have hs70 : Real.sin (70 * Real.pi / 180) = Real.cos (Real.pi / 9) := by
    rw [show (70 * Real.pi / 180 : ℝ) = Real.pi / 2 - Real.pi / 9 by ring, Real.sin_pi_div_two_sub]
  obtain ⟨hN, hR, hh0, htw, hka, hkb, hkpsi⟩ :=
    (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      paperTrussCell.design.numVertices = 6 ∧ paperTrussCell.design.radius = 36 / 1000 ∧
        paperTrussCell.design.initialHeight = 30 / 1000 ∧
        paperTrussCell.design.initialTwist = 70 * Real.pi / 180 ∧
        paperTrussCell.ka = 6055 ∧ paperTrussCell.kb = 3743 ∧
        paperTrussCell.kpsi = 7277 / 1000000)
  set a₀ := paperTrussCell.design.creaseLengthA 0 0
  set b₀ := paperTrussCell.design.creaseLengthB 0 0
  set P₀ := paperTrussCell.design.inwardProjection 0
  have ha2_pos : 0 < a₀ ^ 2 := sq_pos_of_pos (admissible_chainCellDesign.creaseLengthA_zero_pos 0)
  have hb2_pos : 0 < b₀ ^ 2 := sq_pos_of_pos (admissible_chainCellDesign.creaseLengthB_zero_pos 0)
  have ha2_lt : a₀ ^ 2 < 150645 / 100000000 := by
    rw [show a₀ ^ 2 = (30 / 1000 : ℝ) ^ 2 + 4 * (36 / 1000) ^ 2 * Real.sin (Real.pi / 9) ^ 2 from by
      dsimp [a₀]; rw [KreslingDesign.creaseLengthA_sq, KreslingDesign.height_zero]
      simp only [hN, hR, hh0, htw, Nat.cast_ofNat, zero_div, zero_add]
      rw [show (70 * Real.pi / 180 / 2 - Real.pi / (2 * 6) : ℝ) = Real.pi / 9 by ring]]
    nlinarith only [hsin_pi9.1, hsin_pi9.2]
  have hb2_lt : b₀ ^ 2 < 394211 / 100000000 := by
    have hcos100 : Real.cos (70 * Real.pi / 180 + Real.pi / 6) =
        Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) - Real.cos (Real.pi / 9) * (1 / 2) := by
      rw [Real.cos_add, hc70, hs70, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hhalf : Real.sin (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6)) ^ 2 =
        (1 - (Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) -
          Real.cos (Real.pi / 9) * (1 / 2))) / 2 := by
      have h := Real.cos_two_mul (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6))
      rw [show 2 * (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6)) =
          70 * Real.pi / 180 + Real.pi / 6 by ring, hcos100] at h
      linarith [Real.sin_sq_add_cos_sq (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6))]
    rw [show b₀ ^ 2 = (30 / 1000 : ℝ) ^ 2 + 4 * (36 / 1000) ^ 2 *
        ((1 - (Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) -
          Real.cos (Real.pi / 9) * (1 / 2))) / 2) from by
      dsimp [b₀]; rw [KreslingDesign.creaseLengthB_sq, KreslingDesign.height_zero]
      simp only [hN, hR, hh0, htw, Nat.cast_ofNat, zero_div, zero_add, hhalf]]
    nlinarith only [hsin_pi9.1, hcos_pi9.2, hsqrt3.1]
  have hP_mem : P₀ ∈ Set.Ioo (188638 / 10000000 : ℝ) (188644 / 10000000) := by
    rw [show P₀ = (36 / 1000 : ℝ) * (Real.sqrt 3 / 2 - Real.sin (Real.pi / 9)) from by
      dsimp [P₀]; rw [KreslingDesign.inwardProjection_def]
      simp only [hN, hR, htw, Nat.cast_ofNat, zero_add, Real.cos_pi_div_six, hc70]]
    exact ⟨by linarith [hsqrt3.1, hsin_pi9.2], by linarith [hsqrt3.2, hsin_pi9.1]⟩
  have hsin40 : (6427 / 10000 : ℝ) < Real.sin (70 * Real.pi / 180 - Real.pi / 6) := by
    rw [show 70 * Real.pi / 180 - Real.pi / 6 = 2 * (Real.pi / 9) by ring, Real.sin_two_mul]
    nlinarith only [hsin_pi9.1, hcos_pi9.1]
  have hsin100 : (9847 / 10000 : ℝ) < Real.sin (70 * Real.pi / 180 + Real.pi / 6) := by
    rw [Real.sin_add, hs70, hc70, Real.cos_pi_div_six, Real.sin_pi_div_six]
    nlinarith only [hcos_pi9.1, hsqrt3.1, hsin_pi9.1]
  have hqA := lt_trans (div_lt_div_of_pos_left (by norm_num) ha2_pos ha2_lt)
    (div_lt_div_of_pos_right hsin40 ha2_pos)
  have hqB := lt_trans (div_lt_div_of_pos_left (by norm_num) hb2_pos hb2_lt)
    (div_lt_div_of_pos_right hsin100 hb2_pos)
  have hden1 : (125584 / 100000000 : ℝ) < P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2 := by
    nlinarith only [hP_mem.1]
  have hden2 : (125584 / 100000000 : ℝ) ^ 2 < (P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2) ^ 2 := by
    nlinarith only [hden1]
  have hqP : P₀ * Real.cos (Real.pi / 9) / (P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2) ^ 2 <
      ((188644 / 10000000 : ℝ) * (9397 / 10000)) / (125584 / 100000000 : ℝ) ^ 2 :=
    lt_trans (div_lt_div_of_pos_right
        (by nlinarith only [hP_mem.1, hP_mem.2, hcos_pi9.1, hcos_pi9.2]) (by positivity))
      (div_lt_div_of_pos_left (by norm_num) (by positivity) hden2)
  have hden0 : P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2 ≠ 0 := by positivity
  have hγ_eq : paperChain.γ =
      -6 * 6055 * (30 / 1000) * (36 / 1000) ^ 2 *
          (Real.sin (70 * Real.pi / 180 - Real.pi / 6) / a₀ ^ 2) -
        6 * 3743 * (30 / 1000) * (36 / 1000) ^ 2 *
          (Real.sin (70 * Real.pi / 180 + Real.pi / 6) / b₀ ^ 2) +
        2 * 6 * (7277 / 1000000) * (36 / 1000) * (30 / 1000) *
          (P₀ * Real.cos (Real.pi / 9) / (P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2) ^ 2) := by
    have hdef12 : paperTrussCell.stiffnessCoeff12 =
        paperTrussCell.design.numVertices * paperTrussCell.ka * paperTrussCell.design.gradA₀ 0 *
          paperTrussCell.design.gradA₀ 1 +
        paperTrussCell.design.numVertices * paperTrussCell.kb * paperTrussCell.design.gradB₀ 0 *
          paperTrussCell.design.gradB₀ 1 +
        2 * paperTrussCell.design.numVertices * paperTrussCell.kpsi *
          paperTrussCell.design.gradPsi₀ 0 * paperTrussCell.design.gradPsi₀ 1 := rfl
    change paperTrussCell.stiffnessCoeff12 = _
    rw [hdef12, KreslingDesign.gradA₀_zero, KreslingDesign.gradA₀_one,
      KreslingDesign.gradB₀_zero, KreslingDesign.gradB₀_one,
      KreslingDesign.gradPsi₀_zero, KreslingDesign.gradPsi₀_one]
    simp only [hN, hR, hh0, htw, hka, hkb, hkpsi, Nat.cast_ofNat, hs70]
    field_simp [ha2_pos.ne', hb2_pos.ne', hden0]; ring
  rw [hγ_eq]; linarith only [hqA, hqB, hqP]

private lemma paperChain_block_bounds (c : ℝ) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    let a := 2 * paperChain.κ₁ / paperChain.m * (1 - c)
    let b := 2 * paperChain.κ₂ / paperChain.j * (1 + c)
    let g2 := 4 * paperChain.γ ^ 2 / (paperChain.m * paperChain.j) * (1 - c ^ 2)
    let disc := Real.sqrt ((a - b) ^ 2 + 4 * g2)
    (a + b - disc) / 2 < 18000 ∧ 1520000 < (a + b + disc) / 2 := by
  intro a b g2 disc
  set du : ℝ := 2 * paperChain.κ₁ / paperChain.m; set dφ : ℝ := 2 * paperChain.κ₂ / paperChain.j
  set G2 : ℝ := 4 * paperChain.γ ^ 2 / (paperChain.m * paperChain.j)
  set Δ : ℝ := du * dφ - G2
  have hdu : du ∈ Set.Ioo 913299 913402 := by
    rw [show du = 2 * paperTrussCell.stiffnessCoeff11 / (588 / 10000) from rfl]
    exact ⟨by linarith [stiffnessCoeff11_paperTrussCell_mem.1],
      by linarith [stiffnessCoeff11_paperTrussCell_mem.2]⟩
  have hdφ : dφ ∈ Set.Ioo 769570 771050 := by
    rw [show dφ = 2 * paperTrussCell.stiffnessCoeff22 / (677 / 10000000) from rfl]
    exact ⟨by linarith [stiffnessCoeff22_paperTrussCell_mem.1],
      by linarith [stiffnessCoeff22_paperTrussCell_mem.2]⟩
  have hmj : paperChain.m * paperChain.j = (588 / 10000 : ℝ) * (677 / 10000000) := rfl
  have hmj_pos : (0 : ℝ) < paperChain.m * paperChain.j := by rw [hmj]; norm_num
  have hG2_hi : G2 < 677700000000 := by
    have hγ2 : paperChain.γ ^ 2 < 821 ^ 2 := by
      rw [show paperChain.γ = paperTrussCell.stiffnessCoeff12 from rfl]
      nlinarith only [stiffnessCoeff12_paperTrussCell_mem.1, stiffnessCoeff12_paperTrussCell_mem.2]
    dsimp [G2]; rw [div_lt_iff₀ hmj_pos, hmj]; linarith only [hγ2]
  have hG2_lo : 674990000000 < G2 := by
    have hγ2 : (8196 / 10 : ℝ) ^ 2 < paperChain.γ ^ 2 := by nlinarith only [paperChain_gamma_lt]
    dsimp [G2]; rw [lt_div_iff₀ hmj_pos, hmj]; linarith only [hγ2]
  have hΔ_lo : 25000000000 < Δ := by
    dsimp [Δ]; linarith only [hG2_hi, show 702847511430 < du * dφ by nlinarith only [hdu.1, hdφ.1]]
  have hΔ_hi : Δ < 29300000000 := by
    dsimp [Δ]
    linarith only [hG2_lo, show du * dφ < 704278612100 by nlinarith only [hdu.1, hdu.2, hdφ.1,
      hdφ.2]]
  have hg2_nn : 0 ≤ g2 := mul_nonneg (by positivity) (by nlinarith only [hc_lo, hc_hi])
  have hdisc_nn : 0 ≤ disc := Real.sqrt_nonneg _
  have hdisc_sq : disc ^ 2 = (a - b) ^ 2 + 4 * g2 := Real.sq_sqrt (by positivity)
  set r₁ := (a + b - disc) / 2; set r₂ := (a + b + disc) / 2
  have hr12 : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith only [hdisc_nn]
  have hpoly : ∀ x : ℝ, (x - r₁) * (x - r₂) =
      -Δ * c ^ 2 + (du - dφ) * x * c + (x ^ 2 - (du + dφ) * x + Δ) := fun x ↦ by
    have h4 : 4 * ((x - r₁) * (x - r₂)) = (2 * x - (a + b)) ^ 2 - disc ^ 2 := by
      dsimp [r₁, r₂]; ring
    rw [hdisc_sq] at h4
    linarith only [h4, show (2 * x - (a + b)) ^ 2 - ((a - b) ^ 2 + 4 * g2) =
      4 * (-Δ * c ^ 2 + (du - dφ) * x * c + (x ^ 2 - (du + dφ) * x + Δ)) by
      dsimp [a, b, g2, Δ]; ring]
  have hlo : r₁ < 18000 := by
    set B : ℝ := (du - dφ) * 18000
    have hB2 : B ^ 2 < 6800000000000000000 := by
      nlinarith only [show 0 < B by dsimp [B]; linarith only [hdu.1, hdφ.2],
        show B < 143832 * 18000 by dsimp [B]; linarith only [hdu.2, hdφ.1]]
    have h4c : 4 * Δ * (18000 ^ 2 - (du + dφ) * 18000 + Δ) < 4 * 25000000000 * (-660000000) := by
      nlinarith only [hΔ_lo, show 18000 ^ 2 - (du + dφ) * 18000 + Δ < -660000000 by
        linarith only [hdu.1, hdφ.1, hΔ_hi]]
    have hneg : (18000 - r₁) * (18000 - r₂) < 0 := by
      nlinarith only [hΔ_lo, sq_nonneg (2 * Δ * c - B), hB2, h4c,
        show 4 * Δ * ((18000 - r₁) * (18000 - r₂)) =
          -(2 * Δ * c - B) ^ 2 + B ^ 2 + 4 * Δ * (18000 ^ 2 - (du + dφ) * 18000 + Δ) by
          rw [hpoly 18000]; dsimp [B]; ring]
    by_contra h; push Not at h; nlinarith only [h, hr12, hneg]
  have hhi : 1520000 < r₂ := by
    have ht1 : 1520000 * (1520000 - 2 * dφ) < 0 := by linarith only [hdφ.1]
    have ht2 : (1 - c) * ((dφ - du) * 1520000 + Δ * (1 + c)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hc_hi])
        (by nlinarith only [hdu.1, hdφ.2, hΔ_lo, hΔ_hi, hc_hi])
    have hneg : (1520000 - r₁) * (1520000 - r₂) < 0 := by
      linarith only [ht1, ht2, show (1520000 - r₁) * (1520000 - r₂) =
        1520000 * (1520000 - 2 * dφ) + (1 - c) * ((dφ - du) * 1520000 + Δ * (1 + c)) by
        rw [hpoly 1520000]; ring]
    by_contra h; push Not at h; nlinarith only [h, hr12, hneg]
  exact ⟨hlo, hhi⟩

private lemma paperChain_coupling_sq_eq (k : ℝ) :
    (2 * paperChain.γ / Real.sqrt (paperChain.m * paperChain.j) *
        Real.sin (k * paperChain.h₀)) ^ 2 =
      4 * paperChain.γ ^ 2 / (paperChain.m * paperChain.j) *
        (1 - Real.cos (k * paperChain.h₀) ^ 2) := by
  have hmj : paperChain.m * paperChain.j = (588 / 10000 : ℝ) * (677 / 10000000) := rfl
  have hsqrt_sq : Real.sqrt (paperChain.m * paperChain.j) ^ 2 = paperChain.m * paperChain.j :=
    Real.sq_sqrt (by rw [hmj]; norm_num)
  have hsin2 : Real.sin (k * paperChain.h₀) ^ 2 = 1 - Real.cos (k * paperChain.h₀) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (k * paperChain.h₀)]
  rw [mul_pow, div_pow, mul_pow, hsqrt_sq, hsin2]; ring

/-- **Upper Cutoff of the Lower Acoustic/Optical Pair on `paperChain`**: for every Bloch wave
number `k`, `ω₂²(k) < 18000` (`f₂ < 21.4 Hz`, matching the `f ≤ 20 Hz` lower pass band). -/
theorem bandFreqSq₂_paperChain_lt (k : ℝ) : bandFreqSq₂ paperChain k < 18000 := by
  have he := (paperChain_block_bounds (Real.cos (k * paperChain.h₀))
    (Real.neg_one_le_cos _) (Real.cos_le_one _)).1
  have ho := (paperChain_block_bounds (-Real.cos (k * paperChain.h₀))
    (by linarith [Real.cos_le_one (k * paperChain.h₀)])
    (by linarith [Real.neg_one_le_cos (k * paperChain.h₀)])).1
  refine max_lt ?_ ?_
  · simpa [chiralBlockEvenEig, neg_one_mul, ← sub_eq_add_neg, paperChain_coupling_sq_eq] using he
  · simpa [chiralBlockOddEig, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, neg_sq,
      paperChain_coupling_sq_eq] using ho

/-- **Lower Cutoff of the Upper Rotational Band Pair on `paperChain`**: for every Bloch wave
number `k`, `1520000 < ω₃²(k)` (`196.2 Hz < f₃`, matching the `f ≥ 198 Hz` upper pass band). -/
theorem bandFreqSq₃_paperChain_gt (k : ℝ) : 1520000 < bandFreqSq₃ paperChain k := by
  have he := (paperChain_block_bounds (Real.cos (k * paperChain.h₀))
    (Real.neg_one_le_cos _) (Real.cos_le_one _)).2
  have ho := (paperChain_block_bounds (-Real.cos (k * paperChain.h₀))
    (by linarith [Real.cos_le_one (k * paperChain.h₀)])
    (by linarith [Real.neg_one_le_cos (k * paperChain.h₀)])).2
  refine lt_min ?_ ?_
  · simpa [chiralBlockEvenEig, one_mul, paperChain_coupling_sq_eq] using he
  · simpa [chiralBlockOddEig, one_mul, ← sub_eq_add_neg, sub_neg_eq_add, neg_sq,
      paperChain_coupling_sq_eq] using ho

/-- **Global Band Gap on `paperChain` (Section III, Fig. 2(b) & Fig. 3(b))**: for the Tables I–II
Kresling origami chain, every wave number `k` in the lower two bands lies strictly below every
wave number `k'` in the upper two bands (`ω₂²(k) < ω₃²(k')`), establishing the global stop-band
gap between the lower pass band (`f ≤ 20 Hz`) and upper pass band (`f ≥ 198 Hz`). -/
theorem globalBandGap_pos_paperChain (k k' : ℝ) :
    bandFreqSq₂ paperChain k < bandFreqSq₃ paperChain k' :=
  lt_trans (bandFreqSq₂_paperChain_lt k) (lt_trans (by norm_num) (bandFreqSq₃_paperChain_gt k'))
end BandStructure

/-! ### Equilibrium Non-Vacuity Witness for Coupled Nonlinear Chain Dynamics -/

section NonVacuity

/-- Any finite chain of physically admissible Kresling cells admits the static zero-displacement
equilibrium solution of the coupled nonlinear equations of motion `IsTrussChainMotion`. -/
theorem isTrussChainMotion_equilibrium {M : ℕ} (cell : Fin M → TrussCellParams)
    (hcell : ∀ i, (cell i).Admissible) (mass inertia : Fin (M + 1) → ℝ) :
    IsTrussChainMotion cell mass inertia
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨fun _ t ↦ hasDerivAt_const t (0 : ℝ), fun _ t ↦ hasDerivAt_const t (0 : ℝ),
    fun _ t ↦ hasDerivAt_const t (0 : ℝ), fun _ t ↦ hasDerivAt_const t (0 : ℝ),
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro k _ _
  have hF : ∀ i : Fin M, (cell i).restoringForce 0 0 = 0 := fun i ↦
    (cell i).restoringForce_zero ((hcell i).design_admissible.creaseLengthA_zero_pos 0)
      ((hcell i).design_admissible.creaseLengthB_zero_pos 0)
  have hT : ∀ i : Fin M, (cell i).restoringTorque 0 0 = 0 := fun i ↦
    (cell i).restoringTorque_zero ((hcell i).design_admissible.creaseLengthA_zero_pos 0)
      ((hcell i).design_admissible.creaseLengthB_zero_pos 0)
  simp [hF, hT]

/-- Concrete non-degenerate `2`-cell alternating-chirality Kresling chain equilibrium witness
instantiated on `paperTrussCell` and `paperTrussCell.mirror`. -/
theorem isTrussChainMotion_paperTrussCell_equilibrium :
    IsTrussChainMotion ![paperTrussCell, paperTrussCell.mirror]
      (fun _ ↦ paperTrussCell.mass) (fun _ ↦ paperTrussCell.inertia)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  isTrussChainMotion_equilibrium ![paperTrussCell, paperTrussCell.mirror]
    (fun i ↦ by fin_cases i <;> simp [admissible_paperTrussCell]) _ _

/-- Joint non-vacuity witness verifying all hypotheses of `totalMechanicalEnergy_eq_const` on the
`2`-cell alternating-chirality Kresling chain `![paperTrussCell, paperTrussCell.mirror]`. -/
theorem totalMechanicalEnergy_eq_const_paperTrussCell_witness (t : ℝ) :
    let cell : Fin 2 → TrussCellParams := ![paperTrussCell, paperTrussCell.mirror]
    let u : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
    let φ : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
    IsTrussChainMotion cell (fun _ ↦ paperTrussCell.mass) (fun _ ↦ paperTrussCell.inertia)
      u φ u φ u φ ∧
      (∀ s (i : Fin 2), 0 < (cell i).design.creaseLengthA
        (u i.castSucc s - u i.succ s) (φ i.castSucc s - φ i.succ s)) ∧
      (∀ s (i : Fin 2), 0 < (cell i).design.creaseLengthB
        (u i.castSucc s - u i.succ s) (φ i.castSucc s - φ i.succ s)) ∧
      (∀ s (i : Fin 2), (cell i).design.inwardProjection (φ i.castSucc s - φ i.succ s) ≠ 0) ∧
      totalMechanicalEnergy cell (fun _ ↦ paperTrussCell.mass) (fun _ ↦ paperTrussCell.inertia)
        u φ u φ t =
        totalMechanicalEnergy cell (fun _ ↦ paperTrussCell.mass) (fun _ ↦ paperTrussCell.inertia)
          u φ u φ 0 := by
  intro cell u φ
  have hmot := isTrussChainMotion_paperTrussCell_equilibrium
  have hdes : paperTrussCell.design = chainCellDesign := rfl
  have hmirP : chainCellDesign.mirror.inwardProjection 0 = chainCellDesign.inwardProjection 0 := by
    simpa using chainCellDesign.inwardProjection_mirror 0
  have ha : ∀ s (i : Fin 2), 0 < (cell i).design.creaseLengthA
      (u i.castSucc s - u i.succ s) (φ i.castSucc s - φ i.succ s) := fun s i ↦ by
    have hadm : chainCellDesign.mirror.Admissible :=
      (KreslingDesign.admissible_mirror_iff _).mpr admissible_chainCellDesign
    fin_cases i
    · simpa [cell, u, φ, hdes] using admissible_chainCellDesign.creaseLengthA_zero_pos 0
    · simpa [cell, u, φ, hdes] using hadm.creaseLengthA_zero_pos 0
  have hb : ∀ s (i : Fin 2), 0 < (cell i).design.creaseLengthB
      (u i.castSucc s - u i.succ s) (φ i.castSucc s - φ i.succ s) := fun s i ↦ by
    have hadm : chainCellDesign.mirror.Admissible :=
      (KreslingDesign.admissible_mirror_iff _).mpr admissible_chainCellDesign
    fin_cases i
    · simpa [cell, u, φ, hdes] using admissible_chainCellDesign.creaseLengthB_zero_pos 0
    · simpa [cell, u, φ, hdes] using hadm.creaseLengthB_zero_pos 0
  have hp : ∀ s (i : Fin 2),
      (cell i).design.inwardProjection (φ i.castSucc s - φ i.succ s) ≠ 0 := fun s i ↦ by
    fin_cases i
    · simpa [cell, φ, hdes] using inwardProjection_pos_chainCellDesign.ne'
    · simpa [cell, φ, hdes, hmirP] using inwardProjection_pos_chainCellDesign.ne'
  exact ⟨hmot, ha, hb, hp, totalMechanicalEnergy_eq_const cell _ _ hmot ha hb hp t⟩

end NonVacuity

end Papers.arxiv_2303_04323

end
