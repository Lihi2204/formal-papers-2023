module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivesh Kumar, Andreas Mueller, Patrick
   Wensing, Frank Kirchner, "Towards Continuous Time Finite Horizon LQR Control in SE(3)",
   arXiv:2307.14164 (v1), https://arxiv.org/abs/2307.14164. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14164.ExponentialSE3

/-!
# Inverse Right-Trivialized Differential `dexp⁻¹` on `SE(3)` and its Directional Derivative

Formalizes the algebraic core of Section II.B (lines 186–246) and Section II.C (lines 247–323) of
Shivesh Kumar, Andreas Mueller, Patrick Wensing, and Frank Kirchner, *"Towards Continuous Time
Finite Horizon LQR Control in SE(3)"* (`arXiv:2307.14164v1`):

1. **Local reconstruction equation and `dexp⁻¹` on `SO(3)` and `SE(3)`** (Section II.B, Equations
   (8)–(11): `\label{RecExp}`, `\label{DexpInvSE3}`, `\mathbf{ad}_{\mathbf{X}}`,
   `\label{dexpInvSE3ad2}`):
   closed-form `SO(3)` inverse differential `dexpInvSO3` (with mutual matrix inverse identities
   `dexpSO3_mul_dexpInvSO3` and `dexpInvSO3_mul_dexpSO3`), `SO(3)` directional derivative
   `dDexpInvSO3`, `6 × 6` block differential `dexpSE3` and inverse differential `dexpInvSE3`
   (with mutual inverse theorems `dexpSE3_mul_dexpInvSE3` and `dexpInvSE3_mul_dexpSE3`),
   local reconstruction equation `V = dexp_{-X} X'` and its inverse `X' = dexp_{-X}⁻¹ V`
   (`localReconstruction_eq_iff`), little adjoint matrix `adSE3` and its Cayley–Hamilton reduced
   powers `adSE3_sq` and `adSE3_pow_four`, the Bottasso–Bullo–Murray quartic polynomial
   representation `dexpInvSE3Quartic`, and the exact algebraic identity
   `dexpInvSE3Quartic X = dexpInvSE3 X` for all `X ∈ ℝ⁶`.
2. **Directional derivative of `dexp⁻¹` on `SE(3)`** (Section II.C, Equation (12)
   `\label{diffDexpInvSE3}`, Equation (13), and lines 280–322):
   closed-form directional derivative `dDdexpInvSE3` (together with the printed parenthesization
   `dDdexpInvSE3Paper` and its non-homogeneity counterexample), block directional derivative
   `dDexpInvSE3`, linearity in the perturbation direction `U = (u, v)`, and the identity-pose
   reduction `dDexpInvSE3 0 U = -(1 / 2) ad_U`.

Analytic removable-singularity `Filter.Tendsto` limits and `HasDerivAt` directional derivative
proofs live in `Papers.«arxiv-2307.14164».DifferentialDexpAnalytic`.

## Main declarations

- `Papers.«arxiv-2307.14164».dexpInvSO3`, `Papers.«arxiv-2307.14164».dexpSO3_mul_dexpInvSO3`,
  `Papers.«arxiv-2307.14164».dexpInvSO3_mul_dexpSO3`,
  `Papers.«arxiv-2307.14164».dDexpInvSO3`,
  `Papers.«arxiv-2307.14164».dDexpInvSO3_add_right`,
  `Papers.«arxiv-2307.14164».dDexpInvSO3_smul_right`.
- `Papers.«arxiv-2307.14164».dexpSE3`, `Papers.«arxiv-2307.14164».dexpInvSE3`,
  `Papers.«arxiv-2307.14164».dexpSE3_mul_dexpInvSE3`,
  `Papers.«arxiv-2307.14164».dexpInvSE3_mul_dexpSE3`,
  `Papers.«arxiv-2307.14164».localReconstructionTwist`,
  `Papers.«arxiv-2307.14164».localReconstructionCoordDeriv`,
  `Papers.«arxiv-2307.14164».localReconstruction_eq_iff`.
- `Papers.«arxiv-2307.14164».adSE3`, `Papers.«arxiv-2307.14164».adSE3_sq`,
  `Papers.«arxiv-2307.14164».adSE3_pow_four`,
  `Papers.«arxiv-2307.14164».dexpInvSE3Quartic`,
  `Papers.«arxiv-2307.14164».dexpInvSE3Quartic_eq_dexpInvSE3`,
  `Papers.«arxiv-2307.14164».dexpInvSE3_rotPart_zero`,
  `Papers.«arxiv-2307.14164».dexpInvSE3Quartic_rotPart_zero`.
- `Papers.«arxiv-2307.14164».dDdexpInvSE3Paper`, `Papers.«arxiv-2307.14164».dDdexpInvSE3`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3Paper`, `Papers.«arxiv-2307.14164».dDexpInvSE3`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3_add_right`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3_smul_right`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3_zero_left`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3_rotPart_zero`,
  `Papers.«arxiv-2307.14164».dDdexpInvSE3Paper_not_homogeneous_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.14164v1`), Section II.B–C:
- Eq. (8) `\label{RecExp}` (main.tex:188–194):
  `Papers.«arxiv-2307.14164».dexpSE3`,
  `Papers.«arxiv-2307.14164».dexpSE3_mul_dexpInvSE3`,
  `Papers.«arxiv-2307.14164».dexpInvSE3_mul_dexpSE3`,
  `Papers.«arxiv-2307.14164».localReconstructionTwist`,
  `Papers.«arxiv-2307.14164».localReconstructionCoordDeriv`,
  `Papers.«arxiv-2307.14164».localReconstruction_eq_iff`.
- Eq. (9) `\label{DexpInvSE3}`, `\label{diffDexpInvSO3}`, and Eq. (13) (main.tex:195–222, 317–322):
  `Papers.«arxiv-2307.14164».dexpInvSO3`, `Papers.«arxiv-2307.14164».dDexpInvSO3`,
  `Papers.«arxiv-2307.14164».dexpInvSE3`.
- Eq. (10) adjoint matrix and Eq. (11) `\label{dexpInvSE3ad2}` (main.tex:224–245):
  `Papers.«arxiv-2307.14164».adSE3`, `Papers.«arxiv-2307.14164».dexpInvSE3Quartic`,
  `Papers.«arxiv-2307.14164».dexpInvSE3Quartic_eq_dexpInvSE3`,
  `Papers.«arxiv-2307.14164».dexpInvSE3_rotPart_zero`,
  `Papers.«arxiv-2307.14164».dexpInvSE3Quartic_rotPart_zero`.
- Eq. (12) `\label{diffDexpInvSE3}` and `\label{diff2dexpInvSO31}` (main.tex:249–314):
  `Papers.«arxiv-2307.14164».dDdexpInvSE3Paper`, `Papers.«arxiv-2307.14164».dDdexpInvSE3`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3Paper`, `Papers.«arxiv-2307.14164».dDexpInvSE3`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3_add_right`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3_smul_right`.
-/

public section

open Matrix Finset
open scoped Matrix

namespace Papers.arxiv_2307_14164

/-! ### 1. Section II.B: `dexp⁻¹` on `SO(3)` and `SE(3)`, Local Reconstruction, and `ad_X` Powers -/

/-- Inverse right-trivialized differential `\mathbf{dexp}_{\mathbf{x}}^{-1}` on `SO(3)`:
`I - \tfrac{1}{2}\tilde{\mathbf{x}} + \tfrac{1 - \gamma}{\|\mathbf{x}\|^2}\tilde{\mathbf{x}}^2`
for `x ≠ 0`, extended continuously by `I` at `x = 0`. -/
noncomputable def dexpInvSO3 (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if x = 0 then 1
  else 1 - (1 / 2 : ℝ) • skew3 x + ((1 - gammaSO3 x) / normSq3 x) • (skew3 x) ^ 2

/-- Definitional formula for `dexpInvSO3`. -/
theorem dexpInvSO3_def (x : Fin 3 → ℝ) :
    dexpInvSO3 x =
      if x = 0 then 1
      else 1 - (1 / 2 : ℝ) • skew3 x +
        ((1 - gammaSO3 x) / normSq3 x) • (skew3 x) ^ 2 := by rfl

@[simp, grind =]
lemma dexpInvSO3_zero : dexpInvSO3 0 = 1 := by
  simp [dexpInvSO3]

/-- Right-inverse identity `\mathbf{dexp}_{\mathbf{x}} \mathbf{dexp}_{\mathbf{x}}^{-1} = I` on
`SO(3)` whenever `\beta(\mathbf{x}) ≠ 0` (i.e. `\|\mathbf{x}\| ∉ 2πℕ⁺`). -/
theorem dexpSO3_mul_dexpInvSO3 {x : Fin 3 → ℝ} (hβ : betaSO3 x ≠ 0) :
    dexpSO3 x * dexpInvSO3 x = 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hr2 : normSq3 x ≠ 0 := mt (normSq3_eq_zero_iff x).mp hx
    have htrig := alphaSO3_sq_add_quarter_normSq3_mul_betaSO3_sq x
    rw [dexpSO3_def, dexpInvSO3_def]
    simp only [hx, ↓reduceIte]
    set A := skew3 x
    set α := alphaSO3 x
    set β := betaSO3 x
    set γ := gammaSO3 x
    set r2 := normSq3 x
    have hA12 : A * A ^ 2 = A ^ 3 := by noncomm_ring
    have hA21 : A ^ 2 * A = A ^ 3 := by rw [← pow_succ]
    have hA22 : (A ^ 2) ^ 2 = A ^ 4 := by rw [← pow_mul]
    have hA3 : A ^ 3 = -r2 • A := by
      simpa [A, r2, normSq3_def] using skew3_pow_three x
    have hA4 : A ^ 4 = -r2 • A ^ 2 := by
      simpa [A, r2, normSq3_def] using skew3_pow_four x
    have hexp :
        (1 + (β / 2) • A + ((1 - α) / r2) • A ^ 2) *
          (1 - (1 / 2 : ℝ) • A + ((1 - γ) / r2) • A ^ 2) =
        1 + (β / 2 - 1 / 2) • A +
          ((1 - γ) / r2 + (1 - α) / r2 - β / 4) • A ^ 2 +
          ((β / 2) * ((1 - γ) / r2) - ((1 - α) / r2) * (1 / 2)) • A ^ 3 +
          (((1 - α) / r2) * ((1 - γ) / r2)) • A ^ 4 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, ← pow_two, hA12, hA21, hA22]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hA3, hA4]
    have hγ_eq : γ = α / β := gammaSO3_def x
    have hc1 : β / 2 - 1 / 2 +
        ((β / 2) * ((1 - γ) / r2) - ((1 - α) / r2) * (1 / 2)) * (-r2) = 0 := by
      rw [hγ_eq]
      field_simp [hr2, hβ]
      ring
    have hc2 : (1 - γ) / r2 + (1 - α) / r2 - β / 4 +
        (((1 - α) / r2) * ((1 - γ) / r2)) * (-r2) = 0 := by
      rw [hγ_eq]
      field_simp [hr2, hβ]
      linear_combination -4 * htrig
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination A i j * hc1 + (A ^ 2) i j * hc2

/-- Left-inverse identity `\mathbf{dexp}_{\mathbf{x}}^{-1} \mathbf{dexp}_{\mathbf{x}} = I` on
`SO(3)` whenever `\beta(\mathbf{x}) ≠ 0`. -/
theorem dexpInvSO3_mul_dexpSO3 {x : Fin 3 → ℝ} (hβ : betaSO3 x ≠ 0) :
    dexpInvSO3 x * dexpSO3 x = 1 := by
  have hcomm : dexpInvSO3 x * dexpSO3 x = dexpSO3 x * dexpInvSO3 x := by
    by_cases hx : x = 0
    · subst hx; simp
    · rw [dexpSO3_def, dexpInvSO3_def]
      simp only [hx, ↓reduceIte]
      set A := skew3 x
      have hA12 : A * A ^ 2 = A ^ 3 := by noncomm_ring
      have hA21 : A ^ 2 * A = A ^ 3 := by rw [← pow_succ]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← pow_two, hA12, hA21]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  rw [hcomm]
  exact dexpSO3_mul_dexpInvSO3 hβ

/-- Directional derivative `(\mathrm{D}_{\mathbf{x}}\mathbf{dexp}^{-1})(\mathbf{y})` on `SO(3)`
from main.tex:210–220 and Equation (13) (main.tex:318–322), extended continuously by
`-\tfrac{1}{2}\tilde{\mathbf{y}}` at `x = 0`. -/
noncomputable def dDexpInvSO3 (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if x = 0 then -(1 / 2 : ℝ) • skew3 y
  else
    -(1 / 2 : ℝ) • skew3 y +
      ((1 - gammaSO3 x) / normSq3 x) • (skew3 x * skew3 y + skew3 y * skew3 x) +
      (((x ⬝ᵥ y) / (normSq3 x) ^ 2) * (1 / betaSO3 x + gammaSO3 x - 2)) • (skew3 x) ^ 2

/-- Definitional formula for `dDexpInvSO3`. -/
theorem dDexpInvSO3_def (x y : Fin 3 → ℝ) :
    dDexpInvSO3 x y =
      if x = 0 then -(1 / 2 : ℝ) • skew3 y
      else
        -(1 / 2 : ℝ) • skew3 y +
          ((1 - gammaSO3 x) / normSq3 x) • (skew3 x * skew3 y + skew3 y * skew3 x) +
          (((x ⬝ᵥ y) / (normSq3 x) ^ 2) * (1 / betaSO3 x + gammaSO3 x - 2)) • (skew3 x) ^ 2 := by
  rfl

@[simp, grind =]
lemma dDexpInvSO3_zero_left (y : Fin 3 → ℝ) :
    dDexpInvSO3 0 y = -(1 / 2 : ℝ) • skew3 y := by
  simp [dDexpInvSO3]

@[simp, grind =]
lemma dDexpInvSO3_zero_right (x : Fin 3 → ℝ) :
    dDexpInvSO3 x 0 = 0 := by
  by_cases hx : x = 0 <;> simp [dDexpInvSO3, hx]

/-- Additivity of `(\mathrm{D}_{\mathbf{x}}\mathbf{dexp}^{-1})(\mathbf{y})` in the direction
argument `\mathbf{y}`. -/
theorem dDexpInvSO3_add_right (x y₁ y₂ : Fin 3 → ℝ) :
    dDexpInvSO3 x (y₁ + y₂) = dDexpInvSO3 x y₁ + dDexpInvSO3 x y₂ := by
  by_cases hx : x = 0
  · subst hx
    rw [dDexpInvSO3_zero_left, dDexpInvSO3_zero_left, dDexpInvSO3_zero_left, skew3_add, smul_add]
  · rw [dDexpInvSO3_def, dDexpInvSO3_def, dDexpInvSO3_def]
    simp only [hx, ↓reduceIte, skew3_add, dotProduct_add]
    ext i j
    simp [Matrix.add_apply, Matrix.mul_add, add_div, add_mul]
    ring

/-- Scalar homogeneity of `(\mathrm{D}_{\mathbf{x}}\mathbf{dexp}^{-1})(\mathbf{y})` in the
direction argument `\mathbf{y}`. -/
theorem dDexpInvSO3_smul_right (x : Fin 3 → ℝ) (c : ℝ) (y : Fin 3 → ℝ) :
    dDexpInvSO3 x (c • y) = c • dDexpInvSO3 x y := by
  by_cases hx : x = 0
  · subst hx
    rw [dDexpInvSO3_zero_left, dDexpInvSO3_zero_left, skew3_smul, smul_comm]
  · rw [dDexpInvSO3_def, dDexpInvSO3_def]
    simp only [hx, ↓reduceIte, skew3_smul, dotProduct_smul, smul_eq_mul]
    ext i j
    simp [Matrix.add_apply]
    ring

@[simp, grind =]
lemma dDexpInvSO3_neg_right (x y : Fin 3 → ℝ) :
    dDexpInvSO3 x (-y) = -dDexpInvSO3 x y := by
  simpa using dDexpInvSO3_smul_right x (-1) y

/-- Closed-form block matrix representation of `\mathbf{dexp}_{\mathbf{X}}^{-1}` on `SE(3)` from
Equation (9) (`\label{DexpInvSE3}`, main.tex:195–207). -/
noncomputable def dexpInvSE3 (X : ScrewIdx → ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.fromBlocks (dexpInvSO3 (rotPart X)) 0
    (dDexpInvSO3 (rotPart X) (transPart X)) (dexpInvSO3 (rotPart X))

/-- Definitional formula for `dexpInvSE3`. -/
theorem dexpInvSE3_def (X : ScrewIdx → ℝ) :
    dexpInvSE3 X =
      Matrix.fromBlocks (dexpInvSO3 (rotPart X)) 0
        (dDexpInvSO3 (rotPart X) (transPart X)) (dexpInvSO3 (rotPart X)) := by rfl

@[simp, grind =]
lemma dexpInvSE3_zero : dexpInvSE3 0 = 1 := by
  simp [dexpInvSE3_def]

/-- Closed-form block matrix representation of the right-trivialized differential
`\mathbf{dexp}_{\mathbf{X}}` on `SE(3)` (inverse of the block lower-triangular matrix
`\mathbf{dexp}_{\mathbf{X}}^{-1}` in Equation (9), `\label{DexpInvSE3}`, main.tex:188–207):
`\begin{pmatrix} \mathbf{dexp}_{\mathbf{x}} & 0 \\
-\mathbf{dexp}_{\mathbf{x}}(\mathrm{D}_{\mathbf{x}}\mathbf{dexp}^{-1})(\mathbf{y})
\mathbf{dexp}_{\mathbf{x}} & \mathbf{dexp}_{\mathbf{x}} \end{pmatrix}`. -/
noncomputable def dexpSE3 (X : ScrewIdx → ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.fromBlocks (dexpSO3 (rotPart X)) 0
    (-(dexpSO3 (rotPart X) * dDexpInvSO3 (rotPart X) (transPart X) * dexpSO3 (rotPart X)))
    (dexpSO3 (rotPart X))

/-- Definitional formula for `dexpSE3`. -/
theorem dexpSE3_def (X : ScrewIdx → ℝ) :
    dexpSE3 X =
      Matrix.fromBlocks (dexpSO3 (rotPart X)) 0
        (-(dexpSO3 (rotPart X) * dDexpInvSO3 (rotPart X) (transPart X) * dexpSO3 (rotPart X)))
        (dexpSO3 (rotPart X)) := by rfl

@[simp, grind =]
lemma dexpSE3_zero : dexpSE3 0 = 1 := by
  simp [dexpSE3_def]

/-- Right inverse identity `\mathbf{dexp}_{\mathbf{X}} \mathbf{dexp}_{\mathbf{X}}^{-1} = \mathbf{I}`
on `SE(3)` whenever `\beta(\mathbf{x}) ≠ 0`. -/
theorem dexpSE3_mul_dexpInvSE3 {X : ScrewIdx → ℝ} (hβ : betaSO3 (rotPart X) ≠ 0) :
    dexpSE3 X * dexpInvSE3 X = 1 := by
  have hSO3 := dexpSO3_mul_dexpInvSO3 hβ
  rw [dexpSE3_def, dexpInvSE3_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, neg_mul, neg_zero, zero_add, hSO3]
  have hbl :
      -(dexpSO3 (rotPart X) * dDexpInvSO3 (rotPart X) (transPart X) *
          dexpSO3 (rotPart X) * dexpInvSO3 (rotPart X)) +
        dexpSO3 (rotPart X) * dDexpInvSO3 (rotPart X) (transPart X) = 0 := by
    rw [Matrix.mul_assoc (dexpSO3 (rotPart X) * dDexpInvSO3 (rotPart X) (transPart X)),
      hSO3, Matrix.mul_one, neg_add_cancel]
  rw [hbl, Matrix.fromBlocks_one]

/-- Left inverse identity `\mathbf{dexp}_{\mathbf{X}}^{-1} \mathbf{dexp}_{\mathbf{X}} = \mathbf{I}`
on `SE(3)` whenever `\beta(\mathbf{x}) ≠ 0`. -/
theorem dexpInvSE3_mul_dexpSE3 {X : ScrewIdx → ℝ} (hβ : betaSO3 (rotPart X) ≠ 0) :
    dexpInvSE3 X * dexpSE3 X = 1 := by
  have hSO3 := dexpInvSO3_mul_dexpSO3 hβ
  rw [dexpInvSE3_def, dexpSE3_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_neg, neg_zero, hSO3]
  have hbl :
      dDexpInvSO3 (rotPart X) (transPart X) * dexpSO3 (rotPart X) +
        -(dexpInvSO3 (rotPart X) *
          (dexpSO3 (rotPart X) * dDexpInvSO3 (rotPart X) (transPart X) *
            dexpSO3 (rotPart X))) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSO3, Matrix.one_mul, add_neg_cancel]
  rw [hbl, Matrix.fromBlocks_one]

/-- Local reconstruction equation `\mathbf{V} = \mathbf{dexp}_{-\mathbf{X}} \dot{\mathbf{X}}` from
Equation (8) (`\label{RecExp}`, main.tex:188–191). -/
noncomputable def localReconstructionTwist (X dX : ScrewIdx → ℝ) : ScrewIdx → ℝ :=
  dexpSE3 (-X) *ᵥ dX

/-- Definitional formula for `localReconstructionTwist`. -/
theorem localReconstructionTwist_def (X dX : ScrewIdx → ℝ) :
    localReconstructionTwist X dX = dexpSE3 (-X) *ᵥ dX := by rfl

@[simp, grind =]
lemma localReconstructionTwist_apply (X dX : ScrewIdx → ℝ) (i : ScrewIdx) :
    localReconstructionTwist X dX i = (dexpSE3 (-X) *ᵥ dX) i := by rfl

/-- Inverse local reconstruction relation
`\dot{\mathbf{X}} = \mathbf{dexp}_{-\mathbf{X}}^{-1} \mathbf{V}` from main.tex:193–194. -/
noncomputable def localReconstructionCoordDeriv (X V : ScrewIdx → ℝ) : ScrewIdx → ℝ :=
  dexpInvSE3 (-X) *ᵥ V

/-- Definitional formula for `localReconstructionCoordDeriv`. -/
theorem localReconstructionCoordDeriv_def (X V : ScrewIdx → ℝ) :
    localReconstructionCoordDeriv X V = dexpInvSE3 (-X) *ᵥ V := by rfl

@[simp, grind =]
lemma localReconstructionCoordDeriv_apply (X V : ScrewIdx → ℝ) (i : ScrewIdx) :
    localReconstructionCoordDeriv X V i = (dexpInvSE3 (-X) *ᵥ V) i := by rfl

/-- Equivalence of the local reconstruction equation `V = dexp_{-X} X'` (8) (`\label{RecExp}`) and
its inverse `X' = dexp_{-X}⁻¹ V` (main.tex:193–194) whenever `\beta(\mathbf{x}) ≠ 0`. -/
theorem localReconstruction_eq_iff {X dX V : ScrewIdx → ℝ} (hβ : betaSO3 (rotPart X) ≠ 0) :
    V = localReconstructionTwist X dX ↔ dX = localReconstructionCoordDeriv X V := by
  have hβ' : betaSO3 (rotPart (-X)) ≠ 0 := by simpa [rotPart_neg, betaSO3_neg] using hβ
  rw [localReconstructionTwist_def, localReconstructionCoordDeriv_def]
  constructor
  · intro h
    rw [h, mulVec_mulVec, dexpInvSE3_mul_dexpSE3 hβ', one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, dexpSE3_mul_dexpInvSE3 hβ', one_mulVec]

/-- Matrix form of the little adjoint operator `\mathbf{ad}_{\mathbf{X}}` on `se(3) ≅ ℝ⁶` from
Equation (10) (main.tex:224–232). -/
def adSE3 (X : ScrewIdx → ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.fromBlocks (skew3 (rotPart X)) 0 (skew3 (transPart X)) (skew3 (rotPart X))

/-- Definitional formula for `adSE3`. -/
theorem adSE3_def (X : ScrewIdx → ℝ) :
    adSE3 X =
      Matrix.fromBlocks (skew3 (rotPart X)) 0 (skew3 (transPart X)) (skew3 (rotPart X)) := by rfl

@[simp, grind =]
lemma adSE3_zero : adSE3 0 = 0 := by
  simp [adSE3_def, Matrix.fromBlocks_zero]

@[simp, grind =]
lemma adSE3_neg (X : ScrewIdx → ℝ) : adSE3 (-X) = -adSE3 X := by
  ext (i | i) (j | j) <;> simp [adSE3_def]

@[simp, grind =]
lemma adSE3_add (X Y : ScrewIdx → ℝ) : adSE3 (X + Y) = adSE3 X + adSE3 Y := by
  ext (i | i) (j | j) <;> simp [adSE3_def]

@[simp, grind =]
lemma adSE3_smul (c : ℝ) (X : ScrewIdx → ℝ) : adSE3 (c • X) = c • adSE3 X := by
  ext (i | i) (j | j) <;> simp [adSE3_def]

/-- Self-action of the little adjoint operator vanishes: `\mathbf{ad}_{\mathbf{V}} \mathbf{V} = 0`
for all twists `\mathbf{V} ∈ se(3)`. -/
@[simp, grind =]
theorem adSE3_mulVec_self (V : ScrewIdx → ℝ) :
    adSE3 V *ᵥ V = 0 := by
  ext (i | i) <;>
    fin_cases i <;>
    simp [adSE3_def, skew3_def, mulVec, dotProduct, Fin.sum_univ_three]
    <;> ring

/-- Block formula for `\mathbf{ad}_{\mathbf{X}}^2` on `SE(3)`. -/
theorem adSE3_sq (X : ScrewIdx → ℝ) :
    (adSE3 X) ^ 2 =
      Matrix.fromBlocks ((skew3 (rotPart X)) ^ 2) 0
        (skew3 (rotPart X) * skew3 (transPart X) + skew3 (transPart X) * skew3 (rotPart X))
        ((skew3 (rotPart X)) ^ 2) := by
  rw [pow_two, adSE3_def, Matrix.fromBlocks_multiply]
  simp [pow_two, add_comm]

/-- Block formula for `\mathbf{ad}_{\mathbf{X}}^4` on `SE(3)` reduced via the `so(3)`
Cayley–Hamilton identities. -/
theorem adSE3_pow_four (X : ScrewIdx → ℝ) :
    (adSE3 X) ^ 4 =
      Matrix.fromBlocks (-normSq3 (rotPart X) • (skew3 (rotPart X)) ^ 2) 0
        (-normSq3 (rotPart X) •
            (skew3 (rotPart X) * skew3 (transPart X) +
              skew3 (transPart X) * skew3 (rotPart X)) -
          (2 * (rotPart X ⬝ᵥ transPart X)) • (skew3 (rotPart X)) ^ 2)
        (-normSq3 (rotPart X) • (skew3 (rotPart X)) ^ 2) := by
  have h4 : (adSE3 X) ^ 4 = (adSE3 X) ^ 2 * (adSE3 X) ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  rw [h4, adSE3_sq, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.zero_mul]
  congr 1
  · rw [← pow_add, show 2 + 2 = 4 from rfl, skew3_pow_four, normSq3_def]
  · have hbl :
        (skew3 (rotPart X) * skew3 (transPart X) +
              skew3 (transPart X) * skew3 (rotPart X)) *
            (skew3 (rotPart X)) ^ 2 +
          (skew3 (rotPart X)) ^ 2 *
            (skew3 (rotPart X) * skew3 (transPart X) +
              skew3 (transPart X) * skew3 (rotPart X)) =
          (skew3 (rotPart X)) ^ 3 * skew3 (transPart X) +
            (skew3 (rotPart X)) ^ 2 * skew3 (transPart X) * skew3 (rotPart X) +
            skew3 (rotPart X) * skew3 (transPart X) * (skew3 (rotPart X)) ^ 2 +
            skew3 (transPart X) * (skew3 (rotPart X)) ^ 3 := by
      noncomm_ring
    rw [hbl, skew3_quartic_cross_sum, normSq3_def]
  · rw [← pow_add, show 2 + 2 = 4 from rfl, skew3_pow_four, normSq3_def]

/-- Bottasso–Bullo–Murray quartic polynomial expression in `\mathbf{ad}_{\mathbf{X}}` for
`\mathbf{dexp}_{\mathbf{X}}^{-1}` on `SE(3)` from Equation (11) (`\label{dexpInvSE3ad2}`,
main.tex:235–244), extended continuously by `\mathbf{I} - \tfrac{1}{2}\mathbf{ad}_{\mathbf{X}}`
at `\mathbf{x} = \mathbf{0}` (main.tex:245). -/
noncomputable def dexpInvSE3Quartic (X : ScrewIdx → ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  if rotPart X = 0 then 1 - (1 / 2 : ℝ) • adSE3 X
  else
    1 - (1 / 2 : ℝ) • adSE3 X +
      ((1 / normSq3 (rotPart X)) *
        (2 - (1 + 3 * alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X)))) • (adSE3 X) ^ 2 +
      ((1 / (normSq3 (rotPart X)) ^ 2) *
        (1 - (1 + alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X)))) • (adSE3 X) ^ 4

/-- Definitional formula for `dexpInvSE3Quartic`. -/
theorem dexpInvSE3Quartic_def (X : ScrewIdx → ℝ) :
    dexpInvSE3Quartic X =
      if rotPart X = 0 then 1 - (1 / 2 : ℝ) • adSE3 X
      else
        1 - (1 / 2 : ℝ) • adSE3 X +
          ((1 / normSq3 (rotPart X)) *
            (2 - (1 + 3 * alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X)))) • (adSE3 X) ^ 2 +
          ((1 / (normSq3 (rotPart X)) ^ 2) *
            (1 - (1 + alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X)))) • (adSE3 X) ^ 4 := by
  rfl

/-- **Equivalence of the quartic `ad_X` formula (11) (`\label{dexpInvSE3ad2}`) and the block
matrix formula (9) (`\label{DexpInvSE3}`)** for `\mathbf{dexp}_{\mathbf{X}}^{-1}` on `SE(3)` for
all `X ∈ ℝ⁶`. -/
theorem dexpInvSE3Quartic_eq_dexpInvSE3 (X : ScrewIdx → ℝ) :
    dexpInvSE3Quartic X = dexpInvSE3 X := by
  by_cases hrot : rotPart X = 0
  · rw [dexpInvSE3Quartic_def, dexpInvSE3_def, adSE3_def]
    simp only [hrot, ↓reduceIte]
    ext (i | i) (j | j) <;> simp [dexpInvSO3_def, dDexpInvSO3_def, Matrix.one_apply]
  · have hnorm : normSq3 (rotPart X) ≠ 0 := mt (normSq3_eq_zero_iff (rotPart X)).mp hrot
    have hcoeff1 :
        (1 / normSq3 (rotPart X)) *
            (2 - (1 + 3 * alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X))) -
          (1 / (normSq3 (rotPart X)) ^ 2) *
            (1 - (1 + alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X))) *
            normSq3 (rotPart X) =
          (1 - gammaSO3 (rotPart X)) / normSq3 (rotPart X) := by
      rw [gammaSO3_def]
      by_cases hβ : betaSO3 (rotPart X) = 0
      · simp [hβ, sq]
        field_simp [hnorm]
        ring
      · have hcancel :
            (1 / (normSq3 (rotPart X)) ^ 2) *
              (1 - (1 + alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X))) *
              normSq3 (rotPart X) =
            (1 / normSq3 (rotPart X)) *
              (1 - (1 + alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X))) := by
          rw [sq]
          field_simp [hnorm]
        rw [hcancel]
        field_simp [hnorm, hβ]
        ring
    have hcoeff2 :
        -((1 / (normSq3 (rotPart X)) ^ 2) *
            (1 - (1 + alphaSO3 (rotPart X)) / (2 * betaSO3 (rotPart X))) *
            (2 * (rotPart X ⬝ᵥ transPart X))) =
          ((rotPart X ⬝ᵥ transPart X) / (normSq3 (rotPart X)) ^ 2) *
            (1 / betaSO3 (rotPart X) + gammaSO3 (rotPart X) - 2) := by
      rw [gammaSO3_def]
      by_cases hβ : betaSO3 (rotPart X) = 0
      · simp [hβ]
        ring
      · field_simp [hβ]
        ring
    rw [dexpInvSE3Quartic_def, dexpInvSE3_def, adSE3_sq, adSE3_pow_four, adSE3_def]
    simp only [hrot, ↓reduceIte]
    ext (i | i) (j | j)
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₁, dexpInvSO3_def, hrot, ↓reduceIte, Matrix.one_apply,
        Sum.inl.injEq, smul_eq_mul]
      linear_combination ((skew3 (rotPart X) ^ 2) i j) * hcoeff1
    · simp
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₂₁, dDexpInvSO3_def, hrot, ↓reduceIte, Matrix.one_apply,
        reduceCtorEq, zero_sub, smul_eq_mul]
      linear_combination
        (((skew3 (rotPart X) * skew3 (transPart X)) i j +
          (skew3 (transPart X) * skew3 (rotPart X)) i j)) * hcoeff1 +
        ((skew3 (rotPart X) ^ 2) i j) * hcoeff2
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₂₂, dexpInvSO3_def, hrot, ↓reduceIte, Matrix.one_apply,
        Sum.inr.injEq, smul_eq_mul]
      linear_combination ((skew3 (rotPart X) ^ 2) i j) * hcoeff1

/-- At pure translations `\mathbf{X} = (0, \mathbf{y})`, `\mathbf{ad}_{(0, \mathbf{y})}^2 = 0`. -/
@[simp, grind =]
theorem adSE3_sq_rotPart_zero (y : Fin 3 → ℝ) :
    (adSE3 (screwVec 0 y)) ^ 2 = 0 := by
  rw [adSE3_sq]
  simp [Matrix.fromBlocks_zero]

/-- Pure-translation evaluation of `\mathbf{dexp}_{\mathbf{X}}^{-1}` at `\mathbf{x} = \mathbf{0}`
(main.tex:245): `\mathbf{dexp}_{(0, \mathbf{y})}^{-1} =
\mathbf{I} - \tfrac{1}{2} \mathbf{ad}_{(0, \mathbf{y})}`. -/
theorem dexpInvSE3_rotPart_zero (y : Fin 3 → ℝ) :
    dexpInvSE3 (screwVec 0 y) = 1 - (1 / 2 : ℝ) • adSE3 (screwVec 0 y) := by
  rw [dexpInvSE3_def, adSE3_def]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Pure-translation evaluation of the quartic formula (11) (`\label{dexpInvSE3ad2}`) at
`\mathbf{x} = \mathbf{0}` (main.tex:245). -/
theorem dexpInvSE3Quartic_rotPart_zero (y : Fin 3 → ℝ) :
    dexpInvSE3Quartic (screwVec 0 y) = 1 - (1 / 2 : ℝ) • adSE3 (screwVec 0 y) := by
  rw [dexpInvSE3Quartic_eq_dexpInvSE3, dexpInvSE3_rotPart_zero]

/-! ### 2. Section II.C: Directional Derivative of the `dexp⁻¹` Mapping on `SE(3)` -/

/-- Directional derivative `(\mathrm{D}_{\mathbf{X}}\mathbf{Ddexp}^{-1})(\mathbf{U})` as printed in
the unnumbered display `\label{diff2dexpInvSO31}` on main.tex:280–314. -/
noncomputable def dDdexpInvSE3Paper (X U : ScrewIdx → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let x := rotPart X
  let y := transPart X
  let u := rotPart U
  let v := transPart U
  let α := alphaSO3 x
  let β := betaSO3 x
  let γ := gammaSO3 x
  let r2 := normSq3 x;
  (-(1 / 2 : ℝ)) • skew3 v +
    ((1 - γ) / r2) •
      (skew3 x * skew3 v + skew3 v * skew3 x + skew3 y * skew3 u + skew3 u * skew3 y +
        ((1 / 4 : ℝ) * (x ⬝ᵥ u)) • (skew3 x * skew3 y + skew3 y * skew3 x)) -
    (1 / r2 ^ 2) •
      (((1 - γ) * (x ⬝ᵥ u) * (2 + γ)) • (skew3 x * skew3 y + skew3 y * skew3 x) +
        ((2 - γ - 1 / β) * (x ⬝ᵥ y)) • (skew3 x * skew3 u + skew3 u * skew3 x) +
        ((x ⬝ᵥ v + y ⬝ᵥ u) * (2 + (1 / 4 : ℝ) * (x ⬝ᵥ y) * (x ⬝ᵥ u) - γ - 1 / β)) •
          (skew3 x) ^ 2) +
    (((x ⬝ᵥ y) * (x ⬝ᵥ u) / r2 ^ 3) * (8 - 3 * γ - γ ^ 2 - (2 / β ^ 2) * (α + β))) •
      (skew3 x) ^ 2

/-- Definitional formula for `dDdexpInvSE3Paper`. -/
theorem dDdexpInvSE3Paper_def (X U : ScrewIdx → ℝ) :
    dDdexpInvSE3Paper X U =
      let x := rotPart X
      let y := transPart X
      let u := rotPart U
      let v := transPart U
      let α := alphaSO3 x
      let β := betaSO3 x
      let γ := gammaSO3 x
      let r2 := normSq3 x;
      (-(1 / 2 : ℝ)) • skew3 v +
        ((1 - γ) / r2) •
          (skew3 x * skew3 v + skew3 v * skew3 x + skew3 y * skew3 u + skew3 u * skew3 y +
            ((1 / 4 : ℝ) * (x ⬝ᵥ u)) • (skew3 x * skew3 y + skew3 y * skew3 x)) -
        (1 / r2 ^ 2) •
          (((1 - γ) * (x ⬝ᵥ u) * (2 + γ)) • (skew3 x * skew3 y + skew3 y * skew3 x) +
            ((2 - γ - 1 / β) * (x ⬝ᵥ y)) • (skew3 x * skew3 u + skew3 u * skew3 x) +
            ((x ⬝ᵥ v + y ⬝ᵥ u) * (2 + (1 / 4 : ℝ) * (x ⬝ᵥ y) * (x ⬝ᵥ u) - γ - 1 / β)) •
              (skew3 x) ^ 2) +
        (((x ⬝ᵥ y) * (x ⬝ᵥ u) / r2 ^ 3) * (8 - 3 * γ - γ ^ 2 - (2 / β ^ 2) * (α + β))) •
          (skew3 x) ^ 2 := by rfl

/-- Repaired bilinear closed-form directional derivative
`(\mathrm{D}_{\mathbf{X}}\mathbf{Ddexp}^{-1})(\mathbf{U})` of
`\mathbf{X} = (\mathbf{x}, \mathbf{y}) ↦ (\mathrm{D}_{\mathbf{x}}\mathbf{dexp}^{-1})(\mathbf{y})`
in direction `\mathbf{U} = (\mathbf{u}, \mathbf{v})` (main.tex:281–314, repairing the misplaced
parentheses around `\tfrac{1}{4}(\mathbf{x}^T\mathbf{u})` on line 290 and
`\tfrac{1}{4}(\mathbf{x}^T\mathbf{y})(\mathbf{x}^T\mathbf{u})` on line 304), extended
continuously at `\mathbf{x} = \mathbf{0}` by
`-\tfrac{1}{2}\tilde{\mathbf{v}} + \tfrac{1}{12}(\tilde{\mathbf{y}}\tilde{\mathbf{u}} +
\tilde{\mathbf{u}}\tilde{\mathbf{y}})`. -/
noncomputable def dDdexpInvSE3 (X U : ScrewIdx → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let x := rotPart X
  let y := transPart X
  let u := rotPart U
  let v := transPart U
  if x = 0 then
    (-(1 / 2 : ℝ)) • skew3 v +
      (1 / 12 : ℝ) • (skew3 y * skew3 u + skew3 u * skew3 y)
  else
    let α := alphaSO3 x
    let β := betaSO3 x
    let γ := gammaSO3 x
    let r2 := normSq3 x;
    (-(1 / 2 : ℝ)) • skew3 v +
      ((1 - γ) / r2) •
        (skew3 x * skew3 v + skew3 v * skew3 x + skew3 y * skew3 u + skew3 u * skew3 y) +
      ((x ⬝ᵥ u) / (4 * r2)) • (skew3 x * skew3 y + skew3 y * skew3 x) -
      (1 / r2 ^ 2) •
        (((1 - γ) * (x ⬝ᵥ u) * (2 + γ)) • (skew3 x * skew3 y + skew3 y * skew3 x) +
          ((2 - γ - 1 / β) * (x ⬝ᵥ y)) • (skew3 x * skew3 u + skew3 u * skew3 x) +
          ((x ⬝ᵥ v + y ⬝ᵥ u) * (2 - γ - 1 / β) + (1 / 4 : ℝ) * (x ⬝ᵥ y) * (x ⬝ᵥ u)) •
            (skew3 x) ^ 2) +
      (((x ⬝ᵥ y) * (x ⬝ᵥ u) / r2 ^ 3) * (8 - 3 * γ - γ ^ 2 - (2 / β ^ 2) * (α + β))) •
        (skew3 x) ^ 2

/-- Definitional formula for `dDdexpInvSE3`. -/
theorem dDdexpInvSE3_def (X U : ScrewIdx → ℝ) :
    dDdexpInvSE3 X U =
      let x := rotPart X
      let y := transPart X
      let u := rotPart U
      let v := transPart U
      if x = 0 then
        (-(1 / 2 : ℝ)) • skew3 v +
          (1 / 12 : ℝ) • (skew3 y * skew3 u + skew3 u * skew3 y)
      else
        let α := alphaSO3 x
        let β := betaSO3 x
        let γ := gammaSO3 x
        let r2 := normSq3 x;
        (-(1 / 2 : ℝ)) • skew3 v +
          ((1 - γ) / r2) •
            (skew3 x * skew3 v + skew3 v * skew3 x + skew3 y * skew3 u + skew3 u * skew3 y) +
          ((x ⬝ᵥ u) / (4 * r2)) • (skew3 x * skew3 y + skew3 y * skew3 x) -
          (1 / r2 ^ 2) •
            (((1 - γ) * (x ⬝ᵥ u) * (2 + γ)) • (skew3 x * skew3 y + skew3 y * skew3 x) +
              ((2 - γ - 1 / β) * (x ⬝ᵥ y)) • (skew3 x * skew3 u + skew3 u * skew3 x) +
              ((x ⬝ᵥ v + y ⬝ᵥ u) * (2 - γ - 1 / β) + (1 / 4 : ℝ) * (x ⬝ᵥ y) * (x ⬝ᵥ u)) •
                (skew3 x) ^ 2) +
          (((x ⬝ᵥ y) * (x ⬝ᵥ u) / r2 ^ 3) * (8 - 3 * γ - γ ^ 2 - (2 / β ^ 2) * (α + β))) •
            (skew3 x) ^ 2 := by rfl

@[simp, grind =]
lemma dDdexpInvSE3_zero_right (X : ScrewIdx → ℝ) :
    dDdexpInvSE3 X 0 = 0 := by
  by_cases hx : rotPart X = 0 <;> simp [dDdexpInvSE3_def, hx]

/-- Additivity of `(\mathrm{D}_{\mathbf{X}}\mathbf{Ddexp}^{-1})(\mathbf{U})` in the direction
argument `\mathbf{U}`. -/
theorem dDdexpInvSE3_add_right (X U₁ U₂ : ScrewIdx → ℝ) :
    dDdexpInvSE3 X (U₁ + U₂) = dDdexpInvSE3 X U₁ + dDdexpInvSE3 X U₂ := by
  by_cases hx : rotPart X = 0
  · rw [dDdexpInvSE3_def, dDdexpInvSE3_def, dDdexpInvSE3_def]
    simp only [hx, ↓reduceIte, rotPart_add, transPart_add, skew3_add]
    ext i j
    simp [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
    ring
  · rw [dDdexpInvSE3_def, dDdexpInvSE3_def, dDdexpInvSE3_def]
    simp only [hx, ↓reduceIte, rotPart_add, transPart_add, skew3_add, dotProduct_add]
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_add, Matrix.add_mul, add_div]
    ring

/-- Scalar homogeneity of `(\mathrm{D}_{\mathbf{X}}\mathbf{Ddexp}^{-1})(\mathbf{U})` in the
direction argument `\mathbf{U}`. -/
theorem dDdexpInvSE3_smul_right (X : ScrewIdx → ℝ) (c : ℝ) (U : ScrewIdx → ℝ) :
    dDdexpInvSE3 X (c • U) = c • dDdexpInvSE3 X U := by
  by_cases hx : rotPart X = 0
  · rw [dDdexpInvSE3_def, dDdexpInvSE3_def]
    simp only [hx, ↓reduceIte, rotPart_smul, transPart_smul, skew3_smul]
    ext i j
    simp [Matrix.add_apply]
    ring
  · rw [dDdexpInvSE3_def, dDdexpInvSE3_def]
    simp only [hx, ↓reduceIte, rotPart_smul, transPart_smul, skew3_smul, dotProduct_smul,
      smul_eq_mul]
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply]
    ring

@[simp, grind =]
lemma dDdexpInvSE3_neg_right (X U : ScrewIdx → ℝ) :
    dDdexpInvSE3 X (-U) = -dDdexpInvSE3 X U := by
  simpa using dDdexpInvSE3_smul_right X (-1) U

/-- Directional derivative `(\mathrm{D}_{\mathbf{X}}\mathbf{dexp}^{-1})(\mathbf{U})` on `SE(3)` from
Equation (12) (`\label{diffDexpInvSE3}`, main.tex:249–277) using the printed bottom-left block
`dDdexpInvSE3Paper`. -/
noncomputable def dDexpInvSE3Paper (X U : ScrewIdx → ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.fromBlocks (dDexpInvSO3 (rotPart X) (rotPart U)) 0
    (dDdexpInvSE3Paper X U) (dDexpInvSO3 (rotPart X) (rotPart U))

/-- Definitional formula for `dDexpInvSE3Paper`. -/
theorem dDexpInvSE3Paper_def (X U : ScrewIdx → ℝ) :
    dDexpInvSE3Paper X U =
      Matrix.fromBlocks (dDexpInvSO3 (rotPart X) (rotPart U)) 0
        (dDdexpInvSE3Paper X U) (dDexpInvSO3 (rotPart X) (rotPart U)) := by rfl

/-- Directional derivative `(\mathrm{D}_{\mathbf{X}}\mathbf{dexp}^{-1})(\mathbf{U})` on `SE(3)` from
Equation (12) (`\label{diffDexpInvSE3}`, main.tex:249–277) using the repaired bilinear bottom-left
block `dDdexpInvSE3`. -/
noncomputable def dDexpInvSE3 (X U : ScrewIdx → ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.fromBlocks (dDexpInvSO3 (rotPart X) (rotPart U)) 0
    (dDdexpInvSE3 X U) (dDexpInvSO3 (rotPart X) (rotPart U))

/-- Definitional formula for `dDexpInvSE3`. -/
theorem dDexpInvSE3_def (X U : ScrewIdx → ℝ) :
    dDexpInvSE3 X U =
      Matrix.fromBlocks (dDexpInvSO3 (rotPart X) (rotPart U)) 0
        (dDdexpInvSE3 X U) (dDexpInvSO3 (rotPart X) (rotPart U)) := by rfl

@[simp, grind =]
lemma dDexpInvSE3_zero_right (X : ScrewIdx → ℝ) :
    dDexpInvSE3 X 0 = 0 := by
  simp [dDexpInvSE3_def, Matrix.fromBlocks_zero]

/-- Additivity of `(\mathrm{D}_{\mathbf{X}}\mathbf{dexp}^{-1})(\mathbf{U})` in the direction
argument `\mathbf{U}`. -/
theorem dDexpInvSE3_add_right (X U₁ U₂ : ScrewIdx → ℝ) :
    dDexpInvSE3 X (U₁ + U₂) = dDexpInvSE3 X U₁ + dDexpInvSE3 X U₂ := by
  rw [dDexpInvSE3_def, dDexpInvSE3_def, dDexpInvSE3_def, rotPart_add, dDexpInvSO3_add_right,
    dDdexpInvSE3_add_right]
  ext (i | i) (j | j) <;> simp

/-- Scalar homogeneity of `(\mathrm{D}_{\mathbf{X}}\mathbf{dexp}^{-1})(\mathbf{U})` in the
direction argument `\mathbf{U}`. -/
theorem dDexpInvSE3_smul_right (X : ScrewIdx → ℝ) (c : ℝ) (U : ScrewIdx → ℝ) :
    dDexpInvSE3 X (c • U) = c • dDexpInvSE3 X U := by
  rw [dDexpInvSE3_def, dDexpInvSE3_def, rotPart_smul, dDexpInvSO3_smul_right,
    dDdexpInvSE3_smul_right]
  ext (i | i) (j | j) <;> simp

@[simp, grind =]
lemma dDexpInvSE3_neg_right (X U : ScrewIdx → ℝ) :
    dDexpInvSE3 X (-U) = -dDexpInvSE3 X U := by
  simpa using dDexpInvSE3_smul_right X (-1) U

/-- At the identity screw `\mathbf{X} = 0`, the directional derivative
`(\mathrm{D}_{0}\mathbf{dexp}^{-1})(\mathbf{U})` simplifies to
`-(1 / 2) \mathbf{ad}_{\mathbf{U}}`. -/
@[simp, grind =]
theorem dDexpInvSE3_zero_left (U : ScrewIdx → ℝ) :
    dDexpInvSE3 0 U = -(1 / 2 : ℝ) • adSE3 U := by
  rw [dDexpInvSE3_def, adSE3_def, dDdexpInvSE3_def, dDexpInvSO3_def]
  ext (i | i) (j | j) <;> simp

/-- At pure translations `\mathbf{X} = (0, \mathbf{y})`, the directional derivative
`(\mathrm{D}_{(0, \mathbf{y})}\mathbf{dexp}^{-1})(\mathbf{U})` retains the
`\tfrac{1}{12}(\tilde{\mathbf{y}}\tilde{\mathbf{u}} + \tilde{\mathbf{u}}\tilde{\mathbf{y}})`
coupling in its bottom-left block from the quadratic Bernoulli term `\tfrac{1}{12}\mathbf{ad}^2`. -/
theorem dDexpInvSE3_rotPart_zero (X U : ScrewIdx → ℝ) (hX : rotPart X = 0) :
    dDexpInvSE3 X U =
      Matrix.fromBlocks
        (-(1 / 2 : ℝ) • skew3 (rotPart U)) 0
        (-(1 / 2 : ℝ) • skew3 (transPart U) +
          (1 / 12 : ℝ) •
            (skew3 (transPart X) * skew3 (rotPart U) + skew3 (rotPart U) * skew3 (transPart X)))
        (-(1 / 2 : ℝ) • skew3 (rotPart U)) := by
  rw [dDexpInvSE3_def, dDdexpInvSE3_def, dDexpInvSO3_def]
  simp only [hX, ↓reduceIte]

/-- Counterexample witness for `README.md#formalization-notes` (main.tex:304): because
`(\mathbf{x}^T\mathbf{v} + \mathbf{y}^T\mathbf{u})` multiplies
`\tfrac{1}{4}(\mathbf{x}^T\mathbf{y})(\mathbf{x}^T\mathbf{u})` in the printed parenthesization of
`dDdexpInvSE3Paper`, the printed expression is quadratic rather than linear in the perturbation
direction `\mathbf{U} = (\mathbf{u}, \mathbf{v})`, violating directional-derivative homogeneity
`dDdexpInvSE3Paper X (2 • U) = 2 • dDdexpInvSE3Paper X U`. -/
theorem dDdexpInvSE3Paper_not_homogeneous_counterexample :
    let X : ScrewIdx → ℝ := screwVec ![1, 0, 0] ![1, 0, 0]
    let U : ScrewIdx → ℝ := screwVec ![1, 0, 0] ![1, 0, 0]
    rotPart X ≠ 0 ∧ dDdexpInvSE3Paper X ((2 : ℝ) • U) ≠ (2 : ℝ) • dDdexpInvSE3Paper X U := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 : (rotPart (screwVec ![1, 0, 0] ![1, 0, 0])) 0 = 0 := by rw [h0]; rfl
    norm_num at h1
  · intro heq
    have h11 := congr_fun (congr_fun heq 1) 1
    simp [dDdexpInvSE3Paper_def, normSq3_def, dotProduct, Fin.sum_univ_three, skew3_def,
      pow_two, Matrix.mul_apply] at h11
    linarith

end Papers.arxiv_2307_14164
