module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Thomas M. Bendall, Ian Boutle,
   Thomas Melvin, Ben Shipway, "Physics-Dynamics-Chemistry Coupling Across Different Meshes in
   LFRic-Atmosphere: Formulation and Idealised Tests", arXiv:2310.01255,
   https://arxiv.org/abs/2310.01255. Original paper copyright (c) 2023 the author(s) and Crown
   Copyright, Met Office, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2310_01255.RecoveryOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inter-Mesh Mapping Operators for Scalar and Wind Prognostic Fields

This module formalizes the variable-specific restriction, identification, reconstruction, and
prolongation operators for Exner pressure $\Pi$, potential temperature $\theta$, dry density
$\rho_d$, and wind velocity $\bm{u}$ across nested meshes of different horizontal resolutions in
Sections 2.5, 3, and 4.1–4.3 of Brown, Bendall, Boutle, Melvin, and Shipway (`arXiv:2310.01255`),
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_01255.pressureRestriction`,
  `Papers.arxiv_2310_01255.pressureIdentification`,
  `Papers.arxiv_2310_01255.stencilReconstruction`,
  `Papers.arxiv_2310_01255.pressureProlongation`: Pointwise cell-average restriction
  $\mathcal{A}_\Pi$, constant-in-cell identification $\mathcal{I}_\Pi$, stencil reconstruction
  $\mathcal{R}_\Pi$, and recovery prolongation $\mathcal{B}_\Pi$ for Exner pressure $\Pi$ and
  potential temperature $\theta$.
- `Papers.arxiv_2310_01255.pressureProlongation_affine_exact`: Exact reproduction of spatially
  affine fields by $\mathcal{B}_\Pi$ under partition-of-unity and coordinate-reproducing weights
  (Property 9).
- `Papers.arxiv_2310_01255.pressureProlongation_extrema_containment`: Coarse cell values lie
  within the minimum and maximum of prolonged fine values in each cell.
- `Papers.arxiv_2310_01255.densityRestriction`,
  `Papers.arxiv_2310_01255.densityIdentification`,
  `Papers.arxiv_2310_01255.densityProlongation`: Volume-weighted restriction $\mathcal{A}_\rho$,
  mass-conserving identification $\mathcal{I}_\rho$, and prolongation $\mathcal{B}_\rho$, with
  local mass conservation (Property 5) and reversibility (Property 1).
- `Papers.arxiv_2310_01255.no_mass_conserving_and_const_preserving_of_volume_mismatch`:
  Impossibility of simultaneous local mass conservation and constant-density preservation when
  terrain-following orography causes coarse and summed fine cell volumes to differ.
- `Papers.arxiv_2310_01255.windRestriction`, `Papers.arxiv_2310_01255.windProlongation`,
  `Papers.arxiv_2310_01255.windProlongationDep`: Area-weighted exterior-face restriction
  $\mathcal{A}_u$ and flux-conserving prolongation $\mathcal{B}_u$ (both uniform and
  face-dependent subdivision count $N_g$) with interior-face interpolation.

## Source correspondence

- Section 2.5: Terrain-following orography and fine/coarse cell volume
  mismatch.
- Section 3: Properties 1, 2, 5, and 9.
- Section 4.1: Pressure and potential temperature operators
  $\mathcal{A}_\Pi, \mathcal{I}_\Pi, \mathcal{R}_\Pi, \mathcal{B}_\Pi$.
- Section 4.2: Density operators
  $\mathcal{A}_\rho, \mathcal{I}_\rho, \mathcal{B}_\rho$ and local mass conservation.
- Section 4.3: Wind field operators $\mathcal{A}_u, \mathcal{B}_u$
  and face flux conservation (`main.tex:532-567`, Eqs. (25)–(26)).

## Formalization Notes

`windProlongation` models a uniform face subdivision count $N_g : \mathbb{N}$ while
`windProlongationDep` handles face-dependent $N_g(i, k, f)$ (`main.tex:544`), matching
`windRestrictionDep` in `DiscreteDivergence.lean`.
-/

public section

namespace Papers.arxiv_2310_01255

section PressureMapping

variable {ι κ σ : Type*}

/-- Restriction operator $\mathcal{A}_\Pi$ (Section 4.1, Eq. (18) at `main.tex:480`)
mapping fine-mesh Exner pressure or potential temperature fields to a coarse mesh by taking the
arithmetic mean over the $N_j$ fine cells nested within each coarse cell `(i, k)`. -/
@[expose]
noncomputable def pressureRestriction (N_j : ℕ) :
    (ι → κ → Fin N_j → ℝ) →ₗ[ℝ] (ι → κ → ℝ) where
  toFun pHat i k := ((1 : ℝ) / N_j) * ∑ j : Fin N_j, pHat i k j
  map_add' pHat qHat := by ext i k; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c pHat := by ext i k; simp [Finset.mul_sum, mul_left_comm]

theorem pressureRestriction_def (N_j : ℕ) :
    (pressureRestriction (ι := ι) (κ := κ) N_j :
      (ι → κ → Fin N_j → ℝ) → (ι → κ → ℝ)) =
      fun pHat i k => ((1 : ℝ) / N_j) * ∑ j : Fin N_j, pHat i k j := rfl

@[simp]
theorem pressureRestriction_apply (N_j : ℕ) (pHat : ι → κ → Fin N_j → ℝ) (i : ι) (k : κ) :
    pressureRestriction N_j pHat i k = (N_j : ℝ)⁻¹ * ∑ j : Fin N_j, pHat i k j := by
  simp [pressureRestriction_def]

/-- Identification operator $\mathcal{I}_\Pi$ (Section 4.1, Eq. (19) at `main.tex:484`)
assigning the coarse-cell value $\Pi|_i^k$ to every fine cell `(i, k, j)` nested within it. -/
@[expose]
def pressureIdentification (N_j : ℕ) : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ) where
  toFun p i k _ := p i k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pressureIdentification_def (N_j : ℕ) :
    (pressureIdentification (ι := ι) (κ := κ) N_j :
      (ι → κ → ℝ) → (ι → κ → Fin N_j → ℝ)) =
      fun p i k _ => p i k := rfl

@[simp]
theorem pressureIdentification_apply (N_j : ℕ) (p : ι → κ → ℝ) (i : ι) (k : κ) (j : Fin N_j) :
    pressureIdentification N_j p i k j = p i k := rfl

/-- Stencil reconstruction operator $\mathcal{R}_\Pi$ (Section 4.1, Eq. (21) at `main.tex:494`)
computing fine-cell values as a weighted sum over neighbouring coarse cells indexed by `σ` with
weights `w i k j l` and stencil map `idx i k l`. -/
@[expose]
def stencilReconstruction [Fintype σ] {N_j : ℕ}
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ) :
    (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ) where
  toFun p i k j := ∑ l : σ, w i k j l * p (idx i k l).1 (idx i k l).2
  map_add' p q := by ext i k j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c p := by ext i k j; simp [Finset.mul_sum, mul_left_comm]

theorem stencilReconstruction_def [Fintype σ] {N_j : ℕ}
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ) :
    (stencilReconstruction w idx : (ι → κ → ℝ) → (ι → κ → Fin N_j → ℝ)) =
      fun p i k j => ∑ l : σ, w i k j l * p (idx i k l).1 (idx i k l).2 := rfl

@[simp]
theorem stencilReconstruction_apply [Fintype σ] {N_j : ℕ}
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ)
    (p : ι → κ → ℝ) (i : ι) (k : κ) (j : Fin N_j) :
    stencilReconstruction w idx p i k j =
      ∑ l : σ, w i k j l * p (idx i k l).1 (idx i k l).2 := rfl

/-- Recovery-type prolongation operator $\mathcal{B}_\Pi$ for Exner pressure and potential
temperature (Section 4.1, Eq. (22) at `main.tex:502`), defined via `recoveryProlongation`
from `pressureRestriction`, `pressureIdentification`, and `stencilReconstruction`. -/
@[expose]
noncomputable def pressureProlongation [Fintype σ] (N_j : ℕ)
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ) :
    (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ) :=
  recoveryProlongation (pressureRestriction N_j) (pressureIdentification N_j)
    (stencilReconstruction w idx)

theorem pressureProlongation_def [Fintype σ] (N_j : ℕ)
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ) :
    pressureProlongation N_j w idx =
      recoveryProlongation (pressureRestriction N_j) (pressureIdentification N_j)
        (stencilReconstruction w idx) := rfl

@[simp]
theorem pressureProlongation_apply [Fintype σ] (N_j : ℕ)
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ)
    (p : ι → κ → ℝ) (i : ι) (k : κ) (j : Fin N_j) :
    pressureProlongation N_j w idx p i k j =
      ∑ l : σ, w i k j l * p (idx i k l).1 (idx i k l).2 -
        (N_j : ℝ)⁻¹ * ∑ m : Fin N_j, ∑ l : σ, w i k m l * p (idx i k l).1 (idx i k l).2 +
        p i k := by
  simp [pressureProlongation_def]

/-- Expanded componentwise formula for $\mathcal{B}_\Pi$ matching Eq. (22) at line 502 of
Section 4.1. -/
theorem pressureProlongation_apply_expanded [Fintype σ] (N_j : ℕ)
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ)
    (p : ι → κ → ℝ) (i : ι) (k : κ) (j : Fin N_j) :
    pressureProlongation N_j w idx p i k j =
      p i k + ∑ l : σ, w i k j l * p (idx i k l).1 (idx i k l).2 -
        ((1 : ℝ) / N_j) * ∑ m : Fin N_j, ∑ l : σ, w i k m l * p (idx i k l).1 (idx i k l).2 := by
  simp only [pressureProlongation_apply, one_div]
  ring

/-- Requirement 1 (Eq. (20)): `pressureRestriction N_j` is a left inverse to
`pressureIdentification N_j` when `0 < N_j`. -/
theorem pressureRestriction_identification {N_j : ℕ} (hNj : 0 < N_j) (p : ι → κ → ℝ) :
    pressureRestriction N_j (pressureIdentification N_j p) = p := by
  ext i k
  have hne : (N_j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNj)
  simp [hne]

/-- Property 1: `pressureRestriction N_j` is a left inverse to
`pressureProlongation N_j w idx` when `0 < N_j`. -/
theorem pressureRestriction_prolongation [Fintype σ] {N_j : ℕ} (hNj : 0 < N_j)
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ) (p : ι → κ → ℝ) :
    pressureRestriction N_j (pressureProlongation N_j w idx p) = p :=
  recoveryProlongation_reversibility
    (fun q => pressureRestriction_identification hNj q) (stencilReconstruction w idx) p

/-- Requirement 2: `pressureRestriction N_j` preserves zero. -/
theorem pressureRestriction_zero (N_j : ℕ) :
    pressureRestriction (ι := ι) (κ := κ) N_j 0 = 0 := map_zero _

/-- Requirement 2: `pressureProlongation N_j w idx` preserves zero. -/
theorem pressureProlongation_zero [Fintype σ] (N_j : ℕ)
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ) :
    pressureProlongation N_j w idx 0 = 0 := map_zero _

/-- Constant-field preservation for `pressureRestriction` (Section 4.1, line 504). -/
theorem pressureRestriction_const {N_j : ℕ} (hNj : 0 < N_j) (c : ℝ) :
    pressureRestriction N_j (fun (_ : ι) (_ : κ) (_ : Fin N_j) => c) =
      fun (_ : ι) (_ : κ) => c :=
  pressureRestriction_identification hNj (fun _ _ => c)

/-- Constant-field preservation for `stencilReconstruction` when stencil weights sum to `1`. -/
theorem stencilReconstruction_const [Fintype σ] {N_j : ℕ}
    {w : ι → κ → Fin N_j → σ → ℝ} (idx : ι → κ → σ → ι × κ)
    (hw : ∀ i k j, ∑ l : σ, w i k j l = 1) (c : ℝ) :
    stencilReconstruction w idx (fun (_ : ι) (_ : κ) => c) =
      fun (_ : ι) (_ : κ) (_ : Fin N_j) => c := by
  ext i k j
  simp [← Finset.sum_mul, hw i k j]

/-- Constant-field preservation for `pressureProlongation` (Section 4.1, line 504) when `0 < N_j`
and the stencil weights sum to `1`. -/
theorem pressureProlongation_const [Fintype σ] {N_j : ℕ} (hNj : 0 < N_j)
    {w : ι → κ → Fin N_j → σ → ℝ} (idx : ι → κ → σ → ι × κ)
    (hw : ∀ i k j, ∑ l : σ, w i k j l = 1) (c : ℝ) :
    pressureProlongation N_j w idx (fun (_ : ι) (_ : κ) => c) =
      fun (_ : ι) (_ : κ) (_ : Fin N_j) => c :=
  recoveryProlongation_exact_of_reproduction
    (stencilReconstruction_const idx hw c) (pressureRestriction_const hNj c)

/-- Property 9: if the stencil reconstruction reproduces a target fine field `pExact` whose cell
average is `p`, then `pressureProlongation` reproduces `pExact`. -/
theorem pressureProlongation_exact_of_stencil_exact [Fintype σ] {N_j : ℕ}
    {w : ι → κ → Fin N_j → σ → ℝ} {idx : ι → κ → σ → ι × κ}
    {p : ι → κ → ℝ} {pExact : ι → κ → Fin N_j → ℝ}
    (hR : stencilReconstruction w idx p = pExact)
    (hA : pressureRestriction N_j pExact = p) :
    pressureProlongation N_j w idx p = pExact :=
  recoveryProlongation_exact_of_reproduction hR hA

/-- Second-order spatial accuracy corollary (Property 9): if stencil weights sum to `1` and
reconstruct coarse cell-centre coordinates `(x, y, z)` to fine cell-centre coordinates
`(xHat, yHat, zHat)` whose cell averages recover `(x, y, z)`, then `pressureProlongation`
reproduces any affine function $a_0 + a_1 x + a_2 y + a_3 z$ exactly. -/
theorem pressureProlongation_affine_exact [Fintype σ] {N_j : ℕ} (hNj : 0 < N_j)
    {w : ι → κ → Fin N_j → σ → ℝ} {idx : ι → κ → σ → ι × κ}
    {x y z : ι → κ → ℝ} {xHat yHat zHat : ι → κ → Fin N_j → ℝ}
    (hw1 : ∀ i k j, ∑ l : σ, w i k j l = 1)
    (hwx : stencilReconstruction w idx x = xHat)
    (hwy : stencilReconstruction w idx y = yHat)
    (hwz : stencilReconstruction w idx z = zHat)
    (hAx : pressureRestriction N_j xHat = x)
    (hAy : pressureRestriction N_j yHat = y)
    (hAz : pressureRestriction N_j zHat = z)
    (a₀ a₁ a₂ a₃ : ℝ) :
    pressureProlongation N_j w idx
      (fun i k => a₀ + a₁ * x i k + a₂ * y i k + a₃ * z i k) =
      fun i k j => a₀ + a₁ * xHat i k j + a₂ * yHat i k j + a₃ * zHat i k j := by
  have hp :
      (fun i k => a₀ + a₁ * x i k + a₂ * y i k + a₃ * z i k) =
        (fun _ _ => a₀) + a₁ • x + a₂ • y + a₃ • z := by
    ext i k
    simp [smul_eq_mul]
  have hpExact :
      (fun i k j => a₀ + a₁ * xHat i k j + a₂ * yHat i k j + a₃ * zHat i k j) =
        (fun _ _ _ => a₀) + a₁ • xHat + a₂ • yHat + a₃ • zHat := by
    ext i k j
    simp [smul_eq_mul]
  refine pressureProlongation_exact_of_stencil_exact ?_ ?_
  · rw [hp, hpExact, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      stencilReconstruction_const idx hw1 a₀, hwx, hwy, hwz]
  · rw [hpExact, hp, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      pressureRestriction_const hNj a₀, hAx, hAy, hAz]

/-- Extrema containment (Section 4, line 440): in every coarse cell `(i, k)`, the coarse value
`p i k` lies between the minimum and maximum values of `pressureProlongation N_j w idx p i k`. -/
theorem pressureProlongation_extrema_containment [Fintype σ] {N_j : ℕ} (hNj : 0 < N_j)
    (w : ι → κ → Fin N_j → σ → ℝ) (idx : ι → κ → σ → ι × κ)
    (p : ι → κ → ℝ) (i : ι) (k : κ) :
    let hne : (Finset.univ : Finset (Fin N_j)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNj)
    Finset.univ.inf' hne (pressureProlongation N_j w idx p i k) ≤ p i k ∧
      p i k ≤ Finset.univ.sup' hne (pressureProlongation N_j w idx p i k) := by
  intro hne
  have hrev := congrFun (congrFun (pressureRestriction_prolongation hNj w idx p) i) k
  simp only [pressureRestriction_apply] at hrev
  have hmean :
      (∑ j ∈ (Finset.univ : Finset (Fin N_j)), pressureProlongation N_j w idx p i k j) /
        ((Finset.univ : Finset (Fin N_j)).card : ℝ) = p i k := by
    rw [Finset.card_univ, Fintype.card_fin, div_eq_inv_mul]
    exact hrev
  refine ⟨?_, ?_⟩
  · have hmin := min_le_mean Finset.univ hne (pressureProlongation N_j w idx p i k)
    rwa [hmean] at hmin
  · have hmax := mean_le_max Finset.univ hne (pressureProlongation N_j w idx p i k)
    rwa [hmean] at hmax

/-- Joint non-vacuity witness for `pressureProlongation_affine_exact` on a non-degenerate 3D
$2 \times 2 \times 2$-subdivided coarse mesh (`ι = Fin 2 × Fin 2`, `κ = Fin 2`, `N_j = 8`,
`σ = Fin 4`) with non-constant coordinates `x, y, z`. -/
theorem pressureProlongation_affine_exact_inst :
    ∃ (w : (Fin 2 × Fin 2) → Fin 2 → Fin 8 → Fin 4 → ℝ)
      (idx : (Fin 2 × Fin 2) → Fin 2 → Fin 4 → (Fin 2 × Fin 2) × Fin 2)
      (x y z : (Fin 2 × Fin 2) → Fin 2 → ℝ) (xHat yHat zHat : (Fin 2 × Fin 2) → Fin 2 → Fin 8 → ℝ),
      x (0, 0) 0 ≠ x (1, 0) 0 ∧ y (0, 0) 0 ≠ y (0, 1) 0 ∧ z (0, 0) 0 ≠ z (0, 0) 1 ∧
      (∀ i k j, ∑ l : Fin 4, w i k j l = 1) ∧ stencilReconstruction w idx x = xHat ∧
      stencilReconstruction w idx y = yHat ∧ stencilReconstruction w idx z = zHat ∧
      pressureRestriction 8 xHat = x ∧ pressureRestriction 8 yHat = y ∧
      pressureRestriction 8 zHat = z ∧ ∀ a₀ a₁ a₂ a₃ : ℝ, pressureProlongation 8 w idx
        (fun i k => a₀ + a₁ * x i k + a₂ * y i k + a₃ * z i k) =
        fun i k j => a₀ + a₁ * xHat i k j + a₂ * yHat i k j + a₃ * zHat i k j := by
  let sgn : Fin 2 → ℝ := fun m => if m = 0 then 1 else -1
  let off (b : ℕ) (j : Fin 8) : ℝ := if (j.val / b) % 2 = 0 then -(1 / 2 : ℝ) else 1 / 2
  let x : (Fin 2 × Fin 2) → Fin 2 → ℝ := fun i _ => 2 * (i.1 : ℝ) + 1
  let y : (Fin 2 × Fin 2) → Fin 2 → ℝ := fun i _ => 2 * (i.2 : ℝ) + 1
  let z : (Fin 2 × Fin 2) → Fin 2 → ℝ := fun _ k => 2 * (k : ℝ) + 1
  let xHat : (Fin 2 × Fin 2) → Fin 2 → Fin 8 → ℝ := fun i k j => x i k + off 1 j
  let yHat : (Fin 2 × Fin 2) → Fin 2 → Fin 8 → ℝ := fun i k j => y i k + off 2 j
  let zHat : (Fin 2 × Fin 2) → Fin 2 → Fin 8 → ℝ := fun i k j => z i k + off 4 j
  let idx : (Fin 2 × Fin 2) → Fin 2 → Fin 4 → (Fin 2 × Fin 2) × Fin 2 := fun i k l =>
    if l = 0 then (i, k) else if l = 1 then ((i.1 + 1, i.2), k)
    else if l = 2 then ((i.1, i.2 + 1), k) else (i, k + 1)
  let w : (Fin 2 × Fin 2) → Fin 2 → Fin 8 → Fin 4 → ℝ := fun i k j l =>
    if l = 0 then 1 - sgn i.1 * off 1 j / 2 - sgn i.2 * off 2 j / 2 - sgn k * off 4 j / 2
    else if l = 1 then sgn i.1 * off 1 j / 2 else if l = 2 then sgn i.2 * off 2 j / 2
    else sgn k * off 4 j / 2
  have hw1 (i k j) : ∑ l : Fin 4, w i k j l = 1 := by rw [Fin.sum_univ_four]; simp [w]; ring
  have hwx : stencilReconstruction w idx x = xHat := by
    ext ⟨ix, iy⟩ k j; simp only [stencilReconstruction_apply, Fin.sum_univ_four, idx, w, x, xHat]
    fin_cases ix <;> norm_num [sgn] <;> ring
  have hwy : stencilReconstruction w idx y = yHat := by
    ext ⟨ix, iy⟩ k j; simp only [stencilReconstruction_apply, Fin.sum_univ_four, idx, w, y, yHat]
    fin_cases iy <;> norm_num [sgn] <;> ring
  have hwz : stencilReconstruction w idx z = zHat := by
    ext ⟨ix, iy⟩ k j; simp only [stencilReconstruction_apply, Fin.sum_univ_four, idx, w, z, zHat]
    fin_cases k <;> norm_num [sgn] <;> ring
  have havg (f : (Fin 2 × Fin 2) → Fin 2 → ℝ) (b : ℕ) (hb : ∑ j : Fin 8, off b j = 0) :
      pressureRestriction 8 (fun i k j => f i k + off b j) = f := by
    ext i k; simp [pressureRestriction_apply, Finset.sum_add_distrib, hb]
  have hAx : pressureRestriction 8 xHat = x := havg x 1 (by norm_num [Fin.sum_univ_eight, off])
  have hAy : pressureRestriction 8 yHat = y := havg y 2 (by norm_num [Fin.sum_univ_eight, off])
  have hAz : pressureRestriction 8 zHat = z := havg z 4 (by norm_num [Fin.sum_univ_eight, off])
  exact ⟨w, idx, x, y, z, xHat, yHat, zHat, by norm_num [x], by norm_num [y], by norm_num [z],
    hw1, hwx, hwy, hwz, hAx, hAy, hAz, fun a₀ a₁ a₂ a₃ =>
      pressureProlongation_affine_exact (by norm_num) hw1 hwx hwy hwz hAx hAy hAz a₀ a₁ a₂ a₃⟩

end PressureMapping

section DensityMapping

variable {ι κ : Type*}

/-- Volume-weighted density restriction operator $\mathcal{A}_\rho$ (Section 4.2,
Eq. (23)) mapping fine-mesh densities `rhoHat` on nested cells of volumes `Vf` to coarse cells of
volume `Vc`. -/
@[expose]
noncomputable def densityRestriction {N_j : ℕ} (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ) :
    (ι → κ → Fin N_j → ℝ) →ₗ[ℝ] (ι → κ → ℝ) where
  toFun rhoHat i k := (1 / Vc i k) * ∑ j : Fin N_j, rhoHat i k j * Vf i k j
  map_add' rhoHat sigmaHat := by ext i k; simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c rhoHat := by ext i k; simp [Finset.mul_sum, mul_left_comm, mul_assoc]

theorem densityRestriction_def {N_j : ℕ} (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ) :
    (densityRestriction Vc Vf : (ι → κ → Fin N_j → ℝ) → (ι → κ → ℝ)) =
      fun rhoHat i k => (1 / Vc i k) * ∑ j : Fin N_j, rhoHat i k j * Vf i k j := rfl

@[simp]
theorem densityRestriction_apply {N_j : ℕ} (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (rhoHat : ι → κ → Fin N_j → ℝ) (i : ι) (k : κ) :
    densityRestriction Vc Vf rhoHat i k =
      (Vc i k)⁻¹ * ∑ j : Fin N_j, rhoHat i k j * Vf i k j := by
  simp [densityRestriction_def]

/-- Mass-conserving density identification operator $\mathcal{I}_\rho$ (Section 4.2,
Eq. (24)) distributing coarse-cell mass equally among the $N_j$ nested fine cells. -/
@[expose]
noncomputable def densityIdentification (N_j : ℕ) (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ) :
    (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ) where
  toFun rho i k j := (Vc i k / ((N_j : ℝ) * Vf i k j)) * rho i k
  map_add' rho sigma := by ext i k j; simp [mul_add]
  map_smul' c rho := by ext i k j; simp [mul_left_comm]

theorem densityIdentification_def (N_j : ℕ) (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ) :
    (densityIdentification N_j Vc Vf : (ι → κ → ℝ) → (ι → κ → Fin N_j → ℝ)) =
      fun rho i k j => (Vc i k / ((N_j : ℝ) * Vf i k j)) * rho i k := rfl

@[simp]
theorem densityIdentification_apply (N_j : ℕ) (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (rho : ι → κ → ℝ) (i : ι) (k : κ) (j : Fin N_j) :
    densityIdentification N_j Vc Vf rho i k j =
      (Vc i k / ((N_j : ℝ) * Vf i k j)) * rho i k := rfl

/-- Recovery-type density prolongation operator $\mathcal{B}_\rho$ (Section 4.2,
lines 528–530), combining `densityRestriction`, `densityIdentification`, and a reconstruction
operator `R_op`. -/
@[expose]
noncomputable def densityProlongation (N_j : ℕ) (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ)) :
    (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ) :=
  recoveryProlongation (densityRestriction Vc Vf) (densityIdentification N_j Vc Vf) R_op

theorem densityProlongation_def (N_j : ℕ) (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ)) :
    densityProlongation N_j Vc Vf R_op =
      recoveryProlongation (densityRestriction Vc Vf) (densityIdentification N_j Vc Vf) R_op := rfl

@[simp]
theorem densityProlongation_apply (N_j : ℕ) (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ))
    (rho : ι → κ → ℝ) (i : ι) (k : κ) (j : Fin N_j) :
    densityProlongation N_j Vc Vf R_op rho i k j =
      R_op rho i k j -
        (Vc i k / ((N_j : ℝ) * Vf i k j)) *
          ((Vc i k)⁻¹ * ∑ m : Fin N_j, R_op rho i k m * Vf i k m) +
        (Vc i k / ((N_j : ℝ) * Vf i k j)) * rho i k := by
  simp [densityProlongation_def]

/-- Local mass conservation of `densityRestriction` within coarse cell `(i, k)` (Section 4.2,
line 517). -/
theorem densityRestriction_local_mass_conservation {N_j : ℕ}
    {Vc : ι → κ → ℝ} (Vf : ι → κ → Fin N_j → ℝ)
    (rhoHat : ι → κ → Fin N_j → ℝ) {i : ι} {k : κ} (hVc : Vc i k ≠ 0) :
    densityRestriction Vc Vf rhoHat i k * Vc i k = ∑ j : Fin N_j, rhoHat i k j * Vf i k j := by
  simp only [densityRestriction_apply]
  field_simp [hVc]

/-- Local mass conservation of `densityIdentification` within coarse cell `(i, k)` (Section 4.2,
line 521). -/
theorem densityIdentification_local_mass_conservation {N_j : ℕ} (hNj : 0 < N_j)
    (Vc : ι → κ → ℝ) {Vf : ι → κ → Fin N_j → ℝ}
    (rho : ι → κ → ℝ) {i : ι} {k : κ} (hVf : ∀ j : Fin N_j, Vf i k j ≠ 0) :
    ∑ j : Fin N_j, densityIdentification N_j Vc Vf rho i k j * Vf i k j = rho i k * Vc i k := by
  have hNj_ne : (N_j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNj)
  have hterm : ∀ j : Fin N_j,
      densityIdentification N_j Vc Vf rho i k j * Vf i k j = (rho i k * Vc i k) / (N_j : ℝ) := by
    intro j
    have hVfj := hVf j
    simp only [densityIdentification_apply]
    field_simp [hVfj]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hNj_ne]

/-- Requirement 1 (Section 4.2, line 526): `densityRestriction` is a left inverse to
`densityIdentification` when `0 < N_j` and cell volumes are nonzero. -/
theorem densityRestriction_identification {N_j : ℕ} (hNj : 0 < N_j)
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    (hVc : ∀ i k, Vc i k ≠ 0) (hVf : ∀ i k j, Vf i k j ≠ 0) (rho : ι → κ → ℝ) :
    densityRestriction Vc Vf (densityIdentification N_j Vc Vf rho) = rho := by
  ext i k
  have hVci := hVc i k
  simp only [densityRestriction_apply]
  rw [densityIdentification_local_mass_conservation hNj Vc rho (hVf i k)]
  field_simp [hVci]

/-- Local mass conservation of `densityProlongation` (Property 5 / Section 4.2 line 530):
$\sum_j \mathcal{B}_\rho[\rho]|_{i,j}^k \int_{\widehat{e}_{i,j}^k} \mathrm{d}V =
\rho|_i^k \int_{e_i^k} \mathrm{d}V$ for any linear reconstruction `R_op`. -/
theorem densityProlongation_local_mass_conservation {N_j : ℕ} (hNj : 0 < N_j)
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ))
    (rho : ι → κ → ℝ) {i : ι} {k : κ}
    (hVc : Vc i k ≠ 0) (hVf : ∀ j : Fin N_j, Vf i k j ≠ 0) :
    ∑ j : Fin N_j, densityProlongation N_j Vc Vf R_op rho i k j * Vf i k j =
      rho i k * Vc i k := by
  have hsplit :
      ∑ j : Fin N_j, densityProlongation N_j Vc Vf R_op rho i k j * Vf i k j =
        (∑ j : Fin N_j, R_op rho i k j * Vf i k j) -
          (∑ j : Fin N_j,
            densityIdentification N_j Vc Vf (densityRestriction Vc Vf (R_op rho)) i k j *
              Vf i k j) +
          (∑ j : Fin N_j, densityIdentification N_j Vc Vf rho i k j * Vf i k j) := by
    simp only [densityProlongation_def, recoveryProlongation_apply, Pi.add_apply, Pi.sub_apply,
      add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit,
    densityIdentification_local_mass_conservation hNj Vc (densityRestriction Vc Vf (R_op rho)) hVf,
    densityRestriction_local_mass_conservation Vf (R_op rho) hVc,
    densityIdentification_local_mass_conservation hNj Vc rho hVf,
    sub_self, zero_add]

/-- Property 1: `densityRestriction` is a left inverse to `densityProlongation` when `0 < N_j` and
cell volumes are nonzero. -/
theorem densityRestriction_prolongation {N_j : ℕ} (hNj : 0 < N_j)
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    (hVc : ∀ i k, Vc i k ≠ 0) (hVf : ∀ i k j, Vf i k j ≠ 0)
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ)) (rho : ι → κ → ℝ) :
    densityRestriction Vc Vf (densityProlongation N_j Vc Vf R_op rho) = rho :=
  recoveryProlongation_reversibility
    (fun q => densityRestriction_identification hNj hVc hVf q) R_op rho

/-- Pointwise reversibility of `densityProlongation` at `(i, k)` (Section 4.2, Property 1). -/
theorem densityRestriction_prolongation_at {N_j : ℕ} (hNj : 0 < N_j)
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ)) (rho : ι → κ → ℝ) {i : ι} {k : κ}
    (hVc : Vc i k ≠ 0) (hVf : ∀ j : Fin N_j, Vf i k j ≠ 0) :
    densityRestriction Vc Vf (densityProlongation N_j Vc Vf R_op rho) i k = rho i k := by
  simp only [densityRestriction_apply]
  rw [densityProlongation_local_mass_conservation hNj R_op rho hVc hVf]
  field_simp [hVc]

/-- Requirement 2: `densityRestriction` preserves zero. -/
theorem densityRestriction_zero {N_j : ℕ} (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ) :
    densityRestriction Vc Vf 0 = 0 := map_zero _

/-- Requirement 2: `densityProlongation` preserves zero. -/
theorem densityProlongation_zero (N_j : ℕ) (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ)) :
    densityProlongation N_j Vc Vf R_op 0 = 0 := map_zero _

/-- Constant-density preservation criterion (Section 2.5 lines 341–342 and Section 4.2 line 518):
for `Vc i k ≠ 0` and `c ≠ 0`, `densityRestriction Vc Vf` preserves the constant density `c` at
`(i, k)` if and only if the nested fine-cell volumes sum to the coarse-cell volume `Vc i k`. -/
theorem densityRestriction_const_iff_volume_sum {N_j : ℕ}
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    {i : ι} {k : κ} (hVc : Vc i k ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    densityRestriction Vc Vf (fun (_ : ι) (_ : κ) (_ : Fin N_j) => c) i k = c ↔
      ∑ j : Fin N_j, Vf i k j = Vc i k := by
  simp only [densityRestriction_apply, ← Finset.mul_sum]
  constructor
  · intro h
    have h1 : c * ∑ j : Fin N_j, Vf i k j = c * Vc i k := by
      have hmul := congrArg (fun x => Vc i k * x) h
      rw [← mul_assoc, mul_inv_cancel₀ hVc, one_mul, mul_comm (Vc i k) c] at hmul
      exact hmul
    exact mul_left_cancel₀ hc h1
  · intro hsum
    rw [hsum, mul_left_comm, inv_mul_cancel₀ hVc, mul_one]

/-- Constant-density preservation for `densityProlongation` when cell volumes match
(Section 4.2, Property 1/const preservation). -/
theorem densityProlongation_const {N_j : ℕ} {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ))
    (hVc : ∀ i k, Vc i k ≠ 0) (hVol : ∀ i k, ∑ j : Fin N_j, Vf i k j = Vc i k)
    {c : ℝ} (hR : R_op (fun _ _ => c) = fun _ _ _ => c) :
    densityProlongation N_j Vc Vf R_op (fun (_ : ι) (_ : κ) => c) =
      fun (_ : ι) (_ : κ) (_ : Fin N_j) => c := by
  refine recoveryProlongation_exact_of_reproduction hR ?_
  ext i k
  by_cases hc : c = 0
  · subst hc; exact congrFun (congrFun (densityRestriction_zero Vc Vf) i) k
  · exact (densityRestriction_const_iff_volume_sum (hVc i k) hc).mpr (hVol i k)

/-- Extrema containment for `densityProlongation` (Section 4, line 440): at `(i, k)` with
positive fine volumes summing to `Vc i k`, `rho i k` lies between cell `inf'` and `sup'`. -/
theorem densityProlongation_extrema_containment {N_j : ℕ} (hNj : 0 < N_j)
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    (R_op : (ι → κ → ℝ) →ₗ[ℝ] (ι → κ → Fin N_j → ℝ))
    (rho : ι → κ → ℝ) (i : ι) (k : κ)
    (hVf : ∀ j : Fin N_j, 0 < Vf i k j) (hVol : ∑ j : Fin N_j, Vf i k j = Vc i k) :
    let hne : (Finset.univ : Finset (Fin N_j)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNj)
    Finset.univ.inf' hne (densityProlongation N_j Vc Vf R_op rho i k) ≤ rho i k ∧
      rho i k ≤ Finset.univ.sup' hne (densityProlongation N_j Vc Vf R_op rho i k) := by
  intro hne
  have hVc : 0 < Vc i k := hVol ▸ Finset.sum_pos (fun j _ => hVf j) hne
  have hmass :=
    densityProlongation_local_mass_conservation hNj R_op rho hVc.ne' (fun j => (hVf j).ne')
  refine ⟨le_of_mul_le_mul_right ?_ hVc, le_of_mul_le_mul_right ?_ hVc⟩
  · rw [← hmass, ← hVol, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (Finset.inf'_le _ hj) (hVf j).le
  · rw [← hmass, ← hVol, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (Finset.le_sup' _ hj) (hVf j).le

/-- Orography volume mismatch impossibility (Section 2.5 lines 341–342 and Section 4.2
lines 518–519): when terrain-following coordinates cause $\sum_j \mathrm{Vol}(\widehat{e}_{i,j}^k)
\neq \mathrm{Vol}(e_i^k)$, no operator `A` can simultaneously conserve mass on the unit density
field and preserve a constant unit density. -/
theorem no_mass_conserving_and_const_preserving_of_volume_mismatch {N_j : ℕ}
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    {i : ι} {k : κ} (hVol : ∑ j : Fin N_j, Vf i k j ≠ Vc i k)
    (A : (ι → κ → Fin N_j → ℝ) → (ι → κ → ℝ))
    (hMass : A (fun _ _ _ => 1) i k * Vc i k = ∑ j : Fin N_j, Vf i k j) :
    A (fun _ _ _ => 1) i k ≠ 1 := by
  intro hConst
  rw [hConst, one_mul] at hMass
  exact hVol hMass.symm

/-- Concrete distorted-orography witness (Section 2.5 / Fig. 3 / Section 4.2): `densityRestriction`
conserves local mass on the unit density field while failing unit-density preservation. -/
theorem orography_volume_mismatch_inst :
    let Vc : Unit → Unit → ℝ := fun _ _ => 1
    let Vf : Unit → Unit → Fin 2 → ℝ := fun _ _ j => if j = 0 then 2 / 5 else 3 / 4
    ∑ j : Fin 2, Vf () () j = 23 / 20 ∧ ∑ j : Fin 2, Vf () () j ≠ Vc () () ∧
      densityRestriction Vc Vf (fun _ _ _ => 1) () () * Vc () () = ∑ j : Fin 2, Vf () () j ∧
      densityRestriction Vc Vf (fun _ _ _ => 1) () () ≠ 1 := by
  intro Vc Vf
  have hsum : ∑ j : Fin 2, Vf () () j = 23 / 20 := by rw [Fin.sum_univ_two]; norm_num [Vf]
  have hne : ∑ j : Fin 2, Vf () () j ≠ Vc () () := by rw [hsum]; norm_num [Vc]
  have hmass : densityRestriction Vc Vf (fun _ _ _ => 1) () () * Vc () () =
      ∑ j : Fin 2, Vf () () j := by
    simpa [one_mul] using densityRestriction_local_mass_conservation Vf (fun _ _ _ => 1)
      (i := ()) (k := ()) (by norm_num [Vc])
  exact ⟨hsum, hne, hmass,
    no_mass_conserving_and_const_preserving_of_volume_mismatch hne (densityRestriction Vc Vf) hmass⟩

end DensityMapping

section WindMapping

variable {ι κ φ ι_int : Type*}

/-- Area-weighted wind restriction operator $\mathcal{A}_u$ (Section 4.3,
Eq. (25)) mapping fine-mesh contravariant normal wind components—split into exterior fine faces
`(i, k, f, g)` coinciding with coarse faces and interior fine faces `ι_int`—to coarse cell faces
`(i, k, f)` by summing exterior face fluxes. -/
@[expose]
noncomputable def windRestriction {N_g : ℕ} (Ac : ι → κ → φ → ℝ)
    (Af : ι → κ → φ → Fin N_g → ℝ) :
    ((ι → κ → φ → Fin N_g → ℝ) × (ι_int → ℝ)) →ₗ[ℝ] (ι → κ → φ → ℝ) where
  toFun uHat i k f := (1 / Ac i k f) * ∑ g : Fin N_g, uHat.1 i k f g * Af i k f g
  map_add' uHat vHat := by ext i k f; simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c uHat := by ext i k f; simp [Finset.mul_sum, mul_left_comm, mul_assoc]

theorem windRestriction_def {N_g : ℕ} (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ) :
    (windRestriction (ι_int := ι_int) Ac Af :
      ((ι → κ → φ → Fin N_g → ℝ) × (ι_int → ℝ)) → (ι → κ → φ → ℝ)) =
      fun uHat i k f => (1 / Ac i k f) * ∑ g : Fin N_g, uHat.1 i k f g * Af i k f g := rfl

@[simp]
theorem windRestriction_apply {N_g : ℕ} (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (uHat : (ι → κ → φ → Fin N_g → ℝ) × (ι_int → ℝ)) (i : ι) (k : κ) (f : φ) :
    windRestriction Ac Af uHat i k f =
      (Ac i k f)⁻¹ * ∑ g : Fin N_g, uHat.1 i k f g * Af i k f g := by
  simp [windRestriction_def]

/-- Flux-conserving wind prolongation operator $\mathcal{B}_u$ (Section 4.3,
Eq. (26) at `main.tex:558` and `main.tex:561`) distributing the coarse face flux equally across the
$N_g$ coincident exterior fine faces and computing interior fine-face winds via a linear
interpolation operator `interpInt`. -/
@[expose]
noncomputable def windProlongation (N_g : ℕ) (Ac : ι → κ → φ → ℝ)
    (Af : ι → κ → φ → Fin N_g → ℝ) (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ)) :
    (ι → κ → φ → ℝ) →ₗ[ℝ] ((ι → κ → φ → Fin N_g → ℝ) × (ι_int → ℝ)) where
  toFun u :=
    (fun i k f g => (Ac i k f / ((N_g : ℝ) * Af i k f g)) * u i k f, interpInt u)
  map_add' u v := by ext i k f g <;> simp [mul_add]
  map_smul' c u := by ext i k f g <;> simp [mul_left_comm]

theorem windProlongation_def (N_g : ℕ) (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ)) :
    (windProlongation N_g Ac Af interpInt :
      (ι → κ → φ → ℝ) → ((ι → κ → φ → Fin N_g → ℝ) × (ι_int → ℝ))) =
      fun u =>
        (fun i k f g => (Ac i k f / ((N_g : ℝ) * Af i k f g)) * u i k f, interpInt u) := rfl

@[simp]
theorem windProlongation_apply (N_g : ℕ) (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ)) (u : ι → κ → φ → ℝ) :
    windProlongation N_g Ac Af interpInt u =
      (fun i k f g => (Ac i k f / ((N_g : ℝ) * Af i k f g)) * u i k f, interpInt u) := rfl

/-- Exterior-face component of `windProlongation` (Eq. (26) at `main.tex:558`). -/
theorem windProlongation_fst (N_g : ℕ) (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ))
    (u : ι → κ → φ → ℝ) (i : ι) (k : κ) (f : φ) (g : Fin N_g) :
    (windProlongation N_g Ac Af interpInt u).1 i k f g =
      (Ac i k f / ((N_g : ℝ) * Af i k f g)) * u i k f := rfl

/-- Interior-face component of `windProlongation` (`main.tex:561`). -/
theorem windProlongation_snd (N_g : ℕ) (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ)) (u : ι → κ → φ → ℝ) :
    (windProlongation N_g Ac Af interpInt u).2 = interpInt u := rfl

/-- `windRestriction` depends solely on fine-mesh values on exterior faces coinciding with
coarse faces (Section 4.3, lines 553 and 566). -/
theorem windRestriction_indep_interior {N_g : ℕ}
    (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (uExt : ι → κ → φ → Fin N_g → ℝ) (uInt₁ uInt₂ : ι_int → ℝ) :
    windRestriction Ac Af (uExt, uInt₁) = windRestriction Ac Af (uExt, uInt₂) := rfl

/-- Face-flux conservation of `windRestriction` on coarse face `(i, k, f)` (Section 4.3,
line 539 and Eq. (25)). -/
theorem windRestriction_flux_conservation {N_g : ℕ}
    {Ac : ι → κ → φ → ℝ} (Af : ι → κ → φ → Fin N_g → ℝ)
    (uHat : (ι → κ → φ → Fin N_g → ℝ) × (ι_int → ℝ))
    {i : ι} {k : κ} {f : φ} (hAc : Ac i k f ≠ 0) :
    windRestriction Ac Af uHat i k f * Ac i k f =
      ∑ g : Fin N_g, uHat.1 i k f g * Af i k f g := by
  simp only [windRestriction_apply]
  field_simp [hAc]

/-- Exterior face-flux conservation of `windProlongation` on coarse face `(i, k, f)` (Section 4.3,
Eq. (26) at `main.tex:558`). -/
theorem windProlongation_ext_flux_conservation {N_g : ℕ} (hNg : 0 < N_g)
    (Ac : ι → κ → φ → ℝ) {Af : ι → κ → φ → Fin N_g → ℝ}
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ))
    (u : ι → κ → φ → ℝ) {i : ι} {k : κ} {f : φ}
    (hAf : ∀ g : Fin N_g, Af i k f g ≠ 0) :
    ∑ g : Fin N_g, (windProlongation N_g Ac Af interpInt u).1 i k f g * Af i k f g =
      u i k f * Ac i k f := by
  have hNg_ne : (N_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNg)
  have hterm : ∀ g : Fin N_g,
      (windProlongation N_g Ac Af interpInt u).1 i k f g * Af i k f g =
        (u i k f * Ac i k f) / (N_g : ℝ) := by
    intro g
    have hAfg := hAf g
    simp only [windProlongation_fst]
    field_simp [hAfg]
  rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hNg_ne]

/-- Property 1 for the wind field (Section 4.3, line 566): `windRestriction` is a left inverse to
`windProlongation` for any interior interpolation operator `interpInt` when `0 < N_g` and face
areas are nonzero. -/
theorem windRestriction_prolongation {N_g : ℕ} (hNg : 0 < N_g)
    {Ac : ι → κ → φ → ℝ} {Af : ι → κ → φ → Fin N_g → ℝ}
    (hAc : ∀ i k f, Ac i k f ≠ 0) (hAf : ∀ i k f g, Af i k f g ≠ 0)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ)) (u : ι → κ → φ → ℝ) :
    windRestriction Ac Af (windProlongation N_g Ac Af interpInt u) = u := by
  ext i k f
  have hAcikf := hAc i k f
  simp only [windRestriction_apply]
  rw [windProlongation_ext_flux_conservation hNg Ac interpInt u (hAf i k f)]
  field_simp [hAcikf]

/-- Requirement 2 (Section 4.3, line 565): `windRestriction` maps the zero fine wind field to
zero. -/
theorem windRestriction_zero {N_g : ℕ} (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ) :
    windRestriction (ι_int := ι_int) Ac Af 0 = 0 :=
  map_zero _

/-- Requirement 2 (Section 4.3, line 565): `windProlongation` maps the zero coarse wind field to
zero. -/
theorem windProlongation_zero (N_g : ℕ) (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ)) :
    windProlongation N_g Ac Af interpInt 0 = 0 :=
  map_zero _

/-- Dependent-subdivision flux-conserving wind prolongation operator $\mathcal{B}_u$ (Section 4.3,
`main.tex:544` and Eq. (26) at `main.tex:558–561`), allowing each coarse face `(i, k, f)` to have
its own exterior sub-face count `N_g i k f`. -/
@[expose]
noncomputable def windProlongationDep (N_g : ι → κ → φ → ℕ) {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_int i k → ℝ)) :
    (ι → κ → φ → ℝ) →ₗ[ℝ]
      (((i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ) ×
        ((i : ι) → (k : κ) → ι_int i k → ℝ)) where
  toFun u :=
    (fun i k f g => (Ac i k f / ((N_g i k f : ℝ) * Af i k f g)) * u i k f, interpInt u)
  map_add' u v := Prod.ext (by ext i k f g; simp [mul_add]) (map_add interpInt u v)
  map_smul' c u := Prod.ext (by ext i k f g; simp [mul_left_comm]) (map_smul interpInt c u)

theorem windProlongationDep_def (N_g : ι → κ → φ → ℕ) {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_int i k → ℝ)) :
    (windProlongationDep N_g Ac Af interpInt :
      (ι → κ → φ → ℝ) →
        (((i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ) ×
          ((i : ι) → (k : κ) → ι_int i k → ℝ))) =
      fun u =>
        (fun i k f g => (Ac i k f / ((N_g i k f : ℝ) * Af i k f g)) * u i k f, interpInt u) := rfl

@[simp]
theorem windProlongationDep_apply (N_g : ι → κ → φ → ℕ) {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_int i k → ℝ))
    (u : ι → κ → φ → ℝ) :
    windProlongationDep N_g Ac Af interpInt u =
      (fun i k f g => (Ac i k f / ((N_g i k f : ℝ) * Af i k f g)) * u i k f, interpInt u) := rfl

/-- Exterior-face component of `windProlongationDep` (Eq. (26) at `main.tex:558`). -/
theorem windProlongationDep_fst (N_g : ι → κ → φ → ℕ) {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_int i k → ℝ))
    (u : ι → κ → φ → ℝ) (i : ι) (k : κ) (f : φ) (g : Fin (N_g i k f)) :
    (windProlongationDep N_g Ac Af interpInt u).1 i k f g =
      (Ac i k f / ((N_g i k f : ℝ) * Af i k f g)) * u i k f := rfl

/-- Interior-face component of `windProlongationDep` (`main.tex:561`). -/
theorem windProlongationDep_snd (N_g : ι → κ → φ → ℕ) {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_int i k → ℝ))
    (u : ι → κ → φ → ℝ) :
    (windProlongationDep N_g Ac Af interpInt u).2 = interpInt u := rfl

/-- Exterior face-flux conservation of `windProlongationDep` on coarse face `(i, k, f)`
(Section 4.3, `main.tex:544` and Eq. (26)). -/
theorem windProlongationDep_ext_flux_conservation {N_g : ι → κ → φ → ℕ}
    {ι_int : ι → κ → Type*} (Ac : ι → κ → φ → ℝ)
    {Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ}
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_int i k → ℝ))
    (u : ι → κ → φ → ℝ) {i : ι} {k : κ} {f : φ}
    (hNg : 0 < N_g i k f) (hAf : ∀ g : Fin (N_g i k f), Af i k f g ≠ 0) :
    ∑ g : Fin (N_g i k f),
      (windProlongationDep N_g Ac Af interpInt u).1 i k f g * Af i k f g =
      u i k f * Ac i k f := by
  have hNg_ne : (N_g i k f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNg)
  have hterm : ∀ g : Fin (N_g i k f),
      (windProlongationDep N_g Ac Af interpInt u).1 i k f g * Af i k f g =
        (u i k f * Ac i k f) / (N_g i k f : ℝ) := by
    intro g
    have hAfg := hAf g
    simp only [windProlongationDep_fst]
    field_simp [hAfg]
  rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hNg_ne]

/-- Requirement 2 (Section 4.3, line 565): `windProlongationDep` maps zero to zero. -/
theorem windProlongationDep_zero (N_g : ι → κ → φ → ℕ) {ι_int : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : (i : ι) → (k : κ) → (f : φ) → Fin (N_g i k f) → ℝ)
    (interpInt : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_int i k → ℝ)) :
    windProlongationDep N_g Ac Af interpInt 0 = 0 :=
  map_zero _

/-- When `N_g` is uniform across all coarse faces, the exterior component of `windProlongationDep`
agrees with `windProlongation`. -/
theorem windProlongationDep_eq_windProlongation_of_const {N_g : ℕ}
    {ι_intDep : ι → κ → Type*}
    (Ac : ι → κ → φ → ℝ) (Af : ι → κ → φ → Fin N_g → ℝ)
    (interpIntDep : (ι → κ → φ → ℝ) →ₗ[ℝ] ((i : ι) → (k : κ) → ι_intDep i k → ℝ))
    (interpIntFlat : (ι → κ → φ → ℝ) →ₗ[ℝ] (ι_int → ℝ))
    (u : ι → κ → φ → ℝ) (i : ι) (k : κ) (f : φ) (g : Fin N_g) :
    (windProlongationDep (fun _ _ _ => N_g) Ac Af interpIntDep u).1 i k f g =
      (windProlongation N_g Ac Af interpIntFlat u).1 i k f g := rfl

/-- Interior-face linear interpolation between opposite coarse faces `(0, 2)` and `(1, 3)`
(Section 4.3, line 561). -/
@[expose]
noncomputable def quadCellInteriorWindInterp :
    (ι → κ → Fin 4 → ℝ) →ₗ[ℝ] (ι → κ → Fin 4 → ℝ) where
  toFun u i k l := if (l : ℕ) % 2 = 0 then ((1 : ℝ) / 2) * (u i k 0 + u i k 2)
    else ((1 : ℝ) / 2) * (u i k 1 + u i k 3)
  map_add' u v := by ext i k l; by_cases h : (l : ℕ) % 2 = 0 <;> simp [h] <;> ring
  map_smul' c u := by ext i k l; by_cases h : (l : ℕ) % 2 = 0 <;> simp [h] <;> ring

theorem quadCellInteriorWindInterp_def :
    (quadCellInteriorWindInterp (ι := ι) (κ := κ) :
      (ι → κ → Fin 4 → ℝ) → (ι → κ → Fin 4 → ℝ)) =
      fun (u : ι → κ → Fin 4 → ℝ) i k (l : Fin 4) =>
        if (l : ℕ) % 2 = 0 then ((1 : ℝ) / 2) * (u i k 0 + u i k 2)
        else ((1 : ℝ) / 2) * (u i k 1 + u i k 3) := rfl

@[simp]
theorem quadCellInteriorWindInterp_apply (u : ι → κ → Fin 4 → ℝ) (i : ι) (k : κ) (l : Fin 4) :
    quadCellInteriorWindInterp u i k l =
      if (l : ℕ) % 2 = 0 then (2 : ℝ)⁻¹ * (u i k 0 + u i k 2)
      else (2 : ℝ)⁻¹ * (u i k 1 + u i k 3) := by simp [quadCellInteriorWindInterp_def]

/-- Reversibility and constant horizontal wind `(u_x, u_y)` reproduction on a `2 × 2`-subdivided
quadrilateral cell (`Ac = 1`, `Af = 1 / 2`) using `quadCellInteriorWindInterp` (Section 4.3). -/
theorem windProlongation_quad_const_wind (u_x u_y : ℝ) :
    let Ac : ι → κ → Fin 4 → ℝ := fun _ _ _ => 1
    let Af : ι → κ → Fin 4 → Fin 2 → ℝ := fun _ _ _ _ => 1 / 2
    let interpInt : (ι → κ → Fin 4 → ℝ) →ₗ[ℝ] ((ι × κ × Fin 4) → ℝ) := LinearMap.pi fun p =>
      (LinearMap.proj p.2.2).comp ((LinearMap.proj p.2.1).comp
        ((LinearMap.proj p.1).comp quadCellInteriorWindInterp))
    let u : ι → κ → Fin 4 → ℝ := fun _ _ f => if (f : ℕ) % 2 = 0 then u_x else u_y
    windRestriction Ac Af (windProlongation 2 Ac Af interpInt u) = u ∧
      (∀ i k f g, (windProlongation 2 Ac Af interpInt u).1 i k f g = u i k f) ∧
      (∀ i k l, (windProlongation 2 Ac Af interpInt u).2 (i, k, l) = u i k l) := by
  intro Ac Af interpInt u
  refine ⟨windRestriction_prolongation (by norm_num) (fun _ _ _ => by norm_num [Ac])
      (fun _ _ _ _ => by norm_num [Af]) interpInt u,
    fun i k f g => by simp only [windProlongation_fst, Ac, Af]; norm_num, fun i k l => ?_⟩
  change quadCellInteriorWindInterp u i k l = u i k l
  by_cases h : (l : ℕ) % 2 = 0 <;> simp [u, h] <;> ring

end WindMapping

end Papers.arxiv_2310_01255
