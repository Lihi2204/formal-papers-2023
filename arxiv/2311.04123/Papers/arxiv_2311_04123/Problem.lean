module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo,
"Characterization of Singular Arcs in Spacecraft Trajectory Optimization", arXiv:2311.04123
(2023-11-07), https://arxiv.org/abs/2311.04123. Original paper copyright (c) 2023 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Low-Thrust Two-Body Optimal Control Problem, Singular Arcs, and Costate Lemmas

Formalization of the low-thrust two-body optimal control formulation, spherical thrust
parameterization, Pontryagin Hamiltonian, switching function, bang-bang control structure, planar
embedding, and singular-arc costate lemmas on
`EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Parameters & thrust geometry**: `SpacecraftParams`,
  `SpacecraftParams.unit`, `thrustDir3D`, `norm_thrustDir3D`,
  `exists_thrustDir3D_eq_of_norm_eq_one`, `embed2Dto3D`,
  `thrustDir2D`, `norm_thrustDir2D`,
  `exists_thrustDir2D_eq_of_norm_eq_one`, `meyerCost`,
  `IsAdmissibleControl3D`, `IsAdmissibleControl2D`.
- **State & costate ODEs**: `twoBodyDrift3D`, `twoBodyControlField3D`,
  `IsTwoBodyStateSol3D`, `isTwoBodyStateSol3D_iff_coords`,
  `isTwoBodyStateSol3D_iff_vectorial`, `IsTwoBodyCostateSol3D`,
  `IsTwoBodyStateSol2D`, `IsTwoBodyCostateSol2D`,
  `IsTwoBodyStateSol2D.to3D`, `IsTwoBodyCostateSol2D.to3D`.
- **Hamiltonian, switching & bang-bang**: `spacecraftHamiltonian3D`,
  `spacecraftHamiltonian2D`, `forall_norm_eq_one_inner_le_norm`,
  `exists_norm_eq_one_inner_eq_norm`, `sSup_inner_sphere_eq_norm`,
  `norm_eq_one_inner_eq_norm_iff`, `switchingFun`,
  `switchingFun2D`, `reducedSwitchingFun`,
  `IsHamiltonianMaximizer3D`, `IsHamiltonianMaximizer2D`,
  `bang_bang_optimal_c`, `bang_bang_optimal_c_2D`.
- **Optimal trajectories & singular extremals**: `IsFeasibleTwoBodyTrajectory3D`,
  `IsFeasibleTwoBodyTrajectory2D`, `IsPontryaginExtremal3DOn`,
  `IsPontryaginExtremal2DOn`, `IsOptimalTwoBodyTrajectory3D`,
  `IsOptimalTwoBodyTrajectory2D`, `IsSingularExtremal3DOn`,
  `IsSingularExtremal2DOn`, `IsSingularExtremal2DOn.to3D`.
- **Interval geometry, singular-arc lemmas & witnesses**:
  `interior_nonempty_of_ordConnected_nontrivial`,
  `subset_closure_interior_of_ordConnected_nontrivial`,
  `uniqueDiffOn_of_ordConnected_nontrivial`,
  `IsSingularExtremal3DOn.norm_pv_const`,
  `IsSingularExtremal3DOn.pv_ne_zero`,
  `IsSingularExtremal3DOn.thrustDir_eq_normalize_pv`,
  `IsSingularExtremal2DOn.pv_ne_zero`,
  `IsSingularExtremal2DOn.thrustDir_eq_normalize_pv`,
  `IsSingularExtremal3DOn.inner_pv_pr_eq_zero`,
  `IsSingularExtremal3DOn.hasDerivAt_norm_pv`,
  `IsSingularExtremal2DOn.inner_pv_pr_eq_zero`,
  `IsSingularExtremal2DOn.hasDerivAt_norm_pv`,
  `singularExtremal2D_circular_witness`,
  `singularExtremal3D_circular_witness`,
  `optimalTwoBodyTrajectory2D_circular_witness`,
  `optimalTwoBodyTrajectory3D_circular_witness`,
  `not_isHamiltonianMaximizer3D_zero_of_switchingFun_pos`.

## Source correspondence

- `02_problem.tex` (`arXiv:2311.04123`):
  - Eqs. (4)–(15): `IsTwoBodyStateSol3D`, `isTwoBodyStateSol3D_iff_coords`.
  - Eqs. (19)–(35): `twoBodyDrift3D`, `twoBodyControlField3D`,
    `isTwoBodyStateSol3D_iff_vectorial`.
  - Eqs. (38)–(42): `thrustDir3D`, `norm_thrustDir3D`, `exists_thrustDir3D_eq_of_norm_eq_one`.
  - Eqs. (46)–(62): `meyerCost`,
    `IsAdmissibleControl3D`, `IsFeasibleTwoBodyTrajectory3D`, `IsOptimalTwoBodyTrajectory3D`,
    `IsOptimalTwoBodyTrajectory3D.meyerCost_le_iff_mass_ge`.
  - Eqs. (65)–(96):
    `spacecraftHamiltonian3D`, `switchingFun`, `reducedSwitchingFun`, `IsHamiltonianMaximizer3D`,
    `bang_bang_optimal_c`, `sSup_inner_sphere_eq_norm`.
  - Eqs. (101)–(106): `IsTwoBodyCostateSol3D`,
    `IsHamiltonianMaximizer3D.c_mul_inner_pv_n_eq`.
  - `\label{lemma1}` (lines 108–114): `IsSingularExtremal3DOn.pv_ne_zero`,
    `IsSingularExtremal3DOn.thrustDir_eq_normalize_pv` (and planar versions).
- `03_strategy.tex` (`arXiv:2311.04123`):
  - `\label{lemma2}` (lines 35–54): `IsSingularExtremal3DOn.inner_pv_pr_eq_zero`,
    `IsSingularExtremal3DOn.hasDerivAt_norm_pv` (and planar versions).

## Formalization Notes

- In `02_problem.tex` lines 24–29 (`\mathbf{f}(\mathbf{x})`),
  the position-velocity block prints `\mathbf{0}` instead of `\mathbf{v}`, contradicting
  Eqs. (4)–(8) and Eq. (65). Here `twoBodyDrift3D` uses `(v, -(mu / ‖r‖ ^ 3) • r, 0)`.
- In `02_problem.tex` Eq. (90), singular throttle is written `c^* \in (0, 1)`, whereas Pontryagin
  maximality at `S = 0` allows `c^* \in [0, 1]` (used in Section 3 boundary cases).
- Between Eq. (76) and Eq. (96), `T_{\mathrm{max}} > 0` is dropped; `switchingFun` and
  `reducedSwitchingFun` are linked via `switchingFun_eq_Tmax_mul_reducedSwitchingFun`.
-/

@[expose] public section

namespace Papers.arxiv_2311_04123

open scoped InnerProductSpace

/-! ### Physical parameters, spherical thrust direction & planar embedding -/

/-- Physical parameters of a low-thrust spacecraft in a two-body gravitational field:
gravitational parameter `mu`, maximum thrust `Tmax`, specific impulse `Isp`, and sea-level
gravitational acceleration `g0`, all strictly positive. -/
@[ext] structure SpacecraftParams where
  /-- Gravitational parameter `μ > 0` of the primary body. -/
  mu : ℝ
  /-- Constant maximum thrust `T_max > 0` of the engine. -/
  Tmax : ℝ
  /-- Specific impulse `I_sp > 0` of the engine. -/
  Isp : ℝ
  /-- Sea-level gravitational acceleration `g₀ > 0`. -/
  g0 : ℝ
  /-- Positivity of `mu`. -/
  mu_pos : 0 < mu
  /-- Positivity of `Tmax`. -/
  Tmax_pos : 0 < Tmax
  /-- Positivity of `Isp`. -/
  Isp_pos : 0 < Isp
  /-- Positivity of `g0`. -/
  g0_pos : 0 < g0

/-- Canonical unit-normalized spacecraft parameters `(1, 1, 1, 1)`. -/
def SpacecraftParams.unit : SpacecraftParams :=
  ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩

@[simp, grind =] lemma SpacecraftParams.unit_mu : SpacecraftParams.unit.mu = 1 := rfl
@[simp, grind =] lemma SpacecraftParams.unit_Tmax : SpacecraftParams.unit.Tmax = 1 := rfl
@[simp, grind =] lemma SpacecraftParams.unit_Isp : SpacecraftParams.unit.Isp = 1 := rfl
@[simp, grind =] lemma SpacecraftParams.unit_g0 : SpacecraftParams.unit.g0 = 1 := rfl

/-- Canonical inhabited instance for `SpacecraftParams` via `SpacecraftParams.unit`. -/
instance : Inhabited SpacecraftParams := ⟨SpacecraftParams.unit⟩

namespace SpacecraftParams
/-- Nonvanishing of `P.mu`. -/
lemma mu_ne_zero (P : SpacecraftParams) : P.mu ≠ 0 := P.mu_pos.ne'
/-- Nonvanishing of `P.Tmax`. -/
lemma Tmax_ne_zero (P : SpacecraftParams) : P.Tmax ≠ 0 := P.Tmax_pos.ne'
/-- Nonvanishing of `P.Isp`. -/
lemma Isp_ne_zero (P : SpacecraftParams) : P.Isp ≠ 0 := P.Isp_pos.ne'
/-- Nonvanishing of `P.g0`. -/
lemma g0_ne_zero (P : SpacecraftParams) : P.g0 ≠ 0 := P.g0_pos.ne'
/-- Strict positivity of `P.Isp * P.g0`. -/
lemma isp_mul_g0_pos (P : SpacecraftParams) : 0 < P.Isp * P.g0 := mul_pos P.Isp_pos P.g0_pos
/-- Nonvanishing of `P.Isp * P.g0`. -/
lemma isp_mul_g0_ne_zero (P : SpacecraftParams) : P.Isp * P.g0 ≠ 0 := P.isp_mul_g0_pos.ne'
end SpacecraftParams

/-- Spherical parameterization `[cos δ cos γ, cos δ sin γ, sin δ]ᵀ` of the 3D thrust vector. -/
noncomputable def thrustDir3D (δ γ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos δ * Real.cos γ, Real.cos δ * Real.sin γ, Real.sin δ]

/-- Definitional characterization of `thrustDir3D`. -/
lemma thrustDir3D_def (δ γ : ℝ) :
    thrustDir3D δ γ =
      WithLp.toLp 2 ![Real.cos δ * Real.cos γ, Real.cos δ * Real.sin γ, Real.sin δ] := rfl

@[simp, grind =]
lemma thrustDir3D_apply_zero (δ γ : ℝ) : thrustDir3D δ γ 0 = Real.cos δ * Real.cos γ := rfl
@[simp, grind =]
lemma thrustDir3D_apply_one (δ γ : ℝ) : thrustDir3D δ γ 1 = Real.cos δ * Real.sin γ := rfl
@[simp, grind =]
lemma thrustDir3D_apply_two (δ γ : ℝ) : thrustDir3D δ γ 2 = Real.sin δ := rfl

/-- Every spherical thrust direction vector has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_thrustDir3D (δ γ : ℝ) : ‖thrustDir3D δ γ‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : (∑ i : Fin 3, ‖thrustDir3D δ γ i‖ ^ 2) = 1 := by
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, thrustDir3D_apply_zero, thrustDir3D_apply_one,
      thrustDir3D_apply_two]
    calc (Real.cos δ * Real.cos γ) ^ 2 + (Real.cos δ * Real.sin γ) ^ 2 + Real.sin δ ^ 2
        = Real.cos δ ^ 2 * (Real.cos γ ^ 2 + Real.sin γ ^ 2) + Real.sin δ ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq]
  rw [hsum, Real.sqrt_one]

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ γ : ℝ, Real.cos γ = a ∧ Real.sin γ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb_sq : 1 - a ^ 2 = b ^ 2 := by linarith
  by_cases hb : 0 ≤ b
  · exact ⟨Real.arccos a, Real.cos_arccos ha1 ha2, by rw [Real.sin_arccos, hb_sq, Real.sqrt_sq hb]⟩
  · exact ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2], by
      rw [Real.sin_neg, Real.sin_arccos, hb_sq, Real.sqrt_sq_eq_abs,
        abs_of_neg (not_le.mp hb), neg_neg]⟩

/-- Every unit vector in `EuclideanSpace ℝ (Fin 3)` admits spherical thrust angles `(δ, γ)`. -/
theorem exists_thrustDir3D_eq_of_norm_eq_one {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ∃ δ γ : ℝ, thrustDir3D δ γ = n := by
  have hsq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  let δ := Real.arcsin (n 2)
  have hsinδ : Real.sin δ = n 2 := Real.sin_arcsin
    (by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)])
    (by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)])
  have hcosδ : Real.cos δ = √(1 - n 2 ^ 2) := Real.cos_arcsin (n 2)
  have hρ_nonneg : 0 ≤ 1 - n 2 ^ 2 := by linarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  by_cases hρ : 1 - n 2 ^ 2 = 0
  · refine ⟨δ, 0, ?_⟩
    ext i; fin_cases i <;> simp [hcosδ, hρ, hsinδ] <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  · have hρ_pos : 0 < √(1 - n 2 ^ 2) := Real.sqrt_pos.mpr (lt_of_le_of_ne hρ_nonneg (Ne.symm hρ))
    have hunit : (n 0 / √(1 - n 2 ^ 2)) ^ 2 + (n 1 / √(1 - n 2 ^ 2)) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hρ_nonneg]
      have hsub : n 0 ^ 2 + n 1 ^ 2 = 1 - n 2 ^ 2 := by linarith
      rw [hsub, div_self hρ]
    obtain ⟨γ, hcosγ, hsinγ⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hunit
    refine ⟨δ, γ, ?_⟩; ext i; fin_cases i
    · simp [hcosδ, hcosγ, mul_div_cancel₀ _ hρ_pos.ne']
    · simp [hcosδ, hsinγ, mul_div_cancel₀ _ hρ_pos.ne']
    · simp [hsinδ]

/-- Isometric embedding `ℝ² →ₗᵢ[ℝ] ℝ³` sending `[x, y]ᵀ ↦ [x, y, 0]ᵀ`. -/
def embed2Dto3D : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  norm_map' v := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1; rw [Fin.sum_univ_three, Fin.sum_univ_two]
    change ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2; simp

/-- Explicit coordinate formula for `embed2Dto3D`. -/
lemma embed2Dto3D_apply (v : EuclideanSpace ℝ (Fin 2)) :
    embed2Dto3D v = WithLp.toLp 2 ![v 0, v 1, 0] := rfl
@[simp, grind =]
lemma embed2Dto3D_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : embed2Dto3D v 0 = v 0 := rfl
@[simp, grind =]
lemma embed2Dto3D_apply_one (v : EuclideanSpace ℝ (Fin 2)) : embed2Dto3D v 1 = v 1 := rfl
@[simp, grind =]
lemma embed2Dto3D_apply_two (v : EuclideanSpace ℝ (Fin 2)) : embed2Dto3D v 2 = 0 := rfl
@[grind =]
lemma norm_embed2Dto3D (v : EuclideanSpace ℝ (Fin 2)) : ‖embed2Dto3D v‖ = ‖v‖ :=
  embed2Dto3D.norm_map v
@[grind =]
lemma inner_embed2Dto3D (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪embed2Dto3D u, embed2Dto3D v⟫_ℝ = ⟪u, v⟫_ℝ := embed2Dto3D.inner_map_map u v
/-- Injectivity of `embed2Dto3D`. -/
lemma embed2Dto3D_injective : Function.Injective embed2Dto3D := embed2Dto3D.injective
/-- Derivative preservation along `embed2Dto3D`. -/
lemma hasDerivAt_embed2Dto3D {f : ℝ → EuclideanSpace ℝ (Fin 2)} {f' : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ embed2Dto3D (f s)) (embed2Dto3D f') t :=
  embed2Dto3D.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

/-- Planar unit thrust direction `[cos γ, sin γ]ᵀ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def thrustDir2D (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos γ, Real.sin γ]

/-- Definitional characterization of `thrustDir2D`. -/
lemma thrustDir2D_def (γ : ℝ) : thrustDir2D γ = WithLp.toLp 2 ![Real.cos γ, Real.sin γ] := rfl
@[simp, grind =] lemma thrustDir2D_apply_zero (γ : ℝ) : thrustDir2D γ 0 = Real.cos γ := rfl
@[simp, grind =] lemma thrustDir2D_apply_one (γ : ℝ) : thrustDir2D γ 1 = Real.sin γ := rfl

/-- The planar thrust direction embeds as `thrustDir3D 0 γ`. -/
@[simp, grind =]
theorem embed2Dto3D_thrustDir2D (γ : ℝ) : embed2Dto3D (thrustDir2D γ) = thrustDir3D 0 γ := by
  ext i; fin_cases i <;> simp

/-- Every planar thrust direction vector has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_thrustDir2D (γ : ℝ) : ‖thrustDir2D γ‖ = 1 := by
  rw [← norm_embed2Dto3D, embed2Dto3D_thrustDir2D, norm_thrustDir3D]

/-- Every unit vector in `EuclideanSpace ℝ (Fin 2)` admits a thrust angle `γ`. -/
theorem exists_thrustDir2D_eq_of_norm_eq_one {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    ∃ γ : ℝ, thrustDir2D γ = n := by
  have hsq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  obtain ⟨γ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hsq
  refine ⟨γ, ?_⟩; ext i; fin_cases i <;> simp [hcos, hsin]

/-- Fuel-minimization Meyer cost `J = -m(t_f)`. -/
def meyerCost (m : ℝ → ℝ) (tf : ℝ) : ℝ := -m tf
/-- Definitional equality for `meyerCost`. -/
lemma meyerCost_def : meyerCost = fun m tf ↦ -m tf := rfl
@[simp, grind =] lemma meyerCost_apply (m : ℝ → ℝ) (tf : ℝ) : meyerCost m tf = -m tf := rfl

/-- Admissibility of 3D controls `(c, n)` on `I`: `c t ∈ [0, 1]` and `‖n t‖ = 1`. -/
def IsAdmissibleControl3D (c : ℝ → ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (0 ≤ c t ∧ c t ≤ 1) ∧ ‖n t‖ = 1
@[simp, grind =]
lemma isAdmissibleControl3D_iff {c : ℝ → ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    IsAdmissibleControl3D c n I ↔ ∀ t ∈ I, (0 ≤ c t ∧ c t ≤ 1) ∧ ‖n t‖ = 1 := Iff.rfl

/-- Admissibility of planar controls `(c, n)` on `I`: `c t ∈ [0, 1]` and `‖n t‖ = 1`. -/
def IsAdmissibleControl2D (c : ℝ → ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (0 ≤ c t ∧ c t ≤ 1) ∧ ‖n t‖ = 1
@[simp, grind =]
lemma isAdmissibleControl2D_iff {c : ℝ → ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} :
    IsAdmissibleControl2D c n I ↔ ∀ t ∈ I, (0 ≤ c t ∧ c t ≤ 1) ∧ ‖n t‖ = 1 := Iff.rfl

/-- Planar admissible controls lift to 3D admissible controls via `embed2Dto3D`. -/
theorem IsAdmissibleControl2D.to3D {c : ℝ → ℝ} {n : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsAdmissibleControl2D c n I) :
    IsAdmissibleControl3D c (fun t ↦ embed2Dto3D (n t)) I := fun t ht ↦ by
  simpa only [norm_embed2Dto3D] using h t ht

/-! ### Two-body state and costate differential equations -/

private lemma hasDerivAt_euclidean_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t :=
  ⟨fun hf i ↦ (PiLp.hasFDerivAt_apply 2 (f t) i).comp_hasDerivAt t hf, fun h ↦ by
    convert (PiLp.hasFDerivAt_toLp 2 (WithLp.ofLp (f t))).comp_hasDerivAt t
      (hasDerivAt_pi.mpr h) <;> rfl⟩

section Dynamics

variable {P : SpacecraftParams} {m c pm : ℝ → ℝ} {I : Set ℝ}

/-- Gravitational two-body drift vector field `(v, -μ r / ‖r‖³, 0)`. -/
noncomputable def twoBodyDrift3D (P : SpacecraftParams) (r v : EuclideanSpace ℝ (Fin 3))
    (_m : ℝ) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ :=
  (v, -(P.mu / ‖r‖ ^ 3) • r, 0)
/-- Definitional characterization of `twoBodyDrift3D`. -/
lemma twoBodyDrift3D_def (r v : EuclideanSpace ℝ (Fin 3)) (m₀ : ℝ) :
    twoBodyDrift3D P r v m₀ = (v, -(P.mu / ‖r‖ ^ 3) • r, 0) := rfl

/-- Low-thrust control vector field `(0, (T_max / m) c n, -T_max c / (I_sp g₀))`. -/
noncomputable def twoBodyControlField3D (P : SpacecraftParams) (_r _v : EuclideanSpace ℝ (Fin 3))
    (m₀ c₀ : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ :=
  (0, (P.Tmax / m₀ * c₀) • n, -(P.Tmax / (P.Isp * P.g0)) * c₀)
/-- Definitional characterization of `twoBodyControlField3D`. -/
lemma twoBodyControlField3D_def (r v : EuclideanSpace ℝ (Fin 3)) (m₀ c₀ : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) :
    twoBodyControlField3D P r v m₀ c₀ n =
      (0, (P.Tmax / m₀ * c₀) • n, -(P.Tmax / (P.Isp * P.g0)) * c₀) := rfl

/-- Solution predicate for the 3D two-body state ODEs on `I` with `r t ≠ 0` and `0 < m t`. -/
def IsTwoBodyStateSol3D (P : SpacecraftParams) (r v : ℝ → EuclideanSpace ℝ (Fin 3))
    (m c : ℝ → ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, r t ≠ 0 ∧ 0 < m t ∧ HasDerivAt r (v t) t ∧
    HasDerivAt v (-(P.mu / ‖r t‖ ^ 3) • r t + (P.Tmax / m t * c t) • n t) t ∧
    HasDerivAt m (-(P.Tmax / (P.Isp * P.g0)) * c t) t

@[simp, grind =]
lemma isTwoBodyStateSol3D_iff {r v n : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsTwoBodyStateSol3D P r v m c n I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ 0 < m t ∧ HasDerivAt r (v t) t ∧
        HasDerivAt v (-(P.mu / ‖r t‖ ^ 3) • r t + (P.Tmax / m t * c t) • n t) t ∧
        HasDerivAt m (-(P.Tmax / (P.Isp * P.g0)) * c t) t := Iff.rfl

/-- Equivalence between `IsTwoBodyStateSol3D` and the componentwise Cartesian ODEs with spherical
thrust angles `(δ, γ)`. -/
theorem isTwoBodyStateSol3D_iff_coords {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {δ γ : ℝ → ℝ} :
    IsTwoBodyStateSol3D P r v m c (fun t ↦ thrustDir3D (δ t) (γ t)) I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ 0 < m t ∧
        HasDerivAt (fun s ↦ r s 0) (v t 0) t ∧ HasDerivAt (fun s ↦ r s 1) (v t 1) t ∧
        HasDerivAt (fun s ↦ r s 2) (v t 2) t ∧
        HasDerivAt (fun s ↦ v s 0) (-(P.mu / ‖r t‖ ^ 3) * r t 0 +
          P.Tmax / m t * c t * (Real.cos (δ t) * Real.cos (γ t))) t ∧
        HasDerivAt (fun s ↦ v s 1) (-(P.mu / ‖r t‖ ^ 3) * r t 1 +
          P.Tmax / m t * c t * (Real.cos (δ t) * Real.sin (γ t))) t ∧
        HasDerivAt (fun s ↦ v s 2) (-(P.mu / ‖r t‖ ^ 3) * r t 2 +
          P.Tmax / m t * c t * Real.sin (δ t)) t ∧
        HasDerivAt m (-(P.Tmax / (P.Isp * P.g0)) * c t) t := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [hasDerivAt_euclidean_iff, hasDerivAt_euclidean_iff, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_one]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, thrustDir3D_apply_zero, thrustDir3D_apply_one,
    thrustDir3D_apply_two]
  tauto

/-- Equivalence between `IsTwoBodyStateSol3D` and the vectorial ODE `x' = f(x) + g(x, u)`. -/
theorem isTwoBodyStateSol3D_iff_vectorial {r v n : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsTwoBodyStateSol3D P r v m c n I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ 0 < m t ∧
        HasDerivAt (fun s ↦ (r s, v s, m s))
          (twoBodyDrift3D P (r t) (v t) (m t) +
            twoBodyControlField3D P (r t) (v t) (m t) (c t) (n t)) t := by
  refine forall₂_congr fun t _ ↦ ?_
  simp only [twoBodyDrift3D_def, twoBodyControlField3D_def, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨fun ⟨hr, hm, hdr, hdv, hdm⟩ ↦ ⟨hr, hm, hdr.prodMk (hdv.prodMk hdm)⟩, fun ⟨hr, hm, hd⟩ ↦
    ⟨hr, hm, ?_, ?_, ?_⟩⟩
  · exact (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3) × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  · exact (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3) × ℝ)).hasFDerivAt.comp_hasDerivAt t hd)
  · exact (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3) × ℝ)).hasFDerivAt.comp_hasDerivAt t hd)

/-- Solution predicate for the 3D Pontryagin costate ODEs and nontriviality condition. -/
def IsTwoBodyCostateSol3D (P : SpacecraftParams) (r : ℝ → EuclideanSpace ℝ (Fin 3))
    (m c : ℝ → ℝ) (pr pv : ℝ → EuclideanSpace ℝ (Fin 3)) (pm : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt pr (-(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t +
    (P.mu / ‖r t‖ ^ 3) • pv t) t ∧ HasDerivAt pv (-pr t) t ∧
    HasDerivAt pm (c t * ‖pv t‖ * P.Tmax / m t ^ 2) t ∧ (pr t, pv t, pm t) ≠ 0

@[simp, grind =]
lemma isTwoBodyCostateSol3D_iff {r pr pv : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsTwoBodyCostateSol3D P r m c pr pv pm I ↔
      ∀ t ∈ I, HasDerivAt pr (-(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t +
        (P.mu / ‖r t‖ ^ 3) • pv t) t ∧ HasDerivAt pv (-pr t) t ∧
        HasDerivAt pm (c t * ‖pv t‖ * P.Tmax / m t ^ 2) t ∧ (pr t, pv t, pm t) ≠ 0 := Iff.rfl

/-- Solution predicate for the planar controlled two-body state ODEs on `I`. -/
def IsTwoBodyStateSol2D (P : SpacecraftParams) (r v : ℝ → EuclideanSpace ℝ (Fin 2))
    (m c : ℝ → ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, r t ≠ 0 ∧ 0 < m t ∧ HasDerivAt r (v t) t ∧
    HasDerivAt v (-(P.mu / ‖r t‖ ^ 3) • r t + (P.Tmax / m t * c t) • n t) t ∧
    HasDerivAt m (-(P.Tmax / (P.Isp * P.g0)) * c t) t

@[simp, grind =]
lemma isTwoBodyStateSol2D_iff {r v n : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsTwoBodyStateSol2D P r v m c n I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ 0 < m t ∧ HasDerivAt r (v t) t ∧
        HasDerivAt v (-(P.mu / ‖r t‖ ^ 3) • r t + (P.Tmax / m t * c t) • n t) t ∧
        HasDerivAt m (-(P.Tmax / (P.Isp * P.g0)) * c t) t := Iff.rfl

/-- Planar two-body state solutions lift to 3D state solutions via `embed2Dto3D`. -/
theorem IsTwoBodyStateSol2D.to3D {r v n : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsTwoBodyStateSol2D P r v m c n I) :
    IsTwoBodyStateSol3D P (fun t ↦ embed2Dto3D (r t)) (fun t ↦ embed2Dto3D (v t)) m c
      (fun t ↦ embed2Dto3D (n t)) I := by
  intro t ht
  obtain ⟨hr, hm, hdr, hdv, hdm⟩ := h t ht
  refine ⟨fun h0 ↦ hr (embed2Dto3D_injective (by simpa using h0)), hm,
    hasDerivAt_embed2Dto3D hdr, ?_, hdm⟩
  simpa only [map_add, map_smul, norm_embed2Dto3D] using hasDerivAt_embed2Dto3D hdv

/-- Solution predicate for the planar Pontryagin costate ODEs and nontriviality condition on `I`. -/
def IsTwoBodyCostateSol2D (P : SpacecraftParams) (r : ℝ → EuclideanSpace ℝ (Fin 2))
    (m c : ℝ → ℝ) (pr pv : ℝ → EuclideanSpace ℝ (Fin 2)) (pm : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt pr (-(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t +
    (P.mu / ‖r t‖ ^ 3) • pv t) t ∧ HasDerivAt pv (-pr t) t ∧
    HasDerivAt pm (c t * ‖pv t‖ * P.Tmax / m t ^ 2) t ∧ (pr t, pv t, pm t) ≠ 0

@[simp, grind =]
lemma isTwoBodyCostateSol2D_iff {r pr pv : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsTwoBodyCostateSol2D P r m c pr pv pm I ↔
      ∀ t ∈ I, HasDerivAt pr (-(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t +
        (P.mu / ‖r t‖ ^ 3) • pv t) t ∧ HasDerivAt pv (-pr t) t ∧
        HasDerivAt pm (c t * ‖pv t‖ * P.Tmax / m t ^ 2) t ∧ (pr t, pv t, pm t) ≠ 0 := Iff.rfl

/-- Planar two-body costate solutions lift to 3D costate solutions via `embed2Dto3D`. -/
theorem IsTwoBodyCostateSol2D.to3D {r pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsTwoBodyCostateSol2D P r m c pr pv pm I) :
    IsTwoBodyCostateSol3D P (fun t ↦ embed2Dto3D (r t)) m c
      (fun t ↦ embed2Dto3D (pr t)) (fun t ↦ embed2Dto3D (pv t)) pm I := by
  intro t ht
  obtain ⟨hdpr, hdpv, hdpm, hnt⟩ := h t ht
  refine ⟨?_, ?_, ?_, fun hzero ↦ hnt ?_⟩
  · simpa only [map_add, map_smul, norm_embed2Dto3D, inner_embed2Dto3D] using
      hasDerivAt_embed2Dto3D hdpr
  · simpa only [map_neg] using hasDerivAt_embed2Dto3D hdpv
  · simpa only [norm_embed2Dto3D] using hdpm
  · exact Prod.ext (embed2Dto3D_injective (by simpa using congrArg Prod.fst hzero))
      (Prod.ext (embed2Dto3D_injective (by simpa using congrArg (Prod.fst ∘ Prod.snd) hzero))
        (by simpa using congrArg (Prod.snd ∘ Prod.snd) hzero))

end Dynamics

/-! ### Pontryagin Hamiltonian, switching function & bang-bang control -/

section Hamiltonian

variable {P : SpacecraftParams} {m c pm : ℝ}

/-- Pontryagin Hamiltonian for the 3D low-thrust two-body spacecraft trajectory problem. -/
noncomputable def spacecraftHamiltonian3D (P : SpacecraftParams) (r v : EuclideanSpace ℝ (Fin 3))
    (m c : ℝ) (n pr pv : EuclideanSpace ℝ (Fin 3)) (pm : ℝ) : ℝ :=
  ⟪pr, v⟫_ℝ + ⟪pv, -(P.mu / ‖r‖ ^ 3) • r + (P.Tmax / m * c) • n⟫_ℝ -
    pm * (P.Tmax / (P.Isp * P.g0)) * c

/-- Definitional characterization of `spacecraftHamiltonian3D`. -/
lemma spacecraftHamiltonian3D_def {r v n pr pv : EuclideanSpace ℝ (Fin 3)} :
    spacecraftHamiltonian3D P r v m c n pr pv pm =
      ⟪pr, v⟫_ℝ + ⟪pv, -(P.mu / ‖r‖ ^ 3) • r + (P.Tmax / m * c) • n⟫_ℝ -
        pm * (P.Tmax / (P.Isp * P.g0)) * c := rfl

/-- Decomposition of `spacecraftHamiltonian3D` into drift plus control-affine term. -/
lemma spacecraftHamiltonian3D_eq_add_control_term {r v n pr pv : EuclideanSpace ℝ (Fin 3)} :
    spacecraftHamiltonian3D P r v m c n pr pv pm =
      ⟪pr, v⟫_ℝ + ⟪pv, -(P.mu / ‖r‖ ^ 3) • r⟫_ℝ +
        (⟪pv, n⟫_ℝ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0))) * c := by
  rw [spacecraftHamiltonian3D_def, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- Pontryagin Hamiltonian for the planar low-thrust two-body spacecraft trajectory problem. -/
noncomputable def spacecraftHamiltonian2D (P : SpacecraftParams) (r v : EuclideanSpace ℝ (Fin 2))
    (m c : ℝ) (n pr pv : EuclideanSpace ℝ (Fin 2)) (pm : ℝ) : ℝ :=
  ⟪pr, v⟫_ℝ + ⟪pv, -(P.mu / ‖r‖ ^ 3) • r + (P.Tmax / m * c) • n⟫_ℝ -
    pm * (P.Tmax / (P.Isp * P.g0)) * c

/-- Definitional characterization of `spacecraftHamiltonian2D`. -/
lemma spacecraftHamiltonian2D_def {r v n pr pv : EuclideanSpace ℝ (Fin 2)} :
    spacecraftHamiltonian2D P r v m c n pr pv pm =
      ⟪pr, v⟫_ℝ + ⟪pv, -(P.mu / ‖r‖ ^ 3) • r + (P.Tmax / m * c) • n⟫_ℝ -
        pm * (P.Tmax / (P.Isp * P.g0)) * c := rfl

/-- Decomposition of `spacecraftHamiltonian2D` into drift plus control-affine term. -/
lemma spacecraftHamiltonian2D_eq_add_control_term {r v n pr pv : EuclideanSpace ℝ (Fin 2)} :
    spacecraftHamiltonian2D P r v m c n pr pv pm =
      ⟪pr, v⟫_ℝ + ⟪pv, -(P.mu / ‖r‖ ^ 3) • r⟫_ℝ +
        (⟪pv, n⟫_ℝ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0))) * c := by
  rw [spacecraftHamiltonian2D_def, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- The 3D Hamiltonian coincides with the planar Hamiltonian on embedded planar variables. -/
@[simp, grind =]
theorem spacecraftHamiltonian3D_embed2Dto3D {r v n pr pv : EuclideanSpace ℝ (Fin 2)} :
    spacecraftHamiltonian3D P (embed2Dto3D r) (embed2Dto3D v) m c (embed2Dto3D n)
      (embed2Dto3D pr) (embed2Dto3D pv) pm =
      spacecraftHamiltonian2D P r v m c n pr pv pm := by
  rw [spacecraftHamiltonian3D_eq_add_control_term, spacecraftHamiltonian2D_eq_add_control_term,
    norm_embed2Dto3D, inner_embed2Dto3D, inner_embed2Dto3D]
  congr 2; rw [← map_smul, inner_embed2Dto3D]

/-- Cauchy–Schwarz upper bound `⟪pv, n⟫_ℝ ≤ ‖pv‖` on the unit sphere `‖n‖ = 1`. -/
theorem forall_norm_eq_one_inner_le_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (pv n : E) (hn : ‖n‖ = 1) : ⟪pv, n⟫_ℝ ≤ ‖pv‖ :=
  (real_inner_le_norm pv n).trans_eq (by rw [hn, mul_one])

/-- Attainment of `‖pv‖` by `⟪pv, n⟫_ℝ` on the unit sphere of any nontrivial inner product space.
-/
theorem exists_norm_eq_one_inner_eq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (pv : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪pv, n⟫_ℝ = ‖pv‖ := by
  by_cases hpv : pv = 0
  · obtain ⟨e, he⟩ := exists_ne (0 : E)
    exact ⟨‖e‖⁻¹ • e, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr he)], by simp [hpv]⟩
  · exact ⟨‖pv‖⁻¹ • pv, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hpv)], by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpv), one_mul]⟩

/-- The supremum of `⟪pv, n⟫_ℝ` over the unit sphere `‖n‖ = 1` equals `‖pv‖`. -/
theorem sSup_inner_sphere_eq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (pv : E) :
    sSup ((fun n : E ↦ ⟪pv, n⟫_ℝ) '' {n : E | ‖n‖ = 1}) = ‖pv‖ := by
  obtain ⟨n₀, hn₀, hval⟩ := exists_norm_eq_one_inner_eq_norm pv
  refine le_antisymm (csSup_le ⟨⟪pv, n₀⟫_ℝ, n₀, hn₀, rfl⟩ ?_) (le_csSup ⟨‖pv‖, ?_⟩ ⟨n₀, hn₀, hval⟩)
  · rintro _ ⟨n, hn, rfl⟩; exact forall_norm_eq_one_inner_le_norm pv n hn
  · rintro _ ⟨n, hn, rfl⟩; exact forall_norm_eq_one_inner_le_norm pv n hn

/-- When `pv ≠ 0`, a unit vector `n` attains `⟪pv, n⟫_ℝ = ‖pv‖` iff `n = ‖pv‖⁻¹ • pv`. -/
theorem norm_eq_one_inner_eq_norm_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {pv n : E} (hpv : pv ≠ 0) (hn : ‖n‖ = 1) :
    ⟪pv, n⟫_ℝ = ‖pv‖ ↔ n = ‖pv‖⁻¹ • pv := by
  have hnorm_ne : ‖pv‖ ≠ 0 := norm_ne_zero_iff.mpr hpv
  constructor
  · intro hinner
    have hdiff_sq : ‖n - ‖pv‖⁻¹ • pv‖ ^ 2 = 0 := by
      calc ‖n - ‖pv‖⁻¹ • pv‖ ^ 2
          = ‖n‖ ^ 2 - 2 * ⟪n, ‖pv‖⁻¹ • pv⟫_ℝ + ‖‖pv‖⁻¹ • pv‖ ^ 2 := norm_sub_sq_real n _
        _ = 1 - 2 * (‖pv‖⁻¹ * ⟪pv, n⟫_ℝ) + (‖pv‖⁻¹ * ‖pv‖) ^ 2 := by
            rw [hn, one_pow, real_inner_smul_right, real_inner_comm, norm_smul, norm_inv, norm_norm]
        _ = 0 := by rw [hinner, inv_mul_cancel₀ hnorm_ne]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  · rintro rfl
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hnorm_ne, one_mul]

/-- Switching function `S = ‖p_v‖ (T_max / m) - p_m (T_max / (I_sp g₀))` in 3D. -/
noncomputable def switchingFun (P : SpacecraftParams) (m : ℝ)
    (pv : EuclideanSpace ℝ (Fin 3)) (pm : ℝ) : ℝ :=
  ‖pv‖ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0))

/-- Definitional characterization of `switchingFun`. -/
lemma switchingFun_def (pv : EuclideanSpace ℝ (Fin 3)) :
    switchingFun P m pv pm = ‖pv‖ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0)) := rfl

/-- Planar switching function `S = ‖p_v‖ (T_max / m) - p_m (T_max / (I_sp g₀))` in 2D. -/
noncomputable def switchingFun2D (P : SpacecraftParams) (m : ℝ)
    (pv : EuclideanSpace ℝ (Fin 2)) (pm : ℝ) : ℝ :=
  ‖pv‖ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0))

/-- Definitional characterization of `switchingFun2D`. -/
lemma switchingFun2D_def (pv : EuclideanSpace ℝ (Fin 2)) :
    switchingFun2D P m pv pm = ‖pv‖ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0)) := rfl

/-- Compatibility of `switchingFun` and `switchingFun2D` under `embed2Dto3D`. -/
@[simp, grind =]
lemma switchingFun_embed2Dto3D (pv : EuclideanSpace ℝ (Fin 2)) :
    switchingFun P m (embed2Dto3D pv) pm = switchingFun2D P m pv pm := by
  rw [switchingFun_def, switchingFun2D_def, norm_embed2Dto3D]

/-- Reduced switching function `‖p_v‖ / m - p_m / (I_sp g₀)` in 3D. -/
noncomputable def reducedSwitchingFun (P : SpacecraftParams) (m : ℝ)
    (pv : EuclideanSpace ℝ (Fin 3)) (pm : ℝ) : ℝ :=
  ‖pv‖ / m - pm / (P.Isp * P.g0)

/-- Definitional characterization of `reducedSwitchingFun`. -/
lemma reducedSwitchingFun_def (pv : EuclideanSpace ℝ (Fin 3)) :
    reducedSwitchingFun P m pv pm = ‖pv‖ / m - pm / (P.Isp * P.g0) := rfl

/-- Exact factorization `S = T_max * S_red`. -/
theorem switchingFun_eq_Tmax_mul_reducedSwitchingFun (pv : EuclideanSpace ℝ (Fin 3)) :
    switchingFun P m pv pm = P.Tmax * reducedSwitchingFun P m pv pm := by
  rw [switchingFun_def, reducedSwitchingFun_def]; ring

/-- Vanishing equivalence between `switchingFun` and `reducedSwitchingFun`. -/
theorem switchingFun_eq_zero_iff_reduced (pv : EuclideanSpace ℝ (Fin 3)) :
    switchingFun P m pv pm = 0 ↔ reducedSwitchingFun P m pv pm = 0 := by
  rw [switchingFun_eq_Tmax_mul_reducedSwitchingFun, mul_eq_zero, or_iff_right P.Tmax_ne_zero]

/-- Positivity equivalence between `switchingFun` and `reducedSwitchingFun`. -/
theorem switchingFun_pos_iff_reduced (pv : EuclideanSpace ℝ (Fin 3)) :
    0 < switchingFun P m pv pm ↔ 0 < reducedSwitchingFun P m pv pm := by
  rw [switchingFun_eq_Tmax_mul_reducedSwitchingFun, mul_pos_iff_of_pos_left P.Tmax_pos]

/-- Negativity equivalence between `switchingFun` and `reducedSwitchingFun`. -/
theorem switchingFun_neg_iff_reduced (pv : EuclideanSpace ℝ (Fin 3)) :
    switchingFun P m pv pm < 0 ↔ reducedSwitchingFun P m pv pm < 0 := by
  rw [switchingFun_eq_Tmax_mul_reducedSwitchingFun]
  exact ⟨fun h ↦ by nlinarith [P.Tmax_pos], fun h ↦ mul_neg_of_pos_of_neg P.Tmax_pos h⟩

/-- Pointwise Hamiltonian maximization predicate in 3D over `0 ≤ c' ≤ 1` and `‖n'‖ = 1`. -/
def IsHamiltonianMaximizer3D (P : SpacecraftParams) (r v : EuclideanSpace ℝ (Fin 3))
    (m c : ℝ) (n pr pv : EuclideanSpace ℝ (Fin 3)) (pm : ℝ) : Prop :=
  (0 ≤ c ∧ c ≤ 1) ∧ ‖n‖ = 1 ∧
    ∀ c' : ℝ, 0 ≤ c' → c' ≤ 1 → ∀ n' : EuclideanSpace ℝ (Fin 3), ‖n'‖ = 1 →
      spacecraftHamiltonian3D P r v m c' n' pr pv pm ≤
        spacecraftHamiltonian3D P r v m c n pr pv pm

@[simp, grind =]
lemma isHamiltonianMaximizer3D_iff {r v n pr pv : EuclideanSpace ℝ (Fin 3)} :
    IsHamiltonianMaximizer3D P r v m c n pr pv pm ↔ (0 ≤ c ∧ c ≤ 1) ∧ ‖n‖ = 1 ∧
      ∀ c' : ℝ, 0 ≤ c' → c' ≤ 1 → ∀ n' : EuclideanSpace ℝ (Fin 3), ‖n'‖ = 1 →
        spacecraftHamiltonian3D P r v m c' n' pr pv pm ≤
          spacecraftHamiltonian3D P r v m c n pr pv pm := Iff.rfl

/-- Pointwise Hamiltonian maximization predicate in 2D over `0 ≤ c' ≤ 1` and `‖n'‖ = 1`. -/
def IsHamiltonianMaximizer2D (P : SpacecraftParams) (r v : EuclideanSpace ℝ (Fin 2))
    (m c : ℝ) (n pr pv : EuclideanSpace ℝ (Fin 2)) (pm : ℝ) : Prop :=
  (0 ≤ c ∧ c ≤ 1) ∧ ‖n‖ = 1 ∧
    ∀ c' : ℝ, 0 ≤ c' → c' ≤ 1 → ∀ n' : EuclideanSpace ℝ (Fin 2), ‖n'‖ = 1 →
      spacecraftHamiltonian2D P r v m c' n' pr pv pm ≤
        spacecraftHamiltonian2D P r v m c n pr pv pm

@[simp, grind =]
lemma isHamiltonianMaximizer2D_iff {r v n pr pv : EuclideanSpace ℝ (Fin 2)} :
    IsHamiltonianMaximizer2D P r v m c n pr pv pm ↔ (0 ≤ c ∧ c ≤ 1) ∧ ‖n‖ = 1 ∧
      ∀ c' : ℝ, 0 ≤ c' → c' ≤ 1 → ∀ n' : EuclideanSpace ℝ (Fin 2), ‖n'‖ = 1 →
        spacecraftHamiltonian2D P r v m c' n' pr pv pm ≤
          spacecraftHamiltonian2D P r v m c n pr pv pm := Iff.rfl

/-- Any planar Hamiltonian maximizer with `0 < m` lifts via `embed2Dto3D` to a 3D maximizer. -/
theorem IsHamiltonianMaximizer2D.to3D {r v n pr pv : EuclideanSpace ℝ (Fin 2)} (hm : 0 < m)
    (h : IsHamiltonianMaximizer2D P r v m c n pr pv pm) :
    IsHamiltonianMaximizer3D P (embed2Dto3D r) (embed2Dto3D v) m c (embed2Dto3D n)
      (embed2Dto3D pr) (embed2Dto3D pv) pm := by
  obtain ⟨hc, hn, hmax⟩ := h
  refine ⟨hc, by simpa only [norm_embed2Dto3D] using hn, fun c' hc0 hc1 n' hn' ↦ ?_⟩
  obtain ⟨n₂, hn₂, hinner₂⟩ := exists_norm_eq_one_inner_eq_norm pv
  have hle_2d := hmax c' hc0 hc1 n₂ hn₂
  rw [spacecraftHamiltonian3D_embed2Dto3D, spacecraftHamiltonian3D_eq_add_control_term]
  rw [spacecraftHamiltonian2D_eq_add_control_term] at hle_2d
  have hcs : ⟪embed2Dto3D pv, n'⟫_ℝ ≤ ‖pv‖ := by
    simpa only [norm_embed2Dto3D] using forall_norm_eq_one_inner_le_norm (embed2Dto3D pv) n' hn'
  have hterm_le :
      (⟪embed2Dto3D pv, n'⟫_ℝ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0))) * c' ≤
        (⟪pv, n₂⟫_ℝ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0))) * c' := by
    rw [hinner₂]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hcs (div_pos P.Tmax_pos hm).le) _) hc0
  have hdrift : ⟪embed2Dto3D pr, embed2Dto3D v⟫_ℝ +
      ⟪embed2Dto3D pv, -(P.mu / ‖embed2Dto3D r‖ ^ 3) • embed2Dto3D r⟫_ℝ =
      ⟪pr, v⟫_ℝ + ⟪pv, -(P.mu / ‖r‖ ^ 3) • r⟫_ℝ := by
    rw [← map_smul, norm_embed2Dto3D, inner_embed2Dto3D, inner_embed2Dto3D]
  linarith

private lemma control_term_le_switchingFun_mul {n pv : EuclideanSpace ℝ (Fin 3)}
    (hm : 0 < m) (hc0 : 0 ≤ c) (hn : ‖n‖ = 1) :
    (⟪pv, n⟫_ℝ * (P.Tmax / m) - pm * (P.Tmax / (P.Isp * P.g0))) * c ≤
      switchingFun P m pv pm * c := by
  rw [switchingFun_def]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_right
    (forall_norm_eq_one_inner_le_norm pv n hn) (div_pos P.Tmax_pos hm).le) _) hc0

/-- Bang-bang upper branch: if `0 < m` and `switchingFun > 0`, any maximizer has `c = 1`. -/
theorem IsHamiltonianMaximizer3D.c_eq_one_of_switchingFun_pos
    {r v n pr pv : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m)
    (hmax : IsHamiltonianMaximizer3D P r v m c n pr pv pm)
    (hS : 0 < switchingFun P m pv pm) : c = 1 := by
  obtain ⟨⟨hc0, hc1⟩, hn, hopt⟩ := hmax
  obtain ⟨n', hn', hinner'⟩ := exists_norm_eq_one_inner_eq_norm pv
  have hle := hopt 1 zero_le_one le_rfl n' hn'
  simp only [spacecraftHamiltonian3D_eq_add_control_term] at hle
  have hupper := control_term_le_switchingFun_mul (P := P) (pv := pv) (pm := pm) hm hc0 hn
  rw [hinner', ← switchingFun_def, mul_one] at hle
  exact le_antisymm hc1 (by nlinarith)

/-- Bang-bang lower branch: if `0 < m` and `switchingFun < 0`, any maximizer has `c = 0`. -/
theorem IsHamiltonianMaximizer3D.c_eq_zero_of_switchingFun_neg
    {r v n pr pv : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m)
    (hmax : IsHamiltonianMaximizer3D P r v m c n pr pv pm)
    (hS : switchingFun P m pv pm < 0) : c = 0 := by
  obtain ⟨⟨hc0, _⟩, hn, hopt⟩ := hmax
  have hle := hopt 0 le_rfl zero_le_one (thrustDir3D 0 0) (norm_thrustDir3D 0 0)
  simp only [spacecraftHamiltonian3D_eq_add_control_term, mul_zero, add_zero] at hle
  have hupper := control_term_le_switchingFun_mul (P := P) (pv := pv) (pm := pm) hm hc0 hn
  exact le_antisymm (by nlinarith) hc0

/-- Negative benchmark: when `0 < m` and `0 < switchingFun`, `c = 0` cannot maximize the
Hamiltonian. -/
theorem not_isHamiltonianMaximizer3D_zero_of_switchingFun_pos
    {r v n pr pv : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m) (hS : 0 < switchingFun P m pv pm) :
    ¬ IsHamiltonianMaximizer3D P r v m 0 n pr pv pm := fun hmax ↦
  zero_ne_one (hmax.c_eq_one_of_switchingFun_pos hm hS)

/-- Bang-bang optimal throttle characterization in 3D: `S > 0 → c = 1` and `S < 0 → c = 0`. -/
theorem bang_bang_optimal_c {r v n pr pv : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m)
    (hmax : IsHamiltonianMaximizer3D P r v m c n pr pv pm) :
    (0 < switchingFun P m pv pm → c = 1) ∧ (switchingFun P m pv pm < 0 → c = 0) :=
  ⟨hmax.c_eq_one_of_switchingFun_pos hm, hmax.c_eq_zero_of_switchingFun_neg hm⟩

/-- Bang-bang optimal throttle characterization in 2D: `S > 0 → c = 1` and `S < 0 → c = 0`. -/
theorem bang_bang_optimal_c_2D {r v n pr pv : EuclideanSpace ℝ (Fin 2)} (hm : 0 < m)
    (hmax : IsHamiltonianMaximizer2D P r v m c n pr pv pm) :
    (0 < switchingFun2D P m pv pm → c = 1) ∧ (switchingFun2D P m pv pm < 0 → c = 0) := by
  simpa only [switchingFun_embed2Dto3D] using bang_bang_optimal_c hm (hmax.to3D hm)

/-- For a Hamiltonian maximizer with `0 < m` and `0 < c`, `⟪pv, n⟫_ℝ = ‖pv‖`. -/
theorem IsHamiltonianMaximizer3D.inner_pv_n_eq_norm_of_c_pos
    {r v n pr pv : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m)
    (hmax : IsHamiltonianMaximizer3D P r v m c n pr pv pm) (hc : 0 < c) :
    ⟪pv, n⟫_ℝ = ‖pv‖ := by
  obtain ⟨⟨_, hc1⟩, hn, hopt⟩ := hmax
  obtain ⟨n', hn', hinner'⟩ := exists_norm_eq_one_inner_eq_norm pv
  have hle := hopt c hc.le hc1 n' hn'
  simp only [spacecraftHamiltonian3D_eq_add_control_term] at hle
  rw [hinner'] at hle
  have htm : 0 < P.Tmax / m := div_pos P.Tmax_pos hm
  have hge : ‖pv‖ ≤ ⟪pv, n⟫_ℝ := by
    have h1 : (‖pv‖ * (P.Tmax / m) - ⟪pv, n⟫_ℝ * (P.Tmax / m)) * c ≤ 0 := by linarith
    have h2 : ‖pv‖ * (P.Tmax / m) ≤ ⟪pv, n⟫_ℝ * (P.Tmax / m) := by nlinarith
    nlinarith
  exact le_antisymm (forall_norm_eq_one_inner_le_norm pv n hn) hge

/-- For a Hamiltonian maximizer with `0 < m`, `0 < c`, and `pv ≠ 0`, `n = ‖pv‖⁻¹ • pv`. -/
theorem IsHamiltonianMaximizer3D.n_eq_normalize_pv_of_c_pos
    {r v n pr pv : EuclideanSpace ℝ (Fin 3)} (hm : 0 < m)
    (hmax : IsHamiltonianMaximizer3D P r v m c n pr pv pm) (hc : 0 < c) (hpv : pv ≠ 0) :
    n = ‖pv‖⁻¹ • pv :=
  (norm_eq_one_inner_eq_norm_iff hpv hmax.2.1).mp (hmax.inner_pv_n_eq_norm_of_c_pos hm hc)

/-- Equivalence between `c * ⟪pv, n⟫_ℝ * T_max / m²` and `c * ‖pv‖ * T_max / m²` whenever
`c = 0 ∨ pv = 0 ∨ n = ‖pv‖⁻¹ • pv`. -/
theorem c_mul_inner_pv_n_eq_norm_of_aligned (P : SpacecraftParams) (m c : ℝ)
    (n pv : EuclideanSpace ℝ (Fin 3)) (h : c = 0 ∨ pv = 0 ∨ n = ‖pv‖⁻¹ • pv) :
    c * ⟪pv, n⟫_ℝ * P.Tmax / m ^ 2 = c * ‖pv‖ * P.Tmax / m ^ 2 := by
  rcases h with rfl | rfl | rfl
  · simp
  · simp
  · by_cases hpv : pv = 0
    · simp [hpv]
    · have hn : ‖‖pv‖⁻¹ • pv‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpv)]
      rw [(norm_eq_one_inner_eq_norm_iff hpv hn).mpr rfl]

/-- Along any Hamiltonian maximizer with `0 < m`, `c * ⟪pv, n⟫_ℝ * T_max / m²` equals
`c * ‖pv‖ * T_max / m²`. -/
theorem IsHamiltonianMaximizer3D.c_mul_inner_pv_n_eq {r v n pr pv : EuclideanSpace ℝ (Fin 3)}
    (hm : 0 < m) (hmax : IsHamiltonianMaximizer3D P r v m c n pr pv pm) :
    c * ⟪pv, n⟫_ℝ * P.Tmax / m ^ 2 = c * ‖pv‖ * P.Tmax / m ^ 2 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [hmax.inner_pv_n_eq_norm_of_c_pos hm (lt_of_le_of_ne hmax.1.1 (Ne.symm hc))]

end Hamiltonian


end Papers.arxiv_2311_04123
