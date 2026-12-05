module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Reyk Börner, Ryan Deeley, Raphael Römer,
Tobias Grafke, Valerio Lucarini, and Ulrike Feudel, "Saddle avoidance of noise-induced
transitions in multiscale systems", arXiv:2311.10231 (v2), https://arxiv.org/abs/2311.10231v2
(DOI: 10.1103/PhysRevResearch.6.L042053). Original paper copyright (c) 2023-2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.LargeDeviations.ActionFunctional.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Deterministic and Multiscale Geometry of the FitzHugh–Nagumo System

Deterministic, spectral, Lyapunov, and fast-slow critical-manifold geometry on canonical
`EuclideanSpace ℝ (Fin 2)` for the FitzHugh–Nagumo (FHN) model in Börner, Deeley, Römer, Grafke,
Lucarini, and Feudel, *Saddle avoidance of noise-induced transitions in multiscale systems*
(`arXiv:2311.10231v2`).

## Main declarations

- **Drift, divergence, and non-gradient obstruction**: `Dynamics.planarVec`, `Dynamics.fhnDrift`,
  `Dynamics.fhnPaperDrift`, `Dynamics.contDiff_fhnDrift`, `Dynamics.fhnDrift_neg`,
  `Dynamics.jacobianMatrix_fhnDrift`, `Dynamics.vecFieldDiv_fhnDrift`,
  `Dynamics.vecFieldDiv_fhnDrift_lt_of_fst_ne_zero`, `Dynamics.not_isGradientField_fhnDrift`.
- **Equilibria, global semiflow, Lyapunov bounds, and open basins**: `Dynamics.fhnRightEq`,
  `Dynamics.fhnLeftEq`, `Dynamics.fhnSaddleEq`, `Dynamics.fhnGenRightEq`, `Dynamics.fhnGenLeftEq`,
  `Dynamics.fhnDrift_eq_zero_iff`, `Dynamics.fhnPaperDrift_eq_zero_iff`, `Dynamics.fhnGlobalEnergy`,
  `Dynamics.existsUnique_isForwardOrbit_domRestrict_fhnDrift`, `Dynamics.fhnRightLyapunov`,
  `Dynamics.inner_gradient_fhnRightLyapunov_fhnPaperDrift`,
  `Dynamics.inner_gradient_fhnRightLyapunov_le_neg_mul`,
  `Dynamics.inner_gradient_fhnRightLyapunov_add_norm_sq_le_zero`,
  `Dynamics.sublevel_fhnRightLyapunov_subset_basinOfAttraction`,
  `Dynamics.isOpen_basinOfAttraction_fhnRightEq`, `Dynamics.basinOfAttraction_fhnLeftEq_eq_neg`,
  `Dynamics.isOpen_basinOfAttraction_fhnLeftEq`,
  `Dynamics.fhnSaddleEq_notMem_basinOfAttraction_fhnRightEq`.
- **Critical manifold $C_0$, fold bifurcations, and inverse limit**: `Dynamics.fhnCriticalManifold`,
  `Dynamics.fhnFoldPos`, `Dynamics.fhnFoldNeg`, `Dynamics.fhnFoldPointPos`,
  `Dynamics.fhnFoldPointNeg`, `Dynamics.ncard_fhnCubic_roots_of_abs_lt`,
  `Dynamics.ncard_fhnCubic_roots_of_abs_eq`, `Dynamics.ncard_fhnCubic_roots_of_abs_gt`,
  `Dynamics.fhnInverseManifold`, `Dynamics.fhnSlowSubsys_exp_stability`.
- **Saddle eigenvalue ratio $\mu(\varepsilon, \beta)$ and timescale separation**:
  `Dynamics.fhnSaddleMatrix`, `Dynamics.fhnMu`, `Dynamics.fhnMu_lt_one_iff`,
  `Dynamics.fhnMu_lt_one_iff_div_pos`, `Dynamics.fhnMu_eq_one_iff`, `Dynamics.one_lt_fhnMu_iff`,
  `Dynamics.tendsto_fhnMu_div_eps_nhdsWithin_zero`,
  `Dynamics.tendsto_fhnMu_three_div_eps_nhdsWithin_zero`,
  `Dynamics.tendsto_fhnMu_div_eps_atTop`, `Dynamics.tendsto_fhnMu_three_atTop`,
  `Dynamics.fhnMu_zero_point_zero_one_lt_one`, `Dynamics.fhnMu_zero_point_one_lt_one`,
  `Dynamics.one_lt_fhnMu_one`, `Dynamics.one_lt_fhnMu_ten`.

## Source correspondence

Source: `saddle-avoidance_main_prr.tex` (`arXiv:2311.10231v2`):
- `\eqref{eq:b-fhn}` (lines 138–144, 174–176): `fhnDrift`, `fhnPaperDrift`, `vecFieldDiv_fhnDrift`,
  `not_isGradientField_fhnDrift`.
- Bistable equilibria and open basins (lines 125, 144): `fhnRightEq`, `fhnLeftEq`, `fhnSaddleEq`,
  `fhnPaperDrift_eq_zero_iff`, `isOpen_basinOfAttraction_fhnRightEq`,
  `basinOfAttraction_fhnLeftEq_eq_neg`.
- Critical manifold $C_0$, folds $v_f^{\pm} = \pm\sqrt{4/3^3}$, and $\beta v = u$ (lines 146–147,
  160): `fhnCriticalManifold`, `fhnFoldPos`, `ncard_fhnCubic_roots_of_abs_lt`, `fhnInverseManifold`.
- Saddle ratio $\mu = |\lambda_-| / \lambda_+$, $\mu < 1 \iff 0 < \varepsilon < 1/\beta$,
  $\mu \approx 2\varepsilon$, $1/\varepsilon \to 0$, and $\varepsilon \in \{0.01, 0.1, 1, 10\}$
  (lines 151, 154–160, 176): `fhnMu`, `fhnMu_lt_one_iff`, `fhnMu_lt_one_iff_div_pos`,
  `tendsto_fhnMu_three_div_eps_nhdsWithin_zero`, `tendsto_fhnMu_div_eps_atTop`.

## Formalization Notes

None.
-/

public section

open Filter Matrix PaperLib.ProbabilityTheory Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2311_10231

/-! ### 1. Planar Coordinates, FHN Drift, Smoothness, Divergence, and Non-Gradient Property -/

section PlanarVec
variable (u v u₁ v₁ u₂ v₂ c : ℝ) (x : EuclideanSpace ℝ (Fin 2))

/-- Canonical two-component vector `(u, v)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarVec (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]

theorem planarVec_def : planarVec u v = WithLp.toLp 2 ![u, v] := by rfl
@[simp, grind =] theorem planarVec_fst : planarVec u v 0 = u := by rfl
@[simp, grind =] theorem planarVec_snd : planarVec u v 1 = v := by rfl
@[simp, grind =] theorem planarVec_eta : planarVec (x 0) (x 1) = x := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem planarVec_zero : planarVec 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem planarVec_neg : -planarVec u v = planarVec (-u) (-v) := by
  ext i; fin_cases i <;> rfl
/-- Coordinatewise addition formula for `planarVec`. -/
theorem planarVec_add : planarVec u₁ v₁ + planarVec u₂ v₂ = planarVec (u₁ + u₂) (v₁ + v₂) := by
  ext i; fin_cases i <;> rfl
/-- Coordinatewise scalar multiplication formula for `planarVec`. -/
theorem planarVec_smul : c • planarVec u v = planarVec (c * u) (c * v) := by
  ext i; fin_cases i <;> simp [planarVec]
@[simp, grind =] theorem planarVec_inj :
    planarVec u₁ v₁ = planarVec u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
    by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- Euclidean squared norm of `planarVec u v`. -/
@[simp, grind =] theorem norm_planarVec_sq : ‖planarVec u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean inner product of two planar vectors. -/
theorem inner_planarVec : ⟪planarVec u₁ v₁, planarVec u₂ v₂⟫_ℝ = u₁ * u₂ + v₁ * v₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]
end PlanarVec

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simpa using norm_planarVec_sq (x 0) (x 1)
private lemma planarVec_eq_sum_single (u v : ℝ) :
    planarVec u v = u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp
private lemma contDiff_planarVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ planarVec (f x) (g x)) := by
  simp_rw [planarVec_eq_sum_single]; exact (hf.smul contDiff_const).add (hg.smul contDiff_const)
private lemma hasFDerivAt_planarVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ planarVec (f y) (g y))
      (f'.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        g'.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
  simp_rw [planarVec_eq_sum_single]; exact (hf.smul_const _).add (hg.smul_const _)
private lemma contDiff_coord (i : Fin 2) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
private lemma hasFDerivAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
private lemma gradient_eq_planarVec_of_hasFDerivAt {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hW : HasFDerivAt W (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x) : gradient W x = planarVec a b := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  ext v; rw [toDual_gradient, hW.fderiv, InnerProductSpace.toDual_apply_apply,
    ← planarVec_eta v, inner_planarVec]; simp

section FHNDrift
/-- The two-parameter FitzHugh–Nagumo drift `b_{ε, β}(u, v) = (ε⁻¹ (-u³ + u - v), -β v + u)`. -/
noncomputable def fhnDrift (ε β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarVec (ε⁻¹ * (-(x 0) ^ 3 + x 0 - x 1)) (-β * x 1 + x 0)
/-- The paper's FitzHugh–Nagumo drift `b_FHN` specialized to `β = 3`. -/
noncomputable def fhnPaperDrift (ε : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fhnDrift ε 3

section DriftAPI
variable (ε β : ℝ) (x : EuclideanSpace ℝ (Fin 2))
theorem fhnDrift_def :
    fhnDrift ε β x = planarVec (ε⁻¹ * (-(x 0) ^ 3 + x 0 - x 1)) (-β * x 1 + x 0) := by rfl
@[simp, grind =] theorem fhnDrift_fst : fhnDrift ε β x 0 = ε⁻¹ * (-(x 0) ^ 3 + x 0 - x 1) := by rfl
@[simp, grind =] theorem fhnDrift_snd : fhnDrift ε β x 1 = -β * x 1 + x 0 := by rfl
theorem fhnPaperDrift_def : fhnPaperDrift ε = fhnDrift ε 3 := by rfl
@[grind =] theorem fhnPaperDrift_apply : fhnPaperDrift ε x = fhnDrift ε 3 x := by rfl
@[simp, grind =] theorem fhnPaperDrift_fst :
    fhnPaperDrift ε x 0 = ε⁻¹ * (-(x 0) ^ 3 + x 0 - x 1) := by rfl
@[simp, grind =] theorem fhnPaperDrift_snd : fhnPaperDrift ε x 1 = -3 * x 1 + x 0 := by rfl
@[simp, grind =] theorem fhnDrift_zero : fhnDrift ε β 0 = 0 := by ext i; fin_cases i <;> simp
/-- Odd symmetry `b_{ε, β}(-x) = -b_{ε, β}(x)` of the FitzHugh–Nagumo drift. -/
@[simp, grind =] theorem fhnDrift_neg : fhnDrift ε β (-x) = -fhnDrift ε β x := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem fhnPaperDrift_zero : fhnPaperDrift ε 0 = 0 := fhnDrift_zero ε 3
@[simp, grind =] theorem fhnPaperDrift_neg : fhnPaperDrift ε (-x) = -fhnPaperDrift ε x :=
  fhnDrift_neg ε 3 x

/-- The FitzHugh–Nagumo vector field `fhnDrift ε β` is `C^∞`-smooth on `ℝ²`. -/
theorem contDiff_fhnDrift : ContDiff ℝ ⊤ (fhnDrift ε β) :=
  contDiff_planarVec (contDiff_const.mul ((((contDiff_coord 0).pow 3).neg.add
    (contDiff_coord 0)).sub (contDiff_coord 1)))
    ((contDiff_const.mul (contDiff_coord 1)).add (contDiff_coord 0))
/-- The paper's FitzHugh–Nagumo drift `fhnPaperDrift ε` is `C^∞`-smooth on `ℝ²`. -/
theorem contDiff_fhnPaperDrift : ContDiff ℝ ⊤ (fhnPaperDrift ε) := contDiff_fhnDrift ε 3
/-- `fhnDrift ε β` is locally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyLipschitz_fhnDrift : LocallyLipschitz (fhnDrift ε β) :=
  ((contDiff_fhnDrift ε β).of_le le_top).locallyLipschitz
/-- `fhnPaperDrift ε` is locally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyLipschitz_fhnPaperDrift : LocallyLipschitz (fhnPaperDrift ε) :=
  locallyLipschitz_fhnDrift ε 3

private lemma hasFDerivAt_fhnDrift :
    HasFDerivAt (fhnDrift ε β)
      (((ε⁻¹ * (1 - 3 * (x 0) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (-ε⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        ((1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (-β) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
  have hp0 := hasFDerivAt_coord 0 x; have hp1 := hasFDerivAt_coord 1 x
  exact hasFDerivAt_planarVec
    (((((hp0.pow 3).neg.add hp0).sub hp1).const_mul ε⁻¹).congr_fderiv (by ext v; simp; ring))
    (((hp1.const_mul (-β)).add hp0).congr_fderiv (by ext v; simp; ring))

/-- Explicit `2 × 2` Jacobian matrix of `fhnDrift ε β` at `x`. -/
theorem jacobianMatrix_fhnDrift :
    jacobianMatrix (fhnDrift ε β) x =
      Matrix.of ![![ε⁻¹ * (1 - 3 * (x 0) ^ 2), -ε⁻¹], ![1, -β]] := by
  ext i j; rw [jacobianMatrix_apply, (hasFDerivAt_fhnDrift ε β x).fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit divergence `∇ · b_{ε, β}(x) = ε⁻¹ (1 - 3 u²) - β` of the FHN drift. -/
@[simp, grind =] theorem vecFieldDiv_fhnDrift :
    vecFieldDiv (fhnDrift ε β) x = ε⁻¹ * (1 - 3 * (x 0) ^ 2) - β := by
  rw [← trace_jacobianMatrix_eq_vecFieldDiv, jacobianMatrix_fhnDrift, Matrix.trace_fin_two]
  simp [sub_eq_add_neg]
@[simp, grind =] theorem vecFieldDiv_fhnPaperDrift :
    vecFieldDiv (fhnPaperDrift ε) x = ε⁻¹ * (1 - 3 * (x 0) ^ 2) - 3 := vecFieldDiv_fhnDrift ε 3 x
end DriftAPI

/-- For `0 < ε`, `∇ · b_{ε, β}(x)` is bounded above by its value `ε⁻¹ - β` along `x 0 = 0`. -/
theorem vecFieldDiv_fhnDrift_le {ε : ℝ} (hε : 0 < ε) (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vecFieldDiv (fhnDrift ε β) x ≤ vecFieldDiv (fhnDrift ε β) 0 := by
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  simp only [vecFieldDiv_fhnDrift, PiLp.zero_apply]; nlinarith [sq_nonneg (x 0)]

/-- For `0 < ε`, `∇ · b_{ε, β}` achieves a strict global maximum along `x 0 = 0`. -/
theorem vecFieldDiv_fhnDrift_lt_of_fst_ne_zero {ε : ℝ} (hε : 0 < ε) (β : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    vecFieldDiv (fhnDrift ε β) x < vecFieldDiv (fhnDrift ε β) 0 := by
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε; have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx
  simp only [vecFieldDiv_fhnDrift, PiLp.zero_apply]; nlinarith

/-- Characterization of the global maximum locus of `∇ · b_{ε, β}` for `0 < ε`. -/
theorem vecFieldDiv_fhnDrift_eq_max_iff {ε : ℝ} (hε : 0 < ε) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    vecFieldDiv (fhnDrift ε β) x = vecFieldDiv (fhnDrift ε β) 0 ↔ x 0 = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (vecFieldDiv_fhnDrift_lt_of_fst_ne_zero hε β hx).ne h,
   fun hx ↦ by simp [hx]⟩

/-- **Non-gradient theorem**: for `0 < ε`, `fhnDrift ε β` is not a gradient field (`-ε⁻¹ ≠ 1`). -/
theorem not_isGradientField_fhnDrift {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    ¬ IsGradientField (fhnDrift ε β) := by
  refine not_isGradientField_fin_two_of_ne ((contDiff_fhnDrift ε β).of_le le_top) (x := 0) ?_
  rw [jacobianMatrix_fhnDrift]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; linarith [inv_pos.mpr hε]

/-- For `0 < ε`, the paper's FHN drift `fhnPaperDrift ε` is not a gradient vector field. -/
theorem not_isGradientField_fhnPaperDrift {ε : ℝ} (hε : 0 < ε) :
    ¬ IsGradientField (fhnPaperDrift ε) := not_isGradientField_fhnDrift hε 3
end FHNDrift

/-! ### 2. Equilibria, Global Semiflow, Local Lyapunov Bounds, and Open Basins -/

section Equilibria
/-- The right stable equilibrium `x_R = (√(2/3), √(2/27))` of the paper's FHN system (`β = 3`). -/
noncomputable def fhnRightEq : EuclideanSpace ℝ (Fin 2) :=
  planarVec (Real.sqrt (2 / 3)) (Real.sqrt (2 / 27))
/-- The left stable equilibrium `x_L = -x_R` of the paper's FHN system (`β = 3`). -/
noncomputable def fhnLeftEq : EuclideanSpace ℝ (Fin 2) := -fhnRightEq
/-- The saddle equilibrium `x_M = (0, 0)` of the FHN system. -/
def fhnSaddleEq : EuclideanSpace ℝ (Fin 2) := 0
/-- The right outer equilibrium `(√((β - 1) / β), √((β - 1) / β³))` for general `1 < β`. -/
noncomputable def fhnGenRightEq (β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarVec (Real.sqrt ((β - 1) / β)) (Real.sqrt ((β - 1) / β ^ 3))
/-- The left outer equilibrium `-fhnGenRightEq β` for general `1 < β`. -/
noncomputable def fhnGenLeftEq (β : ℝ) : EuclideanSpace ℝ (Fin 2) := -fhnGenRightEq β

theorem fhnRightEq_def : fhnRightEq = planarVec (Real.sqrt (2 / 3)) (Real.sqrt (2 / 27)) := by rfl
theorem fhnLeftEq_def : fhnLeftEq = -fhnRightEq := by rfl
theorem fhnSaddleEq_def : fhnSaddleEq = 0 := by rfl
theorem fhnGenRightEq_def (β : ℝ) :
    fhnGenRightEq β = planarVec (Real.sqrt ((β - 1) / β)) (Real.sqrt ((β - 1) / β ^ 3)) := by rfl
theorem fhnGenLeftEq_def (β : ℝ) : fhnGenLeftEq β = -fhnGenRightEq β := by rfl
/-- Exact match with the paper's notation `2 / 3 ^ 3 = 2 / 27`. -/
theorem two_div_three_cubed_eq : (2 : ℝ) / 3 ^ 3 = 2 / 27 := by norm_num
/-- Representation of `fhnRightEq` in the paper's `(√(2/3), √(2/3³))` form. -/
theorem fhnRightEq_eq_paper_form :
    fhnRightEq = planarVec (Real.sqrt (2 / 3)) (Real.sqrt (2 / 3 ^ 3)) := by
  rw [fhnRightEq_def, two_div_three_cubed_eq]

@[simp, grind =] theorem fhnRightEq_fst : fhnRightEq 0 = Real.sqrt (2 / 3) := by rfl
@[simp, grind =] theorem fhnRightEq_snd : fhnRightEq 1 = Real.sqrt (2 / 27) := by rfl
@[simp, grind =] theorem fhnLeftEq_fst : fhnLeftEq 0 = -Real.sqrt (2 / 3) := by simp [fhnLeftEq_def]
@[simp, grind =] theorem fhnLeftEq_snd : fhnLeftEq 1 = -Real.sqrt (2 / 27) := by
  simp [fhnLeftEq_def]
@[simp, grind =] theorem fhnSaddleEq_fst : fhnSaddleEq 0 = 0 := by rfl
@[simp, grind =] theorem fhnSaddleEq_snd : fhnSaddleEq 1 = 0 := by rfl
@[simp, grind =] theorem neg_fhnRightEq : -fhnRightEq = fhnLeftEq := by rfl
@[simp, grind =] theorem neg_fhnLeftEq : -fhnLeftEq = fhnRightEq := neg_neg fhnRightEq
/-- Squared first coordinate `(fhnRightEq 0)² = 2 / 3` of `fhnRightEq`. -/
@[grind =] theorem fhnRightEq_fst_sq : fhnRightEq 0 ^ 2 = 2 / 3 := by
  rw [fhnRightEq_fst]; exact Real.sq_sqrt (by norm_num)
/-- Squared second coordinate `(fhnRightEq 1)² = 2 / 27` of `fhnRightEq`. -/
@[grind =] theorem fhnRightEq_snd_sq : fhnRightEq 1 ^ 2 = 2 / 27 := by
  rw [fhnRightEq_snd]; exact Real.sq_sqrt (by norm_num)
@[simp, grind =] theorem fhnGenRightEq_fst (β : ℝ) :
    fhnGenRightEq β 0 = Real.sqrt ((β - 1) / β) := by rfl
@[simp, grind =] theorem fhnGenRightEq_snd (β : ℝ) :
    fhnGenRightEq β 1 = Real.sqrt ((β - 1) / β ^ 3) := by rfl
@[simp, grind =] theorem fhnGenLeftEq_fst (β : ℝ) :
    fhnGenLeftEq β 0 = -Real.sqrt ((β - 1) / β) := by simp [fhnGenLeftEq_def]
@[simp, grind =] theorem fhnGenLeftEq_snd (β : ℝ) :
    fhnGenLeftEq β 1 = -Real.sqrt ((β - 1) / β ^ 3) := by simp [fhnGenLeftEq_def]
@[simp] theorem fhnGenRightEq_three : fhnGenRightEq 3 = fhnRightEq := by
  rw [fhnGenRightEq_def, fhnRightEq_def, planarVec_inj]; norm_num
@[simp] theorem fhnGenLeftEq_three : fhnGenLeftEq 3 = fhnLeftEq := by
  rw [fhnGenLeftEq_def, fhnGenRightEq_three, fhnLeftEq_def]

private lemma beta_mul_fhnGenRightEq_snd {β : ℝ} (hβ : 1 < β) :
    β * fhnGenRightEq β 1 = fhnGenRightEq β 0 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h1 : 0 ≤ (β - 1) / β ^ 3 := div_nonneg (by linarith) (pow_nonneg hβ0.le 3)
  rw [fhnGenRightEq_snd, ← Real.sqrt_sq (mul_nonneg hβ0.le (Real.sqrt_nonneg _)),
    fhnGenRightEq_fst]
  congr 1; rw [mul_pow, Real.sq_sqrt h1]; field_simp [hβ0.ne']

/-- Slow-manifold relation `3 v_R = u_R` at the right equilibrium. -/
theorem three_mul_fhnRightEq_snd : 3 * fhnRightEq 1 = fhnRightEq 0 := by
  simpa using beta_mul_fhnGenRightEq_snd (β := 3) (by norm_num)

/-- For `1 < β`, `fhnGenRightEq β` is an equilibrium of `fhnDrift ε β`. -/
theorem fhnDrift_fhnGenRightEq (ε : ℝ) {β : ℝ} (hβ : 1 < β) :
    fhnDrift ε β (fhnGenRightEq β) = 0 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsq : fhnGenRightEq β 0 ^ 2 = (β - 1) / β := by
    rw [fhnGenRightEq_fst]; exact Real.sq_sqrt (div_nonneg (by linarith) hβ0.le)
  have hv := beta_mul_fhnGenRightEq_snd hβ
  have hc : -(fhnGenRightEq β 0) ^ 3 + fhnGenRightEq β 0 - fhnGenRightEq β 1 = 0 := by
    have hv' : fhnGenRightEq β 1 = fhnGenRightEq β 0 / β := by field_simp [hβ0.ne']; linarith
    rw [show (fhnGenRightEq β 0) ^ 3 = fhnGenRightEq β 0 ^ 2 * fhnGenRightEq β 0 by ring, hsq, hv']
    field_simp [hβ0.ne']; ring
  rw [fhnDrift_def, hc, mul_zero, show -β * fhnGenRightEq β 1 + fhnGenRightEq β 0 = 0 by linarith,
    planarVec_zero]

/-- For `1 < β`, `fhnGenLeftEq β` is an equilibrium of `fhnDrift ε β`. -/
theorem fhnDrift_fhnGenLeftEq (ε : ℝ) {β : ℝ} (hβ : 1 < β) :
    fhnDrift ε β (fhnGenLeftEq β) = 0 := by
  rw [fhnGenLeftEq_def, fhnDrift_neg, fhnDrift_fhnGenRightEq ε hβ, neg_zero]
@[simp, grind =] theorem fhnDrift_fhnSaddleEq (ε β : ℝ) : fhnDrift ε β fhnSaddleEq = 0 := by
  rw [fhnSaddleEq_def, fhnDrift_zero]

/-- Complete equilibrium classification for `fhnDrift ε β` when `0 < ε` and `1 < β`. -/
theorem fhnDrift_eq_zero_iff {ε β : ℝ} (hε : 0 < ε) (hβ : 1 < β)
    {x : EuclideanSpace ℝ (Fin 2)} :
    fhnDrift ε β x = 0 ↔ x = fhnGenRightEq β ∨ x = fhnGenLeftEq β ∨ x = fhnSaddleEq := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun hr ↦ hr ▸ fhnDrift_fhnGenRightEq ε hβ)
    (fun h' ↦ h'.elim (fun hl ↦ hl ▸ fhnDrift_fhnGenLeftEq ε hβ)
      (fun hs ↦ hs ▸ fhnDrift_fhnSaddleEq ε β))⟩
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hc : -(x 0) ^ 3 + x 0 - x 1 = 0 :=
    (mul_eq_zero.mp (by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hx))
      |>.resolve_left (inv_ne_zero hε.ne')
  have h1 : -β * x 1 + x 0 = 0 := by
    simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx
  have hv : x 1 = x 0 / β := by field_simp [hβ0.ne']; linarith
  have hprod : x 0 * ((x 0) ^ 2 - (β - 1) / β) = 0 := by
    have hc' : -(x 0) ^ 3 + x 0 - x 0 / β = 0 := by rwa [hv] at hc
    field_simp [hβ0.ne'] at hc' ⊢; linarith
  rcases mul_eq_zero.mp hprod with hu0 | husq
  · exact Or.inr (Or.inr (by
      rw [← planarVec_eta x, hu0, hv, hu0, zero_div, planarVec_zero, fhnSaddleEq_def]))
  · have hsq_eq : (x 0) ^ 2 = Real.sqrt ((β - 1) / β) ^ 2 := by
      rw [Real.sq_sqrt (div_nonneg (by linarith) hβ0.le)]; linarith
    have hvR := beta_mul_fhnGenRightEq_snd hβ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hu | hu
    · left; rw [← planarVec_eta x, fhnGenRightEq_def, planarVec_inj]
      refine ⟨hu, ?_⟩; rw [hv, hu, ← fhnGenRightEq_fst, ← fhnGenRightEq_snd]
      field_simp [hβ0.ne']; linarith
    · right; left; rw [← planarVec_eta x, fhnGenLeftEq_def, fhnGenRightEq_def, planarVec_neg,
        planarVec_inj]
      refine ⟨hu, ?_⟩; rw [hv, hu, ← fhnGenRightEq_fst, ← fhnGenRightEq_snd]
      field_simp [hβ0.ne']; linarith

@[simp, grind =] theorem fhnPaperDrift_fhnRightEq (ε : ℝ) : fhnPaperDrift ε fhnRightEq = 0 := by
  rw [fhnPaperDrift_apply, ← fhnGenRightEq_three]; exact fhnDrift_fhnGenRightEq ε (by norm_num)
@[simp, grind =] theorem fhnPaperDrift_fhnLeftEq (ε : ℝ) : fhnPaperDrift ε fhnLeftEq = 0 := by
  rw [fhnPaperDrift_apply, ← fhnGenLeftEq_three]; exact fhnDrift_fhnGenLeftEq ε (by norm_num)
@[simp, grind =] theorem fhnPaperDrift_fhnSaddleEq (ε : ℝ) : fhnPaperDrift ε fhnSaddleEq = 0 :=
  fhnDrift_fhnSaddleEq ε 3

/-- Exact equilibrium classification for the paper's FHN drift (`β = 3`) when `0 < ε`. -/
theorem fhnPaperDrift_eq_zero_iff {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 2)} :
    fhnPaperDrift ε x = 0 ↔ x = fhnRightEq ∨ x = fhnLeftEq ∨ x = fhnSaddleEq := by
  rw [fhnPaperDrift_apply, fhnDrift_eq_zero_iff hε (by norm_num), fhnGenRightEq_three,
    fhnGenLeftEq_three]

/-- `fhnGenRightEq β` and `fhnGenLeftEq β` are distinct for `1 < β`. -/
theorem fhnGenRightEq_ne_fhnGenLeftEq {β : ℝ} (hβ : 1 < β) :
    fhnGenRightEq β ≠ fhnGenLeftEq β := fun h ↦ by
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [fhnGenRightEq_fst, fhnGenLeftEq_fst] at h0
  linarith [Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ) (zero_lt_one.trans hβ))]
/-- `fhnGenRightEq β` and `fhnSaddleEq` are distinct for `1 < β`. -/
theorem fhnGenRightEq_ne_fhnSaddleEq {β : ℝ} (hβ : 1 < β) :
    fhnGenRightEq β ≠ fhnSaddleEq := fun h ↦
  (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ) (zero_lt_one.trans hβ))).ne'
    (by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
/-- `fhnGenLeftEq β` and `fhnSaddleEq` are distinct for `1 < β`. -/
theorem fhnGenLeftEq_ne_fhnSaddleEq {β : ℝ} (hβ : 1 < β) :
    fhnGenLeftEq β ≠ fhnSaddleEq := fun h ↦
  (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ) (zero_lt_one.trans hβ))).ne'
    (neg_eq_zero.mp (by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h))
/-- Pairwise distinctness `fhnRightEq ≠ fhnLeftEq`. -/
theorem fhnRightEq_ne_fhnLeftEq : fhnRightEq ≠ fhnLeftEq := by
  rw [← fhnGenRightEq_three, ← fhnGenLeftEq_three]
  exact fhnGenRightEq_ne_fhnGenLeftEq (by norm_num)
/-- Pairwise distinctness `fhnRightEq ≠ fhnSaddleEq`. -/
theorem fhnRightEq_ne_fhnSaddleEq : fhnRightEq ≠ fhnSaddleEq := by
  rw [← fhnGenRightEq_three]; exact fhnGenRightEq_ne_fhnSaddleEq (by norm_num)
/-- Pairwise distinctness `fhnLeftEq ≠ fhnSaddleEq`. -/
theorem fhnLeftEq_ne_fhnSaddleEq : fhnLeftEq ≠ fhnSaddleEq := by
  rw [← fhnGenLeftEq_three]; exact fhnGenLeftEq_ne_fhnSaddleEq (by norm_num)

/-- Hurwitz linear stability at `fhnRightEq` (`β = 3`, `0 < ε`). -/
theorem linear_stability_fhnRightEq {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (fhnPaperDrift ε) fhnRightEq).trace < 0 ∧
      0 < (jacobianMatrix (fhnPaperDrift ε) fhnRightEq).det := by
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  rw [fhnPaperDrift_def, jacobianMatrix_fhnDrift, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, fhnRightEq_fst_sq]
  exact ⟨by linarith, by linarith⟩
/-- Hurwitz linear stability at `fhnLeftEq` (`β = 3`, `0 < ε`). -/
theorem linear_stability_fhnLeftEq {ε : ℝ} (hε : 0 < ε) :
    (jacobianMatrix (fhnPaperDrift ε) fhnLeftEq).trace < 0 ∧
      0 < (jacobianMatrix (fhnPaperDrift ε) fhnLeftEq).det := by
  have heq : jacobianMatrix (fhnPaperDrift ε) fhnLeftEq =
      jacobianMatrix (fhnPaperDrift ε) fhnRightEq := by
    rw [fhnPaperDrift_def, jacobianMatrix_fhnDrift, jacobianMatrix_fhnDrift, fhnLeftEq_def,
      PiLp.neg_apply, neg_sq]
  rw [heq]; exact linear_stability_fhnRightEq hε
end Equilibria

section GlobalSemiflow
/-- Coercive quadratic energy `W_glob(u, v) = (ε / 2) u² + (1 / 2) v²`. -/
noncomputable def fhnGlobalEnergy (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ε / 2) * (x 0) ^ 2 + (1 / 2) * (x 1) ^ 2
theorem fhnGlobalEnergy_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fhnGlobalEnergy ε x = (ε / 2) * (x 0) ^ 2 + (1 / 2) * (x 1) ^ 2 := by rfl
@[grind =] theorem fhnGlobalEnergy_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fhnGlobalEnergy ε x = (ε / 2) * (x 0) ^ 2 + (1 / 2) * (x 1) ^ 2 := by rfl
@[simp, grind =] theorem fhnGlobalEnergy_zero (ε : ℝ) : fhnGlobalEnergy ε 0 = 0 := by
  simp [fhnGlobalEnergy_def]
@[simp, grind =] theorem fhnGlobalEnergy_neg (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fhnGlobalEnergy ε (-x) = fhnGlobalEnergy ε x := by simp [fhnGlobalEnergy_def]
/-- `fhnGlobalEnergy ε` is `C^∞`-smooth on `ℝ²`. -/
theorem contDiff_fhnGlobalEnergy (ε : ℝ) : ContDiff ℝ ⊤ (fhnGlobalEnergy ε) :=
  (contDiff_const.mul ((contDiff_coord 0).pow 2)).add
    (contDiff_const.mul ((contDiff_coord 1).pow 2))
/-- Explicit gradient `∇ W_glob(u, v) = (ε u, v)`. -/
@[simp, grind =] theorem gradient_fhnGlobalEnergy (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fhnGlobalEnergy ε) x = planarVec (ε * x 0) (x 1) :=
  gradient_eq_planarVec_of_hasFDerivAt (((((hasFDerivAt_coord 0 x).pow 2).const_mul (ε / 2)).add
    (((hasFDerivAt_coord 1 x).pow 2).const_mul (1 / 2))).congr_fderiv (by ext v; simp; ring))
/-- Exact cross-term cancellation `⟪∇ W_glob(x), b_{ε, β}(x)⟫ = u² - u⁴ - β v²` for `0 < ε`. -/
theorem inner_gradient_fhnGlobalEnergy_fhnDrift {ε : ℝ} (hε : 0 < ε) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient (fhnGlobalEnergy ε) x, fhnDrift ε β x⟫_ℝ =
      (x 0) ^ 2 - (x 0) ^ 4 - β * (x 1) ^ 2 := by
  rw [gradient_fhnGlobalEnergy, fhnDrift_def, inner_planarVec]; field_simp [hε.ne']; ring

/-- Every sublevel set `{x | fhnGlobalEnergy ε x ≤ M}` is compact when `0 < ε`. -/
theorem isCompact_sublevel_fhnGlobalEnergy {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | fhnGlobalEnergy ε x ≤ M} := by
  let m : ℝ := min (ε / 2) (1 / 2)
  have hm : 0 < m := lt_min (half_pos hε) (by norm_num)
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_fhnGlobalEnergy ε).continuous continuous_const)
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (max M 0 / m), fun x hx ↦ ?_⟩)
  change fhnGlobalEnergy ε x ≤ M at hx
  have hlow : m * ‖x‖ ^ 2 ≤ fhnGlobalEnergy ε x := by
    rw [norm_sq_eq_coords, fhnGlobalEnergy_apply]
    nlinarith [min_le_left (ε / 2) (1 / 2), min_le_right (ε / 2) (1 / 2),
      sq_nonneg (x 0), sq_nonneg (x 1)]
  rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hm).mpr
    (by linarith [hx.trans (le_max_left M 0), mul_comm m (‖x‖ ^ 2)]))

/-- Global forward existence with uniform energy trapping for `fhnDrift ε β` (`0 < ε`, `0 < β`). -/
theorem exists_isForwardOrbit_fhnDrift {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), IsForwardOrbit (fhnDrift ε β) x₀ γ ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        fhnGlobalEnergy ε (γ t) ≤ max (fhnGlobalEnergy ε x₀) (ε / 2 + 1 / (2 * β)) := by
  let R : ℝ := max (fhnGlobalEnergy ε x₀) (ε / 2 + 1 / (2 * β))
  refine exists_isForwardOrbit_sublevel_le ((contDiff_fhnDrift ε β).of_le le_top)
    ((contDiff_fhnGlobalEnergy ε).of_le le_top)
    (isCompact_sublevel_fhnGlobalEnergy hε (R + 1)) (le_max_left _ _) fun x hx ↦ ?_
  rw [inner_gradient_fhnGlobalEnergy_fhnDrift hε β x]
  have hR : ε / 2 + 1 / (2 * β) ≤ fhnGlobalEnergy ε x := (le_max_right _ _).trans hx
  rcases le_or_gt 1 ((x 0) ^ 2) with hu | hu
  · nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · have hv : 1 / (2 * β) ≤ (1 / 2) * (x 1) ^ 2 := by rw [fhnGlobalEnergy_apply] at hR; nlinarith
    have h1 : 2 * β * (1 / (2 * β)) = 1 := by field_simp [hβ.ne']
    nlinarith [sq_nonneg ((x 0) ^ 2)]

/-- Forward uniqueness on `[0, ∞)` for trajectories of `fhnDrift ε β`. -/
theorem eqOn_Ici_of_isForwardOrbit_fhnDrift (ε β : ℝ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : IsForwardOrbit (fhnDrift ε β) x₀ γ₁) (hγ₂ : IsForwardOrbit (fhnDrift ε β) x₀ γ₂) :
    Set.EqOn γ₁ γ₂ (Set.Ici 0) :=
  eqOn_Ici_of_isForwardOrbit (locallyLipschitz_fhnDrift ε β) hγ₁ hγ₂

/-- **Global forward existence and uniqueness on `[0, ∞)`** for `fhnDrift ε β` (`0 < ε`,
`0 < β`). -/
theorem existsUnique_isForwardOrbit_domRestrict_fhnDrift {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃! γ : Set.Ici (0 : ℝ) → EuclideanSpace ℝ (Fin 2),
      ∃ φ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsForwardOrbit (fhnDrift ε β) x₀ φ ∧ (Set.Ici (0 : ℝ)).domRestrict φ = γ := by
  obtain ⟨φ, hφ, -⟩ := exists_isForwardOrbit_fhnDrift hε hβ x₀
  refine ⟨(Set.Ici (0 : ℝ)).domRestrict φ, ⟨φ, hφ, rfl⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩; funext ⟨t, ht⟩; exact eqOn_Ici_of_isForwardOrbit_fhnDrift ε β hψ hφ ht
/-- Global forward existence and uniqueness on `[0, ∞)` for `fhnPaperDrift ε` when `0 < ε`. -/
theorem existsUnique_isForwardOrbit_domRestrict_fhnPaperDrift {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃! γ : Set.Ici (0 : ℝ) → EuclideanSpace ℝ (Fin 2),
      ∃ φ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsForwardOrbit (fhnPaperDrift ε) x₀ φ ∧ (Set.Ici (0 : ℝ)).domRestrict φ = γ :=
  existsUnique_isForwardOrbit_domRestrict_fhnDrift hε (by norm_num) x₀
end GlobalSemiflow

section LocalLyapunovAndBasins
/-- Shifted quadratic Lyapunov function `W_R(u, v) = (ε/2)(u - u_R)² + (1/2)(v - v_R)²`. -/
noncomputable def fhnRightLyapunov (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ε / 2) * (x 0 - fhnRightEq 0) ^ 2 + (1 / 2) * (x 1 - fhnRightEq 1) ^ 2
theorem fhnRightLyapunov_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fhnRightLyapunov ε x =
      (ε / 2) * (x 0 - fhnRightEq 0) ^ 2 + (1 / 2) * (x 1 - fhnRightEq 1) ^ 2 := by rfl
@[grind =] theorem fhnRightLyapunov_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fhnRightLyapunov ε x =
      (ε / 2) * (x 0 - fhnRightEq 0) ^ 2 + (1 / 2) * (x 1 - fhnRightEq 1) ^ 2 := by rfl
/-- `fhnRightLyapunov ε` equals `fhnGlobalEnergy ε` translated by `fhnRightEq`. -/
theorem fhnRightLyapunov_eq_globalEnergy_sub (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fhnRightLyapunov ε x = fhnGlobalEnergy ε (x - fhnRightEq) := by rfl
@[simp, grind =] theorem fhnRightLyapunov_fhnRightEq (ε : ℝ) :
    fhnRightLyapunov ε fhnRightEq = 0 := by simp [fhnRightLyapunov_def]
/-- `fhnRightLyapunov ε` is `C^∞`-smooth on `ℝ²`. -/
theorem contDiff_fhnRightLyapunov (ε : ℝ) : ContDiff ℝ ⊤ (fhnRightLyapunov ε) :=
  (contDiff_const.mul (((contDiff_coord 0).sub contDiff_const).pow 2)).add
    (contDiff_const.mul (((contDiff_coord 1).sub contDiff_const).pow 2))
/-- Explicit gradient `∇ W_R(u, v) = (ε (u - u_R), v - v_R)`. -/
@[simp, grind =] theorem gradient_fhnRightLyapunov (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fhnRightLyapunov ε) x =
      planarVec (ε * (x 0 - fhnRightEq 0)) (x 1 - fhnRightEq 1) := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - fhnRightEq 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
    simpa using (hasFDerivAt_coord 0 x).sub_const (fhnRightEq 0)
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - fhnRightEq 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    simpa using (hasFDerivAt_coord 1 x).sub_const (fhnRightEq 1)
  exact gradient_eq_planarVec_of_hasFDerivAt
    ((((hp0.pow 2).const_mul (ε / 2)).add ((hp1.pow 2).const_mul (1 / 2))).congr_fderiv
      (by ext v; simp; ring))
/-- Nonnegativity `0 ≤ fhnRightLyapunov ε x` for `0 < ε`. -/
theorem fhnRightLyapunov_nonneg {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ fhnRightLyapunov ε x := by rw [fhnRightLyapunov_apply]; positivity

/-- Strict positivity of `fhnRightLyapunov ε x` away from `fhnRightEq` when `0 < ε`. -/
theorem fhnRightLyapunov_pos_of_ne {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ fhnRightEq) : 0 < fhnRightLyapunov ε x := by
  rw [fhnRightLyapunov_apply]; by_contra hle; push Not at hle
  have h1 : (x 0 - fhnRightEq 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 - fhnRightEq 0), sq_nonneg (x 1 - fhnRightEq 1)]
  have h2 : (x 1 - fhnRightEq 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 - fhnRightEq 0), sq_nonneg (x 1 - fhnRightEq 1)]
  exact hx (by rw [← planarVec_eta x, ← planarVec_eta fhnRightEq, planarVec_inj]; exact
    ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩)

/-- Lower quadratic coercivity bound on `fhnRightLyapunov ε`. -/
theorem mul_norm_sub_sq_le_fhnRightLyapunov (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    min (ε / 2) (1 / 2) * ‖x - fhnRightEq‖ ^ 2 ≤ fhnRightLyapunov ε x := by
  rw [norm_sq_eq_coords, fhnRightLyapunov_apply]; simp only [PiLp.sub_apply]
  nlinarith [min_le_left (ε / 2) (1 / 2), min_le_right (ε / 2) (1 / 2),
    sq_nonneg (x 0 - fhnRightEq 0), sq_nonneg (x 1 - fhnRightEq 1)]

/-- Every sublevel set `{x | fhnRightLyapunov ε x ≤ r}` is compact when `0 < ε`. -/
theorem isCompact_sublevel_fhnRightLyapunov {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | fhnRightLyapunov ε x ≤ r} := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) | fhnRightLyapunov ε x ≤ r} =
      (fun y ↦ y + fhnRightEq) '' {y | fhnGlobalEnergy ε y ≤ r} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hx ↦ ⟨x - fhnRightEq, hx, sub_add_cancel x fhnRightEq⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩; simpa [fhnRightLyapunov_eq_globalEnergy_sub] using hy
  rw [heq]
  exact (isCompact_sublevel_fhnGlobalEnergy hε r).image (continuous_id.add continuous_const)

/-- **Exact Lyapunov-drift identity at `fhnRightEq`** (with exact cross-term cancellation):
`⟪∇ W_R(x), b_FHN(x)⟫ = -(u - u_R)² - 3 u_R (u - u_R)³ - (u - u_R)⁴ - 3 (v - v_R)²`. -/
theorem inner_gradient_fhnRightLyapunov_fhnPaperDrift {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient (fhnRightLyapunov ε) x, fhnPaperDrift ε x⟫_ℝ =
      -(x 0 - fhnRightEq 0) ^ 2 - 3 * fhnRightEq 0 * (x 0 - fhnRightEq 0) ^ 3 -
        (x 0 - fhnRightEq 0) ^ 4 - 3 * (x 1 - fhnRightEq 1) ^ 2 := by
  let du : ℝ := x 0 - fhnRightEq 0; let dv : ℝ := x 1 - fhnRightEq 1
  have hx0 : x 0 = fhnRightEq 0 + du := by dsimp [du]; ring
  have hx1 : x 1 = fhnRightEq 1 + dv := by dsimp [dv]; ring
  have hvR : fhnRightEq 1 = fhnRightEq 0 / 3 := by linarith [three_mul_fhnRightEq_snd]
  have hcubic : -(x 0) ^ 3 + x 0 - x 1 = -du - 3 * fhnRightEq 0 * du ^ 2 - du ^ 3 - dv := by
    rw [hx0, hx1, hvR]; linear_combination (-fhnRightEq 0 - 3 * du) * fhnRightEq_fst_sq
  have hslow : -3 * x 1 + x 0 = -3 * dv + du := by rw [hx0, hx1, hvR]; ring
  rw [gradient_fhnRightLyapunov, fhnPaperDrift_apply, fhnDrift_def, inner_planarVec, hcubic, hslow]
  change ε * du * (ε⁻¹ * (-du - 3 * fhnRightEq 0 * du ^ 2 - du ^ 3 - dv)) +
    dv * (-3 * dv + du) = -du ^ 2 - 3 * fhnRightEq 0 * du ^ 3 - du ^ 4 - 3 * dv ^ 2
  field_simp [hε.ne']; ring

private lemma inner_gradient_fhnRightLyapunov_le_quad {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : fhnRightLyapunov ε x ≤ ε / 48) :
    ⟪gradient (fhnRightLyapunov ε) x, fhnPaperDrift ε x⟫_ℝ ≤
      -(1 / 2) * (x 0 - fhnRightEq 0) ^ 2 - 3 * (x 1 - fhnRightEq 1) ^ 2 := by
  let du : ℝ := x 0 - fhnRightEq 0; let dv : ℝ := x 1 - fhnRightEq 1
  have hdu2 : du ^ 2 ≤ 1 / 24 := by
    have h1 : (ε / 2) * du ^ 2 ≤ ε / 48 := by linarith [fhnRightLyapunov_apply ε x, sq_nonneg dv]
    have h2 : du ^ 2 ≤ (ε / 48) / (ε / 2) := (le_div_iff₀ (half_pos hε)).mpr (by linarith)
    have h3 : (ε / 48) / (ε / 2) = 1 / 24 := by field_simp [hε.ne']; norm_num
    linarith
  have hlin : 0 ≤ 1 / 2 + 3 * fhnRightEq 0 * du := by
    by_contra hneg; push Not at hneg
    have heq : (1 / 2 + 3 * fhnRightEq 0 * du) * (1 / 2 - 3 * fhnRightEq 0 * du) =
        1 / 4 - 6 * du ^ 2 := by linear_combination -9 * du ^ 2 * fhnRightEq_fst_sq
    nlinarith
  have hpoly : 0 ≤ (1 / 2) * du ^ 2 + 3 * fhnRightEq 0 * du ^ 3 + du ^ 4 := by
    rw [show (1 / 2) * du ^ 2 + 3 * fhnRightEq 0 * du ^ 3 + du ^ 4 =
      du ^ 2 * (1 / 2 + 3 * fhnRightEq 0 * du + du ^ 2) by ring]
    exact mul_nonneg (sq_nonneg du) (by linarith [sq_nonneg du])
  rw [inner_gradient_fhnRightLyapunov_fhnPaperDrift hε x]
  change -du ^ 2 - 3 * fhnRightEq 0 * du ^ 3 - du ^ 4 - 3 * dv ^ 2 ≤ -(1 / 2) * du ^ 2 - 3 * dv ^ 2
  linarith

/-- **Strict exponential Lyapunov decay** on `{x | W_R x ≤ ε / 48}` with rate `min ε⁻¹ 6 > 0`. -/
theorem inner_gradient_fhnRightLyapunov_le_neg_mul {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : fhnRightLyapunov ε x ≤ ε / 48) :
    ⟪gradient (fhnRightLyapunov ε) x, fhnPaperDrift ε x⟫_ℝ ≤
      -min ε⁻¹ 6 * fhnRightLyapunov ε x := by
  have hq := inner_gradient_fhnRightLyapunov_le_quad hε hx
  have hc1 : min ε⁻¹ 6 * (ε / 2) ≤ 1 / 2 := by
    calc min ε⁻¹ 6 * (ε / 2) ≤ ε⁻¹ * (ε / 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (half_pos hε).le
      _ = 1 / 2 := by field_simp [hε.ne']
  rw [fhnRightLyapunov_apply]
  nlinarith [min_le_right ε⁻¹ 6, sq_nonneg (x 0 - fhnRightEq 0), sq_nonneg (x 1 - fhnRightEq 1)]

/-- **Hamilton–Jacobi quasipotential subsolution inequality** on `{x | W_R x ≤ ε / 48}`:
for `α ≤ min ((ε ^ 2)⁻¹) 6`, `⟪∇ W_R(x), b_FHN(x)⟫ + (α / 2) ‖∇ W_R(x)‖² ≤ 0`. -/
theorem inner_gradient_fhnRightLyapunov_add_norm_sq_le_zero {ε α : ℝ} (hε : 0 < ε)
    (hα : α ≤ min ((ε ^ 2)⁻¹) 6) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : fhnRightLyapunov ε x ≤ ε / 48) :
    ⟪gradient (fhnRightLyapunov ε) x, fhnPaperDrift ε x⟫_ℝ +
      (α / 2) * ‖gradient (fhnRightLyapunov ε) x‖ ^ 2 ≤ 0 := by
  have hq := inner_gradient_fhnRightLyapunov_le_quad hε hx
  have hnorm : ‖gradient (fhnRightLyapunov ε) x‖ ^ 2 =
      (ε * (x 0 - fhnRightEq 0)) ^ 2 + (x 1 - fhnRightEq 1) ^ 2 := by
    rw [gradient_fhnRightLyapunov, norm_planarVec_sq]
  have hα1 : (α / 2) * ε ^ 2 ≤ 1 / 2 := by
    have h1 : α ≤ (ε ^ 2)⁻¹ := hα.trans (min_le_left _ _)
    calc (α / 2) * ε ^ 2 ≤ ((ε ^ 2)⁻¹ / 2) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
      _ = 1 / 2 := by field_simp [hε.ne']
  have hα2 : α / 2 ≤ 3 := by linarith [hα.trans (min_le_right ((ε ^ 2)⁻¹) 6)]
  have hterm1 : (α / 2) * (ε * (x 0 - fhnRightEq 0)) ^ 2 ≤
      (1 / 2) * (x 0 - fhnRightEq 0) ^ 2 := by
    rw [show (α / 2) * (ε * (x 0 - fhnRightEq 0)) ^ 2 =
      ((α / 2) * ε ^ 2) * (x 0 - fhnRightEq 0) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hα1 (sq_nonneg _)
  rw [hnorm]; nlinarith [sq_nonneg (x 1 - fhnRightEq 1)]

/-- Packaged strict Lyapunov and Hamilton–Jacobi constants `(r₀, c, α)` around `fhnRightEq`. -/
theorem exists_fhnRightLyapunov_strict_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∃ c > 0, ∃ α > 0, IsCompact {x | fhnRightLyapunov ε x ≤ r₀} ∧
      (∀ x, fhnRightLyapunov ε x ≤ r₀ →
        ⟪gradient (fhnRightLyapunov ε) x, fhnPaperDrift ε x⟫_ℝ ≤ -c * fhnRightLyapunov ε x) ∧
      (∀ x, fhnRightLyapunov ε x ≤ r₀ →
        ⟪gradient (fhnRightLyapunov ε) x, fhnPaperDrift ε x⟫_ℝ +
          (α / 2) * ‖gradient (fhnRightLyapunov ε) x‖ ^ 2 ≤ 0) :=
  ⟨ε / 48, by positivity, min ε⁻¹ 6, lt_min (inv_pos.mpr hε) (by norm_num),
    min ((ε ^ 2)⁻¹) 6, lt_min (inv_pos.mpr (sq_pos_of_pos hε)) (by norm_num),
    isCompact_sublevel_fhnRightLyapunov hε (ε / 48),
    fun _ hx ↦ inner_gradient_fhnRightLyapunov_le_neg_mul hε hx,
    fun _ hx ↦ inner_gradient_fhnRightLyapunov_add_norm_sq_le_zero hε le_rfl hx⟩

/-- Strict Lyapunov sublevel inclusion `{x | W_R x < ε / 48} ⊆ basinOfAttraction b_FHN x_R`. -/
theorem sublevel_fhnRightLyapunov_subset_basinOfAttraction {ε : ℝ} (hε : 0 < ε) :
    {x | fhnRightLyapunov ε x < ε / 48} ⊆ basinOfAttraction (fhnPaperDrift ε) fhnRightEq :=
  lyapunov_sublevel_subset_basinOfAttraction (fhnPaperDrift_fhnRightEq ε)
    ((contDiff_fhnPaperDrift ε).of_le le_top) ((contDiff_fhnRightLyapunov ε).of_le le_top)
    (fhnRightLyapunov_fhnRightEq ε) (fun _ hx ↦ fhnRightLyapunov_pos_of_ne hε hx)
    (isCompact_sublevel_fhnRightLyapunov hε (ε / 48)) (lt_min (inv_pos.mpr hε) (by norm_num))
    (fun _ hx ↦ inner_gradient_fhnRightLyapunov_le_neg_mul hε hx)

/-- The basin of attraction of `fhnRightEq` is a neighborhood of `fhnRightEq` for `0 < ε`. -/
theorem basinOfAttraction_fhnRightEq_mem_nhds {ε : ℝ} (hε : 0 < ε) :
    basinOfAttraction (fhnPaperDrift ε) fhnRightEq ∈ nhds fhnRightEq := by
  refine Filter.mem_of_superset ?_ (sublevel_fhnRightLyapunov_subset_basinOfAttraction hε)
  refine (isOpen_lt (contDiff_fhnRightLyapunov ε).continuous continuous_const).mem_nhds ?_
  change fhnRightLyapunov ε fhnRightEq < ε / 48; rw [fhnRightLyapunov_fhnRightEq]; positivity
/-- **Openness of the right basin of attraction** `B_R` for `0 < ε`. -/
theorem isOpen_basinOfAttraction_fhnRightEq {ε : ℝ} (hε : 0 < ε) :
    IsOpen (basinOfAttraction (fhnPaperDrift ε) fhnRightEq) :=
  isOpen_basinOfAttraction_of_nhds ((contDiff_fhnPaperDrift ε).of_le le_top)
    (basinOfAttraction_fhnRightEq_mem_nhds hε)

/-- Odd-symmetry reflection of forward trajectories of `fhnDrift ε β`. -/
theorem isForwardOrbit_neg_fhnDrift (ε β : ℝ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsForwardOrbit (fhnDrift ε β) x₀ γ) :
    IsForwardOrbit (fhnDrift ε β) (-x₀) (fun t ↦ -γ t) := by
  rw [isForwardOrbit_iff] at hγ ⊢
  exact ⟨by rw [hγ.1], hγ.2.1.neg, fun t ht ↦ by rw [fhnDrift_neg]; exact (hγ.2.2 t ht).neg⟩

/-- **Odd-symmetry reflection of basins**: `B_L = -B_R`. -/
theorem basinOfAttraction_fhnLeftEq_eq_neg (ε : ℝ) :
    basinOfAttraction (fhnPaperDrift ε) fhnLeftEq =
      -basinOfAttraction (fhnPaperDrift ε) fhnRightEq := by
  ext x; rw [Set.mem_neg, mem_basinOfAttraction_iff, mem_basinOfAttraction_iff]
  refine ⟨fun ⟨γ, hγ, htend⟩ ↦ ⟨fun t ↦ -γ t, ?_, by simpa [neg_fhnLeftEq] using htend.neg⟩,
    fun ⟨γ, hγ, htend⟩ ↦ ⟨fun t ↦ -γ t, ?_, by simpa [neg_fhnRightEq] using htend.neg⟩⟩
  · rw [fhnPaperDrift_def] at hγ ⊢; exact isForwardOrbit_neg_fhnDrift ε 3 hγ
  · rw [fhnPaperDrift_def] at hγ ⊢; simpa [neg_neg] using isForwardOrbit_neg_fhnDrift ε 3 hγ
/-- **Openness of the left basin of attraction** `B_L` for `0 < ε`. -/
theorem isOpen_basinOfAttraction_fhnLeftEq {ε : ℝ} (hε : 0 < ε) :
    IsOpen (basinOfAttraction (fhnPaperDrift ε) fhnLeftEq) := by
  rw [basinOfAttraction_fhnLeftEq_eq_neg]
  exact (isOpen_basinOfAttraction_fhnRightEq hε).preimage continuous_neg
/-- Disjointness of the right and left basins of attraction `B_R` and `B_L`. -/
theorem disjoint_basinOfAttraction_fhnRightEq_fhnLeftEq (ε : ℝ) :
    Disjoint (basinOfAttraction (fhnPaperDrift ε) fhnRightEq)
      (basinOfAttraction (fhnPaperDrift ε) fhnLeftEq) :=
  disjoint_basinOfAttraction_of_ne (locallyLipschitz_fhnPaperDrift ε) fhnRightEq_ne_fhnLeftEq
/-- The saddle equilibrium `fhnSaddleEq` does not belong to the right basin `B_R`. -/
theorem fhnSaddleEq_notMem_basinOfAttraction_fhnRightEq (ε : ℝ) :
    fhnSaddleEq ∉ basinOfAttraction (fhnPaperDrift ε) fhnRightEq :=
  Set.disjoint_left.mp (disjoint_basinOfAttraction_of_ne (locallyLipschitz_fhnPaperDrift ε)
    fhnRightEq_ne_fhnSaddleEq.symm)
    (self_mem_basinOfAttraction_of_eq_zero (fhnPaperDrift_fhnSaddleEq ε))
/-- The saddle equilibrium `fhnSaddleEq` does not belong to the left basin `B_L`. -/
theorem fhnSaddleEq_notMem_basinOfAttraction_fhnLeftEq (ε : ℝ) :
    fhnSaddleEq ∉ basinOfAttraction (fhnPaperDrift ε) fhnLeftEq :=
  Set.disjoint_left.mp (disjoint_basinOfAttraction_of_ne (locallyLipschitz_fhnPaperDrift ε)
    fhnLeftEq_ne_fhnSaddleEq.symm)
    (self_mem_basinOfAttraction_of_eq_zero (fhnPaperDrift_fhnSaddleEq ε))
end LocalLyapunovAndBasins

/-! ### 3. Critical Manifold $C_0$, Stability Branches, Fold Bifurcations, and Inverse Limit -/

section CriticalManifold
/-- The fast-slow critical manifold `C_0 = {(u, v) ∈ ℝ² | v = -u³ + u}` as `ε → 0`. -/
def fhnCriticalManifold : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = -(x 0) ^ 3 + x 0}
theorem fhnCriticalManifold_def : fhnCriticalManifold = {x | x 1 = -(x 0) ^ 3 + x 0} := by rfl
@[simp, grind =] theorem mem_fhnCriticalManifold_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fhnCriticalManifold ↔ x 1 = -(x 0) ^ 3 + x 0 := by rfl
/-- For `ε ≠ 0`, `C_0` is the exact fast-nullcline `{x | (fhnDrift ε β x) 0 = 0}`. -/
theorem fhnDrift_fst_eq_zero_iff_mem_criticalManifold {ε : ℝ} (hε : ε ≠ 0) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : fhnDrift ε β x 0 = 0 ↔ x ∈ fhnCriticalManifold := by
  rw [fhnDrift_fst, mul_eq_zero, or_iff_right (inv_ne_zero hε), mem_fhnCriticalManifold_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Positive fold parameter `v_f^+ = √(4 / 27) = √(4 / 3³)` of `C_0`. -/
noncomputable def fhnFoldPos : ℝ := Real.sqrt (4 / 27)
/-- Negative fold parameter `v_f^- = -√(4 / 27) = -√(4 / 3³)` of `C_0`. -/
noncomputable def fhnFoldNeg : ℝ := -Real.sqrt (4 / 27)
/-- Positive fold point `(1 / √3, v_f^+)` on `C_0`. -/
noncomputable def fhnFoldPointPos : EuclideanSpace ℝ (Fin 2) :=
  planarVec (1 / Real.sqrt 3) fhnFoldPos
/-- Negative fold point `(-1 / √3, v_f^-)` on `C_0`. -/
noncomputable def fhnFoldPointNeg : EuclideanSpace ℝ (Fin 2) :=
  planarVec (-(1 / Real.sqrt 3)) fhnFoldNeg

theorem fhnFoldPos_def : fhnFoldPos = Real.sqrt (4 / 27) := by rfl
theorem fhnFoldNeg_def : fhnFoldNeg = -Real.sqrt (4 / 27) := by rfl
@[simp, grind =] theorem neg_fhnFoldPos : -fhnFoldPos = fhnFoldNeg := by rfl
@[simp, grind =] theorem neg_fhnFoldNeg : -fhnFoldNeg = fhnFoldPos := neg_neg _
theorem fhnFoldPointPos_def : fhnFoldPointPos = planarVec (1 / Real.sqrt 3) fhnFoldPos := by rfl
theorem fhnFoldPointNeg_def :
    fhnFoldPointNeg = planarVec (-(1 / Real.sqrt 3)) fhnFoldNeg := by rfl
@[simp, grind =] theorem fhnFoldPointPos_fst : fhnFoldPointPos 0 = 1 / Real.sqrt 3 := by rfl
@[simp, grind =] theorem fhnFoldPointPos_snd : fhnFoldPointPos 1 = fhnFoldPos := by rfl
@[simp, grind =] theorem fhnFoldPointNeg_fst : fhnFoldPointNeg 0 = -(1 / Real.sqrt 3) := by rfl
@[simp, grind =] theorem fhnFoldPointNeg_snd : fhnFoldPointNeg 1 = fhnFoldNeg := by rfl
/-- Exact match with the paper's fold notation `√(4 / 3³)`. -/
theorem fhnFoldPos_eq_paper_form : fhnFoldPos = Real.sqrt (4 / 3 ^ 3) := by
  rw [fhnFoldPos_def]; norm_num
/-- Strict positivity `0 < fhnFoldPos` of the positive fold parameter. -/
theorem fhnFoldPos_pos : 0 < fhnFoldPos := by
  rw [fhnFoldPos_def]; exact Real.sqrt_pos.mpr (by norm_num)
/-- Algebraic identity `fhnFoldPos = 2 / (3 √3)`. -/
theorem fhnFoldPos_eq_two_div_three_sqrt_three : fhnFoldPos = 2 / (3 * Real.sqrt 3) := by
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [fhnFoldPos_def, ← Real.sqrt_sq (by positivity : 0 ≤ 2 / (3 * Real.sqrt 3))]
  congr 1; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- First derivative `∂_u (-u³ + u - v) = 1 - 3 u²` of the fast cubic subsystem. -/
theorem deriv_fhnFastCubic (u v : ℝ) : deriv (fun w : ℝ ↦ -w ^ 3 + w - v) u = 1 - 3 * u ^ 2 :=
  ((((hasDerivAt_pow 3 u).neg.add (hasDerivAt_id u)).sub_const v).congr_deriv
    (by simp; ring)).deriv
/-- Second derivative `∂_u (1 - 3 u²) = -6 u` of the fast cubic subsystem. -/
theorem deriv_fhnFastCubic_deriv (u : ℝ) : deriv (fun w : ℝ ↦ 1 - 3 * w ^ 2) u = -6 * u :=
  (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 3)).congr_deriv
    (by ring)).deriv
/-- Stable outer branches of `C_0`: `1 - 3 u² < 0 ↔ 1 / √3 < |u|`. -/
theorem fhnFastDeriv_lt_zero_iff {u : ℝ} : 1 - 3 * u ^ 2 < 0 ↔ 1 / Real.sqrt 3 < |u| := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [← abs_of_pos (one_div_pos.mpr hs3), ← sq_lt_sq, hsq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Unstable middle branch of `C_0`: `0 < 1 - 3 u² ↔ |u| < 1 / √3`. -/
theorem fhnFastDeriv_pos_iff {u : ℝ} : 0 < 1 - 3 * u ^ 2 ↔ |u| < 1 / Real.sqrt 3 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [← abs_of_pos (one_div_pos.mpr hs3), ← sq_lt_sq, hsq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `fhnRightEq` lies on the stable right outer branch of `C_0`. -/
theorem fhnRightEq_mem_stable_branch :
    fhnRightEq ∈ fhnCriticalManifold ∧ 1 / Real.sqrt 3 < |fhnRightEq 0| ∧
      1 - 3 * fhnRightEq 0 ^ 2 < 0 := by
  have h0 : fhnPaperDrift 1 fhnRightEq 0 = 0 := by simp
  have hd : 1 - 3 * fhnRightEq 0 ^ 2 < 0 := by rw [fhnRightEq_fst_sq]; norm_num
  exact ⟨(fhnDrift_fst_eq_zero_iff_mem_criticalManifold one_ne_zero 3 fhnRightEq).mp h0,
    fhnFastDeriv_lt_zero_iff.mp hd, hd⟩
/-- `fhnLeftEq` lies on the stable left outer branch of `C_0`. -/
theorem fhnLeftEq_mem_stable_branch :
    fhnLeftEq ∈ fhnCriticalManifold ∧ 1 / Real.sqrt 3 < |fhnLeftEq 0| ∧
      1 - 3 * fhnLeftEq 0 ^ 2 < 0 := by
  have h0 : fhnPaperDrift 1 fhnLeftEq 0 = 0 := by simp
  have hd : 1 - 3 * fhnLeftEq 0 ^ 2 < 0 := by
    rw [fhnLeftEq_def, PiLp.neg_apply, neg_sq, fhnRightEq_fst_sq]; norm_num
  exact ⟨(fhnDrift_fst_eq_zero_iff_mem_criticalManifold one_ne_zero 3 fhnLeftEq).mp h0,
    fhnFastDeriv_lt_zero_iff.mp hd, hd⟩
/-- `fhnSaddleEq` lies on the unstable middle branch of `C_0`. -/
theorem fhnSaddleEq_mem_unstable_branch :
    fhnSaddleEq ∈ fhnCriticalManifold ∧ |fhnSaddleEq 0| < 1 / Real.sqrt 3 ∧
      0 < 1 - 3 * fhnSaddleEq 0 ^ 2 := by
  have hd : 0 < 1 - 3 * fhnSaddleEq 0 ^ 2 := by simp
  exact ⟨by simp, fhnFastDeriv_pos_iff.mp hd, hd⟩

private lemma fhnCubic_sub_foldPos (u : ℝ) :
    -u ^ 3 + u - fhnFoldPos = -(u - 1 / Real.sqrt 3) ^ 2 * (u + 2 / Real.sqrt 3) := by
  let u0 : ℝ := 1 / Real.sqrt 3
  have hu0_sq : u0 ^ 2 = 1 / 3 := by dsimp [u0]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hfp : fhnFoldPos = (2 / 3) * u0 := by
    rw [fhnFoldPos_eq_two_div_three_sqrt_three]; dsimp [u0]; ring
  have h2 : 2 / Real.sqrt 3 = 2 * u0 := by dsimp [u0]; ring
  rw [hfp, h2]; change -u ^ 3 + u - 2 / 3 * u0 = -(u - u0) ^ 2 * (u + 2 * u0)
  linear_combination (-3 * u + 2 * u0) * hu0_sq
private lemma fhnCubic_add_foldPos (u : ℝ) :
    -u ^ 3 + u + fhnFoldPos = -(u + 1 / Real.sqrt 3) ^ 2 * (u - 2 / Real.sqrt 3) := by
  linear_combination -fhnCubic_sub_foldPos (-u)
private lemma fhnCubic_eval_folds :
    (-(1 / Real.sqrt 3) ^ 3 + 1 / Real.sqrt 3 = fhnFoldPos) ∧
    (-(-(1 / Real.sqrt 3)) ^ 3 + (-(1 / Real.sqrt 3)) = -fhnFoldPos) ∧
    (-(2 / Real.sqrt 3) ^ 3 + 2 / Real.sqrt 3 = -fhnFoldPos) ∧
    (-(-(2 / Real.sqrt 3)) ^ 3 + (-(2 / Real.sqrt 3)) = fhnFoldPos) :=
  ⟨by linarith [fhnCubic_sub_foldPos (1 / Real.sqrt 3)],
   by linarith [fhnCubic_add_foldPos (-(1 / Real.sqrt 3))],
   by linarith [fhnCubic_add_foldPos (2 / Real.sqrt 3)],
   by linarith [fhnCubic_sub_foldPos (-(2 / Real.sqrt 3))]⟩

/-- Exact characterization of the two non-degenerate fold bifurcation points on `C_0`. -/
theorem fhnFoldPoints_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ fhnCriticalManifold ∧ 1 - 3 * (x 0) ^ 2 = 0) ↔
      x = fhnFoldPointPos ∨ x = fhnFoldPointNeg := by
  have hu_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨hpos, hneg, -, -⟩ := fhnCubic_eval_folds
  refine ⟨fun ⟨hc, hd⟩ ↦ ?_, ?_⟩
  · rw [mem_fhnCriticalManifold_iff] at hc
    have hsq : (x 0) ^ 2 = (1 / Real.sqrt 3) ^ 2 := by rw [hu_sq]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hu | hu
    · left; rw [← planarVec_eta x, fhnFoldPointPos_def, planarVec_inj]
      exact ⟨hu, by rw [hc, hu, hpos]⟩
    · right; rw [← planarVec_eta x, fhnFoldPointNeg_def, planarVec_inj]
      exact ⟨hu, by rw [hc, hu, hneg, neg_fhnFoldPos]⟩
  · rintro (rfl | rfl)
    · rw [mem_fhnCriticalManifold_iff, fhnFoldPointPos_fst, fhnFoldPointPos_snd]
      exact ⟨hpos.symm, by linarith⟩
    · rw [mem_fhnCriticalManifold_iff, fhnFoldPointNeg_fst, fhnFoldPointNeg_snd, ← neg_fhnFoldPos]
      exact ⟨hneg.symm, by rw [neg_sq]; linarith⟩

/-- Non-vanishing quadratic tangency (`-6 u ≠ 0`) at both fold bifurcation points. -/
theorem fhnFoldPoints_second_deriv_ne_zero :
    -6 * fhnFoldPointPos 0 ≠ 0 ∧ -6 * fhnFoldPointNeg 0 ≠ 0 := by
  have hp : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  rw [fhnFoldPointPos_fst, fhnFoldPointNeg_fst]; exact ⟨by linarith, by linarith⟩

private lemma continuous_fhnCubic : Continuous (fun u : ℝ ↦ -u ^ 3 + u) :=
  ((continuous_pow 3).neg).add continuous_id
private lemma ncard_fhnCubic_roots_neg (v : ℝ) :
    {u : ℝ | -u ^ 3 + u = -v}.ncard = {u : ℝ | -u ^ 3 + u = v}.ncard := by
  have himg : (fun u : ℝ ↦ -u) '' {u : ℝ | -u ^ 3 + u = v} = {u : ℝ | -u ^ 3 + u = -v} := by
    ext u; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw, hwu⟩ ↦ by subst hwu; linarith, fun hu ↦ ⟨-u, by linarith, neg_neg u⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ neg_injective]

/-- **Root-count trichotomy (sub-fold regime `|v| < v_f^+`)**: `{u : ℝ | -u³ + u = v}` has
exactly `3` distinct real roots. -/
theorem ncard_fhnCubic_roots_of_abs_lt {v : ℝ} (hv : |v| < fhnFoldPos) :
    {u : ℝ | -u ^ 3 + u = v}.ncard = 3 := by
  obtain ⟨hv_gt, hv_lt⟩ := abs_lt.mp hv
  let u0 : ℝ := 1 / Real.sqrt 3
  have hu0 : 0 < u0 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h2u0 : 2 / Real.sqrt 3 = 2 * u0 := by dsimp [u0]; ring
  obtain ⟨hP_pos, hP_neg, hP_2pos, hP_2neg⟩ := fhnCubic_eval_folds; rw [h2u0] at hP_2pos hP_2neg
  let P : ℝ → ℝ := fun u ↦ -u ^ 3 + u
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ : ∃ r₁ ∈ Set.Icc (-(2 * u0)) (-u0), P r₁ = v :=
    isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr (by linarith))
      (left_mem_Icc.mpr (by linarith)) continuous_fhnCubic.continuousOn
      ⟨by dsimp [P, u0]; linarith, by dsimp [P, u0]; linarith⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ : ∃ r₂ ∈ Set.Icc (-u0) u0, P r₂ = v :=
    isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith)) continuous_fhnCubic.continuousOn
      ⟨by dsimp [P, u0]; linarith, by dsimp [P, u0]; linarith⟩
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ : ∃ r₃ ∈ Set.Icc u0 (2 * u0), P r₃ = v :=
    isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr (by linarith))
      (left_mem_Icc.mpr (by linarith)) continuous_fhnCubic.continuousOn
      ⟨by dsimp [P, u0]; linarith, by dsimp [P, u0]; linarith⟩
  have h12 : r₁ < r₂ :=
    (hr₁_mem.2.lt_of_ne fun h ↦ by dsimp [P, u0] at hr₁_eq h; linarith [h ▸ hr₁_eq]).trans
      (hr₂_mem.1.lt_of_ne' fun h ↦ by dsimp [P, u0] at hr₂_eq h; linarith [h ▸ hr₂_eq])
  have h23 : r₂ < r₃ :=
    (hr₂_mem.2.lt_of_ne fun h ↦ by dsimp [P, u0] at hr₂_eq h; linarith [h ▸ hr₂_eq]).trans
      (hr₃_mem.1.lt_of_ne' fun h ↦ by dsimp [P, u0] at hr₃_eq h; linarith [h ▸ hr₃_eq])
  have h13 : r₁ < r₃ := h12.trans h23
  have hquad12 : r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2 - 1 = 0 :=
    (mul_eq_zero.mp (by dsimp [P] at hr₁_eq hr₂_eq; linarith :
      (r₂ - r₁) * (r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2 - 1) = 0)).resolve_left (sub_ne_zero.mpr h12.ne')
  have hsum : r₁ + r₂ + r₃ = 0 := by
    have hd : (r₃ - r₁) * (r₃ - r₂) * (r₁ + r₂ + r₃) = 0 := by
      dsimp [P] at hr₁_eq hr₃_eq; linear_combination hr₁_eq - hr₃_eq - (r₃ - r₁) * hquad12
    exact (mul_eq_zero.mp hd).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr h13.ne') (sub_ne_zero.mpr h23.ne'))
  have hset : {u : ℝ | -u ^ 3 + u = v} = {r₁, r₂, r₃} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hfac : (-u ^ 3 + u) - v = -(u - r₁) * (u - r₂) * (u - r₃) := by
      dsimp [P] at hr₁_eq
      linear_combination hr₁_eq - (u - r₁) * hquad12 - (u - r₁) * (u - r₂) * hsum
    refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
    rcases mul_eq_zero.mp (by linarith : -(u - r₁) * (u - r₂) * (u - r₃) = 0) with h12' | h3'
    · rcases mul_eq_zero.mp h12' with h1' | h2'
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  rw [hset, Set.ncard_insert_of_notMem (by simp [h12.ne, h13.ne]), Set.ncard_pair h23.ne]

private lemma ncard_fhnCubic_roots_foldPos : {u : ℝ | -u ^ 3 + u = fhnFoldPos}.ncard = 2 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu0 : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr hs3
  have hp : 0 < 2 / Real.sqrt 3 := div_pos two_pos hs3
  have hset : {u : ℝ | -u ^ 3 + u = fhnFoldPos} = {1 / Real.sqrt 3, -(2 / Real.sqrt 3)} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hfac := fhnCubic_sub_foldPos u
    refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> linarith⟩
    rcases mul_eq_zero.mp (by linarith : -(u - 1 / Real.sqrt 3) ^ 2 *
      (u + 2 / Real.sqrt 3) = 0) with h1 | h2
    · left; nlinarith [sq_eq_zero_iff.mp (neg_eq_zero.mp h1)]
    · right; linarith
  rw [hset, Set.ncard_pair (by linarith)]

/-- **Root-count trichotomy (fold regime `|v| = v_f^+`)**: `{u : ℝ | -u³ + u = v}` has
exactly `2` distinct real roots. -/
theorem ncard_fhnCubic_roots_of_abs_eq {v : ℝ} (hv : |v| = fhnFoldPos) :
    {u : ℝ | -u ^ 3 + u = v}.ncard = 2 := by
  rcases eq_or_eq_neg_of_abs_eq hv with rfl | rfl
  · exact ncard_fhnCubic_roots_foldPos
  · rw [ncard_fhnCubic_roots_neg]; exact ncard_fhnCubic_roots_foldPos

private lemma ncard_fhnCubic_roots_of_gt_foldPos {v : ℝ} (hv : fhnFoldPos < v) :
    {u : ℝ | -u ^ 3 + u = v}.ncard = 1 := by
  let u0 : ℝ := 1 / Real.sqrt 3
  have hu0 : 0 < u0 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hu0_sq : u0 ^ 2 = 1 / 3 := by dsimp [u0]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h2u0 : 2 / Real.sqrt 3 = 2 * u0 := by dsimp [u0]; ring
  obtain ⟨-, -, -, hP_2neg⟩ := fhnCubic_eval_folds; rw [h2u0] at hP_2neg
  let M : ℝ := max (2 * u0) (v + 2)
  have hM_ge2 : 2 ≤ M := (by linarith [fhnFoldPos_pos] : 2 ≤ v + 2).trans (le_max_right _ _)
  have hM_u : -M ≤ -(2 * u0) := neg_le_neg (le_max_left (2 * u0) (v + 2))
  let P : ℝ → ℝ := fun u ↦ -u ^ 3 + u
  have hP_left : v ≤ P (-M) := by
    have hM2 : 4 ≤ M ^ 2 := by nlinarith
    have hPM : P (-M) = M * (M ^ 2 - 1) := by dsimp [P]; ring
    linarith [le_max_right (2 * u0) (v + 2), show 3 * M ≤ M * (M ^ 2 - 1) by nlinarith]
  obtain ⟨r, -, hr_eq⟩ : ∃ r ∈ Set.Icc (-M) (-(2 * u0)), P r = v :=
    isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr hM_u) (left_mem_Icc.mpr hM_u)
      continuous_fhnCubic.continuousOn ⟨by linarith, hP_left⟩
  have hbound (u : ℝ) (hu : -u ^ 3 + u = v) : u < -2 * u0 := by
    by_contra hge; push Not at hge
    have hfac := fhnCubic_sub_foldPos u; rw [h2u0] at hfac
    linarith [mul_nonneg (sq_nonneg (u - 1 / Real.sqrt 3)) (by linarith : 0 ≤ u + 2 * u0)]
  have hr_lt : r < -2 * u0 := hbound r hr_eq
  have hset : {u : ℝ | -u ^ 3 + u = v} = {r} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hr_eq⟩
    have hu_lt : u < -2 * u0 := hbound u hu
    have hdiff : (r - u) * (u ^ 2 + u * r + r ^ 2 - 1) = 0 := by dsimp [P] at hr_eq; linarith
    have hquad_pos : 0 < u ^ 2 + u * r + r ^ 2 - 1 := by
      have hu2 : u0 ^ 2 < u ^ 2 := by nlinarith
      have hr2 : u0 ^ 2 < r ^ 2 := by nlinarith
      have hur : u0 ^ 2 < u * r := by nlinarith
      linarith [hu0_sq]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hquad_pos.ne')).symm
  rw [hset, Set.ncard_singleton]

/-- **Root-count trichotomy (super-fold regime `v_f^+ < |v|`)**: `{u : ℝ | -u³ + u = v}` has
a unique real root (`ncard = 1`). -/
theorem ncard_fhnCubic_roots_of_abs_gt {v : ℝ} (hv : fhnFoldPos < |v|) :
    {u : ℝ | -u ^ 3 + u = v}.ncard = 1 := by
  rcases lt_abs.mp hv with hgt | hlt
  · exact ncard_fhnCubic_roots_of_gt_foldPos hgt
  · rw [← ncard_fhnCubic_roots_neg]; exact ncard_fhnCubic_roots_of_gt_foldPos hlt

/-- The inverse slow-fast critical manifold `{(u, v) ∈ ℝ² | β v = u}` in the limit `1/ε → 0`. -/
def fhnInverseManifold (β : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | β * x 1 = x 0}
theorem fhnInverseManifold_def (β : ℝ) : fhnInverseManifold β = {x | β * x 1 = x 0} := by rfl
@[simp, grind =] theorem mem_fhnInverseManifold_iff (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fhnInverseManifold β ↔ β * x 1 = x 0 := by rfl
/-- `fhnInverseManifold β` is the exact nullcline `{x | (fhnDrift ε β x) 1 = 0}`. -/
theorem fhnDrift_snd_eq_zero_iff_mem_inverseManifold (ε β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fhnDrift ε β x 1 = 0 ↔ x ∈ fhnInverseManifold β := by
  rw [fhnDrift_snd, mem_fhnInverseManifold_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- For `0 < β`, every frozen-`u` fiber `(u, u / β)` lies on `fhnInverseManifold β`. -/
theorem planarVec_div_mem_fhnInverseManifold {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    planarVec u (u / β) ∈ fhnInverseManifold β := by
  rw [mem_fhnInverseManifold_iff, planarVec_fst, planarVec_snd]; exact mul_div_cancel₀ u hβ.ne'

/-- **Global exponential stability of the inverse critical manifold `β v = u`** (`0 < β`):
every solution `v` on `[0, ∞)` of `v'(t) = -β v(t) + u` satisfies
`v(t) - u / β = (v(0) - u / β) exp(-β t)` and converges globally to `u / β` as `t → ∞`. -/
theorem fhnSlowSubsys_exp_stability {β : ℝ} (hβ : 0 < β) (u : ℝ) {v : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (-β * v t + u) (Set.Ici 0) t) :
    (∀ t ∈ Set.Ici (0 : ℝ), v t - u / β = (v 0 - u / β) * Real.exp (-β * t)) ∧
      Filter.Tendsto (fun t ↦ planarVec u (v t)) Filter.atTop (nhds (planarVec u (u / β))) := by
  let g : ℝ → ℝ := fun t ↦ (v t - u / β) * Real.exp (β * t)
  have hg : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun s ↦ v s - u / β) (-β * v t + u) (Set.Ici 0) t := by
      simpa using (hv t ht).sub_const (u / β)
    have h2 : HasDerivWithinAt (fun s ↦ Real.exp (β * s)) (Real.exp (β * t) * β)
        (Set.Ici 0) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul β).exp).hasDerivWithinAt
    exact (h1.mul h2).congr_deriv
      (by linear_combination -Real.exp (β * t) * (mul_div_cancel₀ u hβ.ne'))
  have hformula (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
      v t - u / β = (v 0 - u / β) * Real.exp (-β * t) := by
    have h0 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
      (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
    have hgt : g t * Real.exp (-β * t) = v t - u / β := by
      dsimp [g]; rw [mul_assoc, ← Real.exp_add, show β * t + -β * t = 0 by ring,
        Real.exp_zero, mul_one]
    rw [← hgt, h0]; simp [g]
  refine ⟨hformula, ?_⟩
  have hexp : Filter.Tendsto (fun t : ℝ ↦ u / β + (v 0 - u / β) * Real.exp (-β * t))
      Filter.atTop (nhds (u / β)) := by
    simpa using tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))).const_mul (v 0 - u / β))
  have hv_tend : Filter.Tendsto v Filter.atTop (nhds (u / β)) := by
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; linarith [hformula t ht]
  exact ((contDiff_planarVec contDiff_const contDiff_id (n := ⊤)).continuous.tendsto
    (u / β)).comp hv_tend
end CriticalManifold

/-! ### 4. Saddle Eigenvalue Ratio $\mu(\varepsilon, \beta)$ and Timescale Separation -/

section SaddleRatio
/-- The `2 × 2` Jacobian matrix `Db_{ε, β}(0, 0)` of the FHN drift at `fhnSaddleEq`. -/
noncomputable def fhnSaddleMatrix (ε β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMatrix (fhnDrift ε β) fhnSaddleEq
/-- The saddle eigenvalue ratio `μ(ε, β) = |λ_-| / λ_+` of the FHN model at `fhnSaddleEq`. -/
noncomputable def fhnMu (ε β : ℝ) : ℝ := saddleEigRatio (fhnSaddleMatrix ε β)

theorem fhnSaddleMatrix_def (ε β : ℝ) :
    fhnSaddleMatrix ε β = jacobianMatrix (fhnDrift ε β) fhnSaddleEq := by rfl
theorem fhnMu_def (ε β : ℝ) : fhnMu ε β = saddleEigRatio (fhnSaddleMatrix ε β) := by rfl
@[grind =] theorem fhnMu_apply (ε β : ℝ) :
    fhnMu ε β = saddleEigRatio (fhnSaddleMatrix ε β) := by rfl
/-- Explicit `2 × 2` matrix entries `[[ε⁻¹, -ε⁻¹], [1, -β]]` of `fhnSaddleMatrix ε β`. -/
theorem fhnSaddleMatrix_eq (ε β : ℝ) :
    fhnSaddleMatrix ε β = Matrix.of ![![ε⁻¹, -ε⁻¹], ![1, -β]] := by
  rw [fhnSaddleMatrix_def, jacobianMatrix_fhnDrift]; simp
/-- Determinant `det(Db_{ε, β}(0)) = -(β - 1) / ε` of the saddle Jacobian matrix. -/
@[simp, grind =] theorem det_fhnSaddleMatrix (ε β : ℝ) :
    (fhnSaddleMatrix ε β).det = -(β - 1) / ε := by
  rw [fhnSaddleMatrix_eq, Matrix.det_fin_two]; simp [div_eq_mul_inv]; ring
/-- For `0 < ε` and `1 < β`, `fhnSaddleMatrix ε β` has strictly negative determinant. -/
theorem det_fhnSaddleMatrix_lt_zero {ε β : ℝ} (hε : 0 < ε) (hβ : 1 < β) :
    (fhnSaddleMatrix ε β).det < 0 := by
  rw [det_fhnSaddleMatrix]; exact div_neg_of_neg_of_pos (by linarith) hε
/-- Trace `tr(Db_{ε, β}(0)) = ε⁻¹ - β` of the saddle Jacobian matrix. -/
@[simp, grind =] theorem trace_fhnSaddleMatrix (ε β : ℝ) :
    (fhnSaddleMatrix ε β).trace = ε⁻¹ - β := by
  rw [fhnSaddleMatrix_eq, Matrix.trace_fin_two]; simp [sub_eq_add_neg]
/-- Identity `tr(Db_{ε, β}(0)) = ∇ · b_{ε, β}(x_M)` connecting saddle trace and divergence. -/
theorem trace_fhnSaddleMatrix_eq_vecFieldDiv (ε β : ℝ) :
    (fhnSaddleMatrix ε β).trace = vecFieldDiv (fhnDrift ε β) fhnSaddleEq := by
  rw [fhnSaddleMatrix_def, trace_jacobianMatrix_eq_vecFieldDiv]
/-- Explicit discriminant `(ε⁻¹ - β)² + 4 (β - 1) / ε` at the saddle. -/
theorem planarDiscriminant_fhnSaddleMatrix (ε β : ℝ) :
    planarDiscriminant (fhnSaddleMatrix ε β) = (ε⁻¹ - β) ^ 2 + 4 * (β - 1) / ε := by
  rw [planarDiscriminant_apply, trace_fhnSaddleMatrix, det_fhnSaddleMatrix]; ring
/-- Strict positivity `0 < μ(ε, β)` in the bistable regime `0 < ε`, `1 < β`. -/
theorem fhnMu_pos {ε β : ℝ} (hε : 0 < ε) (hβ : 1 < β) : 0 < fhnMu ε β :=
  saddleEigRatio_pos (det_fhnSaddleMatrix_lt_zero hε hβ)

/-- **Saddle-avoidance parameter characterization (`μ < 1 ↔ ε < 1 / β`)** (`0 < ε`, `1 < β`). -/
theorem fhnMu_lt_one_iff {ε β : ℝ} (hε : 0 < ε) (hβ : 1 < β) :
    fhnMu ε β < 1 ↔ ε < 1 / β := by
  rw [fhnMu_apply, saddleEigRatio_lt_one_iff_trace_pos (det_fhnSaddleMatrix_lt_zero hε hβ),
    trace_fhnSaddleMatrix, sub_pos, lt_inv_comm₀ (zero_lt_one.trans hβ) hε, one_div]
/-- **Saddle-avoidance divergence characterization**: `μ(ε, β) < 1` iff `∇ · b_{ε, β}(x_M) > 0`. -/
theorem fhnMu_lt_one_iff_div_pos {ε β : ℝ} (hε : 0 < ε) (hβ : 1 < β) :
    fhnMu ε β < 1 ↔ 0 < vecFieldDiv (fhnDrift ε β) fhnSaddleEq := by
  rw [fhnMu_apply, saddleEigRatio_lt_one_iff_trace_pos (det_fhnSaddleMatrix_lt_zero hε hβ),
    trace_fhnSaddleMatrix_eq_vecFieldDiv]
/-- Critical trace-zero threshold `μ(ε, β) = 1 ↔ ε = 1 / β` (`0 < ε`, `1 < β`). -/
theorem fhnMu_eq_one_iff {ε β : ℝ} (hε : 0 < ε) (hβ : 1 < β) :
    fhnMu ε β = 1 ↔ ε = 1 / β := by
  rw [fhnMu_apply, saddleEigRatio_eq_one_iff_trace_eq_zero (det_fhnSaddleMatrix_lt_zero hε hβ),
    trace_fhnSaddleMatrix, sub_eq_zero, inv_eq_iff_eq_inv, one_div, eq_comm]
/-- Classical saddle-crossing regime `1 < μ(ε, β) ↔ 1 / β < ε` (`0 < ε`, `1 < β`). -/
theorem one_lt_fhnMu_iff {ε β : ℝ} (hε : 0 < ε) (hβ : 1 < β) :
    1 < fhnMu ε β ↔ 1 / β < ε := by
  rw [fhnMu_apply, one_lt_saddleEigRatio_iff_trace_neg (det_fhnSaddleMatrix_lt_zero hε hβ),
    trace_fhnSaddleMatrix, sub_neg, inv_lt_comm₀ hε (zero_lt_one.trans hβ), one_div]

/-- **Fast-slow asymptotic scaling (`ε → 0⁺`)**: for `1 < β`, `μ(ε, β) / ε → β - 1`. -/
theorem tendsto_fhnMu_div_eps_nhdsWithin_zero {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto (fun ε ↦ fhnMu ε β / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (β - 1)) := by
  let g : ℝ → ℝ := fun ε ↦ ((1 - β * ε) + Real.sqrt ((1 - β * ε) ^ 2 + 4 * (β - 1) * ε)) / 2
  have hg_cont : Continuous g :=
    (((continuous_const.sub (continuous_const.mul continuous_id)).add (Real.continuous_sqrt.comp
      (((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).add
        (continuous_const.mul continuous_id)))).div_const 2)
  have hg0 : g 0 = 1 := by simp [g]
  have hlim : Filter.Tendsto (fun ε ↦ (β - 1) / (g ε) ^ 2) (nhds 0) (nhds (β - 1)) := by
    simp_rw [div_eq_mul_inv]
    simpa [hg0] using (((hg_cont.tendsto 0).pow 2).inv₀ (by simp [hg0])).const_mul (β - 1)
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hdet := det_fhnSaddleMatrix_lt_zero hε hβ
  have hpos := saddlePosEig_pos hdet; have hneg := saddleNegEig_lt_zero hdet
  have hvieta := saddlePosEig_mul_saddleNegEig hdet; rw [det_fhnSaddleMatrix] at hvieta
  have hg_eq : ε * saddlePosEig (fhnSaddleMatrix ε β) = g ε := by
    rw [saddlePosEig_apply, trace_fhnSaddleMatrix, planarDiscriminant_fhnSaddleMatrix]
    have hsq : ε * Real.sqrt ((ε⁻¹ - β) ^ 2 + 4 * (β - 1) / ε) =
        Real.sqrt ((1 - β * ε) ^ 2 + 4 * (β - 1) * ε) := by
      rw [← Real.sqrt_sq hε.le, ← Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
      congr 1; field_simp [hε.ne']
    dsimp [g]
    calc ε * ((ε⁻¹ - β + Real.sqrt ((ε⁻¹ - β) ^ 2 + 4 * (β - 1) / ε)) / 2)
        = (ε * (ε⁻¹ - β) + ε * Real.sqrt ((ε⁻¹ - β) ^ 2 + 4 * (β - 1) / ε)) / 2 := by ring
      _ = (1 - β * ε + Real.sqrt ((1 - β * ε) ^ 2 + 4 * (β - 1) * ε)) / 2 := by
        rw [hsq]; congr 2; field_simp [hε.ne']
  have hneg_eq : -saddleNegEig (fhnSaddleMatrix ε β) =
      ((β - 1) / ε) / saddlePosEig (fhnSaddleMatrix ε β) := by
    field_simp [hpos.ne', hε.ne'] at hvieta ⊢; linear_combination -hvieta
  rw [fhnMu_apply, saddleEigRatio_apply, abs_of_neg hneg, hneg_eq, ← hg_eq]
  field_simp [hε.ne', hpos.ne']

/-- **Paper fast-slow asymptotic (`β = 3`)**: `μ(ε, 3) / ε → 2` (`μ ≈ 2 ε`) as `ε → 0⁺`. -/
theorem tendsto_fhnMu_three_div_eps_nhdsWithin_zero :
    Filter.Tendsto (fun ε ↦ fhnMu ε 3 / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  simpa [show (3 : ℝ) - 1 = 2 by norm_num] using
    tendsto_fhnMu_div_eps_nhdsWithin_zero (β := 3) (by norm_num)

/-- **Inverse slow-fast asymptotic (`1/ε → 0`, i.e., `ε → ∞`)**: for `1 < β`,
`μ(ε, β) / ε → β² / (β - 1)` as `ε → ∞`. -/
theorem tendsto_fhnMu_div_eps_atTop {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto (fun ε ↦ fhnMu ε β / ε) Filter.atTop (nhds (β ^ 2 / (β - 1))) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hβ1 : 0 < β - 1 := by linarith
  let h : ℝ → ℝ := fun r ↦ (Real.sqrt ((r - β) ^ 2 + 4 * (β - 1) * r) - (r - β)) / 2
  have hh_cont : Continuous h :=
    (((Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).pow 2).add
      (continuous_const.mul continuous_id))).sub (continuous_id.sub continuous_const)).div_const 2)
  have hh0 : h 0 = β := by dsimp [h]; simp [Real.sqrt_sq hβ0.le]
  have ht : Filter.Tendsto (fun ε : ℝ ↦ h ε⁻¹) Filter.atTop (nhds β) := by
    rw [← hh0]; exact (hh_cont.tendsto 0).comp tendsto_inv_atTop_zero
  refine ((ht.pow 2).div_const (β - 1)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
  have hdet := det_fhnSaddleMatrix_lt_zero hε hβ
  have hneg := saddleNegEig_lt_zero hdet
  have hvieta := saddlePosEig_mul_saddleNegEig hdet; rw [det_fhnSaddleMatrix] at hvieta
  have hneg_eq : -saddleNegEig (fhnSaddleMatrix ε β) = h ε⁻¹ := by
    rw [saddleNegEig_apply, trace_fhnSaddleMatrix, planarDiscriminant_fhnSaddleMatrix]
    dsimp [h]; ring_nf
  have hpos_eq : saddlePosEig (fhnSaddleMatrix ε β) =
      ((β - 1) / ε) / (-saddleNegEig (fhnSaddleMatrix ε β)) := by
    field_simp [hneg.ne, hε.ne'] at hvieta ⊢; linear_combination hvieta
  rw [fhnMu_apply, saddleEigRatio_apply, abs_of_neg hneg, hpos_eq, hneg_eq]
  have hh_ne : h ε⁻¹ ≠ 0 := by rw [← hneg_eq]; exact (neg_pos.mpr hneg).ne'
  field_simp [hε.ne', hβ1.ne', hh_ne]

/-- For `1 < β`, `μ(ε, β) → ∞` as `ε → ∞` (`1/ε → 0`). -/
theorem tendsto_fhnMu_atTop {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto (fun ε ↦ fhnMu ε β) Filter.atTop Filter.atTop := by
  have hpos : 0 < β ^ 2 / (β - 1) := div_pos (sq_pos_of_pos (zero_lt_one.trans hβ)) (by linarith)
  refine ((tendsto_fhnMu_div_eps_atTop hβ).pos_mul_atTop hpos Filter.tendsto_id).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
  exact div_mul_cancel₀ (fhnMu ε β) hε.ne'
/-- At the paper parameter `β = 3`, `μ(ε, 3) → ∞` as `ε → ∞`. -/
theorem tendsto_fhnMu_three_atTop : Filter.Tendsto (fun ε ↦ fhnMu ε 3) Filter.atTop Filter.atTop :=
  tendsto_fhnMu_atTop (by norm_num)
/-- Paper simulation parameter `ε = 0.01`, `β = 3`: `μ(0.01, 3) < 1` (saddle-avoidance regime). -/
theorem fhnMu_zero_point_zero_one_lt_one : fhnMu 0.01 3 < 1 :=
  (fhnMu_lt_one_iff (by norm_num) (by norm_num)).mpr (by norm_num)
/-- Paper simulation parameter `ε = 0.1`, `β = 3`: `μ(0.1, 3) < 1` (saddle-avoidance regime). -/
theorem fhnMu_zero_point_one_lt_one : fhnMu 0.1 3 < 1 :=
  (fhnMu_lt_one_iff (by norm_num) (by norm_num)).mpr (by norm_num)
/-- Paper simulation parameter `ε = 1`, `β = 3`: `1 < μ(1, 3)` (saddle-crossing regime). -/
theorem one_lt_fhnMu_one : 1 < fhnMu 1 3 :=
  (one_lt_fhnMu_iff (by norm_num) (by norm_num)).mpr (by norm_num)
/-- Paper simulation parameter `ε = 10`, `β = 3`: `1 < μ(10, 3)` (saddle-crossing regime). -/
theorem one_lt_fhnMu_ten : 1 < fhnMu 10 3 :=
  (one_lt_fhnMu_iff (by norm_num) (by norm_num)).mpr (by norm_num)
end SaddleRatio

end Papers.arxiv_2311_10231
