module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark,
   "Semi-Analytical Solutions of Shallow Water Waves with Idealised Bottom Topographies",
   arXiv:2301.02957 (v3), https://arxiv.org/abs/2301.02957v3, DOI:
   https://doi.org/10.1080/03091929.2023.2169283. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02957.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Geostrophic Inertial Oscillations over Flat Bottom Topographies

Formalization of Section 3.1 of Liu and Clark (2023), deriving
exact geostrophic inertial oscillation solutions to the non-dimensional two-dimensional rotating
shallow water equations over a flat bottom (`D = 0`) with constant nonzero Coriolis parameter
`f_bar ≠ 0` via the Adomian Decomposition Method (ADM).

## Main declarations

- `condIInitial`, `condIIInitial`, `condIIIInitial`: initial conditions I, II, and III
  (–).
- `inertialOscillationU`, `inertialOscillationV`, `inertialOscillationH`: closed-form inertial
  oscillation velocity and free surface height formulas
  (–).
- `adm_partial_derivative_coeff_sin`: Lemma 3.1,
  showing that vanishing first spatial derivatives of `(u₀, v₀)` and second spatial derivatives
  of `h₀` imply vanishing first spatial derivatives of `(u_n, v_n, h_n)` for all `n ≥ 1`.
- `adm_order_n_sin`, `swe_iff_reduced_ode_sin`, `adm_order_n_sin_nonvacuous`: Theorem 3.2,
  spatial uniformity of `(u, v)`, planar form of `h`, equivalence with the reduced ODE system,
  and non-degenerate witness.
- `inertialOscillation_unique_of_ode`, `general_inertial_oscillations`: Theorem 3.3, uniqueness
  for the reduced ODE system and verification that `(inertialOscillationU, inertialOscillationV,
  inertialOscillationH)` satisfies the rotating SWE, initial condition I, and the ADM series
  decomposition.
- `one_sided_inertial_oscillations_i`, `one_sided_inertial_oscillations_ii`: Corollary 4
  (Section 3.1, ), specialized inertial oscillations for
  initial conditions II (`η_y = 0`) and III (`η_x = 0`).

## Source correspondence

- Equations `(14)`–`(16)` (–), Lemma 3.1, Theorem 3.2,
  Equations `(23a)`–`(23c)`, Theorem 3.3, Equations `(24a)`–`(24c)`
  (–), and Corollary 4 in Section 3.1 of
  `arXiv:2301.02957v3` (`GAFD-2022-0015-main.tex`, lines 286–508).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_02957

/-! ### Initial Conditions I–III and Exact Inertial Oscillation Formulas -/

/-- Initial condition I: vanishing initial velocities and planar free
surface `h₀(x, y) = ηx * x + ηy * y`. -/
def condIInitial (ηx ηy : ℝ) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (fun _ _ ↦ 0, fun _ _ ↦ 0, fun x y ↦ ηx * x + ηy * y)

/-- Initial condition II: vanishing initial velocities and free surface
gradient solely in the `x`-direction (`h₀(x, y) = ηx * x`). -/
def condIIInitial (ηx : ℝ) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (fun _ _ ↦ 0, fun _ _ ↦ 0, fun x _ ↦ ηx * x)

/-- Initial condition III: vanishing initial velocities and free surface
gradient solely in the `y`-direction (`h₀(x, y) = ηy * y`). -/
def condIIIInitial (ηy : ℝ) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ y ↦ ηy * y)

lemma condIInitial_def (ηx ηy : ℝ) :
    condIInitial ηx ηy = (fun _ _ ↦ 0, fun _ _ ↦ 0, fun x y ↦ ηx * x + ηy * y) := by
  unfold condIInitial; rfl

lemma condIIInitial_def (ηx : ℝ) :
    condIIInitial ηx = (fun _ _ ↦ 0, fun _ _ ↦ 0, fun x _ ↦ ηx * x) := by
  unfold condIIInitial; rfl

lemma condIIIInitial_def (ηy : ℝ) :
    condIIIInitial ηy = (fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ y ↦ ηy * y) := by
  unfold condIIIInitial; rfl

@[simp]
lemma condIIInitial_eq_condIInitial (ηx : ℝ) :
    condIIInitial ηx = condIInitial ηx 0 := by
  rw [condIIInitial_def, condIInitial_def]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext x y
  ring

@[simp]
lemma condIIIInitial_eq_condIInitial (ηy : ℝ) :
    condIIIInitial ηy = condIInitial 0 ηy := by
  rw [condIIIInitial_def, condIInitial_def]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext x y
  ring

/-- Exact zonal velocity `u(x, y, t)` for geostrophic inertial oscillations over a flat bottom. -/
noncomputable def inertialOscillationU (F f_bar ηx ηy _ _ t : ℝ) : ℝ :=
  -(ηx / (f_bar * F ^ 2)) * Real.sin (f_bar * t) -
    (ηy / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t))

/-- Exact meridional velocity `v(x, y, t)` for geostrophic inertial oscillations over a flat
bottom. -/
noncomputable def inertialOscillationV (F f_bar ηx ηy _ _ t : ℝ) : ℝ :=
  (ηx / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t)) -
    (ηy / (f_bar * F ^ 2)) * Real.sin (f_bar * t)

/-- Exact free surface height `h(x, y, t)` for geostrophic inertial oscillations over a flat
bottom. -/
noncomputable def inertialOscillationH (F f_bar ηx ηy x y t : ℝ) : ℝ :=
  (ηx ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) + x * ηx +
    (ηy ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) + ηy * y

lemma inertialOscillationU_def (F f_bar ηx ηy x y t : ℝ) :
    inertialOscillationU F f_bar ηx ηy x y t =
      -(ηx / (f_bar * F ^ 2)) * Real.sin (f_bar * t) -
        (ηy / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t)) := by
  unfold inertialOscillationU; rfl

lemma inertialOscillationV_def (F f_bar ηx ηy x y t : ℝ) :
    inertialOscillationV F f_bar ηx ηy x y t =
      (ηx / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t)) -
        (ηy / (f_bar * F ^ 2)) * Real.sin (f_bar * t) := by
  unfold inertialOscillationV; rfl

lemma inertialOscillationH_def (F f_bar ηx ηy x y t : ℝ) :
    inertialOscillationH F f_bar ηx ηy x y t =
      (ηx ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) + x * ηx +
        (ηy ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) + ηy * y := by
  unfold inertialOscillationH; rfl

@[simp]
lemma inertialOscillationU_zero_time (F f_bar ηx ηy x y : ℝ) :
    inertialOscillationU F f_bar ηx ηy x y 0 = 0 := by
  simp [inertialOscillationU_def]

@[simp]
lemma inertialOscillationV_zero_time (F f_bar ηx ηy x y : ℝ) :
    inertialOscillationV F f_bar ηx ηy x y 0 = 0 := by
  simp [inertialOscillationV_def]

@[simp]
lemma inertialOscillationH_zero_time (F f_bar ηx ηy x y : ℝ) :
    inertialOscillationH F f_bar ηx ηy x y 0 = ηx * x + ηy * y := by
  simp only [inertialOscillationH_def, mul_zero, Real.cos_zero, sub_self]
  ring

/-! ### Spatial Structure of ADM Iterates under Lemma 3.1 Hypotheses -/

private lemma adm_sin_spatial_structure (F f_bar : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (hu₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hv₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hICx : ∀ x y : ℝ, partialX u₀ x y = 0 ∧ partialX v₀ x y = 0 ∧ partialX2 h₀ x y = 0)
    (hICy : ∀ x y : ℝ, partialY u₀ x y = 0 ∧ partialY v₀ x y = 0 ∧ partialY2 h₀ x y = 0)
    (hICxy : ∀ x y : ℝ, partialXY h₀ x y = 0) :
    ∃ (α β γ : ℕ → ℝ → ℝ) (ax ay : ℝ),
      (∀ n : ℕ, Continuous (α n) ∧ Continuous (β n) ∧ Continuous (γ n)) ∧
      (∀ n x y t, admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = α n t) ∧
      (∀ n x y t, admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = β n t) ∧
      (∀ x y t, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ 0 x y t = γ 0 t + ax * x + ay * y) ∧
      (∀ k x y t, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (k + 1) x y t = γ (k + 1) t) := by
  have hu₀_const : ∀ x y : ℝ, u₀ x y = u₀ 0 0 :=
    const_of_first_partials_zero hu₀ (fun x y ↦ (hICx x y).1) (fun x y ↦ (hICy x y).1)
  have hv₀_const : ∀ x y : ℝ, v₀ x y = v₀ 0 0 :=
    const_of_first_partials_zero hv₀ (fun x y ↦ (hICx x y).2.1) (fun x y ↦ (hICy x y).2.1)
  obtain ⟨a₀, ax, ay, hh₀_aff⟩ := affine_of_second_partials_zero hh₀
    (fun x y ↦ (hICx x y).2.2) (fun x y ↦ (hICy x y).2.2) hICxy
  let α : ℕ → ℝ → ℝ := fun n t ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n 0 0 t
  let β : ℕ → ℝ → ℝ := fun n t ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n 0 0 t
  let γ : ℕ → ℝ → ℝ := fun n t ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n 0 0 t
  have hmain : ∀ m : ℕ, ∀ j ≤ m,
      (Continuous (α j) ∧ Continuous (β j) ∧ Continuous (γ j)) ∧
      (∀ x y t, admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y t = α j t) ∧
      (∀ x y t, admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y t = β j t) ∧
      (∀ x y t, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y t =
        γ j t + (if j = 0 then ax else 0) * x + (if j = 0 then ay else 0) * y) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      have hα0 : α 0 = fun _ ↦ u₀ 0 0 := by ext t; simp [α, admU_zero]
      have hβ0 : β 0 = fun _ ↦ v₀ 0 0 := by ext t; simp [β, admV_zero]
      have hγ0 : γ 0 = fun _ ↦ h₀ 0 0 := by ext t; simp [γ, admH_zero]
      refine ⟨⟨hα0 ▸ continuous_const, hβ0 ▸ continuous_const, hγ0 ▸ continuous_const⟩, ?_, ?_, ?_⟩
      · intro x y t; simp only [α, admU_zero]; exact hu₀_const x y
      · intro x y t; simp only [β, admV_zero]; exact hv₀_const x y
      · intro x y t; simp only [γ, admH_zero, ↓reduceIte]; rw [hh₀_aff x y, hh₀_aff 0 0]; ring
    | succ m ih =>
      intro j hj
      rcases Nat.of_le_succ hj with hjm | rfl
      · exact ih j hjm
      · have hp_const_X : ∀ (f g : ℕ → ℝ → ℝ → ℝ → ℝ) (c : ℕ → ℝ → ℝ),
            (∀ j ≤ m, ∀ x' y' τ, g j x' y' τ = c j τ) →
            ∀ x y τ, adomianPoly (fun j ↦ f j x y τ)
              (fun j ↦ partialX (fun x' y' ↦ g j x' y' τ) x y) m = 0 := by
          intro f g c hg x y τ
          rw [adomianPoly_def]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hfn : (fun x' y' ↦ g (m - j) x' y' τ) = fun _ _ ↦ c (m - j) τ := by
            ext x' y'; exact hg (m - j) (Nat.sub_le m j) x' y' τ
          rw [hfn, partialX_const, mul_zero]
        have hp_const_Y : ∀ (f g : ℕ → ℝ → ℝ → ℝ → ℝ) (c : ℕ → ℝ → ℝ),
            (∀ j ≤ m, ∀ x' y' τ, g j x' y' τ = c j τ) →
            ∀ x y τ, adomianPoly (fun j ↦ f j x y τ)
              (fun j ↦ partialY (fun x' y' ↦ g j x' y' τ) x y) m = 0 := by
          intro f g c hg x y τ
          rw [adomianPoly_def]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hfn : (fun x' y' ↦ g (m - j) x' y' τ) = fun _ _ ↦ c (m - j) τ := by
            ext x' y'; exact hg (m - j) (Nat.sub_le m j) x' y' τ
          rw [hfn, partialY_const, mul_zero]
        have hu_eq : ∀ x y t, admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m + 1) x y t =
            ∫ τ in (0 : ℝ)..t,
              (-(1 / F ^ 2) * (if m = 0 then ax else 0) + f_bar * β m τ) := by
          intro x y t
          rw [admU_succ]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          have hfnH : (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ) =
              fun x' y' ↦ γ m τ + (if m = 0 then ax else 0) * x' +
                (if m = 0 then ay else 0) * y' := by
            ext x' y'; exact (ih m le_rfl).2.2.2 x' y' τ
          rw [hp_const_X _ _ α (fun j hj ↦ (ih j hj).2.1) x y τ,
            hp_const_Y _ _ α (fun j hj ↦ (ih j hj).2.1) x y τ,
            hfnH, partialX_affine, (ih m le_rfl).2.2.1 x y τ]
          ring
        have hv_eq : ∀ x y t, admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m + 1) x y t =
            ∫ τ in (0 : ℝ)..t,
              (-(1 / F ^ 2) * (if m = 0 then ay else 0) - f_bar * α m τ) := by
          intro x y t
          rw [admV_succ]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          have hfnH : (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ) =
              fun x' y' ↦ γ m τ + (if m = 0 then ax else 0) * x' +
                (if m = 0 then ay else 0) * y' := by
            ext x' y'; exact (ih m le_rfl).2.2.2 x' y' τ
          rw [hp_const_X _ _ β (fun j hj ↦ (ih j hj).2.2.1) x y τ,
            hp_const_Y _ _ β (fun j hj ↦ (ih j hj).2.2.1) x y τ,
            hfnH, partialY_affine, (ih m le_rfl).2.1 x y τ]
          ring
        have hh_eq : ∀ x y t, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m + 1) x y t =
            ∫ τ in (0 : ℝ)..t,
              (-∑ j ∈ Finset.range (m + 1), α j τ * (if m - j = 0 then ax else 0) -
                ∑ j ∈ Finset.range (m + 1), β j τ * (if m - j = 0 then ay else 0)) := by
          intro x y t
          rw [admH_succ]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          have hfn1 : (fun x' y' ↦
              adomianPoly (fun j ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ)
                (fun j ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) m) =
              fun x' y' ↦
                (∑ j ∈ Finset.range (m + 1), α j τ * γ (m - j) τ) +
                (∑ j ∈ Finset.range (m + 1), α j τ * (if m - j = 0 then ax else 0)) * x' +
                (∑ j ∈ Finset.range (m + 1), α j τ * (if m - j = 0 then ay else 0)) * y' := by
            ext x' y'
            rw [adomianPoly_def, Finset.sum_mul, Finset.sum_mul,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj' ↦ ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
            rw [(ih j hjm).2.1 x' y' τ, (ih (m - j) (Nat.sub_le m j)).2.2.2 x' y' τ]
            ring
          have hfn2 : (fun x' y' ↦
              adomianPoly (fun j ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ)
                (fun j ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) m) =
              fun x' y' ↦
                (∑ j ∈ Finset.range (m + 1), β j τ * γ (m - j) τ) +
                (∑ j ∈ Finset.range (m + 1), β j τ * (if m - j = 0 then ax else 0)) * x' +
                (∑ j ∈ Finset.range (m + 1), β j τ * (if m - j = 0 then ay else 0)) * y' := by
            ext x' y'
            rw [adomianPoly_def, Finset.sum_mul, Finset.sum_mul,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj' ↦ ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
            rw [(ih j hjm).2.2.1 x' y' τ, (ih (m - j) (Nat.sub_le m j)).2.2.2 x' y' τ]
            ring
          have hd1 : (fun x' y' ↦
              admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ * (0 : ℝ)) = fun _ _ ↦ 0 := by
            ext x' y'; ring
          have hd2 : (fun x' y' ↦
              admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ * (0 : ℝ)) = fun _ _ ↦ 0 := by
            ext x' y'; ring
          rw [hfn1, hfn2, hd1, hd2, partialX_affine, partialY_affine,
            partialX_const, partialY_const]
          ring
        have hcontα : Continuous (α (m + 1)) := by
          have heq : α (m + 1) = fun t ↦ ∫ τ in (0 : ℝ)..t,
              (-(1 / F ^ 2) * (if m = 0 then ax else 0) + f_bar * β m τ) := by
            ext t; exact hu_eq 0 0 t
          rw [heq]
          exact intervalIntegral.continuous_primitive
            (fun a b ↦ (continuous_const.add
              (continuous_const.mul (ih m le_rfl).1.2.1)).intervalIntegrable a b) 0
        have hcontβ : Continuous (β (m + 1)) := by
          have heq : β (m + 1) = fun t ↦ ∫ τ in (0 : ℝ)..t,
              (-(1 / F ^ 2) * (if m = 0 then ay else 0) - f_bar * α m τ) := by
            ext t; exact hv_eq 0 0 t
          rw [heq]
          exact intervalIntegral.continuous_primitive
            (fun a b ↦ (continuous_const.sub
              (continuous_const.mul (ih m le_rfl).1.1)).intervalIntegrable a b) 0
        have hsum_cont : ∀ {s : Finset ℕ} {φ : ℕ → ℝ → ℝ},
            (∀ j ∈ s, Continuous (φ j)) → Continuous (fun τ ↦ ∑ j ∈ s, φ j τ) := by
          intro s φ hφ
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ihs =>
            simp only [Finset.sum_insert ha]
            exact (hφ a (Finset.mem_insert_self a s)).add
              (ihs fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj))
        have hcontγ : Continuous (γ (m + 1)) := by
          have heq : γ (m + 1) = fun t ↦ ∫ τ in (0 : ℝ)..t,
              (-∑ j ∈ Finset.range (m + 1), α j τ * (if m - j = 0 then ax else 0) -
                ∑ j ∈ Finset.range (m + 1), β j τ * (if m - j = 0 then ay else 0)) := by
            ext t; exact hh_eq 0 0 t
          rw [heq]
          refine intervalIntegral.continuous_primitive (fun a b ↦ ?_) 0
          refine ((hsum_cont fun j hj' ↦ ?_).neg.sub
            (hsum_cont fun j hj' ↦ ?_)).intervalIntegrable a b
          · exact (ih j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))).1.1.mul continuous_const
          · exact (ih j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))).1.2.1.mul continuous_const
        refine ⟨⟨hcontα, hcontβ, hcontγ⟩, ?_, ?_, ?_⟩
        · intro x y t; simp only [α]; rw [hu_eq x y t, hu_eq 0 0 t]
        · intro x y t; simp only [β]; rw [hv_eq x y t, hv_eq 0 0 t]
        · intro x y t
          change admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m + 1) x y t =
            γ (m + 1) t + (if m + 1 = 0 then ax else 0) * x + (if m + 1 = 0 then ay else 0) * y
          simp only [γ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_mul,
            add_zero]
          rw [hh_eq x y t, hh_eq 0 0 t]
  refine ⟨α, β, γ, ax, ay, fun n ↦ (hmain n n le_rfl).1, ?_, ?_, ?_, ?_⟩
  · intro n x y t; exact (hmain n n le_rfl).2.1 x y t
  · intro n x y t; exact (hmain n n le_rfl).2.2.1 x y t
  · intro x y t; simpa using (hmain 0 0 le_rfl).2.2.2 x y t
  · intro k x y t; simpa using (hmain (k + 1) (k + 1) le_rfl).2.2.2 x y t

/-! ### Lemma 3.1 and Theorem 3.2 -/

/-- Lemma 3.1: over a flat bottom `D = 0`, if the
initial conditions satisfy `∂_x u₀ = ∂_x v₀ = ∂_x² h₀ = 0`, `∂_y u₀ = ∂_y v₀ = ∂_y² h₀ = 0`, and
`∂_x ∂_y h₀ = 0`, then all positive-order ADM components `u_n, v_n, h_n` (`n ≥ 1`) have vanishing
first-order spatial derivatives in `x` and `y`. -/
theorem adm_partial_derivative_coeff_sin (F f_bar : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (hu₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hv₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hICx : ∀ x y : ℝ, partialX u₀ x y = 0 ∧ partialX v₀ x y = 0 ∧ partialX2 h₀ x y = 0)
    (hICy : ∀ x y : ℝ, partialY u₀ x y = 0 ∧ partialY v₀ x y = 0 ∧ partialY2 h₀ x y = 0)
    (hICxy : ∀ x y : ℝ, partialXY h₀ x y = 0)
    {n : ℕ} (hn : 1 ≤ n) (x y t : ℝ) :
    (partialX (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 ∧
      partialX (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 ∧
      partialX (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0) ∧
    (partialY (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 ∧
      partialY (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 ∧
      partialY (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0) := by
  obtain ⟨α, β, γ, _, _, _, hu_eq, hv_eq, _, hh_eq⟩ :=
    adm_sin_spatial_structure F f_bar u₀ v₀ h₀ hu₀ hv₀ hh₀ hICx hICy hICxy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hfnU : (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (k + 1) x' y' t) =
      fun _ _ ↦ α (k + 1) t := by
    ext x' y'; exact hu_eq (k + 1) x' y' t
  have hfnV : (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (k + 1) x' y' t) =
      fun _ _ ↦ β (k + 1) t := by
    ext x' y'; exact hv_eq (k + 1) x' y' t
  have hfnH : (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (k + 1) x' y' t) =
      fun _ _ ↦ γ (k + 1) t := by
    ext x' y'; exact hh_eq k x' y' t
  rw [hfnU, hfnV, hfnH]
  simp

/-- Theorem 3.2: under Lemma 3.1's initial-condition hypotheses over
a flat bottom `D = 0`, any ADM series solution `(u, v, h)` on a time domain `T` containing `0` is
spatially uniform in `(u, v)` and planar in `h` (,
–), and if `(u, v, h)` solves the
rotating shallow water equations on `T`, then `(uTilde0, vTilde0, hTilde0)` satisfies the reduced
ODE system. -/
theorem adm_order_n_sin (T : Set ℝ) (F f_bar : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) (h0 : (0 : ℝ) ∈ T)
    (hu₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hv₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hICx : ∀ x y : ℝ, partialX u₀ x y = 0 ∧ partialX v₀ x y = 0 ∧ partialX2 h₀ x y = 0)
    (hICy : ∀ x y : ℝ, partialY u₀ x y = 0 ∧ partialY v₀ x y = 0 ∧ partialY2 h₀ x y = 0)
    (hICxy : ∀ x y : ℝ, partialXY h₀ x y = 0)
    (hADM : IsADMDecompositionOn T F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ u v h) :
    (∀ x y t : ℝ, t ∈ T →
      partialX (fun x' y' ↦ u x' y' t) x y = 0 ∧
      partialY (fun x' y' ↦ u x' y' t) x y = 0 ∧
      partialX (fun x' y' ↦ v x' y' t) x y = 0 ∧
      partialY (fun x' y' ↦ v x' y' t) x y = 0 ∧
      partialX (fun x' y' ↦ h x' y' t) x y = partialX (fun x' y' ↦ h x' y' 0) x y ∧
      partialY (fun x' y' ↦ h x' y' t) x y = partialY (fun x' y' ↦ h x' y' 0) x y ∧
      partialX2 (fun x' y' ↦ h x' y' t) x y = 0 ∧
      partialXY (fun x' y' ↦ h x' y' t) x y = 0 ∧
      partialY2 (fun x' y' ↦ h x' y' t) x y = 0) ∧
    ∃ (uTilde0 vTilde0 hTilde0 : ℝ → ℝ) (hTildeX hTildeY : ℝ),
      (∀ x y t : ℝ, t ∈ T →
        u x y t = uTilde0 t ∧
        v x y t = vTilde0 t ∧
        h x y t = hTilde0 t + hTildeX * x + hTildeY * y) ∧
      (IsSWESolutionOn T F f_bar (fun _ _ ↦ 0) u v h →
        ∀ t ∈ T,
          HasDerivAt uTilde0 (-(1 / F ^ 2) * hTildeX + f_bar * vTilde0 t) t ∧
          HasDerivAt vTilde0 (-(1 / F ^ 2) * hTildeY - f_bar * uTilde0 t) t ∧
          HasDerivAt hTilde0 (-uTilde0 t * hTildeX - vTilde0 t * hTildeY) t) := by
  obtain ⟨α, β, γ, ax, ay, _, hu_eq, hv_eq, hh0_eq, hh_eq⟩ :=
    adm_sin_spatial_structure F f_bar u₀ v₀ h₀ hu₀ hv₀ hh₀ hICx hICy hICxy
  rw [isADMDecompositionOn_iff] at hADM
  have hu_const : ∀ x y t : ℝ, t ∈ T → u x y t = u 0 0 t := by
    intro x y t ht
    obtain ⟨_, _, _, hu_sum, _, _⟩ := hADM x y t ht
    obtain ⟨_, _, _, hu0_sum, _, _⟩ := hADM 0 0 t ht
    rw [hu_sum, hu0_sum]
    congr 1; ext n; rw [hu_eq n x y t, hu_eq n 0 0 t]
  have hv_const : ∀ x y t : ℝ, t ∈ T → v x y t = v 0 0 t := by
    intro x y t ht
    obtain ⟨_, _, _, _, hv_sum, _⟩ := hADM x y t ht
    obtain ⟨_, _, _, _, hv0_sum, _⟩ := hADM 0 0 t ht
    rw [hv_sum, hv0_sum]
    congr 1; ext n; rw [hv_eq n x y t, hv_eq n 0 0 t]
  have hh_lin : ∀ x y t : ℝ, t ∈ T → h x y t = h 0 0 t + ax * x + ay * y := by
    intro x y t ht
    obtain ⟨_, _, hh_s, _, _, hh_sum⟩ := hADM x y t ht
    obtain ⟨_, _, hh0_s, _, _, hh0_sum⟩ := hADM 0 0 t ht
    rw [hh_sum, hh0_sum, ← hh_s.sum_add_tsum_nat_add 1, ← hh0_s.sum_add_tsum_nat_add 1]
    simp only [Finset.range_one, Finset.sum_singleton]
    have htail : (∑' k : ℕ, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (k + 1) x y t) =
        ∑' k : ℕ, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (k + 1) 0 0 t := by
      congr 1; ext k; rw [hh_eq k x y t, hh_eq k 0 0 t]
    rw [htail, hh0_eq x y t, hh0_eq 0 0 t]
    ring
  refine ⟨?_, fun t ↦ u 0 0 t, fun t ↦ v 0 0 t, fun t ↦ h 0 0 t, ax, ay, ?_, ?_⟩
  · intro x y t ht
    have hfnU : (fun x' y' ↦ u x' y' t) = fun _ _ ↦ u 0 0 t := by
      ext x' y'; exact hu_const x' y' t ht
    have hfnV : (fun x' y' ↦ v x' y' t) = fun _ _ ↦ v 0 0 t := by
      ext x' y'; exact hv_const x' y' t ht
    have hfnHt : (fun x' y' ↦ h x' y' t) = fun x' y' ↦ h 0 0 t + ax * x' + ay * y' := by
      ext x' y'; exact hh_lin x' y' t ht
    have hfnH0 : (fun x' y' ↦ h x' y' 0) = fun x' y' ↦ h 0 0 0 + ax * x' + ay * y' := by
      ext x' y'; exact hh_lin x' y' 0 h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfnU, partialX_const]
    · rw [hfnU, partialY_const]
    · rw [hfnV, partialX_const]
    · rw [hfnV, partialY_const]
    · rw [hfnHt, hfnH0, partialX_affine, partialX_affine]
    · rw [hfnHt, hfnH0, partialY_affine, partialY_affine]
    · rw [partialX2_apply, hfnHt]
      have h1 : partialX (fun x' y' ↦ h 0 0 t + ax * x' + ay * y') = fun _ _ ↦ ax := by
        ext x' y'; exact partialX_affine _ _ _ x' y'
      rw [h1, partialX_const]
    · rw [partialXY_apply, hfnHt]
      have h1 : partialY (fun x' y' ↦ h 0 0 t + ax * x' + ay * y') = fun _ _ ↦ ay := by
        ext x' y'; exact partialY_affine _ _ _ x' y'
      rw [h1, partialX_const]
    · rw [partialY2_apply, hfnHt]
      have h1 : partialY (fun x' y' ↦ h 0 0 t + ax * x' + ay * y') = fun _ _ ↦ ay := by
        ext x' y'; exact partialY_affine _ _ _ x' y'
      rw [h1, partialY_const]
  · intro x y t ht; exact ⟨hu_const x y t ht, hv_const x y t ht, hh_lin x y t ht⟩
  · intro hSWE t ht
    rw [isSWESolutionOn_iff] at hSWE
    obtain ⟨hderivs, heqU, heqV, heqH⟩ := hSWE 0 0 t ht
    rw [hasSWEDerivsAt_iff] at hderivs
    obtain ⟨hdu, hdv, hdh, _⟩ := hderivs
    have hfnU : (fun x' y' ↦ u x' y' t) = fun _ _ ↦ u 0 0 t := by
      ext x' y'; exact hu_const x' y' t ht
    have hfnV : (fun x' y' ↦ v x' y' t) = fun _ _ ↦ v 0 0 t := by
      ext x' y'; exact hv_const x' y' t ht
    have hfnH : (fun x' y' ↦ h x' y' t) = fun x' y' ↦ h 0 0 t + ax * x' + ay * y' := by
      ext x' y'; exact hh_lin x' y' t ht
    have hfnUH : (fun x' y' ↦ u x' y' t * (h x' y' t + 0)) =
        fun x' y' ↦ (u 0 0 t * h 0 0 t) + (u 0 0 t * ax) * x' + (u 0 0 t * ay) * y' := by
      ext x' y'; rw [hu_const x' y' t ht, hh_lin x' y' t ht]; ring
    have hfnVH : (fun x' y' ↦ v x' y' t * (h x' y' t + 0)) =
        fun x' y' ↦ (v 0 0 t * h 0 0 t) + (v 0 0 t * ax) * x' + (v 0 0 t * ay) * y' := by
      ext x' y'; rw [hv_const x' y' t ht, hh_lin x' y' t ht]; ring
    rw [partialT_def] at heqU heqV heqH
    rw [hfnU, hfnH, partialX_const, partialY_const, partialX_affine] at heqU
    rw [hfnV, hfnH, partialX_const, partialY_const, partialY_affine] at heqV
    rw [hfnUH, hfnVH, partialX_affine, partialY_affine] at heqH
    refine ⟨?_, ?_, ?_⟩
    · have hd : deriv (fun t' ↦ u 0 0 t') t = -(1 / F ^ 2) * ax + f_bar * v 0 0 t := by linarith
      rw [← hd]; exact hdu.hasDerivAt
    · have hd : deriv (fun t' ↦ v 0 0 t') t = -(1 / F ^ 2) * ay - f_bar * u 0 0 t := by linarith
      rw [← hd]; exact hdv.hasDerivAt
    · have hd : deriv (fun t' ↦ h 0 0 t') t = -u 0 0 t * ax - v 0 0 t * ay := by linarith
      rw [← hd]; exact hdh.hasDerivAt

/-- Equivalence between the 2D rotating shallow water PDEs over flat bottom (`D = 0`) for the
spatially uniform velocity and planar free surface ansatz `u(x, y, t) = uTilde0(t)`,
`v(x, y, t) = vTilde0(t)`, `h(x, y, t) = hTilde0(t) + hTildeX * x + hTildeY * y` and the
three-variable reduced ODE system. -/
theorem swe_iff_reduced_ode_sin (T : Set ℝ) (F f_bar : ℝ)
    (uTilde0 vTilde0 hTilde0 : ℝ → ℝ) (hTildeX hTildeY : ℝ) :
    IsSWESolutionOn T F f_bar (fun _ _ ↦ 0)
      (fun _ _ t ↦ uTilde0 t) (fun _ _ t ↦ vTilde0 t)
      (fun x y t ↦ hTilde0 t + hTildeX * x + hTildeY * y) ↔
    ∀ t ∈ T,
      HasDerivAt uTilde0 (-(1 / F ^ 2) * hTildeX + f_bar * vTilde0 t) t ∧
      HasDerivAt vTilde0 (-(1 / F ^ 2) * hTildeY - f_bar * uTilde0 t) t ∧
      HasDerivAt hTilde0 (-uTilde0 t * hTildeX - vTilde0 t * hTildeY) t := by
  rw [isSWESolutionOn_iff]
  constructor
  · intro hsol t ht
    obtain ⟨hderivs, heqU, heqV, heqH⟩ := hsol 0 0 t ht
    rw [hasSWEDerivsAt_iff] at hderivs
    obtain ⟨hdu, hdv, hdh, _⟩ := hderivs
    have hdh' : DifferentiableAt ℝ hTilde0 t := by
      have heq : hTilde0 = fun t' ↦ hTilde0 t' + hTildeX * 0 + hTildeY * 0 := by ext t'; ring
      rw [heq]; exact hdh
    have hfnUH : (fun x' y' ↦ uTilde0 t * (hTilde0 t + hTildeX * x' + hTildeY * y' + 0)) =
        fun x' y' ↦
          (uTilde0 t * hTilde0 t) + (uTilde0 t * hTildeX) * x' + (uTilde0 t * hTildeY) * y' := by
      ext x' y'; ring
    have hfnVH : (fun x' y' ↦ vTilde0 t * (hTilde0 t + hTildeX * x' + hTildeY * y' + 0)) =
        fun x' y' ↦
          (vTilde0 t * hTilde0 t) + (vTilde0 t * hTildeX) * x' + (vTilde0 t * hTildeY) * y' := by
      ext x' y'; ring
    rw [partialT_def] at heqU heqV heqH
    rw [partialX_const, partialY_const, partialX_affine] at heqU
    rw [partialX_const, partialY_const, partialY_affine] at heqV
    rw [hfnUH, hfnVH, partialX_affine, partialY_affine] at heqH
    have hdtH : deriv (fun t' ↦ hTilde0 t' + hTildeX * 0 + hTildeY * 0) t = deriv hTilde0 t := by
      congr 1; ext t'; ring
    rw [hdtH] at heqH
    refine ⟨?_, ?_, ?_⟩
    · have hd : deriv uTilde0 t = -(1 / F ^ 2) * hTildeX + f_bar * vTilde0 t := by linarith
      rw [← hd]; exact hdu.hasDerivAt
    · have hd : deriv vTilde0 t = -(1 / F ^ 2) * hTildeY - f_bar * uTilde0 t := by linarith
      rw [← hd]; exact hdv.hasDerivAt
    · have hd : deriv hTilde0 t = -uTilde0 t * hTildeX - vTilde0 t * hTildeY := by linarith
      rw [← hd]; exact hdh'.hasDerivAt
  · intro hode x y t ht
    obtain ⟨hdu, hdv, hdh⟩ := hode t ht
    have hdh_xy : HasDerivAt (fun t' ↦ hTilde0 t' + hTildeX * x + hTildeY * y)
        (-uTilde0 t * hTildeX - vTilde0 t * hTildeY) t :=
      (hdh.add_const (hTildeX * x)).add_const (hTildeY * y)
    have hdiff_hx : DifferentiableAt ℝ (fun x' ↦ hTilde0 t + hTildeX * x' + hTildeY * y) x :=
      ((differentiableAt_const _).add (differentiableAt_id.const_mul _)).add
        (differentiableAt_const _)
    have hdiff_hy : DifferentiableAt ℝ (fun y' ↦ hTilde0 t + hTildeX * x + hTildeY * y') y :=
      (differentiableAt_const _).add (differentiableAt_id.const_mul _)
    refine ⟨(hasSWEDerivsAt_iff ..).mpr ⟨hdu.differentiableAt, hdv.differentiableAt,
      hdh_xy.differentiableAt, differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, hdiff_hx, hdiff_hy,
      (differentiableAt_const _).mul (hdiff_hx.add (differentiableAt_const _)),
      (differentiableAt_const _).mul (hdiff_hy.add (differentiableAt_const _))⟩, ?_, ?_, ?_⟩
    · rw [partialT_def, hdu.deriv, partialX_const, partialY_const, partialX_affine]
      ring
    · rw [partialT_def, hdv.deriv, partialX_const, partialY_const, partialY_affine]
      ring
    · have hfnUH : (fun x' y' ↦ uTilde0 t * (hTilde0 t + hTildeX * x' + hTildeY * y' + 0)) =
          fun x' y' ↦
            (uTilde0 t * hTilde0 t) + (uTilde0 t * hTildeX) * x' + (uTilde0 t * hTildeY) * y' := by
        ext x' y'; ring
      have hfnVH : (fun x' y' ↦ vTilde0 t * (hTilde0 t + hTildeX * x' + hTildeY * y' + 0)) =
          fun x' y' ↦
            (vTilde0 t * hTilde0 t) + (vTilde0 t * hTildeX) * x' + (vTilde0 t * hTildeY) * y' := by
        ext x' y'; ring
      rw [partialT_def, hdh_xy.deriv, hfnUH, hfnVH, partialX_affine, partialY_affine]
      ring

/-! ### Closed-Form ADM Series and Exact Solution for Condition I (Theorem 3.3) -/

private noncomputable def inertialTimeU (F f_bar ηx ηy t : ℝ) : ℝ :=
  -(ηx / (f_bar * F ^ 2)) * Real.sin (f_bar * t) -
    (ηy / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t))

private noncomputable def inertialTimeV (F f_bar ηx ηy t : ℝ) : ℝ :=
  (ηx / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t)) -
    (ηy / (f_bar * F ^ 2)) * Real.sin (f_bar * t)

private noncomputable def inertialTimeH (F f_bar ηx ηy t : ℝ) : ℝ :=
  (ηx ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) +
    (ηy ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t))

private lemma inertialOscillation_ode (F f_bar ηx ηy : ℝ) (hf : f_bar ≠ 0) (t : ℝ) :
    HasDerivAt (inertialTimeU F f_bar ηx ηy)
      (-(1 / F ^ 2) * ηx + f_bar * inertialTimeV F f_bar ηx ηy t) t ∧
    HasDerivAt (inertialTimeV F f_bar ηx ηy)
      (-(1 / F ^ 2) * ηy - f_bar * inertialTimeU F f_bar ηx ηy t) t ∧
    HasDerivAt (inertialTimeH F f_bar ηx ηy)
      (-inertialTimeU F f_bar ηx ηy t * ηx - inertialTimeV F f_bar ηx ηy t * ηy) t := by
  have hsin : HasDerivAt (fun s ↦ Real.sin (f_bar * s)) (Real.cos (f_bar * t) * f_bar) t := by
    convert (Real.hasDerivAt_sin (f_bar * t)).comp t ((hasDerivAt_id t).const_mul f_bar) using 1
    · rfl
    · ring
  have hcos : HasDerivAt (fun s ↦ 1 - Real.cos (f_bar * s))
      (Real.sin (f_bar * t) * f_bar) t := by
    have hc := (Real.hasDerivAt_cos (f_bar * t)).comp t ((hasDerivAt_id t).const_mul f_bar)
    convert (hasDerivAt_const t (1 : ℝ)).sub hc using 1
    · rfl
    · ring
  refine ⟨?_, ?_, ?_⟩
  · convert (hsin.const_mul (-(ηx / (f_bar * F ^ 2)))).sub
      (hcos.const_mul (ηy / (f_bar * F ^ 2))) using 1
    · ext s; simp [inertialTimeU]
    · simp only [inertialTimeV]; field_simp [hf]; ring
  · convert (hcos.const_mul (ηx / (f_bar * F ^ 2))).sub
      (hsin.const_mul (ηy / (f_bar * F ^ 2))) using 1
    · ext s; simp [inertialTimeV]
    · simp only [inertialTimeU]; field_simp [hf]; ring
  · convert (hcos.const_mul (ηx ^ 2 / (f_bar ^ 2 * F ^ 2))).add
      (hcos.const_mul (ηy ^ 2 / (f_bar ^ 2 * F ^ 2))) using 1
    · ext s; simp [inertialTimeH]
    · simp only [inertialTimeU, inertialTimeV]; field_simp [hf]; ring

private lemma inertialOscillation_isSWESolution (F f_bar ηx ηy : ℝ) (hf : f_bar ≠ 0) :
    IsSWESolution F f_bar (fun _ _ ↦ 0)
      (inertialOscillationU F f_bar ηx ηy)
      (inertialOscillationV F f_bar ηx ηy)
      (inertialOscillationH F f_bar ηx ηy) := by
  rw [isSWESolution_iff_on_univ]
  have hu : inertialOscillationU F f_bar ηx ηy = fun _ _ t ↦ inertialTimeU F f_bar ηx ηy t := by
    ext x y t; simp [inertialOscillationU_def, inertialTimeU]
  have hv : inertialOscillationV F f_bar ηx ηy = fun _ _ t ↦ inertialTimeV F f_bar ηx ηy t := by
    ext x y t; simp [inertialOscillationV_def, inertialTimeV]
  have hh : inertialOscillationH F f_bar ηx ηy =
      fun x y t ↦ inertialTimeH F f_bar ηx ηy t + ηx * x + ηy * y := by
    ext x y t; simp [inertialOscillationH_def, inertialTimeH]; ring
  rw [hu, hv, hh]
  exact (swe_iff_reduced_ode_sin Set.univ F f_bar _ _ _ ηx ηy).mpr
    fun t _ ↦ inertialOscillation_ode F f_bar ηx ηy hf t

private lemma condI_regularity (ηx ηy : ℝ) :
    let u₀ := (condIInitial ηx ηy).1
    let v₀ := (condIInitial ηx ηy).2.1
    let h₀ := (condIInitial ηx ηy).2.2
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2) ∧
    (∀ x y : ℝ, partialX u₀ x y = 0 ∧ partialX v₀ x y = 0 ∧ partialX2 h₀ x y = 0) ∧
    (∀ x y : ℝ, partialY u₀ x y = 0 ∧ partialY v₀ x y = 0 ∧ partialY2 h₀ x y = 0) ∧
    (∀ x y : ℝ, partialXY h₀ x y = 0) := by
  refine ⟨contDiff_const, contDiff_const,
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd), ?_, ?_, ?_⟩
  · intro x y; refine ⟨partialX_const 0 x y, partialX_const 0 x y, ?_⟩
    rw [partialX2_apply]
    have h1 : partialX (condIInitial ηx ηy).2.2 = fun _ _ ↦ ηx := by
      ext x' y'; simpa [condIInitial_def] using partialX_affine 0 ηx ηy x' y'
    rw [h1, partialX_const]
  · intro x y; refine ⟨partialY_const 0 x y, partialY_const 0 x y, ?_⟩
    rw [partialY2_apply]
    have h1 : partialY (condIInitial ηx ηy).2.2 = fun _ _ ↦ ηy := by
      ext x' y'; simpa [condIInitial_def] using partialY_affine 0 ηx ηy x' y'
    rw [h1, partialY_const]
  · intro x y; rw [partialXY_apply]
    have h1 : partialY (condIInitial ηx ηy).2.2 = fun _ _ ↦ ηy := by
      ext x' y'; simpa [condIInitial_def] using partialY_affine 0 ηx ηy x' y'
    rw [h1, partialX_const]

private lemma adm_condI_step (F f_bar ηx ηy : ℝ) (m : ℕ) (hm : 1 ≤ m) (x y t : ℝ) :
    let u₀ := (condIInitial ηx ηy).1
    let v₀ := (condIInitial ηx ηy).2.1
    let h₀ := (condIInitial ηx ηy).2.2
    admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m + 1) x y t =
      ∫ τ in (0 : ℝ)..t, f_bar * admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x y τ ∧
    admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m + 1) x y t =
      ∫ τ in (0 : ℝ)..t, (-f_bar * admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x y τ) ∧
    admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m + 1) x y t =
      ∫ τ in (0 : ℝ)..t,
        (-admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m 0 0 τ * ηx -
          admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m 0 0 τ * ηy) := by
  intro u₀ v₀ h₀
  obtain ⟨hu₀_cd, hv₀_cd, hh₀_cd, hICx, hICy, hICxy⟩ := condI_regularity ηx ηy
  obtain ⟨_, _, _, _, _, _, hu_eq, hv_eq, _, hh_eq⟩ :=
    adm_sin_spatial_structure F f_bar u₀ v₀ h₀ hu₀_cd hv₀_cd hh₀_cd hICx hICy hICxy
  have hder := fun {n : ℕ} (hn : 1 ≤ n) (a b s : ℝ) ↦
    adm_partial_derivative_coeff_sin F f_bar u₀ v₀ h₀ hu₀_cd hv₀_cd hh₀_cd hICx hICy hICxy hn a b s
  have hpzero : ∀ (f g : ℕ → ℝ → ℝ → ℝ → ℝ),
      (∀ n : ℕ, 1 ≤ n → ∀ τ, partialX (fun x' y' ↦ g n x' y' τ) x y = 0) →
      (∀ x' y' τ, g 0 x' y' τ = 0) →
      ∀ τ, adomianPoly (fun j ↦ f j x y τ)
        (fun j ↦ partialX (fun x' y' ↦ g j x' y' τ) x y) m = 0 := by
    intro f g hg1 hg0 τ
    rw [adomianPoly_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (m - j) with h0 | hp
    · have heq : (fun x' y' ↦ g 0 x' y' τ) = fun _ _ ↦ 0 := by ext x' y'; exact hg0 x' y' τ
      rw [h0, heq, partialX_const, mul_zero]
    · rw [hg1 (m - j) hp τ, mul_zero]
  have hpzeroY : ∀ (f g : ℕ → ℝ → ℝ → ℝ → ℝ),
      (∀ n : ℕ, 1 ≤ n → ∀ τ, partialY (fun x' y' ↦ g n x' y' τ) x y = 0) →
      (∀ x' y' τ, g 0 x' y' τ = 0) →
      ∀ τ, adomianPoly (fun j ↦ f j x y τ)
        (fun j ↦ partialY (fun x' y' ↦ g j x' y' τ) x y) m = 0 := by
    intro f g hg1 hg0 τ
    rw [adomianPoly_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (m - j) with h0 | hp
    · have heq : (fun x' y' ↦ g 0 x' y' τ) = fun _ _ ↦ 0 := by ext x' y'; exact hg0 x' y' τ
      rw [h0, heq, partialY_const, mul_zero]
    · rw [hg1 (m - j) hp τ, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [admU_succ]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [hpzero _ _ (fun n hn τ' ↦ (hder hn x y τ').1.1)
        (fun _ _ _ ↦ by simp [u₀, condIInitial_def]),
      hpzeroY _ _ (fun n hn τ' ↦ (hder hn x y τ').2.1)
        (fun _ _ _ ↦ by simp [u₀, condIInitial_def]), (hder hm x y τ).1.2.2]; ring
  · rw [admV_succ]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [hpzero _ _ (fun n hn τ' ↦ (hder hn x y τ').1.2.1)
        (fun _ _ _ ↦ by simp [v₀, condIInitial_def]),
      hpzeroY _ _ (fun n hn τ' ↦ (hder hn x y τ').2.2.1)
        (fun _ _ _ ↦ by simp [v₀, condIInitial_def]), (hder hm x y τ).2.2.2]; ring
  · rw [admH_succ]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hpoly : ∀ (w : ℕ → ℝ → ℝ → ℝ → ℝ), (∀ n x' y' s, w n x' y' s = w n 0 0 s) →
        (fun x' y' ↦ adomianPoly (fun j ↦ w j x' y' τ)
          (fun j ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) m) = fun x' y' ↦
          (∑ j ∈ Finset.range m,
            w j 0 0 τ * admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m - j) 0 0 τ) +
          (w m 0 0 τ * ηx) * x' + (w m 0 0 τ * ηy) * y' := by
      intro w hw; ext x' y'
      rw [adomianPoly_def, Finset.sum_range_succ, Nat.sub_self, admH_zero]
      have hsum_eq : (∑ j ∈ Finset.range m,
          w j x' y' τ * admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m - j) x' y' τ) =
          ∑ j ∈ Finset.range m,
            w j 0 0 τ * admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m - j) 0 0 τ := by
        refine Finset.sum_congr rfl fun j hj' ↦ ?_
        have hjlt : j < m := Finset.mem_range.mp hj'
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - j ≠ 0)
        rw [hw j x' y' τ, hr, hh_eq r x' y' τ, hh_eq r 0 0 τ]
      rw [hsum_eq, hw m x' y' τ]; simp only [h₀, condIInitial_def]; ring
    have hd1 : (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ * (0 : ℝ)) =
        fun _ _ ↦ 0 := by ext x' y'; ring
    have hd2 : (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ * (0 : ℝ)) =
        fun _ _ ↦ 0 := by ext x' y'; ring
    rw [hpoly _ (fun n x' y' s ↦ by rw [hu_eq n x' y' s, hu_eq n 0 0 s]),
      hpoly _ (fun n x' y' s ↦ by rw [hv_eq n x' y' s, hv_eq n 0 0 s]),
      hd1, hd2, partialX_affine, partialY_affine, partialX_const, partialY_const]; ring

private lemma adm_condI_closed_form (F f_bar ηx ηy : ℝ) (hf : f_bar ≠ 0) :
    let u₀ : ℝ → ℝ → ℝ := (condIInitial ηx ηy).1
    let v₀ : ℝ → ℝ → ℝ := (condIInitial ηx ηy).2.1
    let h₀ : ℝ → ℝ → ℝ := (condIInitial ηx ηy).2.2
    (∀ (k : ℕ) (x y t : ℝ),
      admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 1) x y t =
        -(ηx / (f_bar * F ^ 2)) *
          ((-1 : ℝ) ^ k * (f_bar * t) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) ∧
      admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 1) x y t =
        -(ηy / (f_bar * F ^ 2)) *
          ((-1 : ℝ) ^ k * (f_bar * t) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) ∧
      admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 1) x y t = 0) ∧
    (∀ (k : ℕ) (x y t : ℝ),
      admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 2) x y t =
        (ηy / (f_bar * F ^ 2)) *
          ((-1 : ℝ) ^ (k + 1) * (f_bar * t) ^ (2 * (k + 1)) /
            (Nat.factorial (2 * (k + 1)) : ℝ)) ∧
      admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 2) x y t =
        -(ηx / (f_bar * F ^ 2)) *
          ((-1 : ℝ) ^ (k + 1) * (f_bar * t) ^ (2 * (k + 1)) /
            (Nat.factorial (2 * (k + 1)) : ℝ)) ∧
      admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 2) x y t =
        -((ηx ^ 2 + ηy ^ 2) / (f_bar ^ 2 * F ^ 2)) *
          ((-1 : ℝ) ^ (k + 1) * (f_bar * t) ^ (2 * (k + 1)) /
            (Nat.factorial (2 * (k + 1)) : ℝ))) := by
  intro u₀ v₀ h₀
  have hstrong : ∀ n : ℕ,
      (∀ k, n = 2 * k + 1 → ∀ x y t : ℝ,
        admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 1) x y t =
          -(ηx / (f_bar * F ^ 2)) *
            ((-1 : ℝ) ^ k * (f_bar * t) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) ∧
        admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 1) x y t =
          -(ηy / (f_bar * F ^ 2)) *
            ((-1 : ℝ) ^ k * (f_bar * t) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) ∧
        admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 1) x y t = 0) ∧
      (∀ k, n = 2 * k + 2 → ∀ x y t : ℝ,
        admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 2) x y t =
          (ηy / (f_bar * F ^ 2)) *
            ((-1 : ℝ) ^ (k + 1) * (f_bar * t) ^ (2 * (k + 1)) /
              (Nat.factorial (2 * (k + 1)) : ℝ)) ∧
        admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 2) x y t =
          -(ηx / (f_bar * F ^ 2)) *
            ((-1 : ℝ) ^ (k + 1) * (f_bar * t) ^ (2 * (k + 1)) /
              (Nat.factorial (2 * (k + 1)) : ℝ)) ∧
        admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (2 * k + 2) x y t =
          -((ηx ^ 2 + ηy ^ 2) / (f_bar ^ 2 * F ^ 2)) *
            ((-1 : ℝ) ^ (k + 1) * (f_bar * t) ^ (2 * (k + 1)) /
              (Nat.factorial (2 * (k + 1)) : ℝ))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      refine ⟨?_, ?_⟩
      · rintro k rfl x y t
        cases k with
        | zero =>
          refine ⟨?_, ?_, ?_⟩
          · rw [admU_succ, intervalIntegral.integral_congr (g := fun _ ↦ -(1 / F ^ 2) * ηx)
                (fun τ _ ↦ by
                  simp only [Nat.mul_zero, adomianPoly_zero, admU_zero, admV_zero, admH_zero,
                    u₀, v₀, h₀, condIInitial_def]
                  have hpx : partialX (fun x' y' : ℝ ↦ ηx * x' + ηy * y') x y = ηx := by
                    simpa using partialX_affine 0 ηx ηy x y
                  rw [hpx]; ring),
              intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            simp only [pow_zero, one_mul, mul_zero, zero_add, pow_one, Nat.factorial_one,
              Nat.cast_one]
            field_simp [hf]
          · rw [admV_succ, intervalIntegral.integral_congr (g := fun _ ↦ -(1 / F ^ 2) * ηy)
                (fun τ _ ↦ by
                  simp only [Nat.mul_zero, adomianPoly_zero, admU_zero, admV_zero, admH_zero,
                    u₀, v₀, h₀, condIInitial_def]
                  have hpy : partialY (fun x' y' : ℝ ↦ ηx * x' + ηy * y') x y = ηy := by
                    simpa using partialY_affine 0 ηx ηy x y
                  rw [hpy]; ring),
              intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            simp only [pow_zero, one_mul, mul_zero, zero_add, pow_one, Nat.factorial_one,
              Nat.cast_one]
            field_simp [hf]
          · rw [admH_succ, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun τ _ ↦ by
                simp only [adomianPoly_zero, admU_zero, admV_zero, admH_zero, u₀, v₀, h₀,
                  condIInitial_def, zero_mul, mul_zero, partialX_const, partialY_const, sub_zero,
                  neg_zero])]
            simp
        | succ k =>
          have ihprev := (ih (2 * k + 2) (by omega)).2 k rfl
          have hst := adm_condI_step F f_bar ηx ηy (2 * k + 2) (by omega) x y t
          have hidx : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
          have hfac : (Nat.factorial (2 * (k + 1) + 1) : ℝ) =
              ((2 * (k + 1) : ℕ) + 1 : ℝ) * (Nat.factorial (2 * (k + 1)) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hfac_ne : (Nat.factorial (2 * (k + 1)) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hstep_ne : ((2 * (k + 1) : ℕ) + 1 : ℝ) ≠ 0 := by positivity
          rw [hidx, hst.1, hst.2.1, hst.2.2]
          dsimp only [u₀, v₀, h₀] at ihprev ⊢
          refine ⟨?_, ?_, ?_⟩
          · have hint : ∀ τ, f_bar * admV F f_bar (fun _ _ ↦ 0)
                (condIInitial ηx ηy).1 (condIInitial ηx ηy).2.1
                (condIInitial ηx ηy).2.2 (2 * k + 2) x y τ =
                (f_bar * (-(ηx / (f_bar * F ^ 2)) *
                  ((-1 : ℝ) ^ (k + 1) * f_bar ^ (2 * (k + 1)) /
                    (Nat.factorial (2 * (k + 1)) : ℝ)))) * τ ^ (2 * (k + 1)) := fun τ ↦ by
              rw [(ihprev x y τ).2.1, mul_pow]; ring
            simp_rw [hint, intervalIntegral.integral_const_mul, integral_pow,
              zero_pow (Nat.succ_ne_zero _), sub_zero]
            rw [← hidx, hfac, pow_succ (f_bar * t) (2 * (k + 1)), mul_pow]
            field_simp [hf, hfac_ne, hstep_ne]; ring
          · have hint : ∀ τ, -f_bar * admU F f_bar (fun _ _ ↦ 0)
                (condIInitial ηx ηy).1 (condIInitial ηx ηy).2.1
                (condIInitial ηx ηy).2.2 (2 * k + 2) x y τ =
                (-f_bar * ((ηy / (f_bar * F ^ 2)) *
                  ((-1 : ℝ) ^ (k + 1) * f_bar ^ (2 * (k + 1)) /
                    (Nat.factorial (2 * (k + 1)) : ℝ)))) * τ ^ (2 * (k + 1)) := fun τ ↦ by
              rw [(ihprev x y τ).1, mul_pow]; ring
            simp_rw [hint, intervalIntegral.integral_const_mul, integral_pow,
              zero_pow (Nat.succ_ne_zero _), sub_zero]
            rw [← hidx, hfac, pow_succ (f_bar * t) (2 * (k + 1)), mul_pow]
            field_simp [hf, hfac_ne, hstep_ne]; ring
          · have hint : ∀ τ,
                -admU F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
                  (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 (2 * k + 2) 0 0 τ * ηx -
                admV F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
                  (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 (2 * k + 2) 0 0 τ * ηy = 0 :=
              fun τ ↦ by rw [(ihprev 0 0 τ).1, (ihprev 0 0 τ).2.1]; ring
            simp_rw [hint]; simp
      · rintro k rfl x y t
        have ihprev := (ih (2 * k + 1) (by omega)).1 k rfl
        have hst := adm_condI_step F f_bar ηx ηy (2 * k + 1) (by omega) x y t
        have hfac : (Nat.factorial (2 * (k + 1)) : ℝ) =
            ((2 * k + 1 : ℕ) + 1 : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
          have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [heq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfac_ne : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hstep_ne : ((2 * k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        have hpow : t ^ (2 * k + 1 + 1) = t ^ (2 * (k + 1)) := by ring_nf
        rw [hst.1, hst.2.1, hst.2.2]
        dsimp only [u₀, v₀, h₀] at ihprev ⊢
        refine ⟨?_, ?_, ?_⟩
        · have hint : ∀ τ, f_bar * admV F f_bar (fun _ _ ↦ 0)
              (condIInitial ηx ηy).1 (condIInitial ηx ηy).2.1
              (condIInitial ηx ηy).2.2 (2 * k + 1) x y τ =
              (f_bar * (-(ηy / (f_bar * F ^ 2)) *
                ((-1 : ℝ) ^ k * f_bar ^ (2 * k + 1) /
                  (Nat.factorial (2 * k + 1) : ℝ)))) * τ ^ (2 * k + 1) := fun τ ↦ by
            rw [(ihprev x y τ).2.1, mul_pow]; ring
          simp_rw [hint, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero _), sub_zero]
          rw [hfac, hpow, mul_pow, pow_succ (-1 : ℝ) k]
          field_simp [hf, hfac_ne, hstep_ne]; ring
        · have hint : ∀ τ, -f_bar * admU F f_bar (fun _ _ ↦ 0)
              (condIInitial ηx ηy).1 (condIInitial ηx ηy).2.1
              (condIInitial ηx ηy).2.2 (2 * k + 1) x y τ =
              (-f_bar * (-(ηx / (f_bar * F ^ 2)) *
                ((-1 : ℝ) ^ k * f_bar ^ (2 * k + 1) /
                  (Nat.factorial (2 * k + 1) : ℝ)))) * τ ^ (2 * k + 1) := fun τ ↦ by
            rw [(ihprev x y τ).1, mul_pow]; ring
          simp_rw [hint, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero _), sub_zero]
          rw [hfac, hpow, mul_pow, pow_succ (-1 : ℝ) k]
          field_simp [hf, hfac_ne, hstep_ne]; ring
        · have hint : ∀ τ,
              -admU F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
                (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 (2 * k + 1) 0 0 τ * ηx -
              admV F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
                (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 (2 * k + 1) 0 0 τ * ηy =
              (((ηx ^ 2 + ηy ^ 2) / (f_bar * F ^ 2)) *
                ((-1 : ℝ) ^ k * f_bar ^ (2 * k + 1) /
                  (Nat.factorial (2 * k + 1) : ℝ))) * τ ^ (2 * k + 1) := fun τ ↦ by
            rw [(ihprev 0 0 τ).1, (ihprev 0 0 τ).2.1, mul_pow]; ring
          simp_rw [hint, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero _), sub_zero]
          rw [hfac, hpow, mul_pow, pow_succ (-1 : ℝ) k]
          field_simp [hf, hfac_ne, hstep_ne]; ring
  exact ⟨fun k ↦ (hstrong (2 * k + 1)).1 k rfl, fun k ↦ (hstrong (2 * k + 2)).2 k rfl⟩

private lemma hasSum_of_even_odd_shift {f : ℕ → ℝ} {oddTerm evenTerm : ℕ → ℝ} {B C : ℝ}
    (hodd : ∀ k : ℕ, f (2 * k + 1) = oddTerm k)
    (heven : ∀ k : ℕ, f (2 * k + 2) = evenTerm k)
    (hB : HasSum oddTerm B) (hC : HasSum evenTerm C) :
    HasSum f (B + C + f 0) := by
  have hshift : HasSum (fun k ↦ f (k + 1)) (B + C) := by
    refine HasSum.even_add_odd ?_ ?_
    · simpa [hodd] using hB
    · convert hC using 1
      ext k
      have heq : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [heq, heven]
  simpa using (hasSum_nat_add_iff 1).mp hshift

private lemma hasSum_cos_tail (θ : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * θ ^ (2 * (k + 1)) /
      (Nat.factorial (2 * (k + 1)) : ℝ)) (Real.cos θ - 1) := by
  have h0 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * θ ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))
      (Real.cos θ) := Real.hasSum_cos θ
  have h1 := (hasSum_nat_add_iff 1).mpr (show HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ n * θ ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))
      ((Real.cos θ - 1) + ∑ i ∈ Finset.range 1,
        (-1 : ℝ) ^ i * θ ^ (2 * i) / (Nat.factorial (2 * i) : ℝ)) by
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul, div_one, sub_add_cancel]
    exact h0)
  simpa using h1

/-- Uniqueness for the reduced inertial-oscillation ODE system: any
solution `(uTilde0, vTilde0, hTilde0)` starting from `(0, 0, 0)` at `t = 0` coincides with
`(inertialOscillationU, inertialOscillationV, inertialOscillationH)` for all `x, y, t : ℝ`. -/
theorem inertialOscillation_unique_of_ode (F f_bar ηx ηy : ℝ) (hf : f_bar ≠ 0)
    (uTilde0 vTilde0 hTilde0 : ℝ → ℝ)
    (hode : ∀ t : ℝ,
      HasDerivAt uTilde0 (-(1 / F ^ 2) * ηx + f_bar * vTilde0 t) t ∧
      HasDerivAt vTilde0 (-(1 / F ^ 2) * ηy - f_bar * uTilde0 t) t ∧
      HasDerivAt hTilde0 (-uTilde0 t * ηx - vTilde0 t * ηy) t)
    (hu0 : uTilde0 0 = 0) (hv0 : vTilde0 0 = 0) (hh0 : hTilde0 0 = 0) :
    ∀ x y t : ℝ,
      uTilde0 t = inertialOscillationU F f_bar ηx ηy x y t ∧
      vTilde0 t = inertialOscillationV F f_bar ηx ηy x y t ∧
      hTilde0 t + ηx * x + ηy * y = inertialOscillationH F f_bar ηx ηy x y t := by
  let du : ℝ → ℝ := fun t ↦ uTilde0 t - inertialTimeU F f_bar ηx ηy t
  let dv : ℝ → ℝ := fun t ↦ vTilde0 t - inertialTimeV F f_bar ηx ηy t
  let dh : ℝ → ℝ := fun t ↦ hTilde0 t - inertialTimeH F f_bar ηx ηy t
  have hdu_deriv : ∀ t : ℝ, HasDerivAt du (f_bar * dv t) t := by
    intro t
    have h1 := (hode t).1
    have h2 := (inertialOscillation_ode F f_bar ηx ηy hf t).1
    convert h1.fun_sub h2 using 1
    dsimp only [dv]
    ring
  have hdv_deriv : ∀ t : ℝ, HasDerivAt dv (-f_bar * du t) t := by
    intro t
    have h1 := (hode t).2.1
    have h2 := (inertialOscillation_ode F f_bar ηx ηy hf t).2.1
    convert h1.fun_sub h2 using 1
    dsimp only [du]
    ring
  have hE_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ du s ^ 2 + dv s ^ 2) 0 t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ du s ^ 2) (2 * du t * (f_bar * dv t)) t := by
      convert (hdu_deriv t).pow 2 using 1
      ring
    have h2 : HasDerivAt (fun s ↦ dv s ^ 2) (2 * dv t * (-f_bar * du t)) t := by
      convert (hdv_deriv t).pow 2 using 1
      ring
    convert h1.add h2 using 1
    ring
  have hE_const : ∀ t : ℝ, du t ^ 2 + dv t ^ 2 = du 0 ^ 2 + dv 0 ^ 2 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
      (fun s ↦ (hE_deriv s).deriv) t 0
  have hdu0 : du 0 = 0 := by simp [du, inertialTimeU, hu0]
  have hdv0 : dv 0 = 0 := by simp [dv, inertialTimeV, hv0]
  have hdu_zero : ∀ t : ℝ, du t = 0 := fun t ↦ by
    have ht := hE_const t
    rw [hdu0, hdv0] at ht
    nlinarith [sq_nonneg (du t), sq_nonneg (dv t)]
  have hdv_zero : ∀ t : ℝ, dv t = 0 := fun t ↦ by
    have ht := hE_const t
    rw [hdu0, hdv0] at ht
    nlinarith [sq_nonneg (du t), sq_nonneg (dv t)]
  have hdh_deriv : ∀ t : ℝ, HasDerivAt dh 0 t := by
    intro t
    have h1 := (hode t).2.2
    have h2 := (inertialOscillation_ode F f_bar ηx ηy hf t).2.2
    convert h1.fun_sub h2 using 1
    have hut : uTilde0 t = inertialTimeU F f_bar ηx ηy t := sub_eq_zero.mp (hdu_zero t)
    have hvt : vTilde0 t = inertialTimeV F f_bar ηx ηy t := sub_eq_zero.mp (hdv_zero t)
    rw [hut, hvt, sub_self]
  have hdh_const : ∀ t : ℝ, dh t = dh 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hdh_deriv s).differentiableAt)
      (fun s ↦ (hdh_deriv s).deriv) t 0
  have hdh0 : dh 0 = 0 := by simp [dh, inertialTimeH, hh0]
  intro x y t
  have hut : uTilde0 t = inertialTimeU F f_bar ηx ηy t := sub_eq_zero.mp (hdu_zero t)
  have hvt : vTilde0 t = inertialTimeV F f_bar ηx ηy t := sub_eq_zero.mp (hdv_zero t)
  have hht : hTilde0 t = inertialTimeH F f_bar ηx ηy t := sub_eq_zero.mp ((hdh_const t).trans hdh0)
  refine ⟨?_, ?_, ?_⟩
  · rw [hut, inertialOscillationU_def, inertialTimeU]
  · rw [hvt, inertialOscillationV_def, inertialTimeV]
  · rw [hht, inertialOscillationH_def, inertialTimeH]
    ring

/-- Theorem 3.3: over a flat bottom `D = 0` with
constant nonzero Coriolis parameter `f_bar ≠ 0` and initial condition I,
the inertial oscillation fields `(inertialOscillationU, inertialOscillationV,
inertialOscillationH)` (–) solve the rotating
shallow water equations, satisfy the initial condition, and equal the convergent ADM series. -/
theorem general_inertial_oscillations (F f_bar ηx ηy : ℝ) (hf : f_bar ≠ 0) :
    let u := inertialOscillationU F f_bar ηx ηy
    let v := inertialOscillationV F f_bar ηx ηy
    let h := inertialOscillationH F f_bar ηx ηy
    IsSWESolution F f_bar (fun _ _ ↦ 0) u v h ∧
    SatisfiesSWEInitial (condIInitial ηx ηy).1 (condIInitial ηx ηy).2.1
      (condIInitial ηx ηy).2.2 u v h ∧
    IsADMDecomposition F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
      (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 u v h := by
  intro u v h
  refine ⟨inertialOscillation_isSWESolution F f_bar ηx ηy hf, ?_, ?_⟩
  · rw [satisfiesSWEInitial_iff]
    intro x y
    simp [u, v, h, condIInitial_def]
  · rw [isADMDecomposition_iff]
    intro x y t
    obtain ⟨hodd, heven⟩ := adm_condI_closed_form F f_bar ηx ηy hf
    have hsumU : HasSum
        (fun n ↦ admU F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
          (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 n x y t)
        (u x y t) := by
      have h1 := hasSum_of_even_odd_shift
        (f := fun n ↦ admU F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
          (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 n x y t)
        (fun k ↦ (hodd k x y t).1) (fun k ↦ (heven k x y t).1)
        ((Real.hasSum_sin (f_bar * t)).mul_left (-(ηx / (f_bar * F ^ 2))))
        ((hasSum_cos_tail (f_bar * t)).mul_left (ηy / (f_bar * F ^ 2)))
      convert h1 using 1
      simp only [admU_zero, condIInitial_def, add_zero, u, inertialOscillationU_def]
      ring
    have hsumV : HasSum
        (fun n ↦ admV F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
          (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 n x y t)
        (v x y t) := by
      have h1 := hasSum_of_even_odd_shift
        (f := fun n ↦ admV F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
          (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 n x y t)
        (fun k ↦ (hodd k x y t).2.1) (fun k ↦ (heven k x y t).2.1)
        ((Real.hasSum_sin (f_bar * t)).mul_left (-(ηy / (f_bar * F ^ 2))))
        ((hasSum_cos_tail (f_bar * t)).mul_left (-(ηx / (f_bar * F ^ 2))))
      convert h1 using 1
      simp only [admV_zero, condIInitial_def, add_zero, v, inertialOscillationV_def]
      ring
    have hsumH : HasSum
        (fun n ↦ admH F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
          (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 n x y t)
        (h x y t) := by
      have h1 := hasSum_of_even_odd_shift
        (f := fun n ↦ admH F f_bar (fun _ _ ↦ 0) (condIInitial ηx ηy).1
          (condIInitial ηx ηy).2.1 (condIInitial ηx ηy).2.2 n x y t)
        (fun k ↦ (hodd k x y t).2.2) (fun k ↦ (heven k x y t).2.2)
        hasSum_zero
        ((hasSum_cos_tail (f_bar * t)).mul_left (-((ηx ^ 2 + ηy ^ 2) / (f_bar ^ 2 * F ^ 2))))
      convert h1 using 1
      simp only [admH_zero, condIInitial_def, zero_add, h, inertialOscillationH_def]
      ring
    exact ⟨hsumU.summable, hsumV.summable, hsumH.summable,
      hsumU.tsum_eq.symm, hsumV.tsum_eq.symm, hsumH.tsum_eq.symm⟩

/-! ### Corollary 3.4: One-Sided Inertial Oscillations (Conditions II and III) -/

/-- Corollary 3.4(i): for
initial condition II (`h₀(x, y) = ηx * x`, i.e., `ηy = 0`), the inertial oscillation solution
reduces to `u = -(ηx / (f_bar * F²)) sin(f_bar t)`, `v = (ηx / (f_bar * F²)) (1 - cos(f_bar t))`,
and `h = (ηx² / (f_bar² * F²)) (1 - cos(f_bar t)) + x * ηx`. -/
theorem one_sided_inertial_oscillations_i (F f_bar ηx : ℝ) (hf : f_bar ≠ 0) :
    let u : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ -(ηx / (f_bar * F ^ 2)) * Real.sin (f_bar * t)
    let v : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ (ηx / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t))
    let h : ℝ → ℝ → ℝ → ℝ := fun x _ t ↦
      (ηx ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) + x * ηx
    IsSWESolution F f_bar (fun _ _ ↦ 0) u v h ∧
    SatisfiesSWEInitial (condIIInitial ηx).1 (condIIInitial ηx).2.1
      (condIIInitial ηx).2.2 u v h ∧
    IsADMDecomposition F f_bar (fun _ _ ↦ 0) (condIIInitial ηx).1
      (condIIInitial ηx).2.1 (condIIInitial ηx).2.2 u v h := by
  have hgen := general_inertial_oscillations F f_bar ηx 0 hf
  have hu : (fun (_ _ t : ℝ) ↦ -(ηx / (f_bar * F ^ 2)) * Real.sin (f_bar * t)) =
      inertialOscillationU F f_bar ηx 0 := by
    ext x y t; simp [inertialOscillationU_def]
  have hv : (fun (_ _ t : ℝ) ↦ (ηx / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t))) =
      inertialOscillationV F f_bar ηx 0 := by
    ext x y t; simp [inertialOscillationV_def]
  have hh : (fun (x _ t : ℝ) ↦
      (ηx ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) + x * ηx) =
      inertialOscillationH F f_bar ηx 0 := by
    ext x y t; simp [inertialOscillationH_def]
  dsimp only
  rw [hu, hv, hh, condIIInitial_eq_condIInitial]
  exact hgen

/-- Corollary 3.4(ii): for initial condition III
(`h₀(x, y) = ηy * y`, i.e., `ηx = 0`), the inertial oscillation solution reduces to
`u = -(ηy / (f_bar * F²)) (1 - cos(f_bar t))`, `v = -(ηy / (f_bar * F²)) sin(f_bar t)`,
and `h = (ηy² / (f_bar² * F²)) (1 - cos(f_bar t)) + ηy * y`. -/
theorem one_sided_inertial_oscillations_ii (F f_bar ηy : ℝ) (hf : f_bar ≠ 0) :
    let u : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ -(ηy / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t))
    let v : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ -(ηy / (f_bar * F ^ 2)) * Real.sin (f_bar * t)
    let h : ℝ → ℝ → ℝ → ℝ := fun _ y t ↦
      (ηy ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) + ηy * y
    IsSWESolution F f_bar (fun _ _ ↦ 0) u v h ∧
    SatisfiesSWEInitial (condIIIInitial ηy).1 (condIIIInitial ηy).2.1
      (condIIIInitial ηy).2.2 u v h ∧
    IsADMDecomposition F f_bar (fun _ _ ↦ 0) (condIIIInitial ηy).1
      (condIIIInitial ηy).2.1 (condIIIInitial ηy).2.2 u v h := by
  have hgen := general_inertial_oscillations F f_bar 0 ηy hf
  have hu : (fun (_ _ t : ℝ) ↦ -(ηy / (f_bar * F ^ 2)) * (1 - Real.cos (f_bar * t))) =
      inertialOscillationU F f_bar 0 ηy := by
    ext x y t; simp [inertialOscillationU_def]
  have hv : (fun (_ _ t : ℝ) ↦ -(ηy / (f_bar * F ^ 2)) * Real.sin (f_bar * t)) =
      inertialOscillationV F f_bar 0 ηy := by
    ext x y t; simp [inertialOscillationV_def]
  have hh : (fun (_ y t : ℝ) ↦
      (ηy ^ 2 / (f_bar ^ 2 * F ^ 2)) * (1 - Real.cos (f_bar * t)) + ηy * y) =
      inertialOscillationH F f_bar 0 ηy := by
    ext x y t; simp [inertialOscillationH_def]
  dsimp only
  rw [hu, hv, hh, condIIIInitial_eq_condIInitial]
  exact hgen

/-- Non-degenerate joint-hypothesis witness for Lemma 3.1 (`adm_partial_derivative_coeff_sin`),
Theorem 3.2 (`adm_order_n_sin`), and `IsSWESolutionOn Set.univ` with `F = 1`, `f_bar = 1`,
`ηx = 1`, `ηy = 2`, `T = Set.univ`, non-constant velocity, and non-zero surface height
gradients. -/
theorem adm_order_n_sin_nonvacuous :
    let T : Set ℝ := Set.univ
    let F : ℝ := 1
    let f_bar : ℝ := 1
    let u₀ : ℝ → ℝ → ℝ := (condIInitial 1 2).1
    let v₀ : ℝ → ℝ → ℝ := (condIInitial 1 2).2.1
    let h₀ : ℝ → ℝ → ℝ := (condIInitial 1 2).2.2
    let u : ℝ → ℝ → ℝ → ℝ := inertialOscillationU F f_bar 1 2
    let v : ℝ → ℝ → ℝ → ℝ := inertialOscillationV F f_bar 1 2
    let h : ℝ → ℝ → ℝ → ℝ := inertialOscillationH F f_bar 1 2
    (0 : ℝ) ∈ T ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2) ∧
    (∀ x y : ℝ, partialX u₀ x y = 0 ∧ partialX v₀ x y = 0 ∧ partialX2 h₀ x y = 0) ∧
    (∀ x y : ℝ, partialY u₀ x y = 0 ∧ partialY v₀ x y = 0 ∧ partialY2 h₀ x y = 0) ∧
    (∀ x y : ℝ, partialXY h₀ x y = 0) ∧
    IsADMDecompositionOn T F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ u v h ∧
    IsSWESolutionOn T F f_bar (fun _ _ ↦ 0) u v h ∧
    u 0 0 (Real.pi / 2) ≠ u 0 0 0 ∧
    v 0 0 (Real.pi / 2) ≠ v 0 0 0 ∧
    (∀ x y t : ℝ, partialX (fun x' y' ↦ h x' y' t) x y ≠ 0 ∧
      partialY (fun x' y' ↦ h x' y' t) x y ≠ 0) := by
  intro T F f_bar u₀ v₀ h₀ u v h
  dsimp only [T, F, f_bar, u₀, v₀, h₀, u, v, h]
  obtain ⟨hu₀_cd, hv₀_cd, hh₀_cd, hICx, hICy, hICxy⟩ := condI_regularity 1 2
  have hgen := general_inertial_oscillations 1 1 1 2 one_ne_zero
  refine ⟨Set.mem_univ 0, hu₀_cd, hv₀_cd, hh₀_cd, hICx, hICy, hICxy,
    (isADMDecomposition_iff_on_univ ..).mp hgen.2.2,
    (isSWESolution_iff_on_univ ..).mp hgen.1, ?_, ?_, ?_⟩
  · simp only [inertialOscillationU_def, one_mul, one_pow, mul_one, div_one,
      Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, Real.sin_zero, Real.cos_zero]
    norm_num
  · simp only [inertialOscillationV_def, one_mul, one_pow, mul_one, div_one,
      Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, Real.sin_zero, Real.cos_zero]
    norm_num
  · intro x y t
    have hfn : (fun x' y' ↦ inertialOscillationH 1 1 1 2 x' y' t) =
        fun x' y' ↦ (5 * (1 - Real.cos t)) + 1 * x' + 2 * y' := by
      ext x' y'
      simp only [inertialOscillationH_def]
      norm_num
      ring
    rw [hfn, partialX_affine, partialY_affine]
    exact ⟨one_ne_zero, two_ne_zero⟩

end Papers.arxiv_2301_02957

