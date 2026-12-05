module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2305_04229/README.md. -/

public import Papers.arxiv_2305_04229.GeneralAnsatz
public import Papers.arxiv_2305_04229.EllipticIntegrals
public import PaperLib.Analysis.Polynomial.CubicRoots.Basic
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Cornell Potential and Its Generalized Laplace–Runge–Lenz Vector

Formalization of Section 4.8 (`Marek_main5.tex:1891-2015`) of Batic, Nowakowski, and Abdelhaq,
*"New vistas on the Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms:
Cornell potential `V(r) = -a/r + b*r`, global minimum `r_min` of `V_eff` and hyperbolic form,
turning-point cubic `r₀ < 0 < r₁ < r_min < r₂`, Vieta trigonometric roots, decoupling ODEs
`(equah)` and `(equaG)`, Riccati ansatz `w_±`, elliptic-integral `(h, g)`, LRL conservation and
modulus `‖𝒜‖ = ℓ`, witness `a = b = ℓ = ℰ = 1`, and source discrepancies for `(1909)`,
`(1923)-(1929)`/
`(2004)-(2012)`, `(1933)-(1934)`, line `1957`, `(1964)`/`(1968)`/`(1969)`, and `(1994)`. -/

public section

namespace Papers.arxiv_2305_04229

open scoped InnerProductSpace Topology
open TauCeti

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Cornell Potential, Effective Potential, and Global Minimum -/

/-- Cornell central potential `V(r) = -a / r + b * r`. -/
noncomputable def V_cornell (a b r : ℝ) : ℝ := -a / r + b * r
theorem V_cornell_def : V_cornell = fun a b r ↦ -a / r + b * r := by rfl
@[simp, grind =] theorem V_cornell_apply (a b r : ℝ) : V_cornell a b r = -a / r + b * r := by rfl

/-- Cornell effective potential `V_eff(r) = ℓ ^ 2 / (2 * r ^ 2) - a / r + b * r`. -/
noncomputable def V_eff_cornell (ℓ a b r : ℝ) : ℝ := ℓ ^ 2 / (2 * r ^ 2) - a / r + b * r
theorem V_eff_cornell_def :
    V_eff_cornell = fun ℓ a b r ↦ ℓ ^ 2 / (2 * r ^ 2) - a / r + b * r := by rfl
@[simp, grind =] theorem V_eff_cornell_apply (ℓ a b r : ℝ) :
    V_eff_cornell ℓ a b r = ℓ ^ 2 / (2 * r ^ 2) - a / r + b * r := by rfl

theorem V_eff_cornell_eq_effectivePotential (ℓ a b r : ℝ) :
    V_eff_cornell ℓ a b r = TauCeti.effectivePotential 1 ℓ (V_cornell a b) r := by
  rw [V_eff_cornell_apply, TauCeti.effectivePotential_apply, V_cornell_apply]; ring

/-- First and second derivatives of `V_eff_cornell`. -/
noncomputable def V_eff_cornell' (ℓ a b r : ℝ) : ℝ := (b * r ^ 3 + a * r - ℓ ^ 2) / r ^ 3
theorem V_eff_cornell'_def :
    V_eff_cornell' = fun ℓ a b r ↦ (b * r ^ 3 + a * r - ℓ ^ 2) / r ^ 3 := by rfl
@[simp, grind =] theorem V_eff_cornell'_apply (ℓ a b r : ℝ) :
    V_eff_cornell' ℓ a b r = (b * r ^ 3 + a * r - ℓ ^ 2) / r ^ 3 := by rfl

/-- Second radial derivative of the Cornell effective potential `V_eff''(r)`. -/
noncomputable def V_eff_cornell'' (ℓ a r : ℝ) : ℝ := (3 * ℓ ^ 2 - 2 * a * r) / r ^ 4
theorem V_eff_cornell''_def :
    V_eff_cornell'' = fun ℓ a r ↦ (3 * ℓ ^ 2 - 2 * a * r) / r ^ 4 := by rfl
@[simp, grind =] theorem V_eff_cornell''_apply (ℓ a r : ℝ) :
    V_eff_cornell'' ℓ a r = (3 * ℓ ^ 2 - 2 * a * r) / r ^ 4 := by rfl

theorem hasDerivAt_V_cornell (a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_cornell a b) (a / r ^ 2 + b) r :=
  ((((hasDerivAt_inv hr).const_mul (-a)).add
      ((hasDerivAt_id r).const_mul b)).congr_of_eventuallyEq (.of_forall fun _ ↦ by
    simp only [Pi.add_apply, id_eq, V_cornell_apply]; ring)).congr_deriv (by field_simp [hr])

theorem hasDerivAt_V_eff_cornell (ℓ a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b r) r := by
  have h1 := (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (ℓ ^ 2 / 2)).add
    ((hasDerivAt_inv hr).const_mul (-a))
  refine ((h1.add ((hasDerivAt_id r).const_mul b)).congr_of_eventuallyEq (.of_forall fun _ ↦ by
    simp only [Pi.add_apply, Pi.inv_apply, id_eq, V_eff_cornell_apply]; ring)).congr_deriv ?_
  rw [V_eff_cornell'_apply]; field_simp [hr]; ring

theorem hasDerivAt_V_eff_cornell' (ℓ a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff_cornell' ℓ a b) (V_eff_cornell'' ℓ a r) r := by
  have h1 := (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul a).const_add b
  refine ((h1.sub (((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul
    (ℓ ^ 2))).congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_ne.mem_nhds hr) fun ρ hρ ↦ by
      simp only [Pi.sub_apply, Pi.inv_apply, V_eff_cornell'_apply]; field_simp [hρ])).congr_deriv
    (by rw [V_eff_cornell''_apply]; field_simp [hr]; norm_num; ring)

/-- Unique real critical point `r_min` of `V_eff_cornell` via `Real.cardanoRoot`, and hyperbolic
expression `(1902)-(1903)`. -/
noncomputable def r_min_cornell (a b ℓ : ℝ) : ℝ := Real.cardanoRoot (a / b) (-ℓ ^ 2 / b)
theorem r_min_cornell_def :
    r_min_cornell = fun a b ℓ ↦ Real.cardanoRoot (a / b) (-ℓ ^ 2 / b) := by rfl
@[simp, grind =] theorem r_min_cornell_apply (a b ℓ : ℝ) :
    r_min_cornell a b ℓ = Real.cardanoRoot (a / b) (-ℓ ^ 2 / b) := by rfl

/-- Hyperbolic representation of the Cornell effective potential minimum `r_min` `(1902)`. -/
noncomputable def r_min_cornell_hyp (a b ℓ : ℝ) : ℝ := 2 * √(a / (3 * b)) *
  Real.sinh (Real.arsinh (ℓ ^ 2 / (2 * b) * (3 * b / a) ^ ((3 : ℝ) / 2)) / 3)
theorem r_min_cornell_hyp_def : r_min_cornell_hyp = fun a b ℓ ↦ 2 * √(a / (3 * b)) *
    Real.sinh (Real.arsinh (ℓ ^ 2 / (2 * b) * (3 * b / a) ^ ((3 : ℝ) / 2)) / 3) := by rfl
@[simp, grind =] theorem r_min_cornell_hyp_apply (a b ℓ : ℝ) : r_min_cornell_hyp a b ℓ =
    2 * √(a / (3 * b)) *
      Real.sinh (Real.arsinh (ℓ ^ 2 / (2 * b) * (3 * b / a) ^ ((3 : ℝ) / 2)) / 3) := by rfl

theorem r_min_cornell_unique {a b ℓ r : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * r ^ 3 + a * r - ℓ ^ 2 = 0 ↔ r = r_min_cornell a b ℓ := by
  have heq : b * r ^ 3 + a * r - ℓ ^ 2 = 0 ↔
      Real.depressedCubic (a / b) (-ℓ ^ 2 / b) r = 0 := by
    rw [Real.depressedCubic_def]
    constructor <;> intro h <;> field_simp [hb.ne'] at h ⊢ <;> linarith
  rw [heq, r_min_cornell_apply]
  exact Real.depressedCubic_eq_zero_iff_eq_cardanoRoot (div_nonneg ha.le hb.le) (-ℓ ^ 2 / b) r

theorem existsUnique_cornell_critical {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! r : ℝ, b * r ^ 3 + a * r - ℓ ^ 2 = 0 :=
  ⟨r_min_cornell a b ℓ, (r_min_cornell_unique ha hb).mpr rfl,
    fun _ hr ↦ (r_min_cornell_unique ha hb).mp hr⟩

theorem r_min_cornell_root {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * r_min_cornell a b ℓ ^ 3 + a * r_min_cornell a b ℓ - ℓ ^ 2 = 0 :=
  (r_min_cornell_unique ha hb).mpr rfl

theorem r_min_cornell_pos {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) (hℓ : ℓ ≠ 0) :
    0 < r_min_cornell a b ℓ := by
  by_contra! hle
  have h1 := mul_nonpos_of_nonneg_of_nonpos hb.le (Odd.pow_nonpos (by decide : Odd 3) hle)
  linarith [r_min_cornell_root ha hb (ℓ := ℓ), sq_pos_of_ne_zero hℓ,
    mul_nonpos_of_nonneg_of_nonpos ha.le hle]

private theorem sinh_three_mul (θ : ℝ) :
    Real.sinh (3 * θ) = 4 * Real.sinh θ ^ 3 + 3 * Real.sinh θ := by
  rw [Real.sinh_eq, Real.sinh_eq,
    show Real.exp (3 * θ) = Real.exp θ ^ 3 by rw [← Real.exp_nat_mul]; norm_num,
    show Real.exp (-(3 * θ)) = Real.exp (-θ) ^ 3 by rw [← Real.exp_nat_mul]; congr 1; ring]
  have h3 : Real.exp θ * Real.exp (-θ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (3 / 2 : ℝ) * (Real.exp θ - Real.exp (-θ)) * h3

/-- Exact equivalence between `Real.cardanoRoot` and hyperbolic formula `(1902)-(1903)`. -/
theorem r_min_cornell_eq_hyp {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    r_min_cornell a b ℓ = r_min_cornell_hyp a b ℓ := by
  refine ((r_min_cornell_unique ha hb).mp ?_).symm; rw [r_min_cornell_hyp_apply]
  set s := Real.sinh (Real.arsinh (ℓ ^ 2 / (2 * b) * (3 * b / a) ^ ((3 : ℝ) / 2)) / 3)
  have hs : 4 * s ^ 3 + 3 * s = ℓ ^ 2 / (2 * b) * (3 * b / a) ^ ((3 : ℝ) / 2) := by
    rw [← sinh_three_mul, show 3 * (Real.arsinh _ / 3) = Real.arsinh _ by ring, Real.sinh_arsinh]
  have hpow : (3 * b / a) ^ ((3 : ℝ) / 2) = (3 * b / a) * √(3 * b / a) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsp : √(a / (3 * b)) * √(3 * b / a) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show a / (3 * b) * (3 * b / a) = 1 by field_simp [ha.ne', hb.ne'], Real.sqrt_one]
  calc b * (2 * √(a / (3 * b)) * s) ^ 3 + a * (2 * √(a / (3 * b)) * s) - ℓ ^ 2
      = (2 * b * √(a / (3 * b)) ^ 2 * (4 * s ^ 3) + 2 * a * s) * √(a / (3 * b)) - ℓ ^ 2 := by
        ring
    _ = (2 * a / 3) * √(a / (3 * b)) * (4 * s ^ 3 + 3 * s) - ℓ ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; field_simp [hb.ne']
    _ = ℓ ^ 2 * (√(a / (3 * b)) * √(3 * b / a)) - ℓ ^ 2 := by
        rw [hs, hpow]; field_simp [ha.ne', hb.ne']
    _ = 0 := by rw [hsp, mul_one, sub_self]

private theorem exists_slope_V_eff {a b ℓ x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y, V_eff_cornell' ℓ a b c =
      (V_eff_cornell ℓ a b y - V_eff_cornell ℓ a b x) / (y - x) :=
  exists_hasDerivAt_eq_slope (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) hxy
    (fun _ kc ↦ (hasDerivAt_V_eff_cornell ℓ a b (hx.trans_le kc.1).ne').continuousAt
      |>.continuousWithinAt) fun _ kc ↦ hasDerivAt_V_eff_cornell ℓ a b (hx.trans kc.1).ne'

theorem V_eff_cornell_strictAntiOn {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (V_eff_cornell ℓ a b) (Set.Ioc 0 (r_min_cornell a b ℓ)) := by
  intro x hx y hy hxy
  obtain ⟨c, hc, hsl⟩ := exists_slope_V_eff (ℓ := ℓ) (a := a) (b := b) hx.1 hxy
  have hnum : b * c ^ 3 + a * c - ℓ ^ 2 < 0 := by
    linarith [r_min_cornell_root ha hb (ℓ := ℓ), mul_lt_mul_of_pos_left (hc.2.trans_le hy.2) ha,
      mul_lt_mul_of_pos_left (Odd.strictMono_pow (by decide : Odd 3) (hc.2.trans_le hy.2)) hb]
  have hd := (V_eff_cornell'_apply ℓ a b c ▸ div_neg_of_neg_of_pos hnum
    (pow_pos (hx.1.trans hc.1) 3) : V_eff_cornell' ℓ a b c < 0)
  rw [hsl, div_lt_iff₀ (sub_pos.mpr hxy), zero_mul] at hd; linarith

theorem V_eff_cornell_strictMonoOn {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) (hℓ : ℓ ≠ 0) :
    StrictMonoOn (V_eff_cornell ℓ a b) (Set.Ici (r_min_cornell a b ℓ)) := by
  intro x hx y _ hxy; have hrm := r_min_cornell_pos ha hb hℓ
  obtain ⟨c, hc, hsl⟩ := exists_slope_V_eff (ℓ := ℓ) (a := a) (b := b) (hrm.trans_le hx) hxy
  have hnum : 0 < b * c ^ 3 + a * c - ℓ ^ 2 := by
    linarith [r_min_cornell_root ha hb (ℓ := ℓ), mul_lt_mul_of_pos_left (hx.trans_lt hc.1) ha,
      mul_lt_mul_of_pos_left (Odd.strictMono_pow (by decide : Odd 3) (hx.trans_lt hc.1)) hb]
  have hd := (V_eff_cornell'_apply ℓ a b c ▸ div_pos hnum
    (pow_pos ((hrm.trans_le hx).trans hc.1) 3) : 0 < V_eff_cornell' ℓ a b c)
  rw [hsl, lt_div_iff₀ (sub_pos.mpr hxy), zero_mul] at hd; linarith

/-- Global minimum property of `r_min_cornell` on `(0, ∞)`. -/
theorem V_eff_cornell_min {a b ℓ r : ℝ} (ha : 0 < a) (hb : 0 < b) (hℓ : ℓ ≠ 0) (hr : 0 < r) :
    V_eff_cornell ℓ a b (r_min_cornell a b ℓ) ≤ V_eff_cornell ℓ a b r ∧
      (V_eff_cornell ℓ a b (r_min_cornell a b ℓ) = V_eff_cornell ℓ a b r ↔
        r = r_min_cornell a b ℓ) := by
  have hrm := r_min_cornell_pos ha hb hℓ
  rcases lt_trichotomy r (r_min_cornell a b ℓ) with hlt | rfl | hgt
  · have hv := V_eff_cornell_strictAntiOn ha hb ⟨hr, hlt.le⟩ ⟨hrm, le_rfl⟩ hlt
    exact ⟨hv.le, ⟨fun heq ↦ absurd heq hv.ne, fun h ↦ absurd h hlt.ne⟩⟩
  · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hv := V_eff_cornell_strictMonoOn ha hb hℓ le_rfl hgt.le hgt
    exact ⟨hv.le, ⟨fun heq ↦ absurd heq hv.ne, fun h ↦ absurd h hgt.ne'⟩⟩

/-! ### Section 2: Turning Points, Depressed Cubic, Vieta Erratum, and Witness -/

/-- Monic turning-point cubic `r ^ 3 - (ℰ / b) r ^ 2 - (a / b) r + ℓ ^ 2 / (2 b)`. -/
noncomputable def cornellCubic (a b ℓ ℰ : ℝ) : Cubic ℝ := ⟨1, -(ℰ / b), -(a / b), ℓ ^ 2 / (2 * b)⟩
theorem cornellCubic_def :
    cornellCubic = fun a b ℓ ℰ ↦ (⟨1, -(ℰ / b), -(a / b), ℓ ^ 2 / (2 * b)⟩ : Cubic ℝ) := by rfl
@[simp, grind =] theorem cornellCubic_apply (a b ℓ ℰ : ℝ) :
    cornellCubic a b ℓ ℰ = ⟨1, -(ℰ / b), -(a / b), ℓ ^ 2 / (2 * b)⟩ := by rfl

private theorem cubic_factor_of_vieta {a b ℓ ℰ r₀ r₁ r₂ : ℝ} (hb : b ≠ 0)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) (r : ℝ) :
    2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2 =
      2 * b * (r - r₀) * (r - r₁) * (r₂ - r) := by
  field_simp [hb] at hs hm hp; linear_combination -2 * r ^ 2 * hs + 2 * r * hm - hp

/-- Motion reality numerator `2 ℰ r ^ 2 - 2 b r ^ 3 + 2 a r - ℓ ^ 2` equals `-2 b P(r)`. -/
theorem energy_sub_V_eff_cornell_eq {a b ℓ ℰ r : ℝ} (hb : b ≠ 0) (hr : r ≠ 0) :
    ℰ - V_eff_cornell ℓ a b r =
      (2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) / (2 * r ^ 2) ∧
      ℰ - V_eff_cornell ℓ a b r = -(b / r ^ 2) * (cornellCubic a b ℓ ℰ).toPoly.eval r := by
  rw [V_eff_cornell_apply, Cubic.eval_toPoly, cornellCubic_apply]
  constructor <;> · field_simp [hb, hr]; ring

/-- Erratum `(1909)`: printed RHS `(b / r) (r - r₀)(r - r₁)(r₂ - r)` misses `r⁻¹`
whenever `r ≠ 1` and `ℰ ≠ V_eff`; repaired RHS uses `b / r ^ 2`. -/
theorem erratum_cornell_1909_and_repaired {a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hb : b ≠ 0) (hr : r ≠ 0)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    ℰ - V_eff_cornell ℓ a b r = (b / r ^ 2) * (r - r₀) * (r - r₁) * (r₂ - r) ∧
      (r ≠ 1 → ℰ - V_eff_cornell ℓ a b r ≠ 0 →
        (b / r) * (r - r₀) * (r - r₁) * (r₂ - r) ≠ ℰ - V_eff_cornell ℓ a b r) := by
  have hrep : ℰ - V_eff_cornell ℓ a b r = (b / r ^ 2) * (r - r₀) * (r - r₁) * (r₂ - r) := by
    rw [(energy_sub_V_eff_cornell_eq hb hr).1, cubic_factor_of_vieta hb hs hm hp r]; field_simp [hr]
  refine ⟨hrep, fun hr1 hne heq ↦ ?_⟩; rw [hrep] at heq hne; field_simp [hr] at heq
  exact mul_ne_zero (sub_ne_zero.mpr hr1) hne (by field_simp [hr]; linear_combination b * heq)

theorem cornellCubic_turning_roots {a b ℓ ℰ : ℝ} (ha : 0 < a) (hb : 0 < b) (hℓ : ℓ ≠ 0)
    (hE : V_eff_cornell ℓ a b (r_min_cornell a b ℓ) < ℰ) :
    let P := cornellCubic a b ℓ ℰ
    0 < P.discr ∧ P.realRoot1 < 0 ∧ 0 < P.realRoot2 ∧ P.realRoot2 < r_min_cornell a b ℓ ∧
      r_min_cornell a b ℓ < P.realRoot3 ∧ P.realRoot1 + P.realRoot2 + P.realRoot3 = ℰ / b ∧
      P.realRoot1 * P.realRoot2 + P.realRoot1 * P.realRoot3 + P.realRoot2 * P.realRoot3 =
        -(a / b) ∧ P.realRoot1 * P.realRoot2 * P.realRoot3 = -(ℓ ^ 2 / (2 * b)) := by
  intro P; set rm := r_min_cornell a b ℓ; have hrm := r_min_cornell_pos ha hb hℓ
  set T : ℝ := 1 + |ℰ / b| + a / b + ℓ ^ 2 / (2 * b) + rm
  have hT_nn : 0 ≤ |ℰ / b| + a / b + ℓ ^ 2 / (2 * b) := (by positivity)
  have hTrm : rm < T := (by linarith); have hT0 : 0 < T := hrm.trans hTrm
  have hT1 : 1 ≤ T := (by linarith); have hTT2 : T ≤ T ^ 2 := (by nlinarith)
  have hP_negT : P.toPoly.eval (-T) < 0 := by
    dsimp only [P]; rw [Cubic.eval_toPoly, cornellCubic_apply, neg_sq]
    have h1 := mul_le_mul_of_nonneg_right (neg_le_abs (ℰ / b)) (sq_nonneg T)
    nlinarith [sq_pos_of_pos hT0, show (-T) ^ 3 = -(T ^ 2 * T) by ring,
      mul_le_mul_of_nonneg_left hTT2 (div_pos ha hb).le,
      le_mul_of_one_le_right (by positivity : 0 ≤ ℓ ^ 2 / (2 * b)) (by nlinarith : 1 ≤ T ^ 2)]
  have hP_zero : 0 < P.toPoly.eval 0 := by
    rw [show P.toPoly.eval 0 = ℓ ^ 2 / (2 * b) by
      dsimp only [P]; rw [Cubic.eval_toPoly, cornellCubic_apply]; ring]
    exact div_pos (sq_pos_of_ne_zero hℓ) (by positivity)
  have hP_rm : P.toPoly.eval rm < 0 := by
    have hsub := (energy_sub_V_eff_cornell_eq (a := a) (ℓ := ℓ) (ℰ := ℰ) hb.ne' hrm.ne').2
    nlinarith [sub_pos.mpr hE, div_pos hb (pow_pos hrm 2)]
  have hP_posT : 0 < P.toPoly.eval T := by
    dsimp only [P]; rw [Cubic.eval_toPoly, cornellCubic_apply]
    nlinarith [sq_pos_of_pos hT0, le_abs_self (ℰ / b), neg_le_abs (ℰ / b), sq_nonneg T,
      mul_le_mul_of_nonneg_left hTT2 (div_pos ha hb).le,
      div_pos (sq_pos_of_ne_zero hℓ) (by positivity : (0 : ℝ) < 2 * b)]
  have hcont : Continuous (fun x ↦ P.toPoly.eval x) := by simp only [Cubic.eval_toPoly]; fun_prop
  obtain ⟨r₀, hr₀_m, hr₀_e⟩ := intermediate_value_Ioo (by linarith : -T ≤ 0)
    hcont.continuousOn ⟨hP_negT, hP_zero⟩
  obtain ⟨r₁, hr₁_m, hr₁_e⟩ := intermediate_value_Ioo' hrm.le hcont.continuousOn ⟨hP_rm, hP_zero⟩
  obtain ⟨r₂, hr₂_m, hr₂_e⟩ := intermediate_value_Ioo hTrm.le hcont.continuousOn ⟨hP_rm, hP_posT⟩
  have h01 : r₀ < r₁ := hr₀_m.2.trans hr₁_m.1; have h12 : r₁ < r₂ := hr₁_m.2.trans hr₂_m.1
  have ha1 : (0 : ℝ) < P.a := by simp [P]
  obtain ⟨e0, e1, e2⟩ := Cubic.eq_realRoots_of_lt_of_eval_eq_zero ha1 h01 h12 hr₀_e hr₁_e hr₂_e
  let R : Cubic ℝ := ⟨1, -(r₀ + r₁ + r₂), r₀ * r₁ + r₀ * r₂ + r₁ * r₂, -(r₀ * r₁ * r₂)⟩
  have hPR : P = R := by
    set u := P.b - R.b; set v := P.c - R.c; set m := P.d - R.d
    have hq : ∀ z, P.toPoly.eval z = 0 → R.toPoly.eval z = 0 → u * z ^ 2 + v * z + m = 0 :=
      fun z hp hr ↦ by
        simp only [u, v, m, P, R, Cubic.eval_toPoly, cornellCubic_apply] at hp hr ⊢
        linear_combination hp - hr
    have hq0 := hq r₀ hr₀_e (by simp only [R, Cubic.eval_toPoly]; ring)
    have hq1 := hq r₁ hr₁_e (by simp only [R, Cubic.eval_toPoly]; ring)
    have hq2 := hq r₂ hr₂_e (by simp only [R, Cubic.eval_toPoly]; ring)
    have hl01 := mul_left_cancel₀ (sub_ne_zero.mpr h01.ne)
      (by linear_combination hq0 - hq1 : (r₀ - r₁) * (u * (r₀ + r₁) + v) = (r₀ - r₁) * 0)
    have hl12 := mul_left_cancel₀ (sub_ne_zero.mpr h12.ne)
      (by linear_combination hq1 - hq2 : (r₁ - r₂) * (u * (r₁ + r₂) + v) = (r₁ - r₂) * 0)
    have hu := mul_left_cancel₀ (sub_ne_zero.mpr (h01.trans h12).ne)
      (by linear_combination hl01 - hl12 : (r₀ - r₂) * u = (r₀ - r₂) * 0)
    have hv : v = 0 := (by linear_combination hl01 - (r₀ + r₁) * hu)
    ext <;> [rfl; exact sub_eq_zero.mp hu; exact sub_eq_zero.mp hv;
      exact sub_eq_zero.mp (by linear_combination hq0 - r₀ ^ 2 * hu - r₀ * hv)]
  have hdisc : 0 < P.discr := by
    rw [hPR, show R.discr = ((r₀ - r₁) * (r₀ - r₂) * (r₁ - r₂)) ^ 2 by
      simp [R, Cubic.discr_mk]; ring]
    exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h01.ne)
      (sub_ne_zero.mpr (h01.trans h12).ne)) (sub_ne_zero.mpr h12.ne))
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_pos ha1.ne' hdisc
  have hs := Cubic.sum_realRoots ha1; have hm := Cubic.mul_add_mul_realRoots ha1 hΔ₀
  have hp := Cubic.prod_realRoots ha1 hdisc.le hΔ₀
  have haP : P.a = 1 := rfl; rw [haP] at hs hm hp
  rw [show P.b = -(ℰ / b) from rfl] at hs; rw [show P.c = -(a / b) from rfl] at hm
  rw [show P.d = ℓ ^ 2 / (2 * b) from rfl] at hp
  refine ⟨hdisc, e0 ▸ hr₀_m.2, e1 ▸ hr₁_m.1, e1 ▸ hr₁_m.2, e2 ▸ hr₂_m.1, ?_, ?_, ?_⟩ <;>
    linarith

/-- Depressed-cubic parameters `p` and `q` `(1918)-(1919)`. -/
noncomputable def cornellDepressedP (a b ℰ : ℝ) : ℝ := -(1 / 3) * (a / b + ℰ ^ 2 / (3 * b ^ 2))
theorem cornellDepressedP_def :
    cornellDepressedP = fun a b ℰ ↦ -(1 / 3) * (a / b + ℰ ^ 2 / (3 * b ^ 2)) := by rfl
@[simp, grind =] theorem cornellDepressedP_apply (a b ℰ : ℝ) :
    cornellDepressedP a b ℰ = -(1 / 3) * (a / b + ℰ ^ 2 / (3 * b ^ 2)) := by rfl

/-- Depressed-cubic constant term `q` for the Cornell turning-point cubic `(1919)`. -/
noncomputable def cornellDepressedQ (a b ℓ ℰ : ℝ) : ℝ :=
  (1 / 2) * (ℓ ^ 2 / (2 * b) - 2 * ℰ ^ 3 / (27 * b ^ 3) - a * ℰ / (3 * b ^ 2))
theorem cornellDepressedQ_def : cornellDepressedQ = fun a b ℓ ℰ ↦
    (1 / 2) * (ℓ ^ 2 / (2 * b) - 2 * ℰ ^ 3 / (27 * b ^ 3) - a * ℰ / (3 * b ^ 2)) := by rfl
@[simp, grind =] theorem cornellDepressedQ_apply (a b ℓ ℰ : ℝ) : cornellDepressedQ a b ℓ ℰ =
    (1 / 2) * (ℓ ^ 2 / (2 * b) - 2 * ℰ ^ 3 / (27 * b ^ 3) - a * ℰ / (3 * b ^ 2)) := by rfl

theorem cornellCubic_depressed_eq (a b ℓ ℰ y : ℝ) :
    (cornellCubic a b ℓ ℰ).toPoly.eval (y + ℰ / (3 * b)) =
      y ^ 3 + 3 * cornellDepressedP a b ℰ * y + 2 * cornellDepressedQ a b ℓ ℰ := by
  rw [Cubic.eval_toPoly, cornellCubic_apply, cornellDepressedP_apply, cornellDepressedQ_apply]
  by_cases hb : b = 0 <;> [simp [hb]; (field_simp [hb]; ring)]

theorem cornell_depressed_discr_neg {a b ℓ ℰ : ℝ} (ha : 0 < a) (hb : 0 < b) (hℓ : ℓ ≠ 0)
    (hE : V_eff_cornell ℓ a b (r_min_cornell a b ℓ) < ℰ) :
    cornellDepressedQ a b ℓ ℰ ^ 2 + cornellDepressedP a b ℰ ^ 3 < 0 := by
  have hdisc := (cornellCubic_turning_roots ha hb hℓ hE).1
  have hsyz : (cornellCubic a b ℓ ℰ).discr =
      -108 * (cornellDepressedQ a b ℓ ℰ ^ 2 + cornellDepressedP a b ℰ ^ 3) := by
    rw [cornellCubic_apply, Cubic.discr_mk, cornellDepressedP_apply, cornellDepressedQ_apply]
    field_simp [hb.ne']; ring
  linarith

/-- Trigonometric angle `φ̂` and root expressions `(1923)-(1925)`. -/
noncomputable def cornellPhi (ρHat q : ℝ) : ℝ := Real.arccos (q / ρHat ^ 3)
theorem cornellPhi_def : cornellPhi = fun ρHat q ↦ Real.arccos (q / ρHat ^ 3) := by rfl
@[simp, grind =] theorem cornellPhi_apply (ρHat q : ℝ) :
    cornellPhi ρHat q = Real.arccos (q / ρHat ^ 3) := by rfl

/-- Negative turning-point cubic root `r₀` in trigonometric form `(1923)`. -/
noncomputable def cornellRoot0 (ρHat ℰ b φHat : ℝ) : ℝ :=
  ℰ / (3 * b) - 2 * ρHat * Real.cos (φHat / 3)
theorem cornellRoot0_def :
    cornellRoot0 = fun ρHat ℰ b φHat ↦ ℰ / (3 * b) - 2 * ρHat * Real.cos (φHat / 3) := by rfl
@[simp, grind =] theorem cornellRoot0_apply (ρHat ℰ b φHat : ℝ) :
    cornellRoot0 ρHat ℰ b φHat = ℰ / (3 * b) - 2 * ρHat * Real.cos (φHat / 3) := by rfl

/-- Inner positive turning-point cubic root `r₁` in trigonometric form `(1924)`. -/
noncomputable def cornellRoot1 (ρHat ℰ b φHat : ℝ) : ℝ :=
  ℰ / (3 * b) + 2 * ρHat * Real.cos ((φHat + Real.pi) / 3)
theorem cornellRoot1_def : cornellRoot1 = fun ρHat ℰ b φHat ↦
    ℰ / (3 * b) + 2 * ρHat * Real.cos ((φHat + Real.pi) / 3) := by rfl
@[simp, grind =] theorem cornellRoot1_apply (ρHat ℰ b φHat : ℝ) : cornellRoot1 ρHat ℰ b φHat =
    ℰ / (3 * b) + 2 * ρHat * Real.cos ((φHat + Real.pi) / 3) := by rfl

/-- Outer positive turning-point cubic root `r₂` in trigonometric form `(1925)`. -/
noncomputable def cornellRoot2 (ρHat ℰ b φHat : ℝ) : ℝ :=
  ℰ / (3 * b) + 2 * ρHat * Real.cos ((φHat - Real.pi) / 3)
theorem cornellRoot2_def : cornellRoot2 = fun ρHat ℰ b φHat ↦
    ℰ / (3 * b) + 2 * ρHat * Real.cos ((φHat - Real.pi) / 3) := by rfl
@[simp, grind =] theorem cornellRoot2_apply (ρHat ℰ b φHat : ℝ) : cornellRoot2 ρHat ℰ b φHat =
    ℰ / (3 * b) + 2 * ρHat * Real.cos ((φHat - Real.pi) / 3) := by rfl

private theorem cornell_covariant_rel {a b ℓ ℰ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let P := cornellCubic a b ℓ ℰ; let p := cornellDepressedP a b ℰ
    let q := cornellDepressedQ a b ℓ ℰ
    P.deltaZero = 9 * |p| ∧ √|p| = √P.deltaZero / 3 ∧
      P.deltaOne = 54 * q ∧ q / √|p| ^ 3 = -P.vietaRatio := by
  intro P p q
  have hp_neg : p < 0 := by
    dsimp only [p]; rw [cornellDepressedP_apply]
    linarith [div_pos ha hb, show 0 ≤ ℰ ^ 2 / (3 * b ^ 2) by positivity]
  have hΔ₀ : P.deltaZero = 9 * |p| := by
    rw [abs_of_neg hp_neg]; dsimp only [P, p]
    rw [cornellCubic_apply, Cubic.deltaZero_mk, cornellDepressedP_apply]; field_simp [hb.ne']; ring
  have hsq : √|p| = √P.deltaZero / 3 := by
    rw [hΔ₀, Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  have hΔ₁ : P.deltaOne = 54 * q := by
    dsimp only [P, q]; rw [cornellCubic_apply, Cubic.deltaOne_mk, cornellDepressedQ_apply]
    field_simp [hb.ne']; ring
  exact ⟨hΔ₀, hsq, hΔ₁, by rw [Cubic.vietaRatio_def, hsq, hΔ₁]; ring⟩

/-- Sharp repair for `(1923)-(1929)` and `(2004)-(2012)`: `ρ̂ = √|p|` yields
`P.realRoot1, P.realRoot2, P.realRoot3` identically for all `q ∈ ℝ`. -/
theorem cornell_vieta_repaired {a b ℓ ℰ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let P := cornellCubic a b ℓ ℰ; let ρHat := √|cornellDepressedP a b ℰ|
    let φHat := cornellPhi ρHat (cornellDepressedQ a b ℓ ℰ)
    cornellRoot0 ρHat ℰ b φHat = P.realRoot1 ∧ cornellRoot1 ρHat ℰ b φHat = P.realRoot2 ∧
      cornellRoot2 ρHat ℰ b φHat = P.realRoot3 := by
  intro P ρHat φHat
  obtain ⟨_, hsq, _, hrat⟩ := cornell_covariant_rel ha hb (ℓ := ℓ) (ℰ := ℰ)
  have hφ : φHat = Real.pi - 3 * P.vietaAngle := by
    dsimp only [φHat, ρHat]; rw [cornellPhi_apply, hrat, Real.arccos_neg, Cubic.vietaAngle_def]
    ring
  have haP : P.a = 1 := rfl; have hbP : P.b = -(ℰ / b) := rfl; dsimp only [ρHat]
  refine ⟨?_, ?_, ?_⟩
  · rw [cornellRoot0_apply, Cubic.realRoot1_def, hφ, hsq, haP, hbP,
      show (Real.pi - 3 * P.vietaAngle) / 3 = Real.pi / 3 - P.vietaAngle by ring,
      show P.vietaAngle + 2 * Real.pi / 3 = Real.pi - (Real.pi / 3 - P.vietaAngle) by ring,
      Real.cos_pi_sub]; ring
  · rw [cornellRoot1_apply, Cubic.realRoot2_def, hφ, hsq, haP, hbP,
      show (Real.pi - 3 * P.vietaAngle + Real.pi) / 3 =
        2 * Real.pi - (P.vietaAngle + 4 * Real.pi / 3) by ring, Real.cos_two_pi_sub]; ring
  · rw [cornellRoot2_apply, Cubic.realRoot3_def, hφ, hsq, haP, hbP,
      show (Real.pi - 3 * P.vietaAngle - Real.pi) / 3 = -P.vietaAngle by ring, Real.cos_neg]; ring

/-- Erratum `(1923)-(1929)` and `(2004)-(2012)`: `ρ̂ = sgn(q) √|p|` swaps `r₀` and `r₂` when
`q < 0` and collapses to `ℰ / (3 b)` (dividing `0 / 0`) when `q = 0`. -/
theorem erratum_cornell_vieta_sgn_q {a b ℓ ℰ : ℝ} (ha : 0 < a) (hb : 0 < b) (hℓ : ℓ ≠ 0)
    (hE : V_eff_cornell ℓ a b (r_min_cornell a b ℓ) < ℰ) :
    let P := cornellCubic a b ℓ ℰ; let p := cornellDepressedP a b ℰ
    let q := cornellDepressedQ a b ℓ ℰ; let ρHat_paper := Real.sign q * √|p|
    let φHat_paper := cornellPhi ρHat_paper q
    (q < 0 → cornellRoot0 ρHat_paper ℰ b φHat_paper = P.realRoot3 ∧
      cornellRoot2 ρHat_paper ℰ b φHat_paper = P.realRoot1 ∧
      cornellRoot2 ρHat_paper ℰ b φHat_paper < 0 ∧ 0 < cornellRoot0 ρHat_paper ℰ b φHat_paper) ∧
    (q = 0 → ρHat_paper = 0 ∧ cornellRoot0 ρHat_paper ℰ b φHat_paper = ℰ / (3 * b) ∧
      cornellRoot1 ρHat_paper ℰ b φHat_paper = ℰ / (3 * b) ∧
      cornellRoot2 ρHat_paper ℰ b φHat_paper = ℰ / (3 * b) ∧
      (cornellRoot0 ρHat_paper ℰ b φHat_paper ≠ P.realRoot1 ∨
        cornellRoot2 ρHat_paper ℰ b φHat_paper ≠ P.realRoot3)) := by
  intro P p q ρHat_paper φHat_paper
  have hroots := cornellCubic_turning_roots ha hb hℓ hE
  obtain ⟨_, hsq, _, hrat⟩ := cornell_covariant_rel ha hb (ℓ := ℓ) (ℰ := ℰ)
  have haP : P.a = 1 := rfl; have hbP : P.b = -(ℰ / b) := rfl
  refine ⟨fun hq_neg ↦ ?_, fun hq_zero ↦ ?_⟩
  · have hρ : ρHat_paper = -√|p| := by dsimp only [ρHat_paper]; rw [Real.sign_of_neg hq_neg]; ring
    have hφ : φHat_paper = 3 * P.vietaAngle := by
      have hdisc := hroots.1; have hΔ₀ := Cubic.deltaZero_pos_of_discr_pos (by simp) hdisc
      have hθ := Cubic.vietaAngle_mem_Icc hdisc.le hΔ₀; dsimp only [φHat_paper]
      rw [cornellPhi_apply, hρ, show (-√|p|) ^ 3 = -(√|p| ^ 3) by ring,
        show q / -(√|p| ^ 3) = -(q / √|p| ^ 3) by ring, hrat, neg_neg,
        ← Cubic.cos_three_mul_vietaAngle hdisc.le hΔ₀]
      exact Real.arccos_cos (by linarith [hθ.1]) (by linarith [hθ.2])
    have hr0 : cornellRoot0 ρHat_paper ℰ b φHat_paper = P.realRoot3 := by
      rw [cornellRoot0_apply, Cubic.realRoot3_def, hρ, hφ, hsq, haP, hbP,
        show 3 * P.vietaAngle / 3 = P.vietaAngle by ring]; ring
    have hr2 : cornellRoot2 ρHat_paper ℰ b φHat_paper = P.realRoot1 := by
      rw [cornellRoot2_apply, Cubic.realRoot1_def, hρ, hφ, hsq, haP, hbP,
        show (3 * P.vietaAngle - Real.pi) / 3 = P.vietaAngle + 2 * Real.pi / 3 - Real.pi by ring,
        Real.cos_sub_pi]; ring
    exact ⟨hr0, hr2, hr2.symm ▸ hroots.2.1,
      hr0.symm ▸ (hroots.2.2.1.trans (hroots.2.2.2.1.trans hroots.2.2.2.2.1))⟩
  · have hρ : ρHat_paper = 0 := by dsimp only [ρHat_paper]; rw [hq_zero, Real.sign_zero, zero_mul]
    have h0 : cornellRoot0 ρHat_paper ℰ b φHat_paper = ℰ / (3 * b) := by
      rw [cornellRoot0_apply, hρ]; ring
    have h2 : cornellRoot2 ρHat_paper ℰ b φHat_paper = ℰ / (3 * b) := by
      rw [cornellRoot2_apply, hρ]; ring
    refine ⟨hρ, h0, by rw [cornellRoot1_apply, hρ]; ring, h2, ?_⟩
    by_contra! hboth
    linarith [hboth.1, hboth.2, h0, h2, hroots.2.1, hroots.2.2.1, hroots.2.2.2.1,
      hroots.2.2.2.2.1]

/-- Concrete witnesses for `erratum_cornell_vieta_sgn_q`: `q < 0` and `q = 0`. -/
theorem erratum_cornell_vieta_sgn_q_witnesses :
    let q_neg := cornellDepressedQ 1 (1 / 2) (1 / 2) 2
    let P_neg := cornellCubic 1 (1 / 2) (1 / 2) 2
    let ρHat_neg := Real.sign q_neg * √|cornellDepressedP 1 (1 / 2) 2|
    let q_z := cornellDepressedQ (5 / 2) 1 3 3
    let ρHat_z := Real.sign q_z * √|cornellDepressedP (5 / 2) 1 3|
    q_neg < 0 ∧ cornellRoot2 ρHat_neg 2 (1 / 2) (cornellPhi ρHat_neg q_neg) = P_neg.realRoot1 ∧
      cornellRoot2 ρHat_neg 2 (1 / 2) (cornellPhi ρHat_neg q_neg) < 0 ∧
      q_z = 0 ∧ ρHat_z = 0 := by
  have hE1 : V_eff_cornell (1 / 2) 1 (1 / 2) (r_min_cornell 1 (1 / 2) (1 / 2)) < 2 :=
    (V_eff_cornell_min (r := 1) (by norm_num) (by norm_num) (by norm_num)
      one_pos).1.trans_lt (by rw [V_eff_cornell_apply]; norm_num)
  have hE2 : V_eff_cornell 3 (5 / 2) 1 (r_min_cornell (5 / 2) 1 3) < 3 :=
    (V_eff_cornell_min (r := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1.trans_lt (by rw [V_eff_cornell_apply]; norm_num)
  have h1 := (erratum_cornell_vieta_sgn_q (by norm_num) (by norm_num) (by norm_num) hE1).1
  have h2 := (erratum_cornell_vieta_sgn_q (by norm_num) (by norm_num) (by norm_num) hE2).2
  have hqn : cornellDepressedQ 1 (1 / 2) (1 / 2) 2 < 0 := by rw [cornellDepressedQ_apply]; norm_num
  have hqz : cornellDepressedQ (5 / 2) 1 3 3 = 0 := by rw [cornellDepressedQ_apply]; norm_num
  exact ⟨hqn, (h1 hqn).2.1, (h1 hqn).2.2.1, hqz, (h2 hqz).1⟩

/-- Concrete root witness `(1931)` for `a = b = ℓ = ℰ = 1`. -/
theorem cornell_witness_one :
    let P := cornellCubic 1 1 1 1
    V_eff_cornell 1 1 1 (r_min_cornell 1 1 1) < 1 ∧
      P.realRoot1 ∈ Set.Ioo (-0.85465 : ℝ) (-0.85463) ∧
      P.realRoot2 ∈ Set.Ioo (0.40302 : ℝ) 0.40304 ∧
      P.realRoot3 ∈ Set.Ioo (1.45160 : ℝ) 1.45162 := by
  intro P
  have hE : V_eff_cornell 1 1 1 (r_min_cornell 1 1 1) < 1 :=
    (V_eff_cornell_min (a := 1) (b := 1) (ℓ := 1) (r := 1)
      one_pos one_pos one_ne_zero one_pos).1.trans_lt (by rw [V_eff_cornell_apply]; norm_num)
  have hcont : Continuous (fun x ↦ P.toPoly.eval x) := by simp only [Cubic.eval_toPoly]; fun_prop
  have hev : ∀ x : ℝ, P.toPoly.eval x = x ^ 3 - x ^ 2 - x + 1 / 2 := fun x ↦ by
    dsimp only [P]; rw [Cubic.eval_toPoly, cornellCubic_apply]; ring
  obtain ⟨r₀, hr₀, h0⟩ := intermediate_value_Ioo (a := -0.85465) (b := -0.85463) (by norm_num)
    hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [hev]; norm_num, by rw [hev]; norm_num⟩)
  obtain ⟨r₁, hr₁, h1⟩ := intermediate_value_Ioo' (a := 0.40302) (b := 0.40304) (by norm_num)
    hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [hev]; norm_num, by rw [hev]; norm_num⟩)
  obtain ⟨r₂, hr₂, h2⟩ := intermediate_value_Ioo (a := 1.45160) (b := 1.45162) (by norm_num)
    hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [hev]; norm_num, by rw [hev]; norm_num⟩)
  obtain ⟨e0, e1, e2⟩ := Cubic.eq_realRoots_of_lt_of_eval_eq_zero (by simp [P] : (0 : ℝ) < P.a)
    (by linarith [hr₀.2, hr₁.1]) (by linarith [hr₁.2, hr₂.1]) h0 h1 h2
  exact ⟨hE, e0 ▸ hr₀, e1 ▸ hr₁, e2 ▸ hr₂⟩

/-! ### Section 3: Decoupling ODE, Riccati Ansatz, and Elliptic-Integral Errata -/

/-- Repaired first-order ODE coefficient `P₁(r)` `(1933)` with `+ ℓ ^ 2`. -/
noncomputable def P1_cornell (a b ℓ ℰ r : ℝ) : ℝ := -1 / r +
  (9 * b * r ^ 2 - 6 * ℰ * r - 3 * a) / (2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2)
theorem P1_cornell_def : P1_cornell = fun a b ℓ ℰ r ↦ -1 / r +
    (9 * b * r ^ 2 - 6 * ℰ * r - 3 * a) /
      (2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2) := by rfl
@[simp, grind =] theorem P1_cornell_apply (a b ℓ ℰ r : ℝ) : P1_cornell a b ℓ ℰ r = -1 / r +
    (9 * b * r ^ 2 - 6 * ℰ * r - 3 * a) /
      (2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2) := by rfl

/-- Repaired zeroth-order ODE coefficient `P₂(r)` `(1934)` with `+ ℓ ^ 2`. -/
noncomputable def P2_cornell (a b ℓ ℰ r : ℝ) : ℝ :=
  (2 * b * r) / (2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2)
theorem P2_cornell_def : P2_cornell = fun a b ℓ ℰ r ↦
    (2 * b * r) / (2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2) := by rfl
@[simp, grind =] theorem P2_cornell_apply (a b ℓ ℰ r : ℝ) : P2_cornell a b ℓ ℰ r =
    (2 * b * r) / (2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2) := by rfl

private theorem energy_sub_V_eff_cornell_neg_div {a b ℓ ℰ r : ℝ} (hr : r ≠ 0) :
    ℰ - V_eff_cornell ℓ a b r =
      -(2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2) / (2 * r ^ 2) := by
  rw [V_eff_cornell_apply]; field_simp [hr]; ring

theorem P1_cornell_eq_odeP1 {a b ℓ ℰ r : ℝ} (hr : r ≠ 0)
    (hD : 2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2 ≠ 0) :
    P1_cornell a b ℓ ℰ r = odeP1 (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ r := by
  rw [P1_cornell_apply, odeP1_apply, energy_sub_V_eff_cornell_neg_div hr, V_eff_cornell'_apply]
  set D := 2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2; field_simp [hr, hD]; dsimp [D]; ring

theorem P2_cornell_eq_odeP2 {a b ℓ ℰ r : ℝ} (hr : r ≠ 0) :
    P2_cornell a b ℓ ℰ r =
      odeP2 (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) (V_eff_cornell'' ℓ a) ℰ ℓ r := by
  rw [P2_cornell_apply, odeP2_apply, energy_sub_V_eff_cornell_neg_div hr, V_eff_cornell'_apply,
    V_eff_cornell''_apply]
  field_simp [hr]; ring

/-- Erratum `(1933)-(1934)`: printed denominators ending in `- 3 a` instead of `+ ℓ ^ 2` fail
`odeP1`/`odeP2` whenever `ℓ ^ 2 + 3 a ≠ 0` (witnessed by `a = b = ℓ = ℰ = 1, r = 2`). -/
theorem erratum_cornell_P1_P2 {a b ℓ ℰ r : ℝ} (hr : r ≠ 0) (hb : b ≠ 0) (hℓa : ℓ ^ 2 + 3 * a ≠ 0)
    (hDr : 2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2 ≠ 0)
    (hDp : 2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r - 3 * a ≠ 0) :
    let P1_paper := -1 / r + (9 * b * r ^ 2 - 6 * ℰ * r - 3 * a) /
      (2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r - 3 * a)
    let P2_paper := (2 * b * r) / (2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r - 3 * a)
    P2_paper ≠ odeP2 (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) (V_eff_cornell'' ℓ a) ℰ ℓ r ∧
      (9 * b * r ^ 2 - 6 * ℰ * r - 3 * a ≠ 0 →
        P1_paper ≠ odeP1 (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ r) := by
  intro P1_paper P2_paper; rw [← P2_cornell_eq_odeP2 hr, ← P1_cornell_eq_odeP1 hr hDr]
  refine ⟨fun heq ↦ ?_, fun hnum heq ↦ ?_⟩
  · dsimp only [P2_paper] at heq; rw [P2_cornell_apply] at heq
    have h1 := (div_eq_div_iff hDp hDr).mp heq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hr) hℓa (by linear_combination h1)
  · dsimp only [P1_paper] at heq; rw [P1_cornell_apply] at heq
    have h1 := (div_eq_div_iff hDp hDr).mp (add_left_cancel heq)
    exact mul_ne_zero hnum hℓa (by linear_combination h1)

/-- Complex Riccati ansatz `w_±(r)` `(1947)-(1948)`. -/
noncomputable def w_cornell (σ ℓ ℰ a b r : ℝ) : ℂ :=
  (σ : ℂ) * (Complex.I * ℓ) / (r * √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2))
theorem w_cornell_def : w_cornell = fun (σ ℓ ℰ a b r : ℝ) ↦ (σ : ℂ) * (Complex.I * ℓ) /
    (r * √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2)) := by rfl
@[simp, grind =] theorem w_cornell_apply (σ ℓ ℰ a b r : ℝ) : w_cornell σ ℓ ℰ a b r =
    (σ : ℂ) * (Complex.I * ℓ) /
      (r * √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2)) := by rfl

theorem hasDerivAt_w_cornell (σ ℓ ℰ a b : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hQ : 0 < 2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) :
    let Q : ℝ := 2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2
    HasDerivAt (w_cornell σ ℓ ℰ a b) (-w_cornell σ ℓ ℰ a b r *
      ((4 * ℰ * r ^ 2 - 5 * b * r ^ 3 + 3 * a * r - ℓ ^ 2 : ℝ) : ℂ) /
        ((r : ℂ) * (Q : ℂ))) r := by
  intro Q
  have hQ_d : HasDerivAt (fun ρ : ℝ ↦ 2 * ℰ * ρ ^ 2 - 2 * b * ρ ^ 3 + 2 * a * ρ - ℓ ^ 2)
      (4 * ℰ * r - 6 * b * r ^ 2 + 2 * a) r :=
    ((((hasDerivAt_pow 2 r).const_mul (2 * ℰ)).sub ((hasDerivAt_pow 3 r).const_mul (2 * b))).add
      ((hasDerivAt_id r).const_mul (2 * a))).sub_const (ℓ ^ 2) |>.congr_deriv (by norm_num; ring)
  have hD_d : HasDerivAt (fun ρ : ℝ ↦ ρ * √(2 * ℰ * ρ ^ 2 - 2 * b * ρ ^ 3 + 2 * a * ρ - ℓ ^ 2))
      ((4 * ℰ * r ^ 2 - 5 * b * r ^ 3 + 3 * a * r - ℓ ^ 2) / √Q) r := by
    refine ((hasDerivAt_id r).mul (hQ_d.sqrt hQ.ne')).congr_deriv ?_
    have hs : √Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'; have hsq : √Q ^ 2 = Q := Real.sq_sqrt hQ.le
    dsimp only [Q] at hs hsq ⊢
    generalize √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) = s at hs hsq ⊢
    simp only [id_eq]; field_simp [hs]; linear_combination (2 : ℝ) * hsq
  have hD_ne : ((r * √Q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hr (Real.sqrt_pos.mpr hQ).ne')
  refine (((hD_d.ofReal_comp).inv hD_ne).const_mul ((σ : ℂ) * (Complex.I * ℓ))
    |>.congr_of_eventuallyEq (.of_forall fun _ ↦ by
      simp only [w_cornell_apply, div_eq_mul_inv, Complex.ofReal_mul, Pi.inv_apply])).congr_deriv
    ?_
  rw [w_cornell_apply]
  have hS_ne : (√Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hQ).ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hQC : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hS2 : (√Q : ℂ) ^ 2 = (Q : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hQ.le]
  dsimp only [Q] at hS_ne hQC hS2 ⊢; push_cast at hS_ne hQC hS2 ⊢
  generalize (√(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) : ℂ) = s at hS_ne hS2 ⊢
  generalize (2 * ↑ℰ * ↑r ^ 2 - 2 * ↑b * ↑r ^ 3 + 2 * ↑a * ↑r - ↑ℓ ^ 2 : ℂ) = qC at hQC hS2 ⊢
  field_simp [hrC, hS_ne, hQC]; rw [hS2]

/-- `w_cornell` solves Riccati ODE `(1942)-(1943)` whenever `σ ^ 2 = 1`, `r ≠ 0`, `0 < Q`. -/
theorem cornell_riccati {σ ℓ ℰ a b r : ℝ} (hσ : σ ^ 2 = 1) (hr : r ≠ 0)
    (hQ : 0 < 2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) :
    let Q : ℝ := 2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2
    ∃ w' : ℂ, HasDerivAt (w_cornell σ ℓ ℰ a b) w' r ∧
      (r : ℂ) ^ 2 * (Q : ℂ) * (w' + w_cornell σ ℓ ℰ a b r ^ 2) +
        (r : ℂ) * ((4 * ℰ * r ^ 2 - 5 * b * r ^ 3 + 3 * a * r - ℓ ^ 2 : ℝ) : ℂ) *
          w_cornell σ ℓ ℰ a b r + (ℓ : ℂ) ^ 2 = 0 := by
  intro Q; refine ⟨_, hasDerivAt_w_cornell σ ℓ ℰ a b hr hQ, ?_⟩
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hQC : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hS2 : (√Q : ℂ) ^ 2 = (Q : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hQ.le]
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hw2 : w_cornell σ ℓ ℰ a b r ^ 2 = -((ℓ : ℂ) ^ 2) / ((r : ℂ) ^ 2 * (Q : ℂ)) := by
    rw [w_cornell_apply, div_pow, mul_pow, mul_pow, mul_pow, Complex.I_sq, hσC]
    dsimp only [Q] at hS2 ⊢; rw [hS2]; ring
  rw [hw2]; generalize (Q : ℂ) = q at hQC ⊢; field_simp [hrC, hQC]; ring

/-- Factored form `(1948)` of `w_±(r)` on `(r₁, r₂)`. -/
theorem w_cornell_eq_factored {σ ℓ ℰ a b r₀ r₁ r₂ : ℝ} (hb : 0 < b)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) (u : ℝ) :
    w_cornell σ ℓ ℰ a b u = ((σ : ℂ) * (Complex.I * ℓ / √(2 * b))) *
        ((1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u))) : ℝ) : ℂ) := by
  rw [w_cornell_apply, cubic_factor_of_vieta hb.ne' hs hm hp u,
    show 2 * b * (u - r₀) * (u - r₁) * (r₂ - u) =
      (2 * b) * ((u - r₀) * (u - r₁) * (r₂ - u)) by ring, Real.sqrt_mul (by positivity)]
  push_cast; ring

/-- Erratum `L1957`: `r₀ * r₁ * r₂ = -ℓ ^ 2 / (2 b) < 0` with `0 < r₁, r₂` forces `r₀ < 0`,
refuting `0 < r₀ < r₁ < r₂`. -/
theorem erratum_cornell_root_signs {b ℓ r₀ r₁ r₂ : ℝ} (hb : 0 < b) (hℓ : ℓ ≠ 0)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    r₀ < 0 ∧ ¬ (0 < r₀ ∧ r₀ < r₁ ∧ r₁ < r₂) := by
  have hneg : r₀ * (r₁ * r₂) < 0 := by
    rw [← mul_assoc, hp]; exact neg_neg_of_pos (div_pos (sq_pos_of_ne_zero hℓ) (by positivity))
  have hr₀ : r₀ < 0 := by nlinarith [mul_pos hr₁ hr₂]
  exact ⟨hr₀, fun h ↦ absurd (h.1.trans hr₀) (lt_irrefl 0)⟩

/-- Elliptic-integral phase `Σ(r)` `(1996)`. -/
noncomputable def Sigma_cornell (r₀ r₁ r₂ ℓ b r : ℝ) : ℝ :=
  (√2 * ℓ / (r₂ * √(b * (r₂ - r₀)))) * TauCeti.Real.legendrePi
    (Real.arcsin √((r₂ - r) / (r₂ - r₁))) √((r₂ - r₁) / (r₂ - r₀)) (1 - r₁ / r₂)
theorem Sigma_cornell_def : Sigma_cornell = fun r₀ r₁ r₂ ℓ b r ↦
    (√2 * ℓ / (r₂ * √(b * (r₂ - r₀)))) * TauCeti.Real.legendrePi
      (Real.arcsin √((r₂ - r) / (r₂ - r₁))) √((r₂ - r₁) / (r₂ - r₀)) (1 - r₁ / r₂) := by rfl
@[simp, grind =] theorem Sigma_cornell_apply (r₀ r₁ r₂ ℓ b r : ℝ) :
    Sigma_cornell r₀ r₁ r₂ ℓ b r = (√2 * ℓ / (r₂ * √(b * (r₂ - r₀)))) * TauCeti.Real.legendrePi
      (Real.arcsin √((r₂ - r) / (r₂ - r₁))) √((r₂ - r₁) / (r₂ - r₀)) (1 - r₁ / r₂) := by rfl

private theorem cubic_radicand_signs {r₀ r₁ r₂ r : ℝ} (hr₀₁ : r₀ < r₁) (hr : r ∈ Set.Ioo r₁ r₂) :
    (r - r₀) * (r - r₁) * (r - r₂) < 0 ∧ 0 < (r - r₀) * (r - r₁) * (r₂ - r) :=
  ⟨mul_neg_of_pos_of_neg (mul_pos (by linarith [hr.1]) (by linarith [hr.1])) (by linarith [hr.2]),
   mul_pos (mul_pos (by linarith [hr.1]) (by linarith [hr.1])) (by linarith [hr.2])⟩

theorem hasDerivAt_Sigma_cornell {r₀ r₁ r₂ ℓ b r : ℝ} (hb : 0 < b) (hr₀₁ : r₀ < r₁)
    (hr₁₂ : r₁ < r₂) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂) :
    HasDerivAt (Sigma_cornell r₀ r₁ r₂ ℓ b)
      (-ℓ / (r * √(2 * b * (r - r₀) * (r - r₁) * (r₂ - r)))) r := by
  have hr₀₂ : 0 < r₂ - r₀ := (by linarith); have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hW01 : 0 < (r - r₀) * (r - r₁) := mul_pos (by linarith [hr.1]) (by linarith [hr.1])
  refine (((hasDerivAt_legendrePi_cornell hr₀₁ hr₁₂ hr₁ hr).const_mul
    (√2 * ℓ / (r₂ * √(b * (r₂ - r₀))))).congr_of_eventuallyEq
      (.of_forall fun u ↦ (Sigma_cornell_apply r₀ r₁ r₂ ℓ b u).symm)).congr_deriv ?_
  rw [show 2 * b * (r - r₀) * (r - r₁) * (r₂ - r) =
      (2 * b) * (((r - r₀) * (r - r₁)) * (r₂ - r)) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * b), Real.sqrt_mul hW01.le,
    Real.sqrt_mul zero_le_two, Real.sqrt_mul hb.le]
  field_simp [hr₂.ne', (Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hr₀₂).ne',
    (hr₁.trans hr.1).ne', (Real.sqrt_pos.mpr hW01).ne',
    (Real.sqrt_pos.mpr (by linarith [hr.2] : 0 < r₂ - r)).ne', Real.sqrt_ne_zero'.mpr zero_lt_two]
  rw [Real.sq_sqrt zero_le_two]; ring

/-- Erratum `(1968)`: `(r - r₂)` under `√(...)` is negative on `(r₁, r₂)`, making paper's
RHS `0`; repaired formula with `(r₂ - r)` holds via `hasDerivAt_legendrePi_cornell`. -/
theorem erratum_cornell_1968_and_repaired {r₀ r₁ r₂ r : ℝ} (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂)
    (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂) :
    let piFn := fun u ↦ TauCeti.Real.legendrePi (Real.arcsin √((r₂ - u) / (r₂ - r₁)))
      √((r₂ - r₁) / (r₂ - r₀)) (1 - r₁ / r₂)
    (r - r₀) * (r - r₁) * (r - r₂) < 0 ∧ Real.sqrt ((r - r₀) * (r - r₁) * (r - r₂)) = 0 ∧
      ¬ HasDerivAt piFn (-(r₂ * √(r₂ - r₀)) /
        (2 * r * √((r - r₀) * (r - r₁) * (r - r₂)))) r ∧
      HasDerivAt piFn (-(r₂ * √(r₂ - r₀)) /
        (2 * r * √((r - r₀) * (r - r₁) * (r₂ - r)))) r := by
  intro piFn; obtain ⟨hneg, hW⟩ := cubic_radicand_signs hr₀₁ hr
  have hsq0 := Real.sqrt_eq_zero_of_nonpos hneg.le
  have hrep := hasDerivAt_legendrePi_cornell hr₀₁ hr₁₂ hr₁ hr
  refine ⟨hneg, hsq0, fun hbad ↦ ?_, hrep⟩
  have heq := hrep.unique hbad; rw [hsq0, mul_zero, div_zero] at heq
  exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (hr₁.trans hr₁₂)
    (Real.sqrt_pos.mpr (by linarith)))) (mul_pos (mul_pos two_pos (hr₁.trans hr.1))
      (Real.sqrt_pos.mpr hW))).ne heq

/-- Erratum `(1969)`: printed radicands with `(r - r₂)` are strictly negative
on `(r₁, r₂)`; repaired identity with `(r₂ - r)` has positive radicands and holds via Vieta. -/
theorem erratum_cornell_1969_and_repaired {a b ℓ r₀ r₁ r₂ r : ℝ} (hb : 0 < b) (hr₀₁ : r₀ < r₁)
    (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b)) (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    (r - r₀) * (r - r₁) * (r - r₂) < 0 ∧ 2 * b * (r - r₀) * (r - r₁) * (r - r₂) < 0 ∧
      0 < (r - r₀) * (r - r₁) * (r₂ - r) ∧ 0 < 2 * b * (r - r₀) * (r - r₁) * (r₂ - r) ∧
      ∃ d : ℝ, HasDerivAt (fun u ↦ u / √((u - r₀) * (u - r₁) * (r₂ - u))) d r ∧
        (√(2 * b) / r) * (r - r₀) * (r - r₁) * (r₂ - r) * d =
          (b * r ^ 3 + a * r - ℓ ^ 2) / (r * √(2 * b * (r - r₀) * (r - r₁) * (r₂ - r))) := by
  obtain ⟨hneg, hpos⟩ := cubic_radicand_signs hr₀₁ hr
  have hW_d : HasDerivAt (fun u ↦ (u - r₀) * (u - r₁) * (r₂ - u))
      ((r - r₁) * (r₂ - r) + (r - r₀) * (r₂ - r) - (r - r₀) * (r - r₁)) r :=
    ((((hasDerivAt_id r).sub_const r₀).mul ((hasDerivAt_id r).sub_const r₁)).mul
      ((hasDerivAt_const r r₂).sub (hasDerivAt_id r))).congr_deriv
      (by simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring)
  have hs_ne : √((r - r₀) * (r - r₁) * (r₂ - r)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨hneg, by nlinarith, hpos, by nlinarith, _,
    (hasDerivAt_id r).div (hW_d.sqrt hpos.ne') hs_ne, ?_⟩
  have hW_sq := Real.sq_sqrt hpos.le; have h2b_sq := Real.sq_sqrt (by positivity : 0 ≤ 2 * b)
  have ha_eq : a = -b * (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) := (by field_simp [hb.ne'] at hm; linarith)
  have hl_eq : ℓ ^ 2 = -2 * b * (r₀ * r₁ * r₂) := (by field_simp [hb.ne'] at hp; linarith)
  have hW2b : √(2 * b * (r - r₀) * (r - r₁) * (r₂ - r)) =
      √(2 * b) * √((r - r₀) * (r - r₁) * (r₂ - r)) := by
    rw [show 2 * b * (r - r₀) * (r - r₁) * (r₂ - r) =
      (2 * b) * ((r - r₀) * (r - r₁) * (r₂ - r)) by ring, Real.sqrt_mul (by positivity)]
  rw [hW2b]; simp only [id_eq]
  field_simp [(hr₁.trans hr.1).ne', hs_ne, Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * b)]
  rw [hW_sq, h2b_sq, ha_eq, hl_eq]; ring

/-- Erratum `(1964)`: printed `(r - r₂)` flips the sign of the `h'` term whenever `h' r ≠ 0`;
repaired `(r₂ - r)` matches `gFromH` identically. -/
theorem erratum_cornell_1964_and_repaired {a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) (h h' : ℝ → ℝ) :
    let g_rep := -(2 * b / r) * (r - r₀) * (r - r₁) * (r₂ - r) * h' r +
      (b * r ^ 3 + a * r - ℓ ^ 2) / r ^ 2 * h r
    let g_pap := -(2 * b / r) * (r - r₀) * (r - r₁) * (r - r₂) * h' r +
      (b * r ^ 3 + a * r - ℓ ^ 2) / r ^ 2 * h r
    g_rep = gFromH (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ h h' r ∧
      (h' r ≠ 0 → g_pap ≠ gFromH (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ h h' r) := by
  intro g_rep g_pap; have hr0 : r ≠ 0 := (hr₁.trans hr.1).ne'
  have hrep : g_rep = gFromH (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ h h' r := by
    dsimp only [g_rep]; rw [gFromH_apply, V_eff_cornell'_apply,
      (erratum_cornell_1909_and_repaired hb.ne' hr0 hs hm hp).1]; field_simp [hr0]; ring
  refine ⟨hrep, fun hh' heq ↦ ?_⟩; rw [← hrep] at heq
  have hpos : 0 < 4 * b / r * (r - r₀) * (r - r₁) * (r₂ - r) :=
    mul_pos (mul_pos (mul_pos (div_pos (mul_pos (by norm_num) hb) (hr₁.trans hr.1))
      (by linarith [hr.1])) (by linarith [hr.1])) (by linarith [hr.2])
  exact mul_ne_zero hpos.ne' hh' (by dsimp only [g_pap, g_rep] at heq; linear_combination heq)

/-! ### Section 4: Closed-Form `(h, g)`, LRL Conservation, `‖𝒜‖ = ℓ`, and Boxed Erratum -/

/-- Linearly independent solutions `h₁, h₂` `(1959)-(1960)` and `g₁, g₂` `(1978)-(1979)`. -/
noncomputable def h₁_cornell (ℓ ℰ a b r₀ r₁ r₂ r : ℝ) : ℝ := r /
  √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r)
theorem h₁_cornell_def : h₁_cornell = fun ℓ ℰ a b r₀ r₁ r₂ r ↦ r /
    √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) *
      Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r) := by rfl
@[simp, grind =] theorem h₁_cornell_apply (ℓ ℰ a b r₀ r₁ r₂ r : ℝ) :
    h₁_cornell ℓ ℰ a b r₀ r₁ r₂ r = r / √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) *
      Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r) := by rfl

/-- Second fundamental solution `h₂(r)` for the Cornell potential `(1995)`. -/
noncomputable def h₂_cornell (ℓ ℰ a b r₀ r₁ r₂ r : ℝ) : ℝ := r /
  √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r)
theorem h₂_cornell_def : h₂_cornell = fun ℓ ℰ a b r₀ r₁ r₂ r ↦ r /
    √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) *
      Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) := by rfl
@[simp, grind =] theorem h₂_cornell_apply (ℓ ℰ a b r₀ r₁ r₂ r : ℝ) :
    h₂_cornell ℓ ℰ a b r₀ r₁ r₂ r = r / √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) *
      Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) := by rfl

/-- First companion function `g₁(r) = -(ℓ/r) sin(Σ(r))` for the Cornell potential `(1994)`. -/
noncomputable def g₁_cornell (r₀ r₁ r₂ ℓ b r : ℝ) : ℝ :=
  -(ℓ / r) * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r)
theorem g₁_cornell_def : g₁_cornell = fun r₀ r₁ r₂ ℓ b r ↦
    -(ℓ / r) * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) := by rfl
@[simp, grind =] theorem g₁_cornell_apply (r₀ r₁ r₂ ℓ b r : ℝ) :
    g₁_cornell r₀ r₁ r₂ ℓ b r = -(ℓ / r) * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) := by rfl

/-- Second companion function `g₂(r) = (ℓ/r) cos(Σ(r))` for the Cornell potential `(1994)`. -/
noncomputable def g₂_cornell (r₀ r₁ r₂ ℓ b r : ℝ) : ℝ :=
  (ℓ / r) * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r)
theorem g₂_cornell_def : g₂_cornell = fun r₀ r₁ r₂ ℓ b r ↦
    (ℓ / r) * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r) := by rfl
@[simp, grind =] theorem g₂_cornell_apply (r₀ r₁ r₂ ℓ b r : ℝ) :
    g₂_cornell r₀ r₁ r₂ ℓ b r = (ℓ / r) * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r) := by rfl

/-- Repaired linear combination `(c₁, c₂)` of `(h₁, h₂)` and `(g₁, g₂)` `(1994)-(1995)`. -/
noncomputable def h_cornell (c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ r : ℝ) : ℝ :=
  c₁ * h₁_cornell ℓ ℰ a b r₀ r₁ r₂ r + c₂ * h₂_cornell ℓ ℰ a b r₀ r₁ r₂ r
theorem h_cornell_def : h_cornell = fun c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ r ↦
    c₁ * h₁_cornell ℓ ℰ a b r₀ r₁ r₂ r + c₂ * h₂_cornell ℓ ℰ a b r₀ r₁ r₂ r := by rfl
@[simp, grind =] theorem h_cornell_apply (c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ r : ℝ) :
    h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ r =
      c₁ * h₁_cornell ℓ ℰ a b r₀ r₁ r₂ r + c₂ * h₂_cornell ℓ ℰ a b r₀ r₁ r₂ r := by rfl

/-- Repaired linear combination `g(r) = c₁ g₁(r) + c₂ g₂(r)` `(1994)`. -/
noncomputable def g_cornell (c₁ c₂ r₀ r₁ r₂ ℓ b r : ℝ) : ℝ :=
  c₁ * g₁_cornell r₀ r₁ r₂ ℓ b r + c₂ * g₂_cornell r₀ r₁ r₂ ℓ b r
theorem g_cornell_def : g_cornell = fun c₁ c₂ r₀ r₁ r₂ ℓ b r ↦
    c₁ * g₁_cornell r₀ r₁ r₂ ℓ b r + c₂ * g₂_cornell r₀ r₁ r₂ ℓ b r := by rfl
@[simp, grind =] theorem g_cornell_apply (c₁ c₂ r₀ r₁ r₂ ℓ b r : ℝ) :
    g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b r =
      c₁ * g₁_cornell r₀ r₁ r₂ ℓ b r + c₂ * g₂_cornell r₀ r₁ r₂ ℓ b r := by rfl

/-- Ansatz `(1938)` matches `h₁_cornell ± i h₂_cornell` via
`integral_inv_id_mul_sqrt_cubic_cornell`. -/
theorem cornell_ansatz_matches_h1_h2 {σ a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hσ : σ ^ 2 = 1) (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    ((r / √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) : ℝ) : ℂ) *
        Complex.exp (∫ u in r..r₂, w_cornell σ ℓ ℰ a b u) =
      (h₁_cornell ℓ ℰ a b r₀ r₁ r₂ r : ℂ) +
        (σ : ℂ) * Complex.I * (h₂_cornell ℓ ℰ a b r₀ r₁ r₂ r : ℂ) := by
  have hint_eq : ∫ u in r..r₂, w_cornell σ ℓ ℰ a b u =
      (σ : ℂ) * Complex.I * (Sigma_cornell r₀ r₁ r₂ ℓ b r : ℂ) := by
    have hcongr : ∫ u in r..r₂, w_cornell σ ℓ ℰ a b u =
        ∫ u in r..r₂, ((σ : ℂ) * (Complex.I * ℓ / √(2 * b))) *
          ((1 / (u * √((u - r₀) * (u - r₁) * (r₂ - u))) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun u _ ↦ w_cornell_eq_factored hb hs hm hp u
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_inv_id_mul_sqrt_cubic_cornell hr₀₁ hr₁₂ hr₁ hr, Sigma_cornell_apply]
    have hr₀₂ : 0 < r₂ - r₀ := (by linarith); have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul hb.le]
    set piVal := TauCeti.Real.legendrePi
      (Real.arcsin √((r₂ - r) / (r₂ - r₁))) √((r₂ - r₁) / (r₂ - r₀)) (1 - r₁ / r₂)
    have hsq2 : (√2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two),
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne',
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr₀₂).ne', Complex.ofReal_ne_zero.mpr hr₂.ne']
    rw [hsq2]
  rw [hint_eq, show (σ : ℂ) * Complex.I * (Sigma_cornell r₀ r₁ r₂ ℓ b r : ℂ) =
      (((σ * Sigma_cornell r₀ r₁ r₂ ℓ b r : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    h₁_cornell_apply, h₂_cornell_apply]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
    simp [Real.cos_neg, Real.sin_neg] <;> ring

private theorem cornell_Q_pos {a b ℓ ℰ r₀ r₁ r₂ u : ℝ} (hb : 0 < b) (hr₀₁ : r₀ < r₁)
    (hr₁ : 0 < r₁) (hu : u ∈ Set.Ioo r₁ r₂) (hs : r₀ + r₁ + r₂ = ℰ / b)
    (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b)) (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    0 < 2 * ℰ * u ^ 2 - 2 * b * u ^ 3 + 2 * a * u - ℓ ^ 2 ∧
      √(2 * ℰ * u ^ 2 - 2 * b * u ^ 3 + 2 * a * u - ℓ ^ 2) ≠ 0 ∧
      0 < ℰ - V_eff_cornell ℓ a b u ∧ 0 < u ∧ √(2 * (ℰ - V_eff_cornell ℓ a b u)) =
        √(2 * ℰ * u ^ 2 - 2 * b * u ^ 3 + 2 * a * u - ℓ ^ 2) / u := by
  have hu0 : 0 < u := hr₁.trans hu.1
  have hQ : 0 < 2 * ℰ * u ^ 2 - 2 * b * u ^ 3 + 2 * a * u - ℓ ^ 2 := by
    rw [cubic_factor_of_vieta hb.ne' hs hm hp u]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by linarith [hu.1]))
      (by linarith [hu.1])) (by linarith [hu.2])
  have hEV : 0 < ℰ - V_eff_cornell ℓ a b u := by
    rw [(energy_sub_V_eff_cornell_eq hb.ne' hu0.ne').1]; positivity
  refine ⟨hQ, (Real.sqrt_pos.mpr hQ).ne', hEV, hu0, ?_⟩
  rw [show 2 * (ℰ - V_eff_cornell ℓ a b u) =
      (2 * ℰ * u ^ 2 - 2 * b * u ^ 3 + 2 * a * u - ℓ ^ 2) / u ^ 2 by
        rw [V_eff_cornell_apply]; field_simp [hu0.ne']; ring,
    Real.sqrt_div hQ.le, Real.sqrt_sq hu0.le]

private theorem hasDerivAt_trig_sigma (α β : ℝ) {r₀ r₁ r₂ ℓ b r : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂) :
    HasDerivAt (fun u ↦ α * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b u) +
        β * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b u))
      ((α * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) -
        β * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r)) *
        (ℓ / (r * √(2 * b * (r - r₀) * (r - r₁) * (r₂ - r))))) r := by
  have hS := hasDerivAt_Sigma_cornell hb hr₀₁ (hr.1.trans hr.2) hr₁ hr (ℓ := ℓ)
  refine ((hS.cos.const_mul α).add (hS.sin.const_mul β)).congr_deriv ?_
  generalize √(2 * b * (r - r₀) * (r - r₁) * (r₂ - r)) = s; ring

private theorem hasDerivAt_mul_trig_g (α β : ℝ) {r₀ r₁ r₂ ℓ b r : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂) :
    HasDerivAt (fun u ↦ u * ((ℓ / u) * (β * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b u) +
        α * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b u))))
      (ℓ * ((α * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) -
        β * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r)) *
        (ℓ / (r * √(2 * b * (r - r₀) * (r - r₁) * (r₂ - r)))))) r :=
  ((hasDerivAt_trig_sigma α β hb hr₀₁ hr₁ hr).const_mul ℓ).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ by
      dsimp only; field_simp [(hr₁.trans hu.1).ne']; ring)

private theorem hasDerivAt_sqrt_mul_h_cornell (c₁ c₂ : ℝ) {a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    HasDerivAt (fun u ↦ √(2 * (ℰ - V_eff_cornell ℓ a b u)) * h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ u)
      (-g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b r /
        √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2)) r := by
  have hev : (fun u ↦ √(2 * (ℰ - V_eff_cornell ℓ a b u)) * h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ u) =ᶠ[
      nhds r] fun u ↦ c₁ * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b u) +
        c₂ * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b u) := by
    refine Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ ?_
    obtain ⟨_, hsQ, _, hu0, hsq⟩ := cornell_Q_pos hb hr₀₁ hr₁ hu hs hm hp
    dsimp only; rw [hsq, h_cornell_apply, h₁_cornell_apply, h₂_cornell_apply]
    generalize √(2 * ℰ * u ^ 2 - 2 * b * u ^ 3 + 2 * a * u - ℓ ^ 2) = s at hsQ ⊢
    field_simp [hu0.ne', hsQ]
  refine ((hasDerivAt_trig_sigma c₁ c₂ hb hr₀₁ hr₁ hr).congr_of_eventuallyEq hev).congr_deriv ?_
  obtain ⟨_, hsQ, _, hu0, _⟩ := cornell_Q_pos hb hr₀₁ hr₁ hr hs hm hp
  rw [← cubic_factor_of_vieta hb.ne' hs hm hp r, g_cornell_apply, g₁_cornell_apply,
    g₂_cornell_apply]
  generalize √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) = s at hsQ ⊢
  field_simp [hu0.ne', hsQ]; ring

private theorem hasDerivAt_mul_g_cornell (c₁ c₂ : ℝ) {a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    HasDerivAt (fun u ↦ u * g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b u)
      (ℓ ^ 2 / r ^ 2 * h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ r) r := by
  have hev : (fun u ↦ u * g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b u) =ᶠ[nhds r]
      fun u ↦ u * ((ℓ / u) * (-c₁ * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b u) +
        c₂ * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b u))) :=
    .of_forall fun u ↦ by
      dsimp only; rw [g_cornell_apply, g₁_cornell_apply, g₂_cornell_apply]; ring
  refine ((hasDerivAt_mul_trig_g c₂ (-c₁) hb hr₀₁ hr₁ hr).congr_of_eventuallyEq hev).congr_deriv
    ?_
  obtain ⟨_, hsQ, _, hr0, _⟩ := cornell_Q_pos hb hr₀₁ hr₁ hr hs hm hp
  rw [← cubic_factor_of_vieta hb.ne' hs hm hp r, h_cornell_apply, h₁_cornell_apply,
    h₂_cornell_apply]
  generalize √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) = s at hsQ ⊢
  field_simp [hr0.ne', hsQ]; ring

private noncomputable def hDeriv_cornell (c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ r : ℝ) : ℝ :=
  (V_eff_cornell' ℓ a b r * h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ r -
    g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b r / r) / (2 * (ℰ - V_eff_cornell ℓ a b r))

private theorem hasDerivAt_h_cornell (c₁ c₂ : ℝ) {a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    HasDerivAt (h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂)
      (hDeriv_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ r) r := by
  obtain ⟨_, hsQ, hEV, hr0, hsq⟩ := cornell_Q_pos hb hr₀₁ hr₁ hr hs hm hp
  have hsF : √(2 * (ℰ - V_eff_cornell ℓ a b r)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hF : HasDerivAt (fun u ↦ √(2 * (ℰ - V_eff_cornell ℓ a b u)))
      (-V_eff_cornell' ℓ a b r / √(2 * (ℰ - V_eff_cornell ℓ a b r))) r := by
    refine ((Real.hasDerivAt_sqrt (by linarith : 2 * (ℰ - V_eff_cornell ℓ a b r) ≠ 0)).comp r
      (((hasDerivAt_V_eff_cornell ℓ a b hr0.ne').const_sub ℰ).const_mul 2)).congr_deriv ?_
    field_simp [hsF]
  have hev : h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ =ᶠ[nhds r]
      fun u ↦ (√(2 * (ℰ - V_eff_cornell ℓ a b u)) * h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ u) /
        √(2 * (ℰ - V_eff_cornell ℓ a b u)) :=
    Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ by
      have hFu : √(2 * (ℰ - V_eff_cornell ℓ a b u)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith [(cornell_Q_pos hb hr₀₁ hr₁ hu hs hm hp).2.2.1])).ne'
      dsimp only; field_simp [hFu]
  refine (((hasDerivAt_sqrt_mul_h_cornell c₁ c₂ hb hr₀₁ hr₁ hr hs hm hp).div hF hsF
    |>.congr_of_eventuallyEq hev)).congr_deriv ?_
  have hq2 : (√(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) / r) ^ 2 =
      2 * (ℰ - V_eff_cornell ℓ a b r) := by rw [← hsq, Real.sq_sqrt (by linarith)]
  rw [hDeriv_cornell, hsq, hq2]
  generalize √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) = s at hsQ ⊢
  field_simp [hsQ, hr0.ne', hEV.ne']; ring

/-- `g_cornell` equals `gFromH` on `(r₁, r₂)` for any `h'` satisfying `HasDerivAt h (h' r) r`. -/
theorem cornell_g_eq_gFromH (c₁ c₂ : ℝ) {a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) {h' : ℝ → ℝ}
    (hh : HasDerivAt (h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂) (h' r) r) :
    gFromH (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ
      (h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂) h' r = g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b r := by
  obtain ⟨_, hsQ, hEV, hr0, hsq⟩ := cornell_Q_pos hb hr₀₁ hr₁ hr hs hm hp
  rw [gFromH_eq_deriv_sqrt hEV (hasDerivAt_V_eff_cornell ℓ a b hr0.ne') hh
    (hasDerivAt_sqrt_mul_h_cornell c₁ c₂ hb hr₀₁ hr₁ hr hs hm hp), hsq]
  generalize √(2 * ℰ * r ^ 2 - 2 * b * r ^ 3 + 2 * a * r - ℓ ^ 2) = s at hsQ ⊢
  field_simp [hr0.ne', hsQ]

/-- `(h_cornell, g_cornell)` satisfies `(e1)`, `(e2)`, and `(equah)` on `(r₁, r₂)`. -/
theorem cornell_solves_equah_and_e1_e2 (c₁ c₂ : ℝ) {a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    let h := h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂; let g := g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b
    ∃ h' : ℝ → ℝ, ∃ h'' g' : ℝ, HasDerivAt h (h' r) r ∧ HasDerivAt h' h'' r ∧ HasDerivAt g g' r ∧
      HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      (2 * (ℰ - V_eff_cornell ℓ a b r) * h' r - V_eff_cornell' ℓ a b r * h r + g r / r = 0) ∧
      ((g r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0) ∧
      (h'' + odeP1 (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ r * h' r +
        odeP2 (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) (V_eff_cornell'' ℓ a) ℰ ℓ r *
          h r = 0) ∧ (h'' + P1_cornell a b ℓ ℰ r * h' r + P2_cornell a b ℓ ℰ r * h r = 0) := by
  intro h g; obtain ⟨hQ, _, hEV, hr0, _⟩ := cornell_Q_pos hb hr₀₁ hr₁ hr hs hm hp
  set h' := hDeriv_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂
  have hh : HasDerivAt h (h' r) r := hasDerivAt_h_cornell c₁ c₂ hb hr₀₁ hr₁ hr hs hm hp
  have hrg := hasDerivAt_mul_g_cornell c₁ c₂ hb hr₀₁ hr₁ hr hs hm hp (ℰ := ℰ) (a := a)
  have hg_d : HasDerivAt g ((ℓ ^ 2 / r ^ 2 * h r * r - (r * g r) * 1) / r ^ 2) r := by
    refine ((hrg.div (hasDerivAt_id r) hr0.ne').congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_ne.mem_nhds hr0.ne') fun ρ hρ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.div_apply, id_eq]; dsimp only [g]; field_simp [hρ]
    · simp only [id_eq]; dsimp only [g, h]
  have hV := hasDerivAt_V_eff_cornell ℓ a b hr0.ne'
  have hV' := hasDerivAt_V_eff_cornell' ℓ a b hr0.ne'
  have hh'_d := ((hV'.mul hh).sub (hg_d.div (hasDerivAt_id r) hr0.ne')).div
    ((hV.const_sub ℰ).const_mul 2) (by linarith : 2 * (ℰ - V_eff_cornell ℓ a b r) ≠ 0)
  obtain ⟨h''v, hh'⟩ : ∃ d : ℝ, HasDerivAt h' ((fun _ ↦ d) r) r :=
    ⟨_, hh'_d.congr_of_eventuallyEq (.of_forall fun _ ↦ by
      simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, id_eq, h', hDeriv_cornell, h, g])⟩
  have he1 : 2 * (ℰ - V_eff_cornell ℓ a b r) * h' r - V_eff_cornell' ℓ a b r * h r +
      g r / r = 0 := by dsimp only [h']; rw [hDeriv_cornell]; field_simp [hEV.ne', hr0.ne']; ring
  have he2 : (g r + r * ((ℓ ^ 2 / r ^ 2 * h r * r - r * g r * 1) / r ^ 2)) -
      ℓ ^ 2 / r ^ 2 * h r = 0 := by field_simp [hr0.ne']; ring
  have hg_eq : ∀ u ∈ Set.Ioo r₁ r₂, gFromH (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ h h' u =
      g u := fun u hu ↦ by
    obtain ⟨_, _, hEVu, hu0, _⟩ := cornell_Q_pos hb hr₀₁ hr₁ hu hs hm hp
    dsimp only [h']; rw [gFromH_apply, hDeriv_cornell]; field_simp [hEVu.ne', hu0.ne']; ring
  have hrg_f : HasDerivAt (fun ρ ↦ ρ * gFromH (V_eff_cornell ℓ a b) (V_eff_cornell' ℓ a b) ℰ
      h h' ρ) (ℓ ^ 2 / r ^ 2 * h r) r := hrg.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ by dsimp only; rw [hg_eq u hu])
  have hode := (equah_iff_e1_e2 (h'' := fun _ ↦ h''v) hr0.ne' hEV.ne' hV hV' hh hh' hrg_f).mp
    ⟨by rw [hg_eq r hr]; exact he1, by rw [sub_self]⟩
  have hD : 2 * b * r ^ 3 - 2 * ℰ * r ^ 2 - 2 * a * r + ℓ ^ 2 ≠ 0 := (by linarith)
  refine ⟨h', h''v, _, hh, hh', hg_d, hrg, he1, he2, hode, ?_⟩
  rw [P1_cornell_eq_odeP1 hr0.ne' hD, P2_cornell_eq_odeP2 hr0.ne']; exact hode

/-- Conservation of `genLRL (g_cornell ...) (h_cornell ...)` along any Cornell central-force
orbit in `(r₁, r₂)`. -/
theorem cornell_genLRL_conserved (c₁ c₂ : ℝ) {m a b ℓ ℰ r₀ r₁ r₂ : ℝ} (hm0 : m ≠ 0)
    (hb : 0 < b) (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t) (hrt : r t ≠ 0)
    (hr_mem : ‖r t‖ ∈ Set.Ioo r₁ r₂)
    (hNL : m • r'' t = (-m * (a / ‖r t‖ ^ 2 + b) / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_cornell ℓ a b ‖r t‖ = ℰ) :
    HasDerivAt (fun s ↦ genLRL (g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b)
      (h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂) (r s) (r' s)) 0 t := by
  obtain ⟨h', _, _, hh, _, hg, _, he1, he2, _⟩ :=
    cornell_solves_equah_and_e1_e2 c₁ c₂ hb hr₀₁ hr₁ hr_mem hs hm hp
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  exact hasDerivAt_genLRL_zero (f := fun ρ ↦ -m * (a / ρ ^ 2 + b)) hm0 hr hr' hrt hNL hℓ
    (by rw [V_eff_cornell'_apply]; field_simp [hn, hm0]; ring) hE hg hh he1 he2

/-- Squared modulus `(c₁² + c₂²) ℓ²` and branch modulus `‖𝒜‖ = ℓ` `(1981)` on `(r₁, r₂)`. -/
theorem norm_sq_genLRL_cornell (c₁ c₂ : ℝ) {a b ℓ ℰ r₀ r₁ r₂ : ℝ} (hb : 0 < b)
    (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hs : r₀ + r₁ + r₂ = ℰ / b)
    (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b)) (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b)))
    {r r' : Vec3} (hr_mem : ‖r‖ ∈ Set.Ioo r₁ r₂) (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_cornell ℓ a b ‖r‖ = ℰ) :
    ‖genLRL (g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b) (h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂) r r'‖ ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * ℓ ^ 2 := by
  obtain ⟨hQ, hsQ, _, hr0, _⟩ := cornell_Q_pos hb hr₀₁ hr₁ hr_mem hs hm hp
  rw [norm_sq_genLRL_energy _ _ (V_eff_cornell ℓ a b) hℓ hE,
    show ℰ - V_eff_cornell ℓ a b ‖r‖ =
      (2 * ℰ * ‖r‖ ^ 2 - 2 * b * ‖r‖ ^ 3 + 2 * a * ‖r‖ - ℓ ^ 2) / (2 * ‖r‖ ^ 2) by
      rw [V_eff_cornell_apply]; field_simp [hr0.ne']; ring,
    g_cornell_apply, g₁_cornell_apply, g₂_cornell_apply,
    h_cornell_apply, h₁_cornell_apply, h₂_cornell_apply]
  have hQsq : √(2 * ℰ * ‖r‖ ^ 2 - 2 * b * ‖r‖ ^ 3 + 2 * a * ‖r‖ - ℓ ^ 2) ^ 2 =
      2 * ℰ * ‖r‖ ^ 2 - 2 * b * ‖r‖ ^ 3 + 2 * a * ‖r‖ - ℓ ^ 2 := Real.sq_sqrt hQ.le
  have hsc := Real.sin_sq_add_cos_sq (Sigma_cornell r₀ r₁ r₂ ℓ b ‖r‖)
  generalize (2 * ℰ * ‖r‖ ^ 2 - 2 * b * ‖r‖ ^ 3 + 2 * a * ‖r‖ - ℓ ^ 2 : ℝ) = q at hQ hQsq hsQ ⊢
  generalize √q = s at hQsq hsQ ⊢
  field_simp [hr0.ne', hsQ, hQ.ne']; rw [hQsq]; field_simp [hQ.ne']
  linear_combination (c₁ ^ 2 + c₂ ^ 2) * ℓ ^ 2 * hsc

theorem norm_genLRL_cornell_branches {a b ℓ ℰ r₀ r₁ r₂ : ℝ} (hb : 0 < b) (hr₀₁ : r₀ < r₁)
    (hr₁ : 0 < r₁) (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) {r r' : Vec3} (hr_mem : ‖r‖ ∈ Set.Ioo r₁ r₂)
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_cornell ℓ a b ‖r‖ = ℰ) :
    ‖genLRL (g₁_cornell r₀ r₁ r₂ ℓ b) (h₁_cornell ℓ ℰ a b r₀ r₁ r₂) r r'‖ = ℓ ∧
      ‖genLRL (g₂_cornell r₀ r₁ r₂ ℓ b) (h₂_cornell ℓ ℰ a b r₀ r₁ r₂) r r'‖ = ℓ := by
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ norm_nonneg _
  have hb1 := norm_sq_genLRL_cornell 1 0 hb hr₀₁ hr₁ hs hm hp hr_mem hℓ hE
  have hb2 := norm_sq_genLRL_cornell 0 1 hb hr₀₁ hr₁ hs hm hp hr_mem hℓ hE
  rw [show g_cornell 1 0 r₀ r₁ r₂ ℓ b = g₁_cornell r₀ r₁ r₂ ℓ b by ext; simp,
    show h_cornell 1 0 ℓ ℰ a b r₀ r₁ r₂ = h₁_cornell ℓ ℰ a b r₀ r₁ r₂ by ext; simp] at hb1
  rw [show g_cornell 0 1 r₀ r₁ r₂ ℓ b = g₂_cornell r₀ r₁ r₂ ℓ b by ext; simp,
    show h_cornell 0 1 ℓ ℰ a b r₀ r₁ r₂ = h₂_cornell ℓ ℰ a b r₀ r₁ r₂ by ext; simp] at hb2
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hℓ0).mp (by linarith),
    (sq_eq_sq₀ (norm_nonneg _) hℓ0).mp (by linarith)⟩

/-- Erratum `(1994)`: boxed `g_paper(r) = (ℓ / r)(c₁ sin Σ + c₂ cos Σ)` omits the minus sign on
`c₁ sin Σ`; whenever `c₁ ≠ 0` and `ℓ ≠ 0`, `(g_paper, h_cornell)` fails `(e2)` where `cos Σ ≠ 0`,
fails `(e1)` where `sin Σ ≠ 0`, and fails `(e2)` globally on `(r₁, r₂)`, whereas repaired
`g_cornell` satisfies both `(e1)` and `(e2)`. -/
theorem erratum_cornell_1994_and_repaired {c₁ c₂ a b ℓ ℰ r₀ r₁ r₂ r : ℝ} (hc₁ : c₁ ≠ 0)
    (hℓ : ℓ ≠ 0) (hb : 0 < b) (hr₀₁ : r₀ < r₁) (hr₁ : 0 < r₁) (hr : r ∈ Set.Ioo r₁ r₂)
    (hs : r₀ + r₁ + r₂ = ℰ / b) (hm : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = -(a / b))
    (hp : r₀ * r₁ * r₂ = -(ℓ ^ 2 / (2 * b))) :
    let h := h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂
    let g_pap : ℝ → ℝ := fun u ↦ (ℓ / u) * (c₁ * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b u) +
      c₂ * Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b u))
    let h' : ℝ → ℝ := fun u ↦ (V_eff_cornell' ℓ a b u * h u -
      g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b u / u) / (2 * (ℰ - V_eff_cornell ℓ a b u))
    (∃ gp, HasDerivAt (fun u ↦ u * g_pap u) gp r ∧
      (Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b r) ≠ 0 → gp - ℓ ^ 2 / r ^ 2 * h r ≠ 0)) ∧
      (Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) ≠ 0 →
        2 * (ℰ - V_eff_cornell ℓ a b r) * h' r - V_eff_cornell' ℓ a b r * h r +
          g_pap r / r ≠ 0) ∧
      (¬ ∀ u ∈ Set.Ioo r₁ r₂, ∃ gp, HasDerivAt (fun v ↦ v * g_pap v) gp u ∧
        gp - ℓ ^ 2 / u ^ 2 * h u = 0) ∧
      (∃ rg', HasDerivAt (fun u ↦ u * g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b u) rg' r ∧
        2 * (ℰ - V_eff_cornell ℓ a b r) * h' r - V_eff_cornell' ℓ a b r * h r +
          g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b r / r = 0 ∧ rg' - ℓ ^ 2 / r ^ 2 * h r = 0) := by
  intro h g_pap h'
  have hgp_d : ∀ u ∈ Set.Ioo r₁ r₂, ∃ gp, HasDerivAt (fun v ↦ v * g_pap v) gp u ∧
      gp - ℓ ^ 2 / u ^ 2 * h u = -(2 * c₁ * ℓ ^ 2 /
        (u * √(2 * ℰ * u ^ 2 - 2 * b * u ^ 3 + 2 * a * u - ℓ ^ 2))) *
          Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b u) := fun u hu ↦ by
    obtain ⟨_, hsQu, _, hu0, _⟩ := cornell_Q_pos hb hr₀₁ hr₁ hu hs hm hp
    refine ⟨_, hasDerivAt_mul_trig_g c₂ c₁ hb hr₀₁ hr₁ hu, ?_⟩
    rw [← cubic_factor_of_vieta hb.ne' hs hm hp u, show h u = h_cornell c₁ c₂ ℓ ℰ a b r₀ r₁ r₂ u
      from rfl, h_cornell_apply, h₁_cornell_apply, h₂_cornell_apply]
    generalize √(2 * ℰ * u ^ 2 - 2 * b * u ^ 3 + 2 * a * u - ℓ ^ 2) = su at hsQu ⊢
    field_simp [hu0.ne', hsQu]; ring
  obtain ⟨gp, hgp, hgp_eq⟩ := hgp_d r hr
  obtain ⟨_, hsQ, hEV, hr0, _⟩ := cornell_Q_pos hb hr₀₁ hr₁ hr hs hm hp
  refine ⟨⟨gp, hgp, fun hcos heq ↦ ?_⟩, fun hsin heq ↦ ?_, fun hall ↦ ?_, ?_⟩
  · rw [hgp_eq] at heq
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₁)
      (pow_ne_zero 2 hℓ)) (mul_ne_zero hr0.ne' hsQ))) hcos heq
  · have h_e1 : 2 * (ℰ - V_eff_cornell ℓ a b r) * h' r - V_eff_cornell' ℓ a b r * h r +
        g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b r / r = 0 := by
      dsimp only [h']; field_simp [hEV.ne', hr0.ne']; ring
    have hdiff : g_pap r / r - g_cornell c₁ c₂ r₀ r₁ r₂ ℓ b r / r = 0 := (by linarith)
    dsimp only [g_pap] at hdiff; rw [g_cornell_apply, g₁_cornell_apply, g₂_cornell_apply] at hdiff
    have h0 : 2 * c₁ * ℓ / r ^ 2 * Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) = 0 := by
      field_simp [hr0.ne'] at hdiff ⊢; linear_combination hdiff
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₁) hℓ)
      (pow_ne_zero 2 hr0.ne')) hsin h0
  · have hcos_all : ∀ u ∈ Set.Ioo r₁ r₂, Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b u) = 0 := by
      intro u hu; obtain ⟨gpu, hgpu, hpu⟩ := hall u hu
      obtain ⟨gpu', hgpu', hpu_eq⟩ := hgp_d u hu; rw [hgpu.unique hgpu', hpu_eq] at hpu
      obtain ⟨_, hsQu, _, hu0, _⟩ := cornell_Q_pos hb hr₀₁ hr₁ hu hs hm hp
      exact (mul_eq_zero.mp hpu).resolve_left (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) hc₁) (pow_ne_zero 2 hℓ)) (mul_ne_zero hu0.ne' hsQu)))
    have hcd0 : HasDerivAt (fun u ↦ Real.cos (Sigma_cornell r₀ r₁ r₂ ℓ b u)) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ hcos_all u hu)
    have hcd := (hasDerivAt_Sigma_cornell hb hr₀₁ (hr.1.trans hr.2) hr₁ hr (ℓ := ℓ)).cos
    have hsin0 : Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) = 0 := by
      have heq' : -(Real.sin (Sigma_cornell r₀ r₁ r₂ ℓ b r) *
          (-ℓ / (r * √(2 * b * (r - r₀) * (r - r₁) * (r₂ - r))))) = 0 := by
        rw [← neg_mul]; exact (hcd0.unique hcd).symm
      have hW : 0 < 2 * b * (r - r₀) * (r - r₁) * (r₂ - r) :=
        mul_pos (mul_pos (mul_pos (by positivity) (by linarith [hr.1]))
          (by linarith [hr.1])) (by linarith [hr.2])
      exact (mul_eq_zero.mp (neg_eq_zero.mp heq')).resolve_right
        (div_ne_zero (neg_ne_zero.mpr hℓ) (mul_ne_zero hr0.ne' (Real.sqrt_pos.mpr hW).ne'))
    have h1 := Real.sin_sq_add_cos_sq (Sigma_cornell r₀ r₁ r₂ ℓ b r)
    rw [hsin0, hcos_all r hr] at h1; norm_num at h1
  · have hrg := hasDerivAt_mul_g_cornell c₁ c₂ hb hr₀₁ hr₁ hr hs hm hp (ℰ := ℰ) (a := a)
    refine ⟨ℓ ^ 2 / r ^ 2 * h r, hrg, ?_, sub_self _⟩
    dsimp only [h']; field_simp [hEV.ne', hr0.ne']; ring

end

end Papers.arxiv_2305_04229
