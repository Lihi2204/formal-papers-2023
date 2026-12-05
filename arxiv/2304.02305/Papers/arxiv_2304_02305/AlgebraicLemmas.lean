module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic, Polynomial, and Parameter-Region Lemmas for Section 4

Self-contained algebraic, polynomial, and radical inequalities underlying Section 4 of
Diego Berti, Andrea Corli, and Luisa Malaguti, *The role of convection in the existence of
wavefronts for biased movements* (`arXiv:2304.02305`).

## Main declarations

- **Auxiliary quantities and parameter sets**:
  `tauFunc`, `eFunc`, `H1`, `H2`, `Htilde1`, `Htilde2`, `regionR`, `regionRtilde`, `triangleTg`,
  `setS`, `setStilde` (with `_def` / `mem_*_def` API).
- **Difference-quotient and concavity-criterion identities** (`\label{l:stimaDx}`,
  `\label{lem:conc}`, `\label{rem:convf}`, `\label{t:mainmodel}`, `\label{l:convconc}`):
  `diffQuotCubic_eq`, `dg_div_sub_alpha_le`, `dg_div_sub_beta_le`, `linear_neg_on_Ioo_iff`,
  `not_linear_pos_on_Ioo_of_neg`, `concave_lhs_algebraic_eq`, `concave_lhs_param_eq`,
  `inflection_gamma_eq_iff`, `inflection_rI_eq`, `inflection_convConc_bounds`,
  `inflection_concConv_bounds`.
- **Strictly concave case — simplified sufficient condition and speed-sign criteria**
  (`\label{c:lmmk}`, `\label{lem:tau}`, `\label{r:RR}`, `\label{rem}`, `\label{t:modelc<0}`,
  `\label{cor:messi}`, `\label{r:ext-per}`):
  `cor_lmmk_ineq`, `triangleTg_implies_cor_lmmk`, `tauFunc_eq_param_diffQuot`, `dTau_dsd_pos`,
  `tauFunc_eq_zero_add_mul`, `tauFunc_zero_eq`, `tauFunc_zero_pos`, `tauFunc_pos`,
  `tauFunc_at_alpha`, `omega_gt_sqrt3_sub_one_iff`, `mem_regionR_iff`,
  `one_div_sqrt3_sub_one_gt`, `nonempty_regionRtilde_inter_triangleTg`,
  `exists_positive_speed_params`, `omega_lt_two_sub_sqrt3_iff`, `eFunc_neg_of_d_lt`,
  `cor_messi_ppems`, `cor_messi_literal_counterexample`, `neg_speed_deriv_eq`,
  `neg_speed_prod_eq`, `neg_speed_criterion_of_ppems`.
- **Convex-concave and concave-convex cases** (`\label{p:signinfsup1}`, `\label{t:convconc-e}`,
  `\label{l:signinfsup3}`, and the final concave-convex existence theorem):
  `convConc_lhs_eq`, `H1_gt`, `H2_ge`, `H1_add_mul_H2_pos`, `setS_nonempty_iff_cubic`,
  `exists_omega_mem_setS`, `convConc_rhs_factor_le`, `concConv_lhs_eq`, `Htilde1_gt`,
  `Htilde2_le`, `Htilde1_add_mul_Htilde2_pos`, `setStilde_nonempty_iff_cubic`,
  `exists_omega_mem_setStilde`, `concConv_rhs_factor_le`.

## Source correspondence

Corresponds to the algebraic core of Section 4 (`\label{s:app}`) of
`BCM5-arxiv-april2023.tex` (`arXiv:2304.02305`): `\label{l:stimaDx}`, `\label{lem:conc}`,
`\label{rem:convf}`, `\label{t:mainmodel}`, `\label{c:lmmk}`, `\label{lem:tau}`, `\label{r:RR}`,
`\label{rem}`, `\label{t:modelc<0}`, `\label{cor:messi}`, `\label{r:ext-per}`,
`\label{l:convconc}`, `\label{p:signinfsup1}`, `\label{t:convconc-e}`, `\label{l:signinfsup3}`,
and the final unlabelled concave-convex existence theorem.

## Formalization notes

- In `\label{cor:messi}` (`arXiv:2304.02305`), the literal inequality `\eqref{e:negspeeds}`
  divides by `E(ω, sd)` without reversing direction when `E(ω, sd) < 0`; for
  `4 < d < (5 + 2√3) / 2` one has `E(ω, sd) < 0`, so `\eqref{e:negspeeds}` fails literally
  (`cor_messi_literal_counterexample`), while the cleared-denominator inequality
  `\eqref{e:ppems}` holds (`cor_messi_ppems`) and implies the negative-speed conclusion
  (`neg_speed_criterion_of_ppems`).
- In intermediate displays for `\eqref{e:infsup2}` and `\eqref{e:infsup3-1}`, the sign on
  `C_g D_g H_1` / `C_g D_g \tilde{H}_1` is written `+` instead of `-`; the final factorizations
  `|C_g| D_g (H_1 + sd H_2)` and `|C_g| D_g (\tilde{H}_1 + sd \tilde{H}_2)` are exact.
- In `\eqref{e:estH12}` and `\eqref{e:sign}`, the quadratic bounds on `H_2` and `\tilde{H}_2`
  are non-strict (`≥` and `≤`), achieved at `γ = (4 - ω) / 6` and `γ = (ω + 4) / 6`; strict
  positivity of `H_1 + sd H_2` and `\tilde{H}_1 + sd \tilde{H}_2` still holds because the
  bounds on `H_1` and `\tilde{H}_1` are strict.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_02305

/-! ### Core definitions and parameter regions -/

/-- Auxiliary polynomial `τ(ω, γ, sd)` arising from the difference quotient at `α` and `γ`
when `f` is strictly concave. -/
def tauFunc (ω γ sd : ℝ) : ℝ :=
  (1 - sd) * (ω ^ 2 + 9 * γ ^ 2 - 3 * ω * γ) + (5 - 2 * sd) * ω -
    3 * (7 - 4 * sd) * γ + (4 - sd)

/-- Denominator polynomial `E(ω, sd) = (1 + ω)^2 + sd (1 - ω^2) - 3` appearing in the
negative-speed criterion for strictly concave convection. -/
def eFunc (ω sd : ℝ) : ℝ :=
  (1 + ω) ^ 2 + sd * (1 - ω ^ 2) - 3

/-- First quadratic factor `H₁(ω, γ)` in the convex-concave difference-quotient gap. -/
def H1 (ω γ : ℝ) : ℝ :=
  -γ ^ 2 - γ * ((ω - 7) / 3) + 10 / 9 * ω

/-- Second quadratic factor `H₂(ω, γ)` in the convex-concave difference-quotient gap. -/
def H2 (ω γ : ℝ) : ℝ :=
  γ ^ 2 + γ * ((ω - 4) / 3) - 4 / 9 * ω

/-- First quadratic factor `\tilde{H}₁(ω, γ)` in the concave-convex difference-quotient gap. -/
def Htilde1 (ω γ : ℝ) : ℝ :=
  γ ^ 2 - γ * ((ω + 7) / 3) + 7 / 9 * ω + 4 / 3

/-- Second quadratic factor `\tilde{H}₂(ω, γ)` in the concave-convex difference-quotient gap. -/
def Htilde2 (ω γ : ℝ) : ℝ :=
  -γ ^ 2 + γ * ((ω + 4) / 3) - ω / 9 - 1 / 3

/-- Planar region `R` in `(ω, γ)`-coordinates where `τ(ω, γ, sd) > 0` for `0 ≤ sd ≤ 3/2`. -/
def regionR : Set (ℝ × ℝ) :=
  {p | Real.sqrt 3 - 1 < p.1 ∧ p.1 < 1 ∧ (2 - p.1) / 3 < p.2 ∧ p.2 < 1 - 1 / Real.sqrt 3}

/-- Parameter cone `\tilde{R}(d)` in `(r_i, λ_g)`-coordinates corresponding to `regionR`. -/
def regionRtilde (d : ℝ) : Set (ℝ × ℝ) :=
  let ω := Real.sqrt ((d - 4) / (d - 1))
  {p | 0 < p.1 ∧ 0 < p.2 ∧ 1 / (Real.sqrt 3 - 1) < p.2 / p.1 ∧ p.2 / p.1 < (1 + ω) / (2 - ω)}

/-- Parameter triangle `T_g(d)` in `(r_i, λ_g)`-coordinates for fixed `C_g, D_g, d`. -/
def triangleTg (Cg Dg d : ℝ) : Set (ℝ × ℝ) :=
  let ω := Real.sqrt ((d - 4) / (d - 1))
  {p | 0 < p.1 ∧ 0 < p.2 ∧
    (1 - ω) / (2 + ω) < p.2 / p.1 ∧ p.2 / p.1 < (1 + ω) / (2 - ω) ∧
    p.1 * (2 + ω) + p.2 * (1 + ω) < 8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2)}

/-- Admissible `(ω, sd)` parameter region `S` for the convex-concave case. -/
def setS : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 1 + 1 / p.1 < p.2 ∧ p.2 < 12 * (2 + 3 * p.1) / (4 + p.1) ^ 2}

/-- Admissible `(ω, sd)` parameter region `\tilde{S}` for the concave-convex case. -/
def setStilde : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ -16 * p.1 / (p.1 + 2) ^ 2 < p.2 ∧ p.2 < 1 - 1 / p.1}

/-- Unfolding lemma for `tauFunc`. -/
theorem tauFunc_def (ω γ sd : ℝ) :
    tauFunc ω γ sd =
      (1 - sd) * (ω ^ 2 + 9 * γ ^ 2 - 3 * ω * γ) + (5 - 2 * sd) * ω -
        3 * (7 - 4 * sd) * γ + (4 - sd) := by
  rfl

/-- Unfolding lemma for `eFunc`. -/
theorem eFunc_def (ω sd : ℝ) :
    eFunc ω sd = (1 + ω) ^ 2 + sd * (1 - ω ^ 2) - 3 := by
  rfl

/-- Unfolding lemma for `H1`. -/
theorem H1_def (ω γ : ℝ) :
    H1 ω γ = -γ ^ 2 - γ * ((ω - 7) / 3) + 10 / 9 * ω := by
  rfl

/-- Unfolding lemma for `H2`. -/
theorem H2_def (ω γ : ℝ) :
    H2 ω γ = γ ^ 2 + γ * ((ω - 4) / 3) - 4 / 9 * ω := by
  rfl

/-- Unfolding lemma for `Htilde1`. -/
theorem Htilde1_def (ω γ : ℝ) :
    Htilde1 ω γ = γ ^ 2 - γ * ((ω + 7) / 3) + 7 / 9 * ω + 4 / 3 := by
  rfl

/-- Unfolding lemma for `Htilde2`. -/
theorem Htilde2_def (ω γ : ℝ) :
    Htilde2 ω γ = -γ ^ 2 + γ * ((ω + 4) / 3) - ω / 9 - 1 / 3 := by
  rfl

/-- Membership characterization for `regionR`. -/
theorem mem_regionR_def {ω γ : ℝ} :
    (ω, γ) ∈ regionR ↔
      Real.sqrt 3 - 1 < ω ∧ ω < 1 ∧ (2 - ω) / 3 < γ ∧ γ < 1 - 1 / Real.sqrt 3 :=
  Iff.rfl

/-- Membership characterization for `regionRtilde`. -/
theorem mem_regionRtilde_def {d rI lamG : ℝ} :
    (rI, lamG) ∈ regionRtilde d ↔
      0 < rI ∧ 0 < lamG ∧
        1 / (Real.sqrt 3 - 1) < lamG / rI ∧
        lamG / rI < (1 + Real.sqrt ((d - 4) / (d - 1))) / (2 - Real.sqrt ((d - 4) / (d - 1))) :=
  Iff.rfl

/-- Membership characterization for `triangleTg`. -/
theorem mem_triangleTg_def {Cg Dg d rI lamG : ℝ} :
    (rI, lamG) ∈ triangleTg Cg Dg d ↔
      0 < rI ∧ 0 < lamG ∧
        (1 - Real.sqrt ((d - 4) / (d - 1))) / (2 + Real.sqrt ((d - 4) / (d - 1))) < lamG / rI ∧
        lamG / rI < (1 + Real.sqrt ((d - 4) / (d - 1))) / (2 - Real.sqrt ((d - 4) / (d - 1))) ∧
        rI * (2 + Real.sqrt ((d - 4) / (d - 1))) + lamG * (1 + Real.sqrt ((d - 4) / (d - 1))) <
          8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2) :=
  Iff.rfl

/-- Membership characterization for `setS`. -/
theorem mem_setS_def {ω sd : ℝ} :
    (ω, sd) ∈ setS ↔
      0 < ω ∧ ω < 1 ∧ 1 + 1 / ω < sd ∧ sd < 12 * (2 + 3 * ω) / (4 + ω) ^ 2 :=
  Iff.rfl

/-- Membership characterization for `setStilde`. -/
theorem mem_setStilde_def {ω sd : ℝ} :
    (ω, sd) ∈ setStilde ↔
      0 < ω ∧ ω < 1 ∧ -16 * ω / (ω + 2) ^ 2 < sd ∧ sd < 1 - 1 / ω :=
  Iff.rfl

/-! ### Private arithmetic helpers -/

private lemma sqrt3_gt_one : 1 < Real.sqrt 3 := by
  have h1 : (1 : ℝ) < 3 := by norm_num
  simpa using Real.sqrt_lt_sqrt (by norm_num) h1

private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by
  have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma omega_bounds_of_four_lt {d : ℝ} (hd : 4 < d) :
    0 < Real.sqrt ((d - 4) / (d - 1)) ∧ Real.sqrt ((d - 4) / (d - 1)) < 1 := by
  have hpos : 0 < (d - 4) / (d - 1) := div_pos (by linarith) (by linarith)
  have hlt1 : (d - 4) / (d - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  simpa using Real.sqrt_lt_sqrt (le_of_lt hpos) hlt1

private lemma linear_endpoint_nonpos {a b : ℝ}
    (h : ∀ u : ℝ, 0 < u → u < 1 → a * u + b < 0) : b ≤ 0 ∧ a + b ≤ 0 := by
  constructor
  · by_contra hgt
    push Not at hgt
    set ε : ℝ := min (1 / 2) (b / (|a| + 1)) with hε_def
    have hε_pos : 0 < ε := by
      rw [hε_def]
      exact lt_min (by norm_num) (div_pos hgt (by positivity))
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_frac : ε ≤ b / (|a| + 1) := min_le_right _ _
    have hval := h ε hε_pos (by linarith)
    have hmul : ε * (|a| + 1) ≤ b := (le_div_iff₀ (by positivity)).mp hε_frac
    have habs : -|a| ≤ a := neg_abs_le a
    nlinarith
  · by_contra hgt
    push Not at hgt
    set ε : ℝ := min (1 / 2) ((a + b) / (|a| + 1)) with hε_def
    have hε_pos : 0 < ε := by
      rw [hε_def]
      exact lt_min (by norm_num) (div_pos hgt (by positivity))
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_frac : ε ≤ (a + b) / (|a| + 1) := min_le_right _ _
    have hval := h (1 - ε) (by linarith) (by linarith)
    have hmul : ε * (|a| + 1) ≤ a + b := (le_div_iff₀ (by positivity)).mp hε_frac
    have habs : a ≤ |a| := le_abs_self a
    nlinarith

private lemma lt_sqrt_iff_sq_lt_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a < Real.sqrt b ↔ a ^ 2 < b := by
  constructor
  · intro h
    have h1 : a ^ 2 < Real.sqrt b ^ 2 := by nlinarith [Real.sqrt_pos.mpr hb]
    rwa [Real.sq_sqrt (le_of_lt hb)] at h1
  · intro h
    have h1 : Real.sqrt (a ^ 2) < Real.sqrt b := Real.sqrt_lt_sqrt (sq_nonneg a) h
    rwa [Real.sqrt_sq (le_of_lt ha)] at h1

private lemma sqrt_lt_iff_lt_sq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt a < b ↔ a < b ^ 2 := by
  constructor
  · intro h
    have h1 : Real.sqrt a ^ 2 < b ^ 2 := by nlinarith [Real.sqrt_pos.mpr ha]
    rwa [Real.sq_sqrt (le_of_lt ha)] at h1
  · intro h
    have h1 : Real.sqrt a < Real.sqrt (b ^ 2) := Real.sqrt_lt_sqrt (le_of_lt ha) h
    rwa [Real.sqrt_sq (le_of_lt hb)] at h1

/-! ### Difference-quotient, concavity, and inflection-point identities -/

/-- Exact polynomial factorization of the difference quotient of
`f(u) = -p u (1 - u)^2 - q u (1 - u)` between distinct points `u` and `u₀`. -/
theorem diffQuotCubic_eq {p q u u₀ : ℝ} (hne : u ≠ u₀) :
    ((-p * u * (1 - u) ^ 2 - q * u * (1 - u)) -
      (-p * u₀ * (1 - u₀) ^ 2 - q * u₀ * (1 - u₀))) / (u - u₀) =
      -(p + q) + (2 * p + q) * (u + u₀) - p * (u ^ 2 + u * u₀ + u₀ ^ 2) := by
  have hsub : u - u₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [div_eq_iff hsub]
  ring

/-- Pointwise upper bound on `D(φ) g(φ) / (φ - α)` over `[0, γ]` used in the upper estimate for
`2 sup_{[0, γ]} √Δ(Dg, α)`. -/
theorem dg_div_sub_alpha_le {Di Dg rI lamG ω γ φ : ℝ}
    (hDg : 0 < Dg) (hd : 4 * Dg < Di) (hrI : 0 < rI) (hlamG : 0 < lamG)
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (hγ : γ = rI / (rI + lamG)) (hγlt : γ < (2 + ω) / 3)
    (hφ0 : 0 ≤ φ) (hφγ : φ ≤ γ) :
    3 * (Di - Dg) * (rI + lamG) * φ * (φ - γ) * (φ - (2 + ω) / 3) * (1 - φ) ≤
      1 / 4 * rI * (Di - Dg) * (2 + ω) := by
  have hDiDg : 0 < Di - Dg := by linarith
  have hsum : 0 < rI + lamG := by linarith
  have hφ1_bound : φ * (1 - φ) ≤ 1 / 4 := by nlinarith [sq_nonneg (φ - 1 / 2)]
  have hprod_nonneg : 0 ≤ (γ - φ) * ((2 + ω) / 3 - φ) := by nlinarith
  have hprod_le : (γ - φ) * ((2 + ω) / 3 - φ) ≤ γ * ((2 + ω) / 3) := by nlinarith
  have h1 :
      3 * (Di - Dg) * (rI + lamG) * φ * (φ - γ) * (φ - (2 + ω) / 3) * (1 - φ) =
        3 * (Di - Dg) * (rI + lamG) * ((φ * (1 - φ)) * ((γ - φ) * ((2 + ω) / 3 - φ))) := by
    ring
  rw [h1]
  have hcoeff : 0 ≤ 3 * (Di - Dg) * (rI + lamG) := by positivity
  have hmul :
      (φ * (1 - φ)) * ((γ - φ) * ((2 + ω) / 3 - φ)) ≤ (1 / 4) * (γ * ((2 + ω) / 3)) :=
    mul_le_mul hφ1_bound hprod_le hprod_nonneg (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hmul hcoeff
  have h3 :
      3 * (Di - Dg) * (rI + lamG) * (1 / 4 * (γ * ((2 + ω) / 3))) =
        1 / 4 * rI * (Di - Dg) * (2 + ω) := by
    rw [hγ]
    field_simp [hsum.ne']
  linarith

/-- Pointwise upper bound on `D(φ) g(φ) / (φ - β)` over `[γ, 1]` used in the upper estimate for
`2 sup_{[γ, 1]} √Δ(Dg, β)`. -/
theorem dg_div_sub_beta_le {Di Dg rI lamG ω γ φ : ℝ}
    (hDg : 0 < Dg) (hd : 4 * Dg < Di) (hrI : 0 < rI) (hlamG : 0 < lamG)
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (hγ : γ = rI / (rI + lamG)) (hαlt : (2 - ω) / 3 < γ)
    (hφγ : γ ≤ φ) (hφ1 : φ ≤ 1) :
    3 * (Di - Dg) * (rI + lamG) * φ * (φ - (2 - ω) / 3) * (φ - γ) * (1 - φ) ≤
      1 / 4 * lamG * (Di - Dg) * (1 + ω) := by
  have hDiDg : 0 < Di - Dg := by linarith
  have hsum : 0 < rI + lamG := by linarith
  have hφ1_bound : φ * (1 - φ) ≤ 1 / 4 := by nlinarith [sq_nonneg (φ - 1 / 2)]
  have hprod_nonneg : 0 ≤ (φ - (2 - ω) / 3) * (φ - γ) := by nlinarith
  have hprod_le : (φ - (2 - ω) / 3) * (φ - γ) ≤ (1 - (2 - ω) / 3) * (1 - γ) := by nlinarith
  have h1 :
      3 * (Di - Dg) * (rI + lamG) * φ * (φ - (2 - ω) / 3) * (φ - γ) * (1 - φ) =
        3 * (Di - Dg) * (rI + lamG) * ((φ * (1 - φ)) * ((φ - (2 - ω) / 3) * (φ - γ))) := by
    ring
  rw [h1]
  have hcoeff : 0 ≤ 3 * (Di - Dg) * (rI + lamG) := by positivity
  have hmul :
      (φ * (1 - φ)) * ((φ - (2 - ω) / 3) * (φ - γ)) ≤
        (1 / 4) * ((1 - (2 - ω) / 3) * (1 - γ)) :=
    mul_le_mul hφ1_bound hprod_le hprod_nonneg (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hmul hcoeff
  have h3 :
      3 * (Di - Dg) * (rI + lamG) * (1 / 4 * ((1 - (2 - ω) / 3) * (1 - γ))) =
        1 / 4 * lamG * (Di - Dg) * (1 + ω) := by
    rw [hγ]
    field_simp [hsum.ne']
    ring
  linarith

/-- Characterization of when the affine second derivative `-3 p u + 2 p + q` is strictly negative
on `(0, 1)` under `q < 0`: equivalently `q ≤ p ≤ -q / 2`. -/
theorem linear_neg_on_Ioo_iff {p q : ℝ} (hq : q < 0) :
    (∀ u : ℝ, 0 < u → u < 1 → -3 * p * u + 2 * p + q < 0) ↔ q ≤ p ∧ p ≤ -q / 2 := by
  constructor
  · intro h
    have hend : 2 * p + q ≤ 0 ∧ -3 * p + (2 * p + q) ≤ 0 :=
      linear_endpoint_nonpos (a := -3 * p) (b := 2 * p + q) (by
        intro u hu0 hu1
        have := h u hu0 hu1
        linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hqp, hpq⟩ u hu0 hu1
    have hlin : -3 * p * u + 2 * p + q = (1 - u) * (2 * p + q) + u * (-p + q) := by ring
    rw [hlin]
    have hA : 2 * p + q ≤ 0 := by linarith
    have hB : -p + q ≤ 0 := by linarith
    by_cases hA0 : 2 * p + q = 0
    · have hB_neg : -p + q < 0 := by linarith
      nlinarith
    · have hA_neg : 2 * p + q < 0 := lt_of_le_of_ne hA hA0
      nlinarith

/-- Under `q < 0`, strict convexity of `f` on `(0, 1)` (i.e. `-3 p u + 2 p + q > 0` for all
`u ∈ (0, 1)`) is impossible. -/
theorem not_linear_pos_on_Ioo_of_neg {p q : ℝ} (hq : q < 0) :
    ¬ (∀ u : ℝ, 0 < u → u < 1 → 0 < -3 * p * u + 2 * p + q) := by
  intro h
  have hend : -(2 * p + q) ≤ 0 ∧ 3 * p + -(2 * p + q) ≤ 0 :=
    linear_endpoint_nonpos (a := 3 * p) (b := -(2 * p + q)) (by
      intro u hu0 hu1
      have := h u hu0 hu1
      linarith)
  linarith

/-- Algebraic factorization of the strictly concave left-hand side
`δ(f, α)(γ) - δ(f, β)(γ)` in terms of `p, q, ω, γ`. -/
theorem concave_lhs_algebraic_eq (p q ω γ : ℝ) :
    let α := (2 - ω) / 3
    let β := (2 + ω) / 3
    (-(p + q) + (2 * p + q) * (α + γ) - p * (α ^ 2 + α * γ + γ ^ 2)) -
      (-(p + q) + (2 * p + q) * (β + γ) - p * (β ^ 2 + β * γ + γ ^ 2)) =
      2 / 3 * ω * (p * (γ - 2 / 3) - q) := by
  dsimp only
  ring

/-- Parametric form of the strictly concave left-hand side in terms of
`C_g, D_g, C_i, D_i, r_i, λ_g`. -/
theorem concave_lhs_param_eq {Cg Dg Ci Di rI lamG ω : ℝ} (hsum : rI + lamG ≠ 0) :
    let p := Ci * Di + Cg * Dg
    let q := Cg * Dg
    let γ := rI / (rI + lamG)
    2 / 3 * ω * (p * (γ - 2 / 3) - q) =
      2 * ω / (9 * (rI + lamG)) *
        (Cg * Dg * (-2 * rI - 5 * lamG) + Ci * Di * (rI - 2 * lamG)) := by
  dsimp only
  field_simp [hsum]
  ring

/-- Inflection-point identity `2/3 + q / (3 p) = (3 - 2 sd) / (3 (1 - sd))` when `q = C_g D_g`,
`C_g < 0`, `D_g > 0`, and `C_i D_i = sd * (-C_g) * D_g`. -/
theorem inflection_gamma_eq_iff {Cg Dg Ci Di sd : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hsd_eq : Ci * Di = sd * (-Cg) * Dg) (hsd : sd ≠ 1) :
    2 / 3 + Cg * Dg / (3 * (Cg * Dg + Ci * Di)) = (3 - 2 * sd) / (3 * (1 - sd)) := by
  have h1 : Cg * Dg + Ci * Di = Cg * Dg * (1 - sd) := by
    rw [hsd_eq]
    ring
  have h1sd : 1 - sd ≠ 0 := sub_ne_zero.mpr hsd.symm
  rw [h1]
  field_simp [hCg.ne, hDg.ne', h1sd]
  ring

/-- Relation `r_i = (2 - 3 / sd) λ_g` when `r_i / (r_i + λ_g) = (3 - 2 sd) / (3 (1 - sd))`. -/
theorem inflection_rI_eq {rI lamG sd : ℝ} (hsum : rI + lamG ≠ 0) (hsd0 : sd ≠ 0) (hsd1 : sd ≠ 1)
    (hγ : rI / (rI + lamG) = (3 - 2 * sd) / (3 * (1 - sd))) :
    rI = (2 - 3 / sd) * lamG := by
  have h1sd : 1 - sd ≠ 0 := sub_ne_zero.mpr hsd1.symm
  have hcross : rI * (3 * (1 - sd)) = (3 - 2 * sd) * (rI + lamG) := by
    rw [div_eq_div_iff hsum (mul_ne_zero (by norm_num) h1sd)] at hγ
    exact hγ
  have hlin : sd * rI = (2 * sd - 3) * lamG := by linarith
  field_simp [hsd0]
  linarith

/-- In the convex-concave case (`sd > 3/2`) with `γ = (3 - 2 sd) / (3 (1 - sd))`, the requirement
`γ ∈ ((2 - ω)/3, (2 + ω)/3)` holds if and only if `sd > 1 + 1 / ω`, and implies `γ ∈ (1/3, 2/3)`. -/
theorem inflection_convConc_bounds {ω sd : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hsd : 3 / 2 < sd) :
    let γ := (3 - 2 * sd) / (3 * (1 - sd))
    ((2 - ω) / 3 < γ ∧ γ < (2 + ω) / 3 ↔ 1 + 1 / ω < sd) ∧
      (1 + 1 / ω < sd → 1 / 3 < γ ∧ γ < 2 / 3) := by
  dsimp only
  have h31sd_neg : 3 * (1 - sd) < 0 := by linarith
  have hγ_lt_two_thirds : (3 - 2 * sd) / (3 * (1 - sd)) < 2 / 3 := by
    rw [div_lt_iff_of_neg h31sd_neg]
    linarith
  have hγ_lt_beta : (3 - 2 * sd) / (3 * (1 - sd)) < (2 + ω) / 3 := by linarith
  constructor
  · constructor
    · intro ⟨hlo, _⟩
      rw [lt_div_iff_of_neg h31sd_neg] at hlo
      have hstep : 1 < ω * (sd - 1) := by nlinarith
      have hdiv : 1 / ω < sd - 1 := by
        rw [div_lt_iff₀ hω0]
        linarith
      linarith
    · intro hsd_gt
      refine ⟨?_, hγ_lt_beta⟩
      rw [lt_div_iff_of_neg h31sd_neg]
      have hdiv : 1 / ω < sd - 1 := by linarith
      have hstep : 1 < (sd - 1) * ω := (div_lt_iff₀ hω0).mp hdiv
      nlinarith
  · intro hsd_gt
    refine ⟨?_, hγ_lt_two_thirds⟩
    rw [lt_div_iff_of_neg h31sd_neg]
    have hgt2 : 2 < sd := by
      have h1ω : 1 < 1 / ω := (one_lt_div hω0).mpr hω1
      linarith
    linarith

/-- In the concave-convex case (`sd < 0`) with `γ = (3 - 2 sd) / (3 (1 - sd))`, the requirement
`γ ∈ ((2 - ω)/3, (2 + ω)/3)` holds if and only if `sd < 1 - 1 / ω`, and implies `γ ∈ (2/3, 1)`. -/
theorem inflection_concConv_bounds {ω sd : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hsd : sd < 0) :
    let γ := (3 - 2 * sd) / (3 * (1 - sd))
    ((2 - ω) / 3 < γ ∧ γ < (2 + ω) / 3 ↔ sd < 1 - 1 / ω) ∧
      (sd < 1 - 1 / ω → 2 / 3 < γ ∧ γ < 1) := by
  dsimp only
  have h31sd_pos : 0 < 3 * (1 - sd) := by linarith
  have hγ_gt_two_thirds : 2 / 3 < (3 - 2 * sd) / (3 * (1 - sd)) := by
    rw [lt_div_iff₀ h31sd_pos]
    linarith
  have hγ_gt_alpha : (2 - ω) / 3 < (3 - 2 * sd) / (3 * (1 - sd)) := by linarith
  have hγ_lt_one : (3 - 2 * sd) / (3 * (1 - sd)) < 1 := by
    rw [div_lt_one h31sd_pos]
    linarith
  constructor
  · constructor
    · intro ⟨_, hhi⟩
      rw [div_lt_iff₀ h31sd_pos] at hhi
      have hstep : 1 < (1 - sd) * ω := by nlinarith
      have hdiv : 1 / ω < 1 - sd := (div_lt_iff₀ hω0).mpr hstep
      linarith
    · intro hsd_lt
      refine ⟨hγ_gt_alpha, ?_⟩
      rw [div_lt_iff₀ h31sd_pos]
      have hdiv : 1 / ω < 1 - sd := by linarith
      have hstep : 1 < (1 - sd) * ω := (div_lt_iff₀ hω0).mp hdiv
      nlinarith
  · intro _
    exact ⟨hγ_gt_two_thirds, hγ_lt_one⟩

/-! ### Simplified sufficient condition for strictly concave `f` -/

/-- Under `0 ≤ sd ≤ 3/2`, the simplified radical condition
`√(μ (2 + ω) + (1 + ω)) (d - 1) / √(d - 4) < 4 / (9 √2) E_g` implies positivity of the
denominator `2 μ + 5 + sd (μ - 2)` and the main strictly concave condition. -/
theorem cor_lmmk_ineq {sd μ ω d Eg : ℝ}
    (hsd0 : 0 ≤ sd) (hsd1 : sd ≤ 3 / 2)
    (hμ : 0 < μ) (hω : 0 < ω) (hd : 4 < d)
    (hsimp :
      Real.sqrt (μ * (2 + ω) + (1 + ω)) * (d - 1) / Real.sqrt (d - 4) <
        4 / (9 * Real.sqrt 2) * Eg) :
    0 < 2 * μ + 5 + sd * (μ - 2) ∧
      (d - 1) / Real.sqrt (d - 4) *
        ((Real.sqrt (μ * (2 + ω)) + Real.sqrt (1 + ω)) / (2 * μ + 5 + sd * (μ - 2))) *
          (μ + 1) < 2 / 9 * Eg := by
  have hden_ge : 2 * (μ + 1) ≤ 2 * μ + 5 + sd * (μ - 2) := by nlinarith
  have hden_pos : 0 < 2 * μ + 5 + sd * (μ - 2) := by linarith
  refine ⟨hden_pos, ?_⟩
  set A : ℝ := μ * (2 + ω)
  set B : ℝ := 1 + ω
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hsq_sum : Real.sqrt A + Real.sqrt B ≤ Real.sqrt 2 * Real.sqrt (A + B) := by
    have hnonneg : 0 ≤ Real.sqrt 2 * Real.sqrt (A + B) := by positivity
    have h1 : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (A + B)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (add_nonneg hA hB)]
      have hdiff : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      nlinarith
    have h2 : |Real.sqrt A + Real.sqrt B| ≤ |Real.sqrt 2 * Real.sqrt (A + B)| :=
      sq_le_sq.mp h1
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg hnonneg] at h2
  have hfactor : 0 < (d - 1) / Real.sqrt (d - 4) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have hstep1 :
      (d - 1) / Real.sqrt (d - 4) *
        ((Real.sqrt A + Real.sqrt B) / (2 * μ + 5 + sd * (μ - 2))) * (μ + 1) ≤
      (d - 1) / Real.sqrt (d - 4) * ((Real.sqrt A + Real.sqrt B) / 2) := by
    have hfrac : (μ + 1) / (2 * μ + 5 + sd * (μ - 2)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      linarith
    have hrew :
        (d - 1) / Real.sqrt (d - 4) *
          ((Real.sqrt A + Real.sqrt B) / (2 * μ + 5 + sd * (μ - 2))) * (μ + 1) =
        (d - 1) / Real.sqrt (d - 4) * (Real.sqrt A + Real.sqrt B) *
          ((μ + 1) / (2 * μ + 5 + sd * (μ - 2))) := by
      ring
    rw [hrew]
    have hcoeff : 0 ≤ (d - 1) / Real.sqrt (d - 4) * (Real.sqrt A + Real.sqrt B) := by positivity
    calc
      (d - 1) / Real.sqrt (d - 4) * (Real.sqrt A + Real.sqrt B) *
          ((μ + 1) / (2 * μ + 5 + sd * (μ - 2)))
        ≤ (d - 1) / Real.sqrt (d - 4) * (Real.sqrt A + Real.sqrt B) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hfrac hcoeff
      _ = (d - 1) / Real.sqrt (d - 4) * ((Real.sqrt A + Real.sqrt B) / 2) := by ring
  have hstep2 :
      (d - 1) / Real.sqrt (d - 4) * ((Real.sqrt A + Real.sqrt B) / 2) ≤
        Real.sqrt 2 / 2 * (Real.sqrt (A + B) * (d - 1) / Real.sqrt (d - 4)) := by
    have hdiv : (Real.sqrt A + Real.sqrt B) / 2 ≤ Real.sqrt 2 * Real.sqrt (A + B) / 2 :=
      div_le_div_of_nonneg_right hsq_sum (by norm_num)
    calc
      (d - 1) / Real.sqrt (d - 4) * ((Real.sqrt A + Real.sqrt B) / 2)
        ≤ (d - 1) / Real.sqrt (d - 4) * (Real.sqrt 2 * Real.sqrt (A + B) / 2) :=
          mul_le_mul_of_nonneg_left hdiv (le_of_lt hfactor)
      _ = Real.sqrt 2 / 2 * (Real.sqrt (A + B) * (d - 1) / Real.sqrt (d - 4)) := by ring
  have hstep3 :
      Real.sqrt 2 / 2 * (Real.sqrt (A + B) * (d - 1) / Real.sqrt (d - 4)) < 2 / 9 * Eg := by
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmul :
        Real.sqrt 2 / 2 * (Real.sqrt (A + B) * (d - 1) / Real.sqrt (d - 4)) <
          Real.sqrt 2 / 2 * (4 / (9 * Real.sqrt 2) * Eg) :=
      mul_lt_mul_of_pos_left hsimp (by positivity)
    have hEq : Real.sqrt 2 / 2 * (4 / (9 * Real.sqrt 2) * Eg) = 2 / 9 * Eg := by
      field_simp [hrt2.ne']
      ring
    linarith
  linarith

/-- The linear bound in `triangleTg` implies the simplified radical inequality for strictly
concave convection. -/
theorem triangleTg_implies_cor_lmmk {Cg Dg d rI lamG : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hd : 4 < d)
    (hrI : 0 < rI) (hlamG : 0 < lamG)
    (hbound :
      rI * (2 + Real.sqrt ((d - 4) / (d - 1))) + lamG * (1 + Real.sqrt ((d - 4) / (d - 1))) <
        8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2)) :
    let ω := Real.sqrt ((d - 4) / (d - 1))
    let μ := rI / lamG
    let Eg := |Cg| * Real.sqrt (Dg / lamG)
    Real.sqrt (μ * (2 + ω) + (1 + ω)) * (d - 1) / Real.sqrt (d - 4) <
      4 / (9 * Real.sqrt 2) * Eg := by
  dsimp only
  set ω : ℝ := Real.sqrt ((d - 4) / (d - 1))
  have hωpos : 0 < ω := (omega_bounds_of_four_lt hd).1
  have hd1 : 0 < d - 1 := by linarith
  have hd4 : 0 < d - 4 := by linarith
  have hlhs_nonneg :
      0 ≤ Real.sqrt (rI / lamG * (2 + ω) + (1 + ω)) * (d - 1) / Real.sqrt (d - 4) := by
    positivity
  have hCg_pos : 0 < |Cg| := abs_pos.mpr hCg.ne
  have hrhs_pos : 0 < 4 / (9 * Real.sqrt 2) * (|Cg| * Real.sqrt (Dg / lamG)) := by positivity
  have hsq_lt :
      (Real.sqrt (rI / lamG * (2 + ω) + (1 + ω)) * (d - 1) / Real.sqrt (d - 4)) ^ 2 <
        (4 / (9 * Real.sqrt 2) * (|Cg| * Real.sqrt (Dg / lamG))) ^ 2 := by
    have hinner : 0 ≤ rI / lamG * (2 + ω) + (1 + ω) := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt hinner, Real.sq_sqrt (le_of_lt hd4)]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ Dg / lamG)]
    have hdiv :
        rI / lamG * (2 + ω) + (1 + ω) <
          8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2) / lamG := by
      have hEq : rI / lamG * (2 + ω) + (1 + ω) = (rI * (2 + ω) + lamG * (1 + ω)) / lamG := by
        field_simp [hlamG.ne']
      rw [hEq]
      exact div_lt_div_of_pos_right hbound hlamG
    have hmul := mul_lt_mul_of_pos_right hdiv (div_pos (sq_pos_of_pos hd1) hd4)
    have hR :
        8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2) / lamG * ((d - 1) ^ 2 / (d - 4)) =
          4 ^ 2 / (9 ^ 2 * 2) * (Cg ^ 2 * (Dg / lamG)) := by
      field_simp [hlamG.ne', hd1.ne', hd4.ne']
      ring
    have hL :
        (rI / lamG * (2 + ω) + (1 + ω)) * (d - 1) ^ 2 / (d - 4) =
          (rI / lamG * (2 + ω) + (1 + ω)) * ((d - 1) ^ 2 / (d - 4)) := by
      ring
    linarith
  have habs := sq_lt_sq.mp hsq_lt
  rwa [abs_of_nonneg hlhs_nonneg, abs_of_pos hrhs_pos] at habs

/-! ### Positivity of `τ` and positive-speed parameter regions -/

/-- Parametric expression of `δ(f, α)(γ)` in terms of `tauFunc`: under `C_g < 0` and
`C_i D_i = sd * |C_g| * D_g`, `-(p + q) + (2p + q)(α + γ) - p(α^2 + αγ + γ^2)` equals
`(|C_g| D_g / 9) * tauFunc ω γ sd`. -/
theorem tauFunc_eq_param_diffQuot {Cg Dg Ci Di ω γ sd : ℝ}
    (hCg : Cg < 0) (hsd_eq : Ci * Di = sd * |Cg| * Dg) :
    let p := Ci * Di + Cg * Dg
    let q := Cg * Dg
    let α := (2 - ω) / 3
    (-(p + q)) + (2 * p + q) * (α + γ) - p * (α ^ 2 + α * γ + γ ^ 2) =
      |Cg| * Dg / 9 * tauFunc ω γ sd := by
  dsimp only [tauFunc]
  rw [hsd_eq, abs_of_neg hCg]
  ring

/-- Partial derivative `∂_{sd} tauFunc(ω, γ, sd)` is strictly positive on the triangle
`0 < ω < 1`, `(2 - ω) / 3 < γ < (2 + ω) / 3`. -/
theorem dTau_dsd_pos {ω γ : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1)
    (hγ_lo : (2 - ω) / 3 < γ) (hγ_hi : γ < (2 + ω) / 3) :
    0 < -ω ^ 2 - 9 * γ ^ 2 + 3 * ω * γ - 2 * ω + 12 * γ - 1 := by
  have hid :
      -ω ^ 2 - 9 * γ ^ 2 + 3 * ω * γ - 2 * ω + 12 * γ - 1 =
        9 * (γ - (2 - ω) / 3) * ((2 + ω) / 3 - γ) +
          3 * ω * (γ - (2 - ω) / 3) + 3 * (1 - ω ^ 2) := by
    ring
  rw [hid]
  have h1 : 0 < (γ - (2 - ω) / 3) * ((2 + ω) / 3 - γ) :=
    mul_pos (by linarith) (by linarith)
  have h2 : 0 < 3 * ω * (γ - (2 - ω) / 3) := by nlinarith
  have h3 : 0 < 3 * (1 - ω ^ 2) := by nlinarith
  linarith

/-- Exact linear dependence of `tauFunc` on `sd`. -/
theorem tauFunc_eq_zero_add_mul (ω γ sd : ℝ) :
    tauFunc ω γ sd =
      tauFunc ω γ 0 + sd * (-ω ^ 2 - 9 * γ ^ 2 + 3 * ω * γ - 2 * ω + 12 * γ - 1) := by
  dsimp only [tauFunc]
  ring

/-- Completed-square representation of `tauFunc ω γ 0`. -/
theorem tauFunc_zero_eq (ω γ : ℝ) :
    tauFunc ω γ 0 = (ω - 3 / 2 * γ + 5 / 2) ^ 2 + 27 / 4 * (1 - γ) ^ 2 - 9 := by
  dsimp only [tauFunc]
  ring

/-- Positivity of `tauFunc ω γ 0` on `regionR`. -/
theorem tauFunc_zero_pos {ω γ : ℝ} (hω_lo : Real.sqrt 3 - 1 < ω)
    (hγ_hi : γ < 1 - 1 / Real.sqrt 3) :
    0 < tauFunc ω γ 0 := by
  rw [tauFunc_zero_eq]
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 / Real.sqrt 3 < 1 - γ := by linarith
  have h2 : 3 * Real.sqrt 3 / 2 < ω - 3 / 2 * γ + 5 / 2 := by
    have hmul : 3 / 2 * (1 / Real.sqrt 3) < 3 / 2 * (1 - γ) := by linarith
    have hid : 3 * Real.sqrt 3 / 2 = (Real.sqrt 3 - 1) + 3 / 2 * (1 / Real.sqrt 3) + 1 := by
      field_simp [hrt3.ne']
      nlinarith [sqrt3_sq]
    linarith
  have hsq1 : (3 * Real.sqrt 3 / 2) ^ 2 < (ω - 3 / 2 * γ + 5 / 2) ^ 2 := by
    have hpos : 0 < 3 * Real.sqrt 3 / 2 := by positivity
    nlinarith
  have hsq2 : (1 / Real.sqrt 3) ^ 2 < (1 - γ) ^ 2 := by
    have hpos : 0 < 1 / Real.sqrt 3 := by positivity
    nlinarith
  have hval1 : (3 * Real.sqrt 3 / 2) ^ 2 = 27 / 4 := by
    nlinarith [sqrt3_sq]
  have hval2 : 27 / 4 * (1 / Real.sqrt 3) ^ 2 = 9 / 4 := by
    field_simp [hrt3.ne']
    nlinarith [sqrt3_sq]
  linarith

/-- Positivity of `tauFunc ω γ sd` for all `(ω, γ) ∈ regionR` and `0 ≤ sd`. -/
theorem tauFunc_pos {ω γ sd : ℝ} (hmem : (ω, γ) ∈ regionR) (hsd0 : 0 ≤ sd) :
    0 < tauFunc ω γ sd := by
  rcases hmem with ⟨hω_lo, hω_hi, hγ_lo, hγ_hi⟩
  have hrt3_gt1 : 1 < Real.sqrt 3 := sqrt3_gt_one
  have hω0 : 0 < ω := by linarith
  have hγ_hi' : γ < (2 + ω) / 3 := by
    have hrt3_pos : 0 < Real.sqrt 3 := by positivity
    have hstep : 1 - 1 / Real.sqrt 3 < (2 + (Real.sqrt 3 - 1)) / 3 := by
      have : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
        field_simp [hrt3_pos.ne']
        nlinarith [sqrt3_sq]
      rw [this]
      nlinarith [sqrt3_sq, hrt3_gt1]
    linarith
  have hderiv : 0 < -ω ^ 2 - 9 * γ ^ 2 + 3 * ω * γ - 2 * ω + 12 * γ - 1 :=
    dTau_dsd_pos hω0 hω_hi hγ_lo hγ_hi'
  have h0 : 0 < tauFunc ω γ 0 := tauFunc_zero_pos hω_lo hγ_hi
  rw [tauFunc_eq_zero_add_mul]
  nlinarith

/-- Evaluating `tauFunc` at the left endpoint `γ = (2 - ω) / 3` recovers `3 * eFunc ω sd`. -/
theorem tauFunc_at_alpha (ω sd : ℝ) :
    tauFunc ω ((2 - ω) / 3) sd = 3 * eFunc ω sd := by
  dsimp only [tauFunc, eFunc]
  ring

/-- For `d > 4`, the condition `√3 - 1 < ω` with `ω = √((d - 4) / (d - 1))` is equivalent to
`4 + 2 √3 < d`. -/
theorem omega_gt_sqrt3_sub_one_iff {d : ℝ} (hd : 4 < d) :
    Real.sqrt 3 - 1 < Real.sqrt ((d - 4) / (d - 1)) ↔ 4 + 2 * Real.sqrt 3 < d := by
  have hpos_lhs : 0 < Real.sqrt 3 - 1 := by linarith [sqrt3_gt_one]
  have hpos_rhs : 0 < (d - 4) / (d - 1) := div_pos (by linarith) (by linarith)
  rw [lt_sqrt_iff_sq_lt_of_pos hpos_lhs hpos_rhs, lt_div_iff₀ (by linarith : 0 < d - 1)]
  have hsq : (Real.sqrt 3 - 1) ^ 2 = 4 - 2 * Real.sqrt 3 := by nlinarith [sqrt3_sq]
  rw [hsq]
  have hcoeff : 0 < 2 * Real.sqrt 3 - 3 := by
    have : 9 < (2 * Real.sqrt 3) ^ 2 := by nlinarith [sqrt3_sq]
    nlinarith [sqrt3_gt_one]
  have hprod : (4 + 2 * Real.sqrt 3) * (2 * Real.sqrt 3 - 3) = 2 * Real.sqrt 3 := by
    nlinarith [sqrt3_sq]
  constructor
  · intro h
    have h1 : 2 * Real.sqrt 3 < (2 * Real.sqrt 3 - 3) * d := by linarith
    nlinarith
  · intro h
    have h1 : 2 * Real.sqrt 3 < (2 * Real.sqrt 3 - 3) * d := by nlinarith
    linarith

/-- Coordinate equivalence between `(ω, γ) ∈ regionR` and the ratio bounds
`1 / (√3 - 1) < λ_g / r_i < (1 + ω) / (2 - ω)`. -/
theorem mem_regionR_iff {ω rI lamG : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1)
    (hrI : 0 < rI) (hlamG : 0 < lamG) :
    (ω, rI / (rI + lamG)) ∈ regionR ↔
      Real.sqrt 3 - 1 < ω ∧ ω < 1 ∧
        1 / (Real.sqrt 3 - 1) < lamG / rI ∧ lamG / rI < (1 + ω) / (2 - ω) := by
  have hsum : 0 < rI + lamG := by linarith
  have h2ω : 0 < 2 - ω := by linarith
  have hrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hrt3_sub1 : 0 < Real.sqrt 3 - 1 := by linarith [sqrt3_gt_one]
  simp only [mem_regionR_def]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [div_lt_div_iff₀ hrt3_sub1 hrI]
      rw [div_lt_iff₀ hsum] at h4
      have hmul : rI * Real.sqrt 3 < (Real.sqrt 3 - 1) * (rI + lamG) := by
        have hstep := mul_lt_mul_of_pos_right h4 hrt3_pos
        have hid : (1 - 1 / Real.sqrt 3) * (rI + lamG) * Real.sqrt 3 =
            (Real.sqrt 3 - 1) * (rI + lamG) := by
          field_simp [hrt3_pos.ne']
        linarith
      linarith
    · rw [div_lt_div_iff₀ hrI h2ω]
      rw [div_lt_div_iff₀ (by norm_num) hsum] at h3
      linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) hsum]
      rw [div_lt_div_iff₀ hrI h2ω] at h4
      linarith
    · rw [div_lt_iff₀ hsum]
      rw [div_lt_div_iff₀ hrt3_sub1 hrI] at h3
      have hmul : rI * Real.sqrt 3 < (Real.sqrt 3 - 1) * (rI + lamG) := by linarith
      have hstep : rI < (Real.sqrt 3 - 1) / Real.sqrt 3 * (rI + lamG) := by
        have hrew : (Real.sqrt 3 - 1) / Real.sqrt 3 * (rI + lamG) =
            (Real.sqrt 3 - 1) * (rI + lamG) / Real.sqrt 3 := by ring
        rw [hrew, lt_div_iff₀ hrt3_pos]
        exact hmul
      have hid : (Real.sqrt 3 - 1) / Real.sqrt 3 = 1 - 1 / Real.sqrt 3 := by
        field_simp [hrt3_pos.ne']
      rwa [hid] at hstep

/-- Inequality `(1 - ω) / (2 + ω) < 1 / (√3 - 1)` for all `ω ∈ (0, 1)`. -/
theorem one_div_sqrt3_sub_one_gt {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    (1 - ω) / (2 + ω) < 1 / (Real.sqrt 3 - 1) := by
  have hrt3_sub1 : 0 < Real.sqrt 3 - 1 := by linarith [sqrt3_gt_one]
  have hrt3_lt2 : Real.sqrt 3 < 2 := sqrt3_lt_two
  rw [div_lt_div_iff₀ (by linarith : 0 < 2 + ω) hrt3_sub1]
  nlinarith

/-- For `C_g < 0`, `D_g > 0`, and `d > 4 + 2 √3`, the intersection
`regionRtilde d ∩ triangleTg Cg Dg d` is nonempty. -/
theorem nonempty_regionRtilde_inter_triangleTg {Cg Dg d : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hd : 4 + 2 * Real.sqrt 3 < d) :
    (regionRtilde d ∩ triangleTg Cg Dg d).Nonempty := by
  have hd4 : 4 < d := by linarith [sqrt3_gt_one]
  set ω : ℝ := Real.sqrt ((d - 4) / (d - 1))
  have hω_bounds := omega_bounds_of_four_lt hd4
  have hω0 : 0 < ω := hω_bounds.1
  have hω1 : ω < 1 := hω_bounds.2
  have hω_gt : Real.sqrt 3 - 1 < ω := (omega_gt_sqrt3_sub_one_iff hd4).mpr hd
  have hrt3_sub1 : 0 < Real.sqrt 3 - 1 := by linarith [sqrt3_gt_one]
  have h2ω : 0 < 2 - ω := by linarith
  have hlo_lt_hi : 1 / (Real.sqrt 3 - 1) < (1 + ω) / (2 - ω) := by
    rw [div_lt_div_iff₀ hrt3_sub1 h2ω]
    nlinarith [sqrt3_sq]
  set k : ℝ := (1 / (Real.sqrt 3 - 1) + (1 + ω) / (2 - ω)) / 2 with hk_def
  have hk_lo : 1 / (Real.sqrt 3 - 1) < k := by rw [hk_def]; linarith
  have hk_hi : k < (1 + ω) / (2 - ω) := by rw [hk_def]; linarith
  have hk_pos : 0 < k := lt_trans (by positivity) hk_lo
  have hA_pos : 0 < 8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2) := by
    have hCg2 : 0 < Cg ^ 2 := sq_pos_of_ne_zero hCg.ne
    have hnum : 0 < d - 4 := by linarith
    have hden : 0 < (d - 1) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have hdenom_pos : 0 < (2 + ω) + k * (1 + ω) := by positivity
  set rI : ℝ := 8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2) / (2 * ((2 + ω) + k * (1 + ω)))
  have hrI_pos : 0 < rI := div_pos hA_pos (by positivity)
  set lamG : ℝ := k * rI
  have hlamG_pos : 0 < lamG := mul_pos hk_pos hrI_pos
  have hratio : lamG / rI = k := mul_div_cancel_right₀ k hrI_pos.ne'
  refine ⟨(rI, lamG), ?_, ?_⟩
  · rw [mem_regionRtilde_def]
    exact ⟨hrI_pos, hlamG_pos, hratio.symm ▸ hk_lo, hratio.symm ▸ hk_hi⟩
  · rw [mem_triangleTg_def]
    refine ⟨hrI_pos, hlamG_pos, ?_, hratio.symm ▸ hk_hi, ?_⟩
    · rw [hratio]
      exact lt_trans (one_div_sqrt3_sub_one_gt hω0 hω1) hk_lo
    · have heq :
          rI * (2 + ω) + lamG * (1 + ω) =
            8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2) / 2 := by
        dsimp only [lamG, rI]
        field_simp [hdenom_pos.ne']
      linarith

/-- Joint non-vacuity witness for positive-speed wavefronts in the strictly concave regime:
for any `C_g < 0`, `D_g > 0`, `d > 4 + 2 √3`, and `0 ≤ sd`, there exist `r_i > 0` and
`λ_g > 0` lying in `regionRtilde d ∩ triangleTg Cg Dg d` and simultaneously satisfying the
positive-speed inequality `18 √(μ (d - 1)) / τ(ω, γ, sd) < E_g`. -/
theorem exists_positive_speed_params {Cg Dg d sd : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hd : 4 + 2 * Real.sqrt 3 < d)
    (hsd0 : 0 ≤ sd) :
    ∃ rI lamG : ℝ,
      (rI, lamG) ∈ regionRtilde d ∧
      (rI, lamG) ∈ triangleTg Cg Dg d ∧
      0 < tauFunc (Real.sqrt ((d - 4) / (d - 1))) (rI / (rI + lamG)) sd ∧
      18 * Real.sqrt ((rI / lamG) * (d - 1)) /
          tauFunc (Real.sqrt ((d - 4) / (d - 1))) (rI / (rI + lamG)) sd <
        |Cg| * Real.sqrt (Dg / lamG) := by
  have hd4 : 4 < d := by linarith [sqrt3_gt_one]
  set ω : ℝ := Real.sqrt ((d - 4) / (d - 1))
  have hω_bounds := omega_bounds_of_four_lt hd4
  have hω0 : 0 < ω := hω_bounds.1
  have hω1 : ω < 1 := hω_bounds.2
  have hω_gt : Real.sqrt 3 - 1 < ω := (omega_gt_sqrt3_sub_one_iff hd4).mpr hd
  have hrt3_sub1 : 0 < Real.sqrt 3 - 1 := by linarith [sqrt3_gt_one]
  have h2ω : 0 < 2 - ω := by linarith
  have hlo_lt_hi : 1 / (Real.sqrt 3 - 1) < (1 + ω) / (2 - ω) := by
    rw [div_lt_div_iff₀ hrt3_sub1 h2ω]
    nlinarith [sqrt3_sq]
  set k : ℝ := (1 / (Real.sqrt 3 - 1) + (1 + ω) / (2 - ω)) / 2 with hk_def
  have hk_lo : 1 / (Real.sqrt 3 - 1) < k := by rw [hk_def]; linarith
  have hk_hi : k < (1 + ω) / (2 - ω) := by rw [hk_def]; linarith
  have hk_pos : 0 < k := lt_trans (by positivity) hk_lo
  set γ₀ : ℝ := 1 / (1 + k)
  have hγ_mem : (ω, γ₀) ∈ regionR := by
    have hiff := mem_regionR_iff hω0 hω1 (by norm_num : (0 : ℝ) < 1) hk_pos
    rw [hiff]
    refine ⟨hω_gt, hω1, ?_, ?_⟩
    · rwa [div_one]
    · rwa [div_one]
  have hτ_pos : 0 < tauFunc ω γ₀ sd := tauFunc_pos hγ_mem hsd0
  set A : ℝ := 8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2)
  have hA_pos : 0 < A := by
    have hCg2 : 0 < Cg ^ 2 := sq_pos_of_ne_zero hCg.ne
    have hnum : 0 < d - 4 := by linarith
    have hden : 0 < (d - 1) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  set M : ℝ := 18 * Real.sqrt ((1 / k) * (d - 1)) / tauFunc ω γ₀ sd
  have hM_pos : 0 < M := by
    have h1 : 0 < (1 / k) * (d - 1) := mul_pos (div_pos one_pos hk_pos) (by linarith)
    exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr h1)) hτ_pos
  have hCg_pos : 0 < |Cg| := abs_pos.mpr hCg.ne
  set r₁ : ℝ := A / (2 * ((2 + ω) + k * (1 + ω)))
  set r₂ : ℝ := Cg ^ 2 * Dg / (2 * k * M ^ 2)
  have hr₁_pos : 0 < r₁ := div_pos hA_pos (by positivity)
  have hr₂_pos : 0 < r₂ := by
    have hCg2 : 0 < Cg ^ 2 := sq_pos_of_ne_zero hCg.ne
    positivity
  set rI : ℝ := min r₁ r₂
  have hrI_pos : 0 < rI := lt_min hr₁_pos hr₂_pos
  have hrI_le1 : rI ≤ r₁ := min_le_left _ _
  have hrI_le2 : rI ≤ r₂ := min_le_right _ _
  set lamG : ℝ := k * rI
  have hlamG_pos : 0 < lamG := mul_pos hk_pos hrI_pos
  have hratio : lamG / rI = k := mul_div_cancel_right₀ k hrI_pos.ne'
  have hinv_ratio : rI / lamG = 1 / k := by
    dsimp only [lamG]
    field_simp [hk_pos.ne', hrI_pos.ne']
  have hγ_eq : rI / (rI + lamG) = γ₀ := by
    dsimp only [lamG, γ₀]
    field_simp [hrI_pos.ne', (show 1 + k ≠ 0 by linarith)]
  refine ⟨rI, lamG, ?_, ?_, ?_, ?_⟩
  · rw [mem_regionRtilde_def]
    exact ⟨hrI_pos, hlamG_pos, hratio.symm ▸ hk_lo, hratio.symm ▸ hk_hi⟩
  · rw [mem_triangleTg_def]
    refine ⟨hrI_pos, hlamG_pos, ?_, hratio.symm ▸ hk_hi, ?_⟩
    · rw [hratio]
      exact lt_trans (one_div_sqrt3_sub_one_gt hω0 hω1) hk_lo
    · have hdenom_pos : 0 < (2 + ω) + k * (1 + ω) := by positivity
      calc
        rI * (2 + ω) + lamG * (1 + ω) = rI * ((2 + ω) + k * (1 + ω)) := by
          dsimp only [lamG]; ring
        _ ≤ r₁ * ((2 + ω) + k * (1 + ω)) :=
          mul_le_mul_of_nonneg_right hrI_le1 (le_of_lt hdenom_pos)
        _ = A / 2 := by
          dsimp only [r₁]
          field_simp [hdenom_pos.ne']
        _ < A := by linarith
  · rwa [hγ_eq]
  · rw [hinv_ratio, hγ_eq]
    change M < |Cg| * Real.sqrt (Dg / lamG)
    have hsq_lt : M ^ 2 < (|Cg| * Real.sqrt (Dg / lamG)) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ Dg / lamG)]
      have hlam_le : lamG ≤ Cg ^ 2 * Dg / (2 * M ^ 2) := by
        calc
          lamG = k * rI := by rfl
          _ ≤ k * r₂ := mul_le_mul_of_nonneg_left hrI_le2 (le_of_lt hk_pos)
          _ = Cg ^ 2 * Dg / (2 * M ^ 2) := by
            dsimp only [r₂]
            field_simp [hk_pos.ne', hM_pos.ne']
      have h2M2 : 2 * M ^ 2 * lamG ≤ Cg ^ 2 * Dg := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * M ^ 2)).mp hlam_le
        linarith
      have hM2_lt : M ^ 2 * lamG < Cg ^ 2 * Dg := by
        have hpos : 0 < M ^ 2 * lamG := by positivity
        linarith
      rw [mul_div_assoc', lt_div_iff₀ hlamG_pos]
      exact hM2_lt
    have habs := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos hM_pos, abs_of_pos (by positivity : 0 < |Cg| * Real.sqrt (Dg / lamG))] at habs

/-! ### Negative-speed criterion and sign analysis of `E(ω, sd)` -/

/-- Exact formula for `f'(α)` in terms of `eFunc ω sd` when `C_g < 0` and
`C_i D_i = sd * |C_g| * D_g`. -/
theorem neg_speed_deriv_eq {Cg Dg Ci Di ω sd : ℝ}
    (hCg : Cg < 0) (hsd_eq : Ci * Di = sd * |Cg| * Dg) :
    let α := (2 - ω) / 3
    (-Cg) * Dg * (3 * (α - 1) ^ 2 - 1) + Ci * Di * (1 - α) * (3 * α - 1) =
      |Cg| * Dg / 3 * eFunc ω sd := by
  dsimp only [eFunc]
  rw [hsd_eq, abs_of_neg hCg]
  ring

/-- Exact formula for `D'(α) g(α)` in terms of `D_i, D_g, r_i, λ_g, ω`. -/
theorem neg_speed_prod_eq {Di Dg rI lamG ω : ℝ} (hsum : rI + lamG ≠ 0) :
    let α := (2 - ω) / 3
    let γ := rI / (rI + lamG)
    (-2 * ω * (Di - Dg)) * ((rI + lamG) * α * (1 - α) * (α - γ)) =
      2 / 27 * (Di - Dg) * ω * (2 - ω) * (1 + ω) * ((1 + ω) * rI - (2 - ω) * lamG) := by
  dsimp only
  field_simp [hsum]
  ring

/-- The cleared-denominator negative-speed inequality
`E_g * eFunc ω sd < √((d - 1) ω (1 + ω) (2 - ω) ((1 + ω) μ - (2 - ω)))` implies
`f'(α) < 2 √(D'(α) g(α))` for all signs of `eFunc ω sd` (including `eFunc ω sd ≤ 0`). -/
theorem neg_speed_criterion_of_ppems {Cg Dg Di rI lamG ω sd : ℝ}
    (hDg : 0 < Dg) (hd : 4 * Dg < Di) (hlamG : 0 < lamG)
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (hμ_lo : (2 - ω) / (1 + ω) < rI / lamG)
    (hE :
      (|Cg| * Real.sqrt (Dg / lamG)) * eFunc ω sd <
        Real.sqrt
          ((Di / Dg - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * (rI / lamG) - (2 - ω)))) :
    |Cg| * Dg / 3 * eFunc ω sd <
      2 * Real.sqrt
        (2 / 27 * (Di - Dg) * ω * (2 - ω) * (1 + ω) * ((1 + ω) * rI - (2 - ω) * lamG)) := by
  have hB : 0 < (1 + ω) * (rI / lamG) - (2 - ω) := by
    have h1 := (div_lt_iff₀ (by linarith : 0 < 1 + ω)).mp hμ_lo
    linarith
  have hrad_pos :
      0 < (Di / Dg - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * (rI / lamG) - (2 - ω)) := by
    have hd1 : 0 < Di / Dg - 1 := by
      have : 4 < Di / Dg := (lt_div_iff₀ hDg).mpr (by linarith)
      linarith
    have h2ω : 0 < 2 - ω := by linarith
    positivity
  have hstep1 :
      |Cg| * Dg / 3 * eFunc ω sd <
        Real.sqrt (Dg * lamG) / 3 *
          Real.sqrt
            ((Di / Dg - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * (rI / lamG) - (2 - ω))) := by
    have hfac : 0 < Real.sqrt (Dg * lamG) / 3 := by positivity
    have hmul := mul_lt_mul_of_pos_left hE hfac
    have hL :
        Real.sqrt (Dg * lamG) / 3 * (|Cg| * Real.sqrt (Dg / lamG) * eFunc ω sd) =
          |Cg| * Dg / 3 * eFunc ω sd := by
      have hrt : Real.sqrt (Dg * lamG) * Real.sqrt (Dg / lamG) = Dg := by
        rw [← Real.sqrt_mul (by positivity)]
        have hcancel : Dg * lamG * (Dg / lamG) = Dg ^ 2 := by
          field_simp [hlamG.ne']
        rw [hcancel, Real.sqrt_sq (le_of_lt hDg)]
      calc
        Real.sqrt (Dg * lamG) / 3 * (|Cg| * Real.sqrt (Dg / lamG) * eFunc ω sd)
          = |Cg| * (Real.sqrt (Dg * lamG) * Real.sqrt (Dg / lamG)) / 3 * eFunc ω sd := by ring
        _ = |Cg| * Dg / 3 * eFunc ω sd := by rw [hrt]
    linarith
  have hstep2 :
      Real.sqrt (Dg * lamG) / 3 *
          Real.sqrt
            ((Di / Dg - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * (rI / lamG) - (2 - ω))) <
        2 * Real.sqrt
          (2 / 27 * (Di - Dg) * ω * (2 - ω) * (1 + ω) * ((1 + ω) * rI - (2 - ω) * lamG)) := by
    have hcombine :
        Real.sqrt (Dg * lamG) *
          Real.sqrt
            ((Di / Dg - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * (rI / lamG) - (2 - ω))) =
          Real.sqrt
            ((Di - Dg) * ω * (2 - ω) * (1 + ω) * ((1 + ω) * rI - (2 - ω) * lamG)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hDg.ne', hlamG.ne']
    set S : ℝ :=
      Real.sqrt ((Di - Dg) * ω * (2 - ω) * (1 + ω) * ((1 + ω) * rI - (2 - ω) * lamG))
    have hS_pos : 0 < S := by
      rw [← hcombine]
      exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hrad_pos)
    have hL :
        Real.sqrt (Dg * lamG) / 3 *
          Real.sqrt
            ((Di / Dg - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * (rI / lamG) - (2 - ω))) =
          S / 3 := by
      calc
        Real.sqrt (Dg * lamG) / 3 *
            Real.sqrt
              ((Di / Dg - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * (rI / lamG) - (2 - ω)))
          = (Real.sqrt (Dg * lamG) *
              Real.sqrt
                ((Di / Dg - 1) * ω * (1 + ω) * (2 - ω) *
                  ((1 + ω) * (rI / lamG) - (2 - ω)))) / 3 := by ring
        _ = S / 3 := by rw [hcombine]
    have hR :
        2 * Real.sqrt
            (2 / 27 * (Di - Dg) * ω * (2 - ω) * (1 + ω) * ((1 + ω) * rI - (2 - ω) * lamG)) =
          2 * Real.sqrt (2 / 27) * S := by
      have hsplit :
          2 / 27 * (Di - Dg) * ω * (2 - ω) * (1 + ω) * ((1 + ω) * rI - (2 - ω) * lamG) =
            (2 / 27) * ((Di - Dg) * ω * (2 - ω) * (1 + ω) * ((1 + ω) * rI - (2 - ω) * lamG)) := by
        ring
      rw [hsplit, Real.sqrt_mul (by norm_num)]
      ring
    rw [hL, hR]
    have hconst : (1 : ℝ) / 3 < 2 * Real.sqrt (2 / 27) := by
      have hsq : ((1 : ℝ) / 3) ^ 2 < (2 * Real.sqrt (2 / 27)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 27)]
        norm_num
      have habs := sq_lt_sq.mp hsq
      rwa [abs_of_pos (by norm_num), abs_of_pos (by positivity)] at habs
    nlinarith
  linarith

/-- For `d > 4`, the condition `ω < 2 - √3` with `ω = √((d - 4) / (d - 1))` is equivalent to
`d < (5 + 2 √3) / 2`. -/
theorem omega_lt_two_sub_sqrt3_iff {d : ℝ} (hd : 4 < d) :
    Real.sqrt ((d - 4) / (d - 1)) < 2 - Real.sqrt 3 ↔ d < (5 + 2 * Real.sqrt 3) / 2 := by
  have hpos_rhs : 0 < 2 - Real.sqrt 3 := by linarith [sqrt3_lt_two]
  have hpos_lhs : 0 < (d - 4) / (d - 1) := div_pos (by linarith) (by linarith)
  rw [sqrt_lt_iff_lt_sq_of_pos hpos_lhs hpos_rhs, div_lt_iff₀ (by linarith : 0 < d - 1)]
  have hsq : (2 - Real.sqrt 3) ^ 2 = 7 - 4 * Real.sqrt 3 := by nlinarith [sqrt3_sq]
  rw [hsq]
  have hcoeff : 0 < 4 * Real.sqrt 3 - 6 := by
    have : 36 < (4 * Real.sqrt 3) ^ 2 := by nlinarith [sqrt3_sq]
    nlinarith [sqrt3_gt_one]
  have hprod : (5 + 2 * Real.sqrt 3) / 2 * (4 * Real.sqrt 3 - 6) = 4 * Real.sqrt 3 - 3 := by
    nlinarith [sqrt3_sq]
  constructor
  · intro h
    have h1 : (4 * Real.sqrt 3 - 6) * d < 4 * Real.sqrt 3 - 3 := by linarith
    nlinarith
  · intro h
    have h1 : (4 * Real.sqrt 3 - 6) * d < 4 * Real.sqrt 3 - 3 := by nlinarith
    linarith

/-- For `sd ≤ 3/2` and `4 < d < (5 + 2 √3) / 2`, the polynomial `eFunc ω sd` is strictly
negative. -/
theorem eFunc_neg_of_d_lt {d sd : ℝ} (hsd1 : sd ≤ 3 / 2)
    (hd4 : 4 < d) (hd_hi : d < (5 + 2 * Real.sqrt 3) / 2) :
    eFunc (Real.sqrt ((d - 4) / (d - 1))) sd < 0 := by
  set ω : ℝ := Real.sqrt ((d - 4) / (d - 1))
  have hω_bounds := omega_bounds_of_four_lt hd4
  have hω0 : 0 < ω := hω_bounds.1
  have hω1 : ω < 1 := hω_bounds.2
  have hω_lt : ω < 2 - Real.sqrt 3 := (omega_lt_two_sub_sqrt3_iff hd4).mpr hd_hi
  have h1ω2 : 0 < 1 - ω ^ 2 := by nlinarith
  have hle : eFunc ω sd ≤ -1 / 2 * ω ^ 2 + 2 * ω - 1 / 2 := by
    dsimp only [eFunc]
    nlinarith
  have hfact :
      -1 / 2 * ω ^ 2 + 2 * ω - 1 / 2 =
        -1 / 2 * ((2 - Real.sqrt 3 - ω) * (2 + Real.sqrt 3 - ω)) := by
    nlinarith [sqrt3_sq]
  have hpos1 : 0 < 2 - Real.sqrt 3 - ω := by linarith
  have hpos2 : 0 < 2 + Real.sqrt 3 - ω := by linarith [sqrt3_gt_one]
  nlinarith

/-- Cleared-denominator negative-speed condition: under `sd ≤ 3/2` and `4 < d < (5 + 2 √3) / 2`,
the multiplied-out inequality
`E_g * eFunc ω sd < √((d - 1) ω (1 + ω) (2 - ω) ((1 + ω) μ - (2 - ω)))` holds automatically. -/
theorem cor_messi_ppems {d sd μ Eg : ℝ}
    (hsd1 : sd ≤ 3 / 2) (hd4 : 4 < d) (hd_hi : d < (5 + 2 * Real.sqrt 3) / 2)
    (hEg : 0 < Eg) :
    let ω := Real.sqrt ((d - 4) / (d - 1))
    Eg * eFunc ω sd <
      Real.sqrt ((d - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * μ - (2 - ω))) := by
  dsimp only
  have hneg : eFunc (Real.sqrt ((d - 4) / (d - 1))) sd < 0 :=
    eFunc_neg_of_d_lt hsd1 hd4 hd_hi
  have hL : Eg * eFunc (Real.sqrt ((d - 4) / (d - 1))) sd < 0 :=
    mul_neg_of_pos_of_neg hEg hneg
  have hR :
      0 ≤ Real.sqrt
        ((d - 1) * Real.sqrt ((d - 4) / (d - 1)) * (1 + Real.sqrt ((d - 4) / (d - 1))) *
          (2 - Real.sqrt ((d - 4) / (d - 1))) *
          ((1 + Real.sqrt ((d - 4) / (d - 1))) * μ - (2 - Real.sqrt ((d - 4) / (d - 1))))) :=
    Real.sqrt_nonneg _
  linarith

/-- Counterexample showing that the literal divided form of the negative-speed condition fails
for admissible parameters with `4 < d < (5 + 2 √3) / 2` because the denominator `eFunc ω sd`
is negative. -/
theorem cor_messi_literal_counterexample :
    ∃ d sd μ Eg : ℝ,
      0 ≤ sd ∧ sd ≤ 3 / 2 ∧
      4 < d ∧ d < (5 + 2 * Real.sqrt 3) / 2 ∧
      0 < Eg ∧
      (2 - Real.sqrt ((d - 4) / (d - 1))) / (1 + Real.sqrt ((d - 4) / (d - 1))) < μ ∧
      μ < (2 + Real.sqrt ((d - 4) / (d - 1))) / (1 - Real.sqrt ((d - 4) / (d - 1))) ∧
      let ω := Real.sqrt ((d - 4) / (d - 1))
      ¬ (Real.sqrt ((d - 1) * ω * (1 + ω) * (2 - ω) * ((1 + ω) * μ - (2 - ω))) /
          eFunc ω sd > Eg) := by
  refine ⟨41 / 10, 0, 2, 1, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · have hrt : 17 / 10 < Real.sqrt 3 := by
      have hsq : ((17 : ℝ) / 10) ^ 2 < Real.sqrt 3 ^ 2 := by
        rw [sqrt3_sq]
        norm_num
      have habs := sq_lt_sq.mp hsq
      rwa [abs_of_pos (by norm_num), abs_of_pos (by positivity)] at habs
    linarith
  · have hω := omega_bounds_of_four_lt (d := 41 / 10) (by norm_num)
    rw [div_lt_iff₀ (by linarith : 0 < 1 + Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1)))]
    linarith
  · have hω := omega_bounds_of_four_lt (d := 41 / 10) (by norm_num)
    rw [lt_div_iff₀ (by linarith : 0 < 1 - Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1)))]
    linarith
  · dsimp only
    have hrt : 17 / 10 < Real.sqrt 3 := by
      have hsq : ((17 : ℝ) / 10) ^ 2 < Real.sqrt 3 ^ 2 := by
        rw [sqrt3_sq]
        norm_num
      have habs := sq_lt_sq.mp hsq
      rwa [abs_of_pos (by norm_num), abs_of_pos (by positivity)] at habs
    have hd_hi : (41 : ℝ) / 10 < (5 + 2 * Real.sqrt 3) / 2 := by linarith
    have hneg : eFunc (Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))) 0 < 0 :=
      eFunc_neg_of_d_lt (by norm_num) (by norm_num) hd_hi
    have hnonneg :
        0 ≤ Real.sqrt
          ((41 / 10 - 1) * Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1)) *
            (1 + Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))) *
            (2 - Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))) *
            ((1 + Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))) * 2 -
              (2 - Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))))) :=
      Real.sqrt_nonneg _
    have hdiv_nonpos :
        Real.sqrt
          ((41 / 10 - 1) * Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1)) *
            (1 + Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))) *
            (2 - Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))) *
            ((1 + Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))) * 2 -
              (2 - Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))))) /
          eFunc (Real.sqrt ((41 / 10 - 4) / (41 / 10 - 1))) 0 ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnonneg (le_of_lt hneg)
    linarith

/-! ### Convex-concave case -/

/-- Exact factorization of the convex-concave left-hand side `δ(f, α)(0) - δ(f, β)(γ)` as
`|C_g| D_g (H₁(ω, γ) + sd H₂(ω, γ))` when `C_g < 0` and `C_i D_i = sd |C_g| D_g`. -/
theorem convConc_lhs_eq {Cg Dg Ci Di ω γ sd : ℝ}
    (hCg : Cg < 0) (hsd_eq : Ci * Di = sd * |Cg| * Dg) :
    let p := Ci * Di + Cg * Dg
    let q := Cg * Dg
    let α := (2 - ω) / 3
    let β := (2 + ω) / 3
    (-(p + q) + (2 * p + q) * α - p * α ^ 2) -
      (-(p + q) + (2 * p + q) * (β + γ) - p * (β ^ 2 + β * γ + γ ^ 2)) =
      |Cg| * Dg * (H1 ω γ + sd * H2 ω γ) := by
  dsimp only [H1, H2]
  rw [hsd_eq, abs_of_neg hCg]
  ring

/-- Lower bound `H₁(ω, γ) > 2/3 + ω` for `ω < 1` and `γ ∈ (1/3, 2/3)`. -/
theorem H1_gt {ω γ : ℝ} (hω1 : ω < 1) (hγ_lo : 1 / 3 < γ) (hγ_hi : γ < 2 / 3) :
    2 / 3 + ω < H1 ω γ := by
  dsimp only [H1]
  have hid :
      -γ ^ 2 - γ * ((ω - 7) / 3) + 10 / 9 * ω - (2 / 3 + ω) =
        (γ - 1 / 3) * ((6 - ω) / 3 - γ) := by
    ring
  have h1 : 0 < γ - 1 / 3 := by linarith
  have h2 : 0 < (6 - ω) / 3 - γ := by linarith
  nlinarith

/-- Sharp lower bound `H₂(ω, γ) ≥ -((4 + ω) / 6)^2` for all `ω, γ ∈ ℝ` (attained at
`γ = (4 - ω) / 6`). -/
theorem H2_ge (ω γ : ℝ) : -((4 + ω) / 6) ^ 2 ≤ H2 ω γ := by
  dsimp only [H2]
  have hid : H2 ω γ + ((4 + ω) / 6) ^ 2 = (γ - (4 - ω) / 6) ^ 2 := by
    dsimp only [H2]
    ring
  nlinarith [sq_nonneg (γ - (4 - ω) / 6)]

/-- Strict positivity `H₁(ω, γ) + sd H₂(ω, γ) > 0` for all `(ω, sd) ∈ setS` and
`γ ∈ (1/3, 2/3)`. -/
theorem H1_add_mul_H2_pos {ω γ sd : ℝ}
    (hmem : (ω, sd) ∈ setS) (hγ_lo : 1 / 3 < γ) (hγ_hi : γ < 2 / 3) :
    0 < H1 ω γ + sd * H2 ω γ := by
  rcases hmem with ⟨hω0, hω1, hsd_lo, hsd_hi⟩
  have hsd_pos : 0 < sd := by
    have : 0 < 1 + 1 / ω := by positivity
    linarith
  have hH1 : 2 / 3 + ω < H1 ω γ := H1_gt hω1 hγ_lo hγ_hi
  have hH2 : -((4 + ω) / 6) ^ 2 ≤ H2 ω γ := H2_ge ω γ
  have hcomb : (2 + 3 * ω) / 3 - sd * ((4 + ω) / 6) ^ 2 < H1 ω γ + sd * H2 ω γ := by
    nlinarith
  have hden : 0 < (4 + ω) ^ 2 := sq_pos_of_pos (by linarith)
  have hmul : sd * (4 + ω) ^ 2 < 12 * (2 + 3 * ω) := (lt_div_iff₀ hden).mp hsd_hi
  have hpos : 0 < (2 + 3 * ω) / 3 - sd * ((4 + ω) / 6) ^ 2 := by nlinarith
  linarith

/-- Cubic characterization of the vertical slice of `setS`: for `0 < ω`,
`1 + 1 / ω < 12 (2 + 3 ω) / (4 + ω)^2` holds if and only if `ω^3 - 27 ω^2 + 16 < 0`. -/
theorem setS_nonempty_iff_cubic {ω : ℝ} (hω0 : 0 < ω) :
    1 + 1 / ω < 12 * (2 + 3 * ω) / (4 + ω) ^ 2 ↔ ω ^ 3 - 27 * ω ^ 2 + 16 < 0 := by
  have hden : 0 < (4 + ω) ^ 2 := sq_pos_of_pos (by linarith)
  rw [lt_div_iff₀ hden]
  have hrew : (1 + 1 / ω) * (4 + ω) ^ 2 = ((ω + 1) * (4 + ω) ^ 2) / ω := by
    field_simp [hω0.ne']
  rw [hrew, div_lt_iff₀ hω0]
  constructor <;> intro h <;> nlinarith

/-- Non-vacuity witness showing that `setS` is nonempty (e.g. `(9 / 10, 11 / 5) ∈ setS`). -/
theorem exists_omega_mem_setS : setS.Nonempty := by
  refine ⟨(9 / 10, 11 / 5), ?_⟩
  rw [mem_setS_def]
  norm_num

/-- Radical bound in the convex-concave case: for `0 < ω < 1` and `3 / 2 < sd`,
`√((2 - 3 / sd) (2 + ω)) + √(1 + ω) ≤ 4`. -/
theorem convConc_rhs_factor_le {ω sd : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hsd : 3 / 2 < sd) :
    Real.sqrt ((2 - 3 / sd) * (2 + ω)) + Real.sqrt (1 + ω) ≤ 4 := by
  have hsd_pos : 0 < sd := by linarith
  have hterm1_le : (2 - 3 / sd) * (2 + ω) ≤ 6 := by
    have h1 : 2 - 3 / sd < 2 := by
      have : 0 < 3 / sd := by positivity
      linarith
    have h2 : 0 ≤ 2 - 3 / sd := by
      have : 3 / sd ≤ 2 := by
        rw [div_le_iff₀ hsd_pos]
        linarith
      linarith
    nlinarith
  have hrt1 : Real.sqrt ((2 - 3 / sd) * (2 + ω)) ≤ Real.sqrt 6 := Real.sqrt_le_sqrt hterm1_le
  have hrt2 : Real.sqrt (1 + ω) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have h6 : Real.sqrt 6 < 5 / 2 := by
    have hsq : Real.sqrt 6 ^ 2 < ((5 : ℝ) / 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num)] at habs
  have h2 : Real.sqrt 2 < 3 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 < ((3 : ℝ) / 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num)] at habs
  linarith

/-! ### Concave-convex case -/

/-- Exact factorization of the concave-convex left-hand side `δ(f, α)(γ) - δ(f, β)(1)` as
`|C_g| D_g (\tilde{H}₁(ω, γ) + sd \tilde{H}₂(ω, γ))` when `C_g < 0` and `C_i D_i = sd |C_g| D_g`. -/
theorem concConv_lhs_eq {Cg Dg Ci Di ω γ sd : ℝ}
    (hCg : Cg < 0) (hsd_eq : Ci * Di = sd * |Cg| * Dg) :
    let p := Ci * Di + Cg * Dg
    let q := Cg * Dg
    let α := (2 - ω) / 3
    let β := (2 + ω) / 3
    (-(p + q) + (2 * p + q) * (α + γ) - p * (α ^ 2 + α * γ + γ ^ 2)) -
      (-(p + q) + (2 * p + q) * (β + 1) - p * (β ^ 2 + β + 1)) =
      |Cg| * Dg * (Htilde1 ω γ + sd * Htilde2 ω γ) := by
  dsimp only [Htilde1, Htilde2]
  rw [hsd_eq, abs_of_neg hCg]
  ring

/-- Lower bound `\tilde{H}₁(ω, γ) > 4 / 9 * ω` for `0 < ω` and `γ < 1`. -/
theorem Htilde1_gt {ω γ : ℝ} (hω0 : 0 < ω) (hγ_hi : γ < 1) :
    4 / 9 * ω < Htilde1 ω γ := by
  dsimp only [Htilde1]
  have hid :
      γ ^ 2 - γ * ((ω + 7) / 3) + 7 / 9 * ω + 4 / 3 - 4 / 9 * ω =
        (1 - γ) * ((ω + 4) / 3 - γ) := by
    ring
  have h1 : 0 < 1 - γ := by linarith
  have h2 : 0 < (ω + 4) / 3 - γ := by linarith
  nlinarith

/-- Sharp upper bound `\tilde{H}₂(ω, γ) ≤ ((ω + 2) / 6)^2` for all `ω, γ ∈ ℝ` (attained at
`γ = (ω + 4) / 6`). -/
theorem Htilde2_le (ω γ : ℝ) : Htilde2 ω γ ≤ ((ω + 2) / 6) ^ 2 := by
  dsimp only [Htilde2]
  have hid : ((ω + 2) / 6) ^ 2 - Htilde2 ω γ = (γ - (ω + 4) / 6) ^ 2 := by
    dsimp only [Htilde2]
    ring
  nlinarith [sq_nonneg (γ - (ω + 4) / 6)]

/-- Strict positivity `\tilde{H}₁(ω, γ) + sd \tilde{H}₂(ω, γ) > 0` for all
`(ω, sd) ∈ setStilde` and `γ < 1`. -/
theorem Htilde1_add_mul_Htilde2_pos {ω γ sd : ℝ}
    (hmem : (ω, sd) ∈ setStilde) (hγ_hi : γ < 1) :
    0 < Htilde1 ω γ + sd * Htilde2 ω γ := by
  rcases hmem with ⟨hω0, hω1, hsd_lo, hsd_hi⟩
  have hsd_neg : sd < 0 := by
    have h1ω : 1 < 1 / ω := (one_lt_div hω0).mpr hω1
    linarith
  have hH1 : 4 / 9 * ω < Htilde1 ω γ := Htilde1_gt hω0 hγ_hi
  have hH2 : Htilde2 ω γ ≤ ((ω + 2) / 6) ^ 2 := Htilde2_le ω γ
  have hcomb : 4 / 9 * ω + sd * ((ω + 2) / 6) ^ 2 < Htilde1 ω γ + sd * Htilde2 ω γ := by
    nlinarith
  have hden : 0 < (ω + 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hmul : -16 * ω < sd * (ω + 2) ^ 2 := (div_lt_iff₀ hden).mp hsd_lo
  have hpos : 0 < 4 / 9 * ω + sd * ((ω + 2) / 6) ^ 2 := by nlinarith
  linarith

/-- Cubic characterization of the vertical slice of `setStilde`: for `ω > 0`,
`-16 ω / (ω + 2)^2 < 1 - 1 / ω` holds if and only if `0 < ω^3 + 19 ω^2 - 4`. -/
theorem setStilde_nonempty_iff_cubic {ω : ℝ} (hω0 : 0 < ω) :
    -16 * ω / (ω + 2) ^ 2 < 1 - 1 / ω ↔ 0 < ω ^ 3 + 19 * ω ^ 2 - 4 := by
  have hden : 0 < (ω + 2) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_lt_iff₀ hden]
  have hrew : (1 - 1 / ω) * (ω + 2) ^ 2 = ((ω - 1) * (ω + 2) ^ 2) / ω := by
    field_simp [hω0.ne']
  rw [hrew, lt_div_iff₀ hω0]
  constructor <;> intro h <;> nlinarith

/-- Non-vacuity witness showing that `setStilde` is nonempty
(e.g. `(1 / 2, -11 / 10) ∈ setStilde`). -/
theorem exists_omega_mem_setStilde : setStilde.Nonempty := by
  refine ⟨(1 / 2, -11 / 10), ?_⟩
  rw [mem_setStilde_def]
  norm_num

/-- Radical bound used in the concave-convex existence theorem: for `0 < ω < 1` and
`sd < 1 - 1 / ω`, `√((2 - 3 / sd) (2 + ω)) + √(1 + ω) ≤ 5 / (1 - ω)`. -/
theorem concConv_rhs_factor_le {ω sd : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hsd : sd < 1 - 1 / ω) :
    Real.sqrt ((2 - 3 / sd) * (2 + ω)) + Real.sqrt (1 + ω) ≤ 5 / (1 - ω) := by
  have h1ω : 0 < 1 - ω := by linarith
  have h1ω_le1 : 1 - ω ≤ 1 := by linarith
  have hsd_neg : sd < 0 := by
    have : 1 < 1 / ω := (one_lt_div hω0).mpr hω1
    linarith
  have hneg_sd : (1 - ω) / ω < -sd := by
    have heq : 1 - 1 / ω = -((1 - ω) / ω) := by
      field_simp [hω0.ne']
      ring
    linarith
  have hinv : -(3 / sd) < 3 * ω / (1 - ω) := by
    have h1 : 3 / (-sd) < 3 / ((1 - ω) / ω) :=
      div_lt_div_of_pos_left (by norm_num) (div_pos h1ω hω0) hneg_sd
    have h2 : 3 / (-sd) = -(3 / sd) := div_neg 3
    have h3 : 3 / ((1 - ω) / ω) = 3 * ω / (1 - ω) := by
      field_simp [h1ω.ne', hω0.ne']
    linarith
  have hrad_le : (2 - 3 / sd) * (2 + ω) ≤ 9 / (1 - ω) := by
    have h1 : 2 - 3 / sd ≤ (2 + ω) / (1 - ω) := by
      have hid : 2 + 3 * ω / (1 - ω) = (2 + ω) / (1 - ω) := by
        field_simp [h1ω.ne']
        ring
      linarith
    have h2 : (2 - 3 / sd) * (2 + ω) ≤ (2 + ω) ^ 2 / (1 - ω) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 + ω)
      have hid : (2 + ω) / (1 - ω) * (2 + ω) = (2 + ω) ^ 2 / (1 - ω) := by ring
      linarith
    have h3 : (2 + ω) ^ 2 / (1 - ω) ≤ 9 / (1 - ω) :=
      div_le_div_of_nonneg_right (by nlinarith) (le_of_lt h1ω)
    linarith
  have hrt1 : Real.sqrt ((2 - 3 / sd) * (2 + ω)) ≤ 3 / Real.sqrt (1 - ω) := by
    calc
      Real.sqrt ((2 - 3 / sd) * (2 + ω)) ≤ Real.sqrt (9 / (1 - ω)) := Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt 9 / Real.sqrt (1 - ω) := Real.sqrt_div (by norm_num) _
      _ = 3 / Real.sqrt (1 - ω) := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt_le1 : Real.sqrt (1 - ω) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt h1ω_le1
  have hrt_pos : 0 < Real.sqrt (1 - ω) := Real.sqrt_pos.mpr h1ω
  have hrt2 : Real.sqrt (1 + ω) ≤ 2 / Real.sqrt (1 - ω) := by
    have h1 : Real.sqrt (1 + ω) ≤ 2 := by
      have hsq : 1 + ω ≤ 2 ^ 2 := by linarith
      calc
        Real.sqrt (1 + ω) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 := Real.sqrt_sq (by norm_num)
    have h2 : (2 : ℝ) ≤ 2 / Real.sqrt (1 - ω) := by
      rw [le_div_iff₀ hrt_pos]
      linarith
    linarith
  have hsum : Real.sqrt ((2 - 3 / sd) * (2 + ω)) + Real.sqrt (1 + ω) ≤ 5 / Real.sqrt (1 - ω) := by
    have hadd : 3 / Real.sqrt (1 - ω) + 2 / Real.sqrt (1 - ω) = 5 / Real.sqrt (1 - ω) := by
      rw [← add_div]
      norm_num
    linarith
  have hfinal : 5 / Real.sqrt (1 - ω) ≤ 5 / (1 - ω) := by
    have hle : 1 - ω ≤ Real.sqrt (1 - ω) := by
      have hsq : (1 - ω) ^ 2 ≤ 1 - ω := by nlinarith
      calc
        1 - ω = Real.sqrt ((1 - ω) ^ 2) := (Real.sqrt_sq (le_of_lt h1ω)).symm
        _ ≤ Real.sqrt (1 - ω) := Real.sqrt_le_sqrt hsq
    exact div_le_div_of_nonneg_left (by norm_num) h1ω hle
  linarith

end Papers.arxiv_2304_02305
