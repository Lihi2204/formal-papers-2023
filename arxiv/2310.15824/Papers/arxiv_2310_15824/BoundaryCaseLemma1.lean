module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Bunyod U. Abraev,
   "A new set of Gibbs measures for the SOS model on a Cayley tree", arXiv:2310.15824 (v1),
   https://arxiv.org/abs/2310.15824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15824.ThreeStateReduction
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Set.Card

/-!
# Boundary Case $b = 0$: Critical Parameters and Solution Count (Lemma 1)

Formalizes the critical-parameter and solution-count analysis for $b = 0$ in Section 2
(`\label{Res}`) of Muzaffar M. Rahmatullaev and Bunyod U. Abraev, *"A new set of Gibbs measures for
the SOS model on a Cayley tree"* (`arXiv:2310.15824v1`), lines 267–340 (Equations (8)–(18) and
Lemma 1 `\label{lem1}`):

1. **Decoupling of System (8) into Equation (9) (`exists_fixedPoint_k_mul_sosOneDimMap`,
   `exists_pos_fixedPoint_k_mul_sosOneDimMap`, `eq9_iff_solvesReducedTwoStateSystem`)**: for
   $b = 0$ ($a = k$), System (8) decouples into $h_2 = k f(h_2, \theta)$ (which admits a positive
   solution $h^* > 0$ for every $0 < \theta < 1$) and $l_2 = d f(l_2, \theta) + \frac{c h^*}{k}$.
2. **Critical temperature and rational ray equation (`thetaC`, `zetaMap`, `rayG`, `rayDiscriminant`,
   `rayRoot1`, `rayRoot2`, `criticalEta1`, `criticalEta2`, `criticalC1`, `criticalC2`,
   `eq9_iff_rayEq`)**: under $x = \frac{\exp(l_2)}{2\theta} > 0$, Equation (9) is equivalent to
   $\eta x = g(x) := \left(\frac{1 + x}{\zeta(\theta) + x}\right)^d$, with critical threshold
   $\theta_c(d) = \frac{d - 1}{\sqrt{d^2 + 6d + 1}}$ satisfying
   $\zeta(\theta) > \left(\frac{d + 1}{d - 1}\right)^2 \iff \theta < \theta_c(d)$.
3. **Lemma 1 (`\label{lem1}`) (`rayEq_ncard_eq`, `lemma1_eq9_solution_count`)**: proves the exact
   count $N(\theta, c) \in \{1, 2, 3\}$ of real solutions $l_2 \in \mathbb{R}$ of Equation (9)
   across the regimes $\theta \ge \theta_c(d)$, $c \notin [c_1^*, c_2^*]$, $c \in \{c_1^*, c_2^*\}$,
   and $c \in (c_1^*, c_2^*)$.

## Main declarations

- `Papers.«arxiv-2310.15824».thetaC`, `Papers.«arxiv-2310.15824».zetaMap`,
  `Papers.«arxiv-2310.15824».rayG`
- `Papers.«arxiv-2310.15824».criticalEta1`, `Papers.«arxiv-2310.15824».criticalEta2`
- `Papers.«arxiv-2310.15824».criticalC1`, `Papers.«arxiv-2310.15824».criticalC2`
- `Papers.«arxiv-2310.15824».eq9_iff_rayEq`
- `Papers.«arxiv-2310.15824».lemma1_eq9_solution_count`
-/

@[expose] public section

open SimpleGraph Finset Filter Topology

namespace Papers.arxiv_2310_15824

/-! ### System (8), Equation (9), and Critical Parameters (Equations (10)–(18)) -/

section BoundaryParameters

/-- Existence of at least one solution $h^* \in \mathbb{R}$ to $h = k f(h, \theta)$ for any
$\theta > 0$ (`Abraev_B.U.tex` line 277). -/
theorem exists_fixedPoint_k_mul_sosOneDimMap {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∃ h_star : ℝ, (k : ℝ) * sosOneDimMap θ h_star = h_star := by
  let M := max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1
  have hM : 0 ≤ M := by
    dsimp only [M]
    linarith [le_max_left |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)|,
      abs_nonneg (Real.log (2 * θ / (θ ^ 2 + 1)))]
  let R := (k : ℝ) * M
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg k) hM
  have hle : -R ≤ R := by linarith
  have hcont : ContinuousOn (fun x ↦ (k : ℝ) * sosOneDimMap θ x - x) (Set.Icc (-R) R) :=
    ((continuous_const.mul (continuous_sosOneDimMap hθ)).sub continuous_id).continuousOn
  have h_left : (0 : ℝ) ≤ (k : ℝ) * sosOneDimMap θ (-R) - (-R) := by
    have hb := (abs_le.mp (abs_sosOneDimMap_le hθ (-R))).1
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : -(k : ℝ) * M ≤ (k : ℝ) * sosOneDimMap θ (-R) := by nlinarith
    dsimp only [R]
    linarith
  have h_right : (k : ℝ) * sosOneDimMap θ R - R ≤ 0 := by
    have hb := (abs_le.mp (abs_sosOneDimMap_le hθ R)).2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) * sosOneDimMap θ R ≤ (k : ℝ) * M := by nlinarith
    dsimp only [R]
    linarith
  obtain ⟨h_star, _, hh⟩ :=
    intermediate_value_Icc' hle hcont (⟨h_right, h_left⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  exact ⟨h_star, sub_eq_zero.mp hh⟩

/-- For $0 < \theta < 1$ and $k \ge 1$, $h = k f(h, \theta)$ always admits a strictly positive
solution $h^* > 0$. -/
theorem exists_pos_fixedPoint_k_mul_sosOneDimMap {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ h_star : ℝ, 0 < h_star ∧ (k : ℝ) * sosOneDimMap θ h_star = h_star := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hf0 : 0 < sosOneDimMap θ 0 := by
    rw [sosOneDimMap_def, Real.log_pos_iff (by positivity), one_lt_div (by positivity),
      Real.exp_zero]
    nlinarith
  let U := (k : ℝ) * Real.log (1 / θ)
  have hlog_pos : 0 < Real.log (1 / θ) := Real.log_pos (one_lt_one_div hθ₀ hθ₁)
  have hU_pos : 0 < U := mul_pos hk_pos hlog_pos
  have hfU : sosOneDimMap θ U < Real.log (1 / θ) :=
    (sosOneDimMap_bounds_of_lt_one hθ₀ hθ₁ U).2
  have hcont : ContinuousOn (fun x ↦ (k : ℝ) * sosOneDimMap θ x - x) (Set.Icc 0 U) :=
    ((continuous_const.mul (continuous_sosOneDimMap hθ₀)).sub continuous_id).continuousOn
  have h0 : (0 : ℝ) ≤ (k : ℝ) * sosOneDimMap θ 0 - 0 := by
    have : 0 < (k : ℝ) * sosOneDimMap θ 0 := mul_pos hk_pos hf0
    linarith
  have hU : (k : ℝ) * sosOneDimMap θ U - U ≤ 0 := by
    dsimp only [U]
    nlinarith
  obtain ⟨h_star, hh_mem, hh_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hU_pos) hcont (⟨hU, h0⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have hfix : (k : ℝ) * sosOneDimMap θ h_star = h_star := sub_eq_zero.mp hh_eq
  have hne0 : h_star ≠ 0 := by
    rintro rfl
    linarith [mul_pos hk_pos hf0]
  exact ⟨h_star, lt_of_le_of_ne hh_mem.1 (Ne.symm hne0), hfix⟩

/-- Equivalence between Equation (9) and System (8) (`SolvesReducedTwoStateSystem θ k 0 c d`)
when $h^* = k f(h^*, \theta)$ and $k \ge 1$. -/
theorem eq9_iff_solvesReducedTwoStateSystem {θ : ℝ} {k c d : ℕ} (hk : 1 ≤ k)
    {h_star : ℝ} (hh : (k : ℝ) * sosOneDimMap θ h_star = h_star) (l₂ : ℝ) :
    l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ) ↔
      SolvesReducedTwoStateSystem θ k 0 c d h_star l₂ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : (c : ℝ) * h_star / (k : ℝ) = (c : ℝ) * sosOneDimMap θ h_star := by
    calc
      (c : ℝ) * h_star / (k : ℝ) =
          (c : ℝ) * ((k : ℝ) * sosOneDimMap θ h_star) / (k : ℝ) := by rw [hh]
      _ = (c : ℝ) * sosOneDimMap θ h_star := by field_simp [hk_ne]
  constructor
  · intro hl
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      exact hh.symm
    · conv_lhs => rw [hl]
      rw [hterm, add_comm]
  · rintro ⟨_, hl⟩
    conv_lhs => rw [hl]
    rw [hterm, add_comm]

/-- Critical parameter $\theta_c(d) := \frac{d - 1}{\sqrt{d^2 + 6 d + 1}}$ from Equation (10)
(`Abraev_B.U.tex` line 287). -/
noncomputable def thetaC (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) / Real.sqrt ((d : ℝ) ^ 2 + 6 * (d : ℝ) + 1)

theorem thetaC_def (d : ℕ) :
    thetaC d = ((d : ℝ) - 1) / Real.sqrt ((d : ℝ) ^ 2 + 6 * (d : ℝ) + 1) := rfl

/-- Auxiliary parameter $\zeta(\theta) := \frac{1 + \theta^2}{2 \theta^2}$ from Equation (11)
(`Abraev_B.U.tex` line 290). -/
noncomputable def zetaMap (θ : ℝ) : ℝ :=
  (1 + θ ^ 2) / (2 * θ ^ 2)

theorem zetaMap_def (θ : ℝ) :
    zetaMap θ = (1 + θ ^ 2) / (2 * θ ^ 2) := rfl

/-- Right-hand side $g(x) := \left(\frac{1 + x}{\zeta + x}\right)^d$ of Equation (17)
(`Abraev_B.U.tex` line 323). -/
noncomputable def rayG (d : ℕ) (ζ x : ℝ) : ℝ :=
  ((1 + x) / (ζ + x)) ^ d

theorem rayG_def (d : ℕ) (ζ x : ℝ) :
    rayG d ζ x = ((1 + x) / (ζ + x)) ^ d := rfl

/-- Slope coefficient $\eta(\theta, c) := \frac{2 \theta^{d + 1}}{\exp(c h^* / k)}$ from
Equation (18) (`Abraev_B.U.tex` line 325). -/
noncomputable def etaParam (θ : ℝ) (k c d : ℕ) (h_star : ℝ) : ℝ :=
  (2 * θ ^ (d + 1)) / Real.exp ((c : ℝ) * h_star / (k : ℝ))

theorem etaParam_pos {θ : ℝ} (hθ : 0 < θ) (k c d : ℕ) (h_star : ℝ) :
    0 < etaParam θ k c d h_star :=
  div_pos (mul_pos (by norm_num) (pow_pos hθ (d + 1))) (Real.exp_pos _)

theorem thetaC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < thetaC d := by
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  dsimp only [thetaC]
  exact div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))

theorem thetaC_lt_one {d : ℕ} (hd : 2 ≤ d) : thetaC d < 1 := by
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  dsimp only [thetaC]
  rw [div_lt_one (by positivity)]
  have hsq : ((d : ℝ) - 1) ^ 2 < Real.sqrt ((d : ℝ) ^ 2 + 6 * (d : ℝ) + 1) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  nlinarith [Real.sqrt_nonneg ((d : ℝ) ^ 2 + 6 * (d : ℝ) + 1)]

theorem one_lt_zetaMap_of_lt_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    1 < zetaMap θ := by
  dsimp only [zetaMap]
  rw [one_lt_div (by positivity)]
  nlinarith

theorem one_le_zetaMap_of_le_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    1 ≤ zetaMap θ := by
  dsimp only [zetaMap]
  rw [one_le_div (by positivity)]
  nlinarith

theorem zetaMap_thetaC {d : ℕ} (hd : 2 ≤ d) :
    zetaMap (thetaC d) = (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 := by
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hd_sub_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hrad_pos : 0 < (d : ℝ) ^ 2 + 6 * (d : ℝ) + 1 := by positivity
  have hsq_theta : thetaC d ^ 2 = ((d : ℝ) - 1) ^ 2 / ((d : ℝ) ^ 2 + 6 * (d : ℝ) + 1) := by
    dsimp only [thetaC]
    rw [div_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
  dsimp only [zetaMap]
  rw [hsq_theta]
  field_simp [hd_sub_ne]
  ring

theorem zetaMap_gt_sq_iff_lt_thetaC {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : 2 ≤ d) :
    (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 < zetaMap θ ↔ θ < thetaC d := by
  rw [← zetaMap_thetaC hd]
  have htc : 0 < thetaC d := thetaC_pos hd
  dsimp only [zetaMap]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have hsq : θ ^ 2 < thetaC d ^ 2 := by nlinarith
    nlinarith
  · intro h
    have hsq : θ ^ 2 < thetaC d ^ 2 := by nlinarith
    nlinarith

theorem zetaMap_eq_sq_iff_eq_thetaC {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : 2 ≤ d) :
    zetaMap θ = (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 ↔ θ = thetaC d := by
  rw [← zetaMap_thetaC hd]
  have htc : 0 < thetaC d := thetaC_pos hd
  dsimp only [zetaMap]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have hsq : θ ^ 2 = thetaC d ^ 2 := by nlinarith
    nlinarith
  · intro h
    rw [h]

theorem zetaMap_le_sq_iff_ge_thetaC {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : 2 ≤ d) :
    zetaMap θ ≤ (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 ↔ thetaC d ≤ θ := by
  rw [← not_lt, zetaMap_gt_sq_iff_lt_thetaC hθ hd, not_lt]

/-- Exact equivalence between Equation (9) for $l_2 \in \mathbb{R}$ and the ray equation
$\eta x = g(x)$ for $x = \frac{\exp(l_2)}{2\theta} > 0$ (Equations (17)–(18)). -/
theorem eq9_iff_rayEq {θ : ℝ} (hθ : 0 < θ) (k c d : ℕ) (h_star : ℝ) (l₂ : ℝ) :
    l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ) ↔
      etaParam θ k c d h_star * (Real.exp l₂ / (2 * θ)) =
        rayG d (zetaMap θ) (Real.exp l₂ / (2 * θ)) := by
  set x := Real.exp l₂ / (2 * θ) with hx_def
  have hx : 0 < x := by rw [hx_def]; positivity
  have hexp_l : Real.exp l₂ = 2 * θ * x := by
    rw [hx_def]
    field_simp [ne_of_gt hθ]
  have harg_eq :
      (Real.exp l₂ + 2 * θ) / (θ ^ 2 + θ * Real.exp l₂ + 1) =
        (1 / θ) * ((1 + x) / (zetaMap θ + x)) := by
    rw [hexp_l]
    dsimp only [zetaMap]
    have hd1 : θ ^ 2 + θ * (2 * θ * x) + 1 ≠ 0 := by positivity
    have hd2 : (1 + θ ^ 2) / (2 * θ ^ 2) + x ≠ 0 := by positivity
    field_simp [ne_of_gt hθ]
    ring
  have hf_eq :
      sosOneDimMap θ l₂ = Real.log ((1 / θ) * ((1 + x) / (zetaMap θ + x))) := by
    rw [sosOneDimMap_def, harg_eq]
  have hzeta_pos : 0 < zetaMap θ := by dsimp only [zetaMap]; positivity
  have harg_pos : 0 < (1 / θ) * ((1 + x) / (zetaMap θ + x)) :=
    mul_pos (by positivity) (div_pos (by linarith) (by linarith))
  have hexp_iff :
      l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ) ↔
        Real.exp l₂ =
          Real.exp ((d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ)) :=
    ⟨fun h ↦ congrArg Real.exp h, fun h ↦ Real.exp_injective h⟩
  rw [hexp_iff, hexp_l, Real.exp_add, Real.exp_nat_mul, hf_eq,
    Real.exp_log harg_pos, mul_pow, one_div, inv_pow]
  dsimp only [etaParam, rayG]
  have hpow_ne : θ ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hθ)
  have hexp_ne : Real.exp ((c : ℝ) * h_star / (k : ℝ)) ≠ 0 := Real.exp_ne_zero _
  rw [pow_succ]
  constructor
  · intro h
    calc
      2 * (θ ^ d * θ) / Real.exp ((c : ℝ) * h_star / (k : ℝ)) * x =
          (2 * θ * x) * θ ^ d / Real.exp ((c : ℝ) * h_star / (k : ℝ)) := by ring
      _ = ((θ ^ d)⁻¹ * ((1 + x) / (zetaMap θ + x)) ^ d *
            Real.exp ((c : ℝ) * h_star / (k : ℝ))) * θ ^ d /
            Real.exp ((c : ℝ) * h_star / (k : ℝ)) := by rw [h]
      _ = ((1 + x) / (zetaMap θ + x)) ^ d := by
          field_simp [hpow_ne, hexp_ne]
  · intro h
    calc
      2 * θ * x =
          (2 * (θ ^ d * θ) / Real.exp ((c : ℝ) * h_star / (k : ℝ)) * x) *
            (θ ^ d)⁻¹ * Real.exp ((c : ℝ) * h_star / (k : ℝ)) := by
          field_simp [hpow_ne, hexp_ne]
      _ = (θ ^ d)⁻¹ * ((1 + x) / (zetaMap θ + x)) ^ d *
            Real.exp ((c : ℝ) * h_star / (k : ℝ)) := by
          rw [h]
          ring

/-- Discriminant $D(\zeta, d) := (2 - (\zeta - 1)(d - 1))^2 - 4\zeta$ of Equation (12)
(`Abraev_B.U.tex` line 298). -/
def rayDiscriminant (ζ : ℝ) (d : ℕ) : ℝ :=
  (2 - (ζ - 1) * ((d : ℝ) - 1)) ^ 2 - 4 * ζ

theorem rayDiscriminant_eq (ζ : ℝ) (d : ℕ) (hd : 2 ≤ d) :
    rayDiscriminant ζ d =
      (ζ - 1) * ((d : ℝ) - 1) ^ 2 * (ζ - (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2) := by
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hd_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  dsimp only [rayDiscriminant]
  field_simp [hd_ne]
  ring

/-- Smaller root $x_1(\theta)$ from Equation (14) (`Abraev_B.U.tex` line 300). -/
noncomputable def rayRoot1 (θ : ℝ) (d : ℕ) : ℝ :=
  ((zetaMap θ - 1) * ((d : ℝ) - 1) - 2 - Real.sqrt (rayDiscriminant (zetaMap θ) d)) / 2

/-- Larger root $x_2(\theta)$ from Equation (14) (`Abraev_B.U.tex` line 301). -/
noncomputable def rayRoot2 (θ : ℝ) (d : ℕ) : ℝ :=
  ((zetaMap θ - 1) * ((d : ℝ) - 1) - 2 + Real.sqrt (rayDiscriminant (zetaMap θ) d)) / 2

/-- Critical slope $\eta_1(\theta) := g(x_1(\theta)) / x_1(\theta)$ from Equation (15). -/
noncomputable def criticalEta1 (θ : ℝ) (d : ℕ) : ℝ :=
  rayG d (zetaMap θ) (rayRoot1 θ d) / rayRoot1 θ d

theorem criticalEta1_def (θ : ℝ) (d : ℕ) :
    criticalEta1 θ d = rayG d (zetaMap θ) (rayRoot1 θ d) / rayRoot1 θ d := rfl

/-- Critical slope $\eta_2(\theta) := g(x_2(\theta)) / x_2(\theta)$ from Equation (15). -/
noncomputable def criticalEta2 (θ : ℝ) (d : ℕ) : ℝ :=
  rayG d (zetaMap θ) (rayRoot2 θ d) / rayRoot2 θ d

theorem criticalEta2_def (θ : ℝ) (d : ℕ) :
    criticalEta2 θ d = rayG d (zetaMap θ) (rayRoot2 θ d) / rayRoot2 θ d := rfl

/-- Lower critical parameter $c_1^*(\theta) := \frac{k}{h^*}
\ln \frac{2\theta^{d+1}}{\eta_2(\theta)}$ from Equation (16) (`Abraev_B.U.tex` line 305). -/
noncomputable def criticalC1 (θ : ℝ) (k d : ℕ) (h_star : ℝ) : ℝ :=
  ((k : ℝ) / h_star) * Real.log ((2 * θ ^ (d + 1)) / criticalEta2 θ d)

theorem criticalC1_def (θ : ℝ) (k d : ℕ) (h_star : ℝ) :
    criticalC1 θ k d h_star =
      ((k : ℝ) / h_star) * Real.log ((2 * θ ^ (d + 1)) / criticalEta2 θ d) := rfl

/-- Upper critical parameter $c_2^*(\theta) := \frac{k}{h^*}
\ln \frac{2\theta^{d+1}}{\eta_1(\theta)}$ from Equation (16) (`Abraev_B.U.tex` line 305). -/
noncomputable def criticalC2 (θ : ℝ) (k d : ℕ) (h_star : ℝ) : ℝ :=
  ((k : ℝ) / h_star) * Real.log ((2 * θ ^ (d + 1)) / criticalEta1 θ d)

theorem criticalC2_def (θ : ℝ) (k d : ℕ) (h_star : ℝ) :
    criticalC2 θ k d h_star =
      ((k : ℝ) / h_star) * Real.log ((2 * θ ^ (d + 1)) / criticalEta1 θ d) := rfl

end BoundaryParameters

/-! ### Derivative Analysis of $h(x) = g(x) / x$ and Lemma 1 (`\label{lem1}`) -/

section LemmaOneBoundary

/-- The quotient $h(x) := g(x) / x = \frac{1}{x}\left(\frac{1 + x}{\zeta + x}\right)^d$ whose
level sets $\{x > 0 : h(x) = \eta\}$ correspond to positive solutions of $\eta x = g(x)$. -/
noncomputable def raySlope (d : ℕ) (ζ x : ℝ) : ℝ :=
  rayG d ζ x / x

/-- Quadratic polynomial $Q(x) := x^2 + (2 - (\zeta - 1)(d - 1)) x + \zeta$ from Equation (12). -/
def rayQuad (ζ : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 + (2 - (ζ - 1) * ((d : ℝ) - 1)) * x + ζ

theorem rayQuad_def (ζ : ℝ) (d : ℕ) (x : ℝ) :
    rayQuad ζ d x = x ^ 2 + (2 - (ζ - 1) * ((d : ℝ) - 1)) * x + ζ := rfl

theorem hasDerivAt_rayG {d : ℕ} (hd : 2 ≤ d) {ζ : ℝ} (hζ : 1 < ζ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rayG d ζ)
      (rayG d ζ x * ((d : ℝ) * (ζ - 1)) / ((ζ + x) * (1 + x))) x := by
  have hden : ζ + x ≠ 0 := by linarith
  have hnum : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) / (ζ + t)) ((ζ - 1) / (ζ + x) ^ 2) x := by
    have ha : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
    have hb : HasDerivAt (fun t : ℝ ↦ ζ + t) 1 x := (hasDerivAt_id' x).const_add ζ
    convert ha.div hb hden using 1
    ring
  have hpow := h1.pow d
  convert hpow using 1
  · ext t; rfl
  · dsimp only [rayG]
    have hd_sub : (d : ℕ) - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    conv_lhs => rw [← hd_sub, pow_succ]
    field_simp [hden, hnum]
    exact congrArg Nat.cast (by omega)

theorem hasDerivAt_raySlope {d : ℕ} (hd : 2 ≤ d) {ζ : ℝ} (hζ : 1 < ζ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (raySlope d ζ)
      (-(rayG d ζ x * rayQuad ζ d x) / (x ^ 2 * (ζ + x) * (1 + x))) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hden : ζ + x ≠ 0 := by linarith
  have hnum : 1 + x ≠ 0 := by linarith
  have hdiv := (hasDerivAt_rayG hd hζ hx).div (hasDerivAt_id' x) hx_ne
  convert hdiv using 1
  · ext t; rfl
  · unfold rayQuad
    field_simp [hx_ne, hden, hnum]
    ring

theorem continuousOn_raySlope {d : ℕ} {ζ : ℝ} (hζ : 0 < ζ) :
    ContinuousOn (raySlope d ζ) (Set.Ioi 0) := by
  refine ContinuousOn.div ?_ continuousOn_id (fun x hx ↦ ne_of_gt hx)
  refine ContinuousOn.pow ?_ d
  refine ContinuousOn.div (continuous_const.add continuous_id).continuousOn
    (continuous_const.add continuous_id).continuousOn ?_
  intro x hx
  have : 0 < x := hx
  linarith

theorem rayG_pos {d : ℕ} {ζ : ℝ} (hζ : 0 < ζ) {x : ℝ} (hx : 0 < x) :
    0 < rayG d ζ x := by
  dsimp only [rayG]
  positivity

theorem raySlope_pos {d : ℕ} {ζ : ℝ} (hζ : 0 < ζ) {x : ℝ} (hx : 0 < x) :
    0 < raySlope d ζ x :=
  div_pos (rayG_pos hζ hx) hx

theorem tendsto_raySlope_nhdsGT_zero {d : ℕ} {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (raySlope d ζ) (𝓝[>] 0) atTop := by
  have hg_lim : Tendsto (rayG d ζ) (𝓝[>] 0) (𝓝 (((1 + 0) / (ζ + 0)) ^ d)) := by
    refine Tendsto.pow ?_ d
    refine (Tendsto.div (tendsto_const_nhds.add tendsto_id)
      (tendsto_const_nhds.add tendsto_id) (by linarith)).mono_left nhdsWithin_le_nhds
  have hg_pos : 0 < ((1 + 0) / (ζ + 0)) ^ d := by positivity
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hrew : raySlope d ζ = fun x ↦ rayG d ζ x * x⁻¹ := by
    ext x; exact div_eq_mul_inv _ _
  rw [hrew, tendsto_atTop]
  intro b
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, ((1 + 0) / (ζ + 0)) ^ d / 2 < rayG d ζ x :=
    hg_lim.eventually (lt_mem_nhds (half_lt_self hg_pos))
  let B := max 1 (b / (((1 + 0) / (ζ + 0)) ^ d / 2))
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, B < x⁻¹ := by
    filter_upwards [tendsto_atTop.mp hinv (B + 1)] with x hx using by linarith
  filter_upwards [h1, h2] with x hx1 hx2
  have hB1 : 1 ≤ B := le_max_left _ _
  have hinv_pos : 0 < x⁻¹ := lt_of_lt_of_le zero_lt_one (le_trans hB1 (le_of_lt hx2))
  have hB_ge : b / (((1 + 0) / (ζ + 0)) ^ d / 2) ≤ B := le_max_right _ _
  have hb_le : b ≤ (((1 + 0) / (ζ + 0)) ^ d / 2) * B := by
    rw [div_le_iff₀ (half_pos hg_pos)] at hB_ge
    linarith
  nlinarith

theorem tendsto_raySlope_atTop {d : ℕ} {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (raySlope d ζ) atTop (𝓝 0) := by
  have hg_lim : Tendsto (rayG d ζ) atTop (𝓝 1) := by
    have hrew : ∀ᶠ x : ℝ in atTop, (1 + x) / (ζ + x) = (x⁻¹ + 1) / (ζ * x⁻¹ + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx_ne : x ≠ 0 := ne_of_gt hx
      have hd1 : ζ + x ≠ 0 := by linarith
      have hd2 : ζ * x⁻¹ + 1 ≠ 0 := by positivity
      field_simp [hx_ne, hd1, hd2]
    have hfrac : Tendsto (fun x : ℝ ↦ (1 + x) / (ζ + x)) atTop (𝓝 1) := by
      rw [tendsto_congr' hrew]
      have h0 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hdiv := (h0.add (tendsto_const_nhds (x := (1 : ℝ)))).div
        ((h0.const_mul ζ).add (tendsto_const_nhds (x := (1 : ℝ))))
        (by norm_num : ζ * 0 + 1 ≠ 0)
      have h1 : (0 + (1 : ℝ)) / (ζ * 0 + 1) = 1 := by simp
      rw [h1] at hdiv
      exact hdiv
    have hpow : Tendsto (fun x : ℝ ↦ ((1 + x) / (ζ + x)) ^ d) atTop (𝓝 ((1 : ℝ) ^ d)) :=
      hfrac.pow d
    rw [one_pow] at hpow
    exact hpow
  have hrew : raySlope d ζ = fun x ↦ rayG d ζ x * x⁻¹ := by
    ext x; exact div_eq_mul_inv _ _
  rw [hrew]
  simpa using hg_lim.mul tendsto_inv_atTop_zero

/-- When $1 \le \zeta \le \left(\frac{d + 1}{d - 1}\right)^2$ (i.e. $\theta_c(d) \le \theta \le 1$),
the discriminant $D(\zeta, d) \le 0$ and $Q(x) \ge 0$ for all $x \in \mathbb{R}$, with $Q(x) = 0$
at most at one point. -/
theorem rayQuad_nonneg_of_le_sq {d : ℕ} (hd : 2 ≤ d) {ζ : ℝ} (hζ₁ : 1 ≤ ζ)
    (hζ₂ : ζ ≤ (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2) (x : ℝ) :
    0 ≤ rayQuad ζ d x := by
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hdisc : rayDiscriminant ζ d ≤ 0 := by
    rw [rayDiscriminant_eq ζ d hd]
    have h1 : 0 ≤ (ζ - 1) * ((d : ℝ) - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : ζ - (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  dsimp only [rayQuad, rayDiscriminant] at hdisc ⊢
  nlinarith [sq_nonneg (2 * x + (2 - (ζ - 1) * ((d : ℝ) - 1)))]

theorem rayQuad_eq_zero_unique_of_le_sq {d : ℕ} (hd : 2 ≤ d) {ζ : ℝ} (hζ₁ : 1 ≤ ζ)
    (hζ₂ : ζ ≤ (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2) {x y : ℝ}
    (hx : rayQuad ζ d x = 0) (hy : rayQuad ζ d y = 0) : x = y := by
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hdisc : rayDiscriminant ζ d ≤ 0 := by
    rw [rayDiscriminant_eq ζ d hd]
    have h1 : 0 ≤ (ζ - 1) * ((d : ℝ) - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : ζ - (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  dsimp only [rayQuad, rayDiscriminant] at hx hy hdisc
  have hbx : 2 * x + (2 - (ζ - 1) * ((d : ℝ) - 1)) = 0 := by nlinarith
  have hby : 2 * y + (2 - (ζ - 1) * ((d : ℝ) - 1)) = 0 := by nlinarith
  linarith

theorem thetaC_nonpos_of_le_one {d : ℕ} (hd : d ≤ 1) : thetaC d ≤ 0 := by
  have hd_le : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  rw [thetaC_def]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

theorem two_le_of_lt_thetaC {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (htc : θ < thetaC d) : 2 ≤ d := by
  by_contra hlt
  have hle : thetaC d ≤ 0 := thetaC_nonpos_of_le_one (by omega)
  linarith

private theorem strictAntiOn_raySlope_of_ge_thetaC_of_two_le {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    (hd : 2 ≤ d) (htc : thetaC d ≤ θ) :
    StrictAntiOn (raySlope d (zetaMap θ)) (Set.Ioi 0) := by
  let ζ := zetaMap θ
  have hζ_le : ζ ≤ (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 :=
    (zetaMap_le_sq_iff_ge_thetaC hθ hd).mpr htc
  rcases lt_trichotomy θ 1 with hlt1 | rfl | hgt1
  · -- For θ_c(d) ≤ θ < 1, ζ > 1 and h'(x) ≤ 0 on (0, ∞) with at most one critical point.
    have hζ_gt1 : 1 < ζ := one_lt_zetaMap_of_lt_one hθ hlt1
    have hζ_pos : 0 < ζ := lt_trans zero_lt_one hζ_gt1
    have hderiv_nonpos : ∀ x ∈ Set.Ioi (0 : ℝ),
        deriv (raySlope d ζ) x ≤ 0 := by
      intro x hx
      rw [(hasDerivAt_raySlope hd hζ_gt1 hx).deriv]
      have hg : 0 < rayG d ζ x := rayG_pos hζ_pos hx
      have hq : 0 ≤ rayQuad ζ d x := rayQuad_nonneg_of_le_sq hd (le_of_lt hζ_gt1) hζ_le x
      have hden : 0 < x ^ 2 * (ζ + x) * (1 + x) := by
        have : 0 < x := hx
        positivity
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hden)
    have hanti : AntitoneOn (raySlope d ζ) (Set.Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0) (continuousOn_raySlope hζ_pos)
        (fun x hx ↦
          (hasDerivAt_raySlope hd hζ_gt1
            (by simpa using hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ hderiv_nonpos x (by simpa using hx))
    intro x hx y hy hxy
    refine lt_of_le_of_ne (hanti hx hy (le_of_lt hxy)) ?_
    intro heq
    have hconst : ∀ z ∈ Set.Icc x y, raySlope d ζ z = raySlope d ζ x := by
      intro z hz
      have h1 := hanti hx (lt_of_lt_of_le hx hz.1) hz.1
      have h2 := hanti (lt_of_lt_of_le hx hz.1) hy hz.2
      linarith
    let m := (x + y) / 2
    have hm_in : m ∈ Set.Ioo x y := by dsimp only [m]; exact ⟨by linarith, by linarith⟩
    have hm_pos : 0 < m := lt_trans hx hm_in.1
    have hderiv_m : deriv (raySlope d ζ) m = 0 := by
      have hev : raySlope d ζ =ᶠ[𝓝 m] fun _ ↦ raySlope d ζ x := by
        filter_upwards [Icc_mem_nhds hm_in.1 hm_in.2] with z hz using hconst z hz
      rw [hev.deriv_eq, deriv_const]
    rw [(hasDerivAt_raySlope hd hζ_gt1 hm_pos).deriv, div_eq_zero_iff] at hderiv_m
    have hqm : rayQuad ζ d m = 0 := by
      rcases hderiv_m with hnum | hden
      · have hg : 0 < rayG d ζ m := rayG_pos hζ_pos hm_pos
        nlinarith
      · exfalso
        have : 0 < m ^ 2 * (ζ + m) * (1 + m) := by positivity
        linarith
    let m₂ := (x + m) / 2
    have hm₂_in : m₂ ∈ Set.Ioo x y := by
      dsimp only [m₂]
      exact ⟨by linarith [hm_in.1], by linarith [hm_in.1, hm_in.2]⟩
    have hm₂_pos : 0 < m₂ := lt_trans hx hm₂_in.1
    have hderiv_m₂ : deriv (raySlope d ζ) m₂ = 0 := by
      have hev : raySlope d ζ =ᶠ[𝓝 m₂] fun _ ↦ raySlope d ζ x := by
        filter_upwards [Icc_mem_nhds hm₂_in.1 hm₂_in.2] with z hz using hconst z hz
      rw [hev.deriv_eq, deriv_const]
    rw [(hasDerivAt_raySlope hd hζ_gt1 hm₂_pos).deriv, div_eq_zero_iff] at hderiv_m₂
    have hqm₂ : rayQuad ζ d m₂ = 0 := by
      rcases hderiv_m₂ with hnum | hden
      · have hg : 0 < rayG d ζ m₂ := rayG_pos hζ_pos hm₂_pos
        nlinarith
      · exfalso
        have : 0 < m₂ ^ 2 * (ζ + m₂) * (1 + m₂) := by positivity
        linarith
    have hneq : m₂ ≠ m := by dsimp only [m₂]; linarith [hm_in.1]
    exact hneq (rayQuad_eq_zero_unique_of_le_sq hd (le_of_lt hζ_gt1) hζ_le hqm₂ hqm)
  · -- At θ = 1, ζ = 1 and g(x) = 1, so h(x) = 1 / x is strictly decreasing on (0, ∞).
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    dsimp only [raySlope, rayG, zetaMap]
    norm_num
    simp only [div_self (by linarith : 1 + y ≠ 0), div_self (by linarith : 1 + x ≠ 0), one_pow]
    exact one_div_lt_one_div_of_lt hx0 hxy
  · -- For θ > 1, 0 < ζ < 1, so both g(x) = ((1+x)/(ζ+x))^d and 1/x are strictly decreasing.
    have hζ_pos : 0 < ζ := by dsimp only [ζ, zetaMap]; positivity
    have hζ_lt1 : ζ < 1 := by
      dsimp only [ζ, zetaMap]
      rw [div_lt_one (by positivity)]
      nlinarith
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hfrac_lt : (1 + y) / (ζ + y) < (1 + x) / (ζ + x) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hg_lt : rayG d ζ y < rayG d ζ x := by
      dsimp only [rayG]
      exact pow_lt_pow_left₀ hfrac_lt (by positivity) (by omega)
    have hg_pos : 0 < rayG d ζ x := rayG_pos hζ_pos hx0
    dsimp only [raySlope]
    calc
      rayG d ζ y / y < rayG d ζ x / y := div_lt_div_of_pos_right hg_lt hy0
      _ < rayG d ζ x / x := div_lt_div_of_pos_left hg_pos hx0 hxy

/-- For $\theta \ge \theta_c(d)$ ($d \in \mathbb{N}$), $h(x) = g(x) / x$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_raySlope_of_ge_thetaC {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    (htc : thetaC d ≤ θ) :
    StrictAntiOn (raySlope d (zetaMap θ)) (Set.Ioi 0) := by
  rcases lt_or_ge d 2 with hd_lt | hd
  · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · intro x hx y _ hxy
      have hx0 : 0 < x := hx
      dsimp only [raySlope, rayG]
      simp only [pow_zero]
      exact one_div_lt_one_div_of_lt hx0 hxy
    · have hζ_pos : 0 < zetaMap θ := by dsimp only [zetaMap]; positivity
      intro x hx y hy hxy
      have hx0 : 0 < x := hx
      have hy0 : 0 < y := hy
      dsimp only [raySlope, rayG]
      simp only [pow_one, div_div]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hident :
          (1 + y) * ((zetaMap θ + x) * x) - (1 + x) * ((zetaMap θ + y) * y) =
            (x - y) * (zetaMap θ + x + y + x * y) := by ring
      have hneg : (x - y) * (zetaMap θ + x + y + x * y) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
  · exact strictAntiOn_raySlope_of_ge_thetaC_of_two_le hθ hd htc

/-- Root properties when $\theta < \theta_c(d)$ ($d \ge 2$): $0 < x_1(\theta) < x_2(\theta)$,
$Q(x) = (x - x_1)(x - x_2)$, and $\eta_1(\theta) < \eta_2(\theta)$. -/
theorem rayRoots_properties {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : 2 ≤ d)
    (htc : θ < thetaC d) :
    0 < rayRoot1 θ d ∧ rayRoot1 θ d < rayRoot2 θ d ∧
      (∀ x : ℝ, rayQuad (zetaMap θ) d x = (x - rayRoot1 θ d) * (x - rayRoot2 θ d)) := by
  let ζ := zetaMap θ
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hd_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hζ_gt : (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 < ζ :=
    (zetaMap_gt_sq_iff_lt_thetaC hθ hd).mpr htc
  have hsq_gt1 : 1 < (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 :=
    one_lt_pow₀ (by rw [one_lt_div (by linarith)]; linarith) (by decide : 2 ≠ 0)
  have hζ_gt1 : 1 < ζ := lt_trans hsq_gt1 hζ_gt
  have hdisc_pos : 0 < rayDiscriminant ζ d := by
    rw [rayDiscriminant_eq ζ d hd]
    have h1 : 0 < (ζ - 1) * ((d : ℝ) - 1) ^ 2 := by positivity
    have h2 : 0 < ζ - (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 := by linarith
    exact mul_pos h1 h2
  have hsq_sqrt : Real.sqrt (rayDiscriminant ζ d) ^ 2 = rayDiscriminant ζ d :=
    Real.sq_sqrt (le_of_lt hdisc_pos)
  have hsqrt_pos : 0 < Real.sqrt (rayDiscriminant ζ d) := Real.sqrt_pos.mpr hdisc_pos
  have hB_pos : 0 < (ζ - 1) * ((d : ℝ) - 1) - 2 := by
    have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
    have h4d : 4 * (d : ℝ) / ((d : ℝ) - 1) ^ 2 < ζ - 1 := by
      have : (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 - 1 = 4 * (d : ℝ) / ((d : ℝ) - 1) ^ 2 := by
        field_simp [hd_ne]; ring
      linarith
    have h4d' : 4 * (d : ℝ) / ((d : ℝ) - 1) < (ζ - 1) * ((d : ℝ) - 1) := by
      rw [div_lt_iff₀ (sq_pos_of_pos hd1_pos)] at h4d
      rw [div_lt_iff₀ hd1_pos]
      nlinarith
    have h2 : 2 < 4 * (d : ℝ) / ((d : ℝ) - 1) := by
      rw [lt_div_iff₀ hd1_pos]
      linarith
    linarith
  have hprod : rayRoot1 θ d * rayRoot2 θ d = ζ := by
    dsimp only [rayRoot1, rayRoot2, ζ]
    calc
      (((zetaMap θ - 1) * ((d : ℝ) - 1) - 2 - Real.sqrt (rayDiscriminant (zetaMap θ) d)) / 2) *
          (((zetaMap θ - 1) * ((d : ℝ) - 1) - 2 + Real.sqrt (rayDiscriminant (zetaMap θ) d)) / 2) =
          (((zetaMap θ - 1) * ((d : ℝ) - 1) - 2) ^ 2 -
            Real.sqrt (rayDiscriminant (zetaMap θ) d) ^ 2) / 4 := by ring
      _ = (((zetaMap θ - 1) * ((d : ℝ) - 1) - 2) ^ 2 -
            rayDiscriminant (zetaMap θ) d) / 4 := by rw [hsq_sqrt]
      _ = zetaMap θ := by
          dsimp only [rayDiscriminant]
          ring
  have hsum : rayRoot1 θ d + rayRoot2 θ d = (zetaMap θ - 1) * ((d : ℝ) - 1) - 2 := by
    dsimp only [rayRoot1, rayRoot2]
    ring
  have hx1_lt_x2 : rayRoot1 θ d < rayRoot2 θ d := by
    dsimp only [rayRoot1, rayRoot2, ζ] at hsqrt_pos ⊢
    linarith
  have hx1_pos : 0 < rayRoot1 θ d := by
    by_contra hle
    push Not at hle
    have hx2_pos : 0 < rayRoot2 θ d := by
      linarith [show 0 < rayRoot1 θ d + rayRoot2 θ d by linarith]
    have : rayRoot1 θ d * rayRoot2 θ d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hx2_pos)
    linarith
  refine ⟨hx1_pos, hx1_lt_x2, fun x ↦ ?_⟩
  dsimp only [rayQuad]
  calc
    x ^ 2 + (2 - (zetaMap θ - 1) * ((d : ℝ) - 1)) * x + zetaMap θ =
        x ^ 2 - (rayRoot1 θ d + rayRoot2 θ d) * x + rayRoot1 θ d * rayRoot2 θ d := by
      rw [hsum, hprod]
      ring
    _ = (x - rayRoot1 θ d) * (x - rayRoot2 θ d) := by ring

/-- Piece-wise strict monotonicity of $h(x) = g(x) / x$ for $\theta < \theta_c(d)$: strictly
decreasing on $(0, x_1]$, strictly increasing on $[x_1, x_2]$, and strictly decreasing on
$[x_2, \infty)$. -/
theorem raySlope_piecewise_monotone {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : 2 ≤ d)
    (htc : θ < thetaC d) :
    StrictAntiOn (raySlope d (zetaMap θ)) (Set.Ioc 0 (rayRoot1 θ d)) ∧
      StrictMonoOn (raySlope d (zetaMap θ)) (Set.Icc (rayRoot1 θ d) (rayRoot2 θ d)) ∧
      StrictAntiOn (raySlope d (zetaMap θ)) (Set.Ici (rayRoot2 θ d)) := by
  let ζ := zetaMap θ
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hζ_gt : (((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ 2 < ζ :=
    (zetaMap_gt_sq_iff_lt_thetaC hθ hd).mpr htc
  have hζ_gt1 : 1 < ζ := lt_trans
    (one_lt_pow₀ (by rw [one_lt_div (by linarith)]; linarith) (by decide : 2 ≠ 0)) hζ_gt
  have hζ_pos : 0 < ζ := lt_trans zero_lt_one hζ_gt1
  obtain ⟨hx1_pos, hx1_lt_x2, hquad⟩ := rayRoots_properties hθ hd htc
  have hcont : ContinuousOn (raySlope d ζ) (Set.Ioi 0) := continuousOn_raySlope hζ_pos
  refine ⟨?_, ?_, ?_⟩
  · -- Strictly decreasing on (0, x₁]
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (rayRoot1 θ d))
      (hcont.mono Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hx_pos : 0 < x := hx.1
    rw [(hasDerivAt_raySlope hd hζ_gt1 hx_pos).deriv]
    have hg : 0 < rayG d ζ x := rayG_pos hζ_pos hx_pos
    have hq : 0 < rayQuad ζ d x := by
      rw [hquad x]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr (lt_trans hx.2 hx1_lt_x2))
    have hden : 0 < x ^ 2 * (ζ + x) * (1 + x) := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith) hden
  · -- Strictly increasing on [x₁, x₂]
    refine strictMonoOn_of_deriv_pos (convex_Icc (rayRoot1 θ d) (rayRoot2 θ d))
      (hcont.mono fun x hx ↦ lt_of_lt_of_le hx1_pos hx.1) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_trans hx1_pos hx.1
    rw [(hasDerivAt_raySlope hd hζ_gt1 hx_pos).deriv]
    have hg : 0 < rayG d ζ x := rayG_pos hζ_pos hx_pos
    have hq : rayQuad ζ d x < 0 := by
      rw [hquad x]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2)
    have hden : 0 < x ^ 2 * (ζ + x) * (1 + x) := by positivity
    exact div_pos (by nlinarith) hden
  · -- Strictly decreasing on [x₂, ∞)
    refine strictAntiOn_of_deriv_neg (convex_Ici (rayRoot2 θ d))
      (hcont.mono fun x hx ↦ lt_of_lt_of_le (lt_trans hx1_pos hx1_lt_x2) hx) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans (lt_trans hx1_pos hx1_lt_x2) hx
    rw [(hasDerivAt_raySlope hd hζ_gt1 hx_pos).deriv]
    have hg : 0 < rayG d ζ x := rayG_pos hζ_pos hx_pos
    have hq : 0 < rayQuad ζ d x := by
      rw [hquad x]
      exact mul_pos (sub_pos.mpr (lt_trans hx1_lt_x2 hx)) (sub_pos.mpr hx)
    have hden : 0 < x ^ 2 * (ζ + x) * (1 + x) := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith) hden

theorem criticalEta1_lt_criticalEta2 {θ : ℝ} (hθ : 0 < θ) {d : ℕ} (hd : 2 ≤ d)
    (htc : θ < thetaC d) :
    0 < criticalEta1 θ d ∧ criticalEta1 θ d < criticalEta2 θ d := by
  obtain ⟨hx1_pos, hx1_lt_x2, _⟩ := rayRoots_properties hθ hd htc
  obtain ⟨_, hmono, _⟩ := raySlope_piecewise_monotone hθ hd htc
  have hζ_pos : 0 < zetaMap θ := by dsimp [zetaMap]; positivity
  refine ⟨raySlope_pos hζ_pos hx1_pos, ?_⟩
  exact hmono ⟨le_rfl, le_of_lt hx1_lt_x2⟩ ⟨le_of_lt hx1_lt_x2, le_rfl⟩ hx1_lt_x2

theorem criticalC1_lt_criticalC2 {θ : ℝ} (hθ : 0 < θ) {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (htc : θ < thetaC d) {h_star : ℝ} (hh : 0 < h_star) :
    criticalC1 θ k d h_star < criticalC2 θ k d h_star := by
  obtain ⟨hη1_pos, hη_lt⟩ := criticalEta1_lt_criticalEta2 hθ hd htc
  have hη2_pos : 0 < criticalEta2 θ d := lt_trans hη1_pos hη_lt
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfac : 0 < (k : ℝ) / h_star := div_pos hk_pos hh
  dsimp only [criticalC1, criticalC2]
  refine mul_lt_mul_of_pos_left ?_ hfac
  rw [Real.log_lt_log_iff (by positivity) (by positivity)]
  exact div_lt_div_of_pos_left (by positivity) hη1_pos hη_lt

/-- Helper: if $f : \mathbb{R} \to \mathbb{R}$ is continuous on $(0, \infty)$, tends to $+\infty$ at
$0^+$, tends to $0$ at $+\infty$, and is strictly decreasing on $(0, \infty)$, then for every
$\eta > 0$ there is a unique $x > 0$ with $f(x) = \eta$. -/
theorem existsUnique_of_strictAntiOn_Ioi {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Ioi 0))
    (hanti : StrictAntiOn f (Set.Ioi 0)) (h0 : Tendsto f (𝓝[>] 0) atTop)
    (hinf : Tendsto f atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃! x : ℝ, 0 < x ∧ f x = η := by
  obtain ⟨a, ha_gt, ha_pos⟩ := ((tendsto_atTop.mp h0 (η + 1)).and self_mem_nhdsWithin).exists
  obtain ⟨B, hb_lt⟩ := Metric.tendsto_atTop.mp hinf (η / 2) (half_pos hη)
  let b := max B 1
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hfb : f b < η := by
    have := (abs_lt.mp (hb_lt b (le_max_left B 1))).2
    linarith
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have := hanti hb_pos ha_pos hlt
    linarith
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab
    (hcont.mono fun z hz ↦ lt_of_lt_of_le ha_pos hz.1)
    (⟨le_of_lt hfb, by linarith⟩ : η ∈ Set.Icc _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx_mem.1
  refine ⟨x, ⟨hx_pos, hx_eq⟩, ?_⟩
  rintro y ⟨hy_pos, hy_eq⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · linarith [hanti hy_pos hx_pos hlt]
  · rfl
  · linarith [hanti hx_pos hy_pos hgt]

/-- Exact solution count of $\eta x = g(x)$ on $(0, \infty)$ (`Abraev_B.U.tex` lines 337–338). -/
theorem rayEq_ncard_eq {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {η : ℝ} (hη : 0 < η) :
    Set.ncard {x : ℝ | 0 < x ∧ η * x = rayG d (zetaMap θ) x} =
      if thetaC d ≤ θ then 1
      else if η < criticalEta1 θ d ∨ criticalEta2 θ d < η then 1
      else if η = criticalEta1 θ d ∨ η = criticalEta2 θ d then 2
      else 3 := by
  let ζ := zetaMap θ
  have hζ_pos : 0 < ζ := by dsimp [ζ, zetaMap]; positivity
  have hset_eq : {x : ℝ | 0 < x ∧ η * x = rayG d ζ x} =
      {x : ℝ | 0 < x ∧ raySlope d ζ x = η} := by
    ext x
    simp only [Set.mem_ofPred_eq, raySlope]
    constructor
    · rintro ⟨hx, heq⟩
      refine ⟨hx, ?_⟩
      rw [div_eq_iff (ne_of_gt hx)]
      linarith
    · rintro ⟨hx, heq⟩
      refine ⟨hx, ?_⟩
      rw [div_eq_iff (ne_of_gt hx)] at heq
      linarith
  rw [hset_eq]
  split_ifs with htc h_out h_eq
  · -- Regime 1a: θ ≥ θ_c(d) → unique solution
    obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_of_strictAntiOn_Ioi
      (continuousOn_raySlope hζ_pos)
      (strictAntiOn_raySlope_of_ge_thetaC hθ htc)
      (tendsto_raySlope_nhdsGT_zero hζ_pos)
      (tendsto_raySlope_atTop hζ_pos)
      hη
    have hsing : {x : ℝ | 0 < x ∧ raySlope d ζ x = η} = {x₀} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ huniq x h, fun h ↦ h ▸ hx₀⟩
    rw [hsing, Set.ncard_singleton]
  · -- Regime 1b: θ < θ_c(d) and (η < η₁ or η > η₂) → unique solution
    push Not at htc
    have hd : 2 ≤ d := two_le_of_lt_thetaC hθ htc
    obtain ⟨hx1_pos, hx1_lt_x2, _⟩ := rayRoots_properties hθ hd htc
    obtain ⟨hanti1, hmono, hanti2⟩ := raySlope_piecewise_monotone hθ hd htc
    have h_eta1_eq : raySlope d (zetaMap θ) (rayRoot1 θ d) = criticalEta1 θ d := rfl
    have h_eta2_eq : raySlope d (zetaMap θ) (rayRoot2 θ d) = criticalEta2 θ d := rfl
    have hcont := continuousOn_raySlope (d := d) hζ_pos
    rcases h_out with hlt1 | hgt2
    · -- η < η₁: unique root in (x₂, ∞)
      obtain ⟨B, hb_lt⟩ :=
        Metric.tendsto_atTop.mp (tendsto_raySlope_atTop (d := d) hζ_pos) (η / 2) (half_pos hη)
      let b := max B 1
      have hb_pos : 0 < b := by dsimp [b]; positivity
      have hfb : raySlope d (zetaMap θ) b < η := by
        have := (abs_lt.mp (hb_lt b (le_max_left B 1))).2
        dsimp only [ζ] at this
        linarith
      have hx2_le_b : rayRoot2 θ d ≤ b := by
        by_contra hlt
        push Not at hlt
        rcases le_or_gt b (rayRoot1 θ d) with h1 | h1
        · have hge := hanti1.antitoneOn ⟨hb_pos, h1⟩ ⟨hx1_pos, le_rfl⟩ h1
          rw [h_eta1_eq] at hge
          linarith
        · have hge :=
            hmono.monotoneOn ⟨le_rfl, le_of_lt hx1_lt_x2⟩ ⟨le_of_lt h1, le_of_lt hlt⟩ (le_of_lt h1)
          rw [h_eta1_eq] at hge
          linarith
      obtain ⟨_, hη_lt⟩ := criticalEta1_lt_criticalEta2 hθ hd htc
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hx2_le_b
        (hcont.mono fun z hz ↦ lt_of_lt_of_le (lt_trans hx1_pos hx1_lt_x2) hz.1)
        (⟨le_of_lt hfb, by change η ≤ criticalEta2 θ d; linarith⟩ : η ∈ Set.Icc _ _)
      dsimp only [ζ] at hx₀_eq
      have hx₀_gt : rayRoot2 θ d < x₀ := by
        refine lt_of_le_of_ne hx₀_mem.1 ?_
        rintro rfl
        change criticalEta2 θ d = η at hx₀_eq
        linarith
      have hsing : {x : ℝ | 0 < x ∧ raySlope d ζ x = η} = {x₀} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨hx_pos, hx_eq⟩ ↦ ?_,
          fun h ↦ h ▸ ⟨lt_trans (lt_trans hx1_pos hx1_lt_x2) hx₀_gt, hx₀_eq⟩⟩
        dsimp only [ζ] at hx_eq
        rcases le_or_gt x (rayRoot1 θ d) with h1 | h1
        · have hge := hanti1.antitoneOn ⟨hx_pos, h1⟩ ⟨hx1_pos, le_rfl⟩ h1
          rw [h_eta1_eq] at hge
          linarith
        · rcases le_or_gt x (rayRoot2 θ d) with h2 | h2
          · have hge :=
              hmono.monotoneOn ⟨le_rfl, le_of_lt hx1_lt_x2⟩ ⟨le_of_lt h1, h2⟩ (le_of_lt h1)
            rw [h_eta1_eq] at hge
            linarith
          · rcases lt_trichotomy x x₀ with hlt | rfl | hgt
            · linarith [hanti2 (le_of_lt h2) (le_of_lt hx₀_gt) hlt]
            · rfl
            · linarith [hanti2 (le_of_lt hx₀_gt) (le_of_lt h2) hgt]
      rw [hsing, Set.ncard_singleton]
    · -- η > η₂: unique root in (0, x₁)
      obtain ⟨a, ha_gt, ha_pos⟩ :=
        ((tendsto_atTop.mp (tendsto_raySlope_nhdsGT_zero (d := d) hζ_pos) (η + 1)).and
          self_mem_nhdsWithin).exists
      dsimp only [ζ] at ha_gt
      have ha_le_x1 : a ≤ rayRoot1 θ d := by
        by_contra hlt
        push Not at hlt
        obtain ⟨_, hη_lt⟩ := criticalEta1_lt_criticalEta2 hθ hd htc
        rcases le_or_gt a (rayRoot2 θ d) with h2 | h2
        · have hle := hmono.monotoneOn ⟨le_of_lt hlt, h2⟩ ⟨le_of_lt hx1_lt_x2, le_rfl⟩ h2
          rw [h_eta2_eq] at hle
          linarith
        · have hle := hanti2.antitoneOn le_rfl (le_of_lt h2) (le_of_lt h2)
          rw [h_eta2_eq] at hle
          linarith
      obtain ⟨_, hη_lt⟩ := criticalEta1_lt_criticalEta2 hθ hd htc
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' ha_le_x1
        (hcont.mono fun z hz ↦ lt_of_lt_of_le ha_pos hz.1)
        (⟨by change criticalEta1 θ d ≤ η; linarith, by linarith⟩ : η ∈ Set.Icc _ _)
      dsimp only [ζ] at hx₀_eq
      have hx₀_pos : 0 < x₀ := lt_of_lt_of_le ha_pos hx₀_mem.1
      have hx₀_lt : x₀ < rayRoot1 θ d := by
        refine lt_of_le_of_ne hx₀_mem.2 ?_
        rintro rfl
        change criticalEta1 θ d = η at hx₀_eq
        linarith
      have hsing : {x : ℝ | 0 < x ∧ raySlope d ζ x = η} = {x₀} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨hx_pos, hx_eq⟩ ↦ ?_, fun h ↦ h ▸ ⟨hx₀_pos, hx₀_eq⟩⟩
        dsimp only [ζ] at hx_eq
        rcases le_or_gt x (rayRoot1 θ d) with h1 | h1
        · rcases lt_trichotomy x x₀ with hlt | rfl | hgt
          · linarith [hanti1 ⟨hx_pos, h1⟩ ⟨hx₀_pos, le_of_lt hx₀_lt⟩ hlt]
          · rfl
          · linarith [hanti1 ⟨hx₀_pos, le_of_lt hx₀_lt⟩ ⟨hx_pos, h1⟩ hgt]
        · rcases le_or_gt x (rayRoot2 θ d) with h2 | h2
          · have hle := hmono.monotoneOn ⟨le_of_lt h1, h2⟩ ⟨le_of_lt hx1_lt_x2, le_rfl⟩ h2
            rw [h_eta2_eq] at hle
            linarith
          · have hle := hanti2.antitoneOn le_rfl (le_of_lt h2) (le_of_lt h2)
            rw [h_eta2_eq] at hle
            linarith
      rw [hsing, Set.ncard_singleton]
  · -- Regime 2: θ < θ_c(d) and η ∈ {η₁, η₂} → 2 solutions
    push Not at htc h_out
    have hd : 2 ≤ d := two_le_of_lt_thetaC hθ htc
    obtain ⟨hx1_pos, hx1_lt_x2, _⟩ := rayRoots_properties hθ hd htc
    obtain ⟨hanti1, hmono, hanti2⟩ := raySlope_piecewise_monotone hθ hd htc
    have h_eta1_eq : raySlope d (zetaMap θ) (rayRoot1 θ d) = criticalEta1 θ d := rfl
    have h_eta2_eq : raySlope d (zetaMap θ) (rayRoot2 θ d) = criticalEta2 θ d := rfl
    obtain ⟨hη1_pos, hη_lt⟩ := criticalEta1_lt_criticalEta2 hθ hd htc
    have hη2_pos : 0 < criticalEta2 θ d := lt_trans hη1_pos hη_lt
    have hcont := continuousOn_raySlope (d := d) hζ_pos
    rcases h_eq with rfl | rfl
    · -- η = η₁: roots are x₁ and a unique x₂' > x₂
      obtain ⟨B, hb_lt⟩ := Metric.tendsto_atTop.mp
        (tendsto_raySlope_atTop (d := d) hζ_pos) (criticalEta1 θ d / 2) (half_pos hη1_pos)
      let b := max B 1
      have hb_pos : 0 < b := by dsimp [b]; positivity
      have hfb : raySlope d (zetaMap θ) b < criticalEta1 θ d := by
        have := (abs_lt.mp (hb_lt b (le_max_left B 1))).2
        dsimp only [ζ] at this
        linarith
      have hx2_le_b : rayRoot2 θ d ≤ b := by
        by_contra hlt
        push Not at hlt
        rcases le_or_gt b (rayRoot1 θ d) with h1 | h1
        · have hge := hanti1.antitoneOn ⟨hb_pos, h1⟩ ⟨hx1_pos, le_rfl⟩ h1
          rw [h_eta1_eq] at hge
          linarith
        · have hge :=
            hmono.monotoneOn ⟨le_rfl, le_of_lt hx1_lt_x2⟩ ⟨le_of_lt h1, le_of_lt hlt⟩ (le_of_lt h1)
          rw [h_eta1_eq] at hge
          linarith
      obtain ⟨x_hi, hxhi_mem, hxhi_eq⟩ := intermediate_value_Icc' hx2_le_b
        (hcont.mono fun z hz ↦ lt_of_lt_of_le (lt_trans hx1_pos hx1_lt_x2) hz.1)
        (⟨le_of_lt hfb, le_of_lt hη_lt⟩ : criticalEta1 θ d ∈ Set.Icc _ _)
      dsimp only [ζ] at hxhi_eq
      have hxhi_gt : rayRoot2 θ d < x_hi := by
        refine lt_of_le_of_ne hxhi_mem.1 ?_
        rintro rfl
        change criticalEta2 θ d = criticalEta1 θ d at hxhi_eq
        linarith
      have hpair : {x : ℝ | 0 < x ∧ raySlope d ζ x = criticalEta1 θ d} =
          {rayRoot1 θ d, x_hi} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hx_pos, hx_eq⟩ ↦ ?_, ?_⟩
        · dsimp only [ζ] at hx_eq
          rcases lt_trichotomy x (rayRoot1 θ d) with hlt | rfl | hgt
          · have hgt' := hanti1 ⟨hx_pos, le_of_lt hlt⟩ ⟨hx1_pos, le_rfl⟩ hlt
            rw [h_eta1_eq] at hgt'
            linarith
          · exact Or.inl rfl
          · rcases le_or_gt x (rayRoot2 θ d) with h2 | h2
            · have hgt' :=
                hmono ⟨le_rfl, le_of_lt hx1_lt_x2⟩ ⟨le_of_lt hgt, h2⟩ hgt
              rw [h_eta1_eq] at hgt'
              linarith
            · refine Or.inr ?_
              rcases lt_trichotomy x x_hi with hlt' | rfl | hgt'
              · linarith [hanti2 (le_of_lt h2) (le_of_lt hxhi_gt) hlt']
              · rfl
              · linarith [hanti2 (le_of_lt hxhi_gt) (le_of_lt h2) hgt']
        · rintro (rfl | rfl)
          · exact ⟨hx1_pos, rfl⟩
          · exact ⟨lt_trans (lt_trans hx1_pos hx1_lt_x2) hxhi_gt, hxhi_eq⟩
      rw [hpair, Set.ncard_pair (by linarith)]
    · -- η = η₂: roots are a unique x₁' < x₁ and x₂
      obtain ⟨a, ha_gt, ha_pos⟩ :=
        ((tendsto_atTop.mp (tendsto_raySlope_nhdsGT_zero (d := d) hζ_pos)
          (criticalEta2 θ d + 1)).and self_mem_nhdsWithin).exists
      dsimp only [ζ] at ha_gt
      have ha_le_x1 : a ≤ rayRoot1 θ d := by
        by_contra hlt
        push Not at hlt
        rcases le_or_gt a (rayRoot2 θ d) with h2 | h2
        · have hle := hmono.monotoneOn ⟨le_of_lt hlt, h2⟩ ⟨le_of_lt hx1_lt_x2, le_rfl⟩ h2
          rw [h_eta2_eq] at hle
          linarith
        · have hle := hanti2.antitoneOn le_rfl (le_of_lt h2) (le_of_lt h2)
          rw [h_eta2_eq] at hle
          linarith
      obtain ⟨x_lo, hxlo_mem, hxlo_eq⟩ := intermediate_value_Icc' ha_le_x1
        (hcont.mono fun z hz ↦ lt_of_lt_of_le ha_pos hz.1)
        (⟨le_of_lt hη_lt, by linarith⟩ : criticalEta2 θ d ∈ Set.Icc _ _)
      dsimp only [ζ] at hxlo_eq
      have hxlo_pos : 0 < x_lo := lt_of_lt_of_le ha_pos hxlo_mem.1
      have hxlo_lt : x_lo < rayRoot1 θ d := by
        refine lt_of_le_of_ne hxlo_mem.2 ?_
        rintro rfl
        change criticalEta1 θ d = criticalEta2 θ d at hxlo_eq
        linarith
      have hpair : {x : ℝ | 0 < x ∧ raySlope d ζ x = criticalEta2 θ d} =
          {x_lo, rayRoot2 θ d} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hx_pos, hx_eq⟩ ↦ ?_, ?_⟩
        · dsimp only [ζ] at hx_eq
          rcases le_or_gt x (rayRoot1 θ d) with h1 | h1
          · refine Or.inl ?_
            rcases lt_trichotomy x x_lo with hlt | rfl | hgt
            · linarith [hanti1 ⟨hx_pos, h1⟩ ⟨hxlo_pos, le_of_lt hxlo_lt⟩ hlt]
            · rfl
            · linarith [hanti1 ⟨hxlo_pos, le_of_lt hxlo_lt⟩ ⟨hx_pos, h1⟩ hgt]
          · rcases lt_trichotomy x (rayRoot2 θ d) with hlt | rfl | hgt
            · have hlt' := hmono ⟨le_of_lt h1, le_of_lt hlt⟩ ⟨le_of_lt hx1_lt_x2, le_rfl⟩ hlt
              rw [h_eta2_eq] at hlt'
              linarith
            · exact Or.inr rfl
            · have hlt' := hanti2 le_rfl (le_of_lt hgt) hgt
              rw [h_eta2_eq] at hlt'
              linarith
        · rintro (rfl | rfl)
          · exact ⟨hxlo_pos, hxlo_eq⟩
          · exact ⟨lt_trans hx1_pos hx1_lt_x2, rfl⟩
      rw [hpair, Set.ncard_pair (by linarith)]
  · -- Regime 3: θ < θ_c(d) and η ∈ (η₁, η₂) → 3 distinct solutions
    push Not at htc h_out h_eq
    have hd : 2 ≤ d := two_le_of_lt_thetaC hθ htc
    have hη_gt1 : criticalEta1 θ d < η := lt_of_le_of_ne h_out.1 (Ne.symm h_eq.1)
    have hη_lt2 : η < criticalEta2 θ d := lt_of_le_of_ne h_out.2 h_eq.2
    obtain ⟨hx1_pos, hx1_lt_x2, _⟩ := rayRoots_properties hθ hd htc
    obtain ⟨hanti1, hmono, hanti2⟩ := raySlope_piecewise_monotone hθ hd htc
    obtain ⟨hη1_pos, _⟩ := criticalEta1_lt_criticalEta2 hθ hd htc
    have h_eta1_eq : raySlope d (zetaMap θ) (rayRoot1 θ d) = criticalEta1 θ d := rfl
    have h_eta2_eq : raySlope d (zetaMap θ) (rayRoot2 θ d) = criticalEta2 θ d := rfl
    have hcont := continuousOn_raySlope (d := d) hζ_pos
    -- Root 1 in (0, x₁)
    obtain ⟨a, ha_gt, ha_pos⟩ :=
      ((tendsto_atTop.mp (tendsto_raySlope_nhdsGT_zero (d := d) hζ_pos)
        (criticalEta2 θ d + 1)).and self_mem_nhdsWithin).exists
    dsimp only [ζ] at ha_gt
    have ha_le_x1 : a ≤ rayRoot1 θ d := by
      by_contra hlt
      push Not at hlt
      rcases le_or_gt a (rayRoot2 θ d) with h2 | h2
      · have hle := hmono.monotoneOn ⟨le_of_lt hlt, h2⟩ ⟨le_of_lt hx1_lt_x2, le_rfl⟩ h2
        rw [h_eta2_eq] at hle
        linarith
      · have hle := hanti2.antitoneOn le_rfl (le_of_lt h2) (le_of_lt h2)
        rw [h_eta2_eq] at hle
        linarith
    obtain ⟨x_lo, hxlo_mem, hxlo_eq⟩ := intermediate_value_Icc' ha_le_x1
      (hcont.mono fun z hz ↦ lt_of_lt_of_le ha_pos hz.1)
      (⟨le_of_lt hη_gt1, by linarith⟩ : η ∈ Set.Icc _ _)
    dsimp only [ζ] at hxlo_eq
    have hxlo_pos : 0 < x_lo := lt_of_lt_of_le ha_pos hxlo_mem.1
    have hxlo_lt : x_lo < rayRoot1 θ d := by
      refine lt_of_le_of_ne hxlo_mem.2 ?_
      rintro rfl
      change criticalEta1 θ d = η at hxlo_eq
      linarith
    -- Root 2 in (x₁, x₂)
    obtain ⟨x_mid, hxmid_mem, hxmid_eq⟩ := intermediate_value_Icc (le_of_lt hx1_lt_x2)
      (hcont.mono fun z hz ↦ lt_of_lt_of_le hx1_pos hz.1)
      (⟨le_of_lt hη_gt1, le_of_lt hη_lt2⟩ : η ∈ Set.Icc _ _)
    dsimp only [ζ] at hxmid_eq
    have hxmid_gt : rayRoot1 θ d < x_mid := by
      refine lt_of_le_of_ne hxmid_mem.1 ?_
      rintro rfl
      change criticalEta1 θ d = η at hxmid_eq
      linarith
    have hxmid_lt : x_mid < rayRoot2 θ d := by
      refine lt_of_le_of_ne hxmid_mem.2 ?_
      rintro rfl
      change criticalEta2 θ d = η at hxmid_eq
      linarith
    -- Root 3 in (x₂, ∞)
    obtain ⟨B, hb_lt⟩ := Metric.tendsto_atTop.mp
      (tendsto_raySlope_atTop (d := d) hζ_pos) (criticalEta1 θ d / 2) (half_pos hη1_pos)
    let b := max B 1
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hfb : raySlope d (zetaMap θ) b < criticalEta1 θ d := by
      have := (abs_lt.mp (hb_lt b (le_max_left B 1))).2
      dsimp only [ζ] at this
      linarith
    have hx2_le_b : rayRoot2 θ d ≤ b := by
      by_contra hlt
      push Not at hlt
      rcases le_or_gt b (rayRoot1 θ d) with h1 | h1
      · have hge := hanti1.antitoneOn ⟨hb_pos, h1⟩ ⟨hx1_pos, le_rfl⟩ h1
        rw [h_eta1_eq] at hge
        linarith
      · have hge :=
          hmono.monotoneOn ⟨le_rfl, le_of_lt hx1_lt_x2⟩ ⟨le_of_lt h1, le_of_lt hlt⟩ (le_of_lt h1)
        rw [h_eta1_eq] at hge
        linarith
    obtain ⟨x_hi, hxhi_mem, hxhi_eq⟩ := intermediate_value_Icc' hx2_le_b
      (hcont.mono fun z hz ↦ lt_of_lt_of_le (lt_trans hx1_pos hx1_lt_x2) hz.1)
      (⟨by linarith, le_of_lt hη_lt2⟩ : η ∈ Set.Icc _ _)
    dsimp only [ζ] at hxhi_eq
    have hxhi_gt : rayRoot2 θ d < x_hi := by
      refine lt_of_le_of_ne hxhi_mem.1 ?_
      rintro rfl
      change criticalEta2 θ d = η at hxhi_eq
      linarith
    have htriple : {x : ℝ | 0 < x ∧ raySlope d ζ x = η} = {x_lo, x_mid, x_hi} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx_pos, hx_eq⟩ ↦ ?_, ?_⟩
      · dsimp only [ζ] at hx_eq
        rcases le_or_gt x (rayRoot1 θ d) with h1 | h1
        · refine Or.inl ?_
          rcases lt_trichotomy x x_lo with hlt | rfl | hgt
          · linarith [hanti1 ⟨hx_pos, h1⟩ ⟨hxlo_pos, le_of_lt hxlo_lt⟩ hlt]
          · rfl
          · linarith [hanti1 ⟨hxlo_pos, le_of_lt hxlo_lt⟩ ⟨hx_pos, h1⟩ hgt]
        · rcases le_or_gt x (rayRoot2 θ d) with h2 | h2
          · refine Or.inr (Or.inl ?_)
            rcases lt_trichotomy x x_mid with hlt | rfl | hgt
            · linarith [hmono ⟨le_of_lt h1, h2⟩ ⟨le_of_lt hxmid_gt, le_of_lt hxmid_lt⟩ hlt]
            · rfl
            · linarith [hmono ⟨le_of_lt hxmid_gt, le_of_lt hxmid_lt⟩ ⟨le_of_lt h1, h2⟩ hgt]
          · refine Or.inr (Or.inr ?_)
            rcases lt_trichotomy x x_hi with hlt | rfl | hgt
            · linarith [hanti2 (le_of_lt h2) (le_of_lt hxhi_gt) hlt]
            · rfl
            · linarith [hanti2 (le_of_lt hxhi_gt) (le_of_lt h2) hgt]
      · rintro (rfl | rfl | rfl)
        · exact ⟨hxlo_pos, hxlo_eq⟩
        · exact ⟨lt_trans hx1_pos hxmid_gt, hxmid_eq⟩
        · exact ⟨lt_trans (lt_trans hx1_pos hx1_lt_x2) hxhi_gt, hxhi_eq⟩
    rw [htriple, Set.ncard_insert_of_notMem (by simp; constructor <;> linarith),
      Set.ncard_pair (by linarith)]

/-- **Lemma 1 (`\label{lem1}`, `Abraev_B.U.tex` lines 308–316)**: for $k \ge 1$, $c, d \in
\mathbb{N}$, $\theta > 0$, and a positive solution $h^* > 0$ of $h = k f(h, \theta)$, the exact
number $N(\theta, c)$ of real solutions $l_2 \in \mathbb{R}$ of Equation (9) is $1$, $2$, or $3$
according to the critical parameters $\theta_c(d)$ and $c_{1,2}^*(\theta)$. -/
theorem lemma1_eq9_solution_count {θ : ℝ} (hθ : 0 < θ) {k c d : ℕ} (hk : 1 ≤ k)
    {h_star : ℝ} (hh : 0 < h_star) :
    Set.ncard {l₂ : ℝ | l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ)} =
      if thetaC d ≤ θ then 1
      else if (c : ℝ) < criticalC1 θ k d h_star ∨ criticalC2 θ k d h_star < (c : ℝ) then 1
      else if (c : ℝ) = criticalC1 θ k d h_star ∨ (c : ℝ) = criticalC2 θ k d h_star then 2
      else 3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hbij : Set.ncard {l₂ : ℝ | l₂ = (d : ℝ) * sosOneDimMap θ l₂ + (c : ℝ) * h_star / (k : ℝ)} =
      Set.ncard {x : ℝ | 0 < x ∧ etaParam θ k c d h_star * x = rayG d (zetaMap θ) x} := by
    refine Set.ncard_congr (fun l₂ _ ↦ Real.exp l₂ / (2 * θ)) ?_ ?_ ?_
    · intro l₂ hl₂
      exact ⟨by positivity, (eq9_iff_rayEq hθ k c d h_star l₂).mp hl₂⟩
    · intro l₁ l₂ _ _ heq
      have : Real.exp l₁ = Real.exp l₂ := by
        have := congrArg (fun t ↦ t * (2 * θ)) heq
        field_simp [ne_of_gt hθ] at this
        exact this
      exact Real.exp_injective this
    · rintro x ⟨hx, hray⟩
      refine ⟨Real.log (2 * θ * x), ?_, ?_⟩
      · change Real.log (2 * θ * x) =
          (d : ℝ) * sosOneDimMap θ (Real.log (2 * θ * x)) + (c : ℝ) * h_star / (k : ℝ)
        rw [eq9_iff_rayEq hθ k c d h_star]
        have hexp : Real.exp (Real.log (2 * θ * x)) / (2 * θ) = x := by
          rw [Real.exp_log (by positivity)]
          field_simp [ne_of_gt hθ]
        rw [hexp]
        exact hray
      · rw [Real.exp_log (by positivity)]
        field_simp [ne_of_gt hθ]
  rw [hbij, rayEq_ncard_eq hθ (etaParam_pos hθ k c d h_star)]
  by_cases htc : thetaC d ≤ θ
  · simp [htc]
  · simp only [htc, ↓reduceIte]
    push Not at htc
    have hd : 2 ≤ d := two_le_of_lt_thetaC hθ htc
    obtain ⟨hη1_pos, hη_lt⟩ := criticalEta1_lt_criticalEta2 hθ hd htc
    have hη2_pos : 0 < criticalEta2 θ d := lt_trans hη1_pos hη_lt
    have h_eta_lt1 : etaParam θ k c d h_star < criticalEta1 θ d ↔
        criticalC2 θ k d h_star < (c : ℝ) := by
      dsimp only [etaParam, criticalC2]
      have hpos1 : 0 < (2 * θ ^ (d + 1)) / criticalEta1 θ d := by positivity
      constructor
      · intro h
        rw [div_lt_iff₀ (Real.exp_pos _)] at h
        have hlt :
            (2 * θ ^ (d + 1)) / criticalEta1 θ d < Real.exp ((c : ℝ) * h_star / (k : ℝ)) := by
          rw [div_lt_iff₀ hη1_pos]; linarith
        have hlog := (Real.log_lt_log_iff hpos1 (Real.exp_pos _)).mpr hlt
        rw [Real.log_exp, lt_div_iff₀ hk_pos] at hlog
        rw [div_mul_eq_mul_div, div_lt_iff₀ hh]
        linarith
      · intro h
        rw [div_mul_eq_mul_div, div_lt_iff₀ hh] at h
        have hlog :
            Real.log ((2 * θ ^ (d + 1)) / criticalEta1 θ d) < (c : ℝ) * h_star / (k : ℝ) := by
          rw [lt_div_iff₀ hk_pos]; linarith
        have hexp := Real.exp_lt_exp.mpr hlog
        rw [Real.exp_log hpos1, div_lt_iff₀ hη1_pos] at hexp
        rw [div_lt_iff₀ (Real.exp_pos _)]
        linarith
    have h_eta_gt2 : criticalEta2 θ d < etaParam θ k c d h_star ↔
        (c : ℝ) < criticalC1 θ k d h_star := by
      dsimp only [etaParam, criticalC1]
      have hpos2 : 0 < (2 * θ ^ (d + 1)) / criticalEta2 θ d := by positivity
      constructor
      · intro h
        rw [lt_div_iff₀ (Real.exp_pos _)] at h
        have hlt :
            Real.exp ((c : ℝ) * h_star / (k : ℝ)) < (2 * θ ^ (d + 1)) / criticalEta2 θ d := by
          rw [lt_div_iff₀ hη2_pos]; linarith
        have hlog := (Real.log_lt_log_iff (Real.exp_pos _) hpos2).mpr hlt
        rw [Real.log_exp, div_lt_iff₀ hk_pos] at hlog
        rw [div_mul_eq_mul_div, lt_div_iff₀ hh]
        linarith
      · intro h
        rw [div_mul_eq_mul_div, lt_div_iff₀ hh] at h
        have hlog :
            (c : ℝ) * h_star / (k : ℝ) < Real.log ((2 * θ ^ (d + 1)) / criticalEta2 θ d) := by
          rw [div_lt_iff₀ hk_pos]; linarith
        have hexp := Real.exp_lt_exp.mpr hlog
        rw [Real.exp_log hpos2, lt_div_iff₀ hη2_pos] at hexp
        rw [lt_div_iff₀ (Real.exp_pos _)]
        linarith
    have h_eta_eq1 : etaParam θ k c d h_star = criticalEta1 θ d ↔
        (c : ℝ) = criticalC2 θ k d h_star := by
      dsimp only [etaParam, criticalC2]
      have hpos1 : 0 < (2 * θ ^ (d + 1)) / criticalEta1 θ d := by positivity
      constructor
      · intro h
        rw [div_eq_iff (Real.exp_pos _).ne'] at h
        have heq :
            (2 * θ ^ (d + 1)) / criticalEta1 θ d = Real.exp ((c : ℝ) * h_star / (k : ℝ)) := by
          rw [div_eq_iff hη1_pos.ne']; linarith
        have hlog :
            Real.log ((2 * θ ^ (d + 1)) / criticalEta1 θ d) = (c : ℝ) * h_star / (k : ℝ) := by
          rw [heq, Real.log_exp]
        rw [eq_div_iff hk_pos.ne'] at hlog
        rw [div_mul_eq_mul_div, eq_div_iff hh.ne']
        linarith
      · intro h
        rw [div_mul_eq_mul_div, eq_div_iff hh.ne'] at h
        have hlog :
            Real.log ((2 * θ ^ (d + 1)) / criticalEta1 θ d) = (c : ℝ) * h_star / (k : ℝ) := by
          rw [eq_div_iff hk_pos.ne']; linarith
        have hexp := congrArg Real.exp hlog
        rw [Real.exp_log hpos1, div_eq_iff hη1_pos.ne'] at hexp
        rw [div_eq_iff (Real.exp_pos _).ne']
        linarith
    have h_eta_eq2 : etaParam θ k c d h_star = criticalEta2 θ d ↔
        (c : ℝ) = criticalC1 θ k d h_star := by
      dsimp only [etaParam, criticalC1]
      have hpos2 : 0 < (2 * θ ^ (d + 1)) / criticalEta2 θ d := by positivity
      constructor
      · intro h
        rw [div_eq_iff (Real.exp_pos _).ne'] at h
        have heq :
            (2 * θ ^ (d + 1)) / criticalEta2 θ d = Real.exp ((c : ℝ) * h_star / (k : ℝ)) := by
          rw [div_eq_iff hη2_pos.ne']; linarith
        have hlog :
            Real.log ((2 * θ ^ (d + 1)) / criticalEta2 θ d) = (c : ℝ) * h_star / (k : ℝ) := by
          rw [heq, Real.log_exp]
        rw [eq_div_iff hk_pos.ne'] at hlog
        rw [div_mul_eq_mul_div, eq_div_iff hh.ne']
        linarith
      · intro h
        rw [div_mul_eq_mul_div, eq_div_iff hh.ne'] at h
        have hlog :
            Real.log ((2 * θ ^ (d + 1)) / criticalEta2 θ d) = (c : ℝ) * h_star / (k : ℝ) := by
          rw [eq_div_iff hk_pos.ne']; linarith
        have hexp := congrArg Real.exp hlog
        rw [Real.exp_log hpos2, div_eq_iff hη2_pos.ne'] at hexp
        rw [div_eq_iff (Real.exp_pos _).ne']
        linarith
    simp only [h_eta_lt1, h_eta_gt2, h_eta_eq1, h_eta_eq2, or_comm (a := (c : ℝ) < _),
      or_comm (a := (c : ℝ) = criticalC2 _ _ _ _)]

end LemmaOneBoundary

end Papers.arxiv_2310_15824
