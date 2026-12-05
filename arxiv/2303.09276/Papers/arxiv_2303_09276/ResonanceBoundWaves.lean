module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09276.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Forcing of Resonant Free Waves and Bound Waves

Formalization of dimensionless dispersion relations, `N`-wave interaction laws, resonant quartet
and quintet free-wave conditions, and the strict subadditivity / bound-wave non-resonance theorem
from Section 5.3 of Yan Li's *On coupled envelope evolution equations in the Hamiltonian theory of
nonlinear surface gravity waves* (`arXiv:2303.09276v1`), proved under standard Lean axioms.

## Main declarations
- `dimlessSigma`, `dimlessSigma_eq_dispersionOmega`: dimensionless wave frequency
  `σ(e) = √(|e| tanh(k₀ |e| h))` and its relation to `dispersionOmega`.
- `dimlessSigma_L1697_literal`, `erratum_dimlessSigma_L1697_false`: disproof of the literal
  L1697 formula missing `|e_n|` inside the square root.
- `signCoeff`, `nWaveInteraction`, `nWaveInteraction_alpha_beta_invariant`: general `N`-wave
  interaction laws and cancellation of `(α, β)` for `j = 1` quartets, `j = 2` quintets, and
  `j = m` all-plus bound-wave forcings.
- `quartetE1`, `quartetE2`, `e0`, `e_L1755`, `erratum_quartet_L1755_false`,
  `quartet_wavevector_repaired`, `exists_resonant_quartet`, `exists_resonant_quintet`:
  quartet wavevector erratum, repair, and Phillips figure-of-8 resonant existence.
- `tanh_div_strictAntiOn`, `dispersion_div_norm_strictAntiOn`, `dispersion_strictMonoOn`,
  `dispersionOmega_strict_subadditive`, `boundWave_nonresonant`: strict subadditivity of the
  surface gravity wave dispersion relation and proof that `j = m ≥ 2` nonlinear terms only force
  bound waves.
- `nm33_integral_substitution`, `nm33_integral_substitution_at_zero`: cubic-integral variable
  substitution `κ'_n = k_n + α k₀` for the `(3, 3)` nonlinear forcing term.

## Source correspondence
- `production.tex`: `sec:nonLwaves` (L1675–1827),
  `sub:resonance` (L1741–1764), `sub:bound` (L1768–1827).

## Formalization Notes
- L1697 literally writes `σ_n = √(tanh(k₀ |e_n| h))` omitting the factor `|e_n|`; disproved in
  `erratum_dimlessSigma_L1697_false`.
- L1755 literally writes `e₃ = e₄ ≡ (1, 1)` for the quartet condition `e₄ = e₁ + e₂ - e₃`;
  disproved in `erratum_quartet_L1755_false` and repaired with `e₃ = e₄ = (1, 0)` in
  `quartet_wavevector_repaired`.
- L1781 writes `|k₃ + k₀|³ tanh(|k₃ + k₀| h)` without `α` (matching `α = 1`) and L1785 places
  `-2 β ω₀ t` inside `· x`, while L1810 omits the initial-time phase `exp(-3 i β ω₀ t₀)` when
  `t₀ ≠ 0`.
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory
open scoped InnerProductSpace

public section

/-! ### Dimensionless frequency and L1697 erratum -/

/-- Dimensionless linear wave frequency `σ(e) = √(‖e‖ tanh(k₀ ‖e‖ h))`. -/
noncomputable def dimlessSigma (k₀ h : ℝ) (e : Vec2) : ℝ :=
  Real.sqrt (‖e‖ * Real.tanh (k₀ * ‖e‖ * h))

theorem dimlessSigma_def :
    dimlessSigma = fun k₀ h e ↦ Real.sqrt (‖e‖ * Real.tanh (k₀ * ‖e‖ * h)) := by
  funext k₀ h e; unfold dimlessSigma; rfl

@[simp]
theorem dimlessSigma_apply (k₀ h : ℝ) (e : Vec2) :
    dimlessSigma k₀ h e = Real.sqrt (‖e‖ * Real.tanh (k₀ * ‖e‖ * h)) := by
  rw [dimlessSigma_def]

theorem dimlessSigma_nonneg (k₀ h : ℝ) (e : Vec2) : 0 ≤ dimlessSigma k₀ h e := by
  rw [dimlessSigma_apply]
  exact Real.sqrt_nonneg _

/-- Relation `σ(e) = ω(k₀ e, h) / √(g k₀)` for `g > 0`, `k₀ > 0`. -/
theorem dimlessSigma_eq_dispersionOmega {g k₀ h : ℝ} (hg : 0 < g) (hk₀ : 0 < k₀) (e : Vec2) :
    dimlessSigma k₀ h e = dispersionOmega g h (k₀ • e) / Real.sqrt (g * k₀) := by
  rw [dimlessSigma_apply, dispersionOmega_apply]
  have hnorm : ‖k₀ • e‖ = k₀ * ‖e‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk₀.le]
  rw [hnorm]
  have hprod :
      g * (k₀ * ‖e‖) * Real.tanh (k₀ * ‖e‖ * h) =
        (g * k₀) * (‖e‖ * Real.tanh (k₀ * ‖e‖ * h)) := by ring
  rw [hprod, Real.sqrt_mul (mul_nonneg hg.le hk₀.le)]
  have hden : Real.sqrt (g * k₀) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hg hk₀))
  field_simp [hden]

/-- Literal L1697 expression `√(tanh(k₀ ‖e‖ h))` omitting the `‖e‖` factor. -/
noncomputable def dimlessSigma_L1697_literal (k₀ h : ℝ) (e : Vec2) : ℝ :=
  Real.sqrt (Real.tanh (k₀ * ‖e‖ * h))

theorem dimlessSigma_L1697_literal_def :
    dimlessSigma_L1697_literal = fun k₀ h e ↦ Real.sqrt (Real.tanh (k₀ * ‖e‖ * h)) := by
  funext k₀ h e; unfold dimlessSigma_L1697_literal; rfl

@[simp]
theorem dimlessSigma_L1697_literal_apply (k₀ h : ℝ) (e : Vec2) :
    dimlessSigma_L1697_literal k₀ h e = Real.sqrt (Real.tanh (k₀ * ‖e‖ * h)) := by
  rw [dimlessSigma_L1697_literal_def]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma continuous_tanh_real : Continuous Real.tanh := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := by
    ext x; exact Real.tanh_eq_sinh_div_cosh x
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ ne_of_gt (Real.cosh_pos x)

private lemma tanh_two_mul_lt {x : ℝ} (hx : 0 < x) : Real.tanh (2 * x) < 2 * Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, two_mul, Real.sinh_add,
    Real.cosh_add]
  have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hnum :
      Real.sinh x * Real.cosh x + Real.cosh x * Real.sinh x = 2 * Real.sinh x * Real.cosh x := by
    ring
  have hden : Real.cosh x * Real.cosh x < Real.cosh x * Real.cosh x + Real.sinh x * Real.sinh x :=
    lt_add_of_pos_right _ (mul_pos hsinh hsinh)
  rw [hnum]
  calc
    2 * Real.sinh x * Real.cosh x / (Real.cosh x * Real.cosh x + Real.sinh x * Real.sinh x)
        < 2 * Real.sinh x * Real.cosh x / (Real.cosh x * Real.cosh x) :=
          div_lt_div_of_pos_left (by positivity) (mul_pos hcosh hcosh) hden
    _ = 2 * (Real.sinh x / Real.cosh x) := by
          field_simp [ne_of_gt hcosh]

/-- Erratum counterexample for L1697: at `g = k₀ = h = 1` and `e = (2, 0)`, the literal
formula `√(tanh(k₀ |e| h))` differs from `ω(k₀ e, h) / √(g k₀)`. -/
theorem erratum_dimlessSigma_L1697_false :
    dimlessSigma_L1697_literal 1 1 (EuclideanSpace.single 0 (2 : ℝ)) ≠
      dispersionOmega 1 1 ((1 : ℝ) • EuclideanSpace.single 0 (2 : ℝ)) / Real.sqrt (1 * 1) := by
  rw [← dimlessSigma_eq_dispersionOmega one_pos one_pos, dimlessSigma_L1697_literal_apply,
    dimlessSigma_apply]
  have hnorm : ‖(EuclideanSpace.single 0 (2 : ℝ) : Vec2)‖ = 2 := by
    rw [PiLp.norm_single]
    norm_num
  rw [hnorm]
  have ht : 0 < Real.tanh (1 * 2 * 1) := tanh_pos_of_pos (by norm_num)
  have hlt : Real.tanh (1 * 2 * 1) < 2 * Real.tanh (1 * 2 * 1) := by linarith
  exact ne_of_lt (Real.sqrt_lt_sqrt ht.le hlt)

/-! ### N-wave interaction laws (`eq:ww_interac`) and `(α, β)` invariance -/

/-- Sign coefficient `±1` for a Boolean mode sign (`true ↦ +1`, `false ↦ -1`). -/
def signCoeff (b : Bool) : ℝ := if b then 1 else -1

theorem signCoeff_def : signCoeff = fun b ↦ if b then 1 else -1 := by
  funext b; unfold signCoeff; rfl

@[simp]
theorem signCoeff_true : signCoeff true = 1 := by
  rw [signCoeff_def]; rfl

@[simp]
theorem signCoeff_false : signCoeff false = -1 := by
  rw [signCoeff_def]; rfl

/-- The `N`-wave interaction condition (`eq:ww_interac`, L1721–1722) for wavevectors and
frequencies with harmonic index `j`, order `m`, and mode signs `ε : Fin m → Bool`. -/
def nWaveInteraction (e₀ : Vec2) (σ₀ α β : ℝ) (j m : ℕ) (ε : Fin m → Bool)
    (e : Fin m → Vec2) (σ : Fin m → ℝ) (eN : Vec2) (σN : ℝ) : Prop :=
  eN - α • e₀ =
      ((j : ℝ) - 1) • (α • e₀) + ∑ n : Fin m, signCoeff (ε n) • (e n - α • e₀) ∧
    σN - β * σ₀ =
      ((j : ℝ) - 1) * (β * σ₀) + ∑ n : Fin m, signCoeff (ε n) * (σ n - β * σ₀)

theorem nWaveInteraction_def :
    nWaveInteraction = fun (e₀ : Vec2) (σ₀ α β : ℝ) (j m : ℕ) (ε : Fin m → Bool)
        (e : Fin m → Vec2) (σ : Fin m → ℝ) (eN : Vec2) (σN : ℝ) ↦
      eN - α • e₀ =
          ((j : ℝ) - 1) • (α • e₀) + ∑ n : Fin m, signCoeff (ε n) • (e n - α • e₀) ∧
        σN - β * σ₀ =
          ((j : ℝ) - 1) * (β * σ₀) + ∑ n : Fin m, signCoeff (ε n) * (σ n - β * σ₀) := by
  funext e₀ σ₀ α β j m ε e σ eN σN; unfold nWaveInteraction; rfl

@[simp]
theorem nWaveInteraction_iff (e₀ : Vec2) (σ₀ α β : ℝ) (j m : ℕ) (ε : Fin m → Bool)
    (e : Fin m → Vec2) (σ : Fin m → ℝ) (eN : Vec2) (σN : ℝ) :
    nWaveInteraction e₀ σ₀ α β j m ε e σ eN σN ↔
      eN - α • e₀ =
          ((j : ℝ) - 1) • (α • e₀) + ∑ n : Fin m, signCoeff (ε n) • (e n - α • e₀) ∧
        σN - β * σ₀ =
          ((j : ℝ) - 1) * (β * σ₀) + ∑ n : Fin m, signCoeff (ε n) * (σ n - β * σ₀) := by
  rw [nWaveInteraction_def]

/-- Wavevector rearrangement of `eq:ww_interac` isolating the `(α)` dependence. -/
theorem nWaveInteraction_vec_iff (e₀ : Vec2) (α : ℝ) (j m : ℕ) (ε : Fin m → Bool)
    (e : Fin m → Vec2) (eN : Vec2) :
    (eN - α • e₀ =
        ((j : ℝ) - 1) • (α • e₀) + ∑ n : Fin m, signCoeff (ε n) • (e n - α • e₀)) ↔
      eN = ((j : ℝ) - ∑ n : Fin m, signCoeff (ε n)) • (α • e₀) +
        ∑ n : Fin m, signCoeff (ε n) • e n := by
  have hsum :
      ∑ n : Fin m, signCoeff (ε n) • (e n - α • e₀) =
        (∑ n : Fin m, signCoeff (ε n) • e n) -
          (∑ n : Fin m, signCoeff (ε n)) • (α • e₀) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [hsum, sub_eq_iff_eq_add]
  constructor <;> intro h <;> rw [h] <;> simp only [sub_smul, one_smul] <;> abel

/-- Frequency rearrangement of `eq:ww_interac` isolating the `(β)` dependence. -/
theorem nWaveInteraction_freq_iff (σ₀ β : ℝ) (j m : ℕ) (ε : Fin m → Bool)
    (σ : Fin m → ℝ) (σN : ℝ) :
    (σN - β * σ₀ =
        ((j : ℝ) - 1) * (β * σ₀) + ∑ n : Fin m, signCoeff (ε n) * (σ n - β * σ₀)) ↔
      σN = ((j : ℝ) - ∑ n : Fin m, signCoeff (ε n)) * (β * σ₀) +
        ∑ n : Fin m, signCoeff (ε n) * σ n := by
  have hsum :
      ∑ n : Fin m, signCoeff (ε n) * (σ n - β * σ₀) =
        (∑ n : Fin m, signCoeff (ε n) * σ n) -
          (∑ n : Fin m, signCoeff (ε n)) * (β * σ₀) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum, sub_eq_iff_eq_add]
  constructor <;> intro h <;> linarith

/-- General `(α, β)`-invariance of `eq:ww_interac` whenever the signed sum equals `j`. -/
theorem nWaveInteraction_alpha_beta_invariant (e₀ : Vec2) (σ₀ α β : ℝ) (j m : ℕ)
    (ε : Fin m → Bool) (hsum : ∑ n : Fin m, signCoeff (ε n) = (j : ℝ))
    (e : Fin m → Vec2) (σ : Fin m → ℝ) (eN : Vec2) (σN : ℝ) :
    nWaveInteraction e₀ σ₀ α β j m ε e σ eN σN ↔
      eN = ∑ n : Fin m, signCoeff (ε n) • e n ∧
        σN = ∑ n : Fin m, signCoeff (ε n) * σ n := by
  rw [nWaveInteraction_iff, nWaveInteraction_vec_iff, nWaveInteraction_freq_iff, hsum]
  simp

/-- Class I quartet interaction (`m = 3`, `j = 1`, signs `(+, +, -)`): `(α, β)` cancel
identically, yielding `e_N = e₁ + e₂ - e₃` and `σ_N = σ₁ + σ₂ - σ₃`. -/
theorem nWaveInteraction_quartet_classI (e₀ : Vec2) (σ₀ α β : ℝ)
    (e : Fin 3 → Vec2) (σ : Fin 3 → ℝ) (eN : Vec2) (σN : ℝ) :
    nWaveInteraction e₀ σ₀ α β 1 3 ![true, true, false] e σ eN σN ↔
      eN = e 0 + e 1 - e 2 ∧ σN = σ 0 + σ 1 - σ 2 := by
  have hsum : ∑ n : Fin 3, signCoeff (![true, true, false] n) = ((1 : ℕ) : ℝ) := by
    simp [Fin.sum_univ_three]
  rw [nWaveInteraction_alpha_beta_invariant e₀ σ₀ α β 1 3 ![true, true, false] hsum]
  simp [Fin.sum_univ_three, sub_eq_add_neg, add_assoc]

/-- Class II quintet interaction (`m = 4`, `j = 2`, signs `(+, +, +, -)`): `(α, β)` cancel
identically, yielding `e_N = e₁ + e₂ + e₃ - e₄` and `σ_N = σ₁ + σ₂ + σ₃ - σ₄` (`eq:res_quin`). -/
theorem nWaveInteraction_quintet_classII (e₀ : Vec2) (σ₀ α β : ℝ)
    (e : Fin 4 → Vec2) (σ : Fin 4 → ℝ) (eN : Vec2) (σN : ℝ) :
    nWaveInteraction e₀ σ₀ α β 2 4 ![true, true, true, false] e σ eN σN ↔
      eN = e 0 + e 1 + e 2 - e 3 ∧ σN = σ 0 + σ 1 + σ 2 - σ 3 := by
  have hsum : ∑ n : Fin 4, signCoeff (![true, true, true, false] n) = ((2 : ℕ) : ℝ) := by
    simp [Fin.sum_univ_four]
    norm_num
  rw [nWaveInteraction_alpha_beta_invariant e₀ σ₀ α β 2 4 ![true, true, true, false] hsum]
  simp [Fin.sum_univ_four, sub_eq_add_neg, add_assoc]

/-- Bound-wave harmonic interaction (`j = m`, all `+` signs): `(α, β)` cancel identically,
yielding `e_N = ∑ n, e_n` and `σ_N = ∑ n, σ_n`. -/
theorem nWaveInteraction_allPlus (e₀ : Vec2) (σ₀ α β : ℝ) (m : ℕ)
    (e : Fin m → Vec2) (σ : Fin m → ℝ) (eN : Vec2) (σN : ℝ) :
    nWaveInteraction e₀ σ₀ α β m m (fun _ ↦ true) e σ eN σN ↔
      eN = ∑ n : Fin m, e n ∧ σN = ∑ n : Fin m, σ n := by
  have hsum : ∑ _n : Fin m, signCoeff true = (m : ℝ) := by simp
  rw [nWaveInteraction_alpha_beta_invariant e₀ σ₀ α β m m (fun _ ↦ true) hsum]
  simp

/-! ### Quartet and quintet resonance (`sub:resonance`, L1741–1764) -/

/-- Dimensionless carrier wavevector `e₀ = (1, 0)`. -/
def e0 : Vec2 := WithLp.toLp 2 ![1, 0]

theorem e0_def : e0 = WithLp.toLp 2 ![1, 0] := by unfold e0; rfl

@[simp]
theorem e0_apply (i : Fin 2) : e0 i = ![1, 0] i := by
  rw [e0_def, PiLp.toLp_apply]

theorem norm_e0 : ‖e0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem dimlessSigma_e0 (k₀ h : ℝ) : dimlessSigma k₀ h e0 = Real.sqrt (Real.tanh (k₀ * h)) := by
  rw [dimlessSigma_apply, norm_e0, one_mul, mul_one]

/-- Literal L1755 vector `(1, 1)` used erroneously for `e₃ = e₄`. -/
def e_L1755 : Vec2 := WithLp.toLp 2 ![1, 1]

theorem e_L1755_def : e_L1755 = WithLp.toLp 2 ![1, 1] := by unfold e_L1755; rfl

@[simp]
theorem e_L1755_apply (i : Fin 2) : e_L1755 i = ![1, 1] i := by
  rw [e_L1755_def, PiLp.toLp_apply]

/-- Phillips quartet first wavevector `e₁ = (1 + p, q)`. -/
def quartetE1 (p q : ℝ) : Vec2 := WithLp.toLp 2 ![1 + p, q]

theorem quartetE1_def : quartetE1 = fun p q ↦ WithLp.toLp 2 ![1 + p, q] := by
  funext p q; unfold quartetE1; rfl

@[simp]
theorem quartetE1_apply (p q : ℝ) (i : Fin 2) : quartetE1 p q i = ![1 + p, q] i := by
  rw [quartetE1_def, PiLp.toLp_apply]

/-- Phillips quartet second wavevector `e₂ = (|1 - p|, -q)`. -/
def quartetE2 (p q : ℝ) : Vec2 := WithLp.toLp 2 ![|1 - p|, -q]

theorem quartetE2_def : quartetE2 = fun p q ↦ WithLp.toLp 2 ![|1 - p|, -q] := by
  funext p q; unfold quartetE2; rfl

@[simp]
theorem quartetE2_apply (p q : ℝ) (i : Fin 2) : quartetE2 p q i = ![|1 - p|, -q] i := by
  rw [quartetE2_def, PiLp.toLp_apply]

/-- Erratum counterexample for L1755: with `e₃ = e₄ = (1, 1)`, the second coordinate of
`e₁ + e₂ - e₃` is `-1 ≠ 1`, so `e₁ + e₂ - e₃ ≠ e₄` for all `p, q : ℝ`. -/
theorem erratum_quartet_L1755_false (p q : ℝ) :
    quartetE1 p q + quartetE2 p q - e_L1755 ≠ e_L1755 := by
  intro h
  have h1 := congrArg (fun v : Vec2 ↦ v 1) h
  simp at h1
  linarith

/-- Repaired quartet wavevector identity (`e₃ = e₄ = e₀ = (1, 0)`): for any `p ≤ 1` and `q : ℝ`,
`e₁ + e₂ - e₀ = e₀`. -/
theorem quartet_wavevector_repaired {p : ℝ} (hp : p ≤ 1) (q : ℝ) :
    quartetE1 p q + quartetE2 p q - e0 = e0 := by
  ext i
  fin_cases i
  · simp [abs_of_nonneg (sub_nonneg.mpr hp)]
  · simp

/-! ### Monotonicity, derivative concavity of `√(u tanh u)`, and bound-wave calculus -/

private lemma two_mul_lt_sinh_two_mul {x : ℝ} (hx : 0 < x) : 2 * x < Real.sinh (2 * x) := by
  by_contra h
  have hle : Real.sinh (2 * x) ≤ 2 * x := not_lt.mp h
  have hnonpos : 2 * x ≤ 0 := Real.sinh_le_self_iff.mp hle
  linarith

private lemma hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (ne_of_gt (Real.cosh_pos x))
  have hfun : (Real.sinh / Real.cosh) = Real.tanh := by
    ext y; exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hfun] at h
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have hsq := Real.cosh_sq_sub_sinh_sq x
    linarith
  rwa [hnum] at h

/-- For `h > 0`, `r ↦ tanh(r h) / r` is strictly decreasing on `(0, ∞)`. -/
theorem tanh_div_strictAntiOn {h : ℝ} (hh : 0 < h) :
    StrictAntiOn (fun r : ℝ ↦ Real.tanh (r * h) / r) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro r hr
    exact ((continuous_tanh_real.comp (continuous_id.mul continuous_const)).continuousAt.div
      continuousAt_id (ne_of_gt (Set.mem_Ioi.mp hr))).continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    have hrpos : 0 < r := Set.mem_Ioi.mp hr
    have htan : HasDerivAt (fun t : ℝ ↦ Real.tanh (t * h)) (1 / Real.cosh (r * h) ^ 2 * h) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * h) h r := by
        simpa using (hasDerivAt_id r).mul_const h
      exact (hasDerivAt_tanh_real (r * h)).comp r hlin
    have hdiv := htan.div (hasDerivAt_id r) (ne_of_gt hrpos)
    have hfun : ((fun t : ℝ ↦ Real.tanh (t * h)) / id) = fun t ↦ Real.tanh (t * h) / t := rfl
    rw [hfun] at hdiv
    rw [hdiv.deriv]
    have hcosh : 0 < Real.cosh (r * h) := Real.cosh_pos _
    have hsinh2 : Real.sinh (2 * (r * h)) = 2 * Real.sinh (r * h) * Real.cosh (r * h) := by
      have hs := Real.sinh_add (r * h) (r * h)
      rw [two_mul]
      linarith
    have hlt : 2 * (r * h) < Real.sinh (2 * (r * h)) :=
      two_mul_lt_sinh_two_mul (mul_pos hrpos hh)
    have hnum_neg : 1 / Real.cosh (r * h) ^ 2 * h * r - Real.tanh (r * h) * 1 < 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hrewrite :
          1 / Real.cosh (r * h) ^ 2 * h * r - Real.sinh (r * h) / Real.cosh (r * h) * 1 =
            (2 * (r * h) - Real.sinh (2 * (r * h))) / (2 * Real.cosh (r * h) ^ 2) := by
        rw [hsinh2]
        field_simp [ne_of_gt hcosh]
      rw [hrewrite]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (by positivity)
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hrpos)

/-- For `g > 0, h > 0`, `r ↦ √(g r tanh(r h)) / r` is strictly decreasing on `(0, ∞)`. -/
theorem dispersion_div_norm_strictAntiOn {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    StrictAntiOn (fun r : ℝ ↦ Real.sqrt (g * r * Real.tanh (r * h)) / r) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : 0 < r₁ := Set.mem_Ioi.mp hr₁
  have h2 : 0 < r₂ := Set.mem_Ioi.mp hr₂
  have hanti := tanh_div_strictAntiOn hh hr₁ hr₂ hlt
  have hmul : g * (Real.tanh (r₂ * h) / r₂) < g * (Real.tanh (r₁ * h) / r₁) :=
    mul_lt_mul_of_pos_left hanti hg
  have hnonneg : 0 ≤ g * (Real.tanh (r₂ * h) / r₂) := by
    have ht : 0 ≤ Real.tanh (r₂ * h) := (tanh_pos_of_pos (mul_pos h2 hh)).le
    positivity
  have hsqrt := Real.sqrt_lt_sqrt hnonneg hmul
  have hrewrite : ∀ r : ℝ, 0 < r →
      Real.sqrt (g * r * Real.tanh (r * h)) / r = Real.sqrt (g * (Real.tanh (r * h) / r)) := by
    intro r hr
    have hsq : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr.le
    calc
      Real.sqrt (g * r * Real.tanh (r * h)) / r
          = Real.sqrt (g * r * Real.tanh (r * h)) / Real.sqrt (r ^ 2) := by rw [hsq]
      _ = Real.sqrt ((g * r * Real.tanh (r * h)) / r ^ 2) := by
          rw [← Real.sqrt_div (by
            have ht : 0 ≤ Real.tanh (r * h) := (tanh_pos_of_pos (mul_pos hr hh)).le
            positivity)]
      _ = Real.sqrt (g * (Real.tanh (r * h) / r)) := by
          congr 1
          field_simp [ne_of_gt hr]
  dsimp only
  rw [hrewrite r₂ h2, hrewrite r₁ h1]
  exact hsqrt

/-- For `g > 0, h > 0`, `r ↦ √(g r tanh(r h))` is strictly increasing on `[0, ∞)`. -/
theorem dispersion_strictMonoOn {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    StrictMonoOn (fun r : ℝ ↦ Real.sqrt (g * r * Real.tanh (r * h))) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : 0 ≤ r₁ := Set.mem_Ici.mp hr₁
  have h2 : 0 < r₂ := lt_of_le_of_lt h1 hlt
  have ht1 : 0 ≤ Real.tanh (r₁ * h) := by
    rcases eq_or_lt_of_le h1 with rfl | h1pos
    · simp
    · exact (tanh_pos_of_pos (mul_pos h1pos hh)).le
  have ht_lt : Real.tanh (r₁ * h) < Real.tanh (r₂ * h) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    have hdiff :
        Real.sinh (r₂ * h) / Real.cosh (r₂ * h) - Real.sinh (r₁ * h) / Real.cosh (r₁ * h) =
          Real.sinh (r₂ * h - r₁ * h) / (Real.cosh (r₂ * h) * Real.cosh (r₁ * h)) := by
      rw [Real.sinh_sub]
      field_simp [ne_of_gt (Real.cosh_pos _), ne_of_gt (Real.cosh_pos _)]
    rw [← sub_pos, hdiff]
    exact div_pos (Real.sinh_pos_iff.mpr (by nlinarith))
      (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
  have hnonneg : 0 ≤ g * r₁ * Real.tanh (r₁ * h) := by positivity
  have hprod_lt : g * r₁ * Real.tanh (r₁ * h) < g * r₂ * Real.tanh (r₂ * h) := by
    rcases eq_or_lt_of_le h1 with rfl | h1pos
    · simp only [mul_zero, zero_mul]
      exact mul_pos (mul_pos hg h2) (tanh_pos_of_pos (mul_pos h2 hh))
    · have hgr : g * r₁ < g * r₂ := mul_lt_mul_of_pos_left hlt hg
      exact mul_lt_mul hgr ht_lt.le (tanh_pos_of_pos (mul_pos h1pos hh)) (mul_pos hg h2).le
  exact Real.sqrt_lt_sqrt hnonneg hprod_lt

private noncomputable def unitDispersion (u : ℝ) : ℝ :=
  Real.sqrt (u * Real.tanh u)

private noncomputable def unitDispersionDeriv (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.sqrt (Real.tanh u / u) + Real.sqrt (u / (Real.sinh u * Real.cosh u ^ 3)))

private lemma hasDerivAt_unitDispersion {u : ℝ} (hu : 0 < u) :
    HasDerivAt unitDispersion (unitDispersionDeriv u) u := by
  have htan :
      HasDerivAt (fun t ↦ t * Real.tanh t) (1 * Real.tanh u + u * (1 / Real.cosh u ^ 2)) u :=
    (hasDerivAt_id u).mul (hasDerivAt_tanh_real u)
  have hpos : 0 < u * Real.tanh u := mul_pos hu (tanh_pos_of_pos hu)
  have hsqrt :
      HasDerivAt unitDispersion
        ((1 * Real.tanh u + u * (1 / Real.cosh u ^ 2)) / (2 * Real.sqrt (u * Real.tanh u))) u :=
    HasDerivAt.sqrt htan (ne_of_gt hpos)
  have heq :
      (1 * Real.tanh u + u * (1 / Real.cosh u ^ 2)) / (2 * Real.sqrt (u * Real.tanh u)) =
        unitDispersionDeriv u := by
    have hcosh : 0 < Real.cosh u := Real.cosh_pos u
    have hsinh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    have ht : 0 < Real.tanh u := tanh_pos_of_pos hu
    have hterm1 :
        Real.tanh u / (2 * Real.sqrt (u * Real.tanh u)) =
          (1 / 2 : ℝ) * Real.sqrt (Real.tanh u / u) := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, mul_pow, mul_pow,
        Real.sq_sqrt hpos.le, Real.sq_sqrt (div_nonneg ht.le hu.le)]
      field_simp [ne_of_gt hu, ne_of_gt ht]
    have hterm2 :
        (u * (1 / Real.cosh u ^ 2)) / (2 * Real.sqrt (u * Real.tanh u)) =
          (1 / 2 : ℝ) * Real.sqrt (u / (Real.sinh u * Real.cosh u ^ 3)) := by
      have hrhs :
          Real.sqrt (u / (Real.sinh u * Real.cosh u ^ 3)) =
            u / (Real.cosh u ^ 2 * Real.sqrt (u * Real.tanh u)) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        have hpos_rhs : 0 ≤ u / (Real.cosh u ^ 2 * Real.sqrt (u * (Real.sinh u / Real.cosh u))) :=
          by positivity
        rw [← Real.sqrt_sq hpos_rhs]
        congr 1
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hcosh, ne_of_gt hsinh, ne_of_gt hu]
      rw [hrhs]
      field_simp [ne_of_gt hcosh]
    unfold unitDispersionDeriv
    rw [one_mul, add_div, hterm1, hterm2]
    ring
  rwa [heq] at hsqrt

private lemma sinh_div_strictMonoOn :
    StrictMonoOn (fun u : ℝ ↦ Real.sinh u / u) (Set.Ioi 0) := by
  have haux : StrictMonoOn (fun u : ℝ ↦ u * Real.cosh u - Real.sinh u) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) ?_ ?_
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · intro u hu
      rw [interior_Ici] at hu
      have hpos : 0 < u := Set.mem_Ioi.mp hu
      have h1 := (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
      have h2 := Real.hasDerivAt_sinh u
      have hd : HasDerivAt (fun t ↦ t * Real.cosh t - Real.sinh t) (u * Real.sinh u) u := by
        have hsub := h1.sub h2
        have hfun : (id * Real.cosh - Real.sinh) = fun t ↦ t * Real.cosh t - Real.sinh t := rfl
        have hval : 1 * Real.cosh u + id u * Real.sinh u - Real.cosh u = u * Real.sinh u := by
          dsimp; ring
        rwa [hfun, hval] at hsub
      rw [hd.deriv]
      exact mul_pos hpos (Real.sinh_pos_iff.mpr hpos)
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro u hu
    exact (Real.continuous_sinh.continuousAt.div continuousAt_id
      (ne_of_gt (Set.mem_Ioi.mp hu))).continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hpos : 0 < u := Set.mem_Ioi.mp hu
    have hd := (Real.hasDerivAt_sinh u).div (hasDerivAt_id u) (ne_of_gt hpos)
    have hfun : (Real.sinh / id) = fun t : ℝ ↦ Real.sinh t / t := rfl
    rw [hfun] at hd
    rw [hd.deriv]
    have hnum : 0 < Real.cosh u * u - Real.sinh u * 1 := by
      have hgt := haux (Set.mem_Ici.mpr le_rfl) (le_of_lt hpos) hpos
      simp only [zero_mul, Real.sinh_zero, sub_zero] at hgt
      linarith
    exact div_pos hnum (sq_pos_of_pos hpos)

private lemma unitDispersionDeriv_strictAntiOn :
    StrictAntiOn unitDispersionDeriv (Set.Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have h1 : 0 < u₁ := Set.mem_Ioi.mp hu₁
  have h2 : 0 < u₂ := Set.mem_Ioi.mp hu₂
  have ht1 : Real.sqrt (Real.tanh u₂ / u₂) < Real.sqrt (Real.tanh u₁ / u₁) := by
    have hanti := tanh_div_strictAntiOn one_pos hu₁ hu₂ hlt
    simp only [mul_one] at hanti
    exact Real.sqrt_lt_sqrt (div_nonneg (tanh_pos_of_pos h2).le h2.le) hanti
  have hs_inc : Real.sinh u₁ / u₁ < Real.sinh u₂ / u₂ := sinh_div_strictMonoOn hu₁ hu₂ hlt
  have hu_dec : u₂ / Real.sinh u₂ < u₁ / Real.sinh u₁ := by
    have hinv := inv_strictAnti₀ (div_pos (Real.sinh_pos_iff.mpr h1) h1) hs_inc
    simpa only [inv_div] using hinv
  have hc_inc : Real.cosh u₁ < Real.cosh u₂ := Real.cosh_strictMonoOn h1.le h2.le hlt
  have hc3_inc : Real.cosh u₁ ^ 3 < Real.cosh u₂ ^ 3 :=
    pow_lt_pow_left₀ hc_inc (Real.cosh_pos u₁).le (by norm_num)
  have hc3_dec : (Real.cosh u₂ ^ 3)⁻¹ < (Real.cosh u₁ ^ 3)⁻¹ :=
    inv_strictAnti₀ (pow_pos (Real.cosh_pos u₁) 3) hc3_inc
  have hprod :
      u₂ / (Real.sinh u₂ * Real.cosh u₂ ^ 3) < u₁ / (Real.sinh u₁ * Real.cosh u₁ ^ 3) := by
    have hrewrite :
        ∀ u, u / (Real.sinh u * Real.cosh u ^ 3) = (u / Real.sinh u) * (Real.cosh u ^ 3)⁻¹ := by
      intro u; ring
    rw [hrewrite u₂, hrewrite u₁]
    exact mul_lt_mul' hu_dec.le hc3_dec (by positivity) (div_pos h1 (Real.sinh_pos_iff.mpr h1))
  have ht2 :
      Real.sqrt (u₂ / (Real.sinh u₂ * Real.cosh u₂ ^ 3)) <
        Real.sqrt (u₁ / (Real.sinh u₁ * Real.cosh u₁ ^ 3)) :=
    Real.sqrt_lt_sqrt (by positivity) hprod
  unfold unitDispersionDeriv
  linarith

private lemma unitDispersion_strictConcave_midpoint {c p : ℝ} (hc : 0 < c)
    (hp : p ∈ Set.Ioc 0 1) :
    unitDispersion (c * (1 + p)) + unitDispersion (c * (1 - p)) < 2 * unitDispersion c := by
  rcases hp with ⟨hp0, hp1⟩
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · have hzero : unitDispersion (c * (1 - 1)) = 0 := by simp [unitDispersion]
    rw [hzero, add_zero]
    unfold unitDispersion
    have h2 : c * (1 + 1) = 2 * c := by ring
    rw [h2]
    have hth2 : Real.tanh (2 * c) < 2 * Real.tanh c := tanh_two_mul_lt hc
    have hsq_lt : (2 * c) * Real.tanh (2 * c) < 4 * (c * Real.tanh c) := by nlinarith
    have hnn : 0 ≤ 2 * c * Real.tanh (2 * c) :=
      mul_nonneg (by positivity) (tanh_pos_of_pos (by positivity)).le
    have hsqrt_lt := Real.sqrt_lt_sqrt hnn hsq_lt
    have hfour : Real.sqrt (4 * (c * Real.tanh c)) = 2 * Real.sqrt (c * Real.tanh c) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rwa [hfour] at hsqrt_lt
  · have ha : 0 < c * (1 - p) := mul_pos hc (sub_pos.mpr hp_lt)
    have hlt1 : c * (1 - p) < c := by nlinarith
    have hlt2 : c < c * (1 + p) := by nlinarith
    have hcont : Continuous unitDispersion :=
      (continuous_id.mul continuous_tanh_real).sqrt
    obtain ⟨u₁, hu₁, hslope1⟩ := exists_hasDerivAt_eq_slope unitDispersion unitDispersionDeriv
      hlt1 hcont.continuousOn (fun u hu ↦ hasDerivAt_unitDispersion (lt_of_lt_of_le ha hu.1.le))
    obtain ⟨u₂, hu₂, hslope2⟩ := exists_hasDerivAt_eq_slope unitDispersion unitDispersionDeriv
      hlt2 hcont.continuousOn (fun u hu ↦ hasDerivAt_unitDispersion (lt_trans hc hu.1))
    have hu₁_pos : 0 < u₁ := lt_trans ha hu₁.1
    have hu₂_pos : 0 < u₂ := lt_trans hc hu₂.1
    have hu₁₂ : u₁ < u₂ := lt_trans hu₁.2 hu₂.1
    have hd_lt : unitDispersionDeriv u₂ < unitDispersionDeriv u₁ :=
      unitDispersionDeriv_strictAntiOn hu₁_pos hu₂_pos hu₁₂
    rw [hslope1, hslope2] at hd_lt
    have hstep1 : c - c * (1 - p) = c * p := by ring
    have hstep2 : c * (1 + p) - c = c * p := by ring
    rw [hstep1, hstep2] at hd_lt
    have hcp : 0 < c * p := mul_pos hc hp0
    have hnum := (div_lt_div_iff_of_pos_right hcp).mp hd_lt
    linarith

/-- Phillips (1960) figure-of-8 resonant quartet existence (`eq:res_quart`, L1751–1755): for any
`k₀ > 0`, `h > 0`, and `p ∈ (0, 1]`, there exists `q > 0` such that
`σ(e₁) + σ(e₂) = 2 σ(e₀)` (where `e₁ = (1 + p, q)`, `e₂ = (|1 - p|, -q)`, `e₀ = (1, 0)`). -/
theorem exists_resonant_quartet {k₀ h p : ℝ} (hk₀ : 0 < k₀) (hh : 0 < h)
    (hp : p ∈ Set.Ioc 0 1) :
    ∃ q > 0, dimlessSigma k₀ h (quartetE1 p q) + dimlessSigma k₀ h (quartetE2 p q) =
      2 * dimlessSigma k₀ h e0 := by
  let f : ℝ → ℝ := fun q ↦
    dimlessSigma k₀ h (quartetE1 p q) + dimlessSigma k₀ h (quartetE2 p q)
  have hsig : Continuous (dimlessSigma k₀ h) := by
    rw [dimlessSigma_def]
    exact (continuous_norm.mul
      (continuous_tanh_real.comp
        ((continuous_const.mul continuous_norm).mul continuous_const))).sqrt
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun q : ℝ ↦ quartetE1 p q) := by
      have hfun : (fun q : ℝ ↦ quartetE1 p q) = fun q ↦ WithLp.toLp 2 ![1 + p, q] := by
        ext q i; simp
      rw [hfun]
      refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_id
    have h2 : Continuous (fun q : ℝ ↦ quartetE2 p q) := by
      have hfun : (fun q : ℝ ↦ quartetE2 p q) = fun q ↦ WithLp.toLp 2 ![|1 - p|, -q] := by
        ext q i; simp
      rw [hfun]
      refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_neg
    exact (hsig.comp h1).add (hsig.comp h2)
  have hc : 0 < k₀ * h := mul_pos hk₀ hh
  have hf0_lt : f 0 < 2 * dimlessSigma k₀ h e0 := by
    have hn1 : ‖quartetE1 p 0‖ = 1 + p := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith [hp.1]), EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hn2 : ‖quartetE2 p 0‖ = 1 - p := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr hp.2), EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, abs_of_nonneg (sub_nonneg.mpr hp.2)]
    have hs_scale : ∀ r : ℝ,
        Real.sqrt (r * Real.tanh (k₀ * r * h)) =
          unitDispersion ((k₀ * h) * r) / Real.sqrt (k₀ * h) := by
      intro r
      unfold unitDispersion
      have harg : (k₀ * h) * r = k₀ * r * h := by ring
      rw [harg]
      have hmul : (k₀ * r * h) * Real.tanh (k₀ * r * h) =
          (k₀ * h) * (r * Real.tanh (k₀ * r * h)) := by ring
      rw [hmul, Real.sqrt_mul hc.le]
      have hden : Real.sqrt (k₀ * h) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
      field_simp [hden]
    have hconc := unitDispersion_strictConcave_midpoint hc hp
    have hdiv := div_lt_div_of_pos_right hconc (Real.sqrt_pos.mpr hc)
    have hrhs : 2 * unitDispersion (k₀ * h) / Real.sqrt (k₀ * h) =
        2 * dimlessSigma k₀ h e0 := by
      rw [dimlessSigma_e0]
      have hs1 := hs_scale 1
      simp only [one_mul, mul_one] at hs1
      rw [mul_div_assoc, ← hs1]
    have hlhs : f 0 =
        (unitDispersion ((k₀ * h) * (1 + p)) + unitDispersion ((k₀ * h) * (1 - p))) /
          Real.sqrt (k₀ * h) := by
      dsimp [f]
      rw [dimlessSigma_apply, dimlessSigma_apply, hn1, hn2, hs_scale (1 + p), hs_scale (1 - p),
        add_div]
    rw [← hlhs, hrhs] at hdiv
    exact hdiv
  have hf4_ge : 2 * dimlessSigma k₀ h e0 ≤ f 4 := by
    have hn1_sq : (4 : ℝ) ^ 2 ≤ ‖quartetE1 p 4‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      nlinarith [sq_nonneg (1 + p)]
    have hn1 : 4 ≤ ‖quartetE1 p 4‖ := by
      nlinarith [norm_nonneg (quartetE1 p 4)]
    have hth : Real.tanh (k₀ * h) ≤ Real.tanh (k₀ * ‖quartetE1 p 4‖ * h) := by
      have harg : k₀ * h ≤ k₀ * ‖quartetE1 p 4‖ * h := by nlinarith
      rcases eq_or_lt_of_le harg with heq | hlt
      · rw [heq]
      · rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, ← sub_nonneg]
        have hdiff :
            Real.sinh (k₀ * ‖quartetE1 p 4‖ * h) / Real.cosh (k₀ * ‖quartetE1 p 4‖ * h) -
              Real.sinh (k₀ * h) / Real.cosh (k₀ * h) =
                Real.sinh (k₀ * ‖quartetE1 p 4‖ * h - k₀ * h) /
                  (Real.cosh (k₀ * ‖quartetE1 p 4‖ * h) * Real.cosh (k₀ * h)) := by
          rw [Real.sinh_sub]
          field_simp [ne_of_gt (Real.cosh_pos _), ne_of_gt (Real.cosh_pos _)]
        rw [hdiff]
        exact (div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr hlt))
          (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))).le
    have h4mul :
        4 * Real.tanh (k₀ * h) ≤ ‖quartetE1 p 4‖ * Real.tanh (k₀ * ‖quartetE1 p 4‖ * h) :=
      mul_le_mul hn1 hth (tanh_pos_of_pos hc).le (norm_nonneg _)
    have hs1 : 2 * dimlessSigma k₀ h e0 ≤ dimlessSigma k₀ h (quartetE1 p 4) := by
      rw [dimlessSigma_e0, dimlessSigma_apply]
      have hfour : 2 * Real.sqrt (Real.tanh (k₀ * h)) = Real.sqrt (4 * Real.tanh (k₀ * h)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hfour]
      exact Real.sqrt_le_sqrt h4mul
    have hs2 : 0 ≤ dimlessSigma k₀ h (quartetE2 p 4) := dimlessSigma_nonneg k₀ h _
    dsimp [f]
    linarith
  have hmem : 2 * dimlessSigma k₀ h e0 ∈ Set.Icc (f 0) (f 4) := ⟨hf0_lt.le, hf4_ge⟩
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4) hf_cont.continuousOn hmem
  have hq_ne : q ≠ 0 := by
    rintro rfl
    linarith
  exact ⟨q, lt_of_le_of_ne hq_mem.1 (Ne.symm hq_ne), hq_eq⟩

/-- Full repaired quartet resonance system (`eq:res_quart`, L1751–1755) together with positive
half-plane condition `e_n · e₀ > 0` for `p ∈ (0, 1)`. -/
theorem resonant_quartet_satisfies_res_quart {k₀ h p : ℝ} (hk₀ : 0 < k₀) (hh : 0 < h)
    (hp : p ∈ Set.Ioo 0 1) :
    ∃ q > 0,
      0 < ⟪quartetE1 p q, e0⟫_ℝ ∧
        0 < ⟪quartetE2 p q, e0⟫_ℝ ∧
        quartetE1 p q + quartetE2 p q - e0 = e0 ∧
        dimlessSigma k₀ h e0 =
          dimlessSigma k₀ h (quartetE1 p q) + dimlessSigma k₀ h (quartetE2 p q) -
            dimlessSigma k₀ h e0 := by
  obtain ⟨q, hq_pos, hq_eq⟩ := exists_resonant_quartet hk₀ hh ⟨hp.1, hp.2.le⟩
  refine ⟨q, hq_pos, ?_, ?_, quartet_wavevector_repaired hp.2.le q, by linarith⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_two]
    linarith [hp.1]
  · simpa [PiLp.inner_apply, Fin.sum_univ_two, abs_of_pos (sub_pos.mpr hp.2)] using hp.2

/-- Existence of a non-trivial class II resonant quintet (`eq:res_quin`, L1758–1763) in the
positive half-plane `e_n · e₀ > 0` with `e₅ = e₀ = (1, 0)` and `σ₅ = σ₀`. -/
theorem exists_resonant_quintet {k₀ h : ℝ} (hk₀ : 0 < k₀) (hh : 0 < h) :
    ∃ e : Fin 4 → Vec2,
      (∀ i, 0 < ⟪e i, e0⟫_ℝ) ∧
        e 0 + e 1 + e 2 - e 3 = e0 ∧
        dimlessSigma k₀ h (e 0) + dimlessSigma k₀ h (e 1) +
            dimlessSigma k₀ h (e 2) - dimlessSigma k₀ h (e 3) =
          dimlessSigma k₀ h e0 := by
  let vec : ℝ → Fin 4 → Vec2 := fun t i ↦ match i with
    | 0 => t • e0
    | 1 => t • e0
    | 2 => (2 - 2 * t) • e0
    | 3 => e0
  let F : ℝ → ℝ := fun t ↦
    2 * dimlessSigma k₀ h (t • e0) + dimlessSigma k₀ h ((2 - 2 * t) • e0)
  have hF_cont : Continuous F := by
    have hsig : Continuous (dimlessSigma k₀ h) := by
      rw [dimlessSigma_def]
      exact (continuous_norm.mul
        (continuous_tanh_real.comp
          ((continuous_const.mul continuous_norm).mul continuous_const))).sqrt
    exact (continuous_const.mul (hsig.comp (continuous_id.smul continuous_const))).add
      (hsig.comp
        ((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const))
  have hc : 0 < k₀ * h := mul_pos hk₀ hh
  have hnorm_smul : ∀ {c : ℝ}, 0 ≤ c → ‖c • e0‖ = c := fun hc0 ↦ by
    rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg hc0]
  have hF0_lt : F 0 < 2 * dimlessSigma k₀ h e0 := by
    dsimp [F]
    rw [zero_smul, dimlessSigma_apply, norm_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
    have h2 : (2 - (0 : ℝ)) • e0 = (2 : ℝ) • e0 := by norm_num
    rw [h2, dimlessSigma_apply, hnorm_smul (by norm_num), dimlessSigma_e0]
    have hth2 : Real.tanh (k₀ * 2 * h) < 2 * Real.tanh (k₀ * h) := by
      have harg : k₀ * 2 * h = 2 * (k₀ * h) := by ring
      rw [harg]
      exact tanh_two_mul_lt hc
    have hsq_lt : 2 * Real.tanh (k₀ * 2 * h) < 4 * Real.tanh (k₀ * h) := by linarith
    have hnn : 0 ≤ 2 * Real.tanh (k₀ * 2 * h) :=
      mul_nonneg (by norm_num) (tanh_pos_of_pos (by positivity)).le
    have hsqrt_lt := Real.sqrt_lt_sqrt hnn hsq_lt
    have hfour : Real.sqrt (4 * Real.tanh (k₀ * h)) = 2 * Real.sqrt (Real.tanh (k₀ * h)) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rwa [hfour] at hsqrt_lt
  have hFhalf_gt : 2 * dimlessSigma k₀ h e0 < F (1 / 2) := by
    dsimp [F]
    have h2 : (2 - 2 * (1 / 2 : ℝ)) • e0 = e0 := by norm_num
    rw [h2]
    have hsub : dimlessSigma k₀ h e0 < 2 * dimlessSigma k₀ h ((1 / 2 : ℝ) • e0) := by
      have h0 := dispersion_div_norm_strictAntiOn one_pos hc
        (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
        (Set.mem_Ioi.mpr one_pos) (by norm_num)
      have hrew : Real.sqrt (1 * (1 / 2) * Real.tanh (1 / 2 * (k₀ * h))) / (1 / 2) =
          2 * dimlessSigma k₀ h ((1 / 2 : ℝ) • e0) := by
        rw [dimlessSigma_apply, hnorm_smul (by norm_num)]
        have harg : k₀ * (1 / 2) * h = 1 / 2 * (k₀ * h) := by ring
        rw [harg, one_mul]
        ring
      have hrew1 : Real.sqrt (1 * 1 * Real.tanh (1 * (k₀ * h))) / 1 = dimlessSigma k₀ h e0 := by
        rw [dimlessSigma_e0, one_mul, one_mul, one_mul, div_one]
      dsimp only at h0
      rw [hrew, hrew1] at h0
      exact h0
    linarith
  have hmem : 2 * dimlessSigma k₀ h e0 ∈ Set.Icc (F 0) (F (1 / 2)) := ⟨hF0_lt.le, hFhalf_gt.le⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hF_cont.continuousOn hmem
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht_mem.1 with h0 | hpos
    · exfalso; rw [← h0] at ht_eq; linarith
    · exact hpos
  have h2t_pos : 0 < 2 - 2 * t := by linarith [ht_mem.2]
  refine ⟨vec t, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [vec, real_inner_smul_left, norm_e0, inner_self_eq_norm_sq_to_K, ht_pos]
    · simp [vec, real_inner_smul_left, norm_e0, inner_self_eq_norm_sq_to_K, ht_pos]
    · simp [vec, real_inner_smul_left, norm_e0, inner_self_eq_norm_sq_to_K, h2t_pos]
    · simp [vec, norm_e0, inner_self_eq_norm_sq_to_K]
  · dsimp [vec]
    rw [← add_smul, ← add_smul]
    have hcoeff : t + t + (2 - 2 * t) = 2 := by ring
    rw [hcoeff, two_smul, add_sub_cancel_right]
  · dsimp [vec]
    dsimp [F] at ht_eq
    linarith

/-! ### Bound-wave non-resonance theorem (`sub:bound`, L1768–1824) -/

/-- **Main bound-wave theorem (strict subadditivity of dispersion)**: for any `g > 0`, `h > 0`,
`m ≥ 2`, and nonzero wavevectors `κ : Fin m → Vec2`,
`ω(∑ i, κ i) < ∑ i, ω(κ i)`. -/
theorem dispersionOmega_strict_subadditive {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) {κ : Fin m → Vec2} (hκ : ∀ i, κ i ≠ 0) :
    dispersionOmega g h (∑ i : Fin m, κ i) < ∑ i : Fin m, dispersionOmega g h (κ i) := by
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_two hm
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let S : Vec2 := ∑ i : Fin m, κ i
  let R : ℝ := ∑ i : Fin m, ‖κ i‖
  have hnorm_pos : ∀ i : Fin m, 0 < ‖κ i‖ := fun i ↦ norm_pos_iff.mpr (hκ i)
  have hR_pos : 0 < R := Finset.sum_pos (fun i _ ↦ hnorm_pos i) Finset.univ_nonempty
  have hS_le_R : ‖S‖ ≤ R := norm_sum_le Finset.univ κ
  have hmono := dispersion_strictMonoOn hg hh
  have hmono_le :
      dispersionOmega g h S ≤ Real.sqrt (g * R * Real.tanh (R * h)) := by
    rw [dispersionOmega_apply]
    rcases eq_or_lt_of_le hS_le_R with heq | hlt
    · rw [heq]
    · exact (hmono (Set.mem_Ici.mpr (norm_nonneg S)) (Set.mem_Ici.mpr hR_pos.le) hlt).le
  have hstrict_each : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (‖κ i‖ / R) * Real.sqrt (g * R * Real.tanh (R * h)) < dispersionOmega g h (κ i) := by
    intro i _
    have hi_lt_R : ‖κ i‖ < R := by
      let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
      have hne : j ≠ i := by
        intro heq
        have hval : (i.val + 1) % m = i.val := congrArg Fin.val heq
        have hmod : (i.val + 1) % m = i.val + 1 ∨ i.val + 1 = m := by
          rcases Nat.lt_or_ge (i.val + 1) m with hlt | hge
          · exact Or.inl (Nat.mod_eq_of_lt hlt)
          · exact Or.inr (le_antisymm i.isLt hge)
        rcases hmod with h1 | h2
        · omega
        · rw [h2, Nat.mod_self] at hval
          omega
      have hle := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun k ↦ ‖κ k‖)
        (Finset.mem_univ i)
      have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
      have hj_le : ‖κ j‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖κ k‖ :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (κ k)) hj_mem
      have hj_pos : 0 < ‖κ j‖ := hnorm_pos j
      change ‖κ i‖ < ∑ k : Fin m, ‖κ k‖
      linarith
    have hanti := dispersion_div_norm_strictAntiOn hg hh
      (Set.mem_Ioi.mpr (hnorm_pos i)) (Set.mem_Ioi.mpr hR_pos) hi_lt_R
    rw [dispersionOmega_apply]
    have h1 := mul_lt_mul_of_pos_left hanti (hnorm_pos i)
    have hr1 : ‖κ i‖ * (Real.sqrt (g * R * Real.tanh (R * h)) / R) =
        (‖κ i‖ / R) * Real.sqrt (g * R * Real.tanh (R * h)) := by ring
    have hr2 : ‖κ i‖ * (Real.sqrt (g * ‖κ i‖ * Real.tanh (‖κ i‖ * h)) / ‖κ i‖) =
        Real.sqrt (g * ‖κ i‖ * Real.tanh (‖κ i‖ * h)) := by
      field_simp [ne_of_gt (hnorm_pos i)]
    dsimp only at h1
    rwa [hr1, hr2] at h1
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hstrict_each
  have hlhs_sum :
      ∑ i : Fin m, (‖κ i‖ / R) * Real.sqrt (g * R * Real.tanh (R * h)) =
        Real.sqrt (g * R * Real.tanh (R * h)) := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
    change (R / R) * Real.sqrt (g * R * Real.tanh (R * h)) = _
    rw [div_self (ne_of_gt hR_pos), one_mul]
  rw [hlhs_sum] at hsum_lt
  exact lt_of_le_of_lt hmono_le hsum_lt

/-- Positive half-plane specialization of `dispersionOmega_strict_subadditive`: whenever
`⟪κ i, k₀⟫_ℝ > 0` for all `i`, each `κ i` is nonzero and `ω(∑ κ_i) < ∑ ω(κ_i)`. -/
theorem dispersionOmega_strict_subadditive_posHalfPlane {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) {k₀ : Vec2} {κ : Fin m → Vec2} (hκ : ∀ i, 0 < ⟪κ i, k₀⟫_ℝ) :
    dispersionOmega g h (∑ i : Fin m, κ i) < ∑ i : Fin m, dispersionOmega g h (κ i) := by
  refine dispersionOmega_strict_subadditive hg hh hm fun i hi ↦ ?_
  have h0 := hκ i
  rw [hi, inner_zero_left] at h0
  exact lt_irrefl 0 h0

/-- Bound-wave non-resonance theorem (`sub:bound`): for `g > 0, h > 0, m ≥ 2` and any nonzero
`κ : Fin m → Vec2`, no `j = m` nonlinear term can satisfy the linear dispersion relation
`ω(∑ κ_i) = ∑ ω(κ_i)`. -/
theorem boundWave_nonresonant {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) {κ : Fin m → Vec2} (hκ : ∀ i, κ i ≠ 0) :
    dispersionOmega g h (∑ i : Fin m, κ i) ≠ ∑ i : Fin m, dispersionOmega g h (κ i) :=
  ne_of_lt (dispersionOmega_strict_subadditive hg hh hm hκ)

/-- Dimensionless strict subadditivity `σ(∑ e_i) < ∑ σ(e_i)` for `k₀ > 0, h > 0, m ≥ 2`. -/
theorem dimlessSigma_strict_subadditive {k₀ h : ℝ} (hk₀ : 0 < k₀) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) {e : Fin m → Vec2} (he : ∀ i, e i ≠ 0) :
    dimlessSigma k₀ h (∑ i : Fin m, e i) < ∑ i : Fin m, dimlessSigma k₀ h (e i) := by
  have hne : ∀ i : Fin m, k₀ • e i ≠ 0 := fun i ↦ smul_ne_zero (ne_of_gt hk₀) (he i)
  have hsub := dispersionOmega_strict_subadditive one_pos hh hm hne
  have hden : 0 < Real.sqrt (1 * k₀) := Real.sqrt_pos.mpr (mul_pos one_pos hk₀)
  have hdiv := div_lt_div_of_pos_right hsub hden
  rw [← Finset.smul_sum, ← dimlessSigma_eq_dispersionOmega one_pos hk₀] at hdiv
  rw [Finset.sum_div] at hdiv
  have hsum_eq :
      ∑ i : Fin m, dispersionOmega 1 h (k₀ • e i) / Real.sqrt (1 * k₀) =
        ∑ i : Fin m, dimlessSigma k₀ h (e i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (dimlessSigma_eq_dispersionOmega one_pos hk₀ (e i)).symm
  rwa [hsum_eq] at hdiv

/-- Dimensionless bound-wave non-resonance `σ(∑ e_i) ≠ ∑ σ(e_i)` for `k₀ > 0, h > 0, m ≥ 2`. -/
theorem dimlessSigma_boundWave_nonresonant {k₀ h : ℝ} (hk₀ : 0 < k₀) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) {e : Fin m → Vec2} (he : ∀ i, e i ≠ 0) :
    dimlessSigma k₀ h (∑ i : Fin m, e i) ≠ ∑ i : Fin m, dimlessSigma k₀ h (e i) :=
  ne_of_lt (dimlessSigma_strict_subadditive hk₀ hh hm he)

/-! ### Cubic-integral variable substitution `eq:nm33_1` → `eq:nm33_2` (L1775–1812) -/

/-- Exact variable substitution `κ'_n = k_n + α • k₀` (`n = 1, 2, 3`) for the `(3, 3)` cubic
nonlinear forcing integral (`eq:nm33_1` → `eq:nm33_2`), keeping track of the general
initial-time phase `exp(-3 i β ω₀ t₀)`. -/
theorem nm33_integral_substitution (k₀ x : Vec2) (g h ω₀ α β t t₀ : ℝ)
    (aHat₀₁ aHat₀₂ bHat₀ : Vec2 → ℂ) :
    carrierPhase k₀ ω₀ α β x t *
      (∫ k₁ : Vec2, ∫ k₂ : Vec2, ∫ k₃ : Vec2,
        (aHat₀₁ k₁ *
            Complex.exp (-Complex.I *
              (((dispersionOmega g h (k₁ + α • k₀) - β * ω₀) * (t - t₀) : ℝ) : ℂ))) *
          (aHat₀₂ k₂ *
            Complex.exp (-Complex.I *
              (((dispersionOmega g h (k₂ + α • k₀) - β * ω₀) * (t - t₀) : ℝ) : ℂ))) *
          ((‖k₃ + α • k₀‖ ^ 3 * Real.tanh (‖k₃ + α • k₀‖ * h) : ℝ) : ℂ) *
          (bHat₀ k₃ *
            Complex.exp (-Complex.I *
              (((dispersionOmega g h (k₃ + α • k₀) - β * ω₀) * (t - t₀) : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((⟪k₁ + k₂ + k₃ + (2 * α) • k₀, x⟫_ℝ - 2 * β * ω₀ * t : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((3 * β * ω₀ * t₀ : ℝ) : ℂ)) *
        ∫ κ₁ : Vec2, ∫ κ₂ : Vec2, ∫ κ₃ : Vec2,
          aHat₀₁ (κ₁ - α • k₀) * aHat₀₂ (κ₂ - α • k₀) * bHat₀ (κ₃ - α • k₀) *
            ((‖κ₃‖ ^ 3 * Real.tanh (‖κ₃‖ * h) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              (((⟪κ₁, x⟫_ℝ - dispersionOmega g h κ₁ * (t - t₀)) +
                (⟪κ₂, x⟫_ℝ - dispersionOmega g h κ₂ * (t - t₀)) +
                (⟪κ₃, x⟫_ℝ - dispersionOmega g h κ₃ * (t - t₀)) : ℝ) : ℂ)) := by
  rw [← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_sub_right_eq_self _ (α • k₀)]
  rw [← MeasureTheory.integral_const_mul]
  refine congrArg (fun f : Vec2 → ℂ ↦ ∫ κ₁ : Vec2, f κ₁) (funext fun κ₁ ↦ ?_)
  rw [← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_sub_right_eq_self _ (α • k₀)]
  rw [← MeasureTheory.integral_const_mul]
  refine congrArg (fun f : Vec2 → ℂ ↦ ∫ κ₂ : Vec2, f κ₂) (funext fun κ₂ ↦ ?_)
  rw [← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_sub_right_eq_self _ (α • k₀)]
  rw [← MeasureTheory.integral_const_mul]
  refine congrArg (fun f : Vec2 → ℂ ↦ ∫ κ₃ : Vec2, f κ₃) (funext fun κ₃ ↦ ?_)
  have hk₁ : κ₁ - α • k₀ + α • k₀ = κ₁ := sub_add_cancel κ₁ (α • k₀)
  have hk₂ : κ₂ - α • k₀ + α • k₀ = κ₂ := sub_add_cancel κ₂ (α • k₀)
  have hk₃ : κ₃ - α • k₀ + α • k₀ = κ₃ := sub_add_cancel κ₃ (α • k₀)
  rw [hk₁, hk₂, hk₃, carrierPhase_apply]
  have hvec :
      (κ₁ - α • k₀) + (κ₂ - α • k₀) + (κ₃ - α • k₀) + (2 * α) • k₀ =
        κ₁ + κ₂ + κ₃ - α • k₀ := by
    module
  rw [hvec, inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left]
  set p1 := (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))
  set p2 := (-Complex.I * (((dispersionOmega g h κ₁ - β * ω₀) * (t - t₀) : ℝ) : ℂ))
  set p3 := (-Complex.I * (((dispersionOmega g h κ₂ - β * ω₀) * (t - t₀) : ℝ) : ℂ))
  set p4 := (-Complex.I * (((dispersionOmega g h κ₃ - β * ω₀) * (t - t₀) : ℝ) : ℂ))
  set p5 := (Complex.I *
    (((⟪κ₁, x⟫_ℝ + ⟪κ₂, x⟫_ℝ + ⟪κ₃, x⟫_ℝ - α * ⟪k₀, x⟫_ℝ - 2 * β * ω₀ * t) : ℝ) : ℂ))
  set q0 := (-Complex.I * ((3 * β * ω₀ * t₀ : ℝ) : ℂ))
  set q1 := (Complex.I *
    (((⟪κ₁, x⟫_ℝ - dispersionOmega g h κ₁ * (t - t₀)) +
      (⟪κ₂, x⟫_ℝ - dispersionOmega g h κ₂ * (t - t₀)) +
      (⟪κ₃, x⟫_ℝ - dispersionOmega g h κ₃ * (t - t₀)) : ℝ) : ℂ))
  have hexp : p1 + p2 + p3 + p4 + p5 = q0 + q1 := by
    dsimp [p1, p2, p3, p4, p5, q0, q1]
    push_cast
    ring
  calc
    Complex.exp p1 * ((aHat₀₁ (κ₁ - α • k₀) * Complex.exp p2) *
        (aHat₀₂ (κ₂ - α • k₀) * Complex.exp p3) *
        ((‖κ₃‖ ^ 3 * Real.tanh (‖κ₃‖ * h) : ℝ) : ℂ) *
        (bHat₀ (κ₃ - α • k₀) * Complex.exp p4) * Complex.exp p5)
        = (aHat₀₁ (κ₁ - α • k₀) * aHat₀₂ (κ₂ - α • k₀) * bHat₀ (κ₃ - α • k₀) *
            ((‖κ₃‖ ^ 3 * Real.tanh (‖κ₃‖ * h) : ℝ) : ℂ)) *
            (Complex.exp p1 * Complex.exp p2 * Complex.exp p3 *
              Complex.exp p4 * Complex.exp p5) := by ring
    _ = (aHat₀₁ (κ₁ - α • k₀) * aHat₀₂ (κ₂ - α • k₀) * bHat₀ (κ₃ - α • k₀) *
            ((‖κ₃‖ ^ 3 * Real.tanh (‖κ₃‖ * h) : ℝ) : ℂ)) *
            Complex.exp (p1 + p2 + p3 + p4 + p5) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    _ = (aHat₀₁ (κ₁ - α • k₀) * aHat₀₂ (κ₂ - α • k₀) * bHat₀ (κ₃ - α • k₀) *
            ((‖κ₃‖ ^ 3 * Real.tanh (‖κ₃‖ * h) : ℝ) : ℂ)) *
            Complex.exp (q0 + q1) := by rw [hexp]
    _ = Complex.exp q0 * (aHat₀₁ (κ₁ - α • k₀) * aHat₀₂ (κ₂ - α • k₀) * bHat₀ (κ₃ - α • k₀) *
            ((‖κ₃‖ ^ 3 * Real.tanh (‖κ₃‖ * h) : ℝ) : ℂ) * Complex.exp q1) := by
          rw [Complex.exp_add]
          ring

/-- Specialization of `nm33_integral_substitution` at `t₀ = 0`, matching `eq:nm33_2` (L1804–1812)
verbatim. -/
theorem nm33_integral_substitution_at_zero (k₀ x : Vec2) (g h ω₀ α β t : ℝ)
    (aHat₀₁ aHat₀₂ bHat₀ : Vec2 → ℂ) :
    carrierPhase k₀ ω₀ α β x t *
      (∫ k₁ : Vec2, ∫ k₂ : Vec2, ∫ k₃ : Vec2,
        (aHat₀₁ k₁ *
            Complex.exp (-Complex.I *
              (((dispersionOmega g h (k₁ + α • k₀) - β * ω₀) * t : ℝ) : ℂ))) *
          (aHat₀₂ k₂ *
            Complex.exp (-Complex.I *
              (((dispersionOmega g h (k₂ + α • k₀) - β * ω₀) * t : ℝ) : ℂ))) *
          ((‖k₃ + α • k₀‖ ^ 3 * Real.tanh (‖k₃ + α • k₀‖ * h) : ℝ) : ℂ) *
          (bHat₀ k₃ *
            Complex.exp (-Complex.I *
              (((dispersionOmega g h (k₃ + α • k₀) - β * ω₀) * t : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((⟪k₁ + k₂ + k₃ + (2 * α) • k₀, x⟫_ℝ - 2 * β * ω₀ * t : ℝ) : ℂ))) =
      ∫ κ₁ : Vec2, ∫ κ₂ : Vec2, ∫ κ₃ : Vec2,
        aHat₀₁ (κ₁ - α • k₀) * aHat₀₂ (κ₂ - α • k₀) * bHat₀ (κ₃ - α • k₀) *
          ((‖κ₃‖ ^ 3 * Real.tanh (‖κ₃‖ * h) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((⟪κ₁, x⟫_ℝ - dispersionOmega g h κ₁ * t) +
              (⟪κ₂, x⟫_ℝ - dispersionOmega g h κ₂ * t) +
              (⟪κ₃, x⟫_ℝ - dispersionOmega g h κ₃ * t) : ℝ) : ℂ)) := by
  have hsub := nm33_integral_substitution k₀ x g h ω₀ α β t 0 aHat₀₁ aHat₀₂ bHat₀
  simp only [sub_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hsub
  exact hsub

end

end Papers.arxiv_2303_09276
