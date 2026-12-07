module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Escorcia, Erwin Suazo, "On explicit
   soliton solutions and blow-up for coupled variable coefficient nonlinear Schr\"{o}dinger
   equations", arXiv:2310.14440 (v2), https://arxiv.org/abs/2310.14440. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import Papers.arxiv_2310_14440.Defs
public import Papers.arxiv_2310_14440.ManakovSolutions
public import Papers.arxiv_2310_14440.Similarity1D
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-! # Rogue Wave Examples for 1D Coupled VCNLS Systems

Formalizes the four explicit 1D variable-coefficient nonlinear Schrödinger (VCNLS) rogue wave
examples via similarity reduction to Manakov rogue waves, under standard Lean axioms.
## Source correspondence
- `main2.tex` (`arXiv:2310.14440v2`), Section 3.1: Subsections
  3.1.1 (`\ref{Ex1a}`–`\ref{Ex1b}`, Figure `\ref{Fig1}`), 3.1.2 (`\ref{Ex2a}`–`\ref{Ex2b}`,
  Figure `\ref{Fig2}`), 3.1.3 (`\ref{Ex3a}`–`\ref{Ex3b}`, Figure `\ref{Fig3}`), and
  3.1.4 (`\ref{Ex4a}`–`\ref{Ex4b}`, Figure `\ref{Fig4}`).
## Formalization Notes
1. Subsection 3.1.2 (`main2.tex`, lines 383–386, `arXiv:2310.14440v2`) writes
   `e^{\arccos(\cos t)}` instead of `(μ(t))^{-1/2} = e^t` (`μ(t) = e^{-2t}`): they agree on
   `[0, π]` (`ex2WavePaper_eq_apply_of_mem_Icc`), but the literal formula fails
   `\ref{Ex2a}`–`\ref{Ex2b}` at `x = 0, t = -1` for `d₂ = 1, q = -1`
   (`not_solvesVCNLS1D_ex2Paper_neg_one`), while `ex2Transform` solves it on `ℝ × ℝ`
   (`solvesVCNLS1D_ex2`).
2. Subsection 3.1.4 (`\ref{Ex4a}`–`\ref{Ex4b}`, `main2.tex`, lines 434 and 437–440,
   `arXiv:2310.14440v2`) states `h = 2 a / (\cosh θ - √2 \sinh θ)` (`λ = 2`, defocusing;
   `solvesVCNLS1D_ex4Paper_of_defocusing`) while substituting focusing `\ref{RWIIa}`–`\ref{RWIIb}`
   (`λ = -2`), which solves `h = -2 a / (\cosh θ - √2 \sinh θ)` (`solvesVCNLS1D_ex4`) and fails
   for the literal `h` (`not_solvesVCNLS1D_ex4Paper`). -/
@[expose] public section
namespace Papers.arxiv_2310_14440
open Complex Filter Real Set Topology

/-! ### Real Confluent Hypergeometric Limit Function and Gudermannian -/
/-- Real-valued restriction of the confluent hypergeometric limit function `₀F₁(; b; z)`. -/
noncomputable def realHypergeometric0F1 (b z : ℝ) : ℝ :=
  (Complex.hypergeometric0F1 (b : ℂ) (z : ℂ)).re
/-- Unfolding formula for `realHypergeometric0F1`. -/
theorem realHypergeometric0F1_def (b z : ℝ) :
    realHypergeometric0F1 b z = (Complex.hypergeometric0F1 (b : ℂ) (z : ℂ)).re := by rfl
/-- Origin evaluation `realHypergeometric0F1 b 0 = 1`. -/
@[simp] theorem realHypergeometric0F1_zero_right (b : ℝ) : realHypergeometric0F1 b 0 = 1 := by
  simp [realHypergeometric0F1_def]
private lemma pos_ofReal_add_nat_ne_zero {b : ℝ} (hb : 0 < b) (n : ℕ) : (b : ℂ) + n ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]; exact ofReal_ne_zero.mpr (by positivity)
private lemma shift_ofReal_add_nat_ne_zero {b : ℝ} (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0) (n : ℕ) :
    ((b + 1 : ℝ) : ℂ) + n ≠ 0 := fun h0 ↦ hb (n + 1) (by push_cast at h0 ⊢; linear_combination h0)
/-- Derivative of `realHypergeometric0F1 b` on `ℝ` when `b + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_realHypergeometric0F1 {b : ℝ} (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0) (z : ℝ) :
    HasDerivAt (realHypergeometric0F1 b) (b⁻¹ * realHypergeometric0F1 (b + 1) z) z := by
  have hc := (Complex.hasDerivAt_hypergeometric0F1 hb (z : ℂ)).scomp z
    ((hasDerivAt_id z).ofReal_comp)
  refine ((reCLM.hasFDerivAt.comp_hasDerivAt z hc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [reCLM_apply, show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; rfl]
  simp only [ofReal_one, one_smul, ← ofReal_inv, re_ofReal_mul, realHypergeometric0F1_def]
/-- Explicit derivative of `realHypergeometric0F1 b` when `b + n ≠ 0` for all `n : ℕ`. -/
theorem deriv_realHypergeometric0F1 {b : ℝ} (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0) (z : ℝ) :
    deriv (realHypergeometric0F1 b) z = b⁻¹ * realHypergeometric0F1 (b + 1) z :=
  (hasDerivAt_realHypergeometric0F1 hb z).deriv
/-- Second-order confluent limit differential equation for `realHypergeometric0F1 b`. -/
theorem realHypergeometric0F1_ode {b : ℝ} (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0) (z : ℝ) :
    z * deriv (deriv (realHypergeometric0F1 b)) z +
      b * deriv (realHypergeometric0F1 b) z - realHypergeometric0F1 b z = 0 := by
  have hb1 := shift_ofReal_add_nat_ne_zero hb
  have hb1' : ∀ n : ℕ, (b : ℂ) + 1 + n ≠ 0 := fun n ↦ by simpa [ofReal_add] using hb1 n
  have hd2_r : deriv (deriv (realHypergeometric0F1 b)) z =
      b⁻¹ * ((b + 1)⁻¹ * realHypergeometric0F1 (b + 1 + 1) z) := by
    rw [funext (deriv_realHypergeometric0F1 hb)]
    exact ((hasDerivAt_realHypergeometric0F1 hb1 z).const_mul b⁻¹).deriv
  have hd2_c : deriv (deriv (Complex.hypergeometric0F1 (b : ℂ))) (z : ℂ) =
      (b : ℂ)⁻¹ * (((b : ℂ) + 1)⁻¹ * Complex.hypergeometric0F1 ((b : ℂ) + 1 + 1) (z : ℂ)) := by
    rw [funext (Complex.deriv_hypergeometric0F1 hb)]
    exact ((Complex.hasDerivAt_hypergeometric0F1 hb1' (z : ℂ)).const_mul (b : ℂ)⁻¹).deriv
  have hode := congrArg Complex.re (Complex.hypergeometric0F1_ode hb (z : ℂ))
  rw [hd2_c, Complex.deriv_hypergeometric0F1 hb (z : ℂ),
    show (b : ℂ) + 1 + 1 = ((b + 1 + 1 : ℝ) : ℂ) by push_cast; rfl,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; rfl] at hode
  simp only [sub_re, add_re, ← ofReal_inv, re_ofReal_mul, zero_re, ← realHypergeometric0F1_def]
    at hode
  rwa [hd2_r, deriv_realHypergeometric0F1 hb z]
/-- The real Gudermannian function `gd(t) = 2 * arctan(tanh(t / 2))`. -/
noncomputable def gudermannian (t : ℝ) : ℝ := 2 * Real.arctan (Real.tanh (t / 2))
/-- Unfolding formula for `gudermannian`. -/
theorem gudermannian_def (t : ℝ) :
    gudermannian t = 2 * Real.arctan (Real.tanh (t / 2)) := by rfl
/-- Origin value `gudermannian 0 = 0`. -/
@[simp] theorem gudermannian_zero : gudermannian 0 = 0 := by simp [gudermannian_def]
/-- Exact vanishing characterization `gudermannian t = 0 ↔ t = 0`. -/
theorem gudermannian_eq_zero_iff {t : ℝ} : gudermannian t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gudermannian_zero⟩
  have h1 : Real.arctan (Real.tanh (t / 2)) = Real.arctan 0 := by
    rw [Real.arctan_zero]; linarith [gudermannian_def t ▸ h]
  have h2 : Real.tanh (t / 2) = Real.tanh 0 := by
    rw [Real.tanh_zero]; exact Real.arctan_strictMono.injective h1
  linarith [Real.tanh_strictMono.injective h2]
/-- Derivative `HasDerivAt gudermannian ((Real.cosh t)⁻¹) t` for all `t : ℝ`. -/
theorem hasDerivAt_gudermannian (t : ℝ) : HasDerivAt gudermannian ((Real.cosh t)⁻¹) t := by
  have harc := ((Real.hasDerivAt_arctan (Real.tanh (t / 2))).comp t
    ((Real.hasDerivAt_tanh (t / 2)).comp t ((hasDerivAt_id t).div_const 2))).const_mul 2
  refine (harc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hdouble : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    have h := Real.cosh_add (t / 2) (t / 2); rw [show t / 2 + t / 2 = t by ring] at h; linarith
  have hc_pos : 0 < Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by positivity
  simp only [Real.tanh_eq_sinh_div_cosh, one_div]; rw [hdouble]
  field_simp [(Real.cosh_pos (t / 2)).ne', hc_pos.ne']
/-! ### 1. Airy–Hypergeometric Type I Rogue Wave (`\ref{Ex1a}`–`\ref{Ex1b}`) -/
/-- Variable-coefficient data for the Airy–hypergeometric 1D coupled VCNLS system. -/
noncomputable def ex1Coeffs : VCNLSCoefficients1D :=
  { a := fun _ ↦ 1, b := fun t ↦ t, c := fun _ ↦ 0, d := fun _ ↦ 1, f := fun _ ↦ 0,
    g := fun _ ↦ 0, s := 1,
    h := fun t ↦ -2 * Real.exp (2 * t) / realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9) }
/-- Similarity transformation for the Airy–hypergeometric 1D coupled VCNLS system. -/
noncomputable def ex1Transform : SimilarityTransform1D :=
  { α := fun t ↦ 1 / (4 * t) - (1 + t ^ 3 * realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9) *
      realHypergeometric0F1 (7 / 3) (-4 * t ^ 3 / 9)) / (4 * t *
      realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9) *
      realHypergeometric0F1 (4 / 3) (-4 * t ^ 3 / 9)),
    β := fun t ↦ 1 / realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9),
    γ := fun t ↦ t * realHypergeometric0F1 (4 / 3) (-4 * t ^ 3 / 9) /
      realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9),
    δ := fun t ↦ 1 / realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9),
    ε := fun t ↦ -2 * t * realHypergeometric0F1 (4 / 3) (-4 * t ^ 3 / 9) /
      realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9),
    κ := fun t ↦ -(t * realHypergeometric0F1 (4 / 3) (-4 * t ^ 3 / 9)) /
      realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9),
    μ := fun t ↦ Real.exp (2 * t) * realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9) }
private noncomputable def ex1Arg (t : ℝ) : ℝ := -4 * t ^ 3 / 9
private noncomputable def ex1U1 (t : ℝ) : ℝ := realHypergeometric0F1 (2 / 3) (ex1Arg t)
private noncomputable def ex1F4 (t : ℝ) : ℝ := realHypergeometric0F1 (4 / 3) (ex1Arg t)
private noncomputable def ex1U0 (t : ℝ) : ℝ := t * ex1F4 t
private lemma hasDerivAt_ex1_comp {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (fun s ↦ realHypergeometric0F1 b (ex1Arg s))
      (b⁻¹ * realHypergeometric0F1 (b + 1) (ex1Arg t) * (-4 * t ^ 2 / 3)) t :=
  (hasDerivAt_realHypergeometric0F1 (pos_ofReal_add_nat_ne_zero hb) (ex1Arg t)).comp t
    (((((hasDerivAt_pow 3 t).const_mul (-4 : ℝ)).div_const 9).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by push_cast; ring))
private lemma ex1_ode_eval {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ex1Arg t * (b⁻¹ * ((b + 1)⁻¹ * realHypergeometric0F1 (b + 1 + 1) (ex1Arg t))) +
      b * (b⁻¹ * realHypergeometric0F1 (b + 1) (ex1Arg t)) -
      realHypergeometric0F1 b (ex1Arg t) = 0 := by
  have hb0 := pos_ofReal_add_nat_ne_zero hb; have hode := realHypergeometric0F1_ode hb0 (ex1Arg t)
  rwa [funext (deriv_realHypergeometric0F1 hb0), ((hasDerivAt_realHypergeometric0F1
    (shift_ofReal_add_nat_ne_zero hb0) (ex1Arg t)).const_mul b⁻¹).deriv] at hode
private lemma ex1U1_deriv_and_ode (t : ℝ) :
    HasDerivAt ex1U1 (-2 * t ^ 2 * realHypergeometric0F1 (5 / 3) (ex1Arg t)) t ∧
    HasDerivAt (fun s ↦ -2 * s ^ 2 * realHypergeometric0F1 (5 / 3) (ex1Arg s))
      (-4 * t * ex1U1 t) t := by
  refine ⟨(hasDerivAt_ex1_comp (by norm_num) t).congr_deriv (by norm_num; ring),
    (((hasDerivAt_pow 2 t).const_mul (-2 : ℝ)).mul
      (hasDerivAt_ex1_comp (b := 5 / 3) (by norm_num) t)).congr_deriv ?_⟩
  have hode := ex1_ode_eval (b := 2 / 3) (by norm_num) t
  norm_num at hode ⊢; simp only [ex1U1, ex1Arg] at hode ⊢; linear_combination -4 * t * hode
private lemma ex1U0_deriv_and_ode (t : ℝ) :
    HasDerivAt ex1U0 (ex1F4 t - t ^ 3 * realHypergeometric0F1 (7 / 3) (ex1Arg t)) t ∧
    HasDerivAt (fun s ↦ ex1F4 s - s ^ 3 * realHypergeometric0F1 (7 / 3) (ex1Arg s))
      (-4 * t * ex1U0 t) t := by
  have hf4 (s) : HasDerivAt ex1F4 (-s ^ 2 * realHypergeometric0F1 (7 / 3) (ex1Arg s)) s :=
    (hasDerivAt_ex1_comp (by norm_num) s).congr_deriv (by norm_num; ring)
  refine ⟨((hasDerivAt_id t).mul (hf4 t)).congr_deriv (by simp only [id_eq]; ring),
    ((hf4 t).sub ((hasDerivAt_pow 3 t).mul
      (hasDerivAt_ex1_comp (b := 7 / 3) (by norm_num) t))).congr_deriv ?_⟩
  have hode := ex1_ode_eval (b := 4 / 3) (by norm_num) t
  norm_num at hode ⊢; simp only [ex1U0, ex1F4, ex1Arg] at hode ⊢
  linear_combination -4 * t ^ 2 * hode
private lemma ex1_wronskian (t : ℝ) :
    ex1U1 t * (ex1F4 t - t ^ 3 * realHypergeometric0F1 (7 / 3) (ex1Arg t)) -
      (-2 * t ^ 2 * realHypergeometric0F1 (5 / 3) (ex1Arg t)) * ex1U0 t = 1 := by
  let W (s : ℝ) := ex1U1 s * (ex1F4 s - s ^ 3 * realHypergeometric0F1 (7 / 3) (ex1Arg s)) -
    (-2 * s ^ 2 * realHypergeometric0F1 (5 / 3) (ex1Arg s)) * ex1U0 s
  have hW (s) : HasDerivAt W 0 s := (((ex1U1_deriv_and_ode s).1.mul (ex1U0_deriv_and_ode s).2).sub
    ((ex1U1_deriv_and_ode s).2.mul (ex1U0_deriv_and_ode s).1)).congr_deriv (by ring)
  exact (is_const_of_deriv_eq_zero (fun s ↦ (hW s).differentiableAt)
    (fun s ↦ (hW s).deriv) t 0).trans (by simp [W, ex1U1, ex1F4, ex1U0, ex1Arg])
/-- Amplitude prefactor `(√(ex1Transform.μ t))⁻¹ = exp (-t) / √(₀F₁(; 2/3; -4 * t^3 / 9))`. -/
theorem ex1Transform_inv_sqrt_mu (t : ℝ) : (Real.sqrt (ex1Transform.μ t))⁻¹ =
    Real.exp (-t) / Real.sqrt (realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9)) := by
  have hexp : Real.sqrt (Real.exp (2 * t)) = Real.exp t := by
    rw [show 2 * t = t + t by ring, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos t).le]
  change (Real.sqrt (Real.exp (2 * t) * realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9)))⁻¹ = _
  rw [Real.sqrt_mul (Real.exp_pos _).le, hexp, mul_inv, ← Real.exp_neg, ← div_eq_mul_inv]
/-- Riccati ODE verification for `ex1Coeffs` and `ex1Transform` with `l₀ = -1`. -/
theorem isRiccatiSolution1D_ex1 {t : ℝ} (ht : t ≠ 0)
    (hu₁ : 0 < realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9))
    (hu₄ : realHypergeometric0F1 (4 / 3) (-4 * t ^ 3 / 9) ≠ 0) :
    IsRiccatiSolution1D ex1Coeffs ex1Transform (-1) t := by
  let u₁' (s : ℝ) := -2 * s ^ 2 * realHypergeometric0F1 (5 / 3) (ex1Arg s)
  let u₀' (s : ℝ) := ex1F4 s - s ^ 3 * realHypergeometric0F1 (7 / 3) (ex1Arg s)
  have hu₁_ne : ex1U1 t ≠ 0 := hu₁.ne'
  have hU_open : IsOpen {s : ℝ | s ≠ 0 ∧ 0 < ex1U1 s ∧ ex1F4 s ≠ 0} :=
    isOpen_ne.inter ((isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun s ↦
      (ex1U1_deriv_and_ode s).1.continuousAt)).inter (isOpen_ne.preimage
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_ex1_comp (by norm_num) s).continuousAt)))
  have hα_ev : ex1Transform.α =ᶠ[𝓝 t] fun s ↦ u₁' s / (4 * ex1U1 s) :=
    Filter.eventually_of_mem (hU_open.mem_nhds ⟨ht, hu₁, hu₄⟩) fun s ⟨hs, hs₁, hs₄⟩ ↦ by
      have hW := ex1_wronskian s
      change 1 / (4 * s) - (1 + s ^ 3 * ex1U1 s * realHypergeometric0F1 (7 / 3) (ex1Arg s)) /
        (4 * s * ex1U1 s * ex1F4 s) = u₁' s / (4 * ex1U1 s)
      dsimp only [u₁', ex1U0] at hW ⊢; field_simp [hs, hs₁.ne', hs₄]; linear_combination hW
  obtain ⟨hd_u₁, hd_u₁'⟩ := ex1U1_deriv_and_ode t; obtain ⟨hd_u₀, _⟩ := ex1U0_deriv_and_ode t
  have hdα := (hd_u₁'.div (hd_u₁.const_mul 4) (by positivity)).congr_of_eventuallyEq hα_ev
  have hdβ : HasDerivAt ex1Transform.β (-u₁' t / ex1U1 t ^ 2) t :=
    (((hasDerivAt_const t (1 : ℝ)).div hd_u₁ hu₁_ne).congr_deriv
      (by ring)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hdγ : HasDerivAt ex1Transform.γ ((u₀' t * ex1U1 t - ex1U0 t * u₁' t) / ex1U1 t ^ 2) t :=
    (hd_u₀.div hd_u₁ hu₁_ne).congr_of_eventuallyEq
      (.of_forall fun s ↦ by change s * ex1F4 s / ex1U1 s = _; rfl)
  have hdε : HasDerivAt ex1Transform.ε
      (-2 * ((u₀' t * ex1U1 t - ex1U0 t * u₁' t) / ex1U1 t ^ 2)) t :=
    (hdγ.const_mul (-2)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by dsimp [ex1Transform, ex1F4, ex1U1]; ring)
  have hdκ : HasDerivAt ex1Transform.κ (-((u₀' t * ex1U1 t - ex1U0 t * u₁' t) / ex1U1 t ^ 2)) t :=
    hdγ.neg.congr_of_eventuallyEq (.of_forall fun _ ↦ by dsimp [ex1Transform, ex1F4, ex1U1]; ring)
  have hdμ : HasDerivAt ex1Transform.μ
      (2 * Real.exp (2 * t) * ex1U1 t + Real.exp (2 * t) * u₁' t) t :=
    ((((hasDerivAt_id t).const_mul 2).exp).congr_deriv (by simp only [id_eq]; ring)).mul hd_u₁
  have hW_t : u₀' t * ex1U1 t - ex1U0 t * u₁' t = 1 := by linarith [ex1_wronskian t]
  have hβ_val : ex1Transform.β t = 1 / ex1U1 t := rfl
  rw [isRiccatiSolution1D_iff, show ex1Transform.δ = ex1Transform.β from rfl]
  refine ⟨hdα.differentiableAt, hdβ.differentiableAt, hdγ.differentiableAt, hdβ.differentiableAt,
    hdε.differentiableAt, hdκ.differentiableAt, hdμ.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [ex1Coeffs]
  · rw [hdα.deriv, hα_ev.self_of_nhds]; field_simp [hu₁_ne]; ring
  · rw [hdβ.deriv, hα_ev.self_of_nhds, hβ_val]; field_simp [hu₁_ne]; ring
  · rw [hdγ.deriv, hW_t, hβ_val]; field_simp [hu₁_ne]; ring
  · rw [hdβ.deriv, hα_ev.self_of_nhds, hβ_val]; field_simp [hu₁_ne]; ring
  · rw [hdε.deriv, hW_t, hβ_val]; field_simp [hu₁_ne]; ring
  · rw [hdκ.deriv, hW_t, hβ_val]; field_simp [hu₁_ne]; ring
  · rw [hdμ.deriv, hα_ev.self_of_nhds]; change _ = _ * (Real.exp (2 * t) * ex1U1 t)
    field_simp [hu₁_ne]; ring
/-- Similarity-transformed type I rogue wave solution for the Airy–hypergeometric VCNLS system. -/
theorem solvesVCNLS1D_ex1 (d₂ q x : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hu₁ : 0 < realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9))
    (hu₄ : realHypergeometric0F1 (4 / 3) (-4 * t ^ 3 / 9) ≠ 0) :
    SolvesVCNLS1D ex1Coeffs (ex1Transform.apply (rogueWaveIChi d₂ q))
      (ex1Transform.apply (rogueWaveIPhi d₂ q)) x t :=
  solvesVCNLS1D_of_solvesManakov1D rfl (isRiccatiSolution1D_ex1 ht hu₁ hu₄)
    (mul_pos (Real.exp_pos _) hu₁) (by dsimp [ex1Coeffs, ex1Transform]; field_simp [hu₁.ne'])
    fun ξ ↦ solvesManakov1D_rogueWaveI d₂ q ξ _
/-- Non-vacuity of the Airy–hypergeometric domain hypotheses near `0`. -/
theorem ex1_domain_nonempty_nhds_zero :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ, t ≠ 0 → 0 < realHypergeometric0F1 (2 / 3) (-4 * t ^ 3 / 9) ∧
      realHypergeometric0F1 (4 / 3) (-4 * t ^ 3 / 9) ≠ 0 := by
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (((ex1U1_deriv_and_ode 0).1.continuousAt
    |>.eventually (Ioi_mem_nhds (by simp [ex1U1, ex1Arg] : (0 : ℝ) < ex1U1 0))).and
    ((hasDerivAt_ex1_comp (by norm_num) 0).continuousAt.eventually_ne
      (by simp [ex1F4, ex1Arg] : ex1F4 0 ≠ 0)))
  exact ⟨δ, hδ, fun t ht _ ↦ hmem (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩)⟩
/-! ### 2. Periodic-Dispersion Type I Rogue Wave (`\ref{Ex2a}`–`\ref{Ex2b}`) -/
/-- Variable-coefficient data for the periodic-dispersion 1D coupled VCNLS system. -/
noncomputable def ex2Coeffs : VCNLSCoefficients1D :=
  { a := fun t ↦ -Real.cos t / 2, b := fun _ ↦ 0, c := fun _ ↦ 0, d := fun _ ↦ -1,
    f := fun _ ↦ 0, g := fun _ ↦ 0, h := fun t ↦ Real.exp (-2 * t) * Real.cos t, s := 1 }
/-- Similarity transformation for the periodic-dispersion 1D coupled VCNLS system. -/
noncomputable def ex2Transform : SimilarityTransform1D :=
  { α := fun _ ↦ 0, β := fun _ ↦ 1, γ := fun t ↦ -Real.sin t / 2, δ := fun _ ↦ 1,
    ε := Real.sin, κ := fun t ↦ Real.sin t / 2, μ := fun t ↦ Real.exp (-2 * t) }
/-- Exact global amplitude prefactor `(√(ex2Transform.μ t))⁻¹ = exp t` for all `t : ℝ`. -/
@[simp] theorem ex2Transform_inv_sqrt_mu (t : ℝ) :
    (Real.sqrt (ex2Transform.μ t))⁻¹ = Real.exp t := by
  change (Real.sqrt (Real.exp (-2 * t)))⁻¹ = Real.exp t
  rw [show -2 * t = (-t) + (-t) by ring, Real.exp_add, ← sq,
    Real.sqrt_sq (Real.exp_pos (-t)).le, Real.exp_neg, inv_inv]
/-- Global Riccati ODE verification for `ex2Coeffs` and `ex2Transform` at every `t : ℝ`. -/
theorem isRiccatiSolution1D_ex2 (t : ℝ) : IsRiccatiSolution1D ex2Coeffs ex2Transform (-1) t := by
  have hdγ : HasDerivAt ex2Transform.γ (-Real.cos t / 2) t :=
    (Real.hasDerivAt_sin t).neg.div_const 2
  have hdε : HasDerivAt ex2Transform.ε (Real.cos t) t := Real.hasDerivAt_sin t
  have hdκ : HasDerivAt ex2Transform.κ (Real.cos t / 2) t := (Real.hasDerivAt_sin t).div_const 2
  have hdμ : HasDerivAt ex2Transform.μ (-2 * Real.exp (-2 * t)) t :=
    (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).congr_deriv (by simp only [id_eq]; ring)
  rw [isRiccatiSolution1D_iff]
  refine ⟨differentiableAt_const _, differentiableAt_const _, hdγ.differentiableAt,
    differentiableAt_const _, hdε.differentiableAt, hdκ.differentiableAt, hdμ.differentiableAt,
    by simp [ex2Coeffs, ex2Transform], by simp [ex2Coeffs, ex2Transform],
    by rw [hdγ.deriv]; dsimp [ex2Coeffs, ex2Transform]; ring, by simp [ex2Coeffs, ex2Transform],
    by rw [hdε.deriv]; dsimp [ex2Coeffs, ex2Transform]; ring,
    by rw [hdκ.deriv]; dsimp [ex2Coeffs, ex2Transform]; ring,
    by rw [hdμ.deriv]; dsimp [ex2Coeffs, ex2Transform]; ring⟩
/-- Global solution of `SolvesVCNLS1D ex2Coeffs` via similarity-transformed type I rogue waves. -/
theorem solvesVCNLS1D_ex2 (d₂ q x t : ℝ) :
    SolvesVCNLS1D ex2Coeffs (ex2Transform.apply (rogueWaveIChi d₂ q))
      (ex2Transform.apply (rogueWaveIPhi d₂ q)) x t :=
  solvesVCNLS1D_of_solvesManakov1D rfl (isRiccatiSolution1D_ex2 t) (Real.exp_pos _)
    (by dsimp [ex2Coeffs, ex2Transform]; ring) fun ξ ↦ solvesManakov1D_rogueWaveI d₂ q ξ _
/-- Literal wavefunction ansatz with amplitude prefactor `exp(arccos(cos t))`. -/
noncomputable def ex2WavePaper (χ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (Real.exp (Real.arccos (Real.cos t)) : ℂ) * Complex.exp (I * ((ex2Transform.α t * x ^ 2 +
    ex2Transform.δ t * x + ex2Transform.κ t : ℝ) : ℂ)) *
    χ (ex2Transform.xi x t) (ex2Transform.γ t)
/-- Unfolding formula for `ex2WavePaper`. -/
theorem ex2WavePaper_def (χ : ℝ → ℝ → ℂ) (x t : ℝ) : ex2WavePaper χ x t =
    (Real.exp (Real.arccos (Real.cos t)) : ℂ) * Complex.exp (I * ((ex2Transform.α t * x ^ 2 +
      ex2Transform.δ t * x + ex2Transform.κ t : ℝ) : ℂ)) *
      χ (ex2Transform.xi x t) (ex2Transform.γ t) := rfl
private lemma ex2WavePaper_eq_mul_apply (χ : ℝ → ℝ → ℂ) (x t : ℝ) : ex2WavePaper χ x t =
    (Real.exp (Real.arccos (Real.cos t) - t) : ℂ) * ex2Transform.apply χ x t := by
  rw [ex2WavePaper_def, SimilarityTransform1D.apply_def, ex2Transform_inv_sqrt_mu,
    ← mul_assoc, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, sub_add_cancel]
/-- On `t ∈ Set.Icc 0 Real.pi`, `ex2WavePaper` coincides with `ex2Transform.apply`. -/
theorem ex2WavePaper_eq_apply_of_mem_Icc (χ : ℝ → ℝ → ℂ) (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Real.pi) : ex2WavePaper χ x t = ex2Transform.apply χ x t := by
  rw [ex2WavePaper_eq_mul_apply, Real.arccos_cos ht.1 ht.2, sub_self, Real.exp_zero, ofReal_one,
    one_mul]
/-- On `t ∈ Set.Ioo 0 Real.pi`, the literal `exp(arccos(cos t))` pair solves `ex2Coeffs`. -/
theorem solvesVCNLS1D_ex2Paper_of_mem_Ioo (d₂ q x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    SolvesVCNLS1D ex2Coeffs (ex2WavePaper (rogueWaveIChi d₂ q))
      (ex2WavePaper (rogueWaveIPhi d₂ q)) x t := by
  have hIcc := Set.Ioo_subset_Icc_self ht
  have hx_eq (χ) : (fun y ↦ ex2WavePaper χ y t) = fun y ↦ ex2Transform.apply χ y t :=
    funext fun y ↦ ex2WavePaper_eq_apply_of_mem_Icc χ y hIcc
  have ht_ev (χ) : (fun τ ↦ ex2WavePaper χ x τ) =ᶠ[𝓝 t] fun τ ↦ ex2Transform.apply χ x τ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hτ ↦
      ex2WavePaper_eq_apply_of_mem_Icc χ x (Set.Ioo_subset_Icc_self hτ)
  rcases (solvesVCNLS1D_iff ..).mp (solvesVCNLS1D_ex2 d₂ q x t) with
    ⟨h1, h2, h3, h4, h5, h6, hp1, hp2⟩
  rw [solvesVCNLS1D_iff, hx_eq _, hx_eq _, (ht_ev _).deriv_eq, (ht_ev _).deriv_eq,
    ex2WavePaper_eq_apply_of_mem_Icc _ x hIcc, ex2WavePaper_eq_apply_of_mem_Icc _ x hIcc]
  exact ⟨h1.congr_of_eventuallyEq (ht_ev _), h2, h3, h4.congr_of_eventuallyEq (ht_ev _), h5, h6,
    hp1, hp2⟩
/-- Refutation of the `exp(arccos(cos t))` pair at `x = 0, t = -1` for `d₂ = 1, q = -1`. -/
theorem not_solvesVCNLS1D_ex2Paper_neg_one :
    ¬ SolvesVCNLS1D ex2Coeffs (ex2WavePaper (rogueWaveIChi 1 (-1)))
        (ex2WavePaper (rogueWaveIPhi 1 (-1))) 0 (-1) := fun hp ↦ by
  let ψ := ex2Transform.apply (rogueWaveIChi 1 (-1))
  let ψP := ex2WavePaper (rogueWaveIChi 1 (-1))
  rcases (solvesVCNLS1D_iff ..).mp (solvesVCNLS1D_ex2 1 (-1) 0 (-1)) with
    ⟨hdψ_t, _, hdψ_xx, _, _, _, hpde_ψ, _⟩
  rcases (solvesVCNLS1D_iff ..).mp hp with ⟨_, _, _, _, _, _, hpde_P, _⟩
  have hmem : (-1 : ℝ) ∈ Set.Ioo (-Real.pi) 0 := ⟨by linarith [Real.pi_gt_three], by norm_num⟩
  have harc (τ) (hτ : τ ∈ Set.Ioo (-Real.pi) 0) : Real.arccos (Real.cos τ) = -τ := by
    rw [← Real.cos_neg, Real.arccos_cos (by linarith [hτ.2]) (by linarith [hτ.1])]
  have hx_scale : (fun y ↦ ψP y (-1)) = fun y ↦ (Real.exp 2 : ℂ) * ψ y (-1) := by
    ext y; dsimp only [ψP, ψ]; rw [ex2WavePaper_eq_mul_apply, harc (-1) hmem]; norm_num
  have hx_deriv (y) : deriv (fun z ↦ ψP z (-1)) y =
      (Real.exp 2 : ℂ) * deriv (fun z ↦ ψ z (-1)) y := by
    rw [hx_scale]
    exact (((solvesVCNLS1D_iff ..).mp (solvesVCNLS1D_ex2 1 (-1) y (-1))).2.1.hasDerivAt.const_mul
      _).deriv
  have hxx_scale : deriv (fun y ↦ deriv (fun z ↦ ψP z (-1)) y) 0 =
      (Real.exp 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ z (-1)) y) 0 := by
    rw [funext hx_deriv]; exact (hdψ_xx.hasDerivAt.const_mul _).deriv
  have ht_ev : (fun τ ↦ ψP 0 τ) =ᶠ[𝓝 (-1)] fun τ ↦ (Real.exp (-2 * τ) : ℂ) * ψ 0 τ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem) fun τ hτ ↦ by
      dsimp only [ψP, ψ]; rw [ex2WavePaper_eq_mul_apply, harc τ hτ]; ring_nf
  have hexp_t : HasDerivAt (fun τ : ℝ ↦ (Real.exp (-2 * τ) : ℂ))
      ((-2 * Real.exp 2 : ℝ) : ℂ) (-1) := ((((hasDerivAt_id (-1 : ℝ)).const_mul
    (-2 : ℝ)).exp).congr_deriv (by simp only [id_eq]; ring_nf)).ofReal_comp
  have ht_deriv : deriv (fun τ ↦ ψP 0 τ) (-1) =
      ((-2 * Real.exp 2 : ℝ) : ℂ) * ψ 0 (-1) + (Real.exp 2 : ℂ) * deriv (fun τ ↦ ψ 0 τ) (-1) := by
    simpa [show (-2 : ℝ) * (-1) = 2 by norm_num] using
      ((hexp_t.mul hdψ_t.hasDerivAt).congr_of_eventuallyEq ht_ev).deriv
  have hψ_ne : ψ 0 (-1) ≠ 0 := by
    dsimp only [ψ]
    rw [SimilarityTransform1D.apply_def, ex2Transform_inv_sqrt_mu, rogueWaveIChi_def]
    refine mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      (Complex.exp_ne_zero _)) (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
      fun hz ↦ ?_)
    set B := ex2Transform.xi 0 (-1) + 6 * (-1 : ℝ) * ex2Transform.γ (-1)
    have hsin1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    have hu_pos : 0 < (1 + 3 * (-1 : ℝ)) * B * Real.sqrt 3 := mul_pos (by
      simp only [B, SimilarityTransform1D.xi_apply, ex2Transform, Real.sin_neg]; linarith)
      (by positivity)
    have hv_pos : 0 < ex2Transform.γ (-1) * (1 + 3 * (-1 : ℝ)) ^ 2 * Real.sqrt 3 := mul_pos (by
      simp only [ex2Transform, Real.sin_neg]; linarith) (by positivity)
    have hre := congrArg Complex.re hz
    simp only [add_re, sub_re, neg_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      Complex.div_ofReal_re, zero_re, mul_zero, zero_mul, sub_zero, add_zero] at hre
    linarith [div_neg_of_neg_of_pos (by linarith : -6 * (1 + 3 * (-1 : ℝ)) * B * Real.sqrt 3 -
      36 * ex2Transform.γ (-1) * (1 + 3 * (-1 : ℝ)) ^ 2 * Real.sqrt 3 - 3 < 0)
      (rogueWaveIDenom_pos (1 + 3 * (-1)) B (ex2Transform.γ (-1)))]
  have hψP_val := congr_fun hx_scale 0
  set N_P := ‖ex2WavePaper (rogueWaveIPhi 1 (-1)) 0 (-1)‖ ^ (2 * ex2Coeffs.s) +
    ‖ex2WavePaper (rogueWaveIChi 1 (-1)) 0 (-1)‖ ^ (2 * ex2Coeffs.s)
  set N_0 := ‖ex2Transform.apply (rogueWaveIPhi 1 (-1)) 0 (-1)‖ ^ (2 * ex2Coeffs.s) +
    ‖ex2Transform.apply (rogueWaveIChi 1 (-1)) 0 (-1)‖ ^ (2 * ex2Coeffs.s)
  dsimp only [ψP, ψ] at ht_deriv hxx_scale hx_deriv hψP_val
  rw [ht_deriv, hxx_scale, hx_deriv 0, hψP_val] at hpde_P
  simp only [ex2Coeffs, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hpde_ψ hpde_P
  have hcomb : ((-2 * I : ℂ) - ((Real.exp 2 * Real.cos (-1) * (N_P - N_0) : ℝ) : ℂ)) *
      ((Real.exp 2 : ℂ) * ψ 0 (-1)) = 0 := by
    dsimp only [ψ]; simp only [ofReal_sub, ofReal_mul, ofReal_neg, ofReal_ofNat, ofReal_zero,
      show (-2 : ℝ) * -1 = 2 by norm_num] at hpde_ψ hpde_P ⊢
    linear_combination hpde_P - (Real.exp 2 : ℂ) * hpde_ψ
  have him := congrArg Complex.im ((mul_eq_zero.mp hcomb).resolve_right
    (mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero 2)) hψ_ne))
  simp only [sub_im, mul_im, ofReal_im, I_im, I_re, zero_im, mul_zero, sub_zero, neg_im,
    mul_one] at him; norm_num at him
/-! ### 3. Gudermannian Type II Rogue Wave (`\ref{Ex3a}`–`\ref{Ex3b}`) -/
private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
private lemma isRiccatiSolution1D_of_hyperbolic {C : VCNLSCoefficients1D}
    {P : SimilarityTransform1D} {θ : ℝ → ℝ} {p r q k_b c_γ c_ε c_κ t : ℝ}
    (hμ_eq : P.μ = fun s ↦ Real.cosh (θ s) + r * Real.sinh (θ s)) (hM_ne : P.μ t ≠ 0)
    (hdθ : HasDerivAt θ (q * C.a t) t) (hδ_eq : P.δ = P.β)
    (hα_ev : P.α =ᶠ[𝓝 t] fun s ↦ p * (Real.sinh (θ s) / P.μ s))
    (hβ_ev : P.β =ᶠ[𝓝 t] fun s ↦ 1 / P.μ s) (hγ_ev : P.γ =ᶠ[𝓝 t] fun s ↦ c_γ * P.α s)
    (hε_ev : P.ε =ᶠ[𝓝 t] fun s ↦ c_ε * P.α s) (hκ_ev : P.κ =ᶠ[𝓝 t] fun s ↦ c_κ * P.α s)
    (hb : C.b t = k_b * C.a t) (hc : C.c t = 4 * C.a t) (hd : C.d t = 2 * C.a t)
    (hf : C.f t = 0) (hg : C.g t = 0) (hrq : r * q = 4) (hq : q = 4 * (r + p))
    (hkb : p * q + k_b = 0) (hkbr : k_b * r + 4 * p = 0)
    (hks : k_b * r ^ 2 + 8 * p * r + 4 * p ^ 2 + k_b = 0)
    (hγc : c_γ * (p * q) = 1) (hεc : c_ε * (p * q) = -2) (hκc : c_κ * (p * q) = -1) :
    IsRiccatiSolution1D C P (-1) t := by
  set S₀ := Real.sinh (θ t); set C₀ := Real.cosh (θ t); set M₀ := P.μ t
  have hM₀_def : M₀ = C₀ + r * S₀ := congr_fun hμ_eq t
  have hpyth : C₀ ^ 2 - S₀ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (θ t)
  have hdS : HasDerivAt (fun s ↦ Real.sinh (θ s)) (C₀ * (q * C.a t)) t :=
    (Real.hasDerivAt_sinh (θ t)).comp t hdθ
  have hdμ : HasDerivAt P.μ ((S₀ + r * C₀) * (q * C.a t)) t := by
    rw [hμ_eq]; exact (((Real.hasDerivAt_cosh (θ t)).comp t hdθ).add
      (hdS.const_mul r)).congr_deriv (by ring)
  have hdSM : HasDerivAt (fun s ↦ Real.sinh (θ s) / P.μ s) (q * C.a t / M₀ ^ 2) t :=
    (hdS.div hdμ hM_ne).congr_deriv (by
      rw [show P.μ t = M₀ from rfl]; field_simp [hM_ne]; rw [hM₀_def]
      linear_combination q * C.a t * hpyth)
  have hdα := (hdSM.const_mul p).congr_of_eventuallyEq hα_ev
  have hdβ : HasDerivAt P.β (-((S₀ + r * C₀) * (q * C.a t)) / M₀ ^ 2) t :=
    (((hasDerivAt_const t (1 : ℝ)).div hdμ hM_ne).congr_deriv
      (show _ = -((S₀ + r * C₀) * (q * C.a t)) / M₀ ^ 2 by rw [show P.μ t = M₀ from rfl]; ring)
      ).congr_of_eventuallyEq hβ_ev
  have hdγ := (hdα.const_mul c_γ).congr_of_eventuallyEq hγ_ev
  have hdε := (hdα.const_mul c_ε).congr_of_eventuallyEq hε_ev
  have hdκ := (hdα.const_mul c_κ).congr_of_eventuallyEq hκ_ev
  have hα_val : P.α t = p * (S₀ / M₀) := hα_ev.self_of_nhds
  have hβ_val : P.β t = 1 / M₀ := hβ_ev.self_of_nhds
  rw [isRiccatiSolution1D_iff, hδ_eq]
  refine ⟨hdα.differentiableAt, hdβ.differentiableAt, hdγ.differentiableAt, hdβ.differentiableAt,
    hdε.differentiableAt, hdκ.differentiableAt, hdμ.differentiableAt,
    by rw [hdα.deriv, hα_val, hb, hc]; field_simp [hM_ne]; rw [hM₀_def]
       linear_combination C.a t * hkb + C.a t * k_b * hpyth +
         2 * C.a t * C₀ * S₀ * hkbr + C.a t * S₀ ^ 2 * hks,
    by rw [hdβ.deriv, hα_val, hβ_val, hc]; field_simp [hM_ne]; rw [hM₀_def]
       linear_combination -C.a t * C₀ * hrq - C.a t * S₀ * hq,
    by rw [hdγ.deriv, hβ_val]; field_simp [hM_ne]; linear_combination C.a t * hγc,
    by rw [hdβ.deriv, hα_val, hβ_val, hc, hf, hg]; field_simp [hM_ne]; rw [hM₀_def]
       linear_combination -C.a t * C₀ * hrq - C.a t * S₀ * hq,
    by rw [hdε.deriv, hβ_val, hg]; field_simp [hM_ne]; linear_combination C.a t * hεc,
    by rw [hdκ.deriv, hβ_val, hg]; field_simp [hM_ne]; linear_combination C.a t * hκc,
    by rw [hdμ.deriv, hα_val, hd, show P.μ t = M₀ from rfl]; field_simp [hM_ne]; rw [hM₀_def]
       linear_combination C.a t * C₀ * hrq + C.a t * S₀ * hq⟩
/-- Variable-coefficient data for the Gudermannian hyperbolic 1D coupled VCNLS system. -/
noncomputable def ex3Coeffs : VCNLSCoefficients1D :=
  { a := fun t ↦ -(Real.cosh t)⁻¹ / 2, b := fun t ↦ -4 * (-(Real.cosh t)⁻¹ / 2),
    c := fun t ↦ 4 * (-(Real.cosh t)⁻¹ / 2), d := fun t ↦ 2 * (-(Real.cosh t)⁻¹ / 2),
    f := fun _ ↦ 0, g := fun _ ↦ 0, s := 1, h := fun t ↦ -2 * (Real.cosh t)⁻¹ /
      (-2 * Real.cosh (Real.sqrt 8 * gudermannian t) +
        Real.sqrt 2 * Real.sinh (Real.sqrt 8 * gudermannian t)) }
/-- Similarity transformation for the Gudermannian hyperbolic 1D coupled VCNLS system. -/
noncomputable def ex3Transform : SimilarityTransform1D :=
  { α := fun t ↦ 1 / (1 - Real.sqrt 2 * Real.coth (Real.sqrt 8 * gudermannian t)),
    β := fun t ↦ Real.sqrt 2 / (Real.sqrt 2 * Real.cosh (Real.sqrt 8 * gudermannian t) -
      Real.sinh (Real.sqrt 8 * gudermannian t)),
    γ := fun t ↦ 1 / (4 - 4 * Real.sqrt 2 * Real.coth (Real.sqrt 8 * gudermannian t)),
    δ := fun t ↦ Real.sqrt 2 / (Real.sqrt 2 * Real.cosh (Real.sqrt 8 * gudermannian t) -
      Real.sinh (Real.sqrt 8 * gudermannian t)),
    ε := fun t ↦ -(1 / (2 - Real.sqrt 8 * Real.coth (Real.sqrt 8 * gudermannian t))),
    κ := fun t ↦ -(1 / (4 - 4 * Real.sqrt 2 * Real.coth (Real.sqrt 8 * gudermannian t))),
    μ := fun t ↦ Real.cosh (Real.sqrt 8 * gudermannian t) -
      Real.sqrt 2 / 2 * Real.sinh (Real.sqrt 8 * gudermannian t) }
private lemma ex3_denom (t : ℝ) : Real.sqrt 2 * Real.cosh (Real.sqrt 8 * gudermannian t) -
    Real.sinh (Real.sqrt 8 * gudermannian t) = Real.sqrt 2 * ex3Transform.μ t := by
  dsimp [ex3Transform]
  linear_combination Real.sinh (Real.sqrt 8 * gudermannian t) / 2 * Real.sq_sqrt zero_le_two
private lemma continuous_ex3Mu : Continuous ex3Transform.μ := by
  have hθ : Continuous (fun s ↦ Real.sqrt 8 * gudermannian s) := continuous_const.mul
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_gudermannian s).continuousAt)
  exact (Real.continuous_cosh.comp hθ).sub (continuous_const.mul (Real.continuous_sinh.comp hθ))
/-- Riccati ODE verification for `ex3Coeffs` and `ex3Transform` with `l₀ = -1`. -/
theorem isRiccatiSolution1D_ex3 {t : ℝ} (ht : t ≠ 0) (hμ : 0 < ex3Transform.μ t) :
    IsRiccatiSolution1D ex3Coeffs ex3Transform (-1) t := by
  let θ (s : ℝ) := Real.sqrt 8 * gudermannian s
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hα_ev : ex3Transform.α =ᶠ[𝓝 t]
      fun s ↦ (-Real.sqrt 2 / 2) * (Real.sinh (θ s) / ex3Transform.μ s) :=
    Filter.eventually_of_mem ((isOpen_ne.inter (isOpen_lt continuous_const
      continuous_ex3Mu)).mem_nhds ⟨ht, hμ⟩) fun s ⟨hs, hsM⟩ ↦ by
        have hSs : Real.sinh (θ s) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero (by positivity)
          (gudermannian_eq_zero_iff.not.mpr hs))
        have h1' : 1 - Real.sqrt 2 * Real.coth (θ s) =
            (Real.sinh (θ s) - Real.sqrt 2 * Real.cosh (θ s)) / Real.sinh (θ s) := by
          rw [Real.coth_def]; field_simp [hSs]
        have h2 : Real.sinh (θ s) - Real.sqrt 2 * Real.cosh (θ s) =
            -Real.sqrt 2 * ex3Transform.μ s := by
          dsimp [ex3Transform, θ]; linear_combination -Real.sinh (θ s) / 2 * hsq2
        change 1 / (1 - Real.sqrt 2 * Real.coth (θ s)) = _
        rw [h1', h2]; field_simp [hSs, hsM.ne', hrt2_ne]; linear_combination hsq2
  exact isRiccatiSolution1D_of_hyperbolic (p := -Real.sqrt 2 / 2) (r := -Real.sqrt 2 / 2)
    (q := -4 * Real.sqrt 2) (k_b := -4) (c_γ := 1 / 4) (c_ε := -1 / 2) (c_κ := -1 / 4)
    (funext fun s ↦ by dsimp [ex3Transform, θ]; ring) hμ.ne'
    (((hasDerivAt_gudermannian t).const_mul (Real.sqrt 8)).congr_deriv
      (by rw [sqrt_eight_eq]; dsimp [ex3Coeffs]; ring)) rfl hα_ev
    (.of_forall fun s ↦ by
      change Real.sqrt 2 / (Real.sqrt 2 * Real.cosh (θ s) - Real.sinh (θ s)) = _
      rw [ex3_denom s, div_mul_eq_div_div, div_self hrt2_ne])
    (.of_forall fun s ↦ by dsimp [ex3Transform]; field_simp)
    (.of_forall fun s ↦ by dsimp [ex3Transform]; rw [sqrt_eight_eq]; field_simp)
    (.of_forall fun s ↦ by dsimp [ex3Transform]; field_simp) rfl rfl rfl rfl rfl
    (by linear_combination 2 * hsq2) (by ring) (by linear_combination 2 * hsq2) (by ring)
    (by linear_combination 2 * hsq2) (by linear_combination hsq2 / 2)
    (by linear_combination -hsq2) (by linear_combination -hsq2 / 2)
/-- Similarity-transformed type II rogue wave solution for the Gudermannian VCNLS system. -/
theorem solvesVCNLS1D_ex3 (d₂ q x : ℝ) {t : ℝ} (ht : t ≠ 0) (hμ : 0 < ex3Transform.μ t) :
    SolvesVCNLS1D ex3Coeffs (ex3Transform.apply (rogueWaveIIChi d₂ q))
      (ex3Transform.apply (rogueWaveIIPhi d₂ q)) x t := by
  refine solvesVCNLS1D_of_solvesManakov1D rfl (isRiccatiSolution1D_ex3 ht hμ) hμ ?_
    fun ξ ↦ solvesManakov1D_rogueWaveII d₂ q ξ _
  have hden1 : -2 * Real.cosh (Real.sqrt 8 * gudermannian t) +
      Real.sqrt 2 * Real.sinh (Real.sqrt 8 * gudermannian t) = -2 * ex3Transform.μ t := by
    dsimp [ex3Transform]; ring
  dsimp [ex3Coeffs, ex3Transform]; rw [hden1, ex3_denom t]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hμ.ne']; dsimp [ex3Transform]; ring
/-- Non-vacuity of the Gudermannian domain hypotheses near `0`. -/
theorem ex3_domain_nonempty_nhds_zero :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ, t ≠ 0 → 0 < ex3Transform.μ t := by
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (continuous_ex3Mu.continuousAt.eventually
    (Ioi_mem_nhds (by simp [ex3Transform] : (0 : ℝ) < ex3Transform.μ 0)))
  exact ⟨δ, hδ, fun t ht _ ↦ hmem (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩)⟩
/-! ### 4. Polynomial-Trigonometric Type II Rogue Wave (`\ref{Ex4a}`–`\ref{Ex4b}`) -/
/-- Auxiliary phase argument `θ(t) = √8 * t * cos t + √2 * (t^2 - 1) * sin t`. -/
noncomputable def ex4Theta (t : ℝ) : ℝ :=
  Real.sqrt 8 * t * Real.cos t + Real.sqrt 2 * (t ^ 2 - 1) * Real.sin t
/-- Unfolding formula for `ex4Theta`. -/
theorem ex4Theta_def (t : ℝ) :
    ex4Theta t = Real.sqrt 8 * t * Real.cos t + Real.sqrt 2 * (t ^ 2 - 1) * Real.sin t := rfl
/-- Origin value `ex4Theta 0 = 0`. -/
@[simp] theorem ex4Theta_zero : ex4Theta 0 = 0 := by simp [ex4Theta_def]
/-- Derivative `HasDerivAt ex4Theta (√2 * (1 + t^2) * cos t) t`. -/
theorem hasDerivAt_ex4Theta (t : ℝ) :
    HasDerivAt ex4Theta (Real.sqrt 2 * (1 + t ^ 2) * Real.cos t) t :=
  ((((hasDerivAt_id t).const_mul (Real.sqrt 8)).mul (Real.hasDerivAt_cos t)).add
    ((((hasDerivAt_pow 2 t).sub_const 1).const_mul (Real.sqrt 2)).mul
      (Real.hasDerivAt_sin t)) |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
    (by rw [sqrt_eight_eq]; simp only [id_eq]; push_cast; ring)
/-- Similarity transformation for the polynomial-trigonometric 1D coupled VCNLS system. -/
noncomputable def ex4Transform : SimilarityTransform1D :=
  { α := fun t ↦ 1 / (-2 + Real.sqrt 2 * Real.coth (ex4Theta t)),
    β := fun t ↦ 1 / (Real.cosh (ex4Theta t) - Real.sqrt 2 * Real.sinh (ex4Theta t)),
    γ := fun t ↦ 1 / (4 - Real.sqrt 8 * Real.coth (ex4Theta t)),
    δ := fun t ↦ 1 / (Real.cosh (ex4Theta t) - Real.sqrt 2 * Real.sinh (ex4Theta t)),
    ε := fun t ↦ 1 / (-2 + Real.sqrt 2 * Real.coth (ex4Theta t)),
    κ := fun t ↦ 1 / (-4 + Real.sqrt 8 * Real.coth (ex4Theta t)),
    μ := fun t ↦ Real.cosh (ex4Theta t) - Real.sqrt 2 * Real.sinh (ex4Theta t) }
/-- Repaired focusing variable-coefficient data with `h(t) = -2 * a(t) / ex4Transform.μ t`. -/
noncomputable def ex4Coeffs : VCNLSCoefficients1D :=
  { a := fun t ↦ -(1 + t ^ 2) * Real.cos t / 2, b := fun t ↦ 2 * (-(1 + t ^ 2) * Real.cos t / 2),
    c := fun t ↦ 4 * (-(1 + t ^ 2) * Real.cos t / 2), f := fun _ ↦ 0, g := fun _ ↦ 0, s := 1,
    d := fun t ↦ 2 * (-(1 + t ^ 2) * Real.cos t / 2),
    h := fun t ↦ -2 * (-(1 + t ^ 2) * Real.cos t / 2) / ex4Transform.μ t }
/-- Literal variable-coefficient data with `h(t) = 2 * a(t) / ex4Transform.μ t`. -/
noncomputable def ex4CoeffsPaper : VCNLSCoefficients1D :=
  { ex4Coeffs with h := fun t ↦ 2 * (-(1 + t ^ 2) * Real.cos t / 2) / ex4Transform.μ t }
private lemma continuous_ex4Theta : Continuous ex4Theta :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_ex4Theta s).continuousAt
private lemma continuous_ex4Mu : Continuous ex4Transform.μ :=
  (Real.continuous_cosh.comp continuous_ex4Theta).sub
    (continuous_const.mul (Real.continuous_sinh.comp continuous_ex4Theta))
/-- Riccati ODE verification for `ex4Coeffs` and `ex4Transform` with `l₀ = -1`. -/
theorem isRiccatiSolution1D_ex4 {t : ℝ} (hθ : ex4Theta t ≠ 0) (hμ : 0 < ex4Transform.μ t) :
    IsRiccatiSolution1D ex4Coeffs ex4Transform (-1) t := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hα_ev : ex4Transform.α =ᶠ[𝓝 t]
      fun s ↦ (Real.sqrt 2 / 2) * (Real.sinh (ex4Theta s) / ex4Transform.μ s) :=
    Filter.eventually_of_mem (((isOpen_ne.preimage continuous_ex4Theta).inter
      (isOpen_lt continuous_const continuous_ex4Mu)).mem_nhds ⟨hθ, hμ⟩) fun s ⟨hs, hsM⟩ ↦ by
        have hSs : Real.sinh (ex4Theta s) ≠ 0 := Real.sinh_ne_zero.mpr hs
        have h1 : -2 + Real.sqrt 2 * Real.coth (ex4Theta s) =
            Real.sqrt 2 * ex4Transform.μ s / Real.sinh (ex4Theta s) := by
          rw [Real.coth_def]; change _ = Real.sqrt 2 * (Real.cosh (ex4Theta s) -
            Real.sqrt 2 * Real.sinh (ex4Theta s)) / Real.sinh (ex4Theta s)
          field_simp [hSs]; linear_combination Real.sinh (ex4Theta s) * hsq2
        change 1 / (-2 + Real.sqrt 2 * Real.coth (ex4Theta s)) = _
        rw [h1]; field_simp [hSs, hsM.ne', hrt2_ne]; linear_combination -hsq2
  exact isRiccatiSolution1D_of_hyperbolic (p := Real.sqrt 2 / 2) (r := -Real.sqrt 2)
    (q := -2 * Real.sqrt 2) (k_b := 2) (c_γ := -1 / 2) (c_ε := 1) (c_κ := 1 / 2)
    (funext fun s ↦ by dsimp [ex4Transform]; ring) hμ.ne'
    ((hasDerivAt_ex4Theta t).congr_deriv (by dsimp [ex4Coeffs]; ring)) rfl hα_ev
    (.of_forall fun _ ↦ rfl) (.of_forall fun s ↦ by
      dsimp [ex4Transform]; rw [sqrt_eight_eq, div_mul_div_comm, ← neg_div_neg_eq]
      congr 1 <;> ring)
    (.of_forall fun s ↦ by dsimp [ex4Transform]; ring) (.of_forall fun s ↦ by
      dsimp [ex4Transform]; rw [sqrt_eight_eq, div_mul_div_comm]; congr 1 <;> ring)
    rfl rfl rfl rfl rfl (by linear_combination 2 * hsq2) (by ring) (by linear_combination -hsq2)
    (by ring) (by linear_combination -hsq2) (by linear_combination hsq2 / 2)
    (by linear_combination -hsq2) (by linear_combination -hsq2 / 2)
/-- Similarity-transformed type II rogue wave solution for the repaired system `ex4Coeffs`. -/
theorem solvesVCNLS1D_ex4 (d₂ q x : ℝ) {t : ℝ} (hθ : ex4Theta t ≠ 0)
    (hμ : 0 < ex4Transform.μ t) :
    SolvesVCNLS1D ex4Coeffs (ex4Transform.apply (rogueWaveIIChi d₂ q))
      (ex4Transform.apply (rogueWaveIIPhi d₂ q)) x t :=
  solvesVCNLS1D_of_solvesManakov1D rfl (isRiccatiSolution1D_ex4 hθ hμ) hμ (by
    change -2 * ex4Coeffs.a t / ex4Transform.μ t = _ * (1 / ex4Transform.μ t) ^ 2 * _
    field_simp [hμ.ne']) fun ξ ↦ solvesManakov1D_rogueWaveII d₂ q ξ _
/-- Defocusing (`l₀ = -1`, `lam = 2`, `s = 1`) similarity reduction for `ex4CoeffsPaper`. -/
theorem solvesVCNLS1D_ex4Paper_of_defocusing {χ φ : ℝ → ℝ → ℂ} (x : ℝ) {t : ℝ}
    (hθ : ex4Theta t ≠ 0) (hμ : 0 < ex4Transform.μ t)
    (hDefoc : ∀ ξ, SolvesConstNLS1D (-1) 2 1 χ φ ξ (ex4Transform.γ t)) :
    SolvesVCNLS1D ex4CoeffsPaper (ex4Transform.apply χ) (ex4Transform.apply φ) x t :=
  solvesVCNLS1D_cubic_of_solvesConstNLS1D rfl (Or.inr rfl) (isRiccatiSolution1D_ex4 hθ hμ) hμ
    (by change 2 * ex4CoeffsPaper.a t / ex4Transform.μ t = _ * (1 / ex4Transform.μ t) ^ 2 * _
        field_simp [hμ.ne']) hDefoc
private lemma rogueWaveII_ne_zero_of_tau_ne_zero {d₂ q ξ τ : ℝ} (hA : d₂ + 3 * q ≠ 0)
    (hτ : τ ≠ 0) : rogueWaveIIChi d₂ q ξ τ ≠ 0 ∨ rogueWaveIIPhi d₂ q ξ τ ≠ 0 := by
  by_contra hboth; push Not at hboth; rcases hboth with ⟨hχ, hφ⟩
  set A := d₂ + 3 * q; set B := ξ + 6 * q * τ; set D := rogueWaveIIDenom A B τ
  have hD_c : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rogueWaveIIDenom_pos A B τ).ne'
  rw [rogueWaveIIChi_def] at hχ; rw [rogueWaveIIPhi_def] at hφ
  have hz1 := (mul_eq_zero.mp ((mul_eq_zero.mp hχ).resolve_right
    (Complex.exp_ne_zero _))).resolve_left (ofReal_ne_zero.mpr hA)
  have hz2 := (mul_eq_zero.mp ((mul_eq_zero.mp hφ).resolve_right
    (Complex.exp_ne_zero _))).resolve_left (ofReal_ne_zero.mpr hA)
  have hz_sum : ((rogueWaveIIG1 A B τ + rogueWaveIIG2 A B τ - 2 * D : ℝ) : ℂ) +
      I * ((rogueWaveIIH1 A B τ + rogueWaveIIH2 A B τ : ℝ) : ℂ) = 0 := by
    change -1 - I * (Real.sqrt 3 : ℂ) +
      ((rogueWaveIIG1 A B τ : ℂ) + I * (rogueWaveIIH1 A B τ : ℂ)) / (D : ℂ) = 0 at hz1
    change -1 + I * (Real.sqrt 3 : ℂ) +
      ((rogueWaveIIG2 A B τ : ℂ) + I * (rogueWaveIIH2 A B τ : ℂ)) / (D : ℂ) = 0 at hz2
    push_cast; field_simp [hD_c] at hz1 hz2; linear_combination hz1 + hz2
  have hHsum : rogueWaveIIH1 A B τ + rogueWaveIIH2 A B τ = 0 := by
    simpa using congrArg Complex.im hz_sum
  rw [rogueWaveIIH1_def, rogueWaveIIH2_def] at hHsum
  have hfac : 24 * A ^ 2 * τ *
      (2 * (Real.sqrt 3 * A * B + 2) ^ 2 + 1 + 72 * A ^ 4 * τ ^ 2) = 0 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination hHsum + 48 * A ^ 4 * B ^ 2 * τ * hsq3
  have hpos : 0 < 2 * (Real.sqrt 3 * A * B + 2) ^ 2 + 1 + 72 * A ^ 4 * τ ^ 2 := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hA)) hτ) hpos.ne' hfac
private lemma ex4_strictMono_Icc : StrictMonoOn ex4Theta (Set.Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1)
    (fun s _ ↦ (hasDerivAt_ex4Theta s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Icc] at hs; rw [(hasDerivAt_ex4Theta s).deriv]
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three, hs.1], by linarith [Real.pi_gt_three, hs.2]⟩
  positivity
/-- Refutation of the type II rogue wave pair under `ex4CoeffsPaper` at `x = 0, t = 1 / 10`. -/
theorem not_solvesVCNLS1D_ex4Paper :
    ex4Theta (1 / 10) ≠ 0 ∧ 0 < ex4Transform.μ (1 / 10) ∧
      ¬ SolvesVCNLS1D ex4CoeffsPaper (ex4Transform.apply (rogueWaveIIChi 1 (-1)))
          (ex4Transform.apply (rogueWaveIIPhi 1 (-1))) 0 (1 / 10) := by
  have hθ_pos : 0 < ex4Theta (1 / 10) := ex4Theta_zero ▸ ex4_strictMono_Icc
    (by norm_num) (by norm_num : (1 / 10 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num)
  have hθ_ne : ex4Theta (1 / 10) ≠ 0 := hθ_pos.ne'
  have hμ_pos : 0 < ex4Transform.μ (1 / 10) := by
    set θ := ex4Theta (1 / 10)
    have hrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (x := 1 / 10) (by norm_num)
      (by linarith [Real.pi_gt_three])
    have hθ_lt : θ < 3 / 10 := by
      dsimp [θ, ex4Theta]; rw [sqrt_eight_eq]
      nlinarith [Real.cos_le_one (1 / 10), mul_pos (Real.sqrt_pos.mpr zero_lt_two) hsin_pos]
    have h1 : (7 / 10 : ℝ) < Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
    have h2 : Real.exp θ < 10 / 7 := by
      have hp : Real.exp θ * Real.exp (-θ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos θ]
    change 0 < Real.cosh θ - Real.sqrt 2 * Real.sinh θ; rw [Real.cosh_eq, Real.sinh_eq]
    have hsinh_nonneg : 0 ≤ (Real.exp θ - Real.exp (-θ)) / 2 := by
      linarith [Real.one_le_exp hθ_pos.le, Real.exp_le_one_iff.mpr (by linarith : -θ ≤ 0)]
    have hm := mul_le_mul hrt2_lt.le (by linarith : (Real.exp θ - Real.exp (-θ)) / 2 ≤ 51 / 140)
      hsinh_nonneg (by norm_num)
    linarith [Real.exp_pos θ, Real.exp_pos (-θ)]
  refine ⟨hθ_ne, hμ_pos, fun hp ↦ ?_⟩
  let ψ := ex4Transform.apply (rogueWaveIIChi 1 (-1))
  let φ := ex4Transform.apply (rogueWaveIIPhi 1 (-1))
  rcases (solvesVCNLS1D_iff ..).mp (solvesVCNLS1D_ex4 1 (-1) 0 hθ_ne hμ_pos) with
    ⟨_, _, _, _, _, _, hp_ψ1, hp_φ1⟩
  rcases (solvesVCNLS1D_iff ..).mp hp with ⟨_, _, _, _, _, _, hp_ψ2, hp_φ2⟩
  change I * deriv (fun τ ↦ ψ 0 τ) (1 / 10) = _ at hp_ψ1 hp_ψ2
  change I * deriv (fun τ ↦ φ 0 τ) (1 / 10) = _ at hp_φ1 hp_φ2
  dsimp [ex4Coeffs, ex4CoeffsPaper] at hp_ψ1 hp_φ1 hp_ψ2 hp_φ2
  set a₀ := -(1 + (1 / 10 : ℝ) ^ 2) * Real.cos (1 / 10) / 2; set M₀ := ex4Transform.μ (1 / 10)
  set N₀ := ‖φ 0 (1 / 10)‖ ^ (2 * (1 : ℝ)) + ‖ψ 0 (1 / 10)‖ ^ (2 * (1 : ℝ))
  have ha₀_ne : a₀ ≠ 0 := by
    dsimp [a₀]; linarith [Real.cos_pos_of_mem_Ioo (x := 1 / 10)
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
  have hγ_ne : ex4Transform.γ (1 / 10) ≠ 0 := one_div_ne_zero fun h0 ↦ by
    have hS := Real.sinh_ne_zero.mpr hθ_ne
    have h1 : (4 - Real.sqrt 8 * Real.coth (ex4Theta (1 / 10))) * Real.sinh (ex4Theta (1 / 10)) =
        -2 * Real.sqrt 2 * M₀ := by
      rw [Real.coth_def, sqrt_eight_eq]; dsimp [M₀, ex4Transform]; field_simp [hS]
      linear_combination -2 * Real.sinh (ex4Theta (1 / 10)) * Real.sq_sqrt zero_le_two
    rw [h0, zero_mul] at h1
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr zero_lt_two).ne')
      hμ_pos.ne' h1.symm
  have hinv_pos : 0 < (Real.sqrt M₀)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hμ_pos)
  have hnorm_pos : 0 < ‖ψ 0 (1 / 10)‖ ∨ 0 < ‖φ 0 (1 / 10)‖ :=
    (rogueWaveII_ne_zero_of_tau_ne_zero (d₂ := 1) (q := -1) (by norm_num) hγ_ne).imp
      (fun _ ↦ by dsimp [ψ]; rw [SimilarityTransform1D.norm_apply]; positivity)
      (fun _ ↦ by dsimp [φ]; rw [SimilarityTransform1D.norm_apply]; positivity)
  have hN₀_pos : 0 < N₀ := by
    dsimp [N₀]; norm_num
    exact hnorm_pos.elim (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos h1))
      (fun h2 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos h2) (sq_nonneg _))
  have hcoef_ne : (((4 * a₀ / M₀) * N₀ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) ha₀_ne) hμ_pos.ne') hN₀_pos.ne')
  exact hnorm_pos.elim
    (fun h1 ↦ mul_ne_zero hcoef_ne (norm_pos_iff.mp h1) (by
      have hsub := sub_eq_zero.mpr (hp_ψ1.symm.trans hp_ψ2); push_cast at hsub ⊢
      linear_combination -hsub))
    (fun h2 ↦ mul_ne_zero hcoef_ne (norm_pos_iff.mp h2) (by
      have hsub := sub_eq_zero.mpr (hp_φ1.symm.trans hp_φ2); push_cast at hsub ⊢
      linear_combination -hsub))
/-- Non-vacuity of the polynomial-trigonometric domain hypotheses near `0`. -/
theorem ex4_domain_nonempty_nhds_zero :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) δ, t ≠ 0 → ex4Theta t ≠ 0 ∧ 0 < ex4Transform.μ t := by
  obtain ⟨δ₁, hδ₁, hmem⟩ := Metric.eventually_nhds_iff.mp
    (continuous_ex4Mu.continuousAt.eventually
      (Ioi_mem_nhds (by simp [ex4Transform] : (0 : ℝ) < ex4Transform.μ 0)))
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun t ht ht0 ↦ ⟨fun hz ↦ ht0
    (ex4_strictMono_Icc.injOn ⟨by linarith [ht.1, min_le_right δ₁ 1],
      by linarith [ht.2, min_le_right δ₁ 1]⟩ (by norm_num) (hz.trans ex4Theta_zero.symm)),
    hmem (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;>
      linarith [ht.1, ht.2, min_le_left δ₁ 1])⟩⟩

end Papers.arxiv_2310_14440
