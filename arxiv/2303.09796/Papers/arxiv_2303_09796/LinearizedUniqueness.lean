module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher, William Rundell,
   "Nonlinearity parameter imaging in the frequency domain", arXiv:2303.09796,
   https://arxiv.org/abs/2303.09796. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09796.Defs
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Linearized Uniqueness and Generalized Hankel Linear Independence

This module formalizes Section 3 (Part 2) and the Appendix of Kaltenbacher & Rundell
(`arXiv:2303.09796`, Eqns. (21)–(26), Lemma 3.1 `lem:linindep`, Theorem 3.1
`thm:linearizeduniqueness`), together with a counterexample demonstrating the exponent typo in
the unamended version of Eq. (25):

1. **Characteristic Quadratics & Vieta Root Relations (Appendix lines 500–528)**:
   `charQuadPoly`, `charQuadPolyC`, the reciprocal relation at `t = ((m + 1 : ℂ))⁻¹`, and Vieta's
   root-pair uniqueness criterion `vieta_root_pair_ratios` showing `{t₊, t₋} = {s₊, s₋}` implies
   `ρ₁ / lam₁ = ρ₂ / lam₂` and `μ₁ / lam₁ = μ₂ / lam₂` (exponent `1`, correcting `2` in Eq. (25)).
2. **Generalized Hankel Linear Independence (`lem:linindep`, `linearized_hankel_coeff_eq_zero`)**:
   Holomorphic entire-product proof via `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` at
   `t = 0` along `t_m = ((m + 1 : ℂ))⁻¹ → 0`, plus `diagonalDamping_satisfies_rootDisjointness`.
3. **Linearized Uniqueness (`thm:linearizeduniqueness`, `linearizedForward_injective_at_zero`)**:
   Injectivity of the linearized all-at-once operator `F'(0, p̂₀)` at `η₀ = 0` for separable
   time-periodic excitations `p̂_{0,m}(x) = φ(x) ψ_m` on `M = ∞` under boundary trace linear
   independence (Eq. (24)) and simultaneous eigenbasis diagonalization.
4. **Errata Counterexample (`counterexample_unamended_eqn25`)**:
   Explicit distinct positive sequences satisfying the unamended Eq. (25) with exponent `2` for
   which the generalized Hankel matrix has a non-trivial kernel element `(2, -4, 0, 0, ...)`.
-/

open Filter Topology Metric Complex
open scoped BigOperators

namespace Papers.arxiv_2303_09796

public section

/-! ### 1. Characteristic Quadratics and Vieta Root Relations (Appendix lines 500–528) -/

/-- Characteristic quadratic polynomial `w_j(t) = -μ ω² + c² λ t² + i ω ρ t`
with real spectral parameters `(μ, λ, ρ)` (Appendix line 501). -/
noncomputable def charQuadPoly (ω c μ lam ρ : ℝ) (t : ℂ) : ℂ :=
  -(μ : ℂ) * (ω : ℂ) ^ 2 + (c : ℂ) ^ 2 * (lam : ℂ) * t ^ 2 +
    Complex.I * (ω : ℂ) * (ρ : ℂ) * t

theorem charQuadPoly_def (ω c μ lam ρ : ℝ) (t : ℂ) :
    charQuadPoly ω c μ lam ρ t =
      -(μ : ℂ) * (ω : ℂ) ^ 2 + (c : ℂ) ^ 2 * (lam : ℂ) * t ^ 2 +
        Complex.I * (ω : ℂ) * (ρ : ℂ) * t := by
  simp [charQuadPoly]

/-- Complex-coefficient characteristic quadratic polynomial
`w_j(t) = -μ ω² + c² λ t² + i ω ρ t` for `(μ, λ, ρ) ∈ ℂ³` (Lemma 3.1 & Appendix line 501). -/
noncomputable def charQuadPolyC (ω c : ℝ) (μ lam ρ : ℂ) (t : ℂ) : ℂ :=
  -μ * (ω : ℂ) ^ 2 + (c : ℂ) ^ 2 * lam * t ^ 2 + Complex.I * (ω : ℂ) * ρ * t

theorem charQuadPolyC_def (ω c : ℝ) (μ lam ρ : ℂ) (t : ℂ) :
    charQuadPolyC ω c μ lam ρ t =
      -μ * (ω : ℂ) ^ 2 + (c : ℂ) ^ 2 * lam * t ^ 2 + Complex.I * (ω : ℂ) * ρ * t := by
  simp [charQuadPolyC]

theorem charQuadPoly_eq_charQuadPolyC (ω c μ lam ρ : ℝ) (t : ℂ) :
    charQuadPoly ω c μ lam ρ t = charQuadPolyC ω c (μ : ℂ) (lam : ℂ) (ρ : ℂ) t := by
  simp [charQuadPoly, charQuadPolyC]

/-- Reciprocal harmonic identity connecting the `(m + 1)`-st modal denominator in Lemma 3.1
to `w_j((m + 1)⁻¹)` (Appendix lines 503–505). -/
theorem harmonic_denom_inv_eq_charQuadPolyC_inv (ω c : ℝ) (μ lam ρ : ℂ) (m : ℕ) :
    ((m + 1 : ℂ) ^ 2) /
      (-((m + 1 : ℂ) ^ 2) * (ω : ℂ) ^ 2 * μ + (c : ℂ) ^ 2 * lam +
        Complex.I * (m + 1 : ℂ) * (ω : ℂ) * ρ) =
      (charQuadPolyC ω c μ lam ρ (((m + 1 : ℂ))⁻¹))⁻¹ := by
  have hm : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
  rw [charQuadPolyC_def]
  have hfac :
      -μ * (ω : ℂ) ^ 2 + (c : ℂ) ^ 2 * lam * (((m + 1 : ℂ))⁻¹) ^ 2 +
        Complex.I * (ω : ℂ) * ρ * ((m + 1 : ℂ))⁻¹ =
      (-((m + 1 : ℂ) ^ 2) * (ω : ℂ) ^ 2 * μ + (c : ℂ) ^ 2 * lam +
        Complex.I * (m + 1 : ℂ) * (ω : ℂ) * ρ) * (((m + 1 : ℂ) ^ 2))⁻¹ := by
    field_simp [hm]
  rw [hfac, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

/-- Non-vanishing of `w_j((m + 1)⁻¹)` implies non-vanishing of the `(m + 1)`-st denominator. -/
theorem harmonic_denom_ne_zero_of_charQuadPolyC_ne_zero {ω c : ℝ} {μ lam ρ : ℂ} {m : ℕ}
    (h : charQuadPolyC ω c μ lam ρ (((m + 1 : ℂ))⁻¹) ≠ 0) :
    -((m + 1 : ℂ) ^ 2) * (ω : ℂ) ^ 2 * μ + (c : ℂ) ^ 2 * lam +
      Complex.I * (m + 1 : ℂ) * (ω : ℂ) * ρ ≠ 0 := by
  intro hzero
  have heq := harmonic_denom_inv_eq_charQuadPolyC_inv ω c μ lam ρ m
  rw [hzero, div_zero] at heq
  exact inv_ne_zero h heq.symm

/-- Existence of a complex root pair `(t_plus, t_minus)` factoring `charQuadPolyC ω c μ lam ρ`
whenever `c ≠ 0` and `lam ≠ 0` (Appendix line 513). -/
theorem charQuadPolyC_exists_root_pair {ω c : ℝ} (hc : c ≠ 0) (μ : ℂ) {lam : ℂ} (hlam : lam ≠ 0)
    (ρ : ℂ) :
    ∃ t_plus t_minus : ℂ, ∀ t : ℂ,
      charQuadPolyC ω c μ lam ρ t = (c : ℂ) ^ 2 * lam * (t - t_plus) * (t - t_minus) := by
  let A : ℂ := (c : ℂ) ^ 2 * lam
  let B : ℂ := Complex.I * (ω : ℂ) * ρ
  let C : ℂ := -μ * (ω : ℂ) ^ 2
  have hA : A ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc)) hlam
  let P : Polynomial ℂ :=
    Polynomial.C C + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2
  have hdeg : P.natDegree = 2 := by
    dsimp [P]
    compute_degree!
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  obtain ⟨t_plus, ht_plus⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree hP_ne, hdeg]
    decide)
  have hroot : C + A * t_plus ^ 2 + B * t_plus = 0 := by
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow] at ht_plus
    linear_combination ht_plus
  refine ⟨t_plus, -(B * A⁻¹) - t_plus, fun t ↦ ?_⟩
  rw [charQuadPolyC_def]
  change C + A * t ^ 2 + B * t = A * (t - t_plus) * (t - (-(B * A⁻¹) - t_plus))
  have hA_inv : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  calc
    C + A * t ^ 2 + B * t
        = (C + A * t ^ 2 + B * t) - (C + A * t_plus ^ 2 + B * t_plus) +
            (t - t_plus) * B * (A * A⁻¹ - 1) := by
          rw [hroot, hA_inv]
          ring
    _ = A * (t - t_plus) * (t - (-(B * A⁻¹) - t_plus)) := by
          ring

private lemma pair_set_eq_imp_sum_and_mul_eq {a b x y : ℂ}
    (h : ({a, b} : Set ℂ) = {x, y}) : a + b = x + y ∧ a * b = x * y := by
  have hx : x ∈ ({a, b} : Set ℂ) := h ▸ Set.mem_insert x {y}
  have hy : y ∈ ({a, b} : Set ℂ) := h ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
  have ha : a ∈ ({x, y} : Set ℂ) := h.symm ▸ Set.mem_insert a {b}
  have hb : b ∈ ({x, y} : Set ℂ) := h.symm ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ha hb
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  all_goals
    try subst h1
    try subst h2
    first
    | exact ⟨rfl, rfl⟩
    | exact ⟨add_comm _ _, mul_comm _ _⟩

/-- **Vieta's Root-Pair Identity (Corrected Eq. (25), Appendix lines 520–525)**:
If two characteristic quadratics `charQuadPolyC ω c μ₁ lam₁ ρ₁` and `charQuadPolyC ω c μ₂ lam₂ ρ₂`
(`ω ≠ 0`, `c ≠ 0`, `lam₁ ≠ 0`, `lam₂ ≠ 0`) have the same root multiset
`{t_plus, t_minus} = {s_plus, s_minus}`, then `ρ₁ / lam₁ = ρ₂ / lam₂` AND
`μ₁ / lam₁ = μ₂ / lam₂` (exponent `1` on `lam`, correcting `2` in the unamended Eq. (25) of
`arXiv:2303.09796`). -/
theorem vieta_root_pair_ratios {ω c : ℝ} {μ₁ lam₁ ρ₁ μ₂ lam₂ ρ₂ t_plus t_minus s_plus s_minus : ℂ}
    (hω : ω ≠ 0) (hc : c ≠ 0) (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (ht : ∀ t : ℂ,
      charQuadPolyC ω c μ₁ lam₁ ρ₁ t = (c : ℂ) ^ 2 * lam₁ * (t - t_plus) * (t - t_minus))
    (hs : ∀ t : ℂ,
      charQuadPolyC ω c μ₂ lam₂ ρ₂ t = (c : ℂ) ^ 2 * lam₂ * (t - s_plus) * (t - s_minus))
    (hroots : ({t_plus, t_minus} : Set ℂ) = {s_plus, s_minus}) :
    ρ₁ / lam₁ = ρ₂ / lam₂ ∧ μ₁ / lam₁ = μ₂ / lam₂ := by
  obtain ⟨hsum, hmul⟩ := pair_set_eq_imp_sum_and_mul_eq hroots
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hA₁ : (c : ℂ) ^ 2 * lam₁ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcc) hlam₁
  have hA₂ : (c : ℂ) ^ 2 * lam₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcc) hlam₂
  have h_prod1 : t_plus * t_minus = -μ₁ * (ω : ℂ) ^ 2 / ((c : ℂ) ^ 2 * lam₁) := by
    have h0 := ht 0
    simp only [charQuadPolyC_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_sub] at h0
    rw [eq_div_iff hA₁]
    linear_combination -h0
  have h_prod2 : s_plus * s_minus = -μ₂ * (ω : ℂ) ^ 2 / ((c : ℂ) ^ 2 * lam₂) := by
    have h0 := hs 0
    simp only [charQuadPolyC_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_sub] at h0
    rw [eq_div_iff hA₂]
    linear_combination -h0
  have h_sum1 : t_plus + t_minus = -Complex.I * (ω : ℂ) * ρ₁ / ((c : ℂ) ^ 2 * lam₁) := by
    have h1 := ht 1
    have hm1 := ht (-1)
    simp only [charQuadPolyC_def] at h1 hm1
    rw [eq_div_iff hA₁]
    linear_combination (h1 - hm1) / 2
  have h_sum2 : s_plus + s_minus = -Complex.I * (ω : ℂ) * ρ₂ / ((c : ℂ) ^ 2 * lam₂) := by
    have h1 := hs 1
    have hm1 := hs (-1)
    simp only [charQuadPolyC_def] at h1 hm1
    rw [eq_div_iff hA₂]
    linear_combination (h1 - hm1) / 2
  constructor
  · rw [h_sum1, h_sum2, div_eq_div_iff hA₁ hA₂] at hsum
    rw [div_eq_div_iff hlam₁ hlam₂]
    have hnum : -Complex.I * (ω : ℂ) * (c : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hωc) (pow_ne_zero 2 hcc)
    exact mul_left_cancel₀ hnum (by linear_combination hsum)
  · rw [h_prod1, h_prod2, div_eq_div_iff hA₁ hA₂] at hmul
    rw [div_eq_div_iff hlam₁ hlam₂]
    have hnum : -((ω : ℂ) ^ 2 * (c : ℂ) ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hωc) (pow_ne_zero 2 hcc))
    exact mul_left_cancel₀ hnum (by linear_combination hmul)

/-- Converse proportionality: equal ratios `ρ₁ / lam₁ = ρ₂ / lam₂` and `μ₁ / lam₁ = μ₂ / lam₂`
imply identical root sets in `ℂ`. -/
theorem charQuadPolyC_zero_iff_of_ratios_eq {ω c : ℝ} {μ₁ lam₁ ρ₁ μ₂ lam₂ ρ₂ : ℂ}
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (hrho : ρ₁ / lam₁ = ρ₂ / lam₂) (hmu : μ₁ / lam₁ = μ₂ / lam₂) (t : ℂ) :
    charQuadPolyC ω c μ₁ lam₁ ρ₁ t = 0 ↔ charQuadPolyC ω c μ₂ lam₂ ρ₂ t = 0 := by
  have hscale :
      charQuadPolyC ω c μ₁ lam₁ ρ₁ t = (lam₁ / lam₂) * charQuadPolyC ω c μ₂ lam₂ ρ₂ t := by
    simp only [charQuadPolyC_def]
    have hρ : ρ₁ * lam₂ = ρ₂ * lam₁ := (div_eq_div_iff hlam₁ hlam₂).mp hrho
    have hμ : μ₁ * lam₂ = μ₂ * lam₁ := (div_eq_div_iff hlam₁ hlam₂).mp hmu
    field_simp [hlam₂]
    linear_combination -((ω : ℂ) ^ 2) * hμ + Complex.I * (ω : ℂ) * t * hρ
  rw [hscale, mul_eq_zero, div_eq_zero_iff]
  simp [hlam₁, hlam₂]

/-! ### 2. Lemma 3.1: Generalized Hankel Linear Independence (`lem:linindep`) -/

/-- Normalized characteristic quadratic
`w̃_l(t) = 1 - (i ω ρ_l / (μ_l ω²)) t - (c² λ_l / (μ_l ω²)) t²` with `w̃_l(0) = 1`. -/
noncomputable def normCharQuadPolyC (ω c : ℝ) (μ lam ρ : ℂ) (t : ℂ) : ℂ :=
  1 - (Complex.I * (ω : ℂ) * ρ / (μ * (ω : ℂ) ^ 2)) * t -
    ((c : ℂ) ^ 2 * lam / (μ * (ω : ℂ) ^ 2)) * t ^ 2

theorem normCharQuadPolyC_def (ω c : ℝ) (μ lam ρ : ℂ) (t : ℂ) :
    normCharQuadPolyC ω c μ lam ρ t =
      1 - (Complex.I * (ω : ℂ) * ρ / (μ * (ω : ℂ) ^ 2)) * t -
        ((c : ℂ) ^ 2 * lam / (μ * (ω : ℂ) ^ 2)) * t ^ 2 := by
  simp [normCharQuadPolyC]

theorem normCharQuadPolyC_mul_neg_mu_omega_sq {ω : ℝ} (hω : ω ≠ 0) (c : ℝ)
    {μ : ℂ} (hμ : μ ≠ 0) (lam ρ t : ℂ) :
    (-μ * (ω : ℂ) ^ 2) * normCharQuadPolyC ω c μ lam ρ t = charQuadPolyC ω c μ lam ρ t := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [normCharQuadPolyC_def, charQuadPolyC_def]
  field_simp [hμ, hωc]
  ring

/-- Normalized Weierstrass test function `W^{c⃗}(t)` (Appendix line 507):
`W^{c⃗}(t) = ∑' j, (-μ_j ω²)⁻¹ (∏'_{l ≠ j} w̃_l(t)) c_j`, which is entire on `ℂ` whenever
`∑_j (‖ρ_j / μ_j‖ + ‖λ_j / μ_j‖) < ∞` and `∑_j ‖c_j / μ_j‖ < ∞`. -/
noncomputable def weierstrassHankelTestFn (ω c : ℝ) (μ lam ρ c_coeff : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑' j : ℕ, (-μ j * (ω : ℂ) ^ 2)⁻¹ *
    (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
    c_coeff j

private noncomputable def normCharIncrement (ω c : ℝ) (μ lam ρ : ℂ) (t : ℂ) : ℂ :=
  -((Complex.I * (ω : ℂ) * ρ / (μ * (ω : ℂ) ^ 2)) * t +
    ((c : ℂ) ^ 2 * lam / (μ * (ω : ℂ) ^ 2)) * t ^ 2)

private lemma normCharQuadPolyC_eq_one_add (ω c : ℝ) (μ lam ρ t : ℂ) :
    normCharQuadPolyC ω c μ lam ρ t = 1 + normCharIncrement ω c μ lam ρ t := by
  simp only [normCharQuadPolyC, normCharIncrement]
  ring

private lemma differentiable_normCharQuadPolyC (ω c : ℝ) (μ lam ρ : ℂ) :
    Differentiable ℂ (normCharQuadPolyC ω c μ lam ρ) := by
  intro t
  unfold normCharQuadPolyC
  fun_prop

attribute [local irreducible] normCharQuadPolyC

private noncomputable def specMajorant (ω c R : ℝ) (μ lam ρ : ℕ → ℂ) (l : ℕ) : ℝ :=
  (‖ρ l / μ l‖ / |ω|) * R + (‖lam l / μ l‖ * c ^ 2 / ω ^ 2) * R ^ 2

private lemma summable_specMajorant {ω c R : ℝ} {μ lam ρ : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖ + ‖lam j / μ j‖)) :
    Summable (specMajorant ω c R μ lam ρ) := by
  have h1 : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) hsumm
  have h2 : Summable (fun j : ℕ ↦ ‖lam j / μ j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) hsumm
  exact ((h1.mul_right (1 / |ω| * R)).add (h2.mul_right (c ^ 2 / ω ^ 2 * R ^ 2))).congr fun j ↦ by
    dsimp [specMajorant]
    ring

private lemma norm_normCharIncrement_le {ω c R : ℝ} (hω : ω ≠ 0) {μ lam ρ : ℕ → ℂ}
    (l : ℕ) {t : ℂ} (ht : t ∈ Metric.closedBall (0 : ℂ) R) :
    ‖normCharIncrement ω c (μ l) (lam l) (ρ l) t‖ ≤ specMajorant ω c R μ lam ρ l := by
  rw [Metric.mem_closedBall, dist_zero_right] at ht
  have hR : 0 ≤ R := (norm_nonneg t).trans ht
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have h1 : Complex.I * (ω : ℂ) * ρ l / (μ l * (ω : ℂ) ^ 2) =
      (Complex.I / (ω : ℂ)) * (ρ l / μ l) := by
    field_simp [hωc]
  have h2 : (c : ℂ) ^ 2 * lam l / (μ l * (ω : ℂ) ^ 2) =
      ((c : ℂ) ^ 2 / (ω : ℂ) ^ 2) * (lam l / μ l) := by
    field_simp [hωc]
  simp only [normCharIncrement, norm_neg, h1, h2]
  calc
    ‖(Complex.I / (ω : ℂ)) * (ρ l / μ l) * t +
        ((c : ℂ) ^ 2 / (ω : ℂ) ^ 2) * (lam l / μ l) * t ^ 2‖
      ≤ ‖(Complex.I / (ω : ℂ)) * (ρ l / μ l) * t‖ +
          ‖((c : ℂ) ^ 2 / (ω : ℂ) ^ 2) * (lam l / μ l) * t ^ 2‖ := norm_add_le _ _
    _ = ((1 / |ω|) * ‖ρ l / μ l‖) * ‖t‖ +
          ((c ^ 2 / ω ^ 2) * ‖lam l / μ l‖) * ‖t‖ ^ 2 := by
          simp [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ((1 / |ω|) * ‖ρ l / μ l‖) * R +
          ((c ^ 2 / ω ^ 2) * ‖lam l / μ l‖) * R ^ 2 := by
          gcongr
    _ = specMajorant ω c R μ lam ρ l := by
          simp only [specMajorant]; ring

private lemma multipliable_normCharQuadPolyC_ite {ω : ℝ} (c : ℝ) (hω : ω ≠ 0)
    {μ lam ρ : ℕ → ℂ} (hsumm : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖ + ‖lam j / μ j‖))
    (p : ℕ → Prop) [DecidablePred p] (t : ℂ) :
    Multipliable
      (fun l : ℕ ↦ if p l then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) := by
  have ht : t ∈ Metric.closedBall (0 : ℂ) ‖t‖ := by simp
  have hu : Summable (specMajorant ω c ‖t‖ μ lam ρ) := summable_specMajorant hsumm
  have hb : Summable (fun l : ℕ ↦
      ‖if p l then (0 : ℂ) else normCharIncrement ω c (μ l) (lam l) (ρ l) t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hu
    split_ifs
    · simp only [norm_zero]
      exact (norm_nonneg _).trans (norm_normCharIncrement_le hω l ht)
    · exact norm_normCharIncrement_le hω l ht
  refine (multipliable_one_add_of_summable hb).congr fun l ↦ ?_
  split_ifs <;> simp [normCharQuadPolyC_eq_one_add]

private lemma differentiable_tprod_normCharQuadPolyC_ite {ω : ℝ} (c : ℝ) (hω : ω ≠ 0)
    {μ lam ρ : ℕ → ℂ} (hsumm : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖ + ‖lam j / μ j‖))
    (p : ℕ → Prop) [DecidablePred p] :
    Differentiable ℂ
      (fun t : ℂ ↦
        ∏' l : ℕ, if p l then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) := by
  intro z
  have hR : 0 < ‖z‖ + 1 := by positivity
  let R := ‖z‖ + 1
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hu : Summable (specMajorant ω c R μ lam ρ) := summable_specMajorant hsumm
  have hprod := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun l t ↦ if p l then (0 : ℂ) else normCharIncrement ω c (μ l) (lam l) (ρ l) t) hK hu
    (Eventually.of_forall fun l t ht ↦ by
      split_ifs
      · simp only [norm_zero]
        exact (norm_nonneg _).trans (norm_normCharIncrement_le hω l ht)
      · exact norm_normCharIncrement_le hω l ht)
    (fun l ↦ by
      split_ifs
      · exact continuousOn_const
      · exact ((differentiable_normCharQuadPolyC ω c (μ l) (lam l) (ρ l)).sub
          (differentiable_const 1)).continuous.continuousOn.congr fun t _ ↦ by
            simp [normCharQuadPolyC_eq_one_add])
  have htend :
      TendstoUniformlyOn
        (fun N t ↦ ∏ l ∈ Finset.range N,
          (if p l then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t))
        (fun t ↦ ∏' l : ℕ,
          (if p l then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t))
        atTop (Metric.ball (0 : ℂ) R) := by
    have hrange : Tendsto Finset.range atTop atTop :=
      tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun n hn x hx ↦
        Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hx) hn)⟩
    have h1 :
        TendstoUniformlyOn
          (fun N t ↦ ∏ l ∈ Finset.range N,
            (1 + if p l then (0 : ℂ) else normCharIncrement ω c (μ l) (lam l) (ρ l) t))
          (fun t ↦ ∏' l : ℕ,
            (1 + if p l then (0 : ℂ) else normCharIncrement ω c (μ l) (lam l) (ρ l) t))
          atTop (Metric.ball (0 : ℂ) R) := by
      have hp := hprod.tendstoUniformlyOn
      rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
      intro ε hε
      filter_upwards [hrange.eventually (hp ε hε)] with N hN t ht
      exact hN t (Metric.ball_subset_closedBall ht)
    refine (h1.congr (Eventually.of_forall fun N t _ ↦ ?_)).congr_right fun t _ ↦ ?_
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      split_ifs <;> simp [normCharQuadPolyC_eq_one_add]
    · refine tprod_congr fun l ↦ ?_
      split_ifs <;> simp [normCharQuadPolyC_eq_one_add]
  have hdiffOn :
      DifferentiableOn ℂ
        (fun t ↦ ∏' l : ℕ,
          (if p l then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t))
        (Metric.ball (0 : ℂ) R) := by
    refine htend.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ ?_) Metric.isOpen_ball
    refine Differentiable.differentiableOn ?_
    induction N with
    | zero =>
      simp [differentiable_const]
    | succ n ih =>
      simp_rw [Finset.prod_range_succ]
      refine ih.mul ?_
      split_ifs
      · exact differentiable_const 1
      · exact differentiable_normCharQuadPolyC ω c (μ n) (lam n) (ρ n)
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)

private lemma norm_tprod_normCharQuadPolyC_ite_le {ω : ℝ} (c R : ℝ) (hω : ω ≠ 0)
    {μ lam ρ : ℕ → ℂ} (hsumm : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖ + ‖lam j / μ j‖))
    (j : ℕ) {t : ℂ} (ht : t ∈ Metric.closedBall (0 : ℂ) R) :
    ‖∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t‖ ≤
      ∏' l : ℕ, (1 + specMajorant ω c R μ lam ρ l) := by
  have hu : Summable (specMajorant ω c R μ lam ρ) := summable_specMajorant hsumm
  have hmult_g := multipliable_normCharQuadPolyC_ite c hω hsumm (fun l ↦ l = j) t
  have hmult_u : Multipliable (fun l : ℕ ↦ 1 + specMajorant ω c R μ lam ρ l) :=
    Real.multipliable_one_add_of_summable hu
  have ht1 : Tendsto (fun N ↦ ‖∏ l ∈ Finset.range N,
      if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t‖) atTop
      (𝓝 ‖∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t‖) :=
    (hmult_g.hasProd.tendsto_prod_nat).norm
  have ht2 : Tendsto (fun N ↦ ∏ l ∈ Finset.range N, (1 + specMajorant ω c R μ lam ρ l)) atTop
      (𝓝 (∏' l : ℕ, (1 + specMajorant ω c R μ lam ρ l))) :=
    hmult_u.hasProd.tendsto_prod_nat
  refine le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (Finset.prod_nonneg fun l _ ↦ ?_)
    · split_ifs
      · simp only [norm_one]
        have hnonneg : 0 ≤ specMajorant ω c R μ lam ρ n :=
          (norm_nonneg _).trans (norm_normCharIncrement_le hω n ht)
        linarith
      · rw [normCharQuadPolyC_eq_one_add]
        have hbound := norm_normCharIncrement_le (c := c) (μ := μ) (lam := lam) (ρ := ρ) hω n ht
        exact (norm_add_le 1 _).trans (by rw [norm_one]; linarith)
    · have hnonneg : 0 ≤ specMajorant ω c R μ lam ρ l :=
        (norm_nonneg _).trans (norm_normCharIncrement_le hω l ht)
      linarith

/-- The Weierstrass test function `W^{c⃗}` is entire (`Differentiable ℂ`) on all of `ℂ`. -/
theorem weierstrassHankelTestFn_differentiable {ω c : ℝ} (hω : ω ≠ 0)
    {μ lam ρ c_coeff : ℕ → ℂ}
    (hsumm_spec : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖ + ‖lam j / μ j‖))
    (hsumm_c : Summable (fun j : ℕ ↦ ‖c_coeff j / μ j‖)) :
    Differentiable ℂ (weierstrassHankelTestFn ω c μ lam ρ c_coeff) := by
  intro z
  have hR : 0 < ‖z‖ + 1 := by positivity
  let R := ‖z‖ + 1
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
  let C_R : ℝ := ∏' l : ℕ, (1 + specMajorant ω c R μ lam ρ l)
  let M_bound : ℕ → ℝ := fun j ↦ (ω ^ 2)⁻¹ * C_R * ‖c_coeff j / μ j‖
  have hM : Summable M_bound := hsumm_c.mul_left ((ω ^ 2)⁻¹ * C_R)
  have htend :
      TendstoUniformlyOn
        (fun N t ↦ ∑ j ∈ Finset.range N,
          (-μ j * (ω : ℂ) ^ 2)⁻¹ *
            (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
            c_coeff j)
        (weierstrassHankelTestFn ω c μ lam ρ c_coeff)
        atTop (Metric.ball (0 : ℂ) R) := by
    refine tendstoUniformlyOn_tsum_nat hM fun j t ht ↦ ?_
    have ht_cl : t ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall ht
    have h_prod_le := norm_tprod_normCharQuadPolyC_ite_le c R hω hsumm_spec j ht_cl
    have hC_nonneg : 0 ≤ C_R := (norm_nonneg _).trans h_prod_le
    have hcoeff :
        (-μ j * (ω : ℂ) ^ 2)⁻¹ *
          (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
          c_coeff j =
        -((ω : ℂ) ^ 2)⁻¹ * (c_coeff j / μ j) *
          (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) := by
      simp only [div_eq_mul_inv, mul_inv, neg_inv]
      ring
    rw [hcoeff]
    calc
      ‖-((ω : ℂ) ^ 2)⁻¹ * (c_coeff j / μ j) *
          (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t)‖
        = (ω ^ 2)⁻¹ * ‖c_coeff j / μ j‖ *
            ‖∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t‖ := by
            simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ (ω ^ 2)⁻¹ * ‖c_coeff j / μ j‖ * C_R := by
            gcongr
      _ = M_bound j := by
            dsimp [M_bound]; ring
  have hdiffOn :
      DifferentiableOn ℂ (weierstrassHankelTestFn ω c μ lam ρ c_coeff) (Metric.ball (0 : ℂ) R) := by
    refine htend.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ ?_) Metric.isOpen_ball
    refine Differentiable.differentiableOn fun t ↦ ?_
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact ((differentiable_tprod_normCharQuadPolyC_ite c hω hsumm_spec (fun l ↦ l = j) t).const_mul
      (-μ j * (ω : ℂ) ^ 2)⁻¹).mul_const (c_coeff j)
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)

/-- Factoring out the infinite product `∏' l, w̃_l(t)` when `w_l(t) ≠ 0` for all `l`
(Appendix line 507). -/
theorem weierstrassHankelTestFn_eq_prod_mul_tsum {ω c : ℝ} (hω : ω ≠ 0)
    {μ lam ρ c_coeff : ℕ → ℂ} (hμ : ∀ j : ℕ, μ j ≠ 0)
    (hsumm_spec : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖ + ‖lam j / μ j‖))
    {t : ℂ} (hne : ∀ l : ℕ, charQuadPolyC ω c (μ l) (lam l) (ρ l) t ≠ 0) :
    weierstrassHankelTestFn ω c μ lam ρ c_coeff t =
      (∏' l : ℕ, normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
        ∑' j : ℕ, (charQuadPolyC ω c (μ j) (lam j) (ρ j) t)⁻¹ * c_coeff j := by
  have hterm : ∀ j : ℕ,
      (-μ j * (ω : ℂ) ^ 2)⁻¹ *
        (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
        c_coeff j =
      (∏' l : ℕ, normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
        ((charQuadPolyC ω c (μ j) (lam j) (ρ j) t)⁻¹ * c_coeff j) := by
    intro j
    have hupd : Multipliable
        (Function.update (fun l : ℕ ↦ normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) j 1) := by
      refine (multipliable_normCharQuadPolyC_ite c hω hsumm_spec (fun l ↦ l = j) t).congr fun l ↦ ?_
      simp [Function.update]
    have hsplit :
        (∏' l : ℕ, normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) =
          normCharQuadPolyC ω c (μ j) (lam j) (ρ j) t *
            ∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t :=
      hupd.tprod_eq_mul_tprod_ite' j
    have hw_eq := normCharQuadPolyC_mul_neg_mu_omega_sq hω c (hμ j) (lam j) (ρ j) t
    have hnorm_ne : normCharQuadPolyC ω c (μ j) (lam j) (ρ j) t ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hw_eq
      exact hne j hw_eq.symm
    rw [hsplit, ← hw_eq]
    calc
      (-μ j * (ω : ℂ) ^ 2)⁻¹ *
          (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
          c_coeff j
        = 1 * ((-μ j * (ω : ℂ) ^ 2)⁻¹ *
            (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
            c_coeff j) := by ring
      _ = (normCharQuadPolyC ω c (μ j) (lam j) (ρ j) t *
            (normCharQuadPolyC ω c (μ j) (lam j) (ρ j) t)⁻¹) *
            ((-μ j * (ω : ℂ) ^ 2)⁻¹ *
            (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
            c_coeff j) := by rw [mul_inv_cancel₀ hnorm_ne]
      _ = (normCharQuadPolyC ω c (μ j) (lam j) (ρ j) t *
            ∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t) *
            (((-μ j * (ω : ℂ) ^ 2) * normCharQuadPolyC ω c (μ j) (lam j) (ρ j) t)⁻¹ *
            c_coeff j) := by
          rw [mul_inv]
          ring
  rw [weierstrassHankelTestFn, ← tsum_mul_left]
  exact tsum_congr hterm

/-- Evaluation of `W^{c⃗}(t_k)` at a root `t_k` of `w_k` when `w_l(t_k) ≠ 0` for all `l ≠ k`:
only the `j = k` summand survives and its cofactor product is nonzero (Appendix lines 514–528). -/
theorem weierstrassHankelTestFn_eval_root {ω c : ℝ} (hω : ω ≠ 0)
    {μ lam ρ c_coeff : ℕ → ℂ} (hμ : ∀ j : ℕ, μ j ≠ 0)
    (hsumm_spec : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖ + ‖lam j / μ j‖))
    {k : ℕ} {t_k : ℂ}
    (hroot : charQuadPolyC ω c (μ k) (lam k) (ρ k) t_k = 0)
    (hdisj : ∀ l : ℕ, l ≠ k → charQuadPolyC ω c (μ l) (lam l) (ρ l) t_k ≠ 0) :
    weierstrassHankelTestFn ω c μ lam ρ c_coeff t_k =
      (-μ k * (ω : ℂ) ^ 2)⁻¹ *
        (∏' l : ℕ, if l = k then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t_k) *
        c_coeff k ∧
      (∏' l : ℕ, if l = k then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t_k) ≠ 0 := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hwk_zero : normCharQuadPolyC ω c (μ k) (lam k) (ρ k) t_k = 0 := by
    have hw := normCharQuadPolyC_mul_neg_mu_omega_sq hω c (hμ k) (lam k) (ρ k) t_k
    rw [hroot] at hw
    exact (mul_eq_zero.mp hw).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (hμ k)) (pow_ne_zero 2 hωc))
  constructor
  · rw [weierstrassHankelTestFn, tsum_eq_single k]
    intro j hjk
    have hupd : Multipliable (Function.update
        (fun l : ℕ ↦ if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t_k)
        k 1) := by
      refine (multipliable_normCharQuadPolyC_ite c hω hsumm_spec (fun l ↦ l = k ∨ l = j) t_k).congr
        fun l ↦ ?_
      simp only [Function.update]
      split_ifs <;> simp_all
    have hsplit :
        (∏' l : ℕ, if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t_k) =
          (if k = j then (1 : ℂ) else normCharQuadPolyC ω c (μ k) (lam k) (ρ k) t_k) *
            ∏' l : ℕ, if l = k then (1 : ℂ) else
              if l = j then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t_k :=
      hupd.tprod_eq_mul_tprod_ite' k
    have hkj : k ≠ j := Ne.symm hjk
    simp only [hkj, ↓reduceIte, hwk_zero, zero_mul] at hsplit
    rw [hsplit, mul_zero, zero_mul]
  · let g : ℕ → ℂ := fun l ↦
      if l = k then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t_k
    have hg_ne : ∀ l : ℕ, g l ≠ 0 := by
      intro l
      dsimp [g]
      split_ifs with hlk
      · exact one_ne_zero
      · intro hz
        have hw := normCharQuadPolyC_mul_neg_mu_omega_sq hω c (hμ l) (lam l) (ρ l) t_k
        rw [hz, mul_zero] at hw
        exact hdisj l hlk hw.symm
    have htk_mem : t_k ∈ Metric.closedBall (0 : ℂ) ‖t_k‖ := by simp
    have hu : Summable (specMajorant ω c ‖t_k‖ μ lam ρ) := summable_specMajorant hsumm_spec
    have hg_sub : Summable (fun l : ℕ ↦ ‖g l - 1‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hu
      dsimp [g]
      split_ifs
      · simp only [sub_self, norm_zero]
        exact (norm_nonneg _).trans (norm_normCharIncrement_le hω l htk_mem)
      · rw [normCharQuadPolyC_eq_one_add, add_sub_cancel_left]
        exact norm_normCharIncrement_le hω l htk_mem
    have hlog_summ : Summable (fun l : ℕ ↦ Complex.log (g l)) := by
      have hev : ∀ᶠ l in cofinite, ‖g l - 1‖ ≤ 1 / 2 :=
        hg_sub.tendsto_cofinite_zero.eventually (Iic_mem_nhds one_half_pos)
      refine Summable.of_norm_bounded_eventually (hg_sub.mul_left (3 / 2)) ?_
      filter_upwards [hev] with l hl
      have h1 : g l = 1 + (g l - 1) := by ring
      rw [h1]
      exact (Complex.norm_log_one_add_half_le_self hl).trans (by ring_nf; rfl)
    rw [← Complex.cexp_tsum_eq_tprod hg_ne hlog_summ]
    exact Complex.exp_ne_zero _

/-- **Lemma 3.1 (`lem:linindep`, Appendix lines 499–528)**:
Generalized Hankel matrix injectivity. Under spectral non-resonance along `t_m = (m + 1)⁻¹`,
summability `∑_j (‖ρ_j / μ_j‖ + ‖λ_j / μ_j‖) < ∞` and `∑_j ‖c_j / μ_j‖ < ∞`, and pairwise
disjoint characteristic root sets, vanishing of all modal sums forces `c_j = 0` for every `j`. -/
theorem linearized_hankel_coeff_eq_zero {ω c : ℝ} (hω : ω ≠ 0)
    {μ lam ρ c_coeff : ℕ → ℂ}
    (hμ : ∀ j : ℕ, μ j ≠ 0)
    (hnonres : ∀ j m : ℕ, charQuadPolyC ω c (μ j) (lam j) (ρ j) (((m + 1 : ℂ))⁻¹) ≠ 0)
    (hsumm_spec : Summable (fun j : ℕ ↦ ‖ρ j / μ j‖ + ‖lam j / μ j‖))
    (hsumm_c : Summable (fun j : ℕ ↦ ‖c_coeff j / μ j‖))
    (hdisj : ∀ k : ℕ, ∃ t_k : ℂ,
      charQuadPolyC ω c (μ k) (lam k) (ρ k) t_k = 0 ∧
        ∀ l : ℕ, l ≠ k → charQuadPolyC ω c (μ l) (lam l) (ρ l) t_k ≠ 0)
    (hhankel : ∀ m : ℕ,
      ∑' j : ℕ, (((m + 1 : ℂ) ^ 2) /
        (-((m + 1 : ℂ) ^ 2) * (ω : ℂ) ^ 2 * μ j + (c : ℂ) ^ 2 * lam j +
          Complex.I * (m + 1 : ℂ) * (ω : ℂ) * ρ j)) * c_coeff j = 0) :
    ∀ j : ℕ, c_coeff j = 0 := by
  let W : ℂ → ℂ := weierstrassHankelTestFn ω c μ lam ρ c_coeff
  have hW_diff : Differentiable ℂ W :=
    weierstrassHankelTestFn_differentiable hω hsumm_spec hsumm_c
  have hW_an : AnalyticOnNhd ℂ W Set.univ :=
    hW_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hW_seq : ∀ m : ℕ, W (((m + 1 : ℂ))⁻¹) = 0 := by
    intro m
    dsimp [W]
    rw [weierstrassHankelTestFn_eq_prod_mul_tsum hω hμ hsumm_spec (fun l ↦ hnonres l m)]
    have hm_sum :
        ∑' j : ℕ, (charQuadPolyC ω c (μ j) (lam j) (ρ j) (((m + 1 : ℂ))⁻¹))⁻¹ * c_coeff j = 0 := by
      have h := hhankel m
      simp_rw [harmonic_denom_inv_eq_charQuadPolyC_inv] at h
      exact h
    rw [hm_sum, mul_zero]
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), W t = (0 : ℂ) := by
    have htend : Tendsto (fun m : ℕ ↦ (((m + 1 : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m ↦ inv_ne_zero (Nat.cast_add_one_ne_zero m)⟩
      have hnat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ))) atTop atTop := by
        simpa [Function.comp_def] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      have hinv_real : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hnat
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_real)
    exact htend.frequently (Eventually.of_forall hW_seq).frequently
  have hW_zero : ∀ t : ℂ, W t = 0 := by
    have heq := hW_an.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_const (v := (0 : ℂ))) isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq
    intro t
    exact heq (Set.mem_univ t)
  intro k
  obtain ⟨t_k, hroot, hdisj_k⟩ := hdisj k
  obtain ⟨heval, hprod_ne⟩ :=
    weierstrassHankelTestFn_eval_root hω hμ hsumm_spec hroot hdisj_k
  have h0 : (-μ k * (ω : ℂ) ^ 2)⁻¹ *
      (∏' l : ℕ, if l = k then (1 : ℂ) else normCharQuadPolyC ω c (μ l) (lam l) (ρ l) t_k) *
      c_coeff k = 0 := by
    rw [← heval]
    exact hW_zero t_k
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hpref_ne : (-μ k * (ω : ℂ) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hμ k)) (pow_ne_zero 2 hωc))
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hpref_ne hprod_ne)

/-- Proportional damping (`μ_j = 1`, `ρ_j = b λ_j` with pairwise distinct `λ_j ≠ 0`, paper line 440)
automatically satisfies the disjoint characteristic root condition of Lemma 3.1. -/
theorem diagonalDamping_satisfies_rootDisjointness {ω c : ℝ} (hω : ω ≠ 0) (hc : c ≠ 0)
    (b : ℂ) {lam : ℕ → ℂ} (hlam_inj : Function.Injective lam) (hlam_ne : ∀ j : ℕ, lam j ≠ 0) :
    ∀ k : ℕ, ∃ t_k : ℂ,
      charQuadPolyC ω c 1 (lam k) (b * lam k) t_k = 0 ∧
        ∀ l : ℕ, l ≠ k → charQuadPolyC ω c 1 (lam l) (b * lam l) t_k ≠ 0 := by
  intro k
  obtain ⟨t_plus, _, hfac⟩ := charQuadPolyC_exists_root_pair hc (1 : ℂ) (hlam_ne k) (b * lam k)
  refine ⟨t_plus, ?_, ?_⟩
  · rw [hfac t_plus]
    ring
  · intro l hlk hroot_l
    have hroot_k : charQuadPolyC ω c 1 (lam k) (b * lam k) t_plus = 0 := by
      rw [hfac t_plus]; ring
    simp only [charQuadPolyC_def] at hroot_k hroot_l
    have hsub :
        ((c : ℂ) ^ 2 * t_plus ^ 2 + Complex.I * (ω : ℂ) * b * t_plus) * (lam k - lam l) = 0 := by
      linear_combination hroot_k - hroot_l
    have hlam_diff : lam k - lam l ≠ 0 := sub_ne_zero.mpr (fun h ↦ hlk (hlam_inj h).symm)
    have hquad_zero : (c : ℂ) ^ 2 * t_plus ^ 2 + Complex.I * (ω : ℂ) * b * t_plus = 0 :=
      (mul_eq_zero.mp hsub).resolve_right hlam_diff
    have hω_sq : -((ω : ℂ) ^ 2) = 0 := by
      linear_combination hroot_k - lam k * hquad_zero
    exact Complex.ofReal_ne_zero.mpr hω (sq_eq_zero_iff.mp (neg_eq_zero.mp hω_sq))

/-! ### 3. Theorem 3.1: Linearized Uniqueness (`thm:linearizeduniqueness`) -/

/-- Scalar multiharmonic quadratic combination `B̃_m(ψ⃗)` for complex Fourier amplitudes
`ψ : ℕ → ℂ` (Eq. (15) & Theorem 3.1 line 458). -/
noncomputable def tildeBScalar (mode : MultiharmonicMode) (ψ : ℕ → ℂ) (m : ℕ) : ℂ :=
  match mode with
  | .truncated =>
    ((1 / 4 : ℂ)) * ∑ l ∈ Finset.range m, ψ l * ψ (m - 1 - l)
  | .full =>
    ((1 / 4 : ℂ)) * ∑ l ∈ Finset.range m, ψ l * ψ (m - 1 - l) +
      ((1 / 2 : ℂ)) * ∑' r : ℕ, star (ψ r) * ψ (r + m + 1)

theorem tildeBScalar_truncated (ψ : ℕ → ℂ) (m : ℕ) :
    tildeBScalar .truncated ψ m =
      ((1 / 4 : ℂ)) * ∑ l ∈ Finset.range m, ψ l * ψ (m - 1 - l) := by
  simp [tildeBScalar]

theorem tildeBScalar_full (ψ : ℕ → ℂ) (m : ℕ) :
    tildeBScalar .full ψ m =
      ((1 / 4 : ℂ)) * ∑ l ∈ Finset.range m, ψ l * ψ (m - 1 - l) +
        ((1 / 2 : ℂ)) * ∑' r : ℕ, star (ψ r) * ψ (r + m + 1) := by
  simp [tildeBScalar]

/-- Vanishing of the infinite-horizon penalty `P dη⃗ = 0` forces `dη_m` to be independent of the
harmonic index `m` (Section 3, Eq. line 397 & Theorem 3.1 line 456). -/
theorem const_of_infHarmonicPenalty_eq_zero {Q : Type*} [NormedAddCommGroup Q] [Module ℝ Q]
    {dη : ℕ → Q} (hpen : infHarmonicPenalty dη = 0) :
    ∃ dη₀ : Q, ∀ m : ℕ, dη m = dη₀ := by
  refine ⟨((∑' n : ℕ, harmonicWeight n)⁻¹) • ∑' n : ℕ, harmonicWeight n • dη n, fun m ↦ ?_⟩
  have hm := congr_fun hpen m
  rw [infHarmonicPenalty_def, Pi.zero_apply, sub_eq_zero] at hm
  exact hm

/-- **Theorem 3.1 (`thm:linearizeduniqueness`, Section 3 lines 455–484)**:
Injectivity of the linearized all-at-once forward operator `F'(0, p̂₀)` at `η₀ = 0` for `M = ∞`
(`.full`), constant parameter perturbations `dη m = dη₀`, and separable time-periodic excitations
`p̂_{0,m}(x) = φ(x) ψ_m` with `φ ≠ 0` a.e. on `Ω` and `f_m = B̃_m(ψ⃗) ≠ 0` for all `m : ℕ`. -/
theorem linearizedForward_injective_at_zero
    {Ω V Y : Type*} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V (MeasureTheory.Lp ℂ 2 ν) Y)
    (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup (MeasureTheory.Lp ℂ 2 ν) V (MeasureTheory.Lp ℂ 2 ν))
    (φ : V) (ψ : ℕ → ℂ)
    (h_sep_trunc : ∀ l m : ℕ,
      setup.mulV (ψ l • φ) (ψ (m - 1 - l) • φ) = (ψ l * ψ (m - 1 - l)) • setup.mulV φ φ)
    (h_sep_full : ∀ r m : ℕ,
      setup.mulV (setup.conjV (ψ r • φ)) (ψ (r + m + 1) • φ) =
        (star (ψ r) * ψ (r + m + 1)) • setup.mulV φ φ)
    (h_summ_psi : ∀ m : ℕ, Summable (fun r : ℕ ↦ star (ψ r) * ψ (r + m + 1)))
    (h_fm_ne : ∀ m : ℕ, tildeBScalar .full ψ m ≠ 0)
    (h_mult_phi : ∃ φ_fn : Ω → ℂ, (∀ᵐ x ∂ν, φ_fn x ≠ 0) ∧
      ∀ u : MeasureTheory.Lp ℂ 2 ν,
        (setup.multOp (setup.mulV φ φ) u : Ω → ℂ) =ᵐ[ν] fun x ↦ φ_fn x * u x)
    {K : ℕ → Type*} [∀ j : ℕ, Fintype (K j)]
    (b : HilbertBasis (Σ j : ℕ, K j) ℂ (MeasureTheory.Lp ℂ 2 ν))
    (toH : V →L[ℂ] MeasureTheory.Lp ℂ 2 ν)
    (φ_eig : (Σ j : ℕ, K j) → V)
    (hb_eig : ∀ jk : Σ j : ℕ, K j, toH (φ_eig jk) = b jk)
    (μ lam ρ : ℕ → ℝ)
    (h_eigA : ∀ j : ℕ, ∀ k : K j, ops.opA (φ_eig ⟨j, k⟩) = (lam j : ℂ) • b ⟨j, k⟩)
    (h_eigD : ∀ j : ℕ, ∀ k : K j, ops.opD (φ_eig ⟨j, k⟩) = (ρ j : ℂ) • b ⟨j, k⟩)
    (h_eigM : ∀ j : ℕ, ∀ k : K j, ops.opM (φ_eig ⟨j, k⟩) = (μ j : ℂ) • b ⟨j, k⟩)
    (h_symmA : ∀ u v : V, inner ℂ (toH u) (ops.opA v) = inner ℂ (ops.opA u) (toH v))
    (h_symmD : ∀ u v : V, inner ℂ (toH u) (ops.opD v) = inner ℂ (ops.opD u) (toH v))
    (h_symmM : ∀ u v : V, inner ℂ (toH u) (ops.opM v) = inner ℂ (ops.opM u) (toH v))
    (hμ_ne : ∀ j : ℕ, μ j ≠ 0)
    (hnonres : ∀ j m : ℕ,
      charQuadPoly params.ω params.c (μ j) (lam j) (ρ j) (((m + 1 : ℂ))⁻¹) ≠ 0)
    (hsumm_spec : Summable (fun j : ℕ ↦ ‖(ρ j : ℂ) / (μ j : ℂ)‖ + ‖(lam j : ℂ) / (μ j : ℂ)‖))
    (hdisj : ∀ k : ℕ, ∃ t_k : ℂ,
      charQuadPoly params.ω params.c (μ k) (lam k) (ρ k) t_k = 0 ∧
        ∀ l : ℕ, l ≠ k → charQuadPoly params.ω params.c (μ l) (lam l) (ρ l) t_k ≠ 0)
    (h_obs_indep : ∀ m : ℕ, ops.obs m = ops.obs 0)
    (h_trace_indep : ∀ j : ℕ, ∀ coeff : K j → ℂ,
      (∑ k : K j, coeff k • ops.obs 0 (φ_eig ⟨j, k⟩) = 0) → ∀ k : K j, coeff k = 0)
    (h_diag_inj : ∀ m : ℕ, Function.Injective (ops.diagOp params m))
    {dη : ℕ → MeasureTheory.Lp ℂ 2 ν} {dη₀ : MeasureTheory.Lp ℂ 2 ν} {dp : ℕ → V}
    (h_expand : ∀ m : ℕ,
      HasSum (fun jk : Σ j : ℕ, K j ↦ b.repr (toH (dp m)) jk • φ_eig jk) (dp m))
    (h_summ_hankel : ∀ ℓ : StrongDual ℂ Y,
      Summable (fun j : ℕ ↦
        ‖ℓ (∑ k : K j,
          b.repr (setup.multOp (setup.mulV φ φ) dη₀) ⟨j, k⟩ • ops.obs 0 (φ_eig ⟨j, k⟩)) /
          (μ j : ℂ)‖))
    (h_const : ∀ m : ℕ, dη m = dη₀)
    (h_ker : allAtOnceForwardDeriv ops params setup .full
      (fun _ ↦ 0) (fun m ↦ ψ m • φ) dη dp = (0, 0)) :
    dη₀ = 0 ∧ ∀ m : ℕ, dp m = 0 := by
  have hω_ne : params.ω ≠ 0 := ne_of_gt params.hω
  have hωc : (params.ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_ne
  let p₀ : ℕ → V := fun m ↦ ψ m • φ
  have h_tildeB : ∀ m : ℕ, tildeB setup .full p₀ m = tildeBScalar .full ψ m • setup.mulV φ φ := by
    intro m
    rw [tildeB_full, tildeBTruncated_def, tildeBScalar_full]
    have hfin :
        ∑ l ∈ Finset.range m, setup.mulV (p₀ l) (p₀ (m - 1 - l)) =
          (∑ l ∈ Finset.range m, ψ l * ψ (m - 1 - l)) • setup.mulV φ φ := by
      simp_rw [p₀, h_sep_trunc, ← Finset.sum_smul]
    have hinf :
        ∑' r : ℕ, setup.mulV (setup.conjV (p₀ r)) (p₀ (r + m + 1)) =
          (∑' r : ℕ, star (ψ r) * ψ (r + m + 1)) • setup.mulV φ φ := by
      simp_rw [p₀, h_sep_full]
      exact (h_summ_psi m).tsum_smul_const (setup.mulV φ φ)
    rw [hfin, hinf, smul_smul, smul_smul, ← add_smul]
  have h_pde : ∀ m : ℕ,
      ops.diagOp params m (dp m) +
        (((m + 1 : ℂ) ^ 2 * (params.ω : ℂ) ^ 2 * tildeBScalar .full ψ m)) •
          setup.multOp (setup.mulV φ φ) dη₀ = 0 := by
    intro m
    have h1 := congr_fun (congr_arg Prod.fst h_ker) m
    rw [allAtOnceForwardDeriv_def] at h1
    dsimp only at h1
    rw [modelComponentDeriv_def, helmholtzNonlinearCouplingDeriv_def,
      helmholtzNonlinearCoupling_def, Pi.zero_apply, h_const m, h_tildeB m] at h1
    simp only [map_zero, add_zero, map_smul, smul_smul] at h1
    exact h1
  have h_obs : ∀ m : ℕ, ops.obs 0 (dp m) = 0 := by
    intro m
    have h2 := congr_fun (congr_arg Prod.snd h_ker) m
    rw [allAtOnceForwardDeriv_def] at h2
    dsimp only at h2
    rw [Pi.zero_apply, h_obs_indep m] at h2
    exact h2
  let D : ℕ → ℕ → ℂ := fun m j ↦
    -((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2 * (μ j : ℂ) +
      (params.c : ℂ) ^ 2 * (lam j : ℂ) +
      Complex.I * (m + 1 : ℂ) * (params.ω : ℂ) * (ρ j : ℂ)
  have hD_ne : ∀ m j : ℕ, D m j ≠ 0 := fun m j ↦
    harmonic_denom_ne_zero_of_charQuadPolyC_ne_zero
      (by simpa [charQuadPoly_eq_charQuadPolyC] using hnonres j m)
  let a : ∀ j : ℕ, K j → ℂ := fun j k_idx ↦
    inner ℂ (b ⟨j, k_idx⟩) (setup.multOp (setup.mulV φ φ) dη₀)
  have h_diag_inner : ∀ (m j : ℕ) (k_idx : K j),
      inner ℂ (b ⟨j, k_idx⟩) (ops.diagOp params m (dp m)) =
        D m j * b.repr (toH (dp m)) ⟨j, k_idx⟩ := by
    intro m j k_idx
    rw [b.repr_apply_apply, WeakHelmholtzOperators.diagOp_def]
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
    rw [← hb_eig ⟨j, k_idx⟩, h_symmM, h_symmA, h_symmD,
      hb_eig ⟨j, k_idx⟩, h_eigM j k_idx, h_eigA j k_idx, h_eigD j k_idx]
    simp only [inner_smul_left, Complex.conj_ofReal]
    dsimp [D]
    ring
  have h_coeff_rel : ∀ (m j : ℕ) (k_idx : K j),
      b.repr (toH (dp m)) ⟨j, k_idx⟩ =
        -(((m + 1 : ℂ) ^ 2 * (params.ω : ℂ) ^ 2 * tildeBScalar .full ψ m)) *
          ((D m j)⁻¹ * a j k_idx) := by
    intro m j k_idx
    have hip := congr_arg (inner ℂ (b ⟨j, k_idx⟩)) (h_pde m)
    rw [inner_add_right, inner_zero_right, inner_smul_right, h_diag_inner m j k_idx] at hip
    change D m j * b.repr (toH (dp m)) ⟨j, k_idx⟩ +
      ((m + 1 : ℂ) ^ 2 * (params.ω : ℂ) ^ 2 * tildeBScalar .full ψ m) * a j k_idx = 0 at hip
    have hDj := hD_ne m j
    field_simp [hDj]
    linear_combination hip
  have h_dual_hankel : ∀ (ℓ : StrongDual ℂ Y) (m : ℕ),
      ∑' j : ℕ, (((m + 1 : ℂ) ^ 2) / D m j) *
        ℓ (∑ k_idx : K j, a j k_idx • ops.obs 0 (φ_eig ⟨j, k_idx⟩)) = 0 := by
    intro ℓ m
    have hsumY :
        HasSum (fun jk : Σ j : ℕ, K j ↦ b.repr (toH (dp m)) jk • ops.obs 0 (φ_eig jk)) 0 := by
      rw [← h_obs m]
      simpa [Function.comp_def] using (h_expand m).map (ops.obs 0) (ops.obs 0).continuous
    have hsumC :
        HasSum (fun jk : Σ j : ℕ, K j ↦
          ℓ (b.repr (toH (dp m)) jk • ops.obs 0 (φ_eig jk))) 0 := by
      simpa [Function.comp_def] using hsumY.map ℓ ℓ.continuous
    have htsum_sigma := hsumC.tsum_eq
    rw [hsumC.summable.tsum_sigma] at htsum_sigma
    have h_inner_sum : ∀ j : ℕ,
        (∑' k_idx : K j, ℓ (b.repr (toH (dp m)) ⟨j, k_idx⟩ • ops.obs 0 (φ_eig ⟨j, k_idx⟩))) =
          (-((params.ω : ℂ) ^ 2 * tildeBScalar .full ψ m)) *
            ((((m + 1 : ℂ) ^ 2) / D m j) *
              ℓ (∑ k_idx : K j, a j k_idx • ops.obs 0 (φ_eig ⟨j, k_idx⟩))) := by
      intro j
      rw [tsum_fintype]
      have hterm_k : ∀ k_idx : K j,
          ℓ (b.repr (toH (dp m)) ⟨j, k_idx⟩ • ops.obs 0 (φ_eig ⟨j, k_idx⟩)) =
            (-((params.ω : ℂ) ^ 2 * tildeBScalar .full ψ m)) *
              ((((m + 1 : ℂ) ^ 2) / D m j) *
                ℓ (a j k_idx • ops.obs 0 (φ_eig ⟨j, k_idx⟩))) := by
        intro k_idx
        rw [h_coeff_rel m j k_idx, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
        ring
      simp_rw [hterm_k, ← Finset.mul_sum, map_sum]
    simp_rw [h_inner_sum, tsum_mul_left] at htsum_sigma
    have hpref : -((params.ω : ℂ) ^ 2 * tildeBScalar .full ψ m) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hωc) (h_fm_ne m))
    exact (mul_eq_zero.mp htsum_sigma).resolve_left hpref
  have h_a_zero : ∀ (j : ℕ) (k_idx : K j), a j k_idx = 0 := by
    intro j k_idx
    refine h_trace_indep j (fun k_idx ↦ a j k_idx) ?_ k_idx
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun ℓ ↦ ?_
    refine linearized_hankel_coeff_eq_zero hω_ne
      (fun l ↦ Complex.ofReal_ne_zero.mpr (hμ_ne l))
      (fun l m ↦ by simpa [charQuadPoly_eq_charQuadPolyC] using hnonres l m)
      hsumm_spec
      (by
        refine (h_summ_hankel ℓ).congr fun l ↦ ?_
        simp [a, b.repr_apply_apply])
      (fun l ↦ by
        obtain ⟨t_l, hr, hd⟩ := hdisj l
        exact ⟨t_l, by simpa [charQuadPoly_eq_charQuadPolyC] using hr,
          fun r hr' ↦ by simpa [charQuadPoly_eq_charQuadPolyC] using hd r hr'⟩)
      (fun m ↦ h_dual_hankel ℓ m)
      j
  have h_mult_zero : setup.multOp (setup.mulV φ φ) dη₀ = 0 := by
    apply b.repr.injective
    ext jk
    rw [b.repr_apply_apply, map_zero]
    rcases jk with ⟨j, k_idx⟩
    exact h_a_zero j k_idx
  have hdη₀ : dη₀ = 0 := by
    obtain ⟨φ_fn, hφ_ne, hφ_mul⟩ := h_mult_phi
    rw [MeasureTheory.Lp.ext_iff]
    have h_ae : (setup.multOp (setup.mulV φ φ) dη₀ : Ω → ℂ) =ᵐ[ν]
        (0 : MeasureTheory.Lp ℂ 2 ν) := by
      rw [h_mult_zero]
    have h_zero_ae : ((0 : MeasureTheory.Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν] fun _ ↦ (0 : ℂ) :=
      MeasureTheory.Lp.coeFn_zero ℂ 2 ν
    filter_upwards [hφ_ne, hφ_mul dη₀, h_ae, h_zero_ae] with x hx_ne hx_mul hx_eq hx_z
    rw [hx_z]
    have hprod_x : φ_fn x * (dη₀ : Ω → ℂ) x = 0 := by
      rw [← hx_mul, hx_eq, hx_z]
    exact (mul_eq_zero.mp hprod_x).resolve_left hx_ne
  refine ⟨hdη₀, fun m ↦ ?_⟩
  have hm := h_pde m
  rw [hdη₀, map_zero, smul_zero, add_zero] at hm
  exact h_diag_inj m (hm.trans (map_zero (ops.diagOp params m)).symm)

/-! ### 4. Errata Counterexample for Unamended Eq. (25) -/

/-- **Errata Counterexample to Unamended Eq. (25)**:
With `ω = 1`, `c = 1`, and distinct positive sequences `μ_j = λ_j = ρ_j = j + 1`, the paper's
unamended condition `(ρ_j / λ_j = ρ_l / λ_l ∧ μ_j / λ_j² = μ_l / λ_l²) → j = l` holds, yet the
non-zero sequence `c_0 = 2`, `c_1 = -4`, `c_{j+2} = 0` lies in the kernel of the generalized
Hankel operator for every harmonic `m : ℕ`. -/
theorem counterexample_unamended_eqn25 :
    ∃ (ω c : ℝ) (μ lam ρ c_coeff : ℕ → ℂ),
      ω ≠ 0 ∧ c ≠ 0 ∧
      Function.Injective μ ∧ Function.Injective lam ∧ Function.Injective ρ ∧
      (∀ j : ℕ, μ j ≠ 0 ∧ lam j ≠ 0 ∧ ρ j ≠ 0) ∧
      (∀ j m : ℕ, charQuadPolyC ω c (μ j) (lam j) (ρ j) (((m + 1 : ℂ))⁻¹) ≠ 0) ∧
      Summable (fun j : ℕ ↦ ‖c_coeff j / μ j‖) ∧
      (∀ j l : ℕ, ρ j / lam j = ρ l / lam l ∧ μ j / lam j ^ 2 = μ l / lam l ^ 2 → j = l) ∧
      (∀ m : ℕ,
        ∑' j : ℕ, (((m + 1 : ℂ) ^ 2) /
          (-((m + 1 : ℂ) ^ 2) * (ω : ℂ) ^ 2 * μ j + (c : ℂ) ^ 2 * lam j +
            Complex.I * (m + 1 : ℂ) * (ω : ℂ) * ρ j)) * c_coeff j = 0) ∧
      c_coeff 0 ≠ 0 := by
  let seq : ℕ → ℂ := fun j ↦ ((j + 1 : ℕ) : ℂ)
  let coeff : ℕ → ℂ
    | 0 => 2
    | 1 => -4
    | _ + 2 => 0
  have hseq_inj : Function.Injective seq := by
    intro j l h
    dsimp [seq] at h
    exact Nat.add_right_cancel (Nat.cast_injective (R := ℂ) h)
  have hseq_ne : ∀ j : ℕ, seq j ≠ 0 := by
    intro j
    dsimp [seq]
    push_cast
    exact Nat.cast_add_one_ne_zero j
  refine ⟨(1 : ℝ), (1 : ℝ), seq, seq, seq, coeff,
    (one_ne_zero : (1 : ℝ) ≠ 0), (one_ne_zero : (1 : ℝ) ≠ 0),
    hseq_inj, hseq_inj, hseq_inj,
    fun j ↦ ⟨hseq_ne j, hseq_ne j, hseq_ne j⟩, ?_, ?_, ?_, ?_, by dsimp [coeff]; norm_num⟩
  · intro j m
    rw [charQuadPolyC_def]
    have hfactor :
        -seq j * ((1 : ℝ) : ℂ) ^ 2 + ((1 : ℝ) : ℂ) ^ 2 * seq j * (((m + 1 : ℂ))⁻¹) ^ 2 +
          Complex.I * ((1 : ℝ) : ℂ) * seq j * ((m + 1 : ℂ))⁻¹ =
        seq j * (-1 + (((m + 1 : ℂ))⁻¹) ^ 2 + Complex.I * ((m + 1 : ℂ))⁻¹) := by
      simp only [Complex.ofReal_one]
      ring
    rw [hfactor]
    refine mul_ne_zero (hseq_ne j) fun him ↦ ?_
    have hinv_real : (((m + 1 : ℂ))⁻¹) = ((((m + 1 : ℝ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hinv_real] at him
    have him' := congr_arg Complex.im him
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := Nat.cast_add_one_pos m
    simp only [sq, ← Complex.ofReal_mul, Complex.add_im, Complex.neg_im, Complex.one_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.zero_im, neg_zero, zero_add, zero_mul, one_mul] at him'
    exact inv_ne_zero (ne_of_gt hm_pos) him'
  · refine summable_of_ne_finset_zero (s := {0, 1}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases j with _ | _ | j
    · exact absurd rfl hj.1
    · exact absurd rfl hj.2
    · simp [coeff]
  · intro j l ⟨_, hmu_eq⟩
    dsimp [seq] at hmu_eq
    have hj := hseq_ne j
    have hl := hseq_ne l
    have hinv : (seq j)⁻¹ = (seq l)⁻¹ := by
      calc
        (seq j)⁻¹ = seq j / seq j ^ 2 := by field_simp [hj]
        _ = seq l / seq l ^ 2 := hmu_eq
        _ = (seq l)⁻¹ := by field_simp [hl]
    exact hseq_inj (inv_injective hinv)
  · intro m
    rw [tsum_eq_sum (s := {0, 1})]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [seq, coeff, Nat.cast_one, zero_add, Complex.ofReal_one, Nat.reduceAdd,
        Nat.cast_ofNat]
      set D_m : ℂ := -((m + 1 : ℂ) ^ 2) + 1 + Complex.I * (m + 1 : ℂ)
      have h0 :
          -((m + 1 : ℂ) ^ 2) * 1 ^ 2 * 1 + 1 ^ 2 * 1 + Complex.I * (m + 1 : ℂ) * 1 * 1 =
            1 * D_m := by
        dsimp [D_m]; ring
      have h1 :
          -((m + 1 : ℂ) ^ 2) * 1 ^ 2 * 2 + 1 ^ 2 * 2 + Complex.I * (m + 1 : ℂ) * 1 * 2 =
            2 * D_m := by
        dsimp [D_m]; ring
      rw [h0, h1, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_inv]
      calc
        ((m + 1 : ℂ) ^ 2 * D_m⁻¹) * 2 +
            ((m + 1 : ℂ) ^ 2 * ((2 : ℂ)⁻¹ * D_m⁻¹)) * (-4)
          = ((m + 1 : ℂ) ^ 2 * D_m⁻¹) * (2 - 4 * (2 : ℂ)⁻¹) := by ring
        _ = 0 := by norm_num
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases j with _ | _ | j
      · exact absurd rfl hj.1
      · exact absurd rfl hj.2
      · simp [coeff]

end

end Papers.arxiv_2303_09796
