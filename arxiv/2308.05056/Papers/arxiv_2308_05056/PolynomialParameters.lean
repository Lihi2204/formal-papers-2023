module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikhail Karapetyants and Szilárd Csaba László, "A Nesterov type algorithm with double Tikhonov
regularization: fast convergence of the function values and strong convergence to the minimal norm
solution", arXiv:2308.05056 (v1, 2023-08-09), https://arxiv.org/abs/2308.05056. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.TikhonovSmooth
public import Papers.arxiv_2308_05056.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Polynomial Parameter Sequences and Concrete Planar Quadratic Witnesses

Verification of the polynomial parameter family $q_k = a k^q$ and $\varepsilon_k = c / k^p$ for
the double-Tikhonov inertial gradient algorithm, explicit formulas `(Bp)` and `(Cp)` together with a
standing-assumption counterexample for a missing factor $s$ in the source formula `(Cp)`, and the
intended-domain planar quadratic objectives on `EuclideanSpace ℝ (Fin 2)`
(`mksl-final.tex`).

## Main declarations

- **Polynomial parameter sequences (`Papers.arxiv_2308_05056`)**:
  `polyQ`, `polyQ_def`, `polyQ_zero`, `polyQ_one`, `polyQ_pos`, `polyQ_nonneg`,
  `strictMonoOn_polyQ`, `monotoneOn_polyQ`, `tendsto_polyQ_atTop`,
  `polyEps`, `polyEps_def`, `polyEps_one`, `polyEps_pos`, `polyEps_nonneg`,
  `strictAntiOn_polyEps`, `antitoneOn_polyEps`, `tendsto_polyEps_zero`.
- **Explicit step-size index and condition `(S)` (`Papers.arxiv_2308_05056`)**:
  `polyStepIndex`, `polyStepIndex_def`, `one_le_polyStepIndex`,
  `satisfiesStepCondition_polyEps`, `one_sub_mul_polyEps_pos`.
- **Condition `(Q)` and strong-convergence hypotheses (`Papers.arxiv_2308_05056`)**:
  `satisfiesQCondition_mono`, `exists_satisfiesQCondition_poly_of_lt_one`,
  `exists_satisfiesQCondition_poly_of_eq_one`, `not_exists_satisfiesQCondition_poly_of_eq_one`,
  `bddAbove_poly_ratio`, `strictMonoOn_poly_sq_mul_eps`, `monotoneOn_poly_sq_mul_eps`,
  `tendsto_poly_sq_mul_eps_atTop`, `tendsto_poly_q_eps_diff_zero`.
- **Specialized `(Bp)` / `(Cp)`, discrepancy repair, and limits (`Papers.arxiv_2308_05056`)**:
  `polyInertialParamBp`, `polyInertialParamBp_def`, `polyInertialParamBp_zero`,
  `inertialParam_poly_eq_Bp`,
  `polyTikhonovParamCpSource`, `polyTikhonovParamCpSource_def`,
  `polyTikhonovParamCpSource_zero`, `polyTikhonovParamCpSource_one`,
  `polyTikhonovParamCp`, `polyTikhonovParamCp_def`, `polyTikhonovParamCp_zero`,
  `polyTikhonovParamCp_one`, `tikhonovParamC_poly_eq_repaired_Cp`,
  `tikhonovParamC_poly_sub_CpSource`, `tikhonovParamC_poly_ne_CpSource_of_ne_one`,
  `tendsto_inertialParam_poly_one`, `eventually_pos_tikhonovParamC_poly`,
  `tendsto_tikhonovParamC_poly_zero`.
- **Planar quadratic objectives and intended-domain witnesses (`Papers.arxiv_2308_05056`)**:
  `planarQuadObj`, `planarQuadObj_def`, `planarQuadObj_zero`,
  `planarQuadGrad`, `planarQuadGrad_def`, `planarQuadGrad_zero`,
  `planarQuadGrad_apply_zero`, `planarQuadGrad_apply_one`,
  `shiftedPlanarQuadObj`, `shiftedPlanarQuadObj_def`, `shiftedPlanarQuadObj_zero`,
  `shiftedPlanarQuadGrad`, `shiftedPlanarQuadGrad_def`, `shiftedPlanarQuadGrad_zero`,
  `shiftedPlanarQuadGrad_apply_zero`, `shiftedPlanarQuadGrad_apply_one`,
  `convexOn_shiftedPlanarQuadObj`, `convexOn_planarQuadObj`,
  `hasLipschitzGrad_shiftedPlanarQuadObj`, `hasLipschitzGrad_planarQuadObj`,
  `hasLipschitzGrad_planarQuadObj_sqrt`, `mem_argminSet_planarQuadObj_iff`,
  `minNormMinimizer_planarQuadObj`, `mem_argminSet_shiftedPlanarQuadObj_iff`,
  `minNormMinimizer_shiftedPlanarQuadObj`, `planarQuad_doubleTikhonov_witness`,
  `shiftedPlanarQuad_nonzero_minNorm_witness`.

## Source correspondence

From `mksl-final.tex` (arXiv:2308.05056):
- Section 4 (`lines 519–552`): Polynomial parameters $q_k = a k^q$, $\varepsilon_k = c / k^p$,
  explicit index $k_0 = \lfloor (c s / (1 - L s))^{1/p} \rfloor + 1$, verification of `(S)` and
  `(Q)` for $0 < q < 1$ and $q = 1$ ($0 < a < s / 2$, with sharpness above $s / 2$).
- Section 4 (`lines 554–578`): Specialized `(Bp)`, literal and repaired `(Cp)`, and asymptotics
  $b_k \to 1$, $c_k > 0$ eventually, $c_k \to 0$.
- Section 4 (`lines 581–607`): Boundedness of
  $q_k \varepsilon_k / (q_{k-1} \varepsilon_{k-1})$, monotonicity and divergence of
  $q_k^2 \varepsilon_k$, and vanishing of $q_k (\varepsilon_k - \varepsilon_{k+1}) / \varepsilon_k$.
- Section 5 (`lines 616–622`): Concrete planar quadratic objective $f(x, y) = (a x + b y)^2$ on
  $\mathbb{R}^2$, its Lipschitz gradient constant, 1D minimizer subspace, and minimal-norm
  minimizer.

## Formalization Notes

In `mksl-final.tex` (Section 4, `(Cp)` on line 566 and
`\eqref{tdiscgenp}` on line 574), substituting $q_k = a k^q$ and $\varepsilon_k = c / k^p$ into
condition `(C)` (line 174) yields `- c s (k - 1)^p` in the second term of the numerator bracket,
whereas lines 566 and 574 omit the factor `s` and write `- c (k - 1)^p`. Whenever $s \ne 1$ and the
denominators are nonzero at $k \ge 2$, the literal formula `polyTikhonovParamCpSource` differs from
`tikhonovParamC`; the repaired formula `polyTikhonovParamCp` matches `tikhonovParamC` identically.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_05056

/-! ### 1. Polynomial Parameter Sequences `(q_k)` and `(ε_k)` -/

section PolynomialSequences

/-- Polynomial inertial scaling sequence $q_k := a k^q$ for $k \in \mathbb{N}$. -/
noncomputable def polyQ (a q : ℝ) (k : ℕ) : ℝ :=
  a * (k : ℝ) ^ q

theorem polyQ_def (a q : ℝ) (k : ℕ) : polyQ a q k = a * (k : ℝ) ^ q := rfl

@[simp]
theorem polyQ_zero (a : ℝ) {q : ℝ} (hq : q ≠ 0) : polyQ a q 0 = 0 := by
  simp [polyQ_def, Real.zero_rpow hq]

@[simp]
theorem polyQ_one (a q : ℝ) : polyQ a q 1 = a := by simp [polyQ_def]

/-- Positivity of `polyQ a q k` when `0 < a` and `1 ≤ k`. -/
theorem polyQ_pos {a : ℝ} (ha : 0 < a) (q : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < polyQ a q k := by
  rw [polyQ_def]
  exact mul_pos ha (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) q)

/-- Nonnegativity of `polyQ a q k` when `0 ≤ a`. -/
theorem polyQ_nonneg {a : ℝ} (ha : 0 ≤ a) (q : ℝ) (k : ℕ) : 0 ≤ polyQ a q k :=
  mul_nonneg ha (Real.rpow_nonneg (Nat.cast_nonneg k) q)

/-- Strict monotonicity of `polyQ a q` on `[1, ∞)` when `0 < a` and `0 < q`. -/
theorem strictMonoOn_polyQ {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    StrictMonoOn (polyQ a q) (Set.Ici 1) := fun _ hi _ _ hij ↦ by
  rw [polyQ_def, polyQ_def]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hi)).le
      (Nat.cast_lt.mpr hij) hq) ha

/-- Monotonicity of `polyQ a q` on `[1, ∞)` when `0 ≤ a` and `0 ≤ q`. -/
theorem monotoneOn_polyQ {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    MonotoneOn (polyQ a q) (Set.Ici 1) := fun i _ _ _ hij ↦ by
  rw [polyQ_def, polyQ_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr hij) hq) ha

/-- Divergence `polyQ a q k → +∞` as `k → ∞` when `0 < a` and `0 < q`. -/
theorem tendsto_polyQ_atTop {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    Tendsto (polyQ a q) atTop atTop :=
  (((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop).const_mul_atTop ha).congr
    fun _ ↦ rfl

/-- Polynomial Tikhonov regularization sequence $\varepsilon_k := c / k^p$
for $k \in \mathbb{N}$. -/
noncomputable def polyEps (c p : ℝ) (k : ℕ) : ℝ :=
  c / (k : ℝ) ^ p

theorem polyEps_def (c p : ℝ) (k : ℕ) : polyEps c p k = c / (k : ℝ) ^ p := rfl

@[simp]
theorem polyEps_one (c p : ℝ) : polyEps c p 1 = c := by simp [polyEps_def]

/-- Positivity of `polyEps c p k` when `0 < c` and `1 ≤ k`. -/
theorem polyEps_pos {c : ℝ} (hc : 0 < c) (p : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < polyEps c p k := by
  rw [polyEps_def]
  exact div_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) p)

/-- Nonnegativity of `polyEps c p k` when `0 ≤ c`. -/
theorem polyEps_nonneg {c : ℝ} (hc : 0 ≤ c) (p : ℝ) (k : ℕ) : 0 ≤ polyEps c p k :=
  div_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg k) p)

/-- Strict anti-monotonicity of `polyEps c p` on `[1, ∞)` when `0 < c` and `0 < p`. -/
theorem strictAntiOn_polyEps {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    StrictAntiOn (polyEps c p) (Set.Ici 1) := fun i hi _ _ hij ↦ by
  rw [polyEps_def, polyEps_def]
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hi)
  exact div_lt_div_of_pos_left hc (Real.rpow_pos_of_pos hi_pos p)
    (Real.rpow_lt_rpow hi_pos.le (Nat.cast_lt.mpr hij) hp)

/-- Anti-monotonicity of `polyEps c p` on `[1, ∞)` when `0 ≤ c` and `0 ≤ p`. -/
theorem antitoneOn_polyEps {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) :
    AntitoneOn (polyEps c p) (Set.Ici 1) := fun i hi _ _ hij ↦ by
  rw [polyEps_def, polyEps_def]
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hi)
  exact div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hi_pos p)
    (Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr hij) hp)

/-- Convergence `polyEps c p k → 0` as `k → ∞` when `0 < p`. -/
theorem tendsto_polyEps_zero (c : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (polyEps c p) atTop (𝓝 0) :=
  (tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl

end PolynomialSequences

/-! ### 2. Explicit Step Index `k₀` and Condition `(S)` -/

section StepIndex

/-- Explicit starting index $k_0 := \lfloor (c s / (1 - L s))^{1/p} \rfloor + 1$
verifying `(S)` and $1 - s \varepsilon_k > 0$ for $\varepsilon_k = c / k^p$. -/
noncomputable def polyStepIndex (L s c p : ℝ) : ℕ :=
  Nat.floor ((c * s / (1 - L * s)) ^ (1 / p)) + 1

theorem polyStepIndex_def (L s c p : ℝ) :
    polyStepIndex L s c p = Nat.floor ((c * s / (1 - L * s)) ^ (1 / p)) + 1 := rfl

/-- The explicit step index `polyStepIndex L s c p` is at least `1`. -/
theorem one_le_polyStepIndex (L s c p : ℝ) : 1 ≤ polyStepIndex L s c p := by
  rw [polyStepIndex_def]; omega

private lemma s_mul_polyEps_lt_one_sub_mul {L s c p : ℝ} (hs : 0 < s) (hLs : L * s < 1)
    (hc : 0 < c) (hp : 0 < p) {k : ℕ} (hk : polyStepIndex L s c p ≤ k) :
    s * polyEps c p k < 1 - L * s := by
  have hk1 : 1 ≤ k := le_trans (one_le_polyStepIndex L s c p) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h1Ls_pos : 0 < 1 - L * s := sub_pos.mpr hLs
  have hbase_pos : 0 < c * s / (1 - L * s) := div_pos (mul_pos hc hs) h1Ls_pos
  let M : ℝ := (c * s / (1 - L * s)) ^ (1 / p)
  have hM_lt_idx : M < (polyStepIndex L s c p : ℝ) := by
    rw [polyStepIndex_def]; push_cast; exact Nat.lt_floor_add_one M
  have hpow_lt : M ^ p < (k : ℝ) ^ p := Real.rpow_lt_rpow
    (Real.rpow_nonneg hbase_pos.le (1 / p)) (lt_of_lt_of_le hM_lt_idx (Nat.cast_le.mpr hk)) hp
  rw [show M ^ p = c * s / (1 - L * s) by
    dsimp only [M]; rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]]
    at hpow_lt
  have hdiv : c * s / (k : ℝ) ^ p < 1 - L * s := (div_lt_iff₀ (Real.rpow_pos_of_pos hk_pos p)).mpr
    (by linarith [(div_lt_iff₀ h1Ls_pos).mp hpow_lt])
  rw [polyEps_def]; simpa [mul_div_assoc', mul_comm s c] using hdiv

/-- Explicit verification of condition `(S)` starting at `polyStepIndex L s c p`. -/
theorem satisfiesStepCondition_polyEps {L s c p : ℝ} (hL : 0 ≤ L) (hs : 0 < s) (hLs : L * s < 1)
    (hc : 0 < c) (hp : 0 < p) :
    SatisfiesStepCondition L s (polyEps c p) (polyStepIndex L s c p) := by
  rw [satisfiesStepCondition_iff]
  refine ⟨hs, fun k hk ↦ ?_⟩
  have hLε_pos : 0 < L + polyEps c p k :=
    add_pos_of_nonneg_of_pos hL (polyEps_pos hc p (le_trans (one_le_polyStepIndex L s c p) hk))
  have hlt := s_mul_polyEps_lt_one_sub_mul hs hLs hc hp hk
  exact ⟨hLε_pos, (le_div_iff₀ hLε_pos).mpr (by linarith)⟩

/-- For every `k ≥ polyStepIndex L s c p`, the denominator factor `1 - s * polyEps c p k` is
strictly positive (confirming `k₁ = k₀`). -/
theorem one_sub_mul_polyEps_pos {L s c p : ℝ} (hL : 0 ≤ L) (hs : 0 < s) (hLs : L * s < 1)
    (hc : 0 < c) (hp : 0 < p) {k : ℕ} (hk : polyStepIndex L s c p ≤ k) :
    0 < 1 - s * polyEps c p k := by
  have hlt := s_mul_polyEps_lt_one_sub_mul hs hLs hc hp hk
  have hLs_nn : 0 ≤ L * s := mul_nonneg hL hs.le
  linarith

end StepIndex

/-! ### 3. Mean Value Estimates, Condition `(Q)`, and Asymptotic Hypotheses -/

section ConditionQAndAsymptotics

private lemma polyEps_eq_mul_rpow_neg {c p : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    polyEps c p m = c * (m : ℝ) ^ (-p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [polyEps_def, Real.rpow_neg hm_pos.le, div_eq_mul_inv]

private lemma tendsto_one_sub_mul_polyEps (s c : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k ↦ 1 - s * polyEps c p k) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_polyEps_zero c hp))

private lemma eventually_two_mul_div_le_polyQ (s c : ℝ) {a q p : ℝ} (ha : 0 < a)
    (hq : 0 < q) (hp : 0 < p) :
    ∀ᶠ k in atTop, 2 * s / (1 - s * polyEps c p k) ^ 2 ≤ polyQ a q k := by
  have hden : Tendsto (fun k ↦ ((1 - s * polyEps c p k) ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_one_sub_mul_polyEps s c hp).pow 2).inv₀ (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hQ2_lim : Tendsto (fun k ↦ 2 * s / (1 - s * polyEps c p k) ^ 2) atTop (𝓝 (2 * s)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * s)).mul hden
  filter_upwards [hQ2_lim.eventually (ge_mem_nhds (by linarith : 2 * s < 2 * s + 1)),
    (tendsto_polyQ_atTop ha hq).eventually_ge_atTop (2 * s + 1)] with k hk1 hk2
  exact hk1.trans hk2

private lemma rpow_succ_sub_eq_deriv {x r : ℝ} (hx : 0 < x) :
    ∃ ξ ∈ Set.Ioo x (x + 1), (x + 1) ^ r - x ^ r = r * ξ ^ (r - 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc x (x + 1)) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (lt_of_lt_of_le hx ht.1).ne'
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt (fun t : ℝ ↦ t ^ r) (r * t ^ (r - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r)
    (fun t : ℝ ↦ r * t ^ (r - 1)) (lt_add_one x) hcont hderiv
  refine ⟨ξ, hξ, ?_⟩
  rw [show (x + 1) - x = 1 by ring, div_one] at hslope
  exact hslope.symm

private lemma rpow_succ_sub_le {x r : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r) :
    0 ≤ (x + 1) ^ r - x ^ r ∧
      (x + 1) ^ r - x ^ r ≤ (r * max 1 ((2 : ℝ) ^ (r - 1))) * x ^ (r - 1) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow hx_pos.le (le_of_lt (lt_add_one x)) hr), ?_⟩
  obtain ⟨ξ, hξ, hEq⟩ := rpow_succ_sub_eq_deriv hx_pos
  rw [hEq]
  have hξ_le : ξ ^ (r - 1) ≤ max (1 : ℝ) ((2 : ℝ) ^ (r - 1)) * x ^ (r - 1) := by
    by_cases hr1 : 0 ≤ r - 1
    · have h1 : ξ ^ (r - 1) ≤ (2 * x) ^ (r - 1) :=
        Real.rpow_le_rpow (hx_pos.trans hξ.1).le (by linarith [hξ.2]) hr1
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _))
    · have h1 : ξ ^ (r - 1) ≤ x ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos hx_pos hξ.1.le (le_of_not_ge hr1)
      have hmax : (1 : ℝ) ≤ max 1 ((2 : ℝ) ^ (r - 1)) := le_max_left _ _
      calc
        ξ ^ (r - 1) ≤ 1 * x ^ (r - 1) := by simpa using h1
        _ ≤ max 1 ((2 : ℝ) ^ (r - 1)) * x ^ (r - 1) :=
            mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hx_pos.le _)
  calc
    r * ξ ^ (r - 1) ≤ r * (max 1 ((2 : ℝ) ^ (r - 1)) * x ^ (r - 1)) :=
      mul_le_mul_of_nonneg_left hξ_le hr
    _ = (r * max 1 ((2 : ℝ) ^ (r - 1))) * x ^ (r - 1) := by ring

private lemma rpow_neg_sub_succ_le {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    0 ≤ x ^ (-p) - (x + 1) ^ (-p) ∧ x ^ (-p) - (x + 1) ^ (-p) ≤ p * x ^ (-p - 1) := by
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx (le_of_lt (lt_add_one x))
    (neg_nonpos.mpr hp.le)), ?_⟩
  obtain ⟨ξ, hξ, hEq⟩ := rpow_succ_sub_eq_deriv (r := -p) hx
  rw [show x ^ (-p) - (x + 1) ^ (-p) = p * ξ ^ (-p - 1) by linarith]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx hξ.1.le (by linarith : -p - 1 ≤ 0)) hp.le

/-- Monotonicity of `SatisfiesQCondition` in the starting index `k₂`. -/
theorem satisfiesQCondition_mono {s : ℝ} {ε q : ℕ → ℝ} {k₂ k₂' : ℕ}
    (hk : k₂ ≤ k₂') (hQ : SatisfiesQCondition s ε q k₂) :
    SatisfiesQCondition s ε q k₂' := by
  rw [satisfiesQCondition_iff] at hQ ⊢
  exact fun k hkk' ↦ hQ k (le_trans hk hkk')

/-- Verification of `(Q)` for polynomial parameters `q_k = a k^q` and `ε_k = c / k^p` in the
sublinear exponent range `0 < q < 1`. -/
theorem exists_satisfiesQCondition_poly_of_lt_one {s a q c p : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hp : 0 < p) :
    ∃ k₂ ≥ 1, SatisfiesQCondition s (polyEps c p) (polyQ a q) k₂ := by
  let ε : ℕ → ℝ := polyEps c p
  let Q : ℕ → ℝ := polyQ a q
  have hA_pos : ∀ᶠ k in atTop, 0 < 1 - s * ε k :=
    (tendsto_one_sub_mul_polyEps s c hp).eventually (lt_mem_nhds zero_lt_one)
  have hQ2_ev : ∀ᶠ k in atTop, 2 * s / (1 - s * ε k) ^ 2 ≤ Q k :=
    eventually_two_mul_div_le_polyQ s c ha hq0 hp
  let C : ℝ := 2 * q * max 1 ((2 : ℝ) ^ (2 * q - 1))
  have hrem1 : Tendsto (fun k : ℕ ↦ (a * C) * (k : ℝ) ^ (q - 1)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hq1)).comp tendsto_natCast_atTop_atTop
    simpa [show -(1 - q) = q - 1 by ring] using hpow.const_mul (a * C)
  have hrem2 : Tendsto (fun k : ℕ ↦ (2 * a * s * c * p) * (k : ℝ) ^ (q - p - 1)) atTop (𝓝 0) := by
    have hpow :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - q + p)).comp tendsto_natCast_atTop_atTop
    simpa [show -(1 - q + p) = q - p - 1 by ring] using hpow.const_mul (2 * a * s * c * p)
  have hbound_neg :
      ∀ᶠ k : ℕ in atTop,
        (a * C) * (k : ℝ) ^ (q - 1) + (2 * a * s * c * p) * (k : ℝ) ^ (q - p - 1) - s ≤ 0 :=
    (by simpa using (hrem1.add hrem2).sub_const s :
      Tendsto (fun k : ℕ ↦ (a * C) * (k : ℝ) ^ (q - 1) +
        (2 * a * s * c * p) * (k : ℝ) ^ (q - p - 1) - s) atTop (𝓝 (-s))).eventually
      (ge_mem_nhds (by linarith : -s < 0))
  rcases eventually_atTop.mp ((eventually_ge_atTop 1).and (hA_pos.and (hQ2_ev.and hbound_neg)))
    with ⟨N, hN⟩
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  rw [satisfiesQCondition_iff]
  intro k hk
  obtain ⟨hk1, hA_k_pos, hQ2_k, hbound_k⟩ := hN k (le_trans (le_max_left N 1) hk)
  refine ⟨?_, hQ2_k⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hε_anti : ε (k + 1) ≤ ε k :=
    antitoneOn_polyEps hc.le hp.le hk1 (by omega : 1 ≤ k + 1) (Nat.le_succ k)
  have hε_k1_nn : 0 ≤ ε (k + 1) := polyEps_nonneg hc.le p (k + 1)
  have hAk_le_Ak1 : 1 - s * ε k ≤ 1 - s * ε (k + 1) := by nlinarith
  have hAk1_le_one : 1 - s * ε (k + 1) ≤ 1 := by nlinarith
  have hAk_le_one : 1 - s * ε k ≤ 1 := by nlinarith
  have hAk1_pos : 0 < 1 - s * ε (k + 1) := lt_of_lt_of_le hA_k_pos hAk_le_Ak1
  have hQk_pos : 0 < Q k := polyQ_pos ha q hk1
  have hpow_est := rpow_succ_sub_le hk1_ge (by linarith : 0 ≤ 2 * q)
  have hkq_pos : 0 < (k : ℝ) ^ q := Real.rpow_pos_of_pos hk_pos q
  have hpow_div :
      (((k : ℝ) + 1) ^ (2 * q) - (k : ℝ) ^ (2 * q)) / (k : ℝ) ^ q ≤ C * (k : ℝ) ^ (q - 1) := by
    have hdiv_rpow : (k : ℝ) ^ (2 * q - 1) / (k : ℝ) ^ q = (k : ℝ) ^ (q - 1) := by
      rw [← Real.rpow_sub hk_pos]; ring_nf
    simpa [mul_div_assoc, hdiv_rpow] using div_le_div_of_nonneg_right hpow_est.2 hkq_pos.le
  have hterm1 :
      a * ((1 - s * ε (k + 1)) ^ 2 *
          ((((k : ℝ) + 1) ^ (2 * q) - (k : ℝ) ^ (2 * q)) / (k : ℝ) ^ q)) ≤
        (a * C) * (k : ℝ) ^ (q - 1) := by
    have h1 : (1 - s * ε (k + 1)) ^ 2 *
        ((((k : ℝ) + 1) ^ (2 * q) - (k : ℝ) ^ (2 * q)) / (k : ℝ) ^ q) ≤ C * (k : ℝ) ^ (q - 1) :=
      (mul_le_mul_of_nonneg_right (by nlinarith : (1 - s * ε (k + 1)) ^ 2 ≤ 1)
        (div_nonneg hpow_est.1 hkq_pos.le)).trans (by simpa using hpow_div)
    exact (mul_le_mul_of_nonneg_left h1 ha.le).trans_eq (by ring)
  have hε_diff_le : ε k - ε (k + 1) ≤ c * p * (k : ℝ) ^ (-p - 1) := by
    dsimp only [ε]
    rw [polyEps_eq_mul_rpow_neg hk1, polyEps_eq_mul_rpow_neg (by omega : 1 ≤ k + 1), Nat.cast_add,
      Nat.cast_one, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (rpow_neg_sub_succ_le hk_pos hp).2 hc.le).trans_eq (by ring)
  have hterm2 :
      a * (((1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2) * (k : ℝ) ^ q) ≤
        (2 * a * s * c * p) * (k : ℝ) ^ (q - p - 1) := by
    have hAsq : (1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2 ≤ 2 * s * (ε k - ε (k + 1)) := by
      rw [show (1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2 =
          ((1 - s * ε (k + 1)) + (1 - s * ε k)) * (s * (ε k - ε (k + 1))) by ring]
      exact (mul_le_mul_of_nonneg_right
        (by linarith : (1 - s * ε (k + 1)) + (1 - s * ε k) ≤ 2)
        (mul_nonneg hs.le (sub_nonneg.mpr hε_anti))).trans_eq (by ring)
    have hcomb : (k : ℝ) ^ (-p - 1) * (k : ℝ) ^ q = (k : ℝ) ^ (q - p - 1) := by
      rw [← Real.rpow_add hk_pos]; ring_nf
    calc
      a * (((1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2) * (k : ℝ) ^ q)
          ≤ a * ((2 * s * (c * p * (k : ℝ) ^ (-p - 1))) * (k : ℝ) ^ q) := by
            gcongr; exact hAsq.trans (mul_le_mul_of_nonneg_left hε_diff_le (by linarith))
      _ = (2 * a * s * c * p) * ((k : ℝ) ^ (-p - 1) * (k : ℝ) ^ q) := by ring
      _ = (2 * a * s * c * p) * (k : ℝ) ^ (q - p - 1) := by rw [hcomb]
  have hterm3 : -2 * s * (((k : ℝ) + 1) ^ q / (k : ℝ) ^ q) ≤ -2 * s := by
    have hle : 1 ≤ ((k : ℝ) + 1) ^ q / (k : ℝ) ^ q :=
      (one_le_div hkq_pos).mpr (Real.rpow_le_rpow hk_pos.le (le_of_lt (lt_add_one (k : ℝ))) hq0.le)
    nlinarith
  have hterm4 : s * (1 - s * ε k) ^ 2 ≤ s := by
    have hsq : (1 - s * ε k) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hident :
      (1 - s * ε (k + 1)) ^ 2 * Q (k + 1) ^ 2 - (1 - s * ε k) ^ 2 * Q k ^ 2 -
          2 * s * Q (k + 1) + s * (1 - s * ε k) ^ 2 * Q k =
        Q k * (a * ((1 - s * ε (k + 1)) ^ 2 *
            ((((k : ℝ) + 1) ^ (2 * q) - (k : ℝ) ^ (2 * q)) / (k : ℝ) ^ q)) +
          a * (((1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2) * (k : ℝ) ^ q) +
          (-2 * s * (((k : ℝ) + 1) ^ q / (k : ℝ) ^ q)) + s * (1 - s * ε k) ^ 2) := by
    dsimp only [Q]; rw [polyQ_def, polyQ_def]; push_cast
    rw [show (k : ℝ) ^ (2 * q) = ((k : ℝ) ^ q) ^ 2 by rw [two_mul, Real.rpow_add hk_pos, sq],
      show ((k : ℝ) + 1) ^ (2 * q) = (((k : ℝ) + 1) ^ q) ^ 2 by
        rw [two_mul, Real.rpow_add (by positivity), sq]]
    field_simp [hkq_pos.ne']; ring
  rw [hident]
  exact mul_nonpos_of_nonneg_of_nonpos hQk_pos.le (by linarith)

private lemma tendsto_polyQ_one_qCond_div (s a c : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦
      ((1 - s * polyEps c p (k + 1)) ^ 2 * (polyQ a 1 (k + 1)) ^ 2 -
          (1 - s * polyEps c p k) ^ 2 * (polyQ a 1 k) ^ 2 -
          2 * s * polyQ a 1 (k + 1) + s * (1 - s * polyEps c p k) ^ 2 * polyQ a 1 k) /
        (k : ℝ)) atTop (𝓝 (2 * a ^ 2 - a * s)) := by
  let ε : ℕ → ℝ := polyEps c p
  have hA_lim : Tendsto (fun k ↦ 1 - s * ε k) atTop (𝓝 1) := tendsto_one_sub_mul_polyEps s c hp
  have hA1_lim : Tendsto (fun k ↦ 1 - s * ε (k + 1)) atTop (𝓝 1) :=
    hA_lim.comp (tendsto_add_atTop_nat 1)
  have hinv_k : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht1 : Tendsto (fun k : ℕ ↦ a ^ 2 * (1 - s * ε (k + 1)) ^ 2 * (2 + 1 / (k : ℝ)))
      atTop (𝓝 (2 * a ^ 2)) := by
    have h := ((hA1_lim.pow 2).const_mul (a ^ 2)).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).add hinv_k)
    simpa [mul_comm, mul_assoc, mul_left_comm] using h
  have ht2 : Tendsto (fun k : ℕ ↦ a ^ 2 * (((1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2) *
      (k : ℝ))) atTop (𝓝 0) := by
    have hkp_zero : Tendsto (fun k : ℕ ↦ (|s| * |c| * p) * (k : ℝ) ^ (-p)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul
        (|s| * |c| * p)
    have hsum_bdd : ∀ᶠ k : ℕ in atTop, |(1 - s * ε (k + 1)) + (1 - s * ε k)| ≤ 3 :=
      (by convert hA1_lim.add hA_lim using 1; norm_num :
        Tendsto (fun k ↦ (1 - s * ε (k + 1)) + (1 - s * ε k)) atTop (𝓝 2)).abs.eventually
        (ge_mem_nhds (by norm_num : |(2 : ℝ)| < 3))
    have hinner_zero : Tendsto (fun k : ℕ ↦ ((1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2) *
        (k : ℝ)) atTop (𝓝 0) := by
      refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hkp_zero.const_mul 3 :
          Tendsto (fun k : ℕ ↦ 3 * ((|s| * |c| * p) * (k : ℝ) ^ (-p))) atTop (𝓝 0))
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1, hsum_bdd] with k hk1 hsum
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hdif : (1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2 =
          ((1 - s * ε (k + 1)) + (1 - s * ε k)) * (s * c * ((k : ℝ) ^ (-p) -
            ((k : ℝ) + 1) ^ (-p))) := by
        dsimp only [ε]
        rw [polyEps_eq_mul_rpow_neg hk1, polyEps_eq_mul_rpow_neg (by omega : 1 ≤ k + 1)]
        push_cast; ring
      have hrpow_est := rpow_neg_sub_succ_le hk_pos hp
      have habs_diff : |(k : ℝ) ^ (-p) - ((k : ℝ) + 1) ^ (-p)| ≤ p * (k : ℝ) ^ (-p - 1) := by
        rw [abs_of_nonneg hrpow_est.1]; exact hrpow_est.2
      have hcomb : (k : ℝ) ^ (-p - 1) * (k : ℝ) = (k : ℝ) ^ (-p) := by
        calc
          (k : ℝ) ^ (-p - 1) * (k : ℝ) = (k : ℝ) ^ (-p - 1) * (k : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = (k : ℝ) ^ ((-p - 1) + 1) := (Real.rpow_add hk_pos (-p - 1) 1).symm
          _ = (k : ℝ) ^ (-p) := by ring_nf
      dsimp only [Function.comp_def]
      rw [hdif, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hk_pos]
      calc
        |(1 - s * ε (k + 1)) + (1 - s * ε k)| *
              (|s| * |c| * |(k : ℝ) ^ (-p) - ((k : ℝ) + 1) ^ (-p)|) * (k : ℝ)
            ≤ 3 * (|s| * |c| * (p * (k : ℝ) ^ (-p - 1))) * (k : ℝ) := by gcongr
        _ = 3 * ((|s| * |c| * p) * ((k : ℝ) ^ (-p - 1) * (k : ℝ))) := by ring
        _ = 3 * ((|s| * |c| * p) * (k : ℝ) ^ (-p)) := by rw [hcomb]
    simpa using hinner_zero.const_mul (a ^ 2)
  have ht3 : Tendsto (fun k : ℕ ↦ -2 * s * a * (1 + 1 / (k : ℝ))) atTop (𝓝 (-2 * s * a)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_k).const_mul (-2 * s * a)
  have ht4 : Tendsto (fun k : ℕ ↦ s * a * (1 - s * ε k) ^ 2) atTop (𝓝 (s * a)) := by
    simpa using (hA_lim.pow 2).const_mul (s * a)
  have hlim :
      Tendsto (fun k : ℕ ↦
          a ^ 2 * (1 - s * ε (k + 1)) ^ 2 * (2 + 1 / (k : ℝ)) +
            a ^ 2 * (((1 - s * ε (k + 1)) ^ 2 - (1 - s * ε k) ^ 2) * (k : ℝ)) +
            (-2 * s * a * (1 + 1 / (k : ℝ))) + s * a * (1 - s * ε k) ^ 2)
        atTop (𝓝 (2 * a ^ 2 - a * s)) := by
    convert ((ht1.add ht2).add ht3).add ht4 using 2; ring
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk1
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  dsimp only [ε]; rw [polyQ_def, polyQ_def, Real.rpow_one, Real.rpow_one]
  push_cast; field_simp [hk_ne]; ring

/-- Verification of `(Q)` at `q = 1` when `0 < a < s / 2`. -/
theorem exists_satisfiesQCondition_poly_of_eq_one {s a c p : ℝ} (ha0 : 0 < a) (ha1 : a < s / 2)
    (hp : 0 < p) :
    ∃ k₂ ≥ 1, SatisfiesQCondition s (polyEps c p) (polyQ a 1) k₂ := by
  have hQ2_ev := eventually_two_mul_div_le_polyQ s c ha0 zero_lt_one hp
  have hdiv_ev :
      ∀ᶠ k : ℕ in atTop,
        ((1 - s * polyEps c p (k + 1)) ^ 2 * (polyQ a 1 (k + 1)) ^ 2 -
            (1 - s * polyEps c p k) ^ 2 * (polyQ a 1 k) ^ 2 -
            2 * s * polyQ a 1 (k + 1) + s * (1 - s * polyEps c p k) ^ 2 * polyQ a 1 k) /
          (k : ℝ) ≤ 0 :=
    (tendsto_polyQ_one_qCond_div s a c hp).eventually
      (ge_mem_nhds (by nlinarith : 2 * a ^ 2 - a * s < 0))
  rcases eventually_atTop.mp ((eventually_ge_atTop 1).and (hQ2_ev.and hdiv_ev)) with ⟨N, hN⟩
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  rw [satisfiesQCondition_iff]
  intro k hk
  obtain ⟨hk1, hQ2_k, hdiv_k⟩ := hN k (le_trans (le_max_left N 1) hk)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, hQ2_k⟩
  have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv_k hk_pos.le
  rwa [div_mul_cancel₀ _ hk_pos.ne'] at hmul

/-- Sharpness of `a < s / 2` at `q = 1`: if `s / 2 < a`, condition `(Q)` fails at every starting
index `k₂`. -/
theorem not_exists_satisfiesQCondition_poly_of_eq_one {s a c p : ℝ} (hs : 0 < s)
    (ha : s / 2 < a) (hp : 0 < p) :
    ¬ ∃ k₂, SatisfiesQCondition s (polyEps c p) (polyQ a 1) k₂ := by
  rintro ⟨k₂, hQ⟩
  rw [satisfiesQCondition_iff] at hQ
  have hdiv_ev :
      ∀ᶠ k : ℕ in atTop,
        0 < ((1 - s * polyEps c p (k + 1)) ^ 2 * (polyQ a 1 (k + 1)) ^ 2 -
            (1 - s * polyEps c p k) ^ 2 * (polyQ a 1 k) ^ 2 -
            2 * s * polyQ a 1 (k + 1) + s * (1 - s * polyEps c p k) ^ 2 * polyQ a 1 k) /
          (k : ℝ) :=
    (tendsto_polyQ_one_qCond_div s a c hp).eventually
      (lt_mem_nhds (by nlinarith : 0 < 2 * a ^ 2 - a * s))
  rcases eventually_atTop.mp ((eventually_ge_atTop (max k₂ 1)).and hdiv_ev) with ⟨k, hk⟩
  obtain ⟨hge, hdiv_k⟩ := hk k le_rfl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpos :
      0 < (1 - s * polyEps c p (k + 1)) ^ 2 * (polyQ a 1 (k + 1)) ^ 2 -
          (1 - s * polyEps c p k) ^ 2 * (polyQ a 1 k) ^ 2 -
          2 * s * polyQ a 1 (k + 1) + s * (1 - s * polyEps c p k) ^ 2 * polyQ a 1 k := by
    have hmul := mul_pos hdiv_k hk_pos
    rwa [div_mul_cancel₀ _ hk_pos.ne'] at hmul
  linarith [(hQ k (le_trans (le_max_left k₂ 1) hge)).1]

/-- Boundedness above of the ratio sequence
$k \mapsto q_k \varepsilon_k / (q_{k-1} \varepsilon_{k-1})$ on `[kbar, ∞)`. -/
theorem bddAbove_poly_ratio {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (q p : ℝ) (kbar : ℕ) :
    BddAbove
      ((fun k ↦ polyQ a q k * polyEps c p k / (polyQ a q (k - 1) * polyEps c p (k - 1))) ''
        Set.Ici kbar) := by
  let f : ℕ → ℝ := fun k ↦
    polyQ a q k * polyEps c p k / (polyQ a q (k - 1) * polyEps c p (k - 1))
  have hbase_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (k : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine (by simpa using h1.inv₀ one_ne_zero :
      Tendsto (fun k : ℕ ↦ ((1 : ℝ) - 1 / (k : ℝ))⁻¹) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk2
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    field_simp [hk_ne, hk1_ne]
  have hlim : Tendsto f atTop (𝓝 1) := by
    have hrpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ (q - p)) 1 :=
      Real.continuousAt_rpow_const 1 (q - p) (Or.inl one_ne_zero)
    refine (by simpa [Function.comp_def] using hrpow_cont.tendsto.comp hbase_lim :
      Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) - 1)) ^ (q - p)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [f]
    rw [polyQ_def, polyEps_def, polyQ_def, polyEps_def, hkm1_cast]
    have hk1_pos : 0 < (k : ℝ) - 1 := by
      have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    rw [Real.div_rpow hk_pos.le hk1_pos.le, Real.rpow_sub hk_pos, Real.rpow_sub hk1_pos]
    field_simp [ha.ne', hc.ne', (Real.rpow_pos_of_pos hk_pos p).ne',
      (Real.rpow_pos_of_pos hk1_pos p).ne', (Real.rpow_pos_of_pos hk1_pos q).ne']
  rcases eventually_atTop.mp (hlim.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))) with
    ⟨N, hN⟩
  refine ⟨max 2 (∑ k ∈ Finset.range N, |f k|), ?_⟩
  rintro _ ⟨k, _, rfl⟩
  by_cases hNk : N ≤ k
  · exact (hN k hNk).trans (le_max_left _ _)
  · exact (le_abs_self (f k)).trans ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j))
      (Finset.mem_range.mpr (lt_of_not_ge hNk))).trans (le_max_right _ _))

private lemma poly_sq_mul_eps_eq {a c q p : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    polyQ a q m ^ 2 * polyEps c p m = (a ^ 2 * c) * (m : ℝ) ^ (2 * q - p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [polyQ_def, polyEps_def, Real.rpow_sub hm_pos]
  have hm2q : ((m : ℝ) ^ q) ^ 2 = (m : ℝ) ^ (2 * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_comm, Nat.cast_ofNat]
  rw [mul_pow, ← hm2q]
  field_simp [(Real.rpow_pos_of_pos hm_pos p).ne']

/-- Strict monotonicity of $k \mapsto q_k^2 \varepsilon_k$ on `[1, ∞)` when `0 < a`, `0 < c`, and
`p < 2 * q`. -/
theorem strictMonoOn_poly_sq_mul_eps {a c q p : ℝ} (ha : 0 < a) (hc : 0 < c) (hpq : p < 2 * q) :
    StrictMonoOn (fun k ↦ polyQ a q k ^ 2 * polyEps c p k) (Set.Ici 1) := by
  intro i hi j hj hij
  dsimp only
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hi)
  rw [poly_sq_mul_eps_eq hi, poly_sq_mul_eps_eq hj]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hi_pos.le (Nat.cast_lt.mpr hij) (sub_pos.mpr hpq)) (by positivity)

/-- Monotonicity of $k \mapsto q_k^2 \varepsilon_k$ on `[1, ∞)` when `0 < a`, `0 < c`, and
`p < 2 * q`. -/
theorem monotoneOn_poly_sq_mul_eps {a c q p : ℝ} (ha : 0 < a) (hc : 0 < c) (hpq : p < 2 * q) :
    MonotoneOn (fun k ↦ polyQ a q k ^ 2 * polyEps c p k) (Set.Ici 1) :=
  (strictMonoOn_poly_sq_mul_eps ha hc hpq).monotoneOn

/-- Divergence $q_k^2 \varepsilon_k \to +\infty$ as $k \to \infty$ when `0 < a`, `0 < c`, and
`p < 2 * q`. -/
theorem tendsto_poly_sq_mul_eps_atTop {a c q p : ℝ} (ha : 0 < a) (hc : 0 < c) (hpq : p < 2 * q) :
    Tendsto (fun k ↦ polyQ a q k ^ 2 * polyEps c p k) atTop atTop := by
  have hpow : Tendsto (fun k : ℕ ↦ (a ^ 2 * c) * (k : ℝ) ^ (2 * q - p)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk1
  exact (poly_sq_mul_eps_eq hk1).symm

/-- Vanishing $q_k (\varepsilon_k - \varepsilon_{k+1}) / \varepsilon_k \to 0$ as $k \to \infty$
for `0 < a`, `q < 1`, `0 < c`, and `0 < p`. -/
theorem tendsto_poly_q_eps_diff_zero {a q c p : ℝ} (ha : 0 < a) (hq : q < 1) (hc : 0 < c)
    (hp : 0 < p) :
    Tendsto (fun k ↦ polyQ a q k * (polyEps c p k - polyEps c p (k + 1)) / polyEps c p k)
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun k : ℕ ↦ (a * p) * (k : ℝ) ^ (q - 1)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp tendsto_natCast_atTop_atTop
    simpa [show -(1 - q) = q - 1 by ring] using hpow.const_mul (a * p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk1
    exact div_nonneg (mul_nonneg (polyQ_pos ha q hk1).le
      (sub_nonneg.mpr (antitoneOn_polyEps hc.le hp.le hk1 (by omega : 1 ≤ k + 1) (Nat.le_succ k))))
      (polyEps_pos hc p hk1).le
  · filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hrew :
        polyQ a q k * (polyEps c p k - polyEps c p (k + 1)) / polyEps c p k =
          a * (k : ℝ) ^ (q + p) * ((k : ℝ) ^ (-p) - ((k : ℝ) + 1) ^ (-p)) := by
      rw [polyQ_def, polyEps_eq_mul_rpow_neg hk1, polyEps_eq_mul_rpow_neg (by omega : 1 ≤ k + 1)]
      push_cast
      rw [show (k : ℝ) ^ (q + p) = (k : ℝ) ^ q * ((k : ℝ) ^ (-p))⁻¹ by
        rw [Real.rpow_add hk_pos, Real.rpow_neg hk_pos.le, inv_inv]]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hk_pos (-p)).ne']
    rw [hrew]
    have hcomb : (k : ℝ) ^ (q + p) * (k : ℝ) ^ (-p - 1) = (k : ℝ) ^ (q - 1) := by
      rw [← Real.rpow_add hk_pos]; ring_nf
    calc
      a * (k : ℝ) ^ (q + p) * ((k : ℝ) ^ (-p) - ((k : ℝ) + 1) ^ (-p))
          ≤ a * (k : ℝ) ^ (q + p) * (p * (k : ℝ) ^ (-p - 1)) :=
            mul_le_mul_of_nonneg_left (rpow_neg_sub_succ_le hk_pos hp).2
              (mul_nonneg ha.le (Real.rpow_nonneg hk_pos.le _))
      _ = (a * p) * ((k : ℝ) ^ (q + p) * (k : ℝ) ^ (-p - 1)) := by ring
      _ = (a * p) * (k : ℝ) ^ (q - 1) := by rw [hcomb]

end ConditionQAndAsymptotics

/-! ### 4. Specialized `(Bp)` and `(Cp)`, Source Discrepancy, and Parameter Limits -/

section SpecializedFormulas

private lemma rpow_sub_mul_eq_zero_iff {s c p : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ p - c * s = 0 ↔ (m : ℝ) = (c * s) ^ (1 / p) := by
  rw [sub_eq_zero]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcs_pos : 0 < c * s := mul_pos hc hs
  constructor
  · intro h
    calc
      (m : ℝ) = ((m : ℝ) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
      _ = (c * s) ^ (1 / p) := by rw [h]
  · intro h
    calc
      (m : ℝ) ^ p = ((c * s) ^ (1 / p)) ^ p := by rw [h]
      _ = c * s := by rw [← Real.rpow_mul hcs_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma one_sub_mul_polyEps_eq_zero_iff {s c p : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    1 - s * polyEps c p m = 0 ↔ (m : ℝ) = (c * s) ^ (1 / p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmp_pos : 0 < (m : ℝ) ^ p := Real.rpow_pos_of_pos hm_pos p
  rw [polyEps_def, show 1 - s * (c / (m : ℝ) ^ p) = ((m : ℝ) ^ p - c * s) / (m : ℝ) ^ p by
    field_simp [hmp_pos.ne'], div_eq_zero_iff, or_iff_left hmp_pos.ne']
  exact rpow_sub_mul_eq_zero_iff hs hc hp hm

/-- Specialized inertial parameter `(Bp)` at index `n` (corresponding to $b_{k-1}$ for
$k = n + 1$). -/
noncomputable def polyInertialParamBp (s a q c p : ℝ) (n : ℕ) : ℝ :=
  let k : ℕ := n + 1
  if k = 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1 then 0
  else
    ((k : ℝ) ^ p * (a * ((k : ℝ) - 1) ^ q - s) *
        (a * (((k : ℝ) - 1) ^ p - c * s) ^ 2 * ((k : ℝ) - 1) ^ q -
          2 * s * ((k : ℝ) - 1) ^ (2 * p))) /
      (a ^ 2 * ((k : ℝ) - 1) ^ (q + p) * (k : ℝ) ^ q *
        (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s))

theorem polyInertialParamBp_def (s a q c p : ℝ) (n : ℕ) :
    polyInertialParamBp s a q c p n =
      let k : ℕ := n + 1
      if k = 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1 then 0
      else
        ((k : ℝ) ^ p * (a * ((k : ℝ) - 1) ^ q - s) *
            (a * (((k : ℝ) - 1) ^ p - c * s) ^ 2 * ((k : ℝ) - 1) ^ q -
              2 * s * ((k : ℝ) - 1) ^ (2 * p))) /
          (a ^ 2 * ((k : ℝ) - 1) ^ (q + p) * (k : ℝ) ^ q *
            (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s)) := rfl

@[simp]
theorem polyInertialParamBp_zero (s a q c p : ℝ) : polyInertialParamBp s a q c p 0 = 0 := by
  simp [polyInertialParamBp_def]

/-- Exact equivalence between `inertialParam s (polyEps c p) (polyQ a q)` and the specialized
formula `polyInertialParamBp s a q c p`. -/
theorem inertialParam_poly_eq_Bp {s a q c p : ℝ} (hs : 0 < s) (ha : 0 < a) (hc : 0 < c)
    (hp : 0 < p) (n : ℕ) :
    inertialParam s (polyEps c p) (polyQ a q) n = polyInertialParamBp s a q c p n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [inertialParam_zero]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have h1n_iff : 1 - s * polyEps c p n = 0 ↔ ((n + 1 : ℕ) : ℝ) = (c * s) ^ (1 / p) + 1 := by
    rw [one_sub_mul_polyEps_eq_zero_iff hs hc hp hn1]; push_cast
    constructor <;> intro h <;> linarith
  have h1k_iff : 1 - s * polyEps c p (n + 1) = 0 ↔ ((n + 1 : ℕ) : ℝ) = (c * s) ^ (1 / p) :=
    one_sub_mul_polyEps_eq_zero_iff hs hc hp (by omega)
  have hcond_iff :
      (n = 0 ∨ (1 - s * polyEps c p n) * (1 - s * polyEps c p (n + 1)) *
          polyQ a q n * polyQ a q (n + 1) = 0) ↔
        (n + 1 = 1 ∨ ((n + 1 : ℕ) : ℝ) = (c * s) ^ (1 / p) ∨
          ((n + 1 : ℕ) : ℝ) = (c * s) ^ (1 / p) + 1) := by
    have hne1 : n + 1 ≠ 1 := by omega
    simp only [hn0, false_or, eq_false hne1, mul_eq_zero,
      (polyQ_pos ha q hn1).ne', (polyQ_pos ha q (by omega : 1 ≤ n + 1)).ne', or_false]
    rw [h1n_iff, h1k_iff]; tauto
  rw [inertialParam_def, polyInertialParamBp_def]
  dsimp only
  by_cases hcond :
      n + 1 = 1 ∨ ((n + 1 : ℕ) : ℝ) = (c * s) ^ (1 / p) ∨
        ((n + 1 : ℕ) : ℝ) = (c * s) ^ (1 / p) + 1
  · simp only [hcond, hcond_iff.mpr hcond, ↓reduceIte]
  · simp only [hcond, mt hcond_iff.mp hcond, ↓reduceIte]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnp_ne : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn_pos p).ne'
    have hkp_ne : ((n : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
    have hnq_ne : (n : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos hn_pos q).ne'
    have hkq_ne : ((n : ℝ) + 1) ^ q ≠ 0 := (Real.rpow_pos_of_pos hk_pos q).ne'
    have hden_n : (n : ℝ) ^ p - c * s ≠ 0 := by
      rw [ne_eq, rpow_sub_mul_eq_zero_iff hs hc hp hn1]
      exact fun h ↦ hcond (Or.inr (Or.inr (by push_cast; linarith)))
    have hden_k : ((n : ℝ) + 1) ^ p - c * s ≠ 0 := by
      have h' : ((n + 1 : ℕ) : ℝ) ^ p - c * s ≠ 0 := by
        rw [ne_eq, rpow_sub_mul_eq_zero_iff hs hc hp (by omega)]
        exact fun h ↦ hcond (Or.inr (Or.inl h))
      simpa [Nat.cast_add, Nat.cast_one] using h'
    rw [polyQ_def, polyQ_def, polyEps_def, polyEps_def]
    push_cast
    rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_add hn_pos q p,
      show (n : ℝ) ^ (2 * p) = ((n : ℝ) ^ p) ^ 2 by rw [two_mul, Real.rpow_add hn_pos, sq],
      show 1 - s * (c / (n : ℝ) ^ p) = ((n : ℝ) ^ p - c * s) / (n : ℝ) ^ p by field_simp [hnp_ne],
      show 1 - s * (c / ((n : ℝ) + 1) ^ p) = (((n : ℝ) + 1) ^ p - c * s) / ((n : ℝ) + 1) ^ p by
        field_simp [hkp_ne]]
    field_simp [ha.ne', hnp_ne, hkp_ne, hnq_ne, hkq_ne, hden_n, hden_k]

/-- Literal formula `(Cp)` as written in `mksl-final.tex`
(lines 566 and 574), with `- c * (k - 1)^p` in the second numerator term. -/
noncomputable def polyTikhonovParamCpSource (s a q c p : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1 then 0
  else
    (2 * s ^ 2 * (k : ℝ) ^ p *
        (((k : ℝ) - 1) ^ p * (k : ℝ) ^ p - c * ((k : ℝ) - 1) ^ p -
          a * c * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ p + a * c * ((k : ℝ) - 1) ^ (q + p))) /
      (a ^ 2 * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ q *
        (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s) ^ 2)

theorem polyTikhonovParamCpSource_def (s a q c p : ℝ) (k : ℕ) :
    polyTikhonovParamCpSource s a q c p k =
      if k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1 then 0
      else
        (2 * s ^ 2 * (k : ℝ) ^ p *
            (((k : ℝ) - 1) ^ p * (k : ℝ) ^ p - c * ((k : ℝ) - 1) ^ p -
              a * c * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ p + a * c * ((k : ℝ) - 1) ^ (q + p))) /
          (a ^ 2 * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ q *
            (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s) ^ 2) := rfl

@[simp]
theorem polyTikhonovParamCpSource_zero (s a q c p : ℝ) :
    polyTikhonovParamCpSource s a q c p 0 = 0 := by simp [polyTikhonovParamCpSource_def]

@[simp]
theorem polyTikhonovParamCpSource_one (s a q c p : ℝ) :
    polyTikhonovParamCpSource s a q c p 1 = 0 := by simp [polyTikhonovParamCpSource_def]

/-- Repaired specialized Tikhonov parameter `(Cp)` with the exact `- c * s * (k - 1)^p` term
derived from condition `(C)`. -/
noncomputable def polyTikhonovParamCp (s a q c p : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1 then 0
  else
    (2 * s ^ 2 * (k : ℝ) ^ p *
        (((k : ℝ) - 1) ^ p * (k : ℝ) ^ p - c * s * ((k : ℝ) - 1) ^ p -
          a * c * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ p + a * c * ((k : ℝ) - 1) ^ (q + p))) /
      (a ^ 2 * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ q *
        (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s) ^ 2)

theorem polyTikhonovParamCp_def (s a q c p : ℝ) (k : ℕ) :
    polyTikhonovParamCp s a q c p k =
      if k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1 then 0
      else
        (2 * s ^ 2 * (k : ℝ) ^ p *
            (((k : ℝ) - 1) ^ p * (k : ℝ) ^ p - c * s * ((k : ℝ) - 1) ^ p -
              a * c * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ p + a * c * ((k : ℝ) - 1) ^ (q + p))) /
          (a ^ 2 * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ q *
            (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s) ^ 2) := rfl

@[simp]
theorem polyTikhonovParamCp_zero (s a q c p : ℝ) :
    polyTikhonovParamCp s a q c p 0 = 0 := by simp [polyTikhonovParamCp_def]

@[simp]
theorem polyTikhonovParamCp_one (s a q c p : ℝ) :
    polyTikhonovParamCp s a q c p 1 = 0 := by simp [polyTikhonovParamCp_def]

/-- Exact equivalence between `tikhonovParamC s (polyEps c p) (polyQ a q)` and the repaired
formula `polyTikhonovParamCp s a q c p`. -/
theorem tikhonovParamC_poly_eq_repaired_Cp {s a q c p : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hc : 0 < c) (hp : 0 < p) (k : ℕ) :
    tikhonovParamC s (polyEps c p) (polyQ a q) k = polyTikhonovParamCp s a q c p k := by
  by_cases hk1 : k ≤ 1
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [tikhonovParamC_zero, tikhonovParamC_one]
  have hkm1_ge : 1 ≤ k - 1 := by omega
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h1p_iff : 1 - s * polyEps c p (k - 1) = 0 ↔ (k : ℝ) = (c * s) ^ (1 / p) + 1 := by
    rw [one_sub_mul_polyEps_eq_zero_iff hs hc hp hkm1_ge, hk_sub]
    constructor <;> intro h <;> linarith
  have h1k_iff : 1 - s * polyEps c p k = 0 ↔ (k : ℝ) = (c * s) ^ (1 / p) :=
    one_sub_mul_polyEps_eq_zero_iff hs hc hp (by omega)
  have hcond_iff :
      (k ≤ 1 ∨ (1 - s * polyEps c p (k - 1)) * (1 - s * polyEps c p k) *
          polyQ a q (k - 1) * polyQ a q k = 0) ↔
        (k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1) := by
    simp only [hk1, false_or, mul_eq_zero, (polyQ_pos ha q hkm1_ge).ne',
      (polyQ_pos ha q (by omega : 1 ≤ k)).ne', or_false]
    rw [h1p_iff, h1k_iff]; tauto
  rw [tikhonovParamC_def, polyTikhonovParamCp_def]
  by_cases hcond : k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1
  · simp only [hcond, hcond_iff.mpr hcond, ↓reduceIte]
  · simp only [hcond, mt hcond_iff.mp hcond, ↓reduceIte]
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hkm1_ge
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hnp_ne : ((k : ℝ) - 1) ^ p ≠ 0 := by
      rw [← hk_sub]; exact (Real.rpow_pos_of_pos hkm1_pos p).ne'
    have hkp_ne : (k : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
    have hnq_ne : ((k : ℝ) - 1) ^ q ≠ 0 := by
      rw [← hk_sub]; exact (Real.rpow_pos_of_pos hkm1_pos q).ne'
    have hkq_ne : (k : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos hk_pos q).ne'
    have hden_n : ((k : ℝ) - 1) ^ p - c * s ≠ 0 := by
      rw [← hk_sub, ne_eq, rpow_sub_mul_eq_zero_iff hs hc hp hkm1_ge, hk_sub]
      exact fun h ↦ hcond (Or.inr (Or.inr (by linarith)))
    have hden_k : (k : ℝ) ^ p - c * s ≠ 0 := by
      rw [ne_eq, rpow_sub_mul_eq_zero_iff hs hc hp (by omega)]
      exact fun h ↦ hcond (Or.inr (Or.inl h))
    rw [polyQ_def, polyQ_def, polyEps_def, polyEps_def, hk_sub,
      show ((k : ℝ) - 1) ^ (q + p) = ((k : ℝ) - 1) ^ q * ((k : ℝ) - 1) ^ p by
        rw [← hk_sub]; exact Real.rpow_add hkm1_pos q p,
      show 1 - s * (c / ((k : ℝ) - 1) ^ p) = (((k : ℝ) - 1) ^ p - c * s) / ((k : ℝ) - 1) ^ p by
        field_simp [hnp_ne],
      show 1 - s * (c / (k : ℝ) ^ p) = ((k : ℝ) ^ p - c * s) / (k : ℝ) ^ p by
        field_simp [hkp_ne]]
    field_simp [ha.ne', hnp_ne, hkp_ne, hnq_ne, hkq_ne, hden_n, hden_k]
    ring

/-- Exact difference between `tikhonovParamC s (polyEps c p) (polyQ a q) k` and the literal
source formula `polyTikhonovParamCpSource s a q c p k` when `k ≥ 2` and the denominators are
nonzero. -/
theorem tikhonovParamC_poly_sub_CpSource {s a q c p : ℝ} (hs : 0 < s) (ha : 0 < a) (hc : 0 < c)
    (hp : 0 < p) {k : ℕ} (hk : 2 ≤ k) (h1 : (k : ℝ) ≠ (c * s) ^ (1 / p))
    (h2 : (k : ℝ) ≠ (c * s) ^ (1 / p) + 1) :
    tikhonovParamC s (polyEps c p) (polyQ a q) k - polyTikhonovParamCpSource s a q c p k =
      (2 * s ^ 2 * (k : ℝ) ^ p * c * (1 - s) * ((k : ℝ) - 1) ^ p) /
        (a ^ 2 * ((k : ℝ) - 1) ^ q * (k : ℝ) ^ q *
          (((k : ℝ) - 1) ^ p - c * s) * ((k : ℝ) ^ p - c * s) ^ 2) := by
  rw [tikhonovParamC_poly_eq_repaired_Cp hs ha hc hp k, polyTikhonovParamCp_def,
    polyTikhonovParamCpSource_def]
  have hcond : ¬ (k ≤ 1 ∨ (k : ℝ) = (c * s) ^ (1 / p) ∨ (k : ℝ) = (c * s) ^ (1 / p) + 1) := by
    rintro (h | h | h) <;> [omega; exact h1 h; exact h2 h]
  simp only [hcond, ↓reduceIte]
  ring

/-- Whenever `s ≠ 1`, `2 ≤ k`, and the denominators are nonzero, `tikhonovParamC` differs from
the literal source formula `polyTikhonovParamCpSource`. -/
theorem tikhonovParamC_poly_ne_CpSource_of_ne_one {s a q c p : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    (ha : 0 < a) (hc : 0 < c) (hp : 0 < p) {k : ℕ} (hk : 2 ≤ k)
    (h1 : (k : ℝ) ≠ (c * s) ^ (1 / p)) (h2 : (k : ℝ) ≠ (c * s) ^ (1 / p) + 1) :
    tikhonovParamC s (polyEps c p) (polyQ a q) k ≠ polyTikhonovParamCpSource s a q c p k := by
  rw [← sub_ne_zero, tikhonovParamC_poly_sub_CpSource hs ha hc hp hk h1 h2]
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkm1_real_pos : 0 < (k : ℝ) - 1 := by
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hden_n : ((k : ℝ) - 1) ^ p - c * s ≠ 0 := by
    rw [← hk_sub, ne_eq, rpow_sub_mul_eq_zero_iff hs hc hp (by omega), hk_sub]
    exact fun h ↦ h2 (by linarith)
  have hden_k : (k : ℝ) ^ p - c * s ≠ 0 := by
    rw [ne_eq, rpow_sub_mul_eq_zero_iff hs hc hp (by omega)]
    exact h1
  refine div_ne_zero ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 hs.ne')) (Real.rpow_pos_of_pos hk_pos p).ne') hc.ne')
      (sub_ne_zero.mpr hs1.symm)) (Real.rpow_pos_of_pos hkm1_real_pos p).ne'
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha.ne')
      (Real.rpow_pos_of_pos hkm1_real_pos q).ne') (Real.rpow_pos_of_pos hk_pos q).ne') hden_n)
      (pow_ne_zero 2 hden_k)

/-- Convergence of the inertial parameter `inertialParam s (polyEps c p) (polyQ a q) n → 1`
as `n → ∞`. -/
theorem tendsto_inertialParam_poly_one (s : ℝ) {a q c p : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hp : 0 < p) :
    Tendsto (inertialParam s (polyEps c p) (polyQ a q)) atTop (𝓝 1) := by
  have hratio : Tendsto (fun k ↦ polyQ a q (k + 1) / polyQ a q k) atTop (𝓝 1) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne']
    have hrpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ q) 1 :=
      Real.continuousAt_rpow_const 1 q (Or.inl one_ne_zero)
    refine (by simpa [Function.comp_def] using hrpow_cont.tendsto.comp hbase :
      Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / (k : ℝ)) ^ q) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [polyQ_def, polyQ_def, mul_div_mul_left _ _ ha.ne', Real.div_rpow (by positivity) hk_pos.le]
    push_cast; rfl
  exact tendsto_inertialParam_one s (tendsto_polyEps_zero c hp) (tendsto_polyQ_atTop ha hq) hratio

/-- Eventual positivity of `tikhonovParamC s (polyEps c p) (polyQ a q)` for `0 < s`, `0 < a`,
`q < 1`, and `0 < p`. -/
theorem eventually_pos_tikhonovParamC_poly {s a q c p : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hq : q < 1) (hp : 0 < p) :
    ∀ᶠ k in atTop, 0 < tikhonovParamC s (polyEps c p) (polyQ a q) k := by
  have hA_lim : Tendsto (fun k ↦ 1 - s * polyEps c p k) atTop (𝓝 1) :=
    tendsto_one_sub_mul_polyEps s c hp
  have hsub1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have hA_pos : ∀ᶠ k in atTop, 0 < 1 - s * polyEps c p k :=
    hA_lim.eventually (lt_mem_nhds zero_lt_one)
  have hAp_pos : ∀ᶠ k in atTop, 0 < 1 - s * polyEps c p (k - 1) := hsub1.eventually hA_pos
  have hprod_lim :
      Tendsto (fun k : ℕ ↦ polyQ a q (k - 1) * (polyEps c p (k - 1) - polyEps c p k))
        atTop (𝓝 0) := by
    have hq_sub_zero : Tendsto (fun k : ℕ ↦ (a * |c| * p) * (k : ℝ) ^ (q - p - 1)) atTop (𝓝 0) := by
      have hpow :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - q + p)).comp tendsto_natCast_atTop_atTop
      simpa [show -(1 - q + p) = q - p - 1 by ring] using hpow.const_mul (a * |c| * p)
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq_sub_zero.comp hsub1)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with k hk2
    have hkm1_ge : 1 ≤ k - 1 := by omega
    have hm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hkm1_ge
    have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hrpow_est := rpow_neg_sub_succ_le hm_pos hp
    have hcomb : ((k - 1 : ℕ) : ℝ) ^ q * ((k - 1 : ℕ) : ℝ) ^ (-p - 1) =
        ((k - 1 : ℕ) : ℝ) ^ (q - p - 1) := by rw [← Real.rpow_add hm_pos]; ring_nf
    dsimp only [Function.comp_def]
    rw [polyEps_eq_mul_rpow_neg hkm1_ge, polyEps_eq_mul_rpow_neg (by omega : 1 ≤ k), ← hk_eq,
      ← mul_sub, abs_mul, abs_of_pos (polyQ_pos ha q hkm1_ge), abs_mul,
      abs_of_nonneg hrpow_est.1, polyQ_def]
    calc
      a * ((k - 1 : ℕ) : ℝ) ^ q *
            (|c| * (((k - 1 : ℕ) : ℝ) ^ (-p) - (((k - 1 : ℕ) : ℝ) + 1) ^ (-p)))
          ≤ a * ((k - 1 : ℕ) : ℝ) ^ q * (|c| * (p * ((k - 1 : ℕ) : ℝ) ^ (-p - 1))) := by
            gcongr; exact hrpow_est.2
      _ = (a * |c| * p) * (((k - 1 : ℕ) : ℝ) ^ q * ((k - 1 : ℕ) : ℝ) ^ (-p - 1)) := by ring
      _ = (a * |c| * p) * ((k - 1 : ℕ) : ℝ) ^ (q - p - 1) := by rw [hcomb]
  have hinner_pos :
      ∀ᶠ k in atTop,
        0 < (1 - s * polyEps c p k) - polyQ a q (k - 1) * (polyEps c p (k - 1) - polyEps c p k) :=
    (by simpa using hA_lim.sub hprod_lim :
      Tendsto (fun k ↦ (1 - s * polyEps c p k) -
        polyQ a q (k - 1) * (polyEps c p (k - 1) - polyEps c p k)) atTop (𝓝 1)).eventually
      (lt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 2, hA_pos, hAp_pos, hinner_pos] with k hk2 hAk hAp hinner
  have hqk_pos : 0 < polyQ a q k := polyQ_pos ha q (by omega)
  have hqp_pos : 0 < polyQ a q (k - 1) := polyQ_pos ha q (by omega)
  have hden_ne :
      (1 - s * polyEps c p (k - 1)) * (1 - s * polyEps c p k) *
        polyQ a q (k - 1) * polyQ a q k ≠ 0 := by positivity
  rw [tikhonovParamC_eq_of_ne_zero hk2 hden_ne,
    show s / polyQ a q (k - 1) - s ^ 2 * polyEps c p k / polyQ a q (k - 1) -
        s * (polyEps c p (k - 1) - polyEps c p k) =
      (s / polyQ a q (k - 1)) * ((1 - s * polyEps c p k) -
        polyQ a q (k - 1) * (polyEps c p (k - 1) - polyEps c p k)) by field_simp [hqp_pos.ne']]
  positivity

/-- Convergence `tikhonovParamC s (polyEps c p) (polyQ a q) k → 0` as `k → ∞` for `0 < a`,
`0 < q`, and `0 < p`. -/
theorem tendsto_tikhonovParamC_poly_zero (s : ℝ) {a q c p : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hp : 0 < p) :
    Tendsto (tikhonovParamC s (polyEps c p) (polyQ a q)) atTop (𝓝 0) := by
  have hε_lim := tendsto_polyEps_zero c hp
  have hq_lim := tendsto_polyQ_atTop ha hq
  have hsub1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have hA_lim := tendsto_one_sub_mul_polyEps s c hp
  have hA_ne : ∀ᶠ k in atTop, 1 - s * polyEps c p k ≠ 0 :=
    (hA_lim.eventually (lt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.ne'
  have hAp_ne : ∀ᶠ k in atTop, 1 - s * polyEps c p (k - 1) ≠ 0 := hsub1.eventually hA_ne
  have hpref :
      Tendsto (fun k ↦ (2 * s) / ((1 - s * polyEps c p (k - 1)) * (1 - s * polyEps c p k) ^ 2))
        atTop (𝓝 (2 * s)) := by
    have hden : Tendsto (fun k ↦ ((1 - s * polyEps c p (k - 1)) *
        (1 - s * polyEps c p k) ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using ((hA_lim.comp hsub1).mul (hA_lim.pow 2)).inv₀
        (by norm_num : (1 : ℝ) * 1 ^ 2 ≠ 0)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * s)).mul hden
  have hinv_qk := tendsto_inv_atTop_zero.comp hq_lim
  have hinv_qp := tendsto_inv_atTop_zero.comp (hq_lim.comp hsub1)
  have hbracket :
      Tendsto (fun k ↦ s / polyQ a q (k - 1) - s ^ 2 * polyEps c p k / polyQ a q (k - 1) -
          s * (polyEps c p (k - 1) - polyEps c p k)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦ s / polyQ a q (k - 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_qp.const_mul s
    have ht2 : Tendsto (fun k ↦ s ^ 2 * polyEps c p k / polyQ a q (k - 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (hε_lim.const_mul (s ^ 2)).mul hinv_qp
    have ht3 : Tendsto (fun k ↦ s * (polyEps c p (k - 1) - polyEps c p k)) atTop (𝓝 0) := by
      simpa using ((hε_lim.comp hsub1).sub hε_lim).const_mul s
    simpa using (ht1.sub ht2).sub ht3
  refine (by simpa using (hpref.mul hinv_qk).mul hbracket :
    Tendsto (fun k ↦ ((2 * s) / ((1 - s * polyEps c p (k - 1)) * (1 - s * polyEps c p k) ^ 2)) *
      (polyQ a q k)⁻¹ * (s / polyQ a q (k - 1) - s ^ 2 * polyEps c p k / polyQ a q (k - 1) -
        s * (polyEps c p (k - 1) - polyEps c p k))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 2, hA_ne, hAp_ne] with k hk2 h1k h1p
  have hqk_pos := polyQ_pos ha q (by omega : 1 ≤ k)
  have hqp_pos := polyQ_pos ha q (by omega : 1 ≤ k - 1)
  have hden_ne : (1 - s * polyEps c p (k - 1)) * (1 - s * polyEps c p k) *
      polyQ a q (k - 1) * polyQ a q k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1p h1k) hqp_pos.ne') hqk_pos.ne'
  rw [tikhonovParamC_eq_of_ne_zero hk2 hden_ne]
  field_simp [h1p, h1k, hqk_pos.ne']

end SpecializedFormulas

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Objectives and Intended-Domain Witnesses -/

section PlanarQuadratic

/-- Planar quadratic objective $f(x, y) = (\alpha x + \beta y)^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarQuadObj (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α * x 0 + β * x 1) ^ 2

theorem planarQuadObj_def (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadObj α β x = (α * x 0 + β * x 1) ^ 2 := rfl

@[simp]
theorem planarQuadObj_zero (α β : ℝ) : planarQuadObj α β 0 = 0 := by simp [planarQuadObj_def]

/-- Gradient of `planarQuadObj α β`:
$\nabla f(x, y) = (2 \alpha (\alpha x + \beta y), 2 \beta (\alpha x + \beta y))$. -/
def planarQuadGrad (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * α * (α * x 0 + β * x 1), 2 * β * (α * x 0 + β * x 1)]

theorem planarQuadGrad_def (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadGrad α β x =
      WithLp.toLp 2 ![2 * α * (α * x 0 + β * x 1), 2 * β * (α * x 0 + β * x 1)] := rfl

@[simp]
theorem planarQuadGrad_zero (α β : ℝ) : planarQuadGrad α β 0 = 0 := by
  ext i; fin_cases i <;> simp [planarQuadGrad_def]

theorem planarQuadGrad_apply_zero (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadGrad α β x 0 = 2 * α * (α * x 0 + β * x 1) := rfl

theorem planarQuadGrad_apply_one (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadGrad α β x 1 = 2 * β * (α * x 0 + β * x 1) := rfl

/-- Shifted planar quadratic objective $f(x, y) = (\alpha x + \beta y - \gamma)^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def shiftedPlanarQuadObj (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α * x 0 + β * x 1 - γ) ^ 2

theorem shiftedPlanarQuadObj_def (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedPlanarQuadObj α β γ x = (α * x 0 + β * x 1 - γ) ^ 2 := rfl

@[simp]
theorem shiftedPlanarQuadObj_zero (α β γ : ℝ) : shiftedPlanarQuadObj α β γ 0 = γ ^ 2 := by
  simp [shiftedPlanarQuadObj_def]

/-- Gradient of `shiftedPlanarQuadObj α β γ`. -/
def shiftedPlanarQuadGrad (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * α * (α * x 0 + β * x 1 - γ), 2 * β * (α * x 0 + β * x 1 - γ)]

theorem shiftedPlanarQuadGrad_def (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedPlanarQuadGrad α β γ x =
      WithLp.toLp 2 ![2 * α * (α * x 0 + β * x 1 - γ), 2 * β * (α * x 0 + β * x 1 - γ)] := rfl

@[simp]
theorem shiftedPlanarQuadGrad_zero (α β γ : ℝ) :
    shiftedPlanarQuadGrad α β γ 0 = WithLp.toLp 2 ![-(2 * α * γ), -(2 * β * γ)] := by
  ext i; fin_cases i <;> simp [shiftedPlanarQuadGrad_def]

theorem shiftedPlanarQuadGrad_apply_zero (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedPlanarQuadGrad α β γ x 0 = 2 * α * (α * x 0 + β * x 1 - γ) := rfl

theorem shiftedPlanarQuadGrad_apply_one (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedPlanarQuadGrad α β γ x 1 = 2 * β * (α * x 0 + β * x 1 - γ) := rfl

/-- Global convexity of `shiftedPlanarQuadObj α β γ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_shiftedPlanarQuadObj (α β γ : ℝ) :
    ConvexOn ℝ Set.univ (shiftedPlanarQuadObj α β γ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [shiftedPlanarQuadObj_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [show α * (a * x 0 + b * y 0) + β * (a * x 1 + b * y 1) - γ =
      a * (α * x 0 + β * x 1 - γ) + b * (α * y 0 + β * y 1 - γ) by
    linear_combination γ * hab]
  have hsq : 0 ≤ a * b * ((α * x 0 + β * x 1 - γ) - (α * y 0 + β * y 1 - γ)) ^ 2 := by
    positivity
  have hident :
      a * (α * x 0 + β * x 1 - γ) ^ 2 + b * (α * y 0 + β * y 1 - γ) ^ 2 -
          (a * (α * x 0 + β * x 1 - γ) + b * (α * y 0 + β * y 1 - γ)) ^ 2 =
        a * b * ((α * x 0 + β * x 1 - γ) - (α * y 0 + β * y 1 - γ)) ^ 2 := by
    linear_combination
      -(a * (α * x 0 + β * x 1 - γ) ^ 2 + b * (α * y 0 + β * y 1 - γ) ^ 2) * hab
  linarith

/-- Global convexity of `planarQuadObj α β` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_planarQuadObj (α β : ℝ) : ConvexOn ℝ Set.univ (planarQuadObj α β) := by
  rw [show planarQuadObj α β = shiftedPlanarQuadObj α β 0 by
    ext x; simp [planarQuadObj_def, shiftedPlanarQuadObj_def]]
  exact convexOn_shiftedPlanarQuadObj α β 0

private lemma inner_pair_eq (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 ![α, β], x⟫_ℝ = α * x 0 + β * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change x 0 * α + x 1 * β = α * x 0 + β * x 1; ring

private lemma norm_pair_sq (α β : ℝ) :
    ‖(WithLp.toLp 2 ![α, β] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = α ^ 2 + β ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pair_eq]
  change α * α + β * β = α ^ 2 + β ^ 2; ring

/-- Sharp Lipschitz-gradient characterization of `shiftedPlanarQuadObj α β γ` with Lipschitz
constant `2 * (α ^ 2 + β ^ 2)`. -/
theorem hasLipschitzGrad_shiftedPlanarQuadObj (α β γ : ℝ) :
    TauCeti.HasLipschitzGrad (2 * (α ^ 2 + β ^ 2))
      (shiftedPlanarQuadObj α β γ) (shiftedPlanarQuadGrad α β γ) := by
  set e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![α, β]
  have he_inner : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪e, z⟫_ℝ = α * z 0 + β * z 1 :=
    inner_pair_eq α β
  have he_norm_sq : ‖e‖ ^ 2 = α ^ 2 + β ^ 2 := norm_pair_sq α β
  have hgrad_smul : ∀ z : EuclideanSpace ℝ (Fin 2),
      shiftedPlanarQuadGrad α β γ z = (2 * (⟪e, z⟫_ℝ - γ)) • e := by
    intro z; ext i; fin_cases i
    · simp only [shiftedPlanarQuadGrad_def, PiLp.smul_apply, smul_eq_mul, he_inner]
      change 2 * α * (α * z 0 + β * z 1 - γ) = 2 * (α * z 0 + β * z 1 - γ) * α; ring
    · simp only [shiftedPlanarQuadGrad_def, PiLp.smul_apply, smul_eq_mul, he_inner]
      change 2 * β * (α * z 0 + β * z 1 - γ) = 2 * (α * z 0 + β * z 1 - γ) * β; ring
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪e, z⟫_ℝ - γ) (innerSL ℝ e) x := by
      simpa using ((innerSL ℝ e).hasFDerivAt).sub_const γ
    refine ((hlin.mul hlin).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.mul_apply, shiftedPlanarQuadObj_def, he_inner, sq]
    · ext v; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hgrad_smul,
        real_inner_smul_left]; ring
  · rw [hgrad_smul x, hgrad_smul y]
    rw [show (2 * (⟪e, x⟫_ℝ - γ)) • e - (2 * (⟪e, y⟫_ℝ - γ)) • e = (2 * ⟪e, x - y⟫_ℝ) • e by
      rw [← sub_smul, inner_sub_right]; congr 1; ring]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |⟪e, x - y⟫_ℝ| * ‖e‖ ≤ 2 * (‖e‖ * ‖x - y‖) * ‖e‖ := by
        gcongr; exact abs_real_inner_le_norm e (x - y)
      _ = 2 * (α ^ 2 + β ^ 2) * ‖x - y‖ := by rw [← he_norm_sq]; ring

/-- Sharp Lipschitz-gradient characterization of `planarQuadObj α β` with constant
`2 * (α ^ 2 + β ^ 2)`. -/
theorem hasLipschitzGrad_planarQuadObj (α β : ℝ) :
    TauCeti.HasLipschitzGrad (2 * (α ^ 2 + β ^ 2)) (planarQuadObj α β) (planarQuadGrad α β) := by
  rw [show planarQuadObj α β = shiftedPlanarQuadObj α β 0 by
    ext x; simp [planarQuadObj_def, shiftedPlanarQuadObj_def],
    show planarQuadGrad α β = shiftedPlanarQuadGrad α β 0 by
    ext x i; fin_cases i <;> simp [planarQuadGrad_def, shiftedPlanarQuadGrad_def]]
  exact hasLipschitzGrad_shiftedPlanarQuadObj α β 0

/-- Lipschitz-gradient characterization of `planarQuadObj α β` using the constant
$L = 2 \sqrt{2} \sqrt{(\alpha^2 + \beta^2) \max(\alpha^2, \beta^2)}$. -/
theorem hasLipschitzGrad_planarQuadObj_sqrt (α β : ℝ) :
    TauCeti.HasLipschitzGrad
      (2 * Real.sqrt 2 * Real.sqrt ((α ^ 2 + β ^ 2) * max (α ^ 2) (β ^ 2)))
      (planarQuadObj α β) (planarQuadGrad α β) := by
  refine (hasLipschitzGrad_planarQuadObj α β).mono ?_
  have hsum : α ^ 2 + β ^ 2 ≤ 2 * max (α ^ 2) (β ^ 2) := by
    linarith [le_max_left (α ^ 2) (β ^ 2), le_max_right (α ^ 2) (β ^ 2)]
  have hle : (α ^ 2 + β ^ 2) ^ 2 ≤ 2 * ((α ^ 2 + β ^ 2) * max (α ^ 2) (β ^ 2)) :=
    (sq (α ^ 2 + β ^ 2) ▸ mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ α ^ 2 + β ^ 2)).trans_eq (by ring)
  have hsqrt :
      α ^ 2 + β ^ 2 ≤ Real.sqrt 2 * Real.sqrt ((α ^ 2 + β ^ 2) * max (α ^ 2) (β ^ 2)) := by
    nth_rw 1 [← Real.sqrt_sq (by positivity : 0 ≤ α ^ 2 + β ^ 2)]
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hle
  linarith

/-- Characterization of the global minimizer set of `planarQuadObj α β` when `β ≠ 0`:
`x ∈ argminSet (planarQuadObj α β) ↔ x 1 = -(α / β) * x 0`. -/
theorem mem_argminSet_planarQuadObj_iff {α β : ℝ} (hβ : β ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Optimization.argminSet (planarQuadObj α β) ↔ x 1 = -(α / β) * x 0 := by
  rw [Optimization.mem_argminSet, isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun hx y ↦ ?_⟩
  · have h0 := hmin 0
    rw [planarQuadObj_zero, planarQuadObj_def] at h0
    have hlin : α * x 0 + β * x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    field_simp [hβ]; linarith
  · rw [planarQuadObj_def, planarQuadObj_def, hx,
      show α * x 0 + β * (-(α / β) * x 0) = 0 by field_simp [hβ]; ring, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- The minimal-norm global minimizer of `planarQuadObj α β` is `0`. -/
theorem minNormMinimizer_planarQuadObj (α β : ℝ) :
    Optimization.minNormMinimizer (planarQuadObj α β) = 0 := by
  have hmin0 : IsMinOn (planarQuadObj α β) Set.univ 0 := by
    rw [isMinOn_univ_iff]; intro y; rw [planarQuadObj_zero, planarQuadObj_def]; exact sq_nonneg _
  exact (Optimization.eq_minNormMinimizer_of_isMinOn (convexOn_planarQuadObj α β)
    (hasLipschitzGrad_planarQuadObj α β).continuous hmin0 fun _ _ ↦ by simp).symm

/-- Characterization of the global minimizer set of `shiftedPlanarQuadObj α β γ` when `β ≠ 0`:
`x ∈ argminSet (shiftedPlanarQuadObj α β γ) ↔ x 1 = (γ - α * x 0) / β`. -/
theorem mem_argminSet_shiftedPlanarQuadObj_iff {α β : ℝ} (hβ : β ≠ 0) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Optimization.argminSet (shiftedPlanarQuadObj α β γ) ↔ x 1 = (γ - α * x 0) / β := by
  rw [Optimization.mem_argminSet, isMinOn_univ_iff]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, γ / β]
  have hz0 : shiftedPlanarQuadObj α β γ z = 0 := by
    change (α * 0 + β * (γ / β) - γ) ^ 2 = 0
    rw [show α * 0 + β * (γ / β) - γ = 0 by field_simp [hβ]; ring, zero_pow two_ne_zero]
  refine ⟨fun hmin ↦ ?_, fun hx y ↦ ?_⟩
  · have hle := hmin z
    rw [hz0, shiftedPlanarQuadObj_def] at hle
    have hlin : α * x 0 + β * x 1 - γ = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    field_simp [hβ]; linarith
  · rw [shiftedPlanarQuadObj_def, shiftedPlanarQuadObj_def, hx,
      show α * x 0 + β * ((γ - α * x 0) / β) - γ = 0 by field_simp [hβ]; ring,
      zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Exact closed form of the minimal-norm global minimizer of `shiftedPlanarQuadObj α β γ`
when `α ^ 2 + β ^ 2 ≠ 0`. -/
theorem minNormMinimizer_shiftedPlanarQuadObj {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 ≠ 0) (γ : ℝ) :
    Optimization.minNormMinimizer (shiftedPlanarQuadObj α β γ) =
      (γ / (α ^ 2 + β ^ 2)) • WithLp.toLp 2 ![α, β] := by
  let xStar : EuclideanSpace ℝ (Fin 2) := (γ / (α ^ 2 + β ^ 2)) • WithLp.toLp 2 ![α, β]
  have hx0 : xStar 0 = γ / (α ^ 2 + β ^ 2) * α := rfl
  have hx1 : xStar 1 = γ / (α ^ 2 + β ^ 2) * β := rfl
  have hval0 : shiftedPlanarQuadObj α β γ xStar = 0 := by
    rw [shiftedPlanarQuadObj_def, hx0, hx1,
      show α * (γ / (α ^ 2 + β ^ 2) * α) + β * (γ / (α ^ 2 + β ^ 2) * β) - γ = 0 by
        field_simp [hαβ]; ring, zero_pow two_ne_zero]
  have hmin : IsMinOn (shiftedPlanarQuadObj α β γ) Set.univ xStar := by
    rw [isMinOn_univ_iff]; intro y; rw [hval0, shiftedPlanarQuadObj_def]; exact sq_nonneg _
  have hnorm_le : ∀ y ∈ Optimization.argminSet (shiftedPlanarQuadObj α β γ), ‖xStar‖ ≤ ‖y‖ := by
    intro y hy
    have hy_eq : α * y 0 + β * y 1 = γ := by
      have hle := isMinOn_univ_iff.1 (Optimization.mem_argminSet.mp hy) xStar
      rw [hval0, shiftedPlanarQuadObj_def] at hle
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hnorm_x : ‖xStar‖ ^ 2 = γ ^ 2 / (α ^ 2 + β ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two, hx0, hx1]
      simp only [RCLike.inner_apply, conj_trivial]; field_simp [hαβ]
    have hnorm_y : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    have hpos : 0 < α ^ 2 + β ^ 2 := lt_of_le_of_ne (by positivity) hαβ.symm
    have hcs : (α * y 0 + β * y 1) ^ 2 ≤ (α ^ 2 + β ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
      linarith [sq_nonneg (α * y 1 - β * y 0),
        show (α ^ 2 + β ^ 2) * (y 0 ^ 2 + y 1 ^ 2) - (α * y 0 + β * y 1) ^ 2 =
          (α * y 1 - β * y 0) ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hnorm_x, hnorm_y, div_le_iff₀ hpos, ← hy_eq]; linarith)
  exact (Optimization.eq_minNormMinimizer_of_isMinOn (convexOn_shiftedPlanarQuadObj α β γ)
    (hasLipschitzGrad_shiftedPlanarQuadObj α β γ).continuous hmin hnorm_le).symm

/-- **Intended-domain witness and source-`(Cp)` counterexample:**
on `EuclideanSpace ℝ (Fin 2)` with `f = planarQuadObj (1 / 2) (1 / 2)`, `L = 1`, `s = 1 / 2`,
`a = 1`, `q = 3 / 4`, `c = 1`, `p = 1`:
1. `f` is convex with `1`-Lipschitz gradient;
2. `Optimization.argminSet f` contains distinct nonzero points `(1, -1)` and `(-1, 1)` and has
   `Optimization.minNormMinimizer f = 0`;
3. every step, `(Q)`, monotonicity, bounded-ratio, and asymptotic hypothesis holds (`k₀ = 2`);
4. `tikhonovParamC` differs from `polyTikhonovParamCpSource` at `k = 2` (where
   `polyTikhonovParamCpSource = 0 < tikhonovParamC`) and for every `k ≥ k₂` in the `(Q)`-tail. -/
theorem planarQuad_doubleTikhonov_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := planarQuadObj (1 / 2) (1 / 2)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      planarQuadGrad (1 / 2) (1 / 2)
    let ε : ℕ → ℝ := polyEps 1 1
    let Q : ℕ → ℝ := polyQ 1 (3 / 4)
    let s : ℝ := 1 / 2
    ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      (WithLp.toLp 2 ![1, -1] ∈ Optimization.argminSet f ∧
        WithLp.toLp 2 ![-1, 1] ∈ Optimization.argminSet f ∧
        (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![-1, 1]) ∧
      Optimization.minNormMinimizer f = 0 ∧
      (0 : ℝ) < s ∧ s < 1 / 1 ∧
      SatisfiesStepCondition 1 s ε 2 ∧
      (∀ k ≥ 2, 0 < 1 - s * ε k) ∧
      (∃ k₂ ≥ 2, SatisfiesQCondition s ε Q k₂ ∧
        BddAbove ((fun k ↦ Q k * ε k / (Q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)) ∧
        MonotoneOn (fun k ↦ Q k ^ 2 * ε k) (Set.Ici k₂) ∧
        ∀ k ≥ k₂, tikhonovParamC s ε Q k ≠ polyTikhonovParamCpSource s 1 (3 / 4) 1 1 k) ∧
      Tendsto (fun k ↦ Q k ^ 2 * ε k) atTop atTop ∧
      Tendsto (fun k ↦ Q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0) ∧
      polyTikhonovParamCpSource s 1 (3 / 4) 1 1 2 = 0 ∧
      0 < tikhonovParamC s ε Q 2 := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := planarQuadObj (1 / 2) (1 / 2)
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarQuadGrad (1 / 2) (1 / 2)
  set ε : ℕ → ℝ := polyEps 1 1
  set Q : ℕ → ℝ := polyQ 1 (3 / 4)
  set s : ℝ := 1 / 2
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g :=
    (hasLipschitzGrad_planarQuadObj (1 / 2) (1 / 2)).mono (by norm_num)
  have hne_half : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hp1 : WithLp.toLp 2 ![1, -1] ∈ Optimization.argminSet f :=
    (mem_argminSet_planarQuadObj_iff hne_half _).mpr (by
      change (-1 : ℝ) = -(1 / 2 / (1 / 2)) * 1; norm_num)
  have hp2 : WithLp.toLp 2 ![-1, 1] ∈ Optimization.argminSet f :=
    (mem_argminSet_planarQuadObj_iff hne_half _).mpr (by
      change (1 : ℝ) = -(1 / 2 / (1 / 2)) * (-1); norm_num)
  have hne_pts : (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![-1, 1] := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    change (1 : ℝ) = -1 at h0; norm_num at h0
  have hidx_le : polyStepIndex 1 s 1 1 ≤ 2 := by
    rw [polyStepIndex_def,
      show (1 * s / (1 - 1 * s)) ^ (1 / (1 : ℝ)) = 1 by dsimp only [s]; norm_num,
      Nat.floor_one]
  have hS : SatisfiesStepCondition 1 s ε 2 := by
    rw [satisfiesStepCondition_iff]
    refine ⟨by dsimp only [s]; norm_num, fun k hk ↦ ?_⟩
    exact (satisfiesStepCondition_iff.mp
      (satisfiesStepCondition_polyEps (L := 1) (s := s) (c := 1) (p := 1) zero_le_one
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num) zero_lt_one zero_lt_one)).2
      k (le_trans hidx_le hk)
  have hpos_den : ∀ k ≥ 2, 0 < 1 - s * ε k := fun k hk ↦
    one_sub_mul_polyEps_pos (L := 1) (s := s) (c := 1) (p := 1) zero_le_one
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num) zero_lt_one zero_lt_one
      (le_trans hidx_le hk)
  obtain ⟨kQ, _, hQ⟩ :=
    exists_satisfiesQCondition_poly_of_lt_one (s := s) (a := 1) (q := 3 / 4) (c := 1) (p := 1)
      (by dsimp only [s]; norm_num) zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one
  let k₂ : ℕ := max kQ 2
  have hk2_ge : 2 ≤ k₂ := le_max_right kQ 2
  have hne_all : ∀ k ≥ k₂,
      tikhonovParamC s ε Q k ≠ polyTikhonovParamCpSource s 1 (3 / 4) 1 1 k := by
    intro k hk
    have hk_ge2 : 2 ≤ k := le_trans hk2_ge hk
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
    have hnot1 : (k : ℝ) ≠ (1 * s) ^ (1 / (1 : ℝ)) := by
      rw [show (1 * s) ^ (1 / (1 : ℝ)) = 1 / 2 by dsimp only [s]; norm_num]; linarith
    have hnot2 : (k : ℝ) ≠ (1 * s) ^ (1 / (1 : ℝ)) + 1 := by
      rw [show (1 * s) ^ (1 / (1 : ℝ)) + 1 = 3 / 2 by dsimp only [s]; norm_num]; linarith
    exact tikhonovParamC_poly_ne_CpSource_of_ne_one (by dsimp only [s]; norm_num)
      (by dsimp only [s]; norm_num) zero_lt_one zero_lt_one zero_lt_one hk_ge2 hnot1 hnot2
  have hsrc2 : polyTikhonovParamCpSource s 1 (3 / 4) 1 1 2 = 0 := by
    rw [polyTikhonovParamCpSource_def]
    split_ifs with h
    · rfl
    · push_cast
      rw [show ((2 : ℝ) - 1) ^ (1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) - 1 * ((2 : ℝ) - 1) ^ (1 : ℝ) -
          1 * 1 * ((2 : ℝ) - 1) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 : ℝ) +
          1 * 1 * ((2 : ℝ) - 1) ^ ((3 / 4 : ℝ) + 1) = 0 by
        norm_num [show (2 : ℝ) - 1 = 1 by norm_num], mul_zero, zero_div]
  have hc2_pos : 0 < tikhonovParamC s ε Q 2 := by
    rw [tikhonovParamC_poly_eq_repaired_Cp (by dsimp only [s]; norm_num) zero_lt_one zero_lt_one
      zero_lt_one 2, polyTikhonovParamCp_def]
    split_ifs with h
    · exfalso; dsimp only [s] at h; norm_num at h
    · push_cast
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow]
      have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
      dsimp only [s]; norm_num; positivity
  refine ⟨convexOn_planarQuadObj (1 / 2) (1 / 2), hsmooth, ⟨hp1, hp2, hne_pts⟩,
    minNormMinimizer_planarQuadObj (1 / 2) (1 / 2), by norm_num, by norm_num, hS, hpos_den,
    ⟨k₂, hk2_ge, satisfiesQCondition_mono (le_max_left kQ 2) hQ,
      bddAbove_poly_ratio zero_lt_one zero_lt_one (3 / 4) 1 (k₂ + 1),
      (monotoneOn_poly_sq_mul_eps zero_lt_one zero_lt_one
          (by norm_num : (1 : ℝ) < 2 * (3 / 4))).mono
        (Set.Ici_subset_Ici.mpr (by omega : 1 ≤ k₂)), hne_all⟩,
    tendsto_poly_sq_mul_eps_atTop zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 2 * (3 / 4)),
    tendsto_poly_q_eps_diff_zero zero_lt_one (by norm_num : (3 / 4 : ℝ) < 1)
      zero_lt_one zero_lt_one,
    hsrc2, hc2_pos⟩

/-- **Shifted intended-domain witness with nonzero minimal-norm solution:**
for `f = shiftedPlanarQuadObj 1 1 2` (`L = 4`, `s = 1 / 8`, `a = 1`, `q = 4 / 5`, `c = 1`, `p = 1`),
`argminSet f` is the affine line `x 1 = 2 - x 0` excluding `0`, `minNormMinimizer f = (1, 1) ≠ 0`,
and all standing and polynomial parameter hypotheses hold jointly. -/
theorem shiftedPlanarQuad_nonzero_minNorm_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := shiftedPlanarQuadObj 1 1 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := shiftedPlanarQuadGrad 1 1 2
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ε : ℕ → ℝ := polyEps 1 1
    let Q : ℕ → ℝ := polyQ 1 (4 / 5)
    let s : ℝ := 1 / 8
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 4 f g ∧
      (WithLp.toLp 2 ![2, 0] ∈ Optimization.argminSet f ∧
        WithLp.toLp 2 ![0, 2] ∈ Optimization.argminSet f ∧
        (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![0, 2]) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ Optimization.argminSet f ∧
      Optimization.minNormMinimizer f = xStar ∧ xStar ≠ 0 ∧ SatisfiesStepCondition 4 s ε 1 ∧
      (∀ k ≥ 1, 0 < 1 - s * ε k) ∧
      (∃ k₂ ≥ 1, SatisfiesQCondition s ε Q k₂ ∧
        BddAbove ((fun k ↦ Q k * ε k / (Q (k - 1) * ε (k - 1))) '' Set.Ici (k₂ + 1)) ∧
        MonotoneOn (fun k ↦ Q k ^ 2 * ε k) (Set.Ici k₂)) ∧
      Tendsto (fun k ↦ Q k ^ 2 * ε k) atTop atTop ∧
      Tendsto (fun k ↦ Q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := shiftedPlanarQuadObj 1 1 2
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := shiftedPlanarQuadGrad 1 1 2
  set xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set ε : ℕ → ℝ := polyEps 1 1
  set Q : ℕ → ℝ := polyQ 1 (4 / 5)
  set s : ℝ := 1 / 8
  have hsmooth : TauCeti.HasLipschitzGrad 4 f g :=
    (hasLipschitzGrad_shiftedPlanarQuadObj 1 1 2).mono (by norm_num)
  have hp1 : WithLp.toLp 2 ![2, 0] ∈ Optimization.argminSet f :=
    (mem_argminSet_shiftedPlanarQuadObj_iff one_ne_zero 2 _).mpr
      (by change (0 : ℝ) = (2 - 1 * 2) / 1; norm_num)
  have hp2 : WithLp.toLp 2 ![0, 2] ∈ Optimization.argminSet f :=
    (mem_argminSet_shiftedPlanarQuadObj_iff one_ne_zero 2 _).mpr
      (by change (2 : ℝ) = (2 - 1 * 0) / 1; norm_num)
  have hne_pts : (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![0, 2] := by
    intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    change (2 : ℝ) = 0 at h0; norm_num at h0
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Optimization.argminSet f := by
    rw [mem_argminSet_shiftedPlanarQuadObj_iff one_ne_zero 2]
    change ¬((0 : ℝ) = (2 - 1 * 0) / 1); norm_num
  have hminNorm : Optimization.minNormMinimizer f = xStar := by
    rw [minNormMinimizer_shiftedPlanarQuadObj (by norm_num : (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ≠ 0) 2]
    ext i; fin_cases i <;> simp [xStar] <;> norm_num
  have hxStar_ne : xStar ≠ 0 := by
    intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    change (1 : ℝ) = 0 at h00; norm_num at h00
  have hidx_eq : polyStepIndex 4 s 1 1 = 1 := by
    rw [polyStepIndex_def, show (1 * s / (1 - 4 * s)) ^ (1 / (1 : ℝ)) = 1 / 4 by
      dsimp only [s]; norm_num, Nat.floor_eq_zero.mpr (by norm_num)]
  have hS : SatisfiesStepCondition 4 s ε 1 := by
    simpa [hidx_eq] using satisfiesStepCondition_polyEps (L := 4) (s := s) (c := 1) (p := 1)
      (by norm_num) (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)
      zero_lt_one zero_lt_one
  have hpos_den : ∀ k ≥ 1, 0 < 1 - s * ε k := fun k hk ↦
    one_sub_mul_polyEps_pos (L := 4) (s := s) (c := 1) (p := 1) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num) zero_lt_one zero_lt_one
      (by simpa [hidx_eq] using hk)
  obtain ⟨kQ, hkQ, hQ⟩ := exists_satisfiesQCondition_poly_of_lt_one (s := s) (a := 1) (q := 4 / 5)
    (c := 1) (p := 1) (by dsimp only [s]; norm_num) zero_lt_one (by norm_num) (by norm_num)
    zero_lt_one zero_lt_one
  refine ⟨convexOn_shiftedPlanarQuadObj 1 1 2, hsmooth, ⟨hp1, hp2, hne_pts⟩, h0_not, hminNorm,
    hxStar_ne, hS, hpos_den, ⟨kQ, hkQ, hQ,
      bddAbove_poly_ratio zero_lt_one zero_lt_one (4 / 5) 1 (kQ + 1),
      (monotoneOn_poly_sq_mul_eps zero_lt_one zero_lt_one
          (by norm_num : (1 : ℝ) < 2 * (4 / 5))).mono (Set.Ici_subset_Ici.mpr hkQ)⟩,
    tendsto_poly_sq_mul_eps_atTop zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 2 * (4 / 5)),
    tendsto_poly_q_eps_diff_zero zero_lt_one (by norm_num : (4 / 5 : ℝ) < 1)
      zero_lt_one zero_lt_one⟩

end PlanarQuadratic

end Papers.arxiv_2308_05056

end
