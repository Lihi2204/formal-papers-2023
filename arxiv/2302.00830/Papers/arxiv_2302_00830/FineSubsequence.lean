module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "A note on
   connectedness of Blaschke products", arXiv:2302.00830, https://arxiv.org/abs/2302.00830v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00830.Geometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Fine Subsequence Selection for Strip-Cone Blaschke Products

This module formalizes the subsequence-selection and ratio-estimate lemmas of Section 2 under
standard Lean axioms for Yue Xin and Bingzhe Hou, *"A note on connectedness of Blaschke products"*
(`arXiv:2302.00830v1`):

1. **Möbius-sum monotonicity**: `add_div_one_add_mul_mono`, showing that
   $(a, b) \mapsto \frac{a + b}{1 + a b}$ is componentwise non-decreasing on $[0, 1)^2$.
2. **Pseudo-hyperbolic band subsequence selection**: `exists_subseq_pseudoHyperbolic_band`,
   extracting a strictly monotone subsequence $z_{n_k}$ with
   $\varepsilon \le \rho(z_{n_k}, z_{n_{k+1}}) \le \frac{\varepsilon + \delta}{1 + \varepsilon
   \delta} < 1$.
3. **Two-point boundary-distance ratio bounds**: `lemmaAbLowerBound`, `lemmaAbUpperBound`,
   `norm_one_sub_div_bounds_of_le`, and `norm_one_sub_div_bounds`, bounding
   $\left|\frac{1 - \alpha}{1 - \beta}\right|$ uniformly away from $0$ and $1$ when $\alpha, \beta
   \in B(0, 1)$ have controlled cotangent slopes and pseudo-hyperbolic distance in
   $[\varepsilon, \delta]$.
4. **Asymptotic ratio bounds and summability in a strip cone**: `exists_tail_norm_sub_div_bounds`
   and `exists_tail_norm_one_sub_div_bounds`, proving $0 < C_1 \le
   \left|\frac{\xi - z_{n+1}}{\xi - z_n}\right| \le C_2 < 1$ for $n \ge N$ and
   $\sum_{n=0}^\infty |\xi - z_n| < \infty$.
5. **Existence of fine subsequences and $\widetilde{\mathcal{H}}_{SC}$ inner factors**:
   `exists_fine_subseq` and `exists_fine_factor`, showing that every Blaschke product in
   $\mathcal{H}_{SC}$ admits an inner factor in $\widetilde{\mathcal{H}}_{SC}$.

## Main declarations

- `Papers.arxiv_2302_00830.add_div_one_add_mul_mono`
- `Papers.arxiv_2302_00830.exists_subseq_pseudoHyperbolic_band`
- `Papers.arxiv_2302_00830.lemmaAbLowerBound`, `Papers.arxiv_2302_00830.lemmaAbUpperBound`
- `Papers.arxiv_2302_00830.norm_one_sub_div_bounds_of_le`,
  `Papers.arxiv_2302_00830.norm_one_sub_div_bounds`
- `Papers.arxiv_2302_00830.exists_tail_norm_sub_div_bounds`,
  `Papers.arxiv_2302_00830.exists_tail_norm_one_sub_div_bounds`
- `Papers.arxiv_2302_00830.exists_fine_subseq`
- `Papers.arxiv_2302_00830.exists_fine_factor`
- `Papers.arxiv_2302_00830.counterexample_lemma25_literal`,
  `Papers.arxiv_2302_00830.not_exists_literal_fine_limit`,
  `Papers.arxiv_2302_00830.not_exists_literal_fine_at_one`

## Source correspondence

- Lemma 2.2 (`\label{le2}`, p. 5): `add_div_one_add_mul_mono`.
- Lemma 2.3 (`\label{sublu}`, pp. 5–6): `exists_subseq_pseudoHyperbolic_band`.
- Lemma 2.4 (`\label{ab}`, pp. 6–8): `lemmaAbLowerBound`, `lemmaAbUpperBound`,
  `norm_one_sub_div_bounds_of_le`, `norm_one_sub_div_bounds`.
- Lemma 2.5 (`\label{genlu}`, pp. 8–9): `exists_tail_norm_sub_div_bounds`,
  `exists_tail_norm_one_sub_div_bounds`, `counterexample_lemma25_literal`.
- Definition 2.6 (`\label{fine}`, p. 9): `not_exists_literal_fine_limit`,
  `not_exists_literal_fine_at_one`.
- Lemma 2.7 (`\label{finesub}`, pp. 9–10): `exists_fine_subseq`, `exists_fine_factor`.

## Formalization Notes

- In Lemma 2.5 (`\label{genlu}`, lines 474–486 of `arXiv:2302.00830v1`), the statement introduces
  $SC(\xi, \theta_0, T_1, T_2)$ for general $\xi \in \partial\mathbb{D}$ while writing $|1 - z_n|$
  tending to $1$ in item (1) and $|1 - z_{n+1}|/|1 - z_n|$ and $\sum_n |1 - z_n| < \infty$ in the
  conclusion (anticipating the $\xi = 1$ rotational reduction on line 489, and with a typographical
  $1$ in place of $0$ for the modulus limit, as also seen on lines 575, 672, and 786). For
  $\xi \neq 1$, `counterexample_lemma25_literal` exhibits $\xi = e^{i\pi/3}$ and
  $z_n \in SC(\xi, \pi/3, -1, 1)$ satisfying both $|1 - z_n| \downarrow 1$ and
  $|\xi - z_n| \downarrow 0$ with $\frac{1}{3} \le \rho(z_n, z_{n+1}) \le \frac{1}{2}$, yet
  $|1 - z_{n+1}|/|1 - z_n| \to 1$ and $\sum_n |1 - z_n| = \infty$.
  `exists_tail_norm_sub_div_bounds` proves the general unimodular $\xi$ statement with
  $|\xi - z_n| \downarrow 0$, and `exists_tail_norm_one_sub_div_bounds` specializes to $\xi = 1$.
- In Definition 2.6(2) (`\label{fine}`, line 549 of `arXiv:2302.00830v1`), the condition writes
  "$|\xi - z_n|$ non-increasingly tends to $\xi$" alongside condition (3) (line 558) requiring
  $\sum_{n=1}^\infty |\xi - z_n| < \infty$ (compare Definition 1.3(ii) on line 180, which writes
  "$|\xi - z_n|$ non-increasingly tends to $0$"). `not_exists_literal_fine_limit` shows that
  $(|\xi - z_n| : \mathbb{C}) \to \xi$ and $\sum_n |\xi - z_n| < \infty$ are mutually inconsistent
  for every $|\xi| = 1$ (with `not_exists_literal_fine_at_one` covering $\xi = 1$);
  `IsFineZeroSeq` formalizes the intended condition $|\xi - z_n| \downarrow 0$.
-/

@[expose] public section

namespace Papers.arxiv_2302_00830

open Set Metric Filter Topology
open scoped ComplexConjugate

/-! ### 1. Möbius-sum monotonicity and pseudo-hyperbolic band selection -/

/-- Componentwise monotonicity of the Möbius addition $(a, b) \mapsto \frac{a + b}{1 + a b}$ on
$[0, 1)^2$: for $0 \le a \le a' < 1$ and $0 \le b \le b' < 1$,
$\frac{a + b}{1 + a b} \le \frac{a' + b'}{1 + a' b'}$. -/
theorem add_div_one_add_mul_mono {a a' b b' : ℝ}
    (ha0 : 0 ≤ a) (haa' : a ≤ a') (ha'1 : a' < 1)
    (hb0 : 0 ≤ b) (hbb' : b ≤ b') (hb'1 : b' < 1) :
    (a + b) / (1 + a * b) ≤ (a' + b') / (1 + a' * b') := by
  have ha'0 : 0 ≤ a' := ha0.trans haa'
  have hb'0 : 0 ≤ b' := hb0.trans hbb'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (a' - a) * (1 - b * b') :=
    mul_nonneg (sub_nonneg.mpr haa') (by nlinarith [mul_le_mul_of_nonneg_left hb'1.le hb0])
  have h2 : 0 ≤ (b' - b) * (1 - a * a') :=
    mul_nonneg (sub_nonneg.mpr hbb') (by nlinarith [mul_le_mul_of_nonneg_left ha'1.le ha0])
  have hid : (a' + b') * (1 + a * b) - (a + b) * (1 + a' * b') =
      (a' - a) * (1 - b * b') + (b' - b) * (1 - a * a') := by ring
  linarith

/-- Strict upper bound $\frac{\varepsilon + \delta}{1 + \varepsilon \delta} < 1$ for
$\varepsilon < 1$ and $\delta < 1$ with $1 + \varepsilon \delta > 0$. -/
private lemma add_div_one_add_mul_lt_one {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (ε + δ) / (1 + ε * δ) < 1 := by
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hε1) (sub_pos.mpr hδ1)]

/-- Pseudo-hyperbolic band subsequence selection: if $z : \mathbb{N} \to B(0, 1)$ satisfies
$\rho(z_m, z_n) \to 1$ as $n \to \infty$ for each $m$ and $\rho(z_n, z_{n+1}) \le \delta < 1$
for all $n$, then for every $\varepsilon \in (0, 1)$ there exists a strictly increasing
subsequence $z \circ \varphi$ with $\varepsilon \le \rho(z_{\varphi(k)}, z_{\varphi(k+1)}) \le
\frac{\varepsilon + \delta}{1 + \varepsilon \delta} < 1$ for all $k$. -/
theorem exists_subseq_pseudoHyperbolic_band {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (htend : ∀ m, Tendsto (fun n ↦ TauCeti.pseudoHyperbolicExpr (z m) (z n)) atTop (𝓝 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hstep : ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ δ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, ε ≤ TauCeti.pseudoHyperbolicExpr (z (φ k)) (z (φ (k + 1))) ∧
        TauCeti.pseudoHyperbolicExpr (z (φ k)) (z (φ (k + 1))) ≤
          (ε + δ) / (1 + ε * δ) ∧
        (ε + δ) / (1 + ε * δ) < 1 := by
  classical
  have hex : ∀ m : ℕ, ∃ i : ℕ, m < i ∧ ε ≤ TauCeti.pseudoHyperbolicExpr (z m) (z i) := by
    intro m
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((htend m).eventually (le_mem_nhds hε1))
    exact ⟨max (m + 1) N, lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _),
      hN _ (le_max_right _ _)⟩
  let nextIdx : ℕ → ℕ := fun m ↦ Nat.find (hex m)
  let φ : ℕ → ℕ := fun k ↦ nextIdx^[k] 0
  have hφ_succ : ∀ k, φ (k + 1) = nextIdx (φ k) := fun k ↦ Function.iterate_succ_apply' nextIdx k 0
  have hlt : ∀ k, φ k < φ (k + 1) := fun k ↦ by
    rw [hφ_succ]; exact (Nat.find_spec (hex (φ k))).1
  refine ⟨φ, strictMono_nat_of_lt_succ hlt, fun k ↦ ?_⟩
  have hge : ε ≤ TauCeti.pseudoHyperbolicExpr (z (φ k)) (z (φ (k + 1))) := by
    rw [hφ_succ]; exact (Nat.find_spec (hex (φ k))).2
  set j : ℕ := φ (k + 1) - 1
  have hj_succ : j + 1 = φ (k + 1) := Nat.sub_add_cancel (Nat.one_le_of_lt (hlt k))
  have hj_ge : φ k ≤ j := Nat.le_sub_one_of_lt (hlt k)
  have hρ_prev : TauCeti.pseudoHyperbolicExpr (z (φ k)) (z j) ≤ ε := by
    rcases eq_or_lt_of_le hj_ge with hjeq | hjlt
    · rw [← hjeq, TauCeti.pseudoHyperbolicExpr_self]; exact hε0.le
    · have hj_lt_next : j < nextIdx (φ k) := by rw [← hφ_succ, ← hj_succ]; exact Nat.lt_succ_self j
      have hmin := Nat.find_min (hex (φ k)) hj_lt_next
      exact le_of_not_ge fun hge' ↦ hmin ⟨hjlt, hge'⟩
  have htri := TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul
    (mem_ball_zero_iff.mp (hz (φ k)))
    (mem_ball_zero_iff.mp (hz (j + 1)))
    (mem_ball_zero_iff.mp (hz j))
  have hmono := add_div_one_add_mul_mono
    (TauCeti.pseudoHyperbolicExpr_nonneg (z (φ k)) (z j)) hρ_prev hε1
    (TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z (j + 1))) (hstep j) hδ1
  rw [hj_succ] at htri hmono
  exact ⟨hge, htri.trans hmono, add_div_one_add_mul_lt_one hε0.le hε1 hδ0.le hδ1⟩

/-! ### 2. Two-point boundary-distance ratio bounds (Lemma 2.4) -/

/-- Explicit lower-bound constant $C_1(C, \tau, \delta)$ for $\left|\frac{1 - \alpha}{1 -
\beta}\right|$. -/
noncomputable def lemmaAbLowerBound (C τ δ : ℝ) : ℝ :=
  ((C - τ) / (C + τ)) *
    ((C - τ) / (C + τ) +
      (2 * δ ^ 2 - 2 * Real.sqrt (δ ^ 4 + δ ^ 2 * (C ^ 2 - τ ^ 2) * (1 - δ ^ 2))) /
        ((C + τ) ^ 2 * (1 - δ ^ 2)))

/-- Explicit formula for `lemmaAbLowerBound`. -/
theorem lemmaAbLowerBound_def (C τ δ : ℝ) :
    lemmaAbLowerBound C τ δ =
      ((C - τ) / (C + τ)) *
        ((C - τ) / (C + τ) +
          (2 * δ ^ 2 - 2 * Real.sqrt (δ ^ 4 + δ ^ 2 * (C ^ 2 - τ ^ 2) * (1 - δ ^ 2))) /
            ((C + τ) ^ 2 * (1 - δ ^ 2))) := rfl

/-- Explicit upper-bound constant $C_2(C, \tau, \varepsilon, \eta)$ for
$\left|\frac{1 - \alpha}{1 - \beta}\right|$. -/
noncomputable def lemmaAbUpperBound (C τ ε η : ℝ) : ℝ :=
  ((C + τ) / (C - τ)) *
    ((C + τ) / (C - τ) +
      ((2 - η) * ε ^ 2 -
        Real.sqrt ((2 - η) ^ 2 * ε ^ 4 +
          2 * ε ^ 2 * (2 - η) * (C ^ 2 - τ ^ 2) * (1 - ε ^ 2))) /
        ((C - τ) ^ 2 * (1 - ε ^ 2)))

/-- Explicit formula for `lemmaAbUpperBound`. -/
theorem lemmaAbUpperBound_def (C τ ε η : ℝ) :
    lemmaAbUpperBound C τ ε η =
      ((C + τ) / (C - τ)) *
        ((C + τ) / (C - τ) +
          ((2 - η) * ε ^ 2 -
            Real.sqrt ((2 - η) ^ 2 * ε ^ 4 +
              2 * ε ^ 2 * (2 - η) * (C ^ 2 - τ ^ 2) * (1 - ε ^ 2))) /
            ((C - τ) ^ 2 * (1 - ε ^ 2))) := rfl

/-- Unified root analysis for quadratics of the form $K^2 - 2(X + Y)K + X^2$ with $X, Y > 0$. -/
private lemma quad_roots_props {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    0 < X + Y - Real.sqrt (Y ^ 2 + 2 * X * Y) ∧
    X + Y - Real.sqrt (Y ^ 2 + 2 * X * Y) < X ∧
    X < X + Y + Real.sqrt (Y ^ 2 + 2 * X * Y) ∧
    ∀ K : ℝ, K ^ 2 - 2 * (X + Y) * K + X ^ 2 =
      (K - (X + Y - Real.sqrt (Y ^ 2 + 2 * X * Y))) *
        (K - (X + Y + Real.sqrt (Y ^ 2 + 2 * X * Y))) := by
  have hrad_pos : 0 < Y ^ 2 + 2 * X * Y := by positivity
  have hlt_XY : Real.sqrt (Y ^ 2 + 2 * X * Y) < X + Y := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith [sq_pos_of_pos hX]
  have hgt_Y : Y < Real.sqrt (Y ^ 2 + 2 * X * Y) := by
    rw [Real.lt_sqrt hY.le]; nlinarith
  refine ⟨by linarith, by linarith, by linarith, fun K ↦ ?_⟩
  have hsq : Real.sqrt (Y ^ 2 + 2 * X * Y) ^ 2 = Y ^ 2 + 2 * X * Y := Real.sq_sqrt hrad_pos.le
  linear_combination hsq

/-- Algebraic identity evaluating the quadratic at the reciprocal ratio $X' = \frac{C + \tau}{C -
\tau}$. -/
private lemma quad_eval_recip_pos {C τ ε η : ℝ}
    (hC_sub : 0 < C - τ) (hC_add : 0 < C + τ) (h1ε : 0 < 1 - ε ^ 2) :
    let X := (C - τ) / (C + τ)
    let X' := (C + τ) / (C - τ)
    let Z₁ := (2 - η) * ε ^ 2 / ((C + τ) ^ 2 * (1 - ε ^ 2))
    X' ^ 2 - 2 * (X + Z₁) * X' + X ^ 2 =
      16 * C ^ 2 * τ ^ 2 / (C ^ 2 - τ ^ 2) ^ 2 -
        (4 - 2 * η) * ε ^ 2 / ((1 - ε ^ 2) * (C ^ 2 - τ ^ 2)) := by
  intro X X' Z₁
  have hC2 : C ^ 2 - τ ^ 2 = (C - τ) * (C + τ) := by ring
  dsimp only [X, X', Z₁]
  rw [hC2]
  field_simp [hC_sub.ne', hC_add.ne', h1ε.ne']
  ring

/-- Algebraic identity evaluating the quadratic at $X = \frac{C - \tau}{C + \tau}$. -/
private lemma quad_eval_recip_neg {C τ ε η : ℝ}
    (hC_sub : 0 < C - τ) (hC_add : 0 < C + τ) (h1ε : 0 < 1 - ε ^ 2) :
    let X := (C - τ) / (C + τ)
    let X' := (C + τ) / (C - τ)
    let Z₂ := (2 - η) * ε ^ 2 / ((C - τ) ^ 2 * (1 - ε ^ 2))
    X ^ 2 - 2 * (X' + Z₂) * X + X' ^ 2 =
      16 * C ^ 2 * τ ^ 2 / (C ^ 2 - τ ^ 2) ^ 2 -
        (4 - 2 * η) * ε ^ 2 / ((1 - ε ^ 2) * (C ^ 2 - τ ^ 2)) := by
  intro X X' Z₂
  have hC2 : C ^ 2 - τ ^ 2 = (C - τ) * (C + τ) := by ring
  dsimp only [X, X', Z₂]
  rw [hC2]
  field_simp [hC_sub.ne', hC_add.ne', h1ε.ne']
  ring

/-- Factored root representation for `lemmaAbLowerBound`. -/
private lemma lemmaAbLowerBound_eq_root {C τ δ : ℝ}
    (hC_sub : 0 < C - τ) (hC_add : 0 < C + τ) (hδ0 : 0 < δ) (h1δ : 0 < 1 - δ ^ 2) :
    let X := (C - τ) / (C + τ)
    let Y := 2 * δ ^ 2 / ((C + τ) ^ 2 * (1 - δ ^ 2))
    lemmaAbLowerBound C τ δ = X * (X + Y - Real.sqrt (Y ^ 2 + 2 * X * Y)) := by
  intro X Y
  have hC2 : 0 < C ^ 2 - τ ^ 2 := by
    have : C ^ 2 - τ ^ 2 = (C - τ) * (C + τ) := by ring
    rw [this]; exact mul_pos hC_sub hC_add
  have hden : 0 < (C + τ) ^ 2 * (1 - δ ^ 2) := by positivity
  have hrad_num : 0 ≤ 4 * (δ ^ 4 + δ ^ 2 * (C ^ 2 - τ ^ 2) * (1 - δ ^ 2)) := by positivity
  have hrad : Y ^ 2 + 2 * X * Y =
      (4 * (δ ^ 4 + δ ^ 2 * (C ^ 2 - τ ^ 2) * (1 - δ ^ 2))) /
        ((C + τ) ^ 2 * (1 - δ ^ 2)) ^ 2 := by
    dsimp only [X, Y]; field_simp [hC_add.ne', h1δ.ne']; ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [lemmaAbLowerBound_def]; dsimp only [X, Y]; congr 1
  rw [hrad, Real.sqrt_div hrad_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_sq hden.le, hsqrt4]
  ring

/-- Factored root representation for `lemmaAbUpperBound`. -/
private lemma lemmaAbUpperBound_eq_root {C τ ε η : ℝ}
    (hC_sub : 0 < C - τ) (hC_add : 0 < C + τ) (hε0 : 0 < ε) (h1ε : 0 < 1 - ε ^ 2)
    (h2η : 0 < 2 - η) :
    let X' := (C + τ) / (C - τ)
    let Z₂ := (2 - η) * ε ^ 2 / ((C - τ) ^ 2 * (1 - ε ^ 2))
    lemmaAbUpperBound C τ ε η = X' * (X' + Z₂ - Real.sqrt (Z₂ ^ 2 + 2 * X' * Z₂)) := by
  intro X' Z₂
  have hC2 : 0 < C ^ 2 - τ ^ 2 := by
    have : C ^ 2 - τ ^ 2 = (C - τ) * (C + τ) := by ring
    rw [this]; exact mul_pos hC_sub hC_add
  have hden : 0 < (C - τ) ^ 2 * (1 - ε ^ 2) := by positivity
  have hrad_num : 0 ≤
      (2 - η) ^ 2 * ε ^ 4 + 2 * ε ^ 2 * (2 - η) * (C ^ 2 - τ ^ 2) * (1 - ε ^ 2) := by positivity
  have hrad : Z₂ ^ 2 + 2 * X' * Z₂ =
      ((2 - η) ^ 2 * ε ^ 4 + 2 * ε ^ 2 * (2 - η) * (C ^ 2 - τ ^ 2) * (1 - ε ^ 2)) /
        ((C - τ) ^ 2 * (1 - ε ^ 2)) ^ 2 := by
    dsimp only [X', Z₂]; field_simp [hC_sub.ne', h1ε.ne']; ring
  rw [lemmaAbUpperBound_def]; dsimp only [X', Z₂]; congr 1
  rw [hrad, Real.sqrt_div hrad_num, Real.sqrt_sq hden.le]
  ring

/-- Pure real-algebraic core of the consecutive ratio bound: given $K > 0$, $v \ge 0$, and the
ratio and pseudo-hyperbolic quadratic bounds, $K < 1$ and $0 < C_1 \le \text{ratio} \le C_2 < 1$. -/
private lemma lemmaAb_real_bounds {K ratio kvNorm C τ ε δ η : ℝ}
    (hkv_nn : 0 ≤ kvNorm)
    (hε0 : 0 < ε) (h1ε : 0 < 1 - ε ^ 2)
    (hδ0 : 0 < δ) (h1δ : 0 < 1 - δ ^ 2)
    (hτ0 : 0 < τ)
    (hC_sub_pos : 0 < C - τ) (hC_add_pos : 0 < C + τ) (hC2_sub_pos : 0 < C ^ 2 - τ ^ 2)
    (hτ_key : 16 * C ^ 2 * (1 - ε ^ 2) * τ ^ 2 < 3 * ε ^ 2 * (C ^ 2 - τ ^ 2))
    (hW_lo : 3 ≤ 4 - 2 * η)
    (hratio_le_one : ratio ≤ 1)
    (hratio_lo : K * (C - τ) / (C + τ) ≤ ratio)
    (hratio_hi : ratio ≤ K * (C + τ) / (C - τ))
    (hgap_bound : K ≤ (C - τ) / (C + τ) → (C - τ) - K * (C + τ) < kvNorm)
    (hQ_lo_mul : ((1 - δ ^ 2) / δ ^ 2) * kvNorm ^ 2 ≤ 4 * K)
    (hkv_upper : kvNorm ≤ |K - 1| * C + (K + 1) * τ)
    (hQ_hi_mul : (4 - 2 * η) * K ≤ ((1 - ε ^ 2) / ε ^ 2) * kvNorm ^ 2) :
    0 < lemmaAbLowerBound C τ δ ∧
      lemmaAbLowerBound C τ δ ≤ ratio ∧
      ratio ≤ lemmaAbUpperBound C τ ε η ∧
      lemmaAbUpperBound C τ ε η < 1 := by
  have h2η_pos : 0 < 2 - η := by linarith
  let X := (C - τ) / (C + τ)
  have hX_pos : 0 < X := div_pos hC_sub_pos hC_add_pos
  have hX_lt_one : X < 1 := (div_lt_one hC_add_pos).mpr (by linarith)
  let Y := 2 * δ ^ 2 / ((C + τ) ^ 2 * (1 - δ ^ 2))
  have hY_pos : 0 < Y := by positivity
  obtain ⟨ha₁_pos, ha₁_lt_X, _, hquad_a⟩ := quad_roots_props hX_pos hY_pos
  let a₁ := X + Y - Real.sqrt (Y ^ 2 + 2 * X * Y)
  have hC₁_eq : lemmaAbLowerBound C τ δ = X * a₁ :=
    lemmaAbLowerBound_eq_root hC_sub_pos hC_add_pos hδ0 h1δ
  have hC₁_pos : 0 < lemmaAbLowerBound C τ δ := by rw [hC₁_eq]; positivity
  have hK_ge_a₁ : a₁ ≤ K := by
    by_cases hKle : K ≤ X
    · have hgap_pos := hgap_bound hKle
      have hgap_nn : 0 ≤ (C - τ) - K * (C + τ) := by
        have := (le_div_iff₀ hC_add_pos).mp hKle; linarith
      have hsq_lt : ((C - τ) - K * (C + τ)) ^ 2 ≤ kvNorm ^ 2 :=
        (pow_lt_pow_left₀ hgap_pos hgap_nn two_ne_zero).le
      have hmul2 : ((1 - δ ^ 2) / δ ^ 2) * ((C - τ) - K * (C + τ)) ^ 2 ≤ 4 * K :=
        (mul_le_mul_of_nonneg_left hsq_lt (by positivity)).trans hQ_lo_mul
      have hq_nonpos : K ^ 2 - 2 * (X + Y) * K + X ^ 2 ≤ 0 := by
        have hpos_f : 0 < (C + τ) ^ 2 * (1 - δ ^ 2) := by positivity
        have hmul3 : (1 - δ ^ 2) * ((C - τ) - K * (C + τ)) ^ 2 ≤ 4 * δ ^ 2 * K := by
          have h := mul_le_mul_of_nonneg_left hmul2 (sq_nonneg δ)
          rwa [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hδ0.ne'),
            show δ ^ 2 * (4 * K) = 4 * δ ^ 2 * K by ring] at h
        have hexp : ((C + τ) ^ 2 * (1 - δ ^ 2)) * (K ^ 2 - 2 * (X + Y) * K + X ^ 2) =
            (1 - δ ^ 2) * ((C - τ) - K * (C + τ)) ^ 2 - 4 * δ ^ 2 * K := by
          dsimp only [X, Y]; field_simp [hC_add_pos.ne', h1δ.ne']; ring
        exact nonpos_of_mul_nonpos_right (by linarith) hpos_f
      rw [hquad_a K] at hq_nonpos
      by_contra hlt_a₁
      have : 0 < (K - a₁) * (K - (X + Y + Real.sqrt (Y ^ 2 + 2 * X * Y))) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith [Real.sqrt_nonneg (Y ^ 2 + 2 * X * Y)])
      linarith
    · exact ha₁_lt_X.le.trans (not_le.mp hKle).le
  have hlo_final : lemmaAbLowerBound C τ δ ≤ ratio := by
    rw [hC₁_eq]
    calc X * a₁ ≤ K * X := by rw [mul_comm K X]; exact mul_le_mul_of_nonneg_left hK_ge_a₁ hX_pos.le
      _ = K * (C - τ) / (C + τ) := by dsimp only [X]; ring
      _ ≤ ratio := hratio_lo
  have hQ_quad_base : (4 - 2 * η) * ε ^ 2 * K ≤
      (1 - ε ^ 2) * (|K - 1| * C + (K + 1) * τ) ^ 2 := by
    have hsq := pow_le_pow_left₀ hkv_nn hkv_upper 2
    have h1 := hQ_hi_mul.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    have h3 : ε ^ 2 * (((1 - ε ^ 2) / ε ^ 2) * (|K - 1| * C + (K + 1) * τ) ^ 2) =
        (1 - ε ^ 2) * (|K - 1| * C + (K + 1) * τ) ^ 2 := by
      rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hε0.ne')]
    linarith
  have hval_common_neg :
      16 * C ^ 2 * τ ^ 2 / (C ^ 2 - τ ^ 2) ^ 2 -
        (4 - 2 * η) * ε ^ 2 / ((1 - ε ^ 2) * (C ^ 2 - τ ^ 2)) < 0 := by
    have hle_3 : 3 * ε ^ 2 / ((1 - ε ^ 2) * (C ^ 2 - τ ^ 2)) ≤
        (4 - 2 * η) * ε ^ 2 / ((1 - ε ^ 2) * (C ^ 2 - τ ^ 2)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW_lo (sq_nonneg ε)) (by positivity)
    have hlt_tau : 16 * C ^ 2 * τ ^ 2 / (C ^ 2 - τ ^ 2) ^ 2 <
        3 * ε ^ 2 / ((1 - ε ^ 2) * (C ^ 2 - τ ^ 2)) := by
      rw [div_lt_div_iff₀ (pow_pos hC2_sub_pos 2) (by positivity)]
      calc 16 * C ^ 2 * τ ^ 2 * ((1 - ε ^ 2) * (C ^ 2 - τ ^ 2))
          = (16 * C ^ 2 * (1 - ε ^ 2) * τ ^ 2) * (C ^ 2 - τ ^ 2) := by ring
        _ < (3 * ε ^ 2 * (C ^ 2 - τ ^ 2)) * (C ^ 2 - τ ^ 2) :=
            mul_lt_mul_of_pos_right hτ_key hC2_sub_pos
        _ = 3 * ε ^ 2 * (C ^ 2 - τ ^ 2) ^ 2 := by ring
    linarith
  let X' := (C + τ) / (C - τ)
  have hX'_pos : 0 < X' := div_pos hC_add_pos hC_sub_pos
  have hX'_gt_1 : 1 < X' := (one_lt_div hC_sub_pos).mpr (by linarith)
  have hK_lt_one : K < 1 := by
    by_contra hK_ge1
    have habs : |K - 1| = K - 1 := abs_of_nonneg (by linarith [not_lt.mp hK_ge1])
    let Z₁ := (2 - η) * ε ^ 2 / ((C + τ) ^ 2 * (1 - ε ^ 2))
    have hZ₁_pos : 0 < Z₁ := by dsimp only [Z₁]; positivity
    obtain ⟨_, hr₁_lt_X, _, hquad_r⟩ := quad_roots_props hX_pos hZ₁_pos
    let r₁ := X + Z₁ - Real.sqrt (Z₁ ^ 2 + 2 * X * Z₁)
    let r₂ := X + Z₁ + Real.sqrt (Z₁ ^ 2 + 2 * X * Z₁)
    have hq_ge : 0 ≤ K ^ 2 - 2 * (X + Z₁) * K + X ^ 2 := by
      have hpos_f : 0 < (C + τ) ^ 2 * (1 - ε ^ 2) := by positivity
      have hexp : ((C + τ) ^ 2 * (1 - ε ^ 2)) * (K ^ 2 - 2 * (X + Z₁) * K + X ^ 2) =
          (1 - ε ^ 2) * ((K - 1) * C + (K + 1) * τ) ^ 2 - (4 - 2 * η) * ε ^ 2 * K := by
        dsimp only [X, Z₁]; field_simp [hC_add_pos.ne', h1ε.ne']; ring
      have hbase := habs ▸ hQ_quad_base
      exact nonneg_of_mul_nonneg_right (by linarith) hpos_f
    have hval_neg : (X' - r₁) * (X' - r₂) < 0 := by
      rw [← hquad_r X', quad_eval_recip_pos hC_sub_pos hC_add_pos h1ε]
      exact hval_common_neg
    have hX'_lt_r₂ : X' < r₂ := by
      by_contra hge
      have : 0 ≤ (X' - r₁) * (X' - r₂) := mul_nonneg (by linarith) (by linarith)
      linarith
    rw [hquad_r K] at hq_ge
    have hK_ge_r₂ : r₂ ≤ K := by
      by_contra hlt_r₂
      have : (K - r₁) * (K - r₂) < 0 :=
        mul_neg_of_pos_of_neg (by linarith [not_lt.mp hK_ge1]) (by linarith)
      linarith
    have hK_gt_X' : X' < K := hX'_lt_r₂.trans_le hK_ge_r₂
    have hgt_one : 1 < K * (C - τ) / (C + τ) := by
      have := (div_lt_iff₀ hC_sub_pos).mp hK_gt_X'
      rw [one_lt_div hC_add_pos]; linarith
    linarith
  have habs : |K - 1| = 1 - K := by rw [abs_of_neg (sub_neg.mpr hK_lt_one), neg_sub]
  let Z₂ := (2 - η) * ε ^ 2 / ((C - τ) ^ 2 * (1 - ε ^ 2))
  have hZ₂_pos : 0 < Z₂ := by dsimp only [Z₂]; positivity
  obtain ⟨_, _, hX'_lt_A₂, hquad_A⟩ := quad_roots_props hX'_pos hZ₂_pos
  let A₁ := X' + Z₂ - Real.sqrt (Z₂ ^ 2 + 2 * X' * Z₂)
  let A₂ := X' + Z₂ + Real.sqrt (Z₂ ^ 2 + 2 * X' * Z₂)
  have hC₂_eq : lemmaAbUpperBound C τ ε η = X' * A₁ :=
    lemmaAbUpperBound_eq_root hC_sub_pos hC_add_pos hε0 h1ε h2η_pos
  have hqA_ge : 0 ≤ K ^ 2 - 2 * (X' + Z₂) * K + X' ^ 2 := by
    have hpos_f : 0 < (C - τ) ^ 2 * (1 - ε ^ 2) := by positivity
    have hexp : ((C - τ) ^ 2 * (1 - ε ^ 2)) * (K ^ 2 - 2 * (X' + Z₂) * K + X' ^ 2) =
        (1 - ε ^ 2) * ((1 - K) * C + (K + 1) * τ) ^ 2 - (4 - 2 * η) * ε ^ 2 * K := by
      dsimp only [X', Z₂]; field_simp [hC_sub_pos.ne', h1ε.ne']; ring
    have hbase := habs ▸ hQ_quad_base
    exact nonneg_of_mul_nonneg_right (by linarith) hpos_f
  have hvalA_neg : (X - A₁) * (X - A₂) < 0 := by
    rw [← hquad_A X, quad_eval_recip_neg hC_sub_pos hC_add_pos h1ε]
    exact hval_common_neg
  have hX_lt_A₂ : X < A₂ := hX_lt_one.trans (hX'_gt_1.trans hX'_lt_A₂)
  have hA₁_lt_X : A₁ < X := by
    by_contra hge
    have : 0 ≤ (X - A₁) * (X - A₂) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  rw [hquad_A K] at hqA_ge
  have hK_lt_A₂ : K < A₂ := hK_lt_one.trans (hX'_gt_1.trans hX'_lt_A₂)
  have hK_le_A₁ : K ≤ A₁ := by
    by_contra hgt_A₁
    have : (K - A₁) * (K - A₂) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  have hC₂_lt_one : lemmaAbUpperBound C τ ε η < 1 := by
    rw [hC₂_eq]
    calc X' * A₁ < X' * X := mul_lt_mul_of_pos_left hA₁_lt_X hX'_pos
      _ = 1 := by dsimp only [X, X']; field_simp [hC_sub_pos.ne', hC_add_pos.ne']
  have hhi_final : ratio ≤ lemmaAbUpperBound C τ ε η := by
    rw [hC₂_eq]
    calc ratio ≤ K * (C + τ) / (C - τ) := hratio_hi
      _ = X' * K := by dsimp only [X']; ring
      _ ≤ X' * A₁ := mul_le_mul_of_nonneg_left hK_le_A₁ hX'_pos.le
  exact ⟨hC₁_pos, hlo_final, hhi_final, hC₂_lt_one⟩

/-- Two-point boundary-distance ratio bounds under the weaker hypothesis $\|1 - \alpha\| \le
\|1 - \beta\|$ (which a posteriori forces $\|1 - \alpha\| < \|1 - \beta\|$). -/
theorem norm_one_sub_div_bounds_of_le {α β : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hβ : β ∈ ball (0 : ℂ) 1)
    (hle_norm : ‖1 - α‖ ≤ ‖1 - β‖)
    {s₁ s₂ θ₁ θ₂ : ℝ}
    (hα_eq : α = (s₁ : ℂ) + Complex.I * ((1 - s₁ : ℝ) : ℂ) * (Real.cot θ₁ : ℂ))
    (hβ_eq : β = (s₂ : ℂ) + Complex.I * ((1 - s₂ : ℝ) : ℂ) * (Real.cot θ₂ : ℂ))
    {ε δ θ₀ C τ η : ℝ}
    (hε0 : 0 < ε) (hδ1 : δ < 1)
    (hρ_lo : ε ≤ TauCeti.pseudoHyperbolicExpr α β)
    (hρ_hi : TauCeti.pseudoHyperbolicExpr α β ≤ δ)
    (hC : C = ‖(1 : ℂ) - Complex.I * (Real.cot θ₀ : ℂ)‖)
    (hτ_hi : τ < Real.sqrt ((3 * C ^ 2 * ε ^ 2) / (16 * C ^ 2 * (1 - ε ^ 2) + 3 * ε ^ 2)))
    (hcot₁ : |Real.cot θ₁ - Real.cot θ₀| < τ)
    (hcot₂ : |Real.cot θ₂ - Real.cot θ₀| < τ)
    (hW_lo : 3 ≤ 4 - 2 * η)
    (hW_mid : 4 - 2 * η ≤
      (1 + s₁ - (1 - s₁) * Real.cot θ₁ ^ 2) * (1 + s₂ - (1 - s₂) * Real.cot θ₂ ^ 2))
    (hW_hi : (1 + s₁ - (1 - s₁) * Real.cot θ₁ ^ 2) * (1 + s₂ - (1 - s₂) * Real.cot θ₂ ^ 2) ≤ 4) :
    0 < lemmaAbLowerBound C τ δ ∧
      lemmaAbLowerBound C τ δ ≤ ‖(1 - α) / (1 - β)‖ ∧
      ‖(1 - α) / (1 - β)‖ ≤ lemmaAbUpperBound C τ ε η ∧
      lemmaAbUpperBound C τ ε η < 1 := by
  have hτ0 : 0 < τ := (abs_nonneg _).trans_lt hcot₁
  have hε1 : ε < 1 := hρ_lo.trans_lt (hρ_hi.trans_lt hδ1)
  have hδ0 : 0 < δ := hε0.trans_le (hρ_lo.trans hρ_hi)
  have h1ε : 0 < 1 - ε ^ 2 := by nlinarith
  have h1δ : 0 < 1 - δ ^ 2 := by nlinarith
  have hC_ge1 : 1 ≤ C := by
    rw [hC]
    have hre : ((1 : ℂ) - Complex.I * (Real.cot θ₀ : ℂ)).re = 1 := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_im, sub_zero]
    exact hre ▸ Complex.re_le_norm _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hτ_sq : τ ^ 2 * (16 * C ^ 2 * (1 - ε ^ 2) + 3 * ε ^ 2) < 3 * C ^ 2 * ε ^ 2 := by
    have hden_pos : 0 < 16 * C ^ 2 * (1 - ε ^ 2) + 3 * ε ^ 2 := by positivity
    exact (lt_div_iff₀ hden_pos).mp ((Real.lt_sqrt hτ0.le).mp hτ_hi)
  have hτ_key : 16 * C ^ 2 * (1 - ε ^ 2) * τ ^ 2 < 3 * ε ^ 2 * (C ^ 2 - τ ^ 2) := by linarith
  have hC2_sub_pos : 0 < C ^ 2 - τ ^ 2 := by
    by_contra hle
    have : 3 * ε ^ 2 * (C ^ 2 - τ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)
    have : 0 < 16 * C ^ 2 * (1 - ε ^ 2) * τ ^ 2 := by positivity
    linarith
  have hC_sub_pos : 0 < C - τ := by nlinarith
  have hC_add_pos : 0 < C + τ := by linarith
  have hs₁_re : α.re = s₁ := by
    rw [hα_eq, mul_assoc, ← Complex.ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
  have hs₂_re : β.re = s₂ := by
    rw [hβ_eq, mul_assoc, ← Complex.ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
  have h1s₁ : 0 < 1 - s₁ := by
    have : s₁ ≤ ‖α‖ := hs₁_re ▸ Complex.re_le_norm α
    linarith [mem_ball_zero_iff.mp hα]
  have h1s₂ : 0 < 1 - s₂ := by
    have : s₂ ≤ ‖β‖ := hs₂_re ▸ Complex.re_le_norm β
    linarith [mem_ball_zero_iff.mp hβ]
  let K : ℝ := (1 - s₁) / (1 - s₂)
  have hK_pos : 0 < K := div_pos h1s₁ h1s₂
  let v₀ : ℂ := (1 : ℂ) - Complex.I * (Real.cot θ₀ : ℂ)
  let v₁ : ℂ := (1 : ℂ) - Complex.I * (Real.cot θ₁ : ℂ)
  let v₂ : ℂ := (1 : ℂ) - Complex.I * (Real.cot θ₂ : ℂ)
  have hv₀_norm : ‖v₀‖ = C := hC.symm
  have hv₁_diff : ‖v₁ - v₀‖ < τ := by
    have : v₁ - v₀ = -Complex.I * ((Real.cot θ₁ - Real.cot θ₀ : ℝ) : ℂ) := by
      dsimp only [v₁, v₀]; push_cast; ring
    rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hcot₁
  have hv₂_diff : ‖v₂ - v₀‖ < τ := by
    have : v₂ - v₀ = -Complex.I * ((Real.cot θ₂ - Real.cot θ₀ : ℝ) : ℂ) := by
      dsimp only [v₂, v₀]; push_cast; ring
    rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hcot₂
  have hv₁_lo : C - τ < ‖v₁‖ := by
    have htri := norm_add_le v₁ (v₀ - v₁)
    rw [add_sub_cancel, norm_sub_rev v₀ v₁, hv₀_norm] at htri; linarith
  have hv₁_hi : ‖v₁‖ < C + τ := by
    have htri := norm_add_le v₀ (v₁ - v₀)
    rw [add_sub_cancel, hv₀_norm] at htri; linarith
  have hv₂_lo : C - τ < ‖v₂‖ := by
    have htri := norm_add_le v₂ (v₀ - v₂)
    rw [add_sub_cancel, norm_sub_rev v₀ v₂, hv₀_norm] at htri; linarith
  have hv₂_hi : ‖v₂‖ < C + τ := by
    have htri := norm_add_le v₀ (v₂ - v₀)
    rw [add_sub_cancel, hv₀_norm] at htri; linarith
  have hv₁_pos : 0 < ‖v₁‖ := hC_sub_pos.trans hv₁_lo
  have hv₂_pos : 0 < ‖v₂‖ := hC_sub_pos.trans hv₂_lo
  have h1α_eq : 1 - α = ((1 - s₁ : ℝ) : ℂ) * v₁ := by
    rw [hα_eq]; dsimp only [v₁]; push_cast; ring
  have h1β_eq : 1 - β = ((1 - s₂ : ℝ) : ℂ) * v₂ := by
    rw [hβ_eq]; dsimp only [v₂]; push_cast; ring
  have h1α_norm : ‖1 - α‖ = (1 - s₁) * ‖v₁‖ := by
    rw [h1α_eq, norm_mul, Complex.norm_of_nonneg h1s₁.le]
  have h1β_norm : ‖1 - β‖ = (1 - s₂) * ‖v₂‖ := by
    rw [h1β_eq, norm_mul, Complex.norm_of_nonneg h1s₂.le]
  have h1β_pos : 0 < ‖1 - β‖ := by rw [h1β_norm]; exact mul_pos h1s₂ hv₂_pos
  have hratio_eq : ‖(1 - α) / (1 - β)‖ = K * (‖v₁‖ / ‖v₂‖) := by
    rw [norm_div, h1α_norm, h1β_norm]; dsimp only [K]
    field_simp [h1s₂.ne', hv₂_pos.ne']
  have hratio_lo : K * (C - τ) / (C + τ) ≤ ‖(1 - α) / (1 - β)‖ := by
    rw [hratio_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ hv₁_pos.le hv₁_lo.le hv₂_pos hv₂_hi.le) hK_pos.le
  have hratio_hi : ‖(1 - α) / (1 - β)‖ ≤ K * (C + τ) / (C - τ) := by
    rw [hratio_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ hC_add_pos.le hv₁_hi.le hC_sub_pos hv₂_lo.le) hK_pos.le
  have hαβ_ne : α - β ≠ 0 := fun h0 ↦ by
    have hr0 : TauCeti.pseudoHyperbolicExpr α β = 0 := by
      rw [sub_eq_zero.mp h0, TauCeti.pseudoHyperbolicExpr_self]
    linarith
  have hαβ_pos : 0 < ‖α - β‖ ^ 2 := pow_pos (norm_pos_iff.mpr hαβ_ne) 2
  let Q : ℝ := ((1 - ‖α‖ ^ 2) * (1 - ‖β‖ ^ 2)) / ‖α - β‖ ^ 2
  have hρ_Q : TauCeti.pseudoHyperbolicExpr α β ^ 2 * (Q + 1) = 1 := by
    have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hα).le (mem_ball_zero_iff.mp hβ)
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub α β
    rw [TauCeti.pseudoHyperbolicExpr_def, norm_div, div_pow]
    dsimp only [Q]
    rw [div_add_one hαβ_pos.ne', div_mul_div_cancel₀' hαβ_pos.ne',
      show (1 - ‖α‖ ^ 2) * (1 - ‖β‖ ^ 2) + ‖α - β‖ ^ 2 =
        ‖1 - starRingEnd ℂ β * α‖ ^ 2 by linarith,
      div_self (pow_ne_zero 2 hden_pos.ne')]
  have hQ_pos : 0 < Q := div_pos
    (mul_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hα))
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hβ))) hαβ_pos
  have hQ_lo : (1 - δ ^ 2) / δ ^ 2 ≤ Q := by
    have h1 : TauCeti.pseudoHyperbolicExpr α β ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (TauCeti.pseudoHyperbolicExpr_nonneg α β) hρ_hi 2
    have h2 : TauCeti.pseudoHyperbolicExpr α β ^ 2 * (Q + 1) ≤ δ ^ 2 * (Q + 1) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [div_le_iff₀ (pow_pos hδ0 2)]
    linarith [hρ_Q]
  have hQ_hi : Q ≤ (1 - ε ^ 2) / ε ^ 2 := by
    have h1 : ε ^ 2 ≤ TauCeti.pseudoHyperbolicExpr α β ^ 2 :=
      pow_le_pow_left₀ hε0.le hρ_lo 2
    have h2 : ε ^ 2 * (Q + 1) ≤ TauCeti.pseudoHyperbolicExpr α β ^ 2 * (Q + 1) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [le_div_iff₀ (pow_pos hε0 2)]
    linarith [hρ_Q]
  let W₁ : ℝ := 1 + s₁ - (1 - s₁) * Real.cot θ₁ ^ 2
  let W₂ : ℝ := 1 + s₂ - (1 - s₂) * Real.cot θ₂ ^ 2
  have hnorm_α_sq : 1 - ‖α‖ ^ 2 = (1 - s₁) * W₁ := by
    rw [← Complex.normSq_eq_norm_sq, hα_eq, mul_assoc, ← Complex.ofReal_mul, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    dsimp only [W₁]; ring
  have hnorm_β_sq : 1 - ‖β‖ ^ 2 = (1 - s₂) * W₂ := by
    rw [← Complex.normSq_eq_norm_sq, hβ_eq, mul_assoc, ← Complex.ofReal_mul, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    dsimp only [W₂]; ring
  let kvDiff : ℂ := (K : ℂ) * v₁ - v₂
  have hdiff_eq : ‖α - β‖ ^ 2 = (1 - s₂) ^ 2 * ‖kvDiff‖ ^ 2 := by
    have hsub : α - β = -(1 - α - (1 - β)) := by ring
    have hK_mul : (1 - s₁) = K * (1 - s₂) := by
      dsimp only [K]; exact (div_mul_cancel₀ _ h1s₂.ne').symm
    have hkv : 1 - α - (1 - β) = ((1 - s₂ : ℝ) : ℂ) * kvDiff := by
      rw [h1α_eq, h1β_eq, hK_mul]; dsimp only [kvDiff]; push_cast; ring
    rw [hsub, norm_neg, hkv, norm_mul, Complex.norm_of_nonneg h1s₂.le, mul_pow]
  have hkv_ne : ‖kvDiff‖ ^ 2 ≠ 0 := fun h0 ↦ by
    rw [hdiff_eq, h0, mul_zero] at hαβ_pos; exact lt_irrefl 0 hαβ_pos
  have hQ_eq : Q * ‖kvDiff‖ ^ 2 = K * (W₁ * W₂) := by
    have hK_mul : (1 - s₁) = K * (1 - s₂) := by
      dsimp only [K]; exact (div_mul_cancel₀ _ h1s₂.ne').symm
    dsimp only [Q]
    rw [div_mul_eq_mul_div, div_eq_iff hαβ_pos.ne', hnorm_α_sq, hnorm_β_sq, hdiff_eq, hK_mul]
    ring
  refine lemmaAb_real_bounds (norm_nonneg kvDiff) hε0 h1ε hδ0 h1δ hτ0
    hC_sub_pos hC_add_pos hC2_sub_pos hτ_key hW_lo
    (by rw [norm_div]; exact (div_le_one h1β_pos).mpr hle_norm)
    hratio_lo hratio_hi
    (fun _ ↦ ?_) ?_ ?_ ?_
  · have htri : ‖v₂‖ ≤ ‖kvDiff‖ + ‖(K : ℂ) * v₁‖ := by
      have h := norm_add_le (v₂ - (K : ℂ) * v₁) ((K : ℂ) * v₁)
      rw [sub_add_cancel, norm_sub_rev v₂ ((K : ℂ) * v₁)] at h
      exact h
    rw [norm_mul, Complex.norm_of_nonneg hK_pos.le] at htri
    linarith [mul_lt_mul_of_pos_left hv₁_hi hK_pos]
  · calc ((1 - δ ^ 2) / δ ^ 2) * ‖kvDiff‖ ^ 2 ≤ Q * ‖kvDiff‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hQ_lo (sq_nonneg _)
      _ = K * (W₁ * W₂) := hQ_eq
      _ ≤ 4 * K := mul_le_mul_of_nonneg_left hW_hi hK_pos.le |>.trans_eq (mul_comm K 4)
  · have hdecomp : kvDiff =
        (K : ℂ) * (v₁ - v₀) - (v₂ - v₀) + ((K - 1 : ℝ) : ℂ) * v₀ := by
      dsimp only [kvDiff]; push_cast; ring
    rw [hdecomp]
    calc ‖(K : ℂ) * (v₁ - v₀) - (v₂ - v₀) + ((K - 1 : ℝ) : ℂ) * v₀‖
        ≤ ‖(K : ℂ) * (v₁ - v₀) - (v₂ - v₀)‖ + ‖((K - 1 : ℝ) : ℂ) * v₀‖ := norm_add_le _ _
      _ ≤ ‖(K : ℂ) * (v₁ - v₀)‖ + ‖v₂ - v₀‖ + ‖((K - 1 : ℝ) : ℂ) * v₀‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = K * ‖v₁ - v₀‖ + ‖v₂ - v₀‖ + |K - 1| * C := by
          rw [norm_mul, Complex.norm_of_nonneg hK_pos.le, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, hv₀_norm]
      _ ≤ K * τ + τ + |K - 1| * C := by
          linarith [mul_le_mul_of_nonneg_left hv₁_diff.le hK_pos.le, hv₂_diff.le]
      _ = |K - 1| * C + (K + 1) * τ := by ring
  · calc (4 - 2 * η) * K ≤ K * (W₁ * W₂) :=
          (mul_comm (4 - 2 * η) K) ▸ mul_le_mul_of_nonneg_left hW_mid hK_pos.le
      _ = Q * ‖kvDiff‖ ^ 2 := hQ_eq.symm
      _ ≤ ((1 - ε ^ 2) / ε ^ 2) * ‖kvDiff‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hQ_hi (sq_nonneg _)

/-- Two-point boundary-distance ratio bounds: for $\alpha, \beta \in B(0, 1)$ with
$\|1 - \alpha\| < \|1 - \beta\|$, cotangent representations $\alpha = s_1 + i(1 - s_1)\cot\theta_1$
and $\beta = s_2 + i(1 - s_2)\cot\theta_2$, and parameters satisfying conditions (1)–(4), we have
$0 < C_1 \le \left|\frac{1 - \alpha}{1 - \beta}\right| \le C_2 < 1$. -/
theorem norm_one_sub_div_bounds {α β : ℂ}
    (hα : α ∈ ball (0 : ℂ) 1) (hβ : β ∈ ball (0 : ℂ) 1)
    (hlt_norm : ‖1 - α‖ < ‖1 - β‖)
    {s₁ s₂ θ₁ θ₂ : ℝ}
    (hα_eq : α = (s₁ : ℂ) + Complex.I * ((1 - s₁ : ℝ) : ℂ) * (Real.cot θ₁ : ℂ))
    (hβ_eq : β = (s₂ : ℂ) + Complex.I * ((1 - s₂ : ℝ) : ℂ) * (Real.cot θ₂ : ℂ))
    {ε δ θ₀ C τ η : ℝ}
    (hε0 : 0 < ε) (hδ1 : δ < 1)
    (hρ_lo : ε ≤ TauCeti.pseudoHyperbolicExpr α β)
    (hρ_hi : TauCeti.pseudoHyperbolicExpr α β ≤ δ)
    (hC : C = ‖(1 : ℂ) - Complex.I * (Real.cot θ₀ : ℂ)‖)
    (hτ_hi : τ < Real.sqrt ((3 * C ^ 2 * ε ^ 2) / (16 * C ^ 2 * (1 - ε ^ 2) + 3 * ε ^ 2)))
    (hcot₁ : |Real.cot θ₁ - Real.cot θ₀| < τ)
    (hcot₂ : |Real.cot θ₂ - Real.cot θ₀| < τ)
    (hW_lo : 3 ≤ 4 - 2 * η)
    (hW_mid : 4 - 2 * η ≤
      (1 + s₁ - (1 - s₁) * Real.cot θ₁ ^ 2) * (1 + s₂ - (1 - s₂) * Real.cot θ₂ ^ 2))
    (hW_hi : (1 + s₁ - (1 - s₁) * Real.cot θ₁ ^ 2) * (1 + s₂ - (1 - s₂) * Real.cot θ₂ ^ 2) ≤ 4) :
    0 < lemmaAbLowerBound C τ δ ∧
      lemmaAbLowerBound C τ δ ≤ ‖(1 - α) / (1 - β)‖ ∧
      ‖(1 - α) / (1 - β)‖ ≤ lemmaAbUpperBound C τ ε η ∧
      lemmaAbUpperBound C τ ε η < 1 :=
  norm_one_sub_div_bounds_of_le hα hβ hlt_norm.le hα_eq hβ_eq hε0 hδ1 hρ_lo hρ_hi
    hC hτ_hi hcot₁ hcot₂ hW_lo hW_mid hW_hi

/-! ### 3. Asymptotic boundary-distance ratios and summability in a strip cone (Lemma 2.5) -/

/-- For a sequence $z_n \in SC(1, \theta_0, T_1, T_2)$ ($\theta_0 \in (0, \pi)$) with
$\|1 - z_n\| \to 0$, $\mathrm{Re}\,\varphi(z_n) \to +\infty$,
$\frac{\mathrm{Im}\,\varphi(z_n)}{\mathrm{Re}\,\varphi(z_n)} \to \cot\theta_0$, and
$\frac{\mathrm{Im}\,z_n}{1 - \mathrm{Re}\,z_n} \to \cot\theta_0$. -/
theorem tendsto_cayley_and_slope_of_stripCone_one {z : ℕ → ℂ} {θ₀ T₁ T₂ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hmem : ∀ n, z n ∈ stripCone 1 θ₀ T₁ T₂)
    (htend : Tendsto (fun n ↦ ‖(1 : ℂ) - z n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (cayley (z n)).re) atTop atTop ∧
      Tendsto (fun n ↦ (cayley (z n)).im / (cayley (z n)).re) atTop (𝓝 (Real.cot θ₀)) ∧
      Tendsto (fun n ↦ (z n).im / (1 - (z n).re)) atTop (𝓝 (Real.cot θ₀)) := by
  set L₁ := stripLineIntercept θ₀ T₁
  set L₂ := stripLineIntercept θ₀ T₂
  set M : ℝ := max (|L₁|) (|L₂|)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg L₁) (le_max_left _ _)
  have hw_strip : ∀ n, 0 < (cayley (z n)).re ∧
      |(cayley (z n)).im - Real.cot θ₀ * (cayley (z n)).re| ≤ M := by
    intro n
    have hm := ((mem_stripCone_iff_cayleyAt_mem_stripRegion norm_one hθ₀ T₁ T₂).mp (hmem n)).2
    rw [mem_stripRegion_iff, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot] at hm
    change 0 < (cayley (z n)).re ∧
      (cayley (z n)).im - Real.cot θ₀ * (cayley (z n)).re ∈ Set.uIcc L₁ L₂ at hm
    refine ⟨hm.1, ?_⟩
    rw [Set.uIcc, Set.mem_Icc] at hm
    have hlo : -M ≤ min L₁ L₂ := by
      rcases min_cases L₁ L₂ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [neg_abs_le L₁, le_max_left (|L₁|) (|L₂|)]
      · rw [h]; linarith [neg_abs_le L₂, le_max_right (|L₁|) (|L₂|)]
    have hhi : max L₁ L₂ ≤ M := max_le_max (le_abs_self L₁) (le_abs_self L₂)
    exact abs_le.mpr ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
  have hre_top : Tendsto (fun n ↦ (cayley (z n)).re) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    set R : ℝ := (1 + |Real.cot θ₀|) * (max B 0 + 1) + M + 2
    have hR_pos : 0 < R := by positivity
    have hev := htend.eventually (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 2) hR_pos))
    filter_upwards [hev] with n hn
    have hz_ball : z n ∈ ball (0 : ℂ) 1 := (hmem n).1
    have hsub_ne : (1 : ℂ) - z n ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hz_ball
    have hsub_pos : 0 < ‖(1 : ℂ) - z n‖ := norm_pos_iff.mpr hsub_ne
    have hw1_eq : cayley (z n) + 1 = 2 / (1 - z n) := by
      rw [cayley_apply, div_add_one hsub_ne]; congr 1; ring
    have hw1_gt : R < ‖cayley (z n) + 1‖ := by
      rw [hw1_eq, norm_div, Complex.norm_ofNat]
      exact (lt_div_iff₀ hsub_pos).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hR_pos).mp hn)
    have him_le : |(cayley (z n)).im| ≤ |Real.cot θ₀| * (cayley (z n)).re + M := by
      have h1 := (hw_strip n).2
      have h2 := abs_sub_abs_le_abs_sub (cayley (z n)).im (Real.cot θ₀ * (cayley (z n)).re)
      rw [abs_mul, abs_of_pos (hw_strip n).1] at h2
      linarith
    have hnorm_le : ‖cayley (z n) + 1‖ ≤
        (1 + |Real.cot θ₀|) * ((cayley (z n)).re + 1) + M := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (cayley (z n) + 1)
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at h1
      rw [abs_of_pos (by linarith [(hw_strip n).1])] at h1
      nlinarith [abs_nonneg (Real.cot θ₀)]
    have hgt : max B 0 + 1 < (cayley (z n)).re + 1 := by
      by_contra hle
      have : (1 + |Real.cot θ₀|) * ((cayley (z n)).re + 1) ≤
          (1 + |Real.cot θ₀|) * (max B 0 + 1) :=
        mul_le_mul_of_nonneg_left (not_lt.mp hle) (by positivity)
      dsimp only [R] at hw1_gt
      linarith
    linarith [le_max_left B 0]
  have him_div_re : Tendsto (fun n ↦ (cayley (z n)).im / (cayley (z n)).re) atTop
      (𝓝 (Real.cot θ₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hre_top.eventually (eventually_gt_atTop (M / ε))] with n hn
    have hre_pos : 0 < (cayley (z n)).re := (hw_strip n).1
    rw [Real.dist_eq, show (cayley (z n)).im / (cayley (z n)).re - Real.cot θ₀ =
      ((cayley (z n)).im - Real.cot θ₀ * (cayley (z n)).re) / (cayley (z n)).re by
        field_simp [hre_pos.ne'], abs_div, abs_of_pos hre_pos, div_lt_iff₀ hre_pos]
    linarith [(hw_strip n).2, (div_lt_iff₀ hε).mp hn]
  have hslope : Tendsto (fun n ↦ (z n).im / (1 - (z n).re)) atTop (𝓝 (Real.cot θ₀)) := by
    have heq : (fun n ↦ (z n).im / (1 - (z n).re)) =
        fun n ↦ (cayley (z n)).im / ((cayley (z n)).re + 1) :=
      funext fun n ↦ im_div_one_sub_re_eq_cayley (hmem n).1
    rw [heq, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hre_top.eventually
      (eventually_gt_atTop ((M + |Real.cot θ₀|) / ε))] with n hn
    have hre1_pos : 0 < (cayley (z n)).re + 1 := by linarith [(hw_strip n).1]
    rw [Real.dist_eq, show (cayley (z n)).im / ((cayley (z n)).re + 1) - Real.cot θ₀ =
      ((cayley (z n)).im - Real.cot θ₀ * (cayley (z n)).re - Real.cot θ₀) /
        ((cayley (z n)).re + 1) by field_simp [hre1_pos.ne']; ring,
      abs_div, abs_of_pos hre1_pos, div_lt_iff₀ hre1_pos]
    have hnum : |(cayley (z n)).im - Real.cot θ₀ * (cayley (z n)).re - Real.cot θ₀| ≤
        M + |Real.cot θ₀| :=
      (abs_sub _ _).trans (add_le_add (hw_strip n).2 le_rfl)
    linarith [hnum, (div_lt_iff₀ hε).mp hn]
  exact ⟨hre_top, him_div_re, hslope⟩

/-- Tail ratio bounds and summability for a sequence in $SC(\xi, \theta_0, T_1, T_2)$: if
$|\xi - z_n|$ decreases monotonically to $0$ and $\varepsilon \le \rho(z_n, z_{n+1}) \le \delta < 1$
for all $n$, then there exist a positive integer $N \in \mathbb{N}$ ($0 < N$) and
$0 < C_1 \le C_2 < 1$ such that $C_1 \le \left|\frac{\xi - z_{n+1}}{\xi - z_n}\right| \le C_2$ for
all $n \ge N$, and $\sum_{n=0}^\infty |\xi - z_n| < \infty$. -/
theorem exists_tail_norm_sub_div_bounds {z : ℕ → ℂ} {ξ : ℂ} {θ₀ T₁ T₂ : ℝ}
    (hξ : ‖ξ‖ = 1) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hmem : ∀ n, z n ∈ stripCone ξ θ₀ T₁ T₂)
    (hanti : Antitone (fun n ↦ ‖ξ - z n‖))
    (htend : Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0))
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ1 : δ < 1)
    (hρ : ∀ n, ε ≤ TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ∧
      TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ δ) :
    (∃ (N : ℕ) (C₁ C₂ : ℝ), 0 < N ∧ 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ < 1 ∧
      ∀ n ≥ N, C₁ ≤ ‖(ξ - z (n + 1)) / (ξ - z n)‖ ∧ ‖(ξ - z (n + 1)) / (ξ - z n)‖ ≤ C₂) ∧
      Summable (fun n ↦ ‖ξ - z n‖) := by
  let z' : ℕ → ℂ := fun n ↦ starRingEnd ℂ ξ * z n
  have hz'_mem : ∀ n, z' n ∈ stripCone 1 θ₀ T₁ T₂ := fun n ↦
    (mem_stripCone_iff_conj_mul_mem hξ θ₀ T₁ T₂).mp (hmem n)
  have hnorm_eq : ∀ n, ‖(1 : ℂ) - z' n‖ = ‖ξ - z n‖ := fun n ↦ by
    have hmul : ξ * ((1 : ℂ) - z' n) = ξ - z n := by
      dsimp only [z']
      rw [mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hξ, Complex.ofReal_one, one_pow,
        one_mul]
    rw [← hmul, norm_mul, hξ, one_mul]
  have hdiv_eq : ∀ n, ‖(ξ - z (n + 1)) / (ξ - z n)‖ = ‖(1 - z' (n + 1)) / (1 - z' n)‖ :=
    fun n ↦ by rw [norm_div, norm_div, hnorm_eq, hnorm_eq]
  have hz'_anti : Antitone (fun n ↦ ‖(1 : ℂ) - z' n‖) := fun i j hij ↦ by
    change ‖(1 : ℂ) - z' j‖ ≤ ‖(1 : ℂ) - z' i‖
    rw [hnorm_eq, hnorm_eq]; exact hanti hij
  have hz'_tend : Tendsto (fun n ↦ ‖(1 : ℂ) - z' n‖) atTop (𝓝 0) := by
    simpa [hnorm_eq] using htend
  have hz'_ρ : ∀ n, ε ≤ TauCeti.pseudoHyperbolicExpr (z' n) (z' (n + 1)) ∧
      TauCeti.pseudoHyperbolicExpr (z' n) (z' (n + 1)) ≤ δ := by
    intro n
    have hph : TauCeti.pseudoHyperbolicExpr (z' n) (z' (n + 1)) =
        TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) := by
      dsimp only [z']
      rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def,
        ← mul_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        show ξ * starRingEnd ℂ (z (n + 1)) * (starRingEnd ℂ ξ * z n) =
          (ξ * starRingEnd ℂ ξ) * (starRingEnd ℂ (z (n + 1)) * z n) by ring,
        Complex.mul_conj', hξ, Complex.ofReal_one, one_pow, one_mul,
        norm_div, norm_mul, Complex.norm_conj, hξ, one_mul, norm_div]
    rw [hph]; exact hρ n
  obtain ⟨_, _, hslope⟩ := tendsto_cayley_and_slope_of_stripCone_one hθ₀ hz'_mem hz'_tend
  let x : ℕ → ℝ := fun n ↦ (z' n).re
  let c : ℕ → ℝ := fun n ↦ (z' n).im / (1 - (z' n).re)
  let θ : ℕ → ℝ := fun n ↦ Real.pi / 2 - Real.arctan (c n)
  have h1x_pos : ∀ n, 0 < 1 - x n := fun n ↦ by
    have : x n ≤ ‖z' n‖ := Complex.re_le_norm (z' n)
    linarith [mem_ball_zero_iff.mp (hz'_mem n).1]
  have hcot_θ : ∀ n, Real.cot (θ n) = c n := fun n ↦ by
    dsimp only [θ]
    rw [← Real.tan_inv_eq_cot, Real.tan_pi_div_two_sub, inv_inv, Real.tan_arctan]
  have hz'_rep : ∀ n, z' n = (x n : ℂ) + Complex.I * ((1 - x n : ℝ) : ℂ) * (Real.cot (θ n) : ℂ) :=
    fun n ↦ by
      rw [hcot_θ, mul_assoc, ← Complex.ofReal_mul]; dsimp only [x, c]
      have hne : 1 - (z' n).re ≠ 0 := (h1x_pos n).ne'
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
          Complex.ofReal_re, Complex.ofReal_im, zero_add]
        exact (mul_div_cancel₀ _ hne).symm
  have hx_tend : Tendsto x atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [hz'_tend.eventually (gt_mem_nhds hr)] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    exact (by simpa [x] using Complex.abs_re_le_norm ((1 : ℂ) - z' n) :
      |1 - x n| ≤ ‖(1 : ℂ) - z' n‖).trans_lt hn
  let W : ℕ → ℝ := fun n ↦ 1 + x n - (1 - x n) * Real.cot (θ n) ^ 2
  have hW_bounds : ∀ n, 0 < W n ∧ W n ≤ 2 := fun n ↦ by
    have hprod : (1 - x n) * W n = 1 - ‖z' n‖ ^ 2 := by
      dsimp only [W]; rw [hcot_θ]; dsimp only [x, c]
      have hne : 1 - (z' n).re ≠ 0 := (h1x_pos n).ne'
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      field_simp [hne]; ring
    have hpos_rhs : 0 < 1 - ‖z' n‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hz'_mem n).1)
    have hW_pos : 0 < W n := (mul_pos_iff_of_pos_left (h1x_pos n)).mp (hprod ▸ hpos_rhs)
    have hW_le2 : W n ≤ 2 := by
      have : 2 - W n = (1 - x n) * (1 + Real.cot (θ n) ^ 2) := by dsimp [W]; ring
      have : 0 ≤ (1 - x n) * (1 + Real.cot (θ n) ^ 2) :=
        mul_nonneg (h1x_pos n).le (by positivity)
      linarith
    exact ⟨hW_pos, hW_le2⟩
  have hW_tend : Tendsto W atTop (𝓝 2) := by
    have h1 : Tendsto (fun n ↦ 1 + x n - (1 - x n) * c n ^ 2) atTop
        (𝓝 (1 + 1 - (1 - 1) * Real.cot θ₀ ^ 2)) :=
      (tendsto_const_nhds.add hx_tend).sub
        ((tendsto_const_nhds.sub hx_tend).mul (hslope.pow 2))
    rw [show (1 : ℝ) + 1 - (1 - 1) * Real.cot θ₀ ^ 2 = 2 by ring] at h1
    exact h1.congr fun n ↦ by dsimp only [W]; rw [hcot_θ]
  have hWW_tend : Tendsto (fun n ↦ W n * W (n + 1)) atTop (𝓝 4) := by
    have hsucc : Tendsto (fun n ↦ W (n + 1)) atTop (𝓝 2) :=
      hW_tend.comp (tendsto_add_atTop_nat 1)
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hW_tend.mul hsucc
  set C : ℝ := ‖(1 : ℂ) - Complex.I * (Real.cot θ₀ : ℂ)‖
  have hC_pos : 0 < C := by
    have : (1 : ℝ) ≤ C := by
      have hre : ((1 : ℂ) - Complex.I * (Real.cot θ₀ : ℂ)).re = 1 := by
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_im, sub_zero]
      exact hre ▸ Complex.re_le_norm _
    linarith
  have h1ε : 0 < 1 - ε ^ 2 := by
    have hlt1 : ε < 1 := (hρ 0).1.trans_lt ((hρ 0).2.trans_lt hδ1)
    nlinarith
  set τ_lim : ℝ := Real.sqrt ((3 * C ^ 2 * ε ^ 2) / (16 * C ^ 2 * (1 - ε ^ 2) + 3 * ε ^ 2))
  have hτ_lim_pos : 0 < τ_lim := Real.sqrt_pos.mpr (by positivity)
  set τ : ℝ := τ_lim / 2
  have hτ0 : 0 < τ := half_pos hτ_lim_pos
  have hτ_lt : τ < τ_lim := half_lt_self hτ_lim_pos
  have hev_cot : ∀ᶠ n in atTop, |Real.cot (θ n) - Real.cot θ₀| < τ := by
    filter_upwards [hslope.eventually (Metric.ball_mem_nhds _ hτ0)] with n hn
    rw [hcot_θ]; exact Real.dist_eq (c n) (Real.cot θ₀) ▸ hn
  have hev_cot_succ : ∀ᶠ n in atTop, |Real.cot (θ (n + 1)) - Real.cot θ₀| < τ :=
    (tendsto_add_atTop_nat 1).eventually hev_cot
  have hev_W : ∀ᶠ n in atTop, 3 ≤ W n * W (n + 1) :=
    hWW_tend.eventually (le_mem_nhds (by norm_num : (3 : ℝ) < 4))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hev_cot.and hev_cot_succ).and hev_W)
  set C₁ := lemmaAbLowerBound C τ δ
  set C₂ := lemmaAbUpperBound C τ ε (1 / 2)
  have hstepN : ∀ n ≥ N, 0 < C₁ ∧ C₁ ≤ ‖(1 - z' (n + 1)) / (1 - z' n)‖ ∧
      ‖(1 - z' (n + 1)) / (1 - z' n)‖ ≤ C₂ ∧ C₂ < 1 := by
    intro n hn
    obtain ⟨⟨hc_n, hc_n1⟩, hw_ge3⟩ := hN n hn
    have hρ_symm : TauCeti.pseudoHyperbolicExpr (z' (n + 1)) (z' n) =
        TauCeti.pseudoHyperbolicExpr (z' n) (z' (n + 1)) :=
      TauCeti.pseudoHyperbolicExpr_comm _ _
    exact norm_one_sub_div_bounds_of_le
      (hz'_mem (n + 1)).1 (hz'_mem n).1
      (hz'_anti (Nat.le_succ n))
      (hz'_rep (n + 1)) (hz'_rep n)
      hε0 hδ1
      (hρ_symm ▸ (hz'_ρ n).1) (hρ_symm ▸ (hz'_ρ n).2)
      rfl hτ_lt hc_n1 hc_n
      (by norm_num : (3 : ℝ) ≤ 4 - 2 * (1 / 2))
      (by change 4 - 2 * (1 / 2) ≤ W (n + 1) * W n; linarith)
      (by
        change W (n + 1) * W n ≤ 4
        have h1 := hW_bounds (n + 1)
        have h2 := hW_bounds n
        nlinarith)
  obtain ⟨hC₁_pos, hlo_N, hhi_N, hC₂_lt1⟩ := hstepN N le_rfl
  have hC₁_le_C₂ : C₁ ≤ C₂ := hlo_N.trans hhi_N
  refine ⟨⟨max N 1, C₁, C₂, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1),
      hC₁_pos, hC₁_le_C₂, hC₂_lt1, fun n hn ↦ ?_⟩, ?_⟩
  · rw [hdiv_eq]
    have hn' : N ≤ n := (le_max_left N 1).trans hn
    exact ⟨(hstepN n hn').2.1, (hstepN n hn').2.2.1⟩
  · rw [← summable_nat_add_iff N]
    have hgeom : ∀ k : ℕ, ‖ξ - z (k + N)‖ ≤ ‖ξ - z N‖ * C₂ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hm_ge : m + N ≥ N := Nat.le_add_left N m
        have hpos_den : 0 < ‖ξ - z (m + N)‖ :=
          norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball hξ (hmem (m + N)).1)
        have hrat : ‖(ξ - z (m + N + 1)) / (ξ - z (m + N))‖ ≤ C₂ := by
          rw [hdiv_eq]; exact (hstepN (m + N) hm_ge).2.2.1
        rw [norm_div, div_le_iff₀ hpos_den] at hrat
        rw [Nat.succ_add, pow_succ]
        calc ‖ξ - z (m + N + 1)‖ ≤ C₂ * ‖ξ - z (m + N)‖ := by linarith
          _ ≤ C₂ * (‖ξ - z N‖ * C₂ ^ m) :=
              mul_le_mul_of_nonneg_left ih (hC₁_pos.le.trans hC₁_le_C₂)
          _ = ‖ξ - z N‖ * (C₂ ^ m * C₂) := by ring
    exact ((summable_geometric_of_lt_one (hC₁_pos.le.trans hC₁_le_C₂) hC₂_lt1).mul_left
      ‖ξ - z N‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgeom

/-- Specialized $\xi = 1$ version of `exists_tail_norm_sub_div_bounds`. -/
theorem exists_tail_norm_one_sub_div_bounds {z : ℕ → ℂ} {θ₀ T₁ T₂ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hmem : ∀ n, z n ∈ stripCone 1 θ₀ T₁ T₂)
    (hanti : Antitone (fun n ↦ ‖(1 : ℂ) - z n‖))
    (htend : Tendsto (fun n ↦ ‖(1 : ℂ) - z n‖) atTop (𝓝 0))
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ1 : δ < 1)
    (hρ : ∀ n, ε ≤ TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ∧
      TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ δ) :
    (∃ (N : ℕ) (C₁ C₂ : ℝ), 0 < N ∧ 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ < 1 ∧
      ∀ n ≥ N, C₁ ≤ ‖(1 - z (n + 1)) / (1 - z n)‖ ∧ ‖(1 - z (n + 1)) / (1 - z n)‖ ≤ C₂) ∧
      Summable (fun n ↦ ‖(1 : ℂ) - z n‖) :=
  exists_tail_norm_sub_div_bounds norm_one hθ₀ hmem hanti htend hε0 hδ1 hρ

/-! ### 4. Existence of fine subsequences and $\widetilde{\mathcal{H}}_{SC}$ inner factors
(Lemma 2.7) -/

/-- If $z : \mathbb{N} \to B(0, 1)$ converges to a boundary point $\xi \in \partial\mathbb{D}$
($|\xi| = 1$), then for every fixed index $m$, $\rho(z_m, z_n) \to 1$ as $n \to \infty$. -/
theorem tendsto_pseudoHyperbolicExpr_one_of_tendsto_boundary {z : ℕ → ℂ} {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (htend : Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n ↦ TauCeti.pseudoHyperbolicExpr (z m) (z n)) atTop (𝓝 1) := by
  have hzm : ‖z m‖ < 1 := mem_ball_zero_iff.mp (hz m)
  have h1zm : 0 < 1 - ‖z m‖ := sub_pos.mpr hzm
  have hnorm_one : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [htend.eventually (gt_mem_nhds hr)] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_norm_sub_norm_le ξ (z n) |>.trans_eq' (by rw [hξ])).trans_lt hn
  have hsq_tend : Tendsto (fun n ↦ 1 - TauCeti.pseudoHyperbolicExpr (z m) (z n) ^ 2) atTop
      (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ ((1 - ‖z m‖ ^ 2) / (1 - ‖z m‖) ^ 2) * (1 - ‖z n‖ ^ 2))
      (fun n ↦ ?_) (fun n ↦ ?_) ?_
    · have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hzm
        (mem_ball_zero_iff.mp (hz n))
      have hnn := TauCeti.pseudoHyperbolicExpr_nonneg (z m) (z n)
      nlinarith
    · have hzn : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz n)
      rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq hzm hzn]
      have hden_ge : 1 - ‖z m‖ ≤ ‖1 - starRingEnd ℂ (z n) * z m‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z n) * z m)
        rw [norm_one, norm_mul, Complex.norm_conj] at htri
        nlinarith [norm_nonneg (z m)]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left
        (mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzm).le
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzn).le)
        (pow_pos h1zm 2) (pow_le_pow_left₀ h1zm.le hden_ge 2)
    · have h0 : Tendsto (fun n ↦ 1 - ‖z n‖ ^ 2) atTop (𝓝 (1 - 1 ^ 2)) :=
        tendsto_const_nhds.sub (hnorm_one.pow 2)
      simpa using h0.const_mul ((1 - ‖z m‖ ^ 2) / (1 - ‖z m‖) ^ 2)
  have hρ2 : Tendsto (fun n ↦ TauCeti.pseudoHyperbolicExpr (z m) (z n) ^ 2) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hsq_tend
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ sub_sub_self 1 _
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hρ2)
  rw [Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (TauCeti.pseudoHyperbolicExpr_nonneg (z m) (z n))

/-- Every strip-cone zero sequence (`IsStripConeZeroSeq`) admits a strictly increasing subsequence
that is fine (`IsFineZeroSeq`). -/
theorem exists_fine_subseq {z : ℕ → ℂ} (hz : IsStripConeZeroSeq z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsFineZeroSeq (z ∘ φ) := by
  rcases hz with ⟨ξ, θ₀, T₁, T₂, hξ, hθ₀, hT₁, hT₂, hmem, hanti, htend, δ, ⟨hδ0, hδ1⟩, hstep⟩
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  have htend_ρ : ∀ m, Tendsto (fun n ↦ TauCeti.pseudoHyperbolicExpr (z m) (z n)) atTop (𝓝 1) :=
    tendsto_pseudoHyperbolicExpr_one_of_tendsto_boundary hξ hball htend
  obtain ⟨φ₀, hφ₀_mono, hφ₀_band⟩ := exists_subseq_pseudoHyperbolic_band hball htend_ρ hδ0 hδ1
    hstep (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let w : ℕ → ℂ := z ∘ φ₀
  set δ' : ℝ := (1 / 2 + δ) / (1 + (1 / 2) * δ)
  have hδ'_lt1 : δ' < 1 := (hφ₀_band 0).2.2
  have h12_le_δ' : 1 / 2 ≤ δ' := (hφ₀_band 0).1.trans (hφ₀_band 0).2.1
  have hw_mem : ∀ k, w k ∈ stripCone ξ θ₀ T₁ T₂ := fun k ↦ hmem (φ₀ k)
  have hw_anti : Antitone (fun k ↦ ‖ξ - w k‖) := fun i j hij ↦ hanti (hφ₀_mono.monotone hij)
  have hw_tend : Tendsto (fun k ↦ ‖ξ - w k‖) atTop (𝓝 0) :=
    htend.comp hφ₀_mono.tendsto_atTop
  have hw_band : ∀ k, 1 / 2 ≤ TauCeti.pseudoHyperbolicExpr (w k) (w (k + 1)) ∧
      TauCeti.pseudoHyperbolicExpr (w k) (w (k + 1)) ≤ δ' :=
    fun k ↦ ⟨(hφ₀_band k).1, (hφ₀_band k).2.1⟩
  obtain ⟨⟨N, C₁, C₂, _, hC₁_pos, hC₁_le_C₂, hC₂_lt1, hw_rat⟩, hw_sum⟩ :=
    exists_tail_norm_sub_div_bounds hξ hθ₀ hw_mem hw_anti hw_tend
      (by norm_num : (0 : ℝ) < 1 / 2) hδ'_lt1 hw_band
  have hC₂_pos : 0 < C₂ := hC₁_pos.trans_le hC₁_le_C₂
  let w' : ℕ → ℂ := fun k ↦ starRingEnd ℂ ξ * w k
  have hw'_mem : ∀ k, w' k ∈ stripCone 1 θ₀ T₁ T₂ := fun k ↦
    (mem_stripCone_iff_conj_mul_mem hξ θ₀ T₁ T₂).mp (hw_mem k)
  have hw'_norm : ∀ k, ‖(1 : ℂ) - w' k‖ = ‖ξ - w k‖ := fun k ↦ by
    have hmul : ξ * ((1 : ℂ) - w' k) = ξ - w k := by
      dsimp only [w']
      rw [mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hξ, Complex.ofReal_one, one_pow,
        one_mul]
    rw [← hmul, norm_mul, hξ, one_mul]
  have hw'_tend : Tendsto (fun k ↦ ‖(1 : ℂ) - w' k‖) atTop (𝓝 0) := by
    simpa [hw'_norm] using hw_tend
  have hcay_eq : ∀ k, cayleyAt ξ (w k) = cayley (w' k) := fun k ↦
    cayleyAt_eq_cayley_conj_mul hξ (w k)
  obtain ⟨hre_top, him_div_re, _⟩ :=
    tendsto_cayley_and_slope_of_stripCone_one hθ₀ hw'_mem hw'_tend
  have hre_div_norm : Tendsto (fun k ↦ (cayley (w' k)).re / ‖cayley (w' k)‖) atTop
      (𝓝 (Real.sin θ₀)) := by
    have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_mem_Ioo hθ₀
    have hsq_id : 1 / Real.sqrt (1 + Real.cot θ₀ ^ 2) = Real.sin θ₀ := by
      rw [Real.cot_eq_cos_div_sin, div_pow, one_add_div (pow_ne_zero 2 hsin_pos.ne'),
        Real.sin_sq_add_cos_sq, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_sq hsin_pos.le, one_div_one_div]
    rw [← hsq_id]
    have hfun : (fun k ↦ (cayley (w' k)).re / ‖cayley (w' k)‖) =
        fun k ↦ 1 / Real.sqrt (1 + ((cayley (w' k)).im / (cayley (w' k)).re) ^ 2) := by
      ext k
      have hre_pos : 0 < (cayley (w' k)).re :=
        (bijOn_cayleyAt_ball norm_one).mapsTo (hw'_mem k).1
      have hnorm_eq : ‖cayley (w' k)‖ =
          (cayley (w' k)).re *
            Real.sqrt (1 + ((cayley (w' k)).im / (cayley (w' k)).re) ^ 2) := by
        have hrad : (cayley (w' k)).re ^ 2 *
            (1 + ((cayley (w' k)).im / (cayley (w' k)).re) ^ 2) = ‖cayley (w' k)‖ ^ 2 := by
          rw [div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hre_pos.ne'),
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        rw [← Real.sqrt_sq (norm_nonneg (cayley (w' k))), ← hrad,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hre_pos.le]
      rw [hnorm_eq]; field_simp [hre_pos.ne']
    rw [hfun]
    exact tendsto_const_nhds.div
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (him_div_re.pow 2)))
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hw'_tend_one : Tendsto w' atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev] using hw'_tend
  have h1add_ratio : Tendsto (fun k ↦ ‖(1 : ℂ) + w' k‖ / ‖(1 : ℂ) + w' (k + 1)‖) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ ‖(1 : ℂ) + w' k‖) atTop (𝓝 ‖(1 : ℂ) + 1‖) :=
      (continuous_norm.tendsto _).comp (tendsto_const_nhds.add hw'_tend_one)
    rw [show ‖(1 : ℂ) + 1‖ = (2 : ℝ) by norm_num] at h1
    have hsucc : Tendsto (fun k ↦ ‖(1 : ℂ) + w' (k + 1)‖) atTop (𝓝 2) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have hdiv := h1.div hsucc two_ne_zero
    rw [div_self two_ne_zero] at hdiv
    exact hdiv
  have hre_ratio_asymp : Tendsto
      (fun k ↦ ((cayleyAt ξ (w k)).re / (cayleyAt ξ (w (k + 1))).re) /
        ‖(ξ - w (k + 1)) / (ξ - w k)‖) atTop (𝓝 1) := by
    have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_mem_Ioo hθ₀
    have hlim : Tendsto
        (fun k ↦ ((cayley (w' k)).re / ‖cayley (w' k)‖) /
          ((cayley (w' (k + 1))).re / ‖cayley (w' (k + 1))‖) *
          (‖(1 : ℂ) + w' k‖ / ‖(1 : ℂ) + w' (k + 1)‖)) atTop (𝓝 1) := by
      have hsucc : Tendsto (fun k ↦ (cayley (w' (k + 1))).re / ‖cayley (w' (k + 1))‖)
          atTop (𝓝 (Real.sin θ₀)) := hre_div_norm.comp (tendsto_add_atTop_nat 1)
      have hq := hre_div_norm.div hsucc hsin_pos.ne'
      rw [div_self hsin_pos.ne'] at hq
      have hmul := hq.mul h1add_ratio
      rwa [mul_one] at hmul
    refine hlim.congr' ?_
    filter_upwards [hw'_tend.eventually (gt_mem_nhds zero_lt_one),
      ((tendsto_add_atTop_nat 1).eventually (hw'_tend.eventually (gt_mem_nhds zero_lt_one)))]
      with k hk hk1
    simp only [hcay_eq]
    have hsub_k : ‖(1 : ℂ) - w' k‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (hw'_mem k).1)
    have hsub_k1 : ‖(1 : ℂ) - w' (k + 1)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (hw'_mem (k + 1)).1)
    have hadd_k : ‖(1 : ℂ) + w' k‖ ≠ 0 := by
      have htri := norm_add_le ((1 : ℂ) + w' k) ((1 : ℂ) - w' k)
      rw [show (1 : ℂ) + w' k + (1 - w' k) = 2 by ring, Complex.norm_ofNat] at htri
      linarith
    have hadd_k1 : ‖(1 : ℂ) + w' (k + 1)‖ ≠ 0 := by
      have htri := norm_add_le ((1 : ℂ) + w' (k + 1)) ((1 : ℂ) - w' (k + 1))
      rw [show (1 : ℂ) + w' (k + 1) + (1 - w' (k + 1)) = 2 by ring, Complex.norm_ofNat] at htri
      have hk1' : ‖(1 : ℂ) - w' (k + 1)‖ < 1 := hk1
      linarith
    have hc_k : ‖cayley (w' k)‖ = ‖(1 : ℂ) + w' k‖ / ‖(1 : ℂ) - w' k‖ := by
      rw [cayley_apply, norm_div]
    have hc_k1 : ‖cayley (w' (k + 1))‖ = ‖(1 : ℂ) + w' (k + 1)‖ / ‖(1 : ℂ) - w' (k + 1)‖ := by
      rw [cayley_apply, norm_div]
    have hn_k : ‖cayley (w' k)‖ ≠ 0 := by rw [hc_k]; exact div_ne_zero hadd_k hsub_k
    have hn_k1 : ‖cayley (w' (k + 1))‖ ≠ 0 := by rw [hc_k1]; exact div_ne_zero hadd_k1 hsub_k1
    rw [norm_div, ← hw'_norm, ← hw'_norm]
    field_simp [hn_k, hn_k1, hadd_k, hadd_k1, hsub_k, hsub_k1]
    rw [hc_k, hc_k1]
    field_simp [hadd_k, hadd_k1, hsub_k, hsub_k1]
  have hhi_fac : 1 < (1 + C₂) / (2 * C₂) := by
    rw [one_lt_div (by positivity)]; linarith
  have hev_fac := hre_ratio_asymp.eventually
    (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) hhi_fac)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev_fac
  set K₀ : ℕ := max N k₀
  let φ : ℕ → ℕ := fun k ↦ φ₀ (k + K₀)
  have hφ_mono : StrictMono φ := fun i j hij ↦ hφ₀_mono (Nat.add_lt_add_right hij K₀)
  have hwφ : ∀ m, (z ∘ φ) m = w (m + K₀) := fun _ ↦ rfl
  have hwφ_succ : ∀ m, (z ∘ φ) (m + 1) = w (m + K₀ + 1) := fun m ↦ by
    dsimp only [Function.comp_apply, φ, w]; rw [Nat.add_right_comm]
  refine ⟨φ, hφ_mono, ξ, θ₀, T₁, T₂, hξ, hθ₀, hT₁, hT₂,
    fun k ↦ hw_mem (k + K₀),
    fun i j hij ↦ hw_anti (Nat.add_le_add_right hij K₀),
    hw_tend.comp (tendsto_add_atTop_nat K₀),
    ⟨1 / 2, δ', by norm_num, h12_le_δ', hδ'_lt1, fun k ↦ ?_⟩,
    ⟨0, C₁, C₂, hC₁_pos, hC₁_le_C₂, hC₂_lt1, fun k _ ↦ ?_⟩,
    (summable_nat_add_iff K₀).mpr hw_sum,
    ?_, ?_, ?_⟩
  · rw [hwφ_succ, hwφ]; exact hw_band (k + K₀)
  · rw [hwφ_succ, hwφ]
    exact hw_rat (k + K₀) (le_trans (le_max_left N k₀) (Nat.le_add_left K₀ k))
  · refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [hwφ_succ, hwφ]
    have hkN : N ≤ k + K₀ := le_trans (le_max_left N k₀) (Nat.le_add_left K₀ k)
    have hkk₀ : k₀ ≤ k + K₀ := le_trans (le_max_right N k₀) (Nat.le_add_left K₀ k)
    have hrat := hw_rat (k + K₀) hkN
    have hfac := hk₀ (k + K₀) hkk₀
    have hpos_rat : 0 < ‖(ξ - w (k + K₀ + 1)) / (ξ - w (k + K₀))‖ := hC₁_pos.trans_le hrat.1
    have hre_next_pos : 0 < (cayleyAt ξ (w (k + K₀ + 1))).re :=
      (bijOn_cayleyAt_ball hξ).mapsTo (hw_mem (k + K₀ + 1)).1
    have hprod_lt : (cayleyAt ξ (w (k + K₀))).re / (cayleyAt ξ (w (k + K₀ + 1))).re < 1 := by
      have h1 := (div_lt_iff₀ hpos_rat).mp hfac.2
      calc (cayleyAt ξ (w (k + K₀))).re / (cayleyAt ξ (w (k + K₀ + 1))).re
          < (1 + C₂) / (2 * C₂) * ‖(ξ - w (k + K₀ + 1)) / (ξ - w (k + K₀))‖ := h1
        _ ≤ (1 + C₂) / (2 * C₂) * C₂ := mul_le_mul_of_nonneg_left hrat.2 (by positivity)
        _ = (1 + C₂) / 2 := by field_simp [hC₂_pos.ne']
        _ < 1 := by linarith
    exact (div_lt_one hre_next_pos).mp hprod_lt
  · have htop : Tendsto (fun k ↦ (cayleyAt ξ (w k)).re) atTop atTop :=
      hre_top.congr fun k ↦ (congrArg Complex.re (hcay_eq k)).symm
    exact (htop.comp (tendsto_add_atTop_nat K₀)).congr fun k ↦ rfl
  · refine ⟨C₁ / 2, (1 + C₂) / 2, by positivity, by linarith, by linarith, fun k ↦ ?_⟩
    rw [hwφ_succ, hwφ]
    have hkN : N ≤ k + K₀ := le_trans (le_max_left N k₀) (Nat.le_add_left K₀ k)
    have hkk₀ : k₀ ≤ k + K₀ := le_trans (le_max_right N k₀) (Nat.le_add_left K₀ k)
    have hrat := hw_rat (k + K₀) hkN
    have hfac := hk₀ (k + K₀) hkk₀
    have hpos_rat : 0 < ‖(ξ - w (k + K₀ + 1)) / (ξ - w (k + K₀))‖ := hC₁_pos.trans_le hrat.1
    constructor
    · have h1 := (lt_div_iff₀ hpos_rat).mp hfac.1
      calc C₁ / 2 = (1 / 2) * C₁ := by ring
        _ ≤ (1 / 2) * ‖(ξ - w (k + K₀ + 1)) / (ξ - w (k + K₀))‖ :=
            mul_le_mul_of_nonneg_left hrat.1 (by positivity)
        _ ≤ (cayleyAt ξ (w (k + K₀))).re / (cayleyAt ξ (w (k + K₀ + 1))).re := h1.le
    · have h2 := (div_lt_iff₀ hpos_rat).mp hfac.2
      calc (cayleyAt ξ (w (k + K₀))).re / (cayleyAt ξ (w (k + K₀ + 1))).re
          ≤ (1 + C₂) / (2 * C₂) * ‖(ξ - w (k + K₀ + 1)) / (ξ - w (k + K₀))‖ := h2.le
        _ ≤ (1 + C₂) / (2 * C₂) * C₂ := mul_le_mul_of_nonneg_left hrat.2 (by positivity)
        _ = (1 + C₂) / 2 := by field_simp [hC₂_pos.ne']

/-- Every Blaschke product $B \in \mathcal{H}_{SC}$ admits an inner factor $\widetilde{B} \in
\widetilde{\mathcal{H}}_{SC}$. -/
theorem exists_fine_factor {B : InnerFunctionSpace} (hB : MemStripConeBlaschkeClass B) :
    ∃ Btilde : InnerFunctionSpace, MemFineStripConeClass Btilde ∧ HasInnerFactor Btilde B := by
  rcases hB with ⟨z, hBz, hz_sc⟩
  obtain ⟨φ, hφ_mono, hfine⟩ := exists_fine_subseq hz_sc
  obtain ⟨Btilde, _, _, hBtilde_zeros, hfac⟩ := hasInnerFactor_blaschkeInner_comp hBz
    hφ_mono.injective
  exact ⟨Btilde, ⟨z ∘ φ, hBtilde_zeros, hfine⟩, hfac⟩

/-! ### 5. Counterexamples for literal $\xi = 1$ modulus expressions -/

/-- Counterexample showing that for a general unimodular vertex $\xi \neq 1$, a sequence
$z_n \in SC(\xi, \theta_0, T_1, T_2)$ can satisfy both $\|1 - z_n\| \downarrow 1$ and
$\|\xi - z_n\| \downarrow 0$ together with $\frac{1}{3} \le \rho(z_n, z_{n+1}) \le \frac{1}{2}$,
while failing both the unrotated ratio bound $\left|\frac{1 - z_{n+1}}{1 - z_n}\right| \le C_2 < 1$
and the unrotated summability $\sum_{n=0}^\infty \|1 - z_n\| < \infty$. -/
theorem counterexample_lemma25_literal :
    ∃ (ξ : ℂ) (θ₀ T₁ T₂ : ℝ) (z : ℕ → ℂ),
      ‖ξ‖ = 1 ∧ θ₀ ∈ Set.Ioo 0 Real.pi ∧ T₁ ≠ 0 ∧ T₂ ≠ 0 ∧
      (∀ n, z n ∈ stripCone ξ θ₀ T₁ T₂) ∧
      Antitone (fun n ↦ ‖(1 : ℂ) - z n‖) ∧
      Tendsto (fun n ↦ ‖(1 : ℂ) - z n‖) atTop (𝓝 1) ∧
      Antitone (fun n ↦ ‖ξ - z n‖) ∧
      Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0) ∧
      (∀ n, (1 / 3 : ℝ) ≤ TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ∧
        TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ 1 / 2) ∧
      (¬ ∃ (N : ℕ) (C₁ C₂ : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ < 1 ∧
        ∀ n ≥ N, C₁ ≤ ‖(1 - z (n + 1)) / (1 - z n)‖ ∧
          ‖(1 - z (n + 1)) / (1 - z n)‖ ≤ C₂) ∧
      ¬ Summable (fun n ↦ ‖(1 : ℂ) - z n‖) := by
  let ξ : ℂ := Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
  let r : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  let z : ℕ → ℂ := fun n ↦ ξ - (r n : ℂ) * (1 + ξ)
  have hξ : ‖ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 3)
  have hξ_re : ξ.re = 1 / 2 := by
    dsimp only [ξ]; rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have hξ_im : ξ.im = Real.sqrt 3 / 2 := by
    dsimp only [ξ]; rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1ξ_sq : ‖(1 : ℂ) + ξ‖ ^ 2 = 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      hξ_re, hξ_im]
    nlinarith [hsq3]
  have h1ξ_norm : ‖(1 : ℂ) + ξ‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), h1ξ_sq]
  have h1ξ_ne : (1 : ℂ) + ξ ≠ 0 := norm_pos_iff.mp (by rw [h1ξ_norm]; positivity)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp only [r]; positivity
  have hr_le : ∀ n, r n ≤ 1 / 4 := fun n ↦ by
    calc r n ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hr_anti : Antitone r := fun i j hij ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 2)
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  have hr_succ : ∀ n, r (n + 1) = r n / 2 := fun n ↦ by
    dsimp only [r]; rw [Nat.add_right_comm n 1 2, pow_succ]; ring
  have hz_re : ∀ n, (z n).re = 1 / 2 - (3 / 2) * r n := fun n ↦ by
    dsimp only [z]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hξ_re]
    ring
  have hz_im : ∀ n, (z n).im = (Real.sqrt 3 / 2) * (1 - r n) := fun n ↦ by
    dsimp only [z]
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_add, zero_mul, add_zero, hξ_im]
    ring
  have hz_sq : ∀ n, ‖z n‖ ^ 2 = 1 - 3 * r n * (1 - r n) := fun n ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re n, hz_im n]
    nlinarith [hsq3]
  have hz_ball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [hz_sq n]; nlinarith [hr_pos n, hr_le n]
  have hz_sc : ∀ n, z n ∈ stripCone ξ (Real.pi / 3) (-1) 1 := fun n ↦ by
    rw [mem_stripCone_iff]
    refine ⟨hz_ball n, ?_⟩
    have hr_ne : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos n).ne'
    have hξ2_div : ξ ^ 2 / (1 + ξ) = ((Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I := by
      rw [div_eq_iff h1ξ_ne]
      apply Complex.ext
      · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, hξ_re, hξ_im]
        nlinarith [hsq3]
      · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, hξ_re, hξ_im]
        ring
    have hquot : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) * (2 * ξ / (ξ - z n)) =
        ((2 / r n : ℝ) : ℂ) * (ξ ^ 2 / (1 + ξ)) := by
      rw [show ξ - z n = (r n : ℂ) * (1 + ξ) by dsimp only [z]; ring]
      change ξ * (2 * ξ / ((r n : ℂ) * (1 + ξ))) = _
      push_cast; field_simp [hr_ne, h1ξ_ne]
    rw [hquot, hξ2_div]
    norm_num [Set.mem_uIcc]
  have h1z_norm : ∀ n, ‖(1 : ℂ) - z n‖ = Real.sqrt (1 + 3 * r n ^ 2) := fun n ↦ by
    have hsq : ‖(1 : ℂ) - z n‖ ^ 2 = 1 + 3 * r n ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        hz_re n, hz_im n]
      nlinarith [hsq3]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have h1z_anti : Antitone (fun n ↦ ‖(1 : ℂ) - z n‖) := fun i j hij ↦ by
    change ‖(1 : ℂ) - z j‖ ≤ ‖(1 : ℂ) - z i‖
    rw [h1z_norm, h1z_norm]
    exact Real.sqrt_le_sqrt
      (by nlinarith [hr_anti hij, hr_pos i, hr_pos j,
          pow_le_pow_left₀ (hr_pos j).le (hr_anti hij) 2])
  have h1z_tend : Tendsto (fun n ↦ ‖(1 : ℂ) - z n‖) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (1 + 3 * r n ^ 2)) atTop
        (𝓝 (Real.sqrt (1 + 3 * 0 ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add ((hr_tend.pow 2).const_mul 3))
    rw [show (1 : ℝ) + 3 * 0 ^ 2 = 1 by ring, Real.sqrt_one] at h1
    exact h1.congr fun n ↦ (h1z_norm n).symm
  have hξz_norm : ∀ n, ‖ξ - z n‖ = r n * Real.sqrt 3 := fun n ↦ by
    rw [show ξ - z n = (r n : ℂ) * (1 + ξ) by dsimp only [z]; ring,
      norm_mul, Complex.norm_of_nonneg (hr_pos n).le, h1ξ_norm]
  have hξz_anti : Antitone (fun n ↦ ‖ξ - z n‖) := fun i j hij ↦ by
    change ‖ξ - z j‖ ≤ ‖ξ - z i‖
    rw [hξz_norm, hξz_norm]
    exact mul_le_mul_of_nonneg_right (hr_anti hij) (by positivity)
  have hξz_tend : Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ r n * Real.sqrt 3) atTop (𝓝 (0 * Real.sqrt 3)) :=
      hr_tend.mul_const (Real.sqrt 3)
    rw [zero_mul] at h0
    exact h0.congr fun n ↦ (hξz_norm n).symm
  have hρ_band : ∀ n, (1 / 3 : ℝ) ≤ TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ∧
      TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ 1 / 2 := fun n ↦ by
    have hdiff_sq : ‖z n - z (n + 1)‖ ^ 2 = (3 / 4) * r n ^ 2 := by
      have hdiff : z n - z (n + 1) = -(((r n / 2 : ℝ) : ℂ) * (1 + ξ)) := by
        dsimp only [z]; rw [hr_succ n]; push_cast; ring
      rw [hdiff, norm_neg, norm_mul, Complex.norm_of_nonneg (by positivity), mul_pow, h1ξ_sq]
      ring
    have hden_sq : ‖1 - starRingEnd ℂ (z (n + 1)) * z n‖ ^ 2 =
        r n ^ 2 * (21 / 4 - (27 / 4) * r n + (9 / 4) * r n ^ 2) := by
      have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z n) (z (n + 1))
      have h1 : ‖1 - starRingEnd ℂ (z (n + 1)) * z n‖ ^ 2 =
          (1 - ‖z n‖ ^ 2) * (1 - ‖z (n + 1)‖ ^ 2) + ‖z n - z (n + 1)‖ ^ 2 := by linarith
      rw [h1, hz_sq n, hz_sq (n + 1), hr_succ n, hdiff_sq]
      ring
    set D : ℝ := 21 / 4 - (27 / 4) * r n + (9 / 4) * r n ^ 2
    have hD_pos : 0 < D := by dsimp only [D]; nlinarith [hr_pos n, hr_le n]
    have hρ_sq : TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ^ 2 = (3 / 4) / D := by
      rw [TauCeti.pseudoHyperbolicExpr_def, norm_div, div_pow, hdiff_sq, hden_sq]
      field_simp [(hr_pos n).ne', hD_pos.ne']
    have hρ_nn := TauCeti.pseudoHyperbolicExpr_nonneg (z n) (z (n + 1))
    constructor
    · rw [← sq_le_sq₀ (by norm_num) hρ_nn, hρ_sq, le_div_iff₀ hD_pos]
      dsimp only [D]; nlinarith [hr_pos n, hr_le n]
    · rw [← sq_le_sq₀ hρ_nn (by norm_num), hρ_sq, div_le_iff₀ hD_pos]
      dsimp only [D]; nlinarith [hr_pos n, hr_le n]
  have hnot_rat : ¬ ∃ (N : ℕ) (C₁ C₂ : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ < 1 ∧
      ∀ n ≥ N, C₁ ≤ ‖(1 - z (n + 1)) / (1 - z n)‖ ∧
        ‖(1 - z (n + 1)) / (1 - z n)‖ ≤ C₂ := by
    rintro ⟨N, C₁, C₂, _, _, hC₂_lt1, hN⟩
    have hsucc : Tendsto (fun n ↦ ‖(1 : ℂ) - z (n + 1)‖) atTop (𝓝 1) :=
      h1z_tend.comp (tendsto_add_atTop_nat 1)
    have hrat_tend : Tendsto (fun n ↦ ‖(1 - z (n + 1)) / (1 - z n)‖) atTop (𝓝 1) := by
      have hdiv := hsucc.div h1z_tend one_ne_zero
      rw [div_self one_ne_zero] at hdiv
      exact hdiv.congr fun n ↦ (norm_div _ _).symm
    have hle : (1 : ℝ) ≤ C₂ :=
      le_of_tendsto hrat_tend (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).2⟩)
    linarith
  have hnot_sum : ¬ Summable (fun n ↦ ‖(1 : ℂ) - z n‖) := fun hsum ↦ by
    linarith [tendsto_nhds_unique h1z_tend hsum.tendsto_atTop_zero]
  exact ⟨ξ, Real.pi / 3, -1, 1, z, hξ,
    ⟨by positivity, by linarith [Real.pi_pos]⟩,
    by norm_num, by norm_num,
    hz_sc, h1z_anti, h1z_tend, hξz_anti, hξz_tend, hρ_band, hnot_rat, hnot_sum⟩

/-- For any unimodular boundary vertex $\xi \in \partial\mathbb{D}$ ($\|\xi\| = 1$) and strip-cone
parameters $\theta \in (0, \pi)$, $T_1, T_2 \in \mathbb{R}$, no sequence $z : \mathbb{N} \to
\mathbb{C}$ in $SC(\xi, \theta, T_1, T_2)$ can satisfy both $(\|\xi - z_n\| : \mathbb{C}) \to \xi$
and $\sum_{n=0}^\infty \|\xi - z_n\| < \infty$. -/
theorem not_exists_literal_fine_limit {ξ : ℂ} (hξ : ‖ξ‖ = 1) (θ T₁ T₂ : ℝ) :
    ¬ ∃ z : ℕ → ℂ,
      (∀ n, z n ∈ stripCone ξ θ T₁ T₂) ∧
      Tendsto (fun n ↦ (‖ξ - z n‖ : ℂ)) atTop (𝓝 ξ) ∧
      Summable (fun n ↦ ‖ξ - z n‖) := by
  rintro ⟨z, _, htend, hsum⟩
  have h0 : Tendsto (fun n ↦ (‖ξ - z n‖ : ℂ)) atTop (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp hsum.tendsto_atTop_zero).congr fun _ ↦ rfl
  have hξ0 : ξ = 0 := tendsto_nhds_unique htend h0
  rw [hξ0, norm_zero] at hξ
  exact zero_ne_one hξ

/-- Mutual inconsistency of $\|1 - z_n\| \to 1$ and $\sum_{n=0}^\infty \|1 - z_n\| < \infty$ for
any complex sequence $z : \mathbb{N} \to \mathbb{C}$. -/
theorem not_exists_literal_fine_at_one :
    ¬ ∃ z : ℕ → ℂ,
      Tendsto (fun n ↦ ‖(1 : ℂ) - z n‖) atTop (𝓝 1) ∧
      Summable (fun n ↦ ‖(1 : ℂ) - z n‖) := by
  rintro ⟨z, htend, hsum⟩
  linarith [tendsto_nhds_unique htend hsum.tendsto_atTop_zero]

end Papers.arxiv_2302_00830
