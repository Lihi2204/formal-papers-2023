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

/-!
# Multiple Splitting Gibbs Measures for $b \ne 0$ (Theorem 1 and Remark 1)

Formalizes the case $b \ne 0$ of Section 2 (`\label{Res}`) of Muzaffar M. Rahmatullaev and
Bunyod U. Abraev, *"A new set of Gibbs measures for the SOS model on a Cayley tree"*
(`arXiv:2310.15824v1`), lines 239–265:

1. **One-dimensional fixed-point reduction (`phiMap`, `psiMap`,
   `solvesReducedTwoStateSystem_iff_psiMap_fixedPoint`)**: for $b \ne 0$, solving System (6) on
   the invariant set $I$ is equivalent to $l_2 = \varphi(h_2)$ and $h_2 = \psi(h_2)$
   (Equation (7)), where
   $$\varphi(h_2) = \frac{1}{b}\big((bc - ad)f(h_2, \theta) + d h_2\big), \qquad
   \psi(h_2) = a f(h_2, \theta) + b f(\varphi(h_2), \theta).$$
2. **Continuity, uniform boundedness, and existence of a fixed point (`continuous_psiMap`,
   `abs_psiMap_le`, `exists_fixedPoint_psiMap`)**: $\psi$ is continuous, differentiable with
   exact derivative $\psi'(h_2)$, and uniformly bounded on $\mathbb{R}$, hence admits at least one
   fixed point $h_2^* \in \mathbb{R}$.
3. **Theorem 1 (`\label{TH1}`) (`exists_three_fixedPoints_psiMap`,
   `theorem1_three_splittingGibbsMeasures`)**: whenever $\psi'(h_2^*) > 1$ at a fixed point
   $h_2^*$, $\psi$ has at least three distinct fixed points $h_2^{(2)} < h_2^* < h_2^{(1)}$,
   yielding three distinct solutions of System (6) and—on any $(k + 1)$-regular Cayley tree with
   $b \ne 0$—at least three distinct splitting Gibbs measures $\mu_1, \mu_2, \mu_3$.
4. **Remark 1 (`\label{TH1}`) (`phiDualMap`, `psiDualMap`, `phiDualDeriv`, `psiDualDeriv`,
   `exists_fixedPoint_psiDualMap`, `exists_three_fixedPoints_psiDualMap`,
   `theorem1_dual_three_fixedPoints`, `theorem1_dual_three_splittingGibbsMeasures`)**: the
   symmetric elimination in terms of $l_2$ when $c \ne 0$, establishing continuity, exact
   derivative $\tilde{\psi}'(l_2)$, existence of a fixed point $l_2^*$, three distinct fixed
   points when $\tilde{\psi}'(l_2^*) > 1$, and at least three pairwise distinct splitting Gibbs
   measures $\mu_1, \mu_2, \mu_3$ on any $(k + 1)$-regular Cayley tree.
5. **Genuine SOS-model sign counterexample and joint non-vacuity
   (`theorem1_abs_deriv_counterexample`, `theorem1_joint_nonvacuity_witness`)**: exhibits on the
   SOS model itself ($(k, a, b, c, d) = (512, 256, 256, 256, 256)$, $\theta = 21/20$) why
   $|\psi'(h_2^*)| > 1$ requires $\psi'(h_2^*) > 1$ (since $\psi'(h_2^*) < -1$ occurs at a unique
   solution of System (6)), and constructs an explicit non-translation-invariant parameter tuple
   $(k, a, b, c, d, \theta) = (4, 1, 3, 3, 1, 1/10)$ satisfying all hypotheses of Theorem 1.

## Main declarations

- `Papers.«arxiv-2310.15824».phiMap`, `Papers.«arxiv-2310.15824».psiMap`
- `Papers.«arxiv-2310.15824».solvesReducedTwoStateSystem_iff_psiMap_fixedPoint`
- `Papers.«arxiv-2310.15824».exists_fixedPoint_psiMap`
- `Papers.«arxiv-2310.15824».exists_three_fixedPoints_psiMap`
- `Papers.«arxiv-2310.15824».theorem1_three_splittingGibbsMeasures`
- `Papers.«arxiv-2310.15824».phiDualMap`, `Papers.«arxiv-2310.15824».psiDualMap`,
  `Papers.«arxiv-2310.15824».phiDualDeriv`, `Papers.«arxiv-2310.15824».psiDualDeriv`
- `Papers.«arxiv-2310.15824».exists_fixedPoint_psiDualMap`
- `Papers.«arxiv-2310.15824».exists_three_fixedPoints_psiDualMap`
- `Papers.«arxiv-2310.15824».theorem1_dual_three_fixedPoints`
- `Papers.«arxiv-2310.15824».theorem1_dual_three_splittingGibbsMeasures`
- `Papers.«arxiv-2310.15824».theorem1_abs_deriv_counterexample`
- `Papers.«arxiv-2310.15824».theorem1_joint_nonvacuity_witness`
-/

@[expose] public section

open SimpleGraph Finset Filter Topology

namespace Papers.arxiv_2310_15824

/-! ### Reduction to Equation (7) for $b \ne 0$ -/

section EquationSeven

/-- Auxiliary map $\varphi(h_2) := \frac{1}{b}\big((bc - ad)f(h_2, \theta) + d h_2\big)$ from
`Abraev_B.U.tex` line 249. -/
noncomputable def phiMap (θ : ℝ) (a b c d : ℕ) (h₂ : ℝ) : ℝ :=
  (1 / (b : ℝ)) * (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ h₂ +
    (d : ℝ) * h₂)

/-- One-dimensional fixed-point map $\psi(h_2) := a f(h_2, \theta) + b f(\varphi(h_2), \theta)$
from Equation (7) (`Abraev_B.U.tex` line 250). -/
noncomputable def psiMap (θ : ℝ) (a b c d : ℕ) (h₂ : ℝ) : ℝ :=
  (a : ℝ) * sosOneDimMap θ h₂ + (b : ℝ) * sosOneDimMap θ (phiMap θ a b c d h₂)

theorem phiMap_def (θ : ℝ) (a b c d : ℕ) (h₂ : ℝ) :
    phiMap θ a b c d h₂ =
      (1 / (b : ℝ)) * (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ h₂ +
        (d : ℝ) * h₂) := rfl

theorem psiMap_def (θ : ℝ) (a b c d : ℕ) (h₂ : ℝ) :
    psiMap θ a b c d h₂ =
      (a : ℝ) * sosOneDimMap θ h₂ + (b : ℝ) * sosOneDimMap θ (phiMap θ a b c d h₂) := rfl

/-- Equivalence between System (6) and the fixed-point equation $h_2 = \psi(h_2)$ with
$l_2 = \varphi(h_2)$ when $b \ne 0$. -/
theorem solvesReducedTwoStateSystem_iff_psiMap_fixedPoint {θ : ℝ} {a b c d : ℕ} (hb : b ≠ 0)
    (h₂ l₂ : ℝ) :
    SolvesReducedTwoStateSystem θ a b c d h₂ l₂ ↔
      psiMap θ a b c d h₂ = h₂ ∧ l₂ = phiMap θ a b c d h₂ := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  constructor
  · rintro ⟨hh, hl⟩
    have hfl : sosOneDimMap θ l₂ = (1 / (b : ℝ)) * (h₂ - (a : ℝ) * sosOneDimMap θ h₂) := by
      field_simp [hb_ne]
      linarith
    have hl_eq : l₂ = phiMap θ a b c d h₂ := by
      rw [hl, hfl, phiMap_def]
      field_simp [hb_ne]
      ring
    refine ⟨?_, hl_eq⟩
    rw [psiMap_def, ← hl_eq, ← hh]
  · rintro ⟨hfix, rfl⟩
    have hh : h₂ = (a : ℝ) * sosOneDimMap θ h₂ +
        (b : ℝ) * sosOneDimMap θ (phiMap θ a b c d h₂) := by
      rw [← psiMap_def, hfix]
    refine ⟨hh, ?_⟩
    have h1 : (b : ℝ) * phiMap θ a b c d h₂ =
        (b : ℝ) * ((c : ℝ) * sosOneDimMap θ h₂ +
          (d : ℝ) * sosOneDimMap θ (phiMap θ a b c d h₂)) := by
      calc
        (b : ℝ) * phiMap θ a b c d h₂ =
            ((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ h₂ + (d : ℝ) * h₂ := by
          rw [phiMap_def]
          field_simp [hb_ne]
        _ = ((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ h₂ +
              (d : ℝ) * ((a : ℝ) * sosOneDimMap θ h₂ +
                (b : ℝ) * sosOneDimMap θ (phiMap θ a b c d h₂)) := by
          rw [← hh]
        _ = (b : ℝ) * ((c : ℝ) * sosOneDimMap θ h₂ +
              (d : ℝ) * sosOneDimMap θ (phiMap θ a b c d h₂)) := by
          ring
    exact mul_left_cancel₀ hb_ne h1

/-- Derivative of $\varphi(h_2)$ with respect to $h_2$:
$$\varphi'(h_2) = \frac{1}{b}\big((bc - ad)f'(h_2, \theta) + d\big).$$ -/
noncomputable def phiDeriv (θ : ℝ) (a b c d : ℕ) (h₂ : ℝ) : ℝ :=
  (1 / (b : ℝ)) * (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimDeriv θ h₂ + (d : ℝ))

/-- Derivative of $\psi(h_2)$ from `Abraev_B.U.tex` line 259:
$$\psi'(h_2) = a f'(h_2, \theta) + \big((bc - ad)f'(h_2, \theta) + d\big)
f'(\varphi(h_2), \theta).$$ -/
noncomputable def psiDeriv (θ : ℝ) (a b c d : ℕ) (h₂ : ℝ) : ℝ :=
  (a : ℝ) * sosOneDimDeriv θ h₂ +
    (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimDeriv θ h₂ + (d : ℝ)) *
      sosOneDimDeriv θ (phiMap θ a b c d h₂)

theorem psiDeriv_def (θ : ℝ) (a b c d : ℕ) (h₂ : ℝ) :
    psiDeriv θ a b c d h₂ =
      (a : ℝ) * sosOneDimDeriv θ h₂ +
        (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimDeriv θ h₂ + (d : ℝ)) *
          sosOneDimDeriv θ (phiMap θ a b c d h₂) := rfl

theorem hasDerivAt_phiMap {θ : ℝ} (hθ : 0 < θ) (a b c d : ℕ) (h₂ : ℝ) :
    HasDerivAt (phiMap θ a b c d) (phiDeriv θ a b c d h₂) h₂ := by
  have h1 : HasDerivAt
      (fun x ↦ ((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ x + (d : ℝ) * x)
      (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimDeriv θ h₂ + (d : ℝ) * 1) h₂ :=
    ((hasDerivAt_sosOneDimMap hθ h₂).const_mul _).add ((hasDerivAt_id h₂).const_mul (d : ℝ))
  convert h1.const_mul (1 / (b : ℝ)) using 1
  · ext x
    rfl
  · unfold phiDeriv
    ring

theorem hasDerivAt_psiMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hb : b ≠ 0) (h₂ : ℝ) :
    HasDerivAt (psiMap θ a b c d) (psiDeriv θ a b c d h₂) h₂ := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h1 : HasDerivAt (fun x ↦ (a : ℝ) * sosOneDimMap θ x) ((a : ℝ) * sosOneDimDeriv θ h₂) h₂ :=
    (hasDerivAt_sosOneDimMap hθ h₂).const_mul (a : ℝ)
  have hcomp : HasDerivAt (fun x ↦ sosOneDimMap θ (phiMap θ a b c d x))
      (sosOneDimDeriv θ (phiMap θ a b c d h₂) * phiDeriv θ a b c d h₂) h₂ :=
    (hasDerivAt_sosOneDimMap hθ (phiMap θ a b c d h₂)).comp h₂ (hasDerivAt_phiMap hθ a b c d h₂)
  have h2 := h1.add (hcomp.const_mul (b : ℝ))
  convert h2 using 1
  · ext x
    rfl
  · unfold psiDeriv phiDeriv
    field_simp [hb_ne]

theorem differentiable_psiMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hb : b ≠ 0) :
    Differentiable ℝ (psiMap θ a b c d) :=
  fun x ↦ (hasDerivAt_psiMap hθ hb x).differentiableAt

theorem continuous_psiMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hb : b ≠ 0) :
    Continuous (psiMap θ a b c d) :=
  (differentiable_psiMap hθ hb).continuous

theorem deriv_psiMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hb : b ≠ 0) (h₂ : ℝ) :
    deriv (psiMap θ a b c d) h₂ = psiDeriv θ a b c d h₂ :=
  (hasDerivAt_psiMap hθ hb h₂).deriv

/-- Uniform bound $|\psi(h_2)| \le (a + b) M(\theta)$ on $\mathbb{R}$ (`Abraev_B.U.tex`
line 252). -/
noncomputable def psiUniformBound (θ : ℝ) (a b : ℕ) : ℝ :=
  ((a : ℝ) + (b : ℝ)) * (max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1)

theorem psiUniformBound_nonneg {θ : ℝ} (a b : ℕ) :
    0 ≤ psiUniformBound θ a b := by
  have hm : 0 ≤ max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1 := by
    linarith [le_max_left |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)|,
      abs_nonneg (Real.log (2 * θ / (θ ^ 2 + 1)))]
  dsimp only [psiUniformBound]
  positivity

theorem abs_psiMap_le {θ : ℝ} (hθ : 0 < θ) (a b c d : ℕ) (h₂ : ℝ) :
    |psiMap θ a b c d h₂| ≤ psiUniformBound θ a b := by
  dsimp only [psiMap, psiUniformBound]
  have h1 := abs_sosOneDimMap_le hθ h₂
  have h2 := abs_sosOneDimMap_le hθ (phiMap θ a b c d h₂)
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  calc
    |(a : ℝ) * sosOneDimMap θ h₂ + (b : ℝ) * sosOneDimMap θ (phiMap θ a b c d h₂)| ≤
        |(a : ℝ) * sosOneDimMap θ h₂| + |(b : ℝ) * sosOneDimMap θ (phiMap θ a b c d h₂)| :=
      abs_add_le _ _
    _ = (a : ℝ) * |sosOneDimMap θ h₂| + (b : ℝ) * |sosOneDimMap θ (phiMap θ a b c d h₂)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ (a : ℝ) * (max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1) +
          (b : ℝ) * (max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1) := by
      gcongr
    _ = ((a : ℝ) + (b : ℝ)) *
          (max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1) := by ring

/-- Existence of at least one fixed point $h_2^* \in \mathbb{R}$ of $\psi$ (`Abraev_B.U.tex`
line 252). -/
theorem exists_fixedPoint_psiMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hb : b ≠ 0) :
    ∃ h₂ : ℝ, psiMap θ a b c d h₂ = h₂ := by
  let R := psiUniformBound θ a b
  have hR : 0 ≤ R := psiUniformBound_nonneg a b
  have hle : -R ≤ R := by linarith
  have hcont : ContinuousOn (fun x ↦ psiMap θ a b c d x - x) (Set.Icc (-R) R) :=
    ((continuous_psiMap hθ hb).sub continuous_id).continuousOn
  have h_left : (0 : ℝ) ≤ psiMap θ a b c d (-R) - (-R) := by
    have := (abs_le.mp (abs_psiMap_le hθ a b c d (-R))).1
    linarith
  have h_right : psiMap θ a b c d R - R ≤ 0 := by
    have := (abs_le.mp (abs_psiMap_le hθ a b c d R)).2
    linarith
  obtain ⟨h₂, _, hh₂⟩ :=
    intermediate_value_Icc' hle hcont (⟨h_right, h_left⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  exact ⟨h₂, sub_eq_zero.mp hh₂⟩

end EquationSeven

/-! ### Theorem 1 (`\label{TH1}`) and Remark 1 -/

section TheoremOne

/-- General fixed-point multiplicity lemma: any continuous bounded function $g : \mathbb{R} \to
\mathbb{R}$ having a fixed point $x^*$ with $g'(x^*) > 1$ admits at least two additional fixed
points $x^{(2)} < x^* < x^{(1)}$. -/
theorem exists_three_fixedPoints_of_deriv_gt_one {g : ℝ → ℝ} (hcont : Continuous g)
    {R : ℝ} (hbound : ∀ x : ℝ, |g x| ≤ R)
    {x₀ : ℝ} (hfix : g x₀ = x₀) {d₀ : ℝ} (hderiv : HasDerivAt g d₀ x₀) (hd₀ : 1 < d₀) :
    ∃ x₁ x₂ : ℝ, x₂ < x₀ ∧ x₀ < x₁ ∧ g x₁ = x₁ ∧ g x₂ = x₂ := by
  have hslope : Tendsto (slope g x₀) (𝓝[≠] x₀) (𝓝 d₀) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hev : ∀ᶠ x in 𝓝[≠] x₀, 1 < slope g x₀ x :=
    hslope.eventually (lt_mem_nhds hd₀)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  simp only [slope_def_field] at hball
  have hhalf_pos : 0 < ε / 2 := half_pos hε
  have hhalf_lt : ε / 2 < ε := half_lt_self hε
  -- Right branch: x_r = x₀ + ε / 2 > x₀ has g(x_r) > x_r
  let xr := x₀ + ε / 2
  have hxr_gt : x₀ < xr := by dsimp [xr]; linarith
  have hxr_ne : xr ≠ x₀ := ne_of_gt hxr_gt
  have hxr_dist : dist xr x₀ < ε := by
    rw [Real.dist_eq]
    have : xr - x₀ = ε / 2 := by dsimp [xr]; ring
    rw [this, abs_of_pos hhalf_pos]
    exact hhalf_lt
  have hxr_slope := hball hxr_dist hxr_ne
  rw [hfix, lt_div_iff₀ (sub_pos.mpr hxr_gt)] at hxr_slope
  have hg_xr : xr < g xr := by linarith
  -- Left branch: x_l = x₀ - ε / 2 < x₀ has g(x_l) < x_l
  let xl := x₀ - ε / 2
  have hxl_lt : xl < x₀ := by dsimp [xl]; linarith
  have hxl_ne : xl ≠ x₀ := ne_of_lt hxl_lt
  have hxl_dist : dist xl x₀ < ε := by
    rw [Real.dist_eq]
    have : xl - x₀ = -(ε / 2) := by dsimp [xl]; ring
    rw [this, abs_neg, abs_of_pos hhalf_pos]
    exact hhalf_lt
  have hxl_slope := hball hxl_dist hxl_ne
  rw [hfix, lt_div_iff_of_neg (sub_neg.mpr hxl_lt)] at hxl_slope
  have hg_xl : g xl < xl := by linarith
  -- Apply IVT on [xr, max R xr] and [min (-R) xl, xl]
  have hcont_diff : Continuous (fun x ↦ g x - x) := hcont.sub continuous_id
  let R₁ := max R xr
  have hxr_le_R₁ : xr ≤ R₁ := le_max_right R xr
  have hR₁_le : g R₁ - R₁ ≤ 0 := by
    have := (abs_le.mp (hbound R₁)).2
    have := le_max_left R xr
    linarith
  have hxr_ge : (0 : ℝ) ≤ g xr - xr := by linarith
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc' hxr_le_R₁
    hcont_diff.continuousOn (⟨hR₁_le, hxr_ge⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  let R₂ := min (-R) xl
  have hR₂_le_xl : R₂ ≤ xl := min_le_right (-R) xl
  have hR₂_ge : (0 : ℝ) ≤ g R₂ - R₂ := by
    have := (abs_le.mp (hbound R₂)).1
    have := min_le_left (-R) xl
    linarith
  have hxl_le : g xl - xl ≤ 0 := by linarith
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc' hR₂_le_xl
    hcont_diff.continuousOn (⟨hxl_le, hR₂_ge⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  refine ⟨x₁, x₂, lt_of_le_of_lt hx₂_mem.2 hxl_lt, lt_of_lt_of_le hxr_gt hx₁_mem.1,
    sub_eq_zero.mp hx₁_eq, sub_eq_zero.mp hx₂_eq⟩

/-- **Theorem 1 (`\label{TH1}`, fixed-point multiplicity)**: for $b \ne 0$, if $h_2^*$ is a fixed
point of $\psi$ satisfying $\psi'(h_2^*) > 1$, then $\psi$ admits at least three distinct fixed
points $h_2^{(2)} < h_2^* < h_2^{(1)}$, yielding at least three distinct solutions of System (6). -/
theorem exists_three_fixedPoints_psiMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hb : b ≠ 0)
    {h₂_star : ℝ} (hfix : psiMap θ a b c d h₂_star = h₂_star)
    (hderiv : 1 < psiDeriv θ a b c d h₂_star) :
    ∃ h₂₁ h₂₂ : ℝ, h₂₂ < h₂_star ∧ h₂_star < h₂₁ ∧
      psiMap θ a b c d h₂₁ = h₂₁ ∧ psiMap θ a b c d h₂₂ = h₂₂ :=
  exists_three_fixedPoints_of_deriv_gt_one (continuous_psiMap hθ hb)
    (abs_psiMap_le hθ a b c d) hfix (hasDerivAt_psiMap hθ hb h₂_star) hderiv

/-- On any $(k + 1)$-regular Cayley tree ($k \ge 1$) with $a + b = k$, $c + d = k$, $b \ge 1$,
and $c \ge 1$, the two-valued tree labeling with `rootIsH = true` attains both `true` ($\bar{h}$)
and `false` ($\bar{l}$) on $V \setminus \{x^0\}$. -/
theorem exists_non_root_both_labels {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {k : ℕ} (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree (k + 1)) (root : V)
    {a b c d : ℕ} (hab : a + b = k) (hcd : c + d = k) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∃ xH : V, xH ≠ root ∧ twoValuedTreeLabel hG root a c true xH = true) ∧
      (∃ xL : V, xL ≠ root ∧ twoValuedTreeLabel hG root a c true xL = false) := by
  classical
  have hroot_card : (hG.childrenFinset root root).card = k + 1 :=
    hG.card_childrenFinset_root hreg root
  have hroot_nonempty : (hG.childrenFinset root root).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hroot_nonempty
  have hu_ne : u ≠ root := ((hG.mem_childrenFinset_iff).mp hu).ne_root
  by_cases ha : a = 0
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
    have hu_lbl : twoValuedTreeLabel hG root a c true u = false := by
      rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hu]
      simp [twoValuedTreeLabel_root, ha]
    have hcard_true :
        ((hG.childrenFinset root u).filter
          (fun y ↦ twoValuedTreeLabel hG root a c true y = true)).card = c := by
      rw [card_childrenFinset_filter_twoValuedTreeLabel hG root hreg hab hcd true hu_ne, hu_lbl]
      simp
    have hnonempty_true :
        ((hG.childrenFinset root u).filter
          (fun y ↦ twoValuedTreeLabel hG root a c true y = true)).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [hcard_true]
      exact hc_pos
    obtain ⟨xH, hxH_mem⟩ := hnonempty_true
    rcases Finset.mem_filter.mp hxH_mem with ⟨hxH_child, hxH_lbl⟩
    exact ⟨⟨xH, ((hG.mem_childrenFinset_iff).mp hxH_child).ne_root, hxH_lbl⟩,
      ⟨u, hu_ne, hu_lbl⟩⟩
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    let e := (hG.childrenFinset root root).equivFin
    have ha_le : a ≤ (hG.childrenFinset root root).card := by omega
    let xH := (e.symm (Fin.castLE ha_le ⟨0, ha_pos⟩)).1
    have hxH_child : xH ∈ hG.childrenFinset root root :=
      (e.symm (Fin.castLE ha_le ⟨0, ha_pos⟩)).2
    have hxH_ne : xH ≠ root := ((hG.mem_childrenFinset_iff).mp hxH_child).ne_root
    have hxH_lbl : twoValuedTreeLabel hG root a c true xH = true := by
      rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hxH_child]
      dsimp only [xH]
      simp only [e, twoValuedTreeLabel_root, ↓reduceIte, Subtype.coe_eta, Equiv.apply_symm_apply,
        Fin.val_castLE, decide_eq_true_eq]
      exact ha_pos
    have hcard_false :
        ((hG.childrenFinset root xH).filter
          (fun y ↦ !(twoValuedTreeLabel hG root a c true y = true))).card = b := by
      rw [card_childrenFinset_filter_not_twoValuedTreeLabel hG root hreg hab hcd true hxH_ne,
        hxH_lbl]
      simp
    have hnonempty_false :
        ((hG.childrenFinset root xH).filter
          (fun y ↦ !(twoValuedTreeLabel hG root a c true y = true))).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [hcard_false]
      exact hb_pos
    obtain ⟨xL, hxL_mem⟩ := hnonempty_false
    rcases Finset.mem_filter.mp hxL_mem with ⟨hxL_child, hxL_lbl⟩
    have hxL_false : twoValuedTreeLabel hG root a c true xL = false := by
      cases hlbl : twoValuedTreeLabel hG root a c true xL
      · rfl
      · simp [hlbl] at hxL_lbl
    exact ⟨⟨xH, hxH_ne, hxH_lbl⟩,
      ⟨xL, ((hG.mem_childrenFinset_iff).mp hxL_child).ne_root, hxL_false⟩⟩

/-- **Theorem 1 (`\label{TH1}`)**: on a $(k + 1)$-regular Cayley tree ($k \ge 1$) with
$a + b = k$, $c + d = k$, and $b \ne 0$, if $h_2^*$ is a fixed point of $\psi$ with
$\psi'(h_2^*) > 1$, then the three-state SOS model admits at least three pairwise distinct
splitting Gibbs measures $\mu_1, \mu_2, \mu_3$ corresponding to $(h_2^*, \varphi(h_2^*))$,
$(h_2^{(1)}, \varphi(h_2^{(1)}))$, and $(h_2^{(2)}, \varphi(h_2^{(2)}))$. -/
theorem theorem1_three_splittingGibbsMeasures {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {k : ℕ} (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree (k + 1)) (root : V)
    (J β : ℝ) {a b c d : ℕ} (hab : a + b = k) (hcd : c + d = k) (hb : b ≠ 0)
    {h₂_star : ℝ} (hfix : psiMap (Real.exp (J * β)) a b c d h₂_star = h₂_star)
    (hderiv : 1 < psiDeriv (Real.exp (J * β)) a b c d h₂_star) :
    ∃ (h₁ h₂ h₃ : V → SpinState 2 → ℝ) (μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig V 2)),
      IsSplittingGibbsMeasure hG 2 root J β h₁ μ₁ ∧
      IsSplittingGibbsMeasure hG 2 root J β h₂ μ₂ ∧
      IsSplittingGibbsMeasure hG 2 root J β h₃ μ₃ ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  classical
  let θ := Real.exp (J * β)
  have hθ : 0 < θ := Real.exp_pos (J * β)
  obtain ⟨h₂₁, h₂₂, hh₂_lt, hh₁_gt, hfix₁, hfix₂⟩ :=
    exists_three_fixedPoints_psiMap hθ hb hfix hderiv
  let mkField : ℝ → V → SpinState 2 → ℝ := fun x ↦
    twoValuedTreeField hG root θ a c true
      (fun i : Fin 2 ↦ if i = 0 then 0 else x)
      (fun i : Fin 2 ↦ if i = 0 then 0 else phiMap θ a b c d x)
  have hsat : ∀ x : ℝ, psiMap θ a b c d x = x → SatisfiesBoundaryEq hG 2 root θ (mkField x) := by
    intro x hx
    have hred : SolvesReducedTwoStateSystem θ a b c d x (phiMap θ a b c d x) :=
      (solvesReducedTwoStateSystem_iff_psiMap_fixedPoint hb x (phiMap θ a b c d x)).mpr ⟨hx, rfl⟩
    have hsys := (solvesTwoStateSystem_invariantSubspaceI_iff θ a b c d x (phiMap θ a b c d x)).mpr
      hred
    exact twoValuedTreeField_satisfiesBoundaryEq hG root hreg hab hcd true hsys
  have hinj_field : ∀ {x y : ℝ},
      SatisfiesBoundaryEq hG 2 root θ (mkField x) →
      SatisfiesBoundaryEq hG 2 root θ (mkField y) →
      splittingGibbsMeasure hG 2 root J β (mkField x) =
        splittingGibbsMeasure hG 2 root J β (mkField y) →
      x = y := by
    intro x y hsx hsy hμ
    have hfeq := splittingGibbsMeasure_injective hG 2 root J β hsx hsy
      (twoValuedTreeField_last hG root θ a c true _ _)
      (twoValuedTreeField_last hG root θ a c true _ _) hμ
    have hroot_card : (hG.childrenFinset root root).card = k + 1 :=
      hG.card_childrenFinset_root hreg root
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · have hbk : b = k := by omega
        have hdk : d = k := by omega
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (hG.childrenFinset root root).card)
        have hu_ne : u ≠ root := ((hG.mem_childrenFinset_iff).mp hu).ne_root
        have hu_lbl : twoValuedTreeLabel hG root a c true u = false := by
          rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hu]
          simp [twoValuedTreeLabel_root, ha]
        have hval := congrFun (congrArg reducedField (congrFun hfeq u)) 1
        dsimp only [mkField] at hval
        rw [twoValuedTreeField_of_ne_root hG root _ _ _ _ _ _ hu_ne,
          twoValuedTreeField_of_ne_root hG root _ _ _ _ _ _ hu_ne] at hval
        simp only [hu_lbl, Bool.false_eq_true, ↓reduceIte, reducedField_twoStateFieldExt,
          one_ne_zero] at hval
        subst ha hc hbk hdk
        simp only [phiMap_def, Nat.cast_zero, mul_zero, zero_mul, sub_self, zero_add] at hval
        field_simp [hk_ne] at hval
        exact hval
      · obtain ⟨⟨xH, hxH_ne, hxH_lbl⟩, _⟩ :=
          exists_non_root_both_labels hG hk hreg root hab hcd hb hc
        have hval := congrFun (congrArg reducedField (congrFun hfeq xH)) 1
        dsimp only [mkField] at hval
        rw [twoValuedTreeField_of_ne_root hG root _ _ _ _ _ _ hxH_ne,
          twoValuedTreeField_of_ne_root hG root _ _ _ _ _ _ hxH_ne] at hval
        simp only [hxH_lbl, ↓reduceIte, reducedField_twoStateFieldExt, one_ne_zero] at hval
        exact hval
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      let e := (hG.childrenFinset root root).equivFin
      have ha_le : a ≤ (hG.childrenFinset root root).card := by omega
      let xH := (e.symm (Fin.castLE ha_le ⟨0, ha_pos⟩)).1
      have hxH_child : xH ∈ hG.childrenFinset root root :=
        (e.symm (Fin.castLE ha_le ⟨0, ha_pos⟩)).2
      have hxH_ne : xH ≠ root := ((hG.mem_childrenFinset_iff).mp hxH_child).ne_root
      have hxH_lbl : twoValuedTreeLabel hG root a c true xH = true := by
        rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hxH_child]
        dsimp only [xH]
        simp only [e, twoValuedTreeLabel_root, ↓reduceIte, Subtype.coe_eta, Equiv.apply_symm_apply,
          Fin.val_castLE, decide_eq_true_eq]
        exact ha_pos
      have hval := congrFun (congrArg reducedField (congrFun hfeq xH)) 1
      dsimp only [mkField] at hval
      rw [twoValuedTreeField_of_ne_root hG root _ _ _ _ _ _ hxH_ne,
        twoValuedTreeField_of_ne_root hG root _ _ _ _ _ _ hxH_ne] at hval
      simp only [hxH_lbl, ↓reduceIte, reducedField_twoStateFieldExt, one_ne_zero] at hval
      exact hval
  have hsat₀ := hsat h₂_star hfix
  have hsat₁ := hsat h₂₁ hfix₁
  have hsat₂ := hsat h₂₂ hfix₂
  refine ⟨mkField h₂_star, mkField h₂₁, mkField h₂₂,
    splittingGibbsMeasure hG 2 root J β (mkField h₂_star),
    splittingGibbsMeasure hG 2 root J β (mkField h₂₁),
    splittingGibbsMeasure hG 2 root J β (mkField h₂₂),
    isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField h₂_star) hsat₀,
    isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField h₂₁) hsat₁,
    isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField h₂₂) hsat₂,
    fun hμ ↦ ne_of_lt hh₁_gt (hinj_field hsat₀ hsat₁ hμ),
    fun hμ ↦ ne_of_gt hh₂_lt (hinj_field hsat₀ hsat₂ hμ),
    fun hμ ↦ ne_of_gt (lt_trans hh₂_lt hh₁_gt) (hinj_field hsat₁ hsat₂ hμ)⟩

/-! ### Remark 1 (`\label{TH1}`): Dual Elimination with Respect to $l_2$ for $c \ne 0$ -/

/-- Dual elimination map $\tilde{\varphi}(l_2) := \frac{1}{c}\big((bc - ad)f(l_2, \theta) +
a l_2\big)$ for $c \ne 0$ (`Remark 1`, `Abraev_B.U.tex` lines 263–265). -/
noncomputable def phiDualMap (θ : ℝ) (a b c d : ℕ) (l₂ : ℝ) : ℝ :=
  (1 / (c : ℝ)) * (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ l₂ +
    (a : ℝ) * l₂)

/-- Dual fixed-point map $\tilde{\psi}(l_2) := c f(\tilde{\varphi}(l_2), \theta) + d f(l_2, \theta)$
for $c \ne 0$. -/
noncomputable def psiDualMap (θ : ℝ) (a b c d : ℕ) (l₂ : ℝ) : ℝ :=
  (c : ℝ) * sosOneDimMap θ (phiDualMap θ a b c d l₂) + (d : ℝ) * sosOneDimMap θ l₂

/-- Derivative of $\tilde{\varphi}(l_2)$ with respect to $l_2$:
$$\tilde{\varphi}'(l_2) = \frac{1}{c}\big((bc - ad)f'(l_2, \theta) + a\big).$$ -/
noncomputable def phiDualDeriv (θ : ℝ) (a b c d : ℕ) (l₂ : ℝ) : ℝ :=
  (1 / (c : ℝ)) *
    (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimDeriv θ l₂ + (a : ℝ))

/-- Derivative of $\tilde{\psi}(l_2)$ with respect to $l_2$ (`Remark 1`, `Abraev_B.U.tex` lines
263–265):
$$\tilde{\psi}'(l_2) = \big((bc - ad)f'(l_2, \theta) + a\big)f'(\tilde{\varphi}(l_2), \theta) +
d f'(l_2, \theta).$$ -/
noncomputable def psiDualDeriv (θ : ℝ) (a b c d : ℕ) (l₂ : ℝ) : ℝ :=
  (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimDeriv θ l₂ + (a : ℝ)) *
      sosOneDimDeriv θ (phiDualMap θ a b c d l₂) +
    (d : ℝ) * sosOneDimDeriv θ l₂

theorem psiDualDeriv_def (θ : ℝ) (a b c d : ℕ) (l₂ : ℝ) :
    psiDualDeriv θ a b c d l₂ =
      (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimDeriv θ l₂ + (a : ℝ)) *
          sosOneDimDeriv θ (phiDualMap θ a b c d l₂) +
        (d : ℝ) * sosOneDimDeriv θ l₂ := rfl

theorem hasDerivAt_phiDualMap {θ : ℝ} (hθ : 0 < θ) (a b c d : ℕ) (l₂ : ℝ) :
    HasDerivAt (phiDualMap θ a b c d) (phiDualDeriv θ a b c d l₂) l₂ := by
  have h1 : HasDerivAt
      (fun x ↦ ((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ x + (a : ℝ) * x)
      (((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimDeriv θ l₂ + (a : ℝ) * 1) l₂ :=
    ((hasDerivAt_sosOneDimMap hθ l₂).const_mul _).add ((hasDerivAt_id l₂).const_mul (a : ℝ))
  convert h1.const_mul (1 / (c : ℝ)) using 1
  · ext x
    rfl
  · dsimp only [phiDualDeriv]
    ring

theorem hasDerivAt_psiDualMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hc : c ≠ 0) (l₂ : ℝ) :
    HasDerivAt (psiDualMap θ a b c d) (psiDualDeriv θ a b c d l₂) l₂ := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hcomp : HasDerivAt (fun x ↦ sosOneDimMap θ (phiDualMap θ a b c d x))
      (sosOneDimDeriv θ (phiDualMap θ a b c d l₂) * phiDualDeriv θ a b c d l₂) l₂ :=
    (hasDerivAt_sosOneDimMap hθ (phiDualMap θ a b c d l₂)).comp l₂
      (hasDerivAt_phiDualMap hθ a b c d l₂)
  have h1 := (hcomp.const_mul (c : ℝ)).add ((hasDerivAt_sosOneDimMap hθ l₂).const_mul (d : ℝ))
  convert h1 using 1
  · ext x
    rfl
  · dsimp only [psiDualDeriv, phiDualDeriv]
    field_simp [hc_ne]

theorem differentiable_psiDualMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hc : c ≠ 0) :
    Differentiable ℝ (psiDualMap θ a b c d) :=
  fun x ↦ (hasDerivAt_psiDualMap hθ hc x).differentiableAt

theorem continuous_psiDualMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hc : c ≠ 0) :
    Continuous (psiDualMap θ a b c d) :=
  (differentiable_psiDualMap hθ hc).continuous

theorem deriv_psiDualMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hc : c ≠ 0) (l₂ : ℝ) :
    deriv (psiDualMap θ a b c d) l₂ = psiDualDeriv θ a b c d l₂ :=
  (hasDerivAt_psiDualMap hθ hc l₂).deriv

theorem abs_psiDualMap_le {θ : ℝ} (hθ : 0 < θ) (a b c d : ℕ) (l₂ : ℝ) :
    |psiDualMap θ a b c d l₂| ≤ psiUniformBound θ c d := by
  dsimp only [psiDualMap, psiUniformBound]
  have h1 := abs_sosOneDimMap_le hθ (phiDualMap θ a b c d l₂)
  have h2 := abs_sosOneDimMap_le hθ l₂
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc
    |(c : ℝ) * sosOneDimMap θ (phiDualMap θ a b c d l₂) + (d : ℝ) * sosOneDimMap θ l₂| ≤
        |(c : ℝ) * sosOneDimMap θ (phiDualMap θ a b c d l₂)| + |(d : ℝ) * sosOneDimMap θ l₂| :=
      abs_add_le _ _
    _ = (c : ℝ) * |sosOneDimMap θ (phiDualMap θ a b c d l₂)| +
          (d : ℝ) * |sosOneDimMap θ l₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hd0]
    _ ≤ (c : ℝ) * (max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1) +
          (d : ℝ) * (max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1) := by
      gcongr
    _ = ((c : ℝ) + (d : ℝ)) *
          (max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1) := by ring

/-- Existence of at least one fixed point $l_2^* \in \mathbb{R}$ of $\tilde{\psi}$ for $c \ne 0$
(`Remark 1`, `Abraev_B.U.tex` lines 263–265). -/
theorem exists_fixedPoint_psiDualMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hc : c ≠ 0) :
    ∃ l₂ : ℝ, psiDualMap θ a b c d l₂ = l₂ := by
  let R := psiUniformBound θ c d
  have hR : 0 ≤ R := psiUniformBound_nonneg c d
  have hle : -R ≤ R := by linarith
  have hcont : ContinuousOn (fun x ↦ psiDualMap θ a b c d x - x) (Set.Icc (-R) R) :=
    ((continuous_psiDualMap hθ hc).sub continuous_id).continuousOn
  have h_left : (0 : ℝ) ≤ psiDualMap θ a b c d (-R) - (-R) := by
    have := (abs_le.mp (abs_psiDualMap_le hθ a b c d (-R))).1
    linarith
  have h_right : psiDualMap θ a b c d R - R ≤ 0 := by
    have := (abs_le.mp (abs_psiDualMap_le hθ a b c d R)).2
    linarith
  obtain ⟨l₂, _, hl₂⟩ :=
    intermediate_value_Icc' hle hcont (⟨h_right, h_left⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  exact ⟨l₂, sub_eq_zero.mp hl₂⟩

theorem solvesReducedTwoStateSystem_iff_psiDualMap_fixedPoint {θ : ℝ} {a b c d : ℕ} (hc : c ≠ 0)
    (h₂ l₂ : ℝ) :
    SolvesReducedTwoStateSystem θ a b c d h₂ l₂ ↔
      psiDualMap θ a b c d l₂ = l₂ ∧ h₂ = phiDualMap θ a b c d l₂ := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  constructor
  · rintro ⟨hh, hl⟩
    have hfh : sosOneDimMap θ h₂ = (1 / (c : ℝ)) * (l₂ - (d : ℝ) * sosOneDimMap θ l₂) := by
      field_simp [hc_ne]
      linarith
    have hh_eq : h₂ = phiDualMap θ a b c d l₂ := by
      rw [hh, hfh, phiDualMap]
      field_simp [hc_ne]
      ring
    refine ⟨?_, hh_eq⟩
    rw [psiDualMap, ← hh_eq, ← hl]
  · rintro ⟨hfix, rfl⟩
    have hl : l₂ = (c : ℝ) * sosOneDimMap θ (phiDualMap θ a b c d l₂) +
        (d : ℝ) * sosOneDimMap θ l₂ := by
      rw [← psiDualMap, hfix]
    refine ⟨?_, hl⟩
    have h1 : (c : ℝ) * phiDualMap θ a b c d l₂ =
        (c : ℝ) * ((a : ℝ) * sosOneDimMap θ (phiDualMap θ a b c d l₂) +
          (b : ℝ) * sosOneDimMap θ l₂) := by
      calc
        (c : ℝ) * phiDualMap θ a b c d l₂ =
            ((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ l₂ + (a : ℝ) * l₂ := by
          rw [phiDualMap]
          field_simp [hc_ne]
        _ = ((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * sosOneDimMap θ l₂ +
              (a : ℝ) * ((c : ℝ) * sosOneDimMap θ (phiDualMap θ a b c d l₂) +
                (d : ℝ) * sosOneDimMap θ l₂) := by
          rw [← hl]
        _ = (c : ℝ) * ((a : ℝ) * sosOneDimMap θ (phiDualMap θ a b c d l₂) +
              (b : ℝ) * sosOneDimMap θ l₂) := by
          ring
    exact mul_left_cancel₀ hc_ne h1

/-- **Remark 1 (`\label{TH1}`)**: when $c \ne 0$, an unstable fixed point $l_2^*$ of
$\tilde{\psi}$ with $\tilde{\psi}'(l_2^*) > 1$ likewise yields at least three distinct solutions
of System (6). -/
theorem theorem1_dual_three_fixedPoints {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hc : c ≠ 0)
    {l₂_star : ℝ} (hfix : psiDualMap θ a b c d l₂_star = l₂_star)
    {d_star : ℝ} (hderiv : HasDerivAt (psiDualMap θ a b c d) d_star l₂_star) (hd : 1 < d_star) :
    ∃ l₂₁ l₂₂ : ℝ, l₂₂ < l₂_star ∧ l₂_star < l₂₁ ∧
      psiDualMap θ a b c d l₂₁ = l₂₁ ∧ psiDualMap θ a b c d l₂₂ = l₂₂ :=
  exists_three_fixedPoints_of_deriv_gt_one (continuous_psiDualMap hθ hc)
    (abs_psiDualMap_le hθ a b c d) hfix hderiv hd

/-- **Remark 1 (`\label{TH1}`, fixed-point multiplicity)**: for $c \ne 0$, if $l_2^*$ is a
fixed point of $\tilde{\psi}$ satisfying $\tilde{\psi}'(l_2^*) > 1$, then $\tilde{\psi}$ admits
at least three distinct fixed points $l_2^{(2)} < l_2^* < l_2^{(1)}$, yielding at least three
distinct solutions of System (6). -/
theorem exists_three_fixedPoints_psiDualMap {θ : ℝ} (hθ : 0 < θ) {a b c d : ℕ} (hc : c ≠ 0)
    {l₂_star : ℝ} (hfix : psiDualMap θ a b c d l₂_star = l₂_star)
    (hderiv : 1 < psiDualDeriv θ a b c d l₂_star) :
    ∃ l₂₁ l₂₂ : ℝ, l₂₂ < l₂_star ∧ l₂_star < l₂₁ ∧
      psiDualMap θ a b c d l₂₁ = l₂₁ ∧ psiDualMap θ a b c d l₂₂ = l₂₂ :=
  theorem1_dual_three_fixedPoints hθ hc hfix (hasDerivAt_psiDualMap hθ hc l₂_star) hderiv

/-- **Remark 1 (`\label{TH1}`, splitting Gibbs measures)**: on a $(k + 1)$-regular Cayley tree
($k \ge 1$) with $a + b = k$, $c + d = k$, and $c \ne 0$, if $l_2^*$ is a fixed point of
$\tilde{\psi}$ with $\tilde{\psi}'(l_2^*) > 1$, then the three-state SOS model admits at least
three pairwise distinct splitting Gibbs measures $\mu_1, \mu_2, \mu_3$ corresponding to
$(\tilde{\varphi}(l_2^*), l_2^*)$, $(\tilde{\varphi}(l_2^{(1)}), l_2^{(1)})$, and
$(\tilde{\varphi}(l_2^{(2)}), l_2^{(2)})$. -/
theorem theorem1_dual_three_splittingGibbsMeasures {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) {k : ℕ} (hk : 1 ≤ k)
    (hreg : G.IsRegularOfDegree (k + 1)) (root : V) (J β : ℝ)
    {a b c d : ℕ} (hab : a + b = k) (hcd : c + d = k) (hc : c ≠ 0)
    {l₂_star : ℝ} (hfix : psiDualMap (Real.exp (J * β)) a b c d l₂_star = l₂_star)
    (hderiv : 1 < psiDualDeriv (Real.exp (J * β)) a b c d l₂_star) :
    ∃ (h₁ h₂ h₃ : V → SpinState 2 → ℝ) (μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig V 2)),
      IsSplittingGibbsMeasure hG 2 root J β h₁ μ₁ ∧
      IsSplittingGibbsMeasure hG 2 root J β h₂ μ₂ ∧
      IsSplittingGibbsMeasure hG 2 root J β h₃ μ₃ ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  classical
  let θ := Real.exp (J * β)
  have hθ : 0 < θ := Real.exp_pos (J * β)
  obtain ⟨l₂₁, l₂₂, hl₂_lt, hl₁_gt, hfix₁, hfix₂⟩ :=
    exists_three_fixedPoints_psiDualMap hθ hc hfix hderiv
  let mkField : ℝ → V → SpinState 2 → ℝ := fun x ↦
    twoValuedTreeField hG root θ a c false
      (fun i : Fin 2 ↦ if i = 0 then 0 else phiDualMap θ a b c d x)
      (fun i : Fin 2 ↦ if i = 0 then 0 else x)
  have hsat : ∀ x : ℝ, psiDualMap θ a b c d x = x →
      SatisfiesBoundaryEq hG 2 root θ (mkField x) := by
    intro x hx
    have hred : SolvesReducedTwoStateSystem θ a b c d (phiDualMap θ a b c d x) x :=
      (solvesReducedTwoStateSystem_iff_psiDualMap_fixedPoint hc (phiDualMap θ a b c d x) x).mpr
        ⟨hx, rfl⟩
    have hsys :=
      (solvesTwoStateSystem_invariantSubspaceI_iff θ a b c d (phiDualMap θ a b c d x) x).mpr hred
    exact twoValuedTreeField_satisfiesBoundaryEq hG root hreg hab hcd false hsys
  have hroot_card : (hG.childrenFinset root root).card = k + 1 :=
    hG.card_childrenFinset_root hreg root
  let e := (hG.childrenFinset root root).equivFin
  let xH := (e.symm ⟨0, lt_trans hk (by omega)⟩).1
  have hxH_child : xH ∈ hG.childrenFinset root root := (e.symm ⟨0, lt_trans hk (by omega)⟩).2
  have hxH_ne : xH ≠ root := ((hG.mem_childrenFinset_iff).mp hxH_child).ne_root
  have hxH_lbl : twoValuedTreeLabel hG root a c false xH = true := by
    rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hxH_child]
    dsimp only [xH]
    simp only [e, twoValuedTreeLabel_root, Bool.false_eq_true, ↓reduceIte, Subtype.coe_eta,
      Equiv.apply_symm_apply, decide_eq_true_eq]
    exact Nat.pos_of_ne_zero hc
  let xL := (e.symm ⟨k, by omega⟩).1
  have hxL_child : xL ∈ hG.childrenFinset root root := (e.symm ⟨k, by omega⟩).2
  have hxL_ne : xL ≠ root := ((hG.mem_childrenFinset_iff).mp hxL_child).ne_root
  have hxL_lbl : twoValuedTreeLabel hG root a c false xL = false := by
    rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hxL_child]
    dsimp only [xL]
    simp only [e, twoValuedTreeLabel_root, Bool.false_eq_true, ↓reduceIte, Subtype.coe_eta,
      Equiv.apply_symm_apply, decide_eq_false_iff_not, not_lt]
    omega
  have hinj_field : ∀ {x y : ℝ},
      SatisfiesBoundaryEq hG 2 root θ (mkField x) →
      SatisfiesBoundaryEq hG 2 root θ (mkField y) →
      splittingGibbsMeasure hG 2 root J β (mkField x) =
        splittingGibbsMeasure hG 2 root J β (mkField y) →
      x = y := by
    intro x y hsx hsy hμ
    have hl_eq := (twoValuedTreeField_sgm_injective hG root J β a c false
      ⟨xH, hxH_ne, hxH_lbl⟩ ⟨xL, hxL_ne, hxL_lbl⟩ hsx hsy hμ).2
    have hval := congrFun hl_eq 1
    simp only [one_ne_zero, ↓reduceIte] at hval
    exact hval
  have hsat₀ := hsat l₂_star hfix
  have hsat₁ := hsat l₂₁ hfix₁
  have hsat₂ := hsat l₂₂ hfix₂
  refine ⟨mkField l₂_star, mkField l₂₁, mkField l₂₂,
    splittingGibbsMeasure hG 2 root J β (mkField l₂_star),
    splittingGibbsMeasure hG 2 root J β (mkField l₂₁),
    splittingGibbsMeasure hG 2 root J β (mkField l₂₂),
    isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₂_star) hsat₀,
    isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₂₁) hsat₁,
    isSplittingGibbsMeasure_splittingGibbsMeasure hG 2 root J β (mkField l₂₂) hsat₂,
    fun hμ ↦ ne_of_lt hl₁_gt (hinj_field hsat₀ hsat₁ hμ),
    fun hμ ↦ ne_of_gt hl₂_lt (hinj_field hsat₀ hsat₂ hμ),
    fun hμ ↦ ne_of_gt (lt_trans hl₂_lt hl₁_gt) (hinj_field hsat₁ hsat₂ hμ)⟩

end TheoremOne

/-! ### Counterexample to $|\psi'(h_2^*)| > 1$ and Joint Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- Genuine SOS-model counterexample showing why Theorem 1 (`\label{TH1}`, `Abraev_B.U.tex`
line 255) requires $\psi'(h_2^*) > 1$ rather than $|\psi'(h_2^*)| > 1$: for $k = 512$,
$(a, b, c, d) = (256, 256, 256, 256)$ ($a + b = c + d = 512$, $b \ne 0$, $c \ne 0$), $J = 1$,
and $\beta = \ln(21/20)$ ($\theta = 21/20 > 1$), $\psi(h_2) = 512 f(h_2, \theta)$ admits a fixed
point $h_2^* \in (\ln(1/8), \ln(3/16))$ satisfying $\psi'(h_2^*) < -1$ (hence
$|\psi'(h_2^*)| > 1$), yet System (6) has the unique solution $(h_2^*, h_2^*)$. -/
theorem theorem1_abs_deriv_counterexample :
    let θ : ℝ := Real.exp (1 * Real.log (21 / 20))
    ∃ h₂_star : ℝ,
      psiMap θ 256 256 256 256 h₂_star = h₂_star ∧
      psiDeriv θ 256 256 256 256 h₂_star < -1 ∧
      1 < |psiDeriv θ 256 256 256 256 h₂_star| ∧
      (∀ h₂ l₂ : ℝ, SolvesReducedTwoStateSystem θ 256 256 256 256 h₂ l₂ ↔
        h₂ = h₂_star ∧ l₂ = h₂_star) := by
  dsimp only
  have hθ_eq : Real.exp (1 * Real.log (21 / 20)) = 21 / 20 := by
    rw [one_mul, Real.exp_log (by norm_num)]
  rw [hθ_eq]
  have hθ₀ : (0 : ℝ) < 21 / 20 := by norm_num
  have hθ₁ : (1 : ℝ) < 21 / 20 := by norm_num
  have hphi : ∀ x : ℝ, phiMap (21 / 20) 256 256 256 256 x = x := fun x ↦ by
    rw [phiMap_def]
    push_cast
    ring
  have hpsi : ∀ x : ℝ, psiMap (21 / 20) 256 256 256 256 x =
      512 * sosOneDimMap (21 / 20) x := fun x ↦ by
    rw [psiMap_def, hphi]
    push_cast
    ring
  have hdpsi : ∀ x : ℝ, psiDeriv (21 / 20) 256 256 256 256 x =
      512 * sosOneDimDeriv (21 / 20) x := fun x ↦ by
    rw [psiDeriv_def, hphi]
    push_cast
    ring
  let x₁ : ℝ := Real.log (1 / 8)
  let x₂ : ℝ := Real.log (3 / 16)
  have hx₁₂ : x₁ ≤ x₂ := Real.log_le_log (by norm_num) (by norm_num)
  have hx₁_lt : x₁ < 512 * sosOneDimMap (21 / 20) x₁ := by
    have hexp₁ : Real.exp x₁ = 1 / 8 := Real.exp_log (by norm_num)
    have hrat₁ : (Real.exp x₁ + 2 * (21 / 20)) /
        ((21 / 20) ^ 2 + (21 / 20) * Real.exp x₁ + 1) = 1780 / 1787 := by
      rw [hexp₁]; norm_num
    have hp1 : (31 / 32 : ℝ) < (1780 / 1787) ^ 8 := by norm_num
    have hp2 : (31 / 40 : ℝ) < ((1780 / 1787) ^ 8) ^ 8 :=
      lt_trans (by norm_num : (31 / 40 : ℝ) < (31 / 32) ^ 8)
        (pow_lt_pow_left₀ hp1 (by norm_num) (by decide : 8 ≠ 0))
    have hp3 : (1 / 8 : ℝ) < (1780 / 1787) ^ 512 := by
      have h512 : (((1780 / 1787 : ℝ) ^ 8) ^ 8) ^ 8 = (1780 / 1787) ^ 512 := by
        rw [← pow_mul, ← pow_mul]
      rw [← h512]
      exact lt_trans (by norm_num : (1 / 8 : ℝ) < (31 / 40) ^ 8)
        (pow_lt_pow_left₀ hp2 (by norm_num) (by decide : 8 ≠ 0))
    rw [sosOneDimMap_def, hrat₁, show (512 : ℝ) = ((512 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
    exact Real.log_lt_log (by norm_num) hp3
  have hx₂_gt : 512 * sosOneDimMap (21 / 20) x₂ < x₂ := by
    have hexp₂ : Real.exp x₂ = 3 / 16 := Real.exp_log (by norm_num)
    have hrat₂ : (Real.exp x₂ + 2 * (21 / 20)) /
        ((21 / 20) ^ 2 + (21 / 20) * Real.exp x₂ + 1) = 3660 / 3679 := by
      rw [hexp₂]; norm_num
    have hq1 : (3660 / 3679 : ℝ) ^ 8 < 24 / 25 := by norm_num
    have hq2 : ((3660 / 3679 : ℝ) ^ 8) ^ 8 < 3 / 4 :=
      lt_trans (pow_lt_pow_left₀ hq1 (by positivity) (by decide : 8 ≠ 0))
        (by norm_num : (24 / 25 : ℝ) ^ 8 < 3 / 4)
    have hq3 : (3660 / 3679 : ℝ) ^ 512 < 3 / 16 := by
      have h512 : (((3660 / 3679 : ℝ) ^ 8) ^ 8) ^ 8 = (3660 / 3679) ^ 512 := by
        rw [← pow_mul, ← pow_mul]
      rw [← h512]
      exact lt_trans (pow_lt_pow_left₀ hq2 (by positivity) (by decide : 8 ≠ 0))
        (by norm_num : (3 / 4 : ℝ) ^ 8 < 3 / 16)
    rw [sosOneDimMap_def, hrat₂, show (512 : ℝ) = ((512 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) hq3
  have hcont : ContinuousOn (fun x ↦ x - 512 * sosOneDimMap (21 / 20) x) (Set.Icc x₁ x₂) :=
    (continuous_id.sub (continuous_const.mul (continuous_sosOneDimMap hθ₀))).continuousOn
  obtain ⟨hs, hhs_mem, hhs_zero⟩ := intermediate_value_Icc hx₁₂ hcont
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have hfix : 512 * sosOneDimMap (21 / 20) hs = hs := by linarith
  have hd_lt : 512 * sosOneDimDeriv (21 / 20) hs < -1 := by
    have hu_lo : (1 / 8 : ℝ) ≤ Real.exp hs := by
      have h := Real.exp_le_exp.mpr hhs_mem.1
      dsimp only [x₁] at h
      rwa [Real.exp_log (by norm_num)] at h
    have hu_hi : Real.exp hs ≤ 3 / 16 := by
      have h := Real.exp_le_exp.mpr hhs_mem.2
      dsimp only [x₂] at h
      rwa [Real.exp_log (by norm_num)] at h
    rw [sosOneDimDeriv_def, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [hpsi, hfix]
  · rwa [hdpsi]
  · rw [hdpsi, abs_of_neg (by linarith)]
    linarith
  · intro h₂ l₂
    rw [solvesReducedTwoStateSystem_iff_psiMap_fixedPoint (by decide : 256 ≠ 0), hpsi, hphi]
    constructor
    · rintro ⟨hh, hl⟩
      have heq : h₂ = hs := by
        rcases lt_trichotomy h₂ hs with hlt | rfl | hgt
        · have := strictAnti_sosOneDimMap hθ₁ hlt
          linarith
        · rfl
        · have := strictAnti_sosOneDimMap hθ₁ hgt
          linarith
      exact ⟨heq, hl.trans heq⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hfix, rfl⟩

/-- Joint non-vacuity witness for Theorem 1 (`\label{TH1}`): for the non-translation-invariant
parameters $k = 4$, $(a, b, c, d) = (1, 3, 3, 1)$, and $\theta = 1/10$, there exists a fixed
point $h_2^* \in (-1/2, 0)$ of $\psi$ satisfying $\psi'(h_2^*) > 1$, and hence at least three
distinct solutions of System (6). -/
theorem theorem1_joint_nonvacuity_witness :
    let θ : ℝ := 1 / 10
    ∃ h₂_star : ℝ,
      psiMap θ 1 3 3 1 h₂_star = h₂_star ∧
      1 < psiDeriv θ 1 3 3 1 h₂_star ∧
      ∃ h₂₁ h₂₂ : ℝ, h₂₂ < h₂_star ∧ h₂_star < h₂₁ ∧
        psiMap θ 1 3 3 1 h₂₁ = h₂₁ ∧ psiMap θ 1 3 3 1 h₂₂ = h₂₂ := by
  dsimp only
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  have hθ₁ : (1 / 10 : ℝ) < 1 := by norm_num
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_lt : Real.exp 1 < 2.8 := by
    have hb := Real.exp_bound (x := 1) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      one_pow, abs_one] at hb
    rw [abs_le] at hb
    norm_num at hb
    linarith [hb.2]
  have hexp_neg_half_lt : Real.exp (-1 / 2) < 5 / 7 := by
    have hsq : Real.exp (-1 / 2) ^ 2 < (5 / 7 : ℝ) ^ 2 := by
      have h1 : Real.exp (-1 / 2) ^ 2 = (Real.exp 1)⁻¹ := by
        rw [sq, ← Real.exp_add, show (-1 / 2 : ℝ) + -1 / 2 = -(1 : ℝ) by norm_num, Real.exp_neg]
      rw [h1]
      have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    nlinarith [Real.exp_pos (-1 / 2)]
  have hexp_neg_half_gt : (4 / 7 : ℝ) < Real.exp (-1 / 2) := by
    have hsq : (4 / 7 : ℝ) ^ 2 < Real.exp (-1 / 2) ^ 2 := by
      have h1 : Real.exp (-1 / 2) ^ 2 = (Real.exp 1)⁻¹ := by
        rw [sq, ← Real.exp_add, show (-1 / 2 : ℝ) + -1 / 2 = -(1 : ℝ) by norm_num, Real.exp_neg]
      rw [h1]
      have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ :=
        lt_inv_of_lt_inv₀ (by positivity) (by linarith)
      linarith
    nlinarith [Real.exp_pos (-1 / 2)]
  -- Bound f(-1/2, 1/10) < -1/8
  have hf_neg_half_lt : sosOneDimMap (1 / 10) (-1 / 2) < -1 / 8 := by
    have hratio_lt :
        (Real.exp (-1 / 2) + 2 * (1 / 10)) / ((1 / 10) ^ 2 + (1 / 10) * Real.exp (-1 / 2) + 1) <
          (7 / 8 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hpow_lt : (7 / 8 : ℝ) < Real.exp (-1 / 8) := by
      have h8 : (7 / 8 : ℝ) ^ 8 < Real.exp (-1 / 8) ^ 8 := by
        have h1 : Real.exp (-1 / 8) ^ 8 = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (-1 / 8) = -(1 : ℝ) by norm_num,
            Real.exp_neg]
        rw [h1]
        have hinv : (1 / 2.8 : ℝ) < (Real.exp 1)⁻¹ :=
          lt_inv_of_lt_inv₀ (by positivity) (by linarith)
        norm_num at hinv ⊢
        linarith
      by_contra hle
      push Not at hle
      have : Real.exp (-1 / 8) ^ 8 ≤ (7 / 8 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 8
      linarith
    rw [sosOneDimMap_def, Real.log_lt_iff_lt_exp (by positivity)]
    exact lt_trans hratio_lt hpow_lt
  -- Bound f(-1/2, 1/10) > -1/2 and f(0, 1/10) ∈ (0, 1/5)
  have hf_neg_half_gt : (-1 / 2 : ℝ) < sosOneDimMap (1 / 10) (-1 / 2) := by
    have hratio_gt :
        Real.exp (-1 / 2) <
          (Real.exp (-1 / 2) + 2 * (1 / 10)) /
            ((1 / 10) ^ 2 + (1 / 10) * Real.exp (-1 / 2) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    rw [sosOneDimMap_def, Real.lt_log_iff_exp_lt (by positivity)]
    exact hratio_gt
  have hf_zero_pos : 0 < sosOneDimMap (1 / 10) 0 := by
    rw [sosOneDimMap_def, Real.log_pos_iff (by positivity)]
    norm_num
  have hf_zero_lt : sosOneDimMap (1 / 10) 0 < 1 / 5 := by
    rw [sosOneDimMap_def, Real.log_lt_iff_lt_exp (by positivity)]
    have hpow : (40 / 37 : ℝ) ^ 5 < Real.exp (1 / 5) ^ 5 := by
      rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num]
      norm_num at hexp_ge ⊢
      linarith
    have hratio0 :
        (Real.exp 0 + 2 * (1 / 10)) /
          ((1 / 10) ^ 2 + (1 / 10) * Real.exp 0 + 1) = 40 / 37 := by
      norm_num
    rw [hratio0]
    by_contra hle
    push Not at hle
    have : Real.exp (1 / 5) ^ 5 ≤ (40 / 37 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 5
    linarith
  -- Signs at endpoints -1/2 and 0
  have hpsi_left : psiMap (1 / 10) 1 3 3 1 (-1 / 2) < -1 / 2 := by
    have hphi_lt : phiMap (1 / 10) 1 3 3 1 (-1 / 2) < -1 / 2 := by
      dsimp only [phiMap]
      linarith
    have hf_phi : sosOneDimMap (1 / 10) (phiMap (1 / 10) 1 3 3 1 (-1 / 2)) < -1 / 8 :=
      lt_trans (strictMono_sosOneDimMap hθ hθ₁ hphi_lt) hf_neg_half_lt
    dsimp only [psiMap]
    linarith
  have hpsi_right : (0 : ℝ) < psiMap (1 / 10) 1 3 3 1 0 := by
    have hphi_pos : 0 < phiMap (1 / 10) 1 3 3 1 0 := by
      dsimp only [phiMap]
      linarith
    have hf_phi : 0 < sosOneDimMap (1 / 10) (phiMap (1 / 10) 1 3 3 1 0) :=
      lt_trans hf_zero_pos (strictMono_sosOneDimMap hθ hθ₁ hphi_pos)
    dsimp only [psiMap]
    linarith
  -- Find fixed point h₂_star ∈ [-1/2, 0] via IVT
  have hcont_diff : ContinuousOn (fun x ↦ psiMap (1 / 10) 1 3 3 1 x - x) (Set.Icc (-1 / 2) 0) :=
    ((continuous_psiMap hθ (by decide : (3 : ℕ) ≠ 0)).sub continuous_id).continuousOn
  have h_end_left : psiMap (1 / 10) 1 3 3 1 (-1 / 2) - (-1 / 2) ≤ 0 := by linarith
  have h_end_right : (0 : ℝ) ≤ psiMap (1 / 10) 1 3 3 1 0 - 0 := by linarith
  obtain ⟨h₂_star, hh₂_mem, hh₂_eq⟩ := intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    hcont_diff (⟨h_end_left, h_end_right⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have hfix : psiMap (1 / 10) 1 3 3 1 h₂_star = h₂_star := sub_eq_zero.mp hh₂_eq
  -- Uniform lower bound f'(y, 1/10) > 1/3 on [-2, 1]
  have hf_deriv_bound : ∀ y ∈ Set.Icc (-2 : ℝ) 1, (1 / 3 : ℝ) < sosOneDimDeriv (1 / 10) y := by
    intro y hy
    have hexp_y_lt : Real.exp y < 3 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr hy.2) (by linarith)
    have hexp_y_gt : (1 / 9 : ℝ) < Real.exp y := by
      have hle : Real.exp (-2 : ℝ) ≤ Real.exp y := Real.exp_le_exp.mpr hy.1
      have h2 : Real.exp (-2 : ℝ) = ((Real.exp 1) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(((2 : ℕ) : ℝ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul]
      rw [h2] at hle
      have hinv : (1 / 9 : ℝ) < ((Real.exp 1) ^ 2)⁻¹ :=
        lt_inv_of_lt_inv₀ (by positivity) (by nlinarith)
      linarith
    rw [sosOneDimDeriv_def, lt_div_iff₀ (by positivity)]
    nlinarith
  -- Both h₂_star and φ(h₂_star) lie in [-2, 1]
  have hh₂_in : h₂_star ∈ Set.Icc (-2 : ℝ) 1 := ⟨by linarith [hh₂_mem.1], by linarith [hh₂_mem.2]⟩
  have hphi_in : phiMap (1 / 10) 1 3 3 1 h₂_star ∈ Set.Icc (-2 : ℝ) 1 := by
    have hf_lo : (-1 / 2 : ℝ) ≤ sosOneDimMap (1 / 10) h₂_star :=
      le_of_lt (lt_of_lt_of_le hf_neg_half_gt ((strictMono_sosOneDimMap hθ hθ₁).monotone hh₂_mem.1))
    have hf_hi : sosOneDimMap (1 / 10) h₂_star ≤ 1 / 5 :=
      le_of_lt (lt_of_le_of_lt ((strictMono_sosOneDimMap hθ hθ₁).monotone hh₂_mem.2) hf_zero_lt)
    dsimp only [phiMap]
    constructor <;> linarith [hh₂_mem.1, hh₂_mem.2]
  have hd1 := hf_deriv_bound h₂_star hh₂_in
  have hd2 := hf_deriv_bound (phiMap (1 / 10) 1 3 3 1 h₂_star) hphi_in
  have hderiv : 1 < psiDeriv (1 / 10) 1 3 3 1 h₂_star := by
    dsimp only [psiDeriv]
    norm_num at hd1 hd2 ⊢
    nlinarith
  exact ⟨h₂_star, hfix, hderiv,
    exists_three_fixedPoints_psiMap hθ (by decide : (3 : ℕ) ≠ 0) hfix hderiv⟩

end CounterexampleAndWitness

end Papers.arxiv_2310_15824
