module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.GibbsAveraging
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import Mathlib.Analysis.Convex.Deriv

/-!
# Generator $f$-Divergences, $\pi$-Duals, Reversible Projections, and Bisection Laws

Foundational calculus of convex $*$-conjugates on $(0, \infty)$, finite-state $\pi$-reversible
Markov infinitesimal generators $\mathcal{L}(\pi)$, the conservative $\pi$-dual $L_\pi$, generator
$f$-divergences $D_f(M \Vert L)$ and midpoint divergences $\overline{D}_f(L \Vert M)$, reversible
$f$- and $f^*$-projections, and the $\pi$-dual bisection identities from Michael C. H. Choi and
Geoffrey Wolfer, *Systematic Approaches to Generate Reversiblizations of Markov Chains*
(`arXiv:2303.03650v4`).

## Main declarations

* `starConjugate`, `symmStarConjugate`: convex $*$-conjugate $f^*(t) = t\,f(1/t)$ on
  $(0, \infty)$ (zero on $(-\infty, 0]$) and symmetrized generator $(f + f^*) / 2$, with involution,
  self-conjugacy, convexity (`convexOn_Ioi_starConjugate`), strict convexity
  (`strictConvexOn_Ioi_starConjugate_iff`), derivative preservation at $1$
  (`hasDerivAt_starConjugate_one`), supporting-line positivity
  (`nonneg_of_convexOn_Ioi_hasDerivAt_one`, `pos_of_strictConvexOn_Ioi_hasDerivAt_one`),
  strict monotonicity (`strictAntiOn_Ioc_of_strictConvexOn_Ioi_hasDerivAt_one`,
  `strictMonoOn_Ici_of_strictConvexOn_Ioi_hasDerivAt_one`), and perspective convexity
  (`mul_apply_div_le_of_convexOn_Ioi`).
* `HasPosOffDiag`, `IsReversibleGenerator`, `IsPosReversibleGenerator`:
  strictly positive off-diagonal support, $\pi$-reversible conservative generators
  $\mathcal{L}(\pi)$ with $\pi$-stationarity (`IsReversibleGenerator.vecMul_eq_zero`) and
  $\ell^2(\pi)$ symmetry (`IsReversibleGenerator.l2Inner_mulVec_eq`), and positive
  off-diagonal reversible generators.
* `piDual`: the conservative $\pi$-dual $L_\pi$ built via `ProbabilityTheory.jumpRateMatrix`
  and `ProbabilityTheory.weightedAdjoint`, with involution (`piDual_piDual`), reversibility
  fixed-point characterization (`piDual_eq_self_iff`), and $\pi$-stationary $\ell^2(\pi)$
  adjoint bridge (`piDual_eq_weightedAdjoint_iff`,
  `l2Inner_mulVec_piDual_of_stationary`).
* `genFDiv`, `genFDivBar`: generator $f$-divergence $D_f(M \Vert L)$ and midpoint
  divergence $\overline{D}_f(L \Vert M)$, with nonnegativity, faithfulness on positive off-diagonal
  generators (`genFDiv_eq_zero_iff_of_posOffDiag`), $*$-conjugate duality
  (`genFDiv_eq_starConjugate_of_support_eq`, `genFDiv_eq_starConjugate`), and joint
  convexity (`genFDiv_convex`, `genFDiv_convex_right`).
* `IsGenFProj`, `IsUniqueGenFProj`, `IsGenFStarProj`,
  `IsUniqueGenFStarProj`, `IsUnrestrictedGenFProj`,
  `IsUnrestrictedGenFStarProj`: interior and unrestricted reversible information projections,
  uniqueness, $*$-conjugate transfer (`isUniqueGenFStarProj_iff_starConjugate`), and
  Pythagorean optimality criteria.
* `genFDiv_piDual_piDual`, `genFDiv_piDual_left_of_reversible`,
  `genFDiv_piDual_right_of_reversible`, `genFDivBar_piDual_piDual`,
  `genFDivBar_piDual_left_of_reversible`, `genFDiv_convexComb_piDual`: $\pi$-dual
  bisection theorems for $D_f$, $\overline{D}_f$, and general convex combinations.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2303.03650v4`):
* Section 2 (lines 197–248):
  - Reversible generators $\mathcal{L}(\pi)$ and $\pi$-dual $L_\pi$: `HasPosOffDiag`,
    `IsReversibleGenerator`, `IsPosReversibleGenerator`, `piDual`,
    `piDual_piDual`, `piDual_eq_self_iff`, `piDual_eq_weightedAdjoint_iff`,
    `l2Inner_mulVec_piDual_of_stationary`.
  - Equation `(2.1)` (lines 204–219) and $*$-conjugate $f^*$: `starConjugate`,
    `symmStarConjugate`, `genFDiv`, `genFDiv_nonneg`,
    `genFDiv_eq_zero_iff_of_posOffDiag`, `genFDiv_eq_starConjugate_of_support_eq`,
    `genFDiv_eq_starConjugate`, `genFDiv_comm_of_selfConjugate`.
  - Equation `(2.2)` (lines 220–225): `genFDivBar`, `genFDiv_convex`,
    `genFDiv_convex_right`, `genFDivBar_le_half_genFDiv`.
  - Equation `(2.3)` (lines 226–228): `IsGenFProj`, `IsUniqueGenFProj`,
    `IsGenFStarProj`, `IsUniqueGenFStarProj`, `IsUnrestrictedGenFProj`,
    `IsUnrestrictedGenFStarProj`, `isUniqueGenFStarProj_iff_starConjugate`.
* Section 3.1 (Theorems 3.1–3.2, lines 255–307):
  `genFDiv_piDual_piDual`, `genFDiv_piDual_left_of_reversible`,
  `genFDiv_piDual_right_of_reversible`,
  `genFDiv_weightedAdjoint_left_of_reversible`,
  `genFDiv_weightedAdjoint_right_of_reversible`, `genFDivBar_piDual_piDual`,
  `genFDivBar_piDual_left_of_reversible`, `genFDiv_convexComb_piDual`.
* Section 3.7 (Theorem 3.9 & Section 3.7.1, lines 1295–1395):
  `convexOn_Ioi_starConjugate`, `strictConvexOn_Ioi_starConjugate_iff`,
  `hasDerivAt_starConjugate_one`, `nonneg_of_convexOn_Ioi_hasDerivAt_one`,
  `pos_of_strictConvexOn_Ioi_hasDerivAt_one`,
  `strictAntiOn_Ioc_of_strictConvexOn_Ioi_hasDerivAt_one`,
  `strictMonoOn_Ici_of_strictConvexOn_Ioi_hasDerivAt_one`.
-/

public section

open scoped BigOperators Matrix

/-! ### 1. Convex $*$-conjugate and convex generator calculus on $(0, \infty)$ -/

namespace Papers.arxiv_2303_03650

section RealPart
open Real

/-- The Csiszár $*$-conjugate $f^*(t) = t\,f(1 / t)$ for $0 < t$, extended by $0$ for $t \le 0$. -/
noncomputable def starConjugate (f : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < t then t * f (1 / t) else 0
/-- Definitional expansion of `starConjugate`. -/
theorem starConjugate_def (f : ℝ → ℝ) (t : ℝ) :
    starConjugate f t = if 0 < t then t * f (1 / t) else 0 := by rfl
/-- Evaluation of `starConjugate` on strictly positive arguments $0 < t$. -/
@[simp, grind =] theorem starConjugate_of_pos (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    starConjugate f t = t * f (1 / t) := by simp [starConjugate_def, ht]
/-- Evaluation of `starConjugate` on nonpositive arguments $t \le 0$. -/
theorem starConjugate_of_nonpos (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    starConjugate f t = 0 := by simp [starConjugate_def, not_lt.mpr ht]
/-- `starConjugate f` vanishes at $0$. -/
@[simp, grind =] theorem starConjugate_zero (f : ℝ → ℝ) : starConjugate f 0 = 0 :=
  starConjugate_of_nonpos f le_rfl
/-- At $t = 1$, `starConjugate f 1 = f 1`. -/
@[grind =] theorem starConjugate_one (f : ℝ → ℝ) : starConjugate f 1 = f 1 := by
  rw [starConjugate_of_pos f zero_lt_one, div_one, one_mul]
/-- Double $*$-conjugation recovers $f(t)$ for every $0 < t$. -/
theorem starConjugate_starConjugate_of_pos (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    starConjugate (starConjugate f) t = f t := by
  rw [starConjugate_of_pos _ ht, starConjugate_of_pos f (one_div_pos.mpr ht), one_div_one_div,
    ← mul_assoc, mul_one_div_cancel ht.ne', one_mul]
/-- On $(0, \infty)$, `starConjugate (starConjugate f)` agrees pointwise with `f`. -/
theorem eqOn_Ioi_starConjugate_starConjugate (f : ℝ → ℝ) :
    Set.EqOn (starConjugate (starConjugate f)) f (Set.Ioi 0) :=
  fun _ ht ↦ starConjugate_starConjugate_of_pos f ht
/-- If $f$ is nonnegative on $(0, \infty)$, then `starConjugate f t` is nonnegative for
$0 \le t$. -/
theorem starConjugate_nonneg {f : ℝ → ℝ} (hf : ∀ s > 0, 0 ≤ f s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ starConjugate f t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [starConjugate_of_pos f hpos]
    exact mul_nonneg hpos.le (hf (1 / t) (one_div_pos.mpr hpos))

/-- The symmetrized $*$-conjugate generator $\frac{1}{2}(f(t) + f^*(t))$. -/
noncomputable def symmStarConjugate (f : ℝ → ℝ) (t : ℝ) : ℝ := (f t + starConjugate f t) / 2
/-- Definitional expansion of `symmStarConjugate`. -/
theorem symmStarConjugate_def (f : ℝ → ℝ) (t : ℝ) :
    symmStarConjugate f t = (f t + starConjugate f t) / 2 := by rfl
/-- `symmStarConjugate f` is self-conjugate on $(0, \infty)$. -/
theorem starConjugate_symmStarConjugate_of_pos (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    starConjugate (symmStarConjugate f) t = symmStarConjugate f t := by
  rw [starConjugate_of_pos _ ht, symmStarConjugate_def, symmStarConjugate_def,
    starConjugate_of_pos f (one_div_pos.mpr ht), starConjugate_of_pos f ht, one_div_one_div]
  have hcancel : t * (1 / t * f t) = f t := by rw [← mul_assoc, mul_one_div_cancel ht.ne', one_mul]
  linarith
/-- If $f(1) = 0$, then `symmStarConjugate f 1 = 0`. -/
theorem symmStarConjugate_one {f : ℝ → ℝ} (hf1 : f 1 = 0) : symmStarConjugate f 1 = 0 := by
  rw [symmStarConjugate_def, starConjugate_one, hf1]; norm_num
/-- Balancing functional equation $g(t) = t\,g(1 / t)$ for $g = \mathrm{symmStarConjugate}(f)$ on
$(0, \infty)$. -/
theorem symmStarConjugate_func_eq (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    symmStarConjugate f t = t * symmStarConjugate f (1 / t) := by
  rw [← starConjugate_of_pos (symmStarConjugate f) ht, starConjugate_symmStarConjugate_of_pos f ht]

/-- Perspective convexity on $(0, \infty)$: if $f$ is convex on $(0, \infty)$, then
$(m, l) \mapsto l\,f(m / l)$ is jointly convex on $(0, \infty)^2$. -/
theorem mul_apply_div_le_of_convexOn_Ioi {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {m₁ m₂ l₁ l₂ u v : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (u * l₁ + v * l₂) * f ((u * m₁ + v * m₂) / (u * l₁ + v * l₂)) ≤
      u * l₁ * f (m₁ / l₁) + v * l₂ * f (m₂ / l₂) := by
  set z : ℝ := u * l₁ + v * l₂
  have hz : 0 < z := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [z, zero_mul, zero_add] at huv ⊢; rwa [huv, one_mul]
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hl₁) (mul_nonneg hv hl₂.le)
  set a : ℝ := u * l₁ / z
  set b : ℝ := v * l₂ / z
  have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, div_self hz.ne']
  have hcomb : a • (m₁ / l₁) + b • (m₂ / l₂) = (u * m₁ + v * m₂) / z := by
    simp only [a, b, smul_eq_mul]; field_simp [hl₁.ne', hl₂.ne', hz.ne']
  have hcvx := hf.2 (div_pos hm₁ hl₁) (div_pos hm₂ hl₂)
    (div_nonneg (mul_nonneg hu hl₁.le) hz.le) (div_nonneg (mul_nonneg hv hl₂.le) hz.le) hab
  rw [hcomb] at hcvx
  simp only [smul_eq_mul] at hcvx
  calc z * f ((u * m₁ + v * m₂) / z)
      ≤ z * (a * f (m₁ / l₁) + b * f (m₂ / l₂)) := mul_le_mul_of_nonneg_left hcvx hz.le
    _ = u * l₁ * f (m₁ / l₁) + v * l₂ * f (m₂ / l₂) := by dsimp only [a, b]; field_simp [hz.ne']
/-- Convexity of $f$ on $(0, \infty)$ is preserved under `starConjugate`. -/
theorem convexOn_Ioi_starConjugate {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ConvexOn ℝ (Set.Ioi 0) (starConjugate f) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy; simp only [smul_eq_mul]
  have hz : 0 < u * x + v * y := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢; rwa [huv, one_mul]
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv hy.le)
  rw [starConjugate_of_pos f hz, starConjugate_of_pos f hx, starConjugate_of_pos f hy]
  simpa [huv, mul_assoc] using
    mul_apply_div_le_of_convexOn_Ioi hf zero_lt_one zero_lt_one hx hy hu hv huv
/-- `starConjugate f` is convex on $(0, \infty)$ iff $f$ is convex on $(0, \infty)$. -/
theorem convexOn_Ioi_starConjugate_iff {f : ℝ → ℝ} :
    ConvexOn ℝ (Set.Ioi 0) (starConjugate f) ↔ ConvexOn ℝ (Set.Ioi 0) f :=
  ⟨fun h ↦ (convexOn_Ioi_starConjugate h).congr (eqOn_Ioi_starConjugate_starConjugate f),
    convexOn_Ioi_starConjugate⟩
/-- Convexity of $f$ on $(0, \infty)$ is preserved under `symmStarConjugate`. -/
theorem convexOn_Ioi_symmStarConjugate {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ConvexOn ℝ (Set.Ioi 0) (symmStarConjugate f) := by
  have hsum : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ (1 / 2 : ℝ) • (f t + starConjugate f t)) :=
    (hf.add (convexOn_Ioi_starConjugate hf)).smul (by norm_num)
  exact hsum.congr fun t _ ↦ by simp only [symmStarConjugate_def, smul_eq_mul]; ring
/-- Strict convexity of $f$ on $(0, \infty)$ is preserved under `starConjugate`. -/
theorem strictConvexOn_Ioi_starConjugate {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f) :
    StrictConvexOn ℝ (Set.Ioi 0) (starConjugate f) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy; simp only [smul_eq_mul]
  set z : ℝ := u * x + v * y
  have hz : 0 < z := add_pos (mul_pos hu hx) (mul_pos hv hy)
  rw [starConjugate_of_pos f hz, starConjugate_of_pos f hx, starConjugate_of_pos f hy]
  set a : ℝ := u * x / z
  set b : ℝ := v * y / z
  have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, div_self hz.ne']
  have hne : 1 / x ≠ 1 / y := by simpa [one_div] using inv_injective.ne hxy
  have hcomb : a • (1 / x) + b • (1 / y) = 1 / z := by
    simp only [a, b, smul_eq_mul]; field_simp [hx.ne', hy.ne', hz.ne']; rw [huv]
  have hsc := hf.2 (one_div_pos.mpr hx) (one_div_pos.mpr hy) hne
    (div_pos (mul_pos hu hx) hz) (div_pos (mul_pos hv hy) hz) hab
  rw [hcomb] at hsc; simp only [smul_eq_mul] at hsc
  calc z * f (1 / z)
      < z * (a * f (1 / x) + b * f (1 / y)) := mul_lt_mul_of_pos_left hsc hz
    _ = u * (x * f (1 / x)) + v * (y * f (1 / y)) := by dsimp only [a, b]; field_simp [hz.ne']
/-- `starConjugate f` is strictly convex on $(0, \infty)$ if and only if $f$ is strictly
convex on $(0, \infty)$. -/
theorem strictConvexOn_Ioi_starConjugate_iff {f : ℝ → ℝ} :
    StrictConvexOn ℝ (Set.Ioi 0) (starConjugate f) ↔ StrictConvexOn ℝ (Set.Ioi 0) f :=
  ⟨fun h ↦ (strictConvexOn_Ioi_starConjugate h).congr (eqOn_Ioi_starConjugate_starConjugate f),
    strictConvexOn_Ioi_starConjugate⟩
/-- Strict convexity of $f$ on $(0, \infty)$ is preserved under `symmStarConjugate`. -/
theorem strictConvexOn_Ioi_symmStarConjugate {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f) :
    StrictConvexOn ℝ (Set.Ioi 0) (symmStarConjugate f) := by
  have hstar := strictConvexOn_Ioi_starConjugate hf
  refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have h1 := hf.2 hx hy hxy hu hv huv
  have h2 := hstar.2 hx hy hxy hu hv huv
  simp only [symmStarConjugate_def, smul_eq_mul] at h1 h2 ⊢; linarith

/-- If $f(1) = 0$ and $f'(1) = 0$, then $(f^*)'(1) = 0$. -/
theorem hasDerivAt_starConjugate_one {f : ℝ → ℝ} (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1) :
    HasDerivAt (starConjugate f) 0 1 := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1) 1 := by
    simpa [one_div] using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hf1' : HasDerivAt f 0 (1 / (1 : ℝ)) := by simpa using hf'
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (1 / t)) 0 1 := by
    simpa [Function.comp_def] using hf1'.comp 1 hinv
  have hsmul := (hasDerivAt_id (1 : ℝ)).smul hcomp
  have hzero : id (1 : ℝ) • (0 : ℝ) + (1 : ℝ) • f (1 / 1) = 0 := by simp [hf1]
  rw [hzero] at hsmul
  refine hsmul.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
  simp [starConjugate_of_pos f ht]
/-- If $f(1) = 0$ and $f'(1) = 0$, then `symmStarConjugate f` has derivative $0$ at $1$. -/
theorem hasDerivAt_symmStarConjugate_one {f : ℝ → ℝ} (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1) :
    HasDerivAt (symmStarConjugate f) 0 1 := by
  have h := (hf'.add (hasDerivAt_starConjugate_one hf1 hf')).const_smul (1 / 2 : ℝ)
  have hzero : (1 / 2 : ℝ) • ((0 : ℝ) + 0) = 0 := by norm_num
  rw [hzero] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [symmStarConjugate_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
/-- Supporting-line nonnegativity: any convex function $f$ on $(0, \infty)$ with $f(1) = 0$ and
$f'(1) = 0$ satisfies $0 \le f(t)$ for all $t > 0$. -/
theorem nonneg_of_convexOn_Ioi_hasDerivAt_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1) : ∀ ⦃t : ℝ⦄, 0 < t → 0 ≤ f t := by
  intro t ht
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hsl := hf.slope_le_of_hasDerivAt ht zero_lt_one hlt hf'
    rw [slope_def_field, hf1, zero_sub, div_nonpos_iff] at hsl
    rcases hsl with ⟨_, hbad⟩ | ⟨hneg, _⟩ <;> linarith
  · exact hf1.symm.le
  · have hsl := hf.le_slope_of_hasDerivAt zero_lt_one ht hgt hf'
    rw [slope_def_field, hf1, sub_zero, div_nonneg_iff] at hsl
    rcases hsl with ⟨hpos, _⟩ | ⟨_, hbad⟩ <;> linarith
/-- Supporting-line strict positivity: any strictly convex function $f$ on $(0, \infty)$ with
$f(1) = 0$ and $f'(1) = 0$ satisfies $0 < f(t)$ for all $t > 0$ with $t \ne 1$. -/
theorem pos_of_strictConvexOn_Ioi_hasDerivAt_one {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1) :
    ∀ ⦃t : ℝ⦄, 0 < t → t ≠ 1 → 0 < f t := by
  intro t ht ht1
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · have hsl := hf.slope_lt_of_hasDerivAt ht zero_lt_one hlt hf'
    rw [slope_def_field, hf1, zero_sub, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hsl; linarith
  · have hsl := hf.lt_slope_of_hasDerivAt zero_lt_one ht hgt hf'
    rwa [slope_def_field, hf1, sub_zero, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hsl
/-- A strictly convex function $f$ on $(0, \infty)$ with $f(1) = 0$ and $f'(1) = 0$ is strictly
decreasing on $(0, 1]$. -/
theorem strictAntiOn_Ioc_of_strictConvexOn_Ioi_hasDerivAt_one {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1) :
    StrictAntiOn f (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [hf1]; exact pos_of_strictConvexOn_Ioi_hasDerivAt_one hf hf1 hf' hx.1 hxy.ne
  · have hsec := hf.slope_strict_mono_adjacent hx.1 zero_lt_one hxy hy1
    have hr := hf.slope_lt_of_hasDerivAt hy.1 zero_lt_one hy1 hf'
    rw [slope_def_field] at hr
    have hlt : (f y - f x) / (y - x) < 0 := hsec.trans hr
    rw [div_lt_iff₀ (sub_pos.mpr hxy), zero_mul] at hlt; linarith
/-- A strictly convex function $f$ on $(0, \infty)$ with $f(1) = 0$ and $f'(1) = 0$ is strictly
increasing on $[1, \infty)$. -/
theorem strictMonoOn_Ici_of_strictConvexOn_Ioi_hasDerivAt_one {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1) :
    StrictMonoOn f (Set.Ici 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  rcases eq_or_lt_of_le hx with rfl | hx1
  · rw [hf1]; exact pos_of_strictConvexOn_Ioi_hasDerivAt_one hf hf1 hf' hy0 hxy.ne'
  · have hl := hf.lt_slope_of_hasDerivAt zero_lt_one (zero_lt_one.trans hx1) hx1 hf'
    rw [slope_def_field] at hl
    have hsec := hf.slope_strict_mono_adjacent zero_lt_one hy0 hx1 hxy
    have hgt : 0 < (f y - f x) / (y - x) := hl.trans hsec
    rw [lt_div_iff₀ (sub_pos.mpr hxy), zero_mul] at hgt; linarith

end RealPart

/-! ### 2. Positive off-diagonal support, $\pi$-reversible generators, and the $\pi$-dual $L_\pi$ -/

section MatrixPart
open Matrix ProbabilityTheory

section OffDiagAndReversible
variable {X : Type*}

/-- Two square matrices with identical row sums and identical off-diagonal entries are equal. -/
theorem eq_of_offDiag_eq_of_row_sum_eq [Fintype X] {A B : Matrix X X ℝ}
    (hrow : ∀ x, ∑ y, A x y = ∑ y, B x y)
    (hoff : ∀ ⦃x y : X⦄, x ≠ y → A x y = B x y) : A = B := by
  classical
  ext x y; by_cases hxy : x = y
  · subst hxy
    have hA : A x x + ∑ z ∈ Finset.univ.erase x, A x z = ∑ z, A x z :=
      Finset.add_sum_erase _ _ (Finset.mem_univ x)
    have hB : B x x + ∑ z ∈ Finset.univ.erase x, B x z = ∑ z, B x z :=
      Finset.add_sum_erase _ _ (Finset.mem_univ x)
    have herase : ∑ z ∈ Finset.univ.erase x, A x z = ∑ z ∈ Finset.univ.erase x, B x z :=
      Finset.sum_congr rfl fun z hz ↦ hoff (Finset.ne_of_mem_erase hz).symm
    linarith [hrow x]
  · exact hoff hxy

/-- A real square matrix `L` has strictly positive off-diagonal entries if $0 < L(x, y)$ whenever
$x \ne y$. -/
@[expose] def HasPosOffDiag (L : Matrix X X ℝ) : Prop := ∀ ⦃x y : X⦄, x ≠ y → 0 < L x y
/-- Definitional expansion of `HasPosOffDiag`. -/
theorem hasPosOffDiag_def (L : Matrix X X ℝ) :
    HasPosOffDiag L ↔ ∀ ⦃x y : X⦄, x ≠ y → 0 < L x y := by rfl
@[simp, grind =] theorem hasPosOffDiag_iff {L : Matrix X X ℝ} :
    HasPosOffDiag L ↔ ∀ ⦃x y : X⦄, x ≠ y → 0 < L x y := by rfl
/-- Off-diagonal positivity $0 < L(x, y)$ ($x \ne y$) from `(HasPosOffDiag L)`. -/
theorem HasPosOffDiag.apply {L : Matrix X X ℝ} (hL : HasPosOffDiag L) {x y : X} (hxy : x ≠ y) :
    0 < L x y := hL hxy
/-- Off-diagonal nonvanishing $L(x, y) \ne 0$ ($x \ne y$) from `(HasPosOffDiag L)`. -/
theorem HasPosOffDiag.ne_zero {L : Matrix X X ℝ} (hL : HasPosOffDiag L) {x y : X} (hxy : x ≠ y) :
    L x y ≠ 0 := (hL hxy).ne'
/-- Every matrix with strictly positive off-diagonal entries is Metzler. -/
theorem HasPosOffDiag.isMetzler {L : Matrix X X ℝ} (hL : HasPosOffDiag L) : L.IsMetzler :=
  isMetzler_iff.mpr fun _ _ hxy ↦ (hL hxy).le
/-- Every matrix with strictly positive off-diagonal entries satisfies
`ProbabilityTheory.HasNonnegOffDiag`. -/
theorem HasPosOffDiag.hasNonnegOffDiag {L : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    ProbabilityTheory.HasNonnegOffDiag L := (isMetzler_iff_hasNonnegOffDiag L).mp hL.isMetzler
/-- `HasPosOffDiag` is closed under matrix addition. -/
theorem HasPosOffDiag.add {L₁ L₂ : Matrix X X ℝ} (h₁ : HasPosOffDiag L₁)
    (h₂ : HasPosOffDiag L₂) : HasPosOffDiag (L₁ + L₂) := fun _ _ hxy ↦ add_pos (h₁ hxy) (h₂ hxy)
/-- Adding a Metzler matrix on the right preserves `HasPosOffDiag`. -/
theorem HasPosOffDiag.add_of_isMetzler {L₁ L₂ : Matrix X X ℝ} (h₁ : HasPosOffDiag L₁)
    (h₂ : L₂.IsMetzler) : HasPosOffDiag (L₁ + L₂) :=
  fun _ _ hxy ↦ add_pos_of_pos_of_nonneg (h₁ hxy) (h₂.offDiag hxy)
/-- Adding a `HasPosOffDiag` matrix on the right to a Metzler matrix gives `HasPosOffDiag`. -/
theorem isMetzler_add_hasPosOffDiag {L₁ L₂ : Matrix X X ℝ} (h₁ : L₁.IsMetzler)
    (h₂ : HasPosOffDiag L₂) : HasPosOffDiag (L₁ + L₂) :=
  fun _ _ hxy ↦ add_pos_of_nonneg_of_pos (h₁.offDiag hxy) (h₂ hxy)
/-- `HasPosOffDiag` is closed under strictly positive scalar multiplication. -/
theorem HasPosOffDiag.smul {L : Matrix X X ℝ} (hL : HasPosOffDiag L) {c : ℝ} (hc : 0 < c) :
    HasPosOffDiag (c • L) := fun _ _ hxy ↦ mul_pos hc (hL hxy)
/-- Any convex combination $(1 - s) L_0 + s L_1$ ($s \in [0, 1]$) of `HasPosOffDiag` matrices has
strictly positive off-diagonal entries. -/
theorem HasPosOffDiag.convex_comb {L₀ L₁ : Matrix X X ℝ} (h₀ : HasPosOffDiag L₀)
    (h₁ : HasPosOffDiag L₁) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasPosOffDiag ((1 - s) • L₀ + s • L₁) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simpa using h₀
  · exact isMetzler_add_hasPosOffDiag (h₀.isMetzler.smul (sub_nonneg.mpr hs.2)) (h₁.smul hs_pos)
/-- Strict convex combination $(1 - s) L_0 + s L_1$ ($s \in (0, 1)$) of a Metzler matrix and a
`HasPosOffDiag` matrix has strictly positive off-diagonal entries. -/
theorem HasPosOffDiag.strict_convex_comb {L₀ L₁ : Matrix X X ℝ} (h₀ : L₀.IsMetzler)
    (h₁ : HasPosOffDiag L₁) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasPosOffDiag ((1 - s) • L₀ + s • L₁) :=
  isMetzler_add_hasPosOffDiag (h₀.smul (sub_pos.mpr hs.2).le) (h₁.smul hs.1)

variable [Fintype X]

/-- `jumpRateMatrix q` has strictly positive off-diagonal entries iff $q(x, y) > 0$ for
$x \ne y$. -/
theorem hasPosOffDiag_jumpRateMatrix_iff {q : X → X → ℝ} :
    HasPosOffDiag (ProbabilityTheory.jumpRateMatrix q) ↔ ∀ ⦃x y : X⦄, x ≠ y → 0 < q x y :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun hxy ↦ by
    rw [ProbabilityTheory.jumpRateMatrix_of_ne q hxy]
/-- `ProbabilityTheory.jumpRateMatrix` preserves `HasPosOffDiag`. -/
theorem HasPosOffDiag.jumpRateMatrix {L : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    HasPosOffDiag (ProbabilityTheory.jumpRateMatrix L) := hasPosOffDiag_jumpRateMatrix_iff.mpr hL

/-- A finite-state matrix $L$ belongs to the $\pi$-reversible generator class $\mathcal{L}(\pi)$ if
it is a Markov generator and satisfies detailed balance $\pi(x)\,L(x, y) = \pi(y)\,L(y, x)$. -/
@[expose] def IsReversibleGenerator (π : X → ℝ) (L : Matrix X X ℝ) : Prop :=
  L.IsMarkovGenerator ∧ ∀ x y, π x * L x y = π y * L y x
/-- Definitional expansion of `IsReversibleGenerator`. -/
theorem isReversibleGenerator_def (π : X → ℝ) (L : Matrix X X ℝ) :
    IsReversibleGenerator π L ↔ L.IsMarkovGenerator ∧ ∀ x y, π x * L x y = π y * L y x := by rfl
@[simp, grind =] theorem isReversibleGenerator_iff {π : X → ℝ} {L : Matrix X X ℝ} :
    IsReversibleGenerator π L ↔ L.IsMarkovGenerator ∧ ∀ x y, π x * L x y = π y * L y x := by rfl
/-- Every $\pi$-reversible generator is a Markov generator. -/
theorem IsReversibleGenerator.isMarkovGenerator {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) : L.IsMarkovGenerator := hL.1
/-- Detailed balance identity $\pi(x)\,L(x, y) = \pi(y)\,L(y, x)$ for $L \in \mathcal{L}(\pi)$. -/
theorem IsReversibleGenerator.detailed_balance {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (x y : X) : π x * L x y = π y * L y x := hL.2 x y
/-- Bridge from `IsReversibleGenerator` to `ProbabilityTheory.IsReversibleMeasure`. -/
theorem IsReversibleGenerator.isReversibleMeasure {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) : ProbabilityTheory.IsReversibleMeasure L π := hL.2
/-- Every $\pi$-reversible Markov generator is $\pi$-stationary: $\pi L = 0$. -/
theorem IsReversibleGenerator.vecMul_eq_zero {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) : π ᵥ* L = 0 := by
  ext y; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ x, π x * L x y
      = ∑ x, π y * L y x := Finset.sum_congr rfl fun x _ ↦ hL.detailed_balance x y
    _ = π y * ∑ x, L y x := (Finset.mul_sum ..).symm
    _ = 0 := by rw [hL.isMarkovGenerator.row_sum y, mul_zero]
/-- Self-adjointness of a $\pi$-reversible Markov generator in $\ell^2(\pi)$. -/
theorem IsReversibleGenerator.l2Inner_mulVec_eq {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (f g : X → ℝ) :
    ProbabilityTheory.l2Inner π (L *ᵥ f) g = ProbabilityTheory.l2Inner π f (L *ᵥ g) :=
  ProbabilityTheory.l2Inner_mulVec_eq hL.isReversibleMeasure f g
/-- The zero matrix belongs to $\mathcal{L}(\pi)$ for every weight vector $\pi$. -/
theorem isReversibleGenerator_zero (π : X → ℝ) : IsReversibleGenerator π (0 : Matrix X X ℝ) :=
  ⟨isMarkovGenerator_zero, fun _ _ ↦ by simp⟩
/-- $\mathcal{L}(\pi)$ is closed under addition. -/
theorem IsReversibleGenerator.add {π : X → ℝ} {L₁ L₂ : Matrix X X ℝ}
    (h₁ : IsReversibleGenerator π L₁) (h₂ : IsReversibleGenerator π L₂) :
    IsReversibleGenerator π (L₁ + L₂) :=
  ⟨h₁.isMarkovGenerator.add h₂.isMarkovGenerator, fun x y ↦ by
    simp only [Matrix.add_apply, mul_add, h₁.detailed_balance x y, h₂.detailed_balance x y]⟩
/-- $\mathcal{L}(\pi)$ is closed under nonnegative scalar multiplication. -/
theorem IsReversibleGenerator.smul {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) {c : ℝ} (hc : 0 ≤ c) :
    IsReversibleGenerator π (c • L) :=
  ⟨hL.isMarkovGenerator.smul hc, fun x y ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c, hL.detailed_balance x y]⟩
/-- $\mathcal{L}(\pi)$ is closed under convex combinations $(1 - s) L_0 + s L_1$
($s \in [0, 1]$). -/
theorem IsReversibleGenerator.convex_comb {π : X → ℝ} {L₀ L₁ : Matrix X X ℝ}
    (h₀ : IsReversibleGenerator π L₀) (h₁ : IsReversibleGenerator π L₁) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsReversibleGenerator π ((1 - s) • L₀ + s • L₁) :=
  (h₀.smul (sub_nonneg.mpr hs.2)).add (h₁.smul hs.1)

/-- A $\pi$-reversible Markov generator with strictly positive off-diagonal jump rates. -/
@[expose] def IsPosReversibleGenerator (π : X → ℝ) (L : Matrix X X ℝ) : Prop :=
  IsReversibleGenerator π L ∧ HasPosOffDiag L
/-- Definitional expansion of `IsPosReversibleGenerator`. -/
theorem isPosReversibleGenerator_def (π : X → ℝ) (L : Matrix X X ℝ) :
    IsPosReversibleGenerator π L ↔ IsReversibleGenerator π L ∧ HasPosOffDiag L := by rfl
@[simp, grind =] theorem isPosReversibleGenerator_iff {π : X → ℝ} {L : Matrix X X ℝ} :
    IsPosReversibleGenerator π L ↔ IsReversibleGenerator π L ∧ HasPosOffDiag L := by rfl
/-- Underlying `IsReversibleGenerator` of an `IsPosReversibleGenerator`. -/
theorem IsPosReversibleGenerator.isReversibleGenerator {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsPosReversibleGenerator π L) : IsReversibleGenerator π L := hL.1
/-- Underlying `HasPosOffDiag` of an `IsPosReversibleGenerator`. -/
theorem IsPosReversibleGenerator.hasPosOffDiag {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsPosReversibleGenerator π L) : HasPosOffDiag L := hL.2
/-- Underlying `IsMarkovGenerator` of an `IsPosReversibleGenerator`. -/
theorem IsPosReversibleGenerator.isMarkovGenerator {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsPosReversibleGenerator π L) : L.IsMarkovGenerator := hL.1.isMarkovGenerator
/-- Detailed balance identity for an `IsPosReversibleGenerator`. -/
theorem IsPosReversibleGenerator.detailed_balance {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsPosReversibleGenerator π L) (x y : X) : π x * L x y = π y * L y x :=
  hL.1.detailed_balance x y
/-- Stationarity $\pi L = 0$ for an `IsPosReversibleGenerator`. -/
theorem IsPosReversibleGenerator.vecMul_eq_zero {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsPosReversibleGenerator π L) : π ᵥ* L = 0 := hL.1.vecMul_eq_zero
/-- `IsPosReversibleGenerator` is closed under addition. -/
theorem IsPosReversibleGenerator.add {π : X → ℝ} {L₁ L₂ : Matrix X X ℝ}
    (h₁ : IsPosReversibleGenerator π L₁) (h₂ : IsPosReversibleGenerator π L₂) :
    IsPosReversibleGenerator π (L₁ + L₂) :=
  ⟨h₁.isReversibleGenerator.add h₂.isReversibleGenerator, h₁.hasPosOffDiag.add h₂.hasPosOffDiag⟩
/-- Adding a $\pi$-reversible generator on the right preserves `IsPosReversibleGenerator`. -/
theorem IsPosReversibleGenerator.add_of_isReversibleGenerator {π : X → ℝ} {L₁ L₂ : Matrix X X ℝ}
    (h₁ : IsPosReversibleGenerator π L₁) (h₂ : IsReversibleGenerator π L₂) :
    IsPosReversibleGenerator π (L₁ + L₂) :=
  ⟨h₁.isReversibleGenerator.add h₂,
    h₁.hasPosOffDiag.add_of_isMetzler h₂.isMarkovGenerator.isMetzler⟩
/-- Adding an `IsPosReversibleGenerator` on the right to a $\pi$-reversible generator yields an
`IsPosReversibleGenerator`. -/
theorem IsReversibleGenerator.add_isPosReversibleGenerator {π : X → ℝ} {L₁ L₂ : Matrix X X ℝ}
    (h₁ : IsReversibleGenerator π L₁) (h₂ : IsPosReversibleGenerator π L₂) :
    IsPosReversibleGenerator π (L₁ + L₂) :=
  ⟨h₁.add h₂.isReversibleGenerator,
    isMetzler_add_hasPosOffDiag h₁.isMarkovGenerator.isMetzler h₂.hasPosOffDiag⟩
/-- `IsPosReversibleGenerator` is closed under strictly positive scalar multiplication. -/
theorem IsPosReversibleGenerator.smul {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsPosReversibleGenerator π L) {c : ℝ} (hc : 0 < c) :
    IsPosReversibleGenerator π (c • L) :=
  ⟨hL.isReversibleGenerator.smul hc.le, hL.hasPosOffDiag.smul hc⟩
/-- `IsPosReversibleGenerator` is closed under convex combinations $(1 - s) L_0 + s L_1$
($s \in [0, 1]$). -/
theorem IsPosReversibleGenerator.convex_comb {π : X → ℝ} {L₀ L₁ : Matrix X X ℝ}
    (h₀ : IsPosReversibleGenerator π L₀) (h₁ : IsPosReversibleGenerator π L₁) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsPosReversibleGenerator π ((1 - s) • L₀ + s • L₁) :=
  ⟨h₀.isReversibleGenerator.convex_comb h₁.isReversibleGenerator hs,
    h₀.hasPosOffDiag.convex_comb h₁.hasPosOffDiag hs⟩
/-- Any strict convex combination $(1 - s) L_0 + s L_1$ ($s \in (0, 1)$) of a $\pi$-reversible
generator and an `IsPosReversibleGenerator` is an `IsPosReversibleGenerator`. -/
theorem IsPosReversibleGenerator.strict_convex_comb {π : X → ℝ} {L₀ L₁ : Matrix X X ℝ}
    (h₀ : IsReversibleGenerator π L₀) (h₁ : IsPosReversibleGenerator π L₁) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : IsPosReversibleGenerator π ((1 - s) • L₀ + s • L₁) :=
  ⟨h₀.convex_comb h₁.isReversibleGenerator ⟨hs.1.le, hs.2.le⟩,
    isMetzler_add_hasPosOffDiag (h₀.isMarkovGenerator.isMetzler.smul (sub_pos.mpr hs.2).le)
      (h₁.hasPosOffDiag.smul hs.1)⟩

end OffDiagAndReversible

section PiDual
variable {X : Type*} [Fintype X]

/-- The conservative $\pi$-dual $L_\pi$ of a square matrix $L$, with off-diagonal entries
$L_\pi(x, y) = (\pi(y) / \pi(x))\,L(y, x)$ ($x \ne y$) and diagonal entries chosen so every row sums
to $0$. -/
noncomputable def piDual (π : X → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  ProbabilityTheory.jumpRateMatrix (ProbabilityTheory.weightedAdjoint π L)
/-- Definitional expansion of `piDual`. -/
theorem piDual_def (π : X → ℝ) (L : Matrix X X ℝ) :
    piDual π L = ProbabilityTheory.jumpRateMatrix (ProbabilityTheory.weightedAdjoint π L) := by rfl
@[simp, grind =] theorem piDual_of_ne (π : X → ℝ) (L : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    piDual π L x y = (π y / π x) * L y x := by
  let q : X → X → ℝ := ProbabilityTheory.weightedAdjoint π L
  change ProbabilityTheory.jumpRateMatrix q x y = _
  rw [ProbabilityTheory.jumpRateMatrix_of_ne q hxy]
  exact ProbabilityTheory.weightedAdjoint_apply π L x y
/-- Diagonal entry of `piDual`. -/
theorem piDual_diag [DecidableEq X] (π : X → ℝ) (L : Matrix X X ℝ) (x : X) :
    piDual π L x x = -∑ z ∈ Finset.univ.erase x, (π z / π x) * L z x := by
  let q : X → X → ℝ := ProbabilityTheory.weightedAdjoint π L
  change ProbabilityTheory.jumpRateMatrix q x x = _
  rw [ProbabilityTheory.jumpRateMatrix_diag q x]; rfl
/-- Every row of `(piDual π L)` sums to $0$. -/
theorem sum_piDual_row (π : X → ℝ) (L : Matrix X X ℝ) (x : X) : ∑ y, piDual π L x y = 0 :=
  ProbabilityTheory.sum_jumpRateMatrix_row _ x
/-- For strictly positive weights $\pi$, the $\pi$-dual of a Markov generator is a Markov
generator. -/
theorem isMarkovGenerator_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : (piDual π L).IsMarkovGenerator := by
  let q : X → X → ℝ := ProbabilityTheory.weightedAdjoint π L
  change (ProbabilityTheory.jumpRateMatrix q).IsMarkovGenerator
  rw [isMarkovGenerator_jumpRateMatrix_iff, ProbabilityTheory.hasNonnegOffDiag_iff]
  intro x y hxy; change 0 ≤ ProbabilityTheory.weightedAdjoint π L x y
  rw [ProbabilityTheory.weightedAdjoint_apply]
  exact mul_nonneg (div_nonneg (hπ y).le (hπ x).le) (hL.offDiag hxy.symm)
/-- For strictly positive weights $\pi$, `piDual` preserves `HasPosOffDiag`. -/
theorem HasPosOffDiag.piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : HasPosOffDiag L) : HasPosOffDiag (piDual π L) := by
  intro x y hxy; rw [piDual_of_ne π L hxy]; exact mul_pos (div_pos (hπ y) (hπ x)) (hL hxy.symm)
/-- Off-diagonal flux reciprocity $\pi(x)\,L_\pi(x, y) = \pi(y)\,L(y, x)$ when $\pi(x) \ne 0$. -/
theorem mul_piDual_of_ne {π : X → ℝ} {L : Matrix X X ℝ} {x y : X} (hx : π x ≠ 0) (hxy : x ≠ y) :
    π x * piDual π L x y = π y * L y x := by rw [piDual_of_ne π L hxy]; field_simp [hx]
/-- Additivity of `piDual`. -/
theorem piDual_add (π : X → ℝ) (L₁ L₂ : Matrix X X ℝ) :
    piDual π (L₁ + L₂) = piDual π L₁ + piDual π L₂ :=
  eq_of_offDiag_eq_of_row_sum_eq
    (fun _ ↦ by simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_piDual_row, add_zero])
    (fun _ _ hxy ↦ by simp only [Matrix.add_apply, piDual_of_ne _ _ hxy, mul_add])
/-- Scalar homogeneity of `piDual`. -/
theorem piDual_smul (π : X → ℝ) (c : ℝ) (L : Matrix X X ℝ) :
    piDual π (c • L) = c • piDual π L :=
  eq_of_offDiag_eq_of_row_sum_eq
    (fun _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_piDual_row, mul_zero])
    (fun _ _ hxy ↦ by simp only [Matrix.smul_apply, smul_eq_mul, piDual_of_ne _ _ hxy]; ring)
@[simp, grind =] theorem piDual_zero (π : X → ℝ) : piDual π (0 : Matrix X X ℝ) = 0 := by
  simpa using piDual_smul π 0 (0 : Matrix X X ℝ)
/-- Involutivity $(L_\pi)_\pi = L$ for matrices with zero row sums when $\pi$ is nowhere zero. -/
theorem piDual_piDual {π : X → ℝ} (hπ : ∀ x, π x ≠ 0) {L : Matrix X X ℝ}
    (hrow : ∀ x, ∑ y, L x y = 0) : piDual π (piDual π L) = L := by
  refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [sum_piDual_row, hrow]) (fun x y hxy ↦ ?_)
  rw [piDual_of_ne _ _ hxy, piDual_of_ne _ _ hxy.symm]
  have hx := hπ x; have hy := hπ y; field_simp [hx, hy]
/-- For $\pi > 0$ and a Markov generator $L$, $L_\pi = L$ iff $L \in \mathcal{L}(\pi)$. -/
theorem piDual_eq_self_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : piDual π L = L ↔ IsReversibleGenerator π L := by
  refine ⟨fun heq ↦ ⟨hL, fun x y ↦ ?_⟩, fun hrev ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; rfl
    · calc π x * L x y = π x * piDual π L x y := by rw [heq]
        _ = π y * L y x := mul_piDual_of_ne (hπ x).ne' hxy
  · refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [sum_piDual_row, hL.row_sum])
      (fun x y hxy ↦ ?_)
    rw [piDual_of_ne π L hxy, div_mul_eq_mul_div, ← hrev.detailed_balance x y,
      mul_div_cancel_left₀ _ (hπ x).ne']
/-- Every $\pi$-reversible generator is fixed by `piDual` when $\pi > 0$. -/
theorem IsReversibleGenerator.piDual_eq {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) : piDual π L = L :=
  (piDual_eq_self_iff hπ hL.isMarkovGenerator).mpr hL
/-- When every weight $\pi(x)$ is nonzero, the conservative $\pi$-dual $L_\pi$ coincides with the
$\ell^2(\pi)$-adjoint `ProbabilityTheory.weightedAdjoint π L` if and only if $\pi L = 0$. -/
theorem piDual_eq_weightedAdjoint_iff {π : X → ℝ} (hπ : ∀ x, π x ≠ 0) {L : Matrix X X ℝ} :
    piDual π L = ProbabilityTheory.weightedAdjoint π L ↔ π ᵥ* L = 0 := by
  classical
  constructor
  · intro heq; ext x; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hdiag : piDual π L x x = ProbabilityTheory.weightedAdjoint π L x x :=
      congrFun (congrFun heq x) x
    rw [piDual_diag, ProbabilityTheory.weightedAdjoint_apply, div_self (hπ x), one_mul] at hdiag
    have hsum : π x * L x x + ∑ z ∈ Finset.univ.erase x, π z * L z x = ∑ z, π z * L z x :=
      Finset.add_sum_erase _ (fun z ↦ π z * L z x) (Finset.mem_univ x)
    have hscale : π x * ∑ z ∈ Finset.univ.erase x, (π z / π x) * L z x =
        ∑ z ∈ Finset.univ.erase x, π z * L z x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hx := hπ x; field_simp [hx]
    linarith [congrArg (π x * ·) hdiag]
  · intro hstat; refine jumpRateMatrix_eq_self_of_row_sum fun x ↦ ?_
    have hx0 : (π ᵥ* L) x = 0 := congrFun hstat x
    simp only [Matrix.vecMul, dotProduct] at hx0
    simp only [ProbabilityTheory.weightedAdjoint_apply]
    calc ∑ j, (π j / π x) * L j x
        = (π x)⁻¹ * ∑ j, π j * L j x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hx0, mul_zero]
/-- Under $\pi$-stationarity $\pi L = 0$ and $\pi \ne 0$, $L_\pi$ equals the $\ell^2(\pi)$-adjoint
`ProbabilityTheory.weightedAdjoint π L`. -/
theorem piDual_eq_weightedAdjoint_of_stationary {π : X → ℝ} (hπ : ∀ x, π x ≠ 0)
    {L : Matrix X X ℝ} (hstat : π ᵥ* L = 0) :
    piDual π L = ProbabilityTheory.weightedAdjoint π L :=
  (piDual_eq_weightedAdjoint_iff hπ).mpr hstat
/-- Adjoint identity $\langle L u, v \rangle_\pi = \langle u, L_\pi v \rangle_\pi$ in $\ell^2(\pi)$
for any $\pi$-stationary matrix $L$ when $\pi$ is nowhere zero. -/
theorem l2Inner_mulVec_piDual_of_stationary {π : X → ℝ} (hπ : ∀ x, π x ≠ 0)
    {L : Matrix X X ℝ} (hstat : π ᵥ* L = 0) (u v : X → ℝ) :
    ProbabilityTheory.l2Inner π (L *ᵥ u) v =
      ProbabilityTheory.l2Inner π u (piDual π L *ᵥ v) := by
  rw [piDual_eq_weightedAdjoint_of_stationary hπ hstat,
    ProbabilityTheory.l2Inner_mulVec_eq_weightedAdjoint hπ]

end PiDual

/-! ### 3. Generator $f$-divergences, convexity, projections, and bisection theorems -/

section GenFDiv
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Generator $f$-divergence $D_f(M \Vert L) = \sum_x \pi(x) \sum_{y \ne x} L(x, y)\,
f(M(x, y) / L(x, y))$ between square matrices $M, L$, adopting the convention
$0 \cdot f(a / 0) = 0$. -/
noncomputable def genFDiv (π : X → ℝ) (f : ℝ → ℝ) (M L : Matrix X X ℝ) : ℝ :=
  ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, L x y * f (M x y / L x y)
/-- Definitional expansion of `genFDiv`. -/
theorem genFDiv_def (π : X → ℝ) (f : ℝ → ℝ) (M L : Matrix X X ℝ) :
    genFDiv π f M L = ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, L x y * f (M x y / L x y) := by rfl
/-- Midpoint generator $f$-divergence $\overline{D}_f(L \Vert M) =
D_f\bigl(L \big\Vert \frac{1}{2}(L + M)\bigr)$. -/
noncomputable def genFDivBar (π : X → ℝ) (f : ℝ → ℝ) (L M : Matrix X X ℝ) : ℝ :=
  genFDiv π f L ((1 / 2 : ℝ) • (L + M))
/-- Definitional expansion of `genFDivBar`. -/
theorem genFDivBar_def (π : X → ℝ) (f : ℝ → ℝ) (L M : Matrix X X ℝ) :
    genFDivBar π f L M = genFDiv π f L ((1 / 2 : ℝ) • (L + M)) := by rfl
/-- `genFDiv` depends only on the off-diagonal entries of $M$ and $L$. -/
theorem genFDiv_congr_offDiag (π : X → ℝ) (f : ℝ → ℝ) {M₁ M₂ L₁ L₂ : Matrix X X ℝ}
    (hM : ∀ ⦃x y : X⦄, x ≠ y → M₁ x y = M₂ x y)
    (hL : ∀ ⦃x y : X⦄, x ≠ y → L₁ x y = L₂ x y) :
    genFDiv π f M₁ L₁ = genFDiv π f M₂ L₂ := by
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (π x * ·) <| Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm; rw [hM hxy, hL hxy]
/-- On `HasPosOffDiag` matrices, `genFDiv` depends only on $f$ restricted to
$(0, \infty)$. -/
theorem genFDiv_congr_pos (π : X → ℝ) {f₁ f₂ : ℝ → ℝ} (hf : ∀ ⦃t : ℝ⦄, 0 < t → f₁ t = f₂ t)
    {M L : Matrix X X ℝ} (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    genFDiv π f₁ M L = genFDiv π f₂ M L := by
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (π x * ·) <| Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm; rw [hf (div_pos (hM hxy) (hL hxy))]
@[simp, grind =] theorem genFDiv_zero_right (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ) :
    genFDiv π f L 0 = 0 := by simp [genFDiv_def]
/-- If $f(1) = 0$, then $D_f(L \Vert L) = 0$ for every matrix $L$. -/
theorem genFDiv_self (π : X → ℝ) {f : ℝ → ℝ} (hf1 : f 1 = 0) (L : Matrix X X ℝ) :
    genFDiv π f L L = 0 := by
  rw [genFDiv_def]; refine Finset.sum_eq_zero fun x _ ↦ ?_
  suffices ∑ y ∈ Finset.univ.erase x, L x y * f (L x y / L x y) = 0 by rw [this, mul_zero]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases h0 : L x y = 0 <;> [simp [h0]; rw [div_self h0, hf1, mul_zero]]
/-- If $f(1) = 0$, then $\overline{D}_f(L \Vert L) = 0$ for every matrix $L$. -/
theorem genFDivBar_self (π : X → ℝ) {f : ℝ → ℝ} (hf1 : f 1 = 0) (L : Matrix X X ℝ) :
    genFDivBar π f L L = 0 := by
  rw [genFDivBar_def, show (1 / 2 : ℝ) • (L + L) = L by ext x y; simp; ring]
  exact genFDiv_self π hf1 L
/-- Nonnegativity $0 \le D_f(M \Vert L)$ for Markov generators $M, L$, nonnegative weights $\pi$,
and $f \ge 0$ on $[0, \infty)$. -/
theorem genFDiv_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {M L : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator) {f : ℝ → ℝ}
    (hf : ∀ t ≥ 0, 0 ≤ f t) : 0 ≤ genFDiv π f M L := by
  rw [genFDiv_def]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) <| Finset.sum_nonneg fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  exact mul_nonneg (hL.offDiag hxy) (hf _ (div_nonneg (hM.offDiag hxy) (hL.offDiag hxy)))
/-- Nonnegativity $0 \le D_f(M \Vert L)$ for `HasPosOffDiag` matrices $M, L$, nonnegative weights
$\pi$, and $f \ge 0$ on $(0, \infty)$. -/
theorem genFDiv_nonneg_of_posOffDiag {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {M L : Matrix X X ℝ}
    (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) {f : ℝ → ℝ} (hf : ∀ t > 0, 0 ≤ f t) :
    0 ≤ genFDiv π f M L := by
  rw [genFDiv_def]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) <| Finset.sum_nonneg fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  exact mul_nonneg (hL hxy).le (hf _ (div_pos (hM hxy) (hL hxy)))
/-- Faithfulness of $D_f(M \Vert L)$ on positive off-diagonal Markov generators: when $\pi > 0$,
$f(1) = 0$, and $f(t) > 0$ for all $t > 0$ with $t \ne 1$, $D_f(M \Vert L) = 0 \iff M = L$. -/
theorem genFDiv_eq_zero_iff_of_posOffDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {M L : Matrix X X ℝ} (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator)
    (hM_pos : HasPosOffDiag M) (hL_pos : HasPosOffDiag L) {f : ℝ → ℝ} (hf1 : f 1 = 0)
    (hf_pos : ∀ t > 0, t ≠ 1 → 0 < f t) : genFDiv π f M L = 0 ↔ M = L := by
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by
    by_cases ht1 : t = 1 <;> [exact ht1 ▸ hf1.symm.le; exact (hf_pos t ht ht1).le]
  refine ⟨fun hzero ↦ ?_, fun heq ↦ heq ▸ genFDiv_self π hf1 L⟩
  rw [genFDiv_def] at hzero
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg (hπ x).le <|
    Finset.sum_nonneg fun y hy ↦ by
      have hxy := (Finset.ne_of_mem_erase hy).symm
      exact mul_nonneg (hL_pos hxy).le (hf_nn _ (div_pos (hM_pos hxy) (hL_pos hxy)))).mp hzero
  refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [hM.row_sum, hL.row_sum]) (fun x y hxy ↦ ?_)
  have hx := (mul_eq_zero.mp (houter x (Finset.mem_univ x))).resolve_left (hπ x).ne'
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦ by
    have hxz := (Finset.ne_of_mem_erase hz).symm
    exact mul_nonneg (hL_pos hxz).le (hf_nn _ (div_pos (hM_pos hxz) (hL_pos hxz)))).mp hx
  have hterm := hinner y (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
  have hf0 : f (M x y / L x y) = 0 := (mul_eq_zero.mp hterm).resolve_left (hL_pos hxy).ne'
  have hdiv1 : M x y / L x y = 1 := by
    by_contra hne; exact (hf_pos _ (div_pos (hM_pos hxy) (hL_pos hxy)) hne).ne' hf0
  exact (div_eq_one_iff_eq (hL_pos hxy).ne').mp hdiv1

/-- Conjugate duality $D_f(M \Vert L) = D_{f^*}(L \Vert M)$ for Markov generators with matching
off-diagonal zero sets. -/
theorem genFDiv_eq_starConjugate_of_support_eq (π : X → ℝ) (f : ℝ → ℝ) {M L : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator)
    (hsupp : ∀ x y, x ≠ y → (L x y = 0 ↔ M x y = 0)) :
    genFDiv π f M L = genFDiv π (starConjugate f) L M := by
  simp only [genFDiv_def]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (π x * ·) <| Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  by_cases hL0 : L x y = 0
  · have hM0 : M x y = 0 := (hsupp x y hxy).mp hL0; simp [hL0, hM0]
  · have hM0 : M x y ≠ 0 := mt (hsupp x y hxy).mpr hL0
    have hL_pos : 0 < L x y := lt_of_le_of_ne (hL.offDiag hxy) (Ne.symm hL0)
    have hM_pos : 0 < M x y := lt_of_le_of_ne (hM.offDiag hxy) (Ne.symm hM0)
    rw [starConjugate_of_pos f (div_pos hL_pos hM_pos), one_div_div,
      ← mul_assoc, mul_div_cancel₀ _ hM0]
/-- Conjugate duality $D_f(M \Vert L) = D_{f^*}(L \Vert M)$ on `HasPosOffDiag` matrices. -/
theorem genFDiv_eq_starConjugate (π : X → ℝ) (f : ℝ → ℝ) {M L : Matrix X X ℝ}
    (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    genFDiv π f M L = genFDiv π (starConjugate f) L M := by
  simp only [genFDiv_def]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (π x * ·) <| Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  rw [starConjugate_of_pos f (div_pos (hL hxy) (hM hxy)), one_div_div,
    ← mul_assoc, mul_div_cancel₀ _ (hM hxy).ne']
/-- Symmetry $D_f(M \Vert L) = D_f(L \Vert M)$ on `HasPosOffDiag` matrices when $f$ is
self-conjugate on $(0, \infty)$. -/
theorem genFDiv_comm_of_selfConjugate (π : X → ℝ) {f : ℝ → ℝ}
    (hf : ∀ t > 0, starConjugate f t = f t) {M L : Matrix X X ℝ}
    (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    genFDiv π f M L = genFDiv π f L M := by
  rw [genFDiv_eq_starConjugate π f hM hL]
  exact genFDiv_congr_pos π (fun t ht ↦ hf t ht) hL hM

/-- Joint convexity of `genFDiv` on `HasPosOffDiag` matrices when $f$ is convex on
$(0, \infty)$ and $\pi \ge 0$. -/
theorem genFDiv_convex {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) {M₁ M₂ L₁ L₂ : Matrix X X ℝ}
    (hM₁ : HasPosOffDiag M₁) (hM₂ : HasPosOffDiag M₂)
    (hL₁ : HasPosOffDiag L₁) (hL₂ : HasPosOffDiag L₂)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    genFDiv π f (u • M₁ + v • M₂) (u • L₁ + v • L₂) ≤
      u * genFDiv π f M₁ L₁ + v * genFDiv π f M₂ L₂ := by
  rw [genFDiv_def, genFDiv_def, genFDiv_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [show u * (π x * ∑ y ∈ Finset.univ.erase x, L₁ x y * f (M₁ x y / L₁ x y)) +
        v * (π x * ∑ y ∈ Finset.univ.erase x, L₂ x y * f (M₂ x y / L₂ x y)) =
      π x * (u * ∑ y ∈ Finset.univ.erase x, L₁ x y * f (M₁ x y / L₁ x y) +
        v * ∑ y ∈ Finset.univ.erase x, L₂ x y * f (M₂ x y / L₂ x y)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (hπ x)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
  exact mul_apply_div_le_of_convexOn_Ioi hf (hM₁ hxy) (hM₂ hxy) (hL₁ hxy) (hL₂ hxy) hu hv huv
/-- Left-argument convexity of `genFDiv` on `HasPosOffDiag` matrices. -/
theorem genFDiv_convex_left_comb {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) {M₁ M₂ L : Matrix X X ℝ}
    (hM₁ : HasPosOffDiag M₁) (hM₂ : HasPosOffDiag M₂) (hL : HasPosOffDiag L)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    genFDiv π f (u • M₁ + v • M₂) L ≤ u * genFDiv π f M₁ L + v * genFDiv π f M₂ L := by
  have hcomb : u • L + v • L = L := by rw [← add_smul, huv, one_smul]
  simpa [hcomb] using genFDiv_convex hπ hf hM₁ hM₂ hL hL hu hv huv
/-- Right-argument convexity of `genFDiv` on `HasPosOffDiag` matrices. -/
theorem genFDiv_convex_right_comb {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) {M L₁ L₂ : Matrix X X ℝ}
    (hM : HasPosOffDiag M) (hL₁ : HasPosOffDiag L₁) (hL₂ : HasPosOffDiag L₂)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    genFDiv π f M (u • L₁ + v • L₂) ≤ u * genFDiv π f M L₁ + v * genFDiv π f M L₂ := by
  have hcomb : u • M + v • M = M := by rw [← add_smul, huv, one_smul]
  simpa [hcomb] using genFDiv_convex hπ hf hM hM hL₁ hL₂ hu hv huv
/-- Midpoint right convexity $D_f\bigl(L \big\Vert \frac{1}{2}(L + M)\bigr) \le
\frac{1}{2}\bigl(D_f(L \Vert L) + D_f(L \Vert M)\bigr)$ on `HasPosOffDiag` matrices. -/
theorem genFDiv_convex_right {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) {L M : Matrix X X ℝ}
    (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) :
    genFDiv π f L ((1 / 2 : ℝ) • (L + M)) ≤
      (1 / 2 : ℝ) * (genFDiv π f L L + genFDiv π f L M) := by
  have h := genFDiv_convex_right_comb hπ hf hL hL hM
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [smul_add]; linarith
/-- Upper bound $\overline{D}_f(L \Vert M) \le \frac{1}{2}\,D_f(L \Vert M)$ when $f$ is convex on
$(0, \infty)$ with $f(1) = 0$. -/
theorem genFDivBar_le_half_genFDiv {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {L M : Matrix X X ℝ}
    (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) :
    genFDivBar π f L M ≤ (1 / 2 : ℝ) * genFDiv π f L M := by
  have h := genFDiv_convex_right hπ hf hL hM
  rwa [genFDiv_self π hf1 L, zero_add] at h

/-! ### 4. Reversible $f$-projections and $f^*$-projections -/

/-- Interior $f$-projection of $L$ onto positive off-diagonal $\pi$-reversible generators:
$M_0 \in \arg\min_{M \in \mathcal{L}_+(\pi)} D_f(M \Vert L)$. -/
@[expose] def IsGenFProj (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) : Prop :=
  IsPosReversibleGenerator π M₀ ∧
    ∀ M, IsPosReversibleGenerator π M → genFDiv π f M₀ L ≤ genFDiv π f M L
/-- Definitional expansion of `IsGenFProj`. -/
theorem isGenFProj_def (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) :
    IsGenFProj π f L M₀ ↔
      IsPosReversibleGenerator π M₀ ∧
        ∀ M, IsPosReversibleGenerator π M → genFDiv π f M₀ L ≤ genFDiv π f M L := by rfl
@[simp, grind =] theorem isGenFProj_iff {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ} :
    IsGenFProj π f L M₀ ↔
      IsPosReversibleGenerator π M₀ ∧
        ∀ M, IsPosReversibleGenerator π M → genFDiv π f M₀ L ≤ genFDiv π f M L := by rfl

/-- Unique interior $f$-projection of $L$ onto positive off-diagonal $\pi$-reversible generators. -/
@[expose] def IsUniqueGenFProj (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) : Prop :=
  IsPosReversibleGenerator π M₀ ∧
    ∀ M, IsPosReversibleGenerator π M →
      genFDiv π f M₀ L ≤ genFDiv π f M L ∧ (genFDiv π f M L = genFDiv π f M₀ L ↔ M = M₀)
/-- Definitional expansion of `IsUniqueGenFProj`. -/
theorem isUniqueGenFProj_def (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) :
    IsUniqueGenFProj π f L M₀ ↔
      IsPosReversibleGenerator π M₀ ∧
        ∀ M, IsPosReversibleGenerator π M →
          genFDiv π f M₀ L ≤ genFDiv π f M L ∧ (genFDiv π f M L = genFDiv π f M₀ L ↔ M = M₀) :=
  by rfl
@[simp, grind =] theorem isUniqueGenFProj_iff {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ} :
    IsUniqueGenFProj π f L M₀ ↔
      IsPosReversibleGenerator π M₀ ∧
        ∀ M, IsPosReversibleGenerator π M →
          genFDiv π f M₀ L ≤ genFDiv π f M L ∧ (genFDiv π f M L = genFDiv π f M₀ L ↔ M = M₀) :=
  by rfl
/-- Every unique $f$-projection is an $f$-projection. -/
theorem IsUniqueGenFProj.isGenFProj {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ}
    (h : IsUniqueGenFProj π f L M₀) : IsGenFProj π f L M₀ := ⟨h.1, fun M hM ↦ (h.2 M hM).1⟩
/-- Any $f$-projection coincides with a unique $f$-projection. -/
theorem IsUniqueGenFProj.eq_of_isGenFProj {π : X → ℝ} {f : ℝ → ℝ} {L M₀ M₁ : Matrix X X ℝ}
    (h₀ : IsUniqueGenFProj π f L M₀) (h₁ : IsGenFProj π f L M₁) : M₁ = M₀ :=
  (h₀.2 M₁ h₁.1).2.mp (le_antisymm (h₁.2 M₀ h₀.1) (h₀.2 M₁ h₁.1).1)
/-- Uniqueness of `IsUniqueGenFProj`. -/
theorem IsUniqueGenFProj.eq {π : X → ℝ} {f : ℝ → ℝ} {L M₀ M₁ : Matrix X X ℝ}
    (h₀ : IsUniqueGenFProj π f L M₀) (h₁ : IsUniqueGenFProj π f L M₁) : M₀ = M₁ :=
  (h₀.eq_of_isGenFProj h₁.isGenFProj).symm

/-- Interior $f^*$-projection of $L$ onto positive off-diagonal $\pi$-reversible generators:
$M_0 \in \arg\min_{M \in \mathcal{L}_+(\pi)} D_f(L \Vert M)$. -/
@[expose] def IsGenFStarProj (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) : Prop :=
  IsPosReversibleGenerator π M₀ ∧
    ∀ M, IsPosReversibleGenerator π M → genFDiv π f L M₀ ≤ genFDiv π f L M
/-- Definitional expansion of `IsGenFStarProj`. -/
theorem isGenFStarProj_def (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) :
    IsGenFStarProj π f L M₀ ↔
      IsPosReversibleGenerator π M₀ ∧
        ∀ M, IsPosReversibleGenerator π M → genFDiv π f L M₀ ≤ genFDiv π f L M := by rfl
@[simp, grind =] theorem isGenFStarProj_iff {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ} :
    IsGenFStarProj π f L M₀ ↔
      IsPosReversibleGenerator π M₀ ∧
        ∀ M, IsPosReversibleGenerator π M → genFDiv π f L M₀ ≤ genFDiv π f L M := by rfl

/-- Unique interior $f^*$-projection of $L$ onto positive off-diagonal $\pi$-reversible
generators. -/
@[expose] def IsUniqueGenFStarProj (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) : Prop :=
  IsPosReversibleGenerator π M₀ ∧
    ∀ M, IsPosReversibleGenerator π M →
      genFDiv π f L M₀ ≤ genFDiv π f L M ∧ (genFDiv π f L M = genFDiv π f L M₀ ↔ M = M₀)
/-- Definitional expansion of `IsUniqueGenFStarProj`. -/
theorem isUniqueGenFStarProj_def (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) :
    IsUniqueGenFStarProj π f L M₀ ↔
      IsPosReversibleGenerator π M₀ ∧
        ∀ M, IsPosReversibleGenerator π M →
          genFDiv π f L M₀ ≤ genFDiv π f L M ∧ (genFDiv π f L M = genFDiv π f L M₀ ↔ M = M₀) :=
  by rfl
@[simp, grind =] theorem isUniqueGenFStarProj_iff {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ} :
    IsUniqueGenFStarProj π f L M₀ ↔
      IsPosReversibleGenerator π M₀ ∧
        ∀ M, IsPosReversibleGenerator π M →
          genFDiv π f L M₀ ≤ genFDiv π f L M ∧ (genFDiv π f L M = genFDiv π f L M₀ ↔ M = M₀) :=
  by rfl
/-- Every unique $f^*$-projection is an $f^*$-projection. -/
theorem IsUniqueGenFStarProj.isGenFStarProj {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ}
    (h : IsUniqueGenFStarProj π f L M₀) : IsGenFStarProj π f L M₀ := ⟨h.1, fun M hM ↦ (h.2 M hM).1⟩
/-- Any $f^*$-projection coincides with a unique $f^*$-projection. -/
theorem IsUniqueGenFStarProj.eq_of_isGenFStarProj {π : X → ℝ} {f : ℝ → ℝ}
    {L M₀ M₁ : Matrix X X ℝ} (h₀ : IsUniqueGenFStarProj π f L M₀)
    (h₁ : IsGenFStarProj π f L M₁) : M₁ = M₀ :=
  (h₀.2 M₁ h₁.1).2.mp (le_antisymm (h₁.2 M₀ h₀.1) (h₀.2 M₁ h₁.1).1)
/-- Uniqueness of `IsUniqueGenFStarProj`. -/
theorem IsUniqueGenFStarProj.eq {π : X → ℝ} {f : ℝ → ℝ} {L M₀ M₁ : Matrix X X ℝ}
    (h₀ : IsUniqueGenFStarProj π f L M₀) (h₁ : IsUniqueGenFStarProj π f L M₁) : M₀ = M₁ :=
  (h₀.eq_of_isGenFStarProj h₁.isGenFStarProj).symm

/-- Unrestricted $f$-projection over the full cone $\mathcal{L}(\pi)$ (including boundary
generators with zero off-diagonal entries). -/
@[expose] def IsUnrestrictedGenFProj (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) : Prop :=
  IsReversibleGenerator π M₀ ∧
    ∀ M, IsReversibleGenerator π M → genFDiv π f M₀ L ≤ genFDiv π f M L
/-- Definitional expansion of `IsUnrestrictedGenFProj`. -/
theorem isUnrestrictedGenFProj_def (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) :
    IsUnrestrictedGenFProj π f L M₀ ↔
      IsReversibleGenerator π M₀ ∧
        ∀ M, IsReversibleGenerator π M → genFDiv π f M₀ L ≤ genFDiv π f M L := by rfl
@[simp, grind =]
theorem isUnrestrictedGenFProj_iff {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ} :
    IsUnrestrictedGenFProj π f L M₀ ↔
      IsReversibleGenerator π M₀ ∧
        ∀ M, IsReversibleGenerator π M → genFDiv π f M₀ L ≤ genFDiv π f M L := by rfl

/-- Unrestricted $f^*$-projection over the full cone $\mathcal{L}(\pi)$ (including boundary
generators with zero off-diagonal entries). -/
@[expose] def IsUnrestrictedGenFStarProj (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) : Prop :=
  IsReversibleGenerator π M₀ ∧
    ∀ M, IsReversibleGenerator π M → genFDiv π f L M₀ ≤ genFDiv π f L M
/-- Definitional expansion of `IsUnrestrictedGenFStarProj`. -/
theorem isUnrestrictedGenFStarProj_def (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) :
    IsUnrestrictedGenFStarProj π f L M₀ ↔
      IsReversibleGenerator π M₀ ∧
        ∀ M, IsReversibleGenerator π M → genFDiv π f L M₀ ≤ genFDiv π f L M := by rfl
@[simp, grind =]
theorem isUnrestrictedGenFStarProj_iff {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ} :
    IsUnrestrictedGenFStarProj π f L M₀ ↔
      IsReversibleGenerator π M₀ ∧
        ∀ M, IsReversibleGenerator π M → genFDiv π f L M₀ ≤ genFDiv π f L M := by rfl
/-- Boundary zero-trap witness: under the $0 \cdot f(a / 0) = 0$ convention, the zero generator
$0 \in \mathcal{L}(\pi)$ minimizes $M \mapsto D_f(L \Vert M)$ over all of $\mathcal{L}(\pi)$
whenever $\pi \ge 0$, $L$ is a Markov generator, and $f \ge 0$ on $[0, \infty)$. -/
theorem isUnrestrictedGenFStarProj_zero {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {f : ℝ → ℝ}
    (hf : ∀ t ≥ 0, 0 ≤ f t) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsUnrestrictedGenFStarProj π f L 0 :=
  ⟨isReversibleGenerator_zero π, fun M hM ↦ by
    rw [genFDiv_zero_right]; exact genFDiv_nonneg hπ hL hM.isMarkovGenerator hf⟩

/-- Conjugate transfer between $f^*$-projections for $f$ and $f$-projections for $f^*$ when $L$ has
strictly positive off-diagonal entries. -/
theorem isGenFStarProj_iff_starConjugate {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ}
    (hL : HasPosOffDiag L) :
    IsGenFStarProj π f L M₀ ↔ IsGenFProj π (starConjugate f) L M₀ := by
  simp only [isGenFStarProj_iff, isGenFProj_iff]
  refine and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ ?_
  rw [genFDiv_eq_starConjugate π f hL hM₀.hasPosOffDiag,
    genFDiv_eq_starConjugate π f hL hM.hasPosOffDiag]
/-- Conjugate transfer between unique $f^*$-projections for $f$ and unique $f$-projections for
$f^*$ when $L$ has strictly positive off-diagonal entries. -/
theorem isUniqueGenFStarProj_iff_starConjugate {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ}
    (hL : HasPosOffDiag L) :
    IsUniqueGenFStarProj π f L M₀ ↔ IsUniqueGenFProj π (starConjugate f) L M₀ := by
  simp only [isUniqueGenFStarProj_iff, isUniqueGenFProj_iff]
  refine and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ ?_
  rw [genFDiv_eq_starConjugate π f hL hM₀.hasPosOffDiag,
    genFDiv_eq_starConjugate π f hL hM.hasPosOffDiag]
/-- Conjugate transfer from unique $f$-projections for $f$ to unique $f^*$-projections for $f^*$. -/
theorem isUniqueGenFProj_iff_starConjugate {π : X → ℝ} {f : ℝ → ℝ} {L M₀ : Matrix X X ℝ}
    (hL : HasPosOffDiag L) :
    IsUniqueGenFProj π f L M₀ ↔ IsUniqueGenFStarProj π (starConjugate f) L M₀ := by
  rw [isUniqueGenFStarProj_iff_starConjugate hL]; simp only [isUniqueGenFProj_iff]
  refine and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ ?_
  rw [genFDiv_congr_pos π (fun t ht ↦ starConjugate_starConjugate_of_pos f ht)
      hM₀.hasPosOffDiag hL,
    genFDiv_congr_pos π (fun t ht ↦ starConjugate_starConjugate_of_pos f ht)
      hM.hasPosOffDiag hL]
/-- Deduction of unique $f$-projection optimality from the Pythagorean identity
$D_f(M \Vert L) = D_f(M \Vert M_0) + D_f(M_0 \Vert L)$. -/
theorem isUniqueGenFProj_of_pythagorean {π : X → ℝ} (hπ : ∀ x, 0 < π x) {f : ℝ → ℝ}
    (hf1 : f 1 = 0) (hf_pos : ∀ t > 0, t ≠ 1 → 0 < f t) {L M₀ : Matrix X X ℝ}
    (hM₀ : IsPosReversibleGenerator π M₀)
    (hpyth : ∀ M, IsPosReversibleGenerator π M →
      genFDiv π f M L = genFDiv π f M M₀ + genFDiv π f M₀ L) :
    IsUniqueGenFProj π f L M₀ := by
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by
    by_cases ht1 : t = 1 <;> [exact ht1 ▸ hf1.symm.le; exact (hf_pos t ht ht1).le]
  refine ⟨hM₀, fun M hM ↦ ?_⟩
  have hnn : 0 ≤ genFDiv π f M M₀ :=
    genFDiv_nonneg_of_posOffDiag (fun x ↦ (hπ x).le) hM.hasPosOffDiag hM₀.hasPosOffDiag hf_nn
  have hp := hpyth M hM
  refine ⟨by linarith, ?_⟩
  rw [hp, add_eq_right]
  exact genFDiv_eq_zero_iff_of_posOffDiag hπ hM.isMarkovGenerator hM₀.isMarkovGenerator
    hM.hasPosOffDiag hM₀.hasPosOffDiag hf1 hf_pos
/-- Deduction of unique $f^*$-projection optimality from the Pythagorean identity
$D_f(L \Vert M) = D_f(L \Vert M_0) + D_f(M_0 \Vert M)$. -/
theorem isUniqueGenFStarProj_of_pythagorean {π : X → ℝ} (hπ : ∀ x, 0 < π x) {f : ℝ → ℝ}
    (hf1 : f 1 = 0) (hf_pos : ∀ t > 0, t ≠ 1 → 0 < f t) {L M₀ : Matrix X X ℝ}
    (hM₀ : IsPosReversibleGenerator π M₀)
    (hpyth : ∀ M, IsPosReversibleGenerator π M →
      genFDiv π f L M = genFDiv π f L M₀ + genFDiv π f M₀ M) :
    IsUniqueGenFStarProj π f L M₀ := by
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by
    by_cases ht1 : t = 1 <;> [exact ht1 ▸ hf1.symm.le; exact (hf_pos t ht ht1).le]
  refine ⟨hM₀, fun M hM ↦ ?_⟩
  have hnn : 0 ≤ genFDiv π f M₀ M :=
    genFDiv_nonneg_of_posOffDiag (fun x ↦ (hπ x).le) hM₀.hasPosOffDiag hM.hasPosOffDiag hf_nn
  have hp := hpyth M hM
  refine ⟨by linarith, ?_⟩
  rw [hp, add_eq_left]
  exact (genFDiv_eq_zero_iff_of_posOffDiag hπ hM₀.isMarkovGenerator hM.isMarkovGenerator
    hM₀.hasPosOffDiag hM.hasPosOffDiag hf1 hf_pos).trans eq_comm

/-! ### 5. Bisection properties for $D_f$ and $\overline{D}_f$ -/

private lemma sum_erase_comm (g : X → X → ℝ) :
    ∑ x : X, ∑ y ∈ Finset.univ.erase x, g x y = ∑ x : X, ∑ y ∈ Finset.univ.erase x, g y x := by
  have hfilter (x : X) (h : X → ℝ) :
      ∑ y ∈ Finset.univ.erase x, h y = ∑ y : X, if x = y then 0 else h y := by
    rw [← Finset.add_sum_erase Finset.univ (fun y ↦ if x = y then 0 else h y) (Finset.mem_univ x)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.ne_of_mem_erase hy).symm]
  simp_rw [hfilter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

/-- **Bisection property of $D_f$**: for strictly positive weights $\pi$ and arbitrary square
matrices $L, M$, $D_f(L \Vert M) = D_f(L_\pi \Vert M_\pi)$. -/
theorem genFDiv_piDual_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L M : Matrix X X ℝ) :
    genFDiv π f L M = genFDiv π f (piDual π L) (piDual π M) := by
  rw [genFDiv_def, genFDiv_def]; simp_rw [Finset.mul_sum]
  rw [sum_erase_comm (fun x y ↦ π x * (piDual π M x y * f (piDual π L x y / piDual π M x y)))]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
  have hyx : y ≠ x := Finset.ne_of_mem_erase hy
  have hrat : piDual π L y x / piDual π M y x = L x y / M x y := by
    rw [piDual_of_ne π L hyx, piDual_of_ne π M hyx]
    exact mul_div_mul_left _ _ (div_ne_zero (hπ x).ne' (hπ y).ne')
  have hflux : π y * piDual π M y x = π x * M x y := mul_piDual_of_ne (hπ y).ne' hyx
  calc π x * (M x y * f (L x y / M x y))
      = (π x * M x y) * f (L x y / M x y) := (mul_assoc _ _ _).symm
    _ = (π y * piDual π M y x) * f (piDual π L y x / piDual π M y x) := by rw [← hflux, hrat]
    _ = π y * (piDual π M y x * f (piDual π L y x / piDual π M y x)) := mul_assoc _ _ _
/-- Left bisection property of $D_f$: if $M \in \mathcal{L}(\pi)$ and $\pi > 0$, then
$D_f(L \Vert M) = D_f(L_\pi \Vert M)$. -/
theorem genFDiv_piDual_left_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L : Matrix X X ℝ) {M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) :
    genFDiv π f L M = genFDiv π f (piDual π L) M := by
  rw [genFDiv_piDual_piDual hπ f L M, hM.piDual_eq hπ]
/-- Right bisection property of $D_f$: if $M \in \mathcal{L}(\pi)$ and $\pi > 0$, then
$D_f(M \Vert L) = D_f(M \Vert L_\pi)$. -/
theorem genFDiv_piDual_right_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    {M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) (L : Matrix X X ℝ) :
    genFDiv π f M L = genFDiv π f M (piDual π L) := by
  rw [genFDiv_piDual_piDual hπ f M L, hM.piDual_eq hπ]
/-- Stationary $\ell^2(\pi)$-adjoint left bisection: if $M \in \mathcal{L}(\pi)$, $\pi > 0$, and
$\pi L = 0$, then $D_f(L \Vert M) = D_f(L^* \Vert M)$. -/
theorem genFDiv_weightedAdjoint_left_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    {L M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) (hstat : π ᵥ* L = 0) :
    genFDiv π f L M = genFDiv π f (ProbabilityTheory.weightedAdjoint π L) M := by
  rw [← piDual_eq_weightedAdjoint_of_stationary (fun x ↦ (hπ x).ne') hstat]
  exact genFDiv_piDual_left_of_reversible hπ f L hM
/-- Stationary $\ell^2(\pi)$-adjoint right bisection: if $M \in \mathcal{L}(\pi)$, $\pi > 0$, and
$\pi L = 0$, then $D_f(M \Vert L) = D_f(M \Vert L^*)$. -/
theorem genFDiv_weightedAdjoint_right_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    {M L : Matrix X X ℝ} (hM : IsReversibleGenerator π M) (hstat : π ᵥ* L = 0) :
    genFDiv π f M L = genFDiv π f M (ProbabilityTheory.weightedAdjoint π L) := by
  rw [← piDual_eq_weightedAdjoint_of_stationary (fun x ↦ (hπ x).ne') hstat]
  exact genFDiv_piDual_right_of_reversible hπ f hM L
/-- General affine/convex-combination bisection: for $\pi > 0$ and any $\theta \in \mathbb{R}$,
$D_f(L \Vert (1 - \theta) L + \theta M) = D_f(L_\pi \Vert (1 - \theta) L_\pi + \theta M_\pi)$. -/
theorem genFDiv_convexComb_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ) (θ : ℝ)
    (L M : Matrix X X ℝ) :
    genFDiv π f L ((1 - θ) • L + θ • M) =
      genFDiv π f (piDual π L) ((1 - θ) • piDual π L + θ • piDual π M) := by
  rw [genFDiv_piDual_piDual hπ f L ((1 - θ) • L + θ • M), piDual_add, piDual_smul, piDual_smul]
/-- **Bisection property of $\overline{D}_f$**: for strictly positive weights $\pi$ and arbitrary
square matrices $L, M$, $\overline{D}_f(L \Vert M) = \overline{D}_f(L_\pi \Vert M_\pi)$. -/
theorem genFDivBar_piDual_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L M : Matrix X X ℝ) :
    genFDivBar π f L M = genFDivBar π f (piDual π L) (piDual π M) := by
  rw [genFDivBar_def, genFDivBar_def, genFDiv_piDual_piDual hπ f L, piDual_smul, piDual_add]
/-- Left bisection property of $\overline{D}_f$: if $M \in \mathcal{L}(\pi)$ and $\pi > 0$, then
$\overline{D}_f(L \Vert M) = \overline{D}_f(L_\pi \Vert M)$. -/
theorem genFDivBar_piDual_left_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L : Matrix X X ℝ) {M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) :
    genFDivBar π f L M = genFDivBar π f (piDual π L) M := by
  rw [genFDivBar_piDual_piDual hπ f L M, hM.piDual_eq hπ]

end GenFDiv

/-! ### 6. Intended-domain non-vacuity benchmark on `Fin 3` -/

section Benchmark

/-- Biased continuous-time 3-cycle generator on `Fin 3` with jump rate $2$ for $x \to x + 1$ and
jump rate $1$ for $x \to x + 2$: $\pi$-stationary for the uniform distribution, positive
off-diagonal, and genuinely non-reversible. -/
@[expose] def cyclicGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun x y ↦ if x = y then -3 else if y = x + 1 then 2 else 1

/-- Non-vacuity witness: `cyclicGeneratorFinThree` is a uniformly stationary, positive-off-diagonal,
non-reversible Markov generator on `Fin 3` whose additive symmetrization with its $\pi$-dual is an
`IsPosReversibleGenerator`. -/
theorem cyclicGeneratorFinThree_properties :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let L := cyclicGeneratorFinThree
    ProbabilityTheory.IsProbDist π ∧ (∀ x, 0 < π x) ∧
      L.IsMarkovGenerator ∧ HasPosOffDiag L ∧ π ᵥ* L = 0 ∧
      ¬ IsReversibleGenerator π L ∧
      IsPosReversibleGenerator π ((1 / 2 : ℝ) • (L + piDual π L)) := by
  have hπ_pos : ∀ x : Fin 3, 0 < (1 / 3 : ℝ) := fun _ ↦ by norm_num
  have hpos : HasPosOffDiag cyclicGeneratorFinThree := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [cyclicGeneratorFinThree]
  have hL : cyclicGeneratorFinThree.IsMarkovGenerator :=
    ⟨hpos.isMetzler, fun x ↦ by fin_cases x <;> norm_num [Fin.sum_univ_three,
      cyclicGeneratorFinThree]⟩
  refine ⟨⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩, hπ_pos, hL, hpos, ?_, ?_, ?_⟩
  · ext y; fin_cases y <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      cyclicGeneratorFinThree]
  · intro hrev; have h01 := hrev.detailed_balance 0 1; norm_num [cyclicGeneratorFinThree] at h01
  · refine ⟨⟨(hL.add (isMarkovGenerator_piDual hπ_pos hL)).smul (by norm_num), fun x y ↦ ?_⟩,
      (hpos.add (hpos.piDual hπ_pos)).smul (by norm_num)⟩
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        piDual_of_ne _ _ hxy, piDual_of_ne _ _ (Ne.symm hxy)]; ring

end Benchmark

end MatrixPart

end Papers.arxiv_2303_03650
