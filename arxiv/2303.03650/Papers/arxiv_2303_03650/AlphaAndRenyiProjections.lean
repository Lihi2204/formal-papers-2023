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

public import Papers.arxiv_2303_03650.ReversiblizationFamilies

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $\alpha$-Divergence, $\chi^2$-Divergence, Squared Hellinger, and Rényi Projections

Formalizes Sections 3.2 and 3.4 of Michael C. H. Choi and Geoffrey Wolfer,
*Systematic Approaches to Generate Reversiblizations of Markov Chains* (`arXiv:2303.03650v4`):

1. **$\alpha$-Divergence, $\chi^2$, and Squared Hellinger Scalar Generators**:
   - `alphaDivGen` ($f_\alpha(t) = (t^\alpha - \alpha t - (1 - \alpha)) / (\alpha(\alpha - 1))$
     for $t > 0$), `chiSqDivGen` ($2\,f_2(t) = (t - 1)^2$), and `hellingerSqDivGen`
     ($\frac{1}{2} f_{1/2}(t) = (\sqrt{t} - 1)^2$ for $t \ge 0$), with $*$-conjugate duality
     $f_\alpha^* = f_{1-\alpha}$, strict convexity on $(0, \infty)$, vanishing value and derivative
     at $1$, strict positivity away from $1$, and exact specializations at $\alpha = 2$ and
     $\alpha = 1/2$.
2. **Matrix $\alpha$-, $\chi^2$-, and Squared Hellinger Divergences**:
   - `genAlphaDiv`, `genChiSqDiv`, `genHellingerSq`, with conjugate
     duality $D_\alpha(M \Vert L) = D_{1-\alpha}(L \Vert M)$ and symmetry of $D_H$ on positive
     off-diagonal matrices, nonnegativity, faithfulness on positive off-diagonal Markov generators,
     Pythagorean identities, unique reversible $f_\alpha$- and $f_{\alpha^*}$-projections
     ($P_{1-\alpha}$ and $P_\alpha$, plus $\pi$-stationary $\ell^2(\pi)$-adjoint formulas),
     bisection properties, and parallelogram laws.
   - Explicit specializations to $\chi^2$-divergence ($P_{-1}$ Barker harmonic and $P_2$ quadratic
     projections) and squared Hellinger distance ($P_{1/2}$ projection in both arguments).
3. **Rényi Divergence Projections and Inequalities**:
   - `genRenyiDiv` ($R_\alpha(M \Vert L) = \frac{1}{\alpha - 1}\ln(1 + \alpha(\alpha - 1)
     D_\alpha(M \Vert L))$ for $\alpha > 1$), nonnegativity, faithfulness, unique minimizers
     $P_{1-\alpha}$ and $P_\alpha$, Pythagorean inequalities, bisection properties, and
     parallelogram inequalities.
4. **Boundary Zero-Rate Counterexamples**:
   - Concrete uniform-stationary positive off-diagonal witness `posAsymGeneratorFinThree`
     and rate-one reversible witness `uniformReversibleFinThree` on `Fin 3`, together with
     pure 3-cycle witness `pureCyclicGeneratorFinThree`, demonstrating that under the
     $0\,f(a/0) = 0$ convention, positive off-diagonal hypotheses are sharp for unrestricted
     projection optimality, Pythagorean equalities, and conjugate symmetry.

## Main declarations

* `alphaDivGen`, `chiSqDivGen`, `hellingerSqDivGen`,
  `starConjugate_alphaDivGen_of_pos`, `strictConvexOn_Ioi_alphaDivGen`,
  `alphaDivGen_nonneg`, `alphaDivGen_pos_of_ne_one`, `alphaDivGen_two_of_pos`,
  `alphaDivGen_half_of_pos`, `starConjugate_hellingerSqDivGen_of_pos`.
* `genAlphaDiv`, `genChiSqDiv`, `genHellingerSq`,
  `genChiSqDiv_eq_two_mul_genAlphaDiv_two`,
  `genHellingerSq_eq_half_genAlphaDiv_half`, `genAlphaDiv_eq_conj`,
  `genHellingerSq_comm`, `genAlphaDiv_pythagorean_fStar`,
  `genAlphaDiv_pythagorean_f`, `isUniqueGenFProj_alphaDivGen`,
  `isUniqueGenFStarProj_alphaDivGen`, `genAlphaDiv_piDual_fStar`,
  `genAlphaDiv_piDual_f`, `genAlphaDiv_parallelogram_fStar`,
  `genAlphaDiv_parallelogram_f`.
* `isUniqueGenFProj_chiSqDiv`, `isUniqueGenFStarProj_chiSqDiv`,
  `genChiSqDiv_pythagorean_fStar`, `genChiSqDiv_pythagorean_f`,
  `genChiSqDiv_piDual_fStar`, `genChiSqDiv_piDual_f`,
  `genChiSqDiv_parallelogram_fStar`, `genChiSqDiv_parallelogram_f`.
* `isUniqueGenFProj_hellingerSq`, `isUniqueGenFStarProj_hellingerSq`,
  `genHellingerSq_pythagorean_fStar`, `genHellingerSq_pythagorean_f`,
  `genHellingerSq_piDual_fStar`, `genHellingerSq_piDual_f`,
  `genHellingerSq_parallelogram_fStar`, `genHellingerSq_parallelogram_f`.
* `genRenyiDiv`, `genRenyiDiv_nonneg`, `genRenyiDiv_eq_zero_iff`,
  `genRenyiDiv_min_f`, `genRenyiDiv_min_fStar`,
  `genRenyiDiv_pythagorean_le_fStar`, `genRenyiDiv_pythagorean_le_f`,
  `genRenyiDiv_piDual_fStar`, `genRenyiDiv_piDual_f`,
  `genRenyiDiv_parallelogram_le_fStar`, `genRenyiDiv_parallelogram_le_f`.
* `posAsymGeneratorFinThree`, `pureCyclicGeneratorFinThree`,
  `uniformReversibleFinThree`, `posAsymGeneratorFinThree_chiSq_zero_counterexample`,
  `pureCyclicGeneratorFinThree_hellinger_boundary_counterexample`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2303.03650v4`):
* Section 3.2 (`\label{subsec:alphadiv}`, `\label{thm:alpha}`, `\label{thm:chi2}`,
  `\label{thm:hellinger}`, lines 309–586): scalar generators, matrix $\alpha$/$\chi^2$/Hellinger
  divergences, Pythagorean identities, unique $f$- and $f^*$-projections, bisection properties,
  and parallelogram laws.
* Section 3.4 (`\label{subsec:renyi}`, `\label{thm:renyi}`, lines 973–1061): `genRenyiDiv`,
  unique minimizers, Pythagorean inequalities, bisection properties, and parallelogram inequalities.
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### 1. $\alpha$-Divergence, $\chi^2$, and Squared Hellinger Scalar Generators -/

namespace Papers.arxiv_2303_03650

section RealBlock1
open Real

section ScalarGenerators

/-- The $\alpha$-divergence generator
$f_\alpha(t) = (t^\alpha - \alpha t - (1 - \alpha)) / (\alpha (\alpha - 1))$ for $0 < t$,
extended by $0$ on $(-\infty, 0]$. -/
noncomputable def alphaDivGen (α t : ℝ) : ℝ :=
  if 0 < t then (t ^ α - α * t - (1 - α)) / (α * (α - 1)) else 0

/-- Definitional expansion of `alphaDivGen`. -/
theorem alphaDivGen_def (α t : ℝ) :
    alphaDivGen α t = if 0 < t then (t ^ α - α * t - (1 - α)) / (α * (α - 1)) else 0 := rfl

/-- Evaluation of `alphaDivGen` on strictly positive arguments $0 < t$. -/
@[simp, grind =] theorem alphaDivGen_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    alphaDivGen α t = (t ^ α - α * t - (1 - α)) / (α * (α - 1)) := by
  simp [alphaDivGen_def, ht]

/-- At $t = 1$, `alphaDivGen α 1 = 0`. -/
@[grind =] theorem alphaDivGen_one (α : ℝ) : alphaDivGen α 1 = 0 := by
  rw [alphaDivGen_of_pos α zero_lt_one, one_rpow, mul_one]; simp

/-- The $\chi^2$-divergence generator $(t - 1)^2$. -/
def chiSqDivGen (t : ℝ) : ℝ := (t - 1) ^ 2

/-- Definitional expansion of `chiSqDivGen`. -/
theorem chiSqDivGen_def (t : ℝ) : chiSqDivGen t = (t - 1) ^ 2 := rfl

/-- At $t = 1$, `chiSqDivGen 1 = 0`. -/
@[simp, grind =] theorem chiSqDivGen_one : chiSqDivGen 1 = 0 := by
  simp [chiSqDivGen_def]

/-- The squared Hellinger divergence generator $(\sqrt{t} - 1)^2$ for $0 \le t$, extended by $0$
for $t < 0$. -/
noncomputable def hellingerSqDivGen (t : ℝ) : ℝ := if 0 ≤ t then (√t - 1) ^ 2 else 0

/-- Definitional expansion of `hellingerSqDivGen`. -/
theorem hellingerSqDivGen_def (t : ℝ) :
    hellingerSqDivGen t = if 0 ≤ t then (√t - 1) ^ 2 else 0 := rfl

/-- Evaluation of `hellingerSqDivGen` on nonnegative arguments $0 \le t$. -/
@[simp, grind =] theorem hellingerSqDivGen_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    hellingerSqDivGen t = (√t - 1) ^ 2 := by
  simp [hellingerSqDivGen_def, ht]

/-- At $t = 1$, `hellingerSqDivGen 1 = 0`. -/
@[grind =] theorem hellingerSqDivGen_one : hellingerSqDivGen 1 = 0 := by
  simp

/-- Conjugate duality $f_\alpha^*(t) = f_{1-\alpha}(t)$ on $(0, \infty)$ for all
$\alpha \in \mathbb{R}$. -/
theorem starConjugate_alphaDivGen_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    starConjugate (alphaDivGen α) t = alphaDivGen (1 - α) t := by
  have hden' : (1 - α) * ((1 - α) - 1) = α * (α - 1) := by ring
  rw [starConjugate_of_pos _ ht, alphaDivGen_of_pos α (one_div_pos.mpr ht),
    alphaDivGen_of_pos (1 - α) ht, hden', mul_div_assoc']
  congr 1
  rw [one_div, inv_rpow ht.le, ← rpow_neg ht.le]
  have hpow : t * t ^ (-α) = t ^ (1 - α) := by
    calc t * t ^ (-α) = t ^ (1 : ℝ) * t ^ (-α) := by rw [rpow_one]
      _ = t ^ (1 + -α) := (rpow_add ht 1 (-α)).symm
      _ = t ^ (1 - α) := by rw [sub_eq_add_neg]
  have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  linear_combination hpow - α * htinv

private lemma hasDerivAt_alphaDivGen_of_pos {α t : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (ht : 0 < t) :
    HasDerivAt (alphaDivGen α) ((t ^ (α - 1) - 1) / (α - 1)) t := by
  have hpow := (hasStrictDerivAt_rpow_const_of_ne ht.ne' α).hasDerivAt
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ α - α * x - (1 - α)) (α * t ^ (α - 1) - α) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ α * x) (α * 1) t := (hasDerivAt_id t).const_mul α
    simpa [mul_one] using ((hpow.sub hlin).sub_const (1 - α))
  have hq : HasDerivAt (fun x : ℝ ↦ (x ^ α - α * x - (1 - α)) / (α * (α - 1)))
      ((α * t ^ (α - 1) - α) / (α * (α - 1))) t := hnum.div_const (α * (α - 1))
  have hderiv_eq : (α * t ^ (α - 1) - α) / (α * (α - 1)) = (t ^ (α - 1) - 1) / (α - 1) := by
    have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    field_simp [hα0, hα1']
  rw [hderiv_eq] at hq
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact alphaDivGen_of_pos α hx

/-- Derivative of `alphaDivGen α` at $t = 1$ vanishes for $\alpha \ne 0, 1$. -/
theorem hasDerivAt_alphaDivGen_one {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    HasDerivAt (alphaDivGen α) 0 1 := by
  simpa using hasDerivAt_alphaDivGen_of_pos hα0 hα1 zero_lt_one

/-- Strict convexity of `alphaDivGen α` on $(0, \infty)$ for every $\alpha \ne 0, 1$. -/
theorem strictConvexOn_Ioi_alphaDivGen {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    StrictConvexOn ℝ (Set.Ioi 0) (alphaDivGen α) := by
  have hcont : ContinuousOn (alphaDivGen α) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_alphaDivGen_of_pos hα0 hα1 ht).continuousAt.continuousWithinAt
  have hderiv_eq : Set.EqOn (deriv (alphaDivGen α)) (fun t ↦ (t ^ (α - 1) - 1) / (α - 1))
      (Set.Ioi 0) := fun t ht ↦ (hasDerivAt_alphaDivGen_of_pos hα0 hα1 ht).deriv
  have hmono : StrictMonoOn (fun t : ℝ ↦ (t ^ (α - 1) - 1) / (α - 1)) (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hα1) with hlt | hgt
    · have hpow : y ^ (α - 1) < x ^ (α - 1) := rpow_lt_rpow_of_neg hx hxy hlt
      have hinv : (α - 1)⁻¹ < 0 := inv_lt_zero.mpr hlt
      simpa only [div_eq_mul_inv] using mul_lt_mul_of_neg_right (sub_lt_sub_right hpow 1) hinv
    · have hpow : x ^ (α - 1) < y ^ (α - 1) := rpow_lt_rpow hx.le hxy hgt
      exact div_lt_div_of_pos_right (sub_lt_sub_right hpow 1) hgt
  have hmono' : StrictMonoOn (deriv (alphaDivGen α)) (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [hderiv_eq hx, hderiv_eq hy]
    exact hmono hx hy hxy
  exact hmono'.strictConvexOn_of_deriv (convex_Ioi 0) hcont

/-- Nonnegativity $0 \le f_\alpha(t)$ for $0 < t$ and $\alpha \ne 0, 1$. -/
theorem alphaDivGen_nonneg {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {t : ℝ} (ht : 0 < t) :
    0 ≤ alphaDivGen α t :=
  nonneg_of_convexOn_Ioi_hasDerivAt_one (strictConvexOn_Ioi_alphaDivGen hα0 hα1).convexOn
    (alphaDivGen_one α) (hasDerivAt_alphaDivGen_one hα0 hα1) ht

/-- Strict positivity $0 < f_\alpha(t)$ for $0 < t$ with $t \ne 1$ and $\alpha \ne 0, 1$. -/
theorem alphaDivGen_pos_of_ne_one {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≠ 1) : 0 < alphaDivGen α t :=
  pos_of_strictConvexOn_Ioi_hasDerivAt_one (strictConvexOn_Ioi_alphaDivGen hα0 hα1)
    (alphaDivGen_one α) (hasDerivAt_alphaDivGen_one hα0 hα1) ht ht1

/-- Specialization at $\alpha = 2$: $2\,f_2(t) = (t - 1)^2$ for $0 < t$. -/
theorem alphaDivGen_two_of_pos {t : ℝ} (ht : 0 < t) :
    2 * alphaDivGen 2 t = chiSqDivGen t := by
  rw [alphaDivGen_of_pos 2 ht, chiSqDivGen_def, rpow_two]; ring

/-- Specialization at $\alpha = 1/2$: $\frac{1}{2} f_{1/2}(t) = (\sqrt{t} - 1)^2$ for $0 < t$. -/
theorem alphaDivGen_half_of_pos {t : ℝ} (ht : 0 < t) :
    (1 / 2 : ℝ) * alphaDivGen (1 / 2) t = hellingerSqDivGen t := by
  rw [alphaDivGen_of_pos (1 / 2) ht, hellingerSqDivGen_of_nonneg ht.le, ← sqrt_eq_rpow]
  have hsq : √t ^ 2 = t := sq_sqrt ht.le
  linear_combination -hsq

/-- Self-conjugacy of `hellingerSqDivGen` on $(0, \infty)$. -/
theorem starConjugate_hellingerSqDivGen_of_pos {t : ℝ} (ht : 0 < t) :
    starConjugate hellingerSqDivGen t = hellingerSqDivGen t := by
  rw [starConjugate_of_pos _ ht, hellingerSqDivGen_of_nonneg (one_div_pos.mpr ht).le,
    hellingerSqDivGen_of_nonneg ht.le, one_div, Real.sqrt_inv]
  have hne : √t ≠ 0 := (sqrt_pos.mpr ht).ne'
  have hsq : √t ^ 2 = t := sq_sqrt ht.le
  have hinv : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ hne
  calc t * ((√t)⁻¹ - 1) ^ 2
      = √t ^ 2 * ((√t)⁻¹ - 1) ^ 2 := by rw [hsq]
    _ = (√t * ((√t)⁻¹ - 1)) ^ 2 := (mul_pow _ _ 2).symm
    _ = (1 - √t) ^ 2 := by rw [mul_sub, hinv, mul_one]
    _ = (√t - 1) ^ 2 := by ring

end ScalarGenerators

end RealBlock1

/-! ### 2. Matrix $\alpha$-, $\chi^2$-, and Squared Hellinger Divergences -/

section MatrixBlock2
open Matrix ProbabilityTheory

section Divergences
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma genFDiv_const_mul (π : X → ℝ) (c : ℝ) (f : ℝ → ℝ) (M L : Matrix X X ℝ) :
    genFDiv π (fun t ↦ c * f t) M L = c * genFDiv π f M L := by
  rw [genFDiv_def, genFDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Generator $\alpha$-divergence $D_\alpha(M \Vert L) = D_{f_\alpha}(M \Vert L)$ between square
matrices $M, L$. -/
noncomputable def genAlphaDiv (π : X → ℝ) (α : ℝ) (M L : Matrix X X ℝ) : ℝ :=
  genFDiv π (alphaDivGen α) M L

/-- Definitional expansion of `genAlphaDiv`. -/
theorem genAlphaDiv_def (π : X → ℝ) (α : ℝ) (M L : Matrix X X ℝ) :
    genAlphaDiv π α M L = genFDiv π (alphaDivGen α) M L := rfl

/-- Generator $\chi^2$-divergence $D_{\chi^2}(M \Vert L)$ generated by $(t - 1)^2$. -/
noncomputable def genChiSqDiv (π : X → ℝ) (M L : Matrix X X ℝ) : ℝ :=
  genFDiv π chiSqDivGen M L

/-- Definitional expansion of `genChiSqDiv`. -/
theorem genChiSqDiv_def (π : X → ℝ) (M L : Matrix X X ℝ) :
    genChiSqDiv π M L = genFDiv π chiSqDivGen M L := rfl

/-- Generator squared Hellinger distance $D_H(M \Vert L)$ generated by $(\sqrt{t} - 1)^2$. -/
noncomputable def genHellingerSq (π : X → ℝ) (M L : Matrix X X ℝ) : ℝ :=
  genFDiv π hellingerSqDivGen M L

/-- Definitional expansion of `genHellingerSq`. -/
theorem genHellingerSq_def (π : X → ℝ) (M L : Matrix X X ℝ) :
    genHellingerSq π M L = genFDiv π hellingerSqDivGen M L := rfl

/-- On positive off-diagonal matrices, $D_{\chi^2}(M \Vert L) = 2\,D_2(M \Vert L)$. -/
theorem genChiSqDiv_eq_two_mul_genAlphaDiv_two (π : X → ℝ) {M L : Matrix X X ℝ}
    (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    genChiSqDiv π M L = 2 * genAlphaDiv π 2 M L := by
  rw [genChiSqDiv_def, genAlphaDiv_def, ← genFDiv_const_mul]
  exact genFDiv_congr_pos π (fun _ ht ↦ (alphaDivGen_two_of_pos ht).symm) hM hL

/-- On positive off-diagonal matrices, $D_H(M \Vert L) = \frac{1}{2} D_{1/2}(M \Vert L)$. -/
theorem genHellingerSq_eq_half_genAlphaDiv_half (π : X → ℝ) {M L : Matrix X X ℝ}
    (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    genHellingerSq π M L = (1 / 2 : ℝ) * genAlphaDiv π (1 / 2) M L := by
  rw [genHellingerSq_def, genAlphaDiv_def, ← genFDiv_const_mul]
  exact genFDiv_congr_pos π (fun _ ht ↦ (alphaDivGen_half_of_pos ht).symm) hM hL

/-- Conjugate duality $D_\alpha(M \Vert L) = D_{1-\alpha}(L \Vert M)$ on positive off-diagonal
matrices. -/
theorem genAlphaDiv_eq_conj (π : X → ℝ) (α : ℝ)
    {M L : Matrix X X ℝ} (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    genAlphaDiv π α M L = genAlphaDiv π (1 - α) L M := by
  rw [genAlphaDiv_def, genAlphaDiv_def, genFDiv_eq_starConjugate π _ hM hL]
  exact genFDiv_congr_pos π (fun _ ht ↦ starConjugate_alphaDivGen_of_pos α ht) hL hM

/-- Symmetry $D_H(M \Vert L) = D_H(L \Vert M)$ on positive off-diagonal matrices. -/
theorem genHellingerSq_comm (π : X → ℝ) {M L : Matrix X X ℝ}
    (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    genHellingerSq π M L = genHellingerSq π L M :=
  genFDiv_comm_of_selfConjugate π
    (fun _ ht ↦ starConjugate_hellingerSqDivGen_of_pos ht) hM hL

/-- Nonnegativity $0 \le D_\alpha(M \Vert L)$ on positive off-diagonal matrices when $\pi \ge 0$. -/
theorem genAlphaDiv_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {M L : Matrix X X ℝ} (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    0 ≤ genAlphaDiv π α M L :=
  genFDiv_nonneg_of_posOffDiag hπ hM hL fun _ ht ↦ alphaDivGen_nonneg hα0 hα1 ht

/-- Faithfulness $D_\alpha(M \Vert L) = 0 \iff M = L$ on positive off-diagonal Markov generators. -/
theorem genAlphaDiv_eq_zero_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) {M L : Matrix X X ℝ} (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator)
    (hM_pos : HasPosOffDiag M) (hL_pos : HasPosOffDiag L) :
    genAlphaDiv π α M L = 0 ↔ M = L :=
  genFDiv_eq_zero_iff_of_posOffDiag hπ hM hL hM_pos hL_pos (alphaDivGen_one α)
    (fun _ ht ht1 ↦ alphaDivGen_pos_of_ne_one hα0 hα1 ht ht1)

/-- Nonnegativity $0 \le D_{\chi^2}(M \Vert L)$ for Markov generators when $\pi \ge 0$. -/
theorem genChiSqDiv_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {M L : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator) :
    0 ≤ genChiSqDiv π M L :=
  genFDiv_nonneg hπ hM hL fun t _ ↦ sq_nonneg (t - 1)

/-- Faithfulness $D_{\chi^2}(M \Vert L) = 0 \iff M = L$ on positive off-diagonal Markov
generators. -/
theorem genChiSqDiv_eq_zero_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x) {M L : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator) (hM_pos : HasPosOffDiag M)
    (hL_pos : HasPosOffDiag L) : genChiSqDiv π M L = 0 ↔ M = L :=
  genFDiv_eq_zero_iff_of_posOffDiag hπ hM hL hM_pos hL_pos chiSqDivGen_one
    fun _ _ ht1 ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr ht1)

/-- Nonnegativity $0 \le D_H(M \Vert L)$ for Markov generators when $\pi \ge 0$. -/
theorem genHellingerSq_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {M L : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator) :
    0 ≤ genHellingerSq π M L :=
  genFDiv_nonneg hπ hM hL fun t ht ↦ by
    rw [hellingerSqDivGen_of_nonneg ht]; exact sq_nonneg _

/-- Faithfulness $D_H(M \Vert L) = 0 \iff M = L$ on positive off-diagonal Markov generators. -/
theorem genHellingerSq_eq_zero_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x) {M L : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator) (hM_pos : HasPosOffDiag M)
    (hL_pos : HasPosOffDiag L) : genHellingerSq π M L = 0 ↔ M = L :=
  genFDiv_eq_zero_iff_of_posOffDiag hπ hM hL hM_pos hL_pos hellingerSqDivGen_one
    fun t ht ht1 ↦ by
      rw [hellingerSqDivGen_of_nonneg ht.le]
      refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun hsq ↦ ht1 ?_)
      have hsq2 : √t ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hsq
      rwa [Real.sq_sqrt ht.le, one_pow] at hsq2

end Divergences

/-! ### 3. $\alpha$-Divergence Pythagorean Identities, Projections, Bisection, and Parallelograms -/

section AlphaTheorem
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_offDiag_swap (g : X → X → ℝ) :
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

private lemma sum_rpow_div_reversible_piDual_eq {π : X → ℝ} (hπ : ∀ x, 0 < π x) (α : ℝ)
    (L : Matrix X X ℝ) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    ∑ x : X, ∑ y ∈ Finset.univ.erase x,
        π x * (piDual π L x y ^ α / Mbar x y ^ (α - 1)) =
      ∑ x : X, ∑ y ∈ Finset.univ.erase x, π x * (L x y ^ α / Mbar x y ^ (α - 1)) := by
  rw [sum_offDiag_swap]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  have hyx : y ≠ x := hxy.symm
  have hfluxL : π y * piDual π L y x = π x * L x y := mul_piDual_of_ne (hπ y).ne' hyx
  have hfluxM : π y * Mbar y x = π x * Mbar x y := hMbar.detailed_balance y x
  have hπx : 0 ≤ π x := (hπ x).le
  have hπy : 0 ≤ π y := (hπ y).le
  have hLxy : 0 < L x y := hL_pos hxy
  have hLyx_dual : 0 < piDual π L y x := (hL_pos.piDual hπ) hyx
  have hMxy : 0 < Mbar x y := hMbar.hasPosOffDiag hxy
  have hMyx : 0 < Mbar y x := hMbar.hasPosOffDiag hyx
  have hnum : (π y * piDual π L y x) ^ α = (π x * L x y) ^ α := congrArg (· ^ α) hfluxL
  have hden : (π y * Mbar y x) ^ (α - 1) = (π x * Mbar x y) ^ (α - 1) :=
    congrArg (· ^ (α - 1)) hfluxM
  rw [Real.mul_rpow hπy hLyx_dual.le, Real.mul_rpow hπx hLxy.le] at hnum
  rw [Real.mul_rpow hπy hMyx.le, Real.mul_rpow hπx hMxy.le] at hden
  have hπ_split : ∀ p : ℝ, 0 < p → p = p ^ α / p ^ (α - 1) := fun p hp ↦ by
    rw [← Real.rpow_sub hp, sub_sub_cancel, Real.rpow_one]
  calc π y * (piDual π L y x ^ α / Mbar y x ^ (α - 1))
      = (π y ^ α / π y ^ (α - 1)) * (piDual π L y x ^ α / Mbar y x ^ (α - 1)) := by
          rw [← hπ_split (π y) (hπ y)]
    _ = (π y ^ α * piDual π L y x ^ α) / (π y ^ (α - 1) * Mbar y x ^ (α - 1)) :=
          div_mul_div_comm _ _ _ _
    _ = (π x ^ α * L x y ^ α) / (π x ^ (α - 1) * Mbar x y ^ (α - 1)) := by rw [hnum, hden]
    _ = (π x ^ α / π x ^ (α - 1)) * (L x y ^ α / Mbar x y ^ (α - 1)) :=
          (div_mul_div_comm _ _ _ _).symm
    _ = π x * (L x y ^ α / Mbar x y ^ (α - 1)) := by rw [← hπ_split (π x) (hπ x)]

private lemma sum_powerMeanRev_rpow_sub_eq_zero {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) {L Mbar : Matrix X X ℝ} (hL_pos : HasPosOffDiag L)
    (hMbar : IsPosReversibleGenerator π Mbar) :
    ∑ x : X, ∑ y ∈ Finset.univ.erase x,
        π x * ((L x y ^ α - (powerMeanRev π (α : EReal) L x y) ^ α) / Mbar x y ^ (α - 1)) = 0 := by
  have hterm : ∀ x : X, ∀ y ∈ Finset.univ.erase x,
      π x * ((L x y ^ α - (powerMeanRev π (α : EReal) L x y) ^ α) / Mbar x y ^ (α - 1)) =
        (1 / 2 : ℝ) * (π x * (L x y ^ α / Mbar x y ^ (α - 1)) -
          π x * (piDual π L x y ^ α / Mbar x y ^ (α - 1))) := by
    intro x y hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hpow : (powerMeanRev π (α : EReal) L x y) ^ α =
        (L x y ^ α + piDual π L x y ^ α) / 2 := by
      rw [powerMeanRev_coe_of_ne_zero_of_pos_offDiag hπ hα0 hL_pos hxy,
        ← Real.rpow_mul (div_nonneg (add_nonneg (Real.rpow_nonneg (hL_pos hxy).le _)
          (Real.rpow_nonneg ((hL_pos.piDual hπ) hxy).le _)) zero_le_two),
        one_div_mul_cancel hα0, Real.rpow_one]
    rw [hpow]; ring
  calc ∑ x : X, ∑ y ∈ Finset.univ.erase x,
        π x * ((L x y ^ α - (powerMeanRev π (α : EReal) L x y) ^ α) / Mbar x y ^ (α - 1))
      = ∑ x : X, ∑ y ∈ Finset.univ.erase x,
          (1 / 2 : ℝ) * (π x * (L x y ^ α / Mbar x y ^ (α - 1)) -
            π x * (piDual π L x y ^ α / Mbar x y ^ (α - 1))) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl (hterm x)
    _ = (1 / 2 : ℝ) * (∑ x : X, ∑ y ∈ Finset.univ.erase x,
          π x * (L x y ^ α / Mbar x y ^ (α - 1)) -
        ∑ x : X, ∑ y ∈ Finset.univ.erase x,
          π x * (piDual π L x y ^ α / Mbar x y ^ (α - 1))) := by
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = 0 := by rw [sum_rpow_div_reversible_piDual_eq hπ α L hL_pos hMbar, sub_self, mul_zero]

private lemma genAlphaDiv_sub_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L Mbar : Matrix X X ℝ}
    (hL_pos : HasPosOffDiag L) (hMbar : IsPosReversibleGenerator π Mbar) :
    genAlphaDiv π α L Mbar - genAlphaDiv π α (powerMeanRev π (α : EReal) L) Mbar =
      ∑ x : X, ∑ y ∈ Finset.univ.erase x,
        π x * ((-L x y + powerMeanRev π (α : EReal) L x y) / (α - 1)) := by
  set P := powerMeanRev π (α : EReal) L
  have hP_pos : HasPosOffDiag P := hasPosOffDiag_powerMeanRev hπ (α : EReal) hL_pos
  have hterm : ∀ x : X, ∀ y ∈ Finset.univ.erase x,
      π x * (Mbar x y * alphaDivGen α (L x y / Mbar x y)) -
        π x * (Mbar x y * alphaDivGen α (P x y / Mbar x y)) =
      (1 / (α * (α - 1))) *
        (π x * ((L x y ^ α - P x y ^ α) / Mbar x y ^ (α - 1))) +
        π x * ((-L x y + P x y) / (α - 1)) := by
    intro x y hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hMxy : 0 < Mbar x y := hMbar.hasPosOffDiag hxy
    have hLxy : 0 < L x y := hL_pos hxy
    have hPxy : 0 < P x y := hP_pos hxy
    rw [alphaDivGen_of_pos α (div_pos hLxy hMxy),
      alphaDivGen_of_pos α (div_pos hPxy hMxy),
      Real.div_rpow hLxy.le hMxy.le, Real.div_rpow hPxy.le hMxy.le]
    have hMpow : Mbar x y * (Mbar x y ^ α)⁻¹ = (Mbar x y ^ (α - 1))⁻¹ := by
      rw [← Real.rpow_neg hMxy.le, ← Real.rpow_neg hMxy.le]
      calc Mbar x y * Mbar x y ^ (-α)
          = Mbar x y ^ (1 : ℝ) * Mbar x y ^ (-α) := by rw [Real.rpow_one]
        _ = Mbar x y ^ (1 + -α) := (Real.rpow_add hMxy 1 (-α)).symm
        _ = Mbar x y ^ (-(α - 1)) := by congr 1; ring
    have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    have hMne : Mbar x y ≠ 0 := hMxy.ne'
    have h1 : Mbar x y * (L x y ^ α / Mbar x y ^ α) = L x y ^ α / Mbar x y ^ (α - 1) := by
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm (Mbar x y), mul_assoc, hMpow, ← div_eq_mul_inv]
    have h2 : Mbar x y * (P x y ^ α / Mbar x y ^ α) = P x y ^ α / Mbar x y ^ (α - 1) := by
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm (Mbar x y), mul_assoc, hMpow, ← div_eq_mul_inv]
    have h3 : Mbar x y * (α * (L x y / Mbar x y)) = α * L x y := by field_simp [hMne]
    have h4 : Mbar x y * (α * (P x y / Mbar x y)) = α * P x y := by field_simp [hMne]
    calc π x * (Mbar x y * ((L x y ^ α / Mbar x y ^ α - α * (L x y / Mbar x y) - (1 - α)) /
            (α * (α - 1)))) -
          π x * (Mbar x y * ((P x y ^ α / Mbar x y ^ α - α * (P x y / Mbar x y) - (1 - α)) /
            (α * (α - 1))))
        = π x * ((Mbar x y * (L x y ^ α / Mbar x y ^ α) - Mbar x y * (P x y ^ α / Mbar x y ^ α) -
            (Mbar x y * (α * (L x y / Mbar x y)) - Mbar x y * (α * (P x y / Mbar x y)))) /
            (α * (α - 1))) := by ring
      _ = π x * ((L x y ^ α / Mbar x y ^ (α - 1) - P x y ^ α / Mbar x y ^ (α - 1) -
            (α * L x y - α * P x y)) / (α * (α - 1))) := by rw [h1, h2, h3, h4]
      _ = (1 / (α * (α - 1))) * (π x * ((L x y ^ α - P x y ^ α) / Mbar x y ^ (α - 1))) +
            π x * ((-L x y + P x y) / (α - 1)) := by field_simp [hα0, hα1']; ring
  rw [genAlphaDiv_def, genAlphaDiv_def, genFDiv_def, genFDiv_def]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc ∑ x : X, ∑ y ∈ Finset.univ.erase x,
        (π x * (Mbar x y * alphaDivGen α (L x y / Mbar x y)) -
          π x * (Mbar x y * alphaDivGen α (P x y / Mbar x y)))
      = ∑ x : X, ∑ y ∈ Finset.univ.erase x,
          ((1 / (α * (α - 1))) * (π x * ((L x y ^ α - P x y ^ α) / Mbar x y ^ (α - 1))) +
            π x * ((-L x y + P x y) / (α - 1))) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl (hterm x)
    _ = (1 / (α * (α - 1))) * (∑ x : X, ∑ y ∈ Finset.univ.erase x,
          π x * ((L x y ^ α - P x y ^ α) / Mbar x y ^ (α - 1))) +
        ∑ x : X, ∑ y ∈ Finset.univ.erase x, π x * ((-L x y + P x y) / (α - 1)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ x : X, ∑ y ∈ Finset.univ.erase x, π x * ((-L x y + P x y) / (α - 1)) := by
        rw [sum_powerMeanRev_rpow_sub_eq_zero hπ hα0 hL_pos hMbar, mul_zero, zero_add]

/-- **Pythagorean identity for $D_\alpha$ ($f^*$-projection)**: for $\pi > 0$, $\alpha \ne 0, 1$,
a positive off-diagonal Markov generator $L$, and any positive off-diagonal $\pi$-reversible
generator $\overline{M}$,
$D_\alpha(L \Vert \overline{M}) =
D_\alpha(L \Vert P_\alpha) + D_\alpha(P_\alpha \Vert \overline{M})$. -/
theorem genAlphaDiv_pythagorean_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) :
    genAlphaDiv π α L Mbar =
      genAlphaDiv π α L (powerMeanRev π (α : EReal) L) +
        genAlphaDiv π α (powerMeanRev π (α : EReal) L) Mbar := by
  set P := powerMeanRev π (α : EReal) L
  have hP : IsPosReversibleGenerator π P :=
    isPosReversibleGenerator_powerMeanRev hπ (α : EReal) hL hL_pos
  have h1 := genAlphaDiv_sub_fStar hπ hα0 hα1 hL_pos hMbar
  have h2 := genAlphaDiv_sub_fStar hπ hα0 hα1 hL_pos hP
  rw [genAlphaDiv_def π α P P, genFDiv_self π (alphaDivGen_one α) P, sub_zero] at h2
  linarith

/-- **Pythagorean identity for $D_\alpha$ ($f$-projection)**: for $\pi > 0$, $\alpha \ne 0, 1$,
a positive off-diagonal Markov generator $L$, and any positive off-diagonal $\pi$-reversible
generator $\overline{M}$,
$D_\alpha(\overline{M} \Vert L) = D_\alpha(\overline{M} \Vert P_{1-\alpha}) +
D_\alpha(P_{1-\alpha} \Vert L)$. -/
theorem genAlphaDiv_pythagorean_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) :
    genAlphaDiv π α Mbar L =
      genAlphaDiv π α Mbar (powerMeanRev π (((1 - α) : ℝ) : EReal) L) +
        genAlphaDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L := by
  have hαs0 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hαs1 : 1 - α ≠ 1 := fun h ↦ hα0 (by linarith)
  set Ps := powerMeanRev π (((1 - α) : ℝ) : EReal) L
  have hPs : IsPosReversibleGenerator π Ps :=
    isPosReversibleGenerator_powerMeanRev hπ (((1 - α) : ℝ) : EReal) hL hL_pos
  rw [genAlphaDiv_eq_conj π α hMbar.hasPosOffDiag hL_pos,
    genAlphaDiv_eq_conj π α hMbar.hasPosOffDiag hPs.hasPosOffDiag,
    genAlphaDiv_eq_conj π α hPs.hasPosOffDiag hL_pos,
    genAlphaDiv_pythagorean_fStar hπ hαs0 hαs1 hL hL_pos hMbar, add_comm]

/-- **Unique $f_\alpha$-projection for $D_\alpha$**: for $\pi > 0$, $\alpha \ne 0, 1$, and a
positive off-diagonal Markov generator $L$, $P_{1-\alpha}$ is the unique interior
$f_\alpha$-projection of $L$. -/
theorem isUniqueGenFProj_alphaDivGen {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFProj π (alphaDivGen α) L (powerMeanRev π (((1 - α) : ℝ) : EReal) L) :=
  isUniqueGenFProj_of_pythagorean hπ (alphaDivGen_one α)
    (fun _ ht ht1 ↦ alphaDivGen_pos_of_ne_one hα0 hα1 ht ht1)
    (isPosReversibleGenerator_powerMeanRev hπ _ hL hL_pos)
    (fun _ hM ↦ genAlphaDiv_pythagorean_f hπ hα0 hα1 hL hL_pos hM)

/-- **Unique $f_{\alpha^*}$-projection for $D_\alpha$**: for $\pi > 0$, $\alpha \ne 0, 1$, and a
positive off-diagonal Markov generator $L$, $P_\alpha$ is the unique interior
$f_{\alpha^*}$-projection of $L$. -/
theorem isUniqueGenFStarProj_alphaDivGen {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFStarProj π (alphaDivGen α) L (powerMeanRev π (α : EReal) L) :=
  isUniqueGenFStarProj_of_pythagorean hπ (alphaDivGen_one α)
    (fun _ ht ht1 ↦ alphaDivGen_pos_of_ne_one hα0 hα1 ht ht1)
    (isPosReversibleGenerator_powerMeanRev hπ _ hL hL_pos)
    (fun _ hM ↦ genAlphaDiv_pythagorean_fStar hπ hα0 hα1 hL hL_pos hM)

/-- Conjugate formulation of unique $f_\alpha$-projection: $P_{1-\alpha}$ is the unique interior
$f^*$-projection of $L$ under $D_{1-\alpha}$. -/
theorem isUniqueGenFStarProj_alphaDivGen_conj {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFStarProj π (alphaDivGen (1 - α)) L
      (powerMeanRev π (((1 - α) : ℝ) : EReal) L) :=
  isUniqueGenFStarProj_alphaDivGen hπ (sub_ne_zero.mpr hα1.symm) (fun h ↦ hα0 (by linarith))
    hL hL_pos

/-- Conjugate formulation of unique $f_{\alpha^*}$-projection: $P_\alpha$ is the unique interior
$f$-projection of $L$ under $D_{1-\alpha}$. -/
theorem isUniqueGenFProj_alphaDivGen_conj {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFProj π (alphaDivGen (1 - α)) L (powerMeanRev π (α : EReal) L) := by
  have hsub : (1 - (1 - α) : ℝ) = α := by ring
  simpa only [hsub] using
    isUniqueGenFProj_alphaDivGen hπ (sub_ne_zero.mpr hα1.symm) (fun h ↦ hα0 (by linarith)) hL hL_pos

/-- Stationary $\ell^2(\pi)$-adjoint specialization of the unique $f_\alpha$-projection: when
$\pi L = 0$, the power-mean projection of $L^*$ coincides with $P_{1-\alpha}$ and uniquely minimizes
$M \mapsto D_\alpha(M \Vert L)$ with off-diagonal rates built from $L$ and $L^*$. -/
theorem isUniqueGenFProj_alphaDivGen_weightedAdjoint {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) (hstat : π ᵥ* L = 0) :
    IsUniqueGenFProj π (alphaDivGen α) L
      (powerMeanRev π (((1 - α) : ℝ) : EReal) (ProbabilityTheory.weightedAdjoint π L)) ∧
      ∀ ⦃x y : X⦄, x ≠ y →
        powerMeanRev π (((1 - α) : ℝ) : EReal) L x y =
          ((L x y ^ (1 - α) + (ProbabilityTheory.weightedAdjoint π L x y) ^ (1 - α)) / 2) ^
            (1 / (1 - α)) := by
  rw [powerMeanRev_weightedAdjoint_of_stationary hπ _ hL hstat]
  exact ⟨isUniqueGenFProj_alphaDivGen hπ hα0 hα1 hL hL_pos, fun _ _ hxy ↦
    powerMeanRev_coe_of_ne_zero_eq_weightedAdjoint hπ (sub_ne_zero.mpr hα1.symm) hL_pos hxy⟩

/-- Stationary $\ell^2(\pi)$-adjoint specialization of the unique $f_{\alpha^*}$-projection: when
$\pi L = 0$, the power-mean projection of $L^*$ coincides with $P_\alpha$ and uniquely minimizes
$M \mapsto D_\alpha(L \Vert M)$ with off-diagonal rates built from $L$ and $L^*$. -/
theorem isUniqueGenFStarProj_alphaDivGen_weightedAdjoint {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) (hstat : π ᵥ* L = 0) :
    IsUniqueGenFStarProj π (alphaDivGen α) L
      (powerMeanRev π (α : EReal) (ProbabilityTheory.weightedAdjoint π L)) ∧
      ∀ ⦃x y : X⦄, x ≠ y →
        powerMeanRev π (α : EReal) L x y =
          ((L x y ^ α + (ProbabilityTheory.weightedAdjoint π L x y) ^ α) / 2) ^ (1 / α) := by
  rw [powerMeanRev_weightedAdjoint_of_stationary hπ _ hL hstat]
  exact ⟨isUniqueGenFStarProj_alphaDivGen hπ hα0 hα1 hL hL_pos, fun _ _ hxy ↦
    powerMeanRev_coe_of_ne_zero_eq_weightedAdjoint hπ hα0 hL_pos hxy⟩

/-- **Bisection property for $D_\alpha$ ($f^*$-projection)**:
$D_\alpha(L \Vert P_\alpha) = D_\alpha(L_\pi \Vert P_\alpha)$. -/
theorem genAlphaDiv_piDual_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) (α : ℝ)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genAlphaDiv π α L (powerMeanRev π (α : EReal) L) =
      genAlphaDiv π α (piDual π L) (powerMeanRev π (α : EReal) L) :=
  genFDiv_piDual_left_of_reversible hπ _ L (isReversibleGenerator_powerMeanRev hπ (α : EReal) hL)

/-- **Bisection property for $D_\alpha$ ($f$-projection)**:
$D_\alpha(P_{1-\alpha} \Vert L) = D_\alpha(P_{1-\alpha} \Vert L_\pi)$. -/
theorem genAlphaDiv_piDual_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) (α : ℝ)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genAlphaDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L =
      genAlphaDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) (piDual π L) :=
  genFDiv_piDual_right_of_reversible hπ _
    (isReversibleGenerator_powerMeanRev hπ (((1 - α) : ℝ) : EReal) hL) L

/-- Stationary $\ell^2(\pi)$-adjoint bisection for $D_\alpha$ ($f^*$-projection): when $\pi L = 0$,
$D_\alpha(L \Vert P_\alpha) = D_\alpha(L^* \Vert P_\alpha)$. -/
theorem genAlphaDiv_weightedAdjoint_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) (α : ℝ)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hstat : π ᵥ* L = 0) :
    genAlphaDiv π α L (powerMeanRev π (α : EReal) L) =
      genAlphaDiv π α (ProbabilityTheory.weightedAdjoint π L) (powerMeanRev π (α : EReal) L) :=
  genFDiv_weightedAdjoint_left_of_reversible hπ _
    (isReversibleGenerator_powerMeanRev hπ (α : EReal) hL) hstat

/-- Stationary $\ell^2(\pi)$-adjoint bisection for $D_\alpha$ ($f$-projection): when $\pi L = 0$,
$D_\alpha(P_{1-\alpha} \Vert L) = D_\alpha(P_{1-\alpha} \Vert L^*)$. -/
theorem genAlphaDiv_weightedAdjoint_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) (α : ℝ)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hstat : π ᵥ* L = 0) :
    genAlphaDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L =
      genAlphaDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L)
        (ProbabilityTheory.weightedAdjoint π L) :=
  genFDiv_weightedAdjoint_right_of_reversible hπ _
    (isReversibleGenerator_powerMeanRev hπ (((1 - α) : ℝ) : EReal) hL) hstat

/-- **Parallelogram law for $D_\alpha$ ($f^*$-projection)**:
$D_\alpha(L \Vert \overline{M}) + D_\alpha(L_\pi \Vert \overline{M}) =
2\,D_\alpha(L \Vert P_\alpha) + 2\,D_\alpha(P_\alpha \Vert \overline{M})$. -/
theorem genAlphaDiv_parallelogram_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) :
    genAlphaDiv π α L Mbar + genAlphaDiv π α (piDual π L) Mbar =
      2 * genAlphaDiv π α L (powerMeanRev π (α : EReal) L) +
        2 * genAlphaDiv π α (powerMeanRev π (α : EReal) L) Mbar := by
  have hbi : genAlphaDiv π α (piDual π L) Mbar = genAlphaDiv π α L Mbar :=
    (genFDiv_piDual_left_of_reversible hπ _ L hMbar.isReversibleGenerator).symm
  have hpy := genAlphaDiv_pythagorean_fStar hπ hα0 hα1 hL hL_pos hMbar
  linarith

/-- **Parallelogram law for $D_\alpha$ ($f$-projection)**:
$D_\alpha(\overline{M} \Vert L) + D_\alpha(\overline{M} \Vert L_\pi) =
2\,D_\alpha(\overline{M} \Vert P_{1-\alpha}) + 2\,D_\alpha(P_{1-\alpha} \Vert L)$. -/
theorem genAlphaDiv_parallelogram_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) :
    genAlphaDiv π α Mbar L + genAlphaDiv π α Mbar (piDual π L) =
      2 * genAlphaDiv π α Mbar (powerMeanRev π (((1 - α) : ℝ) : EReal) L) +
        2 * genAlphaDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L := by
  have hbi : genAlphaDiv π α Mbar (piDual π L) = genAlphaDiv π α Mbar L :=
    (genFDiv_piDual_right_of_reversible hπ _ hMbar.isReversibleGenerator L).symm
  have hpy := genAlphaDiv_pythagorean_f hπ hα0 hα1 hL hL_pos hMbar
  linarith

end AlphaTheorem

/-! ### 4. $\chi^2$-Divergence and Squared Hellinger Specializations -/

section ChiSqAndHellinger
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Pythagorean identity for $D_{\chi^2}$ ($f^*$-projection $P_2$)**:
$D_{\chi^2}(L \Vert \overline{M}) =
D_{\chi^2}(L \Vert P_2) + D_{\chi^2}(P_2 \Vert \overline{M})$. -/
theorem genChiSqDiv_pythagorean_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genChiSqDiv π L Mbar =
      genChiSqDiv π L (powerMeanRev π 2 L) + genChiSqDiv π (powerMeanRev π 2 L) Mbar := by
  have hP2 : HasPosOffDiag (powerMeanRev π 2 L) := hasPosOffDiag_powerMeanRev hπ 2 hL_pos
  rw [genChiSqDiv_eq_two_mul_genAlphaDiv_two π hL_pos hMbar.hasPosOffDiag,
    genChiSqDiv_eq_two_mul_genAlphaDiv_two π hL_pos hP2,
    genChiSqDiv_eq_two_mul_genAlphaDiv_two π hP2 hMbar.hasPosOffDiag]
  have hpy := genAlphaDiv_pythagorean_fStar hπ (two_ne_zero) (by norm_num : (2 : ℝ) ≠ 1)
    hL hL_pos hMbar
  change 2 * genAlphaDiv π 2 L Mbar =
    2 * genAlphaDiv π 2 L (powerMeanRev π ((2 : ℝ) : EReal) L) +
      2 * genAlphaDiv π 2 (powerMeanRev π ((2 : ℝ) : EReal) L) Mbar
  linarith

/-- **Pythagorean identity for $D_{\chi^2}$ ($f$-projection $P_{-1}$, Barker proposal)**:
$D_{\chi^2}(\overline{M} \Vert L) =
D_{\chi^2}(\overline{M} \Vert P_{-1}) + D_{\chi^2}(P_{-1} \Vert L)$. -/
theorem genChiSqDiv_pythagorean_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genChiSqDiv π Mbar L =
      genChiSqDiv π Mbar (powerMeanRev π (-1) L) + genChiSqDiv π (powerMeanRev π (-1) L) L := by
  have hPm1 : HasPosOffDiag (powerMeanRev π (-1) L) := hasPosOffDiag_powerMeanRev hπ (-1) hL_pos
  rw [genChiSqDiv_eq_two_mul_genAlphaDiv_two π hMbar.hasPosOffDiag hL_pos,
    genChiSqDiv_eq_two_mul_genAlphaDiv_two π hMbar.hasPosOffDiag hPm1,
    genChiSqDiv_eq_two_mul_genAlphaDiv_two π hPm1 hL_pos]
  have hpy := genAlphaDiv_pythagorean_f hπ (two_ne_zero) (by norm_num : (2 : ℝ) ≠ 1)
    hL hL_pos hMbar
  have hcast : (((1 - (2 : ℝ)) : ℝ) : EReal) = (-1 : EReal) := by norm_num
  rw [hcast] at hpy
  linarith

/-- **Unique $f$-projection for $D_{\chi^2}$**: the Barker / harmonic-mean reversiblization
$P_{-1}$ uniquely minimizes $M \mapsto D_{\chi^2}(M \Vert L)$ over positive off-diagonal
$\pi$-reversible generators. -/
theorem isUniqueGenFProj_chiSqDiv {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFProj π chiSqDivGen L (powerMeanRev π (-1) L) :=
  isUniqueGenFProj_of_pythagorean hπ chiSqDivGen_one
    (fun _ _ ht1 ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr ht1))
    (isPosReversibleGenerator_powerMeanRev hπ (-1) hL hL_pos)
    (fun _ hM ↦ genChiSqDiv_pythagorean_f hπ hL hL_pos hM)

/-- **Unique $f^*$-projection for $D_{\chi^2}$**: the quadratic power-mean reversiblization
$P_2$ uniquely minimizes $M \mapsto D_{\chi^2}(L \Vert M)$ over positive off-diagonal
$\pi$-reversible generators. -/
theorem isUniqueGenFStarProj_chiSqDiv {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFStarProj π chiSqDivGen L (powerMeanRev π 2 L) :=
  isUniqueGenFStarProj_of_pythagorean hπ chiSqDivGen_one
    (fun _ _ ht1 ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr ht1))
    (isPosReversibleGenerator_powerMeanRev hπ 2 hL hL_pos)
    (fun _ hM ↦ genChiSqDiv_pythagorean_fStar hπ hL hL_pos hM)

/-- Conjugate $D_{-1}$ formulation of the Barker harmonic projection: $P_{-1}$ is the unique
interior $f^*$-projection of $L$ under $D_{-1}$. -/
theorem isUniqueGenFStarProj_alphaDivGen_neg_one {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFStarProj π (alphaDivGen (-1)) L (powerMeanRev π (-1) L) := by
  simpa using isUniqueGenFStarProj_alphaDivGen hπ (by norm_num : (-1 : ℝ) ≠ 0)
    (by norm_num : (-1 : ℝ) ≠ 1) hL hL_pos

/-- Conjugate $D_{-1}$ formulation of the quadratic projection: $P_2$ is the unique interior
$f$-projection of $L$ under $D_{-1}$. -/
theorem isUniqueGenFProj_alphaDivGen_neg_one {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFProj π (alphaDivGen (-1)) L (powerMeanRev π 2 L) := by
  have h := isUniqueGenFProj_alphaDivGen hπ (by norm_num : (-1 : ℝ) ≠ 0)
    (by norm_num : (-1 : ℝ) ≠ 1) hL hL_pos
  have hcast : (((1 - (-1 : ℝ)) : ℝ) : EReal) = (2 : EReal) := by
    rw [show (1 - (-1 : ℝ)) = 2 by norm_num]; rfl
  rwa [hcast] at h

/-- **Bisection property for $D_{\chi^2}$ ($f^*$-projection $P_2$)**:
$D_{\chi^2}(L \Vert P_2) = D_{\chi^2}(L_\pi \Vert P_2)$. -/
theorem genChiSqDiv_piDual_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    genChiSqDiv π L (powerMeanRev π 2 L) = genChiSqDiv π (piDual π L) (powerMeanRev π 2 L) :=
  genFDiv_piDual_left_of_reversible hπ _ L (isReversibleGenerator_powerMeanRev hπ 2 hL)

/-- **Bisection property for $D_{\chi^2}$ ($f$-projection $P_{-1}$)**:
$D_{\chi^2}(P_{-1} \Vert L) = D_{\chi^2}(P_{-1} \Vert L_\pi)$. -/
theorem genChiSqDiv_piDual_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    genChiSqDiv π (powerMeanRev π (-1) L) L =
      genChiSqDiv π (powerMeanRev π (-1) L) (piDual π L) :=
  genFDiv_piDual_right_of_reversible hπ _ (isReversibleGenerator_powerMeanRev hπ (-1) hL) L

/-- **Parallelogram law for $D_{\chi^2}$ ($f^*$-projection $P_2$)**. -/
theorem genChiSqDiv_parallelogram_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genChiSqDiv π L Mbar + genChiSqDiv π (piDual π L) Mbar =
      2 * genChiSqDiv π L (powerMeanRev π 2 L) +
        2 * genChiSqDiv π (powerMeanRev π 2 L) Mbar := by
  have hbi : genChiSqDiv π (piDual π L) Mbar = genChiSqDiv π L Mbar :=
    (genFDiv_piDual_left_of_reversible hπ _ L hMbar.isReversibleGenerator).symm
  have hpy := genChiSqDiv_pythagorean_fStar hπ hL hL_pos hMbar
  linarith

/-- **Parallelogram law for $D_{\chi^2}$ ($f$-projection $P_{-1}$)**. -/
theorem genChiSqDiv_parallelogram_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genChiSqDiv π Mbar L + genChiSqDiv π Mbar (piDual π L) =
      2 * genChiSqDiv π Mbar (powerMeanRev π (-1) L) +
        2 * genChiSqDiv π (powerMeanRev π (-1) L) L := by
  have hbi : genChiSqDiv π Mbar (piDual π L) = genChiSqDiv π Mbar L :=
    (genFDiv_piDual_right_of_reversible hπ _ hMbar.isReversibleGenerator L).symm
  have hpy := genChiSqDiv_pythagorean_f hπ hL hL_pos hMbar
  linarith

/-- **Pythagorean identity for $D_H$ ($f^*$-projection $P_{1/2}$)**:
$D_H(L \Vert \overline{M}) = D_H(L \Vert P_{1/2}) + D_H(P_{1/2} \Vert \overline{M})$. -/
theorem genHellingerSq_pythagorean_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genHellingerSq π L Mbar =
      genHellingerSq π L (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) +
        genHellingerSq π (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) Mbar := by
  have hPh : HasPosOffDiag (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) :=
    hasPosOffDiag_powerMeanRev hπ ((1 / 2 : ℝ) : EReal) hL_pos
  rw [genHellingerSq_eq_half_genAlphaDiv_half π hL_pos hMbar.hasPosOffDiag,
    genHellingerSq_eq_half_genAlphaDiv_half π hL_pos hPh,
    genHellingerSq_eq_half_genAlphaDiv_half π hPh hMbar.hasPosOffDiag]
  have hpy := genAlphaDiv_pythagorean_fStar hπ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (by norm_num : (1 / 2 : ℝ) ≠ 1) hL hL_pos hMbar
  linarith

/-- **Pythagorean identity for $D_H$ ($f$-projection $P_{1/2}$)**:
$D_H(\overline{M} \Vert L) = D_H(\overline{M} \Vert P_{1/2}) + D_H(P_{1/2} \Vert L)$. -/
theorem genHellingerSq_pythagorean_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genHellingerSq π Mbar L =
      genHellingerSq π Mbar (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) +
        genHellingerSq π (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) L := by
  have hPh : HasPosOffDiag (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) :=
    hasPosOffDiag_powerMeanRev hπ ((1 / 2 : ℝ) : EReal) hL_pos
  rw [genHellingerSq_comm π hMbar.hasPosOffDiag hL_pos,
    genHellingerSq_comm π hMbar.hasPosOffDiag hPh,
    genHellingerSq_comm π hPh hL_pos, add_comm]
  exact genHellingerSq_pythagorean_fStar hπ hL hL_pos hMbar

/-- **Unique $f$-projection for $D_H$**: $P_{1/2}$ uniquely minimizes
$M \mapsto D_H(M \Vert L)$ over positive off-diagonal $\pi$-reversible generators. -/
theorem isUniqueGenFProj_hellingerSq {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFProj π hellingerSqDivGen L (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) :=
  isUniqueGenFProj_of_pythagorean hπ hellingerSqDivGen_one
    (fun t ht ht1 ↦ by
      rw [hellingerSqDivGen_of_nonneg ht.le]
      refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun hsq ↦ ht1 ?_)
      have hsq2 : √t ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hsq
      rwa [Real.sq_sqrt ht.le, one_pow] at hsq2)
    (isPosReversibleGenerator_powerMeanRev hπ ((1 / 2 : ℝ) : EReal) hL hL_pos)
    (fun _ hM ↦ genHellingerSq_pythagorean_f hπ hL hL_pos hM)

/-- **Unique $f^*$-projection for $D_H$**: $P_{1/2}$ uniquely minimizes
$M \mapsto D_H(L \Vert M)$ over positive off-diagonal $\pi$-reversible generators. -/
theorem isUniqueGenFStarProj_hellingerSq {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFStarProj π hellingerSqDivGen L (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) :=
  isUniqueGenFStarProj_of_pythagorean hπ hellingerSqDivGen_one
    (fun t ht ht1 ↦ by
      rw [hellingerSqDivGen_of_nonneg ht.le]
      refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun hsq ↦ ht1 ?_)
      have hsq2 : √t ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hsq
      rwa [Real.sq_sqrt ht.le, one_pow] at hsq2)
    (isPosReversibleGenerator_powerMeanRev hπ ((1 / 2 : ℝ) : EReal) hL hL_pos)
    (fun _ hM ↦ genHellingerSq_pythagorean_fStar hπ hL hL_pos hM)

/-- **Bisection property for $D_H$ ($f^*$-projection $P_{1/2}$)**:
$D_H(L \Vert P_{1/2}) = D_H(L_\pi \Vert P_{1/2})$. -/
theorem genHellingerSq_piDual_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    genHellingerSq π L (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) =
      genHellingerSq π (piDual π L) (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) :=
  genFDiv_piDual_left_of_reversible hπ _ L
    (isReversibleGenerator_powerMeanRev hπ ((1 / 2 : ℝ) : EReal) hL)

/-- **Bisection property for $D_H$ ($f$-projection $P_{1/2}$)**:
$D_H(P_{1/2} \Vert L) = D_H(P_{1/2} \Vert L_\pi)$. -/
theorem genHellingerSq_piDual_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    genHellingerSq π (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) L =
      genHellingerSq π (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) (piDual π L) :=
  genFDiv_piDual_right_of_reversible hπ _
    (isReversibleGenerator_powerMeanRev hπ ((1 / 2 : ℝ) : EReal) hL) L

/-- **Parallelogram law for $D_H$ ($f^*$-projection $P_{1/2}$)**. -/
theorem genHellingerSq_parallelogram_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genHellingerSq π L Mbar + genHellingerSq π (piDual π L) Mbar =
      2 * genHellingerSq π L (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) +
        2 * genHellingerSq π (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) Mbar := by
  have hbi : genHellingerSq π (piDual π L) Mbar = genHellingerSq π L Mbar :=
    (genFDiv_piDual_left_of_reversible hπ _ L hMbar.isReversibleGenerator).symm
  have hpy := genHellingerSq_pythagorean_fStar hπ hL hL_pos hMbar
  linarith

/-- **Parallelogram law for $D_H$ ($f$-projection $P_{1/2}$)**. -/
theorem genHellingerSq_parallelogram_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genHellingerSq π Mbar L + genHellingerSq π Mbar (piDual π L) =
      2 * genHellingerSq π Mbar (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) +
        2 * genHellingerSq π (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) L := by
  have hbi : genHellingerSq π Mbar (piDual π L) = genHellingerSq π Mbar L :=
    (genFDiv_piDual_right_of_reversible hπ _ hMbar.isReversibleGenerator L).symm
  have hpy := genHellingerSq_pythagorean_f hπ hL hL_pos hMbar
  linarith

end ChiSqAndHellinger

/-! ### 5. Rényi Divergence Projections and Inequalities -/

section Renyi
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Generator Rényi divergence of order $\alpha$:
$R_\alpha(M \Vert L) = \frac{1}{\alpha - 1}\,
\ln\bigl(1 + \alpha(\alpha - 1)\,D_\alpha(M \Vert L)\bigr)$. -/
noncomputable def genRenyiDiv (π : X → ℝ) (α : ℝ) (M L : Matrix X X ℝ) : ℝ :=
  (1 / (α - 1)) * Real.log (1 + α * (α - 1) * genAlphaDiv π α M L)

/-- Definitional expansion of `genRenyiDiv`. -/
theorem genRenyiDiv_def (π : X → ℝ) (α : ℝ) (M L : Matrix X X ℝ) :
    genRenyiDiv π α M L =
      (1 / (α - 1)) * Real.log (1 + α * (α - 1) * genAlphaDiv π α M L) := rfl

private lemma renyiTransform_strictMono {α x y : ℝ} (hα : 1 < α) (hx : 0 ≤ x) (hxy : x < y) :
    (1 / (α - 1)) * Real.log (1 + α * (α - 1) * x) <
      (1 / (α - 1)) * Real.log (1 + α * (α - 1) * y) := by
  have hc : 0 < α * (α - 1) := mul_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  have h1 : 0 < 1 + α * (α - 1) * x := by nlinarith
  have hlt : 1 + α * (α - 1) * x < 1 + α * (α - 1) * y := by nlinarith
  exact mul_lt_mul_of_pos_left (Real.log_lt_log h1 hlt) (one_div_pos.mpr (sub_pos.mpr hα))

private lemma renyiTransform_subadditive {α x y : ℝ} (hα : 1 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 / (α - 1)) * Real.log (1 + α * (α - 1) * (x + y)) ≤
      (1 / (α - 1)) * Real.log (1 + α * (α - 1) * x) +
        (1 / (α - 1)) * Real.log (1 + α * (α - 1) * y) := by
  set c := α * (α - 1)
  have hc : 0 < c := mul_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  have hx1 : 0 < 1 + c * x := by positivity
  have hy1 : 0 < 1 + c * y := by positivity
  have hxy1 : 0 < 1 + c * (x + y) := by positivity
  have hprod : 1 + c * (x + y) ≤ (1 + c * x) * (1 + c * y) := by
    have hnn : 0 ≤ c ^ 2 * x * y := by positivity
    linarith
  rw [← mul_add, ← Real.log_mul hx1.ne' hy1.ne']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hxy1 hprod)
    (one_div_nonneg.mpr (sub_pos.mpr hα).le)

/-- Nonnegativity $0 \le R_\alpha(M \Vert L)$ for $1 < \alpha$, $\pi \ge 0$, and positive
off-diagonal matrices $M, L$. -/
theorem genRenyiDiv_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {α : ℝ} (hα : 1 < α)
    {M L : Matrix X X ℝ} (hM : HasPosOffDiag M) (hL : HasPosOffDiag L) :
    0 ≤ genRenyiDiv π α M L := by
  rw [genRenyiDiv_def]
  have hD : 0 ≤ genAlphaDiv π α M L :=
    genAlphaDiv_nonneg hπ (zero_lt_one.trans hα).ne' hα.ne' hM hL
  have hc : 0 < α * (α - 1) := mul_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  exact mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hα).le) (Real.log_nonneg (by nlinarith))

/-- Faithfulness $R_\alpha(M \Vert L) = 0 \iff M = L$ for $1 < \alpha$, $\pi > 0$, and positive
off-diagonal Markov generators $M, L$. -/
theorem genRenyiDiv_eq_zero_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 1 < α)
    {M L : Matrix X X ℝ} (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator)
    (hM_pos : HasPosOffDiag M) (hL_pos : HasPosOffDiag L) :
    genRenyiDiv π α M L = 0 ↔ M = L := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α ≠ 1 := hα.ne'
  have hD : 0 ≤ genAlphaDiv π α M L :=
    genAlphaDiv_nonneg (fun x ↦ (hπ x).le) hα0 hα1 hM_pos hL_pos
  have hc : 0 < α * (α - 1) := mul_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  rw [genRenyiDiv_def, mul_eq_zero,
    or_iff_right (one_div_ne_zero (sub_ne_zero.mpr hα1))]
  refine ⟨fun hlog ↦ ?_, fun heq ↦ ?_⟩
  · have hone : 1 + α * (α - 1) * genAlphaDiv π α M L = 1 :=
      Real.eq_one_of_pos_of_log_eq_zero (by nlinarith) hlog
    have hD0 : genAlphaDiv π α M L = 0 := by nlinarith
    exact (genAlphaDiv_eq_zero_iff hπ hα0 hα1 hM hL hM_pos hL_pos).mp hD0
  · subst heq
    rw [genAlphaDiv_def, genFDiv_self π (alphaDivGen_one α) M, mul_zero, add_zero,
      Real.log_one]

/-- **Unique $R_\alpha$ left-minimizer ($P_{1-\alpha}$)**: for $1 < \alpha$, $\pi > 0$, and a
positive off-diagonal Markov generator $L$, $P_{1-\alpha}$ uniquely minimizes
$M \mapsto R_\alpha(M \Vert L)$ over positive off-diagonal $\pi$-reversible generators, with strict
inequality whenever $M \ne P_{1-\alpha}$. -/
theorem genRenyiDiv_min_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 1 < α)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    let P := powerMeanRev π (((1 - α) : ℝ) : EReal) L
    IsPosReversibleGenerator π P ∧
      ∀ M, IsPosReversibleGenerator π M →
        genRenyiDiv π α P L ≤ genRenyiDiv π α M L ∧
          (M ≠ P → genRenyiDiv π α P L < genRenyiDiv π α M L) ∧
          (genRenyiDiv π α M L = genRenyiDiv π α P L ↔ M = P) := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α ≠ 1 := hα.ne'
  obtain ⟨hP, hopt⟩ := isUniqueGenFProj_alphaDivGen hπ hα0 hα1 hL hL_pos
  refine ⟨hP, fun M hM ↦ ?_⟩
  obtain ⟨hle, heq_iff⟩ := hopt M hM
  have hP_nn : 0 ≤ genAlphaDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L :=
    genAlphaDiv_nonneg (fun x ↦ (hπ x).le) hα0 hα1 hP.hasPosOffDiag hL_pos
  have hstrict : M ≠ powerMeanRev π (((1 - α) : ℝ) : EReal) L →
      genRenyiDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L < genRenyiDiv π α M L := by
    intro hne
    have hlt_alpha : genAlphaDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L <
        genAlphaDiv π α M L :=
      lt_of_le_of_ne hle fun h ↦ hne (heq_iff.mp h.symm)
    exact renyiTransform_strictMono hα hP_nn hlt_alpha
  refine ⟨?_, hstrict, ?_⟩
  · by_cases hMP : M = powerMeanRev π (((1 - α) : ℝ) : EReal) L
    · rw [hMP]
    · exact (hstrict hMP).le
  · refine ⟨fun hR_eq ↦ ?_, fun hMP ↦ by rw [hMP]⟩
    by_contra hne
    exact (hstrict hne).ne' hR_eq

/-- **Unique $R_\alpha$ right-minimizer ($P_\alpha$)**: for $1 < \alpha$, $\pi > 0$, and a
positive off-diagonal Markov generator $L$, $P_\alpha$ uniquely minimizes
$M \mapsto R_\alpha(L \Vert M)$ over positive off-diagonal $\pi$-reversible generators, with strict
inequality whenever $M \ne P_\alpha$. -/
theorem genRenyiDiv_min_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 1 < α)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    let P := powerMeanRev π (α : EReal) L
    IsPosReversibleGenerator π P ∧
      ∀ M, IsPosReversibleGenerator π M →
        genRenyiDiv π α L P ≤ genRenyiDiv π α L M ∧
          (M ≠ P → genRenyiDiv π α L P < genRenyiDiv π α L M) ∧
          (genRenyiDiv π α L M = genRenyiDiv π α L P ↔ M = P) := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α ≠ 1 := hα.ne'
  obtain ⟨hP, hopt⟩ := isUniqueGenFStarProj_alphaDivGen hπ hα0 hα1 hL hL_pos
  refine ⟨hP, fun M hM ↦ ?_⟩
  obtain ⟨hle, heq_iff⟩ := hopt M hM
  have hP_nn : 0 ≤ genAlphaDiv π α L (powerMeanRev π (α : EReal) L) :=
    genAlphaDiv_nonneg (fun x ↦ (hπ x).le) hα0 hα1 hL_pos hP.hasPosOffDiag
  have hstrict : M ≠ powerMeanRev π (α : EReal) L →
      genRenyiDiv π α L (powerMeanRev π (α : EReal) L) < genRenyiDiv π α L M := by
    intro hne
    have hlt_alpha : genAlphaDiv π α L (powerMeanRev π (α : EReal) L) < genAlphaDiv π α L M :=
      lt_of_le_of_ne hle fun h ↦ hne (heq_iff.mp h.symm)
    exact renyiTransform_strictMono hα hP_nn hlt_alpha
  refine ⟨?_, hstrict, ?_⟩
  · by_cases hMP : M = powerMeanRev π (α : EReal) L
    · rw [hMP]
    · exact (hstrict hMP).le
  · refine ⟨fun hR_eq ↦ ?_, fun hMP ↦ by rw [hMP]⟩
    by_contra hne
    exact (hstrict hne).ne' hR_eq

/-- **Pythagorean inequality for $R_\alpha$ ($f^*$-projection $P_\alpha$)**: for $1 < \alpha$,
$R_\alpha(L \Vert \overline{M}) \le
R_\alpha(L \Vert P_\alpha) + R_\alpha(P_\alpha \Vert \overline{M})$. -/
theorem genRenyiDiv_pythagorean_le_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 1 < α)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) :
    genRenyiDiv π α L Mbar ≤
      genRenyiDiv π α L (powerMeanRev π (α : EReal) L) +
        genRenyiDiv π α (powerMeanRev π (α : EReal) L) Mbar := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α ≠ 1 := hα.ne'
  have hP_pos : HasPosOffDiag (powerMeanRev π (α : EReal) L) :=
    hasPosOffDiag_powerMeanRev hπ (α : EReal) hL_pos
  rw [genRenyiDiv_def, genRenyiDiv_def, genRenyiDiv_def,
    genAlphaDiv_pythagorean_fStar hπ hα0 hα1 hL hL_pos hMbar]
  exact renyiTransform_subadditive hα
    (genAlphaDiv_nonneg (fun x ↦ (hπ x).le) hα0 hα1 hL_pos hP_pos)
    (genAlphaDiv_nonneg (fun x ↦ (hπ x).le) hα0 hα1 hP_pos hMbar.hasPosOffDiag)

/-- **Pythagorean inequality for $R_\alpha$ ($f$-projection $P_{1-\alpha}$)**: for $1 < \alpha$,
$R_\alpha(\overline{M} \Vert L) \le R_\alpha(\overline{M} \Vert P_{1-\alpha}) +
R_\alpha(P_{1-\alpha} \Vert L)$. -/
theorem genRenyiDiv_pythagorean_le_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 1 < α)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) :
    genRenyiDiv π α Mbar L ≤
      genRenyiDiv π α Mbar (powerMeanRev π (((1 - α) : ℝ) : EReal) L) +
        genRenyiDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α ≠ 1 := hα.ne'
  have hP_pos : HasPosOffDiag (powerMeanRev π (((1 - α) : ℝ) : EReal) L) :=
    hasPosOffDiag_powerMeanRev hπ (((1 - α) : ℝ) : EReal) hL_pos
  rw [genRenyiDiv_def, genRenyiDiv_def, genRenyiDiv_def,
    genAlphaDiv_pythagorean_f hπ hα0 hα1 hL hL_pos hMbar]
  exact renyiTransform_subadditive hα
    (genAlphaDiv_nonneg (fun x ↦ (hπ x).le) hα0 hα1 hMbar.hasPosOffDiag hP_pos)
    (genAlphaDiv_nonneg (fun x ↦ (hπ x).le) hα0 hα1 hP_pos hL_pos)

/-- **Bisection property for $R_\alpha$ ($f^*$-projection $P_\alpha$)**:
$R_\alpha(L \Vert P_\alpha) = R_\alpha(L_\pi \Vert P_\alpha)$. -/
theorem genRenyiDiv_piDual_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) (α : ℝ)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genRenyiDiv π α L (powerMeanRev π (α : EReal) L) =
      genRenyiDiv π α (piDual π L) (powerMeanRev π (α : EReal) L) := by
  rw [genRenyiDiv_def, genRenyiDiv_def, genAlphaDiv_piDual_fStar hπ α hL]

/-- **Bisection property for $R_\alpha$ ($f$-projection $P_{1-\alpha}$)**:
$R_\alpha(P_{1-\alpha} \Vert L) = R_\alpha(P_{1-\alpha} \Vert L_\pi)$. -/
theorem genRenyiDiv_piDual_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) (α : ℝ)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    genRenyiDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L =
      genRenyiDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) (piDual π L) := by
  rw [genRenyiDiv_def, genRenyiDiv_def, genAlphaDiv_piDual_f hπ α hL]

/-- **Parallelogram inequality for $R_\alpha$ ($f^*$-projection $P_\alpha$)**:
$R_\alpha(L \Vert \overline{M}) + R_\alpha(L_\pi \Vert \overline{M}) \le
2\,R_\alpha(L \Vert P_\alpha) + 2\,R_\alpha(P_\alpha \Vert \overline{M})$. -/
theorem genRenyiDiv_parallelogram_le_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 1 < α)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) :
    genRenyiDiv π α L Mbar + genRenyiDiv π α (piDual π L) Mbar ≤
      2 * genRenyiDiv π α L (powerMeanRev π (α : EReal) L) +
        2 * genRenyiDiv π α (powerMeanRev π (α : EReal) L) Mbar := by
  have hbi : genRenyiDiv π α (piDual π L) Mbar = genRenyiDiv π α L Mbar := by
    rw [genRenyiDiv_def, genRenyiDiv_def, genAlphaDiv_def, genAlphaDiv_def,
      genFDiv_piDual_left_of_reversible hπ _ L hMbar.isReversibleGenerator]
  linarith [genRenyiDiv_pythagorean_le_fStar hπ hα hL hL_pos hMbar]

/-- **Parallelogram inequality for $R_\alpha$ ($f$-projection $P_{1-\alpha}$)**:
$R_\alpha(\overline{M} \Vert L) + R_\alpha(\overline{M} \Vert L_\pi) \le
2\,R_\alpha(\overline{M} \Vert P_{1-\alpha}) + 2\,R_\alpha(P_{1-\alpha} \Vert L)$. -/
theorem genRenyiDiv_parallelogram_le_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {α : ℝ} (hα : 1 < α)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L)
    {Mbar : Matrix X X ℝ} (hMbar : IsPosReversibleGenerator π Mbar) :
    genRenyiDiv π α Mbar L + genRenyiDiv π α Mbar (piDual π L) ≤
      2 * genRenyiDiv π α Mbar (powerMeanRev π (((1 - α) : ℝ) : EReal) L) +
        2 * genRenyiDiv π α (powerMeanRev π (((1 - α) : ℝ) : EReal) L) L := by
  have hbi : genRenyiDiv π α Mbar (piDual π L) = genRenyiDiv π α Mbar L := by
    rw [genRenyiDiv_def, genRenyiDiv_def, genAlphaDiv_def, genAlphaDiv_def,
      genFDiv_piDual_right_of_reversible hπ _ hMbar.isReversibleGenerator L]
  linarith [genRenyiDiv_pythagorean_le_f hπ hα hL hL_pos hMbar]

end Renyi

/-! ### 6. Boundary Zero-Rate Counterexamples on `Fin 3` -/

section Counterexamples

/-- Irreducible, uniformly stationary, strictly positive off-diagonal, non-reversible Markov
generator on `Fin 3` with rates $2$ on $0 \to 1, 1 \to 2, 2 \to 0$, rates $1$ on
$1 \to 0, 2 \to 1, 0 \to 2$, and diagonal $-3$. -/
def posAsymGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun x y ↦ if x = y then -3 else if y = x + 1 then 2 else 1

/-- Definitional expansion of `posAsymGeneratorFinThree`. -/
theorem posAsymGeneratorFinThree_def :
    posAsymGeneratorFinThree =
      Matrix.of fun x y : Fin 3 ↦ if x = y then -3 else if y = x + 1 then 2 else 1 := rfl

/-- Pure 3-cycle Markov generator on `Fin 3` with jump rate $1$ on $0 \to 1, 1 \to 2, 2 \to 0$,
zero reverse jump rates on $1 \to 0, 2 \to 1, 0 \to 2$, and diagonal $-1$: irreducible and
stationary for the uniform distribution, with off-diagonal zeros. -/
def pureCyclicGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun x y ↦ if x = y then -1 else if y = x + 1 then 1 else 0

/-- Definitional expansion of `pureCyclicGeneratorFinThree`. -/
theorem pureCyclicGeneratorFinThree_def :
    pureCyclicGeneratorFinThree =
      Matrix.of fun x y : Fin 3 ↦ if x = y then -1 else if y = x + 1 then 1 else 0 := rfl

/-- Symmetric rate-one Markov generator on `Fin 3` with off-diagonal rates $1$ and diagonal $-2$:
a positive off-diagonal $\pi$-reversible generator for the uniform distribution. -/
def uniformReversibleFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun x y ↦ if x = y then -2 else 1

/-- Definitional expansion of `uniformReversibleFinThree`. -/
theorem uniformReversibleFinThree_def :
    uniformReversibleFinThree = Matrix.of fun x y : Fin 3 ↦ if x = y then -2 else 1 := rfl

/-- Structural properties of `posAsymGeneratorFinThree`: uniformly stationary, irreducible
uniformized chain, positive off-diagonal, and non-reversible. -/
theorem posAsymGeneratorFinThree_properties :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let L := posAsymGeneratorFinThree
    ProbabilityTheory.IsProbDist π ∧ (∀ x, 0 < π x) ∧
      L.IsMarkovGenerator ∧ HasPosOffDiag L ∧
      (L.uniformizedChain 4).IsIrreducible ∧
      π ᵥ* L = 0 ∧ ¬ IsReversibleGenerator π L := by
  have hπ_pos : ∀ x : Fin 3, 0 < (1 / 3 : ℝ) := fun _ ↦ by norm_num
  have hpos : HasPosOffDiag posAsymGeneratorFinThree := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [posAsymGeneratorFinThree_def]
  have hL : posAsymGeneratorFinThree.IsMarkovGenerator :=
    ⟨hpos.isMetzler, fun x ↦ by
      fin_cases x <;> norm_num [Fin.sum_univ_three, posAsymGeneratorFinThree_def]⟩
  have hu_pos : ∀ i j : Fin 3, 0 < (posAsymGeneratorFinThree.uniformizedChain 4) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [uniformizedChain_apply, posAsymGeneratorFinThree_def]
  have hirr : (posAsymGeneratorFinThree.uniformizedChain 4).IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess fun i j ↦ (hu_pos i j).le).mpr fun i j ↦
      hasAccess_of_pos (hu_pos i j)
  refine ⟨⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩, hπ_pos, hL, hpos, hirr, ?_, ?_⟩
  · ext y
    fin_cases y <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, posAsymGeneratorFinThree_def]
  · intro hrev
    have h01 := hrev.detailed_balance 0 1
    norm_num [posAsymGeneratorFinThree_def] at h01

/-- Boundary zero-rate witness at $0 \in \mathcal{L}(\pi)$: for `posAsymGeneratorFinThree` with
uniform $\pi$, $D_{\chi^2}(L \Vert 0) = 0 < D_{\chi^2}(L \Vert P_2)$, so $P_2$ is not an
unrestricted $f^*$-projection over $\mathcal{L}(\pi)$ and the Pythagorean identity fails at
$\overline{M} = 0$. -/
theorem posAsymGeneratorFinThree_chiSq_zero_counterexample :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let L := posAsymGeneratorFinThree
    IsReversibleGenerator π (0 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      genChiSqDiv π L 0 = 0 ∧
      genChiSqDiv π L 0 < genChiSqDiv π L (powerMeanRev π 2 L) ∧
      ¬ IsUnrestrictedGenFStarProj π chiSqDivGen L (powerMeanRev π 2 L) ∧
      genChiSqDiv π L 0 ≠
        genChiSqDiv π L (powerMeanRev π 2 L) +
          genChiSqDiv π (powerMeanRev π 2 L) 0 := by
  obtain ⟨_, hπ, hL, hpos, _, _, hnotrev⟩ := posAsymGeneratorFinThree_properties
  set π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  set L := posAsymGeneratorFinThree
  have hzero_rev : IsReversibleGenerator π (0 : Matrix (Fin 3) (Fin 3) ℝ) :=
    isReversibleGenerator_zero π
  have hL0 : genChiSqDiv π L 0 = 0 := genFDiv_zero_right π chiSqDivGen L
  have hP20 : genChiSqDiv π (powerMeanRev π 2 L) 0 = 0 :=
    genFDiv_zero_right π chiSqDivGen (powerMeanRev π 2 L)
  have hP2 : IsPosReversibleGenerator π (powerMeanRev π 2 L) :=
    isPosReversibleGenerator_powerMeanRev hπ 2 hL hpos
  have hLP_ne : L ≠ powerMeanRev π 2 L := fun heq ↦ hnotrev (heq ▸ hP2.isReversibleGenerator)
  have hLP_pos : 0 < genChiSqDiv π L (powerMeanRev π 2 L) := by
    have hnn : 0 ≤ genChiSqDiv π L (powerMeanRev π 2 L) :=
      genChiSqDiv_nonneg (fun x ↦ (hπ x).le) hL hP2.isMarkovGenerator
    have hne0 : genChiSqDiv π L (powerMeanRev π 2 L) ≠ 0 :=
      mt (genChiSqDiv_eq_zero_iff hπ hL hP2.isMarkovGenerator hpos hP2.hasPosOffDiag).mp hLP_ne
    exact lt_of_le_of_ne hnn hne0.symm
  refine ⟨hzero_rev, hL0, by linarith, ?_, ?_⟩
  · intro hunr
    have hle := hunr.2 0 hzero_rev
    change genChiSqDiv π L (powerMeanRev π 2 L) ≤ genChiSqDiv π L 0 at hle
    linarith
  · rw [hL0, hP20, add_zero]
    exact hLP_pos.ne

/-- Boundary zero-rate witness at `pureCyclicGeneratorFinThree`: for uniform $\pi$ and
$M_1 = \mathrm{uniformReversibleFinThree} \in \mathcal{L}_+(\pi)$, the pure 3-cycle $L$ is an
irreducible $\pi$-stationary Markov generator, yet under the $0\,f(a/0) = 0$ convention
$D_H(M_1 \Vert L) = 0 < D_H(P_{1/2} \Vert L)$ and $D_H(M_1 \Vert L) \ne D_H(L \Vert M_1)$. -/
theorem pureCyclicGeneratorFinThree_hellinger_boundary_counterexample :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let L := pureCyclicGeneratorFinThree
    let M₁ := uniformReversibleFinThree
    L.IsMarkovGenerator ∧ π ᵥ* L = 0 ∧
      (L.uniformizedChain 2).IsIrreducible ∧
      IsPosReversibleGenerator π M₁ ∧
      genHellingerSq π M₁ L = 0 ∧
      genHellingerSq π M₁ L <
        genHellingerSq π (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) L ∧
      genHellingerSq π M₁ L ≠ genHellingerSq π L M₁ := by
  set π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  set L := pureCyclicGeneratorFinThree
  set M₁ := uniformReversibleFinThree
  have hπ : ∀ x : Fin 3, 0 < π x := fun _ ↦ by norm_num [π]
  have hL : L.IsMarkovGenerator := by
    refine ⟨isMetzler_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · fin_cases x <;> fin_cases y <;> simp_all [L, pureCyclicGeneratorFinThree_def]
    · fin_cases x <;> norm_num [Fin.sum_univ_three, L, pureCyclicGeneratorFinThree_def]
  have hstat : π ᵥ* L = 0 := by
    ext y
    fin_cases y <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, π, L,
        pureCyclicGeneratorFinThree_def]
  have hu_nn : ∀ i j : Fin 3, 0 ≤ (L.uniformizedChain 2) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      norm_num [uniformizedChain_apply, L, pureCyclicGeneratorFinThree_def]
  have hirr : (L.uniformizedChain 2).IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hu_nn]
    have hstep : ∀ i : Fin 3, HasAccess (L.uniformizedChain 2) i (i + 1) := fun i ↦
      hasAccess_of_pos (by
        fin_cases i <;> norm_num [uniformizedChain_apply, L, pureCyclicGeneratorFinThree_def])
    have hself : ∀ i : Fin 3, HasAccess (L.uniformizedChain 2) i i := fun i ↦
      hasAccess_of_pos (by
        fin_cases i <;> norm_num [uniformizedChain_apply, L, pureCyclicGeneratorFinThree_def])
    intro i j
    fin_cases i <;> fin_cases j
    · exact hself 0
    · exact hstep 0
    · exact (hstep 0).trans hu_nn (hstep 1)
    · exact (hstep 1).trans hu_nn (hstep 2)
    · exact hself 1
    · exact hstep 1
    · exact hstep 2
    · exact (hstep 2).trans hu_nn (hstep 0)
    · exact hself 2
  have hM₁_pos : HasPosOffDiag M₁ := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [M₁, uniformReversibleFinThree_def]
  have hM₁ : IsPosReversibleGenerator π M₁ := by
    refine ⟨⟨⟨hM₁_pos.isMetzler, fun x ↦ ?_⟩, fun x y ↦ ?_⟩, hM₁_pos⟩
    · fin_cases x <;> norm_num [Fin.sum_univ_three, M₁, uniformReversibleFinThree_def]
    · fin_cases x <;> fin_cases y <;> norm_num [π, M₁, uniformReversibleFinThree_def]
  have hM₁L : genHellingerSq π M₁ L = 0 := by
    rw [genHellingerSq_def, genFDiv_def]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    suffices ∑ y ∈ Finset.univ.erase x, L x y * hellingerSqDivGen (M₁ x y / L x y) = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    fin_cases x <;> fin_cases y <;>
      simp_all [L, M₁, pureCyclicGeneratorFinThree_def, uniformReversibleFinThree_def]
  have hLM₁_pos : 0 < genHellingerSq π L M₁ := by
    rw [genHellingerSq_def, genFDiv_def]
    have hterm_nn : ∀ x : Fin 3,
        0 ≤ π x * ∑ y ∈ Finset.univ.erase x, M₁ x y * hellingerSqDivGen (L x y / M₁ x y) :=
      fun x ↦ mul_nonneg (hπ x).le <| Finset.sum_nonneg fun y hy ↦ by
        have hxy := (Finset.ne_of_mem_erase hy).symm
        exact mul_nonneg (hM₁.isMarkovGenerator.offDiag hxy)
          (by rw [hellingerSqDivGen_of_nonneg
            (div_nonneg (hL.offDiag hxy) (hM₁.isMarkovGenerator.offDiag hxy))]; positivity)
    refine Finset.sum_pos' (fun x _ ↦ hterm_nn x) ⟨1, Finset.mem_univ 1, mul_pos (hπ 1) ?_⟩
    refine Finset.sum_pos' (fun y hy ↦ ?_) ⟨0, by decide, ?_⟩
    · have hxy : (1 : Fin 3) ≠ y := (Finset.ne_of_mem_erase hy).symm
      exact mul_nonneg (hM₁.isMarkovGenerator.offDiag hxy)
        (by rw [hellingerSqDivGen_of_nonneg
          (div_nonneg (hL.offDiag hxy) (hM₁.isMarkovGenerator.offDiag hxy))]; positivity)
    · have hL10 : L 1 0 = 0 := by simp [L, pureCyclicGeneratorFinThree_def]
      have hM10 : M₁ 1 0 = 1 := by simp [M₁, uniformReversibleFinThree_def]
      rw [hL10, hM10, zero_div, hellingerSqDivGen_of_nonneg le_rfl, Real.sqrt_zero]
      norm_num
  have hPL_pos : 0 < genHellingerSq π (powerMeanRev π ((1 / 2 : ℝ) : EReal) L) L := by
    set P := powerMeanRev π ((1 / 2 : ℝ) : EReal) L
    have hP_mk : P.IsMarkovGenerator := isMarkovGenerator_powerMeanRev π _ L
    rw [genHellingerSq_def, genFDiv_def]
    refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (hπ x).le <| Finset.sum_nonneg fun y hy ↦ by
      have hxy := (Finset.ne_of_mem_erase hy).symm
      exact mul_nonneg (hL.offDiag hxy) (by
        rw [hellingerSqDivGen_of_nonneg (div_nonneg (hP_mk.offDiag hxy) (hL.offDiag hxy))]
        positivity)) ⟨0, Finset.mem_univ 0, mul_pos (hπ 0) ?_⟩
    refine Finset.sum_pos' (fun y hy ↦ ?_) ⟨1, by decide, ?_⟩
    · have hxy : (0 : Fin 3) ≠ y := (Finset.ne_of_mem_erase hy).symm
      exact mul_nonneg (hL.offDiag hxy) (by
        rw [hellingerSqDivGen_of_nonneg (div_nonneg (hP_mk.offDiag hxy) (hL.offDiag hxy))]
        positivity)
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      have hL01 : L 0 1 = 1 := by simp [L, pureCyclicGeneratorFinThree_def]
      have hL10 : L 1 0 = 0 := by simp [L, pureCyclicGeneratorFinThree_def]
      have hLπ01 : piDual π L 0 1 = 0 := by rw [piDual_of_ne π L h01, hL10, mul_zero]
      have hP01 : P 0 1 = 1 / 4 := by
        rw [show P 0 1 = ((L 0 1 ^ (1 / 2 : ℝ) + piDual π L 0 1 ^ (1 / 2 : ℝ)) / 2) ^
            (1 / (1 / 2 : ℝ)) from
          powerMeanRev_coe_of_pos_of_ne hπ (by norm_num : (0 : ℝ) < 1 / 2) hL h01]
        rw [hL01, hLπ01, Real.one_rpow, Real.zero_rpow (by norm_num),
          show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]
        norm_num
      rw [hL01, hP01, div_one, one_mul, hellingerSqDivGen_of_nonneg (by norm_num)]
      have hsq4 : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]; norm_num
  exact ⟨hL, hstat, hirr, hM₁, hM₁L, by linarith, by linarith⟩

end Counterexamples

end MatrixBlock2

end Papers.arxiv_2303_03650
