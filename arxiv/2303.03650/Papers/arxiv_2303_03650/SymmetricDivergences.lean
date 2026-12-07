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

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Papers.arxiv_2303_03650.AlphaAndRenyiProjections

import Mathlib.Analysis.Convex.Deriv

/-!
# Jensen–Shannon and Vincze–Le Cam Divergences, Bounds, and Bisection Laws

Formalizes Section 3.3 of Michael C. H. Choi and Geoffrey Wolfer, *Systematic Approaches to
Generate Reversiblizations of Markov Chains* (`arXiv:2303.03650v4`), under standard Lean axioms:
strict convexity, self-conjugacy, and zero-diagonal balancing bridges for `klFun`,
`jensenShannonDivGen`, and `vinczeLeCamDivGen`; matrix divergences `genKLDiv`,
`genJensenShannonDiv`, and `genVinczeLeCamDiv` with symmetry, ratio-sum form, $h$-divergence
representations, and self-conjugate projection equivalences; KL and $\chi^2$ upper bounds,
projection bounds, strict bounds for $L \ne M$, and $\pi$-dual bisection; plus `Fin 3` benchmarks.

## Main declarations
* `strictConvexOn_Ioi_klFun`, `hasDerivAt_klFun_one`, `klFun_pos_of_ne_one`,
  `jensenShannonDivGen`, `strictConvexOn_Ioi_jensenShannonDivGen`,
  `zeroDiagBalancingRev_jensenShannonDivGen`, `vinczeLeCamDivGen`,
  `strictConvexOn_Ioi_vinczeLeCamDivGen`, `zeroDiagBalancingRev_vinczeLeCamDivGen`.
* `genKLDiv`, `genJensenShannonDiv`, `genVinczeLeCamDiv`, `genVinczeLeCamDiv_eq_sum`,
  `genJensenShannonDiv_eq_genFDiv`, `genVinczeLeCamDiv_eq_genFDiv`,
  `isGenFStarProj_jensenShannonDivGen_iff`, `isGenFStarProj_vinczeLeCamDivGen_iff`.
* `genJensenShannonDiv_le_half_add_genKLDiv`, `genJensenShannonDiv_proj_le_half_add_genKLDiv`,
  `genJensenShannonDiv_piDual_left_of_reversible`, `genVinczeLeCamDiv_le_genChiSqDiv`,
  `genVinczeLeCamDiv_proj_le_genChiSqDiv`, `genVinczeLeCamDiv_piDual_left_of_reversible`,
  `starReversibleFinThree_boundary_counterexample`,
  `posAsymGeneratorFinThree_symmetric_divergences_benchmark`.

## Source correspondence
`paper.tex` (`arXiv:2303.03650v4`), Section 3.3 (lines 914–971):
* Definition 3.1 (lines 919–923): `jensenShannonDivGen`, `genKLDiv`,
  `genJensenShannonDiv`, `genJensenShannonDiv_comm`, `genJensenShannonDiv_eq_genFDiv`.
* Definition 3.2 (lines 924–928): `vinczeLeCamDivGen`, `genVinczeLeCamDiv`,
  `genVinczeLeCamDiv_comm`, `genVinczeLeCamDiv_eq_sum`, `genVinczeLeCamDiv_eq_genFDiv`.
* Theorem 3.4 (Eqs. (3.9)–(3.10), lines 932–954):
  `isGenFStarProj_jensenShannonDivGen_iff`, `genJensenShannonDiv_le_half_add_genKLDiv`,
  `genJensenShannonDiv_proj_le_half_add_genKLDiv`,
  `genJensenShannonDiv_piDual_left_of_reversible`.
* Theorem 3.5 (lines 958–970): `isGenFStarProj_vinczeLeCamDivGen_iff`,
  `genVinczeLeCamDiv_le_genChiSqDiv`, `genVinczeLeCamDiv_proj_le_genChiSqDiv`,
  `genVinczeLeCamDiv_piDual_left_of_reversible`.

## Formalization notes
* Under Eq. (2.1)'s convention $0 \cdot f(a / 0) = 0$ (line 215), if $L(x, y) > 0 = M(x, y)$
  ($x \ne y$, $\pi(x) > 0$), the $(x, y)$ summand of $D_h(L \Vert M)$ vanishes whereas
  $(L(x, y) + M(x, y)) / 2 > 0$. On `starReversibleFinThree` and `uniformReversibleFinThree`,
  $\Delta(L \Vert M) > D_{\chi^2}(L \Vert M) = D_{h_\Delta}(L \Vert M) = 0$ and
  $JS(L \Vert M) > \frac{1}{2}(D_{\mathrm{KL}}(L \Vert M) + D_{\mathrm{KL}}(M \Vert L))$ while
  $D_{h_{\mathrm{JS}}}(L \Vert M) = 0$ (`starReversibleFinThree_boundary_counterexample`). Both
  $h$-divergence forms and upper bounds hold on `HasPosOffDiag` (and matching off-diagonal zeros).
-/
public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2303_03650
/-! ### 1. Scalar Divergence Generators and Convexity on $(0, \infty)$ -/
section ScalarGenerators
open Matrix ProbabilityTheory InformationTheory
/-- Strict convexity of `InformationTheory.klFun` on $(0, \infty)$. -/
theorem strictConvexOn_Ioi_klFun : StrictConvexOn ℝ (Set.Ioi 0) InformationTheory.klFun :=
  InformationTheory.strictConvexOn_klFun.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
/-- The derivative of `InformationTheory.klFun` at $t = 1$ vanishes. -/
theorem hasDerivAt_klFun_one : HasDerivAt InformationTheory.klFun 0 1 := by
  simpa using InformationTheory.hasDerivAt_klFun (one_ne_zero : (1 : ℝ) ≠ 0)
/-- Strict positivity $0 < \mathrm{klFun}(t)$ for every $0 < t$ with $t \ne 1$. -/
theorem klFun_pos_of_ne_one {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) : 0 < InformationTheory.klFun t :=
  pos_of_strictConvexOn_Ioi_hasDerivAt_one strictConvexOn_Ioi_klFun
    InformationTheory.klFun_one hasDerivAt_klFun_one ht ht1
/-- The Jensen–Shannon scalar divergence generator $t \ln t - (1 + t) \ln((1 + t) / 2)$ on
$(0, \infty)$, $\ln 2$ at $0$, and $0$ on $(-\infty, 0)$. -/
noncomputable def jensenShannonDivGen (t : ℝ) : ℝ :=
  if 0 < t then t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)
  else if t = 0 then Real.log 2 else 0
/-- Definitional expansion of `jensenShannonDivGen`. -/
theorem jensenShannonDivGen_def (t : ℝ) : jensenShannonDivGen t =
    if 0 < t then t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)
    else if t = 0 then Real.log 2 else 0 := by rfl
/-- Evaluation of `jensenShannonDivGen` on strictly positive arguments $0 < t$. -/
@[simp, grind =] theorem jensenShannonDivGen_of_pos {t : ℝ} (ht : 0 < t) :
    jensenShannonDivGen t = t * Real.log t - (1 + t) * Real.log ((1 + t) / 2) := by
  simp [jensenShannonDivGen_def, ht]
/-- At $t = 0$, `jensenShannonDivGen 0 = log 2`. -/
@[simp, grind =] theorem jensenShannonDivGen_zero : jensenShannonDivGen 0 = Real.log 2 := by
  simp [jensenShannonDivGen_def]
/-- Evaluation of `jensenShannonDivGen` on strictly negative arguments $t < 0$. -/
theorem jensenShannonDivGen_of_neg {t : ℝ} (ht : t < 0) : jensenShannonDivGen t = 0 := by
  simp [jensenShannonDivGen_def, not_lt.mpr ht.le, ht.ne]
/-- At $t = 1$, `jensenShannonDivGen 1 = 0`. -/
@[grind =] theorem jensenShannonDivGen_one : jensenShannonDivGen 1 = 0 := by
  rw [jensenShannonDivGen_of_pos zero_lt_one]; norm_num
private lemma jensenShannonDivGen_eq_klFun_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    jensenShannonDivGen t = ((1 + t) / 2) *
      (InformationTheory.klFun (2 * t / (1 + t)) + InformationTheory.klFun (2 / (1 + t))) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp only [jensenShannonDivGen_zero, add_zero, mul_zero, div_one,
      InformationTheory.klFun_apply]; ring
  · have h1t : 0 < 1 + t := by linarith
    rw [jensenShannonDivGen_of_pos hpos, InformationTheory.klFun_apply,
      InformationTheory.klFun_apply, Real.log_div (mul_pos two_pos hpos).ne' h1t.ne',
      Real.log_mul two_ne_zero hpos.ne', Real.log_div two_ne_zero h1t.ne',
      Real.log_div h1t.ne' two_ne_zero]
    field_simp [h1t.ne']; ring
private lemma hasDerivAt_jensenShannonDivGen_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt jensenShannonDivGen (Real.log (2 * t / (1 + t))) t := by
  have h1t : 0 < 1 + t := by linarith
  have hmid : 0 < (1 + t) / 2 := by positivity
  have hu : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id t).const_add 1).div_const 2
  have h2_comp : HasDerivAt (fun x : ℝ ↦ ((1 + x) / 2) * Real.log ((1 + x) / 2))
      ((Real.log ((1 + t) / 2) + 1) * (1 / 2)) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_mul_log hmid.ne').comp t hu
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log ((1 + x) / 2))
      (Real.log ((1 + t) / 2) + 1) t := by
    convert h2_comp.const_mul 2 using 1 <;> [ext x; skip] <;> ring
  have hsub := (Real.hasDerivAt_mul_log ht.ne').sub h2
  rw [show (Real.log t + 1) - (Real.log ((1 + t) / 2) + 1) = Real.log t - Real.log ((1 + t) / 2)
      by ring, ← Real.log_div ht.ne' hmid.ne',
    show t / ((1 + t) / 2) = 2 * t / (1 + t) by field_simp [h1t.ne']] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx using jensenShannonDivGen_of_pos hx
/-- Derivative of `jensenShannonDivGen` at $t = 1$ vanishes. -/
theorem hasDerivAt_jensenShannonDivGen_one : HasDerivAt jensenShannonDivGen 0 1 := by
  have h := hasDerivAt_jensenShannonDivGen_of_pos zero_lt_one; norm_num at h; exact h
/-- Self-conjugacy $h^*(t) = h(t)$ of `jensenShannonDivGen` on $(0, \infty)$. -/
theorem starConjugate_jensenShannonDivGen_of_pos {t : ℝ} (ht : 0 < t) :
    starConjugate jensenShannonDivGen t = jensenShannonDivGen t := by
  rw [starConjugate_of_pos _ ht, jensenShannonDivGen_of_pos (one_div_pos.mpr ht),
    jensenShannonDivGen_of_pos ht, one_div, Real.log_inv,
    show (1 + t⁻¹) / 2 = (1 + t) / 2 / t by field_simp [ht.ne']; ring,
    Real.log_div (by positivity) ht.ne']
  field_simp [ht.ne']; ring
/-- Strict convexity of `jensenShannonDivGen` on $(0, \infty)$. -/
theorem strictConvexOn_Ioi_jensenShannonDivGen :
    StrictConvexOn ℝ (Set.Ioi 0) jensenShannonDivGen := by
  have hcont : ContinuousOn jensenShannonDivGen (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_jensenShannonDivGen_of_pos ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv jensenShannonDivGen) (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]; intro x hx y hy hxy; simp only [Set.mem_Ioi] at hx hy
    rw [(hasDerivAt_jensenShannonDivGen_of_pos hx).deriv,
      (hasDerivAt_jensenShannonDivGen_of_pos hy).deriv]
    exact Real.log_lt_log (by positivity)
      ((div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) hcont
/-- Nonnegativity $0 \le \mathrm{jensenShannonDivGen}(t)$ for all $t \in \mathbb{R}$. -/
theorem jensenShannonDivGen_nonneg (t : ℝ) : 0 ≤ jensenShannonDivGen t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · rw [jensenShannonDivGen_of_neg hneg]
  · rw [jensenShannonDivGen_zero]; exact Real.log_nonneg one_le_two
  · exact nonneg_of_convexOn_Ioi_hasDerivAt_one strictConvexOn_Ioi_jensenShannonDivGen.convexOn
      jensenShannonDivGen_one hasDerivAt_jensenShannonDivGen_one hpos
/-- Strict positivity $0 < \mathrm{jensenShannonDivGen}(t)$ for $0 < t$ with $t \ne 1$. -/
theorem jensenShannonDivGen_pos_of_ne_one {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    0 < jensenShannonDivGen t :=
  pos_of_strictConvexOn_Ioi_hasDerivAt_one strictConvexOn_Ioi_jensenShannonDivGen
    jensenShannonDivGen_one hasDerivAt_jensenShannonDivGen_one ht ht1
/-- Zero-diagonal balancing bridge from `jensenShannonDivGen` to `jensenShannonDiffRev`. -/
theorem zeroDiagBalancingRev_jensenShannonDivGen {X : Type*} [Fintype X] (π : X → ℝ)
    (L : Matrix X X ℝ) :
    zeroDiagBalancingRev π jensenShannonDivGen L = jensenShannonDiffRev π L :=
  (jensenShannonDiffRev_def π L).symm
/-- The Vincze–Le Cam generator $(t - 1)^2 / (1 + t)$ on $[0, \infty)$ ($0$ on $(-\infty, 0)$). -/
noncomputable def vinczeLeCamDivGen (t : ℝ) : ℝ := if 0 ≤ t then (t - 1) ^ 2 / (1 + t) else 0
/-- Definitional expansion of `vinczeLeCamDivGen`. -/
theorem vinczeLeCamDivGen_def (t : ℝ) :
    vinczeLeCamDivGen t = if 0 ≤ t then (t - 1) ^ 2 / (1 + t) else 0 := by rfl
/-- Evaluation of `vinczeLeCamDivGen` on nonnegative arguments $0 \le t$. -/
@[simp, grind =] theorem vinczeLeCamDivGen_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    vinczeLeCamDivGen t = (t - 1) ^ 2 / (1 + t) := by simp [vinczeLeCamDivGen_def, ht]
/-- Evaluation of `vinczeLeCamDivGen` on strictly negative arguments $t < 0$. -/
theorem vinczeLeCamDivGen_of_neg {t : ℝ} (ht : t < 0) : vinczeLeCamDivGen t = 0 := by
  simp [vinczeLeCamDivGen_def, not_le.mpr ht]
/-- At $t = 1$, `vinczeLeCamDivGen 1 = 0`. -/
@[grind =] theorem vinczeLeCamDivGen_one : vinczeLeCamDivGen 1 = 0 := by
  rw [vinczeLeCamDivGen_of_nonneg zero_le_one]; norm_num
private lemma hasDerivAt_vinczeLeCamDivGen_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt vinczeLeCamDivGen (1 - 4 / (1 + t) ^ 2) t := by
  have h1t : (1 : ℝ) + id t ≠ 0 := by simp only [id_eq]; linarith
  have hsum := ((hasDerivAt_id t).sub_const 3).add
    ((hasDerivAt_const t (4 : ℝ)).div ((hasDerivAt_id t).const_add 1) h1t)
  have hd_eq : 1 + (0 * (1 + id t) - (4 : ℝ) * 1) / (1 + id t) ^ 2 = 1 - 4 / (1 + t) ^ 2 := by
    simp only [id_eq]; ring
  rw [hd_eq] at hsum; refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
  simp only [Pi.add_apply, Pi.div_apply, id_eq,
    vinczeLeCamDivGen_of_nonneg (Set.mem_Ioi.mp hx).le]; field_simp [hx1]; ring
/-- Derivative of `vinczeLeCamDivGen` at $t = 1$ vanishes. -/
theorem hasDerivAt_vinczeLeCamDivGen_one : HasDerivAt vinczeLeCamDivGen 0 1 := by
  have h := hasDerivAt_vinczeLeCamDivGen_of_pos zero_lt_one; norm_num at h; exact h
/-- Self-conjugacy $h^*(t) = h(t)$ of `vinczeLeCamDivGen` on $(0, \infty)$. -/
theorem starConjugate_vinczeLeCamDivGen_of_pos {t : ℝ} (ht : 0 < t) :
    starConjugate vinczeLeCamDivGen t = vinczeLeCamDivGen t := by
  rw [starConjugate_of_pos _ ht, vinczeLeCamDivGen_of_nonneg (one_div_pos.mpr ht).le,
    vinczeLeCamDivGen_of_nonneg ht.le]
  field_simp [ht.ne', (by linarith : (1 : ℝ) + t ≠ 0), (by linarith : t + 1 ≠ 0)]; ring
/-- Strict convexity of `vinczeLeCamDivGen` on $(0, \infty)$. -/
theorem strictConvexOn_Ioi_vinczeLeCamDivGen :
    StrictConvexOn ℝ (Set.Ioi 0) vinczeLeCamDivGen := by
  have hcont : ContinuousOn vinczeLeCamDivGen (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_vinczeLeCamDivGen_of_pos ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv vinczeLeCamDivGen) (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]; intro x hx y hy hxy; simp only [Set.mem_Ioi] at hx hy
    rw [(hasDerivAt_vinczeLeCamDivGen_of_pos hx).deriv,
      (hasDerivAt_vinczeLeCamDivGen_of_pos hy).deriv]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by positivity)
      (by nlinarith : (1 + x) ^ 2 < (1 + y) ^ 2)]
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) hcont
/-- Nonnegativity $0 \le \mathrm{vinczeLeCamDivGen}(t)$ for all $t \in \mathbb{R}$. -/
theorem vinczeLeCamDivGen_nonneg (t : ℝ) : 0 ≤ vinczeLeCamDivGen t := by
  by_cases ht : 0 ≤ t
  · rw [vinczeLeCamDivGen_of_nonneg ht]; exact div_nonneg (sq_nonneg _) (by linarith)
  · rw [vinczeLeCamDivGen_of_neg (not_le.mp ht)]
/-- Strict positivity $0 < \mathrm{vinczeLeCamDivGen}(t)$ for $0 < t$ with $t \ne 1$. -/
theorem vinczeLeCamDivGen_pos_of_ne_one {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    0 < vinczeLeCamDivGen t := by
  rw [vinczeLeCamDivGen_of_nonneg ht.le]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht1)) (by linarith)
/-- Zero-diagonal balancing bridge from `vinczeLeCamDivGen` to `vinczeLeCamDiffRev`. -/
theorem zeroDiagBalancingRev_vinczeLeCamDivGen {X : Type*} [Fintype X] (π : X → ℝ)
    (L : Matrix X X ℝ) : zeroDiagBalancingRev π vinczeLeCamDivGen L = vinczeLeCamDiffRev π L :=
  (vinczeLeCamDiffRev_def π L).symm
end ScalarGenerators

/-! ### 2. Matrix Kullback–Leibler, Jensen–Shannon, and Vincze–Le Cam Divergences -/

section MatrixDivergences
open Matrix ProbabilityTheory InformationTheory
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma isGenFStarProj_iff_of_selfConjugate {π : X → ℝ} {h : ℝ → ℝ}
    (hh : ∀ t > 0, starConjugate h t = h t) {L M₀ : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    IsGenFStarProj π h L M₀ ↔ IsGenFProj π h L M₀ := by
  rw [isGenFStarProj_iff_starConjugate hL, isGenFProj_iff, isGenFProj_iff]
  refine and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ ?_
  rw [genFDiv_congr_pos π (fun t ht ↦ hh t ht) hM₀.hasPosOffDiag hL,
    genFDiv_congr_pos π (fun t ht ↦ hh t ht) hM.hasPosOffDiag hL]
private lemma isUniqueGenFStarProj_iff_of_selfConjugate {π : X → ℝ} {h : ℝ → ℝ}
    (hh : ∀ t > 0, starConjugate h t = h t) {L M₀ : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    IsUniqueGenFStarProj π h L M₀ ↔ IsUniqueGenFProj π h L M₀ := by
  rw [isUniqueGenFStarProj_iff_starConjugate hL, isUniqueGenFProj_iff, isUniqueGenFProj_iff]
  refine and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ ?_
  rw [genFDiv_congr_pos π (fun t ht ↦ hh t ht) hM₀.hasPosOffDiag hL,
    genFDiv_congr_pos π (fun t ht ↦ hh t ht) hM.hasPosOffDiag hL]

/-- Generator Kullback–Leibler divergence $D_{\mathrm{KL}}(M \Vert L) =
D_{\mathrm{klFun}}(M \Vert L)$ between square matrices $M, L$. -/
noncomputable def genKLDiv (π : X → ℝ) (M L : Matrix X X ℝ) : ℝ :=
  genFDiv π InformationTheory.klFun M L
/-- Definitional expansion of `genKLDiv`. -/
theorem genKLDiv_def (π : X → ℝ) (M L : Matrix X X ℝ) :
    genKLDiv π M L = genFDiv π InformationTheory.klFun M L := by rfl
/-- Self-divergence $D_{\mathrm{KL}}(L \Vert L) = 0$. -/
@[simp, grind =] theorem genKLDiv_self (π : X → ℝ) (L : Matrix X X ℝ) : genKLDiv π L L = 0 :=
  genFDiv_self π InformationTheory.klFun_one L
/-- Nonnegativity $0 \le D_{\mathrm{KL}}(M \Vert L)$ for Markov generators when $\pi \ge 0$. -/
theorem genKLDiv_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {M L : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator) : 0 ≤ genKLDiv π M L :=
  genFDiv_nonneg hπ hM hL fun _ ht ↦ InformationTheory.klFun_nonneg ht
/-- Faithfulness $D_{\mathrm{KL}}(M \Vert L) = 0 \iff M = L$ on positive off-diagonal Markov
generators when $\pi > 0$. -/
theorem genKLDiv_eq_zero_iff_of_posOffDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x) {M L : Matrix X X ℝ}
    (hM : M.IsMarkovGenerator) (hL : L.IsMarkovGenerator) (hM_pos : HasPosOffDiag M)
    (hL_pos : HasPosOffDiag L) : genKLDiv π M L = 0 ↔ M = L :=
  genFDiv_eq_zero_iff_of_posOffDiag hπ hM hL hM_pos hL_pos InformationTheory.klFun_one
    fun _ ht ht1 ↦ klFun_pos_of_ne_one ht ht1
/-- Bisection $D_{\mathrm{KL}}(M \Vert L) = D_{\mathrm{KL}}(M_\pi \Vert L_\pi)$ for $\pi > 0$. -/
theorem genKLDiv_piDual_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (M L : Matrix X X ℝ) :
    genKLDiv π M L = genKLDiv π (piDual π M) (piDual π L) :=
  genFDiv_piDual_piDual hπ InformationTheory.klFun M L
/-- Left bisection $D_{\mathrm{KL}}(L \Vert \overline{M}) =
D_{\mathrm{KL}}(L_\pi \Vert \overline{M})$ for $\overline{M} \in \mathcal{L}(\pi)$ ($\pi > 0$). -/
theorem genKLDiv_piDual_left_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (L : Matrix X X ℝ)
    {Mbar : Matrix X X ℝ} (hMbar : IsReversibleGenerator π Mbar) :
    genKLDiv π L Mbar = genKLDiv π (piDual π L) Mbar :=
  genFDiv_piDual_left_of_reversible hπ InformationTheory.klFun L hMbar
/-- Right bisection $D_{\mathrm{KL}}(\overline{M} \Vert L) =
D_{\mathrm{KL}}(\overline{M} \Vert L_\pi)$ for $\overline{M} \in \mathcal{L}(\pi)$ ($\pi > 0$). -/
theorem genKLDiv_piDual_right_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {Mbar : Matrix X X ℝ} (hMbar : IsReversibleGenerator π Mbar) (L : Matrix X X ℝ) :
    genKLDiv π Mbar L = genKLDiv π Mbar (piDual π L) :=
  genFDiv_piDual_right_of_reversible hπ InformationTheory.klFun hMbar L

/-- Generator Jensen–Shannon divergence $JS(L \Vert M) =
\overline{D}_{\mathrm{klFun}}(L \Vert M) + \overline{D}_{\mathrm{klFun}}(M \Vert L)$. -/
noncomputable def genJensenShannonDiv (π : X → ℝ) (L M : Matrix X X ℝ) : ℝ :=
  genFDivBar π InformationTheory.klFun L M + genFDivBar π InformationTheory.klFun M L
/-- Definitional expansion of `genJensenShannonDiv`. -/
theorem genJensenShannonDiv_def (π : X → ℝ) (L M : Matrix X X ℝ) : genJensenShannonDiv π L M =
    genFDivBar π InformationTheory.klFun L M + genFDivBar π InformationTheory.klFun M L := by rfl
/-- Unconditional symmetry $JS(L \Vert M) = JS(M \Vert L)$. -/
theorem genJensenShannonDiv_comm (π : X → ℝ) (L M : Matrix X X ℝ) :
    genJensenShannonDiv π L M = genJensenShannonDiv π M L := add_comm _ _
/-- Self-divergence $JS(L \Vert L) = 0$. -/
@[simp, grind =] theorem genJensenShannonDiv_self (π : X → ℝ) (L : Matrix X X ℝ) :
    genJensenShannonDiv π L L = 0 := by
  rw [genJensenShannonDiv_def, genFDivBar_self π InformationTheory.klFun_one L, add_zero]
/-- Nonnegativity $0 \le JS(L \Vert M)$ for Markov generators when $\pi \ge 0$. -/
theorem genJensenShannonDiv_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {L M : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator) : 0 ≤ genJensenShannonDiv π L M := by
  rw [genJensenShannonDiv_def, genFDivBar_def, genFDivBar_def]
  exact add_nonneg
    (genFDiv_nonneg hπ hL ((hL.add hM).smul (by norm_num)) fun _ ht ↦
      InformationTheory.klFun_nonneg ht)
    (genFDiv_nonneg hπ hM ((hM.add hL).smul (by norm_num)) fun _ ht ↦
      InformationTheory.klFun_nonneg ht)
private lemma jensenShannon_summand_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ((1 / 2 : ℝ) * (a + b)) * InformationTheory.klFun (a / ((1 / 2 : ℝ) * (a + b))) +
        ((1 / 2 : ℝ) * (b + a)) * InformationTheory.klFun (b / ((1 / 2 : ℝ) * (b + a))) =
      b * jensenShannonDivGen (a / b) := by
  have hab : 0 < a + b := by linarith
  have h1t : 0 < 1 + a / b := by positivity
  rw [jensenShannonDivGen_eq_klFun_of_nonneg (div_nonneg ha hb.le)]
  have harg1 : a / ((1 / 2 : ℝ) * (a + b)) = 2 * (a / b) / (1 + a / b) := by
    field_simp [hb.ne', hab.ne', h1t.ne']; ring
  have harg2 : b / ((1 / 2 : ℝ) * (b + a)) = 2 / (1 + a / b) := by
    rw [add_comm b a]; field_simp [hb.ne', hab.ne', h1t.ne']; ring
  have hcoef : b * ((1 + a / b) / 2) = (1 / 2 : ℝ) * (a + b) := by field_simp [hb.ne']; ring
  rw [harg1, harg2, ← mul_assoc, hcoef]; ring
private lemma genJensenShannonDiv_eq_genFDiv_aux (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : ∀ ⦃x y : X⦄, x ≠ y → 0 ≤ L x y) (hM : ∀ ⦃x y : X⦄, x ≠ y → 0 ≤ M x y)
    (hsupp : ∀ x y, x ≠ y → M x y = 0 → L x y = 0) :
    genJensenShannonDiv π L M = genFDiv π jensenShannonDivGen L M := by
  rw [genJensenShannonDiv_def, genFDivBar_def, genFDivBar_def, genFDiv_def, genFDiv_def,
    genFDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (π x * ·) <| Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  by_cases hM0 : M x y = 0
  · simp [hM0, hsupp x y hxy hM0]
  · exact jensenShannon_summand_eq (hL hxy) (lt_of_le_of_ne (hM hxy) (Ne.symm hM0))
/-- Representation $JS(L \Vert M) = D_{h_{\mathrm{JS}}}(L \Vert M)$ for Markov generators when
every off-diagonal zero of $M$ is also an off-diagonal zero of $L$. -/
theorem genJensenShannonDiv_eq_genFDiv_of_support_imp (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hsupp : ∀ x y, x ≠ y → M x y = 0 → L x y = 0) :
    genJensenShannonDiv π L M = genFDiv π jensenShannonDivGen L M :=
  genJensenShannonDiv_eq_genFDiv_aux π (fun _ _ hxy ↦ hL.offDiag hxy)
    (fun _ _ hxy ↦ hM.offDiag hxy) hsupp
/-- Representation $JS(L \Vert M) = D_{h_{\mathrm{JS}}}(L \Vert M)$ for Markov generators with
matching off-diagonal zero sets. -/
theorem genJensenShannonDiv_eq_genFDiv_of_support_eq (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hsupp : ∀ x y, x ≠ y → (L x y = 0 ↔ M x y = 0)) :
    genJensenShannonDiv π L M = genFDiv π jensenShannonDivGen L M :=
  genJensenShannonDiv_eq_genFDiv_of_support_imp π hL hM fun x y hxy ↦ (hsupp x y hxy).mpr
/-- Representation $JS(L \Vert M) = D_{h_{\mathrm{JS}}}(L \Vert M)$ on positive off-diagonal
matrices. -/
theorem genJensenShannonDiv_eq_genFDiv (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) :
    genJensenShannonDiv π L M = genFDiv π jensenShannonDivGen L M :=
  genJensenShannonDiv_eq_genFDiv_aux π (fun _ _ hxy ↦ (hL hxy).le) (fun _ _ hxy ↦ (hM hxy).le)
    fun _ _ hxy h0 ↦ absurd h0 (hM hxy).ne'
/-- Faithfulness $JS(L \Vert M) = 0 \iff L = M$ on positive off-diagonal Markov generators when
$\pi > 0$. -/
theorem genJensenShannonDiv_eq_zero_iff_of_posOffDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L M : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) (hM_pos : HasPosOffDiag M) :
    genJensenShannonDiv π L M = 0 ↔ L = M :=
  (genJensenShannonDiv_eq_genFDiv π hL_pos hM_pos).symm ▸
    genFDiv_eq_zero_iff_of_posOffDiag hπ hL hM hL_pos hM_pos jensenShannonDivGen_one
      fun _ ht ht1 ↦ jensenShannonDivGen_pos_of_ne_one ht ht1
/-- Self-conjugate equivalence $M^{h^*} = M^h$ of interior projections for
`jensenShannonDivGen`. -/
theorem isGenFStarProj_jensenShannonDivGen_iff {π : X → ℝ} {L M₀ : Matrix X X ℝ}
    (hL : HasPosOffDiag L) :
    IsGenFStarProj π jensenShannonDivGen L M₀ ↔ IsGenFProj π jensenShannonDivGen L M₀ :=
  isGenFStarProj_iff_of_selfConjugate (fun _ ht ↦ starConjugate_jensenShannonDivGen_of_pos ht) hL
/-- Self-conjugate equivalence of unique interior projections for `jensenShannonDivGen`. -/
theorem isUniqueGenFStarProj_jensenShannonDivGen_iff {π : X → ℝ} {L M₀ : Matrix X X ℝ}
    (hL : HasPosOffDiag L) : IsUniqueGenFStarProj π jensenShannonDivGen L M₀ ↔
      IsUniqueGenFProj π jensenShannonDivGen L M₀ :=
  isUniqueGenFStarProj_iff_of_selfConjugate
    (fun _ ht ↦ starConjugate_jensenShannonDivGen_of_pos ht) hL

/-- Generator Vincze–Le Cam divergence
$\Delta(L \Vert M) = 2\,\overline{D}_{\chi^2}(L \Vert M)$. -/
noncomputable def genVinczeLeCamDiv (π : X → ℝ) (L M : Matrix X X ℝ) : ℝ :=
  2 * genFDivBar π chiSqDivGen L M
/-- Definitional expansion of `genVinczeLeCamDiv`. -/
theorem genVinczeLeCamDiv_def (π : X → ℝ) (L M : Matrix X X ℝ) :
    genVinczeLeCamDiv π L M = 2 * genFDivBar π chiSqDivGen L M := by rfl
private lemma chiSq_midpoint_summand_comm (a b : ℝ) :
    ((1 / 2 : ℝ) * (a + b)) * chiSqDivGen (a / ((1 / 2 : ℝ) * (a + b))) =
      ((1 / 2 : ℝ) * (b + a)) * chiSqDivGen (b / ((1 / 2 : ℝ) * (b + a))) := by
  rw [add_comm b a]; by_cases hab : a + b = 0
  · simp [hab]
  · rw [chiSqDivGen_def, chiSqDivGen_def]; field_simp [hab]; ring
/-- Symmetry $2\,\overline{D}_{\chi^2}(L \Vert M) = 2\,\overline{D}_{\chi^2}(M \Vert L)$. -/
theorem genVinczeLeCamDiv_eq_two_mul_genFDivBar_swap (π : X → ℝ) (L M : Matrix X X ℝ) :
    2 * genFDivBar π chiSqDivGen L M = 2 * genFDivBar π chiSqDivGen M L := by
  congr 1; rw [genFDivBar_def, genFDivBar_def, genFDiv_def, genFDiv_def]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (π x * ·) <| Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact chiSq_midpoint_summand_comm (L x y) (M x y)
/-- Unconditional symmetry $\Delta(L \Vert M) = \Delta(M \Vert L)$. -/
theorem genVinczeLeCamDiv_comm (π : X → ℝ) (L M : Matrix X X ℝ) :
    genVinczeLeCamDiv π L M = genVinczeLeCamDiv π M L :=
  genVinczeLeCamDiv_eq_two_mul_genFDivBar_swap π L M
private lemma genVinczeLeCamDiv_eq_sum_aux (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : ∀ ⦃x y : X⦄, x ≠ y → 0 ≤ L x y) (hM : ∀ ⦃x y : X⦄, x ≠ y → 0 ≤ M x y) :
    genVinczeLeCamDiv π L M =
      ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, (L x y - M x y) ^ 2 / (L x y + M x y) := by
  rw [genVinczeLeCamDiv_def, genFDivBar_def, genFDiv_def,
    Finset.mul_sum (Finset.univ : Finset X) _ (2 : ℝ)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, mul_comm (2 : ℝ) (π x), mul_assoc,
    Finset.mul_sum (Finset.univ.erase x) _ (2 : ℝ)]
  refine congrArg (π x * ·) <| Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  have ha := hL hxy; have hb := hM hxy
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  by_cases hab : L x y + M x y = 0
  · simp [show L x y = 0 by linarith, show M x y = 0 by linarith]
  · rw [chiSqDivGen_def]; field_simp [hab]; ring
/-- Closed off-diagonal ratio-sum representation of $\Delta(L \Vert M)$ for Markov generators. -/
theorem genVinczeLeCamDiv_eq_sum (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator) : genVinczeLeCamDiv π L M =
      ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, (L x y - M x y) ^ 2 / (L x y + M x y) :=
  genVinczeLeCamDiv_eq_sum_aux π (fun _ _ hxy ↦ hL.offDiag hxy) (fun _ _ hxy ↦ hM.offDiag hxy)
/-- Self-divergence $\Delta(L \Vert L) = 0$. -/
@[simp, grind =] theorem genVinczeLeCamDiv_self (π : X → ℝ) (L : Matrix X X ℝ) :
    genVinczeLeCamDiv π L L = 0 := by
  rw [genVinczeLeCamDiv_def, genFDivBar_self π chiSqDivGen_one L, mul_zero]
/-- Nonnegativity $0 \le \Delta(L \Vert M)$ for Markov generators when $\pi \ge 0$. -/
theorem genVinczeLeCamDiv_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {L M : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator) : 0 ≤ genVinczeLeCamDiv π L M := by
  rw [genVinczeLeCamDiv_def, genFDivBar_def]
  exact mul_nonneg zero_le_two <|
    genFDiv_nonneg hπ hL ((hL.add hM).smul (by norm_num)) fun t _ ↦ by
      rw [chiSqDivGen_def]; exact sq_nonneg (t - 1)
private lemma genVinczeLeCamDiv_eq_genFDiv_aux (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : ∀ ⦃x y : X⦄, x ≠ y → 0 ≤ L x y) (hM : ∀ ⦃x y : X⦄, x ≠ y → 0 ≤ M x y)
    (hsupp : ∀ x y, x ≠ y → M x y = 0 → L x y = 0) :
    genVinczeLeCamDiv π L M = genFDiv π vinczeLeCamDivGen L M := by
  rw [genVinczeLeCamDiv_eq_sum_aux π hL hM, genFDiv_def]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (π x * ·) <| Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  have ha := hL hxy; have hb := hM hxy
  by_cases hM0 : M x y = 0
  · simp [hM0, hsupp x y hxy hM0]
  · have hb_pos : 0 < M x y := lt_of_le_of_ne hb (Ne.symm hM0)
    have hab : L x y + M x y ≠ 0 := by linarith
    have h1t : (1 : ℝ) + L x y / M x y ≠ 0 := by positivity
    rw [vinczeLeCamDivGen_of_nonneg (div_nonneg ha hb)]; field_simp [hM0, hab, h1t]; ring
/-- Representation $\Delta(L \Vert M) = D_{h_\Delta}(L \Vert M)$ when off-diagonal zeros of $M$
are zeros of $L$. -/
theorem genVinczeLeCamDiv_eq_genFDiv_of_support_imp (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hsupp : ∀ x y, x ≠ y → M x y = 0 → L x y = 0) :
    genVinczeLeCamDiv π L M = genFDiv π vinczeLeCamDivGen L M :=
  genVinczeLeCamDiv_eq_genFDiv_aux π (fun _ _ hxy ↦ hL.offDiag hxy)
    (fun _ _ hxy ↦ hM.offDiag hxy) hsupp
/-- Representation $\Delta(L \Vert M) = D_{h_\Delta}(L \Vert M)$ under matching off-diagonal
zero sets. -/
theorem genVinczeLeCamDiv_eq_genFDiv_of_support_eq (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hsupp : ∀ x y, x ≠ y → (L x y = 0 ↔ M x y = 0)) :
    genVinczeLeCamDiv π L M = genFDiv π vinczeLeCamDivGen L M :=
  genVinczeLeCamDiv_eq_genFDiv_of_support_imp π hL hM fun x y hxy ↦ (hsupp x y hxy).mpr
/-- Representation $\Delta(L \Vert M) = D_{h_\Delta}(L \Vert M)$ on `HasPosOffDiag` matrices. -/
theorem genVinczeLeCamDiv_eq_genFDiv (π : X → ℝ) {L M : Matrix X X ℝ}
    (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) :
    genVinczeLeCamDiv π L M = genFDiv π vinczeLeCamDivGen L M :=
  genVinczeLeCamDiv_eq_genFDiv_aux π (fun _ _ hxy ↦ (hL hxy).le) (fun _ _ hxy ↦ (hM hxy).le)
    fun _ _ hxy h0 ↦ absurd h0 (hM hxy).ne'
/-- Faithfulness $\Delta(L \Vert M) = 0 \iff L = M$ on positive off-diagonal Markov generators
when $\pi > 0$. -/
theorem genVinczeLeCamDiv_eq_zero_iff_of_posOffDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L M : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) (hM_pos : HasPosOffDiag M) :
    genVinczeLeCamDiv π L M = 0 ↔ L = M :=
  (genVinczeLeCamDiv_eq_genFDiv π hL_pos hM_pos).symm ▸
    genFDiv_eq_zero_iff_of_posOffDiag hπ hL hM hL_pos hM_pos vinczeLeCamDivGen_one
      fun _ ht ht1 ↦ vinczeLeCamDivGen_pos_of_ne_one ht ht1
/-- Self-conjugate equivalence $M^{h^*} = M^h$ of interior projections for `vinczeLeCamDivGen`. -/
theorem isGenFStarProj_vinczeLeCamDivGen_iff {π : X → ℝ} {L M₀ : Matrix X X ℝ}
    (hL : HasPosOffDiag L) :
    IsGenFStarProj π vinczeLeCamDivGen L M₀ ↔ IsGenFProj π vinczeLeCamDivGen L M₀ :=
  isGenFStarProj_iff_of_selfConjugate (fun _ ht ↦ starConjugate_vinczeLeCamDivGen_of_pos ht) hL
/-- Self-conjugate equivalence of unique interior projections for `vinczeLeCamDivGen`. -/
theorem isUniqueGenFStarProj_vinczeLeCamDivGen_iff {π : X → ℝ} {L M₀ : Matrix X X ℝ}
    (hL : HasPosOffDiag L) : IsUniqueGenFStarProj π vinczeLeCamDivGen L M₀ ↔
      IsUniqueGenFProj π vinczeLeCamDivGen L M₀ :=
  isUniqueGenFStarProj_iff_of_selfConjugate
    (fun _ ht ↦ starConjugate_vinczeLeCamDivGen_of_pos ht) hL

end MatrixDivergences

/-! ### 3. Divergence Upper Bounds, Projection Inequalities, and Bisection Laws -/

section DivergenceBounds
open Matrix ProbabilityTheory InformationTheory
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma strictConvexOn_Ioi_chiSqDivGen : StrictConvexOn ℝ (Set.Ioi 0) chiSqDivGen := by
  refine ⟨convex_Ioi 0, fun x _ y _ hxy u v hu _ huv ↦ ?_⟩
  have hv' : v = 1 - u := by linarith
  simp only [chiSqDivGen_def, smul_eq_mul, hv']
  have hpos : 0 < u * (1 - u) * (x - y) ^ 2 :=
    mul_pos (mul_pos hu (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith [show u * (x - 1) ^ 2 + (1 - u) * (y - 1) ^ 2 -
      (u * x + (1 - u) * y - 1) ^ 2 = u * (1 - u) * (x - y) ^ 2 by ring]
private lemma midpoint_apply_lt_half_of_ne {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ((1 / 2 : ℝ) * (a + b)) * f (a / ((1 / 2 : ℝ) * (a + b))) <
      (1 / 2 : ℝ) * (b * f (a / b)) := by
  have hs : 0 < a + b := add_pos ha hb
  have huv : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hs.ne']
  have hne : (1 : ℝ) ≠ a / b := fun h1 ↦ hab ((div_eq_one_iff_eq hb.ne').mp h1.symm)
  have hcomb : (a / (a + b)) • (1 : ℝ) + (b / (a + b)) • (a / b) =
      a / ((1 / 2 : ℝ) * (a + b)) := by simp only [smul_eq_mul]; field_simp [hb.ne', hs.ne']; ring
  have hsc := hf.2 zero_lt_one (div_pos ha hb) hne (div_pos ha hs) (div_pos hb hs) huv
  rw [hcomb, hf1] at hsc; simp only [smul_eq_mul, mul_zero, zero_add] at hsc
  calc ((1 / 2 : ℝ) * (a + b)) * f (a / ((1 / 2 : ℝ) * (a + b)))
      < ((1 / 2 : ℝ) * (a + b)) * (b / (a + b) * f (a / b)) :=
        mul_lt_mul_of_pos_left hsc (by positivity)
    _ = (1 / 2 : ℝ) * (b * f (a / b)) := by field_simp [hs.ne']
private lemma genFDivBar_lt_half_genFDiv_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {L M : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) (hM_pos : HasPosOffDiag M) (hne : L ≠ M) :
    genFDivBar π f L M < (1 / 2 : ℝ) * genFDiv π f L M := by
  have hex : ∃ x y, x ≠ y ∧ L x y ≠ M x y := by
    by_contra h_all; push Not at h_all
    exact hne (eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [hL.row_sum, hM.row_sum])
      fun x y hxy ↦ h_all x y hxy)
  rcases hex with ⟨x₀, y₀, hxy₀, hne₀⟩
  have hterm_le : ∀ x : X, ∀ y ∈ Finset.univ.erase x,
      ((1 / 2 : ℝ) • (L + M)) x y * f (L x y / ((1 / 2 : ℝ) • (L + M)) x y) ≤
        (1 / 2 : ℝ) * (M x y * f (L x y / M x y)) := fun x y hy ↦ by
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    by_cases heq : L x y = M x y
    · rw [heq, show (1 / 2 : ℝ) * (M x y + M x y) = M x y by ring,
        div_self (hM_pos hxy).ne', hf1]; ring_nf; rfl
    · exact (midpoint_apply_lt_half_of_ne hf hf1 (hL_pos hxy) (hM_pos hxy) heq).le
  rw [genFDivBar_def, genFDiv_def, genFDiv_def,
    Finset.mul_sum (Finset.univ : Finset X) _ (1 / 2 : ℝ)]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · rw [← mul_assoc, mul_comm (1 / 2 : ℝ) (π x), mul_assoc,
      Finset.mul_sum (Finset.univ.erase x) _ (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hterm_le x)) (hπ x).le
  · rw [← mul_assoc, mul_comm (1 / 2 : ℝ) (π x₀), mul_assoc,
      Finset.mul_sum (Finset.univ.erase x₀) _ (1 / 2 : ℝ)]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (hterm_le x₀)
      ⟨y₀, Finset.mem_erase.mpr ⟨hxy₀.symm, Finset.mem_univ y₀⟩, ?_⟩) (hπ x₀)
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact midpoint_apply_lt_half_of_ne hf hf1 (hL_pos hxy₀) (hM_pos hxy₀) hne₀
/-- **Bounding Jensen–Shannon by Kullback–Leibler**: $JS(L \Vert M) \le
\frac{1}{2}(D_{\mathrm{KL}}(L \Vert M) + D_{\mathrm{KL}}(M \Vert L))$ ($\pi \ge 0$). -/
theorem genJensenShannonDiv_le_half_add_genKLDiv {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {L M : Matrix X X ℝ} (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) :
    genJensenShannonDiv π L M ≤ (1 / 2 : ℝ) * (genKLDiv π L M + genKLDiv π M L) := by
  have h1 := genFDivBar_le_half_genFDiv hπ InformationTheory.convexOn_Ioi_klFun
    InformationTheory.klFun_one hL hM
  have h2 := genFDivBar_le_half_genFDiv hπ InformationTheory.convexOn_Ioi_klFun
    InformationTheory.klFun_one hM hL
  rw [genJensenShannonDiv_def, genKLDiv_def, genKLDiv_def]; linarith
/-- Strict inequality $JS(L \Vert M) < \frac{1}{2}(D_{\mathrm{KL}}(L \Vert M) +
D_{\mathrm{KL}}(M \Vert L))$ for distinct positive off-diagonal Markov generators ($\pi > 0$). -/
theorem genJensenShannonDiv_lt_half_add_genKLDiv_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L M : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) (hM_pos : HasPosOffDiag M) (hne : L ≠ M) :
    genJensenShannonDiv π L M < (1 / 2 : ℝ) * (genKLDiv π L M + genKLDiv π M L) := by
  have h1 := genFDivBar_lt_half_genFDiv_of_ne hπ strictConvexOn_Ioi_klFun
    InformationTheory.klFun_one hL hM hL_pos hM_pos hne
  have h2 := genFDivBar_lt_half_genFDiv_of_ne hπ strictConvexOn_Ioi_klFun
    InformationTheory.klFun_one hM hL hM_pos hL_pos hne.symm
  rw [genJensenShannonDiv_def, genKLDiv_def, genKLDiv_def]; linarith
/-- **Jensen–Shannon $h^*$-projection KL bound**: $JS(L \Vert M^{h^*}) \le
\frac{1}{2}(D_{\mathrm{KL}}(L \Vert \overline{M}) + D_{\mathrm{KL}}(\overline{M} \Vert L))$. -/
theorem genJensenShannonDiv_proj_le_half_add_genKLDiv {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {L Mh Mbar : Matrix X X ℝ} (hL : HasPosOffDiag L)
    (hMh : IsGenFStarProj π jensenShannonDivGen L Mh) (hMbar : IsPosReversibleGenerator π Mbar) :
    genJensenShannonDiv π L Mh ≤ (1 / 2 : ℝ) * (genKLDiv π L Mbar + genKLDiv π Mbar L) := by
  rw [genJensenShannonDiv_eq_genFDiv π hL hMh.1.hasPosOffDiag]
  exact (hMh.2 Mbar hMbar).trans ((genJensenShannonDiv_eq_genFDiv π hL
    hMbar.hasPosOffDiag).symm.trans_le (genJensenShannonDiv_le_half_add_genKLDiv hπ hL
      hMbar.hasPosOffDiag))
/-- **Jensen–Shannon $h$-projection KL bound**: $JS(L \Vert M^h) \le
\frac{1}{2}(D_{\mathrm{KL}}(L \Vert \overline{M}) + D_{\mathrm{KL}}(\overline{M} \Vert L))$. -/
theorem genJensenShannonDiv_fProj_le_half_add_genKLDiv {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {L Mh Mbar : Matrix X X ℝ} (hL : HasPosOffDiag L)
    (hMh : IsGenFProj π jensenShannonDivGen L Mh) (hMbar : IsPosReversibleGenerator π Mbar) :
    genJensenShannonDiv π L Mh ≤ (1 / 2 : ℝ) * (genKLDiv π L Mbar + genKLDiv π Mbar L) :=
  genJensenShannonDiv_proj_le_half_add_genKLDiv hπ hL
    ((isGenFStarProj_jensenShannonDivGen_iff hL).mpr hMh) hMbar
/-- **Bisection property of $JS$**: $JS(L \Vert M) = JS(L_\pi \Vert M_\pi)$ when $\pi > 0$. -/
theorem genJensenShannonDiv_piDual_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (L M : Matrix X X ℝ) :
    genJensenShannonDiv π L M = genJensenShannonDiv π (piDual π L) (piDual π M) := by
  rw [genJensenShannonDiv_def, genJensenShannonDiv_def,
    genFDivBar_piDual_piDual hπ InformationTheory.klFun L M,
    genFDivBar_piDual_piDual hπ InformationTheory.klFun M L]
/-- **Reversible bisection of $JS$**: $JS(L \Vert \overline{M}) = JS(L_\pi \Vert \overline{M})$
for $\pi > 0$ and $\overline{M} \in \mathcal{L}(\pi)$. -/
theorem genJensenShannonDiv_piDual_left_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (L : Matrix X X ℝ) {Mbar : Matrix X X ℝ} (hMbar : IsReversibleGenerator π Mbar) :
    genJensenShannonDiv π L Mbar = genJensenShannonDiv π (piDual π L) Mbar := by
  rw [genJensenShannonDiv_piDual_piDual hπ L Mbar, hMbar.piDual_eq hπ]
/-- Stationary $\ell^2(\pi)$-adjoint bisection $JS(L \Vert \overline{M}) =
JS(L^* \Vert \overline{M})$ ($\pi > 0$, $\pi L = 0$, $\overline{M} \in \mathcal{L}(\pi)$). -/
theorem genJensenShannonDiv_weightedAdjoint_left_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L Mbar : Matrix X X ℝ} (hMbar : IsReversibleGenerator π Mbar) (hstat : π ᵥ* L = 0) :
    genJensenShannonDiv π L Mbar =
      genJensenShannonDiv π (ProbabilityTheory.weightedAdjoint π L) Mbar := by
  rw [← piDual_eq_weightedAdjoint_of_stationary (fun x ↦ (hπ x).ne') hstat]
  exact genJensenShannonDiv_piDual_left_of_reversible hπ L hMbar
/-- **Bounding Vincze–Le Cam by $\chi^2$**: $\Delta(L \Vert M) \le D_{\chi^2}(L \Vert M)$ on
`HasPosOffDiag` matrices when $\pi \ge 0$. -/
theorem genVinczeLeCamDiv_le_genChiSqDiv {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {L M : Matrix X X ℝ} (hL : HasPosOffDiag L) (hM : HasPosOffDiag M) :
    genVinczeLeCamDiv π L M ≤ genChiSqDiv π L M := by
  have h := genFDivBar_le_half_genFDiv hπ strictConvexOn_Ioi_chiSqDivGen.convexOn
    chiSqDivGen_one hL hM
  rw [genVinczeLeCamDiv_def, genChiSqDiv_def]; linarith
/-- Strict inequality $\Delta(L \Vert M) < D_{\chi^2}(L \Vert M)$ for distinct positive
off-diagonal Markov generators ($\pi > 0$). -/
theorem genVinczeLeCamDiv_lt_genChiSqDiv_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L M : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hM : M.IsMarkovGenerator)
    (hL_pos : HasPosOffDiag L) (hM_pos : HasPosOffDiag M) (hne : L ≠ M) :
    genVinczeLeCamDiv π L M < genChiSqDiv π L M := by
  have h := genFDivBar_lt_half_genFDiv_of_ne hπ strictConvexOn_Ioi_chiSqDivGen
    chiSqDivGen_one hL hM hL_pos hM_pos hne
  rw [genVinczeLeCamDiv_def, genChiSqDiv_def]; linarith
/-- **Vincze–Le Cam $h^*$-projection $\chi^2$ bound**: $\Delta(L \Vert M^{h^*}) \le
D_{\chi^2}(L \Vert \overline{M})$ for every $\overline{M} \in \mathcal{L}_+(\pi)$. -/
theorem genVinczeLeCamDiv_proj_le_genChiSqDiv {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {L Mh Mbar : Matrix X X ℝ} (hL : HasPosOffDiag L)
    (hMh : IsGenFStarProj π vinczeLeCamDivGen L Mh) (hMbar : IsPosReversibleGenerator π Mbar) :
    genVinczeLeCamDiv π L Mh ≤ genChiSqDiv π L Mbar := by
  rw [genVinczeLeCamDiv_eq_genFDiv π hL hMh.1.hasPosOffDiag]
  exact (hMh.2 Mbar hMbar).trans ((genVinczeLeCamDiv_eq_genFDiv π hL
    hMbar.hasPosOffDiag).symm.trans_le (genVinczeLeCamDiv_le_genChiSqDiv hπ hL
      hMbar.hasPosOffDiag))
/-- **Vincze–Le Cam $h$-projection $\chi^2$ bound**: $\Delta(L \Vert M^h) \le
D_{\chi^2}(L \Vert \overline{M})$ for every $\overline{M} \in \mathcal{L}_+(\pi)$. -/
theorem genVinczeLeCamDiv_fProj_le_genChiSqDiv {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {L Mh Mbar : Matrix X X ℝ} (hL : HasPosOffDiag L)
    (hMh : IsGenFProj π vinczeLeCamDivGen L Mh) (hMbar : IsPosReversibleGenerator π Mbar) :
    genVinczeLeCamDiv π L Mh ≤ genChiSqDiv π L Mbar :=
  genVinczeLeCamDiv_proj_le_genChiSqDiv hπ hL
    ((isGenFStarProj_vinczeLeCamDivGen_iff hL).mpr hMh) hMbar
/-- **Bisection property of $\Delta$**: $\Delta(L \Vert M) = \Delta(L_\pi \Vert M_\pi)$
($\pi > 0$). -/
theorem genVinczeLeCamDiv_piDual_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (L M : Matrix X X ℝ) :
    genVinczeLeCamDiv π L M = genVinczeLeCamDiv π (piDual π L) (piDual π M) := by
  rw [genVinczeLeCamDiv_def, genVinczeLeCamDiv_def, genFDivBar_piDual_piDual hπ chiSqDivGen L M]
/-- **Reversible bisection of $\Delta$**: $\Delta(L \Vert \overline{M}) =
\Delta(L_\pi \Vert \overline{M})$ for $\pi > 0$ and $\overline{M} \in \mathcal{L}(\pi)$. -/
theorem genVinczeLeCamDiv_piDual_left_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (L : Matrix X X ℝ) {Mbar : Matrix X X ℝ} (hMbar : IsReversibleGenerator π Mbar) :
    genVinczeLeCamDiv π L Mbar = genVinczeLeCamDiv π (piDual π L) Mbar := by
  rw [genVinczeLeCamDiv_piDual_piDual hπ L Mbar, hMbar.piDual_eq hπ]
/-- Stationary $\ell^2(\pi)$-adjoint bisection $\Delta(L \Vert \overline{M}) =
\Delta(L^* \Vert \overline{M})$ ($\pi > 0$, $\pi L = 0$, $\overline{M} \in \mathcal{L}(\pi)$). -/
theorem genVinczeLeCamDiv_weightedAdjoint_left_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L Mbar : Matrix X X ℝ} (hMbar : IsReversibleGenerator π Mbar) (hstat : π ᵥ* L = 0) :
    genVinczeLeCamDiv π L Mbar =
      genVinczeLeCamDiv π (ProbabilityTheory.weightedAdjoint π L) Mbar := by
  rw [← piDual_eq_weightedAdjoint_of_stationary (fun x ↦ (hπ x).ne') hstat]
  exact genVinczeLeCamDiv_piDual_left_of_reversible hπ L hMbar
end DivergenceBounds
/-! ### 4. Boundary Zero-Rate Counterexample and Non-Vacuity Benchmark on `Fin 3` -/
section CounterexamplesAndBenchmark
open Matrix ProbabilityTheory InformationTheory
/-- Symmetric Markov generator on the star graph over `Fin 3` with hub `0`: unit jump rates on
`0 ↔ 1` and `0 ↔ 2`, zero jump rates on `1 ↔ 2`, and zero row sums. -/
def starReversibleFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun x y ↦ if x = y then (if x = 0 then -2 else -1) else if x = 0 ∨ y = 0 then 1 else 0
/-- Definitional expansion of `starReversibleFinThree`. -/
theorem starReversibleFinThree_def : starReversibleFinThree = Matrix.of fun x y : Fin 3 ↦
    if x = y then (if x = 0 then -2 else -1) else if x = 0 ∨ y = 0 then 1 else 0 := by rfl
private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div, Real.log_inv] at h; linarith
private lemma isPosReversibleGenerator_uniformReversibleFinThree :
    IsPosReversibleGenerator (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) uniformReversibleFinThree := by
  have hpos : HasPosOffDiag uniformReversibleFinThree := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [uniformReversibleFinThree_def]
  refine ⟨⟨⟨hpos.isMetzler, fun x ↦ ?_⟩, fun x y ↦ ?_⟩, hpos⟩
  · fin_cases x <;> norm_num [Fin.sum_univ_three, uniformReversibleFinThree_def]
  · fin_cases x <;> fin_cases y <;> norm_num [uniformReversibleFinThree_def]
/-- Boundary zero-rate counterexample on `Fin 3`: for uniform $\pi$, $L =
\mathrm{uniformReversibleFinThree} \in \mathcal{L}_+(\pi)$, and nonzero irreducible
$M = \mathrm{starReversibleFinThree} \in \mathcal{L}(\pi)$, the $0 \cdot f(a / 0) = 0$ convention
has $\Delta(L \Vert M) > D_{\chi^2}(L \Vert M)$, $\Delta(L \Vert M) \ne D_{h_\Delta}(L \Vert M)$,
$JS(L \Vert M) > \frac{1}{2}(D_{\mathrm{KL}}(L \Vert M) + D_{\mathrm{KL}}(M \Vert L))$, and
$JS(L \Vert M) \ne D_{h_{\mathrm{JS}}}(L \Vert M)$. -/
theorem starReversibleFinThree_boundary_counterexample :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ); let L := uniformReversibleFinThree
    let M := starReversibleFinThree
    IsPosReversibleGenerator π L ∧ IsReversibleGenerator π M ∧ M ≠ 0 ∧
      (M.uniformizedChain 3).IsIrreducible ∧ genVinczeLeCamDiv π L M > genChiSqDiv π L M ∧
      genVinczeLeCamDiv π L M ≠ genFDiv π vinczeLeCamDivGen L M ∧
      genJensenShannonDiv π L M > (1 / 2 : ℝ) * (genKLDiv π L M + genKLDiv π M L) ∧
      genJensenShannonDiv π L M ≠ genFDiv π jensenShannonDivGen L M := by
  set π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  set L := uniformReversibleFinThree; set M := starReversibleFinThree
  have hL : IsPosReversibleGenerator π L := isPosReversibleGenerator_uniformReversibleFinThree
  have hM : IsReversibleGenerator π M := by
    refine ⟨⟨isMetzler_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩, fun x y ↦ ?_⟩
    · fin_cases x <;> fin_cases y <;> simp_all [M, starReversibleFinThree_def]
    · fin_cases x <;> norm_num [Fin.sum_univ_three, M, starReversibleFinThree_def]
    · fin_cases x <;> fin_cases y <;> norm_num [π, M, starReversibleFinThree_def]
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have h01 : M 0 1 = 0 := by simp [h0]
    norm_num [M, starReversibleFinThree_def] at h01
  have hu_nn : ∀ i j : Fin 3, 0 ≤ (M.uniformizedChain 3) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      norm_num [uniformizedChain_apply, M, starReversibleFinThree_def]
  have hirr : (M.uniformizedChain 3).IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hu_nn]
    have h0 : ∀ j, HasAccess (M.uniformizedChain 3) 0 j := fun j ↦ hasAccess_of_pos (by
      fin_cases j <;> norm_num [uniformizedChain_apply, M, starReversibleFinThree_def])
    have hj0 : ∀ i, HasAccess (M.uniformizedChain 3) i 0 := fun i ↦ hasAccess_of_pos (by
      fin_cases i <;> norm_num [uniformizedChain_apply, M, starReversibleFinThree_def])
    exact fun i j ↦ (hj0 i).trans hu_nn (h0 j)
  have hv : genVinczeLeCamDiv π L M = 2 / 3 := by
    rw [genVinczeLeCamDiv_eq_sum π hL.isMarkovGenerator hM.isMarkovGenerator]
    norm_num [Fin.sum_univ_three, π, L, M, uniformReversibleFinThree_def,
      starReversibleFinThree_def]
  have hjs : genJensenShannonDiv π L M = (2 / 3 : ℝ) * Real.log 2 := by
    rw [genJensenShannonDiv_def, genFDivBar_def, genFDivBar_def, genFDiv_def, genFDiv_def]
    norm_num [Fin.sum_univ_three, InformationTheory.klFun_apply, π, L, M,
      uniformReversibleFinThree_def, starReversibleFinThree_def]; ring
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  refine ⟨hL, hM, hM_ne, hirr, ?_, ?_, ?_, ?_⟩
  · rw [hv, genChiSqDiv_def, genFDiv_def]
    norm_num [Fin.sum_univ_three, chiSqDivGen_def, π, L, M, uniformReversibleFinThree_def,
      starReversibleFinThree_def]
  · rw [hv, genFDiv_def]
    norm_num [Fin.sum_univ_three, vinczeLeCamDivGen_def, π, L, M, uniformReversibleFinThree_def,
      starReversibleFinThree_def]
  · have hkl : genKLDiv π L M + genKLDiv π M L = 2 / 3 := by
      rw [genKLDiv_def, genKLDiv_def, genFDiv_def, genFDiv_def]
      norm_num [Fin.sum_univ_three, InformationTheory.klFun_apply, π, L, M,
        uniformReversibleFinThree_def, starReversibleFinThree_def]
    rw [hjs, hkl]; linarith
  · have hfjs : genFDiv π jensenShannonDivGen L M = 0 := by
      rw [genFDiv_def]
      norm_num [Fin.sum_univ_three, jensenShannonDivGen_def, π, L, M,
        uniformReversibleFinThree_def, starReversibleFinThree_def]
    rw [hjs, hfjs]; linarith
/-- Intended-domain non-vacuity benchmark on `Fin 3`: for uniform $\pi$,
$L = \mathrm{posAsymGeneratorFinThree}$, and $\overline{M} = \mathrm{uniformReversibleFinThree}
\in \mathcal{L}_+(\pi)$, both $JS(L \Vert \overline{M})$ and $\Delta(L \Vert \overline{M})$ are
strictly positive, strictly below their KL and $\chi^2$ bounds, equal to their $h$-divergence
forms, and invariant under $L \mapsto L_\pi$. -/
theorem posAsymGeneratorFinThree_symmetric_divergences_benchmark :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ); let L := posAsymGeneratorFinThree
    let Mbar := uniformReversibleFinThree
    ProbabilityTheory.IsProbDist π ∧ (∀ x, 0 < π x) ∧
      L.IsMarkovGenerator ∧ HasPosOffDiag L ∧ ¬ IsReversibleGenerator π L ∧
      IsPosReversibleGenerator π Mbar ∧ 0 < genJensenShannonDiv π L Mbar ∧
      genJensenShannonDiv π L Mbar = genFDiv π jensenShannonDivGen L Mbar ∧
      genJensenShannonDiv π L Mbar < (1 / 2 : ℝ) * (genKLDiv π L Mbar + genKLDiv π Mbar L) ∧
      genJensenShannonDiv π L Mbar = genJensenShannonDiv π (piDual π L) Mbar ∧
      0 < genVinczeLeCamDiv π L Mbar ∧
      genVinczeLeCamDiv π L Mbar = genFDiv π vinczeLeCamDivGen L Mbar ∧
      genVinczeLeCamDiv π L Mbar < genChiSqDiv π L Mbar ∧
      genVinczeLeCamDiv π L Mbar = genVinczeLeCamDiv π (piDual π L) Mbar := by
  obtain ⟨hprob, hπ, hL, hL_pos, _, _, hnotrev⟩ := posAsymGeneratorFinThree_properties
  set π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  set L := posAsymGeneratorFinThree; set Mbar := uniformReversibleFinThree
  have hMbar : IsPosReversibleGenerator π Mbar :=
    isPosReversibleGenerator_uniformReversibleFinThree
  have hM_pos : HasPosOffDiag Mbar := hMbar.hasPosOffDiag
  have hne : L ≠ Mbar := fun heq ↦ hnotrev (heq ▸ hMbar.isReversibleGenerator)
  have hπ_nn : ∀ x, 0 ≤ π x := fun x ↦ (hπ x).le
  have hjs_pos : 0 < genJensenShannonDiv π L Mbar :=
    lt_of_le_of_ne (genJensenShannonDiv_nonneg hπ_nn hL hMbar.isMarkovGenerator)
      (Ne.symm (mt (genJensenShannonDiv_eq_zero_iff_of_posOffDiag hπ hL
        hMbar.isMarkovGenerator hL_pos hM_pos).mp hne))
  have hv_pos : 0 < genVinczeLeCamDiv π L Mbar :=
    lt_of_le_of_ne (genVinczeLeCamDiv_nonneg hπ_nn hL hMbar.isMarkovGenerator)
      (Ne.symm (mt (genVinczeLeCamDiv_eq_zero_iff_of_posOffDiag hπ hL
        hMbar.isMarkovGenerator hL_pos hM_pos).mp hne))
  exact ⟨hprob, hπ, hL, hL_pos, hnotrev, hMbar, hjs_pos,
    genJensenShannonDiv_eq_genFDiv π hL_pos hM_pos,
    genJensenShannonDiv_lt_half_add_genKLDiv_of_ne hπ hL hMbar.isMarkovGenerator hL_pos hM_pos
      hne,
    genJensenShannonDiv_piDual_left_of_reversible hπ L hMbar.isReversibleGenerator, hv_pos,
    genVinczeLeCamDiv_eq_genFDiv π hL_pos hM_pos,
    genVinczeLeCamDiv_lt_genChiSqDiv_of_ne hπ hL hMbar.isMarkovGenerator hL_pos hM_pos hne,
    genVinczeLeCamDiv_piDual_left_of_reversible hπ L hMbar.isReversibleGenerator⟩
end CounterexamplesAndBenchmark
end Papers.arxiv_2303_03650
