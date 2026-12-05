module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, William Verreault,
   "Nonlinear expansions in reproducing kernel Hilbert spaces", arXiv:2310.01269,
   https://arxiv.org/abs/2310.01269, DOI: https://doi.org/10.1007/s43670-023-00069-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01269.BlaschkeUnwinding

import PaperLib.Analysis.Complex.AnalyticBesov.ZeroCapacity
import PaperLib.Analysis.Fourier.TakenakaMalmquist
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Finite Blaschke Factorization, Model Spaces, and Repaired Blaschke-Sequence Unwinding

Formalizes Sections 5.3--5.4 (`\label{Blaschke-section}`, lines 557--650) of Javad Mashreghi and
William Verreault, *Nonlinear expansions in reproducing kernel Hilbert spaces* (`arXiv:2310.01269`),
together with the Erratum #3 counterexample and sharp repair for `Cor:hp-non-blaschke`:

1. **First-stage finite Blaschke factorization & unwinding reduction** (lines 557--606):
   `exists_finiteBlaschke_factorization_entire` extracts all zeros with multiplicity of
   $F(z) - F(0)$ in $\mathbb{D}$ into a finite Blaschke product $\mathbf{B}_1 = B_N$ with
   $\lambda_0 = 0$ and nowhere-vanishing analytic cofactor $F_1$ on an enlarged disc
   (`1 < R'`); `blaschke_unwinding_first_stage` proves the vanishing of
   the first $N - 1$ Blaschke unwinding coefficients and splits off $F(0) + F_1(0) \mathbf{B}_1$.
2. **Blaschke-sequence model-space orthogonal decomposition** (lines 633--646):
   `modelSpace_takenakaMalmquist_orthonormal` establishes orthonormality, membership in the model
   space $K_B = \ker T_{\bar B} = \mathrm{ran}\, Q_B = (B H^2)^\perp$, and the Fourier
   coefficient identity; `blaschke_dec_ortho_two` proves `\label{E:dec-f-ortho2}` for every
   $f \in H^2(\mathbb{D})$.
3. **Erratum #3 counterexample and sharp repair** (`\label{Cor:hp-non-blaschke}`, lines 612--630):
   `cor_hp_non_blaschke_counterexample` proves that `Cor:hp-non-blaschke` fails as stated even
   for the constant function $F \equiv 1$ and $\lambda_n = 1 - 2^{-(n+1)}$ (where the series terms
   vanish identically while $(B T_{\bar B} 1 + 1)(0) = |B(0)|^2 + 1 > 1 = F(0)$);
   `blaschke_unwinding_blaschke_repaired` proves the exact $H^2(\mathbb{D})$ convergence holding
   for all $f \in H^2(\mathbb{D})$ upon retaining the boundary term
   $-\bar\lambda_N (T_{\bar B_N} f)(\lambda_N) B_{N+1}$.

## Main declarations

- `Papers.arxiv_2310_01269.exists_finiteBlaschke_factorization_entire`,
  `Papers.arxiv_2310_01269.blaschke_unwinding_first_stage`.
- `Papers.arxiv_2310_01269.blaschke_dec_ortho_two`,
  `Papers.arxiv_2310_01269.modelSpace_takenakaMalmquist_orthonormal`.
- `Papers.arxiv_2310_01269.cor_hp_non_blaschke_counterexample`,
  `Papers.arxiv_2310_01269.blaschke_unwinding_blaschke_repaired`.

## Source correspondence

In `main.tex` (`arXiv:2310.01269`, Sections 5.3--5.4):
- `\label{E:tmp-f0-f0}`, `\label{E:rep-bwin-2}` (lines 557--606):
  `exists_finiteBlaschke_factorization_entire`, `blaschke_unwinding_first_stage`.
- `\label{E:dec-f-ortho2}` (lines 633--646): `blaschke_dec_ortho_two`,
  `modelSpace_takenakaMalmquist_orthonormal`.
- `\label{Cor:hp-non-blaschke}` (lines 612--630): `cor_hp_non_blaschke_counterexample`,
  `blaschke_unwinding_blaschke_repaired`.

## Formalization Notes

In `main.tex` (lines 612--630),
the stated unwinding formula for a Blaschke sequence $(\lambda_n)$ omits the telescoping boundary
term $-\bar\lambda_N (T_{\bar B_N} f)(\lambda_N) B_{N+1}$. Unlike the non-Blaschke case, $B_N$
does not tend to $0$ on $\mathbb{D}$; for $F \equiv 1$ and $\lambda_n = 1 - 2^{-(n+1)}$, every
series term vanishes while $(B T_{\bar B} 1 + 1)(0) = |B(0)|^2 + 1 > 1$
(`cor_hp_non_blaschke_counterexample`). Retaining the boundary term yields unconditional $H^2$
convergence for all $f \in H^2(\mathbb{D})$ (`blaschke_unwinding_blaschke_repaired`).
-/

public section

namespace Papers.arxiv_2310_01269

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open Complex.DiskHardySpace
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

section Helpers

private lemma hardyQ_apply' (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyQ p hp b f = f - hardyMulOp p b (hardyCoAnalyticToeplitz p hp b f) :=
  eq_sub_of_add_eq (hardy_step0 p hp b f).symm

private lemma hardyMulOp_one_apply' (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    hardyMulOp p (1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) f = f := by
  ext z hz
  rw [hardyMulOp_apply_of_mem p 1 f hz, bcfZeroExtend_one_of_mem hz, one_mul]

private lemma hardyMulOp_mul_apply' (p : ℝ) [Fact (1 ≤ p)]
    (b₁ b₂ : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyMulOp p (b₁ * b₂) f = hardyMulOp p b₁ (hardyMulOp p b₂ f) := by
  ext z hz
  rw [hardyMulOp_apply_of_mem p (b₁ * b₂) f hz, bcfZeroExtend_mul_of_mem b₁ b₂ hz,
    hardyMulOp_apply_of_mem p b₁ _ hz, hardyMulOp_apply_of_mem p b₂ f hz, mul_assoc]

private lemma hardyMulOp_smul_apply' (p : ℝ) [Fact (1 ≤ p)] (c : ℂ)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyMulOp p (c • b) f = c • hardyMulOp p b f := by
  ext z hz
  rw [hardyMulOp_apply_of_mem p (c • b) f hz, bcfZeroExtend_smul_of_mem c b hz,
    DiskHardySpace.smul_apply, hardyMulOp_apply_of_mem p b f hz, mul_assoc]

private lemma hardyCoAnalyticToeplitz_one_apply' (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) :
    hardyCoAnalyticToeplitz p hp (1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) f = f := by
  change hardyCoAnalyticToeplitz p hp 1 f = id f
  refine congrFun (Continuous.ext_on (dense_span_cauchyKernel p)
    (hardyCoAnalyticToeplitz p hp 1).continuous continuous_id fun x hx ↦ ?_) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    rw [hardyCoAnalyticToeplitz_cauchyKernel p hp 1 hw, bcfZeroExtend_one_of_mem hw,
      star_one, one_smul, id_eq]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, id_eq] at hx hy ⊢; rw [hx, hy]
  | smul c x _ hx => simp only [map_smul, id_eq] at hx ⊢; rw [hx]

private lemma hardyCoAnalyticToeplitz_smul_apply' (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (c : ℂ)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyCoAnalyticToeplitz p hp (c • b) f = star c • hardyCoAnalyticToeplitz p hp b f := by
  refine DFunLike.congr_fun (ContinuousLinearMap.ext fun g ↦ congrFun (Continuous.ext_on
    (dense_span_cauchyKernel p) (hardyCoAnalyticToeplitz p hp (c • b)).continuous
    ((star c) • hardyCoAnalyticToeplitz p hp b).continuous fun x hx ↦ ?_) g) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    rw [hardyCoAnalyticToeplitz_cauchyKernel p hp (c • b) hw, bcfZeroExtend_smul_of_mem c b hw,
      star_mul', _root_.smul_apply, hardyCoAnalyticToeplitz_cauchyKernel p hp b hw,
      smul_smul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul d x _ hx => simp only [map_smul, hx]

private lemma circle_star_mul_self (u : Circle) : star (u : ℂ) * (u : ℂ) = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj',
    show ‖(u : ℂ)‖ = 1 from Circle.norm_coe u, Complex.ofReal_one, one_pow]

private lemma hardyQ_smul_circle' (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (u : Circle)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyQ p hp ((u : ℂ) • b) f = hardyQ p hp b f := by
  rw [hardyQ_apply', hardyQ_apply', hardyCoAnalyticToeplitz_smul_apply', map_smul,
    hardyMulOp_smul_apply', smul_smul, circle_star_mul_self u, one_smul]

private lemma toHardySpace_cauchyKernel' {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    toHardySpace (cauchyKernel 2 w hw) = TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩ := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [Pi.zero_apply, sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz1,
    ← neg_one_smul ℂ (TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩),
    TauCeti.HardySpace.diskFunction_smul, diskFunction_toHardySpace _ hz,
    cauchyKernel_apply_of_mem 2 hw hz,
    TauCeti.HardySpace.diskFunction_reproducingKernel ⟨w, hw⟩ hz1,
    Complex.star_def]
  ring

private lemma inner_toHardySpace_hardyCoAnalytic'
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f g : DiskHardySpace 2) :
    ⟪toHardySpace f, toHardySpace (hardyCoAnalyticToeplitz 2 (by norm_num) b g)⟫_ℂ =
      ⟪toHardySpace (hardyMulOp 2 b f), toHardySpace g⟫_ℂ := by
  let L1 : DiskHardySpace 2 →L[ℂ] ℂ :=
    (innerSL ℂ (toHardySpace f)).comp
      (toHardySpace.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (hardyCoAnalyticToeplitz 2 (by norm_num) b))
  let L2 : DiskHardySpace 2 →L[ℂ] ℂ :=
    (innerSL ℂ (toHardySpace (hardyMulOp 2 b f))).comp
      toHardySpace.toContinuousLinearEquiv.toContinuousLinearMap
  change L1 g = L2 g
  refine congrFun (Continuous.ext_on (dense_span_cauchyKernel 2) L1.continuous L2.continuous
    fun x hx ↦ ?_) g
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    change ⟪toHardySpace f,
        toHardySpace (hardyCoAnalyticToeplitz 2 (by norm_num) b (cauchyKernel 2 w hw))⟫_ℂ =
      ⟪toHardySpace (hardyMulOp 2 b f), toHardySpace (cauchyKernel 2 w hw)⟫_ℂ
    have hrepro : ∀ u : DiskHardySpace 2,
        ⟪toHardySpace u, TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩⟫_ℂ = star (u w) := fun u ↦ by
      rw [← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel,
        diskFunction_toHardySpace u hw]
      rfl
    rw [hardyCoAnalyticToeplitz_cauchyKernel 2 (by norm_num) b hw, map_smul, inner_smul_right,
      toHardySpace_cauchyKernel' hw, hrepro f, hrepro (hardyMulOp 2 b f),
      hardyMulOp_apply_of_mem 2 b f hw, star_mul']
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

private lemma satisfiesHardyBound_of_continuousOn_closedBall {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall (0 : ℂ) 1)) :
    SatisfiesHardyBound 2 F := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF
  refine ⟨max M 0 ^ 2, fun r hr ↦ ?_⟩
  rw [radialMean_def]
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖F ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) := by
    refine Continuous.rpow_const (Continuous.norm ?_) fun _ ↦ Or.inr (by norm_num)
    exact hF.comp_continuous (continuous_const.mul continuous_circleChar) fun θ ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]
      exact hr.2.le
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  calc ∫ θ : AddCircle (1 : ℝ), ‖F ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ∂unitCircleMeasure
      ≤ ∫ _ : AddCircle (1 : ℝ), max M 0 ^ 2 ∂unitCircleMeasure :=
        integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun θ ↦ by
            have hz : (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
              exact hr.2.le
            rw [Real.rpow_two]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hM _ hz).trans (le_max_left _ _)) 2
    _ = max M 0 ^ 2 := by simp [MeasureTheory.probReal_univ]

private lemma paperBlaschke_telescoping_identity' (lam : ℕ → ℂ)
    (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (f : DiskHardySpace 2) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      ((1 - (‖lam n‖ : ℂ) ^ 2) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f (lam n)) •
        hardyMulOp 2 (blaschkeSeqPartialProd lam hlam n) (cauchyKernel 2 (lam n) (hlam n))) =
      (f (lam 0) • monomial 2 0 +
        ∑ n ∈ Finset.range N,
          (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1)) f
              (lam (n + 1)) -
            star (lam n) *
              hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f
                (lam n)) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (n + 1)) (monomial 2 0)) -
      (star (lam N) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f (lam N)) •
        hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N + 1)) (monomial 2 0) := by
  let B := blaschkeSeqPartialProd lam hlam
  let c : ℕ → ℂ := fun n ↦ hardyCoAnalyticToeplitz 2 (by norm_num) (B n) f (lam n)
  let u : ℕ → DiskHardySpace 2 := fun n ↦ hardyMulOp 2 (B n) (monomial 2 0)
  have hu0 : u 0 = monomial 2 0 := by
    dsimp [u, B]; rw [blaschkeSeqPartialProd_zero, hardyMulOp_one_apply']
  have hc0 : c 0 = f (lam 0) := by
    dsimp [c, B]; rw [blaschkeSeqPartialProd_zero, hardyCoAnalyticToeplitz_one_apply']
  have hterm : ∀ n : ℕ,
      ((1 - (‖lam n‖ : ℂ) ^ 2) * c n) • hardyMulOp 2 (B n) (cauchyKernel 2 (lam n) (hlam n)) =
        c n • u n - (star (lam n) * c n) • u (n + 1) := fun n ↦ by
    have hlin := congrArg (hardyMulOp 2 (B n)) (paperBlaschke_cauchyKernel_linear (lam n) (hlam n))
    rw [map_add, map_smul, map_smul, ← hardyMulOp_mul_apply', ← blaschkeSeqPartialProd_succ] at hlin
    have hker : (1 - (‖lam n‖ : ℂ) ^ 2) • hardyMulOp 2 (B n) (cauchyKernel 2 (lam n) (hlam n)) =
        u n - star (lam n) • u (n + 1) := by
      dsimp only [u, B]
      exact eq_sub_of_add_eq hlin
    rw [mul_comm, ← smul_smul, hker, smul_sub, smul_smul, mul_comm (c n)]
  change (∑ n ∈ Finset.range (N + 1),
      ((1 - (‖lam n‖ : ℂ) ^ 2) * c n) • hardyMulOp 2 (B n) (cauchyKernel 2 (lam n) (hlam n))) =
    (f (lam 0) • monomial 2 0 +
      ∑ n ∈ Finset.range N, (c (n + 1) - star (lam n) * c n) • u (n + 1)) -
    (star (lam N) * c N) • u (N + 1)
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun n ↦ c n • u n),
    Finset.sum_range_succ (fun n ↦ (star (lam n) * c n) • u (n + 1)), sub_smul,
    Finset.sum_sub_distrib, hu0, hc0]
  abel

end Helpers

section FirstStageFactorization

private lemma exists_list_of_mult (S : Finset ℂ) (m : ℂ → ℕ) :
    ∃ L : List ℂ, (∀ a ∈ L, a ∈ S) ∧ ∀ a : ℂ, L.count a = if a ∈ S then m a else 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨[], fun _ h ↦ by simp at h, fun _ ↦ by simp⟩
  | @insert a s has ih =>
    obtain ⟨L, hLs, hLc⟩ := ih
    refine ⟨List.replicate (m a) a ++ L, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · rcases List.mem_append.mp hx with hx1 | hx2
      · rw [List.eq_of_mem_replicate hx1]; exact Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem (hLs x hx2)
    · rw [List.count_append, List.count_replicate, hLc x]
      by_cases hxa : a = x
      · subst hxa
        simp [has]
      · simp [hxa, Ne.symm hxa]

private lemma analyticOrderAt_blaschkeFactor_self' {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (blaschkeFactor a) a = 1 := by
  have hden : 1 - starRingEnd ℂ a * a ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha
  have han : AnalyticAt ℂ (blaschkeFactor a) a :=
    analyticOnNhd_blaschkeFactor a a fun h ↦ hden (by rw [h, sub_self])
  refine han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (blaschkeFactor_self a) ?_
  have hd : HasDerivAt (blaschkeFactor a) ((1 - starRingEnd ℂ a * a)⁻¹) a := by
    have hdiv := ((hasDerivAt_id a).sub_const a).div
      (by simpa using ((hasDerivAt_id a).const_mul (starRingEnd ℂ a)).const_sub 1) hden
    exact hdiv.congr_deriv (by
      dsimp only [id]; rw [sub_self, zero_mul, sub_zero, one_mul, sq, div_mul_cancel_left₀ hden])
  rw [hd.deriv]; exact inv_ne_zero hden

private lemma analyticOrderAt_finiteBlaschkeProd_eq {N : ℕ} (σ : Fin N → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (finiteBlaschkeProd σ) w =
      ((by classical exact (Finset.univ.filter fun i : Fin N ↦ σ i = w).card : ℕ) : ℕ∞) := by
  classical
  induction N with
  | zero =>
    have h1 : finiteBlaschkeProd σ = fun _ ↦ (1 : ℂ) := by
      ext z; simp [finiteBlaschkeProd_apply]
    rw [h1]
    simp [(analyticAt_const.analyticOrderAt_eq_zero).mpr one_ne_zero]
  | succ N ih =>
    let σ' : Fin N → ℂ := fun i ↦ σ i.castSucc
    let a : ℂ := σ (Fin.last N)
    have hσ' : ∀ i, σ' i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ hσ i.castSucc
    have ha : a ∈ Metric.ball (0 : ℂ) 1 := hσ (Fin.last N)
    have hprod_eq : finiteBlaschkeProd σ = fun z ↦ finiteBlaschkeProd σ' z * blaschkeFactor a z :=
      funext fun z ↦ by
        rw [finiteBlaschkeProd_apply, finiteBlaschkeProd_apply, Fin.prod_univ_castSucc]
    have hord_mul : analyticOrderAt (finiteBlaschkeProd σ) w =
        analyticOrderAt (finiteBlaschkeProd σ') w + analyticOrderAt (blaschkeFactor a) w :=
      hprod_eq ▸ analyticOrderAt_mul
        (analyticOnNhd_finiteBlaschkeProd_closedBall hσ' w (ball_subset_closedBall hw))
        (analyticOnNhd_blaschkeFactor a w fun h ↦
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw ha (by rw [h, sub_self]))
    have hcard_eq : (Finset.univ.filter fun i : Fin (N + 1) ↦ σ i = w).card =
        (Finset.univ.filter fun i : Fin N ↦ σ' i = w).card + (if a = w then 1 else 0) := by
      simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]; rfl
    rw [hord_mul, ih σ' hσ', hcard_eq, Nat.cast_add]
    congr 1
    by_cases haw : a = w
    · subst haw; simp [analyticOrderAt_blaschkeFactor_self' ha]
    · have han : AnalyticAt ℂ (blaschkeFactor a) w :=
        analyticOnNhd_blaschkeFactor a w fun h ↦
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw ha (by rw [h, sub_self])
      have hne0 : blaschkeFactor a w ≠ 0 := by
        rw [blaschkeFactor_def]
        exact div_ne_zero (sub_ne_zero.mpr (Ne.symm haw))
          (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw ha)
      simp [haw, han.analyticOrderAt_eq_zero.mpr hne0]

/-- **First-stage finite Blaschke factorization** (`E:tmp-f0-f0`, `E:tmp-f0-f02`, `main.tex`,
lines 558--569): if $F$ is a non-constant entire function, then $F(z) - F(0)$ factors on an
enlarged disc $B(0, R')$ ($1 < R'$) as $\mathbf{B}_1(z) F_1(z)$, where
$\mathbf{B}_1(z) = \prod_{i=0}^{N-1} \frac{\lambda_i - z}{1 - \bar\lambda_i z}$ is a finite
Blaschke product ($N \ge 1$, $\lambda_0 = 0$) collecting all zeros of $F(z) - F(0)$ in $\mathbb{D}$
with multiplicity, and $F_1$ is analytic on $B(0, R')$ with no zeros in $\mathbb{D}$. -/
theorem exists_finiteBlaschke_factorization_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hne : ∃ z₀ : ℂ, F z₀ ≠ F 0) :
    ∃ (N : ℕ) (hN : 0 < N) (R' : ℝ) (lam : Fin N → ℂ) (F₁ : ℂ → ℂ),
      1 < R' ∧
      (∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) ∧
      lam ⟨0, hN⟩ = 0 ∧
      DifferentiableOn ℂ F₁ (Metric.ball (0 : ℂ) R') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, F₁ z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R',
        F z - F 0 = (∏ i : Fin N, (lam i - z) / (1 - star (lam i) * z)) * F₁ z) := by
  classical
  let g : ℂ → ℂ := fun z ↦ F z - F 0
  have hg_diff : Differentiable ℂ g := hF.sub_const (F 0)
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hzero_fin_cl : ({w : ℂ | w ∈ Metric.closedBall (0 : ℂ) 1 ∧ g w = 0}).Finite := by
    by_contra hinf
    obtain ⟨zacc, _, hzacc⟩ := (Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall (0 : ℂ) 1) fun _ hw ↦ hw.1)
    have hfreq : ∃ᶠ z in 𝓝[≠] zacc, g z = 0 := by
      rw [accPt_iff_frequently] at hzacc
      rw [frequently_nhdsWithin_iff]
      exact hzacc.mono fun z ⟨hne, hz⟩ ↦ ⟨hz.2, hne⟩
    have hg0 : Set.EqOn g 0 Set.univ :=
      hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ zacc)
        hfreq
    obtain ⟨z₀, hz₀⟩ := hne
    exact hz₀ (sub_eq_zero.mp (hg0 (Set.mem_univ z₀)))
  have hzero_fin : ({w : ℂ | w ∈ Metric.ball (0 : ℂ) 1 ∧ g w = 0}).Finite :=
    hzero_fin_cl.subset fun _ hw ↦ ⟨ball_subset_closedBall hw.1, hw.2⟩
  let S : Finset ℂ := hzero_fin.toFinset
  have hS_mem : ∀ w : ℂ, w ∈ S ↔ w ∈ Metric.ball (0 : ℂ) 1 ∧ g w = 0 := fun w ↦ by
    simp [S]
  have h0S : (0 : ℂ) ∈ S := (hS_mem 0).mpr ⟨mem_ball_self zero_lt_one, sub_self (F 0)⟩
  have hord_ne_top : ∀ w : ℂ, analyticOrderAt g w ≠ ⊤ := fun w htop ↦ by
    have hev : ∀ᶠ z in 𝓝 w, g z = 0 := analyticOrderAt_eq_top.mp htop
    have hfreq : ∃ᶠ z in 𝓝[≠] w, g z = 0 := hev.filter_mono nhdsWithin_le_nhds |>.frequently
    have hg0 := hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ w) hfreq
    obtain ⟨z₀, hz₀⟩ := hne
    exact hz₀ (sub_eq_zero.mp (hg0 (Set.mem_univ z₀)))
  let mult : ℂ → ℕ := fun w ↦ analyticOrderNatAt g w
  have hmult_cast : ∀ w : ℂ, (mult w : ℕ∞) = analyticOrderAt g w := fun w ↦
    Nat.cast_analyticOrderNatAt (hord_ne_top w)
  have hmult_pos : ∀ w ∈ S, 1 ≤ mult w := fun w hw ↦ by
    have hg0 : g w = 0 := ((hS_mem w).mp hw).2
    have hne0 : analyticOrderAt g w ≠ 0 :=
      (hg_an w (Set.mem_univ w)).analyticOrderAt_ne_zero.mpr hg0
    have hnat0 : mult w ≠ 0 := fun hm ↦ by
      rw [← hmult_cast w, hm, Nat.cast_zero] at hne0
      exact hne0 rfl
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hnat0)
  obtain ⟨Lrest, hLrest_mem, hLrest_cnt⟩ := exists_list_of_mult (S.erase 0) mult
  let L : List ℂ := List.replicate (mult 0) 0 ++ Lrest
  have hL_pos : 0 < L.length := by
    have h0pos : 0 < mult 0 := hmult_pos 0 h0S
    rw [List.length_append, List.length_replicate]
    exact lt_of_lt_of_le h0pos (Nat.le_add_right _ _)
  let N : ℕ := L.length
  let σ : Fin N → ℂ := fun i ↦ L[i]
  have hσ0 : σ ⟨0, hL_pos⟩ = 0 := by
    have h0pos : 0 < (List.replicate (mult 0) (0 : ℂ)).length := by
      rw [List.length_replicate]; exact hmult_pos 0 h0S
    simp only [σ, L]
    change (List.replicate (mult 0) (0 : ℂ) ++ Lrest)[(0 : ℕ)] = 0
    rw [List.getElem_append_left h0pos, List.getElem_replicate]
  have hσ_mem : ∀ i : Fin N, σ i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    have hi : σ i ∈ L := List.getElem_mem i.isLt
    rcases List.mem_append.mp hi with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; exact mem_ball_self zero_lt_one
    · exact ((hS_mem _).mp (Finset.mem_of_mem_erase (hLrest_mem _ h2))).1
  have hcard_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (Finset.univ.filter fun i : Fin N ↦ σ i = w).card = if w ∈ S then mult w else 0 := by
    intro w _
    have hfin_cnt : (Finset.univ.filter fun i : Fin N ↦ σ i = w).card = L.count w := by
      have h1 : (Finset.univ.filter fun i : Fin N ↦ σ i = w).card =
          (List.finRange N).countP (fun i ↦ decide (σ i = w)) := by
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
        congr 1
        ext i
        simp
      rw [h1, List.count_eq_countP]
      have hL_eq : L = (List.finRange N).map σ := by
        refine List.ext_getElem (by simp [N]) fun j hj _ ↦ by simp [σ]
      conv_rhs => rw [hL_eq, List.countP_map]
      congr 1
    rw [hfin_cnt, List.count_append, List.count_replicate, hLrest_cnt]
    by_cases hw0 : 0 = w
    · subst hw0
      simp [h0S]
    · have hw0' : w ≠ 0 := Ne.symm hw0
      simp [hw0, hw0', Finset.mem_erase]
  have hg_van : VanishesOnFinite σ g := by
    rw [vanishesOnFinite_iff_natCast_le_analyticOrderAt
      (hg_diff.differentiableOn.mono (subset_univ _))]
    intro w hw
    rw [hcard_eq w hw]
    by_cases hwS : w ∈ S
    · simp [hwS, hmult_cast w]
    · simp [hwS]
  obtain ⟨R', hR', f₁, hf₁_diff, hfac⟩ := Complex.exists_eq_finiteBlaschkeProd_mul_of_one_lt
    hσ_mem (by norm_num : (1 : ℝ) < 2) (hg_diff.differentiableOn.mono (subset_univ _)) hg_van
  let F₁ : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ N * f₁ z
  have hF₁_diff : DifferentiableOn ℂ F₁ (Metric.ball (0 : ℂ) R') :=
    (differentiableOn_const _).mul hf₁_diff
  have hF₁_fac : ∀ z ∈ Metric.ball (0 : ℂ) R',
      F z - F 0 = (∏ i : Fin N, (σ i - z) / (1 - star (σ i) * z)) * F₁ z := fun z hz ↦ by
    have hprod_sign :
        (∏ i : Fin N, (σ i - z) / (1 - star (σ i) * z)) =
          (-1 : ℂ) ^ N * finiteBlaschkeProd σ z := by
      have hcard : (-1 : ℂ) ^ N = ∏ _ : Fin N, (-1 : ℂ) := by simp
      rw [finiteBlaschkeProd_apply, hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [blaschkeFactor_def, Complex.star_def]
      ring
    calc F z - F 0 = g z := rfl
      _ = finiteBlaschkeProd σ z * f₁ z := hfac z hz
      _ = ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) * (finiteBlaschkeProd σ z * f₁ z) := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      _ = ((-1 : ℂ) ^ N * finiteBlaschkeProd σ z) * ((-1 : ℂ) ^ N * f₁ z) := by ring
      _ = (∏ i : Fin N, (σ i - z) / (1 - star (σ i) * z)) * F₁ z := by rw [← hprod_sign]
  have hF₁_ne0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, F₁ w ≠ 0 := fun w hw ↦ by
    have hwR' : w ∈ Metric.ball (0 : ℂ) R' := ball_subset_ball hR'.1.le hw
    have hev : g =ᶠ[𝓝 w] fun z ↦ finiteBlaschkeProd σ z * f₁ z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hwR'] with z hz
      exact hfac z hz
    have hf₁_an : AnalyticAt ℂ f₁ w :=
      (hf₁_diff.analyticOnNhd isOpen_ball) w hwR'
    have hB_an : AnalyticAt ℂ (finiteBlaschkeProd σ) w :=
      analyticOnNhd_finiteBlaschkeProd_closedBall hσ_mem w (ball_subset_closedBall hw)
    have hord_eq : analyticOrderAt g w =
        analyticOrderAt (finiteBlaschkeProd σ) w + analyticOrderAt f₁ w := by
      rw [analyticOrderAt_congr hev]
      exact analyticOrderAt_mul hB_an hf₁_an
    rw [analyticOrderAt_finiteBlaschkeProd_eq σ hσ_mem hw, hcard_eq w hw] at hord_eq
    have hord_g : analyticOrderAt g w =
        ((if w ∈ S then mult w else 0 : ℕ) : ℕ∞) := by
      by_cases hwS : w ∈ S
      · simp [hwS, hmult_cast w]
      · have hgw : g w ≠ 0 := fun h0 ↦ hwS ((hS_mem w).mpr ⟨hw, h0⟩)
        simp [hwS, (hg_an w (Set.mem_univ w)).analyticOrderAt_eq_zero.mpr hgw]
    rw [hord_g] at hord_eq
    have hf₁_ord0 : analyticOrderAt f₁ w = 0 := by
      cases hx : analyticOrderAt f₁ w with
      | top => rw [hx, add_top] at hord_eq; exact False.elim (WithTop.natCast_ne_top _ hord_eq)
      | coe k =>
        rw [hx, ← Nat.cast_add, Nat.cast_inj] at hord_eq
        have hk0 : k = 0 := by omega
        subst hk0; rfl
    have hf₁_w_ne0 : f₁ w ≠ 0 := hf₁_an.analyticOrderAt_eq_zero.mp hf₁_ord0
    exact mul_ne_zero (pow_ne_zero N (by norm_num)) hf₁_w_ne0
  exact ⟨N, hL_pos, R', σ, F₁, hR'.1, hσ_mem, hσ0, hF₁_diff, hF₁_ne0, hF₁_fac⟩

private lemma bcfZeroExtend_prod_Ico {lam : ℕ → ℂ} (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1)
    (a b : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend (∏ k ∈ Finset.Ico a b, paperBlaschkeFactor (lam k) (hlam k)).1 z =
      ∏ k ∈ Finset.Ico a b, (lam k - z) / (1 - star (lam k) * z) := by
  by_cases hab : a ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero =>
      rw [add_zero, Finset.Ico_self, Finset.prod_empty, bcfZeroExtend_one_of_mem hz,
        Finset.prod_empty]
    | succ k ih =>
      rw [← add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right a k),
        Finset.prod_Ico_succ_top (Nat.le_add_right a k),
        bcfZeroExtend_mul_of_mem _ _ hz, ih,
        bcfZeroExtend_paperBlaschkeFactor_of_mem _ _ hz]
  · rw [Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hab), Finset.prod_empty,
      bcfZeroExtend_one_of_mem hz, Finset.prod_empty]

private lemma prod_Ico_split_blaschke (lam : ℕ → ℂ) (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1)
    {n N : ℕ} (hnN : n ≤ N) :
    blaschkeSeqPartialProd lam hlam N =
      blaschkeSeqPartialProd lam hlam n *
        (∏ k ∈ Finset.Ico n N, paperBlaschkeFactor (lam k) (hlam k)) := by
  ext z
  have hz : z.1 ∈ Metric.ball (0 : ℂ) 1 := z.2
  rw [← bcfZeroExtend_of_mem (blaschkeSeqPartialProd lam hlam N) hz]
  conv_rhs => rw [← bcfZeroExtend_of_mem _ hz]
  rw [bcfZeroExtend_mul_of_mem _ _ hz,
    bcfZeroExtend_blaschkeSeqPartialProd_of_mem _ _ N hz,
    bcfZeroExtend_blaschkeSeqPartialProd_of_mem _ _ n hz,
    bcfZeroExtend_prod_Ico hlam n N hz, (Finset.prod_range_mul_prod_Ico _ hnN).symm]

/-- **Equation `(E:rep-bwin-2)`** (`main.tex`, lines 573--605): given a first-stage finite
Blaschke factorization $F(z) - F(0) = B_N(z) F_1(z)$ ($N \ge 1$, $\lambda_0 = \lambda_N = 0$,
$F_1$ holomorphic on $B(0, R')$ with $1 < R'$) extended to a non-Blaschke sequence $(\lambda_n)$
in $\mathbb{D}$, we have $T_{\bar B_n} f = (\prod_{k=n}^{N-1} b_{\lambda_k}) f_1$ for
$1 \le n < N$, $T_{\bar B_N} f = f_1$, the first $N - 1$ Blaschke unwinding coefficients vanish,
the $N$-th coefficient reduces to $F_1(0)$, and the series converges in $H^2(\mathbb{D})$ to
`entireToDiskHardyTwo F hF`. -/
theorem blaschke_unwinding_first_stage {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {N : ℕ} (hN : 0 < N) {R' : ℝ} (hR' : 1 < R')
    {lam : ℕ → ℂ} {hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1}
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖lam n‖))
    (hlam0 : lam 0 = 0) (hlamN : lam N = 0)
    {F₁ : ℂ → ℂ} (hF₁_diff : DifferentiableOn ℂ F₁ (Metric.ball (0 : ℂ) R'))
    (hfac : ∀ z ∈ Metric.ball (0 : ℂ) R',
      F z - F 0 = (∏ k ∈ Finset.range N, (lam k - z) / (1 - star (lam k) * z)) * F₁ z) :
    let f := entireToDiskHardyTwo F hF
    ∃ f₁ : DiskHardySpace 2,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f₁ z = F₁ z) ∧
      (∀ n, 1 ≤ n → n ≤ N →
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f =
          hardyMulOp 2 (∏ k ∈ Finset.Ico n N, paperBlaschkeFactor (lam k) (hlam k)) f₁) ∧
      (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f = f₁) ∧
      (∀ n < N - 1,
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1)) f
            (lam (n + 1)) -
          star (lam n) *
            hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f
              (lam n) = 0) ∧
      Tendsto (fun K : ℕ ↦
        (F 0 • monomial 2 0 +
          F₁ 0 • hardyMulOp 2 (blaschkeSeqPartialProd lam hlam N) (monomial 2 0)) +
        ∑ n ∈ Finset.Ico N K,
          (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1)) f
              (lam (n + 1)) -
            star (lam n) *
              hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f
                (lam n)) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (n + 1)) (monomial 2 0))
        atTop (𝓝 f) := by
  intro f
  let f₁ : DiskHardySpace 2 :=
    mkOfDifferentiableOn F₁ (hF₁_diff.mono (ball_subset_ball hR'.le))
      (satisfiesHardyBound_of_continuousOn_closedBall
        (hF₁_diff.continuousOn.mono (closedBall_subset_ball hR')))
  have hf₁_apply : ∀ z ∈ Metric.ball (0 : ℂ) 1, f₁ z = F₁ z := fun z hz ↦
    mkOfDifferentiableOn_apply_of_mem (hF₁_diff.mono (ball_subset_ball hR'.le)) _ hz
  have hf_fac : f = F 0 • monomial 2 0 +
      hardyMulOp 2 (blaschkeSeqPartialProd lam hlam N) f₁ := by
    ext z hz
    rw [DiskHardySpace.add_apply, DiskHardySpace.smul_apply, monomial_apply_of_mem 0 hz, pow_zero,
      mul_one, hardyMulOp_apply_of_mem 2 _ f₁ hz,
      bcfZeroExtend_blaschkeSeqPartialProd_of_mem lam hlam N hz, hf₁_apply z hz,
      entireToDiskHardyTwo_apply_of_mem F hF hz, ← hfac z (ball_subset_ball hR'.le hz)]
    ring
  have hco_n : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f =
        hardyMulOp 2 (∏ k ∈ Finset.Ico n N, paperBlaschkeFactor (lam k) (hlam k)) f₁ := by
    intro n hn1 hnN
    have hsplit := prod_Ico_split_blaschke lam hlam hnN
    have hBn0 : bcfZeroExtend (blaschkeSeqPartialProd lam hlam n).1 0 = 0 := by
      rw [bcfZeroExtend_blaschkeSeqPartialProd_of_mem lam hlam n (mem_ball_self zero_lt_one)]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hn1) ?_
      simp [hlam0]
    have hconst0 : hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n)
        (F 0 • monomial 2 0) = 0 := by
      have hm0 : monomial 2 0 = cauchyKernel 2 0 (mem_ball_self zero_lt_one) := by
        ext z hz
        rw [monomial_apply_of_mem 0 hz, cauchyKernel_apply_of_mem 2 _ hz, pow_zero, star_zero,
          zero_mul, sub_zero, inv_one]
      rw [map_smul, hm0, hardyCoAnalyticToeplitz_cauchyKernel 2 (by norm_num) _
        (mem_ball_self zero_lt_one), hBn0, star_zero, zero_smul, smul_zero]
    have hcomp := congrArg (fun T : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 ↦
        T (hardyMulOp 2 (∏ k ∈ Finset.Ico n N, paperBlaschkeFactor (lam k) (hlam k)) f₁))
      (hardyCoAnalytic_comp_hardyMulOp_of_isInnerElement 2 (by norm_num)
        (isInnerElement_blaschkeSeqPartialProd lam hlam n))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← hardyMulOp_mul_apply',
      ← hsplit] at hcomp
    rw [hf_fac, map_add, hconst0, zero_add, hcomp]
  have hco_N :
      hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f = f₁ := by
    have h1 := hco_n N hN le_rfl
    simpa [Finset.Ico_self, hardyMulOp_one_apply'] using h1
  have hvan_coeff : ∀ n < N - 1,
      hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1)) f
          (lam (n + 1)) -
        star (lam n) *
          hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f
            (lam n) = 0 := by
    intro n hn
    have hn1_le : n + 1 ≤ N := by omega
    have hterm1 :
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1)) f
          (lam (n + 1)) = 0 := by
      rw [hco_n (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hn1_le,
        hardyMulOp_apply_of_mem 2 _ f₁ (hlam (n + 1)),
        bcfZeroExtend_prod_Ico hlam (n + 1) N (hlam (n + 1))]
      have hmem : n + 1 ∈ Finset.Ico (n + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [Finset.prod_eq_zero hmem (by simp), zero_mul]
    have hterm2 : star (lam n) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f
          (lam n) = 0 := by
      by_cases hn0 : n = 0
      · subst hn0; simp [hlam0]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rw [hco_n n hn1 (by omega), hardyMulOp_apply_of_mem 2 _ f₁ (hlam n),
          bcfZeroExtend_prod_Ico hlam n N (hlam n)]
        have hmem : n ∈ Finset.Ico n N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        rw [Finset.prod_eq_zero hmem (by simp), zero_mul, mul_zero]
    rw [hterm1, hterm2, sub_zero]
  have hmid_coeff :
      (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f (lam N) -
        star (lam (N - 1)) *
          hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (N - 1)) f
            (lam (N - 1))) = F₁ 0 := by
    have hterm1 : hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f
        (lam N) = F₁ 0 := by
      rw [hco_N, hlamN, hf₁_apply 0 (mem_ball_self zero_lt_one)]
    have hterm2 : star (lam (N - 1)) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (N - 1)) f
          (lam (N - 1)) = 0 := by
      by_cases hN_eq1 : N = 1
      · subst hN_eq1; simp [hlam0]
      · have hn1 : 1 ≤ N - 1 := by omega
        rw [hco_n (N - 1) hn1 (Nat.sub_le N 1), hardyMulOp_apply_of_mem 2 _ f₁ (hlam (N - 1)),
          bcfZeroExtend_prod_Ico hlam (N - 1) N (hlam (N - 1))]
        have hmem : N - 1 ∈ Finset.Ico (N - 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        rw [Finset.prod_eq_zero hmem (by simp), zero_mul, mul_zero]
    rw [hterm1, hterm2, sub_zero]
  refine ⟨f₁, hf₁_apply, hco_n, hco_N, hvan_coeff, ?_⟩
  have hconv := blaschke_unwinding_nonBlaschke (hlam := hlam) hdiv hF
  refine hconv.congr' ?_
  filter_upwards [eventually_ge_atTop N] with K hKN
  have h0_val : F (lam 0) = F 0 := by rw [hlam0]
  let c_diff : ℕ → ℂ := fun n ↦
    hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1)) f
        (lam (n + 1)) -
      star (lam n) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f (lam n)
  let term : ℕ → DiskHardySpace 2 := fun n ↦
    c_diff n • hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (n + 1)) (monomial 2 0)
  have hsplit1 : ∑ n ∈ Finset.range K, term n =
      (∑ n ∈ Finset.range N, term n) + ∑ n ∈ Finset.Ico N K, term n := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive term (Nat.zero_le N) hKN).symm
  have hsplit2 : ∑ n ∈ Finset.range N, term n =
      (∑ n ∈ Finset.range (N - 1), term n) + term (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, Finset.sum_range_succ]
  have hzero_sum : ∑ n ∈ Finset.range (N - 1), term n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      dsimp only [term, c_diff]
      rw [hvan_coeff n (Finset.mem_range.mp hn), zero_smul]
  have hterm_last : term (N - 1) =
      F₁ 0 • hardyMulOp 2 (blaschkeSeqPartialProd lam hlam N) (monomial 2 0) := by
    dsimp only [term, c_diff]
    have hN_sub : N - 1 + 1 = N := Nat.sub_add_cancel hN
    calc (hardyCoAnalyticToeplitz 2 (by norm_num)
            (blaschkeSeqPartialProd lam hlam (N - 1 + 1)) f (lam (N - 1 + 1)) -
          star (lam (N - 1)) *
            hardyCoAnalyticToeplitz 2 (by norm_num)
              (blaschkeSeqPartialProd lam hlam (N - 1)) f (lam (N - 1))) •
          hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N - 1 + 1)) (monomial 2 0)
        = (hardyCoAnalyticToeplitz 2 (by norm_num)
              (blaschkeSeqPartialProd lam hlam N) f (lam N) -
            star (lam (N - 1)) *
              hardyCoAnalyticToeplitz 2 (by norm_num)
                (blaschkeSeqPartialProd lam hlam (N - 1)) f (lam (N - 1))) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hlam N) (monomial 2 0) := by
          simp only [hN_sub]
      _ = F₁ 0 • hardyMulOp 2 (blaschkeSeqPartialProd lam hlam N) (monomial 2 0) := by
          rw [hmid_coeff]
  change (F (lam 0) • monomial 2 0) + ∑ n ∈ Finset.range K, term n =
    (F 0 • monomial 2 0 +
      F₁ 0 • hardyMulOp 2 (blaschkeSeqPartialProd lam hlam N) (monomial 2 0)) +
    ∑ n ∈ Finset.Ico N K, term n
  rw [h0_val, hsplit1, hsplit2, hzero_sum, zero_add, hterm_last, add_assoc]

end FirstStageFactorization

section ModelSpaceBlaschkeDecomposition

private def paperPhase (a : ℂ) : Circle :=
  if ha0 : a = 0 then (-1 : Circle)
  else ⟨starRingEnd ℂ a / (‖a‖ : ℂ),
    mem_sphere_zero_iff_norm.mpr (by
      have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne'])⟩

private lemma paperPhase_mul_eq_normalizedBlaschkeFactor (a z : ℂ) :
    (paperPhase a : ℂ) * ((a - z) / (1 - star a * z)) = normalizedBlaschkeFactor a z := by
  by_cases ha0 : a = 0
  · simp [paperPhase, ha0, normalizedBlaschkeFactor_def]
  · simp [paperPhase, ha0, normalizedBlaschkeFactor_def]

private def normalizedPaperBlaschkeFactor (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  (paperPhase a : ℂ) • paperBlaschkeFactor a ha

private lemma bcfZeroExtend_normalizedPaperBlaschkeFactor (a : ℂ)
    (ha : a ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend (normalizedPaperBlaschkeFactor a ha).1 z = normalizedBlaschkeFactor a z := by
  rw [normalizedPaperBlaschkeFactor, bcfZeroExtend_smul_of_mem _ _ hz,
    bcfZeroExtend_paperBlaschkeFactor_of_mem a ha hz,
    paperPhase_mul_eq_normalizedBlaschkeFactor]

private lemma norm_normalizedPaperBlaschkeFactor_le_one (a : ℂ)
    (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    ‖normalizedPaperBlaschkeFactor a ha‖ ≤ 1 := by
  rw [normalizedPaperBlaschkeFactor, norm_smul, Circle.norm_coe, one_mul]
  exact norm_paperBlaschkeFactor_le_one a ha

private lemma hardyPartialProd_normalizedPaperBlaschkeFactor (lam : ℕ → ℂ)
    (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    hardyPartialProd (fun k ↦ normalizedPaperBlaschkeFactor (lam k) (hlam k)) n =
      ((∏ k ∈ Finset.range n, paperPhase (lam k) : Circle) : ℂ) •
        blaschkeSeqPartialProd lam hlam n := by
  induction n with
  | zero =>
    rw [hardyPartialProd_zero, blaschkeSeqPartialProd_zero, Finset.prod_range_zero,
      Circle.coe_one, one_smul]
  | succ m ih =>
    rw [hardyPartialProd_succ, ih, blaschkeSeqPartialProd_succ, Finset.prod_range_succ,
      Circle.coe_mul, normalizedPaperBlaschkeFactor, smul_mul_smul_comm]

private lemma bcfZeroExtend_hardyPartialProd_normalized (lam : ℕ → ℂ)
    (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend (hardyPartialProd
        (fun k ↦ normalizedPaperBlaschkeFactor (lam k) (hlam k)) n).1 z =
      ∏ k ∈ Finset.range n, normalizedBlaschkeFactor (lam k) z := by
  induction n with
  | zero => rw [hardyPartialProd_zero, bcfZeroExtend_one_of_mem hz, Finset.prod_range_zero]
  | succ m ih =>
    rw [hardyPartialProd_succ, bcfZeroExtend_mul_of_mem _ _ hz, ih,
      bcfZeroExtend_normalizedPaperBlaschkeFactor (lam m) (hlam m) hz,
      Finset.prod_range_succ]

/-- **Equation `(E:dec-f-ortho2)`** (`main.tex`, lines 633--637): for every Blaschke sequence
$(\lambda_n)$ in $\mathbb{D}$ and every $f \in H^2(\mathbb{D})$,
$$f = B T_{\bar B} f + \sum_{n=0}^{\infty} (1 - |\lambda_n|^2) (T_{\bar B_n} f)(\lambda_n)
B_n k_{\lambda_n}$$
with convergence in $H^2(\mathbb{D})$, where $B$ is the infinite Blaschke product
`blaschkeSeqHInfty 1 hbl`. -/
theorem blaschke_dec_ortho_two {lam : ℕ → ℂ} (hbl : IsBlaschkeSeq lam)
    (f : DiskHardySpace 2) :
    let B := blaschkeSeqHInfty 1 hbl
    Tendsto (fun N : ℕ ↦
      hardyMulOp 2 B (hardyCoAnalyticToeplitz 2 (by norm_num) B f) +
        ∑ n ∈ Finset.range N,
          ((1 - (‖lam n‖ : ℂ) ^ 2) *
            hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hbl.1 n) f
              (lam n)) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 n)
              (cauchyKernel 2 (lam n) (hbl.1 n)))
      atTop (𝓝 f) := by
  intro B
  let hlam := hbl.1
  let b := fun k ↦ normalizedPaperBlaschkeFactor (lam k) (hlam k)
  have hb_norm : ∀ k, ‖b k‖ ≤ 1 := fun k ↦ norm_normalizedPaperBlaschkeFactor_le_one _ _
  have hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1 z)
        atTop (𝓝 (bcfZeroExtend B.1 z)) := fun z hz ↦ by
    have hB : bcfZeroExtend B.1 z = ∏' k : ℕ, normalizedBlaschkeFactor (lam k) z := by
      rw [bcfZeroExtend_of_mem _ hz, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
        Circle.coe_one, one_mul]
    rw [hB]
    have hprod := (multipliable_normalizedBlaschkeFactor hbl hz).hasProd.tendsto_prod_nat
    refine hprod.congr fun n ↦ ?_
    exact (bcfZeroExtend_hardyPartialProd_normalized lam hlam n hz).symm
  have hconv := hardy_conv_two_of_tendsto_pointwise 2 (by norm_num) b hb_norm B hlim f
  refine hconv.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let u : Circle := ∏ k ∈ Finset.range n, paperPhase (lam k)
  let c : ℂ := (u : ℂ)
  have hc : c * star c = 1 := by
    dsimp only [c]
    rw [mul_comm]
    exact circle_star_mul_self u
  have hBn : hardyPartialProd b n = c • blaschkeSeqPartialProd lam hlam n :=
    hardyPartialProd_normalizedPaperBlaschkeFactor lam hlam n
  rw [hBn, hardyMulOp_smul_apply', hardyCoAnalyticToeplitz_smul_apply',
    show b n = (paperPhase (lam n) : ℂ) • paperBlaschkeFactor (lam n) (hlam n) from rfl,
    hardyQ_smul_circle', map_smul, map_smul, smul_smul, hc, one_smul,
    hardyQ_paperBlaschkeFactor, map_smul]

private lemma eval_hardyCoAnalyticToeplitz_two'
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace 2)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    hardyCoAnalyticToeplitz 2 (by norm_num) b f w =
      ⟪toHardySpace (hardyMulOp 2 b (cauchyKernel 2 w hw)), toHardySpace f⟫_ℂ := by
  rw [← diskFunction_toHardySpace _ hw,
    ← TauCeti.HardySpace.inner_reproducingKernel ⟨w, hw⟩ _,
    ← toHardySpace_cauchyKernel' hw, inner_toHardySpace_hardyCoAnalytic']

private lemma blaschkeSeqHInfty_split_prefix {lam : ℕ → ℂ} (hbl : IsBlaschkeSeq lam) (n : ℕ) :
    let u : Circle := ∏ k ∈ Finset.range (n + 1), paperPhase (lam k)
    let tail := blaschkeSubProd 1 hbl ({k : ℕ | k < n + 1}ᶜ)
    blaschkeSeqHInfty 1 hbl = (u : ℂ) • (blaschkeSeqPartialProd lam hbl.1 (n + 1) * tail) := by
  intro u tail
  have hcomp := blaschkeSubProd_compl (1 : Circle) hbl {k : ℕ | k < n + 1}
  have hpref : blaschkeSubProd 1 hbl {k : ℕ | k < n + 1} =
      (u : ℂ) • blaschkeSeqPartialProd lam hbl.1 (n + 1) := by
    apply Subtype.ext
    ext w
    have hw : w.1 ∈ Metric.ball (0 : ℂ) 1 := w.2
    rw [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Circle.coe_one,
      one_mul]
    have h1 : (∏' k : {k : ℕ // k ∈ ({k : ℕ | k < n + 1} : Set ℕ)},
          normalizedBlaschkeFactor (lam k.1) w.1) =
        ∏ k ∈ Finset.range (n + 1), normalizedBlaschkeFactor (lam k) w.1 := by
      let S : Finset ℕ := Finset.range (n + 1)
      have hsub : ({k : ℕ | k < n + 1} : Set ℕ) = (S : Set ℕ) := by
        ext k; simp [S]
      have hfin : Fintype {k : ℕ // k ∈ ({k : ℕ | k < n + 1} : Set ℕ)} := by
        rw [hsub]; exact Finset.Subtype.fintype S
      rw [tprod_fintype]
      refine Finset.prod_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_range.mpr k.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩,
          Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have h2 : ((u : ℂ) • blaschkeSeqPartialProd lam hbl.1 (n + 1)).1 w =
        ∏ k ∈ Finset.range (n + 1), normalizedBlaschkeFactor (lam k) w.1 := by
      rw [← bcfZeroExtend_of_mem _ hw,
        ← hardyPartialProd_normalizedPaperBlaschkeFactor lam hbl.1 (n + 1),
        bcfZeroExtend_hardyPartialProd_normalized lam hbl.1 (n + 1) hw]
    rw [h1, h2]
  rw [hcomp, hpref, smul_mul_assoc]

/-- **Model-space Takenaka–Malmquist orthonormal system** (`main.tex`, lines 638--645): for
every Blaschke sequence $(\lambda_n)$ in $\mathbb{D}$, the sequence
$e_n = (1 - |\lambda_n|^2)^{1/2} B_n k_{\lambda_n}$ is an orthonormal family in $H^2(\mathbb{D})$,
each $e_n$ lies in the model space $K_B = \ker T_{\bar B} = \mathrm{ran}\, Q_B =
(B H^2)^\perp$, and for every $f \in H^2(\mathbb{D})$ the Fourier coefficient of $f$ with respect
to $e_n$ equals $(1 - |\lambda_n|^2)^{1/2} (T_{\bar B_n} f)(\lambda_n)$. -/
theorem modelSpace_takenakaMalmquist_orthonormal {lam : ℕ → ℂ} (hbl : IsBlaschkeSeq lam) :
    let B := blaschkeSeqHInfty 1 hbl
    let e : ℕ → DiskHardySpace 2 := fun n ↦
      (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) •
        hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 n) (cauchyKernel 2 (lam n) (hbl.1 n))
    Orthonormal ℂ (fun n ↦ toHardySpace (e n)) ∧
    (∀ n, hardyCoAnalyticToeplitz 2 (by norm_num) B (e n) = 0) ∧
    (∀ n, hardyQ 2 (by norm_num) B (e n) = e n) ∧
    (∀ n, ∀ g : DiskHardySpace 2,
      ⟪toHardySpace (hardyMulOp 2 B g), toHardySpace (e n)⟫_ℂ = 0) ∧
    (∀ (f : DiskHardySpace 2) (n : ℕ),
      ⟪toHardySpace (e n), toHardySpace f⟫_ℂ =
        (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) *
          hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hbl.1 n) f
            (lam n)) := by
  intro B e
  have horth : Orthonormal ℂ (fun n ↦ toHardySpace (e n)) := by
    rw [show (fun n ↦ toHardySpace (e n)) = fun n ↦
        (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) •
          toHardySpace (hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 n)
            (cauchyKernel 2 (lam n) (hbl.1 n))) from funext fun n ↦ toHardySpace.map_smul _ _]
    exact takenakaMalmquist_orthonormal hbl.1
  have hker : ∀ n : ℕ, hardyCoAnalyticToeplitz 2 (by norm_num) B (e n) = 0 := fun n ↦ by
    let u : Circle := ∏ k ∈ Finset.range (n + 1), paperPhase (lam k)
    let tail := blaschkeSubProd 1 hbl ({k : ℕ | k < n + 1}ᶜ)
    have hsplit : B = (u : ℂ) • (blaschkeSeqPartialProd lam hbl.1 (n + 1) * tail) :=
      blaschkeSeqHInfty_split_prefix hbl n
    have hcomp1 := (hardyCoAnalyticToeplitz_comp 2 (by norm_num)
      tail (blaschkeSeqPartialProd lam hbl.1 (n + 1))).2
    rw [mul_comm] at hcomp1
    have hcomp2 := (hardyCoAnalyticToeplitz_comp 2 (by norm_num)
      (paperBlaschkeFactor (lam n) (hbl.1 n)) (blaschkeSeqPartialProd lam hbl.1 n)).2
    rw [mul_comm, ← blaschkeSeqPartialProd_succ] at hcomp2
    have hBn_comp := congrArg (fun T : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 ↦
        T (cauchyKernel 2 (lam n) (hbl.1 n)))
      (hardyCoAnalytic_comp_hardyMulOp_of_isInnerElement 2 (by norm_num)
        (isInnerElement_blaschkeSeqPartialProd lam hbl.1 n))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hBn_comp
    have hfac0 : hardyCoAnalyticToeplitz 2 (by norm_num) (paperBlaschkeFactor (lam n) (hbl.1 n))
        (cauchyKernel 2 (lam n) (hbl.1 n)) = 0 := by
      rw [hardyCoAnalyticToeplitz_cauchyKernel 2 (by norm_num) _ (hbl.1 n),
        bcfZeroExtend_paperBlaschkeFactor_of_mem _ _ (hbl.1 n), sub_self, zero_div, star_zero,
        zero_smul]
    dsimp only [e]
    rw [map_smul, hsplit, hardyCoAnalyticToeplitz_smul_apply', ← hcomp1,
      ContinuousLinearMap.comp_apply, ← hcomp2, ContinuousLinearMap.comp_apply, hBn_comp,
      hfac0, map_zero, smul_zero, smul_zero]
  have hQ : ∀ n : ℕ, hardyQ 2 (by norm_num) B (e n) = e n := fun n ↦ by
    rw [hardyQ_apply', hker n, map_zero, sub_zero]
  have hperp : ∀ (n : ℕ) (g : DiskHardySpace 2),
      ⟪toHardySpace (hardyMulOp 2 B g), toHardySpace (e n)⟫_ℂ = 0 := fun n g ↦ by
    rw [← inner_toHardySpace_hardyCoAnalytic', hker n, map_zero, inner_zero_right]
  have hfour : ∀ (f : DiskHardySpace 2) (n : ℕ),
      ⟪toHardySpace (e n), toHardySpace f⟫_ℂ =
        (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) *
          hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hbl.1 n) f
            (lam n) := fun f n ↦ by
    dsimp only [e]
    rw [map_smul, inner_smul_left, Complex.conj_ofReal,
      ← eval_hardyCoAnalyticToeplitz_two' _ f (hbl.1 n)]
  exact ⟨horth, hker, hQ, hperp, hfour⟩

end ModelSpaceBlaschkeDecomposition

section ErratumThree

/-- **Counterexample to `Cor:hp-non-blaschke`** (`main.tex`, lines 612--630): for the Blaschke
sequence $\lambda_n = 1 - 2^{-(n+1)}$ and the entire constant function $F(z) \equiv 1$, every term
in $\sum_{n=0}^{\infty} ((T_{\bar B_{n+1}} f)(\lambda_{n+1}) - \bar\lambda_n
(T_{\bar B_n} f)(\lambda_n)) B_{n+1}$ vanishes identically, $f(\lambda_0) = 1$, and yet
$(B T_{\bar B} f + 1)(0) = |B(0)|^2 + 1 > 1 = f(0)$, so the formula stated in
`Cor:hp-non-blaschke` fails to converge to $f$. -/
theorem cor_hp_non_blaschke_counterexample :
    let lam : ℕ → ℂ := fun n ↦ ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ)
    let F : ℂ → ℂ := fun _ ↦ 1
    let hF : Differentiable ℂ F := differentiable_const 1
    let f : DiskHardySpace 2 := entireToDiskHardyTwo F hF
    ∃ (hbl : IsBlaschkeSeq lam),
      (∀ n : ℕ,
        (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hbl.1 (n + 1)) f
            (lam (n + 1)) -
          star (lam n) *
            hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hbl.1 n) f
              (lam n)) •
          hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 (n + 1)) (monomial 2 0) = 0) ∧
      (∀ N : ℕ,
        hardyMulOp 2 (blaschkeSeqHInfty 1 hbl)
            (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqHInfty 1 hbl) f) +
          (F (lam 0) • monomial 2 0 +
            ∑ n ∈ Finset.range N,
              (hardyCoAnalyticToeplitz 2 (by norm_num)
                  (blaschkeSeqPartialProd lam hbl.1 (n + 1)) f (lam (n + 1)) -
                star (lam n) *
                  hardyCoAnalyticToeplitz 2 (by norm_num)
                    (blaschkeSeqPartialProd lam hbl.1 n) f (lam n)) •
                hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 (n + 1)) (monomial 2 0)) =
          hardyMulOp 2 (blaschkeSeqHInfty 1 hbl)
            (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqHInfty 1 hbl) f) + f) ∧
      hardyMulOp 2 (blaschkeSeqHInfty 1 hbl)
          (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqHInfty 1 hbl) f) + f ≠ f ∧
      ¬ Tendsto (fun N : ℕ ↦
        hardyMulOp 2 (blaschkeSeqHInfty 1 hbl)
            (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqHInfty 1 hbl) f) +
          (F (lam 0) • monomial 2 0 +
            ∑ n ∈ Finset.range N,
              (hardyCoAnalyticToeplitz 2 (by norm_num)
                  (blaschkeSeqPartialProd lam hbl.1 (n + 1)) f (lam (n + 1)) -
                star (lam n) *
                  hardyCoAnalyticToeplitz 2 (by norm_num)
                    (blaschkeSeqPartialProd lam hbl.1 n) f (lam n)) •
                hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 (n + 1)) (monomial 2 0)))
        atTop (𝓝 f) := by
  intro lam F hF f
  have hlam_pos : ∀ n : ℕ, (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    linarith
  have hlam_mem : ∀ n : ℕ, lam n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
    rw [mem_ball_zero_iff]
    change ‖((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_of_nonneg (hlam_pos n).le]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  have hlam_sum : Summable (fun n : ℕ ↦ 1 - ‖lam n‖) := by
    have hterm : (fun n : ℕ ↦ 1 - ‖lam n‖) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      funext n
      change 1 - ‖((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_of_nonneg (hlam_pos n).le, pow_succ']
      ring
    rw [hterm]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
  let hbl : IsBlaschkeSeq lam := ⟨hlam_mem, hlam_sum⟩
  let B := blaschkeSeqHInfty 1 hbl
  have hf_eq : f = monomial 2 0 := by
    ext z hz
    rw [entireToDiskHardyTwo_apply_of_mem F hF hz, monomial_apply_of_mem 0 hz, pow_zero]
  have hm0 : monomial 2 0 = cauchyKernel 2 0 (mem_ball_self zero_lt_one) := by
    ext z hz
    rw [monomial_apply_of_mem 0 hz, cauchyKernel_apply_of_mem 2 _ hz, pow_zero, star_zero,
      zero_mul, sub_zero, inv_one]
  have hco_mon : ∀ b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      hardyCoAnalyticToeplitz 2 (by norm_num) b f =
        star (bcfZeroExtend b.1 0) • monomial 2 0 := fun b ↦ by
    rw [hf_eq, hm0, hardyCoAnalyticToeplitz_cauchyKernel 2 (by norm_num) b
      (mem_ball_self zero_lt_one)]
  have hterm0 : ∀ n : ℕ,
      (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hbl.1 (n + 1)) f
          (lam (n + 1)) -
        star (lam n) *
          hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hbl.1 n) f
            (lam n)) •
        hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 (n + 1)) (monomial 2 0) = 0 := fun n ↦ by
    simp only [hco_mon _, DiskHardySpace.smul_apply, monomial_apply_of_mem 0 (hbl.1 _), pow_zero,
      mul_one]
    rw [blaschkeSeqPartialProd_succ, bcfZeroExtend_mul_of_mem _ _ (mem_ball_self zero_lt_one),
      bcfZeroExtend_paperBlaschkeFactor_of_mem (lam n) (hbl.1 n) (mem_ball_self zero_lt_one),
      sub_zero, mul_zero, sub_zero, div_one, star_mul', mul_comm _ (star (lam n)), sub_self,
      zero_smul]
  have hconst_sum : ∀ N : ℕ,
      hardyMulOp 2 B (hardyCoAnalyticToeplitz 2 (by norm_num) B f) +
        (F (lam 0) • monomial 2 0 +
          ∑ n ∈ Finset.range N,
            (hardyCoAnalyticToeplitz 2 (by norm_num)
                (blaschkeSeqPartialProd lam hbl.1 (n + 1)) f (lam (n + 1)) -
              star (lam n) *
                hardyCoAnalyticToeplitz 2 (by norm_num)
                  (blaschkeSeqPartialProd lam hbl.1 n) f (lam n)) •
              hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 (n + 1)) (monomial 2 0)) =
        hardyMulOp 2 B (hardyCoAnalyticToeplitz 2 (by norm_num) B f) + f := fun N ↦ by
    have hsum0 : (∑ n ∈ Finset.range N,
        (hardyCoAnalyticToeplitz 2 (by norm_num)
            (blaschkeSeqPartialProd lam hbl.1 (n + 1)) f (lam (n + 1)) -
          star (lam n) *
            hardyCoAnalyticToeplitz 2 (by norm_num)
              (blaschkeSeqPartialProd lam hbl.1 n) f (lam n)) •
          hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 (n + 1)) (monomial 2 0)) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ hterm0 n
    rw [hsum0, add_zero, show F (lam 0) = 1 from rfl, one_smul, hf_eq]
  have hB0_ne : B.1 ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff 1 hbl ⟨0, mem_ball_self zero_lt_one⟩).mp h0
    have hpos : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (k + 1) := hlam_pos k
    have hk' : ((0 : ℂ)) = ((1 - (1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := hk
    have hre := congrArg Complex.re hk'
    rw [Complex.zero_re, Complex.ofReal_re] at hre
    linarith
  have hval_ne : hardyMulOp 2 B (hardyCoAnalyticToeplitz 2 (by norm_num) B f) + f ≠ f := by
    intro heq
    have hev0 := congrArg (fun g : DiskHardySpace 2 ↦ g 0) heq
    rw [DiskHardySpace.add_apply, hardyMulOp_apply_of_mem 2 B _ (mem_ball_self zero_lt_one),
      hco_mon B, DiskHardySpace.smul_apply, monomial_apply_of_mem 0 (mem_ball_self zero_lt_one),
      pow_zero, mul_one, bcfZeroExtend_of_mem B.1 (mem_ball_self zero_lt_one)] at hev0
    have hmul0 : B.1 ⟨0, mem_ball_self zero_lt_one⟩ *
        star (B.1 ⟨0, mem_ball_self zero_lt_one⟩) = 0 := by
      linear_combination hev0
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_eq_zero,
      sq_eq_zero_iff, norm_eq_zero] at hmul0
    exact hB0_ne hmul0
  refine ⟨hbl, hterm0, hconst_sum, hval_ne, fun hlim ↦ ?_⟩
  have hconst_lim : Tendsto (fun _ : ℕ ↦
      hardyMulOp 2 B (hardyCoAnalyticToeplitz 2 (by norm_num) B f) + f) atTop (𝓝 f) :=
    hlim.congr fun N ↦ hconst_sum N
  exact hval_ne (tendsto_nhds_unique tendsto_const_nhds hconst_lim)

/-- **Repaired Blaschke-sequence unwinding expansion** (repair of `Cor:hp-non-blaschke`,
`main.tex`, lines 612--630): for every Blaschke sequence $(\lambda_n)$ in $\mathbb{D}$ and every
$f \in H^2(\mathbb{D})$ (not even assuming $f$ is entire), retaining the telescoping boundary term
$-\bar\lambda_N (T_{\bar B_N} f)(\lambda_N) B_{N+1}$ gives unconditional convergence in
$H^2(\mathbb{D})$:
$$B T_{\bar B} f + f(\lambda_0) + \sum_{n=0}^{N-1} \big((T_{\bar B_{n+1}} f)(\lambda_{n+1}) -
\bar\lambda_n (T_{\bar B_n} f)(\lambda_n)\big) B_{n+1} -
\bar\lambda_N (T_{\bar B_N} f)(\lambda_N) B_{N+1} \xrightarrow[N\to\infty]{H^2} f.$$ -/
theorem blaschke_unwinding_blaschke_repaired {lam : ℕ → ℂ} (hbl : IsBlaschkeSeq lam)
    (f : DiskHardySpace 2) :
    let B := blaschkeSeqHInfty 1 hbl
    Tendsto (fun N : ℕ ↦
      hardyMulOp 2 B (hardyCoAnalyticToeplitz 2 (by norm_num) B f) +
        (f (lam 0) • monomial 2 0 +
          ∑ n ∈ Finset.range N,
            (hardyCoAnalyticToeplitz 2 (by norm_num)
                (blaschkeSeqPartialProd lam hbl.1 (n + 1)) f (lam (n + 1)) -
              star (lam n) *
                hardyCoAnalyticToeplitz 2 (by norm_num)
                  (blaschkeSeqPartialProd lam hbl.1 n) f (lam n)) •
              hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 (n + 1)) (monomial 2 0) -
          (star (lam N) *
            hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hbl.1 N) f
              (lam N)) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hbl.1 (N + 1)) (monomial 2 0)))
      atTop (𝓝 f) := by
  intro B
  have hconv := (blaschke_dec_ortho_two hbl f).comp (tendsto_add_atTop_nat 1)
  refine hconv.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [paperBlaschke_telescoping_identity' lam hbl.1 f N]

end ErratumThree

end

end Papers.arxiv_2310_01269
