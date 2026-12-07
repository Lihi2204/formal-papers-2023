module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Geometric properties for a
   class of deformed trace functions", arXiv:2307.13097, https://arxiv.org/abs/2307.13097, DOI:
   https://doi.org/10.1007/s43034-024-00353-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13097.MainTraceFunction

import PaperLib.Analysis.Matrix.AndoConvexity
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Section 4 (Part 1): Parameter Limits, Variational Regimes, and Upsilon Regularization

Formalization of the $p \to 1$ continuity limits for $\varphi^L_{p,q}(A)$, the variational
concavity and convexity cases (a1), (b), (d), and (e) of the main theorem, and the generalised
Carlen–Lieb functional $\Upsilon^K_{p,s}(A)$ together with its kernel-projection positive definite
regularization in Section 4 (`lines 470–590`) of Frank Hansen, *Geometric properties for a class
of deformed trace functions* (`arXiv:2307.13097v5`, `main.tex`),
proved under standard Lean axioms over an `RCLike` scalar field `𝕜`.

## Main declarations

- **One-sided $p \to 1$ continuity of $\varphi^L_{p,q}(A)$**:
  - `tendsto_phiTraceFun_nhdsGT_one`, `tendsto_phiTraceFun_nhdsLT_one`.
- **Variational regimes of $\varphi^L_{p,q}(A)$**:
  - `concaveOn_phiTraceFun_case_a1`, `concaveOn_phiTraceFun_second`,
    `convexOn_phiTraceFun_fourth`, `convexOn_phiTraceFun_fifth`.
- **Generalised Upsilon functional $\Upsilon^K_{p,s}$ and kernel-projection regularization**:
  - `upsilonTraceFun`, `upsilonTraceFun_def`, `upsilonTraceFun_apply`,
    `upsilonTraceFun_zero_left`, `upsilonTraceFun_eq_psiTraceFun`,
    `exists_posDef_shift_upsilonTraceFun`.

## Source correspondence

- Section 4 (`lines 525–526`), continuity in $p$ at $p = 1$:
  `tendsto_phiTraceFun_nhdsGT_one`, `tendsto_phiTraceFun_nhdsLT_one`.
- Section 4 (`lines 472–546`),
  `\label{Main theorem, second statement}` (variational subcases (a1), (b), (d), and (e)):
  `concaveOn_phiTraceFun_case_a1`, `concaveOn_phiTraceFun_second`,
  `convexOn_phiTraceFun_fourth`, `convexOn_phiTraceFun_fifth`.
- Section 4.1 (`lines 555–560`), Eq. (9):
  `upsilonTraceFun`, `upsilonTraceFun_eq_psiTraceFun`, `exists_posDef_shift_upsilonTraceFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_13097

open Filter Matrix NormedSpace Set Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### Continuity of $p' \mapsto \varphi^L_{p',q}(A)$ as $p' \to 1$ -/

section LimitAtOne

private noncomputable def logSlopeAux (u : ℝ) : ℝ :=
  let v := max (-1 / 2) u
  if v = 0 then 1 else Real.log (1 + v) / v

private lemma logSlopeAux_zero : logSlopeAux 0 = 1 := by
  simp [logSlopeAux, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0)]

private lemma mul_logSlopeAux_of_ge {t : ℝ} (ht : -1 / 2 ≤ t) :
    t * logSlopeAux t = Real.log (1 + t) := by
  simp only [logSlopeAux, max_eq_right ht]
  split_ifs with ht0
  · simp [ht0]
  · exact mul_div_cancel₀ _ ht0

private lemma continuous_logSlopeAux : Continuous logSlopeAux := by
  let φ : ℝ → ℝ := fun v ↦ if v = 0 then 1 else Real.log (1 + v) / v
  have hφ : ContinuousOn φ (Ici (-1 / 2)) := fun v₀ hv₀ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hv0 : v₀ = 0
    · subst hv0
      rw [ContinuousAt, ← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
      refine ⟨?_, by rw [tendsto_pure_left]; exact fun _ hs ↦ mem_of_mem_nhds hs⟩
      have hderiv : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
      have hslope : Tendsto (fun v : ℝ ↦ Real.log (1 + v) / v) (𝓝[≠] 0) (𝓝 1) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v _
        simp [slope_def_field]
      rw [show φ 0 = 1 by simp [φ]]
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v (hv : v ≠ 0)
      simp [φ, hv]
    · have h1v : 1 + v₀ ≠ 0 := by linarith [show (-1 / 2 : ℝ) ≤ v₀ from hv₀]
      have hcont : ContinuousAt (fun v : ℝ ↦ Real.log (1 + v) / v) v₀ :=
        ((continuous_const.add continuous_id).continuousAt.log h1v).div continuousAt_id hv0
      refine hcont.congr (Filter.Eventually.mono (eventually_ne_nhds hv0) fun v hv ↦ ?_)
      simp [φ, hv]
  exact hφ.comp_continuous (continuous_const.max continuous_id) fun u ↦ le_max_left _ u

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma cfc_log_one_add_eq_mul_cfc_logSlopeAux {N : Matrix n n 𝕜}
    (hN : N.IsHermitian) (hnorm : ‖N‖ < 1 / 2) :
    cfc Real.log (1 + N) = N * cfc logSlopeAux N := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have h1N : (1 : Matrix n n 𝕜) + N = cfc (fun t : ℝ ↦ 1 + t) N := by
    rw [cfc_const_add (R := ℝ) 1 (fun t : ℝ ↦ t) N, cfc_id' ℝ N hN.isSelfAdjoint, map_one]
  rw [h1N, ← cfc_comp' Real.log (fun t : ℝ ↦ 1 + t) N
      ((N.finite_real_spectrum.image _).continuousOn _)
      (N.finite_real_spectrum.continuousOn _) hN.isSelfAdjoint,
    hN.mul_cfc logSlopeAux]
  refine cfc_congr fun t ht ↦ ?_
  have hle : ‖t‖ ≤ ‖N‖ :=
    quasispectrum.norm_le_norm_of_mem
      (quasispectrum_eq_spectrum_union_zero ℝ N ▸ Set.mem_union_left _ ht)
  rw [Real.norm_eq_abs] at hle
  exact (mul_logSlopeAux_of_ge (by linarith [neg_abs_le t])).symm

private lemma tendsto_phiTraceFun_of_nhdsNE_one {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 1)
    {L H A : Matrix n n 𝕜} (hL : L.IsHermitian)
    (hpL : ∀ᶠ p' in l, ((p' - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (q : ℝ) (hA : A.PosDef) :
    Tendsto (fun p' ↦ phiTraceFun L H p' q A) l (𝓝 (phiTraceFun L H 1 q A)) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  have hl1 : l ≤ 𝓝 1 := hl.trans nhdsWithin_le_nhds
  set M : ℝ → Matrix n n 𝕜 := fun p' ↦ L + Hᴴ * matrixDeformedLog p' A * H
  set M₁ : Matrix n n 𝕜 := L + Hᴴ * cfc Real.log A * H
  have hM_tend : Tendsto M l (𝓝 M₁) := tendsto_const_nhds.add
    ((((tendsto_matrixDeformedLog_one hA).mono_left hl1).const_mul Hᴴ).mul_const H)
  set N : ℝ → Matrix n n 𝕜 := fun p' ↦ (p' - 1) • M p'
  have hsub_tend : Tendsto (fun p' : ℝ ↦ p' - 1) l (𝓝 0) :=
    ((continuous_id.sub continuous_const).tendsto' (1 : ℝ) 0 (sub_self 1)).mono_left hl1
  have hN_tend : Tendsto N l (𝓝 0) := by simpa only [zero_smul] using hsub_tend.smul hM_tend
  have hN_herm : ∀ p', (N p').IsHermitian := fun p' ↦
    (hL.add (isHermitian_conjTranspose_mul_mul H
      (isHermitian_matrixDeformedLog p' A))).smul (IsSelfAdjoint.all (p' - 1))
  have hcfc_tend : Tendsto (fun p' ↦ cfc logSlopeAux (N p')) l (𝓝 1) := by
    have hcont := (TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := 𝕜)
      continuous_logSlopeAux).continuousWithinAt
      (show (0 : Matrix n n 𝕜).IsHermitian from isHermitian_zero)
    rw [← show cfc logSlopeAux (0 : Matrix n n 𝕜) = 1 by
      rw [cfc_apply_zero (R := ℝ), logSlopeAux_zero, map_one]]
    exact hcont.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hN_tend, Filter.Eventually.of_forall hN_herm⟩)
  have hscaled_log : Tendsto (fun p' ↦ (p' - 1)⁻¹ • cfc Real.log (1 + N p')) l (𝓝 M₁) := by
    have hprod : Tendsto (fun p' ↦ M p' * cfc logSlopeAux (N p')) l (𝓝 M₁) := by
      simpa only [Matrix.mul_one] using hM_tend.mul hcfc_tend
    have hnorm : ∀ᶠ p' in l, ‖N p'‖ < 1 / 2 :=
      (tendsto_norm_zero.comp hN_tend).eventually (gt_mem_nhds (by norm_num))
    refine hprod.congr' ?_
    filter_upwards [hnorm, hl self_mem_nhdsWithin] with p' hnp' hp'
    rw [cfc_log_one_add_eq_mul_cfc_logSlopeAux (hN_herm p') hnp']
    dsimp only [N]
    rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hp'), one_smul]
  have hreTrace_cont : Continuous (fun X : Matrix n n 𝕜 ↦ RCLike.re X.trace) :=
    RCLike.reCLM.continuous.comp
      (by change Continuous fun X : Matrix n n 𝕜 ↦ ∑ i, X i i; fun_prop)
  have hexp_tend : Tendsto (fun p' ↦ RCLike.re (NormedSpace.exp
      ((q / (p' - 1)) • cfc Real.log (1 + N p'))).trace) l (𝓝 (phiTraceFun L H 1 q A)) := by
    rw [phiTraceFun_one_left hL H q A]
    have hq_tend :
        Tendsto (fun p' ↦ (q / (p' - 1)) • cfc Real.log (1 + N p')) l (𝓝 (q • M₁)) := by
      simpa only [div_eq_mul_inv, mul_smul] using hscaled_log.const_smul q
    exact (hreTrace_cont.comp NormedSpace.exp_continuous).continuousAt.tendsto.comp hq_tend
  refine hexp_tend.congr' ?_
  filter_upwards [hl self_mem_nhdsWithin, hpL] with p' hp' hp'L
  have hdom := inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog hL hp'L hH hA
  have hP : (1 + N p').PosDef :=
    ((inMatrixDeformedExpDomain_def p' (M p')).mp hdom).2.resolve_left hp'
  rw [phiTraceFun_apply, show L + Hᴴ * matrixDeformedLog p' A * H = M p' from rfl,
    matrixDeformedExp_eq_rpow hp' hP, show 1 + (p' - 1) • M p' = 1 + N p' from rfl,
    CFC.rpow_rpow _ (1 / (p' - 1)) q hP.isStrictlyPositive,
    show 1 / (p' - 1) * q = q / (p' - 1) by ring,
    hP.rpow_eq_exp_smul_cfc_log (q / (p' - 1))]

/-- Right-hand continuity of $p' \mapsto \varphi^L_{p',q}(A)$ at $p' = 1$ when $L \ge 0$,
$\|H\| \le 1$, and $A > 0$. -/
theorem tendsto_phiTraceFun_nhdsGT_one {L H A : Matrix n n 𝕜} (hL : L.PosSemidef)
    (hH : ‖H‖ ≤ 1) (q : ℝ) (hA : A.PosDef) :
    Tendsto (fun p' ↦ phiTraceFun L H p' q A) (𝓝[>] 1) (𝓝 (phiTraceFun L H 1 q A)) := by
  refine tendsto_phiTraceFun_of_nhdsNE_one
    (nhdsWithin_mono (1 : ℝ) fun p' (hp' : p' ∈ Ioi (1 : ℝ)) ↦
      Set.mem_compl_singleton_iff.mpr hp'.ne') hL.isHermitian ?_ hH q hA
  filter_upwards [self_mem_nhdsWithin] with p' (hp' : 1 < p')
  exact hL.smul (sub_nonneg.mpr hp'.le)

/-- Left-hand continuity of $p' \mapsto \varphi^L_{p',q}(A)$ at $p' = 1$ when $L \le 0$
(i.e. $(-L)$ is positive semidefinite), $\|H\| \le 1$, and $A > 0$. -/
theorem tendsto_phiTraceFun_nhdsLT_one {L H A : Matrix n n 𝕜} (hL : (-L).PosSemidef)
    (hH : ‖H‖ ≤ 1) (q : ℝ) (hA : A.PosDef) :
    Tendsto (fun p' ↦ phiTraceFun L H p' q A) (𝓝[<] 1) (𝓝 (phiTraceFun L H 1 q A)) := by
  have hLh : L.IsHermitian := neg_neg L ▸ hL.isHermitian.neg
  refine tendsto_phiTraceFun_of_nhdsNE_one
    (nhdsWithin_mono (1 : ℝ) fun p' (hp' : p' ∈ Iio (1 : ℝ)) ↦
      Set.mem_compl_singleton_iff.mpr hp'.ne) hLh ?_ hH q hA
  filter_upwards [self_mem_nhdsWithin] with p' (hp' : p' < 1)
  rw [show (p' - 1) • L = (1 - p') • (-L) by rw [smul_neg, ← neg_smul, neg_sub]]
  exact hL.smul (sub_nonneg.mpr hp'.le)

end LimitAtOne

/-! ### Variational concavity and convexity cases of $\varphi^L_{p,q}$ -/

section VariationalCases

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma convex_posDef : Convex ℝ {X : Matrix n n 𝕜 | X.PosDef} :=
  TauCeti.convex_setOfPred_posDef

private lemma bddAbove_phiVarF {L H A : Matrix n n 𝕜} (hL : L.IsHermitian) {p q : ℝ}
    (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q ≠ 0)
    (hβ : 1 + (p - 1) / q ≤ 2) (hA : A.PosDef) :
    BddAbove ((fun X ↦ phiVarF L H p q X A) '' {X | X.PosDef}) := by
  obtain ⟨hdom, _⟩ := phiTraceFun_eq_re_trace_matrixDeformedExp_beta hL hpL hH hq hA
  simpa only [phiVarF_apply] using bddAbove_varDeformedObj (posDef_matrixDeformedExp hdom) hβ

private lemma bddBelow_phiVarF {L H A : Matrix n n 𝕜} (hL : L.IsHermitian) {p q : ℝ}
    (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q ≠ 0)
    (hβ : 2 ≤ 1 + (p - 1) / q) (hA : A.PosDef) :
    BddBelow ((fun X ↦ phiVarF L H p q X A) '' {X | X.PosDef}) := by
  obtain ⟨hdom, _⟩ := phiTraceFun_eq_re_trace_matrixDeformedExp_beta hL hpL hH hq hA
  simpa only [phiVarF_apply] using bddBelow_varDeformedObj (posDef_matrixDeformedExp hdom) hβ

omit [DecidableEq n] in
private lemma re_trace_mul_le_of_le_posSemidef_left {A₁ A₂ B : Matrix n n 𝕜}
    (hA : A₁ ≤ A₂) (hB : B.PosSemidef) :
    RCLike.re (A₁ * B).trace ≤ RCLike.re (A₂ * B).trace := by
  have hdiff : 0 ≤ RCLike.re ((A₂ - A₁) * B).trace :=
    (Matrix.le_iff.mp hA).re_trace_mul_nonneg hB
  rw [Matrix.sub_mul, trace_sub, map_sub] at hdiff
  linarith

omit [DecidableEq n] in
private lemma conjTranspose_mul_mul_mono (H : Matrix n n 𝕜) {M₁ M₂ : Matrix n n 𝕜}
    (h : M₁ ≤ M₂) : Hᴴ * M₁ * H ≤ Hᴴ * M₂ * H := by
  rw [Matrix.le_iff, show Hᴴ * M₂ * H - Hᴴ * M₁ * H = Hᴴ * (M₂ - M₁) * H by
    rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same H

private lemma jointConvex_re_trace_conj_rpow_one_two {P : Matrix n n 𝕜} (hP : P.PosSemidef)
    (H : Matrix n n 𝕜) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) {A₁ A₂ : Matrix n n 𝕜}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re (P * Hᴴ * (a • A₁ + b • A₂) ^ r * H).trace ≤
      a * RCLike.re (P * Hᴴ * A₁ ^ r * H).trace + b * RCLike.re (P * Hᴴ * A₂ ^ r * H).trace := by
  have hpow := (Matrix.convexOn_posSemidef_rpow ⟨hr1, hr2⟩).2 hA₁.posSemidef hA₂.posSemidef
    ha hb hab
  have hle := re_trace_mul_le_of_le_posSemidef_left (conjTranspose_mul_mul_mono H hpow) hP
  rw [trace_mul_comm _ P, trace_mul_comm _ P] at hle
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add,
    trace_smul, map_add, RCLike.smul_re, smul_eq_mul, Matrix.mul_assoc] using hle

private lemma jointConvex_re_trace_rpow_mul_posSemidef_one_two {K : Matrix n n 𝕜}
    (hK : K.PosSemidef) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) {X₁ X₂ : Matrix n n 𝕜}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂) ^ r * K).trace ≤
      a * RCLike.re (X₁ ^ r * K).trace + b * RCLike.re (X₂ ^ r * K).trace := by
  simpa only [conjTranspose_one, Matrix.mul_one, trace_mul_comm K] using
    jointConvex_re_trace_conj_rpow_one_two hK 1 hr1 hr2 hX₁ hX₂ ha hb hab

private lemma jointConvex_re_trace_rpow_mul_posSemidef_neg_one_zero {K : Matrix n n 𝕜}
    (hK : K.PosSemidef) {r : ℝ} (hr1 : -1 ≤ r) (hr0 : r ≤ 0) {X₁ X₂ : Matrix n n 𝕜}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re ((a • X₁ + b • X₂) ^ r * K).trace ≤
      a * RCLike.re (X₁ ^ r * K).trace + b * RCLike.re (X₂ ^ r * K).trace := by
  have hpow := (Matrix.convexOn_posDef_rpow_neg_one_zero ⟨hr1, hr0⟩).2 hX₁ hX₂ ha hb hab
  simpa only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, map_add, RCLike.smul_re,
    smul_eq_mul] using re_trace_mul_le_of_le_posSemidef_left hpow hK

private lemma jointConcave_re_trace_conj_rpow_zero_one {P : Matrix n n 𝕜} (hP : P.PosSemidef)
    (H : Matrix n n 𝕜) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {A₁ A₂ : Matrix n n 𝕜}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (P * Hᴴ * A₁ ^ r * H).trace + b * RCLike.re (P * Hᴴ * A₂ ^ r * H).trace ≤
      RCLike.re (P * Hᴴ * (a • A₁ + b • A₂) ^ r * H).trace := by
  set S : Matrix n n 𝕜 := CFC.sqrt P
  have hSh : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have h1 : (1 : Matrix n n 𝕜) ^ (0 : ℝ) = 1 := CFC.rpow_zero 1 PosDef.one.posSemidef.nonneg
  have hcomb1 : a • (1 : Matrix n n 𝕜) + b • 1 = 1 := by rw [← add_smul, hab, one_smul]
  have htr : ∀ M : Matrix n n 𝕜,
      ((1 : Matrix n n 𝕜) * (H * S)ᴴ * M * (H * S)).trace = (P * Hᴴ * M * H).trace := fun M ↦ by
    rw [Matrix.one_mul, conjTranspose_mul, hSh,
      show S * Hᴴ * M * (H * S) = S * (Hᴴ * M * H * S) by simp only [Matrix.mul_assoc],
      trace_mul_comm, show (Hᴴ * M * H * S) * S = (Hᴴ * M * H) * P by rw [Matrix.mul_assoc, hSS],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h := Matrix.jointConcave_re_trace_rpow_mul_rpow_of_add_le_one (H * S) (le_refl 0) hr0
    (by linarith) PosDef.one PosDef.one hA₁ hA₂ ha hb hab
  simpa only [hcomb1, h1, htr] using h

private lemma jointConcave_re_trace_rpow_mul_posSemidef_zero_one {K : Matrix n n 𝕜}
    (hK : K.PosSemidef) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {X₁ X₂ : Matrix n n 𝕜}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (X₁ ^ r * K).trace + b * RCLike.re (X₂ ^ r * K).trace ≤
      RCLike.re ((a • X₁ + b • X₂) ^ r * K).trace := by
  simpa only [conjTranspose_one, Matrix.mul_one, trace_mul_comm K] using
    jointConcave_re_trace_conj_rpow_zero_one hK 1 hr0 hr1 hX₁ hX₂ ha hb hab

private lemma convexOn_phiVarF_joint {L H : Matrix n n 𝕜} {p q : ℝ}
    (hL : L.IsHermitian) (hp : p ≠ 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq : q ≠ 0)
    (hG : ∀ {X₁ A₁ X₂ A₂ : Matrix n n 𝕜}, X₁.PosDef → A₁.PosDef → X₂.PosDef → A₂.PosDef →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        phiVarG L H p q (a • X₁ + b • X₂) (a • A₁ + b • A₂) ≤
          a * phiVarG L H p q X₁ A₁ + b * phiVarG L H p q X₂ A₂) :
    ConvexOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {A : Matrix n n 𝕜 | A.PosDef})
      (Function.uncurry (phiVarF L H p q)) := by
  refine ⟨convex_posDef.prod convex_posDef, ?_⟩
  rintro ⟨X₁, A₁⟩ ⟨hX₁, hA₁⟩ ⟨X₂, A₂⟩ ⟨hX₂, hA₂⟩ a b ha hb hab
  have hX : (a • X₁ + b • X₂).PosDef := convex_posDef hX₁ hX₂ ha hb hab
  have hA : (a • A₁ + b • A₂).PosDef := convex_posDef hA₁ hA₂ ha hb hab
  have hG_step := hG hX₁ hA₁ hX₂ hA₂ ha hb hab
  change phiVarF L H p q (a • X₁ + b • X₂) (a • A₁ + b • A₂) ≤
    a * phiVarF L H p q X₁ A₁ + b * phiVarF L H p q X₂ A₂
  rw [phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX₁ hA₁,
    phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX₂ hA₂,
    phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX hA,
    trace_add, trace_smul, trace_smul, map_add, RCLike.smul_re, RCLike.smul_re]
  have hlin : (1 - ((p - 1) / q)⁻¹) * (a • RCLike.re X₁.trace + b • RCLike.re X₂.trace) =
      a * ((1 - ((p - 1) / q)⁻¹) * RCLike.re X₁.trace) +
        b * ((1 - ((p - 1) / q)⁻¹) * RCLike.re X₂.trace) := by simp only [smul_eq_mul]; ring
  linarith [hG_step, hlin]

private lemma concaveOn_phiVarF_joint {L H : Matrix n n 𝕜} {p q : ℝ}
    (hL : L.IsHermitian) (hp : p ≠ 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq : q ≠ 0)
    (hG : ∀ {X₁ A₁ X₂ A₂ : Matrix n n 𝕜}, X₁.PosDef → A₁.PosDef → X₂.PosDef → A₂.PosDef →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * phiVarG L H p q X₁ A₁ + b * phiVarG L H p q X₂ A₂ ≤
          phiVarG L H p q (a • X₁ + b • X₂) (a • A₁ + b • A₂)) :
    ConcaveOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {A : Matrix n n 𝕜 | A.PosDef})
      (Function.uncurry (phiVarF L H p q)) := by
  refine ⟨convex_posDef.prod convex_posDef, ?_⟩
  rintro ⟨X₁, A₁⟩ ⟨hX₁, hA₁⟩ ⟨X₂, A₂⟩ ⟨hX₂, hA₂⟩ a b ha hb hab
  have hX : (a • X₁ + b • X₂).PosDef := convex_posDef hX₁ hX₂ ha hb hab
  have hA : (a • A₁ + b • A₂).PosDef := convex_posDef hA₁ hA₂ ha hb hab
  have hG_step := hG hX₁ hA₁ hX₂ hA₂ ha hb hab
  change a * phiVarF L H p q X₁ A₁ + b * phiVarF L H p q X₂ A₂ ≤
    phiVarF L H p q (a • X₁ + b • X₂) (a • A₁ + b • A₂)
  rw [phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX₁ hA₁,
    phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX₂ hA₂,
    phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX hA,
    trace_add, trace_smul, trace_smul, map_add, RCLike.smul_re, RCLike.smul_re]
  have hlin : (1 - ((p - 1) / q)⁻¹) * (a • RCLike.re X₁.trace + b • RCLike.re X₂.trace) =
      a * ((1 - ((p - 1) / q)⁻¹) * RCLike.re X₁.trace) +
        b * ((1 - ((p - 1) / q)⁻¹) * RCLike.re X₂.trace) := by simp only [smul_eq_mul]; ring
  linarith [hG_step, hlin]

private lemma concaveOn_phiVarF_snd {L H X : Matrix n n 𝕜} {p q : ℝ}
    (hL : L.IsHermitian) (hp : p ≠ 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq : q ≠ 0) (hX : X.PosDef)
    (hG : ∀ {A₁ A₂ : Matrix n n 𝕜}, A₁.PosDef → A₂.PosDef →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * phiVarG L H p q X A₁ + b * phiVarG L H p q X A₂ ≤
          phiVarG L H p q X (a • A₁ + b • A₂)) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiVarF L H p q X) := by
  refine ⟨convex_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hA : (a • A₁ + b • A₂).PosDef := convex_posDef hA₁ hA₂ ha hb hab
  have hG_step := hG hA₁ hA₂ ha hb hab
  change a * phiVarF L H p q X A₁ + b * phiVarF L H p q X A₂ ≤
    phiVarF L H p q X (a • A₁ + b • A₂)
  rw [phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX hA₁,
    phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX hA₂,
    phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX hA]
  set c : ℝ := (1 - ((p - 1) / q)⁻¹) * RCLike.re X.trace
  linarith [hG_step, show a * c + b * c = c by rw [← add_mul, hab, one_mul]]

private lemma convexOn_phiVarF_snd {L H X : Matrix n n 𝕜} {p q : ℝ}
    (hL : L.IsHermitian) (hp : p ≠ 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq : q ≠ 0) (hX : X.PosDef)
    (hG : ∀ {A₁ A₂ : Matrix n n 𝕜}, A₁.PosDef → A₂.PosDef →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        phiVarG L H p q X (a • A₁ + b • A₂) ≤
          a * phiVarG L H p q X A₁ + b * phiVarG L H p q X A₂) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiVarF L H p q X) := by
  refine ⟨convex_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hA : (a • A₁ + b • A₂).PosDef := convex_posDef hA₁ hA₂ ha hb hab
  have hG_step := hG hA₁ hA₂ ha hb hab
  change phiVarF L H p q X (a • A₁ + b • A₂) ≤
    a * phiVarF L H p q X A₁ + b * phiVarF L H p q X A₂
  rw [phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX hA₁,
    phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX hA₂,
    phiVarF_eq_linear_add_phiVarG hL hp hpL hH hq hX hA]
  set c : ℝ := (1 - ((p - 1) / q)⁻¹) * RCLike.re X.trace
  linarith [hG_step, show a * c + b * c = c by rw [← add_mul, hab, one_mul]]

private lemma phiVarG_comb (L H : Matrix n n 𝕜) (p q : ℝ) (X₁ A₁ X₂ A₂ : Matrix n n 𝕜)
    (a b : ℝ) :
    a * phiVarG L H p q X₁ A₁ + b * phiVarG L H p q X₂ A₂ =
      ((p - 1) / q)⁻¹ *
        ((a * RCLike.re (X₁ ^ (2 - (1 + (p - 1) / q)) * (1 - Hᴴ * H + (p - 1) • L)).trace +
          b * RCLike.re (X₂ ^ (2 - (1 + (p - 1) / q)) * (1 - Hᴴ * H + (p - 1) • L)).trace) +
         (a * RCLike.re (X₁ ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A₁ ^ (p - 1) * H).trace +
          b * RCLike.re (X₂ ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A₂ ^ (p - 1) * H).trace)) := by
  rw [phiVarG_apply, phiVarG_apply]
  ring

private lemma phiVarG_snd_comb (L H : Matrix n n 𝕜) (p q : ℝ) (X A₁ A₂ : Matrix n n 𝕜)
    {a b : ℝ} (hab : a + b = 1) :
    a * phiVarG L H p q X A₁ + b * phiVarG L H p q X A₂ =
      ((p - 1) / q)⁻¹ *
        (RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * (1 - Hᴴ * H + (p - 1) • L)).trace +
         (a * RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A₁ ^ (p - 1) * H).trace +
          b * RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A₂ ^ (p - 1) * H).trace)) := by
  calc
    a * phiVarG L H p q X A₁ + b * phiVarG L H p q X A₂ =
        ((p - 1) / q)⁻¹ *
          ((a + b) * RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * (1 - Hᴴ * H + (p - 1) • L)).trace +
           (a * RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A₁ ^ (p - 1) * H).trace +
            b * RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A₂ ^ (p - 1) * H).trace)) := by
      rw [phiVarG_apply, phiVarG_apply]; ring
    _ = _ := by rw [hab, one_mul]

/-- Concavity of $\varphi^L_{p,q}$ on the positive definite cone when $0 \le p < 1$, $L \le 0$
(i.e. $(-L)$ is positive semidefinite), $\|H\| \le 1$, and $1 - p \le q \le 1$. -/
theorem concaveOn_phiTraceFun_case_a1 {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hL : (-L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq0 : 1 - p ≤ q) (hq1 : q ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  have hLh : L.IsHermitian := neg_neg L ▸ hL.isHermitian.neg
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq_pos : 0 < q := h1p.trans_le hq0
  have hpL : ((p - 1) • L).PosSemidef := by
    rw [show (p - 1) • L = (1 - p) • (-L) by rw [smul_neg, ← neg_smul, neg_sub]]
    exact hL.smul h1p.le
  set β : ℝ := 1 + (p - 1) / q
  have hdiv_neg : (p - 1) / q < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hp1) hq_pos
  have hdiv_ge : -1 ≤ (p - 1) / q := by rw [le_div_iff₀ hq_pos]; linarith
  have hdiv_le : (p - 1) / q ≤ p - 1 := by rw [div_le_iff₀ hq_pos]; nlinarith
  have hβ_le_two : β ≤ 2 := by dsimp [β]; linarith
  have h2β_ge : 1 - (p - 1) ≤ 2 - β := by dsimp [β]; linarith
  have h2β_le : 2 - β ≤ 2 := by dsimp [β]; linarith
  have hinv_neg : ((p - 1) / q)⁻¹ < 0 := inv_lt_zero.mpr hdiv_neg
  have hK : (1 - Hᴴ * H + (p - 1) • L).PosSemidef :=
    ((posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH).add hpL
  have hF_conc := concaveOn_phiVarF_joint hLh hp1.ne hpL hH hq_pos.ne'
    fun {X₁ A₁ X₂ A₂} hX₁ hA₁ hX₂ hA₂ {a b} ha hb hab ↦ by
      have h1 := jointConvex_re_trace_rpow_mul_posSemidef_one_two hK
        (by dsimp [β]; linarith : 1 ≤ 2 - β) h2β_le hX₁ hX₂ ha hb hab
      have h2 := Matrix.jointConvex_re_trace_rpow_mul_rpow_pos_neg H
        (by linarith : -1 ≤ p - 1) (by linarith : p - 1 ≤ 0) h2β_ge h2β_le
        hX₁ hX₂ hA₁ hA₂ ha hb hab
      rw [phiVarG_comb, phiVarG_apply]
      exact mul_le_mul_of_nonpos_left (add_le_add h1 h2) hinv_neg.le
  have hsSup := concaveOn_sSup_snd (f := phiVarF L H p q) ⟨1, PosDef.one⟩ convex_posDef
    convex_posDef hF_conc fun A hA ↦ bddAbove_phiVarF hLh hpL hH hq_pos.ne' hβ_le_two hA
  exact hsSup.congr fun A hA ↦
    (phiTraceFun_eq_sSup_phiVarF hLh hpL hH hq_pos.ne' hβ_le_two hA).symm

private lemma concaveOn_phiTraceFun_second_gt_one {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : L.PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  have hp_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hpL : ((p - 1) • L).PosSemidef := hL.smul hp_pos.le
  have hinv_pos : 0 < ((p - 1) / q)⁻¹ := inv_pos.mpr (div_pos hp_pos hq0)
  set β : ℝ := 1 + (p - 1) / q
  by_cases hqp : q ≤ p - 1
  · have hβ_ge_two : 2 ≤ β := by
      have h1 : 1 ≤ (p - 1) / q := (one_le_div hq0).mpr hqp
      dsimp [β]; linarith
    have hF_snd : ∀ X ∈ {X : Matrix n n 𝕜 | X.PosDef},
        ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiVarF L H p q X) :=
      fun X hX ↦ concaveOn_phiVarF_snd hL.isHermitian hp1.ne' hpL hH hq0.ne' hX
        fun {A₁ A₂} hA₁ hA₂ {a b} ha hb hab ↦ by
          have h2 := jointConcave_re_trace_conj_rpow_zero_one
            (Matrix.PosDef.rpow_posDef hX (2 - β)).posSemidef H hp_pos.le (by linarith)
            hA₁ hA₂ ha hb hab
          rw [phiVarG_snd_comb L H p q X A₁ A₂ hab, phiVarG_apply]
          exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) h2) hinv_pos.le
    have hsInf := concaveOn_sInf_snd (f := phiVarF L H p q) ⟨1, PosDef.one⟩ convex_posDef hF_snd
      fun A hA ↦ bddBelow_phiVarF hL.isHermitian hpL hH hq0.ne' hβ_ge_two hA
    exact hsInf.congr fun A hA ↦
      (phiTraceFun_eq_sInf_phiVarF hL.isHermitian hpL hH hq0.ne' hβ_ge_two hA).symm
  · push Not at hqp
    have hdiv_le_one : (p - 1) / q ≤ 1 := (div_le_one hq0).mpr hqp.le
    have hdiv_ge : p - 1 ≤ (p - 1) / q := by rw [le_div_iff₀ hq0]; nlinarith
    have hβ_le_two : β ≤ 2 := by dsimp [β]; linarith
    have hK : (1 - Hᴴ * H + (p - 1) • L).PosSemidef :=
      ((posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH).add hpL
    have hF_conc := concaveOn_phiVarF_joint hL.isHermitian hp1.ne' hpL hH hq0.ne'
      fun {X₁ A₁ X₂ A₂} hX₁ hA₁ hX₂ hA₂ {a b} ha hb hab ↦ by
        have h1 := jointConcave_re_trace_rpow_mul_posSemidef_zero_one hK
          (by linarith : 0 ≤ 2 - β) (by dsimp [β]; linarith [div_pos hp_pos hq0] : 2 - β ≤ 1)
          hX₁ hX₂ ha hb hab
        have h2 := Matrix.jointConcave_re_trace_rpow_mul_rpow_of_add_le_one H
          (by linarith : 0 ≤ 2 - β) hp_pos.le (by dsimp [β]; linarith : (2 - β) + (p - 1) ≤ 1)
          hX₁ hX₂ hA₁ hA₂ ha hb hab
        rw [phiVarG_comb, phiVarG_apply]
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hinv_pos.le
    have hsSup := concaveOn_sSup_snd (f := phiVarF L H p q) ⟨1, PosDef.one⟩ convex_posDef
      convex_posDef hF_conc fun A hA ↦
        bddAbove_phiVarF hL.isHermitian hpL hH hq0.ne' hβ_le_two hA
    exact hsSup.congr fun A hA ↦
      (phiTraceFun_eq_sSup_phiVarF hL.isHermitian hpL hH hq0.ne' hβ_le_two hA).symm

/-- Concavity of $\varphi^L_{p,q}$ on the positive definite cone when $1 \le p \le 2$, $L \ge 0$,
$\|H\| \le 1$, and $0 \le q \le 1$. -/
theorem concaveOn_phiTraceFun_second {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : L.PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · refine (concaveOn_const (Fintype.card n : ℝ) convex_posDef).congr fun A hA ↦ ?_
    exact (phiTraceFun_zero_right hL.isHermitian (hL.smul (sub_nonneg.mpr hp1)) hH hA).symm
  rcases hp1.eq_or_lt with rfl | hp_gt
  · rw [← neg_neg (phiTraceFun L H 1 q)]
    refine ConvexOn.neg (TauCeti.convexOn_of_tendsto (l := 𝓝[>] (1 : ℝ))
      (F := fun p' A ↦ -phiTraceFun L H p' q A) ?_ fun A hA ↦
        (tendsto_phiTraceFun_nhdsGT_one hL hH q hA).neg)
    have hmem : Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio 2, isOpen_Iio, by norm_num, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hmem] with p' hp'
    exact (concaveOn_phiTraceFun_second_gt_one hp'.1 hp'.2.le hL hH hq_pos hq1).neg
  · exact concaveOn_phiTraceFun_second_gt_one hp_gt hp2 hL hH hq_pos hq1

private lemma convexOn_phiTraceFun_fourth_gt_one {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hL : L.PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q < 0) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  have hp_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hpL : ((p - 1) • L).PosSemidef := hL.smul hp_pos.le
  have hdiv_neg : (p - 1) / q < 0 := div_neg_of_pos_of_neg hp_pos hq
  have hinv_neg : ((p - 1) / q)⁻¹ < 0 := inv_lt_zero.mpr hdiv_neg
  set β : ℝ := 1 + (p - 1) / q
  have hβ_le_two : β ≤ 2 := by dsimp [β]; linarith
  have hF_snd : ∀ X ∈ {X : Matrix n n 𝕜 | X.PosDef},
      ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiVarF L H p q X) :=
    fun X hX ↦ convexOn_phiVarF_snd hL.isHermitian hp1.ne' hpL hH hq.ne hX
      fun {A₁ A₂} hA₁ hA₂ {a b} ha hb hab ↦ by
        have h2 := jointConcave_re_trace_conj_rpow_zero_one
          (Matrix.PosDef.rpow_posDef hX (2 - β)).posSemidef H hp_pos.le (by linarith)
          hA₁ hA₂ ha hb hab
        rw [phiVarG_snd_comb L H p q X A₁ A₂ hab, phiVarG_apply]
        exact mul_le_mul_of_nonpos_left (add_le_add (le_refl _) h2) hinv_neg.le
  have hsSup := convexOn_sSup_snd (f := phiVarF L H p q) ⟨1, PosDef.one⟩ convex_posDef hF_snd
    fun A hA ↦ bddAbove_phiVarF hL.isHermitian hpL hH hq.ne hβ_le_two hA
  exact hsSup.congr fun A hA ↦
    (phiTraceFun_eq_sSup_phiVarF hL.isHermitian hpL hH hq.ne hβ_le_two hA).symm

/-- Convexity of $\varphi^L_{p,q}$ on the positive definite cone when $1 \le p \le 2$, $L \ge 0$,
$\|H\| \le 1$, and $q \le 0$. -/
theorem convexOn_phiTraceFun_fourth {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : L.PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q ≤ 0) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  rcases hq.eq_or_lt with rfl | hq_neg
  · refine (convexOn_const (Fintype.card n : ℝ) convex_posDef).congr fun A hA ↦ ?_
    exact (phiTraceFun_zero_right hL.isHermitian (hL.smul (sub_nonneg.mpr hp1)) hH hA).symm
  rcases hp1.eq_or_lt with rfl | hp_gt
  · refine TauCeti.convexOn_of_tendsto (l := 𝓝[>] (1 : ℝ))
      (F := fun p' A ↦ phiTraceFun L H p' q A) ?_ fun A hA ↦
        tendsto_phiTraceFun_nhdsGT_one hL hH q hA
    have hmem : Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio 2, isOpen_Iio, by norm_num, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hmem] with p' hp'
    exact convexOn_phiTraceFun_fourth_gt_one hp'.1 hp'.2.le hL hH hq_neg
  · exact convexOn_phiTraceFun_fourth_gt_one hp_gt hp2 hL hH hq_neg

/-- Convexity of $\varphi^L_{p,q}$ on the positive definite cone when $2 \le p \le 3$, $L \ge 0$,
$\|H\| \le 1$, and $1 \le q$. -/
theorem convexOn_phiTraceFun_fifth {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hL : L.PosSemidef) (hH : ‖H‖ ≤ 1) (hq1 : 1 ≤ q) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  have hp_gt_one : 1 < p := by linarith
  have hp_pos : 0 < p - 1 := sub_pos.mpr hp_gt_one
  have hq_pos : 0 < q := by linarith
  have hpL : ((p - 1) • L).PosSemidef := hL.smul hp_pos.le
  have hinv_pos : 0 < ((p - 1) / q)⁻¹ := inv_pos.mpr (div_pos hp_pos hq_pos)
  set β : ℝ := 1 + (p - 1) / q
  by_cases hqp : q ≤ p - 1
  · have hβ_ge_two : 2 ≤ β := by
      have h1 : 1 ≤ (p - 1) / q := (one_le_div hq_pos).mpr hqp
      dsimp [β]; linarith
    have hβ_le_p : β ≤ p := by
      have hle : (p - 1) / q ≤ p - 1 := by rw [div_le_iff₀ hq_pos]; nlinarith
      dsimp [β]; linarith
    have hK : (1 - Hᴴ * H + (p - 1) • L).PosSemidef :=
      ((posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH).add hpL
    have hF_conv := convexOn_phiVarF_joint hL.isHermitian hp_gt_one.ne' hpL hH hq_pos.ne'
      fun {X₁ A₁ X₂ A₂} hX₁ hA₁ hX₂ hA₂ {a b} ha hb hab ↦ by
        have h1 := jointConvex_re_trace_rpow_mul_posSemidef_neg_one_zero hK
          (by linarith : -1 ≤ 2 - β) (by linarith : 2 - β ≤ 0) hX₁ hX₂ ha hb hab
        have h2 := Matrix.jointConvex_re_trace_rpow_mul_rpow_neg_pos H
          (by linarith : -1 ≤ 2 - β) (by linarith : 2 - β ≤ 0)
          (by linarith : 1 - (2 - β) ≤ p - 1) (by linarith : p - 1 ≤ 2)
          hX₁ hX₂ hA₁ hA₂ ha hb hab
        rw [phiVarG_comb, phiVarG_apply]
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hinv_pos.le
    have hsInf := convexOn_sInf_snd (f := phiVarF L H p q) ⟨1, PosDef.one⟩ convex_posDef
      convex_posDef hF_conv fun A hA ↦
        bddBelow_phiVarF hL.isHermitian hpL hH hq_pos.ne' hβ_ge_two hA
    exact hsInf.congr fun A hA ↦
      (phiTraceFun_eq_sInf_phiVarF hL.isHermitian hpL hH hq_pos.ne' hβ_ge_two hA).symm
  · push Not at hqp
    have hdiv_le_one : (p - 1) / q ≤ 1 := (div_le_one hq_pos).mpr hqp.le
    have hβ_le_two : β ≤ 2 := by dsimp [β]; linarith
    have hF_snd : ∀ X ∈ {X : Matrix n n 𝕜 | X.PosDef},
        ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiVarF L H p q X) :=
      fun X hX ↦ convexOn_phiVarF_snd hL.isHermitian hp_gt_one.ne' hpL hH hq_pos.ne' hX
        fun {A₁ A₂} hA₁ hA₂ {a b} ha hb hab ↦ by
          have h2 := jointConvex_re_trace_conj_rpow_one_two
            (Matrix.PosDef.rpow_posDef hX (2 - β)).posSemidef H
            (by linarith : 1 ≤ p - 1) (by linarith : p - 1 ≤ 2) hA₁ hA₂ ha hb hab
          rw [phiVarG_snd_comb L H p q X A₁ A₂ hab, phiVarG_apply]
          exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) h2) hinv_pos.le
    have hsSup := convexOn_sSup_snd (f := phiVarF L H p q) ⟨1, PosDef.one⟩ convex_posDef hF_snd
      fun A hA ↦ bddAbove_phiVarF hL.isHermitian hpL hH hq_pos.ne' hβ_le_two hA
    exact hsSup.congr fun A hA ↦
      (phiTraceFun_eq_sSup_phiVarF hL.isHermitian hpL hH hq_pos.ne' hβ_le_two hA).symm

end VariationalCases

/-! ### Generalised Upsilon functional $\Upsilon^K_{p,s}$ and kernel-projection regularization -/

section UpsilonFunction

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The generalised Carlen–Lieb trace functional
$\Upsilon^K_{p,s}(A) = \mathrm{Re}\,\mathrm{tr}((K + H^* A^p H)^s)$. -/
noncomputable def upsilonTraceFun (K H : Matrix n n 𝕜) (p s : ℝ) (A : Matrix n n 𝕜) : ℝ :=
  RCLike.re ((K + Hᴴ * A ^ p * H) ^ s).trace

/-- Definitional expansion of `upsilonTraceFun`. -/
theorem upsilonTraceFun_def :
    upsilonTraceFun (n := n) (𝕜 := 𝕜) =
      fun K H p s A ↦ RCLike.re ((K + Hᴴ * A ^ p * H) ^ s).trace := by
  rfl

/-- Evaluation of `upsilonTraceFun` on `(K, H, p, s, A)`. -/
theorem upsilonTraceFun_apply (K H : Matrix n n 𝕜) (p s : ℝ) (A : Matrix n n 𝕜) :
    upsilonTraceFun K H p s A = RCLike.re ((K + Hᴴ * A ^ p * H) ^ s).trace := by
  rfl

@[simp]
theorem upsilonTraceFun_zero_left (H : Matrix n n 𝕜) (p s : ℝ) (A : Matrix n n 𝕜) :
    upsilonTraceFun 0 H p s A = RCLike.re ((Hᴴ * A ^ p * H) ^ s).trace := by
  simp [upsilonTraceFun_apply]

/-- Agreement of `upsilonTraceFun` with `psiTraceFun`. -/
theorem upsilonTraceFun_eq_psiTraceFun (K H : Matrix n n 𝕜) (p s : ℝ) (A : Matrix n n 𝕜) :
    upsilonTraceFun K H p s A = psiTraceFun K H p s A := by
  rw [upsilonTraceFun_apply, psiTraceFun_apply]

omit [DecidableEq n] in
private lemma eq_zero_of_forall_mulVec_eq_zero {B : Matrix n n 𝕜}
    (h : ∀ x : n → 𝕜, B *ᵥ x = 0) : B = 0 := by
  classical
  ext i j
  simpa using congr_fun (h (Pi.single j 1)) i

/-- Kernel-projection regularization for $\Upsilon^K_{p,s}$: for any positive semidefinite `K`,
matrix `H`, and exponent `p`, adding the orthogonal projection onto $\ker(K + H^* H)$ produces a
positive semidefinite matrix `K'` and a real constant `c` such that $K' + H^* A^p H$ is strictly
positive definite for every $A > 0$, while shifting $\Upsilon^K_{p,s}(A)$ by the constant `c` for
every $s \ne 0$ and $A > 0$. -/
theorem exists_posDef_shift_upsilonTraceFun {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) (p : ℝ) :
    ∃ (K' : Matrix n n 𝕜) (c : ℝ),
      K'.PosSemidef ∧
        (∀ {A : Matrix n n 𝕜}, A.PosDef → (K' + Hᴴ * A ^ p * H).PosDef) ∧
        (∀ {s : ℝ} {A : Matrix n n 𝕜}, s ≠ 0 → A.PosDef →
          upsilonTraceFun K H p s A = upsilonTraceFun K' H p s A - c) := by
  set N : Matrix n n 𝕜 := K + Hᴴ * H
  have hHH : (Hᴴ * H).PosSemidef := posSemidef_conjTranspose_mul_self H
  have hN : N.PosSemidef := hK.add hHH
  have hNh : N.IsHermitian := hN.isHermitian
  let ind0 : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
  let pinv : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t⁻¹
  set P : Matrix n n 𝕜 := cfc ind0 N
  have hP_psd : P.PosSemidef :=
    nonneg_iff_posSemidef.mp (cfc_nonneg fun t _ ↦ by dsimp [ind0]; split_ifs <;> norm_num)
  have hPh : P.IsHermitian := hP_psd.isHermitian
  have hPP : P * P = P := by
    rw [← cfc_mul ind0 ind0 N (N.finite_real_spectrum.continuousOn _)
      (N.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun t _ ↦ by dsimp [ind0]; split_ifs <;> norm_num
  have hNP : N * P = 0 := by
    rw [hNh.mul_cfc ind0]
    calc cfc (fun t ↦ t * ind0 t) N = cfc (fun _ : ℝ ↦ (0 : ℝ)) N :=
          cfc_congr fun t _ ↦ by dsimp [ind0]; split_ifs with ht <;> simp [ht]
      _ = 0 := by rw [cfc_const (0 : ℝ) N, map_zero]
  have h1P : cfc pinv N * N = 1 - P := by
    rw [hNh.cfc_mul pinv, ← show cfc (fun t : ℝ ↦ 1 - ind0 t) N = 1 - P by
      rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) ind0 N (N.finite_real_spectrum.continuousOn _)
          (N.finite_real_spectrum.continuousOn _), cfc_const_one ℝ N hNh.isSelfAdjoint]]
    refine cfc_congr fun t _ ↦ ?_
    dsimp [pinv, ind0]; split_ifs with ht <;> simp [ht]
  have hker_N : ∀ v : n → 𝕜, N *ᵥ v = 0 → K *ᵥ v = 0 ∧ H *ᵥ v = 0 := fun v hv ↦ by
    have hsum : star v ⬝ᵥ K *ᵥ v + star v ⬝ᵥ (Hᴴ * H) *ᵥ v = 0 := by
      rw [← dotProduct_add, ← add_mulVec, show K + Hᴴ * H = N from rfl, hv, dotProduct_zero]
    obtain ⟨hK0, hH0⟩ := (add_eq_zero_iff_of_nonneg (hK.dotProduct_mulVec_nonneg v)
      (hHH.dotProduct_mulVec_nonneg v)).mp hsum
    refine ⟨hK.dotProduct_mulVec_zero_iff.mp hK0, ?_⟩
    have hHv : star (H *ᵥ v) ⬝ᵥ (1 : Matrix n n 𝕜) *ᵥ (H *ᵥ v) = 0 := by
      simpa only [one_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
        star_star] using hH0
    simpa only [one_mulVec] using PosDef.one.posSemidef.dotProduct_mulVec_zero_iff.mp hHv
  have hKP : K * P = 0 := eq_zero_of_forall_mulVec_eq_zero fun x ↦ by
    rw [← mulVec_mulVec]; exact (hker_N (P *ᵥ x) (by rw [mulVec_mulVec, hNP, zero_mulVec])).1
  have hHP : H * P = 0 := eq_zero_of_forall_mulVec_eq_zero fun x ↦ by
    rw [← mulVec_mulVec]; exact (hker_N (P *ᵥ x) (by rw [mulVec_mulVec, hNP, zero_mulVec])).2
  refine ⟨K + P, RCLike.re P.trace, hK.add hP_psd, ?_, ?_⟩
  · intro A hA
    set M : Matrix n n 𝕜 := K + Hᴴ * A ^ p * H
    have hAp : (A ^ p).PosDef := hA.rpow_posDef p
    have hHAM : (Hᴴ * A ^ p * H).PosSemidef := hAp.posSemidef.conjTranspose_mul_mul_same H
    have hM : M.PosSemidef := hK.add hHAM
    rw [show K + P + Hᴴ * A ^ p * H = M + P by dsimp [M]; abel]
    refine PosDef.of_dotProduct_mulVec_pos (hM.isHermitian.add hPh) fun x hx ↦ ?_
    refine lt_of_le_of_ne ((hM.add hP_psd).dotProduct_mulVec_nonneg x) fun hzero ↦ hx ?_
    have hMP0 : star x ⬝ᵥ M *ᵥ x + star x ⬝ᵥ P *ᵥ x = 0 := by
      simpa only [add_mulVec, dotProduct_add] using hzero.symm
    obtain ⟨hMx0, hPx0⟩ := (add_eq_zero_iff_of_nonneg (hM.dotProduct_mulVec_nonneg x)
      (hP_psd.dotProduct_mulVec_nonneg x)).mp hMP0
    have hPx : P *ᵥ x = 0 := hP_psd.dotProduct_mulVec_zero_iff.mp hPx0
    have hKH0 : star x ⬝ᵥ K *ᵥ x + star x ⬝ᵥ (Hᴴ * A ^ p * H) *ᵥ x = 0 := by
      simpa only [M, add_mulVec, dotProduct_add] using hMx0
    obtain ⟨hKx0, hHAx0⟩ := (add_eq_zero_iff_of_nonneg (hK.dotProduct_mulVec_nonneg x)
      (hHAM.dotProduct_mulVec_nonneg x)).mp hKH0
    have hKx : K *ᵥ x = 0 := hK.dotProduct_mulVec_zero_iff.mp hKx0
    have hHx : H *ᵥ x = 0 := by
      by_contra hne
      have hquad : star (H *ᵥ x) ⬝ᵥ (A ^ p) *ᵥ (H *ᵥ x) = 0 := by
        simpa only [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
          star_star] using hHAx0
      exact (hAp.dotProduct_mulVec_pos hne).ne' hquad
    have hNx : N *ᵥ x = 0 := by
      rw [show N = K + Hᴴ * H from rfl, add_mulVec, hKx, zero_add, ← mulVec_mulVec, hHx,
        mulVec_zero]
    have h1Px : (1 - P) *ᵥ x = 0 := by rw [← h1P, ← mulVec_mulVec, hNx, mulVec_zero]
    rwa [sub_mulVec, one_mulVec, hPx, sub_zero] at h1Px
  · intro s A hs hA
    set M : Matrix n n 𝕜 := K + Hᴴ * A ^ p * H
    have hM : M.PosSemidef := hK.add ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same H)
    have hMh : M.IsHermitian := hM.isHermitian
    have hMP : M * P = 0 := by
      dsimp [M]
      rw [Matrix.add_mul, hKP, zero_add, Matrix.mul_assoc, Matrix.mul_assoc, hHP,
        Matrix.mul_zero, Matrix.mul_zero]
    have hPM : P * M = 0 := by
      rw [← hMh.eq, ← hPh.eq, ← conjTranspose_mul, hMP, conjTranspose_zero]
    let f : ℝ → ℝ := fun t ↦ t ^ s
    have h0f : P * cfc f M = 0 := by
      have hcfc := isHermitian_zero.cfc_mul_eq_mul_cfc hMh
        (show (0 : Matrix n n 𝕜) * P = P * M by rw [Matrix.zero_mul, hPM]) f
      rw [cfc_apply_zero (R := ℝ)] at hcfc; dsimp only [f] at hcfc
      rw [Real.zero_rpow hs, map_zero, Matrix.zero_mul] at hcfc
      exact hcfc.symm
    have hMP_P : cfc f (M + P) * P = P := by
      have hcfc := (hMh.add hPh).cfc_mul_eq_mul_cfc isHermitian_one
        (show (M + P) * P = P * 1 by rw [Matrix.add_mul, hMP, zero_add, hPP, Matrix.mul_one]) f
      rw [cfc_apply_one (R := ℝ)] at hcfc; dsimp only [f] at hcfc
      rwa [Real.one_rpow s, map_one, Matrix.mul_one] at hcfc
    have hMP_1P : cfc f (M + P) * (1 - P) = cfc f M := by
      have hcomm : (M + P) * (1 - P) = (1 - P) * M := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, hMP, hPP, zero_add,
          add_sub_cancel_right, Matrix.sub_mul, Matrix.one_mul, hPM, sub_zero]
      rw [(hMh.add hPh).cfc_mul_eq_mul_cfc hMh hcomm f, Matrix.sub_mul, Matrix.one_mul, h0f,
        sub_zero]
    have hrpow : (K + P + Hᴴ * A ^ p * H) ^ s = M ^ s + P := by
      rw [show K + P + Hᴴ * A ^ p * H = M + P by dsimp [M]; abel,
        CFC.rpow_eq_cfc_real (hM.add hP_psd).nonneg, CFC.rpow_eq_cfc_real hM.nonneg]
      calc cfc f (M + P) = cfc f (M + P) * (P + (1 - P)) := by rw [add_sub_cancel, Matrix.mul_one]
        _ = cfc f M + P := by rw [Matrix.mul_add, hMP_P, hMP_1P, add_comm]
    rw [upsilonTraceFun_apply, upsilonTraceFun_apply, hrpow, trace_add, map_add]
    dsimp [M]; ring

end UpsilonFunction

end Papers.arxiv_2307_13097
