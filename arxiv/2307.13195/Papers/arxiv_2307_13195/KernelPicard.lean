module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2307_13195.ForwardCharContinuity

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Characteristic Integral Formulation and Picard Iterates (Section 6.3)

This module defines the sup-norm continuous-slice adapters on $C([0, 1], \mathbb{R})$, the
characteristic integral solution predicate `IsGenericKernelIntegralSolution` for eqs.
(109)–(110) and eqs. (128)–(129) (lines 953–960) of `arXiv:2307.13195v1`, and the Picard
successive approximation sequence `picardIter` along with its joint continuity on
$\mathcal{T} \times [0, 1]$ and $\mathcal{T}$.

## Main declarations

* `toContinuousUnitIcc`, `evalUnitIcc`: sup-norm `C(↥unitIcc, ℝ)` slice adapters avoiding
  dependent continuity witnesses inside `IsGenericKernelIntegralSolution`.
* `IsGenericKernelIntegralSolution`: characteristic integral formulation of eqs. (109)–(110) on
  $\mathcal{T} \times [0, 1]$, with boundary evaluations `.diag` and `.left_edge`.
* `picardIter`, `continuousOn_picardIter`: the Picard successive approximation sequence (eqs.
  (128)–(129)) and its joint continuity on $\mathcal{T} \times [0, 1]$ and $\mathcal{T}$.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 6.1 (eqs. (109)–(110), lines 796–806) and Section 6.3 (eqs. (128)–(129), lines
    952–963): `IsGenericKernelIntegralSolution`, `picardIter`, `continuousOn_picardIter`.
-/

public section

open Set MeasureTheory intervalIntegral Filter
open scoped Topology

namespace Papers.arxiv_2307_13195

/-- Compactness of the normalized spatial and ensemble interval `unitIcc` $= [0, 1]$. -/
scoped instance instCompactSpaceUnitIcc : CompactSpace ↥unitIcc :=
  isCompact_iff_compactSpace.mp isCompact_unitIcc

/-! ### 1. Continuous-Slice Adapters on $C([0, 1], \mathbb{R})$ -/

/-- Package a function $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$ as an element of
$C([0, 1], \mathbb{R})$, defaulting to $0$ otherwise. -/
noncomputable def toContinuousUnitIcc (f : ℝ → ℝ) : C(↥unitIcc, ℝ) := by
  classical
  exact if hf : ContinuousOn f unitIcc then
    ⟨fun y ↦ f y.1, continuousOn_iff_continuous_domRestrict.mp hf⟩
  else 0

@[simp]
theorem toContinuousUnitIcc_apply {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc) (y : ↥unitIcc) :
    toContinuousUnitIcc f y = f y.1 := by
  classical
  change (if h : ContinuousOn f unitIcc then
    (⟨fun z ↦ f z.1, continuousOn_iff_continuous_domRestrict.mp h⟩ : C(↥unitIcc, ℝ))
    else 0) y = f y.1
  rw [dite_eq_left hf]
  rfl

theorem toContinuousUnitIcc_of_not_continuousOn {f : ℝ → ℝ} (hf : ¬ ContinuousOn f unitIcc) :
    toContinuousUnitIcc f = 0 := by
  classical
  change (if h : ContinuousOn f unitIcc then
    (⟨fun z ↦ f z.1, continuousOn_iff_continuous_domRestrict.mp h⟩ : C(↥unitIcc, ℝ))
    else 0) = 0
  rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hf h))]

theorem toContinuousUnitIcc_zero : toContinuousUnitIcc (fun _ ↦ 0) = 0 := by
  ext y
  rw [toContinuousUnitIcc_apply continuousOn_const]
  rfl

theorem norm_toContinuousUnitIcc_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bound : ∀ y ∈ unitIcc, |f y| ≤ M) :
    ‖toContinuousUnitIcc f‖ ≤ M := by
  by_cases hf : ContinuousOn f unitIcc
  · rw [ContinuousMap.norm_le _ hM]
    intro y
    rw [toContinuousUnitIcc_apply hf, Real.norm_eq_abs]
    exact hf_bound y.1 y.2
  · rw [toContinuousUnitIcc_of_not_continuousOn hf, norm_zero]
    exact hM

theorem toContinuousUnitIcc_sub {f g : ℝ → ℝ} (hf : ContinuousOn f unitIcc)
    (hg : ContinuousOn g unitIcc) :
    toContinuousUnitIcc (fun y ↦ f y - g y) = toContinuousUnitIcc f - toContinuousUnitIcc g := by
  ext y
  have hfg : ContinuousOn (fun y ↦ f y - g y) unitIcc := hf.sub hg
  rw [ContinuousMap.sub_apply, toContinuousUnitIcc_apply hfg,
    toContinuousUnitIcc_apply hf, toContinuousUnitIcc_apply hg]

theorem continuousOn_toContinuousUnitIcc {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ toContinuousUnitIcc (F p.1 p.2)) triDomain := by
  have hunif := (isCompact_triDomain.prod isCompact_unitIcc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro p₀ hp₀ ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hp_cont : ContinuousOn (F p.1 p.2) unitIcc :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hp, hy⟩
  have hp₀_cont : ContinuousOn (F p₀.1 p₀.2) unitIcc :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hp₀, hy⟩
  have hle : ‖toContinuousUnitIcc (F p.1 p.2) - toContinuousUnitIcc (F p₀.1 p₀.2)‖ ≤ ε / 2 := by
    rw [← toContinuousUnitIcc_sub hp_cont hp₀_cont]
    refine norm_toContinuousUnitIcc_le (half_pos hε).le fun y hy ↦ ?_
    have hqd : dist (p, y) (p₀, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    exact (Real.dist_eq _ _ ▸ hδ_unif (p, y) ⟨hp, hy⟩ (p₀, y) ⟨hp₀, hy⟩ hqd).le
  exact hle.trans_lt (half_lt_self hε)

/-- Continuous evaluation of $\varphi \in C([0, 1], \mathbb{R})$ at $y \in \mathbb{R}$ via the
canonical retraction `Set.projIcc 0 1 zero_le_one`. -/
noncomputable def evalUnitIcc (φ : C(↥unitIcc, ℝ)) (y : ℝ) : ℝ :=
  φ ⟨(Set.projIcc 0 1 zero_le_one y).1, (Set.projIcc 0 1 zero_le_one y).2⟩

theorem evalUnitIcc_def (φ : C(↥unitIcc, ℝ)) :
    evalUnitIcc φ = fun y ↦
      φ ⟨(Set.projIcc 0 1 zero_le_one y).1, (Set.projIcc 0 1 zero_le_one y).2⟩ := by
  ext y; rw [evalUnitIcc]

theorem evalUnitIcc_apply (φ : C(↥unitIcc, ℝ)) (y : ℝ) :
    evalUnitIcc φ y =
      φ ⟨(Set.projIcc 0 1 zero_le_one y).1, (Set.projIcc 0 1 zero_le_one y).2⟩ := by
  rw [evalUnitIcc]

@[simp]
theorem evalUnitIcc_toContinuousUnitIcc {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc)
    {y : ℝ} (hy : y ∈ unitIcc) :
    evalUnitIcc (toContinuousUnitIcc f) y = f y := by
  rw [evalUnitIcc_apply, toContinuousUnitIcc_apply hf]
  exact congrArg f (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hy))

theorem abs_evalUnitIcc_le (φ : C(↥unitIcc, ℝ)) (y : ℝ) : |evalUnitIcc φ y| ≤ ‖φ‖ := by
  rw [evalUnitIcc_apply, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm φ _

theorem evalUnitIcc_sub (φ ψ : C(↥unitIcc, ℝ)) (y : ℝ) :
    evalUnitIcc (φ - ψ) y = evalUnitIcc φ y - evalUnitIcc ψ y := by
  rw [evalUnitIcc_apply, ContinuousMap.sub_apply, evalUnitIcc_apply, evalUnitIcc_apply]

theorem evalUnitIcc_add (φ ψ : C(↥unitIcc, ℝ)) (y : ℝ) :
    evalUnitIcc (φ + ψ) y = evalUnitIcc φ y + evalUnitIcc ψ y := by
  rw [evalUnitIcc_apply, ContinuousMap.add_apply, evalUnitIcc_apply, evalUnitIcc_apply]

theorem evalUnitIcc_smul (c : ℝ) (φ : C(↥unitIcc, ℝ)) (y : ℝ) :
    evalUnitIcc (c • φ) y = c * evalUnitIcc φ y := by
  rw [evalUnitIcc_apply, ContinuousMap.smul_apply, smul_eq_mul, evalUnitIcc_apply]

theorem continuous_evalUnitIcc :
    Continuous (fun p : C(↥unitIcc, ℝ) × ℝ ↦ evalUnitIcc p.1 p.2) := by
  have hproj : Continuous (fun y : ℝ ↦
      (⟨(Set.projIcc 0 1 zero_le_one y).1, (Set.projIcc 0 1 zero_le_one y).2⟩ : ↥unitIcc)) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc) _
  change Continuous (fun p : C(↥unitIcc, ℝ) × ℝ ↦
    p.1 ⟨(Set.projIcc 0 1 zero_le_one p.2).1, (Set.projIcc 0 1 zero_le_one p.2).2⟩)
  exact continuous_eval.comp (continuous_fst.prodMk (hproj.comp continuous_snd))

/-! ### 2. Characteristic Integral Formulation (Eqs. (109)–(110), Lines 796–806) -/

/-- Characteristic integral solution predicate for the generic Goursat system (eqs. (109)–(110)
of `arXiv:2307.13195v1`) on $\mathcal{T} \times [0, 1]$, obtained by integrating eqs.
(84)–(87) along $(\hat{x}, \hat{\xi})$ and $(\chi, \zeta)$. -/
def IsGenericKernelIntegralSolution
    (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ → ℝ) (B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ))
    (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  (∀ p ∈ triDomain, ∀ y ∈ unitIcc,
    F p.1 p.2 y = f (charStartXHat0 lam mu y p.1 p.2) y +
      ∫ s in (0 : ℝ)..charTimef lam mu y p.1 p.2,
        (a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
          G (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) +
        evalUnitIcc
          (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
            (toContinuousUnitIcc
              (F (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)))) y)) ∧
  (∀ p ∈ triDomain,
    G p.1 p.2 =
      (∫ y in (0 : ℝ)..1, g (charStartChi0 mu p.1 p.2) y * F (charStartChi0 mu p.1 p.2) 0 y) +
      ∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
        (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
          G (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) +
        ∫ y in (0 : ℝ)..1,
          e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
            F (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y))

theorem isGenericKernelIntegralSolution_iff
    (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ → ℝ) (B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ))
    (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) :
    IsGenericKernelIntegralSolution lam mu a d e f g B F G ↔
      (∀ p ∈ triDomain, ∀ y ∈ unitIcc,
        F p.1 p.2 y = f (charStartXHat0 lam mu y p.1 p.2) y +
          ∫ s in (0 : ℝ)..charTimef lam mu y p.1 p.2,
            (a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
              G (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) +
            evalUnitIcc
              (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
                (toContinuousUnitIcc
                  (F (charCurveXHat lam mu y p.1 p.2 s)
                    (charCurveXiHat lam mu y p.1 p.2 s)))) y)) ∧
      (∀ p ∈ triDomain,
        G p.1 p.2 =
          (∫ y in (0 : ℝ)..1,
            g (charStartChi0 mu p.1 p.2) y * F (charStartChi0 mu p.1 p.2) 0 y) +
          ∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
            (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
              G (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) +
            ∫ y in (0 : ℝ)..1,
              e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
                F (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y)) := by
  rw [IsGenericKernelIntegralSolution]

theorem charTimef_diag {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x : ℝ} (hy : y ∈ unitIcc) :
    charTimef lam mu y x x = 0 := by
  have hc := hlam_slice_cont hlam_cont hy
  have hp := hlam_slice_pos hlam_pos hy
  have hbij := bijective_charGap hc hp hmu_cont hmu_pos x x
  apply hbij.injective
  rw [charTimef_apply, Function.rightInverse_invFun hbij.surjective 0,
    charGap_zero hc hp hmu_cont hmu_pos, sub_self]

theorem charStartXHat0_diag {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) {y x : ℝ} (hy : y ∈ unitIcc) :
    charStartXHat0 lam mu y x x = x := by
  rw [charStartXHat0_apply, charTimef_diag hlam_cont hlam_pos hmu_cont hmu_pos hy,
    fwdZ_zero hmu_cont hmu_pos]

theorem charTimeF_zero_snd (mu : ℝ → ℝ) (x : ℝ) : charTimeF mu x 0 = 0 := by
  rw [charTimeF_apply, antiderivPos_zero]

theorem charStartChi0_zero_snd {mu : ℝ → ℝ} (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u) (x : ℝ) : charStartChi0 mu x 0 = x := by
  rw [charStartChi0_apply, charCurveChi_apply, charTimeF_zero_snd, sub_zero, add_zero]
  exact invAntiderivPos_antiderivPos hmu_cont hmu_pos x

theorem IsGenericKernelIntegralSolution.diag
    {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    {a : ℝ → ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ} {e : ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ} {B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)}
    {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hsol : IsGenericKernelIntegralSolution lam mu a d e f g B F G)
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u)
    {x y : ℝ} (hx : x ∈ unitIcc) (hy : y ∈ unitIcc) :
    F x x y = f x y := by
  have h := hsol.1 (x, x) (diag_mem_triDomain hx) y hy
  rw [charTimef_diag hlam_cont hlam_pos hmu_cont hmu_pos hy,
    charStartXHat0_diag hlam_cont hlam_pos hmu_cont hmu_pos hy,
    intervalIntegral.integral_same, add_zero] at h
  exact h

theorem IsGenericKernelIntegralSolution.left_edge
    {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    {a : ℝ → ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ} {e : ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ} {B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)}
    {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hsol : IsGenericKernelIntegralSolution lam mu a d e f g B F G)
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u)
    {x : ℝ} (hx : x ∈ unitIcc) :
    G x 0 = ∫ y in (0 : ℝ)..1, g x y * F x 0 y := by
  have h := hsol.2 (x, 0) (left_edge_mem_triDomain hx)
  rw [charTimeF_zero_snd, charStartChi0_zero_snd hmu_cont hmu_pos,
    intervalIntegral.integral_same, add_zero] at h
  exact h

/-! ### 3. Domain Retractions and Picard Iteration -/

/-- Continuous projection of $\mathbb{R}$ onto $[0, 1]$. -/
noncomputable def picardUnitProj (y : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)

theorem continuous_picardUnitProj : Continuous picardUnitProj :=
  continuous_subtype_val.comp continuous_projIcc

theorem picardUnitProj_mem (y : ℝ) : picardUnitProj y ∈ unitIcc :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one y).2

theorem picardUnitProj_of_mem {y : ℝ} (hy : y ∈ unitIcc) : picardUnitProj y = y :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hy)

private def projTriPicard (p : ℝ × ℝ) : ℝ × ℝ :=
  let x' := max 0 (min 1 p.1)
  (x', max 0 (min x' p.2))

private lemma continuous_projTriPicard : Continuous projTriPicard := by
  unfold projTriPicard
  fun_prop

private lemma projTriPicard_mem (p : ℝ × ℝ) : projTriPicard p ∈ triDomain :=
  mem_triDomain_iff.2 ⟨le_max_left 0 _, max_le (le_max_left 0 _) (min_le_left _ p.2),
    max_le zero_le_one (min_le_left 1 p.1)⟩

private lemma projTriPicard_of_mem {p : ℝ × ℝ} (hp : p ∈ triDomain) : projTriPicard p = p := by
  rcases hp with ⟨h0, hξx, hx1⟩
  have hx' : max 0 (min 1 p.1) = p.1 := by
    rw [min_eq_right hx1, max_eq_right (h0.trans hξx)]
  simp [projTriPicard, hx', min_eq_right hξx, max_eq_right h0]

theorem picardExtTri {α : Type*} [TopologicalSpace α] {φ : ℝ × ℝ → α}
    (hφ : ContinuousOn φ triDomain) :
    ∃ ψ : ℝ × ℝ → α, Continuous ψ ∧ EqOn ψ φ triDomain :=
  ⟨fun p ↦ φ (projTriPicard p), hφ.comp_continuous continuous_projTriPicard projTriPicard_mem,
    fun p hp ↦ by simp [projTriPicard_of_mem hp]⟩

theorem picardExtTriUnit {α : Type*} [TopologicalSpace α] {φ : (ℝ × ℝ) × ℝ → α}
    (hφ : ContinuousOn φ (triDomain ×ˢ unitIcc)) :
    ∃ ψ : (ℝ × ℝ) × ℝ → α, Continuous ψ ∧ EqOn ψ φ (triDomain ×ˢ unitIcc) :=
  ⟨fun q ↦ φ (projTriPicard q.1, picardUnitProj q.2),
    hφ.comp_continuous ((continuous_projTriPicard.comp continuous_fst).prodMk
      (continuous_picardUnitProj.comp continuous_snd))
      fun q ↦ ⟨projTriPicard_mem q.1, picardUnitProj_mem q.2⟩,
    fun q hq ↦ by simp [projTriPicard_of_mem hq.1, picardUnitProj_of_mem hq.2]⟩

private lemma extUnitSq {α : Type*} [TopologicalSpace α] {φ : ℝ × ℝ → α}
    (hφ : ContinuousOn φ (unitIcc ×ˢ unitIcc)) :
    ∃ ψ : ℝ × ℝ → α, Continuous ψ ∧ EqOn ψ φ (unitIcc ×ˢ unitIcc) :=
  ⟨fun p ↦ φ (picardUnitProj p.1, picardUnitProj p.2),
    hφ.comp_continuous ((continuous_picardUnitProj.comp continuous_fst).prodMk
      (continuous_picardUnitProj.comp continuous_snd))
      fun p ↦ ⟨picardUnitProj_mem p.1, picardUnitProj_mem p.2⟩,
    fun p hp ↦ by simp [picardUnitProj_of_mem hp.1, picardUnitProj_of_mem hp.2]⟩

private lemma extUnitTri {α : Type*} [TopologicalSpace α] {φ : ℝ × ℝ × ℝ → α}
    (hφ : ContinuousOn φ (unitIcc ×ˢ triDomain)) :
    ∃ ψ : ℝ × ℝ × ℝ → α, Continuous ψ ∧ EqOn ψ φ (unitIcc ×ˢ triDomain) :=
  ⟨fun p ↦ φ (picardUnitProj p.1, projTriPicard p.2),
    hφ.comp_continuous ((continuous_picardUnitProj.comp continuous_fst).prodMk
      (continuous_projTriPicard.comp continuous_snd))
      fun p ↦ ⟨picardUnitProj_mem p.1, projTriPicard_mem p.2⟩,
    fun p hp ↦ by simp [picardUnitProj_of_mem hp.1, projTriPicard_of_mem hp.2]⟩

private lemma extUnitTriUniv {α : Type*} [TopologicalSpace α] {φ : (ℝ × ℝ × ℝ) × ℝ → α}
    (hφ : ContinuousOn φ ((unitIcc ×ˢ triDomain) ×ˢ univ)) :
    ∃ ψ : (ℝ × ℝ × ℝ) × ℝ → α, Continuous ψ ∧ EqOn ψ φ ((unitIcc ×ˢ triDomain) ×ˢ univ) :=
  ⟨fun q ↦ φ ((picardUnitProj q.1.1, projTriPicard q.1.2), q.2),
    hφ.comp_continuous
      (((continuous_picardUnitProj.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_projTriPicard.comp (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd)
      fun q ↦ ⟨⟨picardUnitProj_mem q.1.1, projTriPicard_mem q.1.2⟩, trivial⟩,
    fun q hq ↦ by simp [picardUnitProj_of_mem hq.1.1, projTriPicard_of_mem hq.1.2]⟩

private lemma extTriUniv {α : Type*} [TopologicalSpace α] {φ : (ℝ × ℝ) × ℝ → α}
    (hφ : ContinuousOn φ (triDomain ×ˢ univ)) :
    ∃ ψ : (ℝ × ℝ) × ℝ → α, Continuous ψ ∧ EqOn ψ φ (triDomain ×ˢ univ) :=
  ⟨fun q ↦ φ (projTriPicard q.1, q.2),
    hφ.comp_continuous ((continuous_projTriPicard.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ ⟨projTriPicard_mem q.1, trivial⟩,
    fun q hq ↦ by simp [projTriPicard_of_mem hq.1]⟩

/-- Picard successive approximation sequence $(F_n, G_n)$ for `IsGenericKernelIntegralSolution`
(`arXiv:2307.13195v1`, Section 6.3, eqs. (128)–(129)). -/
noncomputable def picardIter
    (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ → ℝ) (B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)) :
    ℕ → (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)
  | 0 => (fun _ _ _ ↦ 0, fun _ _ ↦ 0)
  | n + 1 =>
    let prev := picardIter lam mu a d e f g B n
    let F_next : ℝ → ℝ → ℝ → ℝ := fun x ξ y ↦
      f (charStartXHat0 lam mu y x ξ) y +
        ∫ s in (0 : ℝ)..charTimef lam mu y x ξ,
          (a (charCurveXHat lam mu y x ξ s) (charCurveXiHat lam mu y x ξ s) y *
            prev.2 (charCurveXHat lam mu y x ξ s) (charCurveXiHat lam mu y x ξ s) +
          evalUnitIcc
            (B (charCurveXHat lam mu y x ξ s) (charCurveXiHat lam mu y x ξ s)
              (toContinuousUnitIcc
                (prev.1 (charCurveXHat lam mu y x ξ s)
                  (charCurveXiHat lam mu y x ξ s)))) y)
    let G_next : ℝ → ℝ → ℝ := fun x ξ ↦
      (∫ y in (0 : ℝ)..1, g (charStartChi0 mu x ξ) y * F_next (charStartChi0 mu x ξ) 0 y) +
      ∫ s in (0 : ℝ)..charTimeF mu x ξ,
        (d (charCurveChi mu x ξ s) (charCurveZeta mu x ξ s) *
          prev.2 (charCurveChi mu x ξ s) (charCurveZeta mu x ξ s) +
        ∫ y in (0 : ℝ)..1,
          e (charCurveChi mu x ξ s) (charCurveZeta mu x ξ s) y *
            prev.1 (charCurveChi mu x ξ s) (charCurveZeta mu x ξ s) y)
    (F_next, G_next)

@[simp]
theorem picardIter_zero_fst
    (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ → ℝ) (B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)) :
    (picardIter lam mu a d e f g B 0).1 = fun _ _ _ ↦ 0 := by
  rw [picardIter]

@[simp]
theorem picardIter_zero_snd
    (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ → ℝ) (B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)) :
    (picardIter lam mu a d e f g B 0).2 = fun _ _ ↦ 0 := by
  rw [picardIter]

theorem picardIter_succ_fst
    (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ → ℝ) (B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ))
    (n : ℕ) (x ξ y : ℝ) :
    (picardIter lam mu a d e f g B (n + 1)).1 x ξ y =
      f (charStartXHat0 lam mu y x ξ) y +
        ∫ s in (0 : ℝ)..charTimef lam mu y x ξ,
          (a (charCurveXHat lam mu y x ξ s) (charCurveXiHat lam mu y x ξ s) y *
            (picardIter lam mu a d e f g B n).2
              (charCurveXHat lam mu y x ξ s) (charCurveXiHat lam mu y x ξ s) +
          evalUnitIcc
            (B (charCurveXHat lam mu y x ξ s) (charCurveXiHat lam mu y x ξ s)
              (toContinuousUnitIcc
                ((picardIter lam mu a d e f g B n).1 (charCurveXHat lam mu y x ξ s)
                  (charCurveXiHat lam mu y x ξ s)))) y) := by
  rw [picardIter]

theorem picardIter_succ_snd
    (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ → ℝ) (B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ))
    (n : ℕ) (x ξ : ℝ) :
    (picardIter lam mu a d e f g B (n + 1)).2 x ξ =
      (∫ y in (0 : ℝ)..1, g (charStartChi0 mu x ξ) y *
        (picardIter lam mu a d e f g B (n + 1)).1 (charStartChi0 mu x ξ) 0 y) +
      ∫ s in (0 : ℝ)..charTimeF mu x ξ,
        (d (charCurveChi mu x ξ s) (charCurveZeta mu x ξ s) *
          (picardIter lam mu a d e f g B n).2
            (charCurveChi mu x ξ s) (charCurveZeta mu x ξ s) +
        ∫ y in (0 : ℝ)..1,
          e (charCurveChi mu x ξ s) (charCurveZeta mu x ξ s) y *
            (picardIter lam mu a d e f g B n).1
              (charCurveChi mu x ξ s) (charCurveZeta mu x ξ s) y) := by
  rw [picardIter]

/-- Every Picard iterate $(F_n, G_n)$ is jointly continuous on $\mathcal{T} \times [0, 1]$ and
$\mathcal{T}$ (`arXiv:2307.13195v1`, Section 6.3, line 963). -/
theorem continuousOn_picardIter
    {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {L_lam L_mu : NNReal}
    {a : ℝ → ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ} {e : ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ} {B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (ha_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ a q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ d p.1 p.2) triDomain)
    (he_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ e q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2) triDomain) :
    ∀ n : ℕ,
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
        (picardIter lam mu a d e f g B n).1 q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦
        (picardIter lam mu a d e f g B n).2 p.1 p.2) triDomain := by
  have hlam_cont := hlam_lip.continuousOn
  have hmu_cont := hmu_lip.continuousOn
  obtain ⟨_, hsf_lip⟩ := lipschitzOn_charTimef hlam_lip hmu_lip hlam_pos hmu_pos
  have hsf_cont := hsf_lip.continuousOn
  have hx0_cont := continuousOn_charStartXHat0 hlam_lip hmu_lip hlam_pos hmu_pos
  have hxhat_cont := continuousOn_charCurveXHat hlam_lip hmu_lip hlam_pos hmu_pos
  have hxihat_cont := continuousOn_charCurveXiHat hlam_lip hmu_lip hlam_pos hmu_pos
  have hsF_cont := continuousOn_charTimeF hmu_cont hmu_pos
  have hchi0_cont := continuousOn_charStartChi0 hmu_cont hmu_pos
  have hchi_cont := continuousOn_charCurveChi hmu_cont hmu_pos
  have hzeta_cont := continuousOn_charCurveZeta hmu_cont hmu_pos
  obtain ⟨aExt, haExt, haExt_eq⟩ := picardExtTriUnit ha_cont
  obtain ⟨dExt, hdExt, hdExt_eq⟩ := picardExtTri hd_cont
  obtain ⟨eExt, heExt, heExt_eq⟩ := picardExtTriUnit he_cont
  obtain ⟨fExt, hfExt, hfExt_eq⟩ := extUnitSq hf_cont
  obtain ⟨gExt, hgExt, hgExt_eq⟩ := extUnitSq hg_cont
  obtain ⟨sfExt, hsfExt, hsfExt_eq⟩ := extUnitTri hsf_cont
  obtain ⟨x0Ext, hx0Ext, hx0Ext_eq⟩ := extUnitTri hx0_cont
  obtain ⟨xhatExt, hxhatExt, hxhatExt_eq⟩ := extUnitTriUniv hxhat_cont
  obtain ⟨xihatExt, hxihatExt, hxihatExt_eq⟩ := extUnitTriUniv hxihat_cont
  obtain ⟨sFExt, hsFExt, hsFExt_eq⟩ := picardExtTri hsF_cont
  obtain ⟨chi0Ext, hchi0Ext, hchi0Ext_eq⟩ := picardExtTri hchi0_cont
  obtain ⟨chiExt, hchiExt, hchiExt_eq⟩ := extTriUniv hchi_cont
  obtain ⟨zetaExt, hzetaExt, hzetaExt_eq⟩ := extTriUniv hzeta_cont
  intro n
  induction n with
  | zero => exact ⟨continuousOn_const, continuousOn_const⟩
  | succ n ih =>
    obtain ⟨hFn_cont, hGn_cont⟩ := ih
    obtain ⟨FnExt, hFnExt, hFnExt_eq⟩ := picardExtTriUnit hFn_cont
    obtain ⟨GnExt, hGnExt, hGnExt_eq⟩ := picardExtTri hGn_cont
    have hBFn_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ B p.1 p.2
          (toContinuousUnitIcc ((picardIter lam mu a d e f g B n).1 p.1 p.2))) triDomain :=
      hB_cont.clm_apply (continuousOn_toContinuousUnitIcc hFn_cont)
    obtain ⟨BFExt, hBFExt, hBFExt_eq⟩ := picardExtTri hBFn_cont
    have hF_ext_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        fExt (x0Ext (q.2, q.1), picardUnitProj q.2) +
          ∫ s in (0 : ℝ)..sfExt (q.2, q.1),
            (aExt ((xhatExt ((q.2, q.1), s), xihatExt ((q.2, q.1), s)), picardUnitProj q.2) *
              GnExt (xhatExt ((q.2, q.1), s), xihatExt ((q.2, q.1), s)) +
            evalUnitIcc
              (BFExt (xhatExt ((q.2, q.1), s), xihatExt ((q.2, q.1), s))) q.2)) := by
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          fExt (x0Ext (q.2, q.1), picardUnitProj q.2)) :=
        hfExt.comp ((hx0Ext.comp (continuous_snd.prodMk continuous_fst)).prodMk
          (continuous_picardUnitProj.comp continuous_snd))
      have hintg : Continuous (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦
          aExt ((xhatExt ((r.1.2, r.1.1), r.2), xihatExt ((r.1.2, r.1.1), r.2)),
            picardUnitProj r.1.2) *
            GnExt (xhatExt ((r.1.2, r.1.1), r.2), xihatExt ((r.1.2, r.1.1), r.2)) +
          evalUnitIcc (BFExt (xhatExt ((r.1.2, r.1.1), r.2), xihatExt ((r.1.2, r.1.1), r.2)))
            r.1.2) := by
        have hmap_base : Continuous (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ ((r.1.2, r.1.1), r.2)) :=
          ((continuous_snd.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_fst)).prodMk continuous_snd
        have hpair : Continuous (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦
            (xhatExt ((r.1.2, r.1.1), r.2), xihatExt ((r.1.2, r.1.1), r.2))) :=
          (hxhatExt.comp hmap_base).prodMk (hxihatExt.comp hmap_base)
        have ha_c := haExt.comp (hpair.prodMk (continuous_picardUnitProj.comp
          (continuous_snd.comp continuous_fst)))
        have hG_c := hGnExt.comp hpair
        have hB_c := continuous_evalUnitIcc.comp
          ((hBFExt.comp hpair).prodMk (continuous_snd.comp continuous_fst))
        exact (ha_c.mul hG_c).add hB_c
      have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := (0 : ℝ)) (f := fun (q : (ℝ × ℝ) × ℝ) (s : ℝ) ↦
          aExt ((xhatExt ((q.2, q.1), s), xihatExt ((q.2, q.1), s)), picardUnitProj q.2) *
            GnExt (xhatExt ((q.2, q.1), s), xihatExt ((q.2, q.1), s)) +
          evalUnitIcc
            (BFExt (xhatExt ((q.2, q.1), s), xihatExt ((q.2, q.1), s))) q.2)
        hintg (hsfExt.comp (continuous_snd.prodMk continuous_fst))
      exact h1.add h2
    have hF_next_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
        (picardIter lam mu a d e f g B (n + 1)).1 q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc) := by
      refine hF_ext_cont.continuousOn.congr ?_
      rintro ⟨p, y⟩ ⟨hp, hy⟩
      have hy_tri : (y, p) ∈ unitIcc ×ˢ triDomain := ⟨hy, hp⟩
      dsimp only
      rw [picardIter_succ_fst]
      rw [hx0Ext_eq hy_tri, picardUnitProj_of_mem hy,
        hfExt_eq ⟨charStartXHat0_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp, hy⟩,
        hsfExt_eq hy_tri]
      dsimp only
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsf_nn := charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp
      rw [uIcc_of_le hsf_nn] at hs
      have hpair := charHat_pair_mem_triDomain hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs
      rw [hxhatExt_eq ⟨hy_tri, trivial⟩, hxihatExt_eq ⟨hy_tri, trivial⟩]
      dsimp only
      rw [haExt_eq (show ((charCurveXHat lam mu y p.1 p.2 s,
          charCurveXiHat lam mu y p.1 p.2 s), y) ∈ triDomain ×ˢ unitIcc from ⟨hpair, hy⟩),
        hGnExt_eq hpair, hBFExt_eq hpair]
    obtain ⟨FNextExt, hFNextExt, hFNextExt_eq⟩ := picardExtTriUnit hF_next_cont
    have hG_ext_cont : Continuous (fun p : ℝ × ℝ ↦
        (∫ y in (0 : ℝ)..1, gExt (chi0Ext p, picardUnitProj y) *
          FNextExt ((chi0Ext p, 0), picardUnitProj y)) +
        ∫ s in (0 : ℝ)..sFExt p,
          (dExt (chiExt (p, s), zetaExt (p, s)) * GnExt (chiExt (p, s), zetaExt (p, s)) +
          ∫ y in (0 : ℝ)..1,
            eExt ((chiExt (p, s), zetaExt (p, s)), picardUnitProj y) *
              FnExt ((chiExt (p, s), zetaExt (p, s)), picardUnitProj y))) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦
          ∫ y in (0 : ℝ)..1,
            gExt (chi0Ext p, picardUnitProj y) * FNextExt ((chi0Ext p, 0), picardUnitProj y)) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
          continuous_const
        have hg_c := hgExt.comp ((hchi0Ext.comp continuous_fst).prodMk
          (continuous_picardUnitProj.comp continuous_snd))
        have hF_c := hFNextExt.comp
          (((hchi0Ext.comp continuous_fst).prodMk (continuous_const (y := (0 : ℝ)))).prodMk
            (continuous_picardUnitProj.comp continuous_snd))
        exact hg_c.mul hF_c
      have hinner : Continuous (fun r : (ℝ × ℝ) × ℝ ↦
          dExt (chiExt r, zetaExt r) * GnExt (chiExt r, zetaExt r) +
          ∫ y in (0 : ℝ)..1,
            eExt ((chiExt r, zetaExt r), picardUnitProj y) *
              FnExt ((chiExt r, zetaExt r), picardUnitProj y)) := by
        have hpair : Continuous (fun r : (ℝ × ℝ) × ℝ ↦ (chiExt r, zetaExt r)) :=
          hchiExt.prodMk hzetaExt
        have hd_c := hdExt.comp hpair
        have hG_c := hGnExt.comp hpair
        have he_int : Continuous (fun r : (ℝ × ℝ) × ℝ ↦
            ∫ y in (0 : ℝ)..1,
              eExt ((chiExt r, zetaExt r), picardUnitProj y) *
                FnExt ((chiExt r, zetaExt r), picardUnitProj y)) := by
          refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
            continuous_const
          have he_c := heExt.comp ((hpair.comp continuous_fst).prodMk
            (continuous_picardUnitProj.comp continuous_snd))
          have hF_c := hFnExt.comp ((hpair.comp continuous_fst).prodMk
            (continuous_picardUnitProj.comp continuous_snd))
          exact he_c.mul hF_c
        exact (hd_c.mul hG_c).add he_int
      have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := (0 : ℝ)) (f := fun (p : ℝ × ℝ) (s : ℝ) ↦
          dExt (chiExt (p, s), zetaExt (p, s)) * GnExt (chiExt (p, s), zetaExt (p, s)) +
          ∫ y in (0 : ℝ)..1,
            eExt ((chiExt (p, s), zetaExt (p, s)), picardUnitProj y) *
              FnExt ((chiExt (p, s), zetaExt (p, s)), picardUnitProj y))
        hinner hsFExt
      exact h1.add h2
    have hG_next_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        (picardIter lam mu a d e f g B (n + 1)).2 p.1 p.2) triDomain := by
      refine hG_ext_cont.continuousOn.congr fun p hp ↦ ?_
      dsimp only
      rw [picardIter_succ_snd]
      rw [hchi0Ext_eq hp, hsFExt_eq hp]
      dsimp only
      have hchi0_mem : charStartChi0 mu p.1 p.2 ∈ unitIcc :=
        charStartChi0_mem_unitIcc hmu_cont hmu_pos hp
      have h1_eq : (∫ y in (0 : ℝ)..1,
          gExt (charStartChi0 mu p.1 p.2, picardUnitProj y) *
            FNextExt ((charStartChi0 mu p.1 p.2, 0), picardUnitProj y)) =
          ∫ y in (0 : ℝ)..1, g (charStartChi0 mu p.1 p.2) y *
            (picardIter lam mu a d e f g B (n + 1)).1 (charStartChi0 mu p.1 p.2) 0 y := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le zero_le_one] at hy
        rw [picardUnitProj_of_mem hy,
          hgExt_eq (show (charStartChi0 mu p.1 p.2, y) ∈ unitIcc ×ˢ unitIcc from ⟨hchi0_mem, hy⟩),
          hFNextExt_eq (show ((charStartChi0 mu p.1 p.2, 0), y) ∈ triDomain ×ˢ unitIcc from
            ⟨left_edge_mem_triDomain hchi0_mem, hy⟩)]
      have h2_eq : (∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
          (dExt (chiExt (p, s), zetaExt (p, s)) * GnExt (chiExt (p, s), zetaExt (p, s)) +
          ∫ y in (0 : ℝ)..1,
            eExt ((chiExt (p, s), zetaExt (p, s)), picardUnitProj y) *
              FnExt ((chiExt (p, s), zetaExt (p, s)), picardUnitProj y))) =
          ∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
            (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
              (picardIter lam mu a d e f g B n).2
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) +
            ∫ y in (0 : ℝ)..1,
              e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
                (picardIter lam mu a d e f g B n).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (charTimeF_nonneg hmu_cont hmu_pos hp)] at hs
        have hpair := charCurve_pair_mem_triDomain hmu_cont hmu_pos hp hs
        rw [hchiExt_eq ⟨hp, trivial⟩, hzetaExt_eq ⟨hp, trivial⟩]
        dsimp only
        rw [hdExt_eq hpair, hGnExt_eq hpair]
        dsimp only
        congr 1
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le zero_le_one] at hy
        rw [picardUnitProj_of_mem hy,
          heExt_eq (show ((charCurveChi mu p.1 p.2 s, charCurveZeta mu p.1 p.2 s), y) ∈
            triDomain ×ˢ unitIcc from ⟨hpair, hy⟩),
          hFnExt_eq (show ((charCurveChi mu p.1 p.2 s, charCurveZeta mu p.1 p.2 s), y) ∈
            triDomain ×ˢ unitIcc from ⟨hpair, hy⟩)]
      rw [h1_eq, h2_eq]
    exact ⟨hF_next_cont, hG_next_cont⟩

end Papers.arxiv_2307_13195
