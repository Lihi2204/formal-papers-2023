module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.PrandtlMeyerWave
public import Papers.arxiv_2312_17408.ShockAndSonicBlowup

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Global Prandtl–Meyer Wave Potential and Eikonal Function

Constructs the globally $C^3$ left simple-wave velocity potential `pmWavePhi η M` solving
`\eqref{eq:phi}` on `Set.univ ×ˢ I` for `monatomicBernoulliEOS`, together with its exact $C^2$
eikonal function `pmWaveEikonal η M` solving `eikonalResidual ... = 0`, `0 < partialY u`,
`u (x, 0) = 1 - x`, and `0 < invFoliationDensity ...` together with the explicit null frame
`(L_vec, LBarCheck_vec)`.

## Main declarations

- `Papers.arxiv_2312_17408.wL`, `lamL`, `xiL`, `psiL`, `pmGL`, `pmWavePhi`,
  `contDiffOn_pmWavePhi`, `partialX_pmWavePhi`, `partialY_pmWavePhi`,
  `steadyPotentialOp_pmWavePhi_eq_zero`, `partial_comp_wL_xiL`.
- `Papers.arxiv_2312_17408.gapL`, `intFactorA`, `eikonalMapF`, `eikonalJ`, `pmWaveEikonal`,
  `pmWaveEikonal_zero`, `contDiffOn_pmWaveEikonal`, `partialX_pmWaveEikonal`,
  `partialY_pmWaveEikonal`, `eikonalResidual_pmWaveEikonal_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Set Filter Topology MeasureTheory

/-! ### 1. Left Simple-Wave Potential Construction -/

/-- Parameter profile $w_L(\xi) = 1 - \eta\,\mathrm{bumpM}(M, \xi)$ along the left wave. -/
def wL (η M ξ : ℝ) : ℝ := 1 - η * bumpM M ξ
/-- Characteristic speed $\lambda_L(\xi) = \lambda_-(w_L(\xi))$ along the left wave. -/
def lamL (η M ξ : ℝ) : ℝ := pmLambdaMinus (wL η M ξ)
/-- Implicit left characteristic coordinate $\xi_L(x, y) = \mathrm{charInv}\,\lambda_L\,x\,y$. -/
def xiL (η M : ℝ) (p : ℝ × ℝ) : ℝ := charInv (lamL η M) p.1 p.2
/-- Antiderivative $\psi_L(\xi) = \int_0^\xi u_2(w_L(s))\,ds$ along the left wave. -/
def psiL (η M ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ξ, pmU2 (wL η M s)
/-- Characteristic correction $G_L(\xi) = u_1(w_L(\xi)) + \lambda_L(\xi)\,u_2(w_L(\xi))$. -/
def pmGL (η M ξ : ℝ) : ℝ := pmU1 (wL η M ξ) + lamL η M ξ * pmU2 (wL η M ξ)
/-- Exact $C^3$ left simple-wave velocity potential
$\varphi(x, y) = \psi_L(\xi_L(x, y)) + y\,G_L(\xi_L(x, y))$. -/
def pmWavePhi (η M : ℝ) (p : ℝ × ℝ) : ℝ := psiL η M (xiL η M p) + p.2 * pmGL η M (xiL η M p)

theorem wL_def (η M ξ : ℝ) : wL η M ξ = 1 - η * bumpM M ξ := by rfl
theorem lamL_def (η M ξ : ℝ) : lamL η M ξ = pmLambdaMinus (wL η M ξ) := by rfl
theorem xiL_def (η M : ℝ) (p : ℝ × ℝ) : xiL η M p = charInv (lamL η M) p.1 p.2 := by rfl
theorem psiL_def (η M ξ : ℝ) : psiL η M ξ = ∫ s in (0 : ℝ)..ξ, pmU2 (wL η M s) := by rfl
theorem pmGL_def (η M ξ : ℝ) :
    pmGL η M ξ = pmU1 (wL η M ξ) + lamL η M ξ * pmU2 (wL η M ξ) := by rfl
theorem pmWavePhi_def (η M : ℝ) (p : ℝ × ℝ) :
    pmWavePhi η M p = psiL η M (xiL η M p) + p.2 * pmGL η M (xiL η M p) := by rfl

private lemma euler2x2CharPoly_eq (c u₁ u₂ lam : ℝ) :
    euler2x2CharPoly c u₁ u₂ lam =
      lam ^ 2 + (2 * u₁ * u₂ / (c ^ 2 - u₁ ^ 2)) * lam + (c ^ 2 - u₂ ^ 2) / (c ^ 2 - u₁ ^ 2) :=
  rfl
private lemma eikonalResidual_eq (gInv : Matrix (Fin 2) (Fin 2) ℝ) (uy ux : ℝ) :
    eikonalResidual gInv uy ux =
      gInv 0 0 * uy ^ 2 + (gInv 0 1 + gInv 1 0) * uy * ux + gInv 1 1 * ux ^ 2 := rfl
private lemma invFoliationDensity_eq (gInv : Matrix (Fin 2) (Fin 2) ℝ) (uy ux : ℝ) :
    invFoliationDensity gInv uy ux = -(1 / (gInv 0 0 * uy + gInv 0 1 * ux)) := rfl

/-- Along the left wave, `wL η M ξ` lies in `[1 / 2, 1]` whenever `0 ≤ η ≤ 1 / 2` and `1 ≤ M`. -/
theorem wL_mem_Icc {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (ξ : ℝ) :
    wL η M ξ ∈ Icc (1 / 2) 1 := by
  have hb := bumpM_mem_Icc hM ξ; rw [wL_def]; exact ⟨by nlinarith [hb.2], by nlinarith [hb.1]⟩

/-- Open-interval containment `wL η M ξ ∈ (1 / 4, 3 / 2)` for `0 ≤ η ≤ 1 / 2` and `1 ≤ M`. -/
theorem wL_mem_Ioo {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (ξ : ℝ) :
    wL η M ξ ∈ Ioo (1 / 4) (3 / 2) := by
  have hw := wL_mem_Icc hη0 hη1 hM ξ; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

private lemma pmDenom_pos {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) : 0 < 28 + 4 * w - 7 * w ^ 2 := by
  nlinarith [hw.1, hw.2]

private lemma contDiff_of_hasDerivAt_succ {f f' : ℝ → ℝ} {n : ℕ}
    (h : ∀ s, HasDerivAt f (f' s) s) (hf' : ContDiff ℝ n f') : ContDiff ℝ (n + 1 : ℕ) f := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨fun s ↦ (h s).differentiableAt, by simp,
    by rwa [show deriv f = f' from funext fun s ↦ (h s).deriv]⟩
private lemma contDiff_deriv_of_contDiff_succ {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (deriv f) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hf; exact hf.2.2
private lemma hasDerivAt_integral_right_cont {g : ℝ → ℝ} (hg : Continuous g) (ξ : ℝ) :
    HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..z, g s) (g ξ) ξ :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 ξ)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private lemma contDiff_wL {η M : ℝ} (hM : 1 ≤ M) : ContDiff ℝ 3 (wL η M) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_bumpM hM))
private lemma hasDerivAt_wL {η M : ℝ} (hM : 1 ≤ M) (ξ : ℝ) :
    HasDerivAt (wL η M) (-η * deriv (bumpM M) ξ) ξ :=
  ((hasDerivAt_const ξ (1 : ℝ)).sub (((contDiff_bumpM hM).differentiable
    (by norm_num) ξ).hasDerivAt.const_mul η)).congr_deriv (by ring)
private lemma contDiff_pmU2_wL {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) :
    ContDiff ℝ 3 (fun s ↦ pmU2 (wL η M s)) :=
  contDiffOn_univ.mp (contDiffOn_pmU2.comp (contDiff_wL hM).contDiffOn
    fun s _ ↦ wL_mem_Ioo hη0 hη1 hM s)
private lemma contDiff_lamL {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) :
    ContDiff ℝ 3 (lamL η M) :=
  contDiffOn_univ.mp (contDiffOn_pmLambdaMinus.comp (contDiff_wL hM).contDiffOn
    fun s _ ↦ wL_mem_Ioo hη0 hη1 hM s)
private lemma hasDerivAt_lamL {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (ξ : ℝ) :
    HasDerivAt (lamL η M) (pmLambdaMinusDeriv (wL η M ξ) * (-η * deriv (bumpM M) ξ)) ξ :=
  (hasDerivAt_pmLambdaMinus (pmDenom_pos (wL_mem_Icc hη0 hη1 hM ξ)).ne').comp ξ
    (hasDerivAt_wL hM ξ)
private lemma hasDerivAt_psiL {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (ξ : ℝ) :
    HasDerivAt (psiL η M) (pmU2 (wL η M ξ)) ξ :=
  hasDerivAt_integral_right_cont (contDiff_pmU2_wL hη0 hη1 hM).continuous ξ
private lemma hasDerivAt_pmGL {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (ξ : ℝ) :
    HasDerivAt (pmGL η M) (deriv (lamL η M) ξ * pmU2 (wL η M ξ)) ξ := by
  have h1 := (hasDerivAt_pmU1 (wL η M ξ)).comp ξ (hasDerivAt_wL hM ξ)
  have h2 := (hasDerivAt_pmU2 (wL η M ξ)).comp ξ (hasDerivAt_wL hM ξ)
  have hl := hasDerivAt_lamL hη0 hη1 hM ξ
  have hrel := pmU1Deriv_eq_neg_lambdaMinus_mul_pmU2Deriv
    (pmDenom_pos (wL_mem_Icc hη0 hη1 hM ξ)).ne'
  refine (h1.add (hl.mul h2)).congr_deriv ?_
  dsimp only [Function.comp_def]; rw [hl.deriv, lamL_def, hrel]; ring

private lemma deriv_bumpM_zero_of_open {M : ℝ} (hM : 1 ≤ M) {S : Set ℝ} (hS : IsOpen S)
    (h0 : ∀ z ∈ S, bumpM M z = 0) {s : ℝ} (hs : s ∈ closure S) : deriv (bumpM M) s = 0 :=
  (isClosed_eq (contDiff_deriv_of_contDiff_succ (n := 2) (contDiff_bumpM hM)).continuous
    continuous_const).closure_subset_iff.mpr (fun t ht ↦ by
      have hev : bumpM M =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (hS.mem_nhds ht) h0
      change deriv (bumpM M) t = 0
      rw [hev.deriv_eq, deriv_const]) hs

/-- Derivative of `bumpM M` vanishes on `[0, ∞)`. -/
theorem deriv_bumpM_eq_zero_of_nonneg {M : ℝ} (hM : 1 ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    deriv (bumpM M) s = 0 :=
  deriv_bumpM_zero_of_open hM isOpen_Ioi (fun _ hz ↦ bumpM_eq_zero_of_nonneg hM hz.le)
    (by rw [closure_Ioi]; exact hs)

private lemma deriv_bumpM_eq_zero_of_le {M : ℝ} (hM : 1 ≤ M) {s : ℝ} (hs : s ≤ -M - 1) :
    deriv (bumpM M) s = 0 :=
  deriv_bumpM_zero_of_open hM isOpen_Iio (fun _ hz ↦ bumpM_eq_zero_of_le hM hz.le)
    (by rw [closure_Iio]; exact hs)

/-- Two-sided derivative bounds `-(35 * η / (8 * M)) ≤ deriv (lamL η M) ξ ≤ 35 * η / 8`. -/
theorem deriv_lamL_bounds {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (ξ : ℝ) :
    -(35 * η / (8 * M)) ≤ deriv (lamL η M) ξ ∧ deriv (lamL η M) ξ ≤ 35 * η / 8 := by
  rw [(hasDerivAt_lamL hη0 hη1 hM ξ).deriv]
  have hpl := pmLambdaMinusDeriv_bounds (wL_mem_Icc hη0 hη1 hM ξ)
  have hdb := deriv_bumpM_bounds hM ξ
  have h1 : 0 ≤ -pmLambdaMinusDeriv (wL η M ξ) * η := mul_nonneg (by linarith [hpl.2]) hη0
  have h2 : -pmLambdaMinusDeriv (wL η M ξ) * η ≤ 2 * η :=
    mul_le_mul_of_nonneg_right (by linarith [hpl.1]) hη0
  rw [show pmLambdaMinusDeriv (wL η M ξ) * (-η * deriv (bumpM M) ξ) =
      (-pmLambdaMinusDeriv (wL η M ξ) * η) * deriv (bumpM M) ξ by ring]
  by_cases hb : 0 ≤ deriv (bumpM M) ξ
  · exact ⟨by linarith [mul_nonneg h1 hb, show 0 ≤ 35 * η / (8 * M) by positivity],
      by nlinarith [hdb.2]⟩
  · push Not at hb
    have hm := mul_le_mul h2 (by linarith [hdb.1] : -deriv (bumpM M) ξ ≤ 35 / (16 * M))
      (by linarith) (by positivity)
    exact ⟨by linarith [show (2 * η) * (35 / (16 * M)) = 35 * η / (8 * M) by ring],
      by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hb.le, show 0 ≤ 35 * η / 8 by positivity]⟩

private lemma hasDerivAt_xiL_x {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) {x y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun t ↦ xiL η M (t, y)) (1 / (1 + y * deriv (lamL η M) (xiL η M (x, y)))) x := by
  have hcd := (contDiffOn_charInv hI (contDiff_lamL hη0 hη1 hM) hc hjac).contDiffAt
    ((isOpen_univ.prod hI).mem_nhds (show (x, y) ∈ univ ×ˢ I from ⟨mem_univ _, hy⟩))
  have hd := hasDerivAt_partialX_of_differentiableAt (hcd.differentiableAt (by norm_num))
  rw [partialX_charInv hI (contDiff_lamL hη0 hη1 hM) hc hjac hy] at hd
  convert hd using 1 <;> simp only [xiL_def]

private lemma hasDerivAt_xiL_y {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) {x y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun s ↦ xiL η M (x, s))
      (-lamL η M (xiL η M (x, y)) / (1 + y * deriv (lamL η M) (xiL η M (x, y)))) y := by
  have hcd := (contDiffOn_charInv hI (contDiff_lamL hη0 hη1 hM) hc hjac).contDiffAt
    ((isOpen_univ.prod hI).mem_nhds (show (x, y) ∈ univ ×ˢ I from ⟨mem_univ _, hy⟩))
  have hd := hasDerivAt_partialY_of_differentiableAt (hcd.differentiableAt (by norm_num))
  rw [partialY_charInv hI (contDiff_lamL hη0 hη1 hM) hc hjac hy] at hd
  convert hd using 1 <;> simp only [xiL_def]

/-- On any open strip `Set.univ ×ˢ I` satisfying `1 + y * deriv (lamL η M) ξ ≥ c > 0`,
`pmWavePhi η M` is `ContDiffOn ℝ 3`. -/
theorem contDiffOn_pmWavePhi {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) :
    ContDiffOn ℝ 3 (pmWavePhi η M) (Set.univ ×ˢ I) := by
  have hxi := contDiffOn_charInv hI (contDiff_lamL hη0 hη1 hM) hc hjac
  have hpsi : ContDiff ℝ 3 (psiL η M) :=
    (contDiff_of_hasDerivAt_succ (n := 3) (hasDerivAt_psiL hη0 hη1 hM)
      (contDiff_pmU2_wL hη0 hη1 hM)).of_le (by norm_num)
  have hU1 : ContDiff ℝ 3 (fun s ↦ pmU1 (wL η M s)) :=
    contDiffOn_univ.mp (contDiffOn_pmU1.comp (contDiff_wL hM).contDiffOn
      fun s _ ↦ wL_mem_Ioo hη0 hη1 hM s)
  have hGL : ContDiff ℝ 3 (pmGL η M) :=
    hU1.add ((contDiff_lamL hη0 hη1 hM).mul (contDiff_pmU2_wL hη0 hη1 hM))
  exact ((hpsi.contDiffOn.comp hxi (fun _ _ ↦ mem_univ _)).add
    (contDiffOn_snd.mul (hGL.contDiffOn.comp hxi (fun _ _ ↦ mem_univ _)))).congr
      fun p _ ↦ pmWavePhi_def η M p

/-- Exact $x$-partial derivative $\partial_x \varphi = u_2(w_L(\xi_L))$ of `pmWavePhi`. -/
theorem partialX_pmWavePhi {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ)
    {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    partialX (pmWavePhi η M) p = pmU2 (wL η M (xiL η M p)) := by
  have hxi := hasDerivAt_xiL_x hI hη0 hη1 hM hc hjac (x := p.1) hp
  have hd : HasDerivAt (fun t ↦ pmWavePhi η M (t, p.2)) (pmU2 (wL η M (xiL η M p))) p.1 := by
    refine (((hasDerivAt_psiL hη0 hη1 hM (xiL η M p)).comp p.1 hxi).add
      (((hasDerivAt_pmGL hη0 hη1 hM (xiL η M p)).comp p.1 hxi).const_mul p.2)).congr_deriv ?_
    field_simp [(lt_of_lt_of_le hc (hjac p.2 hp (xiL η M p))).ne']
  rw [partialX_def]; exact hd.deriv

/-- Exact $y$-partial derivative $\partial_y \varphi = u_1(w_L(\xi_L))$ of `pmWavePhi`. -/
theorem partialY_pmWavePhi {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ)
    {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    partialY (pmWavePhi η M) p = pmU1 (wL η M (xiL η M p)) := by
  have hxi := hasDerivAt_xiL_y hI hη0 hη1 hM hc hjac (x := p.1) hp
  have hd : HasDerivAt (fun s ↦ pmWavePhi η M (p.1, s)) (pmU1 (wL η M (xiL η M p))) p.2 := by
    refine (((hasDerivAt_psiL hη0 hη1 hM (xiL η M p)).comp p.2 hxi).add
      ((hasDerivAt_id p.2).mul ((hasDerivAt_pmGL hη0 hη1 hM (xiL η M p)).comp p.2
        hxi))).congr_deriv ?_
    dsimp only [Function.comp_def, id_eq]; rw [← xiL_def, pmGL_def]
    field_simp [(lt_of_lt_of_le hc (hjac p.2 hp (xiL η M p))).ne']; ring
  rw [partialY_def]; exact hd.deriv

/-- Chain rule for partial derivatives of `f q = h (wL η M (xiL η M q))` on `Set.univ ×ˢ I`. -/
theorem partial_comp_wL_xiL {η M c : ℝ} {I : Set ℝ} {f : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {h' : ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ)
    {p : ℝ × ℝ} (hp : p.2 ∈ I) (hf : ∀ q : ℝ × ℝ, q.2 ∈ I → f q = h (wL η M (xiL η M q)))
    (hh : HasDerivAt h h' (wL η M (xiL η M p))) :
    partialX f p = h' * (-η * deriv (bumpM M) (xiL η M p)) *
        (1 / (1 + p.2 * deriv (lamL η M) (xiL η M p))) ∧
    partialY f p = h' * (-η * deriv (bumpM M) (xiL η M p)) *
        (-lamL η M (xiL η M p) / (1 + p.2 * deriv (lamL η M) (xiL η M p))) := by
  set ξ := xiL η M p
  have hdx := (hh.comp p.1 ((hasDerivAt_wL hM ξ).comp p.1
    (hasDerivAt_xiL_x hI hη0 hη1 hM hc hjac (x := p.1) hp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ hf (t, p.2) hp)
  have hdy := (hh.comp p.2 ((hasDerivAt_wL hM ξ).comp p.2
    (hasDerivAt_xiL_y hI hη0 hη1 hM hc hjac (x := p.1) hp))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hp) fun s hs ↦ hf (p.1, s) hs)
  rw [partialX_def, partialY_def]; exact ⟨hdx.deriv.trans (by ring), hdy.deriv.trans (by ring)⟩

/-- Exact satisfaction of the steady 2D quasilinear potential Euler PDE `\eqref{eq:phi}` by
`pmWavePhi η M` on `Set.univ ×ˢ I`. -/
theorem steadyPotentialOp_pmWavePhi_eq_zero {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ)
    {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    steadyPotentialOp monatomicBernoulliEOS (pmWavePhi η M) p = 0 := by
  set ξ := xiL η M p; set w := wL η M ξ; have hw := wL_mem_Icc hη0 hη1 hM ξ
  have hJ := (lt_of_lt_of_le hc (hjac p.2 hp ξ)).ne'
  have hx_eq := partialX_pmWavePhi hI hη0 hη1 hM hc hjac hp
  have hy_eq := partialY_pmWavePhi hI hη0 hη1 hM hc hjac hp
  have hrel := pmU1Deriv_eq_neg_lambdaMinus_mul_pmU2Deriv (pmDenom_pos hw).ne'
  obtain ⟨hxx, _⟩ := partial_comp_wL_xiL hI hη0 hη1 hM hc hjac hp
    (fun _ hq ↦ partialX_pmWavePhi hI hη0 hη1 hM hc hjac hq) (hasDerivAt_pmU2 w)
  obtain ⟨hxy, hyy⟩ := partial_comp_wL_xiL hI hη0 hη1 hM hc hjac hp
    (fun _ hq ↦ partialY_pmWavePhi hI hη0 hη1 hM hc hjac hq) (hasDerivAt_pmU1 w)
  set S := pmU2Deriv w * (-η * deriv (bumpM M) ξ) * (1 / (1 + p.2 * deriv (lamL η M) ξ))
  have hxy' : partialXY (pmWavePhi η M) p = -pmLambdaMinus w * S := by
    rw [partialXY_def, hxy, hrel]; ring
  have hyy' : partialYY (pmWavePhi η M) p = pmLambdaMinus w ^ 2 * S := by
    rw [partialYY_def, hyy, hrel, lamL_def]; field_simp [hJ]; ring
  have hspd : potentialSpeed (pmWavePhi η M) p = flowSpeed (pmU1 w) (pmU2 w) := by
    rw [potentialSpeed_def, hx_eq, hy_eq, flowSpeed_def, flowSpeed_def, add_comm]
  set c2 : ℝ := 4 / (4 + w ^ 2)
  have hc2 : monatomicBernoulliEOS.soundSpeed (potentialSpeed (pmWavePhi η M) p) ^ 2 = c2 := by
    rw [hspd]; exact pmSoundSpeed_sq hw
  have hc2_ne : c2 ≠ 0 := by dsimp only [c2]; positivity
  have hd1 : c2 - pmU1 w ^ 2 ≠ 0 := (pmSoundSpeed_sq_sub_pmU1_sq_pos hw).ne'
  have hchar := pm_euler2x2CharPoly_eq_zero hw
  rw [euler2x2CharPoly_eq, pmSoundSpeed_sq hw] at hchar
  rw [steadyPotentialOp_def, hx_eq, hy_eq, partialXX_def, hxx, hxy', hyy', hc2]
  have hid : (1 - pmU2 w ^ 2 / c2) * S - 2 * pmU2 w * pmU1 w / c2 * (-pmLambdaMinus w * S) +
      (1 - pmU1 w ^ 2 / c2) * (pmLambdaMinus w ^ 2 * S) = ((c2 - pmU1 w ^ 2) / c2) *
        (pmLambdaMinus w ^ 2 + 2 * pmU1 w * pmU2 w / (c2 - pmU1 w ^ 2) * pmLambdaMinus w +
          (c2 - pmU2 w ^ 2) / (c2 - pmU1 w ^ 2)) * S := by field_simp [hc2_ne, hd1]; ring
  rw [hid, hchar, mul_zero, zero_mul]

/-! ### 2. Exact Global Eikonal Function and Null Frame -/

/-- Hyperbolicity eigenvalue gap $\lambda_+(w_L(s)) - \lambda_-(w_L(s))$ along the left wave. -/
def gapL (η M s : ℝ) : ℝ := pmLambdaPlus (wL η M s) - pmLambdaMinus (wL η M s)
/-- Integrating factor $A(\xi) = \exp\bigl(-\int_0^\xi \frac{\lambda_L'(s)}{g_L(s)}\,ds\bigr)$.
-/
def intFactorA (η M ξ : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..ξ, deriv (lamL η M) s / gapL η M s)
/-- Strict diffeomorphism $F(\xi) = \int_0^\xi \frac{A(s)}{g_L(s)}\,ds$. -/
def eikonalMapF (η M ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ξ, intFactorA η M s / gapL η M s
/-- Characteristic eikonal invariant $J(x, y) = F(\xi_L(x, y)) - A(\xi_L(x, y))\,y$. -/
def eikonalJ (η M : ℝ) (p : ℝ × ℝ) : ℝ :=
  eikonalMapF η M (xiL η M p) - intFactorA η M (xiL η M p) * p.2
/-- Exact global $C^2$ eikonal function solving `eikonalResidual = 0`, `0 < partialY u`, and
`u (x, 0) = 1 - x`. -/
def pmWaveEikonal (η M : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - Function.invFun (eikonalMapF η M) (eikonalJ η M p)

theorem gapL_def (η M s : ℝ) :
    gapL η M s = pmLambdaPlus (wL η M s) - pmLambdaMinus (wL η M s) := by rfl
theorem intFactorA_def (η M ξ : ℝ) :
    intFactorA η M ξ = Real.exp (-∫ s in (0 : ℝ)..ξ, deriv (lamL η M) s / gapL η M s) := by rfl
theorem eikonalMapF_def (η M ξ : ℝ) :
    eikonalMapF η M ξ = ∫ s in (0 : ℝ)..ξ, intFactorA η M s / gapL η M s := by rfl
theorem eikonalJ_def (η M : ℝ) (p : ℝ × ℝ) :
    eikonalJ η M p = eikonalMapF η M (xiL η M p) - intFactorA η M (xiL η M p) * p.2 := by rfl
theorem pmWaveEikonal_def (η M : ℝ) (p : ℝ × ℝ) :
    pmWaveEikonal η M p = 1 - Function.invFun (eikonalMapF η M) (eikonalJ η M p) := by rfl

/-- Uniform bounds `1 ≤ gapL η M s ≤ 4` for `0 ≤ η ≤ 1 / 2` and `1 ≤ M`. -/
theorem gapL_bounds {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (s : ℝ) :
    1 ≤ gapL η M s ∧ gapL η M s ≤ 4 := by
  have h := pmLambdaPlus_pos_and_gap (wL_mem_Icc hη0 hη1 hM s)
  rw [gapL_def]; exact ⟨h.2.2.2.2, by linarith [h.2.1, h.2.2.1]⟩

private lemma contDiff_gapL {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) :
    ContDiff ℝ 3 (gapL η M) :=
  (contDiffOn_univ.mp (contDiffOn_pmLambdaPlus.comp (contDiff_wL hM).contDiffOn
    fun s _ ↦ wL_mem_Ioo hη0 hη1 hM s)).sub (contDiff_lamL hη0 hη1 hM)
private lemma contDiff_integrandA {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) :
    ContDiff ℝ 2 (fun s ↦ deriv (lamL η M) s / gapL η M s) :=
  (contDiff_deriv_of_contDiff_succ (n := 2) (contDiff_lamL hη0 hη1 hM)).div
    ((contDiff_gapL hη0 hη1 hM).of_le (by norm_num))
    fun s ↦ by linarith [(gapL_bounds hη0 hη1 hM s).1]
private lemma contDiff_intFactorA {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) :
    ContDiff ℝ 3 (intFactorA η M) :=
  (Real.contDiff_exp (n := 3)).comp (contDiff_of_hasDerivAt_succ (n := 2)
    (hasDerivAt_integral_right_cont (contDiff_integrandA hη0 hη1 hM).continuous)
    (contDiff_integrandA hη0 hη1 hM)).neg
private lemma hasDerivAt_intFactorA {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (ξ : ℝ) :
    HasDerivAt (intFactorA η M) (-intFactorA η M ξ * (deriv (lamL η M) ξ / gapL η M ξ)) ξ := by
  refine (hasDerivAt_integral_right_cont
    (contDiff_integrandA hη0 hη1 hM).continuous ξ).neg.exp.congr_deriv ?_
  change Real.exp (-∫ s in (0 : ℝ)..ξ, deriv (lamL η M) s / gapL η M s) *
    -(deriv (lamL η M) ξ / gapL η M ξ) = _
  rw [← intFactorA_def]; ring

/-- Strict positivity `0 < intFactorA η M ξ` of the integrating factor. -/
theorem intFactorA_pos (η M ξ : ℝ) : 0 < intFactorA η M ξ := by
  rw [intFactorA_def]; exact Real.exp_pos _

private lemma intFactorA_ge {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (ξ : ℝ) :
    Real.exp (-4 * (M + 1)) ≤ intFactorA η M ξ := by
  rw [intFactorA_def]; apply Real.exp_le_exp.mpr
  rw [show -4 * (M + 1) = -(4 * (M + 1)) by ring, neg_le_neg_iff]
  set f : ℝ → ℝ := fun s ↦ deriv (lamL η M) s / gapL η M s
  have hcont := (contDiff_integrandA hη0 hη1 hM).continuous
  have hf_bd : ∀ s, |f s| ≤ 4 := fun s ↦ by
    have hdl := deriv_lamL_bounds hη0 hη1 hM s; have hgb := gapL_bounds hη0 hη1 hM s
    have : 35 * η / (8 * M) ≤ 35 * (1 / 2) / (8 * 1) := by gcongr
    dsimp only [f]; rw [abs_div, abs_of_pos (by linarith [hgb.1] : 0 < gapL η M s)]
    exact (div_le_self (abs_nonneg _) hgb.1).trans
      (abs_le.mpr ⟨by linarith [hdl.1], by linarith [hdl.2]⟩)
  have hint : ∀ a b, a ≤ b → |∫ s in a..b, f s| ≤ 4 * (b - a) := fun a b hab ↦
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b).abs
        intervalIntegrable_const fun s _ ↦ hf_bd s).trans (by simp [mul_comm]))
  have hzero : ∀ a b, (∀ s ∈ uIcc a b, deriv (bumpM M) s = 0) → ∫ s in a..b, f s = 0 :=
    fun a b hs ↦ (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s h ↦ by
      dsimp only [f]
      rw [(hasDerivAt_lamL hη0 hη1 hM s).deriv, hs s h, mul_zero, mul_zero, zero_div]).trans
      intervalIntegral.integral_zero
  by_cases h0 : 0 ≤ ξ
  · rw [hzero 0 ξ (fun s hs ↦ deriv_bumpM_eq_zero_of_nonneg hM (uIcc_of_le h0 ▸ hs).1)]; positivity
  · push Not at h0
    by_cases hm : -M - 1 ≤ ξ
    · rw [intervalIntegral.integral_symm]; linarith [neg_le_abs (∫ s in ξ..0, f s), hint ξ 0 h0.le]
    · push Not at hm
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 (-M - 1)) (hcont.intervalIntegrable (-M - 1) ξ),
        hzero (-M - 1) ξ (fun s hs ↦ deriv_bumpM_eq_zero_of_le hM (uIcc_of_ge hm.le ▸ hs).2),
        add_zero, intervalIntegral.integral_symm]
      linarith [neg_le_abs (∫ s in (-M - 1)..0, f s), hint (-M - 1) 0 (by linarith)]

private lemma hasDerivAt_eikonalMapF {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (ξ : ℝ) : HasDerivAt (eikonalMapF η M) (intFactorA η M ξ / gapL η M ξ) ξ :=
  hasDerivAt_integral_right_cont (((contDiff_intFactorA hη0 hη1 hM).div (contDiff_gapL hη0 hη1 hM)
    fun s ↦ by linarith [(gapL_bounds hη0 hη1 hM s).1]).continuous) ξ
private lemma contDiff_eikonalMapF {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) :
    ContDiff ℝ 3 (eikonalMapF η M) :=
  (contDiff_of_hasDerivAt_succ (n := 3) (hasDerivAt_eikonalMapF hη0 hη1 hM)
    ((contDiff_intFactorA hη0 hη1 hM).div (contDiff_gapL hη0 hη1 hM)
      fun s ↦ by linarith [(gapL_bounds hη0 hη1 hM s).1])).of_le (by norm_num)

/-- Global bijectivity of `eikonalMapF η M : ℝ → ℝ` for `0 ≤ η ≤ 1 / 2` and `1 ≤ M`. -/
theorem eikonalMapF_bijective {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) :
    Function.Bijective (eikonalMapF η M) := by
  set F := eikonalMapF η M; set c₀ := Real.exp (-4 * (M + 1)) / 4
  have hc₀ : 0 < c₀ := by positivity
  have hge : ∀ s, c₀ ≤ intFactorA η M s / gapL η M s := fun s ↦
    div_le_div₀ (intFactorA_pos η M s).le (intFactorA_ge hη0 hη1 hM s)
      (by linarith [(gapL_bounds hη0 hη1 hM s).1]) (gapL_bounds hη0 hη1 hM s).2
  have hcont := (contDiff_eikonalMapF hη0 hη1 hM).continuous
  have hmv : ∀ a b, a < b → c₀ * (b - a) ≤ F b - F a := fun a b hab ↦ by
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope F _ hab hcont.continuousOn
      fun t _ ↦ hasDerivAt_eikonalMapF hη0 hη1 hM t
    rw [(div_eq_iff (sub_pos.mpr hab).ne').mp hξ.symm]
    exact mul_le_mul_of_nonneg_right (hge ξ) (sub_pos.mpr hab).le
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · rcases lt_trichotomy a b with hlt | heq | hgt
    · linarith [hmv a b hlt, mul_pos hc₀ (sub_pos.mpr hlt)]
    · exact heq
    · linarith [hmv b a hgt, mul_pos hc₀ (sub_pos.mpr hgt)]
  · set b := max 0 ((x - F 0) / c₀) + 1; set a := min 0 ((x - F 0) / c₀) - 1
    have hFb : x ≤ F b := by
      have h2 := mul_le_mul_of_nonneg_left
        (by linarith [le_max_right (0 : ℝ) ((x - F 0) / c₀)] : (x - F 0) / c₀ ≤ b) hc₀.le
      rw [mul_div_cancel₀ _ hc₀.ne'] at h2; linarith [hmv 0 b (by positivity)]
    have hFa : F a ≤ x := by
      have h2 := mul_le_mul_of_nonneg_left
        (by linarith [min_le_right (0 : ℝ) ((x - F 0) / c₀)] : a ≤ (x - F 0) / c₀) hc₀.le
      rw [mul_div_cancel₀ _ hc₀.ne'] at h2
      linarith [hmv a 0 (by linarith [min_le_left (0 : ℝ) ((x - F 0) / c₀)])]
    obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc
      (by linarith [min_le_left (0 : ℝ) ((x - F 0) / c₀),
        le_max_left (0 : ℝ) ((x - F 0) / c₀)] : a ≤ b) hcont.continuousOn ⟨hFa, hFb⟩
    exact ⟨ξ, hξ⟩

private def mulLinearEquiv (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun v := a * v; invFun w := w / a; map_add' _ _ := by ring
  map_smul' _ _ := by dsimp; ring
  left_inv _ := by dsimp; field_simp [ha]
  right_inv _ := by dsimp; field_simp [ha]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma contDiff_invFun_eikonalMapF {η M : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) :
    ContDiff ℝ 3 (Function.invFun (eikonalMapF η M)) := by
  rw [contDiff_iff_contDiffAt]; intro r₀
  set F := eikonalMapF η M; set invF := Function.invFun F
  have hbij := eikonalMapF_bijective hη0 hη1 hM; set s₀ := invF r₀
  have hFs₀ : F s₀ = r₀ := Function.invFun_eq (hbij.2 r₀)
  have hF_cd : ContDiffAt ℝ 3 F s₀ := (contDiff_eikonalMapF hη0 hη1 hM).contDiffAt
  set L := mulLinearEquiv (intFactorA η M s₀ / gapL η M s₀)
    (div_pos (intFactorA_pos η M s₀) (by linarith [(gapL_bounds hη0 hη1 hM s₀).1])).ne'
  have hF_fd : HasFDerivAt F (L : ℝ →L[ℝ] ℝ) s₀ := by
    convert (hasDerivAt_eikonalMapF hη0 hη1 hM s₀).hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro v; simp [L, mulLinearEquiv, mul_comm]
  have hs := hF_cd.hasStrictFDerivAt hF_fd (by norm_num)
  have h_eq : hF_cd.localInverse hF_fd (by norm_num) =ᶠ[𝓝 r₀] invF := by
    filter_upwards [hFs₀ ▸ hs.eventually_right_inverse] with r hr
    exact hbij.1 (hr.trans (Function.invFun_eq (hbij.2 r)).symm)
  exact (hFs₀ ▸ hF_cd.to_localInverse hF_fd (by norm_num)).congr_of_eventuallyEq h_eq.symm

private lemma hasDerivAt_invFun_eikonalMapF {η M : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (r : ℝ) :
    HasDerivAt (Function.invFun (eikonalMapF η M))
      (gapL η M (Function.invFun (eikonalMapF η M) r) /
        intFactorA η M (Function.invFun (eikonalMapF η M) r)) r := by
  have hbij := eikonalMapF_bijective hη0 hη1 hM
  have hne : intFactorA η M (Function.invFun (eikonalMapF η M) r) /
      gapL η M (Function.invFun (eikonalMapF η M) r) ≠ 0 :=
    (div_pos (intFactorA_pos η M _)
      (by linarith [(gapL_bounds hη0 hη1 hM (Function.invFun (eikonalMapF η M) r)).1])).ne'
  exact ((hasDerivAt_eikonalMapF hη0 hη1 hM _).of_local_left_inverse
    (contDiff_invFun_eikonalMapF hη0 hη1 hM).continuous.continuousAt hne
    (Filter.Eventually.of_forall fun y ↦ Function.invFun_eq (hbij.2 y))).congr_deriv
      (by rw [inv_div])

/-- At $y = 0$, the exact eikonal function reduces to $u(x, 0) = 1 - x$. -/
theorem pmWaveEikonal_zero {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (x : ℝ) :
    pmWaveEikonal η M (x, 0) = 1 - x := by
  rw [pmWaveEikonal_def, eikonalJ_def, xiL_def, charInv_zero, mul_zero, sub_zero,
    Function.leftInverse_invFun (eikonalMapF_bijective hη0 hη1 hM).1 x]

/-- Regularity `ContDiffOn ℝ 2` of `pmWaveEikonal η M` on `Set.univ ×ˢ I`. -/
theorem contDiffOn_pmWaveEikonal {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) :
    ContDiffOn ℝ 2 (pmWaveEikonal η M) (Set.univ ×ˢ I) := by
  have hxi := contDiffOn_charInv hI (contDiff_lamL hη0 hη1 hM) hc hjac
  have hF := (contDiff_eikonalMapF hη0 hη1 hM).contDiffOn.comp hxi (fun _ _ ↦ mem_univ _)
  have hA := (contDiff_intFactorA hη0 hη1 hM).contDiffOn.comp hxi (fun _ _ ↦ mem_univ _)
  have hinv := (contDiff_invFun_eikonalMapF hη0 hη1 hM).contDiffOn.comp
    (hF.sub (hA.mul contDiffOn_snd)) (fun _ _ ↦ mem_univ _)
  exact ((contDiffOn_const (c := (1 : ℝ))).sub hinv).of_le (by norm_num) |>.congr fun p _ ↦ by
    rw [pmWaveEikonal_def, eikonalJ_def]; rfl

private lemma hasDerivAt_eikonalJ_x {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) {x y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun t ↦ eikonalJ η M (t, y))
      (intFactorA η M (xiL η M (x, y)) / gapL η M (xiL η M (x, y))) x := by
  have hxi := hasDerivAt_xiL_x hI hη0 hη1 hM hc hjac (x := x) hy
  refine (((hasDerivAt_eikonalMapF hη0 hη1 hM (xiL η M (x, y))).comp x hxi).sub
    (((hasDerivAt_intFactorA hη0 hη1 hM (xiL η M (x, y))).comp x hxi).mul_const y)).congr_deriv ?_
  field_simp [(lt_of_lt_of_le hc (hjac y hy (xiL η M (x, y)))).ne',
    show gapL η M (xiL η M (x, y)) ≠ 0 by linarith [(gapL_bounds hη0 hη1 hM (xiL η M (x, y))).1]]
  ring

private lemma hasDerivAt_eikonalJ_y {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) {x y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun s ↦ eikonalJ η M (x, s))
      (-pmLambdaPlus (wL η M (xiL η M (x, y))) *
        (intFactorA η M (xiL η M (x, y)) / gapL η M (xiL η M (x, y)))) y := by
  have hxi := hasDerivAt_xiL_y hI hη0 hη1 hM hc hjac (x := x) hy
  refine (((hasDerivAt_eikonalMapF hη0 hη1 hM (xiL η M (x, y))).comp y hxi).sub
    (((hasDerivAt_intFactorA hη0 hη1 hM (xiL η M (x, y))).comp y hxi).mul
      (hasDerivAt_id y))).congr_deriv ?_
  dsimp only [Function.comp_def, id_eq]
  have hJ := (lt_of_lt_of_le hc (hjac y hy (xiL η M (x, y)))).ne'
  have hg : gapL η M (xiL η M (x, y)) ≠ 0 := by
    linarith [(gapL_bounds hη0 hη1 hM (xiL η M (x, y))).1]
  rw [gapL_def] at hg ⊢
  rw [show charInv (lamL η M) x y = xiL η M (x, y) from (xiL_def η M (x, y)).symm, lamL_def]
  field_simp [hJ, hg]; ring

/-- Exact $x$-partial derivative of `pmWaveEikonal` on `Set.univ ×ˢ I` (strictly negative). -/
theorem partialX_pmWaveEikonal {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ)
    {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    partialX (pmWaveEikonal η M) p =
      -(gapL η M (Function.invFun (eikonalMapF η M) (eikonalJ η M p)) /
        intFactorA η M (Function.invFun (eikonalMapF η M) (eikonalJ η M p))) *
        (intFactorA η M (xiL η M p) / gapL η M (xiL η M p)) ∧
      partialX (pmWaveEikonal η M) p < 0 := by
  have hd := ((hasDerivAt_const p.1 (1 : ℝ)).sub
    ((hasDerivAt_invFun_eikonalMapF hη0 hη1 hM (eikonalJ η M p)).comp p.1
      (hasDerivAt_eikonalJ_x hI hη0 hη1 hM hc hjac (x := p.1) hp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ pmWaveEikonal_def η M (t, p.2))
  have heq : partialX (pmWaveEikonal η M) p =
      -(gapL η M (Function.invFun (eikonalMapF η M) (eikonalJ η M p)) /
        intFactorA η M (Function.invFun (eikonalMapF η M) (eikonalJ η M p))) *
        (intFactorA η M (xiL η M p) / gapL η M (xiL η M p)) := by
    rw [partialX_def]; exact (hd.congr_deriv (by ring)).deriv
  have h1 : 0 < gapL η M (Function.invFun (eikonalMapF η M) (eikonalJ η M p)) /
      intFactorA η M (Function.invFun (eikonalMapF η M) (eikonalJ η M p)) :=
    div_pos (by linarith [(gapL_bounds hη0 hη1 hM
      (Function.invFun (eikonalMapF η M) (eikonalJ η M p))).1]) (intFactorA_pos _ _ _)
  have h2 : 0 < intFactorA η M (xiL η M p) / gapL η M (xiL η M p) :=
    div_pos (intFactorA_pos _ _ _) (by linarith [(gapL_bounds hη0 hη1 hM (xiL η M p)).1])
  exact ⟨heq, by rw [heq]; nlinarith⟩

/-- Exact $y$-partial derivative $\partial_y u = -\lambda_+(w_L(\xi_L))\,\partial_x u > 0$ of
`pmWaveEikonal` on `Set.univ ×ˢ I`. -/
theorem partialY_pmWaveEikonal {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ)
    {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    partialY (pmWaveEikonal η M) p =
      -pmLambdaPlus (wL η M (xiL η M p)) * partialX (pmWaveEikonal η M) p ∧
      0 < partialY (pmWaveEikonal η M) p := by
  have hd := ((hasDerivAt_const p.2 (1 : ℝ)).sub
    ((hasDerivAt_invFun_eikonalMapF hη0 hη1 hM (eikonalJ η M p)).comp p.2
      (hasDerivAt_eikonalJ_y hI hη0 hη1 hM hc hjac (x := p.1) hp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ pmWaveEikonal_def η M (p.1, s))
  obtain ⟨hux, hux_neg⟩ := partialX_pmWaveEikonal hI hη0 hη1 hM hc hjac hp
  have huy : partialY (pmWaveEikonal η M) p =
      -pmLambdaPlus (wL η M (xiL η M p)) * partialX (pmWaveEikonal η M) p := by
    rw [partialY_def, hd.deriv, hux]; ring
  have hlp := (pmLambdaPlus_pos_and_gap (wL_mem_Icc hη0 hη1 hM (xiL η M p))).1
  exact ⟨huy, by rw [huy]; nlinarith⟩

private lemma pm_gInv_entries {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    pmU1 w * pmU2 w / (4 / (4 + w ^ 2) - pmU1 w ^ 2) =
      -(pmLambdaPlus w + pmLambdaMinus w) / 2 ∧
    -(4 / (4 + w ^ 2) - pmU2 w ^ 2) / (4 / (4 + w ^ 2) - pmU1 w ^ 2) =
      -pmLambdaPlus w * pmLambdaMinus w := by
  have hd1 := (pmSoundSpeed_sq_sub_pmU1_sq_pos hw).ne'
  have h1 : pmU1 w * pmU2 w / (4 / (4 + w ^ 2) - pmU1 w ^ 2) =
      -(pmLambdaPlus w + pmLambdaMinus w) / 2 := by rw [pmLambdaPlus_def]; field_simp [hd1]; ring
  have hchar := pm_euler2x2CharPoly_eq_zero hw
  rw [euler2x2CharPoly_eq, pmSoundSpeed_sq hw,
    show 2 * pmU1 w * pmU2 w / (4 / (4 + w ^ 2) - pmU1 w ^ 2) =
      2 * (pmU1 w * pmU2 w / (4 / (4 + w ^ 2) - pmU1 w ^ 2)) by ring, h1] at hchar
  refine ⟨h1, ?_⟩
  rw [show -(4 / (4 + w ^ 2) - pmU2 w ^ 2) / (4 / (4 + w ^ 2) - pmU1 w ^ 2) =
    -((4 / (4 + w ^ 2) - pmU2 w ^ 2) / (4 / (4 + w ^ 2) - pmU1 w ^ 2)) by ring]; linarith

/-- Exact satisfaction of the eikonal PDE, positivity of $\mu$, and explicit null frame
`(L_vec, LBarCheck_vec)` for `pmWavePhi` and `pmWaveEikonal` on `Set.univ ×ˢ I`. -/
theorem eikonalResidual_pmWaveEikonal_eq_zero {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ)
    {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    let φ := pmWavePhi η M; let u := pmWaveEikonal η M
    let gInv := acousticInvMetric (monatomicBernoulliEOS.soundSpeed (potentialSpeed φ p))
      (partialY φ p) (partialX φ p)
    let μ := invFoliationDensity gInv (partialY u p) (partialX u p)
    let L_vec := nullL gInv μ (partialY u p) (partialX u p)
    let LBarCheck_vec := nullLBarCheck μ (nullLBar L_vec (radialXRaw gInv L_vec))
    eikonalResidual gInv (partialY u p) (partialX u p) = 0 ∧
      0 < μ ∧ μ = -2 / (gapL η M (xiL η M p) * partialX u p) ∧
      L_vec 0 = 1 ∧ L_vec 1 = pmLambdaPlus (wL η M (xiL η M p)) ∧
      LBarCheck_vec 0 = μ ∧ LBarCheck_vec 1 = μ * pmLambdaMinus (wL η M (xiL η M p)) := by
  intro φ u gInv μ L_vec LBarCheck_vec; set w := wL η M (xiL η M p)
  have hw := wL_mem_Icc hη0 hη1 hM (xiL η M p)
  have hx_eq : partialX φ p = pmU2 w := partialX_pmWavePhi hI hη0 hη1 hM hc hjac hp
  have hy_eq : partialY φ p = pmU1 w := partialY_pmWavePhi hI hη0 hη1 hM hc hjac hp
  have hc2 : monatomicBernoulliEOS.soundSpeed (potentialSpeed φ p) ^ 2 = 4 / (4 + w ^ 2) := by
    rw [potentialSpeed_def, hx_eq, hy_eq, flowSpeed_def, add_comm, ← flowSpeed_def]
    exact pmSoundSpeed_sq hw
  obtain ⟨_, hux_neg⟩ := partialX_pmWaveEikonal hI hη0 hη1 hM hc hjac hp
  obtain ⟨huy, _⟩ := partialY_pmWaveEikonal hI hη0 hη1 hM hc hjac hp
  obtain ⟨hg01, hg11⟩ := pm_gInv_entries hw
  have hg00 : gInv 0 0 = -1 := by simp [gInv, acousticInvMetric_def]
  have hg01' : gInv 0 1 = -(pmLambdaPlus w + pmLambdaMinus w) / 2 := by
    dsimp only [gInv]; rw [acousticInvMetric_def, mat2_zero_one, hx_eq, hy_eq, hc2]; exact hg01
  have hg10' : gInv 1 0 = -(pmLambdaPlus w + pmLambdaMinus w) / 2 := by
    dsimp only [gInv]; rw [acousticInvMetric_def, mat2_one_zero, hx_eq, hy_eq, hc2]; exact hg01
  have hg11' : gInv 1 1 = -pmLambdaPlus w * pmLambdaMinus w := by
    dsimp only [gInv]; rw [acousticInvMetric_def, mat2_one_one, hx_eq, hy_eq, hc2]; exact hg11
  have heik : eikonalResidual gInv (partialY u p) (partialX u p) = 0 := by
    rw [eikonalResidual_eq, hg00, hg01', hg10', hg11', huy]; ring
  have hden : gInv 0 0 * partialY u p + gInv 0 1 * partialX u p =
      (gapL η M (xiL η M p) / 2) * partialX u p := by rw [hg00, hg01', huy, gapL_def]; ring
  have hgap_ge := (gapL_bounds hη0 hη1 hM (xiL η M p)).1
  have hden_neg : gInv 0 0 * partialY u p + gInv 0 1 * partialX u p < 0 := by rw [hden]; nlinarith
  have hμ_eq : μ = -2 / (gapL η M (xiL η M p) * partialX u p) := by
    dsimp only [μ]; rw [invFoliationDensity_eq, hden]
    field_simp [(show gapL η M (xiL η M p) ≠ 0 by linarith),
      (show partialX u p ≠ 0 from hux_neg.ne)]
  have hμ_pos : 0 < μ := by rw [hμ_eq]; exact div_pos_of_neg_of_neg (by norm_num) (by nlinarith)
  have hL0 : L_vec 0 = 1 := nullL_zero_eq_one gInv hden_neg.ne
  have hL1 : L_vec 1 = pmLambdaPlus w := by
    change -μ * (gInv 1 0 * partialY u p + gInv 1 1 * partialX u p) = pmLambdaPlus w
    dsimp only [w] at *; rw [hμ_eq, hg10', hg11', huy, gapL_def]
    have hg0 : pmLambdaPlus (wL η M (xiL η M p)) - pmLambdaMinus (wL η M (xiL η M p)) ≠ 0 := by
      have := hgap_ge; rw [gapL_def] at this; linarith
    field_simp [hg0, (show partialX u p ≠ 0 from hux_neg.ne)]; ring
  exact ⟨heik, hμ_pos, hμ_eq, hL0, hL1,
    by change μ * (L_vec 0 + 2 * (-L_vec 0 - gInv 0 0)) = μ; rw [hL0, hg00]; ring,
    by change μ * (L_vec 1 + 2 * (-L_vec 1 - gInv 0 1)) = _; rw [hL1, hg01']; ring⟩

end Papers.arxiv_2312_17408
