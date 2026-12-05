module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2308_12135.KortewegPotential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Phase-Portrait Level Curves and Quadrature Heteroclinic Orbits

Formalization of the phase-portrait level-set curves (`lines 638–642`), the two sign/factor checks
on the first integral and symmetric level curves (`lines 594, 633, 640`), and the quadrature
construction and $C^3$ regularity of the forward and backward heteroclinic traveling-wave profiles
for `\label{statptsandhetorbs}` and `\label{fods}` from Section 4.2 of Heinrich Freistühler,
*On Phase Boundaries in Relativistic Korteweg Fluids* (`arXiv:2308.12135v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `kortewegPhaseSpeed`: phase-portrait speed
  $\omega^+(\nu) = \sqrt{2(j_{mc}(\nu) + q^1) / \kappa(\nu)}$.
- `levelSet_kortewegFirstIntegral_curves_of_barrier` & `levelSet_kortewegFirstIntegral_curves`:
  the level set $\{J_m(\nu, \omega) = -q^1(m)\}$ over $(\nu^-(m), \nu^+(m))$ splits into two
  $C^2$ regular reflection-symmetric curves in $\{\omega > 0\}$ and $\{\omega < 0\}$ connecting
  $(\nu^-(m), 0)$ and $(\nu^+(m), 0)$.
- `not_hessian_eq_of_missing_half_polyVdW` & `not_symmetric_levelSet_curves_both_pos`:
  concrete checks for the $\frac{1}{2}$ factor in $J_m$ (`lines 594, 633`) and opposite signs
  $\{\omega > 0\}$ vs $\{\omega < 0\}$ of symmetric level curves (`line 640`).
- `exists_kortewegQuadrature_heteroclinic`: quadrature construction of strictly monotone and
  strictly antitone $C^3(\mathbb{R})$ heteroclinic orbits $\nu_{\mathrm{fwd}}, \nu_{\mathrm{bwd}}$
  connecting $a$ and $b$ and solving the Korteweg profile ODE everywhere on $\mathbb{R}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12135

open Filter MeasureTheory Set
open scoped Topology

/-! ### Phase-portrait speed and regularity -/

/-- Upper phase-portrait speed $\omega^+(\nu) = \sqrt{2 (j_{mc}(\nu) + q^1) / \kappa(\nu)}$ on
the level set $J_{mc}(\nu, \omega) = -q^1$. -/
def kortewegPhaseSpeed (r κ : ℝ → ℝ) (m c q1 ν : ℝ) : ℝ :=
  Real.sqrt (2 * (kortewegPotential1D r m c ν + q1) / κ ν)

/-- Definitional unfolding lemma for `kortewegPhaseSpeed`. -/
theorem kortewegPhaseSpeed_def (r κ : ℝ → ℝ) (m c q1 ν : ℝ) :
    kortewegPhaseSpeed r κ m c q1 ν =
      Real.sqrt (2 * (kortewegPotential1D r m c ν + q1) / κ ν) := rfl

/-- Strictly positive phase speed whenever $\kappa(\nu) > 0$ and $j_{mc}(\nu) > -q^1$. -/
theorem kortewegPhaseSpeed_pos {r κ : ℝ → ℝ} {m c q1 ν : ℝ}
    (hκ : 0 < κ ν) (hj : -q1 < kortewegPotential1D r m c ν) :
    0 < kortewegPhaseSpeed r κ m c q1 ν := by
  rw [kortewegPhaseSpeed_def]
  have hnum : 0 < 2 * (kortewegPotential1D r m c ν + q1) := by linarith
  exact Real.sqrt_pos.mpr (div_pos hnum hκ)

/-- Algebraic square identity for `kortewegPhaseSpeed` when $\kappa(\nu) > 0$ and
$j_{mc}(\nu) \ge -q^1$. -/
theorem kortewegPhaseSpeed_sq {r κ : ℝ → ℝ} {m c q1 ν : ℝ}
    (hκ : 0 < κ ν) (hj : -q1 ≤ kortewegPotential1D r m c ν) :
    (kortewegPhaseSpeed r κ m c q1 ν) ^ 2 =
      2 * (kortewegPotential1D r m c ν + q1) / κ ν := by
  rw [kortewegPhaseSpeed_def]
  have hnum : 0 ≤ 2 * (kortewegPotential1D r m c ν + q1) := by linarith
  exact Real.sq_sqrt (div_nonneg hnum hκ.le)

/-- $C^2$ regularity of `kortewegRelTerm m c` on $(0, \infty)$. -/
theorem contDiffOn_kortewegRelTerm (m c : ℝ) :
    ContDiffOn ℝ 2 (kortewegRelTerm m c) (Ioi 0) :=
  contDiffOn_const.mul (((contDiff_const.add (contDiff_id.pow 2)).contDiffOn).sqrt
    fun ν (hν : 0 < ν) ↦ (show 0 < m ^ 2 + id ν ^ 2 by dsimp; positivity).ne')

/-- $C^2$ regularity of `kortewegPotential1D r m c` on $(0, \infty)$ when $r$ is $C^2$ on
$(0, \infty)$. -/
theorem contDiffOn_kortewegPotential1D {r : ℝ → ℝ} (hr_reg : ContDiffOn ℝ 2 r (Ioi 0))
    (m c : ℝ) : ContDiffOn ℝ 2 (kortewegPotential1D r m c) (Ioi 0) :=
  hr_reg.sub (contDiffOn_kortewegRelTerm m c)

/-- $C^2$ regularity of `kortewegPhaseSpeed` on an open interval $(a, b) \subset (0, \infty)$ where
$j_{mc} > -q^1$. -/
theorem contDiffOn_kortewegPhaseSpeed {r κ : ℝ → ℝ}
    (hr_reg : ContDiffOn ℝ 2 r (Ioi 0)) (hκ_reg : ContDiffOn ℝ 2 κ (Ioi 0))
    (hκ_pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν) {m c q1 a b : ℝ} (ha_pos : 0 < a)
    (hbarrier : ∀ ν ∈ Ioo a b, -q1 < kortewegPotential1D r m c ν) :
    ContDiffOn ℝ 2 (kortewegPhaseSpeed r κ m c q1) (Ioo a b) := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hν ↦ ha_pos.trans hν.1
  have hnum : ContDiffOn ℝ 2 (fun ν ↦ 2 * (kortewegPotential1D r m c ν + q1)) (Ioo a b) :=
    contDiffOn_const.mul (((contDiffOn_kortewegPotential1D hr_reg m c).mono hsub).add
      contDiffOn_const)
  have hdiv : ContDiffOn ℝ 2 (fun ν ↦ 2 * (kortewegPotential1D r m c ν + q1) / κ ν) (Ioo a b) :=
    hnum.div (hκ_reg.mono hsub) fun ν hν ↦ (hκ_pos ν (hsub hν)).ne'
  refine hdiv.sqrt fun ν hν ↦ ?_
  have hpos : 0 < 2 * (kortewegPotential1D r m c ν + q1) := by linarith [hbarrier ν hν]
  exact (div_pos hpos (hκ_pos ν (hsub hν))).ne'

/-! ### Section 2: Level-set regular curves and concrete sign/factor checks -/

/-- Over any barrier interval $(a, b) \subset (0, \infty)$ with $j_{mc}(a) = j_{mc}(b) = -q^1$ and
$j_{mc}(\nu) > -q^1$ on $(a, b)$, the level set $\{(\nu, \omega) : J_{mc}(\nu, \omega) = -q^1\}$
decomposes into two $C^2$ regular curves $\nu \mapsto (\nu, \pm\omega^+(\nu))$ symmetric under
$(\nu, \omega) \mapsto (\nu, -\omega)$ in $\{\omega > 0\}$ and $\{\omega < 0\}$ with endpoint
limits $(a, 0)$ and $(b, 0)$. -/
theorem levelSet_kortewegFirstIntegral_curves_of_barrier {r κ : ℝ → ℝ}
    (hr_reg : ContDiffOn ℝ 2 r (Ioi 0)) (hκ_reg : ContDiffOn ℝ 2 κ (Ioi 0))
    (hκ_pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν) {m c q1 a b : ℝ}
    (ha_pos : 0 < a) (hab : a < b)
    (hja : kortewegPotential1D r m c a = -q1)
    (hjb : kortewegPotential1D r m c b = -q1)
    (hbarrier : ∀ ν ∈ Ioo a b, -q1 < kortewegPotential1D r m c ν) :
    let ωPlus := kortewegPhaseSpeed r κ m c q1
    let ωMinus := fun ν ↦ -kortewegPhaseSpeed r κ m c q1 ν
    ContDiffOn ℝ 2 ωPlus (Ioo a b) ∧
    ContDiffOn ℝ 2 ωMinus (Ioo a b) ∧
    (∀ ν ∈ Ioo a b,
      deriv (fun x ↦ (x, ωPlus x)) ν ≠ 0 ∧
      deriv (fun x ↦ (x, ωMinus x)) ν ≠ 0 ∧
      (ν, ωMinus ν) = (ν, -ωPlus ν) ∧
      0 < ωPlus ν ∧ ωMinus ν < 0 ∧
      ∀ ω : ℝ, kortewegFirstIntegral r κ m c ν ω = -q1 ↔ ω = ωPlus ν ∨ ω = ωMinus ν) ∧
    Tendsto ωPlus (𝓝[>] a) (𝓝 0) ∧
    Tendsto ωPlus (𝓝[<] b) (𝓝 0) ∧
    Tendsto ωMinus (𝓝[>] a) (𝓝 0) ∧
    Tendsto ωMinus (𝓝[<] b) (𝓝 0) := by
  intro ωPlus ωMinus
  have hC2_plus : ContDiffOn ℝ 2 ωPlus (Ioo a b) :=
    contDiffOn_kortewegPhaseSpeed hr_reg hκ_reg hκ_pos ha_pos hbarrier
  have hC2_minus : ContDiffOn ℝ 2 ωMinus (Ioo a b) := hC2_plus.neg
  have hdiff_plus : DifferentiableOn ℝ ωPlus (Ioo a b) :=
    (hC2_plus.of_le (by norm_num)).differentiableOn one_ne_zero
  have hj_cont : ContinuousOn (kortewegPotential1D r m c) (Ioi 0) :=
    (contDiffOn_kortewegPotential1D hr_reg m c).continuousOn
  have hκ_cont : ContinuousOn κ (Ioi 0) := hκ_reg.continuousOn
  have hW_contAt : ∀ {x : ℝ}, 0 < x → kortewegPotential1D r m c x = -q1 →
      Tendsto ωPlus (𝓝 x) (𝓝 0) := fun {x} hx hjx ↦ by
    have hcont_x : ContinuousAt ωPlus x := by
      have hj_at := hj_cont.continuousAt (isOpen_Ioi.mem_nhds hx)
      have hκ_at := hκ_cont.continuousAt (isOpen_Ioi.mem_nhds hx)
      exact Real.continuous_sqrt.continuousAt.comp
        (((continuousAt_const.mul (hj_at.add continuousAt_const)).div hκ_at (hκ_pos x hx).ne'))
    have hval : ωPlus x = 0 := by simp [ωPlus, kortewegPhaseSpeed_def, hjx]
    simpa [hval] using hcont_x.tendsto
  have hlim_a : Tendsto ωPlus (𝓝[>] a) (𝓝 0) :=
    (hW_contAt ha_pos hja).mono_left nhdsWithin_le_nhds
  have hlim_b : Tendsto ωPlus (𝓝[<] b) (𝓝 0) :=
    (hW_contAt (ha_pos.trans hab) hjb).mono_left nhdsWithin_le_nhds
  refine ⟨hC2_plus, hC2_minus, fun ν hν ↦ ?_, hlim_a, hlim_b,
    by simpa using hlim_a.neg, by simpa using hlim_b.neg⟩
  have hν_pos : 0 < ν := ha_pos.trans hν.1
  have hκν : 0 < κ ν := hκ_pos ν hν_pos
  have hjν : -q1 < kortewegPotential1D r m c ν := hbarrier ν hν
  have hd_p : DifferentiableAt ℝ ωPlus ν := hdiff_plus.differentiableAt (isOpen_Ioo.mem_nhds hν)
  have hd_m : DifferentiableAt ℝ ωMinus ν :=
    ((hC2_minus.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hν)
  have hreg_p : deriv (fun x ↦ (x, ωPlus x)) ν ≠ 0 := by
    rw [(HasDerivAt.prodMk (hasDerivAt_id' ν) hd_p.hasDerivAt).deriv]
    intro h0; exact one_ne_zero (congrArg Prod.fst h0)
  have hreg_m : deriv (fun x ↦ (x, ωMinus x)) ν ≠ 0 := by
    rw [(HasDerivAt.prodMk (hasDerivAt_id' ν) hd_m.hasDerivAt).deriv]
    intro h0; exact one_ne_zero (congrArg Prod.fst h0)
  have hpos_p : 0 < ωPlus ν := kortewegPhaseSpeed_pos hκν hjν
  refine ⟨hreg_p, hreg_m, rfl, hpos_p, neg_lt_zero.mpr hpos_p, fun ω ↦ ?_⟩
  rw [kortewegFirstIntegral_eq_potential_sub]
  have hsq : (ωPlus ν) ^ 2 = 2 * (kortewegPotential1D r m c ν + q1) / κ ν :=
    kortewegPhaseSpeed_sq hκν hjν.le
  have heq_sq : kortewegPotential1D r m c ν - (1 / 2) * κ ν * ω ^ 2 = -q1 ↔
      ω ^ 2 = (ωPlus ν) ^ 2 := by
    rw [hsq]
    constructor <;> intro h
    · rw [eq_div_iff hκν.ne']; linarith
    · have hmul : ω ^ 2 * κ ν = 2 * (kortewegPotential1D r m c ν + q1) :=
        (eq_div_iff hκν.ne').mp h
      linarith
  exact heq_sq.trans sq_eq_sq_iff_eq_or_eq_neg

/-- Level-set regular curves of $J_m(\nu, \omega) = -q^1(m)$ instantiated on the Van der Waals
stationary-point branches $(\nu^-(m), \nu^+(m))$ for all $m \in [0, \tilde m]$. -/
theorem levelSet_kortewegFirstIntegral_curves {r κ : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν)
    (hκ_reg : ContDiffOn ℝ 2 κ (Ioi 0))
    (hκ_pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν) :
    ∃ (mTilde : ℝ) (νMinus νPlus c q1 : ℝ → ℝ),
      0 < mTilde ∧
      ContinuousOn νMinus (Icc 0 mTilde) ∧ ContinuousOn νPlus (Icc 0 mTilde) ∧
      νMinus 0 = maxwellLiquidDensity r νA νB hvapor ∧
      νPlus 0 = maxwellVaporDensity r νA νB hvapor ∧
      ∀ m ∈ Icc 0 mTilde,
        0 < νMinus m ∧ νMinus m < νPlus m ∧ 0 < c m ∧ 0 < q1 m ∧
        reducedRH r m (c m) (q1 m) (νMinus m) ∧ reducedRH r m (c m) (q1 m) (νPlus m) ∧
        ContDiffOn ℝ 2 (kortewegPhaseSpeed r κ m (c m) (q1 m)) (Ioo (νMinus m) (νPlus m)) ∧
        ContDiffOn ℝ 2 (fun ν ↦ -kortewegPhaseSpeed r κ m (c m) (q1 m) ν)
          (Ioo (νMinus m) (νPlus m)) ∧
        (∀ ν ∈ Ioo (νMinus m) (νPlus m),
          deriv (fun x ↦ (x, kortewegPhaseSpeed r κ m (c m) (q1 m) x)) ν ≠ 0 ∧
          deriv (fun x ↦ (x, -kortewegPhaseSpeed r κ m (c m) (q1 m) x)) ν ≠ 0 ∧
          0 < kortewegPhaseSpeed r κ m (c m) (q1 m) ν ∧
          -kortewegPhaseSpeed r κ m (c m) (q1 m) ν < 0 ∧
          ∀ ω : ℝ, kortewegFirstIntegral r κ m (c m) ν ω = -q1 m ↔
            ω = kortewegPhaseSpeed r κ m (c m) (q1 m) ν ∨
              ω = -kortewegPhaseSpeed r κ m (c m) (q1 m) ν) ∧
        Tendsto (kortewegPhaseSpeed r κ m (c m) (q1 m)) (𝓝[>] (νMinus m)) (𝓝 0) ∧
        Tendsto (kortewegPhaseSpeed r κ m (c m) (q1 m)) (𝓝[<] (νPlus m)) (𝓝 0) ∧
        Tendsto (fun ν ↦ -kortewegPhaseSpeed r κ m (c m) (q1 m) ν) (𝓝[>] (νMinus m)) (𝓝 0) ∧
        Tendsto (fun ν ↦ -kortewegPhaseSpeed r κ m (c m) (q1 m) ν) (𝓝[<] (νPlus m)) (𝓝 0) := by
  obtain ⟨mTilde, νMin, _, νMinus, _, νPlus, c, q1, hmTilde, hνMin, _, hcontM, hcontP, _, _,
    hM0, hP0, hstat⟩ := exists_kortewegPotential_stationaryPoints hvapor hκ_reg hκ_pos
  refine ⟨mTilde, νMinus, νPlus, c, q1, hmTilde, hcontM, hcontP, hM0, hP0, fun m hm ↦ ?_⟩
  obtain ⟨hMinM, _, _, hMZ, hZP, hc_pos, hq1_pos, _, _, hredM, hredP, _, _, _, _, _, _, _, _,
    _, _, _, _, hbarrier⟩ := hstat m hm
  have hνM_pos : 0 < νMinus m := hνMin.trans hMinM.1
  have hMP : νMinus m < νPlus m := hMZ.trans hZP
  have hjM : kortewegPotential1D r m (c m) (νMinus m) = -q1 m :=
    kortewegPotential1D_eq_neg_of_reducedRH hc_pos hνM_pos hredM
  have hjP : kortewegPotential1D r m (c m) (νPlus m) = -q1 m :=
    kortewegPotential1D_eq_neg_of_reducedRH hc_pos (hνM_pos.trans hMP) hredP
  obtain ⟨hC2p, hC2m, hpts, h1, h2, h3, h4⟩ :=
    levelSet_kortewegFirstIntegral_curves_of_barrier (IsVanDerWaalsEOS.contDiffOn_two (r := r))
      hκ_reg hκ_pos hνM_pos hMP hjM hjP hbarrier
  exact ⟨hνM_pos, hMP, hc_pos, hq1_pos, hredM, hredP, hC2p, hC2m,
    fun ν hν ↦ ⟨(hpts ν hν).1, (hpts ν hν).2.1, (hpts ν hν).2.2.2.1, (hpts ν hν).2.2.2.2.1,
      (hpts ν hν).2.2.2.2.2⟩, h1, h2, h3, h4⟩

/-- Concrete verification on `polyVdW` with $\kappa \equiv 1$ that omitting the factor $\frac{1}{2}$
in $j_m(\nu) - \kappa(\nu)\omega^2$ produces second $\omega$-derivative $-2 \ne -1$, whereas
`kortewegFirstIntegral` has second $\omega$-derivative $-1 = -\kappa(\nu)$. -/
theorem not_hessian_eq_of_missing_half_polyVdW (c ν : ℝ) :
    deriv (deriv (fun ω : ℝ ↦ kortewegFirstIntegral polyVdW (fun _ ↦ 1) 0 c ν ω)) 0 = -1 ∧
    deriv (deriv (fun ω : ℝ ↦ kortewegPotential1D polyVdW 0 c ν - (1 : ℝ) * ω ^ 2)) 0 = -2 ∧
    deriv (deriv (fun ω : ℝ ↦ kortewegPotential1D polyVdW 0 c ν - (1 : ℝ) * ω ^ 2)) 0 ≠ -1 := by
  have hd1 : deriv (fun ω : ℝ ↦ kortewegFirstIntegral polyVdW (fun _ ↦ 1) 0 c ν ω) =
      fun ω ↦ -ω := by
    ext ω
    have hfun : (fun w : ℝ ↦ kortewegFirstIntegral polyVdW (fun _ ↦ 1) 0 c ν w) =
        fun w : ℝ ↦ kortewegPotential1D polyVdW 0 c ν - (1 / 2 : ℝ) * w ^ 2 := by
      ext w; rw [kortewegFirstIntegral_eq_potential_sub]; ring
    rw [hfun]
    exact (((hasDerivAt_const ω (kortewegPotential1D polyVdW 0 c ν)).sub
      ((hasDerivAt_pow 2 ω).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun ω : ℝ ↦ kortewegPotential1D polyVdW 0 c ν - (1 : ℝ) * ω ^ 2) =
      fun ω ↦ -2 * ω := by
    ext ω
    exact (((hasDerivAt_const ω (kortewegPotential1D polyVdW 0 c ν)).sub
      ((hasDerivAt_pow 2 ω).const_mul (1 : ℝ))).congr_deriv (by ring)).deriv
  have hdd1 : deriv (fun ω : ℝ ↦ -ω) 0 = -1 := by simp
  have hdd2 : deriv (fun ω : ℝ ↦ -2 * ω) 0 = -2 := by simp
  rw [hd1, hd2, hdd1, hdd2]
  exact ⟨rfl, rfl, by norm_num⟩

/-- Symmetric reflection $(\nu, \omega(\nu)) \mapsto (\nu, -\omega(\nu))$ of a curve in
$\{\omega > 0\}$ lies strictly in $\{\omega < 0\}$ and cannot lie in $\{\omega > 0\}$. -/
theorem not_symmetric_levelSet_curves_both_pos {ω : ℝ → ℝ} {ν : ℝ} (hpos : 0 < ω ν) :
    -ω ν < 0 ∧ ¬ (0 < -ω ν) :=
  ⟨neg_lt_zero.mpr hpos, not_lt.mpr (neg_nonpos.mpr hpos.le)⟩

/-! ### Section 3: Quadrature heteroclinic orbits and $C^3$ regularity -/

/-- Quadratic upper bounds on $j_{mc}(u) + q^1$ near stationary endpoints $a < b$ where
$j_{mc}(a) = j_{mc}(b) = -q^1$ and $j_{mc}'(a) = j_{mc}'(b) = 0$. -/
private lemma exists_quadratic_upper_bounds_kortewegPotential1D {r : ℝ → ℝ}
    (hr_reg : ContDiffOn ℝ 2 r (Ioi 0)) {m c q1 a b : ℝ} (ha_pos : 0 < a) (hab : a < b)
    (hja : kortewegPotential1D r m c a = -q1) (hjb : kortewegPotential1D r m c b = -q1)
    (hdja : deriv (kortewegPotential1D r m c) a = 0)
    (hdjb : deriv (kortewegPotential1D r m c) b = 0) :
    ∃ M > 0, ∀ u ∈ Icc a b,
      kortewegPotential1D r m c u + q1 ≤ M * (u - a) ^ 2 ∧
      kortewegPotential1D r m c u + q1 ≤ M * (b - u) ^ 2 := by
  let j := kortewegPotential1D r m c
  have hj_reg : ContDiffOn ℝ 2 j (Ioi 0) := contDiffOn_kortewegPotential1D hr_reg m c
  have hdj1 : ContDiffOn ℝ 1 (deriv j) (Ioi 0) :=
    hj_reg.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdj2_cont : ContinuousOn (deriv (deriv j)) (Ioi 0) :=
    (hdj1.deriv_of_isOpen (m := 0) (n := 1) isOpen_Ioi (by norm_num)).continuousOn
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hu ↦ ha_pos.trans_le hu.1
  obtain ⟨u₀, _, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    (hdj2_cont.mono hsub)
  let M₂ : ℝ := max 1 (deriv (deriv j) u₀)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM₂_ge : ∀ u ∈ Icc a b, deriv (deriv j) u ≤ M₂ := fun u hu ↦
    (isMaxOn_iff.mp hu₀_max u hu).trans (le_max_right _ _)
  have hj_diff : ∀ {u : ℝ}, 0 < u → DifferentiableAt ℝ j u := fun {u} hu ↦
    ((hj_reg.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hu)
  have hdj_diff : ∀ {u : ℝ}, 0 < u → DifferentiableAt ℝ (deriv j) u := fun {u} hu ↦
    (hdj1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hu)
  let ga1 : ℝ → ℝ := fun u ↦ M₂ * (u - a) - deriv j u
  have hga1_mono : MonotoneOn ga1 (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
        (hdj1.continuousOn.mono hsub)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact (((differentiableAt_id.sub_const a).const_mul M₂).sub
        (hdj_diff (ha_pos.trans hu.1))).differentiableWithinAt
    · rw [interior_Icc] at hu
      have hd : HasDerivAt ga1 (M₂ - deriv (deriv j) u) u :=
        ((((hasDerivAt_id u).sub_const a).const_mul M₂).congr_deriv (mul_one M₂)).sub
          (hdj_diff (ha_pos.trans hu.1)).hasDerivAt
      rw [hd.deriv]; linarith [hM₂_ge u (Ioo_subset_Icc_self hu)]
  let ga : ℝ → ℝ := fun u ↦ (M₂ / 2) * (u - a) ^ 2 - (j u + q1)
  have hga_mono : MonotoneOn ga (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).sub
        ((hj_reg.continuousOn.mono hsub).add continuousOn_const)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact ((((differentiableAt_id.sub_const a).pow 2).const_mul (M₂ / 2)).sub
        ((hj_diff (ha_pos.trans hu.1)).add_const q1)).differentiableWithinAt
    · rw [interior_Icc] at hu
      have hd : HasDerivAt ga (ga1 u) u := by
        have h1 := (((hasDerivAt_id u).sub_const a).pow 2).const_mul (M₂ / 2)
        have h2 := (hj_diff (ha_pos.trans hu.1)).hasDerivAt.add_const q1
        exact (h1.sub h2).congr_deriv (by simp [ga1]; ring)
      rw [hd.deriv]
      have ha_eq : ga1 a = 0 := by simp [ga1, j, hdja]
      exact ha_eq ▸ hga1_mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hu) hu.1.le
  let gb1 : ℝ → ℝ := fun u ↦ -M₂ * (b - u) - deriv j u
  have hgb1_mono : MonotoneOn gb1 (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub
        (hdj1.continuousOn.mono hsub)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact (((differentiableAt_id.const_sub b).const_mul (-M₂)).sub
        (hdj_diff (ha_pos.trans hu.1))).differentiableWithinAt
    · rw [interior_Icc] at hu
      have hd : HasDerivAt gb1 (M₂ - deriv (deriv j) u) u := by
        have h1 := ((hasDerivAt_const u b).sub (hasDerivAt_id u)).const_mul (-M₂)
        exact (h1.sub (hdj_diff (ha_pos.trans hu.1)).hasDerivAt).congr_deriv (by ring)
      rw [hd.deriv]; linarith [hM₂_ge u (Ioo_subset_Icc_self hu)]
  let gb : ℝ → ℝ := fun u ↦ (M₂ / 2) * (b - u) ^ 2 - (j u + q1)
  have hgb_anti : AntitoneOn gb (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).sub
        ((hj_reg.continuousOn.mono hsub).add continuousOn_const)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact ((((differentiableAt_id.const_sub b).pow 2).const_mul (M₂ / 2)).sub
        ((hj_diff (ha_pos.trans hu.1)).add_const q1)).differentiableWithinAt
    · rw [interior_Icc] at hu
      have hd : HasDerivAt gb (gb1 u) u := by
        have h1 := (((hasDerivAt_const u b).sub (hasDerivAt_id u)).pow 2).const_mul (M₂ / 2)
        have h2 := (hj_diff (ha_pos.trans hu.1)).hasDerivAt.add_const q1
        exact (h1.sub h2).congr_deriv (by simp [gb1]; ring)
      rw [hd.deriv]
      have hb_eq : gb1 b = 0 := by simp [gb1, j, hdjb]
      exact hb_eq ▸ hgb1_mono (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr hab.le) hu.2.le
  refine ⟨M₂ / 2, half_pos hM₂_pos, fun u hu ↦ ⟨?_, ?_⟩⟩
  · have h0 : ga a = 0 := by simp [ga, j, hja]
    have hle := hga_mono (left_mem_Icc.mpr hab.le) hu hu.1
    dsimp only [ga] at hle h0; linarith
  · have h0 : gb b = 0 := by simp [gb, j, hjb]
    have hle := hgb_anti hu (right_mem_Icc.mpr hab.le) hu.2
    dsimp only [gb] at hle h0; linarith

/-- Endpoint divergence of the quadrature time integral
$T(x) = \int_{(a+b)/2}^x \omega^+(u)^{-1}\,du$ as $x \to a^+$ and $x \to b^-$. -/
private lemma tendsto_quadratureTime_endpoints {r κ : ℝ → ℝ}
    (hr_reg : ContDiffOn ℝ 2 r (Ioi 0)) (hκ_reg : ContDiffOn ℝ 2 κ (Ioi 0))
    (hκ_pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν) {m c q1 a b : ℝ}
    (ha_pos : 0 < a) (hab : a < b)
    (hja : kortewegPotential1D r m c a = -q1) (hjb : kortewegPotential1D r m c b = -q1)
    (hdja : deriv (kortewegPotential1D r m c) a = 0)
    (hdjb : deriv (kortewegPotential1D r m c) b = 0)
    (hbarrier : ∀ ν ∈ Ioo a b, -q1 < kortewegPotential1D r m c ν) :
    let x₀ := (a + b) / 2
    let T := fun x ↦ ∫ u in x₀..x, (kortewegPhaseSpeed r κ m c q1 u)⁻¹
    Tendsto T (𝓝[>] a) atBot ∧ Tendsto T (𝓝[<] b) atTop := by
  intro x₀ T
  have hx₀_mem : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  obtain ⟨M, hM_pos, hquad⟩ :=
    exists_quadratic_upper_bounds_kortewegPotential1D hr_reg ha_pos hab hja hjb hdja hdjb
  have hsub_Icc : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hu ↦ ha_pos.trans_le hu.1
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (hκ_reg.continuousOn.mono hsub_Icc)
  let κMin := κ u_min
  have hκMin_pos : 0 < κMin := hκ_pos u_min (hsub_Icc hu_min_mem)
  let C := Real.sqrt (2 * M / κMin)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos (by positivity) hκMin_pos)
  let V := kortewegPhaseSpeed r κ m c q1
  have hV_cont : ContinuousOn V (Ioo a b) :=
    (contDiffOn_kortewegPhaseSpeed hr_reg hκ_reg hκ_pos ha_pos hbarrier).continuousOn
  have hV_inv_cont : ContinuousOn (fun u ↦ (V u)⁻¹) (Ioo a b) :=
    hV_cont.inv₀ fun u hu ↦ (kortewegPhaseSpeed_pos (hκ_pos u (ha_pos.trans hu.1))
      (hbarrier u hu)).ne'
  have hV_bound : ∀ u ∈ Ioo a b,
      C⁻¹ * (u - a)⁻¹ ≤ (V u)⁻¹ ∧ C⁻¹ * (b - u)⁻¹ ≤ (V u)⁻¹ := fun u hu ↦ by
    have hu_Icc := Ioo_subset_Icc_self hu
    have hκu : κMin ≤ κ u := isMinOn_iff.mp hu_min u hu_Icc
    have hκu_pos : 0 < κ u := hκ_pos u (ha_pos.trans hu.1)
    have hVu_pos : 0 < V u := kortewegPhaseSpeed_pos hκu_pos (hbarrier u hu)
    have hleft : V u ≤ C * (u - a) := by
      have hua : 0 < u - a := sub_pos.mpr hu.1
      have h1 : 2 * (kortewegPotential1D r m c u + q1) / κ u ≤
          (2 * M / κMin) * (u - a) ^ 2 := by
        calc 2 * (kortewegPotential1D r m c u + q1) / κ u
            ≤ 2 * (M * (u - a) ^ 2) / κ u :=
              div_le_div_of_nonneg_right (by linarith [(hquad u hu_Icc).1]) hκu_pos.le
          _ ≤ 2 * (M * (u - a) ^ 2) / κMin :=
              div_le_div_of_nonneg_left (by positivity) hκMin_pos hκu
          _ = (2 * M / κMin) * (u - a) ^ 2 := by ring
      calc V u = Real.sqrt (2 * (kortewegPotential1D r m c u + q1) / κ u) := rfl
        _ ≤ Real.sqrt ((2 * M / κMin) * (u - a) ^ 2) := Real.sqrt_le_sqrt h1
        _ = C * (u - a) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hua.le]
    have hright : V u ≤ C * (b - u) := by
      have hub : 0 < b - u := sub_pos.mpr hu.2
      have h2 : 2 * (kortewegPotential1D r m c u + q1) / κ u ≤
          (2 * M / κMin) * (b - u) ^ 2 := by
        calc 2 * (kortewegPotential1D r m c u + q1) / κ u
            ≤ 2 * (M * (b - u) ^ 2) / κ u :=
              div_le_div_of_nonneg_right (by linarith [(hquad u hu_Icc).2]) hκu_pos.le
          _ ≤ 2 * (M * (b - u) ^ 2) / κMin :=
              div_le_div_of_nonneg_left (by positivity) hκMin_pos hκu
          _ = (2 * M / κMin) * (b - u) ^ 2 := by ring
      calc V u = Real.sqrt (2 * (kortewegPotential1D r m c u + q1) / κ u) := rfl
        _ ≤ Real.sqrt ((2 * M / κMin) * (b - u) ^ 2) := Real.sqrt_le_sqrt h2
        _ = C * (b - u) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hub.le]
    exact ⟨by rw [← mul_inv]; exact inv_anti₀ hVu_pos hleft,
      by rw [← mul_inv]; exact inv_anti₀ hVu_pos hright⟩
  constructor
  · -- Divergence to `atBot` as `x → a⁺`
    have hupper : ∀ᶠ x in 𝓝[>] a,
        T x ≤ C⁻¹ * Real.log (x - a) - C⁻¹ * Real.log (x₀ - a) := by
      filter_upwards [Ioo_mem_nhdsGT hx₀_mem.1] with x hx
      have hsub_x : Icc x x₀ ⊆ Ioo a b := fun u hu ↦ ⟨hx.1.trans_le hu.1, hu.2.trans_lt hx₀_mem.2⟩
      have hint_V : IntervalIntegrable (fun u ↦ (V u)⁻¹) volume x x₀ :=
        (hV_inv_cont.mono (by rwa [uIcc_of_le hx.2.le])).intervalIntegrable
      have hint_log : IntervalIntegrable (fun u ↦ C⁻¹ * (u - a)⁻¹) volume x x₀ := by
        refine (ContinuousOn.intervalIntegrable ?_)
        rw [uIcc_of_le hx.2.le]
        exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
          fun u hu ↦ (sub_pos.mpr (hx.1.trans_le hu.1)).ne')
      have hmono := intervalIntegral.integral_mono_on hx.2.le hint_log hint_V
        fun u hu ↦ (hV_bound u (hsub_x hu)).1
      have hftc : ∫ u in x..x₀, C⁻¹ * (u - a)⁻¹ =
          C⁻¹ * Real.log (x₀ - a) - C⁻¹ * Real.log (x - a) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u ↦ C⁻¹ * Real.log (u - a)) (fun u hu ↦ ?_) hint_log
        rw [uIcc_of_le hx.2.le] at hu
        have hua : u - a ≠ 0 := (sub_pos.mpr (hx.1.trans_le hu.1)).ne'
        exact ((((hasDerivAt_id u).sub_const a).log hua).const_mul C⁻¹).congr_deriv
          (by simp [div_eq_mul_inv])
      have hsymm : T x = -∫ u in x..x₀, (V u)⁻¹ := by
        dsimp [T]; rw [intervalIntegral.integral_symm x x₀]
      linarith
    have hsub_tend : Tendsto (fun x ↦ x - a) (𝓝[>] a) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.mpr hx⟩
      have h0 : Tendsto (fun x ↦ x - a) (𝓝 a) (𝓝 (a - a)) :=
        tendsto_id.sub_const a
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hlog_bot : Tendsto (fun x ↦ C⁻¹ * Real.log (x - a) - C⁻¹ * Real.log (x₀ - a))
        (𝓝[>] a) atBot :=
      ((Real.tendsto_log_nhdsGT_zero.comp hsub_tend).const_mul_atBot
        (inv_pos.mpr hC_pos)).atBot_add tendsto_const_nhds
    exact tendsto_atBot_mono' _ hupper hlog_bot
  · -- Divergence to `atTop` as `x → b⁻`
    have hlower : ∀ᶠ x in 𝓝[<] b,
        C⁻¹ * Real.log (b - x₀) - C⁻¹ * Real.log (b - x) ≤ T x := by
      filter_upwards [Ioo_mem_nhdsLT hx₀_mem.2] with x hx
      have hsub_x : Icc x₀ x ⊆ Ioo a b := fun u hu ↦ ⟨hx₀_mem.1.trans_le hu.1, hu.2.trans_lt hx.2⟩
      have hint_V : IntervalIntegrable (fun u ↦ (V u)⁻¹) volume x₀ x :=
        (hV_inv_cont.mono (by rwa [uIcc_of_le hx.1.le])).intervalIntegrable
      have hint_log : IntervalIntegrable (fun u ↦ C⁻¹ * (b - u)⁻¹) volume x₀ x := by
        refine (ContinuousOn.intervalIntegrable ?_)
        rw [uIcc_of_le hx.1.le]
        exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
          fun u hu ↦ (sub_pos.mpr (hu.2.trans_lt hx.2)).ne')
      have hmono := intervalIntegral.integral_mono_on hx.1.le hint_log hint_V
        fun u hu ↦ (hV_bound u (hsub_x hu)).2
      have hftc : ∫ u in x₀..x, C⁻¹ * (b - u)⁻¹ =
          -C⁻¹ * Real.log (b - x) - (-C⁻¹ * Real.log (b - x₀)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u ↦ -C⁻¹ * Real.log (b - u)) (fun u hu ↦ ?_) hint_log
        rw [uIcc_of_le hx.1.le] at hu
        have hub : b - u ≠ 0 := (sub_pos.mpr (hu.2.trans_lt hx.2)).ne'
        have hd_sub : HasDerivAt (fun w ↦ b - w) (-1) u := by
          simpa using (hasDerivAt_id' u).const_sub b
        exact ((hd_sub.log hub).const_mul (-C⁻¹)).congr_deriv (by ring)
      dsimp [T] at *; linarith
    have hsub_tend : Tendsto (fun x ↦ b - x) (𝓝[<] b) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.mpr hx⟩
      have h0 : Tendsto (fun x ↦ b - x) (𝓝 b) (𝓝 (b - b)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hlog_top : Tendsto (fun x ↦ C⁻¹ * Real.log (b - x₀) - C⁻¹ * Real.log (b - x))
        (𝓝[<] b) atTop := by
      have h1 : Tendsto (fun x ↦ C⁻¹ * -Real.log (b - x)) (𝓝[<] b) atTop :=
        (tendsto_neg_atBot_atTop.comp
          (Real.tendsto_log_nhdsGT_zero.comp hsub_tend)).const_mul_atTop (inv_pos.mpr hC_pos)
      have h2 := tendsto_const_nhds (x := C⁻¹ * Real.log (b - x₀)).add_atTop h1
      simpa [sub_eq_add_neg, mul_neg] using h2
    exact tendsto_atTop_mono' _ hlower hlog_top

/-- Quadrature construction and $C^3(\mathbb{R})$ regularity of forward and backward heteroclinic
orbits connecting stationary endpoints $a < b$ of `kortewegPotential1D`. -/
theorem exists_kortewegQuadrature_heteroclinic {r κ : ℝ → ℝ}
    (hr_reg : ContDiffOn ℝ 2 r (Ioi 0)) (hκ_reg : ContDiffOn ℝ 2 κ (Ioi 0))
    (hκ_pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν) {m c q1 a b : ℝ}
    (ha_pos : 0 < a) (hab : a < b)
    (hja : kortewegPotential1D r m c a = -q1)
    (hjb : kortewegPotential1D r m c b = -q1)
    (hdja : deriv (kortewegPotential1D r m c) a = 0)
    (hdjb : deriv (kortewegPotential1D r m c) b = 0)
    (hbarrier : ∀ ν ∈ Ioo a b, -q1 < kortewegPotential1D r m c ν) :
    ∃ νForward νBackward : ℝ → ℝ,
      ContDiff ℝ 3 νForward ∧ ContDiff ℝ 3 νBackward ∧
      StrictMono νForward ∧ StrictAnti νBackward ∧
      (∀ s, νForward s ∈ Ioo a b) ∧ (∀ s, νBackward s ∈ Ioo a b) ∧
      (∀ s, 0 < deriv νForward s) ∧ (∀ s, deriv νBackward s < 0) ∧
      (∀ s, deriv νForward s = kortewegPhaseSpeed r κ m c q1 (νForward s)) ∧
      (∀ s, deriv νBackward s = -kortewegPhaseSpeed r κ m c q1 (νBackward s)) ∧
      Tendsto νForward atBot (𝓝 a) ∧ Tendsto νForward atTop (𝓝 b) ∧
      Tendsto (deriv νForward) atBot (𝓝 0) ∧ Tendsto (deriv νForward) atTop (𝓝 0) ∧
      Tendsto νBackward atBot (𝓝 b) ∧ Tendsto νBackward atTop (𝓝 a) ∧
      Tendsto (deriv νBackward) atBot (𝓝 0) ∧ Tendsto (deriv νBackward) atTop (𝓝 0) ∧
      (∀ s, κ (νForward s) * deriv (deriv νForward) s =
        deriv r (νForward s) - (deriv κ (νForward s) / 2) * (deriv νForward s) ^ 2 -
          deriv (kortewegRelTerm m c) (νForward s)) ∧
      (∀ s, κ (νBackward s) * deriv (deriv νBackward) s =
        deriv r (νBackward s) - (deriv κ (νBackward s) / 2) * (deriv νBackward s) ^ 2 -
          deriv (kortewegRelTerm m c) (νBackward s)) := by
  let V := kortewegPhaseSpeed r κ m c q1
  have hV_C2 : ContDiffOn ℝ 2 V (Ioo a b) :=
    contDiffOn_kortewegPhaseSpeed hr_reg hκ_reg hκ_pos ha_pos hbarrier
  have hV_pos : ∀ x ∈ Ioo a b, 0 < V x := fun x hx ↦
    kortewegPhaseSpeed_pos (hκ_pos x (ha_pos.trans hx.1)) (hbarrier x hx)
  have hV_inv_cont : ContinuousOn (fun u ↦ (V u)⁻¹) (Ioo a b) :=
    hV_C2.continuousOn.inv₀ fun x hx ↦ (hV_pos x hx).ne'
  let x₀ := (a + b) / 2
  have hx₀_mem : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  let T : ℝ → ℝ := fun x ↦ ∫ u in x₀..x, (V u)⁻¹
  have hT_deriv : ∀ x ∈ Ioo a b, HasDerivAt T (V x)⁻¹ x := fun x hx ↦ by
    have huIcc : uIcc x₀ x ⊆ Ioo a b := fun u hu ↦
      ⟨(lt_min hx₀_mem.1 hx.1).trans_le hu.1, hu.2.trans_lt (max_lt hx₀_mem.2 hx.2)⟩
    exact intervalIntegral.integral_hasDerivAt_right
      (hV_inv_cont.mono huIcc).intervalIntegrable
      (hV_inv_cont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hV_inv_cont.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hT_cont : ContinuousOn T (Ioo a b) := fun x hx ↦
    (hT_deriv x hx).continuousAt.continuousWithinAt
  have hT_mono : StrictMonoOn T (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b) hT_cont fun x hx ↦ by
      rw [interior_Ioo] at hx; rw [(hT_deriv x hx).deriv]; exact inv_pos.mpr (hV_pos x hx)
  obtain ⟨hT_bot, hT_top⟩ :=
    tendsto_quadratureTime_endpoints hr_reg hκ_reg hκ_pos ha_pos hab hja hjb hdja hdjb hbarrier
  change Tendsto T (𝓝[>] a) atBot at hT_bot
  change Tendsto T (𝓝[<] b) atTop at hT_top
  have hT_surj : ∀ s : ℝ, ∃ x ∈ Ioo a b, T x = s := fun s ↦ by
    obtain ⟨x₁, hx₁_le, hx₁_mem⟩ :=
      ((Filter.tendsto_atBot.mp hT_bot (s - 1)).and (Ioo_mem_nhdsGT hab)).exists
    obtain ⟨x₂, hx₂_ge, hx₂_mem⟩ :=
      ((Filter.tendsto_atTop.mp hT_top (s + 1)).and (Ioo_mem_nhdsLT hab)).exists
    have hx₁₂ : x₁ ≤ x₂ := by
      by_contra! hgt
      have := hT_mono hx₂_mem hx₁_mem hgt
      linarith
    obtain ⟨x, hx_Icc, hTx⟩ := intermediate_value_Icc hx₁₂
      (hT_cont.mono fun u hu ↦ ⟨hx₁_mem.1.trans_le hu.1, hu.2.trans_lt hx₂_mem.2⟩)
      (show s ∈ Icc (T x₁) (T x₂) from ⟨by linarith, by linarith⟩)
    exact ⟨x, ⟨hx₁_mem.1.trans_le hx_Icc.1, hx_Icc.2.trans_lt hx₂_mem.2⟩, hTx⟩
  let νF : ℝ → ℝ := fun s ↦ Classical.choose (hT_surj s)
  have hνF_spec : ∀ s : ℝ, νF s ∈ Ioo a b ∧ T (νF s) = s := fun s ↦
    Classical.choose_spec (hT_surj s)
  have hνF_mem : ∀ s : ℝ, νF s ∈ Ioo a b := fun s ↦ (hνF_spec s).1
  have hT_νF : ∀ s : ℝ, T (νF s) = s := fun s ↦ (hνF_spec s).2
  have hνF_mono : StrictMono νF := fun s₁ s₂ hlt ↦ by
    by_contra! hle
    have := hT_mono.monotoneOn (hνF_mem s₂) (hνF_mem s₁) hle
    linarith [hT_νF s₁, hT_νF s₂]
  have hνF_cont : Continuous νF := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [ContinuousAt, tendsto_order]
    refine ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩
    · let y₁ := max ((a + νF s₀) / 2) x₁
      have hy₁_mem : y₁ ∈ Ioo a b :=
        ⟨lt_of_lt_of_le (by linarith [(hνF_mem s₀).1]) (le_max_left _ _),
          (max_lt (by linarith [(hνF_mem s₀).1]) hx₁).trans (hνF_mem s₀).2⟩
      have hy₁_lt : y₁ < νF s₀ := max_lt (by linarith [(hνF_mem s₀).1]) hx₁
      have hTy₁ : T y₁ < s₀ := hT_νF s₀ ▸ hT_mono hy₁_mem (hνF_mem s₀) hy₁_lt
      filter_upwards [Ioi_mem_nhds hTy₁] with s hs
      have hlt_y₁ : y₁ < νF s := by
        by_contra! hle
        linarith [hT_mono.monotoneOn (hνF_mem s) hy₁_mem hle, hT_νF s, mem_Ioi.mp hs]
      exact (le_max_right _ _).trans_lt hlt_y₁
    · let y₂ := min ((νF s₀ + b) / 2) x₂
      have hy₂_gt : νF s₀ < y₂ := lt_min (by linarith [(hνF_mem s₀).2]) hx₂
      have hy₂_mem : y₂ ∈ Ioo a b :=
        ⟨(hνF_mem s₀).1.trans hy₂_gt,
          lt_of_le_of_lt (min_le_left _ _) (by linarith [(hνF_mem s₀).2])⟩
      have hTy₂ : s₀ < T y₂ := hT_νF s₀ ▸ hT_mono (hνF_mem s₀) hy₂_mem hy₂_gt
      filter_upwards [Iio_mem_nhds hTy₂] with s hs
      have hgt_y₂ : νF s < y₂ := by
        by_contra! hge
        linarith [hT_mono.monotoneOn hy₂_mem (hνF_mem s) hge, hT_νF s, mem_Iio.mp hs]
      exact hgt_y₂.trans_le (min_le_right _ _)
  have hνF_hasDeriv : ∀ s : ℝ, HasDerivAt νF (V (νF s)) s := fun s ↦ by
    have hinv := HasDerivAt.of_local_left_inverse hνF_cont.continuousAt
      (hT_deriv (νF s) (hνF_mem s)) (inv_ne_zero (hV_pos (νF s) (hνF_mem s)).ne')
      (Filter.Eventually.of_forall hT_νF)
    rwa [inv_inv] at hinv
  have hνF_deriv : ∀ s : ℝ, deriv νF s = V (νF s) := fun s ↦ (hνF_hasDeriv s).deriv
  have hνF_diff : Differentiable ℝ νF := fun s ↦ (hνF_hasDeriv s).differentiableAt
  have hνF_C1 : ContDiff ℝ 1 νF := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hνF_diff, by simp, ?_⟩
    rw [funext hνF_deriv]; simp only [Nat.cast_zero, contDiff_zero]
    exact hV_C2.continuousOn.comp_continuous hνF_cont hνF_mem
  have hνF_C2 : ContDiff ℝ 2 νF := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hνF_diff, by simp, ?_⟩
    rw [funext hνF_deriv, contDiff_iff_contDiffAt]
    exact fun s ↦ ((hV_C2.of_le (by norm_num)).contDiffAt
      (isOpen_Ioo.mem_nhds (hνF_mem s))).comp s hνF_C1.contDiffAt
  have hνF_C3 : ContDiff ℝ 3 νF := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hνF_diff, by simp, ?_⟩
    rw [funext hνF_deriv, contDiff_iff_contDiffAt]
    exact fun s ↦ (hV_C2.contDiffAt (isOpen_Ioo.mem_nhds (hνF_mem s))).comp s hνF_C2.contDiffAt
  have hνF_bot : Tendsto νF atBot (𝓝 a) := by
    rw [tendsto_order]
    refine ⟨fun x₁ hx₁ ↦ Filter.Eventually.of_forall fun s ↦ hx₁.trans (hνF_mem s).1,
      fun x₂ hx₂ ↦ ?_⟩
    let y := min x₀ x₂
    have hy_mem : y ∈ Ioo a b :=
      ⟨lt_min hx₀_mem.1 hx₂, (min_le_left _ _).trans_lt hx₀_mem.2⟩
    filter_upwards [Iio_mem_atBot (T y)] with s hs
    have hlt : νF s < y := by
      by_contra! hge
      linarith [hT_mono.monotoneOn hy_mem (hνF_mem s) hge, hT_νF s, mem_Iio.mp hs]
    exact hlt.trans_le (min_le_right _ _)
  have hνF_top : Tendsto νF atTop (𝓝 b) := by
    rw [tendsto_order]
    refine ⟨fun x₁ hx₁ ↦ ?_,
      fun x₂ hx₂ ↦ Filter.Eventually.of_forall fun s ↦ (hνF_mem s).2.trans hx₂⟩
    let y := max x₀ x₁
    have hy_mem : y ∈ Ioo a b :=
      ⟨hx₀_mem.1.trans_le (le_max_left _ _), max_lt hx₀_mem.2 hx₁⟩
    filter_upwards [Ioi_mem_atTop (T y)] with s hs
    have hgt : y < νF s := by
      by_contra! hle
      linarith [hT_mono.monotoneOn (hνF_mem s) hy_mem hle, hT_νF s, mem_Ioi.mp hs]
    exact (le_max_right _ _).trans_lt hgt
  obtain ⟨_, _, _, hV_lim_a, hV_lim_b, _, _⟩ :=
    levelSet_kortewegFirstIntegral_curves_of_barrier hr_reg hκ_reg hκ_pos ha_pos hab
      hja hjb hbarrier
  have hdνF_bot : Tendsto (deriv νF) atBot (𝓝 0) := by
    rw [funext hνF_deriv]
    exact hV_lim_a.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hνF_bot, Filter.Eventually.of_forall fun s ↦ (hνF_mem s).1⟩)
  have hdνF_top : Tendsto (deriv νF) atTop (𝓝 0) := by
    rw [funext hνF_deriv]
    exact hV_lim_b.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hνF_top, Filter.Eventually.of_forall fun s ↦ (hνF_mem s).2⟩)
  have hV_diff : DifferentiableOn ℝ V (Ioo a b) :=
    (hV_C2.of_le (by norm_num)).differentiableOn one_ne_zero
  have hr_diff : DifferentiableOn ℝ r (Ioi 0) :=
    (hr_reg.of_le (by norm_num)).differentiableOn one_ne_zero
  have hκ_diff : DifferentiableOn ℝ κ (Ioi 0) :=
    (hκ_reg.of_le (by norm_num)).differentiableOn one_ne_zero
  have hV_ode_id : ∀ ν ∈ Ioo a b,
      κ ν * (deriv V ν * V ν) =
        deriv r ν - (deriv κ ν / 2) * (V ν) ^ 2 - deriv (kortewegRelTerm m c) ν := fun ν hν ↦ by
    have hν_pos : 0 < ν := ha_pos.trans hν.1
    have hκν : DifferentiableAt ℝ κ ν := hκ_diff.differentiableAt (isOpen_Ioi.mem_nhds hν_pos)
    have hrν : DifferentiableAt ℝ r ν := hr_diff.differentiableAt (isOpen_Ioi.mem_nhds hν_pos)
    have hVν : DifferentiableAt ℝ V ν := hV_diff.differentiableAt (isOpen_Ioo.mem_nhds hν)
    have hev : (fun u ↦ κ u * (V u) ^ 2) =ᶠ[𝓝 ν]
        fun u ↦ 2 * (kortewegPotential1D r m c u + q1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hν] with u hu
      have hκu : 0 < κ u := hκ_pos u (ha_pos.trans hu.1)
      rw [kortewegPhaseSpeed_sq hκu (hbarrier u hu).le, mul_div_cancel₀ _ hκu.ne']
    have hd_lhs : HasDerivAt (fun u ↦ κ u * (V u) ^ 2)
        (deriv κ ν * (V ν) ^ 2 + κ ν * (2 * V ν * deriv V ν)) ν :=
      (hκν.hasDerivAt.mul (hVν.hasDerivAt.pow 2)).congr_deriv (by simp)
    have hd_rhs : HasDerivAt (fun u ↦ 2 * (kortewegPotential1D r m c u + q1))
        (2 * (deriv r ν - deriv (kortewegRelTerm m c) ν)) ν := by
      have hj_d : HasDerivAt (kortewegPotential1D r m c)
          (deriv r ν - deriv (kortewegRelTerm m c) ν) ν :=
        hrν.hasDerivAt.sub ((hasDerivAt_kortewegRelTerm hν_pos).congr_deriv
          (deriv_kortewegRelTerm hν_pos).symm)
      exact ((hj_d.add_const q1).const_mul 2)
    have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    linarith
  have hd2_F_all : ∀ s : ℝ, HasDerivAt (deriv νF) (deriv V (νF s) * V (νF s)) s := fun s ↦ by
    rw [funext hνF_deriv]
    exact ((hV_diff.differentiableAt (isOpen_Ioo.mem_nhds (hνF_mem s))).hasDerivAt).comp s
      (hνF_hasDeriv s)
  have hode_F : ∀ s : ℝ, κ (νF s) * deriv (deriv νF) s =
      deriv r (νF s) - (deriv κ (νF s) / 2) * (deriv νF s) ^ 2 -
        deriv (kortewegRelTerm m c) (νF s) := fun s ↦ by
    rw [(hd2_F_all s).deriv, hνF_deriv s]
    exact hV_ode_id (νF s) (hνF_mem s)
  let νB : ℝ → ℝ := fun s ↦ νF (-s)
  have hνB_C3 : ContDiff ℝ 3 νB := hνF_C3.comp contDiff_neg
  have hνB_anti : StrictAnti νB := fun s₁ s₂ hlt ↦ hνF_mono (neg_lt_neg hlt)
  have hνB_mem : ∀ s : ℝ, νB s ∈ Ioo a b := fun s ↦ hνF_mem (-s)
  have hνB_hasDeriv : ∀ s : ℝ, HasDerivAt νB (-V (νF (-s))) s := fun s ↦
    ((hνF_hasDeriv (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
  have hνB_deriv : ∀ s : ℝ, deriv νB s = -V (νB s) := fun s ↦ (hνB_hasDeriv s).deriv
  have hνB_d_eq : deriv νB = fun t ↦ -deriv νF (-t) := by
    ext t; rw [hνB_deriv t, hνF_deriv (-t)]
  have hode_B : ∀ s : ℝ, κ (νB s) * deriv (deriv νB) s =
      deriv r (νB s) - (deriv κ (νB s) / 2) * (deriv νB s) ^ 2 -
        deriv (kortewegRelTerm m c) (νB s) := fun s ↦ by
    have hd2_B : HasDerivAt (deriv νB) (deriv V (νF (-s)) * V (νF (-s))) s := by
      rw [hνB_d_eq]
      exact (((hd2_F_all (-s)).comp s (hasDerivAt_id s).neg).neg).congr_deriv (by ring)
    rw [hd2_B.deriv, hνB_deriv s, neg_sq]
    exact hV_ode_id (νB s) (hνB_mem s)
  refine ⟨νF, νB, hνF_C3, hνB_C3, hνF_mono, hνB_anti, hνF_mem, hνB_mem,
    fun s ↦ hνF_deriv s ▸ hV_pos (νF s) (hνF_mem s),
    fun s ↦ hνB_deriv s ▸ neg_lt_zero.mpr (hV_pos (νB s) (hνB_mem s)),
    hνF_deriv, hνB_deriv, hνF_bot, hνF_top, hdνF_bot, hdνF_top,
    hνF_top.comp tendsto_neg_atBot_atTop, hνF_bot.comp tendsto_neg_atTop_atBot,
    by rw [hνB_d_eq]; simpa using (hdνF_top.comp tendsto_neg_atBot_atTop).neg,
    by rw [hνB_d_eq]; simpa using (hdνF_bot.comp tendsto_neg_atTop_atBot).neg,
    hode_F, hode_B⟩

end Papers.arxiv_2308_12135

end
