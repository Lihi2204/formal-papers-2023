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

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2308_12135.MaxwellStates
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Rankine–Hugoniot Self-Intersection Curve

Formalization of the Rankine–Hugoniot curve and its transverse self-intersection branch for small
mass/entropy flux (Lemma 4.2, `lines 512–547`) from Section 4.1 of
Heinrich Freistühler, *On Phase Boundaries in Relativistic Korteweg Fluids* (`arXiv:2308.12135v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `rkCurve`, `rkCurve_def`, `rkCurve_zero`, `rkCurve_eq_iff_reducedRH`: the Rankine–Hugoniot curve
  $X_m(\nu) = \bigl((r'(\nu))^2(1 + m^2/\nu^2),\, \check p(\nu) + (r'(\nu)/\nu)m^2\bigr)$.
- `rkCurveDerivNu`, `rkCurveDerivNu_def`, `rkCurveDerivNu_zero`, `hasDerivAt_rkCurve_nu`:
  analytical $\nu$-derivative $X_m'(\nu)$ on $(0, \infty)$.
- `rkTransverseDet`, `rkTransverseDet_def`, `rkTransverseDet_zero_of_deriv_eq`: $2 \times 2$
  transversality determinant $\det(X_m'(\nu_1), X_m'(\nu_2))$.
- `exists_rkSelfIntersectionBranch` (Lemma 4.2): existence, continuity, and local
  uniqueness of the transverse self-intersection branches $\nu^\pm(m)$ and Rankine–Hugoniot
  parameters $(c(m), q^1(m))$ for $m \in [0, \bar m]$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12135

open Filter Set Topology

section SelfIntersectionCurve

/-- Rankine–Hugoniot curve
$X_m(\nu) = \bigl((r'(\nu))^2(1 + m^2/\nu^2),\, \check p(\nu) + (r'(\nu)/\nu)m^2\bigr)$. -/
def rkCurve (r : ℝ → ℝ) (m ν : ℝ) : ℝ × ℝ :=
  ((deriv r ν) ^ 2 * (1 + m ^ 2 / ν ^ 2),
    barotropicPressure r ν + (deriv r ν / ν) * m ^ 2)

/-- Definitional unfolding lemma for `rkCurve`. -/
theorem rkCurve_def (r : ℝ → ℝ) (m ν : ℝ) :
    rkCurve r m ν =
      ((deriv r ν) ^ 2 * (1 + m ^ 2 / ν ^ 2),
        barotropicPressure r ν + (deriv r ν / ν) * m ^ 2) :=
  rfl

/-- Zero-flux specialization $X_0(\nu) = ((r'(\nu))^2, \check p(\nu))$. -/
@[simp, grind =]
theorem rkCurve_zero (r : ℝ → ℝ) (ν : ℝ) :
    rkCurve r 0 ν = ((deriv r ν) ^ 2, barotropicPressure r ν) := by
  simp [rkCurve_def]

/-- Characterization of `rkCurve r m ν = (c ^ 2, q1)` in terms of `reducedRH`. -/
theorem rkCurve_eq_iff_reducedRH (r : ℝ → ℝ) (m c q1 ν : ℝ) :
    rkCurve r m ν = (c ^ 2, q1) ↔ reducedRH r m c q1 ν := by
  rw [rkCurve_def, reducedRH_def, Prod.mk.injEq]

/-- Analytical $\nu$-derivative $X_m'(\nu)$ of `rkCurve r m` for $\nu > 0$. -/
def rkCurveDerivNu (r : ℝ → ℝ) (m ν : ℝ) : ℝ × ℝ :=
  (2 * deriv r ν * deriv (deriv r) ν * (1 + m ^ 2 / ν ^ 2) +
      (deriv r ν) ^ 2 * (-2 * m ^ 2 / ν ^ 3),
    ν * deriv (deriv r) ν +
      ((deriv (deriv r) ν * ν - deriv r ν) / ν ^ 2) * m ^ 2)

/-- Definitional unfolding lemma for `rkCurveDerivNu`. -/
theorem rkCurveDerivNu_def (r : ℝ → ℝ) (m ν : ℝ) :
    rkCurveDerivNu r m ν =
      (2 * deriv r ν * deriv (deriv r) ν * (1 + m ^ 2 / ν ^ 2) +
          (deriv r ν) ^ 2 * (-2 * m ^ 2 / ν ^ 3),
        ν * deriv (deriv r) ν +
          ((deriv (deriv r) ν * ν - deriv r ν) / ν ^ 2) * m ^ 2) :=
  rfl

/-- Zero-flux specialization $X_0'(\nu) = (2 r'(\nu) r''(\nu), \nu r''(\nu))$. -/
@[simp, grind =]
theorem rkCurveDerivNu_zero (r : ℝ → ℝ) (ν : ℝ) :
    rkCurveDerivNu r 0 ν =
      (2 * deriv r ν * deriv (deriv r) ν, ν * deriv (deriv r) ν) := by
  simp [rkCurveDerivNu_def]

/-- `rkCurve r m` has $\nu$-derivative `rkCurveDerivNu r m ν` at every $\nu > 0$. -/
theorem hasDerivAt_rkCurve_nu {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
    (m : ℝ) {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (rkCurve r m) (rkCurveDerivNu r m ν) ν := by
  have hdr : HasDerivAt (deriv r) (deriv (deriv r) ν) ν :=
    (differentiableAt_deriv_of_vdW (νA := νA) (νB := νB) hν).hasDerivAt
  have hp : HasDerivAt (barotropicPressure r) (ν * deriv (deriv r) ν) ν :=
    hasDerivAt_barotropicPressure (νA := νA) (νB := νB) hν
  have hν2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ν ^ (2 - 1)) ν := hasDerivAt_pow 2 ν
  have hinv2 : HasDerivAt (fun x : ℝ ↦ m ^ 2 / x ^ 2)
      ((0 * ν ^ 2 - m ^ 2 * (2 * ν ^ (2 - 1))) / (ν ^ 2) ^ 2) ν :=
    (hasDerivAt_const ν (m ^ 2)).fun_div hν2 (pow_ne_zero 2 hν.ne')
  have h1 : HasDerivAt (fun x ↦ (deriv r x) ^ 2 * (1 + m ^ 2 / x ^ 2))
      (2 * deriv r ν * deriv (deriv r) ν * (1 + m ^ 2 / ν ^ 2) +
        (deriv r ν) ^ 2 * (-2 * m ^ 2 / ν ^ 3)) ν := by
    have hd_sq : HasDerivAt (fun x ↦ (deriv r x) ^ 2) (2 * deriv r ν * deriv (deriv r) ν) ν := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdr.fun_pow 2
    refine (hd_sq.fun_mul ((hasDerivAt_const ν 1).fun_add hinv2)).congr_deriv ?_
    field_simp [hν.ne']
    ring
  have h2 : HasDerivAt (fun x ↦ barotropicPressure r x + (deriv r x / x) * m ^ 2)
      (ν * deriv (deriv r) ν + ((deriv (deriv r) ν * ν - deriv r ν) / ν ^ 2) * m ^ 2) ν := by
    have hdiv : HasDerivAt (fun x ↦ deriv r x / x)
        ((deriv (deriv r) ν * ν - deriv r ν * 1) / ν ^ 2) ν :=
      hdr.fun_div (hasDerivAt_id ν) hν.ne'
    refine (hp.fun_add (hdiv.mul_const (m ^ 2))).congr_deriv ?_
    ring
  exact HasDerivAt.prodMk h1 h2

/-- $2 \times 2$ transversality determinant $\det\bigl(X_m'(\nu_1), X_m'(\nu_2)\bigr)$ of the
tangent vectors to `rkCurve r m` at $\nu_1$ and $\nu_2$. -/
def rkTransverseDet (r : ℝ → ℝ) (m ν₁ ν₂ : ℝ) : ℝ :=
  (rkCurveDerivNu r m ν₁).1 * (rkCurveDerivNu r m ν₂).2 -
    (rkCurveDerivNu r m ν₁).2 * (rkCurveDerivNu r m ν₂).1

/-- Definitional unfolding lemma for `rkTransverseDet`. -/
theorem rkTransverseDet_def (r : ℝ → ℝ) (m ν₁ ν₂ : ℝ) :
    rkTransverseDet r m ν₁ ν₂ =
      (rkCurveDerivNu r m ν₁).1 * (rkCurveDerivNu r m ν₂).2 -
        (rkCurveDerivNu r m ν₁).2 * (rkCurveDerivNu r m ν₂).1 :=
  rfl

/-- At $m = 0$ with $r'(\nu_1) = r'(\nu_2) = c$, the transversality determinant factors as
$2 c\, r''(\nu_1)\, r''(\nu_2)\, (\nu_2 - \nu_1)$. -/
theorem rkTransverseDet_zero_of_deriv_eq {r : ℝ → ℝ} {c ν₁ ν₂ : ℝ}
    (h1 : deriv r ν₁ = c) (h2 : deriv r ν₂ = c) :
    rkTransverseDet r 0 ν₁ ν₂ =
      2 * c * deriv (deriv r) ν₁ * deriv (deriv r) ν₂ * (ν₂ - ν₁) := by
  rw [rkTransverseDet_def, rkCurveDerivNu_zero, rkCurveDerivNu_zero, h1, h2]
  ring

private lemma contDiffAt_rkCurve_joint {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
    {m ν : ℝ} (hν : 0 < ν) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ rkCurve r p.1 p.2) (m, ν) := by
  have hr2 : ContDiffOn ℝ 2 r (Ioi 0) := IsVanDerWaalsEOS.contDiffOn_two
  have hdr1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) :=
    hr2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h_m : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1) (m, ν) := contDiffAt_fst
  have h_ν : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.2) (m, ν) := contDiffAt_snd
  have h_r : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ r p.2) (m, ν) :=
    ContDiffAt.comp (m, ν) ((hr2.of_le (by norm_num)).contDiffAt (isOpen_Ioi.mem_nhds hν)) h_ν
  have h_dr : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ deriv r p.2) (m, ν) :=
    ContDiffAt.comp (m, ν) (hdr1.contDiffAt (isOpen_Ioi.mem_nhds hν)) h_ν
  have h_p : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ barotropicPressure r p.2) (m, ν) := by
    have hfun : (fun p : ℝ × ℝ ↦ barotropicPressure r p.2) =
        fun p : ℝ × ℝ ↦ p.2 * deriv r p.2 - r p.2 :=
      funext fun p ↦ barotropicPressure_def r p.2
    rw [hfun]
    exact (h_ν.mul h_dr).sub h_r
  have h1 : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ (deriv r p.2) ^ 2 * (1 + p.1 ^ 2 / p.2 ^ 2)) (m, ν) :=
    (h_dr.pow 2).mul (contDiffAt_const.add ((h_m.pow 2).div (h_ν.pow 2) (pow_ne_zero 2 hν.ne')))
  have h2 : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ barotropicPressure r p.2 + (deriv r p.2 / p.2) * p.1 ^ 2) (m, ν) :=
    h_p.add ((h_dr.div h_ν hν.ne').mul (h_m.pow 2))
  exact h1.prodMk h2

private lemma hasFDerivAt_rkCurve_at_zero {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
    {ν : ℝ} (hν : 0 < ν) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ rkCurve r p.1 p.2)
      ((rkCurveDerivNu r 0 ν).1 • ContinuousLinearMap.snd ℝ ℝ ℝ |>.prod
        ((rkCurveDerivNu r 0 ν).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, ν) := by
  have hd_m : HasDerivAt (fun m : ℝ ↦ rkCurve r m ν) (0, 0) 0 := by
    have hm2 : HasDerivAt (fun m : ℝ ↦ m ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
    have h1 : HasDerivAt (fun m : ℝ ↦ (deriv r ν) ^ 2 * (1 + m ^ 2 / ν ^ 2)) 0 0 :=
      (((hm2.div_const (ν ^ 2)).const_add 1).const_mul ((deriv r ν) ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun m : ℝ ↦ barotropicPressure r ν + (deriv r ν / ν) * m ^ 2) 0 0 :=
      ((hm2.const_mul (deriv r ν / ν)).const_add (barotropicPressure r ν)).congr_deriv (by ring)
    exact HasDerivAt.prodMk h1 h2
  have hd_ν : HasDerivAt (fun x : ℝ ↦ rkCurve r 0 x) (rkCurveDerivNu r 0 ν) ν :=
    hasDerivAt_rkCurve_nu (r := r) (νA := νA) (νB := νB) 0 hν
  have hcont := contDiffAt_rkCurve_joint (r := r) (νA := νA) (νB := νB) (m := 0) hν
  have hfderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ rkCurve r p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ rkCurve r p.1 p.2) (0, ν)) (0, ν) :=
    (hcont.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : fderiv ℝ (fun p : ℝ × ℝ ↦ rkCurve r p.1 p.2) (0, ν) (1, 0) = (0, 0) := by
    have hc := hfderiv.comp_hasDerivAt 0
      (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const 0 ν))
    exact hc.unique hd_m
  have h2 : fderiv ℝ (fun p : ℝ × ℝ ↦ rkCurve r p.1 p.2) (0, ν) (0, 1) = rkCurveDerivNu r 0 ν := by
    have hc := hfderiv.comp_hasDerivAt ν
      (HasDerivAt.prodMk (hasDerivAt_const ν (0 : ℝ)) (hasDerivAt_id ν))
    exact hc.unique hd_ν
  refine hfderiv.congr_fderiv (ContinuousLinearMap.ext fun ⟨dm, dν⟩ ↦ ?_)
  have hlin : (dm, dν) = dm • ((1 : ℝ), (0 : ℝ)) + dν • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hlin, map_add, map_smul, map_smul, h1, h2]
  ext <;> simp [smul_eq_mul, mul_comm]

private lemma continuousAt_rkCurveDerivNu {r : ℝ → ℝ} {νA νB : ℝ} [IsVanDerWaalsEOS r νA νB]
    {m ν : ℝ} (hν : 0 < ν) :
    ContinuousAt (fun p : ℝ × ℝ ↦ rkCurveDerivNu r p.1 p.2) (m, ν) := by
  have hdr1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) :=
    (IsVanDerWaalsEOS.contDiffOn_two (r := r)).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdr2 : ContinuousOn (deriv (deriv r)) (Ioi 0) :=
    (hdr1.deriv_of_isOpen (m := 0) (n := 1) isOpen_Ioi (by norm_num)).continuousOn
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ deriv r p.2) (m, ν) :=
    ContinuousAt.comp (g := deriv r) (f := Prod.snd)
      ((continuousOn_deriv_of_vdW (νA := νA) (νB := νB)).continuousAt (isOpen_Ioi.mem_nhds hν))
      continuousAt_snd
  have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv r) p.2) (m, ν) :=
    ContinuousAt.comp (g := deriv (deriv r)) (f := Prod.snd)
      (hdr2.continuousAt (isOpen_Ioi.mem_nhds hν)) continuousAt_snd
  have hfun : (fun p : ℝ × ℝ ↦ rkCurveDerivNu r p.1 p.2) =
      fun p ↦ (2 * deriv r p.2 * deriv (deriv r) p.2 * (1 + p.1 ^ 2 / p.2 ^ 2) +
          (deriv r p.2) ^ 2 * (-2 * p.1 ^ 2 / p.2 ^ 3),
        p.2 * deriv (deriv r) p.2 +
          ((deriv (deriv r) p.2 * p.2 - deriv r p.2) / p.2 ^ 2) * p.1 ^ 2) :=
    funext fun p ↦ rkCurveDerivNu_def r p.1 p.2
  rw [hfun]
  refine (((continuousAt_const.mul h1).mul h2).mul (continuousAt_const.add
    ((continuousAt_fst.pow 2).div (continuousAt_snd.pow 2) (pow_ne_zero 2 hν.ne'))) |>.add
    ((h1.pow 2).mul ((continuousAt_const.mul (continuousAt_fst.pow 2)).div
      (continuousAt_snd.pow 3) (pow_ne_zero 3 hν.ne')))).prodMk ?_
  exact (continuousAt_snd.mul h2).add
    ((((h2.mul continuousAt_snd).sub h1).div (continuousAt_snd.pow 2)
      (pow_ne_zero 2 hν.ne')).mul (continuousAt_fst.pow 2))

private def invertibleLinearProd (a11 a12 a21 a22 : ℝ)
    (hdet : a11 * a22 - a12 * a21 ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let Δ := a11 * a22 - a12 * a21
  have hΔ : Δ ≠ 0 := hdet
  { toFun := fun v ↦ (a11 * v.1 + a12 * v.2, a21 * v.1 + a22 * v.2)
    map_add' := fun u v ↦ by ext <;> simp <;> ring
    map_smul' := fun c v ↦ by ext <;> simp <;> ring
    invFun := fun w ↦ ((a22 * w.1 - a12 * w.2) / Δ, (-a21 * w.1 + a11 * w.2) / Δ)
    left_inv := fun v ↦ by ext <;> dsimp only <;> field_simp [hΔ] <;> ring
    right_inv := fun w ↦ by ext <;> dsimp only <;> field_simp [hΔ] <;> ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- Transverse self-intersection branch of the Rankine–Hugoniot curve for small flux $m \ge 0$ on
a van der Waals equation of state with vapor pressure reachability: there exist $\bar m > 0$ and
unique continuous branches $m \mapsto \nu^\pm(m)$ on $[0, \bar m]$ anchored at the Maxwell states
$(\nu_0^-, \nu_0^+)$ such that $X_m$ intersects itself transversely at
$X_m(\nu^-(m)) = X_m(\nu^+(m)) = ((c(m))^2, q^1(m))$. -/
theorem exists_rkSelfIntersectionBranch {r : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν) :
    let ν₀L := maxwellLiquidDensity r νA νB hvapor
    let ν₀R := maxwellVaporDensity r νA νB hvapor
    ∃ (mBar : ℝ) (νMinus νPlus c q1 : ℝ → ℝ),
      0 < mBar ∧
      ContinuousOn νMinus (Icc 0 mBar) ∧
      ContinuousOn νPlus (Icc 0 mBar) ∧
      ContinuousOn c (Icc 0 mBar) ∧
      ContinuousOn q1 (Icc 0 mBar) ∧
      νMinus 0 = ν₀L ∧
      νPlus 0 = ν₀R ∧
      (∀ m ∈ Icc 0 mBar,
        νMinus m ∈ Ioo 0 νA ∧
        νPlus m ∈ Ioi νB ∧
        rkCurve r m (νMinus m) = rkCurve r m (νPlus m) ∧
        rkTransverseDet r m (νMinus m) (νPlus m) ≠ 0 ∧
        0 < c m ∧
        0 < q1 m ∧
        reducedRH r m (c m) (q1 m) (νMinus m) ∧
        reducedRH r m (c m) (q1 m) (νPlus m)) ∧
      (∃ δ > 0, ∀ m ∈ Icc 0 mBar, ∀ ν₁ ν₂ : ℝ,
        dist ν₁ ν₀L < δ → dist ν₂ ν₀R < δ →
        rkCurve r m ν₁ = rkCurve r m ν₂ → ν₁ = νMinus m ∧ ν₂ = νPlus m) := by
  intro ν₀L ν₀R
  have hνA : 0 < νA := IsVanDerWaalsEOS.hνA r
  have hAB : νA < νB := IsVanDerWaalsEOS.hAB r
  set c₀ := maxwellSoundIndex r νA νB hvapor
  set q₁₀ := maxwellMomentumFlux r νA νB hvapor
  have hc₀ : 0 < c₀ := maxwellSoundIndex_pos hvapor
  have hν₀L : ν₀L ∈ Ioo 0 νA := maxwellLiquidDensity_mem hvapor
  have hν₀R : ν₀R ∈ Ioi νB := maxwellVaporDensity_mem hvapor
  have hν₀R_pos : 0 < ν₀R := (hνA.trans hAB).trans hν₀R
  have hd_eq := maxwellStates_deriv_eq hvapor
  have hp_eq := maxwellStates_pressure_eq hvapor
  let leftFun : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x ↦ rkCurve r x.1 x.2.2 - rkCurve r x.1 x.2.1
  let rightFun : ℝ × (ℝ × ℝ) → ℝ := fun x ↦ x.1
  let pt : ℝ × (ℝ × ℝ) := (0, (ν₀L, ν₀R))
  have h2L_pos : 0 < deriv (deriv r) ν₀L := IsVanDerWaalsEOS.secondDeriv_pos_left ν₀L hν₀L
  have h2R_pos : 0 < deriv (deriv r) ν₀R := IsVanDerWaalsEOS.secondDeriv_pos_right ν₀R hν₀R
  have hdet0 :
      (-2 * c₀ * deriv (deriv r) ν₀L) * (ν₀R * deriv (deriv r) ν₀R) -
        (2 * c₀ * deriv (deriv r) ν₀R) * (-ν₀L * deriv (deriv r) ν₀L) ≠ 0 := by
    have hfac :
        (-2 * c₀ * deriv (deriv r) ν₀L) * (ν₀R * deriv (deriv r) ν₀R) -
          (2 * c₀ * deriv (deriv r) ν₀R) * (-ν₀L * deriv (deriv r) ν₀L) =
            -2 * c₀ * deriv (deriv r) ν₀L * deriv (deriv r) ν₀R * (ν₀R - ν₀L) := by ring
    rw [hfac]
    have hlt : ν₀L < ν₀R := hν₀L.2.trans (hAB.trans hν₀R)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₀.ne')
      h2L_pos.ne') h2R_pos.ne') (sub_ne_zero.mpr hlt.ne')
  let L_equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    invertibleLinearProd
      (-2 * c₀ * deriv (deriv r) ν₀L) (2 * c₀ * deriv (deriv r) ν₀R)
      (-ν₀L * deriv (deriv r) ν₀L) (ν₀R * deriv (deriv r) ν₀R) hdet0
  let leftDeriv : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
    L_equiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let rightDeriv : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hcont_left : ContDiffAt ℝ 1 leftFun pt := by
    have h_R : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) ↦ rkCurve r x.1 x.2.2) pt :=
      ContDiffAt.comp pt (contDiffAt_rkCurve_joint (r := r) (νA := νA) (νB := νB) (m := 0) hν₀R_pos)
        (contDiffAt_fst.prodMk (ContDiffAt.comp pt contDiffAt_snd contDiffAt_snd))
    have h_L : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) ↦ rkCurve r x.1 x.2.1) pt :=
      ContDiffAt.comp pt (contDiffAt_rkCurve_joint (r := r) (νA := νA) (νB := νB) (m := 0) hν₀L.1)
        (contDiffAt_fst.prodMk (ContDiffAt.comp pt contDiffAt_fst contDiffAt_snd))
    exact h_R.sub h_L
  have hfderiv_left : HasFDerivAt leftFun leftDeriv pt := by
    let projR : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x ↦ (x.1, x.2.2)
    let projL : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x ↦ (x.1, x.2.1)
    have hpR : HasFDerivAt projR
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) pt :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp pt hasFDerivAt_snd hasFDerivAt_snd)
    have hpL : HasFDerivAt projL
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) pt :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp pt hasFDerivAt_fst hasFDerivAt_snd)
    have h_R := HasFDerivAt.comp pt
      (hasFDerivAt_rkCurve_at_zero (r := r) (νA := νA) (νB := νB) hν₀R_pos) hpR
    have h_L := HasFDerivAt.comp pt
      (hasFDerivAt_rkCurve_at_zero (r := r) (νA := νA) (νB := νB) hν₀L.1) hpL
    refine (h_R.sub h_L).congr_fderiv (ContinuousLinearMap.ext fun ⟨dm, ⟨dν₁, dν₂⟩⟩ ↦ ?_)
    ext <;>
      simp [leftDeriv, L_equiv, invertibleLinearProd, rkCurveDerivNu_zero,
        show deriv r ν₀L = c₀ from hd_eq.1, show deriv r ν₀R = c₀ from hd_eq.2] <;> ring
  have hstrict_left : HasStrictFDerivAt leftFun leftDeriv pt :=
    hcont_left.hasStrictFDerivAt hfderiv_left one_ne_zero
  have hstrict_right : HasStrictFDerivAt rightFun rightDeriv pt :=
    hasStrictFDerivAt_fst
  have hrange_left : leftDeriv.range = ⊤ := by
    rw [eq_top_iff]; rintro w -; exact ⟨(0, L_equiv.symm w), by simp [leftDeriv]⟩
  have hrange_right : rightDeriv.range = ⊤ := by
    rw [eq_top_iff]; rintro m -; exact ⟨(m, (0, 0)), rfl⟩
  have hisCompl : IsCompl (LinearMap.ker (leftDeriv : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] (ℝ × ℝ)))
      (LinearMap.ker (rightDeriv : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] ℝ)) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot, leftDeriv, rightDeriv,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
      refine ⟨fun ⟨hL, hR⟩ ↦ Prod.ext hR (L_equiv.injective (by simpa using hL)),
        fun h ↦ by subst h; simp⟩
    · rw [codisjoint_iff, eq_top_iff]
      rintro x -
      rw [Submodule.mem_sup]
      exact ⟨(x.1, (0, 0)), by simp [leftDeriv], (0, x.2), by simp [rightDeriv], by ext <;> simp⟩
  let φ : ImplicitFunctionData ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ) ℝ :=
    { leftFun := leftFun
      leftDeriv := leftDeriv
      rightFun := rightFun
      rightDeriv := rightDeriv
      pt := pt
      hasStrictFDerivAt_leftFun := hstrict_left
      hasStrictFDerivAt_rightFun := hstrict_right
      range_leftDeriv := hrange_left
      range_rightDeriv := hrange_right
      isCompl_ker := hisCompl }
  have hleft_pt : φ.leftFun φ.pt = 0 := by
    dsimp only [φ, leftFun, pt]
    rw [rkCurve_zero, rkCurve_zero, show deriv r ν₀L = c₀ from hd_eq.1,
      show deriv r ν₀R = c₀ from hd_eq.2, show barotropicPressure r ν₀L = q₁₀ from hp_eq.1,
      show barotropicPressure r ν₀R = q₁₀ from hp_eq.2, sub_self]
  have hright_pt : φ.rightFun φ.pt = 0 := rfl
  let branch : ℝ → ℝ × ℝ := fun m ↦ (φ.implicitFunction 0 m).2
  let νMinus : ℝ → ℝ := fun m ↦ (branch m).1
  let νPlus : ℝ → ℝ := fun m ↦ (branch m).2
  let c : ℝ → ℝ := fun m ↦ Real.sqrt (rkCurve r m (νMinus m)).1
  let q1 : ℝ → ℝ := fun m ↦ (rkCurve r m (νMinus m)).2
  have hbranch0 : branch 0 = (ν₀L, ν₀R) := by
    have h0 : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt := by
      rw [φ.implicitFunction_apply, ← φ.toOpenPartialHomeomorph_apply]
      exact φ.toOpenPartialHomeomorph.left_inv φ.pt_mem_toOpenPartialHomeomorph_source
    rw [hleft_pt, hright_pt] at h0
    exact congrArg Prod.snd h0
  have hνM0 : νMinus 0 = ν₀L := congrArg Prod.fst hbranch0
  have hνP0 : νPlus 0 = ν₀R := congrArg Prod.snd hbranch0
  have hcont_imp : ContinuousAt (φ.implicitFunction 0) 0 := by
    have hd := φ.differentiableAt_implicitFunction
    rw [hleft_pt, hright_pt] at hd
    exact hd.continuousAt
  have hcont_νMinus0 : ContinuousAt νMinus 0 :=
    ContinuousAt.comp (g := Prod.fst) continuousAt_fst
      (ContinuousAt.comp (g := Prod.snd) continuousAt_snd hcont_imp)
  have hcont_νPlus0 : ContinuousAt νPlus 0 :=
    ContinuousAt.comp (g := Prod.snd) continuousAt_snd
      (ContinuousAt.comp (g := Prod.snd) continuousAt_snd hcont_imp)
  have hev_left : ∀ᶠ m in 𝓝 (0 : ℝ),
      rkCurve r m (νPlus m) - rkCurve r m (νMinus m) = 0 := by
    have h1 := φ.leftFun_implicitFunction
    rw [φ.prodFun_apply, hleft_pt, hright_pt] at h1
    have hmap : Tendsto (fun m : ℝ ↦ ((0 : ℝ × ℝ), m)) (𝓝 0) (𝓝 ((0 : ℝ × ℝ), (0 : ℝ))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have h1' := φ.rightFun_implicitFunction
    rw [φ.prodFun_apply, hleft_pt, hright_pt] at h1'
    filter_upwards [hmap.eventually h1, hmap.eventually h1'] with m hmL hmR
    change rkCurve r (φ.implicitFunction 0 m).1 (νPlus m) -
      rkCurve r (φ.implicitFunction 0 m).1 (νMinus m) = 0 at hmL
    change (φ.implicitFunction 0 m).1 = m at hmR
    rwa [hmR] at hmL
  have hev_inL : ∀ᶠ m in 𝓝 (0 : ℝ), νMinus m ∈ Ioo 0 νA :=
    hcont_νMinus0.eventually (isOpen_Ioo.mem_nhds (hνM0.symm ▸ hν₀L))
  have hev_inR : ∀ᶠ m in 𝓝 (0 : ℝ), νPlus m ∈ Ioi νB :=
    hcont_νPlus0.eventually (isOpen_Ioi.mem_nhds (hνP0.symm ▸ hν₀R))
  have hcont_det : ContinuousAt (fun m ↦ rkTransverseDet r m (νMinus m) (νPlus m)) 0 := by
    have hcont_dν : ContinuousAt (fun p : ℝ × ℝ ↦ rkCurveDerivNu r p.1 p.2) (0, νMinus 0) :=
      hνM0.symm ▸ continuousAt_rkCurveDerivNu (r := r) (νA := νA) (νB := νB) (m := 0) hν₀L.1
    have hcont_dνR : ContinuousAt (fun p : ℝ × ℝ ↦ rkCurveDerivNu r p.1 p.2) (0, νPlus 0) :=
      hνP0.symm ▸ continuousAt_rkCurveDerivNu (r := r) (νA := νA) (νB := νB) (m := 0) hν₀R_pos
    have h1 : ContinuousAt (fun m ↦ rkCurveDerivNu r m (νMinus m)) 0 :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ rkCurveDerivNu r p.1 p.2)
        (f := fun m : ℝ ↦ (m, νMinus m)) hcont_dν (continuousAt_id.prodMk hcont_νMinus0)
    have h2 : ContinuousAt (fun m ↦ rkCurveDerivNu r m (νPlus m)) 0 :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ rkCurveDerivNu r p.1 p.2)
        (f := fun m : ℝ ↦ (m, νPlus m)) hcont_dνR (continuousAt_id.prodMk hcont_νPlus0)
    exact ((ContinuousAt.comp (g := Prod.fst) continuousAt_fst h1).mul
      (ContinuousAt.comp (g := Prod.snd) continuousAt_snd h2)).sub
      ((ContinuousAt.comp (g := Prod.snd) continuousAt_snd h1).mul
        (ContinuousAt.comp (g := Prod.fst) continuousAt_fst h2))
  have hdet_at_0 : rkTransverseDet r 0 (νMinus 0) (νPlus 0) ≠ 0 := by
    rw [hνM0, hνP0, rkTransverseDet_zero_of_deriv_eq hd_eq.1 hd_eq.2]
    have hlt : ν₀L < ν₀R := hν₀L.2.trans (hAB.trans hν₀R)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₀.ne')
      h2L_pos.ne') h2R_pos.ne') (sub_ne_zero.mpr hlt.ne')
  have hev_det : ∀ᶠ m in 𝓝 (0 : ℝ), rkTransverseDet r m (νMinus m) (νPlus m) ≠ 0 :=
    hcont_det.eventually_ne hdet_at_0
  have hev_cont : ∀ᶠ m in 𝓝 (0 : ℝ), ContinuousAt (φ.implicitFunction 0) m := by
    have h0_mem : (φ.leftFun φ.pt, φ.rightFun φ.pt) ∈ φ.toOpenPartialHomeomorph.target :=
      φ.map_pt_mem_toOpenPartialHomeomorph_target
    rw [hleft_pt, hright_pt] at h0_mem
    have hmap : Tendsto (fun m : ℝ ↦ ((0 : ℝ × ℝ), m)) (𝓝 0) (𝓝 ((0 : ℝ × ℝ), (0 : ℝ))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hmap.eventually (φ.toOpenPartialHomeomorph.open_target.mem_nhds h0_mem)]
      with m hm
    have heq : φ.implicitFunction 0 = fun z ↦ φ.toOpenPartialHomeomorph.symm (0, z) :=
      funext fun _ ↦ φ.implicitFunction_apply
    rw [heq]
    exact ContinuousAt.comp (g := φ.toOpenPartialHomeomorph.symm)
      (f := fun z : ℝ ↦ ((0 : ℝ × ℝ), z))
      (φ.toOpenPartialHomeomorph.continuousAt_symm hm)
      (continuousAt_const.prodMk continuousAt_id)
  have huniq_nhds := φ.leftFun_eq_iff_implicitFunction
  rw [Metric.eventually_nhds_iff] at huniq_nhds
  obtain ⟨ε₀, hε₀_pos, huniq_ball⟩ := huniq_nhds
  have hev_all : ∀ᶠ m in 𝓝 (0 : ℝ),
      rkCurve r m (νPlus m) - rkCurve r m (νMinus m) = 0 ∧
      νMinus m ∈ Ioo 0 νA ∧ νPlus m ∈ Ioi νB ∧
      rkTransverseDet r m (νMinus m) (νPlus m) ≠ 0 ∧
      ContinuousAt (φ.implicitFunction 0) m :=
    hev_left.and (hev_inL.and (hev_inR.and (hev_det.and hev_cont)))
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r₀, hr₀_pos, hall_ball⟩ := hev_all
  set mBar := min (r₀ / 2) (ε₀ / 2)
  have hmBar_pos : 0 < mBar := lt_min (half_pos hr₀_pos) (half_pos hε₀_pos)
  have hm_lt_r₀ : ∀ {m : ℝ}, m ∈ Icc 0 mBar → dist m 0 < r₀ := fun hm ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hm.1]
    exact hm.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos))
  have hcont_νM : ContinuousOn νMinus (Icc 0 mBar) := fun m hm ↦
    (ContinuousAt.comp (g := Prod.fst) continuousAt_fst
      (ContinuousAt.comp (g := Prod.snd) continuousAt_snd
        (hall_ball (hm_lt_r₀ hm)).2.2.2.2)).continuousWithinAt
  have hcont_νP : ContinuousOn νPlus (Icc 0 mBar) := fun m hm ↦
    (ContinuousAt.comp (g := Prod.snd) continuousAt_snd
      (ContinuousAt.comp (g := Prod.snd) continuousAt_snd
        (hall_ball (hm_lt_r₀ hm)).2.2.2.2)).continuousWithinAt
  have hcont_X : ContinuousOn (fun m ↦ rkCurve r m (νMinus m)) (Icc 0 mBar) := fun m hm ↦ by
    have hνpos : 0 < νMinus m := (hall_ball (hm_lt_r₀ hm)).2.1.1
    have hX := (contDiffAt_rkCurve_joint (r := r) (νA := νA) (νB := νB)
      (m := m) hνpos).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := fun p : ℝ × ℝ ↦ rkCurve r p.1 p.2)
      (f := fun x : ℝ ↦ (x, νMinus x)) hX (continuousWithinAt_id.prodMk (hcont_νM m hm))
  have hcont_c : ContinuousOn c (Icc 0 mBar) :=
    Real.continuous_sqrt.comp_continuousOn (continuous_fst.comp_continuousOn hcont_X)
  have hcont_q1 : ContinuousOn q1 (Icc 0 mBar) :=
    continuous_snd.comp_continuousOn hcont_X
  refine ⟨mBar, νMinus, νPlus, c, q1, hmBar_pos, hcont_νM, hcont_νP, hcont_c, hcont_q1,
    hνM0, hνP0, ?_, ?_⟩
  · intro m hm
    obtain ⟨hdiff, hL_in, hR_in, hdet_m, _⟩ := hall_ball (hm_lt_r₀ hm)
    have hXeq : rkCurve r m (νMinus m) = rkCurve r m (νPlus m) := (sub_eq_zero.mp hdiff).symm
    have hνL_pos : 0 < νMinus m := hL_in.1
    have hdr_pos : 0 < deriv r (νMinus m) := IsBarotropicFluidEOS.deriv_pos (r := r) hνL_pos
    have hp_pos : 0 < barotropicPressure r (νMinus m) :=
      IsBarotropicFluidEOS.barotropicPressure_pos (r := r) hνL_pos
    have hX1_pos : 0 < (rkCurve r m (νMinus m)).1 := by rw [rkCurve_def]; positivity
    have hX2_pos : 0 < (rkCurve r m (νMinus m)).2 := by rw [rkCurve_def]; positivity
    have hc_pos : 0 < c m := Real.sqrt_pos.mpr hX1_pos
    have hq1_pos : 0 < q1 m := hX2_pos
    have hred_L : reducedRH r m (c m) (q1 m) (νMinus m) := by
      rw [← rkCurve_eq_iff_reducedRH]
      exact Prod.ext (Real.sq_sqrt hX1_pos.le).symm rfl
    have hred_R : reducedRH r m (c m) (q1 m) (νPlus m) := by
      rw [← rkCurve_eq_iff_reducedRH, ← hXeq]
      exact Prod.ext (Real.sq_sqrt hX1_pos.le).symm rfl
    exact ⟨hL_in, hR_in, hXeq, hdet_m, hc_pos, hq1_pos, hred_L, hred_R⟩
  · refine ⟨ε₀ / 2, half_pos hε₀_pos, fun m hm ν₁ ν₂ hδ₁ hδ₂ hXeq ↦ ?_⟩
    have hx_dist : dist (m, (ν₁, ν₂)) pt < ε₀ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      have hm_lt : dist m 0 < ε₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hm.1]
        exact hm.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀_pos))
      exact max_lt hm_lt (max_lt (hδ₁.trans (half_lt_self hε₀_pos))
        (hδ₂.trans (half_lt_self hε₀_pos)))
    have hleft_x : φ.leftFun (m, (ν₁, ν₂)) = φ.leftFun φ.pt := by
      rw [hleft_pt]; dsimp only [φ, leftFun]; rw [hXeq, sub_self]
    have himp_x := (huniq_ball hx_dist).mp hleft_x
    rw [hleft_pt] at himp_x
    have hsnd := congrArg Prod.snd himp_x
    exact ⟨(congrArg Prod.fst hsnd).symm, (congrArg Prod.snd hsnd).symm⟩

end SelfIntersectionCurve

end Papers.arxiv_2308_12135

end
