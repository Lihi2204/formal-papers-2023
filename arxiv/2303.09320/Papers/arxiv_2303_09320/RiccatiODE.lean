module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09320.Defs
public import Papers.arxiv_2303_09320.SobolevDefs

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Modified Riccati Equations and Desingularized ODE Solutions

$(m, p)$-harmonic functions on $(\sigma, \tau)$, equivalence with the expanded second-order ODE,
Riccati transformations for $\psi = f'/f$ and $\tilde{\psi} = -1/\psi$, Picard–Lindelöf
existence and uniqueness for the desingularized Riccati ODE on $[0, a^*(m, p))$, singular initial
condition $\lim_{s \to 0^+} \psi(s) = +\infty$, boundary limit
$\lim_{s \to a^*(m, p)^-} \psi(s) = 1$ when $a^*(m, p) < \infty$, and the $p$-Euler–Lagrange
Riccati ODE for B. Helffer, *Stability estimates for semigroups in the Banach case*
(`main.tex`, Section 5).

## Main declarations

* `Papers.arxiv_2303_09320.logDeriv`, `Papers.arxiv_2303_09320.IsMPHarmonic`: logarithmic
  derivative $\mu = m'/m$ and $(m, p)$-harmonicity
  $(\partial_s \circ m^p \circ \partial_s + m^p) f^{p-1} = 0$.
* `Papers.arxiv_2303_09320.isMPHarmonic_iff_expanded`,
  `Papers.arxiv_2303_09320.deriv_logDeriv_of_isMPHarmonic`,
  `Papers.arxiv_2303_09320.deriv_logDeriv_div_self_of_isMPHarmonic`,
  `Papers.arxiv_2303_09320.deriv_neg_inv_logDeriv_of_isMPHarmonic`: expanded form `\eqref{mh.9}`
  and Riccati equations `\eqref{mh.10}`, `\eqref{mh.10bis}`, and `\eqref{mh.10ter}`.
* `Papers.arxiv_2303_09320.riccatiInvField`, `Papers.arxiv_2303_09320.riccatiCriticalTime`,
  `Papers.arxiv_2303_09320.riccatiInvSolution`, `Papers.arxiv_2303_09320.riccatiSolution`:
  desingularized Riccati ODE, critical exit radius $a^*(m, p)$ `\eqref{defa*}`, and unique
  Riccati solution $\psi_{m, p}$ satisfying `\eqref{mh.10}` and `\eqref{mh.10p}`.
* `Papers.arxiv_2303_09320.elRiccatiInvField`, `Papers.arxiv_2303_09320.elRiccatiCriticalTime`,
  `Papers.arxiv_2303_09320.elRiccatiInvSolution`, `Papers.arxiv_2303_09320.elRiccatiSolution`,
  `Papers.arxiv_2303_09320.elRiccatiZeta`: $p$-Euler–Lagrange Riccati ODE
  $\psi' = -(\psi^2 + \frac{p}{p - 1}\mu\psi + \frac{1}{p - 1}\psi^{2 - p})$ and its
  desingularized counterparts $\eta = \psi^{-1}$ and $\zeta = \psi^{1 - p}$.

## Source correspondence

* `main.tex`:
  - `\eqref{mh.8}`, `\eqref{mh.9}` (lines 773–781) — `logDeriv`, `IsMPHarmonic`,
    `isMPHarmonic_iff_expanded`, `isMPHarmonic_iff_expanded_of_contDiffOn`.
  - `\eqref{mh.10}`, `\eqref{mh.10bis}`, `\eqref{mh.10ter}` (lines 782–799) —
    `deriv_logDeriv_of_isMPHarmonic`, `deriv_logDeriv_div_self_of_isMPHarmonic`,
    `deriv_neg_inv_logDeriv_of_isMPHarmonic`.
  - `\eqref{mh.10p}`, `\eqref{defa*}` (lines 804–813) — `riccatiCriticalTime`,
    `riccatiSolution`, `hasDerivAt_riccatiSolution`, `tendsto_riccatiSolution_nhdsWithin_zero`,
    `tendsto_riccatiSolution_criticalTime`.
  - Euler–Lagrange $p$-Riccati solution — `elRiccatiCriticalTime`, `elRiccatiSolution`,
    `elRiccatiZeta`, `hasDerivAt_elRiccatiSolution`, `hasDerivAt_elRiccatiZeta`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Logarithmic derivative, $(m, p)$-harmonicity, and Riccati equations -/

/-- Logarithmic derivative $\mu(s) = m'(s) / m(s)$. -/
def logDeriv (m : ℝ → ℝ) (s : ℝ) : ℝ := deriv m s / m s

/-- Equational unfolding of `logDeriv`. -/
theorem logDeriv_def (m : ℝ → ℝ) (s : ℝ) : logDeriv m s = deriv m s / m s := by rw [logDeriv]

/-- Pointwise evaluation of `logDeriv`. -/
@[simp, grind =] theorem logDeriv_apply (m : ℝ → ℝ) (s : ℝ) : logDeriv m s = deriv m s / m s := by
  rw [logDeriv]

/-- Logarithmic derivative of the reciprocal weight $1 / m$. -/
theorem logDeriv_inv {m : ℝ → ℝ} {s : ℝ} (hm : DifferentiableAt ℝ m s) (hm0 : m s ≠ 0) :
    logDeriv (fun r ↦ (m r)⁻¹) s = -logDeriv m s := by
  rw [logDeriv_apply, logDeriv_apply, deriv_fun_inv'' hm hm0]; field_simp [hm0]

/-- $(m, p)$-harmonicity of $f$ on $(\sigma, \tau)$:
$(\partial_s \circ m^p \circ \partial_s + m^p)(f^{p-1}) = 0$. -/
def IsMPHarmonic (m : ℝ → ℝ) (p σ τ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo σ τ,
    deriv (fun r ↦ m r ^ p * deriv (fun x ↦ f x ^ (p - 1)) r) s + m s ^ p * f s ^ (p - 1) = 0

/-- Equational unfolding of `IsMPHarmonic`. -/
theorem isMPHarmonic_def (m : ℝ → ℝ) (p σ τ : ℝ) (f : ℝ → ℝ) :
    IsMPHarmonic m p σ τ f = ∀ s ∈ Ioo σ τ,
      deriv (fun r ↦ m r ^ p * deriv (fun x ↦ f x ^ (p - 1)) r) s +
        m s ^ p * f s ^ (p - 1) = 0 := by rw [IsMPHarmonic]

/-- Logical characterization of `IsMPHarmonic`. -/
@[simp, grind =] theorem isMPHarmonic_iff {m : ℝ → ℝ} {p σ τ : ℝ} {f : ℝ → ℝ} :
    IsMPHarmonic m p σ τ f ↔ ∀ s ∈ Ioo σ τ,
      deriv (fun r ↦ m r ^ p * deriv (fun x ↦ f x ^ (p - 1)) r) s +
        m s ^ p * f s ^ (p - 1) = 0 := Iff.rfl

/-- Equivalence between $(m, p)$-harmonicity and the expanded second-order equation `\eqref{mh.9}`:
$(\partial_s^2 + p \mu \partial_s + 1) f^{p-1} = 0$. -/
theorem isMPHarmonic_iff_expanded {p σ τ : ℝ} {m f : ℝ → ℝ}
    (hm : ∀ s ∈ Ioo σ τ, DifferentiableAt ℝ m s) (hm_pos : ∀ s ∈ Ioo σ τ, 0 < m s)
    (hf2 : ∀ s ∈ Ioo σ τ, DifferentiableAt ℝ (deriv (fun x ↦ f x ^ (p - 1))) s) :
    IsMPHarmonic m p σ τ f ↔ ∀ s ∈ Ioo σ τ,
      deriv (deriv (fun x ↦ f x ^ (p - 1))) s +
        p * logDeriv m s * deriv (fun x ↦ f x ^ (p - 1)) s + f s ^ (p - 1) = 0 := by
  refine forall₂_congr fun s hs ↦ ?_
  have hms := hm_pos s hs; have hmp_pos : 0 < m s ^ p := Real.rpow_pos_of_pos hms p
  have hmp_deriv : HasDerivAt (fun r ↦ m r ^ p) (p * m s ^ (p - 1) * deriv m s) s := by
    convert (hm s hs).hasDerivAt.rpow_const (Or.inl hms.ne') using 1; ring
  have hprod := (hmp_deriv.mul (hf2 s hs).hasDerivAt).deriv
  change deriv (fun r ↦ m r ^ p * deriv (fun x ↦ f x ^ (p - 1)) r) s = _ at hprod
  have hfac : deriv (fun r ↦ m r ^ p * deriv (fun x ↦ f x ^ (p - 1)) r) s +
      m s ^ p * f s ^ (p - 1) = m s ^ p * (deriv (deriv (fun x ↦ f x ^ (p - 1))) s +
        p * logDeriv m s * deriv (fun x ↦ f x ^ (p - 1)) s + f s ^ (p - 1)) := by
    rw [hprod, logDeriv_apply, Real.rpow_sub_one hms.ne']; field_simp [hms.ne', hmp_pos.ne']; ring
  rw [hfac, mul_eq_zero, or_iff_right hmp_pos.ne']

private lemma differentiableAt_of_contDiffOn_open {n : WithTop ℕ∞} (hn : n ≠ 0) {g : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ n g U) {s : ℝ} (hs : s ∈ U) :
    DifferentiableAt ℝ g s := (hg.differentiableOn hn s hs).differentiableAt (hU.mem_nhds hs)

private lemma contDiffOn_rpow_of_pos {n : WithTop ℕ∞} (q : ℝ) {f : ℝ → ℝ} {U : Set ℝ}
    (hf : ContDiffOn ℝ n f U) (hf_pos : ∀ s ∈ U, 0 < f s) :
    ContDiffOn ℝ n (fun x ↦ f x ^ q) U := fun s hs ↦
  ((Real.contDiffAt_rpow_const_of_ne (hf_pos s hs).ne').contDiffWithinAt).comp s (hf s hs)
    (mapsTo_univ _ _)

/-- Equivalence `\eqref{mh.9}` under $C^1$ regularity of $m$ and $C^2$ regularity of $f > 0$. -/
theorem isMPHarmonic_iff_expanded_of_contDiffOn {p σ τ : ℝ} {m f : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ioo σ τ)) (hf : ContDiffOn ℝ 2 f (Ioo σ τ))
    (hm_pos : ∀ s ∈ Ioo σ τ, 0 < m s) (hf_pos : ∀ s ∈ Ioo σ τ, 0 < f s) :
    IsMPHarmonic m p σ τ f ↔ ∀ s ∈ Ioo σ τ,
      deriv (deriv (fun x ↦ f x ^ (p - 1))) s +
        p * logDeriv m s * deriv (fun x ↦ f x ^ (p - 1)) s + f s ^ (p - 1) = 0 := by
  have hg : ContDiffOn ℝ (1 + 1) (fun x ↦ f x ^ (p - 1)) (Ioo σ τ) :=
    contDiffOn_rpow_of_pos (p - 1) hf hf_pos
  have hdg := hg.deriv_of_isOpen isOpen_Ioo le_rfl
  exact isMPHarmonic_iff_expanded
    (fun s hs ↦ differentiableAt_of_contDiffOn_open one_ne_zero isOpen_Ioo hm hs) hm_pos
    (fun s hs ↦ differentiableAt_of_contDiffOn_open one_ne_zero isOpen_Ioo hdg hs)

/-- Riccati equation `\eqref{mh.10}` for $\psi = f'/f$ when $f$ is $(m, p)$-harmonic with $p > 1$.
-/
theorem deriv_logDeriv_of_isMPHarmonic {p σ τ : ℝ} (hp : 1 < p) {m f : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ioo σ τ)) (hf : ContDiffOn ℝ 2 f (Ioo σ τ))
    (hm_pos : ∀ s ∈ Ioo σ τ, 0 < m s) (hf_pos : ∀ s ∈ Ioo σ τ, 0 < f s)
    (hharm : IsMPHarmonic m p σ τ f) {s : ℝ} (hs : s ∈ Ioo σ τ) :
    deriv (logDeriv f) s =
      -((p - 1) * logDeriv f s ^ 2 + p * logDeriv m s * logDeriv f s + 1 / (p - 1)) := by
  have hexp := (isMPHarmonic_iff_expanded_of_contDiffOn hm hf hm_pos hf_pos).mp hharm s hs
  have hfs := hf_pos s hs; have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hf_d1 := differentiableAt_of_contDiffOn_open two_ne_zero isOpen_Ioo hf hs
  have hdf_c1 : ContDiffOn ℝ 1 (deriv f) (Ioo σ τ) :=
    (hf : ContDiffOn ℝ (1 + 1) f (Ioo σ τ)).deriv_of_isOpen isOpen_Ioo le_rfl
  have hf_d2 := differentiableAt_of_contDiffOn_open one_ne_zero isOpen_Ioo hdf_c1 hs
  have hψ_deriv : deriv (logDeriv f) s = deriv (deriv f) s / f s - logDeriv f s ^ 2 := by
    have hd := (hf_d2.hasDerivAt.div hf_d1.hasDerivAt hfs.ne').deriv
    change deriv (fun x ↦ deriv f x / f x) s = _ at hd
    have heq : logDeriv f = fun x ↦ deriv f x / f x := by ext x; rw [logDeriv_apply]
    rw [heq, hd]; field_simp [hfs.ne']
  have hg1_eq : deriv (fun x ↦ f x ^ (p - 1)) =ᶠ[𝓝 s]
      fun x ↦ (p - 1) * f x ^ (p - 2) * deriv f x := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    have hfx1 := differentiableAt_of_contDiffOn_open two_ne_zero isOpen_Ioo hf hx
    have hd := (hfx1.hasDerivAt.rpow_const (p := p - 1) (Or.inl (hf_pos x hx).ne')).deriv
    rw [show p - 1 - 1 = p - 2 by ring] at hd
    linarith [mul_comm (deriv f x) ((p - 1) * f x ^ (p - 2))]
  have hfp2_deriv : HasDerivAt (fun x ↦ f x ^ (p - 2))
      ((p - 2) * f s ^ (p - 3) * deriv f s) s := by
    convert hf_d1.hasDerivAt.rpow_const (Or.inl hfs.ne') using 1
    rw [show p - 2 - 1 = p - 3 by ring]; ring
  have hg2_at : deriv (deriv (fun x ↦ f x ^ (p - 1))) s =
      (p - 1) * (p - 2) * f s ^ (p - 3) * deriv f s ^ 2 +
        (p - 1) * f s ^ (p - 2) * deriv (deriv f) s := by
    rw [hg1_eq.deriv_eq]
    convert ((hfp2_deriv.const_mul (p - 1)).mul hf_d2.hasDerivAt).deriv using 1; ring
  have hrel : (p - 1) * f s ^ (p - 1) * (deriv (logDeriv f) s +
      ((p - 1) * logDeriv f s ^ 2 + p * logDeriv m s * logDeriv f s + 1 / (p - 1))) = 0 := by
    have h1 : f s ^ (p - 1) = f s ^ (p - 2) * f s := by rw [← Real.rpow_add_one hfs.ne']; ring
    have h2 : f s ^ (p - 2) = f s ^ (p - 3) * f s := by rw [← Real.rpow_add_one hfs.ne']; ring
    rw [hψ_deriv, logDeriv_apply, ← hexp, hg2_at, hg1_eq.self_of_nhds]; simp only [h1, h2]
    field_simp [hfs.ne', hp1]; ring
  exact (mul_eq_zero.mp hrel).resolve_left
    (mul_ne_zero hp1 (Real.rpow_pos_of_pos hfs (p - 1)).ne') |> fun h ↦ by linarith

/-- Divided Riccati equation `\eqref{mh.10bis}` for $\psi = f'/f$ when $0 < f \le f'$. -/
theorem deriv_logDeriv_div_self_of_isMPHarmonic {p σ τ : ℝ} (hp : 1 < p) {m f : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ioo σ τ)) (hf : ContDiffOn ℝ 2 f (Ioo σ τ))
    (hm_pos : ∀ s ∈ Ioo σ τ, 0 < m s) (hf_pos : ∀ s ∈ Ioo σ τ, 0 < f s)
    (hf_le : ∀ s ∈ Ioo σ τ, f s ≤ deriv f s) (hharm : IsMPHarmonic m p σ τ f) {s : ℝ}
    (hs : s ∈ Ioo σ τ) :
    deriv (logDeriv f) s / logDeriv f s =
      -((p - 1) * logDeriv f s + p * logDeriv m s + 1 / ((p - 1) * logDeriv f s)) := by
  have hψ_ge : 1 ≤ logDeriv f s := by
    rw [logDeriv_apply, one_le_div (hf_pos s hs)]; exact hf_le s hs
  rw [deriv_logDeriv_of_isMPHarmonic hp hm hf hm_pos hf_pos hharm hs]
  field_simp [show logDeriv f s ≠ 0 by linarith, sub_ne_zero.mpr hp.ne']

/-- Dual Riccati equation `\eqref{mh.10ter}` for $\tilde{\psi} = -1/\psi$ when $0 < f \le f'$. -/
theorem deriv_neg_inv_logDeriv_of_isMPHarmonic {p σ τ : ℝ} (hp : 1 < p) {m f : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ioo σ τ)) (hf : ContDiffOn ℝ 2 f (Ioo σ τ))
    (hm_pos : ∀ s ∈ Ioo σ τ, 0 < m s) (hf_pos : ∀ s ∈ Ioo σ τ, 0 < f s)
    (hf_le : ∀ s ∈ Ioo σ τ, f s ≤ deriv f s) (hharm : IsMPHarmonic m p σ τ f) {s : ℝ}
    (hs : s ∈ Ioo σ τ) :
    deriv (fun r ↦ -1 / logDeriv f r) s / (-1 / logDeriv f s) =
      -((1 / (p - 1)) * (-1 / logDeriv f s) - p * logDeriv m s +
        (p - 1) / (-1 / logDeriv f s)) := by
  have hψ_pos : ∀ r ∈ Ioo σ τ, 0 < logDeriv f r := fun r hr ↦
    div_pos (hf_pos r hr) (hf_pos r hr) |>.trans_le
      (div_le_div_of_nonneg_right (hf_le r hr) (hf_pos r hr).le)
  have hdf_c1 : ContDiffOn ℝ 1 (deriv f) (Ioo σ τ) :=
    (hf : ContDiffOn ℝ (1 + 1) f (Ioo σ τ)).deriv_of_isOpen isOpen_Ioo le_rfl
  have hψ_c1 : ContDiffOn ℝ 1 (logDeriv f) (Ioo σ τ) :=
    (hdf_c1.div (hf.of_le one_le_two) fun r hr ↦ (hf_pos r hr).ne').congr
      fun _ _ ↦ logDeriv_apply _ _
  have hψ_d := differentiableAt_of_contDiffOn_open one_ne_zero isOpen_Ioo hψ_c1 hs
  have hψ_ne : logDeriv f s ≠ 0 := (hψ_pos s hs).ne'
  have hd : HasDerivAt (fun r ↦ -1 / logDeriv f r)
      (deriv (logDeriv f) s / logDeriv f s ^ 2) s := by
    have heq : (fun r ↦ -1 / logDeriv f r) = -(logDeriv f)⁻¹ := by ext r; simp [neg_div, one_div]
    rw [heq]; convert (hψ_d.hasDerivAt.inv hψ_ne).neg using 1; field_simp [hψ_ne]
  rw [hd.deriv, deriv_logDeriv_of_isMPHarmonic hp hm hf hm_pos hf_pos hharm hs]
  field_simp [hψ_ne, sub_ne_zero.mpr hp.ne']; ring

/-! ### Section 2: Unified desingularized Riccati ODE engine -/

/-- General desingularized Riccati vector field $c_0 + c_1 \mu(s) y + c_2 \max(y, 0)^q$. -/
def genInvField (m : ℝ → ℝ) (c₀ c₁ c₂ q s y : ℝ) : ℝ :=
  c₀ + c₁ * (derivWithin m (Ici 0) s / m s) * y + c₂ * max y 0 ^ q

private lemma continuousOn_derivWithin_div {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) :
    ContinuousOn (fun s ↦ derivWithin m (Ici 0) s / m s) (Ici 0) :=
  (hm.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).div hm.continuousOn
    fun s hs ↦ (hm_pos s hs).ne'

private lemma continuousOn_genInvField_left {c₀ c₁ c₂ q y : ℝ} {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    ContinuousOn (fun s ↦ genInvField m c₀ c₁ c₂ q s y) (Ici 0) :=
  (continuousOn_const.add ((continuousOn_const.mul (continuousOn_derivWithin_div hm hm_pos)).mul
    continuousOn_const)).add continuousOn_const

private lemma derivWithin_Ici_zero_eq_deriv {m : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    derivWithin m (Ici 0) s = deriv m s := derivWithin_of_mem_nhds (Ici_mem_nhds hs)

private lemma lipschitzOnWith_max_rpow {q R : ℝ} (hq : 1 ≤ q) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨q * R ^ (q - 1), by positivity⟩ (fun y : ℝ ↦ max y 0 ^ q)
      (closedBall (0 : ℝ) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hy₁ hy₂; rw [dist_eq_norm]
  calc ‖max y₁ 0 ^ q - max y₂ 0 ^ q‖ ≤ q * R ^ (q - 1) * ‖max y₁ 0 - max y₂ 0‖ :=
        (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun _ _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq)).hasDerivWithinAt)
          (fun x hx ↦ by
            rw [Real.norm_of_nonneg (by positivity [hx.1])]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr hq)) (by positivity))
          ⟨le_max_right _ _, max_le hy₂.2 hR⟩ ⟨le_max_right _ _, max_le hy₁.2 hR⟩
    _ ≤ (⟨q * R ^ (q - 1), by positivity⟩ : ℝ≥0) * dist y₁ y₂ := by
        change _ ≤ q * R ^ (q - 1) * dist y₁ y₂
        gcongr; rw [← dist_eq_norm, Real.dist_eq, Real.dist_eq]
        exact abs_max_sub_max_le_abs y₁ y₂ 0

private lemma exists_genInvField_bounds {c₀ c₁ c₂ q T R : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hq : 1 ≤ q) (_hT : 0 ≤ T) (hR : 0 ≤ R) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    ∃ L K : ℝ≥0, 0 < L ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ y ∈ closedBall (0 : ℝ) R, ‖genInvField m c₀ c₁ c₂ q s y‖ ≤ L) ∧
      (∀ s ∈ Icc (0 : ℝ) T,
        LipschitzOnWith K (genInvField m c₀ c₁ c₂ q s) (closedBall (0 : ℝ) R)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_derivWithin_div hm hm_pos).mono Icc_subset_Ici_self)
  let M₀ : ℝ := max M 0; have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hμ_b : ∀ s ∈ Icc (0 : ℝ) T, |derivWithin m (Ici 0) s / m s| ≤ M₀ := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM s hs).trans (le_max_left M 0)
  refine ⟨⟨c₀ + c₁ * M₀ * R + c₂ * R ^ q, by positivity⟩,
    ⟨c₁ * M₀ + c₂ * (q * R ^ (q - 1)), by positivity⟩,
    by change 0 < c₀ + c₁ * M₀ * R + c₂ * R ^ q; positivity, ?_, ?_⟩
  · intro s hs y hy
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hy
    have hmax : 0 ≤ max y 0 ∧ max y 0 ≤ R := ⟨le_max_right _ _, max_le hy.2 hR⟩
    rw [Real.norm_eq_abs, genInvField]
    calc |c₀ + c₁ * (derivWithin m (Ici 0) s / m s) * y + c₂ * max y 0 ^ q|
        ≤ |c₀| + |c₁ * (derivWithin m (Ici 0) s / m s) * y| + |c₂ * max y 0 ^ q| := by
          linarith [abs_add_le (c₀ + c₁ * (derivWithin m (Ici 0) s / m s) * y)
            (c₂ * max y 0 ^ q), abs_add_le c₀ (c₁ * (derivWithin m (Ici 0) s / m s) * y)]
      _ = c₀ + c₁ * |derivWithin m (Ici 0) s / m s| * |y| + c₂ * max y 0 ^ q := by
          rw [abs_of_pos hc₀, abs_mul, abs_mul, abs_of_pos hc₁,
            abs_of_nonneg (mul_nonneg hc₂.le (Real.rpow_nonneg hmax.1 q))]
      _ ≤ c₀ + c₁ * M₀ * R + c₂ * R ^ q := by
          gcongr
          · exact hμ_b s hs
          · exact abs_le.mpr hy
          · exact hmax.2
  · intro s hs
    have hlip := lipschitzOnWith_max_rpow hq hR
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [dist_eq_norm, Real.norm_eq_abs, genInvField, genInvField,
      show c₀ + c₁ * (derivWithin m (Ici 0) s / m s) * y₁ + c₂ * max y₁ 0 ^ q -
        (c₀ + c₁ * (derivWithin m (Ici 0) s / m s) * y₂ + c₂ * max y₂ 0 ^ q) =
        c₁ * (derivWithin m (Ici 0) s / m s) * (y₁ - y₂) +
          c₂ * (max y₁ 0 ^ q - max y₂ 0 ^ q) by ring]
    have hdist : |max y₁ 0 ^ q - max y₂ 0 ^ q| ≤ (q * R ^ (q - 1)) * |y₁ - y₂| := by
      have h0 := hlip.dist_le_mul y₁ hy₁ y₂ hy₂; simp only [Real.dist_eq] at h0; exact h0
    have hlin1 : c₁ * |derivWithin m (Ici 0) s / m s| * |y₁ - y₂| ≤ c₁ * M₀ * |y₁ - y₂| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hμ_b s hs) hc₁.le) (abs_nonneg _)
    have hlin2 : c₂ * |max y₁ 0 ^ q - max y₂ 0 ^ q| ≤ c₂ * (q * R ^ (q - 1)) * |y₁ - y₂| := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdist hc₂.le
    calc |c₁ * (derivWithin m (Ici 0) s / m s) * (y₁ - y₂) + c₂ * (max y₁ 0 ^ q - max y₂ 0 ^ q)|
        ≤ |c₁ * (derivWithin m (Ici 0) s / m s) * (y₁ - y₂)| +
            |c₂ * (max y₁ 0 ^ q - max y₂ 0 ^ q)| := abs_add_le _ _
      _ = c₁ * |derivWithin m (Ici 0) s / m s| * |y₁ - y₂| +
            c₂ * |max y₁ 0 ^ q - max y₂ 0 ^ q| := by
          rw [abs_mul, abs_mul, abs_of_pos hc₁, abs_mul, abs_of_pos hc₂]
      _ ≤ (⟨c₁ * M₀ + c₂ * (q * R ^ (q - 1)), by positivity⟩ : ℝ≥0) * dist y₁ y₂ := by
          change _ ≤ (c₁ * M₀ + c₂ * (q * R ^ (q - 1))) * |y₁ - y₂|; linarith

/-- Set of positive horizons $a > 0$ carrying a sub-unit solution $\eta \in (0, 1)$ of
`genInvField m c₀ c₁ c₂ q` with $\eta(0) = 0$. -/
def genInvSolSet (m : ℝ → ℝ) (c₀ c₁ c₂ q : ℝ) : Set ℝ≥0 :=
  {a : ℝ≥0 | 0 < a ∧ ∃ η : ℝ → ℝ, η 0 = 0 ∧
    (∀ s ∈ Icc (0 : ℝ) a,
      HasDerivWithinAt η (genInvField m c₀ c₁ c₂ q s (η s)) (Icc (0 : ℝ) a) s) ∧
    ∀ s ∈ Ioo (0 : ℝ) a, 0 < η s ∧ η s < 1}

/-- Critical exit time $\sup \{a > 0 : a \in \mathrm{genInvSolSet}\}$. -/
def genCritTime (m : ℝ → ℝ) (c₀ c₁ c₂ q : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofNNReal '' genInvSolSet m c₀ c₁ c₂ q)

private lemma nonempty_genInvSolSet {c₀ c₁ c₂ q : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hq : 1 ≤ q) {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    (genInvSolSet m c₀ c₁ c₂ q).Nonempty := by
  obtain ⟨L, K, hL_pos, hbound, hlip⟩ :=
    exists_genInvField_bounds hc₀ hc₁ hc₂ hq zero_le_one zero_le_one hm hm_pos
  let a₀ : ℝ := min 1 ((1 : ℝ) / L); have ha₀_pos : 0 < a₀ := lt_min zero_lt_one (by positivity)
  have ha₀_le : a₀ ≤ 1 := min_le_left _ _
  have hpl : IsPicardLindelof (genInvField m c₀ c₁ c₂ q) (tmin := 0) (tmax := a₀)
      ⟨0, ⟨le_rfl, ha₀_pos.le⟩⟩ (0 : ℝ) 1 0 L K := by
    refine ⟨fun s hs ↦ hlip s ⟨hs.1, hs.2.trans ha₀_le⟩,
      fun _ _ ↦ (continuousOn_genInvField_left hm hm_pos).mono Icc_subset_Ici_self,
      fun s hs y hy ↦ hbound s ⟨hs.1, hs.2.trans ha₀_le⟩ y hy, ?_⟩
    simp only [sub_zero, max_eq_left ha₀_pos.le, NNReal.coe_zero, sub_self, NNReal.coe_one]
    calc (L : ℝ) * a₀ ≤ L * (1 / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) L.2
      _ = 1 := mul_one_div_cancel (NNReal.coe_ne_zero.mpr hL_pos.ne')
  obtain ⟨η, hη0, hη_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd0 : HasDerivWithinAt η c₀ (Ici 0) 0 := by
    have h0 := hη_deriv 0 ⟨le_rfl, ha₀_pos.le⟩
    simp only [genInvField, hη0, mul_zero, add_zero, max_self,
      Real.zero_rpow (by linarith : q ≠ 0)] at h0
    exact h0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ha₀_pos)
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < η s := by
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono (s := Ioi 0) 0 fun _ (hx : _ ∈ Ioi 0) ↦ ⟨le_of_lt hx, hx.ne'⟩)
    filter_upwards [(tendsto_order.mp htend).1 (c₀ / 2) (by linarith),
      self_mem_nhdsWithin] with s hs hpos
    rw [slope_def_field, hη0, sub_zero, sub_zero, lt_div_iff₀ hpos] at hs
    linarith [mul_pos (half_pos hc₀) hpos]
  have hev_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), η s < 1 := by
    have hcont : ContinuousWithinAt η (Ioi 0) 0 := (hd0.continuousWithinAt).mono Ioi_subset_Ici_self
    rw [ContinuousWithinAt, hη0] at hcont; exact (tendsto_order.mp hcont).2 1 zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos hev_lt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev_pos; obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev_lt
  let b : ℝ := min a₀ (min δ₁ δ₂); have hb_pos : 0 < b := lt_min ha₀_pos (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨⟨b, hb_pos.le⟩, NNReal.coe_pos.mp hb_pos, η, hη0,
    fun s hs ↦ (hη_deriv s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).mono
      (Icc_subset_Icc_right (min_le_left _ _)), fun s hs ↦ ?_⟩
  have hdist : dist s 0 < min δ₁ δ₂ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hs.1]; exact hs.2.trans_le (min_le_right _ _)
  exact ⟨hδ₁ (lt_of_lt_of_le hdist (min_le_left _ _)) hs.1,
    hδ₂ (lt_of_lt_of_le hdist (min_le_right _ _)) hs.1⟩

private lemma eqOn_genInvSol {c₀ c₁ c₂ q : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hq : 1 ≤ q) {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s)
    {b : ℝ} (hb : 0 ≤ b) {η₁ η₂ : ℝ → ℝ} (hη₁0 : η₁ 0 = 0) (hη₂0 : η₂ 0 = 0)
    (hd₁ : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt η₁ (genInvField m c₀ c₁ c₂ q s (η₁ s)) (Icc (0 : ℝ) b) s)
    (hd₂ : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt η₂ (genInvField m c₀ c₁ c₂ q s (η₂ s)) (Icc (0 : ℝ) b) s) :
    EqOn η₁ η₂ (Icc 0 b) := by
  have hc₁' : ContinuousOn η₁ (Icc 0 b) := fun s hs ↦ (hd₁ s hs).continuousWithinAt
  have hc₂' : ContinuousOn η₂ (Icc 0 b) := fun s hs ↦ (hd₂ s hs).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁'
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂'
  obtain ⟨_, K, _, _, hlip⟩ :=
    exists_genInvField_bounds (R := max (max R₁ R₂) 1) hc₀ hc₁ hc₂ hq hb (by positivity) hm hm_pos
  have hnhds : ∀ s ∈ Ico (0 : ℝ) b, Icc (0 : ℝ) b ∈ 𝓝[≥] s := fun s hs ↦
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hs.2, fun r hr ↦ ⟨hs.1.trans hr.2, hr.1.le⟩⟩
  exact ODE_solution_unique_of_mem_Icc_right (fun s hs ↦ hlip s (Ico_subset_Icc_self hs)) hc₁'
    (fun s hs ↦ (hd₁ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hnhds s hs))
    (fun s hs ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hR₁ s (Ico_subset_Icc_self hs)).trans ((le_max_left R₁ R₂).trans (le_max_left _ 1)))
    hc₂' (fun s hs ↦ (hd₂ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hnhds s hs))
    (fun s hs ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hR₂ s (Ico_subset_Icc_self hs)).trans ((le_max_right R₁ R₂).trans (le_max_left _ 1)))
    (hη₁0.trans hη₂0.symm)

private lemma lt_genCritTime_iff {m : ℝ → ℝ} {c₀ c₁ c₂ q s : ℝ} (hs0 : 0 ≤ s) :
    ENNReal.ofReal s < genCritTime m c₀ c₁ c₂ q ↔
      ∃ a ∈ genInvSolSet m c₀ c₁ c₂ q, s < (a : ℝ) := by
  rw [genCritTime, lt_sSup_iff]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ ⟨a, ha, (ENNReal.ofReal_lt_coe_iff hs0).mp hx⟩,
    fun ⟨a, ha, hsa⟩ ↦ ⟨ENNReal.ofNNReal a, ⟨a, ha, rfl⟩, (ENNReal.ofReal_lt_coe_iff hs0).mpr hsa⟩⟩

/-- Canonical solution $\eta$ of `genInvField m c₀ c₁ c₂ q` on $[0, \mathrm{genCritTime})$. -/
def genInvSol (m : ℝ → ℝ) (c₀ c₁ c₂ q s : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ s ∧ ENNReal.ofReal s < genCritTime m c₀ c₁ c₂ q then
    (Classical.choose (Classical.choose_spec ((lt_genCritTime_iff h.1).mp h.2)).1.2) s
  else 0

private lemma genInvSol_eq_of_mem_genInvSolSet {c₀ c₁ c₂ q : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hq : 1 ≤ q) {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) {a : ℝ≥0} (ha : a ∈ genInvSolSet m c₀ c₁ c₂ q) {η : ℝ → ℝ}
    (hη0 : η 0 = 0)
    (hd : ∀ s ∈ Icc (0 : ℝ) a,
      HasDerivWithinAt η (genInvField m c₀ c₁ c₂ q s (η s)) (Icc (0 : ℝ) a) s)
    {s : ℝ} (hs0 : 0 ≤ s) (hsa : s < (a : ℝ)) : genInvSol m c₀ c₁ c₂ q s = η s := by
  classical
  have hcond : 0 ≤ s ∧ ENNReal.ofReal s < genCritTime m c₀ c₁ c₂ q :=
    ⟨hs0, (lt_genCritTime_iff hs0).mpr ⟨a, ha, hsa⟩⟩
  rw [genInvSol, dite_eq_left hcond]
  set ex := (lt_genCritTime_iff hcond.1).mp hcond.2; set a' := Classical.choose ex
  have ha' := Classical.choose_spec ex; have hη' := Classical.choose_spec ha'.1.2
  exact eqOn_genInvSol hc₀ hc₁ hc₂ hq hm hm_pos (le_min a.2 a'.2) hη'.1 hη0
    (fun r hr ↦ (hη'.2.1 r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).mono
      (Icc_subset_Icc_right (min_le_right _ _)))
    (fun r hr ↦ (hd r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).mono
      (Icc_subset_Icc_right (min_le_left _ _))) ⟨hs0, le_min hsa.le ha'.2.le⟩

private lemma genInvSol_zero (m : ℝ → ℝ) (c₀ c₁ c₂ q : ℝ) : genInvSol m c₀ c₁ c₂ q 0 = 0 := by
  classical
  by_cases h : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 < genCritTime m c₀ c₁ c₂ q
  · rw [genInvSol, dite_eq_left h]
    exact (Classical.choose_spec (Classical.choose_spec ((lt_genCritTime_iff h.1).mp h.2)).1.2).1
  · rw [genInvSol, dite_eq_right h]

private lemma hasDerivAt_genInvSol {c₀ c₁ c₂ q : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hq : 1 ≤ q) {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s)
    {s : ℝ} (hs0 : 0 < s) (hs_lt : ENNReal.ofReal s < genCritTime m c₀ c₁ c₂ q) :
    HasDerivAt (genInvSol m c₀ c₁ c₂ q)
      (genInvField m c₀ c₁ c₂ q s (genInvSol m c₀ c₁ c₂ q s)) s ∧
      0 < genInvSol m c₀ c₁ c₂ q s ∧ genInvSol m c₀ c₁ c₂ q s < 1 := by
  obtain ⟨a, ⟨ha_pos, η, hη0, hd, hIoo⟩, hsa⟩ := (lt_genCritTime_iff hs0.le).mp hs_lt
  have heq : EqOn (genInvSol m c₀ c₁ c₂ q) η (Ioo 0 a) := fun r hr ↦
    genInvSol_eq_of_mem_genInvSolSet hc₀ hc₁ hc₂ hq hm hm_pos ⟨ha_pos, η, hη0, hd, hIoo⟩
      hη0 hd hr.1.le hr.2
  have hs_mem : s ∈ Ioo (0 : ℝ) a := ⟨hs0, hsa⟩
  have hval : genInvSol m c₀ c₁ c₂ q s = η s := heq hs_mem
  refine ⟨?_, hval ▸ (hIoo s hs_mem).1, hval ▸ (hIoo s hs_mem).2⟩; rw [hval]
  exact ((hd s (Ioo_subset_Icc_self hs_mem)).hasDerivAt
    (Icc_mem_nhds hs0 hsa)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs_mem) heq)

private lemma hasDerivWithinAt_genInvSol_zero {c₀ c₁ c₂ q : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hq : 1 ≤ q) {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) : HasDerivWithinAt (genInvSol m c₀ c₁ c₂ q) c₀ (Ici 0) 0 := by
  obtain ⟨a, ha_pos, η, hη0, hd, hIoo⟩ := nonempty_genInvSolSet hc₀ hc₁ hc₂ hq hm hm_pos
  have heq : EqOn (genInvSol m c₀ c₁ c₂ q) η (Ico 0 a) := fun r hr ↦
    genInvSol_eq_of_mem_genInvSolSet hc₀ hc₁ hc₂ hq hm hm_pos ⟨ha_pos, η, hη0, hd, hIoo⟩
      hη0 hd hr.1 hr.2
  have hd0 : HasDerivWithinAt η c₀ (Ici 0) 0 := by
    have h0 := hd 0 ⟨le_rfl, (NNReal.coe_pos.mpr ha_pos).le⟩
    simp only [genInvField, hη0, mul_zero, add_zero, max_self,
      Real.zero_rpow (by linarith : q ≠ 0)] at h0
    exact h0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (NNReal.coe_pos.mpr ha_pos))
  refine hd0.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE (NNReal.coe_pos.mpr ha_pos)) heq) ?_
  rw [genInvSol_zero, hη0]

private lemma exists_first_hit_Icc {φ : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hc : ContinuousOn φ (Icc a b)) (ha : φ a < c) (hb : c ≤ φ b) :
    ∃ r₀ ∈ Ioc a b, φ r₀ = c ∧ ∀ r ∈ Ico a r₀, φ r < c := by
  let S := {r ∈ Icc a b | c ≤ φ r}
  have hS : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let r₀ := sInf S
  have hr₀ : r₀ ∈ S := hS.csInf_mem ⟨b, right_mem_Icc.mpr hab.le, hb⟩ ⟨a, fun _ hx ↦ hx.1.1⟩
  have ha_lt : a < r₀ := lt_of_le_of_ne hr₀.1.1 fun heq ↦ by
    have h0 := hr₀.2; rw [← heq] at h0; linarith
  have hlt_ioo : ∀ r ∈ Ioo a r₀, φ r < c := fun r hr ↦ by
    by_contra hge; push Not at hge
    exact not_le.mpr hr.2 (csInf_le ⟨a, fun _ hz ↦ hz.1.1⟩
      ⟨⟨hr.1.le, hr.2.le.trans hr₀.1.2⟩, hge⟩)
  have hr₀_eq : φ r₀ = c := le_antisymm (le_of_tendsto ((hc r₀ hr₀.1).mono_left
    ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT ha_lt)).trans
      (nhdsWithin_mono r₀ fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hr₀.1.2⟩)))
    (by filter_upwards [Ioo_mem_nhdsLT ha_lt] with r hr using (hlt_ioo r hr).le)) hr₀.2
  refine ⟨r₀, ⟨ha_lt, hr₀.1.2⟩, hr₀_eq, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · exact ha
  · exact hlt_ioo r ⟨hgt, hr.2⟩

private lemma genInvSol_lower_bound {c₀ c₁ c₂ q : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hq : 1 ≤ q) {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s)
    {aStar : ℝ} (haStar_pos : 0 < aStar)
    (haStar_ofReal : ENNReal.ofReal aStar = genCritTime m c₀ c₁ c₂ q) :
    ∃ ε₀ > 0, ∀ s ∈ Ico (aStar / 2) aStar, ε₀ ≤ genInvSol m c₀ c₁ c₂ q s := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_derivWithin_div hm hm_pos).mono Icc_subset_Ici_self)
  let M₀ : ℝ := max M 0
  have hμ_b : ∀ s ∈ Icc 0 aStar, |derivWithin m (Ici 0) s / m s| ≤ M₀ := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM s hs).trans (le_max_left M 0)
  let s₀ : ℝ := aStar / 2; have hs₀_pos : 0 < s₀ := half_pos haStar_pos
  have hlt₀ : ENNReal.ofReal s₀ < genCritTime m c₀ c₁ c₂ q :=
    haStar_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff haStar_pos).mpr (half_lt_self haStar_pos)
  have hη₀_pos := (hasDerivAt_genInvSol hc₀ hc₁ hc₂ hq hm hm_pos hs₀_pos hlt₀).2.1
  let thr : ℝ := c₀ / (2 * (c₁ * M₀ + 1)); have hthr_pos : 0 < thr := by positivity
  let ε₀ : ℝ := min (genInvSol m c₀ c₁ c₂ q s₀ / 2) thr
  refine ⟨ε₀, lt_min (half_pos hη₀_pos) hthr_pos, fun s hs ↦ ?_⟩
  by_contra hlt_ε; push Not at hlt_ε
  have hmin : ε₀ ≤ genInvSol m c₀ c₁ c₂ q s₀ / 2 := min_le_left _ _
  have hs_gt : s₀ < s := lt_of_le_of_ne hs.1 fun heq ↦ by rw [← heq] at hlt_ε; linarith
  have hc_on : ContinuousOn (genInvSol m c₀ c₁ c₂ q) (Icc s₀ s) := fun r hr ↦
    (hasDerivAt_genInvSol hc₀ hc₁ hc₂ hq hm hm_pos (hs₀_pos.trans_le hr.1)
      (haStar_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff haStar_pos).mpr
        (hr.2.trans_lt hs.2))).1.continuousAt.continuousWithinAt
  obtain ⟨r₁, hr₁_ioc, hr₁_neg_eq, hr₁_lt⟩ := exists_first_hit_Icc (c := -ε₀) hs_gt hc_on.neg
    (by simp only [Pi.neg_apply]; linarith) (by simp only [Pi.neg_apply]; linarith)
  have hr₁_eq : genInvSol m c₀ c₁ c₂ q r₁ = ε₀ := by
    simp only [Pi.neg_apply] at hr₁_neg_eq; linarith
  have hr₁_lt_star : r₁ < aStar := hr₁_ioc.2.trans_lt hs.2
  obtain ⟨hd_r₁, _, _⟩ := hasDerivAt_genInvSol hc₀ hc₁ hc₂ hq hm hm_pos (hs₀_pos.trans hr₁_ioc.1)
    (haStar_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff haStar_pos).mpr hr₁_lt_star)
  have hderiv_pos : 0 < genInvField m c₀ c₁ c₂ q r₁ (genInvSol m c₀ c₁ c₂ q r₁) := by
    rw [genInvField, hr₁_eq]
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hη₀_pos) hthr_pos
    have habs : |c₁ * (derivWithin m (Ici 0) r₁ / m r₁) * ε₀| ≤ c₁ * M₀ * ε₀ := by
      rw [abs_mul, abs_mul, abs_of_pos hc₁, abs_of_pos hε₀_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hμ_b r₁ ⟨(hs₀_pos.trans hr₁_ioc.1).le, hr₁_lt_star.le⟩) hc₁.le) hε₀_pos.le
    have hlin : c₁ * M₀ * ε₀ ≤ c₀ / 2 := by
      calc c₁ * M₀ * ε₀ ≤ c₁ * M₀ * thr :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ (c₁ * M₀ + 1) * (c₀ / (2 * (c₁ * M₀ + 1))) := by gcongr; linarith
        _ = c₀ / 2 := by field_simp [show c₁ * M₀ + 1 ≠ 0 by positivity]
    linarith [(abs_le.mp habs).1, mul_nonneg hc₂.le (Real.rpow_nonneg (le_max_right ε₀ 0) q)]
  have hslope_lt := (hasDerivAt_iff_tendsto_slope.mp hd_r₁).mono_left
    (nhdsWithin_mono (s := Iio r₁) r₁ fun _ (hx : _ ∈ Iio r₁) ↦ hx.ne)
  obtain ⟨x, hx_sl, hx_ioo⟩ :=
    (((tendsto_order.mp hslope_lt).1 0 hderiv_pos).and (Ioo_mem_nhdsLT hr₁_ioc.1)).exists
  rw [slope_def_field, hr₁_eq, div_pos_iff] at hx_sl
  have hx_neg : x - r₁ < 0 := sub_neg.mpr hx_ioo.2
  have hx_gt : ε₀ < genInvSol m c₀ c₁ c₂ q x := by
    have h := hr₁_lt x ⟨hx_ioo.1.le, hx_ioo.2⟩; simp only [Pi.neg_apply] at h; linarith
  rcases hx_sl with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

private lemma tendsto_genInvSol_crit_eq_one {c₀ c₁ c₂ q : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hq : 1 ≤ q) {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) (hcrit : genCritTime m c₀ c₁ c₂ q < ⊤) :
    Tendsto (genInvSol m c₀ c₁ c₂ q) (𝓝[<] (genCritTime m c₀ c₁ c₂ q).toReal) (𝓝 1) := by
  set aStar : ℝ := (genCritTime m c₀ c₁ c₂ q).toReal
  obtain ⟨a₀, ha₀⟩ := nonempty_genInvSolSet hc₀ hc₁ hc₂ hq hm hm_pos
  have haStar_pos : 0 < aStar := ENNReal.toReal_pos
    (lt_of_lt_of_le (ENNReal.coe_pos.mpr ha₀.1) (le_sSup (mem_image_of_mem _ ha₀))).ne' hcrit.ne
  have haStar_ofReal : ENNReal.ofReal aStar = genCritTime m c₀ c₁ c₂ q :=
    ENNReal.ofReal_toReal hcrit.ne
  obtain ⟨L, _, hL_pos, hbound, _⟩ :=
    exists_genInvField_bounds (R := 1) hc₀ hc₁ hc₂ hq haStar_pos.le zero_le_one hm hm_pos
  have hmem01 : ∀ s ∈ Ioo 0 aStar, genInvSol m c₀ c₁ c₂ q s ∈ Ioo (0 : ℝ) 1 := fun s hs ↦ by
    have hlt := haStar_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff haStar_pos).mpr hs.2
    exact ⟨(hasDerivAt_genInvSol hc₀ hc₁ hc₂ hq hm hm_pos hs.1 hlt).2.1,
      (hasDerivAt_genInvSol hc₀ hc₁ hc₂ hq hm hm_pos hs.1 hlt).2.2⟩
  have hderiv_Ioo : ∀ s ∈ Ioo 0 aStar,
      HasDerivAt (genInvSol m c₀ c₁ c₂ q)
        (genInvField m c₀ c₁ c₂ q s (genInvSol m c₀ c₁ c₂ q s)) s := fun s hs ↦
    (hasDerivAt_genInvSol hc₀ hc₁ hc₂ hq hm hm_pos hs.1
      (haStar_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff haStar_pos).mpr hs.2)).1
  have hlip_Ioo : LipschitzOnWith L (genInvSol m c₀ c₁ c₂ q) (Ioo 0 aStar) :=
    (convex_Ioo 0 aStar).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s hs ↦ (hderiv_Ioo s hs).hasDerivWithinAt) (fun s hs ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]; refine hbound s (Ioo_subset_Icc_self hs) _ ?_
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hmem01 s hs).1], (hmem01 s hs).2.le⟩)
  have hcauchy : Cauchy (Filter.map (genInvSol m c₀ c₁ c₂ q) (𝓝[<] aStar)) := by
    rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let δ : ℝ := min (aStar / 2) (ε / ((L : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos haStar_pos) (div_pos hε (by positivity))
    refine ⟨genInvSol m c₀ c₁ c₂ q '' Ioo (aStar - δ) aStar,
      Filter.image_mem_map (Ioo_mem_nhdsLT (sub_lt_self aStar hδ_pos)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx_ioo : x ∈ Ioo 0 aStar :=
      ⟨by linarith [hx.1, min_le_left (aStar / 2) (ε / ((L : ℝ) + 1))], hx.2⟩
    have hy_ioo : y ∈ Ioo 0 aStar :=
      ⟨by linarith [hy.1, min_le_left (aStar / 2) (ε / ((L : ℝ) + 1))], hy.2⟩
    calc dist (genInvSol m c₀ c₁ c₂ q x) (genInvSol m c₀ c₁ c₂ q y)
        ≤ L * dist x y := hlip_Ioo.dist_le_mul x hx_ioo y hy_ioo
      _ ≤ L * δ := mul_le_mul_of_nonneg_left (by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]) L.2
      _ ≤ L * (ε / ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) L.2
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨ℓ, hℓ_nhdsLT⟩ := CompleteSpace.complete hcauchy
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ :=
    genInvSol_lower_bound hc₀ hc₁ hc₂ hq hm hm_pos haStar_pos haStar_ofReal
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hε₀_pos (ge_of_tendsto hℓ_nhdsLT (by
    filter_upwards [Ico_mem_nhdsLT (half_lt_self haStar_pos)] with s hs using hε₀ s hs))
  have hℓ_le : ℓ ≤ 1 := le_of_tendsto hℓ_nhdsLT (by
    filter_upwards [Ioo_mem_nhdsLT haStar_pos] with s hs using (hmem01 s hs).2.le)
  suffices hℓ_eq : ℓ = 1 by rwa [hℓ_eq] at hℓ_nhdsLT
  by_contra hℓ_ne1; have hℓ_lt1 : ℓ < 1 := lt_of_le_of_ne hℓ_le hℓ_ne1
  let rad : ℝ := min (ℓ / 2) ((1 - ℓ) / 2)
  have hrad_pos : 0 < rad := lt_min (half_pos hℓ_pos) (half_pos (sub_pos.mpr hℓ_lt1))
  obtain ⟨L₂, K₂, hL₂_pos, hbound₂, hlip₂⟩ :=
    exists_genInvField_bounds (T := aStar + 1) (R := |ℓ| + rad) hc₀ hc₁ hc₂ hq
      (by linarith) (by positivity) hm hm_pos
  let δ : ℝ := min 1 ((rad / 4) / L₂)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by positivity) hL₂_pos)
  have hball_sub : closedBall ℓ rad ⊆ closedBall (0 : ℝ) (|ℓ| + rad) := by
    intro y hy; rw [mem_closedBall, Real.dist_eq] at hy
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith [show |y| ≤ |y - ℓ| + |ℓ| by simpa using abs_add_le (y - ℓ) ℓ]
  have hpl₂ : IsPicardLindelof (genInvField m c₀ c₁ c₂ q) (tmin := aStar) (tmax := aStar + δ)
      ⟨aStar, ⟨le_rfl, by linarith⟩⟩ ℓ ⟨rad, hrad_pos.le⟩ 0 L₂ K₂ := by
    refine ⟨fun s hs ↦ ?_,
      fun _ _ ↦ (continuousOn_genInvField_left hm hm_pos).mono
        fun s hs ↦ (show aStar ≤ s from hs.1).trans' haStar_pos.le,
      fun s hs y hy ↦ ?_, ?_⟩
    · exact (hlip₂ s ⟨haStar_pos.le.trans hs.1,
        by linarith [hs.2, min_le_left (1 : ℝ) ((rad / 4) / L₂)]⟩).mono hball_sub
    · exact hbound₂ s ⟨haStar_pos.le.trans hs.1,
        by linarith [hs.2, min_le_left (1 : ℝ) ((rad / 4) / L₂)]⟩ y (hball_sub hy)
    · simp only [add_sub_cancel_left, sub_self, max_eq_left hδ_pos.le, NNReal.coe_zero, sub_zero]
      calc (L₂ : ℝ) * δ ≤ L₂ * ((rad / 4) / L₂) := mul_le_mul_of_nonneg_left (min_le_right _ _) L₂.2
        _ = rad / 4 := mul_div_cancel₀ (rad / 4) (NNReal.coe_ne_zero.mpr hL₂_pos.ne')
        _ ≤ rad := by linarith
  obtain ⟨η₂, hη₂_init, hη₂_deriv⟩ := hpl₂.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hc₂' : ContinuousOn η₂ (Icc aStar (aStar + δ)) :=
    fun r hr ↦ (hη₂_deriv r hr).continuousWithinAt
  have hη₂_half : ∀ s ∈ Icc aStar (aStar + δ), |η₂ s - ℓ| ≤ rad / 2 := by
    intro s hs; by_contra hnot; push Not at hnot
    have hs_gt : aStar < s := lt_of_le_of_ne hs.1 fun heq ↦ by
      rw [← heq, hη₂_init, sub_self, abs_zero] at hnot; linarith
    obtain ⟨r₀, hr₀_ioc, hr₀_eq, hr₀_lt⟩ := exists_first_hit_Icc hs_gt
      (continuous_abs.comp_continuousOn ((hc₂'.mono (Icc_subset_Icc_right hs.2)).sub
        continuousOn_const))
      (by simp only [Function.comp_apply, Pi.sub_apply]
          rw [hη₂_init, sub_self, abs_zero]; linarith) hnot.le
    have hr₀_eq' : |η₂ r₀ - ℓ| = rad / 2 := hr₀_eq
    have hdist : ‖η₂ r₀ - η₂ aStar‖ ≤ L₂ * ‖r₀ - aStar‖ :=
      (convex_Icc aStar r₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r (hr : r ∈ Icc aStar r₀) ↦
          (hη₂_deriv r ⟨hr.1, hr.2.trans (hr₀_ioc.2.trans hs.2)⟩).mono
            (Icc_subset_Icc_right (hr₀_ioc.2.trans hs.2)))
        (fun r (hr : r ∈ Icc aStar r₀) ↦ by
          refine hbound₂ r ⟨haStar_pos.le.trans hr.1,
            by linarith [hr.2, hr₀_ioc.2, hs.2, min_le_left (1 : ℝ) ((rad / 4) / L₂)]⟩
            (η₂ r) (hball_sub ?_)
          rw [mem_closedBall, Real.dist_eq]
          rcases eq_or_lt_of_le hr.2 with rfl | hlt
          · exact hr₀_eq'.le.trans (half_le_self hrad_pos.le)
          · have hlt' := hr₀_lt r ⟨hr.1, hlt⟩
            simp only [Function.comp_apply, Pi.sub_apply] at hlt'
            exact hlt'.le.trans (half_le_self hrad_pos.le))
        (left_mem_Icc.mpr hr₀_ioc.1.le) (right_mem_Icc.mpr hr₀_ioc.1.le)
    rw [hη₂_init, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr₀_ioc.1.le)] at hdist
    exact (lt_irrefl (rad / 2)) (calc rad / 2 = |η₂ r₀ - ℓ| := hr₀_eq'.symm
      _ ≤ L₂ * (r₀ - aStar) := hdist
      _ ≤ L₂ * ((rad / 4) / L₂) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hr₀_ioc.2, hs.2, min_le_right (1 : ℝ) ((rad / 4) / L₂)]) L₂.2
      _ = rad / 4 := mul_div_cancel₀ (rad / 4) (NNReal.coe_ne_zero.mpr hL₂_pos.ne')
      _ < rad / 2 := by linarith)
  have hη₂_01 : ∀ s ∈ Icc aStar (aStar + δ), 0 < η₂ s ∧ η₂ s < 1 := fun s hs ↦ by
    have hhalf := abs_le.mp (hη₂_half s hs)
    exact ⟨by linarith [min_le_left (ℓ / 2) ((1 - ℓ) / 2)],
      by linarith [min_le_right (ℓ / 2) ((1 - ℓ) / 2)]⟩
  let η_ext : ℝ → ℝ := fun s ↦ if s < aStar then genInvSol m c₀ c₁ c₂ q s else η₂ s
  have hη_ext_lt : ∀ s < aStar, η_ext s = genInvSol m c₀ c₁ c₂ q s := fun s hs ↦ ite_eq_left hs
  have hη_ext_ge : ∀ s ≥ aStar, η_ext s = η₂ s := fun s hs ↦ ite_eq_right (not_lt.mpr hs)
  have hη_ext_ico : ∀ s ∈ Ico 0 aStar,
      HasDerivWithinAt η_ext (genInvField m c₀ c₁ c₂ q s (η_ext s)) (Ici 0) s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · have hd0 := (hasDerivWithinAt_genInvSol_zero hc₀ hc₁ hc₂ hq hm hm_pos).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds haStar_pos))
          fun r hr ↦ hη_ext_lt r (mem_Iio.mp hr)) (hη_ext_lt 0 haStar_pos)
      rwa [show genInvField m c₀ c₁ c₂ q 0 (η_ext 0) = c₀ by
        simp [genInvField, hη_ext_lt 0 haStar_pos, genInvSol_zero,
          Real.zero_rpow (by linarith : q ≠ 0)]]
    · have hd_s := (hderiv_Ioo s ⟨hgt, hs.2⟩).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hs.2) fun r hr ↦ hη_ext_lt r (mem_Iio.mp hr))
      rw [← hη_ext_lt s hs.2] at hd_s; exact hd_s.hasDerivWithinAt
  have hη_ext_cont_star : ContinuousWithinAt η_ext (Iic aStar) aStar := by
    rw [ContinuousWithinAt, hη_ext_ge aStar le_rfl, hη₂_init, ← Iio_union_right,
      nhdsWithin_union, tendsto_sup]
    refine ⟨Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun s hs ↦ (hη_ext_lt s (mem_Iio.mp hs)).symm) hℓ_nhdsLT, ?_⟩
    rw [nhdsWithin_singleton]
    exact tendsto_pure_nhds η_ext aStar |>.mono_right (by simp [hη_ext_ge aStar le_rfl, hη₂_init])
  have hf_cont : ContinuousOn (fun s ↦ genInvField m c₀ c₁ c₂ q s (η_ext s)) (Icc 0 aStar) := by
    have hη_on : ContinuousOn η_ext (Icc 0 aStar) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hη_ext_cont_star.mono Icc_subset_Iic_self
      · exact ((hη_ext_ico s ⟨hs.1, hlt⟩).continuousWithinAt).mono Icc_subset_Ici_self
    exact (continuousOn_const.add ((continuousOn_const.mul ((continuousOn_derivWithin_div hm
      hm_pos).mono Icc_subset_Ici_self)).mul hη_on)).add (continuousOn_const.mul
      ((continuous_id.max continuous_const).comp_continuousOn hη_on |>.rpow_const
        fun _ _ ↦ Or.inr (zero_le_one.trans hq)))
  have hd_left : HasDerivWithinAt η_ext (genInvField m c₀ c₁ c₂ q aStar ℓ) (Iic aStar) aStar := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hf_star := hf_cont aStar (right_mem_Icc.mpr haStar_pos.le)
    rw [ContinuousWithinAt, hη_ext_ge aStar le_rfl, hη₂_init,
      Metric.tendsto_nhdsWithin_nhds] at hf_star
    obtain ⟨δ', hδ'_pos, hδ'⟩ := hf_star (ε / 2) (half_pos hε)
    refine ⟨min δ' aStar, lt_min hδ'_pos haStar_pos, fun s hs_iio hs_dist ↦ ?_⟩
    have hs_lt : s < aStar := mem_Iio.mp hs_iio
    have hs_pos : 0 < s := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hs_dist; linarith [min_le_right δ' aStar]
    let g : ℝ → ℝ := fun r ↦ η_ext r - genInvField m c₀ c₁ c₂ q aStar ℓ * r
    have hg_cont : ContinuousOn g (Icc s aStar) := fun r hr ↦ by
      have h1 : ContinuousWithinAt η_ext (Icc 0 aStar) r := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact hη_ext_cont_star.mono Icc_subset_Iic_self
        · exact ((hη_ext_ico r ⟨hs_pos.le.trans hr.1, hlt⟩).continuousWithinAt).mono
            Icc_subset_Ici_self
      exact (h1.mono (Icc_subset_Icc_left hs_pos.le)).sub
        (continuousWithinAt_const.mul continuousWithinAt_id)
    have hnorm : ‖g aStar - g s‖ ≤ (ε / 2) * ‖aStar - s‖ := by
      have hnorm_t : ∀ t ∈ Ioo s aStar, ‖g t - g s‖ ≤ (ε / 2) * ‖t - s‖ := fun t ht ↦
        (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun (r : ℝ) (hr : r ∈ Icc s t) ↦
            (((hη_ext_ico r ⟨hs_pos.le.trans hr.1, hr.2.trans_lt ht.2⟩).hasDerivAt
              (Ici_mem_nhds (hs_pos.trans_le hr.1))).sub
              ((hasDerivAt_id r).const_mul _)).hasDerivWithinAt)
          (fun r hr ↦ by
            rw [Real.norm_eq_abs, mul_one, ← Real.dist_eq]
            have hr_dist : dist r aStar < δ' := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hr.2.trans ht.2.le))]
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hs_dist
              linarith [hr.1, min_le_left δ' aStar]
            exact (hδ' ⟨hs_pos.le.trans hr.1, hr.2.trans ht.2.le⟩ hr_dist).le)
          (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le)
      have hlim_l : Tendsto (fun t ↦ ‖g t - g s‖) (𝓝[<] aStar) (𝓝 ‖g aStar - g s‖) :=
        (((hg_cont aStar (right_mem_Icc.mpr hs_lt.le)).mono_left
          ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hs_lt)).trans
            (nhdsWithin_mono aStar fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))).sub
          tendsto_const_nhds).norm
      have hlim_r : Tendsto (fun t ↦ (ε / 2) * ‖t - s‖) (𝓝[<] aStar)
          (𝓝 ((ε / 2) * ‖aStar - s‖)) :=
        tendsto_const_nhds.mul
          (((continuousWithinAt_id (x := aStar) (s := Iio aStar)).sub tendsto_const_nhds).norm)
      refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
      filter_upwards [Ioo_mem_nhdsLT hs_lt] with t ht using hnorm_t t ht
    rw [Real.dist_eq, slope_def_field,
      show (η_ext s - η_ext aStar) / (s - aStar) - genInvField m c₀ c₁ c₂ q aStar ℓ =
        -(g aStar - g s) / (s - aStar) by
        simp only [g]; field_simp [sub_ne_zero.mpr hs_lt.ne]; ring,
      abs_div, abs_neg, abs_of_neg (sub_neg.mpr hs_lt),
      show -(s - aStar) = aStar - s by ring, div_lt_iff₀ (sub_pos.mpr hs_lt)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs_lt)] at hnorm
    linarith [mul_pos (half_pos hε) (sub_pos.mpr hs_lt)]
  have hd_star : HasDerivAt η_ext (genInvField m c₀ c₁ c₂ q aStar ℓ) aStar := by
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    refine hd_left.union ?_
    have hd_r := (hη₂_deriv aStar ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE (by linarith))
    rw [hη₂_init] at hd_r
    exact hd_r.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hη_ext_ge s hs)
      (hη_ext_ge aStar le_rfl)
  let aNew : ℝ≥0 := ⟨aStar + δ / 2, by linarith⟩
  have haNew_mem : aNew ∈ genInvSolSet m c₀ c₁ c₂ q := by
    refine ⟨NNReal.coe_pos.mp (by change 0 < aStar + δ / 2; linarith),
      η_ext, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [hη_ext_lt 0 haStar_pos, genInvSol_zero]
    · rcases lt_trichotomy s aStar with hlt | rfl | hgt
      · exact (hη_ext_ico s ⟨hs.1, hlt⟩).mono Icc_subset_Ici_self
      · simpa [hη_ext_ge aStar le_rfl, hη₂_init] using hd_star.hasDerivWithinAt
      · have hs2 : s ≤ aStar + δ / 2 := hs.2
        have h_lt_top : s < aStar + δ := by linarith
        have hd_s := ((hη₂_deriv s ⟨hgt.le, h_lt_top.le⟩).hasDerivAt
          (Icc_mem_nhds hgt h_lt_top)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun r hr ↦ hη_ext_ge r (mem_Ioi.mp hr).le)
        rw [← hη_ext_ge s hgt.le] at hd_s; exact hd_s.hasDerivWithinAt
    · rcases lt_trichotomy s aStar with hlt | rfl | hgt
      · rw [hη_ext_lt s hlt]; exact hmem01 s ⟨hs.1, hlt⟩
      · rw [hη_ext_ge aStar le_rfl, hη₂_init]; exact ⟨hℓ_pos, hℓ_lt1⟩
      · have hs2 : s < aStar + δ / 2 := hs.2
        rw [hη_ext_ge s hgt.le]; exact hη₂_01 s ⟨hgt.le, by linarith⟩
  have hle_crit : ENNReal.ofNNReal aNew ≤ genCritTime m c₀ c₁ c₂ q :=
    le_sSup (mem_image_of_mem _ haNew_mem)
  rw [← haStar_ofReal, ENNReal.ofReal_eq_coe_nnreal haStar_pos.le, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at hle_crit
  change aStar + δ / 2 ≤ aStar at hle_crit; linarith

/-! ### Section 3: Standard and $p$-Euler–Lagrange Riccati solutions -/

/-- Desingularized Riccati vector field for $\eta = 1/\psi$:
$(p - 1) + p \mu(s) y + \frac{1}{p - 1} y^2$. -/
def riccatiInvField (m : ℝ → ℝ) (p s y : ℝ) : ℝ :=
  (p - 1) + p * (derivWithin m (Ici 0) s / m s) * y + (1 / (p - 1)) * y ^ 2

/-- Equational unfolding of `riccatiInvField`. -/
theorem riccatiInvField_def (m : ℝ → ℝ) (p s y : ℝ) :
    riccatiInvField m p s y =
      (p - 1) + p * (derivWithin m (Ici 0) s / m s) * y + (1 / (p - 1)) * y ^ 2 := by
  rw [riccatiInvField]

/-- Pointwise evaluation of `riccatiInvField`. -/
@[simp, grind =] theorem riccatiInvField_apply (m : ℝ → ℝ) (p s y : ℝ) :
    riccatiInvField m p s y =
      (p - 1) + p * (derivWithin m (Ici 0) s / m s) * y + (1 / (p - 1)) * y ^ 2 := by
  rw [riccatiInvField]

/-- Critical exit time $a^*(m, p)$ `\eqref{defa*}` up to which $\psi_{m, p} > 1$. -/
def riccatiCriticalTime (m : ℝ → ℝ) (p : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofNNReal '' {a : ℝ≥0 | 0 < a ∧ ∃ η : ℝ → ℝ, η 0 = 0 ∧
    (∀ s ∈ Icc (0 : ℝ) a,
      HasDerivWithinAt η (riccatiInvField m p s (η s)) (Icc (0 : ℝ) a) s) ∧
    ∀ s ∈ Ioo (0 : ℝ) a, 0 < η s ∧ η s < 1})

/-- Equational unfolding of `riccatiCriticalTime`. -/
theorem riccatiCriticalTime_def (m : ℝ → ℝ) (p : ℝ) :
    riccatiCriticalTime m p =
      sSup (ENNReal.ofNNReal '' {a : ℝ≥0 | 0 < a ∧ ∃ η : ℝ → ℝ, η 0 = 0 ∧
        (∀ s ∈ Icc (0 : ℝ) a,
          HasDerivWithinAt η (riccatiInvField m p s (η s)) (Icc (0 : ℝ) a) s) ∧
        ∀ s ∈ Ioo (0 : ℝ) a, 0 < η s ∧ η s < 1}) := by rw [riccatiCriticalTime]

private lemma riccatiInvField_eq_genInvField {m : ℝ → ℝ} {p s y : ℝ} (hy : 0 ≤ y) :
    riccatiInvField m p s y = genInvField m (p - 1) p (1 / (p - 1)) 2 s y := by
  rw [riccatiInvField_apply, genInvField, max_eq_left hy, Real.rpow_two]

private lemma riccatiCriticalTime_eq_genCritTime (m : ℝ → ℝ) (p : ℝ) :
    riccatiCriticalTime m p = genCritTime m (p - 1) p (1 / (p - 1)) 2 := by
  rw [riccatiCriticalTime_def, genCritTime]; congr 1; ext x; simp only [mem_image, mem_ofPred_eq]
  have hnonneg : ∀ {a : ℝ≥0} {η : ℝ → ℝ}, 0 < a → η 0 = 0 →
      (∀ s ∈ Icc (0 : ℝ) a, ContinuousWithinAt η (Icc (0 : ℝ) a) s) →
      (∀ s ∈ Ioo (0 : ℝ) a, 0 < η s ∧ η s < 1) → ∀ s ∈ Icc (0 : ℝ) a, 0 ≤ η s := by
    intro a η ha_pos hη0 hc hIoo s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact hη0.ge
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ge_of_tendsto ((hc a ⟨a.2, le_rfl⟩).mono_left (nhdsWithin_le_of_mem
          (Filter.mem_of_superset (Ioo_mem_nhdsLT (NNReal.coe_pos.mpr ha_pos))
            Ioo_subset_Icc_self)))
          (by filter_upwards [Ioo_mem_nhdsLT (NNReal.coe_pos.mpr ha_pos)] with r hr
              using (hIoo r hr).1.le)
      · exact (hIoo s ⟨hgt, hlt⟩).1.le
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ⟨ha_pos, η, hη0, hd, hIoo⟩, rfl⟩
    exact ⟨a, ⟨ha_pos, η, hη0, fun s hs ↦ by
      rw [← riccatiInvField_eq_genInvField
        (hnonneg ha_pos hη0 (fun r hr ↦ (hd r hr).continuousWithinAt) hIoo s hs)]
      exact hd s hs, hIoo⟩, rfl⟩
  · rintro ⟨a, ⟨ha_pos, η, hη0, hd, hIoo⟩, rfl⟩
    exact ⟨a, ⟨ha_pos, η, hη0, fun s hs ↦ by
      rw [riccatiInvField_eq_genInvField
        (hnonneg ha_pos hη0 (fun r hr ↦ (hd r hr).continuousWithinAt) hIoo s hs)]
      exact hd s hs, hIoo⟩, rfl⟩

/-- Unique desingularized Riccati solution $\eta_{m, p} = 1/\psi_{m, p}$ on $[0, a^*(m, p))$. -/
def riccatiInvSolution (m : ℝ → ℝ) (p s : ℝ) : ℝ := genInvSol m (p - 1) p (1 / (p - 1)) 2 s

/-- Equational unfolding of `riccatiInvSolution`. -/
theorem riccatiInvSolution_def (m : ℝ → ℝ) (p s : ℝ) :
    riccatiInvSolution m p s = genInvSol m (p - 1) p (1 / (p - 1)) 2 s := by
  rw [riccatiInvSolution]

/-- Unique Riccati solution $\psi_{m, p}(s) = 1 / \eta_{m, p}(s)$ satisfying `\eqref{mh.10}` and
`\eqref{mh.10p}` on $(0, a^*(m, p))$. -/
def riccatiSolution (m : ℝ → ℝ) (p s : ℝ) : ℝ := 1 / riccatiInvSolution m p s

/-- Equational unfolding of `riccatiSolution`. -/
theorem riccatiSolution_def (m : ℝ → ℝ) (p s : ℝ) :
    riccatiSolution m p s = 1 / riccatiInvSolution m p s := by rw [riccatiSolution]

/-- Pointwise evaluation of `riccatiSolution`. -/
@[simp, grind =] theorem riccatiSolution_apply (m : ℝ → ℝ) (p s : ℝ) :
    riccatiSolution m p s = 1 / riccatiInvSolution m p s := by rw [riccatiSolution]

/-- Strict positivity of the critical exit time $a^*(m, p) > 0$. -/
theorem riccatiCriticalTime_pos {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    0 < riccatiCriticalTime m p := by
  rw [riccatiCriticalTime_eq_genCritTime]
  obtain ⟨a, ha⟩ := nonempty_genInvSolSet (sub_pos.mpr hp) (by linarith)
    (one_div_pos.mpr (sub_pos.mpr hp)) one_le_two hm hm_pos
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr ha.1) (le_sSup (mem_image_of_mem _ ha))

/-- Initial condition $\eta_{m, p}(0) = 0$. -/
@[simp] theorem riccatiInvSolution_zero (m : ℝ → ℝ) (p : ℝ) : riccatiInvSolution m p 0 = 0 := by
  rw [riccatiInvSolution_def, genInvSol_zero]

/-- Right-hand derivative $\eta_{m, p}'(0^+) = p - 1$ at $s = 0$. -/
theorem hasDerivWithinAt_riccatiInvSolution_zero {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    HasDerivWithinAt (riccatiInvSolution m p) (p - 1) (Ici 0) 0 := by
  have heq : riccatiInvSolution m p = genInvSol m (p - 1) p (1 / (p - 1)) 2 := by
    ext s; rw [riccatiInvSolution_def]
  rw [heq]
  exact hasDerivWithinAt_genInvSol_zero (sub_pos.mpr hp) (by linarith)
    (one_div_pos.mpr (sub_pos.mpr hp)) one_le_two hm hm_pos

/-- On $(0, a^*(m, p))$, $0 < \eta_{m, p}(s) < 1$ and $\eta_{m, p}$ solves the desingularized
Riccati ODE. -/
theorem hasDerivAt_riccatiInvSolution {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {s : ℝ} (hs0 : 0 < s)
    (hs_lt : ENNReal.ofReal s < riccatiCriticalTime m p) :
    HasDerivAt (riccatiInvSolution m p)
      (riccatiInvField m p s (riccatiInvSolution m p s)) s ∧
      0 < riccatiInvSolution m p s ∧ riccatiInvSolution m p s < 1 := by
  rw [riccatiCriticalTime_eq_genCritTime] at hs_lt
  obtain ⟨hd, hpos, hlt1⟩ := hasDerivAt_genInvSol (sub_pos.mpr hp) (by linarith)
    (one_div_pos.mpr (sub_pos.mpr hp)) one_le_two hm hm_pos hs0 hs_lt
  rw [← riccatiInvSolution_def] at hd hpos hlt1
  have hd' : HasDerivAt (riccatiInvSolution m p)
      (genInvField m (p - 1) p (1 / (p - 1)) 2 s (riccatiInvSolution m p s)) s := hd
  rw [← riccatiInvField_eq_genInvField hpos.le] at hd'; exact ⟨hd', hpos, hlt1⟩

/-- On $(0, a^*(m, p))$, $\psi_{m, p}(s) > 1$. -/
theorem riccatiSolution_gt_one {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {s : ℝ} (hs0 : 0 < s)
    (hs_lt : ENNReal.ofReal s < riccatiCriticalTime m p) : 1 < riccatiSolution m p s := by
  obtain ⟨_, hpos, hlt1⟩ := hasDerivAt_riccatiInvSolution hp hm hm_pos hs0 hs_lt
  rw [riccatiSolution_apply, one_lt_div hpos]; exact hlt1

/-- Riccati ODE `\eqref{mh.10}` satisfied by $\psi_{m, p}$ on $(0, a^*(m, p))$. -/
theorem hasDerivAt_riccatiSolution {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {s : ℝ} (hs0 : 0 < s)
    (hs_lt : ENNReal.ofReal s < riccatiCriticalTime m p) :
    HasDerivAt (riccatiSolution m p)
      (-((p - 1) * riccatiSolution m p s ^ 2 +
        p * logDeriv m s * riccatiSolution m p s + 1 / (p - 1))) s := by
  obtain ⟨hd, hpos, _⟩ := hasDerivAt_riccatiInvSolution hp hm hm_pos hs0 hs_lt
  have heq : riccatiSolution m p = (riccatiInvSolution m p)⁻¹ := by
    ext r; rw [riccatiSolution_apply, Pi.inv_apply, one_div]
  rw [riccatiSolution_apply, logDeriv_apply, heq]; convert hd.inv hpos.ne' using 1
  rw [riccatiInvField_apply, derivWithin_Ici_zero_eq_deriv hs0]
  field_simp [hpos.ne', (sub_pos.mpr hp).ne']

/-- Singular initial condition `\eqref{mh.10p}`: $\lim_{s \to 0^+} \psi_{m, p}(s) = +\infty$. -/
theorem tendsto_riccatiSolution_nhdsWithin_zero {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    Tendsto (riccatiSolution m p) (𝓝[>] 0) atTop := by
  have hd0 := hasDerivWithinAt_genInvSol_zero (sub_pos.mpr hp) (by linarith)
    (one_div_pos.mpr (sub_pos.mpr hp)) one_le_two hm hm_pos
  have hc0 : Tendsto (riccatiInvSolution m p) (𝓝[>] 0) (𝓝 0) := by
    have h := (hd0.continuousWithinAt).mono Ioi_subset_Ici_self
    rwa [ContinuousWithinAt, genInvSol_zero] at h
  have hpos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < riccatiInvSolution m p s := by
    obtain ⟨a, ha, hsa⟩ := exists_between (riccatiCriticalTime_pos hp hm hm_pos)
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' (lt_of_lt_of_le hsa le_top).ne
    filter_upwards [Ioo_mem_nhdsGT ha_pos] with s hs
    exact (hasDerivAt_riccatiInvSolution hp hm hm_pos hs.1
      (((ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hs.2).trans_eq
        (ENNReal.ofReal_toReal (lt_of_lt_of_le hsa le_top).ne) |>.trans hsa)).2.1
  have heq : riccatiSolution m p = (fun y : ℝ ↦ y⁻¹) ∘ riccatiInvSolution m p := by
    ext s; rw [riccatiSolution_apply, Function.comp_apply, one_div]
  rw [heq]; exact tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc0 hpos_ev)

/-- Boundary limit at $a^*(m, p)$ when $a^*(m, p) < \infty$:
$\lim_{s \to a^*(m, p)^-} \psi_{m, p}(s) = 1$. -/
theorem tendsto_riccatiSolution_criticalTime {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s)
    (hcrit : riccatiCriticalTime m p < ⊤) :
    Tendsto (riccatiSolution m p) (𝓝[<] (riccatiCriticalTime m p).toReal) (𝓝 1) := by
  rw [riccatiCriticalTime_eq_genCritTime] at hcrit ⊢
  have hlim := tendsto_genInvSol_crit_eq_one (sub_pos.mpr hp) (by linarith)
    (one_div_pos.mpr (sub_pos.mpr hp)) one_le_two hm hm_pos hcrit
  have heq : riccatiSolution m p =
      (fun y : ℝ ↦ y⁻¹) ∘ genInvSol m (p - 1) p (1 / (p - 1)) 2 := by
    ext s; rw [riccatiSolution_apply, riccatiInvSolution_def, Function.comp_apply, one_div]
  rw [heq]; simpa using (tendsto_inv₀ one_ne_zero).comp hlim

/-! ### Section 4: $p$-Euler–Lagrange Riccati ODE and variational bounds -/

/-- Desingularized $p$-Euler–Lagrange Riccati vector field for $\eta = 1/\psi$:
$1 + \frac{p}{p - 1} \mu(s) y + \frac{1}{p - 1} \max(y, 0)^p$. -/
def elRiccatiInvField (m : ℝ → ℝ) (p s y : ℝ) : ℝ :=
  1 + (p / (p - 1)) * (derivWithin m (Ici 0) s / m s) * y + (1 / (p - 1)) * max y 0 ^ p

/-- Equational unfolding of `elRiccatiInvField`. -/
theorem elRiccatiInvField_def (m : ℝ → ℝ) (p s y : ℝ) :
    elRiccatiInvField m p s y =
      1 + (p / (p - 1)) * (derivWithin m (Ici 0) s / m s) * y + (1 / (p - 1)) * max y 0 ^ p := by
  rw [elRiccatiInvField]

/-- Pointwise evaluation of `elRiccatiInvField`. -/
@[simp, grind =] theorem elRiccatiInvField_apply (m : ℝ → ℝ) (p s y : ℝ) :
    elRiccatiInvField m p s y =
      1 + (p / (p - 1)) * (derivWithin m (Ici 0) s / m s) * y + (1 / (p - 1)) * max y 0 ^ p := by
  rw [elRiccatiInvField]

/-- Critical exit time $a^*_{\mathrm{EL}}(m, p)$ for the $p$-Euler–Lagrange Riccati ODE. -/
def elRiccatiCriticalTime (m : ℝ → ℝ) (p : ℝ) : ℝ≥0∞ :=
  genCritTime m 1 (p / (p - 1)) (1 / (p - 1)) p

/-- Desingularized $p$-Euler–Lagrange Riccati solution $\eta_{\mathrm{EL}} = 1/\psi_{\mathrm{EL}}$.
-/
def elRiccatiInvSolution (m : ℝ → ℝ) (p s : ℝ) : ℝ :=
  genInvSol m 1 (p / (p - 1)) (1 / (p - 1)) p s

/-- Equational unfolding of `elRiccatiInvSolution`. -/
theorem elRiccatiInvSolution_def (m : ℝ → ℝ) (p s : ℝ) :
    elRiccatiInvSolution m p s = genInvSol m 1 (p / (p - 1)) (1 / (p - 1)) p s := by
  rw [elRiccatiInvSolution]

/-- $p$-Euler–Lagrange Riccati solution $\psi_{\mathrm{EL}} = 1/\eta_{\mathrm{EL}}$ solving
$\psi' = -(\psi^2 + \frac{p}{p - 1} \mu \psi + \frac{1}{p - 1} \psi^{2 - p})$. -/
def elRiccatiSolution (m : ℝ → ℝ) (p s : ℝ) : ℝ := 1 / elRiccatiInvSolution m p s

/-- Equational unfolding of `elRiccatiSolution`. -/
theorem elRiccatiSolution_def (m : ℝ → ℝ) (p s : ℝ) :
    elRiccatiSolution m p s = 1 / elRiccatiInvSolution m p s := by rw [elRiccatiSolution]

/-- Pointwise evaluation of `elRiccatiSolution`. -/
@[simp, grind =] theorem elRiccatiSolution_apply (m : ℝ → ℝ) (p s : ℝ) :
    elRiccatiSolution m p s = 1 / elRiccatiInvSolution m p s := by rw [elRiccatiSolution]

/-- Desingularized variable $\zeta(s) = \psi_{\mathrm{EL}}(s)^{1 - p} =
\eta_{\mathrm{EL}}(s)^{p - 1}$ for the $p$-Euler–Lagrange Riccati ODE. -/
def elRiccatiZeta (m : ℝ → ℝ) (p s : ℝ) : ℝ := elRiccatiInvSolution m p s ^ (p - 1)

/-- Equational unfolding of `elRiccatiZeta`. -/
theorem elRiccatiZeta_def (m : ℝ → ℝ) (p s : ℝ) :
    elRiccatiZeta m p s = elRiccatiInvSolution m p s ^ (p - 1) := by rw [elRiccatiZeta]

/-- Pointwise evaluation of `elRiccatiZeta`. -/
@[simp, grind =] theorem elRiccatiZeta_apply (m : ℝ → ℝ) (p s : ℝ) :
    elRiccatiZeta m p s = elRiccatiInvSolution m p s ^ (p - 1) := by rw [elRiccatiZeta]

/-- At $p = 2$, `elRiccatiCriticalTime m 2` coincides with `riccatiCriticalTime m 2`. -/
theorem elRiccatiCriticalTime_two (m : ℝ → ℝ) :
    elRiccatiCriticalTime m 2 = riccatiCriticalTime m 2 := by
  rw [elRiccatiCriticalTime, riccatiCriticalTime_eq_genCritTime]; norm_num

/-- At $p = 2$, `elRiccatiSolution m 2` coincides with `riccatiSolution m 2`. -/
theorem elRiccatiSolution_two (m : ℝ → ℝ) (s : ℝ) :
    elRiccatiSolution m 2 s = riccatiSolution m 2 s := by
  rw [elRiccatiSolution_apply, riccatiSolution_apply, elRiccatiInvSolution_def,
    riccatiInvSolution_def]; norm_num

/-- Strict positivity of `elRiccatiCriticalTime m p` for $p > 1$. -/
theorem elRiccatiCriticalTime_pos {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    0 < elRiccatiCriticalTime m p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨a, ha⟩ := nonempty_genInvSolSet zero_lt_one (div_pos (by linarith) hp1)
    (one_div_pos.mpr hp1) hp.le hm hm_pos
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr ha.1) (le_sSup (mem_image_of_mem _ ha))

/-- Initial condition $\eta_{\mathrm{EL}}(0) = 0$. -/
@[simp] theorem elRiccatiInvSolution_zero (m : ℝ → ℝ) (p : ℝ) :
    elRiccatiInvSolution m p 0 = 0 := by
  rw [elRiccatiInvSolution_def, genInvSol_zero]

/-- Right-hand derivative $\eta_{\mathrm{EL}}'(0^+) = 1$ at $s = 0$. -/
theorem hasDerivWithinAt_elRiccatiInvSolution_zero {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    HasDerivWithinAt (elRiccatiInvSolution m p) 1 (Ici 0) 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have heq : elRiccatiInvSolution m p = genInvSol m 1 (p / (p - 1)) (1 / (p - 1)) p := by
    ext s; rw [elRiccatiInvSolution_def]
  rw [heq]
  exact hasDerivWithinAt_genInvSol_zero zero_lt_one (div_pos (by linarith) hp1)
    (one_div_pos.mpr hp1) hp.le hm hm_pos

/-- On $(0, a^*_{\mathrm{EL}}(m, p))$, $0 < \eta_{\mathrm{EL}}(s) < 1$ and $\eta_{\mathrm{EL}}$
solves `elRiccatiInvField`. -/
theorem hasDerivAt_elRiccatiInvSolution {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {s : ℝ} (hs0 : 0 < s)
    (hs_lt : ENNReal.ofReal s < elRiccatiCriticalTime m p) :
    HasDerivAt (elRiccatiInvSolution m p)
      (elRiccatiInvField m p s (elRiccatiInvSolution m p s)) s ∧
      0 < elRiccatiInvSolution m p s ∧ elRiccatiInvSolution m p s < 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  exact hasDerivAt_genInvSol zero_lt_one (div_pos (by linarith) hp1)
    (one_div_pos.mpr hp1) hp.le hm hm_pos hs0 hs_lt

/-- On $(0, a^*_{\mathrm{EL}}(m, p))$, $\psi_{\mathrm{EL}}(s) > 1$. -/
theorem elRiccatiSolution_gt_one {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {s : ℝ} (hs0 : 0 < s)
    (hs_lt : ENNReal.ofReal s < elRiccatiCriticalTime m p) : 1 < elRiccatiSolution m p s := by
  obtain ⟨_, hpos, hlt1⟩ := hasDerivAt_elRiccatiInvSolution hp hm hm_pos hs0 hs_lt
  rw [elRiccatiSolution_apply, one_lt_div hpos]; exact hlt1

/-- $p$-Euler–Lagrange Riccati ODE satisfied by $\psi_{\mathrm{EL}}$ on
$(0, a^*_{\mathrm{EL}}(m, p))$. -/
theorem hasDerivAt_elRiccatiSolution {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {s : ℝ} (hs0 : 0 < s)
    (hs_lt : ENNReal.ofReal s < elRiccatiCriticalTime m p) :
    HasDerivAt (elRiccatiSolution m p)
      (-(elRiccatiSolution m p s ^ 2 +
        (p / (p - 1)) * logDeriv m s * elRiccatiSolution m p s +
        (1 / (p - 1)) * elRiccatiSolution m p s ^ (2 - p))) s := by
  obtain ⟨hd, hpos, _⟩ := hasDerivAt_elRiccatiInvSolution hp hm hm_pos hs0 hs_lt
  have heq : elRiccatiSolution m p = (elRiccatiInvSolution m p)⁻¹ := by
    ext r; rw [elRiccatiSolution_apply, Pi.inv_apply, one_div]
  rw [elRiccatiSolution_apply, logDeriv_apply, heq]; convert hd.inv hpos.ne' using 1
  rw [elRiccatiInvField_apply, derivWithin_Ici_zero_eq_deriv hs0, max_eq_left hpos.le,
    one_div (elRiccatiInvSolution m p s), Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le,
    neg_sub, Real.rpow_sub hpos, Real.rpow_two, inv_eq_one_div]
  field_simp [hpos.ne', (sub_pos.mpr hp).ne']

/-- ODE satisfied by $\zeta(s) = \psi_{\mathrm{EL}}(s)^{1 - p}$ on $(0, a^*_{\mathrm{EL}}(m, p))$.
-/
theorem hasDerivAt_elRiccatiZeta {p : ℝ} (hp : 1 < p) {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) {s : ℝ} (hs0 : 0 < s)
    (hs_lt : ENNReal.ofReal s < elRiccatiCriticalTime m p) :
    HasDerivAt (elRiccatiZeta m p)
      ((p - 1) * max (elRiccatiZeta m p s) 0 ^ ((p - 2) / (p - 1)) +
        p * logDeriv m s * elRiccatiZeta m p s + elRiccatiZeta m p s ^ 2) s := by
  obtain ⟨hd, hpos, _⟩ := hasDerivAt_elRiccatiInvSolution hp hm hm_pos hs0 hs_lt
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hz_pos : 0 < elRiccatiZeta m p s := Real.rpow_pos_of_pos hpos (p - 1)
  have hz_fun : elRiccatiZeta m p = fun y ↦ elRiccatiInvSolution m p y ^ (p - 1) := by
    ext y; rw [elRiccatiZeta_apply]
  rw [max_eq_left hz_pos.le, hz_fun, logDeriv_apply]; dsimp only
  rw [← Real.rpow_mul hpos.le, mul_div_cancel₀ _ hp1,
    ← Real.rpow_natCast (elRiccatiInvSolution m p s ^ (p - 1)) 2,
    ← Real.rpow_mul hpos.le, Nat.cast_ofNat]
  convert hd.rpow_const (p := p - 1) (Or.inl hpos.ne') using 1
  rw [elRiccatiInvField_apply, derivWithin_Ici_zero_eq_deriv hs0, max_eq_left hpos.le]
  have h1 : elRiccatiInvSolution m p s ^ (p - 1 - 1) * elRiccatiInvSolution m p s =
      elRiccatiInvSolution m p s ^ (p - 1) := by rw [← Real.rpow_add_one hpos.ne']; ring
  have h2 : elRiccatiInvSolution m p s ^ (p - 1 - 1) * elRiccatiInvSolution m p s ^ p =
      elRiccatiInvSolution m p s ^ ((p - 1) * 2) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  calc (p - 1) * elRiccatiInvSolution m p s ^ (p - 2) +
        p * (deriv m s / m s) * elRiccatiInvSolution m p s ^ (p - 1) +
        elRiccatiInvSolution m p s ^ ((p - 1) * 2)
      = (p - 1) * elRiccatiInvSolution m p s ^ (p - 1 - 1) +
          p * (deriv m s / m s) * (elRiccatiInvSolution m p s ^ (p - 1 - 1) *
            elRiccatiInvSolution m p s) +
          elRiccatiInvSolution m p s ^ (p - 1 - 1) * elRiccatiInvSolution m p s ^ p := by
        rw [h1, h2, show p - 1 - 1 = p - 2 by ring]
    _ = (1 + (p / (p - 1)) * (deriv m s / m s) * elRiccatiInvSolution m p s +
          (1 / (p - 1)) * elRiccatiInvSolution m p s ^ p) *
          (p - 1) * elRiccatiInvSolution m p s ^ (p - 1 - 1) := by field_simp [hp1]


end Papers.arxiv_2303_09320

end
