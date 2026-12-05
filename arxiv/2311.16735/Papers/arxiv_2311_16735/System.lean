module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.ODE.LocalFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rosenzweig–MacArthur Predator-Prey System, Global Flow, Regions, and Lyapunov Bounds

Formalizes the rescaled predator-prey system `(*)` (Eq. (1.1)–(1.3)), the standing assumption
`(**)`, the positive-quadrant invariance and global forward/two-sided ODE flow, the four
phase-plane isocline regions (Regions 1–4), and the Lyapunov function $W_\lambda$ showing that
every non-constant periodic orbit in the positive quadrant satisfies
$1 - a - \lambda < s_{\max} < 1$ (hence $0.8 < s_{\max} < 1$ under `(**)`).

## Main declarations

* `Papers.«arxiv-2311.16735».Params`, `Params.h`, `Params.IsSmallParam`,
  `Params.vectorField`, `Params.ofRosenzweigMacArthur`, `Params.rosenzweigMacArthur_transform`.
* `Papers.«arxiv-2311.16735».Params.posQuad`, `Params.posEquilibrium`,
  `Params.IsPositiveSolOn`, `Params.IsPeriodicPositiveSol`.
* `Papers.«arxiv-2311.16735».Params.eqOn_of_solOn_ordConnected`,
  `Params.existsUnique_globalForward_positiveSol`, `Params.forwardFlow`.
* `Papers.«arxiv-2311.16735».Params.inRegion1`, `Params.inRegion2`,
  `Params.inRegion3`, `Params.inRegion4`, `Params.lyapW`,
  `Params.smax_bounds_of_isPeriodicPositiveSol`.

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Eq. (1.1) (`eqmain`) and Eq. (1.2)–(1.3) (`Rosenzweig-MacArthur`, `def-parameters`):
    `Params`, `Params.h`, `Params.vectorField`, `Params.ofRosenzweigMacArthur`,
    `Params.rosenzweigMacArthur_transform`.
  - Eq. (`**`) (`eq:assumption_parameters`): `Params.IsSmallParam`.
  - Section 1 ("The proof of Theorem A", lines 486–505): invariance of `x, s > 0`, Regions 1–4,
    and Lyapunov lower bound on `s_max`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2311_16735

/-! ### 1. Parameters, Isocline Function, and Standing Assumptions -/

/-- Positive parameters `(a, λ, m)` of the rescaled Rosenzweig–MacArthur predator-prey system
`s' = (h(s) - x) s`, `x' = m (s - λ) x` with `h(s) = (1 - s)(s + a)` and `2λ + a < 1`. -/
@[ext]
structure Params where
  /-- Prey carrying-capacity / half-saturation parameter `a > 0`. -/
  a : ℝ
  /-- Predator mortality / break-even prey threshold `λ > 0`. -/
  lam : ℝ
  /-- Predator-to-prey time-scale parameter `m > 0`. -/
  m : ℝ
  ha : 0 < a
  hlam : 0 < lam
  hm : 0 < m
  hcond : 2 * lam + a < 1

namespace Params

/-- Prey isocline polynomial `h(s) = (1 - s)(s + a)`. -/
def h (p : Params) (s : ℝ) : ℝ := (1 - s) * (s + p.a)

theorem h_def (p : Params) (s : ℝ) : p.h s = (1 - s) * (s + p.a) := rfl

@[simp, grind =]
theorem h_apply (p : Params) (s : ℝ) : p.h s = (1 - s) * (s + p.a) := rfl

theorem h_zero (p : Params) : p.h 0 = p.a := by simp [h]

theorem h_one (p : Params) : p.h 1 = 0 := by simp [h]

theorem h_pos_of_mem_Icc {p : Params} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : 0 < p.h s := by
  have ha := p.ha
  rw [h]; exact mul_pos (sub_pos.mpr hs1) (by linarith)

theorem h_gt_a_of_mem_Ioo {p : Params} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 - p.a) :
    p.a < p.h s := by
  rw [h]; nlinarith

theorem h_lt_hlam_of_lt {p : Params} {s : ℝ} (hs : s < p.lam) : p.h s < p.h p.lam := by
  have h1 : p.h p.lam - p.h s = (p.lam - s) * (1 - p.a - p.lam - s) := by
    simp only [h]; ring
  have h2 : 0 < 1 - p.a - p.lam - s := by linarith [p.hcond]
  linarith [mul_pos (sub_pos.mpr hs) h2]

theorem h_eq_sub_sq (p : Params) (s : ℝ) :
    p.h s = (1 + p.a) ^ 2 / 4 - (s - (1 - p.a) / 2) ^ 2 := by
  simp only [h]; ring

theorem h_le_top (p : Params) (s : ℝ) : p.h s ≤ (1 + p.a) ^ 2 / 4 := by
  rw [h_eq_sub_sq]; linarith [sq_nonneg (s - (1 - p.a) / 2)]

theorem h_strictMonoOn (p : Params) : StrictMonoOn p.h (Iic ((1 - p.a) / 2)) := by
  intro x hx y hy hxy
  simp only [h_eq_sub_sq]
  have hx' : x ≤ (1 - p.a) / 2 := hx
  have hy' : y ≤ (1 - p.a) / 2 := hy
  nlinarith

theorem h_strictAntiOn (p : Params) : StrictAntiOn p.h (Ici ((1 - p.a) / 2)) := by
  intro x hx y hy hxy
  simp only [h_eq_sub_sq]
  have hx' : (1 - p.a) / 2 ≤ x := hx
  have hy' : (1 - p.a) / 2 ≤ y := hy
  nlinarith

theorem hlam_pos (p : Params) : 0 < p.h p.lam :=
  h_pos_of_mem_Icc p.hlam.le (by linarith [p.ha, p.hcond])

theorem a_lt_hlam (p : Params) : p.a < p.h p.lam :=
  h_gt_a_of_mem_Ioo p.hlam (by linarith [p.hlam, p.hcond])

theorem lam_add_a_lt_one (p : Params) : p.lam + p.a < 1 := by
  linarith [p.hlam, p.hcond]

theorem hlam_lt_lam_add_a (p : Params) : p.h p.lam < p.lam + p.a := by
  rw [h]; nlinarith [p.ha, p.hlam, p.hcond]

theorem hasDerivAt_h (p : Params) (s : ℝ) : HasDerivAt p.h (1 - p.a - 2 * s) s := by
  have hf : p.h = fun t ↦ (1 - t) * (t + p.a) := rfl
  rw [hf]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ t + p.a) 1 s := (hasDerivAt_id s).add_const p.a
  convert h1.mul h2 using 1; ring

theorem contDiff_h (p : Params) : ContDiff ℝ ⊤ p.h := by
  have hf : p.h = fun t ↦ (1 - t) * (t + p.a) := rfl
  rw [hf]
  exact (contDiff_const.sub contDiff_id).mul (contDiff_id.add contDiff_const)

/-- Standing small-parameter assumption `(**)` of the paper: either `a ≤ 1/20` and `λ ≤ 1/20`,
or `a ≤ 1/10` and `λ ≤ 1/100`. -/
def IsSmallParam (p : Params) : Prop :=
  (p.a ≤ 1 / 20 ∧ p.lam ≤ 1 / 20) ∨ (p.a ≤ 1 / 10 ∧ p.lam ≤ 1 / 100)

theorem isSmallParam_def (p : Params) :
    p.IsSmallParam ↔
      (p.a ≤ 1 / 20 ∧ p.lam ≤ 1 / 20) ∨ (p.a ≤ 1 / 10 ∧ p.lam ≤ 1 / 100) := Iff.rfl

theorem IsSmallParam.a_le {p : Params} (hp : p.IsSmallParam) : p.a ≤ 1 / 10 := by
  rcases hp with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith

theorem IsSmallParam.lam_le {p : Params} (hp : p.IsSmallParam) : p.lam ≤ 1 / 20 := by
  rcases hp with ⟨_, hl⟩ | ⟨_, hl⟩ <;> linarith

theorem IsSmallParam.a_add_lam_le {p : Params} (hp : p.IsSmallParam) : p.a + p.lam ≤ 11 / 100 := by
  rcases hp with ⟨ha, hl⟩ | ⟨ha, hl⟩ <;> linarith

theorem IsSmallParam.one_sub_a_sub_lam_gt {p : Params} (hp : p.IsSmallParam) :
    0.8 < 1 - p.a - p.lam := by
  linarith [hp.a_add_lam_le]

theorem IsSmallParam.lam_lt_half_sub {p : Params} (hp : p.IsSmallParam) :
    p.lam < (1 - p.a) / 2 := by
  linarith [hp.a_le, hp.lam_le]

theorem IsSmallParam.hlam_lt_check {p : Params} (hp : p.IsSmallParam) : p.h p.lam < 11 / 100 := by
  have h1 : p.h p.lam < p.lam + p.a := p.hlam_lt_lam_add_a
  linarith [hp.a_add_lam_le]

/-- Vector field `F(s, x) = ((h(s) - x) s, m (s - λ) x)` on `ℝ × ℝ`, ordering coordinates as
`(s, x)` (prey `s`, predator `x`). -/
def vectorField (p : Params) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((p.h z.1 - z.2) * z.1, p.m * (z.1 - p.lam) * z.2)

theorem vectorField_def (p : Params) (z : ℝ × ℝ) :
    p.vectorField z = ((p.h z.1 - z.2) * z.1, p.m * (z.1 - p.lam) * z.2) := rfl

@[simp, grind =]
theorem vectorField_fst (p : Params) (s x : ℝ) :
    (p.vectorField (s, x)).1 = (p.h s - x) * s := rfl

@[simp, grind =]
theorem vectorField_snd (p : Params) (s x : ℝ) :
    (p.vectorField (s, x)).2 = p.m * (s - p.lam) * x := rfl

theorem contDiff_vectorField (p : Params) : ContDiff ℝ ⊤ p.vectorField := by
  have hf : p.vectorField = fun z : ℝ × ℝ ↦
      ((p.h z.1 - z.2) * z.1, p.m * (z.1 - p.lam) * z.2) := rfl
  rw [hf]
  exact (((p.contDiff_h.comp contDiff_fst).sub contDiff_snd).mul contDiff_fst).prodMk
    ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).mul contDiff_snd)

/-- Smoothness of `vectorField` at any finite or infinite order `n`. -/
theorem contDiff_vectorField_of_le (p : Params) (n : ℕ∞) : ContDiff ℝ n p.vectorField :=
  p.contDiff_vectorField.of_le le_top

/-- **Rosenzweig–MacArthur transformation (Eq. (1.2)–(1.3))**: given positive biological
parameters `(r, K, H, p_eff, d)` with `d < p_eff` and `2 d H / ((p_eff - d) K) + H / K < 1`,
construct `Params` via `a = H / K`, `m = (p_eff - d) / r`, `λ = d H / ((p_eff - d) K)`, and for
any `q : ℝ`, any time-rescaled solution `(S(t), X(t))` of Eq. (1.2) satisfying
`t'(τ) = (H + S(t(τ))) / (r K)` yields `(s(τ), x(τ)) = (S(t(τ)) / K, q X(t(τ)) / (r K))`
solving Eq. (1.1). -/
noncomputable def ofRosenzweigMacArthur {r K H peff d : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hH : 0 < H) (hd : 0 < d) (hdp : d < peff)
    (hsub : 2 * (d * H / ((peff - d) * K)) + H / K < 1) : Params where
  a := H / K
  lam := d * H / ((peff - d) * K)
  m := (peff - d) / r
  ha := div_pos hH hK
  hlam := div_pos (mul_pos hd hH) (mul_pos (sub_pos.mpr hdp) hK)
  hm := div_pos (sub_pos.mpr hdp) hr
  hcond := hsub

theorem rosenzweigMacArthur_transform {r K q H peff d : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hH : 0 < H) (hd : 0 < d) (hdp : d < peff)
    (hsub : 2 * (d * H / ((peff - d) * K)) + H / K < 1)
    {S X t : ℝ → ℝ} {τ : ℝ} (ht_pos : 0 < H + S (t τ))
    (ht' : HasDerivAt t ((H + S (t τ)) / (r * K)) τ)
    (hS : HasDerivAt S (r * S (t τ) * (1 - S (t τ) / K) - q * X (t τ) * S (t τ) / (H + S (t τ)))
      (t τ))
    (hX : HasDerivAt X (peff * X (t τ) * S (t τ) / (H + S (t τ)) - d * X (t τ)) (t τ)) :
    let p := ofRosenzweigMacArthur hr hK hH hd hdp hsub
    let s := fun u ↦ S (t u) / K
    let x := fun u ↦ q * X (t u) / (r * K)
    HasDerivAt (fun u ↦ (s u, x u)) (p.vectorField (s τ, x τ)) τ := by
  dsimp only
  have hs_d : HasDerivAt (fun u ↦ S (t u) / K)
      (((ofRosenzweigMacArthur hr hK hH hd hdp hsub).h (S (t τ) / K) -
        q * X (t τ) / (r * K)) * (S (t τ) / K)) τ := by
    have hc := (hS.comp τ ht').div_const K
    refine hc.congr_deriv ?_
    simp only [ofRosenzweigMacArthur, h]
    have hK0 : K ≠ 0 := hK.ne'
    have hr0 : r ≠ 0 := hr.ne'
    have hHS0 : H + S (t τ) ≠ 0 := ht_pos.ne'
    field_simp
    ring
  have hx_d : HasDerivAt (fun u ↦ q * X (t u) / (r * K))
      ((ofRosenzweigMacArthur hr hK hH hd hdp hsub).m *
        (S (t τ) / K - (ofRosenzweigMacArthur hr hK hH hd hdp hsub).lam) *
        (q * X (t τ) / (r * K))) τ := by
    have hc := ((hX.comp τ ht').const_mul q).div_const (r * K)
    refine hc.congr_deriv ?_
    simp only [ofRosenzweigMacArthur]
    have hK0 : K ≠ 0 := hK.ne'
    have hr0 : r ≠ 0 := hr.ne'
    have hpe0 : peff - d ≠ 0 := (sub_pos.mpr hdp).ne'
    have hHS0 : H + S (t τ) ≠ 0 := ht_pos.ne'
    field_simp
    ring
  exact hs_d.prodMk hx_d

/-! ### 2. Positive Quadrant, Global Forward & Two-Sided Flow, and Uniqueness -/

/-- Open positive quadrant `{z = (s, x) | 0 < s ∧ 0 < x}` in `ℝ × ℝ`. -/
def posQuad : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}

theorem posQuad_def : posQuad = {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := rfl

@[simp, grind =]
theorem mem_posQuad_iff {z : ℝ × ℝ} : z ∈ posQuad ↔ 0 < z.1 ∧ 0 < z.2 := Iff.rfl

theorem isOpen_posQuad : IsOpen posQuad :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

/-- Positive equilibrium `(s*, x*) = (λ, h(λ))`. -/
def posEquilibrium (p : Params) : ℝ × ℝ := (p.lam, p.h p.lam)

theorem posEquilibrium_def (p : Params) : p.posEquilibrium = (p.lam, p.h p.lam) := rfl

@[simp, grind =]
theorem posEquilibrium_fst (p : Params) : p.posEquilibrium.1 = p.lam := rfl

@[simp, grind =]
theorem posEquilibrium_snd (p : Params) : p.posEquilibrium.2 = p.h p.lam := rfl

theorem posEquilibrium_mem_posQuad (p : Params) : p.posEquilibrium ∈ posQuad :=
  ⟨p.hlam, p.hlam_pos⟩

theorem vectorField_posEquilibrium (p : Params) : p.vectorField p.posEquilibrium = 0 := by
  ext <;> simp [posEquilibrium, vectorField]

/-- A solution `(s, x) : ℝ → ℝ × ℝ` of `vectorField` on an interval/set `I` staying in the open
positive quadrant. -/
def IsPositiveSolOn (p : Params) (γ : ℝ → ℝ × ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, γ t ∈ posQuad ∧ HasDerivAt γ (p.vectorField (γ t)) t

/-- A non-constant periodic solution of `vectorField` in the open positive quadrant with period
`T > 0`. -/
def IsPeriodicPositiveSol (p : Params) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧ p.IsPositiveSolOn γ univ ∧ Function.Periodic γ T ∧ ∃ t₁ t₂, γ t₁ ≠ γ t₂

theorem IsPositiveSolOn.mono {p : Params} {γ : ℝ → ℝ × ℝ} {I J : Set ℝ}
    (hγ : p.IsPositiveSolOn γ I) (hJI : J ⊆ I) : p.IsPositiveSolOn γ J :=
  fun t ht ↦ hγ t (hJI ht)

theorem IsPositiveSolOn.s_pos {p : Params} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : p.IsPositiveSolOn γ I) {t : ℝ} (ht : t ∈ I) : 0 < (γ t).1 := (hγ t ht).1.1

theorem IsPositiveSolOn.x_pos {p : Params} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : p.IsPositiveSolOn γ I) {t : ℝ} (ht : t ∈ I) : 0 < (γ t).2 := (hγ t ht).1.2

theorem IsPositiveSolOn.hasDerivAt_s {p : Params} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : p.IsPositiveSolOn γ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun u ↦ (γ u).1) ((p.h (γ t).1 - (γ t).2) * (γ t).1) t :=
  ((hγ t ht).2.fst)

theorem IsPositiveSolOn.hasDerivAt_x {p : Params} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : p.IsPositiveSolOn γ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun u ↦ (γ u).2) (p.m * ((γ t).1 - p.lam) * (γ t).2) t :=
  ((hγ t ht).2.snd)

theorem IsPositiveSolOn.continuousOn {p : Params} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : p.IsPositiveSolOn γ I) : ContinuousOn γ I :=
  fun t ht ↦ (hγ t ht).2.continuousAt.continuousWithinAt

theorem IsPositiveSolOn.shift {p : Params} {γ : ℝ → ℝ × ℝ} {I : Set ℝ} {τ : ℝ}
    (hγ : p.IsPositiveSolOn γ I) :
    p.IsPositiveSolOn (fun t ↦ γ (t + τ)) ((fun t ↦ t + τ) ⁻¹' I) := fun t ht ↦ by
  refine ⟨(hγ (t + τ) ht).1, ?_⟩
  have hd := ((hγ (t + τ) ht).2).scomp t ((hasDerivAt_id' t).add_const τ)
  simpa only [Function.comp_def, one_smul] using hd

/-- Uniqueness of ODE solutions on any order-connected set `I` containing `t₀`: two solutions
on `I` matching at `t₀ ∈ I` agree on all of `I`. -/
theorem eqOn_of_solOn_ordConnected {p : Params} {γ₁ γ₂ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h₁ : ∀ t ∈ I, HasDerivAt γ₁ (p.vectorField (γ₁ t)) t)
    (h₂ : ∀ t ∈ I, HasDerivAt γ₂ (p.vectorField (γ₂ t)) t)
    (heq : γ₁ t₀ = γ₂ t₀) : EqOn γ₁ γ₂ I := by
  intro t ht
  have hv_lip : LocallyLipschitzOn univ p.vectorField :=
    ((p.contDiff_vectorField_of_le 1).contDiffOn).locallyLipschitzOn convex_univ
  rcases le_total t₀ t with hle | hge
  · have hsub : Icc t₀ t ⊆ I := hI.out ht₀ ht
    let K : Set (ℝ × ℝ) := (γ₁ '' Icc t₀ t) ∪ (γ₂ '' Icc t₀ t)
    have hK_comp : IsCompact K :=
      (isCompact_Icc.image_of_continuousOn
        (fun u hu ↦ (h₁ u (hsub hu)).continuousAt.continuousWithinAt)).union
        (isCompact_Icc.image_of_continuousOn
          (fun u hu ↦ (h₂ u (hsub hu)).continuousAt.continuousWithinAt))
    obtain ⟨L, hL⟩ := (hv_lip.mono (subset_univ K)).exists_lipschitzOnWith_of_compact hK_comp
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ p.vectorField) (s := fun _ ↦ K)
      (fun _ _ ↦ hL)
      (fun u hu ↦ (h₁ u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (h₁ u (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt)
      (fun u hu ↦ Or.inl ⟨u, Ico_subset_Icc_self hu, rfl⟩)
      (fun u hu ↦ (h₂ u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (h₂ u (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt)
      (fun u hu ↦ Or.inr ⟨u, Ico_subset_Icc_self hu, rfl⟩)
      heq ⟨hle, le_rfl⟩
  · have hsub : Icc t t₀ ⊆ I := hI.out ht ht₀
    let K : Set (ℝ × ℝ) := (γ₁ '' Icc t t₀) ∪ (γ₂ '' Icc t t₀)
    have hK_comp : IsCompact K :=
      (isCompact_Icc.image_of_continuousOn
        (fun u hu ↦ (h₁ u (hsub hu)).continuousAt.continuousWithinAt)).union
        (isCompact_Icc.image_of_continuousOn
          (fun u hu ↦ (h₂ u (hsub hu)).continuousAt.continuousWithinAt))
    obtain ⟨L, hL⟩ := (hv_lip.mono (subset_univ K)).exists_lipschitzOnWith_of_compact hK_comp
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ p.vectorField) (s := fun _ ↦ K)
      (fun _ _ ↦ hL)
      (fun u hu ↦ (h₁ u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (h₁ u (hsub (Ioc_subset_Icc_self hu))).hasDerivWithinAt)
      (fun u hu ↦ Or.inl ⟨u, Ioc_subset_Icc_self hu, rfl⟩)
      (fun u hu ↦ (h₂ u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (h₂ u (hsub (Ioc_subset_Icc_self hu))).hasDerivWithinAt)
      (fun u hu ↦ Or.inr ⟨u, Ioc_subset_Icc_self hu, rfl⟩)
      heq ⟨le_rfl, hge⟩

/-- In log coordinates `(u, w) = (ln s, ln x)`, the vector field `((h(e^u) - e^w), m(e^u - λ))`
is `C^∞` on `ℝ × ℝ` and admits a unique global forward solution on `[0, ∞)` for every initial
condition `(u₀, w₀) ∈ ℝ × ℝ`. -/
noncomputable def logVectorField (p : Params) (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.h (Real.exp z.1) - Real.exp z.2, p.m * (Real.exp z.1 - p.lam))

theorem contDiff_logVectorField (p : Params) : ContDiff ℝ ⊤ p.logVectorField := by
  have hf : p.logVectorField = fun z : ℝ × ℝ ↦
      (p.h (Real.exp z.1) - Real.exp z.2, p.m * (Real.exp z.1 - p.lam)) := rfl
  rw [hf]
  exact ((p.contDiff_h.comp (Real.contDiff_exp.comp contDiff_fst)).sub
    (Real.contDiff_exp.comp contDiff_snd)).prodMk
    (contDiff_const.mul ((Real.contDiff_exp.comp contDiff_fst).sub contDiff_const))

theorem existsUnique_globalForward_logSol (p : Params) (u₀ w₀ : ℝ) :
    ∃ z : ℝ → ℝ × ℝ,
      z 0 = (u₀, w₀) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (p.logVectorField (z t)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < t → HasDerivAt z (p.logVectorField (z t)) t) := by
  have hv_lip : LocallyLipschitzOn univ p.logVectorField :=
    ((p.contDiff_logVectorField.of_le le_top).contDiffOn).locallyLipschitzOn convex_univ
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ (u₀, w₀)) with
    ⟨z, hz, _⟩ | ⟨T_max, hT_pos, z, _, hz, _, hexit⟩
  · exact ⟨z, hz.apply_zero, fun t ht ↦ hz.hasDerivWithinAt ht, fun t _ ht0 ↦ hz.hasDerivAt ht0⟩
  · exfalso
    let Mh : ℝ := (1 + p.a) ^ 2 / 4
    have hMh_nonneg : 0 ≤ Mh := by positivity
    have hu_deriv : ∀ t ∈ Ioo 0 T_max,
        HasDerivAt (fun r ↦ (z r).1) (p.logVectorField (z t)).1 t := fun t ht ↦
      (hz.hasDerivAt ht).fst
    have hw_deriv : ∀ t ∈ Ioo 0 T_max,
        HasDerivAt (fun r ↦ (z r).2) (p.logVectorField (z t)).2 t := fun t ht ↦
      (hz.hasDerivAt ht).snd
    have hu_le : ∀ t ∈ Ico 0 T_max, (z t).1 ≤ u₀ + Mh * T_max := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | h0t
      · rw [hz.apply_zero]; dsimp; linarith [mul_nonneg hMh_nonneg hT_pos.le]
      · have hsub : Icc 0 t ⊆ Ico 0 T_max := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
        have hcont : ContinuousOn (fun r ↦ (z r).1) (Icc 0 t) :=
          continuousOn_fst.comp (hz.continuousOn.mono hsub) (mapsTo_univ _ _)
        have hdiff : DifferentiableOn ℝ (fun r ↦ (z r).1) (interior (Icc 0 t)) := fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hu_deriv r ⟨hr.1, hr.2.trans ht.2⟩).differentiableAt.differentiableWithinAt
        have hbd : ∀ r ∈ interior (Icc 0 t), deriv (fun s ↦ (z s).1) r ≤ Mh := fun r hr ↦ by
          rw [interior_Icc] at hr
          rw [(hu_deriv r ⟨hr.1, hr.2.trans ht.2⟩).deriv]
          dsimp [logVectorField, h]
          have htop : p.h (Real.exp (z r).1) ≤ Mh := p.h_le_top _
          rw [h] at htop
          have hexp : 0 < Real.exp (z r).2 := Real.exp_pos _
          linarith
        have hmv := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le hcont hdiff hbd 0
          ⟨le_rfl, h0t.le⟩ t ⟨h0t.le, le_rfl⟩ h0t.le
        rw [hz.apply_zero, sub_zero] at hmv
        have hmul : Mh * t ≤ Mh * T_max := mul_le_mul_of_nonneg_left ht.2.le hMh_nonneg
        dsimp at hmv; linarith
    let U_hi : ℝ := u₀ + Mh * T_max
    let S_hi : ℝ := Real.exp U_hi
    let Mw : ℝ := p.m * max p.lam S_hi
    have hMw_nonneg : 0 ≤ Mw := mul_nonneg p.hm.le (le_max_of_le_left p.hlam.le)
    have hw_bd : ∀ t ∈ Ico 0 T_max, |(z t).2 - w₀| ≤ Mw * T_max := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | h0t
      · rw [hz.apply_zero]; simp only [sub_self, abs_zero]; exact mul_nonneg hMw_nonneg hT_pos.le
      · have hsub : Icc 0 t ⊆ Ico 0 T_max := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
        have hcont : ContinuousOn (fun r ↦ (z r).2) (Icc 0 t) :=
          continuousOn_snd.comp (hz.continuousOn.mono hsub) (mapsTo_univ _ _)
        have hdiff : DifferentiableOn ℝ (fun r ↦ (z r).2) (interior (Icc 0 t)) := fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hw_deriv r ⟨hr.1, hr.2.trans ht.2⟩).differentiableAt.differentiableWithinAt
        have hlo : ∀ r ∈ interior (Icc 0 t), -Mw ≤ deriv (fun s ↦ (z s).2) r := by
          intro r hr; rw [interior_Icc] at hr
          have hr_ico : r ∈ Ico 0 T_max := ⟨hr.1.le, hr.2.trans ht.2⟩
          rw [(hw_deriv r ⟨hr.1, hr.2.trans ht.2⟩).deriv]
          dsimp [logVectorField]
          have h1 : p.lam ≤ max p.lam S_hi := le_max_left _ _
          have hexp_pos : 0 < Real.exp (z r).1 := Real.exp_pos _
          have hm : 0 < p.m := p.hm
          nlinarith
        have hhi : ∀ r ∈ interior (Icc 0 t), deriv (fun s ↦ (z s).2) r ≤ Mw := by
          intro r hr; rw [interior_Icc] at hr
          have hr_ico : r ∈ Ico 0 T_max := ⟨hr.1.le, hr.2.trans ht.2⟩
          rw [(hw_deriv r ⟨hr.1, hr.2.trans ht.2⟩).deriv]
          dsimp [logVectorField]
          have hexp_le : Real.exp (z r).1 ≤ S_hi := Real.exp_le_exp.mpr (hu_le r hr_ico)
          have h1 : S_hi ≤ max p.lam S_hi := le_max_right _ _
          have hlam : 0 < p.lam := p.hlam
          have hm : 0 < p.m := p.hm
          nlinarith
        have hmv_lo := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv hcont hdiff hlo 0
          ⟨le_rfl, h0t.le⟩ t ⟨h0t.le, le_rfl⟩ h0t.le
        have hmv_hi := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le hcont hdiff hhi 0
          ⟨le_rfl, h0t.le⟩ t ⟨h0t.le, le_rfl⟩ h0t.le
        rw [hz.apply_zero, sub_zero] at hmv_lo hmv_hi
        have hmul : Mw * t ≤ Mw * T_max := mul_le_mul_of_nonneg_left ht.2.le hMw_nonneg
        rw [abs_le]; constructor <;> dsimp at hmv_lo hmv_hi <;> linarith
    have hw_le : ∀ t ∈ Ico 0 T_max, (z t).2 ≤ w₀ + Mw * T_max := fun t ht ↦ by
      linarith [(abs_le.mp (hw_bd t ht)).2]
    let W_hi : ℝ := w₀ + Mw * T_max
    let Mu : ℝ := max Mh ((S_hi + p.a) * S_hi + Real.exp W_hi)
    have hMu_nonneg : 0 ≤ Mu := le_max_of_le_left hMh_nonneg
    have hu_bd : ∀ t ∈ Ico 0 T_max, |(z t).1 - u₀| ≤ Mu * T_max := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | h0t
      · rw [hz.apply_zero]; simp only [sub_self, abs_zero]; exact mul_nonneg hMu_nonneg hT_pos.le
      · have hsub : Icc 0 t ⊆ Ico 0 T_max := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
        have hcont : ContinuousOn (fun r ↦ (z r).1) (Icc 0 t) :=
          continuousOn_fst.comp (hz.continuousOn.mono hsub) (mapsTo_univ _ _)
        have hdiff : DifferentiableOn ℝ (fun r ↦ (z r).1) (interior (Icc 0 t)) := fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hu_deriv r ⟨hr.1, hr.2.trans ht.2⟩).differentiableAt.differentiableWithinAt
        have hlo : ∀ r ∈ interior (Icc 0 t), -Mu ≤ deriv (fun s ↦ (z s).1) r := by
          intro r hr; rw [interior_Icc] at hr
          have hr_ico : r ∈ Ico 0 T_max := ⟨hr.1.le, hr.2.trans ht.2⟩
          rw [(hu_deriv r ⟨hr.1, hr.2.trans ht.2⟩).deriv]
          dsimp [logVectorField, h]
          have hs_pos : 0 < Real.exp (z r).1 := Real.exp_pos _
          have hs_le : Real.exp (z r).1 ≤ S_hi := Real.exp_le_exp.mpr (hu_le r hr_ico)
          have hx_le : Real.exp (z r).2 ≤ Real.exp W_hi := Real.exp_le_exp.mpr (hw_le r hr_ico)
          have ha_pos : 0 < p.a := p.ha
          have hh_bot :
              -((S_hi + p.a) * S_hi) ≤ (1 - Real.exp (z r).1) * (Real.exp (z r).1 + p.a) := by
            nlinarith
          have hmu_r : (S_hi + p.a) * S_hi + Real.exp W_hi ≤ Mu := le_max_right _ _
          linarith
        have hhi : ∀ r ∈ interior (Icc 0 t), deriv (fun s ↦ (z s).1) r ≤ Mu := by
          intro r hr; rw [interior_Icc] at hr
          rw [(hu_deriv r ⟨hr.1, hr.2.trans ht.2⟩).deriv]
          dsimp [logVectorField, h]
          have htop : p.h (Real.exp (z r).1) ≤ Mh := p.h_le_top _
          rw [h] at htop
          have hexp : 0 < Real.exp (z r).2 := Real.exp_pos _
          have hmu_l : Mh ≤ Mu := le_max_left _ _
          linarith
        have hmv_lo := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv hcont hdiff hlo 0
          ⟨le_rfl, h0t.le⟩ t ⟨h0t.le, le_rfl⟩ h0t.le
        have hmv_hi := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le hcont hdiff hhi 0
          ⟨le_rfl, h0t.le⟩ t ⟨h0t.le, le_rfl⟩ h0t.le
        rw [hz.apply_zero, sub_zero] at hmv_lo hmv_hi
        have hmul : Mu * t ≤ Mu * T_max := mul_le_mul_of_nonneg_left ht.2.le hMu_nonneg
        rw [abs_le]; constructor <;> dsimp at hmv_lo hmv_hi <;> linarith
    let K : Set (ℝ × ℝ) := Icc (u₀ - Mu * T_max) (u₀ + Mu * T_max) ×ˢ
        Icc (w₀ - Mw * T_max) (w₀ + Mw * T_max)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    obtain ⟨t₀, ht₀, hout⟩ := hexit K hK_comp (subset_univ K)
    have hmem_u : (z t₀).1 ∈ Icc (u₀ - Mu * T_max) (u₀ + Mu * T_max) := by
      have habs := abs_le.mp (hu_bd t₀ ht₀)
      exact ⟨by linarith, by linarith⟩
    have hmem_w : (z t₀).2 ∈ Icc (w₀ - Mw * T_max) (w₀ + Mw * T_max) := by
      have habs := abs_le.mp (hw_bd t₀ ht₀)
      exact ⟨by linarith, by linarith⟩
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨hmem_u, hmem_w⟩

/-- **Global forward existence and uniqueness in the positive quadrant**: for every `(s₀, x₀)`
with `0 < s₀` and `0 < x₀`, there exists a unique global forward solution `γ : ℝ → ℝ × ℝ` on
`[0, ∞)` staying in `posQuad`. -/
theorem existsUnique_globalForward_positiveSol (p : Params) {s₀ x₀ : ℝ}
    (hs₀ : 0 < s₀) (hx₀ : 0 < x₀) :
    ∃ γ : ℝ → ℝ × ℝ,
      γ 0 = (s₀, x₀) ∧
      p.IsPositiveSolOn γ (Ici 0) ∧
      ∀ δ : ℝ → ℝ × ℝ, δ 0 = (s₀, x₀) → p.IsPositiveSolOn δ (Ici 0) → EqOn δ γ (Ici 0) := by
  obtain ⟨z, hz0, hzd_ici, hzd⟩ := p.existsUnique_globalForward_logSol (Real.log s₀) (Real.log x₀)
  let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.exp (z t).1, Real.exp (z t).2)
  have hγ0 : γ 0 = (s₀, x₀) := by
    simp only [γ, hz0, Real.exp_log hs₀, Real.exp_log hx₀]
  have hγ_pos : ∀ t ∈ Ici (0 : ℝ), γ t ∈ posQuad := fun t _ ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩
  have hγ_ici : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt γ (p.vectorField (γ t)) (Ici 0) t := fun t ht ↦ by
    have hz1 : HasDerivWithinAt (fun r ↦ (z r).1) (p.logVectorField (z t)).1 (Ici 0) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hzd_ici t ht)
    have hz2 : HasDerivWithinAt (fun r ↦ (z r).2) (p.logVectorField (z t)).2 (Ici 0) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hzd_ici t ht)
    have h1' : HasDerivWithinAt (fun r ↦ Real.exp (z r).1)
        ((p.vectorField (γ t)).1) (Ici 0) t := by
      refine hz1.exp.congr_deriv ?_
      simp only [logVectorField, vectorField, γ]; ring
    have h2' : HasDerivWithinAt (fun r ↦ Real.exp (z r).2)
        ((p.vectorField (γ t)).2) (Ici 0) t := by
      refine hz2.exp.congr_deriv ?_
      simp only [logVectorField, vectorField, γ]; ring
    exact h1'.prodMk h2'
  have h_local : ∃ ε > 0, ∃ γ_loc : ℝ → ℝ × ℝ,
      γ_loc 0 = (s₀, x₀) ∧ ∀ t ∈ Ioo (-ε) ε, HasDerivAt γ_loc (p.vectorField (γ_loc t)) t := by
    obtain ⟨Φ, _, hΦ0, _, hΦ_ev⟩ := ODE.exists_contDiffAt_localFlow (n := 1)
      p.vectorField (p.contDiff_vectorField_of_le 2).contDiffOn univ_mem
    rw [Metric.eventually_nhds_iff] at hΦ_ev
    obtain ⟨ε, hε_pos, hε_ball⟩ := hΦ_ev
    refine ⟨ε, hε_pos, fun t ↦ Φ (s₀, x₀) t, hΦ0 (s₀, x₀), fun t ht ↦ ?_⟩
    have hdist : dist ((s₀, x₀), t) ((s₀, x₀), (0 : ℝ)) < ε := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg t)]
      exact abs_lt.mpr ht
    exact hε_ball hdist
  obtain ⟨ε, hε_pos, γ_loc, hloc0, hloc_d⟩ := h_local
  let Γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ 0 then γ_loc t else γ t
  have hΓ0 : Γ 0 = (s₀, x₀) := by simp [Γ, hloc0]
  have hΓ_loc_eq : ∀ t ∈ Ico 0 ε, γ t = γ_loc t := fun t ht ↦ by
    have hv_lip : LocallyLipschitzOn univ p.vectorField :=
      ((p.contDiff_vectorField_of_le 1).contDiffOn).locallyLipschitzOn convex_univ
    let K : Set (ℝ × ℝ) := (γ '' Icc 0 t) ∪ (γ_loc '' Icc 0 t)
    have hK_comp : IsCompact K :=
      (isCompact_Icc.image_of_continuousOn
        (fun u hu ↦ ((hγ_ici u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)).union
        (isCompact_Icc.image_of_continuousOn
          (fun u hu ↦ (hloc_d u ⟨by linarith [hu.1],
          hu.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt))
    obtain ⟨L, hL⟩ := (hv_lip.mono (subset_univ K)).exists_lipschitzOnWith_of_compact hK_comp
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ p.vectorField) (s := fun _ ↦ K)
      (fun _ _ ↦ hL)
      (fun u hu ↦ ((hγ_ici u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun u hu ↦ (hγ_ici u hu.1).mono (Ici_subset_Ici.mpr hu.1))
      (fun u hu ↦ Or.inl ⟨u, Ico_subset_Icc_self hu, rfl⟩)
      (fun u hu ↦ (hloc_d u ⟨by linarith [hu.1],
        hu.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hloc_d u ⟨by linarith [hu.1],
        (Ico_subset_Icc_self hu).2.trans_lt ht.2⟩).hasDerivWithinAt)
      (fun u hu ↦ Or.inr ⟨u, Ico_subset_Icc_self hu, rfl⟩)
      (hγ0.trans hloc0.symm) ⟨ht.1, le_rfl⟩
  have hΓ_eq_ev : Γ =ᶠ[𝓝 (0 : ℝ)] γ_loc := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos] with t ht
    dsimp [Γ]
    split_ifs with hle
    · rfl
    · exact hΓ_loc_eq t ⟨(not_le.mp hle).le, ht.2⟩
  have hΓ_pos : ∀ t ∈ Ici (0 : ℝ), Γ t ∈ posQuad := fun t ht ↦ by
    dsimp [Γ]
    split_ifs with hle
    · obtain rfl : t = 0 := le_antisymm hle ht
      rw [hloc0]; exact ⟨hs₀, hx₀⟩
    · exact hγ_pos t ht
  have hΓ_d : ∀ t ∈ Ici (0 : ℝ), HasDerivAt Γ (p.vectorField (Γ t)) t := fun t ht ↦ by
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht_pos
    · have h0 := (hloc_d 0 ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩).congr_of_eventuallyEq hΓ_eq_ev
      simpa [Γ, hloc0] using h0
    · have hev : Γ =ᶠ[𝓝 t] γ := by
        filter_upwards [Ioi_mem_nhds ht_pos] with r hr
        dsimp [Γ]; rw [ite_eq_right (not_le.mpr hr)]
      have hz1 : HasDerivAt (fun r ↦ (z r).1) (p.logVectorField (z t)).1 t :=
        (hzd t ht ht_pos).fst
      have hz2 : HasDerivAt (fun r ↦ (z r).2) (p.logVectorField (z t)).2 t :=
        (hzd t ht ht_pos).snd
      have hd_γ : HasDerivAt γ (p.vectorField (γ t)) t := by
        have h1' : HasDerivAt (fun r ↦ Real.exp (z r).1) (p.vectorField (γ t)).1 t :=
          hz1.exp.congr_deriv (by simp only [logVectorField, vectorField, γ]; ring)
        have h2' : HasDerivAt (fun r ↦ Real.exp (z r).2) (p.vectorField (γ t)).2 t :=
          hz2.exp.congr_deriv (by simp only [logVectorField, vectorField, γ]; ring)
        exact h1'.prodMk h2'
      have hd_Γ := hd_γ.congr_of_eventuallyEq hev
      rwa [show γ t = Γ t by dsimp [Γ]; rw [ite_eq_right (not_le.mpr ht_pos)]] at hd_Γ
  refine ⟨Γ, hΓ0, fun t ht ↦ ⟨hΓ_pos t ht, hΓ_d t ht⟩, fun δ hδ0 hδ t ht ↦ ?_⟩
  exact p.eqOn_of_solOn_ordConnected ordConnected_Ici (le_rfl : (0 : ℝ) ∈ Ici 0)
    (fun r hr ↦ (hδ r hr).2) (fun r hr ↦ hΓ_d r hr) (hδ0.trans hΓ0.symm) ht

/-- Forward orbit map `forwardFlow p s₀ x₀ : ℝ → ℝ × ℝ` starting at `(s₀, x₀) ∈ posQuad`. -/
noncomputable def forwardFlow (p : Params) (s₀ x₀ : ℝ) : ℝ → ℝ × ℝ :=
  if h : 0 < s₀ ∧ 0 < x₀ then (p.existsUnique_globalForward_positiveSol h.1 h.2).choose
  else fun _ ↦ (s₀, x₀)

theorem forwardFlow_apply_zero (p : Params) {s₀ x₀ : ℝ} (hs₀ : 0 < s₀) (hx₀ : 0 < x₀) :
    p.forwardFlow s₀ x₀ 0 = (s₀, x₀) := by
  have h : 0 < s₀ ∧ 0 < x₀ := ⟨hs₀, hx₀⟩
  simp only [forwardFlow, dite_eq_left h]
  exact (p.existsUnique_globalForward_positiveSol hs₀ hx₀).choose_spec.1

theorem forwardFlow_isPositiveSolOn (p : Params) {s₀ x₀ : ℝ} (hs₀ : 0 < s₀) (hx₀ : 0 < x₀) :
    p.IsPositiveSolOn (p.forwardFlow s₀ x₀) (Ici 0) := by
  have h : 0 < s₀ ∧ 0 < x₀ := ⟨hs₀, hx₀⟩
  simp only [forwardFlow, dite_eq_left h]
  exact (p.existsUnique_globalForward_positiveSol hs₀ hx₀).choose_spec.2.1

theorem eqOn_forwardFlow_of_isPositiveSolOn (p : Params) {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    {I : Set ℝ} (hI : Ici t₀ ⊆ I) (hγ : p.IsPositiveSolOn γ I) :
    EqOn (fun t ↦ γ (t₀ + t)) (p.forwardFlow (γ t₀).1 (γ t₀).2) (Ici 0) := by
  have hpos := hγ t₀ (hI le_rfl)
  have hshift : p.IsPositiveSolOn (fun t ↦ γ (t₀ + t)) (Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hmem : t₀ + t ∈ I := hI (show t₀ ≤ t₀ + t by linarith)
    refine ⟨(hγ (t₀ + t) hmem).1, ?_⟩
    have hd := ((hγ (t₀ + t) hmem).2).scomp t ((hasDerivAt_id' t).const_add t₀)
    simpa only [Function.comp_def, one_smul] using hd
  have huniq := (p.existsUnique_globalForward_positiveSol hpos.1.1 hpos.1.2).choose_spec.2.2
  have h : 0 < (γ t₀).1 ∧ 0 < (γ t₀).2 := hpos.1
  simpa only [forwardFlow, dite_eq_left h] using huniq _ (by simp) hshift


/-! ### 3. Phase-Plane Regions, Isocline Crossing Lemmas, and Lyapunov Function $W_\lambda$ -/

/-- The four phase-plane regions of system `(*)`:
- Region 1: `x > h(s)` and `s > λ` (`x` increasing, `s` decreasing);
- Region 2: `x > h(s)` and `s < λ` (both `x` and `s` decreasing);
- Region 3: `x < h(s)` and `s < λ` (`x` decreasing, `s` increasing);
- Region 4: `x < h(s)` and `s > λ` (both `x` and `s` increasing). -/
def inRegion1 (p : Params) (z : ℝ × ℝ) : Prop := p.h z.1 < z.2 ∧ p.lam < z.1
/-- Region 2: `x > h(s)` and `s < λ`. -/
def inRegion2 (p : Params) (z : ℝ × ℝ) : Prop := p.h z.1 < z.2 ∧ z.1 < p.lam
/-- Region 3: `x < h(s)` and `s < λ`. -/
def inRegion3 (p : Params) (z : ℝ × ℝ) : Prop := z.2 < p.h z.1 ∧ z.1 < p.lam
/-- Region 4: `x < h(s)` and `s > λ`. -/
def inRegion4 (p : Params) (z : ℝ × ℝ) : Prop := z.2 < p.h z.1 ∧ p.lam < z.1

/-- The Lyapunov function `W_λ(s, x) = x - h(λ) ln x + m (s - λ ln s)` along positive points. -/
noncomputable def lyapW (p : Params) (z : ℝ × ℝ) : ℝ :=
  z.2 - p.h p.lam * Real.log z.2 + p.m * (z.1 - p.lam * Real.log z.1)

theorem hasDerivAt_lyapW_comp (p : Params) {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : p.IsPositiveSolOn γ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun u ↦ p.lyapW (γ u))
      (p.m * ((γ t).1 - p.lam) ^ 2 * (1 - p.a - p.lam - (γ t).1)) t := by
  have hs_pos := hγ.s_pos ht
  have hx_pos := hγ.x_pos ht
  have hds := hγ.hasDerivAt_s ht
  have hdx := hγ.hasDerivAt_x ht
  have hd_log_s := (Real.hasDerivAt_log hs_pos.ne').comp t hds
  have hd_log_x := (Real.hasDerivAt_log hx_pos.ne').comp t hdx
  have hd_w : HasDerivAt (fun u ↦ (γ u).2 - p.h p.lam * Real.log (γ u).2 +
      p.m * ((γ u).1 - p.lam * Real.log (γ u).1))
      (p.m * ((γ t).1 - p.lam) * (γ t).2 - p.h p.lam *
          ((γ t).2⁻¹ * (p.m * ((γ t).1 - p.lam) * (γ t).2)) +
        p.m * ((p.h (γ t).1 - (γ t).2) * (γ t).1 -
          p.lam * ((γ t).1⁻¹ * ((p.h (γ t).1 - (γ t).2) * (γ t).1)))) t :=
    (hdx.sub (hd_log_x.const_mul (p.h p.lam))).add
      ((hds.sub (hd_log_s.const_mul p.lam)).const_mul p.m)
  refine hd_w.congr_deriv ?_
  have hs0 : (γ t).1 ≠ 0 := hs_pos.ne'
  have hx0 : (γ t).2 ≠ 0 := hx_pos.ne'
  simp only [h]
  field_simp
  ring

/-- **Prey upper bound and lower bound on `s_max` for every non-constant periodic orbit**:
any non-constant periodic positive solution `γ` of system `(*)` satisfies `s_max < 1` and
`1 - a - λ < s_max` (hence `0.8 < s_max < 1` under `IsSmallParam`). -/
theorem smax_bounds_of_isPeriodicPositiveSol (p : Params) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hper : p.IsPeriodicPositiveSol γ T) :
    ∃ t₀ ∈ Ico 0 T,
      (∀ t : ℝ, (γ t).1 ≤ (γ t₀).1) ∧
      (γ t₀).2 = p.h (γ t₀).1 ∧
      1 - p.a - p.lam < (γ t₀).1 ∧
      (γ t₀).1 < 1 := by
  obtain ⟨hT_pos, hγ_sol, hγ_per, t₁, t₂, hne⟩ := hper
  have hcont_s : Continuous (fun t ↦ (γ t).1) := continuous_fst.comp
    (continuous_iff_continuousAt.mpr fun t ↦ (hγ_sol t (mem_univ t)).2.continuousAt)
  obtain ⟨t₀', ht₀', hmax'⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, hT_pos.le⟩ : (Icc 0 T).Nonempty) hcont_s.continuousOn
  have hper_s : Function.Periodic (fun t ↦ (γ t).1) T := fun t ↦ by
    dsimp only; rw [hγ_per t]
  have hmax_all : ∀ t : ℝ, (γ t).1 ≤ (γ t₀').1 := fun t ↦ by
    obtain ⟨u, hu, hu_eq⟩ := hper_s.exists_mem_Ico₀ hT_pos t
    rw [hu_eq]
    exact hmax' (Ico_subset_Icc_self hu)
  have ht₀'_eq : (γ t₀').2 = p.h (γ t₀').1 := by
    have hloc : IsLocalMax (fun t ↦ (γ t).1) t₀' := by
      rw [IsLocalMax, IsMaxFilter]; exact Filter.Eventually.of_forall hmax_all
    have hd0 : ((p.h (γ t₀').1 - (γ t₀').2) * (γ t₀').1) = 0 :=
      hloc.hasDerivAt_eq_zero (hγ_sol.hasDerivAt_s (mem_univ t₀'))
    rcases mul_eq_zero.mp hd0 with hsub | hs0
    · linarith
    · exfalso; exact (hγ_sol.s_pos (mem_univ t₀')).ne' hs0
  have hsmax_lt1 : (γ t₀').1 < 1 := by
    have hx_pos : 0 < (γ t₀').2 := hγ_sol.x_pos (mem_univ t₀')
    have hs_pos : 0 < (γ t₀').1 := hγ_sol.s_pos (mem_univ t₀')
    rw [ht₀'_eq, h] at hx_pos
    nlinarith [p.ha]
  have hsmax_gt : 1 - p.a - p.lam < (γ t₀').1 := by
    by_contra hle
    push Not at hle
    let W : ℝ → ℝ := fun t ↦ p.lyapW (γ t)
    have hW_deriv : ∀ t : ℝ, HasDerivAt W
        (p.m * ((γ t).1 - p.lam) ^ 2 * (1 - p.a - p.lam - (γ t).1)) t :=
      fun t ↦ p.hasDerivAt_lyapW_comp hγ_sol (mem_univ t)
    have hW_nn : ∀ t : ℝ, 0 ≤ p.m * ((γ t).1 - p.lam) ^ 2 * (1 - p.a - p.lam - (γ t).1) :=
      fun t ↦ mul_nonneg (mul_nonneg p.hm.le (sq_nonneg _)) (by linarith [hmax_all t])
    have hW_mono : Monotone W := monotone_of_hasDerivAt_nonneg hW_deriv hW_nn
    have hW_per : W T = W 0 := by dsimp [W]; rw [← zero_add T, hγ_per 0]
    have hW_const : ∀ t ∈ Icc 0 T, W t = W 0 := fun t ht ↦
      le_antisymm (hW_per ▸ hW_mono ht.2) (hW_mono ht.1)
    have hW_d0 : ∀ t ∈ Ioo 0 T,
        p.m * ((γ t).1 - p.lam) ^ 2 * (1 - p.a - p.lam - (γ t).1) = 0 := fun t ht ↦ by
      have hev : W =ᶠ[𝓝 t] (fun _ : ℝ ↦ W 0) :=
        mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦ hW_const r (Ioo_subset_Icc_self hr)
      exact ((hasDerivAt_const t (W 0)).congr_of_eventuallyEq hev).unique (hW_deriv t) |>.symm
    have hs_const_Ioo : ∀ t ∈ Ioo 0 T, (γ t).1 = p.lam ∨ (γ t).1 = 1 - p.a - p.lam := fun t ht ↦ by
      have h0 := hW_d0 t ht
      rcases mul_eq_zero.mp h0 with hml | hrem
      · rcases mul_eq_zero.mp hml with hm0 | hsq
        · exact absurd hm0 p.hm.ne'
        · exact Or.inl (by linarith [pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hsq])
      · exact Or.inr (by linarith)
    have hs_const_all : ∀ t : ℝ, (γ t).1 = (γ (T / 2)).1 := by
      have hmid_mem : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
      have hs_Ioo : ∀ t ∈ Ioo 0 T, (γ t).1 = (γ (T / 2)).1 := by
        rcases hs_const_Ioo (T / 2) hmid_mem with hlam_eq | htop_eq
        · intro t ht
          by_contra hne_t
          have hval_t : (γ t).1 = 1 - p.a - p.lam := (hs_const_Ioo t ht).resolve_left
            (by rwa [hlam_eq] at hne_t)
          have hbtw : (p.lam + (1 - p.a - p.lam)) / 2 ∈
              uIcc (γ (min t (T / 2))).1 (γ (max t (T / 2))).1 := by
            rcases le_total t (T / 2) with hlt | hgt
            · rw [min_eq_left hlt, max_eq_right hlt, hval_t, hlam_eq,
                uIcc_of_ge (by linarith [p.hcond])]
              constructor <;> linarith [p.hcond]
            · rw [min_eq_right hgt, max_eq_left hgt, hval_t, hlam_eq,
                uIcc_of_le (by linarith [p.hcond])]
              constructor <;> linarith [p.hcond]
          obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc hcont_s.continuousOn hbtw
          have hc_Ioo : c ∈ Ioo 0 T := by
            have hmin : 0 < min t (T / 2) := lt_min ht.1 hmid_mem.1
            have hmax : max t (T / 2) < T := max_lt ht.2 hmid_mem.2
            rw [uIcc_of_le (min_le_max : min t (T / 2) ≤ max t (T / 2))] at hc_mem
            exact ⟨hmin.trans_le hc_mem.1, hc_mem.2.trans_lt hmax⟩
          rcases hs_const_Ioo c hc_Ioo with hc1 | hc2 <;> linarith [p.hcond]
        · intro t ht
          by_contra hne_t
          have hval_t : (γ t).1 = p.lam := (hs_const_Ioo t ht).resolve_right
            (by rwa [htop_eq] at hne_t)
          have hbtw : (p.lam + (1 - p.a - p.lam)) / 2 ∈
              uIcc (γ (min t (T / 2))).1 (γ (max t (T / 2))).1 := by
            rcases le_total t (T / 2) with hlt | hgt
            · rw [min_eq_left hlt, max_eq_right hlt, hval_t, htop_eq,
                uIcc_of_le (by linarith [p.hcond])]
              constructor <;> linarith [p.hcond]
            · rw [min_eq_right hgt, max_eq_left hgt, hval_t, htop_eq,
                uIcc_of_ge (by linarith [p.hcond])]
              constructor <;> linarith [p.hcond]
          obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc hcont_s.continuousOn hbtw
          have hc_Ioo : c ∈ Ioo 0 T := by
            have hmin : 0 < min t (T / 2) := lt_min ht.1 hmid_mem.1
            have hmax : max t (T / 2) < T := max_lt ht.2 hmid_mem.2
            rw [uIcc_of_le (min_le_max : min t (T / 2) ≤ max t (T / 2))] at hc_mem
            exact ⟨hmin.trans_le hc_mem.1, hc_mem.2.trans_lt hmax⟩
          rcases hs_const_Ioo c hc_Ioo with hc1 | hc2 <;> linarith [p.hcond]
      have hs_Icc : ∀ t ∈ Icc 0 T, (γ t).1 = (γ (T / 2)).1 := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exact tendsto_nhds_unique (hcont_s.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsGT hT_pos) fun r hr ↦
              (hs_Ioo r hr).symm))
        · rcases eq_or_lt_of_le ht.2 with rfl | htT
          · exact tendsto_nhds_unique (hcont_s.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (tendsto_const_nhds.congr' (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun r hr ↦
                (hs_Ioo r hr).symm))
          · exact hs_Ioo t ⟨ht0, htT⟩
      intro t
      obtain ⟨u, hu, hu_eq⟩ := hper_s.exists_mem_Ico₀ hT_pos t
      rw [hu_eq]
      exact hs_Icc u (Ico_subset_Icc_self hu)
    have hmid_mem : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    rcases hs_const_Ioo (T / 2) hmid_mem with hlam_eq | htop_eq
    · have hs_all : ∀ t, (γ t).1 = p.lam := fun t ↦ (hs_const_all t).trans hlam_eq
      have hx_all : ∀ t, (γ t).2 = p.h p.lam := fun t ↦ by
        have hd0 : ((p.h (γ t).1 - (γ t).2) * (γ t).1) = 0 :=
          (hγ_sol.hasDerivAt_s (mem_univ t)).unique
            ((hasDerivAt_const t p.lam).congr_of_eventuallyEq (Eventually.of_forall hs_all))
        rcases mul_eq_zero.mp hd0 with hsub | hs0
        · rw [hs_all t] at hsub; linarith
        · exact absurd (hs_all t ▸ hs0) p.hlam.ne'
      exact hne (Prod.ext ((hs_all t₁).trans (hs_all t₂).symm) ((hx_all t₁).trans (hx_all t₂).symm))
    · have hs_all : ∀ t, (γ t).1 = 1 - p.a - p.lam := fun t ↦ (hs_const_all t).trans htop_eq
      have hx_strict : StrictMono (fun t ↦ (γ t).2) := by
        refine strictMono_of_hasDerivAt_pos (fun t ↦ hγ_sol.hasDerivAt_x (mem_univ t)) fun t ↦ ?_
        rw [hs_all t]
        have h1 : 0 < 1 - p.a - p.lam - p.lam := by linarith [p.hcond]
        exact mul_pos (mul_pos p.hm h1) (hγ_sol.x_pos (mem_univ t))
      have hx_per : (γ (0 + T)).2 = (γ 0).2 := by rw [hγ_per 0]
      have hlt := hx_strict (show (0 : ℝ) < 0 + T by linarith)
      linarith
  rcases eq_or_lt_of_le ht₀'.2 with h_eq_T | ht₀'_lt
  · have hγ0_eq : γ 0 = γ t₀' := by
      have h1 := hγ_per 0; rw [zero_add, ← h_eq_T] at h1; exact h1.symm
    refine ⟨0, ⟨le_rfl, hT_pos⟩, ?_, ?_, ?_, ?_⟩
    · intro t; rw [hγ0_eq]; exact hmax_all t
    · rw [hγ0_eq]; exact ht₀'_eq
    · rw [hγ0_eq]; exact hsmax_gt
    · rw [hγ0_eq]; exact hsmax_lt1
  · exact ⟨t₀', ⟨ht₀'.1, ht₀'_lt⟩, hmax_all, ht₀'_eq, hsmax_gt, hsmax_lt1⟩


end Params

end Papers.arxiv_2311_16735
