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

public import Papers.arxiv_2311_16735.CycleDecomposition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Estimates in Region 1

Formalizes Section 2 of Lundström–Söderbacka (`arXiv:2311.16735v1`), proving upper and lower bounds
for the predator crossing height `x₁` at `P₁ = (λ, x₁)` along any positive trajectory starting at
`P₀ = (s₀, h(s₀))` with `λ < s₀ < 1`.

## Main declarations

* `Papers.«arxiv-2311.16735».Params.xmaxUpper` (`\hat x_1` / `\hat x`)
* `Papers.«arxiv-2311.16735».Params.xmaxUpperBetter` (Remark 2.2)
* `Papers.«arxiv-2311.16735».Params.tendsto_xmaxUpperBetter_zero`,
  `Params.tendsto_xmaxUpper_zero` (Remark 2.2 `(a, λ) → (0, 0)` limit `m + 1 / 2`)
* `Papers.«arxiv-2311.16735».Params.xmaxSimple` (`1 + a + m(1 - λ)`)
* `Papers.«arxiv-2311.16735».Params.xmaxLowerVal`, `Params.xmaxLower` (`\check x_1` / `\check x`)
* `Papers.«arxiv-2311.16735».Params.lemma2_1_uppis`, `Params.remark2_2_better`
* `Papers.«arxiv-2311.16735».Params.lemma2_3_lower`, `Params.remark_unstable_manifold`
* `Papers.«arxiv-2311.16735».Params.statement1`

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 2 ("Estimates in Region 1", lines 563–811): Lemma 2.1 (`th:uppis`), Remark 2.2
    (`re:better`, including the `a, λ → 0` limit `m + 0.5`), Lemma 2.3 (`le:lemma2`, Eq. (2.2)),
    unstable-manifold remark, improved lower bound `\check x_1`, Statement 1, and Eq. (2.1)
    (`eq:simple_x_max`).

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 1. Shared First-Exit and Barrier Helpers -/

/-- First root of a continuous function on `[a, b]` starting strictly negative and ending
nonnegative. -/
theorem exists_first_zero_of_lt_of_ge {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 ≤ f b) :
    ∃ tstar ∈ Ioc a b, f tstar = 0 ∧ ∀ t ∈ Ico a tstar, f t < 0 := by
  let S : Set ℝ := {t ∈ Icc a b | 0 ≤ f t}
  have hS_closed : IsClosed S :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha_lt : a < tstar := lt_of_le_of_ne htstar_mem.1.1 (fun h ↦ by linarith [h ▸ htstar_mem.2])
  have hlt : ∀ t ∈ Ico a tstar, f t < 0 := fun t ht ↦ by
    by_contra hle
    exact (not_le_of_gt ht.2)
      (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, not_lt.mp hle⟩)
  have hf_le : f tstar ≤ 0 := by
    have htend : Tendsto f (𝓝[<] tstar) (𝓝 (f tstar)) :=
      (hf tstar htstar_mem.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset
        (Ioo_mem_nhdsLT ha_lt) fun t ht ↦ ⟨ht.1.le, ht.2.le.trans htstar_mem.1.2⟩))
    exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT ha_lt)
      fun t ht ↦ (hlt t ⟨ht.1.le, ht.2⟩).le)
  exact ⟨tstar, ⟨ha_lt, htstar_mem.1.2⟩, le_antisymm hf_le htstar_mem.2, hlt⟩

/-- Positivity barrier principle on `(t₀, t₁]`: if `g > 0` right after `t₀` and `g' > 0` whenever
`g = 0` on `(t₀, t₁]`, then `g > 0` throughout `(t₀, t₁]`. -/
private lemma pos_on_Ioc_of_zero_imp_deriv_pos {g g' : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hg_cont : ContinuousOn g (Icc t₀ t₁))
    (hg_deriv : ∀ t ∈ Ioc t₀ t₁, HasDerivAt g (g' t) t)
    (h_init : ∀ᶠ t in 𝓝[>] t₀, 0 < g t)
    (h_bar : ∀ t ∈ Ioc t₀ t₁, g t = 0 → 0 < g' t) :
    ∀ t ∈ Ioc t₀ t₁, 0 < g t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad_mem, ht_bad_le⟩ := hnot
  obtain ⟨a, ha_gt, ha_pos⟩ := (nhdsGT_basis t₀).mem_iff.mp h_init
  let c : ℝ := min ((t₀ + min a t_bad) / 2) t_bad
  have hc_gt : t₀ < c := lt_min (by linarith [lt_min ha_gt ht_bad_mem.1]) ht_bad_mem.1
  have hc_lt_a : c < a := (min_le_left _ _).trans_lt (by linarith [min_le_left a t_bad, ha_gt])
  have hc_le_bad : c ≤ t_bad := min_le_right _ _
  have hc_pos : 0 < g c := ha_pos ⟨hc_gt, hc_lt_a⟩
  have hsub : Icc c t_bad ⊆ Icc t₀ t₁ := fun t ht ↦
    ⟨hc_gt.le.trans ht.1, ht.2.trans ht_bad_mem.2⟩
  obtain ⟨tstar, htstar_mem, htstar_zero, htstar_neg⟩ :=
    exists_first_zero_of_lt_of_ge hc_le_bad (hg_cont.neg.mono hsub)
      (neg_lt_zero.mpr hc_pos) (neg_nonneg.mpr ht_bad_le)
  have htstar_Ioc : tstar ∈ Ioc t₀ t₁ := ⟨hc_gt.trans htstar_mem.1, htstar_mem.2.trans ht_bad_mem.2⟩
  have htstar_g0 : g tstar = 0 := neg_eq_zero.mp htstar_zero
  have hpos_deriv : 0 < g' tstar := h_bar tstar htstar_Ioc htstar_g0
  have hslope : Tendsto (slope g tstar) (𝓝[<] tstar) (𝓝 (g' tstar)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hg_deriv tstar htstar_Ioc)).mono_left
      (nhdsWithin_mono tstar fun _ (hr : _ < tstar) ↦ ne_of_lt hr)
  have hle_deriv : g' tstar ≤ 0 := by
    refine le_of_tendsto hslope (mem_of_superset (Ioo_mem_nhdsLT htstar_mem.1) fun r hr ↦ ?_)
    change slope g tstar r ≤ 0
    rw [slope_def_field, htstar_g0, sub_zero]
    have hgr_pos : 0 < g r := neg_lt_zero.mp (htstar_neg r ⟨hr.1.le, hr.2⟩)
    exact div_nonpos_of_nonneg_of_nonpos hgr_pos.le (sub_nonpos.mpr hr.2.le)
  linarith

/-- Negativity barrier principle on `[t₀, t₁]` when `g t₀ < 0` and `g' < 0` whenever `g = 0` on
`(t₀, t₁]`. -/
private lemma neg_on_Icc_of_zero_imp_deriv_neg {g g' : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hg_cont : ContinuousOn g (Icc t₀ t₁))
    (hg_deriv : ∀ t ∈ Ioc t₀ t₁, HasDerivAt g (g' t) t)
    (h_init : g t₀ < 0)
    (h_bar : ∀ t ∈ Ioc t₀ t₁, g t = 0 → g' t < 0) :
    ∀ t ∈ Icc t₀ t₁, g t < 0 := by
  have h_pos_init : ∀ᶠ t in 𝓝[>] t₀, 0 < -g t := by
    have htend : Tendsto (fun t ↦ -g t) (𝓝[>] t₀) (𝓝 (-g t₀)) :=
      (hg_cont.neg t₀ (left_mem_Icc.mpr ht.le)).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT ht))
    exact htend.eventually (Ioi_mem_nhds (neg_pos.mpr h_init))
  have h_pos_all := pos_on_Ioc_of_zero_imp_deriv_pos (g := fun t ↦ -g t) (g' := fun t ↦ -g' t)
    hg_cont.neg (fun t htm ↦ (hg_deriv t htm).neg) h_pos_init
    fun t htm hg0 ↦ neg_pos.mpr (h_bar t htm (neg_eq_zero.mp hg0))
  intro t htm
  rcases eq_or_lt_of_le htm.1 with rfl | ht0
  · exact h_init
  · exact neg_pos.mp (h_pos_all t ⟨ht0, htm.2⟩)


/-! ### 2. Explicit Region 1 Bounds (`\hat x`, Remark 2.2, `\check x`, Simple Bound) -/

/-- Upper estimate `\hat x_1 = \hat x` for the predator maximum (`Lemma 2.1` / `Theorem A`):
`((1 + m + a - m λ)(1 + 2m + a - 2m λ)) / (2(m + 1) + a - m λ)`. -/
noncomputable def xmaxUpper (p : Params) : ℝ :=
  ((1 + p.m + p.a - p.m * p.lam) * (1 + 2 * p.m + p.a - 2 * p.m * p.lam)) /
    (2 * (p.m + 1) + p.a - p.m * p.lam)

theorem xmaxUpper_def (p : Params) :
    p.xmaxUpper = ((1 + p.m + p.a - p.m * p.lam) * (1 + 2 * p.m + p.a - 2 * p.m * p.lam)) /
      (2 * (p.m + 1) + p.a - p.m * p.lam) := rfl

/-- Sharper upper estimate at `v = L = 1 - λ` from `Remark 2.2` (`re:better`). -/
noncomputable def xmaxUpperBetter (p : Params) : ℝ :=
  let L := 1 - p.lam
  ((1 + p.a + 2 * p.m * L) * (1 + p.a + p.m * L) * L) /
    (1 + p.a + (1 + 2 * p.m + p.m * p.lam) * L)

theorem xmaxUpperBetter_def (p : Params) :
    p.xmaxUpperBetter =
      let L := 1 - p.lam
      ((1 + p.a + 2 * p.m * L) * (1 + p.a + p.m * L) * L) /
        (1 + p.a + (1 + 2 * p.m + p.m * p.lam) * L) := rfl

/-- Simple linear upper bound `1 + a + m (1 - λ)` (`Eq. (2.1)` / `eq:simple_x_max`). -/
def xmaxSimple (p : Params) : ℝ := 1 + p.a + p.m * (1 - p.lam)

theorem xmaxSimple_def (p : Params) : p.xmaxSimple = 1 + p.a + p.m * (1 - p.lam) := rfl

/-- Lower-barrier integrand `h(z) + m (z - λ (1 - ln λ + ln z))` (`Section 2`). -/
noncomputable def xmaxLowerVal (p : Params) (z : ℝ) : ℝ :=
  p.h z + p.m * (z - p.lam * (1 - Real.log p.lam + Real.log z))

theorem xmaxLowerVal_def (p : Params) (z : ℝ) :
    p.xmaxLowerVal z = p.h z + p.m * (z - p.lam * (1 - Real.log p.lam + Real.log z)) := rfl

/-- Improved lower bound `\check x_1 = \sup_{z ∈ [(1 - a)/2, s₀]} xmaxLowerVal z` (`Statement 1`),
specializing to `\check x` at `s₀ = 0.8`. -/
noncomputable def xmaxLower (p : Params) (s₀ : ℝ) : ℝ :=
  sSup (p.xmaxLowerVal '' Icc ((1 - p.a) / 2) s₀)

theorem xmaxLower_def (p : Params) (s₀ : ℝ) :
    p.xmaxLower s₀ = sSup (p.xmaxLowerVal '' Icc ((1 - p.a) / 2) s₀) := rfl

private lemma uppis_den_pos (p : Params) :
    0 < 1 + p.a + 2 * p.m * (1 - p.lam) := by
  have h1 : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
  have ha := p.ha
  have hm := p.hm
  nlinarith

private lemma uppis_A_pos (p : Params) :
    0 < 1 + p.m + p.a - p.m * p.lam := by
  have h1 : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
  have ha := p.ha
  have hm := p.hm
  nlinarith

private lemma uppis_den_main_pos (p : Params) :
    0 < 2 * (p.m + 1) + p.a - p.m * p.lam := by
  have h1 : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
  have ha := p.ha
  have hm := p.hm
  nlinarith

private lemma uppis_better_den_pos (p : Params) :
    0 < 1 + p.a + (1 + 2 * p.m + p.m * p.lam) * (1 - p.lam) := by
  have h1 : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
  have h2 : 0 < 1 + 2 * p.m + p.m * p.lam := by nlinarith [p.hm, p.hlam]
  linarith [p.ha, mul_pos h2 h1]

theorem xmaxUpperBetter_lt_xmaxUpper (p : Params) :
    p.xmaxUpperBetter < p.xmaxUpper := by
  rw [xmaxUpperBetter_def, xmaxUpper_def]
  dsimp only
  have hL_pos : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
  have hden_b : 0 < 1 + p.a + (1 + 2 * p.m + p.m * p.lam) * (1 - p.lam) :=
    uppis_better_den_pos p
  have hden_u := uppis_den_main_pos p
  rw [div_lt_div_iff₀ hden_b hden_u]
  have h_diff :
      ((1 + p.m + p.a - p.m * p.lam) * (1 + 2 * p.m + p.a - 2 * p.m * p.lam)) *
        (1 + p.a + (1 + 2 * p.m + p.m * p.lam) * (1 - p.lam)) -
      ((1 + p.a + 2 * p.m * (1 - p.lam)) * (1 + p.a + p.m * (1 - p.lam)) * (1 - p.lam)) *
        (2 * (p.m + 1) + p.a - p.m * p.lam) =
      p.lam * (1 + p.m + p.a - p.m * p.lam) * (1 + p.a + 2 * p.m * (1 - p.lam)) ^ 2 := by ring
  have h_prod_pos : 0 < p.lam * (1 + p.m + p.a - p.m * p.lam) *
      (1 + p.a + 2 * p.m * (1 - p.lam)) ^ 2 :=
    mul_pos (mul_pos p.hlam (uppis_A_pos p)) (sq_pos_of_pos (uppis_den_pos p))
  linarith

theorem xmaxUpper_lt_xmaxSimple (p : Params) :
    p.xmaxUpper < p.xmaxSimple := by
  rw [xmaxUpper_def, xmaxSimple_def]
  have hden_pos := uppis_den_main_pos p
  rw [div_lt_iff₀ hden_pos]
  have h1 : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
  have h2 : 0 < 1 + p.a + p.m * (1 - p.lam) := by nlinarith [p.ha, p.hm]
  have h_id : (1 + p.a + p.m * (1 - p.lam)) * (2 * (p.m + 1) + p.a - p.m * p.lam) -
      (1 + p.m + p.a - p.m * p.lam) * (1 + 2 * p.m + p.a - 2 * p.m * p.lam) =
      (1 + p.a + p.m * (1 - p.lam)) * (1 + p.m * p.lam) := by ring
  nlinarith [mul_pos h2 (by nlinarith [p.hm, p.hlam] : 0 < 1 + p.m * p.lam)]

theorem xmaxUpper_pos (p : Params) : 0 < p.xmaxUpper := by
  rw [xmaxUpper_def]
  have h1 : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
  have ha := p.ha
  have hm := p.hm
  exact div_pos (mul_pos (by nlinarith) (by nlinarith)) (uppis_den_main_pos p)

/-- **Remark 2.2 (`re:better`, asymptotic limit)**: for any fixed `m > -1`, as `(a, λ) → (0, 0)`
along any filter on `Params` with constant `m`, the Remark 2.2 upper bound `xmaxUpperBetter`
converges to `m + 1 / 2`. -/
theorem tendsto_xmaxUpperBetter_zero {ι : Type*} {l : Filter ι} {p : ι → Params} {m : ℝ}
    (hm : -1 < m) (hm_eq : ∀ᶠ i in l, (p i).m = m)
    (ha : Tendsto (fun i ↦ (p i).a) l (𝓝 0))
    (hlam : Tendsto (fun i ↦ (p i).lam) l (𝓝 0)) :
    Tendsto (fun i ↦ (p i).xmaxUpperBetter) l (𝓝 (m + 1 / 2)) := by
  have hL : Tendsto (fun i ↦ 1 - (p i).lam) l (𝓝 (1 - 0)) := tendsto_const_nhds.sub hlam
  rw [sub_zero] at hL
  have hnum : Tendsto (fun i ↦
      (1 + (p i).a + 2 * m * (1 - (p i).lam)) * (1 + (p i).a + m * (1 - (p i).lam)) *
        (1 - (p i).lam)) l
      (𝓝 ((1 + 0 + 2 * m * 1) * (1 + 0 + m * 1) * 1)) :=
    (((tendsto_const_nhds.add ha).add (tendsto_const_nhds.mul hL)).mul
      ((tendsto_const_nhds.add ha).add (tendsto_const_nhds.mul hL))).mul hL
  have hden : Tendsto (fun i ↦
      1 + (p i).a + (1 + 2 * m + m * (p i).lam) * (1 - (p i).lam)) l
      (𝓝 (1 + 0 + (1 + 2 * m + m * 0) * 1)) :=
    (tendsto_const_nhds.add ha).add
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hlam)).mul hL)
  have hden0 : (1 : ℝ) + 0 + (1 + 2 * m + m * 0) * 1 ≠ 0 := by linarith
  have hdiv := hnum.div hden hden0
  have hval : ((1 : ℝ) + 0 + 2 * m * 1) * (1 + 0 + m * 1) * 1 /
      (1 + 0 + (1 + 2 * m + m * 0) * 1) = m + 1 / 2 := by
    rw [div_eq_iff hden0]; ring
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hm_eq] with i hi
  simp only [xmaxUpperBetter_def, hi, Pi.div_apply]

/-- **Remark 2.2 (`re:better`, asymptotic limit for `\hat x_1`)**: for any fixed `m > -1`, as
`(a, λ) → (0, 0)` along any filter on `Params` with constant `m`, the Lemma 2.1 upper bound
`xmaxUpper` likewise converges to `m + 1 / 2`. -/
theorem tendsto_xmaxUpper_zero {ι : Type*} {l : Filter ι} {p : ι → Params} {m : ℝ}
    (hm : -1 < m) (hm_eq : ∀ᶠ i in l, (p i).m = m)
    (ha : Tendsto (fun i ↦ (p i).a) l (𝓝 0))
    (hlam : Tendsto (fun i ↦ (p i).lam) l (𝓝 0)) :
    Tendsto (fun i ↦ (p i).xmaxUpper) l (𝓝 (m + 1 / 2)) := by
  have hnum : Tendsto (fun i ↦
      (1 + m + (p i).a - m * (p i).lam) * (1 + 2 * m + (p i).a - 2 * m * (p i).lam)) l
      (𝓝 ((1 + m + 0 - m * 0) * (1 + 2 * m + 0 - 2 * m * 0))) :=
    ((tendsto_const_nhds.add ha).sub (tendsto_const_nhds.mul hlam)).mul
      ((tendsto_const_nhds.add ha).sub (tendsto_const_nhds.mul hlam))
  have hden : Tendsto (fun i ↦ 2 * (m + 1) + (p i).a - m * (p i).lam) l
      (𝓝 (2 * (m + 1) + 0 - m * 0)) :=
    (tendsto_const_nhds.add ha).sub (tendsto_const_nhds.mul hlam)
  have hden0 : (2 : ℝ) * (m + 1) + 0 - m * 0 ≠ 0 := by linarith
  have hdiv := hnum.div hden hden0
  have hval : ((1 : ℝ) + m + 0 - m * 0) * (1 + 2 * m + 0 - 2 * m * 0) /
      (2 * (m + 1) + 0 - m * 0) = m + 1 / 2 := by
    rw [div_eq_iff hden0]; ring
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hm_eq] with i hi
  simp only [xmaxUpper_def, hi, Pi.div_apply]


/-! ### 3. Proof of Lemma 2.1 (`th:uppis`) and Remark 2.2 (`re:better`) -/

private lemma uppis_Vprime_identity (a lam m v A b B C0 C1C0 : ℝ)
    (hA : A = 1 + m + a - m * lam) (hb : b = 1 + a + 2 * m * (1 - lam))
    (hB : B * b = 1 + m * lam) (h1Bv0 : 1 + B * v ≠ 0)
    (hC0 : C0 = -m ^ 3 * lam * (lam ^ 2 - 5 * lam + 4) +
      m ^ 2 * lam * ((2 * a + 6) * lam - 8 - 4 * a) -
      m * lam * (3 + 5 * a + a ^ 2) - 1 - m - a)
    (hC1C0 : C1C0 = -m * lam * (a + 2 + 2 * m - m * lam) ^ 2) :
    (m * (1 - v - lam) * (A * v / (1 + B * v)) +
      (A / (1 + B * v) ^ 2) * ((v * (1 - v + a) - A * v / (1 + B * v)) * (1 - v))) *
      (b ^ 2 * (1 + B * v) ^ 3) =
      A * v ^ 3 * ((1 - v) * C0 + v * C1C0) := by
  have h1 : (m * (1 - v - lam) * (A * v / (1 + B * v)) +
      (A / (1 + B * v) ^ 2) * ((v * (1 - v + a) - A * v / (1 + B * v)) * (1 - v))) *
      (b ^ 2 * (1 + B * v) ^ 3) =
      A * v * (m * (1 - v - lam) * (b + (B * b) * v) ^ 2 +
        (1 - v) * ((1 - v + a) * b * (b + (B * b) * v) - A * b ^ 2)) := by
    have hD1 : (A * v / (1 + B * v)) * (1 + B * v) = A * v := div_mul_cancel₀ _ h1Bv0
    have hD2 : (A / (1 + B * v) ^ 2) * (1 + B * v) ^ 2 = A :=
      div_mul_cancel₀ _ (pow_ne_zero 2 h1Bv0)
    have h_mul : (m * (1 - v - lam) * (A * v / (1 + B * v)) +
        (A / (1 + B * v) ^ 2) * ((v * (1 - v + a) - A * v / (1 + B * v)) * (1 - v))) *
        (1 + B * v) ^ 3 =
        A * v * (m * (1 - v - lam) * (1 + B * v) ^ 2 +
          (1 - v) * ((1 - v + a) * (1 + B * v) - A)) := by
      calc (m * (1 - v - lam) * (A * v / (1 + B * v)) +
            (A / (1 + B * v) ^ 2) * ((v * (1 - v + a) - A * v / (1 + B * v)) * (1 - v))) *
            (1 + B * v) ^ 3
          = m * (1 - v - lam) * (1 + B * v) ^ 2 * ((A * v / (1 + B * v)) * (1 + B * v)) +
            (1 - v) * (v * (1 - v + a) * (1 + B * v) *
              ((A / (1 + B * v) ^ 2) * (1 + B * v) ^ 2) -
              ((A * v / (1 + B * v)) * (1 + B * v)) *
                ((A / (1 + B * v) ^ 2) * (1 + B * v) ^ 2)) := by ring
        _ = A * v * (m * (1 - v - lam) * (1 + B * v) ^ 2 +
              (1 - v) * ((1 - v + a) * (1 + B * v) - A)) := by
            rw [hD1, hD2]; ring
    calc (m * (1 - v - lam) * (A * v / (1 + B * v)) +
          (A / (1 + B * v) ^ 2) * ((v * (1 - v + a) - A * v / (1 + B * v)) * (1 - v))) *
          (b ^ 2 * (1 + B * v) ^ 3)
        = b ^ 2 * ((m * (1 - v - lam) * (A * v / (1 + B * v)) +
            (A / (1 + B * v) ^ 2) * ((v * (1 - v + a) - A * v / (1 + B * v)) * (1 - v))) *
            (1 + B * v) ^ 3) := by ring
      _ = b ^ 2 * (A * v * (m * (1 - v - lam) * (1 + B * v) ^ 2 +
            (1 - v) * ((1 - v + a) * (1 + B * v) - A))) := by rw [h_mul]
      _ = A * v * (m * (1 - v - lam) * (b + (B * b) * v) ^ 2 +
            (1 - v) * ((1 - v + a) * b * (b + (B * b) * v) - A * b ^ 2)) := by ring
  rw [h1, hB, hA, hb, hC0, hC1C0]
  ring

/-- **Remark 2.2 (`re:better`)**: along any positive solution `γ` starting at `(s₀, h s₀)` with
`λ < s₀ < 1` and crossing `s = λ` at `t₁ > t₀` with `s(t) ∈ (λ, 1)` on `[t₀, t₁)`, the crossing
height `x₁ = (γ t₁).2` satisfies `x₁ < xmaxUpperBetter`. -/
theorem remark2_2_better (p : Params) {γ : ℝ → ℝ × ℝ} {t₀ t₁ s₀ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₀ t₁)) (ht : t₀ < t₁)
    (hs₀_gt : p.lam < s₀) (hs₀_lt : s₀ < 1)
    (hinit : γ t₀ = (s₀, p.h s₀)) (hs₁ : (γ t₁).1 = p.lam)
    (hs_mem : ∀ t ∈ Ico t₀ t₁, p.lam < (γ t).1 ∧ (γ t).1 < 1) :
    (γ t₁).2 < p.xmaxUpperBetter := by
  let A : ℝ := 1 + p.m + p.a - p.m * p.lam
  let b : ℝ := 1 + p.a + 2 * p.m * (1 - p.lam)
  let B : ℝ := (1 + p.m * p.lam) / b
  have hb_pos : 0 < b := uppis_den_pos p
  have hA_pos : 0 < A := uppis_A_pos p
  have hB_pos : 0 < B := div_pos (by nlinarith [p.hm, p.hlam]) hb_pos
  let bar : ℝ → ℝ := fun s ↦ A * (1 - s) / (1 + B * (1 - s))
  let V : ℝ → ℝ := fun t ↦ (γ t).2 - bar (γ t).1
  have hs_le1 : ∀ t ∈ Icc t₀ t₁, (γ t).1 ≤ 1 := fun t htm ↦ by
    rcases eq_or_lt_of_le htm.2 with rfl | ht1
    · rw [hs₁]; linarith [p.ha, p.hcond]
    · exact (hs_mem t ⟨htm.1, ht1⟩).2.le
  have hs_ge_lam : ∀ t ∈ Icc t₀ t₁, p.lam ≤ (γ t).1 := fun t htm ↦ by
    rcases eq_or_lt_of_le htm.2 with rfl | ht1
    · rw [hs₁]
    · exact (hs_mem t ⟨htm.1, ht1⟩).1.le
  have hden_pos : ∀ t ∈ Icc t₀ t₁, 0 < 1 + B * (1 - (γ t).1) := fun t htm ↦ by
    have : 0 ≤ 1 - (γ t).1 := sub_nonneg.mpr (hs_le1 t htm)
    positivity
  have hV_cont : ContinuousOn V (Icc t₀ t₁) := by
    have hcont_s : ContinuousOn (fun t ↦ (γ t).1) (Icc t₀ t₁) :=
      continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)
    have hcont_x : ContinuousOn (fun t ↦ (γ t).2) (Icc t₀ t₁) :=
      continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)
    have hcont_bar : ContinuousOn (fun t ↦ bar (γ t).1) (Icc t₀ t₁) :=
      (continuousOn_const.mul (continuousOn_const.sub hcont_s)).div
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub hcont_s)))
        fun t htm ↦ (hden_pos t htm).ne'
    exact hcont_x.sub hcont_bar
  have hV_init : V t₀ < 0 := by
    dsimp [V, bar]
    rw [hinit]
    simp only
    have hden0 : 0 < 1 + B * (1 - s₀) := by
      have := hden_pos t₀ (left_mem_Icc.mpr ht.le)
      rwa [hinit] at this
    rw [sub_lt_zero, lt_div_iff₀ hden0, h_apply]
    have h1aB : (1 + p.a) * B < 1 := by
      dsimp [B, b]
      rw [mul_div_assoc', div_lt_one hb_pos]
      have hlam_lt : p.lam < 1 := by linarith [p.ha, p.hcond]
      have h3a : (1 + p.a) * (1 + p.m * p.lam) - (1 + p.a + 2 * p.m * (1 - p.lam)) =
          p.m * (p.lam * (3 + p.a) - 2) := by ring
      have h3b : p.lam * (3 + p.a) - 2 < 0 := by
        nlinarith [p.hcond, p.hlam, p.ha]
      nlinarith [p.hm]
    have hv0 : 0 < 1 - s₀ := sub_pos.mpr hs₀_lt
    have h_lhs : (1 - s₀) * (s₀ + p.a) * (1 + B * (1 - s₀)) =
        (1 - s₀) * (1 + p.a - (1 - s₀) + (1 + p.a) * B * (1 - s₀) - B * (1 - s₀) ^ 2) := by ring
    rw [h_lhs, mul_comm A (1 - s₀)]
    refine mul_lt_mul_of_pos_left ?_ hv0
    have h2 : (1 + p.a) * B * (1 - s₀) < 1 - s₀ :=
      (mul_lt_mul_of_pos_right h1aB hv0).trans_eq (one_mul _)
    have h3 : 0 < B * (1 - s₀) ^ 2 := mul_pos hB_pos (sq_pos_of_pos hv0)
    have h4 : 1 + p.a < A := by
      dsimp [A]
      nlinarith [p.hm, p.ha, p.hcond]
    linarith
  let V' : ℝ → ℝ := fun t ↦
    p.m * ((γ t).1 - p.lam) * (γ t).2 +
      (A / (1 + B * (1 - (γ t).1)) ^ 2) * ((p.h (γ t).1 - (γ t).2) * (γ t).1)
  have hV_deriv : ∀ t ∈ Ioc t₀ t₁, HasDerivAt V (V' t) t := fun t htm ↦ by
    have htm_cc : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self htm
    have hds := hγ.hasDerivAt_s htm_cc
    have hdx := hγ.hasDerivAt_x htm_cc
    have h1s : HasDerivAt (fun r ↦ A * (1 - (γ r).1))
        (-A * ((p.h (γ t).1 - (γ t).2) * (γ t).1)) t := by
      have hd := (hasDerivAt_const t (1 : ℝ) |>.sub hds).const_mul A
      exact hd.congr_deriv (by ring)
    have hden_d : HasDerivAt (fun r ↦ 1 + B * (1 - (γ r).1))
        (-B * ((p.h (γ t).1 - (γ t).2) * (γ t).1)) t := by
      have hd := (hasDerivAt_const t (1 : ℝ) |>.sub hds).const_mul B |>.const_add 1
      exact hd.congr_deriv (by ring)
    have hbar_d := h1s.div hden_d (hden_pos t htm_cc).ne'
    have hsub_d := hdx.sub hbar_d
    refine hsub_d.congr_deriv ?_
    have hden0 := (hden_pos t htm_cc).ne'
    dsimp [V']
    field_simp [hden0]
    ring
  have h_bar : ∀ t ∈ Ioc t₀ t₁, V t = 0 → V' t < 0 := fun t htm hVt0 ↦ by
    have htm_cc : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self htm
    have hx_eq : (γ t).2 = bar (γ t).1 := sub_eq_zero.mp hVt0
    let v : ℝ := 1 - (γ t).1
    have hv_pos : 0 < v := by
      dsimp [v]
      rcases eq_or_lt_of_le htm.2 with rfl | ht1
      · rw [hs₁]; linarith [p.ha, p.hcond]
      · linarith [(hs_mem t ⟨htm.1.le, ht1⟩).2]
    have hv_lt1 : v < 1 := by
      dsimp [v]
      have hlam_pos := p.hlam
      linarith [hs_ge_lam t htm_cc]
    let C0 : ℝ := -p.m ^ 3 * p.lam * (p.lam ^ 2 - 5 * p.lam + 4) +
      p.m ^ 2 * p.lam * ((2 * p.a + 6) * p.lam - 8 - 4 * p.a) -
      p.m * p.lam * (3 + 5 * p.a + p.a ^ 2) - 1 - p.m - p.a
    let C1C0 : ℝ := -p.m * p.lam * (p.a + 2 + 2 * p.m - p.m * p.lam) ^ 2
    have hC0_neg : C0 < 0 := by
      have hlam1 : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
      have hlam_p : 0 < p.lam := p.hlam
      have ha_p := p.ha
      have hm_p := p.hm
      have hpoly1 : 0 < p.lam ^ 2 - 5 * p.lam + 4 := by
        have : p.lam ^ 2 - 5 * p.lam + 4 = (1 - p.lam) * (4 - p.lam) := by ring
        nlinarith
      have hpoly2 : (2 * p.a + 6) * p.lam - 8 - 4 * p.a < 0 := by nlinarith
      have hpoly3 : 0 < 3 + 5 * p.a + p.a ^ 2 := by positivity
      dsimp [C0]
      nlinarith [mul_pos (pow_pos hm_p 3) (mul_pos hlam_p hpoly1),
        mul_pos (sq_pos_of_pos hm_p) hlam_p,
        mul_pos hm_p (mul_pos hlam_p hpoly3)]
    have hC1C0_neg : C1C0 < 0 := by
      have hlam1 : 0 < 1 - p.lam := by linarith [p.ha, p.hcond]
      have hpos_sq : 0 < (p.a + 2 + 2 * p.m - p.m * p.lam) ^ 2 :=
        sq_pos_of_pos (by nlinarith [p.ha, p.hm, p.hlam])
      dsimp [C1C0]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.hm) p.hlam) hpos_sq
    have hden_t : 0 < 1 + B * v := hden_pos t htm_cc
    have h_alg : V' t * (b ^ 2 * (1 + B * v) ^ 3) =
        A * v ^ 3 * ((1 - v) * C0 + v * C1C0) := by
      have hs_v : (γ t).1 = 1 - v := by dsimp [v]; ring
      have hx_v : (γ t).2 = A * v / (1 + B * v) := by
        dsimp [bar, v] at hx_eq ⊢; exact hx_eq
      dsimp [V']
      rw [hx_v, hs_v]
      have hBb : B * b = 1 + p.m * p.lam := div_mul_cancel₀ _ hb_pos.ne'
      have h_id := uppis_Vprime_identity p.a p.lam p.m v A b B C0 C1C0
        rfl rfl hBb hden_t.ne' rfl rfl
      simpa only [show 1 - (1 - v) = v by ring] using h_id
    have h_rhs_neg : A * v ^ 3 * ((1 - v) * C0 + v * C1C0) < 0 := by
      have h1v : 0 < 1 - v := sub_pos.mpr hv_lt1
      have h_aff_neg : (1 - v) * C0 + v * C1C0 < 0 :=
        add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos h1v.le hC0_neg.le)
          (mul_neg_of_pos_of_neg hv_pos hC1C0_neg)
      exact mul_neg_of_pos_of_neg (mul_pos hA_pos (pow_pos hv_pos 3)) h_aff_neg
    have h_fac_pos : 0 < b ^ 2 * (1 + B * v) ^ 3 :=
      mul_pos (sq_pos_of_pos hb_pos) (pow_pos hden_t 3)
    exact neg_of_mul_neg_left (h_alg ▸ h_rhs_neg) h_fac_pos.le
  have hVt₁_neg : V t₁ < 0 :=
    neg_on_Icc_of_zero_imp_deriv_neg ht hV_cont hV_deriv hV_init h_bar t₁ (right_mem_Icc.mpr ht.le)
  have hbar_eq : bar p.lam = p.xmaxUpperBetter := by
    rw [xmaxUpperBetter_def]
    have hden_p := uppis_better_den_pos p
    have hden_lam : 1 + B * (1 - p.lam) ≠ 0 := by
      have := hden_pos t₁ (right_mem_Icc.mpr ht.le)
      rw [hs₁] at this
      exact this.ne'
    have hBb : B * b = 1 + p.m * p.lam := div_mul_cancel₀ _ hb_pos.ne'
    dsimp [bar]
    rw [div_eq_div_iff hden_lam hden_p.ne']
    have h_mul : A * (1 - p.lam) * (1 + p.a + (1 + 2 * p.m + p.m * p.lam) * (1 - p.lam)) * b =
        ((1 + p.a + 2 * p.m * (1 - p.lam)) * (1 + p.a + p.m * (1 - p.lam)) * (1 - p.lam)) *
          (b + (B * b) * (1 - p.lam)) := by
      rw [hBb]; dsimp [A, b]; ring
    exact mul_right_cancel₀ hb_pos.ne' (by linear_combination h_mul)
  dsimp [V] at hVt₁_neg
  rw [hs₁, hbar_eq] at hVt₁_neg
  linarith

/-- **Lemma 2.1 (`th:uppis`)**: at the intersection `P₁ = (λ, x₁)` of a Region 1 trajectory
starting at `P₀ = (s₀, h s₀)` with `λ < s₀ < 1`, `x₁ < xmaxUpper` (`\hat x_1`). -/
theorem lemma2_1_uppis (p : Params) {γ : ℝ → ℝ × ℝ} {t₀ t₁ s₀ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₀ t₁)) (ht : t₀ < t₁)
    (hs₀_gt : p.lam < s₀) (hs₀_lt : s₀ < 1)
    (hinit : γ t₀ = (s₀, p.h s₀)) (hs₁ : (γ t₁).1 = p.lam)
    (hs_mem : ∀ t ∈ Ico t₀ t₁, p.lam < (γ t).1 ∧ (γ t).1 < 1) :
    (γ t₁).2 < p.xmaxUpper :=
  (p.remark2_2_better hγ ht hs₀_gt hs₀_lt hinit hs₁ hs_mem).trans p.xmaxUpperBetter_lt_xmaxUpper


/-! ### 4. Proof of Lemma 2.3 (`le:lemma2`), Unstable Manifold Remark, and Statement 1 -/

/-- **Lemma 2.3 (`le:lemma2`, Eq. (2.2))**: along any positive trajectory on `[τ, t₁]` staying in
`s > λ` on `[τ, t₁)` and hitting `s = λ` at `t₁`,
`x(τ) + m (s(τ) - λ (1 - ln λ + ln s(τ))) < x(t₁)`. -/
theorem lemma2_3_lower (p : Params) {γ : ℝ → ℝ × ℝ} {τ t₁ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc τ t₁)) (ht : τ < t₁)
    (hs₁ : (γ t₁).1 = p.lam)
    (hs_gt : ∀ t ∈ Ico τ t₁, p.lam < (γ t).1)
    (hs_lt : ∀ t ∈ Ico τ t₁, (γ t).1 < 1) :
    (γ τ).2 + p.m * ((γ τ).1 - p.lam * (1 - Real.log p.lam + Real.log (γ τ).1)) < (γ t₁).2 := by
  let V : ℝ → ℝ := fun t ↦ p.m * ((γ t).1 - p.lam * Real.log (γ t).1) + (γ t).2
  let V' : ℝ → ℝ := fun t ↦ p.m * ((γ t).1 - p.lam) * p.h (γ t).1
  have hV_cont : ContinuousOn V (Icc τ t₁) := by
    have hcont_s : ContinuousOn (fun t ↦ (γ t).1) (Icc τ t₁) :=
      continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)
    have hcont_x : ContinuousOn (fun t ↦ (γ t).2) (Icc τ t₁) :=
      continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)
    have hcont_log : ContinuousOn (fun t ↦ Real.log (γ t).1) (Icc τ t₁) :=
      Real.continuousOn_log.comp hcont_s fun t htm ↦ (hγ.s_pos htm).ne'
    exact ((hcont_s.sub (continuousOn_const.mul hcont_log)).const_mul p.m).add hcont_x
  have hV_deriv : ∀ t ∈ Ioo τ t₁, HasDerivAt V (V' t) t := fun t htm ↦ by
    have htm_cc := Ioo_subset_Icc_self htm
    have hds := hγ.hasDerivAt_s htm_cc
    have hdx := hγ.hasDerivAt_x htm_cc
    have hs0 := (hγ.s_pos htm_cc).ne'
    have hlog_d := (Real.hasDerivAt_log hs0).comp t hds
    have hd := ((hds.sub (hlog_d.const_mul p.lam)).const_mul p.m).add hdx
    refine hd.congr_deriv ?_
    dsimp [V']
    field_simp [hs0]
    ring
  have hV_pos_deriv : ∀ t ∈ Ioo τ t₁, 0 < V' t := fun t htm ↦ by
    have htm_co : t ∈ Ico τ t₁ := ⟨htm.1.le, htm.2⟩
    have htm_cc := Ioo_subset_Icc_self htm
    have hh_pos := p.h_pos_of_mem_Icc (hγ.s_pos htm_cc).le (hs_lt t htm_co)
    exact mul_pos (mul_pos p.hm (sub_pos.mpr (hs_gt t htm_co))) hh_pos
  have hV_strictMono : StrictMonoOn V (Icc τ t₁) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc τ t₁) hV_cont
      (fun t ht ↦ (hV_deriv t (interior_Icc (a := τ) (b := t₁) ▸ ht)).hasDerivWithinAt)
      (fun t ht ↦ hV_pos_deriv t (interior_Icc (a := τ) (b := t₁) ▸ ht))
  have hlt := hV_strictMono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  dsimp [V] at hlt
  rw [hs₁] at hlt
  linarith

/-- **Remark after Lemma 2.3 (Unstable manifold of `(0, 1)`)**: any solution `γ` of system `(*)`
on `Iic t₁` staying in `0 < s < 1`, `s > λ` on `Iio t₁`, reaching `s = λ` at `t₁`, and converging
to `(1, 0)` as `t → -∞` satisfies `x(t₁) > m (1 - λ (1 - ln λ))`. -/
theorem remark_unstable_manifold (p : Params) {γ : ℝ → ℝ × ℝ} {t₁ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Iic t₁))
    (hs₁ : (γ t₁).1 = p.lam)
    (hs_mem : ∀ t < t₁, p.lam < (γ t).1 ∧ (γ t).1 < 1)
    (hlim : Tendsto γ atBot (𝓝 (1, 0))) :
    p.m * (1 - p.lam * (1 - Real.log p.lam)) < (γ t₁).2 := by
  let V : ℝ → ℝ := fun t ↦ p.m * ((γ t).1 - p.lam * Real.log (γ t).1) + (γ t).2
  have hV_lim : Tendsto V atBot (𝓝 p.m) := by
    have hs_lim : Tendsto (fun t ↦ (γ t).1) atBot (𝓝 1) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hx_lim : Tendsto (fun t ↦ (γ t).2) atBot (𝓝 0) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    have hlog_lim : Tendsto (fun t ↦ Real.log (γ t).1) atBot (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hs_lim
    have h1 := ((hs_lim.sub (hlog_lim.const_mul p.lam)).const_mul p.m).add hx_lim
    simpa [V, Real.log_one] using h1
  let t₀ : ℝ := t₁ - 1
  have ht₀_lt : t₀ < t₁ := by linarith
  have hmono_Iic : ∀ t ≤ t₀, V t ≤ V t₀ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_lt
    · rfl
    · have hsub : Icc t t₀ ⊆ Iic t₁ := fun r hr ↦ hr.2.trans ht₀_lt.le
      have h_d : ∀ r ∈ Icc t t₀, HasDerivAt V (p.m * ((γ r).1 - p.lam) * p.h (γ r).1) r :=
        fun r hr ↦ by
          have hr1 : r ≤ t₁ := hsub hr
          have hds := hγ.hasDerivAt_s hr1
          have hdx := hγ.hasDerivAt_x hr1
          have hs0 := (hγ.s_pos hr1).ne'
          have hlog_d := (Real.hasDerivAt_log hs0).comp r hds
          have hd := ((hds.sub (hlog_d.const_mul p.lam)).const_mul p.m).add hdx
          refine hd.congr_deriv ?_
          field_simp [hs0]
          ring
      have hV_mono := strictMonoOn_of_deriv_pos (convex_Icc t t₀)
        (fun r hr ↦ (h_d r hr).continuousAt.continuousWithinAt) fun r hr ↦ by
          rw [interior_Icc] at hr
          obtain ⟨hr_lo, hr_hi⟩ := hr
          have hr1 : r < t₁ := lt_trans hr_hi ht₀_lt
          rw [(h_d r ⟨hr_lo.le, hr_hi.le⟩).deriv]
          have h1 := (hs_mem r hr1).1
          have h2 := p.h_pos_of_mem_Icc (hγ.s_pos hr1.le).le (hs_mem r hr1).2
          exact mul_pos (mul_pos p.hm (sub_pos.mpr h1)) h2
      exact (hV_mono (left_mem_Icc.mpr ht_lt.le) (right_mem_Icc.mpr ht_lt.le) ht_lt).le
  have hm_le_Vt₀ : p.m ≤ V t₀ :=
    le_of_tendsto hV_lim (eventually_atBot.mpr ⟨t₀, fun t ht ↦ hmono_Iic t ht⟩)
  have hVt₀_lt : V t₀ < V t₁ := by
    have hlow := p.lemma2_3_lower (hγ.mono Icc_subset_Iic_self) ht₀_lt hs₁
      (fun r hr ↦ (hs_mem r hr.2).1) (fun r hr ↦ (hs_mem r hr.2).2)
    dsimp [V]
    rw [hs₁]
    linarith
  have hm_lt_Vt₁ : p.m < V t₁ := hm_le_Vt₀.trans_lt hVt₀_lt
  dsimp [V] at hm_lt_Vt₁
  rw [hs₁] at hm_lt_Vt₁
  linarith

private lemma continuousOn_xmaxLowerVal (p : Params) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn p.xmaxLowerVal (Icc a b) := by
  have h_eq : p.xmaxLowerVal = fun z ↦
      p.h z + p.m * (z - p.lam * (1 - Real.log p.lam + Real.log z)) := rfl
  rw [h_eq]
  have hlog : ContinuousOn Real.log (Icc a b) :=
    Real.continuousOn_log.mono fun z hz ↦ (ha.trans_le hz.1).ne'
  exact p.contDiff_h.continuous.continuousOn.add
    (continuousOn_const.mul (continuousOn_id.sub
      (continuousOn_const.mul (continuousOn_const.add hlog))))

theorem mem_Icc_half_sub_le_of_le (p : Params) {s₀ : ℝ} (hs₀ : (1 - p.a) / 2 ≤ s₀)
    {z : ℝ} (hz : z ∈ Icc ((1 - p.a) / 2) s₀) :
    p.xmaxLowerVal z ≤ p.xmaxLower s₀ := by
  have hhalf_pos : 0 < (1 - p.a) / 2 := by linarith [p.ha, p.hcond, p.hlam]
  have hcont := p.continuousOn_xmaxLowerVal hhalf_pos (b := s₀)
  have hne : (Icc ((1 - p.a) / 2) s₀).Nonempty := ⟨s₀, hs₀, le_rfl⟩
  have hbdd : BddAbove (p.xmaxLowerVal '' Icc ((1 - p.a) / 2) s₀) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd (mem_image_of_mem _ hz)

theorem exists_maximizer_xmaxLower (p : Params) {s₀ : ℝ} (hs₀ : (1 - p.a) / 2 ≤ s₀) :
    ∃ z ∈ Icc ((1 - p.a) / 2) s₀, p.xmaxLower s₀ = p.xmaxLowerVal z := by
  have hhalf_pos : 0 < (1 - p.a) / 2 := by linarith [p.ha, p.hcond, p.hlam]
  have hcont := p.continuousOn_xmaxLowerVal hhalf_pos (b := s₀)
  have hne : (Icc ((1 - p.a) / 2) s₀).Nonempty := ⟨s₀, hs₀, le_rfl⟩
  obtain ⟨z, hz, hz_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨z, hz, ?_⟩
  rw [xmaxLower_def]
  exact le_antisymm (csSup_le (hne.image _) (fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ hz_max hw))
    (le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove (mem_image_of_mem _ hz))

theorem xmaxLower_mono (p : Params) {s₁ s₂ : ℝ} (hs₁ : (1 - p.a) / 2 ≤ s₁) (h12 : s₁ ≤ s₂) :
    p.xmaxLower s₁ ≤ p.xmaxLower s₂ := by
  obtain ⟨z, hz, hzeq⟩ := p.exists_maximizer_xmaxLower hs₁
  rw [hzeq]
  exact p.mem_Icc_half_sub_le_of_le (hs₁.trans h12) ⟨hz.1, hz.2.trans h12⟩

/-- Improved lower bound `\check x_1 < x_1` for any Region 1 crossing `P₀ → P₁` with
`(1 - a)/2 ≤ s₀ < 1`. -/
theorem xmaxLower_lt_of_ge (p : Params) {γ : ℝ → ℝ × ℝ} {t₀ t₁ s₀ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₀ t₁)) (ht : t₀ < t₁)
    (hs₀_ge : (1 - p.a) / 2 ≤ s₀)
    (hinit : γ t₀ = (s₀, p.h s₀)) (hs₁ : (γ t₁).1 = p.lam)
    (hs_mem : ∀ t ∈ Ico t₀ t₁, p.lam < (γ t).1 ∧ (γ t).1 < 1)
    (hR1 : ∀ t ∈ Ioo t₀ t₁, p.inRegion1 (γ t)) :
    p.xmaxLower s₀ < (γ t₁).2 := by
  obtain ⟨z, hz, hzeq⟩ := p.exists_maximizer_xmaxLower hs₀_ge
  rw [hzeq]
  have hcont_s : ContinuousOn (fun t ↦ (γ t).1) (Icc t₀ t₁) :=
    continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)
  have hlam_lt_half : p.lam < (1 - p.a) / 2 := by linarith [p.hcond]
  have hmem_uIcc : z ∈ uIcc (γ t₀).1 (γ t₁).1 := by
    rw [hinit, hs₁, uIcc_of_ge (by linarith)]
    exact ⟨hlam_lt_half.le.trans hz.1, hz.2⟩
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_uIcc (f := fun t ↦ (γ t).1)
    (hcont_s.mono (uIcc_of_le ht.le).le) hmem_uIcc
  change (γ τ).1 = z at hτ_eq
  rw [uIcc_of_le ht.le] at hτ_mem
  have hτ_lt : τ < t₁ := lt_of_le_of_ne hτ_mem.2 fun hτ1 ↦ by
    rw [hτ1, hs₁] at hτ_eq
    linarith [hz.1]
  have hxτ_ge : p.h z ≤ (γ τ).2 := by
    rcases eq_or_lt_of_le hτ_mem.1 with rfl | hτ_gt
    · rw [hinit] at hτ_eq ⊢
      dsimp only at hτ_eq ⊢
      rw [hτ_eq]
    · rw [← hτ_eq]
      exact (hR1 τ ⟨hτ_gt, hτ_lt⟩).1.le
  have hlow := p.lemma2_3_lower (hγ.mono (Icc_subset_Icc hτ_mem.1 le_rfl)) hτ_lt hs₁
    (fun t ht_mem ↦ (hs_mem t ⟨hτ_mem.1.trans ht_mem.1, ht_mem.2⟩).1)
    (fun t ht_mem ↦ (hs_mem t ⟨hτ_mem.1.trans ht_mem.1, ht_mem.2⟩).2)
  rw [hτ_eq] at hlow
  rw [h_apply] at hxτ_ge
  dsimp [xmaxLowerVal]
  linarith

/-- **Statement 1 (`Section 2`)**: for every positive trajectory starting at `P₀ = (s₀, h s₀)` with
`(1 - a)/2 ≤ s₀ < 1`, at the first intersection `P₁ = (λ, x₁)` with `s = λ` we have
`\check x_1 < x_1 < \hat x_1`. -/
theorem statement1 (p : Params) {γ : ℝ → ℝ × ℝ} {t₀ t₁ s₀ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₀ t₁)) (ht : t₀ < t₁)
    (hs₀_ge : (1 - p.a) / 2 ≤ s₀) (hs₀_lt : s₀ < 1)
    (hinit : γ t₀ = (s₀, p.h s₀)) (hs₁ : (γ t₁).1 = p.lam)
    (hs_mem : ∀ t ∈ Ico t₀ t₁, p.lam < (γ t).1 ∧ (γ t).1 < 1)
    (hR1 : ∀ t ∈ Ioo t₀ t₁, p.inRegion1 (γ t)) :
    p.xmaxLower s₀ < (γ t₁).2 ∧ (γ t₁).2 < p.xmaxUpper := by
  have hs₀_gt : p.lam < s₀ := by linarith [p.hcond]
  exact ⟨p.xmaxLower_lt_of_ge hγ ht hs₀_ge hinit hs₁ hs_mem hR1,
    p.lemma2_1_uppis hγ ht hs₀_gt hs₀_lt hinit hs₁ hs_mem⟩

/-- **Statement 1** specialized to any `CycleCrossings` record starting at `(s₀, h s₀)` with
`(1 - a)/2 ≤ s₀ < 1`. -/
theorem CycleCrossings.statement1 {p : Params} {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (c : p.CycleCrossings γ t₀ s₀)
    (hγ : p.IsPositiveSolOn γ (Icc t₀ c.t₁))
    (hs₀_ge : (1 - p.a) / 2 ≤ s₀) (hs₀_lt : s₀ < 1)
    (hinit : γ t₀ = (s₀, p.h s₀)) :
    p.xmaxLower s₀ < (γ c.t₁).2 ∧ (γ c.t₁).2 < p.xmaxUpper := by
  have hs_mem : ∀ t ∈ Ico t₀ c.t₁, p.lam < (γ t).1 ∧ (γ t).1 < 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [hinit]; exact ⟨by linarith [p.hcond], hs₀_lt⟩
    · have hR := c.hR1 t ⟨ht_gt, ht.2⟩
      have h_le : (γ t).1 ≤ (γ t₀).1 :=
        c.hs_anti₁.antitoneOn (left_mem_Icc.mpr c.ht₀₁.le) ⟨ht.1, ht.2.le⟩ ht.1
      rw [hinit] at h_le
      exact ⟨hR.2, h_le.trans_lt hs₀_lt⟩
  exact p.statement1 hγ c.ht₀₁ hs₀_ge hs₀_lt hinit c.hs₁ hs_mem c.hR1

/-- For every `s₀` with `(1 - a)/2 ≤ s₀ < 1`, `(1 + a)^2 / 4 < \check x_1(s₀) < \hat x_1`, and in
particular `h(λ) < \check x_1(s₀)` and `p.a < \check x_1(s₀)`. -/
theorem half_sq_lt_xmaxLower (p : Params) {s₀ : ℝ} (hs₀ : (1 - p.a) / 2 ≤ s₀) :
    (1 + p.a) ^ 2 / 4 < p.xmaxLower s₀ := by
  let z : ℝ := (1 - p.a) / 2
  have hz_mem : z ∈ Icc ((1 - p.a) / 2) s₀ := ⟨le_rfl, hs₀⟩
  have hle := p.mem_Icc_half_sub_le_of_le hs₀ hz_mem
  have hh_eq : p.h z = (1 + p.a) ^ 2 / 4 := by
    rw [h_eq_sub_sq]
    dsimp [z]
    ring
  have hlam_lt_z : p.lam < z := by dsimp [z]; linarith [p.hcond]
  have hf_pos : 0 < z - p.lam * (1 - Real.log p.lam + Real.log z) := by
    let f : ℝ → ℝ := fun t ↦ t - p.lam * (1 - Real.log p.lam + Real.log t)
    have hf_cont : ContinuousOn f (Icc p.lam z) := by
      have hlog : ContinuousOn Real.log (Icc p.lam z) :=
        Real.continuousOn_log.mono fun t ht ↦ (p.hlam.trans_le ht.1).ne'
      exact continuousOn_id.sub (continuousOn_const.mul (continuousOn_const.add hlog))
    have hf_deriv : ∀ t ∈ Ioo p.lam z, HasDerivAt f (1 - p.lam / t) t := fun t ht ↦ by
      have ht0 : t ≠ 0 := (p.hlam.trans ht.1).ne'
      have hd := (hasDerivAt_id t).sub
        (((hasDerivAt_const t (1 - Real.log p.lam)).add (Real.hasDerivAt_log ht0)).const_mul p.lam)
      refine hd.congr_deriv ?_
      ring
    have hf_mono : StrictMonoOn f (Icc p.lam z) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p.lam z) hf_cont
        (fun t ht ↦ (hf_deriv t (interior_Icc (a := p.lam) (b := z) ▸ ht)).hasDerivWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Ioo p.lam z := interior_Icc (a := p.lam) (b := z) ▸ ht
          exact sub_pos.mpr ((div_lt_one (p.hlam.trans ht'.1)).mpr ht'.1)
    have hf_lam : f p.lam = 0 := by dsimp [f]; ring
    rw [← hf_lam]
    exact hf_mono (left_mem_Icc.mpr hlam_lt_z.le) (right_mem_Icc.mpr hlam_lt_z.le) hlam_lt_z
  have hlt : (1 + p.a) ^ 2 / 4 < p.xmaxLowerVal z := by
    rw [xmaxLowerVal_def, hh_eq]
    linarith [mul_pos p.hm hf_pos]
  exact hlt.trans_le hle

theorem hlam_lt_xmaxLower (p : Params) {s₀ : ℝ} (hs₀ : (1 - p.a) / 2 ≤ s₀) :
    p.h p.lam < p.xmaxLower s₀ := by
  have h1 : p.h p.lam < (1 + p.a) ^ 2 / 4 := by
    rw [h_eq_sub_sq]
    have hne : p.lam - (1 - p.a) / 2 ≠ 0 := by linarith [p.hcond]
    linarith [sq_pos_of_ne_zero hne]
  exact h1.trans (p.half_sq_lt_xmaxLower hs₀)

theorem a_lt_xmaxLower (p : Params) {s₀ : ℝ} (hs₀ : (1 - p.a) / 2 ≤ s₀) :
    p.a < p.xmaxLower s₀ :=
  p.a_lt_hlam.trans (p.hlam_lt_xmaxLower hs₀)

theorem xmaxLower_lt_xmaxUpper (p : Params) {s₀ : ℝ} (hs₀_ge : (1 - p.a) / 2 ≤ s₀)
    (hs₀_lt : s₀ < 1) : p.xmaxLower s₀ < p.xmaxUpper := by
  have hs₀_pos : 0 < s₀ := by linarith [p.ha, p.hcond, p.hlam]
  have hs₀_gt : p.lam < s₀ := by linarith [p.hcond]
  have hh_pos : 0 < p.h s₀ := p.h_pos_of_mem_Icc hs₀_pos.le hs₀_lt
  have hff := p.forwardFlow_isPositiveSolOn hs₀_pos hh_pos
  let c := p.cycleCrossings hff hs₀_gt hs₀_lt (p.forwardFlow_apply_zero hs₀_pos hh_pos)
  have hst := c.statement1 (hff.mono (Icc_subset_Ici_self)) hs₀_ge hs₀_lt
    (p.forwardFlow_apply_zero hs₀_pos hh_pos)
  exact hst.1.trans hst.2

end Params

end Papers.arxiv_2311_16735
