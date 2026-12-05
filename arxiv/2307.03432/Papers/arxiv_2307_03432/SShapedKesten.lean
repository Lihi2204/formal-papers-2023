module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Rozikov, R. Khakimov, M. T.
   Makhammadaliev, "Gibbs measures for a Hard-Core model with a countable set of states",
   arXiv:2307.03432, https://arxiv.org/abs/2307.03432. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# S-Shaped Functions, Kesten's Two-Cycle Lemma, and Parametric Bifurcations

Formalizes $S$-shaped functions on $[0, \infty)$ (Definition 4), their at-most-three fixed-point
bound, Kesten's two-cycle lemma on closed intervals (Lemma 4 and Remark 5), and the parametric
$S$-shaped bifurcation analysis for $x \mapsto \lambda \left(\frac{c + x}{2x}\right)^k$, under
standard Lean axioms.

## Main declarations

* `IsSShaped`, `IsSShaped.pos_of_nonneg`, `IsSShaped.one_lt_deriv_of_between_fixedPoints`,
  `IsSShaped.card_fixedPoints_le_three`: $S$-shaped functions on $[0, \infty)$ and the bound of
  at most three fixed points.
* `kesten_lemma_Icc`, `kesten_lemma_unit`: Kesten's two-cycle lemma on $[\alpha, \beta]$ and
  $[0, 1]$.
* `paramMap`, `paramComp`, `paramAux`, `paramCrit`, `isSShaped_paramComp`,
  `paramSystem_classification`: parametric $S$-shaped fixed-point and two-cycle bifurcation at
  $\lambda_{\mathrm{cr}}(k, c) = \frac{2^k c (k - 1)^{k + 1}}{k^k}$.

## Source correspondence

* Section 3 (`RKhM-jezl-eng.tex`, Definition 4, Lemma 4, Remark 5, Propositions 2 and 4,
  lines 484–537 and 655–688).
-/

public section

namespace Papers.arxiv_2307_03432

open Set Filter Topology

/-! ### S-Shaped Functions and Fixed-Point Bounds -/

/-- A function $h : \mathbb{R} \to \mathbb{R}$ is $S$-shaped on $[0, \infty)$ if it is $C^2$ and
strictly increasing on $[0, \infty)$ with $h(0) > 0$ and bounded image on $[0, \infty)$, and has a
unique positive inflection point $\widetilde{x} > 0$ with $h'$ strictly increasing on
$(0, \widetilde{x})$ and strictly decreasing on $(\widetilde{x}, \infty)$. -/
def IsSShaped (h : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 h (Ici 0) ∧ StrictMonoOn h (Ici 0) ∧ 0 < h 0 ∧ BddAbove (h '' Ici 0) ∧
    ∃ xtilde > (0 : ℝ), StrictMonoOn (deriv h) (Ioo 0 xtilde) ∧
      StrictAntiOn (deriv h) (Ioi xtilde) ∧ ∀ x > (0 : ℝ), deriv (deriv h) x = 0 ↔ x = xtilde

/-- Characterization of `IsSShaped`. -/
@[simp, grind =] theorem isSShaped_iff (h : ℝ → ℝ) :
    IsSShaped h ↔ ContDiffOn ℝ 2 h (Ici 0) ∧ StrictMonoOn h (Ici 0) ∧ 0 < h 0 ∧
      BddAbove (h '' Ici 0) ∧ ∃ xtilde > (0 : ℝ), StrictMonoOn (deriv h) (Ioo 0 xtilde) ∧
        StrictAntiOn (deriv h) (Ioi xtilde) ∧
        ∀ x > (0 : ℝ), deriv (deriv h) x = 0 ↔ x = xtilde := by rfl

/-- Every $S$-shaped function maps $[0, \infty)$ into $(0, \infty)$. -/
theorem IsSShaped.pos_of_nonneg {h : ℝ → ℝ} (hh : IsSShaped h) {x : ℝ} (hx : 0 ≤ x) :
    0 < h x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact hh.2.2.1
  · exact lt_trans hh.2.2.1 (hh.2.1 (mem_Ici.2 le_rfl) hx hx_pos)

private lemma differentiableAt_of_isSShaped {h : ℝ → ℝ} (hh : IsSShaped h) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ h x := (hh.1.contDiffAt (Ici_mem_nhds hx)).differentiableAt (by decide)

private lemma continuousAt_deriv_of_isSShaped {h : ℝ → ℝ} (hh : IsSShaped h) {x : ℝ}
    (hx : 0 < x) : ContinuousAt (deriv h) x := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hcd⟩ :=
    contDiffAt_succ_iff_hasFDerivAt.1 (hh.1.contDiffAt (Ici_mem_nhds hx) : ContDiffAt ℝ (1 + 1) h x)
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp
    hcd.continuousAt).congr
      (eventuallyEq_iff_exists_mem.2 ⟨u, hu, fun y hy ↦ (hf' y hy).hasDerivAt.deriv.symm⟩)

private lemma strictMonoOn_deriv_Ioc {h : ℝ → ℝ} (hh : IsSShaped h) {xtilde : ℝ}
    (hxtilde : 0 < xtilde) (hmono : StrictMonoOn (deriv h) (Ioo 0 xtilde)) :
    StrictMonoOn (deriv h) (Ioc 0 xtilde) := by
  intro a ha b hb hab; rcases lt_or_eq_of_le hb.2 with hb_lt | hb_eq
  · exact hmono ⟨ha.1, lt_trans hab hb_lt⟩ ⟨hb.1, hb_lt⟩ hab
  · subst b; let m : ℝ := (a + xtilde) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmx : m < xtilde := by dsimp [m]; linarith
    have hm_pos : 0 < m := lt_trans ha.1 ham
    have hdm : deriv h a < deriv h m := hmono ⟨ha.1, hab⟩ ⟨hm_pos, hmx⟩ ham
    obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.1 (continuousAt_deriv_of_isSShaped hh hxtilde)
      (deriv h m - deriv h a) (sub_pos.2 hdm)
    let y : ℝ := max ((m + xtilde) / 2) (xtilde - δ / 2)
    have hmy : m < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hyx : y < xtilde := max_lt (by linarith) (by linarith)
    have hdy : deriv h m < deriv h y := hmono ⟨hm_pos, hmx⟩ ⟨lt_trans hm_pos hmy, hyx⟩ hmy
    have hclose := hδ (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hyx)]
      linarith [le_max_right ((m + xtilde) / 2) (xtilde - δ / 2)])
    rw [Real.dist_eq, abs_lt] at hclose; linarith

private lemma strictAntiOn_deriv_Ici {h : ℝ → ℝ} (hh : IsSShaped h) {xtilde : ℝ}
    (hxtilde : 0 < xtilde) (hanti : StrictAntiOn (deriv h) (Ioi xtilde)) :
    StrictAntiOn (deriv h) (Ici xtilde) := by
  intro a ha b _hb hab; rcases lt_or_eq_of_le ha with ha_lt | ha_eq
  · exact hanti ha_lt (lt_trans ha_lt hab) hab
  · have ha_pos : 0 < a := ha_eq ▸ hxtilde
    let m : ℝ := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hdm : deriv h b < deriv h m := hanti (lt_of_le_of_lt ha ham) (lt_of_le_of_lt ha hab) hmb
    obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.1 (continuousAt_deriv_of_isSShaped hh ha_pos)
      (deriv h m - deriv h b) (sub_pos.2 hdm)
    let y : ℝ := min ((a + m) / 2) (a + δ / 2)
    have hay : a < y := lt_min (by linarith) (by linarith)
    have hym : y < m := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdy : deriv h m < deriv h y := hanti (lt_of_le_of_lt ha hay) (lt_of_le_of_lt ha ham) hym
    have hclose := hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hay)]
      linarith [min_le_right ((a + m) / 2) (a + δ / 2)])
    rw [Real.dist_eq, abs_lt] at hclose; linarith

private lemma exists_deriv_eq_one_between_fixedPoints {h : ℝ → ℝ} (hh : IsSShaped h)
    {u v : ℝ} (hu_pos : 0 < u) (huv : u < v) (hu : h u = u) (hv : h v = v) :
    ∃ c ∈ Ioo u v, deriv h c = 1 := by
  have hcont : ContinuousOn (fun x ↦ h x - x) (Icc u v) := fun x hx ↦
    ((differentiableAt_of_isSShaped hh (lt_of_lt_of_le hu_pos hx.1)).continuousAt.sub
      continuousAt_id).continuousWithinAt
  obtain ⟨c, hc_mem, hc_zero⟩ := exists_deriv_eq_zero huv hcont (by simp [hu, hv])
  have hd : HasDerivAt (fun x ↦ h x - x) (deriv h c - 1) c :=
    (differentiableAt_of_isSShaped hh (lt_trans hu_pos hc_mem.1)).hasDerivAt.sub (hasDerivAt_id' c)
  rw [hd.deriv] at hc_zero; exact ⟨c, hc_mem, by linarith⟩

/-- If an $S$-shaped function $h$ has three fixed points $0 \le x_1 < x_0 < x_2$, then
$h'(x_0) > 1$, while $h'(x) < 1$ on $(0, x_1]$ and on $[x_2, \infty)$. -/
theorem IsSShaped.one_lt_deriv_of_between_fixedPoints {h : ℝ → ℝ} (hh : IsSShaped h)
    {x₁ x₀ x₂ : ℝ} (hx₁_nonneg : 0 ≤ x₁) (h10 : x₁ < x₀) (h02 : x₀ < x₂)
    (hfix₁ : h x₁ = x₁) (hfix₀ : h x₀ = x₀) (hfix₂ : h x₂ = x₂) :
    1 < deriv h x₀ ∧ (∀ x ∈ Ioc 0 x₁, deriv h x < 1) ∧ (∀ x ∈ Ici x₂, deriv h x < 1) := by
  have hx₁_pos : 0 < x₁ :=
    (eq_or_lt_of_le hx₁_nonneg).resolve_left fun h0 ↦ by linarith [h0 ▸ hfix₁, hh.2.2.1]
  obtain ⟨xtilde, hxtilde_pos, hmono, hanti, _⟩ := hh.2.2.2.2
  have hmono_Ioc := strictMonoOn_deriv_Ioc hh hxtilde_pos hmono
  have hanti_Ici := strictAntiOn_deriv_Ici hh hxtilde_pos hanti
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_one_between_fixedPoints hh hx₁_pos h10 hfix₁ hfix₀
  obtain ⟨c₂, hc₂, hdc₂⟩ :=
    exists_deriv_eq_one_between_fixedPoints hh (lt_trans hx₁_pos h10) h02 hfix₀ hfix₂
  have hc₁_pos : 0 < c₁ := lt_trans hx₁_pos hc₁.1
  have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hc₁_lt_xt : c₁ < xtilde := by
    by_contra hge; push Not at hge
    linarith [hanti_Ici hge (le_of_lt (lt_of_le_of_lt hge hc12)) hc12]
  have hxt_lt_c₂ : xtilde < c₂ := by
    by_contra hle; push Not at hle
    linarith [hmono_Ioc ⟨hc₁_pos, le_of_lt hc₁_lt_xt⟩ ⟨lt_trans hc₁_pos hc12, hle⟩ hc12]
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases le_total x₀ xtilde with hx₀_le | hxt_le
    · linarith [hmono_Ioc ⟨hc₁_pos, le_of_lt hc₁_lt_xt⟩ ⟨lt_trans hc₁_pos hc₁.2, hx₀_le⟩ hc₁.2]
    · linarith [hanti_Ici hxt_le (le_of_lt (lt_of_le_of_lt hxt_le hc₂.1)) hc₂.1]
  · have hxc₁ : x < c₁ := lt_of_le_of_lt hx.2 hc₁.1
    linarith [hmono_Ioc ⟨hx.1, le_of_lt (lt_trans hxc₁ hc₁_lt_xt)⟩
      ⟨hc₁_pos, le_of_lt hc₁_lt_xt⟩ hxc₁]
  · have hc₂x : c₂ < x := lt_of_lt_of_le hc₂.2 hx
    linarith [hanti_Ici (le_of_lt hxt_lt_c₂) (le_of_lt (lt_trans hxt_lt_c₂ hc₂x)) hc₂x]

private lemma encard_le_three_of_no_four_lt {s : Set ℝ}
    (hno4 : ∀ x₁ x₂ x₃ x₄, x₁ ∈ s → x₂ ∈ s → x₃ ∈ s → x₄ ∈ s →
      x₁ < x₂ → x₂ < x₃ → x₃ < x₄ → False) : s.encard ≤ 3 := by
  by_contra hgt; push Not at hgt
  obtain ⟨t, hts, ht_card⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hgt)
  have ht_fin : t.Finite := finite_of_encard_eq_coe ht_card
  let F : Finset ℝ := ht_fin.toFinset
  have hF_card : F.card = 4 :=
    Nat.cast_injective (ht_fin.encard_eq_coe_toFinset_card.symm.trans ht_card)
  let e := F.orderEmbOfFin hF_card
  have hmem : ∀ i : Fin 4, e i ∈ s :=
    fun i ↦ hts (ht_fin.mem_toFinset.1 (F.orderEmbOfFin_mem hF_card i))
  exact hno4 (e 0) (e 1) (e 2) (e 3) (hmem 0) (hmem 1) (hmem 2) (hmem 3)
    (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))

/-- Every $S$-shaped function on $[0, \infty)$ has at most three fixed points in $[0, \infty)$. -/
theorem IsSShaped.card_fixedPoints_le_three {h : ℝ → ℝ} (hh : IsSShaped h) :
    {x ∈ Ici (0 : ℝ) | h x = x}.encard ≤ 3 := by
  refine encard_le_three_of_no_four_lt fun x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄ h12 h23 h34 ↦ ?_
  have hd₂ := (hh.one_lt_deriv_of_between_fixedPoints hx₁.1 h12 h23 hx₁.2 hx₂.2 hx₃.2).1
  linarith [(hh.one_lt_deriv_of_between_fixedPoints hx₂.1 h23 h34 hx₂.2 hx₃.2 hx₄.2).2.1
    x₂ ⟨lt_of_le_of_lt hx₁.1 h12, le_rfl⟩]

/-! ### Kesten's Two-Cycle Lemma -/

/-- Kesten's lemma on $[\alpha, \beta]$: if a continuous self-map $f : [\alpha, \beta] \to
[\alpha, \beta]$ has an interior fixed point $\xi \in (\alpha, \beta)$ with derivative $d < -1$,
then there exist $\alpha \le x_0 < \xi < x_1 \le \beta$ with $f(x_0) = x_1$ and $f(x_1) = x_0$. -/
theorem kesten_lemma_Icc {α β ξ d : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc α β)) (hf_maps : MapsTo f (Icc α β) (Icc α β))
    (hξ : ξ ∈ Ioo α β) (hfix : f ξ = ξ) (hderiv : HasDerivAt f d ξ) (hd : d < -1) :
    ∃ x₀ x₁ : ℝ, α ≤ x₀ ∧ x₀ < ξ ∧ ξ < x₁ ∧ x₁ ≤ β ∧ f x₀ = x₁ ∧ f x₁ = x₀ := by
  have hcomp_deriv : HasDerivAt (fun x ↦ f (f x)) (d * d) ξ := (hfix ▸ hderiv).comp ξ hderiv
  have hslope₁ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (f (ξ + t) - f ξ) < 0 :=
    (hasDerivAt_iff_tendsto_slope_zero.1 hderiv).eventually (Iio_mem_nhds (by linarith))
  have hslope₂ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 1 < t⁻¹ * (f (f (ξ + t)) - f (f ξ)) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 hcomp_deriv).eventually (Ioi_mem_nhds (by nlinarith))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1 (hslope₁.and hslope₂)
  let δ : ℝ := min (r / 2) ((β - ξ) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [hξ.2])
  have hξδ_lt_β : ξ + δ < β := by linarith [min_le_right (r / 2) ((β - ξ) / 2), hξ.2]
  have hlocal : f (ξ + δ) < ξ ∧ ξ + δ < f (f (ξ + δ)) := by
    have hball : δ ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨hs1, hs2⟩ := hr_sub ⟨hball, ne_of_gt hδ_pos⟩
    simp only [hfix] at hs1 hs2
    have h1 : f (ξ + δ) - ξ < 0 := by
      by_contra hge; push Not at hge; linarith [mul_nonneg (inv_nonneg.2 (le_of_lt hδ_pos)) hge]
    exact ⟨by linarith, by linarith [(lt_inv_mul_iff₀ hδ_pos).1 hs2]⟩
  let φ : ℝ → ℝ := fun x ↦ f (f x) - x
  have hsub_Icc : Icc (ξ + δ) β ⊆ Icc α β :=
    Icc_subset_Icc (le_of_lt (lt_trans hξ.1 (lt_add_of_pos_right ξ hδ_pos))) le_rfl
  have hφ_cont : ContinuousOn φ (Icc (ξ + δ) β) :=
    ((hf_cont.comp hf_cont hf_maps).mono hsub_Icc).sub continuousOn_id
  let S : Set ℝ := Icc (ξ + δ) β ∩ φ ⁻¹' {0}
  have hS_closed : IsClosed S :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hφ_left : 0 < φ (ξ + δ) := by dsimp [φ]; linarith [hlocal.2]
  have hφ_right : φ β ≤ 0 := by
    dsimp [φ]; linarith [(hf_maps (hf_maps ⟨le_of_lt (lt_trans hξ.1 hξ.2), le_rfl⟩)).2]
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hξδ_lt_β) hφ_cont ⟨hφ_right, le_of_lt hφ_left⟩
  have hS_bdd : BddBelow S := ⟨ξ + δ, fun _ hx ↦ hx.1.1⟩
  let x₁ : ℝ := sInf S
  have hx₁_mem : x₁ ∈ S := hS_closed.csInf_mem ⟨w₀, hw₀_mem, hw₀_eq⟩ hS_bdd
  have hx₁_fix : f (f x₁) = x₁ := sub_eq_zero.1 hx₁_mem.2
  let x₀ : ℝ := f x₁
  have hx₀_Icc : x₀ ∈ Icc α β := hf_maps (hsub_Icc hx₁_mem.1)
  have hx₀_lt_ξ : x₀ < ξ := by
    by_contra hge; push Not at hge
    obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc hx₁_mem.1.1 (hf_cont.mono (Icc_subset_Icc
      (le_of_lt (lt_trans hξ.1 (lt_add_of_pos_right ξ hδ_pos))) hx₁_mem.1.2))
      ⟨le_of_lt hlocal.1, hge⟩
    have hφz : φ z < 0 := by dsimp [φ]; rw [hfz, hfix]; linarith [hz_mem.1, hδ_pos]
    have hz_lt_x₁ : z < x₁ := lt_of_le_of_ne hz_mem.2 fun h ↦ by
      dsimp [φ] at hφz; rw [h, hx₁_fix] at hφz; linarith
    have hφ_sub : Icc (ξ + δ) z ⊆ Icc (ξ + δ) β :=
      Icc_subset_Icc le_rfl (le_trans hz_mem.2 hx₁_mem.1.2)
    obtain ⟨w, hw_mem, hφw⟩ :=
      intermediate_value_Icc' hz_mem.1 (hφ_cont.mono hφ_sub) ⟨le_of_lt hφz, le_of_lt hφ_left⟩
    linarith [csInf_le hS_bdd ⟨hφ_sub hw_mem, hφw⟩, hw_mem.2, hz_lt_x₁]
  exact ⟨x₀, x₁, hx₀_Icc.1, hx₀_lt_ξ, by linarith [hx₁_mem.1.1], hx₁_mem.1.2, hx₁_fix, rfl⟩

/-- Kesten's lemma on $[0, 1]$. -/
theorem kesten_lemma_unit {ξ d : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hξ : ξ ∈ Ioo 0 1) (hfix : f ξ = ξ) (hderiv : HasDerivAt f d ξ) (hd : d < -1) :
    ∃ x₀ x₁ : ℝ, 0 ≤ x₀ ∧ x₀ < ξ ∧ ξ < x₁ ∧ x₁ ≤ 1 ∧ f x₀ = x₁ ∧ f x₁ = x₀ :=
  kesten_lemma_Icc hf_cont hf_maps hξ hfix hderiv hd

/-! ### Parametric S-Shaped Analysis -/

/-- Parametric one-step boundary-law map $g(x) = \lambda \left(\frac{c + x}{2x}\right)^k$. -/
noncomputable def paramMap (k : ℕ) (lam c x : ℝ) : ℝ := lam * ((c + x) / (2 * x)) ^ k

/-- Unfolding lemma for `paramMap`. -/
theorem paramMap_def (k : ℕ) (lam c : ℝ) :
    paramMap k lam c = fun x : ℝ ↦ lam * ((c + x) / (2 * x)) ^ k := by rfl

/-- Evaluation of `paramMap`. -/
@[simp, grind =] theorem paramMap_apply (k : ℕ) (lam c x : ℝ) :
    paramMap k lam c x = lam * ((c + x) / (2 * x)) ^ k := by rfl

/-- Smooth extension of the two-step iterate $g(g(x))$ to $[0, \infty)$. -/
noncomputable def paramComp (k : ℕ) (lam c x : ℝ) : ℝ :=
  lam * (1 / 2 + c / (2 * lam) * (2 * x / (c + x)) ^ k) ^ k

/-- Unfolding lemma for `paramComp`. -/
theorem paramComp_def (k : ℕ) (lam c : ℝ) :
    paramComp k lam c =
      fun x : ℝ ↦ lam * (1 / 2 + c / (2 * lam) * (2 * x / (c + x)) ^ k) ^ k := by rfl

/-- Evaluation of `paramComp`. -/
@[simp, grind =] theorem paramComp_apply (k : ℕ) (lam c x : ℝ) :
    paramComp k lam c x = lam * (1 / 2 + c / (2 * lam) * (2 * x / (c + x)) ^ k) ^ k := by rfl

/-- Auxiliary inflection numerator $r(x)$ controlling the sign of $(g \circ g)''(x)$. -/
noncomputable def paramAux (k : ℕ) (lam c x : ℝ) : ℝ :=
  paramMap k lam c x * (((k : ℝ) - 1) * c - 2 * x) + (((k : ℝ) ^ 2 - 1) * c - 2 * x) * c

/-- Unfolding lemma for `paramAux`. -/
theorem paramAux_def (k : ℕ) (lam c : ℝ) :
    paramAux k lam c = fun x : ℝ ↦
      paramMap k lam c x * (((k : ℝ) - 1) * c - 2 * x) +
        (((k : ℝ) ^ 2 - 1) * c - 2 * x) * c := by rfl

/-- Evaluation of `paramAux`. -/
@[simp, grind =] theorem paramAux_apply (k : ℕ) (lam c x : ℝ) :
    paramAux k lam c x =
      paramMap k lam c x * (((k : ℝ) - 1) * c - 2 * x) +
        (((k : ℝ) ^ 2 - 1) * c - 2 * x) * c := by rfl

/-- Parametric critical threshold
$\lambda_{\mathrm{cr}}(k, c) = \frac{2^k c (k - 1)^{k + 1}}{k^k}$. -/
noncomputable def paramCrit (k : ℕ) (c : ℝ) : ℝ :=
  2 ^ k * c * ((k : ℝ) - 1) ^ (k + 1) / (k : ℝ) ^ k

/-- Unfolding lemma for `paramCrit`. -/
theorem paramCrit_def (k : ℕ) :
    paramCrit k = fun c : ℝ ↦ 2 ^ k * c * ((k : ℝ) - 1) ^ (k + 1) / (k : ℝ) ^ k := by rfl

/-- Evaluation of `paramCrit`. -/
@[simp, grind =] theorem paramCrit_apply (k : ℕ) (c : ℝ) :
    paramCrit k c = 2 ^ k * c * ((k : ℝ) - 1) ^ (k + 1) / (k : ℝ) ^ k := by rfl

/-- Positivity of `paramMap` on $(0, \infty)$ for $\lambda > 0$ and $c > 0$. -/
theorem paramMap_pos (k : ℕ) {lam c x : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hx : 0 < x) :
    0 < paramMap k lam c x := by rw [paramMap_apply]; positivity

/-- On $(0, \infty)$, `paramComp` agrees with the two-step iterate `paramMap ∘ paramMap`. -/
theorem paramComp_eq_comp_of_pos {k : ℕ} {lam c x : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hx : 0 < x) : paramComp k lam c x = paramMap k lam c (paramMap k lam c x) := by
  have hg_pos : 0 < paramMap k lam c x := paramMap_pos k hlam hc hx
  rw [paramComp_apply, paramMap_apply, paramMap_apply]
  have hcx : c + x ≠ 0 := by linarith
  have hpow : (2 * x / (c + x)) ^ k * ((c + x) / (2 * x)) ^ k = 1 := by
    rw [← mul_pow, show 2 * x / (c + x) * ((c + x) / (2 * x)) = 1 by field_simp, one_pow]
  have hgx_ne : lam * ((c + x) / (2 * x)) ^ k ≠ 0 := by
    rw [paramMap_apply] at hg_pos; exact ne_of_gt hg_pos
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  congr 1; congr 1; rw [eq_div_iff (mul_ne_zero two_ne_zero hgx_ne)]
  calc (1 / 2 + c / (2 * lam) * (2 * x / (c + x)) ^ k) * (2 * (lam * ((c + x) / (2 * x)) ^ k))
      = lam * ((c + x) / (2 * x)) ^ k +
          c * ((2 * x / (c + x)) ^ k * ((c + x) / (2 * x)) ^ k) := by field_simp
    _ = c + lam * ((c + x) / (2 * x)) ^ k := by rw [hpow]; ring

/-- Derivative of `paramMap` on $(0, \infty)$. -/
theorem hasDerivAt_paramMap {k : ℕ} (hk : 1 ≤ k) {lam c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (paramMap k lam c) (-(k : ℝ) * c / (x * (c + x)) * paramMap k lam c x) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu : HasDerivAt (fun y ↦ (c + y) / (2 * y)) (-c / (2 * x ^ 2)) x := by
    have h2 : HasDerivAt (fun y ↦ 2 * y) 2 x := by simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    exact (((hasDerivAt_id' x).const_add c).div h2 (by positivity)).congr_deriv
      (by field_simp; ring)
  rw [paramMap_apply, paramMap_def]
  refine ((hu.pow (m + 1)).const_mul lam).congr_deriv ?_
  rw [Nat.add_sub_cancel, pow_succ ((c + x) / (2 * x)) m]
  generalize ((c + x) / (2 * x)) ^ m = P
  have hx_ne : x ≠ 0 := ne_of_gt hx; have hcx : c + x ≠ 0 := by linarith
  field_simp

/-- Strict antitone property of `paramMap` on $(0, \infty)$ for $k \ge 1$. -/
theorem strictAntiOn_paramMap {k : ℕ} (hk : 1 ≤ k) {lam c : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) : StrictAntiOn (paramMap k lam c) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_paramMap hk hc hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]; intro x (hx : 0 < x); rw [(hasDerivAt_paramMap hk hc hx).deriv]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by nlinarith) (mul_pos hx (by linarith))) (paramMap_pos k hlam hc hx)

/-- Compact invariant interval $[\alpha, \beta]$ for `paramMap`. -/
theorem paramMap_mapsTo_Icc {k : ℕ} (hk : 1 ≤ k) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    let α := lam / 2 ^ k; let β := lam * (2 ^ (k - 1) * c / lam + 1 / 2) ^ k
    0 < α ∧ α < β ∧ paramMap k lam c α = β ∧
      MapsTo (paramMap k lam c) (Icc α β) (Icc α β) ∧ ∀ x > 0, α < paramMap k lam c x := by
  intro α β; have hα_pos : 0 < α := by dsimp [α]; positivity
  have hgt_α : ∀ x > 0, α < paramMap k lam c x := fun x hx ↦ by
    rw [paramMap_apply]
    have h1 : (1 : ℝ) / 2 < (c + x) / (2 * x) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc α = lam * (1 / 2) ^ k := by dsimp [α]; rw [one_div, inv_pow, div_eq_mul_inv]
      _ < lam * ((c + x) / (2 * x)) ^ k :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h1 (by norm_num) (by omega)) hlam
  have hgα_eq : paramMap k lam c α = β := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp [α, β]; rw [paramMap_apply]; congr 1; congr 1; rw [pow_succ]; field_simp
  refine ⟨hα_pos, hgα_eq ▸ hgt_α α hα_pos, hgα_eq, fun x hx ↦ ?_, hgt_α⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hα_pos hx.1
  refine ⟨le_of_lt (hgt_α x hx_pos), ?_⟩; rw [← hgα_eq]
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (strictAntiOn_paramMap hk hlam hc hα_pos hx_pos hlt)

/-- Unique positive fixed point of `paramMap`. -/
theorem existsUnique_fixedPoint_paramMap {k : ℕ} (hk : 1 ≤ k) {lam c : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) : ∃! x₀ : ℝ, 0 < x₀ ∧ paramMap k lam c x₀ = x₀ := by
  obtain ⟨hα_pos, hα_lt_β, _, hmaps, _⟩ := paramMap_mapsTo_Icc hk hlam hc
  let α : ℝ := lam / 2 ^ k; let β : ℝ := lam * (2 ^ (k - 1) * c / lam + 1 / 2) ^ k
  have hanti := strictAntiOn_paramMap hk hlam hc
  let ψ : ℝ → ℝ := fun x ↦ paramMap k lam c x - x
  have hψ_cont : ContinuousOn ψ (Icc α β) := fun x hx ↦
    ((hasDerivAt_paramMap hk hc (lt_of_lt_of_le hα_pos hx.1)).continuousAt.sub
      continuousAt_id).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (ψ β) (ψ α) :=
    ⟨by dsimp [ψ]; linarith [(hmaps ⟨le_of_lt hα_lt_β, le_rfl⟩).2],
      by dsimp [ψ]; linarith [(hmaps ⟨le_rfl, le_of_lt hα_lt_β⟩).1]⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' (le_of_lt hα_lt_β) hψ_cont h0_mem
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hα_pos hx₀_mem.1
  have hx₀_fix : paramMap k lam c x₀ = x₀ := sub_eq_zero.1 hx₀_eq
  refine ⟨x₀, ⟨hx₀_pos, hx₀_fix⟩, fun y ⟨hy_pos, hy_fix⟩ ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · linarith [hanti hy_pos hx₀_pos hlt]
  · rfl
  · linarith [hanti hx₀_pos hy_pos hgt]

private lemma contDiffOn_paramComp (k : ℕ) {lam c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ 2 (paramComp k lam c) (Ici 0) := by
  rw [paramComp_def]
  have hfrac : ContDiffOn ℝ 2 (fun x : ℝ ↦ 2 * x / (c + x)) (Ici 0) :=
    (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
      fun x hx ↦ ne_of_gt (by linarith [mem_Ici.1 hx])
  exact contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_const.mul (hfrac.pow k))).pow k)

private lemma hasDerivAt_paramComp {k : ℕ} (hk : 1 ≤ k) {lam c x : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (paramComp k lam c)
      ((k : ℝ) ^ 2 * c ^ 2 * paramComp k lam c x /
        (x * (c + x) * (c + paramMap k lam c x))) x := by
  have hg_pos : 0 < paramMap k lam c x := paramMap_pos k hlam hc hx
  have hcomp := (hasDerivAt_paramMap hk (lam := lam) hc hg_pos).comp x
    (hasDerivAt_paramMap hk (lam := lam) hc hx)
  have heq : paramComp k lam c =ᶠ[𝓝 x] fun y ↦ paramMap k lam c (paramMap k lam c y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using paramComp_eq_comp_of_pos hlam hc hy
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← paramComp_eq_comp_of_pos hlam hc hx]
  have hgx_ne : paramMap k lam c x ≠ 0 := ne_of_gt hg_pos
  have hcx : c + x ≠ 0 := by linarith
  have hcgx : c + paramMap k lam c x ≠ 0 := by linarith
  field_simp

private lemma hasDerivAt_deriv_paramComp {k : ℕ} (hk : 1 ≤ k) {lam c x : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (deriv (paramComp k lam c))
      ((k : ℝ) ^ 2 * c ^ 2 * paramComp k lam c x * paramAux k lam c x /
        (x ^ 2 * (c + x) ^ 2 * (c + paramMap k lam c x) ^ 2)) x := by
  let D : ℝ → ℝ := fun y ↦ (y * (c + y)) * (c + paramMap k lam c y)
  have hquad : HasDerivAt (fun y : ℝ ↦ y * (c + y)) (2 * x + c) x :=
    ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_add c)).congr_deriv (by ring)
  have hD : HasDerivAt D
      ((2 * x + c) * (c + paramMap k lam c x) - (k : ℝ) * c * paramMap k lam c x) x := by
    refine (hquad.mul ((hasDerivAt_paramMap hk (lam := lam) hc hx).const_add c)).congr_deriv ?_
    have hcx : c + x ≠ 0 := by linarith
    field_simp; ring
  have hg_pos := paramMap_pos k hlam hc hx
  have hquot := ((hasDerivAt_paramComp hk hlam hc hx).const_mul
    ((k : ℝ) ^ 2 * c ^ 2)).div hD (ne_of_gt (mul_pos (mul_pos hx (by linarith)) (by linarith)))
  have heq : deriv (paramComp k lam c) =ᶠ[𝓝 x]
      fun y ↦ (k : ℝ) ^ 2 * c ^ 2 * paramComp k lam c y / D y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_paramComp hk hlam hc hy).deriv
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp [D]; rw [paramAux_apply]
  have hcx : c + x ≠ 0 := by linarith
  have hcgx : c + paramMap k lam c x ≠ 0 := by linarith
  field_simp; ring

/-- Derivative of `paramAux` on $(0, \infty)$. -/
theorem hasDerivAt_paramAux {k : ℕ} (hk : 1 ≤ k) {lam c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (paramAux k lam c)
      (-paramMap k lam c x / (x ^ 2 + c * x) *
        (2 * x ^ 2 - 2 * ((k : ℝ) - 1) * c * x + (k : ℝ) * c ^ 2 * ((k : ℝ) - 1)) - 2 * c) x := by
  have hg := hasDerivAt_paramMap hk (lam := lam) hc hx
  have h2y : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hlin1 := (h2y.const_sub (((k : ℝ) - 1) * c)).congr_deriv (by ring : -(2 : ℝ) = -2)
  have hlin2 := ((h2y.const_sub (((k : ℝ) ^ 2 - 1) * c)).mul_const c).congr_deriv
    (by ring : -(2 : ℝ) * c = -2 * c)
  rw [paramAux_def]
  refine ((hg.mul hlin1).add hlin2).congr_deriv ?_
  have hcx : c + x ≠ 0 := by linarith
  rw [show x ^ 2 + c * x = x * (c + x) by ring]; field_simp; ring

/-- Strict antitone property of `paramAux` on $(0, \infty)$ for $k \ge 2$. -/
theorem strictAntiOn_paramAux {k : ℕ} (hk : 2 ≤ k) {lam c : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) : StrictAntiOn (paramAux k lam c) (Ioi 0) := by
  have hk1 : 1 ≤ k := by omega
  have hk_ge : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_paramAux hk1 hc hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]; intro x (hx : 0 < x); rw [(hasDerivAt_paramAux hk1 hc hx).deriv]
  have hg_pos := paramMap_pos k hlam hc hx
  have hquad_pos :
      0 < 2 * x ^ 2 - 2 * ((k : ℝ) - 1) * c * x + (k : ℝ) * c ^ 2 * ((k : ℝ) - 1) := by
    have hsq : 0 ≤ (2 * x - ((k : ℝ) - 1) * c) ^ 2 := sq_nonneg _
    have hrem : 0 < ((k : ℝ) - 1) * ((k : ℝ) + 1) * c ^ 2 :=
      mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hc)
    nlinarith
  have hneg : -paramMap k lam c x / (x ^ 2 + c * x) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hg_pos) (by positivity)
  linarith [mul_neg_of_neg_of_pos hneg hquad_pos]

/-- For $k \ge 2$, $\lambda > 0$, and $c > 0$, `paramComp k lam c` is $S$-shaped on
$[0, \infty)$. -/
theorem isSShaped_paramComp {k : ℕ} (hk : 2 ≤ k) {lam c : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) : IsSShaped (paramComp k lam c) := by
  have hk1 : 1 ≤ k := by omega
  have hk_ge : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hc2 := contDiffOn_paramComp k (lam := lam) hc
  have hmono_H : StrictMonoOn (paramComp k lam c) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc2.continuousOn ?_
    rw [interior_Ici]; intro x (hx : 0 < x); rw [(hasDerivAt_paramComp hk1 hlam hc hx).deriv]
    have hg_pos := paramMap_pos k hlam hc hx
    have hH_pos : 0 < paramComp k lam c x := by
      rw [paramComp_eq_comp_of_pos hlam hc hx]; exact paramMap_pos k hlam hc hg_pos
    have hk_pos : (0 : ℝ) < k := by linarith
    positivity
  have hH0_pos : 0 < paramComp k lam c 0 := by
    rw [show paramComp k lam c 0 = lam / 2 ^ k by rw [paramComp_apply, mul_zero, zero_div,
      zero_pow (by omega), mul_zero, add_zero, one_div, inv_pow, div_eq_mul_inv]]; positivity
  have hbdd : BddAbove (paramComp k lam c '' Ici 0) := by
    refine ⟨lam * (1 / 2 + c / (2 * lam) * 2 ^ k) ^ k, fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ ?_⟩
    have hx_nonneg : 0 ≤ x := mem_Ici.1 hx
    have hpow_le : (2 * x / (c + x)) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by linarith)).2 (by linarith)) k
    rw [paramComp_apply]; have hcoef : 0 ≤ c / (2 * lam) := by positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith) k) (le_of_lt hlam)
  let xlo : ℝ := ((k : ℝ) - 1) * c / 2; let xhi : ℝ := ((k : ℝ) ^ 2 - 1) * c / 2
  have hxlo_pos : 0 < xlo := div_pos (mul_pos (by linarith) hc) (by norm_num)
  have hxlo_lt_xhi : xlo < xhi :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by nlinarith) hc) (by norm_num)
  have hr_lo : 0 < paramAux k lam c xlo := by
    rw [show paramAux k lam c xlo = (k : ℝ) * ((k : ℝ) - 1) * c ^ 2 by
      rw [paramAux_apply]; dsimp [xlo]; ring]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hc)
  have hr_hi : paramAux k lam c xhi < 0 := by
    rw [show paramAux k lam c xhi = -paramMap k lam c xhi * ((k : ℝ) * ((k : ℝ) - 1) * c) by
      rw [paramAux_apply]; dsimp [xhi]; ring]
    have hg_hi := paramMap_pos k hlam hc (lt_trans hxlo_pos hxlo_lt_xhi)
    have hpos : 0 < (k : ℝ) * ((k : ℝ) - 1) * c := mul_pos (mul_pos (by linarith) (by linarith)) hc
    nlinarith
  have hr_anti := strictAntiOn_paramAux hk hlam hc
  obtain ⟨xtilde, hxt_mem, hxt_zero⟩ := intermediate_value_Icc' (le_of_lt hxlo_lt_xhi)
    (fun x hx ↦ (hasDerivAt_paramAux hk1 hc
      (lt_of_lt_of_le hxlo_pos hx.1)).continuousAt.continuousWithinAt)
    ⟨le_of_lt hr_hi, le_of_lt hr_lo⟩
  have hxt_pos : 0 < xtilde := lt_of_lt_of_le hxlo_pos hxt_mem.1
  have hderiv_cont : ContinuousOn (deriv (paramComp k lam c)) (Ioi 0) :=
    fun x hx ↦ (hasDerivAt_deriv_paramComp hk1 hlam hc hx).continuousAt.continuousWithinAt
  have hsign : ∀ x > 0, deriv (deriv (paramComp k lam c)) x =
      ((k : ℝ) ^ 2 * c ^ 2 * paramComp k lam c x /
        (x ^ 2 * (c + x) ^ 2 * (c + paramMap k lam c x) ^ 2)) * paramAux k lam c x ∧
      0 < (k : ℝ) ^ 2 * c ^ 2 * paramComp k lam c x /
        (x ^ 2 * (c + x) ^ 2 * (c + paramMap k lam c x) ^ 2) := fun x hx ↦ by
    have hg_pos := paramMap_pos k hlam hc hx
    have hH_pos : 0 < paramComp k lam c x := by
      rw [paramComp_eq_comp_of_pos hlam hc hx]; exact paramMap_pos k hlam hc hg_pos
    exact ⟨by rw [(hasDerivAt_deriv_paramComp hk1 hlam hc hx).deriv]; ring, by positivity⟩
  refine ⟨hc2, hmono_H, hH0_pos, hbdd, xtilde, hxt_pos, ?_, ?_, fun x hx ↦ ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioo 0 xtilde) (hderiv_cont.mono fun _ h ↦ h.1) ?_
    rw [interior_Ioo]; intro x hx; obtain ⟨heq, hpos⟩ := hsign x hx.1
    rw [heq]; exact mul_pos hpos (hxt_zero ▸ hr_anti hx.1 hxt_pos hx.2)
  · refine strictAntiOn_of_deriv_neg (convex_Ioi xtilde)
      (hderiv_cont.mono fun _ h ↦ lt_trans hxt_pos h) ?_
    rw [interior_Ioi]; intro x (hx : xtilde < x)
    obtain ⟨heq, hpos⟩ := hsign x (lt_trans hxt_pos hx)
    rw [heq]; exact mul_neg_of_pos_of_neg hpos (hxt_zero ▸ hr_anti hxt_pos (lt_trans hxt_pos hx) hx)
  · obtain ⟨heq, hpos⟩ := hsign x hx; rw [heq, mul_eq_zero, or_iff_right (ne_of_gt hpos)]
    refine ⟨fun hr0 ↦ ?_, fun h ↦ h ▸ hxt_zero⟩
    rcases lt_trichotomy x xtilde with hlt | rfl | hgt
    · exfalso; linarith [hr_anti hx hxt_pos hlt]
    · rfl
    · exfalso; linarith [hr_anti hxt_pos hx hgt]

private lemma paramMap_deriv_at_fixedPoint {k : ℕ} (hk : 1 ≤ k) {lam c x₀ : ℝ} (hc : 0 < c)
    (hx₀ : 0 < x₀) (hfix : paramMap k lam c x₀ = x₀) :
    deriv (paramMap k lam c) x₀ = -(k : ℝ) * c / (c + x₀) := by
  rw [(hasDerivAt_paramMap hk (lam := lam) hc hx₀).deriv, hfix]
  have hcx : c + x₀ ≠ 0 := by linarith
  field_simp

private lemma paramMap_deriv_lt_neg_one_iff {k : ℕ} (hk : 2 ≤ k) {lam c x₀ : ℝ}
    (hc : 0 < c) (hx₀ : 0 < x₀) (hfix : paramMap k lam c x₀ = x₀) :
    (deriv (paramMap k lam c) x₀ < -1 ↔ x₀ < ((k : ℝ) - 1) * c) ∧
      (x₀ < ((k : ℝ) - 1) * c ↔ lam < paramCrit k c) := by
  have hk1 : 1 ≤ k := by omega
  have hk_ge : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  refine ⟨?_, ?_⟩
  · rw [paramMap_deriv_at_fixedPoint hk1 hc hx₀ hfix, div_lt_iff₀ (by linarith)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let Ψ : ℝ → ℝ := fun x ↦ x * (2 * x / (c + x)) ^ k
  have hΨ_mono : StrictMonoOn Ψ (Ioi 0) := fun u (hu : 0 < u) v (hv : 0 < v) huv ↦ by
    have hfrac_lt : 2 * u / (c + u) < 2 * v / (c + v) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact mul_lt_mul'' huv (pow_lt_pow_left₀ hfrac_lt (by positivity) (by omega))
      (le_of_lt hu) (by positivity)
  have hΨ_x₀ : Ψ x₀ = lam := by
    dsimp [Ψ]; have hcx : c + x₀ ≠ 0 := by linarith
    have hpow : ((c + x₀) / (2 * x₀)) ^ k * (2 * x₀ / (c + x₀)) ^ k = 1 := by
      rw [← mul_pow, show (c + x₀) / (2 * x₀) * (2 * x₀ / (c + x₀)) = 1 by field_simp, one_pow]
    calc x₀ * (2 * x₀ / (c + x₀)) ^ k = paramMap k lam c x₀ * (2 * x₀ / (c + x₀)) ^ k := by
          rw [hfix]
      _ = lam * (((c + x₀) / (2 * x₀)) ^ k * (2 * x₀ / (c + x₀)) ^ k) := by
          rw [paramMap_apply]; ring
      _ = lam := by rw [hpow, mul_one]
  let xcrit : ℝ := ((k : ℝ) - 1) * c; have hxcrit_pos : 0 < xcrit := mul_pos (by linarith) hc
  have hΨ_crit : Ψ xcrit = paramCrit k c := by
    dsimp [Ψ, xcrit]; rw [paramCrit_apply]; have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hc_ne : c ≠ 0 := ne_of_gt hc
    rw [show 2 * (((k : ℝ) - 1) * c) / (c + ((k : ℝ) - 1) * c) = 2 * ((k : ℝ) - 1) / k by
      rw [show c + ((k : ℝ) - 1) * c = (k : ℝ) * c by ring]; field_simp,
      div_pow, mul_pow, pow_succ ((k : ℝ) - 1)]; field_simp
  rw [← hΨ_x₀, ← hΨ_crit]
  exact ⟨fun h ↦ hΨ_mono hx₀ hxcrit_pos h, fun h ↦ not_le.1 fun hge ↦
    not_lt_of_ge (hΨ_mono.monotoneOn hxcrit_pos hx₀ hge) h⟩

/-- Complete positive-solution classification of the symmetric two-cycle system
$a = g(b), b = g(a)$ for `paramMap k lam c` across the threshold `paramCrit k c`. -/
theorem paramSystem_classification {k : ℕ} (hk : 2 ≤ k) {lam c : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) :
    ∃ aStar : ℝ, (0 < aStar ∧ paramMap k lam c aStar = aStar ∧
      ∀ y : ℝ, 0 < y → paramMap k lam c y = y → y = aStar) ∧
      ((paramCrit k c ≤ lam → ∀ a b : ℝ,
          (0 < a ∧ 0 < b ∧ a = paramMap k lam c b ∧ b = paramMap k lam c a) ↔
            a = aStar ∧ b = aStar) ∧
        (lam < paramCrit k c → ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < aStar ∧ aStar < a₂ ∧
          a₁ = paramMap k lam c a₂ ∧ a₂ = paramMap k lam c a₁ ∧ ∀ a b : ℝ,
            (0 < a ∧ 0 < b ∧ a = paramMap k lam c b ∧ b = paramMap k lam c a) ↔
              (a = aStar ∧ b = aStar) ∨ (a = a₁ ∧ b = a₂) ∨ (a = a₂ ∧ b = a₁))) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨aStar, ⟨haStar_pos, haStar_fix⟩, haStar_uniq⟩ :=
    existsUnique_fixedPoint_paramMap hk1 hlam hc
  have hSS := isSShaped_paramComp hk hlam hc; have hanti := strictAntiOn_paramMap hk1 hlam hc
  have hcrit_iffs := paramMap_deriv_lt_neg_one_iff hk (lam := lam) hc haStar_pos haStar_fix
  have hH_fix_aStar : paramComp k lam c aStar = aStar := by
    rw [paramComp_eq_comp_of_pos hlam hc haStar_pos, haStar_fix, haStar_fix]
  refine ⟨aStar, ⟨haStar_pos, haStar_fix, fun y hy1 hy2 ↦ haStar_uniq y ⟨hy1, hy2⟩⟩, ?_, ?_⟩
  · intro hlam_ge a b
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ haStar_pos, h2 ▸ haStar_pos, by rw [h1, h2, haStar_fix],
      by rw [h1, h2, haStar_fix]⟩⟩
    rintro ⟨ha_pos, hb_pos, hab, hba⟩
    have hderiv_ge : -1 ≤ deriv (paramMap k lam c) aStar := by
      by_contra hlt; push Not at hlt; linarith [hcrit_iffs.2.1 (hcrit_iffs.1.1 hlt)]
    have hderiv_neg : deriv (paramMap k lam c) aStar < 0 := by
      rw [paramMap_deriv_at_fixedPoint hk1 hc haStar_pos haStar_fix]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
    have hH_deriv_le : deriv (paramComp k lam c) aStar ≤ 1 := by
      have hd_g := hasDerivAt_paramMap hk1 (lam := lam) hc haStar_pos
      have hd_at := hd_g.deriv ▸ hd_g
      have hd_comp := (haStar_fix ▸ hd_at).comp aStar hd_at
      have heq : paramComp k lam c =ᶠ[𝓝 aStar] fun y ↦ paramMap k lam c (paramMap k lam c y) := by
        filter_upwards [Ioi_mem_nhds haStar_pos] with y hy using paramComp_eq_comp_of_pos hlam hc hy
      rw [(hd_comp.congr_of_eventuallyEq heq).deriv, haStar_fix]; nlinarith
    have ha_fix_H : paramComp k lam c a = a := by
      rw [paramComp_eq_comp_of_pos hlam hc ha_pos, ← hba, ← hab]
    have hb_fix_H : paramComp k lam c b = b := by
      rw [paramComp_eq_comp_of_pos hlam hc hb_pos, ← hab, ← hba]
    have ha_eq : a = aStar := by
      rcases lt_trichotomy a aStar with hlt | rfl | hgt
      · exfalso
        have hb_gt : aStar < b := by rw [hba, ← haStar_fix]; exact hanti ha_pos haStar_pos hlt
        linarith [(hSS.one_lt_deriv_of_between_fixedPoints (le_of_lt ha_pos) hlt hb_gt
          ha_fix_H hH_fix_aStar hb_fix_H).1]
      · rfl
      · exfalso
        have hb_lt : b < aStar := by rw [hba, ← haStar_fix]; exact hanti haStar_pos ha_pos hgt
        linarith [(hSS.one_lt_deriv_of_between_fixedPoints (le_of_lt hb_pos) hb_lt hgt
          hb_fix_H hH_fix_aStar ha_fix_H).1]
    exact ⟨ha_eq, by rw [hba, ha_eq, haStar_fix]⟩
  · intro hlam_lt
    have hderiv_lt : deriv (paramMap k lam c) aStar < -1 :=
      hcrit_iffs.1.2 (hcrit_iffs.2.2 hlam_lt)
    obtain ⟨hα_pos, _, hgα_eq, hmaps, hgt_α⟩ := paramMap_mapsTo_Icc hk1 hlam hc
    let α : ℝ := lam / 2 ^ k; let β : ℝ := lam * (2 ^ (k - 1) * c / lam + 1 / 2) ^ k
    have haStar_gt_α : α < aStar := by rw [← haStar_fix]; exact hgt_α aStar haStar_pos
    have haStar_lt_β : aStar < β := by
      dsimp only [β]; rw [← hgα_eq, ← haStar_fix]; exact hanti hα_pos haStar_pos haStar_gt_α
    have hd_g := hasDerivAt_paramMap hk1 (lam := lam) hc haStar_pos
    obtain ⟨a₁, a₂, ha₁_ge, ha₁_lt, ha₂_gt, _, hg12, hg21⟩ := kesten_lemma_Icc
      (fun x hx ↦ (hasDerivAt_paramMap hk1 hc
        (lt_of_lt_of_le hα_pos hx.1)).continuousAt.continuousWithinAt)
      hmaps ⟨haStar_gt_α, haStar_lt_β⟩ haStar_fix (hd_g.deriv ▸ hd_g) hderiv_lt
    have ha₁_pos : 0 < a₁ := lt_of_lt_of_le hα_pos ha₁_ge
    have ha₂_pos : 0 < a₂ := lt_trans haStar_pos ha₂_gt
    refine ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, hg21.symm, hg12.symm, fun a b ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨ha_pos, _, hab, hba⟩
      let FixSet : Set ℝ := {x ∈ Ici (0 : ℝ) | paramComp k lam c x = x}
      have hcard_le : FixSet.encard ≤ 3 := hSS.card_fixedPoints_le_three
      have h1_mem : a₁ ∈ FixSet :=
        ⟨le_of_lt ha₁_pos, by rw [paramComp_eq_comp_of_pos hlam hc ha₁_pos, hg12, hg21]⟩
      have h0_mem : aStar ∈ FixSet := ⟨le_of_lt haStar_pos, hH_fix_aStar⟩
      have h2_mem : a₂ ∈ FixSet :=
        ⟨le_of_lt ha₂_pos, by rw [paramComp_eq_comp_of_pos hlam hc ha₂_pos, hg21, hg12]⟩
      have ha_mem : a ∈ FixSet :=
        ⟨le_of_lt ha_pos, by rw [paramComp_eq_comp_of_pos hlam hc ha_pos, ← hba, ← hab]⟩
      have ha_cases : a = aStar ∨ a = a₁ ∨ a = a₂ := by
        by_contra hne; push Not at hne; obtain ⟨hne0, hne1, hne2⟩ := hne
        let F4 : Finset ℝ := {a, a₁, aStar, a₂}
        have hF4_sub : (F4 : Set ℝ) ⊆ FixSet := fun x hx ↦ by
          simp only [F4, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hF4_card : F4.card = 4 := by
          simp [F4, hne0, hne1, hne2, ne_of_lt ha₁_lt, ne_of_lt (lt_trans ha₁_lt ha₂_gt),
            ne_of_lt ha₂_gt]
        have hle4 : (4 : ℕ∞) ≤ FixSet.encard := by
          calc (4 : ℕ∞) = (F4.card : ℕ∞) := by rw [hF4_card]; rfl
            _ = (F4 : Set ℝ).encard := (encard_coe_eq_coe_finsetCard F4).symm
            _ ≤ FixSet.encard := encard_le_encard hF4_sub
        exact absurd (le_trans hle4 hcard_le) (by decide)
      rcases ha_cases with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by rw [hba, haStar_fix]⟩
      · exact Or.inr (Or.inl ⟨rfl, by rw [hba, hg12]⟩)
      · exact Or.inr (Or.inr ⟨rfl, by rw [hba, hg21]⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨haStar_pos, haStar_pos, haStar_fix.symm, haStar_fix.symm⟩,
        ⟨ha₁_pos, ha₂_pos, hg21.symm, hg12.symm⟩, ⟨ha₂_pos, ha₁_pos, hg12.symm, hg21.symm⟩]

end Papers.arxiv_2307_03432
