module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhe Zhang, Jun Zheng, Guchuan Zhu,
   "Power Tracking Control of Heterogeneous Populations of TCLs with Partially Measured States",
   arXiv:2310.07906 (v1), https://arxiv.org/abs/2310.07906v1, DOI:
   https://doi.org/10.1109/ACCESS.2024.3392511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07906.Model

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Section 4.3 and Appendix: Non-negativeness of Solutions

Formalization of Theorem 4 (`\label{Prop-nonnegative}`, `TCL_arxiv.tex:655-662`) and its
Appendix barrier/contradiction proof (`TCL_arxiv.tex:834-1029`) for the coupled Fokker-Planck
TCL population IBVP in Zhang, Zheng, and Zhu (`arXiv:2310.07906v1`).

## Main declarations

* `Papers.arxiv_2310_07906.nonneg_f0`: Theorem 4(i), `f₀ x t ≥ 0` on `[xL, xOver t] × [0, ∞)`.
* `Papers.arxiv_2310_07906.nonneg_f1`: Theorem 4(ii), `f₁ x t ≥ 0` on `[xUnder t, xH] × [0, ∞)`.
* `Papers.arxiv_2310_07906.f0_xUnder_pos`: strict positivity `f₀ (xUnder t) t > 0` for `t > 0`.
* `Papers.arxiv_2310_07906.f1_xOver_pos`: strict positivity `f₁ (xOver t) t > 0` for `t > 0`.
* `Papers.arxiv_2310_07906.boundary_sum_pos`: Theorem 4(iii),
  `f₀ (xUnder t) t + f₁ (xOver t) t > 0` for `t > 0`.
* `Papers.arxiv_2310_07906.nonneg_and_boundary_sum_pos`,
  `Papers.arxiv_2310_07906.nonneg_and_boundary_sum_pos_of_fluxBCs`: bundled Theorem 4
  conjunction under derivative or probability-flux boundary conditions.

## Source correspondence

`TCL_arxiv.tex` (`arXiv:2310.07906v1`):
* Lines 655-662: Theorem 4(i)-(iii).
* Lines 834-1029 (`Appendix: Proof of Theorem~5`, typo for Theorem 4): normalized `[0, 1]`
  domain transformation, exponential barrier `φ(y) * exp (γ * t)`, negative-minimum
  contradiction across interior, Robin, and interface cases, and strict boundary positivity.
-/

public section

open Filter Topology

namespace Papers.arxiv_2310_07906

/-! ### 1. Calculus and barrier helpers -/

section Helpers

private lemma isOpen_stripOpen {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0)) :
    IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ a q.2 < q.1 ∧ q.1 < b q.2} := by
  rw [isOpen_iff_mem_nhds]; intro q hq
  have hq2 : Set.Ici (0 : ℝ) ∈ 𝓝 q.2 := Ici_mem_nhds hq.1
  filter_upwards [continuousAt_const.eventually_lt continuousAt_snd hq.1,
    ((ha.continuousAt hq2).comp continuousAt_snd).eventually_lt continuousAt_fst hq.2.1,
    continuousAt_fst.eventually_lt ((hb.continuousAt hq2).comp continuousAt_snd) hq.2.2]
    with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩

private lemma hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (h : HasDerivWithinAt f f' (Set.Icc a b) a) : HasDerivWithinAt f f' (Set.Ici a) a :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsGE hab) Set.Ico_subset_Icc_self)

private lemma hasDerivWithinAt_Iic_of_Icc {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (h : HasDerivWithinAt f f' (Set.Icc a b) b) : HasDerivWithinAt f f' (Set.Iic b) b :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ioc_mem_nhdsLE hab) Set.Ioc_subset_Icc_self)

private lemma hasDerivAt_exp_quad (m y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (m * (x - 1 / 2) ^ 2))
      ((2 * m * (y - 1 / 2)) * Real.exp (m * (y - 1 / 2) ^ 2)) y := by
  have hsq : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 2) (2 * (y - 1 / 2)) y := by
    convert ((hasDerivAt_id' y).sub_const (1 / 2)).pow 2 using 1; ring
  convert (hsq.const_mul m).exp using 1; ring

private lemma hasDerivAt_inv_exp_quad (m c y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c / Real.exp (m * (x - 1 / 2) ^ 2))
      (c * (-2 * m * (y - 1 / 2)) / Real.exp (m * (y - 1 / 2) ^ 2)) y := by
  have h := ((hasDerivAt_exp_quad m y).inv (Real.exp_pos _).ne').const_mul c
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [div_eq_mul_inv]
  · field_simp [(Real.exp_pos (m * (y - 1 / 2) ^ 2)).ne']

private lemma hasDerivAt_deriv_exp_quad (m y : ℝ) :
    HasDerivAt (deriv (fun x : ℝ ↦ Real.exp (m * (x - 1 / 2) ^ 2)))
      ((2 * m + (2 * m * (y - 1 / 2)) ^ 2) * Real.exp (m * (y - 1 / 2) ^ 2)) y := by
  let ψ : ℝ → ℝ := fun x ↦ 2 * m * (x - 1 / 2)
  let φ : ℝ → ℝ := fun x ↦ Real.exp (m * (x - 1 / 2) ^ 2)
  have hψ : HasDerivAt ψ (2 * m) y := by
    convert ((hasDerivAt_id' y).sub_const (1 / 2)).const_mul (2 * m) using 1; ring
  have hmul : HasDerivAt (fun x ↦ ψ x * φ x) ((2 * m + (ψ y) ^ 2) * φ y) y := by
    convert hψ.fun_mul (hasDerivAt_exp_quad m y) using 1; ring
  rwa [show deriv φ = fun x ↦ ψ x * φ x from funext fun x ↦ (hasDerivAt_exp_quad m x).deriv]

private lemma contDiff_exp_quad (m : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ Real.exp (m * (x - 1 / 2) ^ 2)) :=
  (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).exp

private lemma affine_hasDerivAt_t {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hf : IsStripClassical a b f) {c₀ y τ : ℝ} {s : ℝ → ℝ} {u_s : ℝ}
    (hτ : 0 < τ) (hax : a τ < c₀ + y * s τ) (hxb : c₀ + y * s τ < b τ)
    (hs : HasDerivAt s u_s τ) :
    HasDerivAt (fun t ↦ f (c₀ + y * s t) t)
      ((y * u_s) * deriv (fun ξ ↦ f ξ τ) (c₀ + y * s τ) +
        deriv (fun t ↦ f (c₀ + y * s τ) t) τ) τ := by
  let x := c₀ + y * s τ
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (x, τ) :=
    (hf.contDiffOn_open.contDiffAt
      ((isOpen_stripOpen ha hb).mem_nhds ⟨hτ, hax, hxb⟩)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun t ↦ f (c₀ + y * s t) t)
      (fderiv ℝ (Function.uncurry f) (x, τ) (y * u_s, 1)) τ :=
    hdiff.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (c₀ + y * s t, t)) τ
      (((hs.const_mul y).const_add c₀).prodMk (hasDerivAt_id' τ))
  have hfx : fderiv ℝ (Function.uncurry f) (x, τ) (1, 0) = deriv (fun ξ ↦ f ξ τ) x :=
    (hdiff.hasFDerivAt.comp_hasDerivAt (f := fun ξ ↦ (ξ, τ)) x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x τ))).deriv.symm
  have hft : fderiv ℝ (Function.uncurry f) (x, τ) (0, 1) = deriv (fun t ↦ f x t) τ :=
    (hdiff.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (x, t)) τ
      ((hasDerivAt_const τ x).prodMk (hasDerivAt_id' τ))).deriv.symm
  have hdec : ((y * u_s : ℝ), (1 : ℝ)) = (y * u_s) • (1, 0) + (1 : ℝ) • (0, 1) := by ext <;> simp
  rwa [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, hfx, hft] at hcomp

private lemma affine_contDiffAt_y {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsStripClassical a b f) {c₀ y τ s₀ : ℝ}
    (hτ : 0 < τ) (hax : a τ < c₀ + y * s₀) (hxb : c₀ + y * s₀ < b τ) :
    ContDiffAt ℝ 2 (fun η ↦ f (c₀ + η * s₀) τ) y :=
  (hf.contDiffAt_x hτ hax hxb).comp y
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffAt

private lemma affine_deriv_y {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsStripClassical a b f) {c₀ y τ s₀ : ℝ}
    (hτ : 0 < τ) (hax : a τ < c₀ + y * s₀) (hxb : c₀ + y * s₀ < b τ) :
    deriv (fun η ↦ f (c₀ + η * s₀) τ) y = s₀ * deriv (fun ξ ↦ f ξ τ) (c₀ + y * s₀) := by
  have hf_diff : DifferentiableAt ℝ (fun ξ ↦ f ξ τ) (c₀ + y * s₀) :=
    (hf.contDiffAt_x hτ hax hxb).differentiableAt (by norm_num)
  have haff : HasDerivAt (fun η : ℝ ↦ c₀ + η * s₀) s₀ y := by
    simpa using ((hasDerivAt_id' y).mul_const s₀).const_add c₀
  have hcomp : HasDerivAt (fun η ↦ f (c₀ + η * s₀) τ)
      (deriv (fun ξ ↦ f ξ τ) (c₀ + y * s₀) * s₀) y := by
    simpa [Function.comp_def] using hf_diff.hasDerivAt.comp y haff
  rw [hcomp.deriv, mul_comm]

private lemma affine_deriv_deriv_y {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsStripClassical a b f) {c₀ y τ s₀ : ℝ}
    (hτ : 0 < τ) (hax : a τ < c₀ + y * s₀) (hxb : c₀ + y * s₀ < b τ) :
    deriv (fun η ↦ deriv (fun ζ ↦ f (c₀ + ζ * s₀) τ) η) y =
      s₀ ^ 2 * deriv (fun ξ ↦ deriv (fun ζ ↦ f ζ τ) ξ) (c₀ + y * s₀) := by
  have hcont : ContinuousAt (fun η : ℝ ↦ c₀ + η * s₀) y := by fun_prop
  have hev : (fun η ↦ deriv (fun ζ ↦ f (c₀ + ζ * s₀) τ) η) =ᶠ[𝓝 y]
      fun η ↦ s₀ * deriv (fun ξ ↦ f ξ τ) (c₀ + η * s₀) := by
    filter_upwards [hcont.eventually_mem (Ioo_mem_nhds hax hxb)] with η hη
    exact affine_deriv_y hf hτ hη.1 hη.2
  have hf'_diff : DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ f ζ τ) ξ) (c₀ + y * s₀) :=
    ((hf.contDiffAt_x hτ hax hxb).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have haff : HasDerivAt (fun η : ℝ ↦ c₀ + η * s₀) s₀ y := by
    simpa using ((hasDerivAt_id' y).mul_const s₀).const_add c₀
  have hcomp : HasDerivAt (fun η ↦ s₀ * deriv (fun ξ ↦ f ξ τ) (c₀ + η * s₀))
      (s₀ * (deriv (fun ξ ↦ deriv (fun ζ ↦ f ζ τ) ξ) (c₀ + y * s₀) * s₀)) y := by
    simpa [Function.comp_def] using (hf'_diff.hasDerivAt.comp y haff).const_mul s₀
  rw [(hcomp.congr_of_eventuallyEq hev).deriv]; ring

private lemma affine_pde_eq {p : TCLParams} {a b s : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    (hf : IsStripClassical a b f) (α : ℝ → ℝ → ℝ) (src_val : ℝ) {c₀ y τ u_s : ℝ}
    (hτ : 0 < τ) (hax : a τ < c₀ + y * s τ) (hxb : c₀ + y * s τ < b τ)
    (hs_ne : s τ ≠ 0) (hs_deriv : HasDerivAt s u_s τ)
    (hpde : deriv (fun t ↦ f (c₀ + y * s τ) t) τ =
      (p.σ ^ 2 / 2) * deriv (fun ξ ↦ deriv (fun ζ ↦ f ζ τ) ξ) (c₀ + y * s τ) -
        (α (c₀ + y * s τ) τ - u_s) * deriv (fun ξ ↦ f ξ τ) (c₀ + y * s τ) +
        (1 / (p.C * p.R)) * f (c₀ + y * s τ) τ + src_val) :
    DifferentiableAt ℝ (fun t ↦ f (c₀ + y * s t) t) τ ∧
    ContDiffAt ℝ 2 (fun ξ ↦ f (c₀ + ξ * s τ) τ) y ∧
    deriv (fun t ↦ f (c₀ + y * s t) t) τ -
      ((p.σ ^ 2 / 2) / s τ ^ 2) * deriv (fun ξ ↦ deriv (fun ζ ↦ f (c₀ + ζ * s τ) τ) ξ) y +
      ((α (c₀ + y * s τ) τ - (1 + y) * u_s) / s τ) * deriv (fun ξ ↦ f (c₀ + ξ * s τ) τ) y +
      (-(1 / (p.C * p.R))) * f (c₀ + y * s τ) τ - src_val = 0 := by
  have ht_d := affine_hasDerivAt_t ha hb hf hτ hax hxb hs_deriv
  refine ⟨ht_d.differentiableAt, affine_contDiffAt_y hf hτ hax hxb, ?_⟩
  rw [ht_d.deriv, affine_deriv_y hf hτ hax hxb, affine_deriv_deriv_y hf hτ hax hxb, hpde]
  field_simp [hs_ne]; ring

private lemma affine_hasDerivWithinAt {f : ℝ → ℝ → ℝ} {a b x_pt τ sl : ℝ}
    (c₀ y₀ y₁ y₂ s₀ : ℝ) (hslope : HasDerivWithinAt (fun x ↦ f x τ) sl (Set.Icc a b) x_pt)
    (hx_eq : c₀ + y₀ * s₀ = x_pt)
    (hmaps : Set.MapsTo (fun y ↦ c₀ + y * s₀) (Set.Icc y₁ y₂) (Set.Icc a b)) :
    HasDerivWithinAt (fun y ↦ f (c₀ + y * s₀) τ) (sl * s₀) (Set.Icc y₁ y₂) y₀ := by
  have haff : HasDerivWithinAt (fun y ↦ c₀ + y * s₀) s₀ (Set.Icc y₁ y₂) y₀ := by
    convert ((((hasDerivAt_id' y₀).mul_const s₀).const_add c₀).hasDerivWithinAt) using 1; ring
  exact hslope.comp_of_eq y₀ haff hmaps hx_eq.symm

private lemma affine_glue_continuousOn {f : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ → ℝ} {T c₀ : ℝ}
    {s z : ℝ → ℝ} (hf1 : IsStripClassical a₁ b₁ f) (hf2 : IsStripClassical a₂ b₂ f)
    (hs_cont : ContinuousOn s (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hmap1 : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 T, q.1 ≤ z q.2 →
      a₁ q.2 ≤ c₀ + q.1 * s q.2 ∧ c₀ + q.1 * s q.2 ≤ b₁ q.2)
    (hmap2 : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 T, z q.2 ≤ q.1 →
      a₂ q.2 ≤ c₀ + q.1 * s q.2 ∧ c₀ + q.1 * s q.2 ≤ b₂ q.2) :
    ContinuousOn (Function.uncurry fun y τ ↦ f (c₀ + y * s τ) τ)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 T) := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 T
  have hS_closed : IsClosed S := isClosed_Icc.prod isClosed_Icc
  have hx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ c₀ + q.1 * s q.2) S := continuousOn_const.add
    (continuous_fst.continuousOn.mul
      (hs_cont.comp continuous_snd.continuousOn fun (q : ℝ × ℝ) (hq : q ∈ S) ↦ hq.2))
  have hz_S : ContinuousOn (fun q : ℝ × ℝ ↦ z q.2) S :=
    hz_cont.comp continuous_snd.continuousOn fun (q : ℝ × ℝ) (hq : q ∈ S) ↦ hq.2
  let K₁ : Set (ℝ × ℝ) := {q ∈ S | q.1 ≤ z q.2}; let K₂ : Set (ℝ × ℝ) := {q ∈ S | z q.2 ≤ q.1}
  have hK₁_closed : IsClosed K₁ := by
    convert (hz_S.sub continuous_fst.continuousOn).preimage_isClosed_of_isClosed hS_closed
      (isClosed_Ici (a := (0 : ℝ))) using 1; ext q; simp [K₁, sub_nonneg]
  have hK₂_closed : IsClosed K₂ := by
    convert (continuous_fst.continuousOn.sub hz_S).preimage_isClosed_of_isClosed hS_closed
      (isClosed_Ici (a := (0 : ℝ))) using 1; ext q; simp [K₂, sub_nonneg]
  have hcont_K₁ : ContinuousOn (Function.uncurry fun y τ ↦ f (c₀ + y * s τ) τ) K₁ :=
    hf1.continuousOn_slab.comp
      ((hx_cont.mono (fun (q : ℝ × ℝ) (hq : q ∈ K₁) ↦ hq.1)).prodMk continuous_snd.continuousOn)
      fun q hq ↦ ⟨hq.1.2.1, (hmap1 q hq.1 hq.2).1, (hmap1 q hq.1 hq.2).2⟩
  have hcont_K₂ : ContinuousOn (Function.uncurry fun y τ ↦ f (c₀ + y * s τ) τ) K₂ :=
    hf2.continuousOn_slab.comp
      ((hx_cont.mono (fun (q : ℝ × ℝ) (hq : q ∈ K₂) ↦ hq.1)).prodMk continuous_snd.continuousOn)
      fun q hq ↦ ⟨hq.1.2.1, (hmap2 q hq.1 hq.2).1, (hmap2 q hq.1 hq.2).2⟩
  have hunion : K₁ ∪ K₂ = S := by
    ext q; exact ⟨fun hq ↦ hq.elim (·.1) (·.1),
      fun hq ↦ (le_total q.1 (z q.2)).elim (fun h ↦ .inl ⟨hq, h⟩) (fun h ↦ .inr ⟨hq, h⟩)⟩
  rw [show (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 T) = K₁ ∪ K₂ from hunion.symm]
  exact hcont_K₁.union_of_isClosed hcont_K₂ hK₁_closed hK₂_closed

private lemma barrier_interior_contradiction {m γ δ T y₀ t₀ : ℝ}
    {tildeF b r : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T) (hy₀_pos : 0 < y₀) (hy₀_lt_one : y₀ < 1)
    (ha_pos : 0 < a t₀)
    (hC_ge : 0 < γ + (-a t₀ * (2 * m + (2 * m * (y₀ - 1 / 2)) ^ 2) +
      b y₀ t₀ * (2 * m * (y₀ - 1 / 2)) + r y₀ t₀) - δ)
    (ht_diff : DifferentiableAt ℝ (fun τ ↦ tildeF y₀ τ) t₀)
    (hcd_x : ContDiffAt ℝ 2 (fun ξ ↦ tildeF ξ t₀) y₀)
    (hmin : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.exp (-γ * t₀) * tildeF y₀ t₀ / Real.exp (m * (y₀ - 1 / 2) ^ 2) ≤
        Real.exp (-γ * t) * tildeF y t / Real.exp (m * (y - 1 / 2) ^ 2))
    (hhat_neg : Real.exp (-γ * t₀) * tildeF y₀ t₀ / Real.exp (m * (y₀ - 1 / 2) ^ 2) < 0)
    (hineq : 0 ≤ deriv (fun τ ↦ tildeF y₀ τ) t₀ -
      a t₀ * deriv (fun ξ ↦ deriv (fun ζ ↦ tildeF ζ t₀) ξ) y₀ +
      b y₀ t₀ * deriv (fun ξ ↦ tildeF ξ t₀) y₀ + (r y₀ t₀ - δ) * tildeF y₀ t₀) : False := by
  let φ : ℝ → ℝ := fun y ↦ Real.exp (m * (y - 1 / 2) ^ 2)
  let hatF : ℝ → ℝ → ℝ := fun y t ↦ Real.exp (-γ * t) * tildeF y t / φ y
  have hφ_pos : ∀ y : ℝ, 0 < φ y := fun y ↦ Real.exp_pos _
  have hmin_t : IsLocalMinOn (fun τ ↦ hatF y₀ τ) (Set.Iic t₀) t₀ := by
    filter_upwards [Ioc_mem_nhdsLE ht₀_pos] with τ hτ
    exact hmin y₀ ⟨hy₀_pos.le, hy₀_lt_one.le⟩ τ ⟨hτ.1.le, hτ.2.trans ht₀_le⟩
  have hhat_t_deriv : HasDerivAt (fun τ ↦ hatF y₀ τ)
      ((Real.exp (-γ * t₀) / φ y₀) * (deriv (fun τ ↦ tildeF y₀ τ) t₀ - γ * tildeF y₀ t₀))
      t₀ := by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-γ * τ) / φ y₀)
        (-γ * Real.exp (-γ * t₀) / φ y₀) t₀ := by
      convert (((hasDerivAt_id' t₀).const_mul (-γ)).exp).div_const (φ y₀) using 1; ring
    convert hexp.fun_mul ht_diff.hasDerivAt using 1
    · funext τ; dsimp [hatF]; ring
    · ring
  have hhat_t_nonpos : deriv (fun τ ↦ hatF y₀ τ) t₀ ≤ 0 :=
    hhat_t_deriv.deriv ▸ hmin_t.hasDerivWithinAt_Iic_nonpos hhat_t_deriv.hasDerivWithinAt
  have hmin_loc_y : IsLocalMin (fun y ↦ hatF y t₀) y₀ := by
    filter_upwards [Ioo_mem_nhds hy₀_pos hy₀_lt_one] with y hy
    exact hmin y ⟨hy.1.le, hy.2.le⟩ t₀ ⟨ht₀_pos.le, ht₀_le⟩
  have hhat_y_cd : ContDiffAt ℝ 2 (fun y ↦ hatF y t₀) y₀ :=
    (contDiffAt_const.mul hcd_x).div (contDiff_exp_quad m).contDiffAt (hφ_pos y₀).ne'
  have hhat_y_zero : deriv (fun y ↦ hatF y t₀) y₀ = 0 := hmin_loc_y.deriv_eq_zero
  have hhat_yy_nonneg : 0 ≤ deriv (fun y ↦ deriv (fun z ↦ hatF z t₀) y) y₀ :=
    TauCeti.deriv_deriv_nonneg_of_isLocalMin hhat_y_cd.continuousAt hmin_loc_y
  have htilde_t_eq : deriv (fun τ ↦ tildeF y₀ τ) t₀ =
      φ y₀ * Real.exp (γ * t₀) * (deriv (fun τ ↦ hatF y₀ τ) t₀ + γ * hatF y₀ t₀) := by
    rw [hhat_t_deriv.deriv]; simp only [hatF]
    field_simp [(hφ_pos y₀).ne', (Real.exp_pos (-γ * t₀)).ne']; rw [← Real.exp_add]; simp
  have hev_hat_diff : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ (fun z ↦ hatF z t₀) y :=
    (hhat_y_cd.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev_tilde_deriv : (fun y ↦ deriv (fun z ↦ tildeF z t₀) y) =ᶠ[𝓝 y₀]
      fun y ↦ Real.exp (γ * t₀) *
        (deriv φ y * hatF y t₀ + φ y * deriv (fun z ↦ hatF z t₀) y) := by
    filter_upwards [hev_hat_diff] with y hy
    have hprod : HasDerivAt (fun z ↦ tildeF z t₀)
        (Real.exp (γ * t₀) * (deriv φ y * hatF y t₀ + φ y * deriv (fun z ↦ hatF z t₀) y)) y := by
      convert ((hasDerivAt_exp_quad m y).fun_mul hy.hasDerivAt).const_mul (Real.exp (γ * t₀))
        using 1
      · funext z; dsimp [φ, hatF]; field_simp [(Real.exp_pos (m * (z - 1 / 2) ^ 2)).ne']
        rw [mul_assoc, ← Real.exp_add]; simp
      · rw [(hasDerivAt_exp_quad m y).deriv]
    exact hprod.deriv
  have htilde_y_eq : deriv (fun ξ ↦ tildeF ξ t₀) y₀ =
      Real.exp (γ * t₀) * (2 * m * (y₀ - 1 / 2) * φ y₀ * hatF y₀ t₀) := by
    rw [hev_tilde_deriv.eq_of_nhds, hhat_y_zero, mul_zero, add_zero]
    rw [(hasDerivAt_exp_quad m y₀).deriv]
  have htilde_yy_eq : deriv (fun ξ ↦ deriv (fun ζ ↦ tildeF ζ t₀) ξ) y₀ =
      Real.exp (γ * t₀) * ((2 * m + (2 * m * (y₀ - 1 / 2)) ^ 2) * φ y₀ * hatF y₀ t₀ +
        φ y₀ * deriv (fun y ↦ deriv (fun z ↦ hatF z t₀) y) y₀) := by
    have hhat_diff0 := hhat_y_cd.differentiableAt (by norm_num)
    have hhat'_diff0 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ hatF z t₀) y) y₀ :=
      (hhat_y_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hφ_d : deriv φ y₀ = 2 * m * (y₀ - 1 / 2) * φ y₀ := (hasDerivAt_exp_quad m y₀).deriv
    have hφ_dd : deriv (deriv φ) y₀ = (2 * m + (2 * m * (y₀ - 1 / 2)) ^ 2) * φ y₀ :=
      (hasDerivAt_deriv_exp_quad m y₀).deriv
    have hterm1 : HasDerivAt (fun y ↦ deriv φ y * hatF y t₀)
        (deriv (deriv φ) y₀ * hatF y₀ t₀ + deriv φ y₀ * deriv (fun z ↦ hatF z t₀) y₀) y₀ :=
      (by rw [hφ_dd]; exact hasDerivAt_deriv_exp_quad m y₀ :
        HasDerivAt (deriv φ) (deriv (deriv φ) y₀) y₀).fun_mul hhat_diff0.hasDerivAt
    have hterm2 : HasDerivAt (fun y ↦ φ y * deriv (fun z ↦ hatF z t₀) y)
        (deriv φ y₀ * deriv (fun z ↦ hatF z t₀) y₀ +
          φ y₀ * deriv (fun y ↦ deriv (fun z ↦ hatF z t₀) y) y₀) y₀ :=
      (by rw [hφ_d]; exact hasDerivAt_exp_quad m y₀ :
        HasDerivAt φ (deriv φ y₀) y₀).fun_mul hhat'_diff0.hasDerivAt
    rw [((hterm1.fun_add hterm2).const_mul (Real.exp (γ * t₀))).congr_of_eventuallyEq
      hev_tilde_deriv |>.deriv, hφ_dd, hφ_d, hhat_y_zero]; ring
  have htilde_val : tildeF y₀ t₀ = Real.exp (γ * t₀) * φ y₀ * hatF y₀ t₀ := by
    simp only [hatF]; field_simp [(hφ_pos y₀).ne']; rw [mul_assoc, ← Real.exp_add]; simp
  let C_eff := γ + (-a t₀ * (2 * m + (2 * m * (y₀ - 1 / 2)) ^ 2) +
    b y₀ t₀ * (2 * m * (y₀ - 1 / 2)) + r y₀ t₀) - δ
  have h_id : deriv (fun τ ↦ tildeF y₀ τ) t₀ -
      a t₀ * deriv (fun ξ ↦ deriv (fun ζ ↦ tildeF ζ t₀) ξ) y₀ +
      b y₀ t₀ * deriv (fun ξ ↦ tildeF ξ t₀) y₀ + (r y₀ t₀ - δ) * tildeF y₀ t₀ =
      Real.exp (γ * t₀) * φ y₀ * (deriv (fun τ ↦ hatF y₀ τ) t₀ -
        a t₀ * deriv (fun y ↦ deriv (fun z ↦ hatF z t₀) y) y₀ + C_eff * hatF y₀ t₀) := by
    rw [htilde_t_eq, htilde_y_eq, htilde_yy_eq, htilde_val]; dsimp [C_eff]; ring
  have hinner := nonneg_of_mul_nonneg_right (h_id ▸ hineq) (mul_pos (Real.exp_pos _) (hφ_pos y₀))
  linarith [mul_nonneg ha_pos.le hhat_yy_nonneg,
    show C_eff * hatF y₀ t₀ < 0 from mul_neg_of_pos_of_neg hC_ge hhat_neg]

private lemma unitSlab_barrier_nonneg {T c_rob : ℝ} (hT : 0 < T) (hc_rob : 0 < c_rob)
    {tildeF b r src : ℝ → ℝ → ℝ} {z a κ : ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry tildeF) (Set.Icc 0 1 ×ˢ Set.Icc 0 T))
    (hinit : ∀ y ∈ Set.Icc 0 1, 0 ≤ tildeF y 0)
    (hright : ∀ t ∈ Set.Ioc 0 T, tildeF 1 t = 0)
    (hz_bounds : ∀ t ∈ Set.Icc 0 T, 0 < z t ∧ z t < 1)
    (ha_cont : ContinuousOn a (Set.Icc 0 T)) (ha_pos : ∀ t ∈ Set.Icc 0 T, 0 < a t)
    (hb_cont : ContinuousOn (Function.uncurry b) (Set.Icc 0 1 ×ˢ Set.Icc 0 T))
    (hr_cont : ContinuousOn (Function.uncurry r) (Set.Icc 0 1 ×ˢ Set.Icc 0 T))
    (hκ_cont : ContinuousOn κ (Set.Icc 0 T))
    (hpde_left : ∀ ⦃y t : ℝ⦄, t ∈ Set.Ioc 0 T → y ∈ Set.Ioo 0 (z t) →
      DifferentiableAt ℝ (fun τ ↦ tildeF y τ) t ∧ ContDiffAt ℝ 2 (fun ξ ↦ tildeF ξ t) y ∧
      deriv (fun τ ↦ tildeF y τ) t -
        a t * deriv (fun ξ ↦ deriv (fun ζ ↦ tildeF ζ t) ξ) y +
        b y t * deriv (fun ξ ↦ tildeF ξ t) y + r y t * tildeF y t = 0)
    (hpde_right : ∀ ⦃y t : ℝ⦄, t ∈ Set.Ioc 0 T → y ∈ Set.Ioo (z t) 1 →
      DifferentiableAt ℝ (fun τ ↦ tildeF y τ) t ∧ ContDiffAt ℝ 2 (fun ξ ↦ tildeF ξ t) y ∧
      deriv (fun τ ↦ tildeF y τ) t -
        a t * deriv (fun ξ ↦ deriv (fun ζ ↦ tildeF ζ t) ξ) y +
        b y t * deriv (fun ξ ↦ tildeF ξ t) y + r y t * tildeF y t + src y t = 0 ∧
      (tildeF y t < 0 → src y t ≤ -tildeF y t))
    (hbc_robin : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc 0 T →
      ∃ s₀ : ℝ, HasDerivWithinAt (fun y ↦ tildeF y t) s₀ (Set.Icc 0 (z t)) 0 ∧
        c_rob * s₀ = κ t * tildeF 0 t)
    (hbc_jump : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc 0 T →
      ∃ sL sR : ℝ, HasDerivWithinAt (fun y ↦ tildeF y t) sL (Set.Icc 0 (z t)) (z t) ∧
        HasDerivWithinAt (fun y ↦ tildeF y t) sR (Set.Icc (z t) 1) (z t) ∧ sR < sL) :
    ∀ y ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T, 0 ≤ tildeF y t := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 T
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := (Set.nonempty_Icc.mpr zero_le_one).prod (Set.nonempty_Icc.mpr hT.le)
  obtain ⟨t_κ, _, ht_κ⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le) hκ_cont
  let m : ℝ := max 1 ((1 - κ t_κ) / c_rob)
  have hk_ge_one : ∀ t ∈ Set.Icc 0 T, 1 ≤ c_rob * m + κ t := fun t ht ↦ by
    have hmul : 1 - κ t_κ ≤ c_rob * m := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 ((1 - κ t_κ) / c_rob)) hc_rob.le
      rwa [mul_div_cancel₀ _ hc_rob.ne'] at this
    have hle : κ t_κ ≤ κ t := ht_κ ht; linarith
  let φ : ℝ → ℝ := fun y ↦ Real.exp (m * (y - 1 / 2) ^ 2)
  have hφ_pos : ∀ y : ℝ, 0 < φ y := fun y ↦ Real.exp_pos _
  let C_base : ℝ → ℝ → ℝ := fun y t ↦
    -a t * (2 * m + (2 * m * (y - 1 / 2)) ^ 2) + b y t * (2 * m * (y - 1 / 2)) + r y t
  have hC_base_cont : ContinuousOn (Function.uncurry C_base) S := by
    have ha_s : ContinuousOn (fun q : ℝ × ℝ ↦ a q.2) S :=
      ha_cont.comp continuous_snd.continuousOn fun (q : ℝ × ℝ) (hq : q ∈ S) ↦ hq.2
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ 2 * m + (2 * m * (q.1 - 1 / 2)) ^ 2) S := by
      fun_prop
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ 2 * m * (q.1 - 1 / 2)) S := by fun_prop
    exact ((ha_s.neg.mul h1).add (hb_cont.mul h2)).add hr_cont
  obtain ⟨q_min, _, hq_min⟩ := hS_compact.exists_isMinOn hS_ne hC_base_cont
  let γ : ℝ := max 1 (2 - C_base q_min.1 q_min.2)
  have hC_ge_two : ∀ y t : ℝ, (y, t) ∈ S → 2 ≤ γ + C_base y t := fun y t hyt ↦ by
    have hle : C_base q_min.1 q_min.2 ≤ C_base y t := hq_min hyt
    have hγ := le_max_right 1 (2 - C_base q_min.1 q_min.2); linarith
  let hatF : ℝ → ℝ → ℝ := fun y t ↦ Real.exp (-γ * t) * tildeF y t / φ y
  have hhat_cont : ContinuousOn (Function.uncurry hatF) S :=
    ((by fun_prop : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (-γ * q.2)) S).mul hcont).div
      (by dsimp [φ]; fun_prop) fun q _ ↦ (hφ_pos q.1).ne'
  by_contra hneg; push Not at hneg
  obtain ⟨y_bad, hy_bad, t_bad, ht_bad, hbad⟩ := hneg
  obtain ⟨⟨y₀, t₀⟩, hq₀_S, hq₀_min⟩ := hS_compact.exists_isMinOn hS_ne hhat_cont
  change y₀ ∈ Set.Icc (0 : ℝ) 1 ∧ t₀ ∈ Set.Icc (0 : ℝ) T at hq₀_S
  have hhat_neg : hatF y₀ t₀ < 0 := lt_of_le_of_lt
    (hq₀_min (show (y_bad, t_bad) ∈ S from ⟨hy_bad, ht_bad⟩))
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) hbad) (hφ_pos y_bad))
  have htilde_neg : tildeF y₀ t₀ < 0 := by
    by_contra hge; rw [not_lt] at hge
    linarith [div_nonneg (mul_nonneg (Real.exp_pos (-γ * t₀)).le hge) (hφ_pos y₀).le]
  have ht₀_pos : 0 < t₀ := (eq_or_lt_of_le hq₀_S.2.1).elim
    (fun h ↦ by subst h; linarith [hinit y₀ hq₀_S.1]) id
  have ht₀_Ioc : t₀ ∈ Set.Ioc 0 T := ⟨ht₀_pos, hq₀_S.2.2⟩
  have hy₀_lt_one : y₀ < 1 := (eq_or_lt_of_le hq₀_S.1.2).elim
    (fun h ↦ by rw [h] at htilde_neg; linarith [hright t₀ ht₀_Ioc]) id
  have hz_t₀ := hz_bounds t₀ hq₀_S.2
  have hmin_all : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
      hatF y₀ t₀ ≤ hatF y t := fun y hy t ht ↦ hq₀_min (show (y, t) ∈ S from ⟨hy, ht⟩)
  have hmin_y : ∀ y ∈ Set.Icc 0 1, hatF y₀ t₀ ≤ hatF y t₀ := fun y hy ↦ hmin_all y hy t₀ hq₀_S.2
  rcases eq_or_lt_of_le hq₀_S.1.1 with hy₀_zero | hy₀_pos
  · obtain ⟨s₀, hs₀_deriv, hs₀_eq⟩ := hbc_robin ht₀_Ioc
    have hcoeff : HasDerivAt (fun y ↦ Real.exp (-γ * t₀) / φ y)
        (Real.exp (-γ * t₀) * m / φ 0) 0 := by
      convert hasDerivAt_inv_exp_quad m (Real.exp (-γ * t₀)) 0 using 1; ring
    have hhat_deriv : HasDerivWithinAt (fun y ↦ hatF y t₀)
        (Real.exp (-γ * t₀) / φ 0 * (s₀ + m * tildeF 0 t₀)) (Set.Icc 0 (z t₀)) 0 := by
      convert hcoeff.hasDerivWithinAt.fun_mul hs₀_deriv using 1
      · funext y; dsimp [hatF]; ring
      · ring
    have hmin_Ici : IsLocalMinOn (fun y ↦ hatF y t₀) (Set.Ici 0) 0 := by
      filter_upwards [Ico_mem_nhdsGE (lt_min zero_lt_one hz_t₀.1)] with y hy
      rw [hy₀_zero]; exact hmin_y y ⟨hy.1, hy.2.le.trans (min_le_left _ _)⟩
    have hsum_nonneg := nonneg_of_mul_nonneg_right
      (hmin_Ici.hasDerivWithinAt_Ici_nonneg (hasDerivWithinAt_Ici_of_Icc hz_t₀.1 hhat_deriv))
      (div_pos (Real.exp_pos _) (hφ_pos 0))
    have hk_pos := hk_ge_one t₀ hq₀_S.2
    have htilde0_neg : tildeF 0 t₀ < 0 := by rwa [← hy₀_zero] at htilde_neg
    linarith [mul_le_mul_of_nonneg_left hsum_nonneg hc_rob.le,
      mul_neg_of_pos_of_neg (by linarith : 0 < c_rob * m + κ t₀) htilde0_neg]
  · rcases lt_trichotomy y₀ (z t₀) with hy₀_lt_z | hy₀_eq_z | hy₀_gt_z
    · obtain ⟨ht_diff, hcd_x, hpde⟩ := hpde_left ht₀_Ioc ⟨hy₀_pos, hy₀_lt_z⟩
      have hC_ge := hC_ge_two y₀ t₀ hq₀_S; dsimp [C_base] at hC_ge
      exact barrier_interior_contradiction (δ := 0) (b := b) (r := r) ht₀_pos hq₀_S.2.2
        hy₀_pos hy₀_lt_one (ha_pos t₀ hq₀_S.2) (by linarith) ht_diff hcd_x hmin_all hhat_neg
        (by linarith)
    · obtain ⟨sL, sR, hsL, hsR, hsR_lt_sL⟩ := hbc_jump ht₀_Ioc
      let d_coeff := Real.exp (-γ * t₀) * (-2 * m * (z t₀ - 1 / 2)) / φ (z t₀)
      let c_fac := Real.exp (-γ * t₀) / φ (z t₀)
      have hcoeff : HasDerivAt (fun y ↦ Real.exp (-γ * t₀) / φ y) d_coeff (z t₀) :=
        hasDerivAt_inv_exp_quad m (Real.exp (-γ * t₀)) (z t₀)
      have hhat_L : HasDerivWithinAt (fun y ↦ hatF y t₀)
          (c_fac * sL + d_coeff * tildeF (z t₀) t₀) (Set.Icc 0 (z t₀)) (z t₀) := by
        convert hcoeff.hasDerivWithinAt.fun_mul hsL using 1
        · funext y; dsimp [hatF]; ring
        · dsimp [c_fac, d_coeff]; ring
      have hhat_R : HasDerivWithinAt (fun y ↦ hatF y t₀)
          (c_fac * sR + d_coeff * tildeF (z t₀) t₀) (Set.Icc (z t₀) 1) (z t₀) := by
        convert hcoeff.hasDerivWithinAt.fun_mul hsR using 1
        · funext y; dsimp [hatF]; ring
        · dsimp [c_fac, d_coeff]; ring
      have hmin_Iic : IsLocalMinOn (fun y ↦ hatF y t₀) (Set.Iic (z t₀)) (z t₀) := by
        filter_upwards [Ioc_mem_nhdsLE hz_t₀.1] with y hy
        rw [← hy₀_eq_z]; exact hmin_y y ⟨hy.1.le, hy.2.trans hz_t₀.2.le⟩
      have hmin_Ici : IsLocalMinOn (fun y ↦ hatF y t₀) (Set.Ici (z t₀)) (z t₀) := by
        filter_upwards [Ico_mem_nhdsGE hz_t₀.2] with y hy
        rw [← hy₀_eq_z]; exact hmin_y y ⟨hz_t₀.1.le.trans hy.1, hy.2.le⟩
      linarith [hmin_Iic.hasDerivWithinAt_Iic_nonpos (hasDerivWithinAt_Iic_of_Icc hz_t₀.1 hhat_L),
        hmin_Ici.hasDerivWithinAt_Ici_nonneg (hasDerivWithinAt_Ici_of_Icc hz_t₀.2 hhat_R),
        mul_lt_mul_of_pos_left hsR_lt_sL (div_pos (Real.exp_pos (-γ * t₀)) (hφ_pos (z t₀)))]
    · obtain ⟨ht_diff, hcd_x, hpde, hsrc⟩ := hpde_right ht₀_Ioc ⟨hy₀_gt_z, hy₀_lt_one⟩
      have hC_ge := hC_ge_two y₀ t₀ hq₀_S; dsimp [C_base] at hC_ge
      exact barrier_interior_contradiction (δ := 1) (b := b) (r := r) ht₀_pos hq₀_S.2.2
        hy₀_pos hy₀_lt_one (ha_pos t₀ hq₀_S.2) (by linarith) ht_diff hcd_x hmin_all hhat_neg
        (by linarith [hpde, hsrc htilde_neg])

private lemma boundary_slopes_of_zero {f : ℝ → ℝ} {a x₀ b sL sR : ℝ}
    (ha : a < x₀) (hb : x₀ < b) (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hderivL : HasDerivWithinAt f sL (Set.Icc a x₀) x₀)
    (hderivR : HasDerivWithinAt f sR (Set.Icc x₀ b) x₀) (hf0 : f x₀ = 0) :
    sL ≤ 0 ∧ 0 ≤ sR := by
  have hminL : IsLocalMinOn f (Set.Iic x₀) x₀ := by
    filter_upwards [Ioc_mem_nhdsLE ha] with x hx
    rw [hf0]; exact hnonneg x ⟨hx.1.le, hx.2.trans hb.le⟩
  have hminR : IsLocalMinOn f (Set.Ici x₀) x₀ := by
    filter_upwards [Ico_mem_nhdsGE hb] with x hx
    rw [hf0]; exact hnonneg x ⟨ha.le.trans hx.1, hx.2.le⟩
  exact ⟨hminL.hasDerivWithinAt_Iic_nonpos (hasDerivWithinAt_Iic_of_Icc ha hderivL),
    hminR.hasDerivWithinAt_Ici_nonneg (hasDerivWithinAt_Ici_of_Icc hb hderivR)⟩

end Helpers

/-! ### 2. Theorem 4(i)-(iii): Non-negativeness and strict boundary positivity -/

section Nonnegativity

variable {p : TCLParams} {xUnder xOver u xa : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
variable {f₀ f₁ : ℝ → ℝ → ℝ} {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ}

private lemma nonneg_affine_barrier {p : TCLParams} {T c₀ : ℝ} (hT : 0 < T)
    {aL bL aR bR s z u : ℝ → ℝ} {f α src_x : ℝ → ℝ → ℝ}
    (hregL : IsStripClassical aL bL f) (hregR : IsStripClassical aR bR f)
    (haL : ContinuousOn aL (Set.Ici 0)) (hbL : ContinuousOn bL (Set.Ici 0))
    (haR : ContinuousOn aR (Set.Ici 0)) (hbR : ContinuousOn bR (Set.Ici 0))
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hα_cont : ContinuousOn (Function.uncurry α) (Set.univ ×ˢ Set.Ici 0))
    (hs_cont : ContinuousOn s (Set.Icc 0 T)) (hs_ne : ∀ τ ∈ Set.Icc 0 T, s τ ≠ 0)
    (hs_deriv : ∀ τ ∈ Set.Ioc 0 T, HasDerivAt s (u τ) τ)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_bounds : ∀ τ ∈ Set.Icc 0 T, 0 < z τ ∧ z τ < 1)
    (hmapL : ∀ τ ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 (z τ),
      aL τ ≤ c₀ + y * s τ ∧ c₀ + y * s τ ≤ bL τ)
    (hmapR : ∀ τ ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (z τ) 1,
      aR τ ≤ c₀ + y * s τ ∧ c₀ + y * s τ ≤ bR τ)
    (hopenL : ∀ ⦃y τ : ℝ⦄, τ ∈ Set.Ioc 0 T → y ∈ Set.Ioo 0 (z τ) →
      aL τ < c₀ + y * s τ ∧ c₀ + y * s τ < bL τ)
    (hopenR : ∀ ⦃y τ : ℝ⦄, τ ∈ Set.Ioc 0 T → y ∈ Set.Ioo (z τ) 1 →
      aR τ < c₀ + y * s τ ∧ c₀ + y * s τ < bR τ)
    (hinit : ∀ y ∈ Set.Icc 0 1, 0 ≤ f (c₀ + y * s 0) 0)
    (hright : ∀ τ ∈ Set.Ioc 0 T, f (c₀ + s τ) τ = 0)
    (hpdeL : ∀ ⦃x τ : ℝ⦄, 0 < τ → aL τ < x → x < bL τ →
      deriv (fun t ↦ f x t) τ = (p.σ ^ 2 / 2) * deriv (fun ξ ↦ deriv (fun ζ ↦ f ζ τ) ξ) x -
        (α x τ - u τ) * deriv (fun ξ ↦ f ξ τ) x + (1 / (p.C * p.R)) * f x τ)
    (hpdeR : ∀ ⦃x τ : ℝ⦄, 0 < τ → aR τ < x → x < bR τ →
      deriv (fun t ↦ f x t) τ = (p.σ ^ 2 / 2) * deriv (fun ξ ↦ deriv (fun ζ ↦ f ζ τ) ξ) x -
        (α x τ - u τ) * deriv (fun ξ ↦ f ξ τ) x + (1 / (p.C * p.R)) * f x τ - src_x x τ)
    (hsrc_neg : ∀ ⦃x τ : ℝ⦄, f x τ < 0 → src_x x τ ≤ -f x τ)
    (hrobin_eq : ∀ ⦃τ : ℝ⦄, 0 < τ →
      (p.σ ^ 2 / 2) * spatialSlope f aL bL c₀ τ = (α c₀ τ - u τ) * f c₀ τ)
    (hjump_lt : ∀ ⦃τ : ℝ⦄, τ ∈ Set.Ioc 0 T →
      0 < (spatialSlope f aL bL (c₀ + z τ * s τ) τ -
        spatialSlope f aR bR (c₀ + z τ * s τ) τ) * s τ) :
    ∀ y ∈ Set.Icc 0 1, ∀ τ ∈ Set.Icc 0 T, 0 ≤ f (c₀ + y * s τ) τ := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 T
  let x : ℝ → ℝ → ℝ := fun y τ ↦ c₀ + y * s τ
  let tildeF : ℝ → ℝ → ℝ := fun y τ ↦ f (x y τ) τ
  let a : ℝ → ℝ := fun τ ↦ (p.σ ^ 2 / 2) / (s τ) ^ 2
  let b : ℝ → ℝ → ℝ := fun y τ ↦ (α (x y τ) τ - (1 + y) * u τ) / s τ
  let r : ℝ → ℝ → ℝ := fun _ _ ↦ -(1 / (p.C * p.R))
  let κ : ℝ → ℝ := fun τ ↦ (α c₀ τ - u τ) * s τ
  let src : ℝ → ℝ → ℝ := fun y τ ↦ src_x (x y τ) τ
  have hx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ x q.1 q.2) S := continuousOn_const.add
    (continuous_fst.continuousOn.mul
      (hs_cont.comp continuous_snd.continuousOn fun (q : ℝ × ℝ) (hq : q ∈ S) ↦ hq.2))
  have hcont : ContinuousOn (Function.uncurry tildeF) S := affine_glue_continuousOn hregL hregR
    hs_cont hz_cont (fun q hq hqz ↦ hmapL q.2 hq.2 q.1 ⟨hq.1.1, hqz⟩)
    (fun q hq hzq ↦ hmapR q.2 hq.2 q.1 ⟨hzq, hq.1.2⟩)
  have hright_tilde : ∀ τ ∈ Set.Ioc 0 T, tildeF 1 τ = 0 := fun τ hτ ↦ by
    dsimp [tildeF, x]; simpa using hright τ hτ
  have ha_cont : ContinuousOn a (Set.Icc 0 T) :=
    continuousOn_const.div (hs_cont.pow 2) fun τ hτ ↦ pow_ne_zero 2 (hs_ne τ hτ)
  have ha_pos : ∀ τ ∈ Set.Icc 0 T, 0 < a τ := fun τ hτ ↦
    div_pos p.half_σ_sq_pos (sq_pos_of_ne_zero (hs_ne τ hτ))
  have hb_cont : ContinuousOn (Function.uncurry b) S := by
    have hα_s : ContinuousOn (fun q : ℝ × ℝ ↦ α (x q.1 q.2) q.2) S :=
      hα_cont.comp (hx_cont.prodMk continuous_snd.continuousOn) fun _ hq ↦ ⟨trivial, hq.2.1⟩
    exact (hα_s.sub ((continuousOn_const.add continuous_fst.continuousOn).mul
      ((hu_cont.mono Set.Icc_subset_Ici_self).comp continuous_snd.continuousOn
        fun _ hq ↦ hq.2))).div
      (hs_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.2) fun q hq ↦ hs_ne q.2 hq.2
  have hκ_cont : ContinuousOn κ (Set.Icc 0 T) :=
    ((hα_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) ↦ ⟨trivial, hτ.1⟩).sub
      (hu_cont.mono Set.Icc_subset_Ici_self)).mul hs_cont
  have hpde_left : ∀ ⦃y τ : ℝ⦄, τ ∈ Set.Ioc 0 T → y ∈ Set.Ioo 0 (z τ) →
      DifferentiableAt ℝ (fun τ' ↦ tildeF y τ') τ ∧ ContDiffAt ℝ 2 (fun ξ ↦ tildeF ξ τ) y ∧
      deriv (fun τ' ↦ tildeF y τ') τ -
        a τ * deriv (fun ξ ↦ deriv (fun ζ ↦ tildeF ζ τ) ξ) y +
        b y τ * deriv (fun ξ ↦ tildeF ξ τ) y + r y τ * tildeF y τ = 0 := fun y τ hτ hy ↦ by
    obtain ⟨hax, hxb⟩ := hopenL hτ hy
    simpa [tildeF, a, b, r, x] using affine_pde_eq haL hbL hregL α 0 hτ.1 hax hxb
      (hs_ne τ ⟨hτ.1.le, hτ.2⟩) (hs_deriv τ hτ) (by convert hpdeL hτ.1 hax hxb using 1; ring)
  have hpde_right : ∀ ⦃y τ : ℝ⦄, τ ∈ Set.Ioc 0 T → y ∈ Set.Ioo (z τ) 1 →
      DifferentiableAt ℝ (fun τ' ↦ tildeF y τ') τ ∧ ContDiffAt ℝ 2 (fun ξ ↦ tildeF ξ τ) y ∧
      deriv (fun τ' ↦ tildeF y τ') τ -
        a τ * deriv (fun ξ ↦ deriv (fun ζ ↦ tildeF ζ τ) ξ) y +
        b y τ * deriv (fun ξ ↦ tildeF ξ τ) y + r y τ * tildeF y τ + src y τ = 0 ∧
      (tildeF y τ < 0 → src y τ ≤ -tildeF y τ) := fun y τ hτ hy ↦ by
    obtain ⟨hax, hxb⟩ := hopenR hτ hy
    have hres := affine_pde_eq haR hbR hregR α (-src_x (x y τ) τ) hτ.1 hax hxb
      (hs_ne τ ⟨hτ.1.le, hτ.2⟩) (hs_deriv τ hτ) (by convert hpdeR hτ.1 hax hxb using 1)
    refine ⟨hres.1, hres.2.1, ?_, fun hneg ↦ hsrc_neg hneg⟩
    simpa [tildeF, a, b, r, src, x, sub_neg_eq_add] using hres.2.2
  have hbc_robin : ∀ ⦃τ : ℝ⦄, τ ∈ Set.Ioc 0 T →
      ∃ sL : ℝ, HasDerivWithinAt (fun y ↦ tildeF y τ) sL (Set.Icc 0 (z τ)) 0 ∧
        (p.σ ^ 2 / 2) * sL = κ τ * tildeF 0 τ := fun τ hτ ↦ by
    have hmem0 : c₀ ∈ Set.Icc (aL τ) (bL τ) := by
      simpa using hmapL τ ⟨hτ.1.le, hτ.2⟩ 0 ⟨le_rfl, (hz_bounds τ ⟨hτ.1.le, hτ.2⟩).1.le⟩
    refine ⟨spatialSlope f aL bL c₀ τ * s τ,
      affine_hasDerivWithinAt c₀ 0 0 (z τ) (s τ) (hregL.hasDerivWithinAt_Icc hτ.1 hmem0)
        (by ring) (fun y hy ↦ hmapL τ ⟨hτ.1.le, hτ.2⟩ y hy), ?_⟩
    dsimp [κ, tildeF, x]; simp only [zero_mul, add_zero]
    linarith [congrArg (· * s τ) (hrobin_eq hτ.1)]
  have hbc_jump : ∀ ⦃τ : ℝ⦄, τ ∈ Set.Ioc 0 T →
      ∃ sL sR : ℝ, HasDerivWithinAt (fun y ↦ tildeF y τ) sL (Set.Icc 0 (z τ)) (z τ) ∧
        HasDerivWithinAt (fun y ↦ tildeF y τ) sR (Set.Icc (z τ) 1) (z τ) ∧ sR < sL := by
    intro τ hτ
    have hzτ := hz_bounds τ ⟨hτ.1.le, hτ.2⟩
    refine ⟨spatialSlope f aL bL (c₀ + z τ * s τ) τ * s τ,
      spatialSlope f aR bR (c₀ + z τ * s τ) τ * s τ,
      affine_hasDerivWithinAt c₀ (z τ) 0 (z τ) (s τ) (hregL.hasDerivWithinAt_Icc hτ.1
        (hmapL τ ⟨hτ.1.le, hτ.2⟩ (z τ) ⟨hzτ.1.le, le_rfl⟩)) rfl
        (fun y hy ↦ hmapL τ ⟨hτ.1.le, hτ.2⟩ y hy),
      affine_hasDerivWithinAt c₀ (z τ) (z τ) 1 (s τ) (hregR.hasDerivWithinAt_Icc hτ.1
        (hmapR τ ⟨hτ.1.le, hτ.2⟩ (z τ) ⟨le_rfl, hzτ.2.le⟩)) rfl
        (fun y hy ↦ hmapR τ ⟨hτ.1.le, hτ.2⟩ y hy), ?_⟩
    linarith [hjump_lt hτ]
  exact unitSlab_barrier_nonneg hT p.half_σ_sq_pos hcont hinit hright_tilde hz_bounds
    ha_cont ha_pos hb_cont continuousOn_const hκ_cont hpde_left hpde_right hbc_robin hbc_jump

/-- **Theorem 4(i)**: the OFF-state probability density `f₀(x, t)`
is nonnegative on `[xL, xOver(t)]` for every `t ≥ 0`. Generalized without requiring regularity
of `f₁`, as the barrier argument uses only `(BC8)` and `(G1)`/`(G3)`. -/
theorem nonneg_f0 (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0) :
    ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc p.xL (xOver t), 0 ≤ f₀ x t := by
  intro t ht x hx
  let T : ℝ := max t 1; have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht, le_max_left _ _⟩
  let s₀ : ℝ → ℝ := fun τ ↦ xOver τ - p.xL; let z₀ : ℝ → ℝ := fun τ ↦ 1 - p.δ₀ / s₀ τ
  have hs₀_pos : ∀ τ ∈ Set.Icc 0 T, 0 < s₀ τ := fun τ hτ ↦ sub_pos.mpr (hdb.xL_lt_xOver hτ.1)
  have hs₀_cont : ContinuousOn s₀ (Set.Icc 0 T) :=
    (hdb.continuousOn_xOver.mono Set.Icc_subset_Ici_self).sub continuousOn_const
  have hz₀_cont : ContinuousOn z₀ (Set.Icc 0 T) :=
    continuousOn_const.sub (continuousOn_const.div hs₀_cont fun τ hτ ↦ (hs₀_pos τ hτ).ne')
  have hz₀_bounds : ∀ τ ∈ Set.Icc 0 T, 0 < z₀ τ ∧ z₀ τ < 1 := fun τ hτ ↦ by
    have h1 := hdb.xL_lt_xUnder hτ.1; have h2 := hdb.xOver_sub_xUnder hτ.1
    have hdiv_lt : p.δ₀ / s₀ τ < 1 := (div_lt_one (hs₀_pos τ hτ)).mpr (by dsimp [s₀]; linarith)
    exact ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith [div_pos p.hδ₀ (hs₀_pos τ hτ)]⟩
  have hx₀_z : ∀ τ ∈ Set.Icc 0 T, p.xL + z₀ τ * s₀ τ = xUnder τ := fun τ hτ ↦ by
    have hs_ne := (hs₀_pos τ hτ).ne'; have h2 := hdb.xOver_sub_xUnder hτ.1
    dsimp [z₀, s₀] at hs_ne ⊢; field_simp [hs_ne]; linarith
  have hf₀_reg := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  have hbc_r := (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc
  have hnonneg := nonneg_affine_barrier (p := p) (c₀ := p.xL) hT hf₀_reg.1 hf₀_reg.2
    continuousOn_const hdb.continuousOn_xUnder hdb.continuousOn_xUnder hdb.continuousOn_xOver
    hdb.continuousOn_u (continuousOn_driftAlpha0 p hxa) hs₀_cont
    (fun τ hτ ↦ (hs₀_pos τ hτ).ne') (fun τ hτ ↦ (hdb.hasDerivAt_xOver hτ.1).sub_const p.xL)
    hz₀_cont hz₀_bounds
    (fun τ hτ y hy ↦ ⟨by nlinarith [hy.1, hs₀_pos τ hτ],
      by rw [← hx₀_z τ hτ]; nlinarith [hy.2, hs₀_pos τ hτ]⟩)
    (fun τ hτ y hy ↦ ⟨by rw [← hx₀_z τ hτ]; nlinarith [hy.1, hs₀_pos τ hτ],
      by dsimp [s₀]; nlinarith [hy.2, hs₀_pos τ hτ]⟩)
    (fun y τ hτ hy ↦ ⟨by nlinarith [hy.1, hs₀_pos τ ⟨hτ.1.le, hτ.2⟩],
      by rw [← hx₀_z τ ⟨hτ.1.le, hτ.2⟩]; nlinarith [hy.2, hs₀_pos τ ⟨hτ.1.le, hτ.2⟩]⟩)
    (fun y τ hτ hy ↦
      ⟨by rw [← hx₀_z τ ⟨hτ.1.le, hτ.2⟩]; nlinarith [hy.1, hs₀_pos τ ⟨hτ.1.le, hτ.2⟩],
       by dsimp [s₀]; nlinarith [hy.2, hs₀_pos τ ⟨hτ.1.le, hτ.2⟩]⟩)
    (fun y hy ↦ by
      have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
      have hic_r := (satisfiesICs_iff p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁).mp hic
      have hin_r := (isInitialNonneg_iff p xUnder xOver f0a0 f0b0 f1b0 f1c0).mp hinit
      rcases le_total y (z₀ 0) with hyz | hzy
      · have hm : p.xL + y * s₀ 0 ∈ Set.Icc p.xL (xUnder 0) :=
          ⟨by nlinarith [hy.1, hs₀_pos 0 h0], by rw [← hx₀_z 0 h0]; nlinarith [hyz, hs₀_pos 0 h0]⟩
        rw [hic_r.1 _ hm]; exact hin_r.2.1 _ hm
      · have hm : p.xL + y * s₀ 0 ∈ Set.Icc (xUnder 0) (xOver 0) :=
          ⟨by rw [← hx₀_z 0 h0]; nlinarith [hzy, hs₀_pos 0 h0],
           by dsimp [s₀]; nlinarith [hy.2, hs₀_pos 0 h0]⟩
        rw [hic_r.2.1 _ hm]; exact hin_r.2.2.2.1 _ hm)
    (fun τ hτ ↦ by dsimp [s₀]; simpa using (hbc_r τ hτ.1).2.2.2.1)
    (fun x τ hτ hax hxb ↦ by
      have hp := pde_expanded_f0_Ia hf₀ hpde hτ hax hxb
      rw [deriv_driftAlpha0_x] at hp; convert hp using 1; ring)
    (fun x τ hτ hax hxb ↦ by
      have hp := pde_expanded_f0_Ib hf₀ hpde hτ hax hxb
      rw [deriv_driftAlpha0_x] at hp; convert hp using 1; ring)
    (fun _ _ hneg ↦ hg.g_le_neg_of_neg_first hneg) (fun τ hτ ↦ (hbc_r τ hτ).1)
    (fun τ hτ ↦ by
      rw [hx₀_z τ ⟨hτ.1.le, hτ.2⟩, show spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder τ) τ -
        spatialSlope f₀ xUnder xOver (xUnder τ) τ = spatialSlope f₁ xUnder xOver (xUnder τ) τ by
          linarith [(hbc_r τ hτ.1).2.1]]
      exact mul_pos (hbc_r τ hτ.1).2.2.2.2.2.2.2.2.1 (hs₀_pos τ ⟨hτ.1.le, hτ.2⟩))
  have hs_pos_t := hs₀_pos t ht_Icc; let y_pt : ℝ := (x - p.xL) / s₀ t
  have hy_pt : y_pt ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) hs_pos_t.le,
    (div_le_one hs_pos_t).mpr (by dsimp [s₀]; linarith [hx.2])⟩
  have hx_eq : p.xL + y_pt * s₀ t = x := by
    dsimp [y_pt]; rw [div_mul_cancel₀ _ hs_pos_t.ne']; ring
  simpa [hx_eq] using hnonneg y_pt hy_pt t ht_Icc

/-- **Theorem 4(ii)**: the ON-state probability density `f₁(x, t)`
is nonnegative on `[xUnder(t), xH]` for every `t ≥ 0`. Generalized without requiring regularity
of `f₀`, as the barrier argument uses only `(BC7)` and `(G2)`/`(G3)`. -/
theorem nonneg_f1 (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0) :
    ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (xUnder t) p.xH, 0 ≤ f₁ x t := by
  intro t ht x hx
  let T : ℝ := max t 1; have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht, le_max_left _ _⟩
  let s₁ : ℝ → ℝ := fun τ ↦ xUnder τ - p.xH; let z₁ : ℝ → ℝ := fun τ ↦ 1 + p.δ₀ / s₁ τ
  have hs₁_neg : ∀ τ ∈ Set.Icc 0 T, s₁ τ < 0 := fun τ hτ ↦ sub_neg.mpr (hdb.xUnder_lt_xH hτ.1)
  have hs₁_cont : ContinuousOn s₁ (Set.Icc 0 T) :=
    (hdb.continuousOn_xUnder.mono Set.Icc_subset_Ici_self).sub continuousOn_const
  have hz₁_cont : ContinuousOn z₁ (Set.Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.div hs₁_cont fun τ hτ ↦ (hs₁_neg τ hτ).ne)
  have hz₁_bounds : ∀ τ ∈ Set.Icc 0 T, 0 < z₁ τ ∧ z₁ τ < 1 := fun τ hτ ↦ by
    have h1 := hdb.xOver_lt_xH hτ.1; have h2 := hdb.xOver_sub_xUnder hτ.1
    have hneg_pos : 0 < -s₁ τ := neg_pos.mpr (hs₁_neg τ hτ)
    have hdiv_lt : p.δ₀ / (-s₁ τ) < 1 := (div_lt_one hneg_pos).mpr (by dsimp [s₁]; linarith)
    have hdiv_neg : p.δ₀ / s₁ τ = -(p.δ₀ / (-s₁ τ)) := by rw [div_neg, neg_neg]
    exact ⟨by dsimp [z₁]; linarith, by dsimp [z₁]; linarith [div_pos p.hδ₀ hneg_pos]⟩
  have hx₁_z : ∀ τ ∈ Set.Icc 0 T, p.xH + z₁ τ * s₁ τ = xOver τ := fun τ hτ ↦ by
    have hs_ne := (hs₁_neg τ hτ).ne; have h2 := hdb.xOver_sub_xUnder hτ.1
    dsimp [z₁, s₁] at hs_ne ⊢; field_simp [hs_ne]; linarith
  have hf₁_reg := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  have hbc_r := (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc
  have hnonneg := nonneg_affine_barrier (p := p) (c₀ := p.xH) hT hf₁_reg.2 hf₁_reg.1
    hdb.continuousOn_xOver continuousOn_const hdb.continuousOn_xUnder hdb.continuousOn_xOver
    hdb.continuousOn_u (continuousOn_driftAlpha1 p hxa) hs₁_cont
    (fun τ hτ ↦ (hs₁_neg τ hτ).ne) (fun τ hτ ↦ (hdb.hasDerivAt_xUnder hτ.1).sub_const p.xH)
    hz₁_cont hz₁_bounds
    (fun τ hτ y hy ↦ ⟨by rw [← hx₁_z τ hτ]; nlinarith [hy.2, hs₁_neg τ hτ],
      by nlinarith [hy.1, hs₁_neg τ hτ]⟩)
    (fun τ hτ y hy ↦ ⟨by dsimp [s₁]; nlinarith [hy.2, hs₁_neg τ hτ],
      by rw [← hx₁_z τ hτ]; nlinarith [hy.1, hs₁_neg τ hτ]⟩)
    (fun y τ hτ hy ↦
      ⟨by rw [← hx₁_z τ ⟨hτ.1.le, hτ.2⟩]; nlinarith [hy.2, hs₁_neg τ ⟨hτ.1.le, hτ.2⟩],
       by nlinarith [hy.1, hs₁_neg τ ⟨hτ.1.le, hτ.2⟩]⟩)
    (fun y τ hτ hy ↦ ⟨by dsimp [s₁]; nlinarith [hy.2, hs₁_neg τ ⟨hτ.1.le, hτ.2⟩],
      by rw [← hx₁_z τ ⟨hτ.1.le, hτ.2⟩]; nlinarith [hy.1, hs₁_neg τ ⟨hτ.1.le, hτ.2⟩]⟩)
    (fun y hy ↦ by
      have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
      have hic_r := (satisfiesICs_iff p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁).mp hic
      have hin_r := (isInitialNonneg_iff p xUnder xOver f0a0 f0b0 f1b0 f1c0).mp hinit
      rcases le_total y (z₁ 0) with hyz | hzy
      · have hm : p.xH + y * s₁ 0 ∈ Set.Icc (xOver 0) p.xH :=
          ⟨by rw [← hx₁_z 0 h0]; nlinarith [hyz, hs₁_neg 0 h0], by nlinarith [hy.1, hs₁_neg 0 h0]⟩
        rw [hic_r.2.2.2 _ hm]; exact hin_r.2.2.2.2.2.2.2 _ hm
      · have hm : p.xH + y * s₁ 0 ∈ Set.Icc (xUnder 0) (xOver 0) :=
          ⟨by dsimp [s₁]; nlinarith [hy.2, hs₁_neg 0 h0],
           by rw [← hx₁_z 0 h0]; nlinarith [hzy, hs₁_neg 0 h0]⟩
        rw [hic_r.2.2.1 _ hm]; exact hin_r.2.2.2.2.2.1 _ hm)
    (fun τ hτ ↦ by dsimp [s₁]; simpa using (hbc_r τ hτ.1).2.2.2.2.1)
    (fun x τ hτ hax hxb ↦ by
      have hp := pde_expanded_f1_Ic hf₁ hpde hτ hax hxb
      rw [deriv_driftAlpha1_x] at hp; convert hp using 1; ring)
    (fun x τ hτ hax hxb ↦ by
      have hp := pde_expanded_f1_Ib hf₁ hpde hτ hax hxb
      rw [deriv_driftAlpha1_x] at hp; convert hp using 1; ring)
    (fun _ _ hneg ↦ hg.neg_g_le_neg_of_neg_second hneg) (fun τ hτ ↦ (hbc_r τ hτ).2.2.2.2.2.2.2.1)
    (fun τ hτ ↦ by
      rw [hx₁_z τ ⟨hτ.1.le, hτ.2⟩, show spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver τ) τ -
        spatialSlope f₁ xUnder xOver (xOver τ) τ = spatialSlope f₀ xUnder xOver (xOver τ) τ by
          linarith [(hbc_r τ hτ.1).2.2.2.2.2.2.1]]
      exact mul_pos_of_neg_of_neg (hbc_r τ hτ.1).2.2.2.2.2.2.2.2.2 (hs₁_neg τ ⟨hτ.1.le, hτ.2⟩))
  have hs_neg_t := hs₁_neg t ht_Icc
  have hneg_pos : 0 < -s₁ t := neg_pos.mpr hs_neg_t; let y_pt : ℝ := (p.xH - x) / (-s₁ t)
  have hy_pt : y_pt ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hx.2) hneg_pos.le,
    (div_le_one hneg_pos).mpr (by dsimp [s₁]; linarith [hx.1])⟩
  have hx_eq : p.xH + y_pt * s₁ t = x := by
    dsimp [y_pt]; rw [div_neg, neg_mul, div_mul_cancel₀ _ hs_neg_t.ne]; ring
  simpa [hx_eq] using hnonneg y_pt hy_pt t ht_Icc

/-- Strict positivity of `f₀` along the lower deadband boundary `xUnder t` for all `t > 0`.
Generalized without requiring regularity of `f₁`. -/
theorem f0_xUnder_pos (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0) :
    ∀ t : ℝ, 0 < t → 0 < f₀ (xUnder t) t := by
  have hnonneg := nonneg_f0 hdb hxa hg hf₀ hpde hbc hic hinit
  have hf₀_reg := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  intro t ht; by_contra hle; rw [not_lt] at hle
  have hL_lt := hdb.xL_lt_xUnder ht.le; have hU_lt := hdb.xUnder_lt_xOver ht.le
  have hslopes := boundary_slopes_of_zero hL_lt hU_lt (hnonneg t ht.le)
    (hf₀_reg.1.hasDerivWithinAt_Icc ht (Set.right_mem_Icc.mpr hL_lt.le))
    (hf₀_reg.2.hasDerivWithinAt_Icc ht (Set.left_mem_Icc.mpr hU_lt.le))
    (le_antisymm hle (hnonneg t ht.le (xUnder t) ⟨hL_lt.le, hU_lt.le⟩))
  have hbc_t := (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc t ht
  linarith [hslopes.1, hslopes.2, hbc_t.2.1, hbc_t.2.2.2.2.2.2.2.2.1]

/-- Strict positivity of `f₁` along the upper deadband boundary `xOver t` for all `t > 0`.
Generalized without requiring regularity of `f₀`. -/
theorem f1_xOver_pos (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0) :
    ∀ t : ℝ, 0 < t → 0 < f₁ (xOver t) t := by
  have hnonneg := nonneg_f1 hdb hxa hg hf₁ hpde hbc hic hinit
  have hf₁_reg := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  intro t ht; by_contra hle; rw [not_lt] at hle
  have hU_lt := hdb.xUnder_lt_xOver ht.le; have hO_lt := hdb.xOver_lt_xH ht.le
  have hslopes := boundary_slopes_of_zero hU_lt hO_lt (hnonneg t ht.le)
    (hf₁_reg.1.hasDerivWithinAt_Icc ht (Set.right_mem_Icc.mpr hU_lt.le))
    (hf₁_reg.2.hasDerivWithinAt_Icc ht (Set.left_mem_Icc.mpr hO_lt.le))
    (le_antisymm hle (hnonneg t ht.le (xOver t) ⟨hU_lt.le, hO_lt.le⟩))
  have hbc_t := (satisfiesDerivBCs_iff p xa u xUnder xOver f₀ f₁).mp hbc t ht
  linarith [hslopes.1, hslopes.2, hbc_t.2.2.2.2.2.2.1, hbc_t.2.2.2.2.2.2.2.2.2]

/-- **Theorem 4(iii)**: the switching-boundary density sum
`f₀(xUnder(t), t) + f₁(xOver(t), t)` is strictly positive for every `t > 0`. -/
theorem boundary_sum_pos (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0) :
    ∀ t : ℝ, 0 < t → 0 < f₀ (xUnder t) t + f₁ (xOver t) t := fun t ht ↦
  add_pos (f0_xUnder_pos hdb hxa hg hf₀ hpde hbc hic hinit t ht)
    (f1_xOver_pos hdb hxa hg hf₁ hpde hbc hic hinit t ht)

/-- **Theorem 4**: bundled non-negativeness of `(f₀, f₁)` on their
respective closed domains for all `t ≥ 0` and strict boundary-sum positivity for all `t > 0`,
under derivative boundary conditions. -/
theorem nonneg_and_boundary_sum_pos (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0) :
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc p.xL (xOver t), 0 ≤ f₀ x t) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (xUnder t) p.xH, 0 ≤ f₁ x t) ∧
    (∀ t : ℝ, 0 < t → 0 < f₀ (xUnder t) t + f₁ (xOver t) t) :=
  ⟨nonneg_f0 hdb hxa hg hf₀ hpde hbc hic hinit,
   nonneg_f1 hdb hxa hg hf₁ hpde hbc hic hinit,
   boundary_sum_pos hdb hxa hg hf₀ hf₁ hpde hbc hic hinit⟩

/-- **Theorem 4** under probability-flux boundary conditions
`SatisfiesFluxBCs`, via `satisfiesFluxBCs_iff_satisfiesDerivBCs`. -/
theorem nonneg_and_boundary_sum_pos_of_fluxBCs (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesFluxBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0) :
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc p.xL (xOver t), 0 ≤ f₀ x t) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (xUnder t) p.xH, 0 ≤ f₁ x t) ∧
    (∀ t : ℝ, 0 < t → 0 < f₀ (xUnder t) t + f₁ (xOver t) t) :=
  nonneg_and_boundary_sum_pos hdb hxa hg hf₀ hf₁ hpde
    ((satisfiesFluxBCs_iff_satisfiesDerivBCs p xa u xUnder xOver f₀ f₁).mp hbc) hic hinit

end Nonnegativity

end Papers.arxiv_2310_07906
