/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alyaseen, Nikolay Atanasov, Jorge
   Cortes, "Continuity and Boundedness of Minimum-Norm CBF-Safe Controllers", arXiv:2306.07398v1,
   https://arxiv.org/abs/2306.07398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GeneralizedLHopital
public import Papers.arxiv_2306_07398.Linearization

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Appendix Real-Sequence, Generalized L'Hôpital, and Ray-Vanishing Lemmas

Appendix A results for `arXiv:2306.07398v1`, comprising rapid-decay subsequence extraction and
scalar/normed-space converse Stolz–Cesàro difference-quotient theorems, Taylor's generalized
L'Hôpital rule for right-hand `0 / 0` indeterminate forms in `EReal`, first-order ray vanishing of
$(v^T \beta_G(\bar{x}))^T$ under pointwise differentiability, and the ray-derivative vanishing
sequence lemma inside $\mathcal{D}_-$.

## Main declarations

* `Papers.arxiv_2306_07398.cbf_subseq_ratio_tendsto_atTop`,
  `Papers.arxiv_2306_07398.cbf_converse_stolz_cesaro`,
  `Papers.arxiv_2306_07398.cbf_converse_stolz_cesaro_normed`: subsequence extraction with
  diverging consecutive ratios for positive null sequences and scalar/vector-valued converse
  Stolz–Cesàro difference-quotient limit theorems.
* `Papers.arxiv_2306_07398.cbf_generalized_lhopital_zero_right`: Taylor's generalized L'Hôpital
  inequality chain in `EReal` for right-hand `0 / 0` indeterminate forms on `(a, b)`.
* `Papers.arxiv_2306_07398.cbfBetaGMap_eq_zero_of_limsup_ray_eq_top`,
  `Papers.arxiv_2306_07398.exists_seq_deriv_norm_gradG_tendsto_zero`,
  `Papers.arxiv_2306_07398.exists_seq_deriv_norm_gradG_tendsto_zero_via_lhopital`: first-order
  vanishing of $(v^T \beta_G(\bar{x}))^T$ under pointwise differentiability and extraction of a
  positive sequence $t_k \to 0^+$ inside $\mathcal{D}_-$ along which the directional derivative of
  $\|\nabla h(\bar{x} + t v) G(\bar{x} + t v)\|$ exists and converges to $0$ whenever
  $\limsup_{t \to 0^+} \|u^*(\bar{x} + t v)\| = \infty$ (both in sharp form and via the paper's
  generalized L'Hôpital and excursion-interval proof).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.07398v1`, Appendix A):
* `\label{lem:sequences}`(i) (`main.tex:1716-1718`):
  `Papers.arxiv_2306_07398.cbf_subseq_ratio_tendsto_atTop`.
* `\label{lem:sequences}`(ii) (`main.tex:1719-1722`):
  `Papers.arxiv_2306_07398.cbf_converse_stolz_cesaro`,
  `Papers.arxiv_2306_07398.cbf_converse_stolz_cesaro_normed`.
* `\label{lem:genLhopital}` (`main.tex:1771-1784`, repaired):
  `Papers.arxiv_2306_07398.cbf_generalized_lhopital_zero_right`.
* `\label{lem:halfThm1}` (`main.tex:1789-1797`, repaired):
  `Papers.arxiv_2306_07398.cbfBetaGMap_eq_zero_of_limsup_ray_eq_top`,
  `Papers.arxiv_2306_07398.exists_seq_deriv_norm_gradG_tendsto_zero`,
  `Papers.arxiv_2306_07398.exists_seq_deriv_norm_gradG_tendsto_zero_via_lhopital`.

## Formalization Notes

* `\label{lem:genLhopital}` (`main.tex:1771-1784`): the compiled statement of generalized
  L'Hôpital's rule (`[AET:52, Thm. II]`) omits the indeterminate-form hypothesis
  $\lim_{t \to a^+} f(t) = \lim_{t \to a^+} g(t) = 0$ (and repeats $g$ in place of $g'$ in
  "neither $g$ nor $g$ vanishing on $(a, b)$"). Without $f(t) \to 0$ and $g(t) \to 0$ as
  $t \to a^+$, the upper bound $\limsup_{t \to a^+} (f(t) / g(t)) \le
  \limsup_{t \to a^+} (f'(t) / g'(t))$ fails (see `README.md#formalization-notes`).
  `Papers.arxiv_2306_07398.cbf_generalized_lhopital_zero_right` restores the right-hand `0 / 0`
  hypotheses `Tendsto f (𝓝[>] a) (𝓝 0)` and `Tendsto g (𝓝[>] a) (𝓝 0)` and deduces
  `∀ t ∈ Ioo a b, g t ≠ 0` from `deriv g t ≠ 0` and `g → 0`.
* `\label{lem:halfThm1}` (`main.tex:1789-1797`): under the pointwise `DifferentiableAt` hypotheses
  alone, a locally Lipschitz input matrix $G$ differentiable at $\bar{x}$ can oscillate along
  $\bar{x} + t v$ with non-differentiable corners and slopes bounded away from $0$ wherever $G$ is
  differentiable (see `README.md#formalization-notes`).
  `Papers.arxiv_2306_07398.exists_seq_deriv_norm_gradG_tendsto_zero` retains pointwise
  `DifferentiableAt` on $f$ and $\alpha$, strengthens $g_i$ to `ContDiffAt ℝ 1` at $\bar{x}$, omits
  the redundant hypothesis $v^T \beta_f(\bar{x}) \le 0$, and includes explicit `HasDerivAt`
  witnesses at every $t_k$, while
  `Papers.arxiv_2306_07398.exists_seq_deriv_norm_gradG_tendsto_zero_via_lhopital` formalizes the
  generalized-L'Hôpital and excursion-interval proof under local `ContDiffAt ℝ 1` data.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter HasDerivAt InnerProductSpace Metric Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Sequence ratio and generalized L'Hôpital lemmas -/

section AppendixLemmas

/-- Any positive real sequence `a` converging to `0` admits a strictly increasing subsequence
`a ∘ φ` (which remains positive and converges to `0`) whose consecutive ratios
`a (φ n) / a (φ (n + 1))` diverge to `+∞`. -/
theorem cbf_subseq_ratio_tendsto_atTop {a : ℕ → ℝ}
    (hpos : ∀ n, 0 < a n) (hzero : Tendsto a atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, 0 < a (φ n)) ∧
      Tendsto (a ∘ φ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ a (φ n) / a (φ (n + 1))) atTop atTop := by
  obtain ⟨φ, hφ_mono, hratio⟩ := exists_subseq_ratio_tendsto_atTop hpos hzero
  exact ⟨φ, hφ_mono, fun n ↦ hpos (φ n), hzero.comp hφ_mono.tendsto_atTop, hratio⟩

/-- Unified `EReal` converse Stolz–Cesàro ratio theorem: if `b n ≠ 0` for all `n`,
`a n / b n → L` in `ℝ`, and `(b n / b (n + 1) : EReal) → c` with `c ≠ 1` (covering finite
`c ≠ 1` as well as `c = ⊤` and `c = ⊥`), then `b n - b (n + 1) ≠ 0` eventually and the consecutive
difference quotients `(a n - a (n + 1)) / (b n - b (n + 1))` converge to `L`. -/
theorem cbf_converse_stolz_cesaro {a b : ℕ → ℝ} {L : ℝ} {c : EReal}
    (hb : ∀ n, b n ≠ 0)
    (hab : Tendsto (fun n ↦ a n / b n) atTop (𝓝 L))
    (hratio : Tendsto (fun n ↦ (b n / b (n + 1) : EReal)) atTop (𝓝 c))
    (hc : c ≠ 1) :
    (∀ᶠ n in atTop, b n - b (n + 1) ≠ 0) ∧
      Tendsto (fun n ↦ (a n - a (n + 1)) / (b n - b (n + 1))) atTop (𝓝 L) := by
  have hratio' : Tendsto (fun n ↦ ((b n / b (n + 1) : ℝ) : EReal)) atTop (𝓝 c) :=
    hratio.congr fun n ↦ (EReal.coe_div (b n) (b (n + 1))).symm
  have hev_ne : ∀ᶠ n in atTop, b n - b (n + 1) ≠ 0 := by
    have hopen : ({(1 : EReal)}ᶜ : Set EReal) ∈ 𝓝 c := isOpen_compl_singleton.mem_nhds hc
    filter_upwards [hratio'.eventually hopen] with n hn hsub
    apply hn
    have hEq : b n = b (n + 1) := sub_eq_zero.mp hsub
    rw [Set.mem_singleton_iff, hEq, div_self (hb (n + 1)), EReal.coe_one]
  refine ⟨hev_ne, ?_⟩
  cases c using EReal.rec with
  | coe r =>
    have hr : r ≠ 1 := by
      intro hr1
      apply hc
      simp [hr1]
    exact tendsto_sub_div_sub_of_tendsto_div_of_ratio_tendsto hb hab
      (EReal.tendsto_coe.mp hratio') hr
  | top =>
    exact tendsto_sub_div_sub_of_tendsto_div_of_ratio_atTop hb hab
      (EReal.tendsto_coe_nhds_top_iff.mp hratio')
  | bot =>
    have hbot : Tendsto (fun n ↦ b n / b (n + 1)) atTop atBot :=
      EReal.tendsto_coe_nhds_bot_iff.mp hratio'
    have hneg_top : Tendsto (fun n ↦ -(b n / b (n + 1))) atTop atTop :=
      tendsto_neg_atBot_atTop.comp hbot
    have hinv : Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ -((-(b n / b (n + 1)))⁻¹)) atTop (𝓝 (-0)) :=
        (tendsto_inv_atTop_zero.comp hneg_top).neg
      rw [neg_zero] at h0
      refine h0.congr fun n ↦ ?_
      rw [inv_neg, neg_neg, inv_div]
    have hnum : Tendsto (fun n ↦ a n / b n - (b (n + 1) / b n) * (a (n + 1) / b (n + 1)))
        atTop (𝓝 (L - 0 * L)) :=
      hab.sub (hinv.mul (hab.comp (tendsto_add_atTop_nat 1)))
    have hden : Tendsto (fun n ↦ 1 - b (n + 1) / b n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hquot : Tendsto
        (fun n ↦ (a n / b n - (b (n + 1) / b n) * (a (n + 1) / b (n + 1))) /
          (1 - b (n + 1) / b n))
        atTop (𝓝 ((L - 0 * L) / (1 - 0))) :=
      hnum.div hden (by norm_num)
    have hlim : (L - 0 * L) / (1 - 0) = L := by ring
    rw [hlim] at hquot
    refine hquot.congr fun n ↦ ?_
    have hbn : b n ≠ 0 := hb n
    have hbn1 : b (n + 1) ≠ 0 := hb (n + 1)
    have h1 : a n / b n - (b (n + 1) / b n) * (a (n + 1) / b (n + 1)) =
        (a n - a (n + 1)) / b n := by
      field_simp [hbn, hbn1]
    have h2 : 1 - b (n + 1) / b n = (b n - b (n + 1)) / b n := by
      field_simp [hbn]
    rw [h1, h2, div_div_div_cancel_right₀ hbn]

/-- Vector-valued converse Stolz–Cesàro ratio theorem for rapidly decaying scalar denominators:
in any real normed space `E`, if `b n ≠ 0` for all `n`, `(b n)⁻¹ • a n → L`, and
`b n / b (n + 1) → +∞`, then `b n - b (n + 1) ≠ 0` eventually and the rescaled consecutive
differences `(b n - b (n + 1))⁻¹ • (a n - a (n + 1))` converge to `L`. -/
theorem cbf_converse_stolz_cesaro_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {b : ℕ → ℝ} {L : E}
    (hb : ∀ n, b n ≠ 0)
    (hab : Tendsto (fun n ↦ (b n)⁻¹ • a n) atTop (𝓝 L))
    (hratio : Tendsto (fun n ↦ b n / b (n + 1)) atTop atTop) :
    (∀ᶠ n in atTop, b n - b (n + 1) ≠ 0) ∧
      Tendsto (fun n ↦ (b n - b (n + 1))⁻¹ • (a n - a (n + 1))) atTop (𝓝 L) := by
  refine ⟨?_, Filter.tendsto_inv_sub_smul_sub_of_tendsto_inv_smul_of_ratio_atTop hb hab hratio⟩
  filter_upwards [hratio.eventually_gt_atTop 1] with n hn hsub
  have hEq : b n = b (n + 1) := sub_eq_zero.mp hsub
  rw [hEq, div_self (hb (n + 1))] at hn
  exact lt_irrefl 1 hn

/-- Taylor's generalized L'Hôpital rule for right-hand `0 / 0` indeterminate forms on `(a, b)`:
if `a < b`, `f` is differentiable on `(a, b)`, `deriv g` vanishes nowhere on `(a, b)`, and both `f`
and `g` converge to `0` as `t → a⁺`, then `g` vanishes nowhere on `(a, b)` and the full `EReal`
inequality chain `liminf (f'/g') ≤ liminf (f/g) ≤ limsup (f/g) ≤ limsup (f'/g')` holds as `t → a⁺`.
-/
theorem cbf_generalized_lhopital_zero_right {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b)
    (hdf : DifferentiableOn ℝ f (Ioo a b))
    (hg' : ∀ t ∈ Ioo a b, deriv g t ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0)) :
    (∀ t ∈ Ioo a b, g t ≠ 0) ∧
      Filter.liminf (fun t ↦ (deriv f t / deriv g t : EReal)) (𝓝[>] a) ≤
        Filter.liminf (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ∧
      Filter.liminf (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ≤
        Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ∧
      Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ≤
        Filter.limsup (fun t ↦ (deriv f t / deriv g t : EReal)) (𝓝[>] a) := by
  have hdg_at : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t := fun t ht ↦
    by_contradiction fun h ↦ hg' t ht (deriv_zero_of_not_differentiableAt h)
  have hg_ne : ∀ t ∈ Ioo a b, g t ≠ 0 :=
    ne_zero_on_Ioo_of_deriv_ne_zero (fun t ht ↦ (hdg_at t ht).hasDerivAt) hg' hga
  obtain ⟨h1, h3⟩ := deriv.lhopital_zero_right_liminf_le_limsup hab hdf hg' hfa hga
  exact ⟨hg_ne, h1, Filter.liminf_le_limsup, h3⟩

end AppendixLemmas

/-! ### 2. Ray-derivative vanishing lemma along unbounded directions -/

section AppendixLemmaA3

variable {n m : ℕ}
  {X D : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set ℝ} {α : ℝ → ℝ}

private lemma hasDerivAt_norm_of_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {γ' : E} {t : ℝ} (hγ : HasDerivAt γ γ' t) (hne : γ t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖γ s‖) ⟪γ', (‖γ t‖⁻¹) • γ t⟫_ℝ t := by
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).comp t hγ.norm_sq
  have hfn : ((fun x : ℝ ↦ √x) ∘ fun s : ℝ ↦ ‖γ s‖ ^ 2) = fun s : ℝ ↦ ‖γ s‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfn] at hcomp
  convert hcomp using 1
  rw [Real.sqrt_sq (norm_nonneg _), real_inner_smul_right, real_inner_comm]
  have hnpos : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  field_simp [hnpos]

private lemma tendsto_inv_smul_nhdsGT_zero_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} {w : E}
    (h0 : φ 0 = 0) (hd : HasDerivAt φ w 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • φ t) (𝓝[>] 0) (𝓝 w) :=
  ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)).congr fun t ↦ by
    rw [slope_def_module, h0, sub_zero, sub_zero]

/-- If `h ∈ C²(X)` is a Control Barrier Function on `D`, `f` and each `g i` are differentiable at
`xBar ∈ cbfDiscontSet X f g h ∩ X`, `α` is differentiable at `0`, the ray `xBar + t • v` lies in `D`
for sufficiently small `t > 0`, and
`Filter.limsup (fun t ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤`,
then `cbfBetaGMap g h xBar v = 0`. -/
theorem cbfBetaGMap_eq_zero_of_limsup_ray_eq_top
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hray_D : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ D)
    (hlim : Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤) :
    cbfBetaGMap g h xBar v = 0 := by
  by_contra hL_ne
  obtain ⟨hh0, hN0, hG0⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xBar + t • v
  have hγ0 : γ 0 = xBar := by simp [γ]
  have hγ_deriv : HasDerivAt γ v 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xBar
  have hN_deriv : HasDerivAt (cbfDriftMargin f h α ∘ γ) ⟪cbfBetaDrift f h α xBar, v⟫_ℝ 0 := by
    have hfd : HasFDerivAt (cbfDriftMargin f h α) (innerSL ℝ (cbfBetaDrift f h α xBar)) (γ 0) := by
      rw [hγ0]
      exact hasFDerivAt_cbfDriftMargin hcbf.isOpen_domain hxBar_X hh hf (by rwa [hh0])
    simpa only [innerSL_apply_apply] using hfd.comp_hasDerivAt 0 hγ_deriv
  have hG_deriv : HasDerivAt (fun t : ℝ ↦ gradG g h (γ t)) (cbfBetaGMap g h xBar v) 0 := by
    have hfd : HasFDerivAt (gradG g h) (cbfBetaGCLM g h xBar) (γ 0) := by
      rw [hγ0]
      exact hasFDerivAt_gradG hcbf.isOpen_domain hxBar_X hh hg
    have hc := hfd.comp_hasDerivAt 0 hγ_deriv
    rwa [cbfBetaGCLM_apply] at hc
  have hN_slope : Tendsto (fun t : ℝ ↦ (-cbfDriftMargin f h α (γ t)) / t) (𝓝[>] 0)
      (𝓝 (-⟪cbfBetaDrift f h α xBar, v⟫_ℝ)) := by
    have hpos_slope : Tendsto (fun t : ℝ ↦ cbfDriftMargin f h α (γ t) / t) (𝓝[>] 0)
        (𝓝 ⟪cbfBetaDrift f h α xBar, v⟫_ℝ) :=
      (tendsto_inv_smul_nhdsGT_zero_of_hasDerivAt
        (by rw [Function.comp_apply, hγ0, hN0]) hN_deriv).congr
        fun t ↦ by rw [Function.comp_apply, smul_eq_mul, inv_mul_eq_div]
    exact hpos_slope.neg.congr fun t ↦ (neg_div _ _).symm
  have hG_slope : Tendsto (fun t : ℝ ↦ ‖gradG g h (γ t)‖ / t) (𝓝[>] 0)
      (𝓝 ‖cbfBetaGMap g h xBar v‖) := by
    refine ((tendsto_inv_smul_nhdsGT_zero_of_hasDerivAt (by rw [hγ0, hG0]) hG_deriv).norm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div]
  have hL_pos : 0 < ‖cbfBetaGMap g h xBar v‖ := norm_pos_iff.mpr hL_ne
  have hquot : Tendsto (fun t : ℝ ↦ (-cbfDriftMargin f h α (γ t)) / ‖gradG g h (γ t)‖) (𝓝[>] 0)
      (𝓝 ((-⟪cbfBetaDrift f h α xBar, v⟫_ℝ) / ‖cbfBetaGMap g h xBar v‖)) := by
    refine (hN_slope.div hG_slope hL_pos.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_div_div_cancel_right₀ ht.ne' _ _
  let B : ℝ := |(-⟪cbfBetaDrift f h α xBar, v⟫_ℝ) / ‖cbfBetaGMap g h xBar v‖| + 1
  have hB_pos : 0 < B := by positivity
  have hlt_B : (-⟪cbfBetaDrift f h α xBar, v⟫_ℝ) / ‖cbfBetaGMap g h xBar v‖ < B :=
    lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  have hlimsup_le : Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h α (γ t)‖ : EReal)) (𝓝[>] 0) ≤ (B : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hray_D, hquot.eventually (Iio_mem_nhds hlt_B)] with t htD htB
    refine EReal.coe_le_coe_iff.mpr ?_
    rcases le_or_gt 0 (cbfDriftMargin f h α (γ t)) with hnn | hneg
    · rw [minNormSafeController_of_nonneg hnn, norm_zero]
      exact hB_pos.le
    · rw [norm_minNormSafeController_of_neg hcbf (mem_nonzeroControlSet_iff.mpr ⟨htD, hneg⟩)]
      exact htB.le
  rw [hlim] at hlimsup_le
  exact not_lt_of_ge hlimsup_le (EReal.coe_lt_top B)

/-- Let `h ∈ C²(X)` be a Control Barrier Function on `D`, with `f` differentiable at
`xBar ∈ cbfDiscontSet X f g h ∩ X`, each `g i` continuously differentiable (`C¹`) at `xBar`, `α`
differentiable at `0`, and the ray `xBar + t • v` lying in `D` for sufficiently small `t > 0`. If
`Filter.limsup (fun t ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤`,
then there exists a positive sequence `tSeq → 0` satisfying
`xBar + tSeq k • v ∈ nonzeroControlSet f h α D` for all `k` at which
`s ↦ ‖gradG g h (xBar + s • v)‖` is differentiable and its derivative converges to `0`. -/
theorem exists_seq_deriv_norm_gradG_tendsto_zero
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : DifferentiableAt ℝ f xBar) (hg : ∀ i : Fin m, ContDiffAt ℝ 1 (g i) xBar)
    (hα : DifferentiableAt ℝ α 0)
    (hray_D : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ D)
    (hlim : Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤) :
    ∃ tSeq : ℕ → ℝ,
      (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧
      (∀ k, xBar + tSeq k • v ∈ nonzeroControlSet f h α D) ∧
      (∀ k, HasDerivAt (fun s : ℝ ↦ ‖gradG g h (xBar + s • v)‖)
        ⟪cbfBetaGMap g h (xBar + tSeq k • v) v,
          (‖gradG g h (xBar + tSeq k • v)‖⁻¹) • gradG g h (xBar + tSeq k • v)⟫_ℝ
        (tSeq k)) ∧
      Tendsto (fun k ↦ ⟪cbfBetaGMap g h (xBar + tSeq k • v) v,
        (‖gradG g h (xBar + tSeq k • v)‖⁻¹) • gradG g h (xBar + tSeq k • v)⟫_ℝ)
        atTop (𝓝 0) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xBar + t • v
  have hγ0 : γ 0 = xBar := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const v).const_add xBar
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_tend0 : Tendsto γ (𝓝 0) (𝓝 xBar) := by
    have ht : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγ_cont.continuousAt.tendsto
    rwa [hγ0] at ht
  have hL_zero : cbfBetaGMap g h xBar v = 0 :=
    cbfBetaGMap_eq_zero_of_limsup_ray_eq_top hcbf hh hxBar hxBar_X hf
      (fun i ↦ (hg i).differentiableAt one_ne_zero) hα hray_D hlim
  have hgood_nhds : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ X ∧ ∀ i : Fin m, ContDiffAt ℝ 1 (g i) (γ t) :=
    hγ_tend0.eventually (Eventually.and (hcbf.isOpen_domain.mem_nhds hxBar_X)
      (eventually_all.mpr fun i ↦ (hg i).eventually (by simp)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hray_D
  let δ₀ : ℝ := min δ₁ δ₂ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hδ₀_lt₁ : δ₀ < δ₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
  have hδ₀_lt₂ : δ₀ < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
  have hex_seq : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < min δ₀ (1 / ((k : ℝ) + 1)) ∧
      ((k : ℝ) + 1) < ‖minNormSafeController f g h α (γ t)‖ := fun k ↦ by
    by_contra hno
    push Not at hno
    have hr_pos : 0 < min δ₀ (1 / ((k : ℝ) + 1)) := lt_min hδ₀_pos (by positivity)
    have hle : Filter.limsup
        (fun t : ℝ ↦ (‖minNormSafeController f g h α (γ t)‖ : EReal)) (𝓝[>] 0) ≤
        (((k : ℝ) + 1 : ℝ) : EReal) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
      exact EReal.coe_le_coe_iff.mpr (hno t ht.1 ht.2)
    rw [hlim] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top ((k : ℝ) + 1))
  choose tSeq ht_pos ht_lt ht_norm using hex_seq
  have ht_lt_δ₀ : ∀ k, tSeq k < δ₀ := fun k ↦ (ht_lt k).trans_le (min_le_left _ _)
  have ht_zero : Tendsto tSeq atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ht_pos k).le)
      (fun k ↦ ((ht_lt k).trans_le (min_le_right _ _)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_D : ∀ k, γ (tSeq k) ∈ D := fun k ↦ hδ₂ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)]
    exact (ht_lt_δ₀ k).trans hδ₀_lt₂, ht_pos k⟩
  have ht_nz : ∀ k, γ (tSeq k) ∈ nonzeroControlSet f h α D := fun k ↦ by
    refine mem_nonzeroControlSet_iff.mpr ⟨ht_D k, by_contra fun hnn ↦ ?_⟩
    have hlt := ht_norm k
    rw [minNormSafeController_of_nonneg (not_lt.mp hnn), norm_zero] at hlt
    linarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
  have ht_deriv : ∀ k, HasDerivAt (fun s : ℝ ↦ ‖gradG g h (γ s)‖)
      ⟪cbfBetaGMap g h (γ (tSeq k)) v,
        (‖gradG g h (γ (tSeq k))‖⁻¹) • gradG g h (γ (tSeq k))⟫_ℝ (tSeq k) := fun k ↦ by
    obtain ⟨htX, hgt⟩ := hδ₁ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)]
      exact (ht_lt_δ₀ k).trans hδ₀_lt₁)
    have hvec := (hasFDerivAt_gradG hcbf.isOpen_domain htX hh
      fun i ↦ (hgt i).differentiableAt one_ne_zero).comp_hasDerivAt (tSeq k) (hγ_deriv (tSeq k))
    rw [cbfBetaGCLM_apply] at hvec
    exact hasDerivAt_norm_of_ne_zero hvec (gradG_ne_zero_of_mem_nonzeroControlSet hcbf (ht_nz k))
  have hβ_tend : Tendsto (fun k ↦ cbfBetaGMap g h (γ (tSeq k)) v) atTop (𝓝 0) := by
    have hcont_at : ContinuousAt (fun x ↦ cbfBetaGMap g h x v) xBar :=
      continuousAt_cbfBetaGMap_of_contDiffAt hcbf.isOpen_domain hxBar_X hh hg
    have ht : Tendsto (fun k ↦ cbfBetaGMap g h (γ (tSeq k)) v) atTop
        (𝓝 (cbfBetaGMap g h xBar v)) :=
      hcont_at.tendsto.comp (hγ_tend0.comp ht_zero)
    rwa [hL_zero] at ht
  refine ⟨tSeq, ht_pos, ht_zero, ht_nz, ht_deriv, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp hβ_tend)
  have hpos : 0 < ‖gradG g h (γ (tSeq k))‖ :=
    norm_pos_iff.mpr (gradG_ne_zero_of_mem_nonzeroControlSet hcbf (ht_nz k))
  calc
    ‖⟪cbfBetaGMap g h (γ (tSeq k)) v,
        (‖gradG g h (γ (tSeq k))‖⁻¹) • gradG g h (γ (tSeq k))⟫_ℝ‖
      ≤ ‖cbfBetaGMap g h (γ (tSeq k)) v‖ *
          ‖(‖gradG g h (γ (tSeq k))‖⁻¹) • gradG g h (γ (tSeq k))‖ :=
        norm_inner_le_norm _ _
    _ = ‖cbfBetaGMap g h (γ (tSeq k)) v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
          mul_one]

private lemma constant_sign_on_Ioo_of_abs_ge {G' : ℝ → ℝ} {a b c : ℝ}
    (hc : 0 < c) (hab : a < b) (hcont : ContinuousOn G' (Ioo a b))
    (hlb : ∀ u ∈ Ioo a b, c ≤ |G' u|) :
    (∀ u ∈ Ioo a b, c ≤ G' u) ∨ (∀ u ∈ Ioo a b, G' u ≤ -c) := by
  have hne : ∀ u ∈ Ioo a b, G' u ≠ 0 := fun u hu h0 ↦ by
    have h := hlb u hu
    rw [h0, abs_zero] at h
    linarith
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne ((a + b) / 2) ht₀) with ht_neg | ht_pos
  · right
    intro u hu
    have hu_neg : G' u < 0 := by_contra fun hu_nn ↦ by
      have hu_pos : 0 < G' u := lt_of_le_of_ne (not_lt.mp hu_nn) (hne u hu).symm
      obtain ⟨w, hw, hw0⟩ :=
        ((isPreconnected_Ioo.image G' hcont).Icc_subset ⟨(a + b) / 2, ht₀, rfl⟩ ⟨u, hu, rfl⟩)
          ⟨ht_neg.le, hu_pos.le⟩
      exact hne w hw hw0
    have h := hlb u hu
    rw [abs_of_neg hu_neg] at h
    linarith
  · left
    intro u hu
    have hu_pos : 0 < G' u := by_contra fun hu_np ↦ by
      have hu_neg : G' u < 0 := lt_of_le_of_ne (not_lt.mp hu_np) (hne u hu)
      obtain ⟨w, hw, hw0⟩ :=
        ((isPreconnected_Ioo.image G' hcont).Icc_subset ⟨u, hu, rfl⟩ ⟨(a + b) / 2, ht₀, rfl⟩)
          ⟨hu_neg.le, ht_pos.le⟩
      exact hne w hw hw0
    have h := hlb u hu
    rwa [abs_of_pos hu_pos] at h

private lemma ratio_le_of_bounds {num den M c L : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hL : 0 < L) (hnum : num ≤ M * L) (hden : c * L ≤ den) :
    num / den ≤ M / c := by
  have hden_pos : 0 < den := lt_of_lt_of_le (mul_pos hc hL) hden
  calc
    num / den ≤ (M * L) / (c * L) := by
      refine (div_le_div_iff₀ hden_pos (mul_pos hc hL)).mpr ?_
      calc
        num * (c * L) ≤ (M * L) * (c * L) := mul_le_mul_of_nonneg_right hnum (mul_pos hc hL).le
        _ ≤ M * L * den := mul_le_mul_of_nonneg_left hden (mul_nonneg hM hL.le)
    _ = M / c := mul_div_mul_right M c hL.ne'

private lemma neg_excursion_mvt_bound
    {N N' G G' : ℝ → ℝ} {δ M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hN0 : N 0 = 0)
    (hN_cont : ContinuousOn N (Icc 0 δ)) (hG_cont : ContinuousOn G (Icc 0 δ))
    (hG_nn : ∀ t ∈ Icc 0 δ, 0 ≤ G t)
    (hN_deriv : ∀ t ∈ Ioo 0 δ, HasDerivAt N (N' t) t) (hN'_bound : ∀ t ∈ Ioo 0 δ, |N' t| ≤ M)
    (hG_deriv : ∀ t ∈ Ioo 0 δ, N t < 0 → HasDerivAt G (G' t) t)
    (hG'_cont : ∀ t ∈ Ioo 0 δ, N t < 0 → ContinuousAt G' t)
    (hG'_lb : ∀ t ∈ Ioo 0 δ, N t < 0 → c ≤ |G' t|)
    {t_pos : ℝ} (ht_pos : t_pos ∈ Ioo 0 δ) (hNt_pos : 0 ≤ N t_pos)
    {t : ℝ} (ht : t ∈ Ioo 0 t_pos) (hNt : N t < 0) :
    -N t / G t ≤ M / c := by
  have ht_lt_δ : t < δ := ht.2.trans ht_pos.2
  let S₀ : Set ℝ := {s ∈ Icc 0 t | 0 ≤ N s}
  have hS₀_closed : IsClosed S₀ :=
    (hN_cont.mono (Icc_subset_Icc le_rfl ht_lt_δ.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  set s₀ : ℝ := sSup S₀
  have hS₀_bdd : BddAbove S₀ := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hs₀_mem : s₀ ∈ S₀ := hS₀_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1.le⟩, hN0.ge⟩ hS₀_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun hEq ↦ by
    linarith [hEq ▸ hs₀_mem.2, hNt]
  have hN_neg_left : ∀ u ∈ Ioc s₀ t, N u < 0 := fun u hu ↦ by_contra fun hge ↦
    not_lt_of_ge (le_csSup hS₀_bdd ⟨⟨hs₀_mem.1.1.trans hu.1.le, hu.2⟩, not_lt.mp hge⟩) hu.1
  have hNs₀ : N s₀ = 0 := by
    refine le_antisymm ?_ hs₀_mem.2
    have : (𝓝[Ioc s₀ t] s₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]
      infer_instance
    exact le_of_tendsto ((hN_cont s₀ ⟨hs₀_mem.1.1, hs₀_lt.le.trans ht_lt_δ.le⟩).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs₀_mem.1.1 ht_lt_δ.le)))
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hN_neg_left u hu).le)
  let S₁ : Set ℝ := {s ∈ Icc t t_pos | 0 ≤ N s}
  have hS₁_closed : IsClosed S₁ :=
    (hN_cont.mono (Icc_subset_Icc ht.1.le ht_pos.2.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have hS₁_bdd : BddBelow S₁ := ⟨t, fun _ hs ↦ hs.1.1⟩
  set s₁ : ℝ := sInf S₁
  have hs₁_mem : s₁ ∈ S₁ := hS₁_closed.csInf_mem ⟨t_pos, ⟨ht.2.le, le_rfl⟩, hNt_pos⟩ hS₁_bdd
  have hs₁_le_δ : s₁ ≤ δ := hs₁_mem.1.2.trans ht_pos.2.le
  have ht_lt_s₁ : t < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun hEq ↦ by
    linarith [hEq ▸ hs₁_mem.2, hNt]
  have hN_neg_right : ∀ u ∈ Ico t s₁, N u < 0 := fun u hu ↦ by_contra fun hge ↦
    not_lt_of_ge (csInf_le hS₁_bdd ⟨⟨hu.1, hu.2.le.trans hs₁_mem.1.2⟩, not_lt.mp hge⟩) hu.2
  have hNs₁ : N s₁ = 0 := by
    refine le_antisymm ?_ hs₁_mem.2
    have : (𝓝[Ico t s₁] s₁).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht_lt_s₁]
      infer_instance
    exact le_of_tendsto ((hN_cont s₁ ⟨ht.1.le.trans ht_lt_s₁.le, hs₁_le_δ⟩).mono
      (Ico_subset_Icc_self.trans (Icc_subset_Icc ht.1.le hs₁_le_δ)))
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hN_neg_right u hu).le)
  have hN_neg_Ioo : ∀ u ∈ Ioo s₀ s₁, N u < 0 := fun u hu ↦
    (le_or_gt u t).elim (fun hle ↦ hN_neg_left u ⟨hu.1, hle⟩)
      (fun hgt ↦ hN_neg_right u ⟨hgt.le, hu.2⟩)
  have hIoo_sub : Ioo s₀ s₁ ⊆ Ioo 0 δ := Ioo_subset_Ioo hs₀_mem.1.1 hs₁_le_δ
  rcases constant_sign_on_Ioo_of_abs_ge hc (hs₀_lt.trans ht_lt_s₁)
      (fun u hu ↦ (hG'_cont u (hIoo_sub hu) (hN_neg_Ioo u hu)).continuousWithinAt)
      (fun u hu ↦ hG'_lb u (hIoo_sub hu) (hN_neg_Ioo u hu)) with hpos_all | hneg_all
  · obtain ⟨ξ₁, hξ₁, hN_mvt⟩ := exists_hasDerivAt_eq_slope N N' hs₀_lt
      (hN_cont.mono (Icc_subset_Icc hs₀_mem.1.1 ht_lt_δ.le))
      (fun u hu ↦ hN_deriv u (Ioo_subset_Ioo hs₀_mem.1.1 ht_lt_δ.le hu))
    obtain ⟨ξ₂, hξ₂, hG_mvt⟩ := exists_hasDerivAt_eq_slope G G' hs₀_lt
      (hG_cont.mono (Icc_subset_Icc hs₀_mem.1.1 ht_lt_δ.le))
      (fun u hu ↦ hG_deriv u (Ioo_subset_Ioo hs₀_mem.1.1 ht_lt_δ.le hu)
        (hN_neg_left u ⟨hu.1, hu.2.le⟩))
    have hlen : 0 < t - s₀ := sub_pos.mpr hs₀_lt
    have hN_le : -N t ≤ M * (t - s₀) := by
      have h1 : N t = N' ξ₁ * (t - s₀) := by
        have := (eq_div_iff hlen.ne').mp hN_mvt
        rw [hNs₀, sub_zero] at this
        exact this.symm
      have hneg_le : -N' ξ₁ ≤ M := by
        linarith [neg_abs_le (N' ξ₁), hN'_bound ξ₁ (Ioo_subset_Ioo hs₀_mem.1.1 ht_lt_δ.le hξ₁)]
      calc
        -N t = (-N' ξ₁) * (t - s₀) := by rw [h1]; ring
        _ ≤ M * (t - s₀) := mul_le_mul_of_nonneg_right hneg_le hlen.le
    have hG_ge : c * (t - s₀) ≤ G t := by
      have h1 : G t - G s₀ = G' ξ₂ * (t - s₀) := ((eq_div_iff hlen.ne').mp hG_mvt).symm
      have hGs₀ : 0 ≤ G s₀ := hG_nn s₀ ⟨hs₀_mem.1.1, hs₀_lt.le.trans ht_lt_δ.le⟩
      linarith [mul_le_mul_of_nonneg_right (hpos_all ξ₂ ⟨hξ₂.1, hξ₂.2.trans ht_lt_s₁⟩) hlen.le]
    exact ratio_le_of_bounds hM hc hlen hN_le hG_ge
  · obtain ⟨ξ₁, hξ₁, hN_mvt⟩ := exists_hasDerivAt_eq_slope N N' ht_lt_s₁
      (hN_cont.mono (Icc_subset_Icc ht.1.le hs₁_le_δ))
      (fun u hu ↦ hN_deriv u (Ioo_subset_Ioo ht.1.le hs₁_le_δ hu))
    obtain ⟨ξ₂, hξ₂, hG_mvt⟩ := exists_hasDerivAt_eq_slope G G' ht_lt_s₁
      (hG_cont.mono (Icc_subset_Icc ht.1.le hs₁_le_δ))
      (fun u hu ↦ hG_deriv u (Ioo_subset_Ioo ht.1.le hs₁_le_δ hu)
        (hN_neg_right u ⟨hu.1.le, hu.2⟩))
    have hlen : 0 < s₁ - t := sub_pos.mpr ht_lt_s₁
    have hN_le : -N t ≤ M * (s₁ - t) := by
      have h1 : -N t = N' ξ₁ * (s₁ - t) := by
        have := (eq_div_iff hlen.ne').mp hN_mvt
        rw [hNs₁, zero_sub] at this
        exact this.symm
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hN'_bound ξ₁ (Ioo_subset_Ioo ht.1.le hs₁_le_δ hξ₁))) hlen.le
    have hG_ge : c * (s₁ - t) ≤ G t := by
      have h1 : G s₁ - G t = G' ξ₂ * (s₁ - t) := ((eq_div_iff hlen.ne').mp hG_mvt).symm
      have hGs₁ : 0 ≤ G s₁ := hG_nn s₁ ⟨ht.1.le.trans ht_lt_s₁.le, hs₁_le_δ⟩
      linarith [mul_le_mul_of_nonneg_right (hneg_all ξ₂ ⟨hs₀_lt.trans hξ₂.1, hξ₂.2⟩) hlen.le]
    exact ratio_le_of_bounds hM hc hlen hN_le hG_ge

/-- Proof of the ray-derivative vanishing lemma following the Case 1
(Taylor's generalized L'Hôpital rule `cbf_generalized_lhopital_zero_right`) and Case 2
(maximal negative excursion intervals and Lagrange's mean value theorem) argument under local
`ContDiffAt ℝ 1` smoothness on `f`, `g i`, and `α`. -/
theorem exists_seq_deriv_norm_gradG_tendsto_zero_via_lhopital
    (hcbf : IsCBFOn X f g h s α D) (hh : ContDiffOn ℝ 2 h X)
    {xBar v : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ cbfDiscontSet X f g h) (hxBar_X : xBar ∈ X)
    (hf : ContDiffAt ℝ 1 f xBar) (hg : ∀ i : Fin m, ContDiffAt ℝ 1 (g i) xBar)
    (hα : ContDiffAt ℝ 1 α 0)
    (hray_D : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • v ∈ D)
    (hlim : Filter.limsup
      (fun t : ℝ ↦ (‖minNormSafeController f g h α (xBar + t • v)‖ : EReal)) (𝓝[>] 0) = ⊤) :
    ∃ tSeq : ℕ → ℝ,
      (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧
      (∀ k, xBar + tSeq k • v ∈ nonzeroControlSet f h α D) ∧
      (∀ k, HasDerivAt (fun s : ℝ ↦ ‖gradG g h (xBar + s • v)‖)
        ⟪cbfBetaGMap g h (xBar + tSeq k • v) v,
          (‖gradG g h (xBar + tSeq k • v)‖⁻¹) • gradG g h (xBar + tSeq k • v)⟫_ℝ
        (tSeq k)) ∧
      Tendsto (fun k ↦ ⟪cbfBetaGMap g h (xBar + tSeq k • v) v,
        (‖gradG g h (xBar + tSeq k • v)‖⁻¹) • gradG g h (xBar + tSeq k • v)⟫_ℝ)
        atTop (𝓝 0) := by
  obtain ⟨hh0, hN0, hG0⟩ := cbfDiscontSet_boundary_values hcbf hxBar hxBar_X
  have hα_at : ContDiffAt ℝ 1 α (h xBar) := by rwa [hh0]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xBar + t • v
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const v).const_add xBar
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = xBar := by simp [γ]
  have hγ_tend0 : Tendsto γ (𝓝 0) (𝓝 xBar) := by
    have ht : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγ_cont.continuousAt.tendsto
    rwa [hγ0] at ht
  have hh_contAt : ContinuousAt h xBar :=
    hcbf.contDiffOn.continuousOn.continuousAt (hcbf.isOpen_domain.mem_nhds hxBar_X)
  have hβf_cont := continuousAt_cbfBetaDrift_of_contDiffAt hcbf.isOpen_domain hxBar_X hh hf hα_at
  have hβf_bdd : ∀ᶠ x in 𝓝 xBar,
      |⟪cbfBetaDrift f h α x, v⟫_ℝ| ≤ |⟪cbfBetaDrift f h α xBar, v⟫_ℝ| + 1 :=
    ((hβf_cont.inner continuousAt_const).abs).eventually (ge_mem_nhds (lt_add_one _))
  have hgood_nhds : ∀ᶠ t : ℝ in 𝓝 0,
      γ t ∈ X ∧ ContDiffAt ℝ 1 f (γ t) ∧ (∀ i : Fin m, ContDiffAt ℝ 1 (g i) (γ t)) ∧
      ContDiffAt ℝ 1 α (h (γ t)) ∧
      |⟪cbfBetaDrift f h α (γ t), v⟫_ℝ| ≤ |⟪cbfBetaDrift f h α xBar, v⟫_ℝ| + 1 :=
    hγ_tend0.eventually (Eventually.and (hcbf.isOpen_domain.mem_nhds hxBar_X)
      ((hf.eventually (by simp)).and ((eventually_all.mpr fun i ↦ (hg i).eventually (by simp)).and
        ((hh_contAt.eventually (hα_at.eventually (by simp))).and hβf_bdd))))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hray_D
  let δ₀ : ℝ := min δ₁ δ₂ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hδ₀_lt₁ : δ₀ < δ₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
  have hδ₀_lt₂ : δ₀ < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
  let N : ℝ → ℝ := fun t ↦ cbfDriftMargin f h α (γ t)
  let N' : ℝ → ℝ := fun t ↦ ⟪cbfBetaDrift f h α (γ t), v⟫_ℝ
  let G : ℝ → ℝ := fun t ↦ ‖gradG g h (γ t)‖
  let G' : ℝ → ℝ := fun t ↦ ⟪cbfBetaGMap g h (γ t) v, (‖gradG g h (γ t)‖⁻¹) • gradG g h (γ t)⟫_ℝ
  have hex_small : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < δ₀ / ((k : ℝ) + 1) ∧
      γ t ∈ nonzeroControlSet f h α D ∧ HasDerivAt G (G' t) t ∧ |G' t| < 1 / ((k : ℝ) + 1) := by
    intro k
    by_contra hno
    push Not at hno
    let δ : ℝ := δ₀ / ((k : ℝ) + 1)
    let c : ℝ := 1 / ((k : ℝ) + 1)
    let M : ℝ := |⟪cbfBetaDrift f h α xBar, v⟫_ℝ| + 1
    have hδ_pos : 0 < δ := div_pos hδ₀_pos (by positivity)
    have hc_pos : 0 < c := by positivity
    have hM_nn : 0 ≤ M := by positivity
    have hδ_le₀ : δ ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith)
    have hIcc_good : ∀ t ∈ Icc 0 δ,
        γ t ∈ X ∧ ContDiffAt ℝ 1 f (γ t) ∧ (∀ i : Fin m, ContDiffAt ℝ 1 (g i) (γ t)) ∧
        ContDiffAt ℝ 1 α (h (γ t)) ∧ |N' t| ≤ M := fun t ht ↦ hδ₁ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans hδ_le₀) hδ₀_lt₁)
    have hIoo_D : ∀ t ∈ Ioo 0 δ, γ t ∈ D := fun t ht ↦ hδ₂ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_trans (lt_of_lt_of_le ht.2 hδ_le₀) hδ₀_lt₂, ht.1⟩
    have hN_deriv_Icc : ∀ t ∈ Icc 0 δ, HasDerivAt N (N' t) t := fun t ht ↦ by
      obtain ⟨htX, hft, _, hαt, _⟩ := hIcc_good t ht
      have hd := (hasFDerivAt_cbfDriftMargin hcbf.isOpen_domain htX hh
        (hft.differentiableAt one_ne_zero)
        (hαt.differentiableAt one_ne_zero)).comp_hasDerivAt t (hγ_deriv t)
      simpa only [N, N', Function.comp_def, innerSL_apply_apply] using hd
    have hG_vec_deriv : ∀ t ∈ Icc 0 δ,
        HasDerivAt (fun s : ℝ ↦ gradG g h (γ s)) (cbfBetaGMap g h (γ t) v) t := fun t ht ↦ by
      obtain ⟨htX, _, hgt, _, _⟩ := hIcc_good t ht
      have hd := (hasFDerivAt_gradG hcbf.isOpen_domain htX hh
        fun i ↦ (hgt i).differentiableAt one_ne_zero).comp_hasDerivAt t (hγ_deriv t)
      rwa [cbfBetaGCLM_apply] at hd
    have hG_deriv : ∀ t ∈ Ioo 0 δ, N t < 0 → HasDerivAt G (G' t) t := fun t ht hNt ↦
      hasDerivAt_norm_of_ne_zero (hG_vec_deriv t ⟨ht.1.le, ht.2.le⟩)
        (gradG_ne_zero_of_mem_nonzeroControlSet hcbf
          (mem_nonzeroControlSet_iff.mpr ⟨hIoo_D t ht, hNt⟩))
    have hG'_cont : ∀ t ∈ Ioo 0 δ, N t < 0 → ContinuousAt G' t := fun t ht hNt ↦ by
      obtain ⟨htX, _, hgt, _, _⟩ := hIcc_good t ⟨ht.1.le, ht.2.le⟩
      have hne := gradG_ne_zero_of_mem_nonzeroControlSet hcbf
        (mem_nonzeroControlSet_iff.mpr ⟨hIoo_D t ht, hNt⟩)
      have h2 := (hG_vec_deriv t ⟨ht.1.le, ht.2.le⟩).continuousAt
      have h1 : ContinuousAt (fun s : ℝ ↦ cbfBetaGMap g h (γ s) v) t :=
        ContinuousAt.comp (g := fun x ↦ cbfBetaGMap g h x v)
          (continuousAt_cbfBetaGMap_of_contDiffAt hcbf.isOpen_domain htX hh hgt)
          hγ_cont.continuousAt
      exact h1.inner ((h2.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul h2)
    have hlimsup_le : Filter.limsup
        (fun t : ℝ ↦ (‖minNormSafeController f g h α (γ t)‖ : EReal)) (𝓝[>] 0) ≤
        ((M / c : ℝ) : EReal) := by
      by_cases hall_neg : ∀ t ∈ Ioo 0 δ, N t < 0
      · let negN : ℝ → ℝ := fun s ↦ -N s
        have hnegN_deriv : ∀ t ∈ Icc 0 δ, HasDerivAt negN (-N' t) t := fun t ht ↦ by
          simpa only [negN, Pi.sub_def, zero_sub] using
            (hasDerivAt_const t (0 : ℝ)).sub (hN_deriv_Icc t ht)
        have hdf_negN : DifferentiableOn ℝ negN (Ioo 0 δ) := fun t ht ↦
          (hnegN_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
        have hderiv_G_eq : ∀ t ∈ Ioo 0 δ, deriv G t = G' t := fun t ht ↦
          (hG_deriv t ht (hall_neg t ht)).deriv
        have hderiv_G_ne : ∀ t ∈ Ioo 0 δ, deriv G t ≠ 0 := fun t ht h0 ↦ by
          have hlb := hno t ht.1 ht.2 (mem_nonzeroControlSet_iff.mpr ⟨hIoo_D t ht, hall_neg t ht⟩)
            (hG_deriv t ht (hall_neg t ht))
          rw [← hderiv_G_eq t ht, h0, abs_zero] at hlb
          linarith
        have hnegN_tend0 : Tendsto negN (𝓝[>] 0) (𝓝 0) := by
          have htend : Tendsto negN (𝓝[>] 0) (𝓝 (negN 0)) :=
            ((hnegN_deriv 0 ⟨le_rfl, hδ_pos.le⟩).continuousAt.tendsto).mono_left
              nhdsWithin_le_nhds
          have h0_eq : negN 0 = 0 := by
            dsimp only [negN, N]
            rw [hγ0, hN0, neg_zero]
          rwa [h0_eq] at htend
        have hG_tend0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
          have htend : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
            ((hG_vec_deriv 0 ⟨le_rfl, hδ_pos.le⟩).continuousAt.norm.tendsto).mono_left
              nhdsWithin_le_nhds
          have h0_eq : G 0 = 0 := by
            dsimp only [G]
            rw [hγ0, hG0, norm_zero]
          rwa [h0_eq] at htend
        obtain ⟨_, _, _, hlhop⟩ :=
          cbf_generalized_lhopital_zero_right hδ_pos hdf_negN hderiv_G_ne hnegN_tend0 hG_tend0
        have hu_congr : (fun t : ℝ ↦ (‖minNormSafeController f g h α (γ t)‖ : EReal)) =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ (negN t / G t : EReal) := by
          filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
          rw [norm_minNormSafeController_of_neg hcbf
            (mem_nonzeroControlSet_iff.mpr ⟨hIoo_D t ht, hall_neg t ht⟩)]
          exact EReal.coe_div (negN t) (G t)
        have hderiv_le : Filter.limsup
            (fun t : ℝ ↦ (deriv negN t / deriv G t : EReal)) (𝓝[>] 0) ≤
            ((M / c : ℝ) : EReal) := by
          refine limsup_le_of_le (by isBoundedDefault) ?_
          filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
          have hdN : deriv negN t = -N' t := (hnegN_deriv t ⟨ht.1.le, ht.2.le⟩).deriv
          have hdG : deriv G t = G' t := hderiv_G_eq t ht
          rw [hdN, hdG, ← EReal.coe_div (-N' t) (G' t)]
          refine EReal.coe_le_coe_iff.mpr ?_
          have hN'_le : |N' t| ≤ M := (hIcc_good t ⟨ht.1.le, ht.2.le⟩).2.2.2.2
          have hG'_ge : c ≤ |G' t| :=
            hno t ht.1 ht.2 (mem_nonzeroControlSet_iff.mpr ⟨hIoo_D t ht, hall_neg t ht⟩)
              (hG_deriv t ht (hall_neg t ht))
          have habs_le : |(-N' t) / G' t| ≤ M / c := by
            rw [abs_div, abs_neg]
            exact ratio_le_of_bounds hM_nn hc_pos zero_lt_one (by linarith) (by linarith)
          exact (le_abs_self _).trans habs_le
        exact (Filter.limsup_congr hu_congr).le.trans (hlhop.trans hderiv_le)
      · push Not at hall_neg
        obtain ⟨t_pos, ht_pos, hNt_pos⟩ := hall_neg
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [Ioo_mem_nhdsGT ht_pos.1] with t ht
        refine EReal.coe_le_coe_iff.mpr ?_
        rcases le_or_gt 0 (N t) with hnn | hneg
        · rw [minNormSafeController_of_nonneg hnn, norm_zero]
          exact div_nonneg hM_nn hc_pos.le
        · have ht_Ioo : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans ht_pos.2⟩
          rw [norm_minNormSafeController_of_neg hcbf
            (mem_nonzeroControlSet_iff.mpr ⟨hIoo_D t ht_Ioo, hneg⟩)]
          exact neg_excursion_mvt_bound hM_nn hc_pos (by dsimp only [N]; rw [hγ0]; exact hN0)
            (fun u hu ↦ (hN_deriv_Icc u hu).continuousAt.continuousWithinAt)
            (fun u hu ↦ (hG_vec_deriv u hu).continuousAt.norm.continuousWithinAt)
            (fun _ _ ↦ norm_nonneg _)
            (fun u hu ↦ hN_deriv_Icc u ⟨hu.1.le, hu.2.le⟩)
            (fun u hu ↦ (hIcc_good u ⟨hu.1.le, hu.2.le⟩).2.2.2.2)
            hG_deriv hG'_cont
            (fun u hu hNu ↦ hno u hu.1 hu.2
              (mem_nonzeroControlSet_iff.mpr ⟨hIoo_D u hu, hNu⟩) (hG_deriv u hu hNu))
            ht_pos hNt_pos ht hneg
    rw [hlim] at hlimsup_le
    exact not_lt_of_ge hlimsup_le (EReal.coe_lt_top (M / c))
  choose tSeq ht_pos ht_lt ht_nz ht_deriv ht_G' using hex_small
  refine ⟨tSeq, ht_pos, ?_, ht_nz, ht_deriv, ?_⟩
  · refine squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) ?_
    have h :=
      (tendsto_const_nhds (x := δ₀)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h
    exact h.congr fun k ↦ by ring
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Real.norm_eq_abs, G', γ] using (ht_G' k).le

end AppendixLemmaA3

end Papers.arxiv_2306_07398

end
