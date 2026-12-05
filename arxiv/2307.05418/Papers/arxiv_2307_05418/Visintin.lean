module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2307_05418.EquiIntegrable
import Papers.arxiv_2307_05418.MeasurableNormalCone

/-!
# Extremal Schur Property (Visintin's Theorem) in $L^1$

This module formalizes Appendix A.1 (part 3) of Domínguez Corella and Wachsmuth
(`arXiv:2307.05418`), establishing the localization lemma (`preplemapp`) and Visintin's extremal
Schur property (`Visintinthm`) for compact-convex-valued Effros-measurable multifunctions on an
arbitrary measure space $(X, \mathcal A, \mu)$, together with Visintin's $\sigma$-finite corollary
(`corynq`) and the constant-set specialization used in Section 2.

## Main declarations

* `tendsto_inner_of_tendsto_toWeakSpace_of_normalFrame`: Lemma `preplemapp`, showing that weak
  convergence to $0$ together with a.e. normal-cone membership and a.e. pointwise convergence of
  earlier frame inner products yields $L^1$ convergence of the $i$-th frame inner product to $0$.
* `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints`: Theorem `Visintinthm`, proving
  weak-to-strong convergence in $L^1(X; \mathbb R^m)$ when $f(x) \in \mathrm{ext}\,F(x)$ for
  $\mu$-a.e. $x \in X$ and $F$ is Effros measurable with nonempty compact convex values.
* `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_of_isCompact_convex`,
  `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_sigmaFinite`: arbitrary-measure
  strengthening and $\sigma$-finite specialization for Corollary `corynq`
  (`[Visintin, Corollary 2]`) without assuming Effros measurability of $F$ directly.
* `isEffrosMeasurable_const`, `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_const`:
  Effros measurability of constant sets and the constant-set specialization of Theorem
  `Visintinthm`.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Appendix A.1):
  - Lemma `\label{preplemapp}` (L1224–1246):
    `tendsto_inner_of_tendsto_toWeakSpace_of_normalFrame`.
  - Theorem `\label{Visintinthm}` (L1250–1270):
    `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints`.
  - Corollary `\label{corynq}` (L1080–1082):
    `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_sigmaFinite` (and
    `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_of_isCompact_convex`).
  - Proposition 2.6 (L241–246):
    `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_const`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_05418

section VisintinHelpers

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private lemma lp_one_norm_eq_integral {E : Type*} [NormedAddCommGroup E] {μ : Measure X}
    (u : Lp E 1 μ) : ‖u‖ = ∫ x, ‖(u : X → E) x‖ ∂μ := by
  rw [Lp.norm_def, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]

private lemma integrable_inner_lp_top_one {μ : Measure X}
    (g : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    Integrable (fun x ↦
      ⟪(g : X → EuclideanSpace ℝ (Fin m)) x, (f : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ) μ := by
  have hae : ∀ᵐ x ∂μ, ‖(g : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ ‖g‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (g : X → EuclideanSpace ℝ (Fin m)))] with x hx
    have h1 : ENNReal.ofReal ‖(g : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ ENNReal.ofReal ‖g‖ := by
      simp only [ofReal_norm, Lp.eNorm_def]
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
      exact hx
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).mp h1
  have hbound : ∀ᵐ x ∂μ,
      ‖⟪(g : X → EuclideanSpace ℝ (Fin m)) x, (f : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ‖ ≤
        ‖g‖ * ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ := by
    filter_upwards [hae] with x hx
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine ((memLp_one_iff_integrable.mp (Lp.memLp f)).norm.const_mul ‖g‖).mono' ?_ hbound
  exact (Lp.aestronglyMeasurable g).inner (Lp.aestronglyMeasurable f)

private def innerLpCLM {μ : Measure X} (g : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :
    Lp (EuclideanSpace ℝ (Fin m)) 1 μ →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_one_iff_integrable.mpr (integrable_inner_lp_top_one g f)).toLp
          (fun x ↦ ⟪(g : X → EuclideanSpace ℝ (Fin m)) x,
            (f : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ)
      map_add' := fun f₁ f₂ ↦ by
        have h₁ := memLp_one_iff_integrable.mpr (integrable_inner_lp_top_one g f₁)
        have h₂ := memLp_one_iff_integrable.mpr (integrable_inner_lp_top_one g f₂)
        have h₁₂ := memLp_one_iff_integrable.mpr (integrable_inner_lp_top_one g (f₁ + f₂))
        rw [← h₁.toLp_add h₂]
        refine MemLp.toLp_congr h₁₂ (h₁.add h₂) ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        rw [Pi.add_apply, hx, Pi.add_apply, inner_add_right]
      map_smul' := fun c f ↦ by
        have hf := memLp_one_iff_integrable.mpr (integrable_inner_lp_top_one g f)
        have hcf := memLp_one_iff_integrable.mpr (integrable_inner_lp_top_one g (c • f))
        rw [RingHom.id_apply, ← hf.toLp_const_smul c]
        refine MemLp.toLp_congr hcf (hf.const_smul c) ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [Pi.smul_apply, hx, Pi.smul_apply, real_inner_smul_right, smul_eq_mul] }
    ‖g‖
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hf := memLp_one_iff_integrable.mpr (integrable_inner_lp_top_one g f)
      have hae : ∀ᵐ x ∂μ, ‖(g : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ ‖g‖ := by
        filter_upwards [ae_le_eLpNormEssSup (f := (g : X → EuclideanSpace ℝ (Fin m)))] with x hx
        have h1 : ENNReal.ofReal ‖(g : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ ENNReal.ofReal ‖g‖ := by
          simp only [ofReal_norm, Lp.eNorm_def]
          rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
          exact hx
        exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).mp h1
      have hbound : ∀ᵐ x ∂μ,
          ‖⟪(g : X → EuclideanSpace ℝ (Fin m)) x, (f : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ‖ ≤
            ‖g‖ * ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ := by
        filter_upwards [hae] with x hx
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      rw [lp_one_norm_eq_integral, lp_one_norm_eq_integral, ← integral_const_mul]
      calc ∫ x, ‖(hf.toLp _ : X → ℝ) x‖ ∂μ
          = ∫ x, ‖⟪(g : X → EuclideanSpace ℝ (Fin m)) x,
              (f : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ‖ ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hf.coeFn_toLp] with x hx
            rw [hx]
        _ ≤ ∫ x, ‖g‖ * ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ :=
            integral_mono_ae (integrable_inner_lp_top_one g f).norm
              ((memLp_one_iff_integrable.mp (Lp.memLp f)).norm.const_mul ‖g‖) hbound

private lemma innerLpCLM_coeFn {μ : Measure X} (g : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)
    (f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    ((innerLpCLM g f : Lp ℝ 1 μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ ⟪(g : X → EuclideanSpace ℝ (Fin m)) x, (f : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ :=
  (memLp_one_iff_integrable.mpr (integrable_inner_lp_top_one g f)).coeFn_toLp

private lemma isEffrosMeasurable_image_sub
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_ne : ∀ x, (F x).Nonempty) (hF_closed : ∀ x, IsClosed (F x))
    (hF_meas : IsEffrosMeasurable F)
    {f₀ : X → EuclideanSpace ℝ (Fin m)} (hf₀ : Measurable f₀) :
    IsEffrosMeasurable (fun x ↦ (fun v ↦ v - f₀ x) '' F x) := by
  let σ := castaingSeq hF_ne hF_closed hF_meas
  let σ' : ℕ → X → EuclideanSpace ℝ (Fin m) := fun k x ↦ σ k x - f₀ x
  have hσ'_meas : ∀ k, Measurable (σ' k) := fun k ↦
    (measurable_castaingSeq hF_ne hF_closed hF_meas k).sub hf₀
  intro U hU
  have hpre : SetValuedMap.preimage (fun x ↦ (fun v ↦ v - f₀ x) '' F x) U =
      ⋃ k : ℕ, (σ' k) ⁻¹' U := by
    ext x
    simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, mem_preimage, Set.Nonempty,
      mem_inter_iff]
    constructor
    · rintro ⟨_, ⟨v, hvF, rfl⟩, hvU⟩
      have hopen : IsOpen ((fun w : EuclideanSpace ℝ (Fin m) ↦ w - f₀ x) ⁻¹' U) :=
        hU.preimage (continuous_id.sub continuous_const)
      have hvcl : v ∈ closure (Set.range (fun k ↦ σ k x)) := by
        rw [closure_range_castaingSeq_eq hF_ne hF_closed hF_meas x]
        exact hvF
      obtain ⟨_, ⟨k, rfl⟩, hkU⟩ :=
        (closure_inter_open_nonempty_iff hopen).mp ⟨v, hvcl, hvU⟩
      exact ⟨k, hkU⟩
    · rintro ⟨k, hkU⟩
      exact ⟨σ' k x, ⟨σ k x, castaingSeq_mem hF_ne hF_closed hF_meas k x, rfl⟩, hkU⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ hσ'_meas k hU.measurableSet

private lemma exists_strictMono_ae_tendsto_fin {μ : Measure X} :
    ∀ {k : ℕ} (g : Fin k → ℕ → Lp ℝ 1 μ), (∀ j, Tendsto (g j) atTop (𝓝 0)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ j : Fin k, ∀ᵐ x ∂μ, Tendsto (fun n ↦ (g j (ψ n) : X → ℝ) x) atTop (𝓝 0)
  | 0, _, _ => ⟨id, strictMono_id, fun j ↦ j.elim0⟩
  | k + 1, g, hg => by
    obtain ⟨ψ₁, hψ₁, hprev⟩ :=
      exists_strictMono_ae_tendsto_fin (fun j : Fin k ↦ g j.castSucc) fun j ↦ hg j.castSucc
    have hin : TendstoInMeasure μ
        (fun n ↦ ((g (Fin.last k) (ψ₁ n) : Lp ℝ 1 μ) : X → ℝ)) atTop
        ((0 : Lp ℝ 1 μ) : X → ℝ) :=
      tendstoInMeasure_of_tendsto_Lp ((hg (Fin.last k)).comp hψ₁.tendsto_atTop)
    obtain ⟨ψ₂, hψ₂, hlast0⟩ := hin.exists_seq_tendsto_ae
    have hlast : ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ (g (Fin.last k) (ψ₁ (ψ₂ n)) : X → ℝ) x) atTop (𝓝 0) := by
      filter_upwards [hlast0, Lp.coeFn_zero ℝ 1 μ] with x hx hx0
      simpa only [hx0, Pi.zero_apply] using hx
    refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, fun j ↦ Fin.lastCases hlast (fun j₀ ↦ ?_) j⟩
    exact (hprev j₀).mono fun x hx ↦ hx.comp hψ₂.tendsto_atTop

end VisintinHelpers

section VisintinMain

/-- **Lemma `preplemapp`**: localization of weak-to-strong convergence along an inductive
normal-cone orthonormal frame. If `fSeq n ⇀ 0` weakly in $L^1(X; \mathbb R^m)$,
$f_n(x) \in F(x)$ a.e. with $F(x)$ compact, $-e_k(x) \in N_{F(x) \cap H_k(x)}(0)$ a.e., and
$\langle e_j(x), f_n(x)\rangle \to 0$ a.e. for all $j < i$, then
$\int_X |\langle e_i(x), f_n(x)\rangle|\,d\mu(x) \to 0$. -/
theorem tendsto_inner_of_tendsto_toWeakSpace_of_normalFrame
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_compact : ∀ x, IsCompact (F x))
    {fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hfSeq_mem : ∀ n, ∀ᵐ x ∂μ, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ F x)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (fSeq n))
      atTop (𝓝 0))
    {e : Fin m → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ}
    (he_nc : ∀ᵐ x ∂μ, ∀ k : Fin m, -((e k : X → EuclideanSpace ℝ (Fin m)) x) ∈
      VariationalAnalysis.convexNormalCone
        (F x ∩ {v | ∀ j : Fin m, j < k →
          ⟪(e j : X → EuclideanSpace ℝ (Fin m)) x, v⟫_ℝ = 0}) 0)
    (i : Fin m)
    (hprev : ∀ j : Fin m, j < i → ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ ⟪(e j : X → EuclideanSpace ℝ (Fin m)) x,
        (fSeq n : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |⟪(e i : X → EuclideanSpace ℝ (Fin m)) x,
      (fSeq n : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ| ∂μ) atTop (𝓝 0) := by
  let gSeq : ℕ → Lp ℝ 1 μ := fun n ↦ innerLpCLM (e i) (fSeq n)
  have hweak_g : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (gSeq n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) 0)) := by
    have hcont := (WeakSpace.map (innerLpCLM (e i))).continuous.tendsto 0
    have hlim := hcont.comp hweak
    rw [map_zero] at hlim ⊢
    exact hlim
  have hmem_all : ∀ᵐ x ∂μ, ∀ n : ℕ, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ F x :=
    ae_all_iff.mpr hfSeq_mem
  have hg_ae : ∀ᵐ x ∂μ, ∀ n : ℕ, (gSeq n : X → ℝ) x =
      ⟪(e i : X → EuclideanSpace ℝ (Fin m)) x, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ :=
    ae_all_iff.mpr fun n ↦ innerLpCLM_coeFn (e i) (fSeq n)
  have hprev_all : ∀ᵐ x ∂μ, ∀ j : Fin m, j < i →
      Tendsto (fun n ↦ ⟪(e j : X → EuclideanSpace ℝ (Fin m)) x,
        (fSeq n : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    by_cases hj : j < i
    · exact (hprev j hj).mono fun x hx _ ↦ hx
    · exact ae_of_all _ fun _ h ↦ absurd h hj
  have hliminf : ∀ᵐ x ∂μ, (((0 : Lp ℝ 1 μ) : X → ℝ) x : EReal) ≤
      Filter.liminf (fun n ↦ ((gSeq n : X → ℝ) x : EReal)) atTop := by
    filter_upwards [Lp.coeFn_zero ℝ 1 μ, he_nc, hmem_all, hg_ae, hprev_all] with
      x hx0 hx_nc hx_mem hx_g hx_prev
    rw [hx0, Pi.zero_apply, EReal.coe_zero]
    by_contra! hlt
    obtain ⟨r, hlt_r, hr_neg⟩ := EReal.exists_between_coe_real hlt
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr_neg
    have hfreq : ∃ᶠ n in atTop, ((gSeq n : X → ℝ) x : EReal) < (r : EReal) :=
      Filter.frequently_lt_of_liminf_lt (h := hlt_r)
    have hfreq' : ∃ᶠ n in atTop,
        ⟪(e i : X → EuclideanSpace ℝ (Fin m)) x, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ <
          r := by
      refine hfreq.mono fun n hn ↦ ?_
      rw [← hx_g n]
      exact EReal.coe_lt_coe_iff.mp hn
    obtain ⟨φ, hφ_tendsto, hφ_lt⟩ := Filter.exists_seq_forall_of_frequently hfreq'
    obtain ⟨fx, hfxF, ψ, hψ_mono, hψ_lim⟩ :=
      (hF_compact x).tendsto_subseq fun k ↦ hx_mem (φ k)
    have hfx_H : ∀ j : Fin m, j < i →
        ⟪(e j : X → EuclideanSpace ℝ (Fin m)) x, fx⟫_ℝ = 0 := fun j hj ↦ by
      have h1 : Tendsto (fun l ↦ ⟪(e j : X → EuclideanSpace ℝ (Fin m)) x,
          (fSeq (φ (ψ l)) : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ) atTop (𝓝 0) :=
        (hx_prev j hj).comp (hφ_tendsto.comp hψ_mono.tendsto_atTop)
      have h2 : Tendsto (fun l ↦ ⟪(e j : X → EuclideanSpace ℝ (Fin m)) x,
          (fSeq (φ (ψ l)) : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ) atTop
          (𝓝 ⟪(e j : X → EuclideanSpace ℝ (Fin m)) x, fx⟫_ℝ) :=
        (innerSL ℝ ((e j : X → EuclideanSpace ℝ (Fin m)) x)).continuous.tendsto fx |>.comp hψ_lim
      exact tendsto_nhds_unique h2 h1
    have hinner_ge : 0 ≤ ⟪(e i : X → EuclideanSpace ℝ (Fin m)) x, fx⟫_ℝ := by
      have hnc := (VariationalAnalysis.mem_convexNormalCone_iff.mp (hx_nc i)).2 fx ⟨hfxF, hfx_H⟩
      simpa only [sub_zero, inner_neg_left, neg_nonpos] using hnc
    have hinner_le : ⟪(e i : X → EuclideanSpace ℝ (Fin m)) x, fx⟫_ℝ ≤ r := by
      have h2 : Tendsto (fun l ↦ ⟪(e i : X → EuclideanSpace ℝ (Fin m)) x,
          (fSeq (φ (ψ l)) : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ) atTop
          (𝓝 ⟪(e i : X → EuclideanSpace ℝ (Fin m)) x, fx⟫_ℝ) :=
        (innerSL ℝ ((e i : X → EuclideanSpace ℝ (Fin m)) x)).continuous.tendsto fx |>.comp hψ_lim
      exact le_of_tendsto_of_tendsto' h2 tendsto_const_nhds fun l ↦ (hφ_lt (ψ l)).le
    linarith
  have hg_tendsto : Tendsto gSeq atTop (𝓝 0) :=
    tendsto_of_tendsto_toWeakSpace_of_ae_le_liminf hweak_g hliminf
  have hnorm_tendsto : Tendsto (fun n ↦ ‖gSeq n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using (continuous_norm.tendsto 0).comp hg_tendsto
  have hnorm_eq : ∀ n, ‖gSeq n‖ = ∫ x, |⟪(e i : X → EuclideanSpace ℝ (Fin m)) x,
      (fSeq n : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ| ∂μ := fun n ↦ by
    rw [lp_one_norm_eq_integral (gSeq n)]
    refine integral_congr_ae ?_
    filter_upwards [innerLpCLM_coeFn (e i) (fSeq n)] with x hx
    rw [hx, Real.norm_eq_abs]
  simpa only [hnorm_eq] using hnorm_tendsto

/-- **Theorem `Visintinthm`** (extremal Schur property): on an arbitrary measure space $(X, \mu)$,
if $F : X \twoheadrightarrow \mathbb R^m$ is Effros measurable with nonempty compact convex
values, $f \in L^1(X; \mathbb R^m)$ satisfies $f(x) \in \mathrm{ext}\,F(x)$ for $\mu$-a.e.
$x \in X$, $f_n(x) \in F(x)$ for $\mu$-a.e. $x \in X$, and $f_n \rightharpoonup f$ weakly in
$L^1(X; \mathbb R^m)$, then $f_n \to f$ strongly in $L^1(X; \mathbb R^m)$. -/
theorem tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_meas : IsEffrosMeasurable F)
    (hF_ne : ∀ x, (F x).Nonempty)
    (hF_compact : ∀ x, IsCompact (F x))
    (hF_convex : ∀ x, Convex ℝ (F x))
    {f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hf_ext : ∀ᵐ x ∂μ, (f : X → EuclideanSpace ℝ (Fin m)) x ∈ Set.extremePoints ℝ (F x))
    {fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hfSeq_mem : ∀ n, ∀ᵐ x ∂μ, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ F x)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (fSeq n))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) f))) :
    Tendsto fSeq atTop (𝓝 f) := by
  let vSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ := fun n ↦ fSeq n - f
  have hweak_v : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (vSeq n))
      atTop (𝓝 0) := by
    have hsub := hweak.sub_const (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) f)
    simpa only [vSeq, map_sub, sub_self, map_zero] using hsub
  let f₀ : X → EuclideanSpace ℝ (Fin m) := (f : X → EuclideanSpace ℝ (Fin m))
  have hf₀_meas : Measurable f₀ := (Lp.stronglyMeasurable f).measurable
  let F' : X → Set (EuclideanSpace ℝ (Fin m)) := fun x ↦ (fun v ↦ v - f₀ x) '' F x
  have hF'_meas : IsEffrosMeasurable F' :=
    isEffrosMeasurable_image_sub hF_ne (fun x ↦ (hF_compact x).isClosed) hF_meas hf₀_meas
  have hF'_ne : ∀ x, (F' x).Nonempty := fun x ↦ (hF_ne x).image _
  have hF'_compact : ∀ x, IsCompact (F' x) := fun x ↦
    (hF_compact x).image (continuous_id.sub continuous_const)
  have hF'_convex : ∀ x, Convex ℝ (F' x) := fun x ↦ by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
    refine ⟨a • v₁ + b • v₂, hF_convex x hv₁ hv₂ ha hb hab, ?_⟩
    have hsub : a • (v₁ - f₀ x) + b • (v₂ - f₀ x) = (a • v₁ + b • v₂) - (a + b) • f₀ x := by
      module
    rw [hsub, hab, one_smul]
  have hF'_0 : ∀ᵐ x ∂μ, (0 : EuclideanSpace ℝ (Fin m)) ∈ Set.extremePoints ℝ (F' x) := by
    filter_upwards [hf_ext] with x hx
    refine mem_extremePoints.mpr ⟨⟨f₀ x, extremePoints_subset hx, sub_self (f₀ x)⟩, ?_⟩
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hopen : f₀ x ∈ openSegment ℝ v₁ v₂ := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have heq : a • v₁ + b • v₂ =
          (a • (v₁ - f₀ x) + b • (v₂ - f₀ x)) + (a + b) • f₀ x := by module
      rw [heq, hcomb, hab, one_smul, zero_add]
    obtain ⟨rfl, rfl⟩ := (mem_extremePoints.mp hx).2 v₁ hv₁ v₂ hv₂ hopen
    exact ⟨sub_self _, sub_self _⟩
  have hvSeq_mem : ∀ n, ∀ᵐ x ∂μ, (vSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ F' x := fun n ↦ by
    filter_upwards [hfSeq_mem n, Lp.coeFn_sub (fSeq n) f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact ⟨(fSeq n : X → EuclideanSpace ℝ (Fin m)) x, hx, rfl⟩
  obtain ⟨eFun, heFun_meas, heFun_ae⟩ :=
    exists_measurable_orthonormalFrame_convexNormalCone_ae μ
      hF'_meas hF'_ne hF'_compact hF'_convex hF'_0
  have heFun_memLp : ∀ i : Fin m, MemLp (eFun i) ∞ μ := fun i ↦ by
    refine memLp_top_of_bound (heFun_meas i).aestronglyMeasurable 1 ?_
    filter_upwards [heFun_ae] with x ⟨horth, _⟩
    exact (horth.norm_eq_one i).le
  let eLp : Fin m → Lp (EuclideanSpace ℝ (Fin m)) ∞ μ := fun i ↦ (heFun_memLp i).toLp (eFun i)
  have heLp_ae : ∀ᵐ x ∂μ, ∀ i : Fin m,
      (eLp i : X → EuclideanSpace ℝ (Fin m)) x = eFun i x :=
    ae_all_iff.mpr fun i ↦ (heFun_memLp i).coeFn_toLp
  have heLp_orth : ∀ᵐ x ∂μ,
      Orthonormal ℝ (fun i ↦ (eLp i : X → EuclideanSpace ℝ (Fin m)) x) := by
    filter_upwards [heFun_ae, heLp_ae] with x ⟨horth, _⟩ heq
    simpa only [heq] using horth
  have heLp_nc : ∀ᵐ x ∂μ, ∀ k : Fin m, -((eLp k : X → EuclideanSpace ℝ (Fin m)) x) ∈
      VariationalAnalysis.convexNormalCone
        (F' x ∩ {v | ∀ j : Fin m, j < k →
          ⟪(eLp j : X → EuclideanSpace ℝ (Fin m)) x, v⟫_ℝ = 0}) 0 := by
    filter_upwards [heFun_ae, heLp_ae] with x ⟨_, hnc⟩ heq k
    simpa only [heq] using hnc k
  have hcoord_tendsto : ∀ k : ℕ, ∀ hk : k < m,
      Tendsto (fun n ↦ innerLpCLM (eLp ⟨k, hk⟩) (vSeq n)) atTop (𝓝 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin m := ⟨k, hk⟩
      change Tendsto (fun n ↦ innerLpCLM (eLp i) (vSeq n)) atTop (𝓝 0)
      refine Filter.tendsto_of_subseq_tendsto fun φ hφ_tendsto ↦ ?_
      let g : Fin k → ℕ → Lp ℝ 1 μ := fun j n ↦
        innerLpCLM (eLp ⟨j.1, lt_trans j.2 hk⟩) (vSeq (φ n))
      have hg_tendsto : ∀ j : Fin k, Tendsto (g j) atTop (𝓝 0) := fun j ↦
        (ih j.1 j.2 (lt_trans j.2 hk)).comp hφ_tendsto
      obtain ⟨ψ, hψ_mono, hψ_ae⟩ := exists_strictMono_ae_tendsto_fin g hg_tendsto
      have hprev : ∀ j : Fin m, j < i → ∀ᵐ x ∂μ,
          Tendsto (fun n ↦ ⟪(eLp j : X → EuclideanSpace ℝ (Fin m)) x,
            (vSeq (φ (ψ n)) : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ) atTop (𝓝 0) := by
        intro j hj
        have hcoe : ∀ᵐ x ∂μ, ∀ n : ℕ, (g ⟨j.1, hj⟩ (ψ n) : X → ℝ) x =
            ⟪(eLp j : X → EuclideanSpace ℝ (Fin m)) x,
              (vSeq (φ (ψ n)) : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ :=
          ae_all_iff.mpr fun n ↦ innerLpCLM_coeFn (eLp j) (vSeq (φ (ψ n)))
        filter_upwards [hψ_ae ⟨j.1, hj⟩, hcoe] with x hx hx_coe
        simpa only [hx_coe] using hx
      have h_int_lim := tendsto_inner_of_tendsto_toWeakSpace_of_normalFrame hF'_compact
        (fun n ↦ hvSeq_mem (φ (ψ n)))
        (hweak_v.comp (hφ_tendsto.comp hψ_mono.tendsto_atTop)) heLp_nc i hprev
      refine ⟨ψ, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
      have hnorm_eq : ∀ n, ‖innerLpCLM (eLp i) (vSeq (φ (ψ n)))‖ =
          ∫ x, |⟪(eLp i : X → EuclideanSpace ℝ (Fin m)) x,
            (vSeq (φ (ψ n)) : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ| ∂μ := fun n ↦ by
        rw [lp_one_norm_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [innerLpCLM_coeFn (eLp i) (vSeq (φ (ψ n)))] with x hx
        rw [hx, Real.norm_eq_abs]
      simpa only [hnorm_eq] using h_int_lim
  have hnorm_v_le : ∀ n, ‖vSeq n‖ ≤ ∑ i : Fin m, ‖innerLpCLM (eLp i) (vSeq n)‖ := fun n ↦ by
    rw [lp_one_norm_eq_integral (vSeq n)]
    have hsum_eq : ∑ i : Fin m, ‖innerLpCLM (eLp i) (vSeq n)‖ =
        ∫ x, ∑ i : Fin m, |⟪(eLp i : X → EuclideanSpace ℝ (Fin m)) x,
          (vSeq n : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ| ∂μ := by
      have hint_i : ∀ i : Fin m, Integrable (fun x ↦
          |⟪(eLp i : X → EuclideanSpace ℝ (Fin m)) x,
            (vSeq n : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ|) μ := fun i ↦
        (integrable_inner_lp_top_one (eLp i) (vSeq n)).abs
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lp_one_norm_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [innerLpCLM_coeFn (eLp i) (vSeq n)] with x hx
      rw [hx, Real.norm_eq_abs]
    rw [hsum_eq]
    refine integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp (vSeq n))).norm
      (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_inner_lp_top_one (eLp i) (vSeq n)).abs) ?_
    filter_upwards [heLp_orth] with x horth
    exact norm_le_sum_abs_inner_of_orthonormal horth _
  have hsum_tendsto : Tendsto (fun n ↦ ∑ i : Fin m, ‖innerLpCLM (eLp i) (vSeq n)‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin m, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    exact tendsto_zero_iff_norm_tendsto_zero.mp (hcoord_tendsto i.1 i.2)
  have hv_tendsto : Tendsto vSeq atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
        (fun n ↦ norm_nonneg _) hnorm_v_le)
  simpa only [vSeq, sub_add_cancel, zero_add] using hv_tendsto.add_const f

private def hullSeq {X : Type*} {m : ℕ}
    (h : ℕ → X → EuclideanSpace ℝ (Fin m))
    (α : Σ n : ℕ, Fin (n + 1) → ℕ) (x : X) : EuclideanSpace ℝ (Fin m) :=
  Finset.univ.centerMass (fun i : Fin (α.1 + 1) ↦ (α.2 i : ℝ) + 1) (fun i ↦ h i.1 x)

private lemma measurable_hullSeq {X : Type*} [MeasurableSpace X] {m : ℕ}
    {h : ℕ → X → EuclideanSpace ℝ (Fin m)} (hh : ∀ k, Measurable (h k))
    (α : Σ n : ℕ, Fin (n + 1) → ℕ) : Measurable (hullSeq h α) := by
  have hfun : hullSeq h α = fun x ↦
      (∑ i : Fin (α.1 + 1), ((α.2 i : ℝ) + 1))⁻¹ •
        ∑ i : Fin (α.1 + 1), ((α.2 i : ℝ) + 1) • h i.1 x := rfl
  rw [hfun]
  refine (Finset.measurable_sum Finset.univ fun (i : Fin (α.1 + 1)) _ ↦
    (hh i.1).const_smul ((α.2 i : ℝ) + 1)).const_smul (∑ i : Fin (α.1 + 1), ((α.2 i : ℝ) + 1))⁻¹

private lemma hullSeq_mem {X : Type*} {m : ℕ}
    (h : ℕ → X → EuclideanSpace ℝ (Fin m))
    (α : Σ n : ℕ, Fin (n + 1) → ℕ) (x : X) :
    hullSeq h α x ∈ closure (convexHull ℝ (Set.range fun k ↦ h k x)) := by
  refine subset_closure ?_
  exact Finset.univ.centerMass_mem_convexHull (fun _ _ ↦ by positivity)
    (Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty)
    (fun i _ ↦ mem_range_self i.1)

private lemma isEffrosMeasurable_closedConvexHull_range
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    {h : ℕ → X → EuclideanSpace ℝ (Fin m)} (hh : ∀ k, Measurable (h k)) :
    IsEffrosMeasurable (fun x ↦ closure (convexHull ℝ (Set.range fun k ↦ h k x))) := by
  classical
  have hdense : ∀ x, closure (convexHull ℝ (Set.range fun k ↦ h k x)) ⊆
      closure (Set.range fun α ↦ hullSeq h α x) := fun x ↦ by
    refine closure_minimal ?_ isClosed_closure
    intro y hy
    rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hy
    rw [Finset.affineCombination_eq_linear_combination s (fun k ↦ h k x) w hw1]
    let n : ℕ := s.sup id
    let w' : Fin (n + 1) → ℝ := fun i ↦ if i.1 ∈ s then w i.1 else 0
    have hsub : s ⊆ Finset.range (n + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ by
      by_cases hi : i.1 ∈ s <;> simp [w', hi, hw0]
    have hw'1 : ∑ i : Fin (n + 1), w' i = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ∈ s then w k else 0),
        ← Finset.sum_subset hsub (fun k _ hks ↦ by simp [hks])]
      exact (Finset.sum_congr rfl fun k hk ↦ by simp [hk]).trans hw1
    have hy_eq : ∑ k ∈ s, w k • h k x = ∑ i : Fin (n + 1), w' i • h i.1 x := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k ∈ s then w k else 0) • h k x),
        ← Finset.sum_subset hsub (fun k _ hks ↦ by simp [hks])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    rw [hy_eq, Metric.mem_closure_iff]
    intro ε hε
    let C : ℝ := ((n : ℝ) + 1) * ∑ i : Fin (n + 1), (‖h i.1 x‖ + 1)
    have hC_pos : 0 < C :=
      mul_pos (by positivity) (Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty)
    obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
    have hM_pos : 0 < (M : ℝ) := lt_trans (div_pos hC_pos hε) hM
    let p : Fin (n + 1) → ℕ := fun i ↦ Nat.floor ((M : ℝ) * w' i)
    let α : (Σ k : ℕ, Fin (k + 1) → ℕ) := ⟨n, p⟩
    refine ⟨hullSeq h α x, mem_range_self α, ?_⟩
    dsimp only [α, hullSeq, Finset.centerMass]
    let S : ℝ := ∑ i : Fin (n + 1), ((p i : ℝ) + 1)
    have hS_lower : (M : ℝ) < S := by
      have h1 : ∀ i : Fin (n + 1), (M : ℝ) * w' i < (p i : ℝ) + 1 :=
        fun i ↦ Nat.lt_floor_add_one _
      calc (M : ℝ) = ∑ i : Fin (n + 1), (M : ℝ) * w' i := by rw [← Finset.mul_sum, hw'1, mul_one]
        _ < ∑ i : Fin (n + 1), ((p i : ℝ) + 1) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h1 i
    have hS_upper : S ≤ (M : ℝ) + ((n : ℝ) + 1) := by
      have h2 : ∀ i : Fin (n + 1), (p i : ℝ) + 1 ≤ (M : ℝ) * w' i + 1 := fun i ↦
        add_le_add (Nat.floor_le (mul_nonneg hM_pos.le (hw'0 i))) le_rfl
      calc S ≤ ∑ i : Fin (n + 1), ((M : ℝ) * w' i + 1) := Finset.sum_le_sum fun i _ ↦ h2 i
        _ = (M : ℝ) + ((n : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw'1, mul_one,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    have hS_pos : 0 < S := hM_pos.trans hS_lower
    have hdiff_eq : ∑ i : Fin (n + 1), w' i • h i.1 x -
        S⁻¹ • ∑ i : Fin (n + 1), ((p i : ℝ) + 1) • h i.1 x =
        ∑ i : Fin (n + 1), (w' i - ((p i : ℝ) + 1) / S) • h i.1 x := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_smul, smul_smul, div_eq_inv_mul]
    have hw_bound : ∀ i : Fin (n + 1), |w' i - ((p i : ℝ) + 1) / S| ≤ ((n : ℝ) + 1) / M := by
      intro i
      have hwi1 : w' i ≤ 1 := by
        rw [← hw'1]
        exact Finset.single_le_sum (fun j _ ↦ hw'0 j) (Finset.mem_univ i)
      have hfloor1 : (M : ℝ) * w' i < (p i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfloor2 : (p i : ℝ) + 1 ≤ (M : ℝ) * w' i + 1 :=
        add_le_add (Nat.floor_le (mul_nonneg hM_pos.le (hw'0 i))) le_rfl
      have hnum_ub : w' i * S - ((p i : ℝ) + 1) ≤ w' i * ((n : ℝ) + 1) := by nlinarith [hw'0 i]
      have hnum_lb : -((n : ℝ) + 1) ≤ w' i * S - ((p i : ℝ) + 1) := by
        have : w' i * S - ((p i : ℝ) + 1) ≥ w' i * (M : ℝ) - ((M : ℝ) * w' i + 1) := by
          nlinarith [hw'0 i]
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hnum_abs : |w' i * S - ((p i : ℝ) + 1)| ≤ (n : ℝ) + 1 := by
        refine abs_le.mpr ⟨hnum_lb, ?_⟩
        exact hnum_ub.trans (mul_le_of_le_one_left (by positivity) hwi1)
      have hdiv_eq : w' i - ((p i : ℝ) + 1) / S = (w' i * S - ((p i : ℝ) + 1)) / S := by
        field_simp [hS_pos.ne']
      rw [hdiv_eq, abs_div, abs_of_pos hS_pos]
      exact (div_le_div_of_nonneg_right hnum_abs hS_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hM_pos hS_lower.le)
    rw [dist_eq_norm, hdiff_eq]
    calc ‖∑ i : Fin (n + 1), (w' i - ((p i : ℝ) + 1) / S) • h i.1 x‖
        ≤ ∑ i : Fin (n + 1), ‖(w' i - ((p i : ℝ) + 1) / S) • h i.1 x‖ := norm_sum_le _ _
      _ = ∑ i : Fin (n + 1), |w' i - ((p i : ℝ) + 1) / S| * ‖h i.1 x‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin (n + 1), (((n : ℝ) + 1) / M) * ‖h i.1 x‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_bound i) (norm_nonneg _)
      _ < (((n : ℝ) + 1) / M) * ∑ i : Fin (n + 1), (‖h i.1 x‖ + 1) := by
          rw [← Finset.mul_sum]
          refine mul_lt_mul_of_pos_left ?_ (div_pos (by positivity) hM_pos)
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ lt_add_one _
      _ = C / M := by dsimp only [C]; ring
      _ < ε := by
          rw [div_lt_iff₀ hM_pos, mul_comm]
          exact (div_lt_iff₀ hε).mp hM
  intro U hU
  have hpre : SetValuedMap.preimage
      (fun x ↦ closure (convexHull ℝ (Set.range fun k ↦ h k x))) U =
      ⋃ α : (Σ n : ℕ, Fin (n + 1) → ℕ), (hullSeq h α) ⁻¹' U := by
    ext x
    simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, mem_preimage, Set.Nonempty,
      mem_inter_iff]
    constructor
    · rintro ⟨y, hyK, hyU⟩
      obtain ⟨_, ⟨α, rfl⟩, hαU⟩ :=
        (closure_inter_open_nonempty_iff hU).mp ⟨y, hdense x hyK, hyU⟩
      exact ⟨α, hαU⟩
    · rintro ⟨α, hαU⟩
      exact ⟨hullSeq h α x, hullSeq_mem h α x, hαU⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun α ↦ measurable_hullSeq hh α hU.measurableSet

private lemma isEffrosMeasurable_ite_singleton_zero
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    {N : Set X} [DecidablePred (· ∈ N)] (hN : MeasurableSet N)
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hF : IsEffrosMeasurable F) :
    IsEffrosMeasurable (fun x ↦
      if x ∈ N then ({0} : Set (EuclideanSpace ℝ (Fin m))) else F x) := by
  intro U hU
  by_cases h0U : (0 : EuclideanSpace ℝ (Fin m)) ∈ U
  · have hpre : SetValuedMap.preimage
        (fun x ↦ if x ∈ N then ({0} : Set (EuclideanSpace ℝ (Fin m))) else F x) U =
        N ∪ SetValuedMap.preimage F U := by
      ext x
      by_cases hxN : x ∈ N
      · simp [SetValuedMap.mem_preimage_iff, hxN, h0U]
      · simp [SetValuedMap.mem_preimage_iff, hxN]
    rw [hpre]
    exact hN.union (hF U hU)
  · have hpre : SetValuedMap.preimage
        (fun x ↦ if x ∈ N then ({0} : Set (EuclideanSpace ℝ (Fin m))) else F x) U =
        SetValuedMap.preimage F U \ N := by
      ext x
      by_cases hxN : x ∈ N
      · simp [SetValuedMap.mem_preimage_iff, hxN, h0U]
      · simp [SetValuedMap.mem_preimage_iff, hxN]
    rw [hpre]
    exact (hF U hU).diff hN

/-- Arbitrary-measure strengthening of `[Visintin, Corollary 2]` (`corynq`): if $F(x)$ is
compact and convex for all $x$ (without requiring Effros measurability of $F$, completeness, or
$\sigma$-finiteness of $\mu$), then $f(x) \in \mathrm{ext}\,F(x)$ a.e., $f_n(x) \in F(x)$ a.e.,
and $f_n \rightharpoonup f$ in $L^1$ imply $f_n \to f$ in $L^1$, proved by replacing $F(x)$ off a
measurable null set with the closed convex hull of $\{f(x)\} \cup \{f_n(x)\}_{n \in \mathbb N}$. -/
theorem tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_of_isCompact_convex
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_compact : ∀ x, IsCompact (F x))
    (hF_convex : ∀ x, Convex ℝ (F x))
    {f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hf_ext : ∀ᵐ x ∂μ, (f : X → EuclideanSpace ℝ (Fin m)) x ∈ Set.extremePoints ℝ (F x))
    {fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hfSeq_mem : ∀ n, ∀ᵐ x ∂μ, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ F x)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (fSeq n))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) f))) :
    Tendsto fSeq atTop (𝓝 f) := by
  classical
  let N₀ : Set X := {x | (f : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ (F x)} ∪
    ⋃ n : ℕ, {x | (fSeq n : X → EuclideanSpace ℝ (Fin m)) x ∉ F x}
  have hN₀_zero : μ N₀ = 0 := by
    refine measure_union_null (ae_iff.mp hf_ext) ?_
    exact measure_iUnion_null fun n ↦ ae_iff.mp (hfSeq_mem n)
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hN₀_zero
  let h : ℕ → X → EuclideanSpace ℝ (Fin m) := fun k ↦
    match k with
    | 0 => (f : X → EuclideanSpace ℝ (Fin m))
    | n + 1 => (fSeq n : X → EuclideanSpace ℝ (Fin m))
  have hh_meas : ∀ k, Measurable (h k) := fun k ↦ by
    cases k with
    | zero => exact (Lp.stronglyMeasurable f).measurable
    | succ n => exact (Lp.stronglyMeasurable (fSeq n)).measurable
  let K : X → Set (EuclideanSpace ℝ (Fin m)) := fun x ↦
    if x ∈ N then {0} else closure (convexHull ℝ (Set.range fun k ↦ h k x))
  have hK_meas : IsEffrosMeasurable K :=
    isEffrosMeasurable_ite_singleton_zero hN_meas
      (isEffrosMeasurable_closedConvexHull_range hh_meas)
  have hK_sub : ∀ x, x ∉ N → K x ⊆ F x := fun x hxN ↦ by
    have hxN₀ : x ∉ N₀ := fun hx ↦ hxN (hN_sub hx)
    simp only [N₀, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not] at hxN₀
    simp only [K, hxN, ↓reduceIte]
    refine closure_minimal (convexHull_min ?_ (hF_convex x)) (hF_compact x).isClosed
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact extremePoints_subset hxN₀.1
    | succ n => exact hxN₀.2 n
  have hK_ne : ∀ x, (K x).Nonempty := fun x ↦ by
    by_cases hxN : x ∈ N
    · simp [K, hxN]
    · simp only [K, hxN, ↓reduceIte]
      exact ⟨h 0 x, subset_closure (subset_convexHull ℝ _ (mem_range_self 0))⟩
  have hK_compact : ∀ x, IsCompact (K x) := fun x ↦ by
    by_cases hxN : x ∈ N
    · simp [K, hxN]
    · have hcl : IsClosed (K x) := by simp [K, hxN, isClosed_closure]
      exact (hF_compact x).of_isClosed_subset hcl (hK_sub x hxN)
  have hK_convex : ∀ x, Convex ℝ (K x) := fun x ↦ by
    by_cases hxN : x ∈ N
    · simp [K, hxN, convex_singleton]
    · simp only [K, hxN, ↓reduceIte]
      exact (convex_convexHull ℝ _).closure
  have hae_nN : ∀ᵐ x ∂μ, x ∉ N := compl_mem_ae_iff.mpr hN_zero
  have hf_ext_K : ∀ᵐ x ∂μ, (f : X → EuclideanSpace ℝ (Fin m)) x ∈ Set.extremePoints ℝ (K x) := by
    filter_upwards [hae_nN, hf_ext] with x hxN hfx
    have hfxK : (f : X → EuclideanSpace ℝ (Fin m)) x ∈ K x := by
      simp only [K, hxN, ↓reduceIte]
      exact subset_closure (subset_convexHull ℝ _ (mem_range_self 0))
    refine mem_extremePoints.mpr ⟨hfxK, fun y₁ hy₁ y₂ hy₂ hopen ↦ ?_⟩
    exact (mem_extremePoints.mp hfx).2 y₁ (hK_sub x hxN hy₁) y₂ (hK_sub x hxN hy₂) hopen
  have hfSeq_mem_K : ∀ n, ∀ᵐ x ∂μ, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ K x := fun n ↦ by
    filter_upwards [hae_nN] with x hxN
    simp only [K, hxN, ↓reduceIte]
    exact subset_closure (subset_convexHull ℝ _ (mem_range_self (n + 1)))
  exact tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints
    hK_meas hK_ne hK_compact hK_convex hf_ext_K hfSeq_mem_K hweak

/-- **Corollary `corynq`** (`[Visintin, Corollary 2]`): $\sigma$-finite specialization without
explicit Effros measurability of $F$, deduced from
`tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_of_isCompact_convex` (noting that
$\sigma$-finiteness is not needed in the proof). -/
@[nolint unusedArguments]
theorem tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_sigmaFinite
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {m : ℕ}
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_compact : ∀ x, IsCompact (F x))
    (hF_convex : ∀ x, Convex ℝ (F x))
    {f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hf_ext : ∀ᵐ x ∂μ, (f : X → EuclideanSpace ℝ (Fin m)) x ∈ Set.extremePoints ℝ (F x))
    {fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hfSeq_mem : ∀ n, ∀ᵐ x ∂μ, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ F x)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (fSeq n))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) f))) :
    Tendsto fSeq atTop (𝓝 f) :=
  tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_of_isCompact_convex
    hF_compact hF_convex hf_ext hfSeq_mem hweak

/-- The constant set-valued map $x \mapsto U$ into $\mathbb R^m$ is Effros measurable. -/
theorem isEffrosMeasurable_const {X : Type*} [MeasurableSpace X] {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsEffrosMeasurable (fun _ : X ↦ U) :=
  MeasureTheory.isEffrosMeasurable_const U

/-- Constant-set specialization of Theorem `Visintinthm`
(`tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints`) for a nonempty compact convex set
$U \subseteq \mathbb R^m$. -/
theorem tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_const
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_ne : U.Nonempty) (hU_compact : IsCompact U) (hU_convex : Convex ℝ U)
    {f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hf_ext : ∀ᵐ x ∂μ, (f : X → EuclideanSpace ℝ (Fin m)) x ∈ Set.extremePoints ℝ U)
    {fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hfSeq_mem : ∀ n, ∀ᵐ x ∂μ, (fSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ U)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (fSeq n))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) f))) :
    Tendsto fSeq atTop (𝓝 f) :=
  tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints
    (Papers.arxiv_2307_05418.isEffrosMeasurable_const U)
    (fun _ ↦ hU_ne) (fun _ ↦ hU_compact) (fun _ ↦ hU_convex) hf_ext hfSeq_mem hweak

end VisintinMain

end Papers.arxiv_2307_05418
