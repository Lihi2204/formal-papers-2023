module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Blahota, "Approximation by a special
   de la Vallée Poussin type matrix transform mean of Walsh-Fourier series", arXiv:2304.06003
   (v2), https://arxiv.org/abs/2304.06003v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06003.Defs
public import PaperLib.Analysis.CantorDyadicGroup.FejerSharp

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Auxiliary Estimates and Kernel Decomposition (`arXiv:2304.06003v2`)

This module formalizes Section 3 ("Auxiliary results") of István Blahota, *"Approximation by a
special de la Vallée Poussin type matrix transform mean of Walsh-Fourier series"*
(`arXiv:2304.06003v2`), building on `Papers.arxiv_2304_06003.Defs` and
`PaperLib.Analysis.CantorDyadicGroup.FejerSharp`.

## Main declarations

* `dirichletKernel_two_pow`, `dirichletKernel_two_pow_add`, `integral_abs_fejerKernel_le_two`,
  `integral_abs_fejerKernel_le_seventeen_div_fifteen`, `sSup_integral_abs_fejerKernel`: recalls of
  Paley's dyadic Dirichlet kernel formula (Lemma 1), dyadic-shift splitting (Lemma 2), Yano's
  Fejér $L_1$ bound (Lemma 3), and Toledo's sharp Fejér $L_1$ constant $17/15$ (Lemma 4).
* `isLpFunc_integral_kernel_mul_sub`, `lpNorm_integral_kernel_mul_sub_le`: Minkowski's integral
  inequality on `CantorDyadicGroup` for coset-constant kernels (`1 ≤ p ≤ ∞`).
* `isLpFunc_integral_rademacher_mul_poly_sub`, `lpNorm_integral_rademacher_mul_poly_sub_le`:
  the Móricz–Siddiqi modulus-of-continuity bound (Lemma 5) for integrals weighted by
  `rademacher n` times a Walsh polynomial of order `< 2 ^ n`.
* `decompKernel1`, `decompKernel2`, `decompKernel3`,
  `matrixValleePoussinKernel_two_pow_eq_decomp`: decomposition of the dyadic-block matrix
  kernel `K_{2^n, 2^{n+1}-1}^T` into three coset-constant pieces via Paley's splitting and Abel
  summation (Lemma 6), together with level-`(n + 1)` coset constancy of each piece.

## Source correspondence

* `B_dLVP2n_2023.06.13_arxiv.tex` (`arXiv:2304.06003v2`), Section 4:
  Lemma 1, Lemma 2, Lemma 3,
  Lemma 4, Lemma 5 (`\label{MS-mod}`, Móricz–Siddiqi modulus-of-continuity bound),
  and Lemma 6 (`\label{decomp}`, decomposition of `K_{2^n, 2^{n+1}-1}^T`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_06003

/-! ### 1. Recalls of Dyadic Dirichlet and Fejér Kernel Lemmas -/

/-- Paley's formula for the `2 ^ n`-th Walsh–Dirichlet kernel on `CantorDyadicGroup`. -/
theorem dirichletKernel_two_pow (n : ℕ) (x : CantorDyadicGroup) :
    CantorDyadicGroup.dirichletKernel (2 ^ n) x =
      if x ∈ CantorDyadicGroup.dyadicSubgroup n then (2 : ℝ) ^ n else 0 :=
  CantorDyadicGroup.dirichletKernel_two_pow n x

/-- Dyadic splitting identity `D_{2^n + j} = D_{2^n} + r_n D_j` for `j < 2 ^ n`. -/
theorem dirichletKernel_two_pow_add {n j : ℕ} (hj : j < 2 ^ n) (x : CantorDyadicGroup) :
    CantorDyadicGroup.dirichletKernel (2 ^ n + j) x =
      CantorDyadicGroup.dirichletKernel (2 ^ n) x +
        CantorDyadicGroup.rademacher n x * CantorDyadicGroup.dirichletKernel j x :=
  CantorDyadicGroup.dirichletKernel_two_pow_add hj x

/-- Yano's uniform `L_1` bound `‖K_n‖_1 ≤ 2` for the Walsh–Fejér kernel. -/
theorem integral_abs_fejerKernel_le_two (n : ℕ) :
    ∫ x, |CantorDyadicGroup.fejerKernel n x| ∂CantorDyadicGroup.haar ≤ 2 :=
  CantorDyadicGroup.integral_abs_fejerKernel_le_two n

/-- Toledo's sharp uniform `L_1` bound `‖K_n‖_1 ≤ 17 / 15` for the Walsh–Fejér kernel. -/
theorem integral_abs_fejerKernel_le_seventeen_div_fifteen (n : ℕ) :
    ∫ x, |CantorDyadicGroup.fejerKernel n x| ∂CantorDyadicGroup.haar ≤ 17 / 15 :=
  CantorDyadicGroup.integral_abs_fejerKernel_le_seventeen_div_fifteen n

/-- Toledo's sharp supremum identity `\sup_{n ≥ 1} ‖K_n‖_1 = 17 / 15`. -/
theorem sSup_integral_abs_fejerKernel :
    sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      r = ∫ x, |CantorDyadicGroup.fejerKernel n x| ∂CantorDyadicGroup.haar} = 17 / 15 :=
  CantorDyadicGroup.sSup_integral_abs_fejerKernel

/-! ### 2. Minkowski's Integral Inequality on `CantorDyadicGroup` -/

private theorem memLp_comp_add_right_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {f : CantorDyadicGroup → ℂ} (hf : MemLp f p CantorDyadicGroup.haar)
    (u : CantorDyadicGroup) :
    MemLp (fun x ↦ f (x + u)) p CantorDyadicGroup.haar :=
  (isLpFunc_of_ne_top_iff hp).mp
    (isLpFunc_comp_add_right ((isLpFunc_of_ne_top_iff hp).mpr hf) u)

private theorem continuous_translate_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (htop : p ≠ ⊤)
    {f : CantorDyadicGroup → ℂ} (hf : MemLp f p CantorDyadicGroup.haar) :
    Continuous (fun u : CantorDyadicGroup ↦
      (memLp_comp_add_right_of_ne_top htop hf u).toLp (fun x ↦ f (x + u))) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  have hdense : DenseRange
      (ContinuousMap.toLp p CantorDyadicGroup.haar ℂ :
        C(CantorDyadicGroup, ℂ) →L[ℂ] Lp ℂ p CantorDyadicGroup.haar) :=
    ContinuousMap.toLp_denseRange (α := CantorDyadicGroup) (E := ℂ) (𝕜 := ℂ)
      (p := p) (μ := CantorDyadicGroup.haar) htop
  obtain ⟨g₀, hg₀⟩ := hdense.exists_mem_open Metric.isOpen_ball
    (Metric.nonempty_ball.mpr (by positivity : 0 < ε / 3))
  let shiftC (u : CantorDyadicGroup) : C(CantorDyadicGroup, CantorDyadicGroup) :=
    ⟨fun x ↦ x + u, continuous_add_const u⟩
  have hclose : ∀ u : CantorDyadicGroup,
      dist ((memLp_comp_add_right_of_ne_top htop hf u).toLp (fun x ↦ f (x + u)))
        (ContinuousMap.toLp p CantorDyadicGroup.haar ℂ (g₀.comp (shiftC u))) < ε / 3 := by
    intro u
    rw [dist_eq_norm, Lp.norm_def]
    have hae : (((memLp_comp_add_right_of_ne_top htop hf u).toLp (fun x ↦ f (x + u)) -
          ContinuousMap.toLp p CantorDyadicGroup.haar ℂ (g₀.comp (shiftC u)) :
          Lp ℂ p CantorDyadicGroup.haar) : CantorDyadicGroup → ℂ) =ᵐ[CantorDyadicGroup.haar]
        fun x ↦ f (x + u) - g₀ (x + u) := by
      filter_upwards [Lp.coeFn_sub
          ((memLp_comp_add_right_of_ne_top htop hf u).toLp (fun x ↦ f (x + u)))
          (ContinuousMap.toLp p CantorDyadicGroup.haar ℂ (g₀.comp (shiftC u))),
        (memLp_comp_add_right_of_ne_top htop hf u).coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := p) (μ := CantorDyadicGroup.haar) (𝕜 := ℂ)
          (g₀.comp (shiftC u))] with x hsub h1 h2
      dsimp only [Pi.sub_apply] at hsub
      rw [hsub, h1, h2]
      rfl
    have hae0 : ((hf.toLp f - ContinuousMap.toLp p CantorDyadicGroup.haar ℂ g₀ :
          Lp ℂ p CantorDyadicGroup.haar) : CantorDyadicGroup → ℂ) =ᵐ[CantorDyadicGroup.haar]
        fun x ↦ f x - g₀ x := by
      filter_upwards [Lp.coeFn_sub (hf.toLp f)
          (ContinuousMap.toLp p CantorDyadicGroup.haar ℂ g₀),
        hf.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := p) (μ := CantorDyadicGroup.haar) (𝕜 := ℂ) g₀]
        with x hsub h1 h2
      dsimp only [Pi.sub_apply] at hsub
      rw [hsub, h1, h2]
    have hmeas0 : AEStronglyMeasurable (fun x ↦ f x - g₀ x) CantorDyadicGroup.haar :=
      hf.aestronglyMeasurable.sub g₀.continuous.aestronglyMeasurable
    rw [eLpNorm_congr_ae hae]
    change (eLpNorm ((fun x ↦ f x - g₀ x) ∘ fun x ↦ x + u) p CantorDyadicGroup.haar).toReal < ε / 3
    rw [eLpNorm_comp_measurePreserving hmeas0
        (measurePreserving_add_right CantorDyadicGroup.haar u),
      ← eLpNorm_congr_ae hae0, ← Lp.norm_def, ← dist_eq_norm, dist_comm]
    exact hg₀
  have huc := CompactSpace.uniformContinuous_of_continuous g₀.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 6) (by positivity)
  refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
  let Tu := (memLp_comp_add_right_of_ne_top htop hf u).toLp (fun x ↦ f (x + u))
  let Tu₀ := (memLp_comp_add_right_of_ne_top htop hf u₀).toLp (fun x ↦ f (x + u₀))
  let toLpCLM : C(CantorDyadicGroup, ℂ) →L[ℂ] Lp ℂ p CantorDyadicGroup.haar :=
    ContinuousMap.toLp p CantorDyadicGroup.haar ℂ
  let Gu := toLpCLM (g₀.comp (shiftC u))
  let Gu₀ := toLpCLM (g₀.comp (shiftC u₀))
  have hnorm_op : ‖toLpCLM‖ ≤ 1 := by
    refine (ContinuousMap.toLp_norm_le CantorDyadicGroup.haar).trans ?_
    have hmeas1 : measureUnivNNReal CantorDyadicGroup.haar = 1 := by simp [measureUnivNNReal]
    simp [hmeas1]
  have hGu : dist Gu Gu₀ ≤ ε / 6 := by
    calc
      dist Gu Gu₀ = ‖toLpCLM (g₀.comp (shiftC u) - g₀.comp (shiftC u₀))‖ := by
        rw [dist_eq_norm, ← map_sub]
      _ ≤ ‖toLpCLM‖ * ‖g₀.comp (shiftC u) - g₀.comp (shiftC u₀)‖ :=
        toLpCLM.le_opNorm _
      _ ≤ 1 * (ε / 6) := by
        refine mul_le_mul hnorm_op ?_ (norm_nonneg _) zero_le_one
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro x
        have hdist_x : dist (x + u) (x + u₀) < δ := by rwa [CantorDyadicGroup.dist_add_left]
        rw [ContinuousMap.sub_apply, ← dist_eq_norm]
        exact (hδ hdist_x).le
      _ = ε / 6 := one_mul _
  calc
    dist Tu Tu₀ ≤ dist Tu Gu + dist Gu Tu₀ := dist_triangle Tu Gu Tu₀
    _ ≤ dist Tu Gu + (dist Gu Gu₀ + dist Gu₀ Tu₀) :=
        add_le_add_right (dist_triangle Gu Gu₀ Tu₀) _
    _ = dist Tu Gu + dist Gu Gu₀ + dist Tu₀ Gu₀ := by rw [dist_comm Gu₀ Tu₀]; ring
    _ < ε / 3 + ε / 6 + ε / 3 := by
        linarith [hclose u, hclose u₀]
    _ < ε := by linarith

/-- Continuity of the `L_p` translation difference norm `u ↦ ‖f(· + s₁(u)) - f(· + s₂(u))‖_p`
for `1 ≤ p ≤ ∞` and continuous shift maps `s₁, s₂ : G → G`. -/
theorem continuous_lpNorm_comp_add_right_sub {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f)
    {s₁ s₂ : CantorDyadicGroup → CantorDyadicGroup} (hs₁ : Continuous s₁) (hs₂ : Continuous s₂) :
    Continuous (fun u : CantorDyadicGroup ↦ lpNorm p (fun x ↦ f (x + s₁ u) - f (x + s₂ u))) := by
  have hdiff : Continuous (fun u : CantorDyadicGroup ↦
      lpNorm p (fun x ↦ f (x + u) - f x)) := by
    rcases eq_or_ne p ⊤ with rfl | htop
    · rw [Metric.continuous_iff]
      intro u₀ ε hε
      have hfc := isLpFunc_top_iff.mp hf
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous hfc) (ε / 2) (by positivity)
      refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
      have htri : |lpNorm ⊤ (fun x ↦ f (x + u) - f x) - lpNorm ⊤ (fun x ↦ f (x + u₀) - f x)| ≤
          lpNorm ⊤ (fun x ↦ f (x + u) - f (x + u₀)) := by
        have h1 : lpNorm ⊤ (fun x ↦ f (x + u) - f x) ≤
            lpNorm ⊤ (fun x ↦ f (x + u₀) - f x) +
              lpNorm ⊤ (fun x ↦ f (x + u) - f (x + u₀)) := by
          have heq : (fun x ↦ f (x + u) - f x) =
              fun x ↦ (f (x + u₀) - f x) + (f (x + u) - f (x + u₀)) :=
            funext fun x ↦ by ring
          rw [heq]
          exact lpNorm_add_le le_top
            ((isLpFunc_comp_add_right hf u₀).sub hf)
            ((isLpFunc_comp_add_right hf u).sub (isLpFunc_comp_add_right hf u₀))
        have h2 : lpNorm ⊤ (fun x ↦ f (x + u₀) - f x) ≤
            lpNorm ⊤ (fun x ↦ f (x + u) - f x) +
              lpNorm ⊤ (fun x ↦ f (x + u) - f (x + u₀)) := by
          have heq : (fun x ↦ f (x + u₀) - f x) =
              fun x ↦ (f (x + u) - f x) + (f (x + u₀) - f (x + u)) :=
            funext fun x ↦ by ring
          have hneg : (fun x ↦ f (x + u₀) - f (x + u)) = fun x ↦ -(f (x + u) - f (x + u₀)) :=
            funext fun x ↦ by ring
          rw [heq]
          refine (lpNorm_add_le le_top
            ((isLpFunc_comp_add_right hf u).sub hf)
            ((isLpFunc_comp_add_right hf u₀).sub (isLpFunc_comp_add_right hf u))).trans_eq ?_
          rw [hneg, lpNorm_neg]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      refine htri.trans_lt ?_
      rw [lpNorm_top]
      refine (ciSup_le fun x ↦ ?_).trans_lt (half_lt_self hε)
      have hdist_x : dist (x + u) (x + u₀) < δ := by rwa [CantorDyadicGroup.dist_add_left]
      rw [← dist_eq_norm]
      exact (hδ hdist_x).le
    · have : Fact (1 ≤ p) := ⟨hp⟩
      have hmf := (isLpFunc_of_ne_top_iff htop).mp hf
      have hcont := (continuous_translate_toLp htop hmf).sub (continuous_const (y := hmf.toLp f))
      have heq : (fun u : CantorDyadicGroup ↦ lpNorm p (fun x ↦ f (x + u) - f x)) =
          fun u ↦ ‖(memLp_comp_add_right_of_ne_top htop hmf u).toLp (fun x ↦ f (x + u)) -
            hmf.toLp f‖ := by
        funext u
        rw [lpNorm_of_ne_top htop, Lp.norm_def]
        refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
        filter_upwards [Lp.coeFn_sub
            ((memLp_comp_add_right_of_ne_top htop hmf u).toLp (fun x ↦ f (x + u)))
            (hmf.toLp f),
          (memLp_comp_add_right_of_ne_top htop hmf u).coeFn_toLp,
          hmf.coeFn_toLp] with x hsub h1 h2
        dsimp only [Pi.sub_apply] at hsub
        rw [hsub, h1, h2]
      rw [heq]
      exact continuous_norm.comp hcont
  have hshift : (fun u : CantorDyadicGroup ↦ lpNorm p (fun x ↦ f (x + s₁ u) - f (x + s₂ u))) =
      fun u ↦ lpNorm p (fun x ↦ f (x + (s₁ u - s₂ u)) - f x) := by
    funext u
    have h1 := lpNorm_comp_add_right
      ((isLpFunc_comp_add_right hf (s₁ u - s₂ u)).sub hf) (s₂ u)
    have hfun : (fun x ↦ f (x + s₂ u + (s₁ u - s₂ u)) - f (x + s₂ u)) =
        fun x ↦ f (x + s₁ u) - f (x + s₂ u) := by
      funext x
      have hx : x + s₂ u + (s₁ u - s₂ u) = x + s₁ u := by abel
      rw [hx]
    rw [hfun] at h1
    exact h1
  rw [hshift]
  exact hdiff.comp (hs₁.sub hs₂)

private theorem integrable_prod_comp_add_continuous {f : CantorDyadicGroup → ℂ}
    (hf : Integrable f CantorDyadicGroup.haar)
    {s : CantorDyadicGroup → CantorDyadicGroup} (hs : Continuous s) :
    Integrable (fun q : CantorDyadicGroup × CantorDyadicGroup ↦ f (q.1 + s q.2))
      (CantorDyadicGroup.haar.prod CantorDyadicGroup.haar) := by
  let μ := CantorDyadicGroup.haar
  let e : CantorDyadicGroup × CantorDyadicGroup ≃ₜ CantorDyadicGroup × CantorDyadicGroup :=
    { toFun := fun q ↦ (q.1 + s q.2, q.2)
      invFun := fun q ↦ (q.1 - s q.2, q.2)
      left_inv := fun q ↦ Prod.ext (add_sub_cancel_right q.1 (s q.2)) rfl
      right_inv := fun q ↦ Prod.ext (sub_add_cancel q.1 (s q.2)) rfl
      continuous_toFun := (continuous_fst.add (hs.comp continuous_snd)).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub (hs.comp continuous_snd)).prodMk continuous_snd }
  have he_mp : MeasurePreserving e (μ.prod μ) (μ.prod μ) := by
    refine ⟨e.measurable, ?_⟩
    ext N hN
    rw [Measure.map_apply e.measurable hN, Measure.prod_apply_symm (e.measurable hN),
      Measure.prod_apply_symm hN]
    refine lintegral_congr fun u ↦ ?_
    have hpre : (fun x ↦ (x, u)) ⁻¹' (e ⁻¹' N) =
        (fun x ↦ x + s u) ⁻¹' ((fun x ↦ (x, u)) ⁻¹' N) := rfl
    rw [hpre]
    exact (measurePreserving_add_right μ (s u)).measure_preimage
      (measurable_prodMk_right hN).nullMeasurableSet
  have hmeas : AEStronglyMeasurable
      (fun q : CantorDyadicGroup × CantorDyadicGroup ↦ f (q.1 + s q.2)) (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_measurePreserving
      measurePreserving_fst).comp_measurePreserving he_mp
  have hslice : ∀ u : CantorDyadicGroup, Integrable (fun x ↦ f (x + s u)) μ := fun u ↦
    ((measurePreserving_add_right μ (s u)).integrable_comp_emb
      (Homeomorph.addRight (s u)).measurableEmbedding).mpr hf
  have hnorm_slice : Integrable (fun u : CantorDyadicGroup ↦ ∫ x, ‖f (x + s u)‖ ∂μ) μ := by
    have hconst : (fun u : CantorDyadicGroup ↦ ∫ x, ‖f (x + s u)‖ ∂μ) =
        fun _ ↦ ∫ x, ‖f x‖ ∂μ :=
      funext fun u ↦ integral_add_right_eq_self (fun x ↦ ‖f x‖) (s u)
    rw [hconst]
    exact integrable_const _
  exact (integrable_prod_iff' hmeas).mpr ⟨Filter.Eventually.of_forall hslice, hnorm_slice⟩

private noncomputable def setIntegralLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : Set CantorDyadicGroup} (hA : MeasurableSet A) :
    Lp ℂ p CantorDyadicGroup.haar →L[ℂ] ℂ :=
  have hp : 1 ≤ p := Fact.out
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ x in A, (ψ : CantorDyadicGroup → ℂ) x ∂CantorDyadicGroup.haar
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [setIntegral_congr_ae hA
          ((Lp.coeFn_add ψ₁ ψ₂).mono fun x hx _ ↦ by
            dsimp only [Pi.add_apply] at hx
            rw [hx])]
        exact integral_add ((Lp.memLp ψ₁).integrable hp).integrableOn
          ((Lp.memLp ψ₂).integrable hp).integrableOn
      map_smul' := fun c ψ ↦ by
        rw [RingHom.id_apply, setIntegral_congr_ae hA
          ((Lp.coeFn_smul c ψ).mono fun x hx _ ↦ by
            dsimp only [Pi.smul_apply, smul_eq_mul] at hx
            rw [hx])]
        exact integral_const_mul c _ }
    1 fun ψ ↦ by
      rw [one_mul, Lp.norm_def]
      calc
        ‖∫ x in A, (ψ : CantorDyadicGroup → ℂ) x ∂CantorDyadicGroup.haar‖
            ≤ ∫ x in A, ‖(ψ : CantorDyadicGroup → ℂ) x‖ ∂CantorDyadicGroup.haar :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖(ψ : CantorDyadicGroup → ℂ) x‖ ∂CantorDyadicGroup.haar :=
              setIntegral_le_integral ((Lp.memLp ψ).integrable hp).norm
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        _ = (eLpNorm (ψ : CantorDyadicGroup → ℂ) 1 CantorDyadicGroup.haar).toReal := by
              rw [eLpNorm_one_eq_lintegral_eNorm (Lp.memLp ψ).aestronglyMeasurable,
                integral_norm_eq_lintegral_eNorm (Lp.memLp ψ).aestronglyMeasurable]
        _ ≤ (eLpNorm (ψ : CantorDyadicGroup → ℂ) p CantorDyadicGroup.haar).toReal := by
              refine ENNReal.toReal_mono (Lp.memLp ψ).eLpNorm_ne_top ?_
              have h1 : eLpNorm (ψ : CantorDyadicGroup → ℂ) 1 CantorDyadicGroup.haar ≤
                  eLpNorm (ψ : CantorDyadicGroup → ℂ) p CantorDyadicGroup.haar :=
                eLpNorm_le_eLpNorm_of_exponent_le hp
              simpa using h1

private theorem minkowski_weighted_shift_sub {φ : CantorDyadicGroup → ℂ} (hφ : Continuous φ)
    {s₁ s₂ : CantorDyadicGroup → CantorDyadicGroup} (hs₁ : Continuous s₁) (hs₂ : Continuous s₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    IsLpFunc p (fun x ↦ ∫ u, φ u * (f (x + s₁ u) - f (x + s₂ u)) ∂CantorDyadicGroup.haar) ∧
      lpNorm p (fun x ↦ ∫ u, φ u * (f (x + s₁ u) - f (x + s₂ u)) ∂CantorDyadicGroup.haar) ≤
        ∫ u, ‖φ u‖ * lpNorm p (fun x ↦ f (x + s₁ u) - f (x + s₂ u)) ∂CantorDyadicGroup.haar := by
  let Δ : CantorDyadicGroup → CantorDyadicGroup → ℂ := fun u x ↦ f (x + s₁ u) - f (x + s₂ u)
  have hΔ_lp : ∀ u, IsLpFunc p (Δ u) := fun u ↦
    (isLpFunc_comp_add_right hf (s₁ u)).sub (isLpFunc_comp_add_right hf (s₂ u))
  have hrhs_int : Integrable
      (fun u ↦ ‖φ u‖ * lpNorm p (Δ u)) CantorDyadicGroup.haar :=
    ((continuous_norm.comp hφ).mul
      (continuous_lpNorm_comp_add_right_sub hp hf hs₁ hs₂)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rcases eq_or_ne p ⊤ with rfl | htop
  · have hfc := isLpFunc_top_iff.mp hf
    have hφ_bdd : BddAbove (Set.range fun u ↦ ‖φ u‖) :=
      (isCompact_range (continuous_norm.comp hφ)).bddAbove
    have hf_bdd : BddAbove (Set.range fun y ↦ ‖f y‖) :=
      (isCompact_range hfc.norm).bddAbove
    let Cφ : ℝ := ⨆ u, ‖φ u‖
    let Cf : ℝ := ⨆ y, ‖f y‖
    have hcont : Continuous (fun x ↦ ∫ u, φ u * Δ u x ∂CantorDyadicGroup.haar) := by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ ↦ Cφ * (Cf + Cf)) ?_ ?_ (integrable_const _) ?_
      · intro x
        exact (hφ.mul (((hfc.comp (continuous_const.add hs₁)).sub
          (hfc.comp (continuous_const.add hs₂))))).aestronglyMeasurable
      · intro x
        refine Filter.Eventually.of_forall fun u ↦ ?_
        rw [norm_mul]
        refine mul_le_mul (le_ciSup hφ_bdd u) ?_ (norm_nonneg _)
          (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
        exact (norm_sub_le _ _).trans (add_le_add (le_ciSup hf_bdd _) (le_ciSup hf_bdd _))
      · refine Filter.Eventually.of_forall fun u ↦ ?_
        exact continuous_const.mul
          ((hfc.comp (continuous_add_const (s₁ u))).sub (hfc.comp (continuous_add_const (s₂ u))))
    refine ⟨isLpFunc_top_iff.mpr hcont, ?_⟩
    rw [lpNorm_top]
    refine ciSup_le fun x ↦ ?_
    have hint_x : Integrable (fun u ↦ ‖φ u‖ * ‖Δ u x‖) CantorDyadicGroup.haar :=
      ((continuous_norm.comp hφ).mul
        (((hfc.comp (continuous_const.add hs₁)).sub
          (hfc.comp (continuous_const.add hs₂))).norm)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      ‖∫ u, φ u * Δ u x ∂CantorDyadicGroup.haar‖
          ≤ ∫ u, ‖φ u * Δ u x‖ ∂CantorDyadicGroup.haar := norm_integral_le_integral_norm _
      _ = ∫ u, ‖φ u‖ * ‖Δ u x‖ ∂CantorDyadicGroup.haar := by simp_rw [norm_mul]
      _ ≤ ∫ u, ‖φ u‖ * lpNorm ⊤ (Δ u) ∂CantorDyadicGroup.haar := by
          refine integral_mono hint_x hrhs_int fun u ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [lpNorm_top]
          have hbdd_u : BddAbove (Set.range fun y ↦ ‖Δ u y‖) :=
            (isCompact_range ((isLpFunc_top_iff.mp (hΔ_lp u)).norm)).bddAbove
          exact le_ciSup hbdd_u x
  · have : Fact (1 ≤ p) := ⟨hp⟩
    have hmf := (isLpFunc_of_ne_top_iff htop).mp hf
    have hΔ_mem : ∀ u, MemLp (Δ u) p CantorDyadicGroup.haar := fun u ↦
      (isLpFunc_of_ne_top_iff htop).mp (hΔ_lp u)
    let ΔLp : CantorDyadicGroup → Lp ℂ p CantorDyadicGroup.haar := fun u ↦
      (hΔ_mem u).toLp (Δ u)
    have hΔLp_cont : Continuous ΔLp := by
      have heq : ΔLp = fun u ↦
          (memLp_comp_add_right_of_ne_top htop hmf (s₁ u)).toLp (fun x ↦ f (x + s₁ u)) -
            (memLp_comp_add_right_of_ne_top htop hmf (s₂ u)).toLp (fun x ↦ f (x + s₂ u)) := by
        funext u
        rw [← MemLp.toLp_sub]
        rfl
      rw [heq]
      exact ((continuous_translate_toLp htop hmf).comp hs₁).sub
        ((continuous_translate_toLp htop hmf).comp hs₂)
    have hint_Lp : Integrable (fun u ↦ φ u • ΔLp u) CantorDyadicGroup.haar :=
      (hφ.smul hΔLp_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let ILp : Lp ℂ p CantorDyadicGroup.haar := ∫ u, φ u • ΔLp u ∂CantorDyadicGroup.haar
    have hf_int : Integrable f CantorDyadicGroup.haar := hmf.integrable hp
    have hprod_int : Integrable
        (fun q : CantorDyadicGroup × CantorDyadicGroup ↦ φ q.2 * Δ q.2 q.1)
        (CantorDyadicGroup.haar.prod CantorDyadicGroup.haar) := by
      have hsub_int : Integrable
          (fun q : CantorDyadicGroup × CantorDyadicGroup ↦ Δ q.2 q.1)
          (CantorDyadicGroup.haar.prod CantorDyadicGroup.haar) :=
        (integrable_prod_comp_add_continuous hf_int hs₁).sub
          (integrable_prod_comp_add_continuous hf_int hs₂)
      have hφ_bdd : BddAbove (Set.range fun u ↦ ‖φ u‖) :=
        (isCompact_range (continuous_norm.comp hφ)).bddAbove
      simpa [mul_comm] using hsub_int.bdd_mul
        (hφ.comp continuous_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ le_ciSup hφ_bdd q.2)
    have hae_eq : (ILp : CantorDyadicGroup → ℂ) =ᵐ[CantorDyadicGroup.haar]
        fun x ↦ ∫ u, φ u * Δ u x ∂CantorDyadicGroup.haar := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun _ _ _ ↦ ((Lp.memLp ILp).integrable hp).integrableOn)
        (fun _ _ _ ↦ hprod_int.integral_prod_left.integrableOn) fun A hA _ ↦ ?_
      have hcomm := (setIntegralLpCLM hA).integral_comp_comm hint_Lp
      have hlhs : setIntegralLpCLM hA ILp =
          ∫ x in A, (ILp : CantorDyadicGroup → ℂ) x ∂CantorDyadicGroup.haar := rfl
      rw [← hlhs, ← hcomm]
      have hrhs_inner : ∀ u, setIntegralLpCLM hA (φ u • ΔLp u) =
          φ u * ∫ x in A, Δ u x ∂CantorDyadicGroup.haar := by
        intro u
        rw [map_smul, smul_eq_mul]
        refine congrArg (φ u * ·) (setIntegral_congr_ae hA ?_)
        exact (hΔ_mem u).coeFn_toLp.mono fun x hx _ ↦ hx
      simp_rw [hrhs_inner]
      have hswap := MeasureTheory.integral_integral_swap
        (μ := CantorDyadicGroup.haar.restrict A) (ν := CantorDyadicGroup.haar)
        (f := fun x u ↦ φ u * Δ u x)
        (by
          have hrest : (CantorDyadicGroup.haar.restrict A).prod CantorDyadicGroup.haar =
              (CantorDyadicGroup.haar.prod CantorDyadicGroup.haar).restrict (A ×ˢ Set.univ) := by
            rw [Measure.restrict_prod_eq_prod_univ]
          rw [hrest]
          exact hprod_int.integrableOn)
      simpa [integral_const_mul] using hswap.symm
    have hmem_res : MemLp (fun x ↦ ∫ u, φ u * Δ u x ∂CantorDyadicGroup.haar)
        p CantorDyadicGroup.haar :=
      (Lp.memLp ILp).ae_eq hae_eq
    refine ⟨(isLpFunc_of_ne_top_iff htop).mpr hmem_res, ?_⟩
    rw [lpNorm_of_ne_top htop, ← eLpNorm_congr_ae hae_eq, ← Lp.norm_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hnorm_u : ∀ u, ‖φ u • ΔLp u‖ = ‖φ u‖ * lpNorm p (Δ u) := by
      intro u
      rw [norm_smul, Lp.norm_def, lpNorm_of_ne_top htop]
      refine congrArg (‖φ u‖ * ENNReal.toReal ·) (eLpNorm_congr_ae ?_)
      exact (hΔ_mem u).coeFn_toLp
    simp_rw [hnorm_u]
    exact le_rfl

/-- Minkowski's integral inequality (`L_p` membership, `1 ≤ p ≤ ∞`): if `K` is constant on
level-`N` dyadic cosets and `f ∈ L_p(G)`, then
`x ↦ ∫ u, (K u : ℂ) * (f (x + u) - f x) ∂CantorDyadicGroup.haar` belongs to `L_p(G)`. -/
theorem isLpFunc_integral_kernel_mul_sub {N : ℕ} {K : CantorDyadicGroup → ℝ}
    (hK : CantorDyadicGroup.IsCosetConst N K) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    IsLpFunc p (fun x ↦ ∫ u, (K u : ℂ) * (f (x + u) - f x) ∂CantorDyadicGroup.haar) := by
  have h := (minkowski_weighted_shift_sub (Complex.continuous_ofReal.comp hK.continuous)
    (s₁ := id) (s₂ := fun _ ↦ (0 : CantorDyadicGroup))
    continuous_id continuous_const hp hf).1
  simpa using h

/-- Minkowski's integral inequality (`L_p` norm bound, `1 ≤ p ≤ ∞`): if `K` is constant on
level-`N` dyadic cosets and `f ∈ L_p(G)`, then
`‖x ↦ ∫ u, (K u : ℂ) * (f (x + u) - f x) ∂haar‖_p ≤ ∫ u, |K u| * ‖f(· + u) - f‖_p ∂haar`. -/
theorem lpNorm_integral_kernel_mul_sub_le {N : ℕ} {K : CantorDyadicGroup → ℝ}
    (hK : CantorDyadicGroup.IsCosetConst N K) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    lpNorm p (fun x ↦ ∫ u, (K u : ℂ) * (f (x + u) - f x) ∂CantorDyadicGroup.haar) ≤
      ∫ u, |K u| * lpNorm p (fun x ↦ f (x + u) - f x) ∂CantorDyadicGroup.haar := by
  have h := (minkowski_weighted_shift_sub (Complex.continuous_ofReal.comp hK.continuous)
    (s₁ := id) (s₂ := fun _ ↦ (0 : CantorDyadicGroup))
    continuous_id continuous_const hp hf).2
  simpa [Complex.norm_real, Real.norm_eq_abs] using h

/-! ### 3. Lemma 5: Móricz–Siddiqi Modulus-of-Continuity Bound -/

private noncomputable def dyadicBasisElem (n : ℕ) : CantorDyadicGroup :=
  CantorDyadicGroup.ofSeq (fun i ↦ if i = n then 1 else 0)

private theorem dyadicBasisElem_mem_dyadicSubgroup (n : ℕ) :
    dyadicBasisElem n ∈ CantorDyadicGroup.dyadicSubgroup n := by
  intro i hi
  simp [dyadicBasisElem, CantorDyadicGroup.ofSeq_apply, ne_of_lt hi]

private theorem rademacher_add_dyadicBasisElem (n : ℕ) (t : CantorDyadicGroup) :
    CantorDyadicGroup.rademacher n (t + dyadicBasisElem n) =
      -CantorDyadicGroup.rademacher n t := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have he : CantorDyadicGroup.walsh (2 ^ n) (dyadicBasisElem n) = -1 := by
    simp [CantorDyadicGroup.walsh_two_pow, dyadicBasisElem, CantorDyadicGroup.ofSeq_apply, hv1]
  rw [CantorDyadicGroup.rademacher_def, CantorDyadicGroup.rademacher_def,
    CantorDyadicGroup.walsh_add, he, mul_neg_one]

private theorem dist_dyadicBasisElem_zero (n : ℕ) :
    dist (dyadicBasisElem n) 0 = (2 : ℝ)⁻¹ ^ (n + 1) := by
  rw [CantorDyadicGroup.dist_eq]
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hterm : ∀ i : ℕ,
      (2 : ℝ)⁻¹ ^ (i + 1) *
          |((dyadicBasisElem n i).val : ℝ) - (((0 : CantorDyadicGroup) i).val : ℝ)| =
        if i = n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by
    intro i
    by_cases hin : i = n
    · subst hin
      simp [dyadicBasisElem, CantorDyadicGroup.ofSeq_apply, hv1]
    · simp [dyadicBasisElem, CantorDyadicGroup.ofSeq_apply, hin]
  simp_rw [hterm]
  exact tsum_ite_eq n (fun _ ↦ (2 : ℝ)⁻¹ ^ (n + 1))

private theorem continuous_rademacher_mul_poly (n : ℕ)
    {g : CantorDyadicGroup → ℂ} (hg : IsWalshPolynomial (2 ^ n) g) :
    Continuous (fun t ↦ (CantorDyadicGroup.rademacher n t : ℂ) * g t) :=
  (Complex.continuous_ofReal.comp (by
    have heq : CantorDyadicGroup.rademacher n = CantorDyadicGroup.walsh (2 ^ n) :=
      funext fun t ↦ CantorDyadicGroup.rademacher_def n t
    rw [heq]; exact CantorDyadicGroup.continuous_walsh (2 ^ n))).mul hg.continuous

private theorem integral_rademacher_mul_poly_sub_eq_half {n : ℕ}
    {g : CantorDyadicGroup → ℂ} (hg : IsWalshPolynomial (2 ^ n) g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f)
    (x : CantorDyadicGroup) :
    (∫ t, (CantorDyadicGroup.rademacher n t : ℂ) * g t * (f (x + t) - f x)
      ∂CantorDyadicGroup.haar) =
    -(2 : ℂ)⁻¹ *
      ∫ t, (CantorDyadicGroup.rademacher n t : ℂ) * g t *
        (f (x + (t + dyadicBasisElem n)) - f (x + t)) ∂CantorDyadicGroup.haar := by
  let e := dyadicBasisElem n
  have hg_shift : ∀ t, g (t + e) = g t := fun t ↦ by
    refine hg.eq_of_mem_dyadicCoset le_rfl ?_
    rw [CantorDyadicGroup.mem_dyadicCoset_iff]
    intro i hi
    simp [e, dyadicBasisElem, CantorDyadicGroup.ofSeq_apply, ne_of_lt hi]
  let H : CantorDyadicGroup → ℂ := fun t ↦
    (CantorDyadicGroup.rademacher n t : ℂ) * g t * (f (x + t) - f x)
  let G : CantorDyadicGroup → ℂ := fun t ↦
    (CantorDyadicGroup.rademacher n t : ℂ) * g t * (f (x + (t + e)) - f (x + t))
  have hφ_cont := continuous_rademacher_mul_poly n hg
  have hφ_bdd : BddAbove (Set.range fun t ↦ ‖(CantorDyadicGroup.rademacher n t : ℂ) * g t‖) :=
    (isCompact_range (continuous_norm.comp hφ_cont)).bddAbove
  have hf_int : Integrable f CantorDyadicGroup.haar := isLpFunc_integrable hp hf
  have hH_int : Integrable H CantorDyadicGroup.haar := by
    have hdiff_int : Integrable (fun t ↦ f (x + t) - f x) CantorDyadicGroup.haar :=
      (((measurePreserving_add_left CantorDyadicGroup.haar x).integrable_comp_emb
        (Homeomorph.addLeft x).measurableEmbedding).mpr hf_int).sub (integrable_const _)
    simpa [H, mul_comm] using hdiff_int.bdd_mul hφ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ le_ciSup hφ_bdd t)
  have hHe_int : Integrable (fun t ↦ H (t + e)) CantorDyadicGroup.haar :=
    hH_int.comp_add_right e
  have hpair : ∀ t, H t + H (t + e) = -G t := by
    intro t
    dsimp only [H, G]
    rw [rademacher_add_dyadicBasisElem, Complex.ofReal_neg, hg_shift]
    ring
  have h2I : (2 : ℂ) * ∫ t, H t ∂CantorDyadicGroup.haar = -∫ t, G t ∂CantorDyadicGroup.haar := by
    calc
      (2 : ℂ) * ∫ t, H t ∂CantorDyadicGroup.haar
          = (∫ t, H t ∂CantorDyadicGroup.haar) + ∫ t, H t ∂CantorDyadicGroup.haar := two_mul _
      _ = (∫ t, H t ∂CantorDyadicGroup.haar) + ∫ t, H (t + e) ∂CantorDyadicGroup.haar := by
          rw [integral_add_right_eq_self H e]
      _ = ∫ t, (H t + H (t + e)) ∂CantorDyadicGroup.haar := (integral_add hH_int hHe_int).symm
      _ = ∫ t, (-G t) ∂CantorDyadicGroup.haar := by simp_rw [hpair]
      _ = -∫ t, G t ∂CantorDyadicGroup.haar := integral_neg G
  calc
    ∫ t, H t ∂CantorDyadicGroup.haar
        = (2 : ℂ)⁻¹ * ((2 : ℂ) * ∫ t, H t ∂CantorDyadicGroup.haar) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
    _ = -(2 : ℂ)⁻¹ * ∫ t, G t ∂CantorDyadicGroup.haar := by rw [h2I]; ring

/-- For `n : ℕ`, a Walsh polynomial `g` of order `< 2 ^ n`, and `f ∈ L_p(G)` (`1 ≤ p ≤ ∞`),
the weighted difference integral
`x ↦ ∫ t, (CantorDyadicGroup.rademacher n t : ℂ) * g t * (f (x + t) - f x) ∂haar` belongs to
`L_p(G)`. -/
theorem isLpFunc_integral_rademacher_mul_poly_sub {n : ℕ}
    {g : CantorDyadicGroup → ℂ} (hg : IsWalshPolynomial (2 ^ n) g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    IsLpFunc p (fun x ↦
      ∫ t, (CantorDyadicGroup.rademacher n t : ℂ) * g t * (f (x + t) - f x)
        ∂CantorDyadicGroup.haar) := by
  have h := (minkowski_weighted_shift_sub (continuous_rademacher_mul_poly n hg)
    (s₁ := id) (s₂ := fun _ ↦ (0 : CantorDyadicGroup))
    continuous_id continuous_const hp hf).1
  simpa using h

/-- Móricz–Siddiqi modulus-of-continuity bound (Lemma 5): for `n : ℕ`, a Walsh polynomial `g`
of order `< 2 ^ n`, and `f ∈ L_p(G)` (`1 ≤ p ≤ ∞`),
`‖x ↦ ∫ t, r_n(t) g(t) (f(x + t) - f(x)) dμ(t)‖_p ≤ (1 / 2) ‖g‖_1 ω_p(f, 2^{-n})`. -/
theorem lpNorm_integral_rademacher_mul_poly_sub_le {n : ℕ}
    {g : CantorDyadicGroup → ℂ} (hg : IsWalshPolynomial (2 ^ n) g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : CantorDyadicGroup → ℂ} (hf : IsLpFunc p f) :
    lpNorm p (fun x ↦
      ∫ t, (CantorDyadicGroup.rademacher n t : ℂ) * g t * (f (x + t) - f x)
        ∂CantorDyadicGroup.haar) ≤
      (1 / 2 : ℝ) * lpNorm 1 g * modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
  let e := dyadicBasisElem n
  have hrewrite :
      (fun x ↦ ∫ t, (CantorDyadicGroup.rademacher n t : ℂ) * g t * (f (x + t) - f x)
        ∂CantorDyadicGroup.haar) =
      fun x ↦ (-(2 : ℂ)⁻¹) •
        ∫ t, (CantorDyadicGroup.rademacher n t : ℂ) * g t * (f (x + (t + e)) - f (x + t))
          ∂CantorDyadicGroup.haar :=
    funext fun x ↦ integral_rademacher_mul_poly_sub_eq_half hg hp hf x
  rw [hrewrite, lpNorm_const_smul]
  have hhalf : ‖-(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmink := (minkowski_weighted_shift_sub (continuous_rademacher_mul_poly n hg)
    (s₁ := fun t ↦ t + e) (s₂ := fun t ↦ t)
    (continuous_add_const e) continuous_id hp hf).2
  have hnorm_φ : ∀ t, ‖(CantorDyadicGroup.rademacher n t : ℂ) * g t‖ = ‖g t‖ := by
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, CantorDyadicGroup.rademacher_def,
      CantorDyadicGroup.abs_walsh, one_mul]
  have hshift_norm : ∀ t,
      lpNorm p (fun x ↦ f (x + (t + e)) - f (x + t)) =
        lpNorm p (fun y ↦ f (y + e) - f y) := by
    intro t
    have h1 := lpNorm_comp_add_right
      ((isLpFunc_comp_add_right hf e).sub hf) t
    have hfun : (fun x ↦ f (x + t + e) - f (x + t)) =
        fun x ↦ f (x + (t + e)) - f (x + t) :=
      funext fun x ↦ by rw [add_assoc]
    rw [← hfun]
    exact h1
  have hmod : lpNorm p (fun y ↦ f (y + e) - f y) ≤ modulusOfContinuity p f ((2 : ℝ)⁻¹ ^ n) := by
    refine lpNorm_translate_sub_le_modulusOfContinuity hf ?_
    rw [dist_dyadicBasisElem_zero, pow_succ']
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    linarith
  have hmink' : lpNorm p (fun x ↦ ∫ t, (CantorDyadicGroup.rademacher n t : ℂ) * g t *
        (f (x + (t + e)) - f (x + t)) ∂CantorDyadicGroup.haar) ≤
      ∫ t, ‖g t‖ * lpNorm p (fun y ↦ f (y + e) - f y) ∂CantorDyadicGroup.haar := by
    simpa only [hnorm_φ, hshift_norm] using hmink
  refine hmink'.trans ?_
  rw [integral_mul_const, lpNorm_one_eq_integral_norm hg.integrable]
  exact mul_le_mul_of_nonneg_left hmod
    (integral_nonneg fun _ ↦ norm_nonneg _)

/-! ### 4. Lemma 6: Decomposition of the Dyadic-Block Matrix Kernel -/

/-- First piece `K_{1, n}` in the decomposition of `K_{2^n, 2^{n+1}-1}^T`:
`(∑_{k=0}^{2^n-1} t_{2^n + k, 2^{n+1} - 1}) * D_{2^n}`. -/
def decompKernel1 (T : ℕ → ℕ → ℝ) (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  (∑ k ∈ Finset.range (2 ^ n), T (2 ^ n + k) (2 ^ (n + 1) - 1)) *
    CantorDyadicGroup.dirichletKernel (2 ^ n) x

theorem decompKernel1_def (T : ℕ → ℕ → ℝ) (n : ℕ) (x : CantorDyadicGroup) :
    decompKernel1 T n x =
      (∑ k ∈ Finset.range (2 ^ n), T (2 ^ n + k) (2 ^ (n + 1) - 1)) *
        CantorDyadicGroup.dirichletKernel (2 ^ n) x := by rfl

/-- Second piece `K_{2, n}` in the decomposition of `K_{2^n, 2^{n+1}-1}^T`:
`r_n * ∑_{k=1}^{2^n-2} Δ t_{2^n + k, 2^{n+1} - 1} * k * K_k`. -/
noncomputable def decompKernel2 (T : ℕ → ℕ → ℝ) (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  CantorDyadicGroup.rademacher n x *
    ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
      rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1) * (k : ℝ) * CantorDyadicGroup.fejerKernel k x

theorem decompKernel2_def (T : ℕ → ℕ → ℝ) (n : ℕ) (x : CantorDyadicGroup) :
    decompKernel2 T n x =
      CantorDyadicGroup.rademacher n x *
        ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
          rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1) * (k : ℝ) *
            CantorDyadicGroup.fejerKernel k x := by rfl

/-- Third piece `K_{3, n}` in the decomposition of `K_{2^n, 2^{n+1}-1}^T`:
`r_n * t_{2^{n+1}-1, 2^{n+1}-1} * (2^n - 1) * K_{2^n - 1}`. -/
noncomputable def decompKernel3 (T : ℕ → ℕ → ℝ) (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  CantorDyadicGroup.rademacher n x * T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1) *
    ((2 ^ n - 1 : ℕ) : ℝ) * CantorDyadicGroup.fejerKernel (2 ^ n - 1) x

theorem decompKernel3_def (T : ℕ → ℕ → ℝ) (n : ℕ) (x : CantorDyadicGroup) :
    decompKernel3 T n x =
      CantorDyadicGroup.rademacher n x * T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1) *
        ((2 ^ n - 1 : ℕ) : ℝ) * CantorDyadicGroup.fejerKernel (2 ^ n - 1) x := by rfl

private theorem isCosetConst_dirichletKernel_of_le {m N : ℕ} (hm : m ≤ 2 ^ N) :
    CantorDyadicGroup.IsCosetConst N (CantorDyadicGroup.dirichletKernel m) := by
  have heq : CantorDyadicGroup.dirichletKernel m =
      fun x ↦ ∑ k ∈ Finset.range m, CantorDyadicGroup.walsh k x :=
    funext fun x ↦ CantorDyadicGroup.dirichletKernel_def m x
  rw [heq]
  exact CantorDyadicGroup.IsCosetConst.finset_sum _ fun k hk ↦
    CantorDyadicGroup.isCosetConst_walsh ((Finset.mem_range.mp hk).trans_le hm)

private theorem isCosetConst_fejerKernel_of_le {k N : ℕ} (hk : k ≤ 2 ^ N) :
    CantorDyadicGroup.IsCosetConst N (CantorDyadicGroup.fejerKernel k) := by
  have heq : CantorDyadicGroup.fejerKernel k =
      fun x ↦ (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k, CantorDyadicGroup.dirichletKernel j x :=
    funext fun x ↦ CantorDyadicGroup.fejerKernel_def k x
  rw [heq]
  refine (CantorDyadicGroup.IsCosetConst.finset_sum _ fun j hj ↦ ?_).smul ((k : ℝ)⁻¹)
  exact isCosetConst_dirichletKernel_of_le ((Finset.mem_Icc.mp hj).2.trans hk)

private theorem isCosetConst_rademacher_succ (n : ℕ) :
    CantorDyadicGroup.IsCosetConst (n + 1) (CantorDyadicGroup.rademacher n) := by
  have heq : CantorDyadicGroup.rademacher n = CantorDyadicGroup.walsh (2 ^ n) :=
    funext fun x ↦ CantorDyadicGroup.rademacher_def n x
  rw [heq]
  exact CantorDyadicGroup.isCosetConst_walsh
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))

/-- The first decomposition kernel `decompKernel1 T n` is constant on level-`(n + 1)` cosets. -/
theorem isCosetConst_decompKernel1 (T : ℕ → ℕ → ℝ) (n : ℕ) :
    CantorDyadicGroup.IsCosetConst (n + 1) (decompKernel1 T n) := by
  have heq : decompKernel1 T n =
      fun x ↦ (∑ k ∈ Finset.range (2 ^ n), T (2 ^ n + k) (2 ^ (n + 1) - 1)) •
        CantorDyadicGroup.dirichletKernel (2 ^ n) x := rfl
  rw [heq]
  exact (isCosetConst_dirichletKernel_of_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))).smul _

/-- The second decomposition kernel `decompKernel2 T n` is constant on level-`(n + 1)` cosets. -/
theorem isCosetConst_decompKernel2 (T : ℕ → ℕ → ℝ) (n : ℕ) :
    CantorDyadicGroup.IsCosetConst (n + 1) (decompKernel2 T n) := by
  refine (isCosetConst_rademacher_succ n).mul ?_
  refine CantorDyadicGroup.IsCosetConst.finset_sum _ fun k hk ↦ ?_
  have hk_le : k ≤ 2 ^ (n + 1) := by
    have h1 := (Finset.mem_Icc.mp hk).2
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega
  have heq : (fun x ↦ rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1) * (k : ℝ) *
      CantorDyadicGroup.fejerKernel k x) =
      fun x ↦ (rowDiff T (2 ^ n + k) (2 ^ (n + 1) - 1) * (k : ℝ)) •
        CantorDyadicGroup.fejerKernel k x := rfl
  rw [heq]
  exact (isCosetConst_fejerKernel_of_le hk_le).smul _

/-- The third decomposition kernel `decompKernel3 T n` is constant on level-`(n + 1)` cosets. -/
theorem isCosetConst_decompKernel3 (T : ℕ → ℕ → ℝ) (n : ℕ) :
    CantorDyadicGroup.IsCosetConst (n + 1) (decompKernel3 T n) := by
  have heq : decompKernel3 T n =
      fun x ↦ CantorDyadicGroup.rademacher n x *
        ((T (2 ^ (n + 1) - 1) (2 ^ (n + 1) - 1) * ((2 ^ n - 1 : ℕ) : ℝ)) •
          CantorDyadicGroup.fejerKernel (2 ^ n - 1) x) :=
    funext fun x ↦ by simp [decompKernel3_def, smul_eq_mul, mul_assoc]
  rw [heq]
  have hk_le : 2 ^ n - 1 ≤ 2 ^ (n + 1) := by
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega
  exact (isCosetConst_rademacher_succ n).mul ((isCosetConst_fejerKernel_of_le hk_le).smul _)

private theorem abel_sum_Icc (c S : ℕ → ℝ) (hS0 : S 0 = 0) :
    ∀ N ≥ 1,
      (∑ k ∈ Finset.Icc 1 N, c k * (S k - S (k - 1))) =
        (∑ k ∈ Finset.Icc 1 (N - 1), (c k - c (k + 1)) * S k) + c N * S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp [hS0]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.add_sub_cancel, ih]
    have hm1 : 1 ≤ m := hm
    have hsplit : ∑ k ∈ Finset.Icc 1 m, (c k - c (k + 1)) * S k =
        (∑ k ∈ Finset.Icc 1 (m - 1), (c k - c (k + 1)) * S k) + (c m - c (m + 1)) * S m := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 (m - 1)),
        show m - 1 + 1 = m by omega]
    rw [hsplit]
    ring

/-- Decomposition of the dyadic-block matrix transform kernel `K_{2^n, 2^{n+1}-1}^T` into three
coset-constant kernels (Lemma 6):
`K_{2^n, 2^{n+1}-1}^T = K_{1, n} + K_{2, n} + K_{3, n}` for every `1 ≤ n`. -/
theorem matrixValleePoussinKernel_two_pow_eq_decomp (T : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : CantorDyadicGroup) :
    matrixValleePoussinKernel T (2 ^ n) (2 ^ (n + 1) - 1) x =
      decompKernel1 T n x + decompKernel2 T n x + decompKernel3 T n x := by
  have h2n : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hn
    simpa using this
  have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  let M : ℕ := 2 ^ (n + 1) - 1
  have hIcc_eq : Finset.Icc (2 ^ n) M =
      (Finset.range (2 ^ n)).image (fun k ↦ 2 ^ n + k) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, M]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨l - 2 ^ n, ?_, Nat.add_sub_of_le hlo⟩
      omega
    · rintro ⟨k, hk, rfl⟩
      omega
  have hstep1 : matrixValleePoussinKernel T (2 ^ n) M x =
      ∑ k ∈ Finset.range (2 ^ n),
        T (2 ^ n + k) M * CantorDyadicGroup.dirichletKernel (2 ^ n + k) x := by
    rw [matrixValleePoussinKernel_def, hIcc_eq,
      Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [CantorDyadicGroup.dirichletKernel_def]
  have hstep2 : matrixValleePoussinKernel T (2 ^ n) M x =
      decompKernel1 T n x +
        CantorDyadicGroup.rademacher n x *
          ∑ k ∈ Finset.range (2 ^ n), T (2 ^ n + k) M * CantorDyadicGroup.dirichletKernel k x := by
    rw [hstep1]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        T (2 ^ n + k) M * CantorDyadicGroup.dirichletKernel (2 ^ n + k) x =
          T (2 ^ n + k) M * CantorDyadicGroup.dirichletKernel (2 ^ n) x +
            CantorDyadicGroup.rademacher n x *
              (T (2 ^ n + k) M * CantorDyadicGroup.dirichletKernel k x) := by
      intro k hk
      rw [dirichletKernel_two_pow_add (Finset.mem_range.mp hk)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      decompKernel1_def]
  have hrange_split : Finset.range (2 ^ n) = insert 0 (Finset.Icc 1 (2 ^ n - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (2 ^ n - 1) := by simp
  have hD0 : CantorDyadicGroup.dirichletKernel 0 x = 0 := by
    simp [CantorDyadicGroup.dirichletKernel_def]
  have hsum_Icc :
      (∑ k ∈ Finset.range (2 ^ n), T (2 ^ n + k) M * CantorDyadicGroup.dirichletKernel k x) =
        ∑ k ∈ Finset.Icc 1 (2 ^ n - 1),
          T (2 ^ n + k) M * CantorDyadicGroup.dirichletKernel k x := by
    rw [hrange_split, Finset.sum_insert h0_not_mem, hD0, mul_zero, zero_add]
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, CantorDyadicGroup.dirichletKernel j x
  have hS0 : S 0 = 0 := by simp [S]
  have hS_diff : ∀ k ≥ 1, S k - S (k - 1) = CantorDyadicGroup.dirichletKernel k x := by
    intro k hk
    simp only [S]
    have hsplit : ∑ j ∈ Finset.Icc 1 k, CantorDyadicGroup.dirichletKernel j x =
        (∑ j ∈ Finset.Icc 1 (k - 1), CantorDyadicGroup.dirichletKernel j x) +
          CantorDyadicGroup.dirichletKernel k x := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 (k - 1)),
        show k - 1 + 1 = k by omega]
    rw [hsplit]
    ring
  have hS_fejer : ∀ k ≥ 1, S k = (k : ℝ) * CantorDyadicGroup.fejerKernel k x := by
    intro k hk
    rw [CantorDyadicGroup.fejerKernel_def, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have habel := abel_sum_Icc (fun k ↦ T (2 ^ n + k) M) S hS0 (2 ^ n - 1) (by omega)
  have hIcc_rewrite :
      (∑ k ∈ Finset.Icc 1 (2 ^ n - 1), T (2 ^ n + k) M * CantorDyadicGroup.dirichletKernel k x) =
        ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), T (2 ^ n + k) M * (S k - S (k - 1)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hS_diff k (Finset.mem_Icc.mp hk).1]
  have hN_sub : (2 ^ n - 1) - 1 = 2 ^ n - 2 := by omega
  have hN_idx : 2 ^ n + (2 ^ n - 1) = M := by
    dsimp only [M]
    omega
  rw [hstep2, hsum_Icc, hIcc_rewrite, habel, hN_sub, hN_idx, hS_fejer (2 ^ n - 1) (by omega)]
  have hsum2 :
      (∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
          (T (2 ^ n + k) M - T (2 ^ n + (k + 1)) M) * S k) =
        ∑ k ∈ Finset.Icc 1 (2 ^ n - 2),
          rowDiff T (2 ^ n + k) M * (k : ℝ) * CantorDyadicGroup.fejerKernel k x := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hS_fejer k (Finset.mem_Icc.mp hk).1, rowDiff_def]
    have hidx : 2 ^ n + k + 1 = 2 ^ n + (k + 1) := by omega
    rw [hidx]
    ring
  rw [hsum2, decompKernel2_def, decompKernel3_def]
  dsimp only [M]
  ring

end Papers.arxiv_2304_06003
