module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2311_13506.BifurcationFold
public import Papers.arxiv_2311_13506.BifurcationSimple
public import Papers.arxiv_2311_13506.Defs
public import Papers.arxiv_2311_13506.ExamplesFold
public import Papers.arxiv_2311_13506.ExamplesSpectrum
public import Papers.arxiv_2311_13506.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Section 3.2 Concrete Bifurcation Examples: Figure 4 Quartic Coalescence

Formalization of the quartic degenerate-Hessian coalescence example
in Section 3.2 of Aguiar and Soares (`arXiv:2311.13506v1`), proved under standard Lean axioms.

## Main declarations

- `admissibleSystem_fig4W1`, `admissibleSystem_fig4W2`: explicit diffusive input-additive ODE
  equations on `fig4W1` and `fig4W2`.
- `exists_fig4_transcritical_branch`: transcritical bifurcation branch `(0, 0, b(λ))` of `fig4W1`
  under `g_x + 2 h₁ = 0`.
- `hessianQuadH_fig4W2`: `hessianQuadH fig4W2 g h ![0, 1] = ![0, g_{xx} + 2 h_{11}] ∈ Im`.
- `fig4_quartic_implicit_derivs`: implicit curve `(z₄, z_λ)` with exact repaired 1st–4th
  derivatives (`z''_4(0) = +(g_{xx}+2h_{11})/h₁`,
  `z^{(4)}_λ(0) = -3(g_{xx}+2h_{11})^4/(4 h₁^3 (g_{xλ}+2h_{1λ}))`).
- `exists_fig4_quartic_branches`: existence of two distinct `|λ|^{1/4}` / `√|λ|`-rate bifurcation
  branches alongside the linear branch `(0, 0, 0, 0, b(λ))`.
- `fig4_quartic_direction_counterexample`: polynomial counterexample establishing the sign errors
  in `main.tex:1804,1807`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2):
- Example `\label{ex_gener_1_bif}` (L1768–1813): `exists_fig4_transcritical_branch`,
  `hessianQuadH_fig4W2`, `fig4_quartic_implicit_derivs`, `exists_fig4_quartic_branches`,
  `fig4_quartic_direction_counterexample`.

## Formalization Notes

- Example `\label{ex_gener_1_bif}` (`main.tex:1804,1807`) inverted the signs of `z''_4(0)` and
  `z^{(4)}_λ(0)`: the true values are `+(g_{xx}+2h_{11}) / h₁` and
  `-3 (g_{xx}+2h_{11})^4 / (4 h₁^3 (g_{xλ}+2h_{1λ}))` (`fig4_quartic_implicit_derivs`,
  `fig4_quartic_direction_counterexample`), and `main.tex:1812` prints 6 entries
  `(0, 0, 0, 0, 0, b(λ))` for the 5-cell branch `(0, 0, 0, 0, b(λ))`.
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Filter Set
open scoped Topology ContDiff

/-! ### 1. Quartic Taylor-Inversion Helpers -/

section QuarticHelpers

private lemma tendsto_div_pow_taylor {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n : ℕ∞ω) f 0) (hz : ∀ m < n, iteratedDeriv m f 0 = 0) :
    Tendsto (fun x : ℝ ↦ f x / x ^ n) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv n f 0 / (Nat.factorial n : ℝ))) := by
  obtain ⟨u, hu_o, h0u, hu_cd⟩ := hf.contDiffOn' le_rfl (by simp)
  obtain ⟨R, hR, hRu⟩ := Metric.isOpen_iff.mp hu_o 0 h0u
  let r : ℝ := R / 2; have hr : 0 < r := half_pos hR
  have ht := Real.taylor_tendsto (convex_Icc (-r) r) ⟨neg_nonpos.mpr hr.le, hr.le⟩
    ((by simpa using hu_cd : ContDiffOn ℝ (n : ℕ∞ω) f u).mono fun _ hx ↦ hRu (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.mpr hx).trans_lt (half_lt_self hR)))
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)] at ht
  have h0w (m) (hm : m ≤ n) : iteratedDerivWithin m f (Set.Icc (-r) r) 0 = iteratedDeriv m f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hf.of_le (by exact_mod_cast hm)) ⟨by linarith, hr.le⟩
  have ht' : Tendsto (fun x : ℝ ↦ (f x - (iteratedDeriv n f 0 / (Nat.factorial n : ℝ)) * x ^ n) /
      x ^ n) (𝓝[≠] 0) (𝓝 0) :=
    (ht.mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall fun x ↦ by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm; rw [h0w m hm.le, hz m hm, smul_zero],
        zero_add, sub_zero, h0w n le_rfl, smul_eq_mul]; ring_nf)
  exact ((ht'.add_const (iteratedDeriv n f 0 / (Nat.factorial n : ℝ))).congr'
    (eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hxn : x ^ n ≠ 0 := pow_ne_zero n hx; field_simp [hxn]; ring)).trans (by rw [zero_add])

private lemma iteratedDeriv_three_four_comp_of_deriv_zero {f₁ g₁ : ℝ → ℝ}
    (hf₁ : ContDiffAt ℝ 4 f₁ 0) (hg₁ : ContDiffAt ℝ 4 g₁ 0)
    (hg₁0 : g₁ 0 = 0) (hg₁1 : deriv g₁ 0 = 0) (hf₁1 : deriv f₁ 0 = 0) :
    iteratedDeriv 3 (f₁ ∘ g₁) 0 = 0 ∧
      iteratedDeriv 4 (f₁ ∘ g₁) 0 = 3 * iteratedDeriv 2 f₁ 0 * (iteratedDeriv 2 g₁ 0) ^ 2 := by
  have hcd {u : ℝ → ℝ} {a : ℝ} (hu : ContDiffAt ℝ 4 u a) : ContDiffAt ℝ 3 (deriv u) a := by
    rw [show deriv u = fun s ↦ fderiv ℝ u s 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hu.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hev : deriv (f₁ ∘ g₁) =ᶠ[𝓝 0] (deriv f₁ ∘ g₁) * deriv g₁ :=
    ((hg₁.continuousAt.eventually (hg₁0 ▸ ((hf₁.of_le (by norm_num)).eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt one_ne_zero)).and (((hg₁.of_le (by norm_num)).eventually
        (by simp)).mono fun _ hx ↦ hx.differentiableAt one_ne_zero)).mono
      fun x ⟨hfx, hgx⟩ ↦ (hfx.hasDerivAt.comp x hgx.hasDerivAt).deriv
  have hdf₁_at : ContDiffAt ℝ 3 (deriv f₁) (g₁ 0) := by simpa [hg₁0] using hcd hf₁
  let A : ℝ → ℝ := deriv f₁ ∘ g₁
  have hA_cd : ContDiffAt ℝ 3 A 0 := hdf₁_at.comp 0 (hg₁.of_le (by norm_num))
  have hA0 : A 0 = 0 := by simp [A, hg₁0, hf₁1]
  have hA1 : deriv A 0 = 0 := by simpa [A, hg₁1] using ((hdf₁_at.differentiableAt
    (by norm_num)).hasDerivAt.comp 0 (hg₁.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hA2 : iteratedDeriv 2 A 0 = iteratedDeriv 2 f₁ 0 * iteratedDeriv 2 g₁ 0 := by
    have hfd : fderiv ℝ (deriv f₁) 0 =
        ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 f₁ 0) := by
      have hh := ((hcd hf₁).differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.fderiv
      rwa [show deriv (deriv f₁) 0 = iteratedDeriv 2 f₁ 0 from by
        rw [← iteratedDeriv_one (f := f₁), ← iteratedDeriv_succ]] at hh
    simpa [A, hg₁0, hg₁1, hfd, mul_comm] using TauCeti.iteratedDeriv_two_comp
      (hdf₁_at.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) (hg₁.of_le (by norm_num))
  refine ⟨?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hev.iteratedDeriv_eq 2,
      iteratedDeriv_mul (hA_cd.of_le (by norm_num)) ((hcd hg₁).of_le (by norm_num))]
    simp [Finset.sum_range_succ, hA0, hA1, hg₁1]
  · rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ', hev.iteratedDeriv_eq 3,
      iteratedDeriv_mul hA_cd (hcd hg₁)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      iteratedDeriv_zero, iteratedDeriv_one, hA0, hA1, hA2, mul_zero, zero_mul, add_zero, hg₁1]
    rw [show deriv (deriv g₁) 0 = iteratedDeriv 2 g₁ 0 from by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]; norm_num [Nat.choose]; ring

private lemma exists_pos_quartic_branch {φ : ℝ → ℝ}
    (hφ_cd : ContDiffAt ℝ 4 φ 0) (hφ0 : φ 0 = 0) (hφ1 : deriv φ 0 = 0)
    (hφ2 : iteratedDeriv 2 φ 0 = 0) (hφ3 : iteratedDeriv 3 φ 0 = 0)
    (hφ4 : 0 < iteratedDeriv 4 φ 0) :
    ∃ (δ : ℝ) (t : ℝ → ℝ), 0 < δ ∧ t 0 = 0 ∧ ContinuousOn t (Set.Ico 0 δ) ∧
      (∀ lam ∈ Set.Ico 0 δ, φ (t lam) = lam) ∧ (∀ lam ∈ Set.Ioo 0 δ, 0 < t lam) ∧
      Tendsto t (𝓝[>] 0) (𝓝[≠] 0) ∧
      Tendsto (fun lam ↦ |t lam| / |lam| ^ ((1 : ℝ) / 4)) (𝓝[>] 0)
        (𝓝 ((24 / |iteratedDeriv 4 φ 0|) ^ ((1 : ℝ) / 4))) := by
  obtain ⟨u, hu_o, h0u, hu_cd⟩ := hφ_cd.contDiffOn' le_rfl (by simp)
  replace hu_cd : ContDiffOn ℝ 4 φ u := by simpa using hu_cd
  obtain ⟨R, hR, hRu⟩ := Metric.isOpen_iff.mp hu_o 0 h0u
  have hck (m) (hm : m ≤ 4) : ContinuousOn (iteratedDeriv m φ) u :=
    (hu_cd.continuousOn_iteratedDerivWithin (m := m) (by exact_mod_cast hm)
      hu_o.uniqueDiffOn).congr fun _ hx ↦ (iteratedDerivWithin_of_isOpen hu_o hx).symm
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := Metric.eventually_nhds_iff.mp
    (((hck 4 le_rfl).continuousWithinAt h0u).continuousAt (hu_o.mem_nhds h0u) |>.eventually
      (isOpen_Ioi.mem_nhds hφ4))
  let r : ℝ := min (R / 2) (r₁ / 2); have hr : 0 < r := lt_min (half_pos hR) (half_pos hr₁)
  have hsub_u : Set.Icc 0 r ⊆ u := fun t ht ↦ hRu (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hR)))
  have h0r : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hr.le⟩
  have step {f' : ℝ → ℝ} (hc : ContinuousOn f' (Set.Icc 0 r))
      (hpos : ∀ t ∈ interior (Set.Icc 0 r), 0 < deriv f' t) : StrictMonoOn f' (Set.Icc 0 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r) hc hpos
  have hd3 := step ((hck 3 (by omega)).mono hsub_u) fun t ht ↦ by
    rw [← iteratedDeriv_succ]; refine hr₁_pos ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (interior_subset ht).1]
    exact (interior_subset ht).2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁))
  have hd2 := step ((hck 2 (by omega)).mono hsub_u) fun t ht ↦ by
    rw [interior_Icc] at ht; rw [← iteratedDeriv_succ]
    simpa [hφ3] using hd3 h0r ⟨ht.1.le, ht.2.le⟩ ht.1
  have hd1 := step ((hck 1 (by omega)).mono hsub_u) fun t ht ↦ by
    rw [interior_Icc] at ht; rw [← iteratedDeriv_succ]
    simpa [hφ2] using hd2 h0r ⟨ht.1.le, ht.2.le⟩ ht.1
  have hφ_cont : ContinuousOn φ (Set.Icc 0 r) := hu_cd.continuousOn.mono hsub_u
  have hmono := step hφ_cont fun t ht ↦ by
    rw [interior_Icc] at ht; simpa [iteratedDeriv_one, hφ1] using hd1 h0r ⟨ht.1.le, ht.2.le⟩ ht.1
  have hφr : 0 < φ r := by simpa [hφ0] using hmono h0r ⟨hr.le, le_rfl⟩ hr
  let δ : ℝ := φ r
  have hbij : Set.BijOn φ (Set.Icc 0 r) (Set.Icc 0 δ) :=
    ⟨fun _ ht ↦ ⟨by simpa [hφ0] using hmono.monotoneOn h0r ht ht.1,
      hmono.monotoneOn ht ⟨hr.le, le_rfl⟩ ht.2⟩, hmono.injOn,
      fun _ hy ↦ intermediate_value_Icc hr.le hφ_cont (by rwa [hφ0])⟩
  let hPos : Set.Icc 0 r ≃ₜ Set.Icc 0 δ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (hbij.mapsTo.restrict φ _ _) hbij.bijective)
    ((continuousOn_iff_continuous_domRestrict.mp hφ_cont).subtype_mk _)
  let t : ℝ → ℝ := fun lam ↦ if h : lam ∈ Set.Icc 0 δ then (hPos.symm ⟨lam, h⟩).1 else 0
  have ht_cont : ContinuousOn t (Set.Ico 0 δ) := by
    rw [continuousOn_iff_continuous_domRestrict, show (Set.Ico 0 δ).domRestrict t =
        fun x ↦ (hPos.symm ⟨x.1, Set.Ico_subset_Icc_self x.2⟩).1 from funext fun x ↦ by
      simp only [t, Set.domRestrict, Set.Ico_subset_Icc_self x.2, ↓reduceDIte]]
    exact continuous_subtype_val.comp
      (hPos.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have ht_mem (lam) (hl : lam ∈ Set.Ico 0 δ) : t lam ∈ Set.Icc 0 r ∧ φ (t lam) = lam := by
    have h := Set.Ico_subset_Icc_self hl; simp only [t, h, ↓reduceDIte]
    exact ⟨(hPos.symm ⟨lam, h⟩).2, congrArg Subtype.val (hPos.apply_symm_apply ⟨lam, h⟩)⟩
  have ht0 : t 0 = 0 := by
    have h0φ : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, hφr.le⟩; simp only [t, h0φ, ↓reduceDIte]
    exact congrArg Subtype.val (hPos.symm_apply_eq.mpr
      (Subtype.ext hφ0.symm : (⟨0, h0φ⟩ : Set.Icc 0 δ) = hPos ⟨0, h0r⟩))
  have ht_gt (lam) (hl : lam ∈ Set.Ioo 0 δ) : 0 < t lam :=
    lt_of_le_of_ne (ht_mem lam ⟨hl.1.le, hl.2⟩).1.1 fun heq ↦
      hl.1.ne (by have h0 := (ht_mem lam ⟨hl.1.le, hl.2⟩).2; rwa [← heq, hφ0] at h0)
  have hIoo_eq : 𝓝[Set.Ioo 0 δ] (0 : ℝ) = 𝓝[>] 0 := by
    rw [show Set.Ioo (0 : ℝ) δ = Set.Ioi 0 ∩ Set.Iio δ from rfl, Set.inter_comm]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hφr))
  have htendNE : Tendsto t (𝓝[>] 0) (𝓝[≠] 0) := hIoo_eq ▸
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [ht0] using ((ht_cont 0 ⟨le_rfl, hφr⟩).mono Set.Ioo_subset_Ico_self).tendsto)
      (eventually_nhdsWithin_of_forall fun lam hl ↦ (ht_gt lam hl).ne')
  have hpow4 : Tendsto (fun lam ↦ (t lam) ^ 4 / |lam|) (𝓝[>] 0)
      (𝓝 (24 / |iteratedDeriv 4 φ 0|)) := by
    have htay : Tendsto (fun x : ℝ ↦ φ x / x ^ 4) (𝓝[≠] 0) (𝓝 (iteratedDeriv 4 φ 0 / 24)) := by
      simpa [Nat.factorial] using tendsto_div_pow_taylor (n := 4) hφ_cd fun m hm ↦ by
        rcases m with _ | _ | _ | _ | m <;> first | simp [hφ0, hφ1, hφ2, hφ3] | omega
    rw [abs_of_pos hφ4, ← hIoo_eq]
    exact ((by simpa [inv_div] using htay.inv₀ (div_ne_zero hφ4.ne' (by norm_num)) :
      Tendsto (fun x : ℝ ↦ x ^ 4 / φ x) (𝓝[≠] 0) _).comp (hIoo_eq ▸ htendNE)).congr'
      (eventually_nhdsWithin_of_forall fun lam hl ↦ by
        simp [(ht_mem lam ⟨hl.1.le, hl.2⟩).2, abs_of_pos hl.1])
  refine ⟨δ, t, hφr, ht0, ht_cont, fun l hl ↦ (ht_mem l hl).2, ht_gt, htendNE,
    ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp hpow4).congr' ?_⟩
  rw [← hIoo_eq]; exact eventually_nhdsWithin_of_forall fun lam hl ↦ by
    have ht_pos : 0 < t lam := ht_gt lam hl; dsimp only [Function.comp_apply]
    rw [Real.div_rpow (pow_nonneg ht_pos.le 4) (abs_nonneg lam), abs_of_pos ht_pos,
      ← Real.rpow_natCast (t lam) 4, ← Real.rpow_mul ht_pos.le]; norm_num

private lemma exists_quartic_branches_of_ne_zero {φ : ℝ → ℝ}
    (hφ_cd : ContDiffAt ℝ 4 φ 0) (hφ0 : φ 0 = 0) (hφ1 : deriv φ 0 = 0)
    (hφ2 : iteratedDeriv 2 φ 0 = 0) (hφ3 : iteratedDeriv 3 φ 0 = 0)
    (hφ4 : iteratedDeriv 4 φ 0 ≠ 0) :
    ∃ (δ : ℝ) (D₂ : Set ℝ) (tPos tNeg : ℝ → ℝ),
      0 < δ ∧ ((0 < iteratedDeriv 4 φ 0 ∧ D₂ = Set.Ico 0 δ) ∨
        (iteratedDeriv 4 φ 0 < 0 ∧ D₂ = Set.Ioc (-δ) 0)) ∧
      tPos 0 = 0 ∧ tNeg 0 = 0 ∧ ContinuousOn tPos D₂ ∧ ContinuousOn tNeg D₂ ∧
      (∀ lam ∈ D₂, φ (tPos lam) = lam ∧ φ (tNeg lam) = lam) ∧
      (∀ lam ∈ D₂ \ {0}, tPos lam ≠ tNeg lam ∧ tPos lam ≠ 0 ∧ tNeg lam ≠ 0) ∧
      Tendsto tPos (𝓝[D₂ \ {0}] 0) (𝓝[≠] 0) ∧ Tendsto tNeg (𝓝[D₂ \ {0}] 0) (𝓝[≠] 0) ∧
      Tendsto (fun lam ↦ |tPos lam| / |lam| ^ ((1 : ℝ) / 4)) (𝓝[D₂ \ {0}] 0)
        (𝓝 ((24 / |iteratedDeriv 4 φ 0|) ^ ((1 : ℝ) / 4))) ∧
      Tendsto (fun lam ↦ |tNeg lam| / |lam| ^ ((1 : ℝ) / 4)) (𝓝[D₂ \ {0}] 0)
        (𝓝 ((24 / |iteratedDeriv 4 φ 0|) ^ ((1 : ℝ) / 4))) := by
  have hneg0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_neg (G := ℝ)).continuousAt (x := (0 : ℝ))).tendsto
  have hpos_pair {ψ : ℝ → ℝ} (hψ_cd : ContDiffAt ℝ 4 ψ 0) (hψ0 : ψ 0 = 0) (hψ1 : deriv ψ 0 = 0)
      (hψ2 : iteratedDeriv 2 ψ 0 = 0) (hψ3 : iteratedDeriv 3 ψ 0 = 0)
      (hψ4 : 0 < iteratedDeriv 4 ψ 0) :
      ∃ (δ : ℝ) (tP tN : ℝ → ℝ), 0 < δ ∧ tP 0 = 0 ∧ tN 0 = 0 ∧
        ContinuousOn tP (Set.Ico 0 δ) ∧ ContinuousOn tN (Set.Ico 0 δ) ∧
        (∀ lam ∈ Set.Ico 0 δ, ψ (tP lam) = lam ∧ ψ (tN lam) = lam) ∧
        (∀ lam ∈ Set.Ioo 0 δ, 0 < tP lam ∧ tN lam < 0) ∧
        Tendsto tP (𝓝[>] 0) (𝓝[≠] 0) ∧ Tendsto tN (𝓝[>] 0) (𝓝[≠] 0) ∧
        Tendsto (fun lam ↦ |tP lam| / |lam| ^ ((1 : ℝ) / 4)) (𝓝[>] 0)
          (𝓝 ((24 / |iteratedDeriv 4 ψ 0|) ^ ((1 : ℝ) / 4))) ∧
        Tendsto (fun lam ↦ |tN lam| / |lam| ^ ((1 : ℝ) / 4)) (𝓝[>] 0)
          (𝓝 ((24 / |iteratedDeriv 4 ψ 0|) ^ ((1 : ℝ) / 4))) := by
    obtain ⟨δ₁, tP, hδ₁, htP0, htP_cont, htP_eq, htP_gt, htP_ne, hrateP⟩ :=
      exists_pos_quartic_branch hψ_cd hψ0 hψ1 hψ2 hψ3 hψ4
    let ψ_n : ℝ → ℝ := fun x ↦ ψ (-x)
    have hψn4 : 0 < iteratedDeriv 4 ψ_n 0 := by
      simp only [ψ_n, iteratedDeriv_comp_neg]; norm_num; exact hψ4
    obtain ⟨δ₂, uN, hδ₂, huN0, huN_cont, huN_eq, huN_gt, huN_ne, hrateN⟩ :=
      exists_pos_quartic_branch (φ := ψ_n)
        ((show ContDiffAt ℝ 4 ψ (-0) from by simpa using hψ_cd).comp 0 contDiff_neg.contDiffAt)
        (by simpa [ψ_n] using hψ0) (by simp [ψ_n, deriv_comp_neg, hψ1])
        (by simp [ψ_n, iteratedDeriv_comp_neg, hψ2])
        (by simp [ψ_n, iteratedDeriv_comp_neg, hψ3]) hψn4
    let δ := min δ₁ δ₂
    have hs₁ : Set.Ico 0 δ ⊆ Set.Ico 0 δ₁ := Set.Ico_subset_Ico_right (min_le_left _ _)
    have hs₂ : Set.Ico 0 δ ⊆ Set.Ico 0 δ₂ := Set.Ico_subset_Ico_right (min_le_right _ _)
    have hneg_t : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hneg0.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ ↦ neg_ne_zero.mpr)
    refine ⟨δ, tP, fun lam ↦ -uN lam, lt_min hδ₁ hδ₂, htP0, by simp [huN0], htP_cont.mono hs₁,
      (huN_cont.mono hs₂).neg, fun l hl ↦ ⟨htP_eq l (hs₁ hl), huN_eq l (hs₂ hl)⟩,
      fun l hl ↦ ⟨htP_gt l ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_left _ _)⟩,
        neg_lt_zero.mpr (huN_gt l ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_right _ _)⟩)⟩,
      htP_ne, hneg_t.comp huN_ne, hrateP, ?_⟩
    rw [show iteratedDeriv 4 ψ 0 = iteratedDeriv 4 ψ_n 0 from by
      simp only [ψ_n, iteratedDeriv_comp_neg]; norm_num]
    exact hrateN.congr fun _ ↦ by simp
  rcases lt_or_gt_of_ne hφ4 with hneg | hpos
  · have hnd : deriv (-φ) 0 = 0 := by
      simp [((hφ_cd.differentiableAt (by norm_num)).hasDerivAt.neg).deriv, hφ1]
    obtain ⟨δ, uP, uN, hδ, h0p, h0n, hcp, hcn, heq, hgt, htp, htn, hrp, hrn⟩ :=
      hpos_pair hφ_cd.neg (by simp [hφ0]) hnd (by simpa [iteratedDeriv_fun_neg] using hφ2)
        (by simpa [iteratedDeriv_fun_neg] using hφ3) (by simpa [iteratedDeriv_fun_neg] using hneg)
    let D₂ := Set.Ioc (-δ) 0
    have htend_neg : Tendsto (fun lam : ℝ ↦ -lam) (𝓝[D₂ \ {0}] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hneg0.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hl ↦ neg_pos.mpr (lt_of_le_of_ne hl.1.2 hl.2))
    have hnm (lam) (hl : lam ∈ D₂) : -lam ∈ Set.Ico 0 δ := ⟨neg_nonneg.mpr hl.2, neg_lt.mp hl.1⟩
    have hnI (lam) (hl : lam ∈ D₂ \ {0}) : -lam ∈ Set.Ioo 0 δ :=
      ⟨neg_pos.mpr (lt_of_le_of_ne hl.1.2 hl.2), neg_lt.mp hl.1.1⟩
    refine ⟨δ, D₂, fun l ↦ uP (-l), fun l ↦ uN (-l), hδ, .inr ⟨hneg, rfl⟩, by simp [h0p],
      by simp [h0n], hcp.comp continuous_neg.continuousOn hnm, hcn.comp continuous_neg.continuousOn
      hnm, fun l hl ↦ ⟨by simpa using neg_eq_iff_eq_neg.mp (heq (-l) (hnm l hl)).1,
        by simpa using neg_eq_iff_eq_neg.mp (heq (-l) (hnm l hl)).2⟩,
      fun l hl ↦ ⟨((hgt (-l) (hnI l hl)).2.trans (hgt (-l) (hnI l hl)).1).ne',
        (hgt (-l) (hnI l hl)).1.ne', (hgt (-l) (hnI l hl)).2.ne⟩,
      htp.comp htend_neg, htn.comp htend_neg,
      by simpa [iteratedDeriv_fun_neg] using (hrp.comp htend_neg).congr fun _ ↦ by simp,
      by simpa [iteratedDeriv_fun_neg] using (hrn.comp htend_neg).congr fun _ ↦ by simp⟩
  · obtain ⟨δ, tP, tN, hδ, h0p, h0n, hcp, hcn, heq, hgt, htp, htn, hrp, hrn⟩ :=
      hpos_pair hφ_cd hφ0 hφ1 hφ2 hφ3 hpos
    have hD₂_diff : Set.Ico 0 δ \ {0} = Set.Ioo 0 δ := by ext; simp [lt_iff_le_and_ne, eq_comm]
    have hmono : 𝓝[Set.Ico 0 δ \ {0}] (0 : ℝ) ≤ 𝓝[>] 0 :=
      nhdsWithin_mono 0 fun _ hl ↦ (hD₂_diff ▸ hl).1
    refine ⟨δ, Set.Ico 0 δ, tP, tN, hδ, .inl ⟨hpos, rfl⟩, h0p, h0n, hcp, hcn, heq,
      fun l hl ↦ let hl' := hD₂_diff ▸ hl; ⟨((hgt l hl').2.trans (hgt l hl').1).ne',
        (hgt l hl').1.ne', (hgt l hl').2.ne⟩,
      htp.mono_left hmono, htn.mono_left hmono, hrp.mono_left hmono, hrn.mono_left hmono⟩

end QuarticHelpers

/-! ### 2. Figure 4 Quartic Coalescence (`\label{ex_gener_1_bif}`, `g_x + 2 h₁ = 0`) -/

section Fig4Example

private lemma tailSystem_fig4W2_apply (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (xc x4 x5 p : ℝ) :
    tailSystem fig4W2 g h (xc, ![x4, x5], p) =
      ![g (x4, p) + 2 * h (x4, xc, p), g (x5, p) + h (x5, xc, p) + h (x5, x4, p)] := by
  ext i; fin_cases i <;> simp [tailSystem_apply, Fin.sum_univ_two, fig4W2_apply, add_assoc]

private lemma fig4W2_dropFirst_mulVec {gx h1 : ℝ} (hcond : gx + 2 * h1 = 0) (u : Fin 2 → ℝ) :
    dropFirstSubmatrix (gx • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      h1 • fig4W2.outLaplacian) *ᵥ u = ![0, -h1 * u 0] := by
  have hmat : dropFirstSubmatrix (gx • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      h1 • fig4W2.outLaplacian) = Matrix.of ![![0, 0], ![-h1, 0]] := by
    have hg := eq_neg_of_add_eq_zero_left hcond
    ext a b; fin_cases a <;> fin_cases b <;> simp [hg, fig4W2_outLaplacian] <;> ring
  rw [hmat]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit diffusive input-additive ODE equations for `fig4W1`. -/
theorem admissibleSystem_fig4W1 (g : ℝ × ℝ → ℝ) {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (x : Fin 3 → ℝ) (p : ℝ) :
    admissibleSystem fig4W1 g h (x, p) =
      ![g (x 0, p), g (x 1, p) + h (x 1, x 0, p),
        g (x 2, p) + h (x 2, x 0, p) + h (x 2, x 1, p)] := by
  ext i; fin_cases i <;>
    simp [admissibleSystem_apply, Fin.sum_univ_three, fig4W1_apply, hdiff _ p, add_assoc]

/-- Explicit diffusive input-additive ODE equations for `fig4W2`. -/
theorem admissibleSystem_fig4W2 (g : ℝ × ℝ → ℝ) {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (x : Fin 3 → ℝ) (p : ℝ) :
    admissibleSystem fig4W2 g h (x, p) =
      ![g (x 0, p), g (x 1, p) + 2 * h (x 1, x 0, p),
        g (x 2, p) + h (x 2, x 0, p) + h (x 2, x 1, p)] := by
  ext i; fin_cases i <;>
    simp [admissibleSystem_apply, Fin.sum_univ_three, fig4W2_apply, hdiff _ p, add_assoc]

/-- Under `g_x + 2 h₁ = 0` with `h₁ ≠ 0`, `g_{xx} + 2 h_{11} ≠ 0`, and `g_{xλ} + 2 h_{1λ} ≠ 0`
(`L1771–1778`), `admissibleSystem fig4W1 g h` admits a `C⁴` transcritical bifurcation branch
`(0, 0, b(λ))` with `b'(0) = -2 (g_{xλ} + 2 h_{1λ}) / (g_{xx} + 2 h_{11}) ≠ 0`, and near `(0, 0)`
all 3-cell equilibria of `admissibleSystem fig4W1 g h` satisfy `x₀ = x₁ = 0` and
`x₂ = 0 ∨ x₂ = b(λ)`. -/
theorem exists_fig4_transcritical_branch {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 5 g (0, 0)) (hh : ContDiffAt ℝ 5 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + 2 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (b : ℝ → ℝ), 0 < δ ∧ ContDiffOn ℝ 4 b (Set.Ioo (-δ) δ) ∧ b 0 = 0 ∧
      deriv b 0 = -2 *
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
        (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ∧
      deriv b 0 ≠ 0 ∧ (∀ p ∈ Set.Ioo (-δ) δ, p ≠ 0 → b p ≠ 0) ∧
      IsBifurcationBranch (admissibleSystem fig4W1 g h) (Set.Ioo (-δ) δ) (fun p ↦ ![0, 0, b p]) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
        g (q.1, q.2) + 2 * h (q.1, 0, q.2) = 0 ↔ q.1 = 0 ∨ q.1 = b q.2) ∧
      (∀ᶠ q : (Fin 3 → ℝ) × ℝ in 𝓝 (0, 0),
        admissibleSystem fig4W1 g h q = 0 →
          q.1 0 = 0 ∧ q.1 1 = 0 ∧ (q.1 2 = 0 ∨ q.1 2 = b q.2)) := by
  obtain ⟨δ, b, hδ, hb_cd, hb0, hb_deriv, hb_deriv_ne, hb_ne, hgp0, hbp_eq, hbp_iff⟩ :=
    exists_transcritical_scalar_branch (k := 4) 2 (by norm_num) hdiff hg hh hg0 hcond hxx hxlam
  have hgx : deriv (fun x ↦ g (x, 0)) 0 ≠ 0 := by intro h0; apply hh1; linarith
  have h15 : (1 : ℕ∞ω) ≤ 5 := by norm_num
  have hF1_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ g q + h (q.1, 0, q.2)) (0, 0) :=
    (hg.of_le h15).add ((hh.of_le h15).comp (f := fun q : ℝ × ℝ ↦ (q.1, (0 : ℝ), q.2)) (0, 0)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)))
  have hF1_0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) + h (0, 0, p) = 0 :=
    hg0.mono fun p hp ↦ by rw [hp, hdiff 0 p, add_zero]
  have hF1_dx : deriv (fun x ↦ g (x, 0) + h (x, 0, 0)) 0 ≠ 0 := by
    have hdg : DifferentiableAt ℝ (fun x ↦ g (x, 0)) 0 :=
      ((hg.of_le h15).comp (f := fun x : ℝ ↦ (x, (0 : ℝ))) 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
    have hdh : DifferentiableAt ℝ (fun u ↦ h (u, 0, 0)) 0 :=
      ((hh.of_le h15).comp (f := fun u : ℝ ↦ (u, (0 : ℝ), (0 : ℝ))) 0
        (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))).differentiableAt
        one_ne_zero
    rw [deriv_fun_add hdg hdh]; intro h0; apply hh1; linarith
  have hcell0 := eventually_eq_zero_of_deriv_fst_ne_zero (hg.of_le h15) hg0 hgx
  have hcell1 := eventually_eq_zero_of_deriv_fst_ne_zero hF1_cd hF1_0 hF1_dx
  refine ⟨δ, b, hδ, hb_cd, hb0, hb_deriv, hb_deriv_ne, hb_ne,
    isBifurcationBranch_Ioo_coord hδ (by ext i; fin_cases i <;> simp [hb0])
      (continuousOn_pi.mpr fun i ↦ by
        fin_cases i <;> first | exact continuousOn_const | exact hb_cd.continuousOn)
      (fun p hp ↦ by
        rw [admissibleSystem_fig4W1 g hdiff]; ext i; fin_cases i <;>
          simp [hgp0 p hp, hdiff 0 p, show g (b p, p) + h (b p, 0, p) + h (b p, 0, p) = 0 from
            by simpa [two_mul, add_assoc] using hbp_eq p hp])
      2 (fun p hp hne ↦ by simpa using hb_ne p hp hne), hbp_iff, ?_⟩
  filter_upwards [eventually_coord_prod (0 : Fin 3) hcell0,
    eventually_coord_prod (1 : Fin 3) hcell1,
    eventually_coord_prod (2 : Fin 3) (hbp_iff.mono fun q hq ↦ hq.mp)] with q hq0 hq1 hq2 hsys
  rw [admissibleSystem_fig4W1 g hdiff] at hsys
  have hx0 : q.1 0 = 0 := hq0 (by simpa using congrFun hsys 0)
  have heq1 : g (q.1 1, q.2) + h (q.1 1, 0, q.2) = 0 := by
    have h1 := congrFun hsys 1; simpa [hx0] using h1
  have hx1 : q.1 1 = 0 := hq1 heq1
  have heq2 : g (q.1 2, q.2) + 2 * h (q.1 2, 0, q.2) = 0 := by
    have h2 := congrFun hsys 2; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.zero_apply, hx0, hx1] at h2; linarith
  exact ⟨hx0, hx1, hq2 heq2⟩

/-- For `fig4W2`, `hessianQuadH fig4W2 g h ![0, 1] = ![0, g_{xx} + 2 h_{11}]`, which under
`g_x + 2 h₁ = 0` (`h₁ ≠ 0`) lies in `LinearMap.range (\underline{\overline{J}}_F^{N₂})`
(`L1803`). -/
theorem hessianQuadH_fig4W2 {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0)) :
    hessianQuadH fig4W2 g h ![0, 1] =
        ![0, iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
          2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0] ∧
      (fderiv ℝ g (0, 0) (1, 0) + 2 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0 →
        fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 →
        hessianQuadH fig4W2 g h ![0, 1] ∈ LinearMap.range (dropFirstSubmatrix
          (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            fderiv ℝ h (0, 0, 0) (1, 0, 0) • fig4W2.outLaplacian)).toLin') := by
  have heq : hessianQuadH fig4W2 g h ![0, 1] =
      ![0, iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
        2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0] := by
    ext j; rw [hessianQuadH_apply_eq fig4W2 hdiff hg hh ![0, 1] j,
      ← iteratedDeriv_two_g_eq_fderiv hg, ← iteratedDeriv_two_h_eq_fderiv hh,
      dropFirstSubmatrix_fig4W2_outLaplacian]
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fig4W2_apply]; ring
  refine ⟨heq, fun hcond hh1 ↦ ⟨![-(iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) / fderiv ℝ h (0, 0, 0) (1, 0, 0), 0], ?_⟩⟩
  rw [heq, Matrix.toLin'_apply, fig4W2_dropFirst_mulVec hcond]; ext i
  fin_cases i <;> [simp; (simp only [Matrix.cons_val_zero]; field_simp [hh1])]

private lemma fig4_implicit_curve_exists {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 4 g (0, 0)) (hh : ContDiffAt ℝ 4 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + 2 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    {b : ℝ → ℝ} (hb0 : b 0 = 0) (hb_cd : ContDiffAt ℝ 4 b 0) (hbp_ne : deriv b 0 ≠ 0) :
    ∃ (z4 z_lam : ℝ → ℝ),
      ContDiffAt ℝ 4 z4 0 ∧ ContDiffAt ℝ 4 z_lam 0 ∧ z4 0 = 0 ∧ z_lam 0 = 0 ∧
      (∀ᶠ y in 𝓝 (0 : ℝ), tailSystem fig4W2 g h (b (z_lam y), ![z4 y, y], z_lam y) = 0) ∧
      (∀ᶠ p : (Fin 2 → ℝ) × ℝ in 𝓝 (0, 0),
        tailSystem fig4W2 g h (b p.2, p.1, p.2) = 0 ↔
          p.1 0 = z4 (p.1 1) ∧ p.2 = z_lam (p.1 1)) := by
  let h₁ : ℝ := fderiv ℝ h (0, 0, 0) (1, 0, 0); let bp : ℝ := deriv b 0
  have hΦ_cd := contDiffAt_tailSystem fig4W2 (fun _ ↦ hg) (fun _ ↦ hh) (fun _ _ ↦ hh)
  let ψ : ℝ × (ℝ × ℝ) → ℝ × (Fin 2 → ℝ) × ℝ := fun q ↦ (b q.2.2, ![q.2.1, q.1], q.2.2)
  let F : ℝ × (ℝ × ℝ) → Fin 2 → ℝ := tailSystem fig4W2 g h ∘ ψ
  have hπ0 : (![(0 : ℝ), (0 : ℝ)] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  have hψ0 : ψ (0, (0, 0)) = (0, 0, 0) := Prod.ext hb0 (Prod.ext hπ0 rfl)
  have hψ_cd : ContDiffAt ℝ 4 ψ (0, (0, 0)) :=
    (hb_cd.comp (0, (0, 0)) (contDiffAt_snd.comp (0, (0, 0)) contDiffAt_snd)).prodMk
      ((contDiffAt_pi.mpr fun i : Fin 2 ↦ by
        fin_cases i <;> [exact contDiffAt_fst.comp (0, (0, 0)) contDiffAt_snd;
          exact contDiffAt_fst]).prodMk (contDiffAt_snd.comp (0, (0, 0)) contDiffAt_snd))
  have hF_cd : ContDiffAt ℝ 4 F (0, (0, 0)) :=
    (by rw [hψ0]; exact hΦ_cd :
      ContDiffAt ℝ 4 (tailSystem fig4W2 g h) (ψ (0, (0, 0)))).comp _ hψ_cd
  have hF0 : F (0, (0, 0)) = 0 := by
    simp [F, hψ0, tailSystem_zero_right fig4W2 hdiff hg0.self_of_nhds]
  let B := fderiv ℝ F (0, (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hB_apply (u s : ℝ) : B (u, s) = ![-2 * s * bp * h₁, -s * bp * h₁ - h₁ * u] := by
    have hd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ b q.2) (bp • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      ((hb_cd.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt (0, 0)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [bp, mul_comm])
    have hd2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (![p.1, 0] : Fin 2 → ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ![1, 0]) (0, 0) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const
        (![1, 0] : Fin 2 → ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by ext i; fin_cases i <;> simp)
    have hΦ_fd : HasFDerivAt (tailSystem fig4W2 g h)
        (fderiv ℝ (tailSystem fig4W2 g h) (0, 0, 0)) (b (0 : ℝ), ![(0 : ℝ), 0], 0) := by
      rw [hb0, hπ0]; exact (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hEq := DFunLike.congr_fun
      (((hF_cd.differentiableAt (by norm_num)).hasFDerivAt.comp (0, 0)
        (hasFDerivAt_prodMk_right 0 (0, 0))).unique ((hΦ_fd.comp (0, 0)
        (hd1.prodMk (hd2.prodMk hasFDerivAt_snd))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl))) (u, s)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst'] at hEq
    rw [show u • (![(1 : ℝ), 0] : Fin 2 → ℝ) = ![u, 0] by ext i; fin_cases i <;> simp,
      smul_eq_mul, fderiv_tailSystem_apply fig4W2 hdiff (hg.of_le (by norm_num))
      (hh.of_le (by norm_num)) hg0, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      fig4W2_dropFirst_mulVec hcond, firstCol_fig4W2_outLaplacian] at hEq
    rw [show B (u, s) = _ from hEq]; ext i; fin_cases i <;> simp [h₁] <;> ring
  have hB_ker : LinearMap.ker B.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr fun ⟨u, s⟩ hus ↦ by
    have hEq := hB_apply u s; rw [show B (u, s) = 0 from hus] at hEq
    have h0 := congrFun hEq 0; have h1 := congrFun hEq 1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hs0 : s = 0 := (mul_eq_zero.mp (by linarith : s * (2 * bp * h₁) = 0)).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero hbp_ne) hh1)
    rw [hs0] at h1
    exact Prod.ext ((mul_eq_zero.mp (by linarith : h₁ * u = 0)).resolve_left hh1) hs0
  have hB_inv : B.IsInvertible := by
    have hrg := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
    rw [hB_ker, finrank_bot, add_zero,
      show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (Fin 2 → ℝ) by norm_num] at hrg
    exact ⟨(LinearEquiv.ofBijective B.toLinearMap ⟨LinearMap.ker_eq_bot.mp hB_ker,
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrg)⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let z := hF_cd.implicitFunction (by norm_num : (4 : ℕ∞ω) ≠ 0) hB_inv
  refine ⟨fun y ↦ (z y).1, fun y ↦ (z y).2,
    contDiffAt_fst.comp 0 (hF_cd.contDiffAt_implicitFunction (by norm_num) hB_inv),
    contDiffAt_snd.comp 0 (hF_cd.contDiffAt_implicitFunction (by norm_num) hB_inv),
    by simpa using congrArg Prod.fst (hF_cd.implicitFunction_apply_self (by norm_num) hB_inv),
    by simpa using congrArg Prod.snd (hF_cd.implicitFunction_apply_self (by norm_num) hB_inv),
    (hF_cd.eventually_apply_implicitFunction (by norm_num) hB_inv).mono fun y hy ↦ by
      change F (y, z y) = F (0, (0, 0)) at hy; exact hy.trans hF0, ?_⟩
  let θ : (Fin 2 → ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun p ↦ (p.1 1, (p.1 0, p.2))
  have htend : Tendsto θ (𝓝 (0, 0)) (𝓝 (0, (0, 0))) :=
    (by rfl : θ (0, 0) = (0, (0, 0))) ▸ (((continuous_apply 1).comp continuous_fst).prodMk
      (((continuous_apply 0).comp continuous_fst).prodMk continuous_snd)).continuousAt.tendsto
  refine (htend.eventually
    (hF_cd.eventually_apply_eq_iff_implicitFunction (by norm_num) hB_inv)).mono fun p hp ↦ ?_
  have hp1 : ![(p.1 0), (p.1 1)] = p.1 := by ext i; fin_cases i <;> rfl
  rw [show F (θ p) = tailSystem fig4W2 g h (b p.2, p.1, p.2) from by simp [F, ψ, θ, hp1],
    hF0] at hp
  exact hp.trans ⟨fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
    fun ⟨h1, h2⟩ ↦ Prod.ext h1.symm h2.symm⟩

private lemma fig4_row1_curve {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 4 g (0, 0)) (hh : ContDiffAt ℝ 4 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + 2 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    {b : ℝ → ℝ} (hb0 : b 0 = 0) (hb_cd : ContDiffAt ℝ 4 b 0) (hbp_ne : deriv b 0 ≠ 0)
    (hb_deriv : deriv b 0 = -2 *
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0))
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0)
    {z4 z_lam : ℝ → ℝ} (hz4_cd : ContDiffAt ℝ 4 z4 0) (hzlam_cd : ContDiffAt ℝ 4 z_lam 0)
    (hz4_0 : z4 0 = 0) (hzlam_0 : z_lam 0 = 0)
    (hz_ev : ∀ᶠ y in 𝓝 (0 : ℝ), tailSystem fig4W2 g h (b (z_lam y), ![z4 y, y], z_lam y) = 0) :
    ∃ Ψ : ℝ → ℝ, ContDiffAt ℝ 4 Ψ 0 ∧ Ψ 0 = 0 ∧ deriv Ψ 0 = 0 ∧
      iteratedDeriv 2 Ψ 0 =
        -(iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
            2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ^ 2 /
          (4 * fderiv ℝ h (0, 0, 0) (1, 0, 0) *
            (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
              2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0)) ∧
      z_lam =ᶠ[𝓝 (0 : ℝ)] Ψ ∘ z4 := by
  let h₁ : ℝ := fderiv ℝ h (0, 0, 0) (1, 0, 0); let bp : ℝ := deriv b 0
  have hg_d := (hg.of_le (by norm_num)).differentiableAt one_ne_zero
  have hh_d := (hh.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdiff_d := eq_neg_of_add_eq_zero_right (isDiffusive_deriv_add_eq_zero hdiff hh_d)
  let φ : ℝ × ℝ → ℝ := fun q ↦ g (q.1, q.2) + 2 * h (q.1, b q.2, q.2)
  have hφ_cd : ContDiffAt ℝ 4 φ (0, 0) :=
    (hg.comp (0, 0) (contDiffAt_fst.prodMk contDiffAt_snd)).add
      (contDiffAt_const.mul ((by simpa [hb0] using hh : ContDiffAt ℝ 4 h (0, b 0, 0)).comp (0, 0)
        (contDiffAt_fst.prodMk ((hb_cd.comp (0, 0) contDiffAt_snd).prodMk contDiffAt_snd))))
  have hφ0 : φ (0, 0) = 0 := by simp [φ, hb0, hg0.self_of_nhds, hdiff 0 0]
  have hh_fd0 : HasFDerivAt h (fderiv ℝ h (0, 0, 0)) (0, b 0, 0) := by
    rw [hb0]; exact hh_d.hasFDerivAt
  have hφ_u : fderiv ℝ φ (0, 0) (1, 0) = 0 :=
    ((hφ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      (f := fun u : ℝ ↦ (u, (0 : ℝ))) ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0))).unique
      (((hg_d.hasFDerivAt.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, (0 : ℝ)))
        ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0))).fun_add
        ((hh_fd0.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, b 0, (0 : ℝ)))
          ((hasDerivAt_id' 0).prodMk ((hasDerivAt_const 0 (b 0)).prodMk
            (hasDerivAt_const 0 0)))).const_mul 2)).congr_deriv hcond)
  have hφ_p : fderiv ℝ φ (0, 0) (0, 1) = -2 * h₁ * bp := by
    have hh_lam : fderiv ℝ h (0, 0, 0) (0, 0, 1) = 0 :=
      (hh_d.hasFDerivAt.comp_hasDerivAt 0 (f := fun p : ℝ ↦ ((0 : ℝ), (0 : ℝ), p))
        ((hasDerivAt_const 0 0).prodMk
          ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id' 0)))).unique
        ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq
          (Eventually.of_forall fun p ↦ hdiff 0 p))
    have hval : fderiv ℝ h (0, 0, 0) (0, bp, 1) = -(bp * h₁) := by
      rw [show ((0 : ℝ), bp, (1 : ℝ)) = bp • ((0 : ℝ), 1, 0) + (0, 0, (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, smul_eq_mul, hdiff_d, hh_lam, add_zero]; ring
    exact ((hφ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      (f := fun p : ℝ ↦ ((0 : ℝ), p)) ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id' 0))).unique
      ((((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hg0).fun_add
        (((hh_fd0.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) 0).prodMk
          ((hb_cd.differentiableAt (by norm_num)).hasDerivAt.prodMk
            (hasDerivAt_id' 0)))).congr_deriv hval).const_mul 2)).congr_deriv (by ring))
  have hBφ_inv := clm_inr_isInvertible_of_ne_zero
    (by rw [hφ_p]; exact mul_ne_zero (mul_ne_zero (by norm_num) hh1) hbp_ne)
  let Ψ := hφ_cd.implicitFunction (by norm_num : (4 : ℕ∞ω) ≠ 0) hBφ_inv
  have hΨ_cd := hφ_cd.contDiffAt_implicitFunction (by norm_num : (4 : ℕ∞ω) ≠ 0) hBφ_inv
  have hΨ0 : Ψ 0 = 0 := hφ_cd.implicitFunction_apply_self (by norm_num) hBφ_inv
  have hΨ_ev : ∀ᶠ u in 𝓝 (0 : ℝ), φ (u, Ψ u) = 0 := by
    simpa [hφ0] using hφ_cd.eventually_apply_implicitFunction (by norm_num) hBφ_inv
  have hzlam_comp : z_lam =ᶠ[𝓝 (0 : ℝ)] Ψ ∘ z4 := by
    have ht := (hz4_cd.continuousAt.prodMk hzlam_cd.continuousAt).tendsto
    rw [hz4_0, hzlam_0] at ht
    filter_upwards [hz_ev, ht.eventually
      (hφ_cd.eventually_apply_eq_iff_implicitFunction (by norm_num) hBφ_inv)] with y hy hiff
    rw [tailSystem_fig4W2_apply] at hy; exact (hiff.mp (by simpa [hφ0] using congrFun hy 0)).symm
  have hΨ1 : deriv Ψ 0 = 0 := by
    have h0 := ((by rw [hΨ0]; exact (hφ_cd.differentiableAt (by norm_num)).hasFDerivAt :
      HasFDerivAt φ (fderiv ℝ φ (0, 0)) (0, Ψ 0)).comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, Ψ u))
      ((hasDerivAt_id' 0).prodMk (hΨ_cd.differentiableAt (by norm_num)).hasDerivAt)).unique
      ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hΨ_ev)
    rw [show ((1 : ℝ), deriv Ψ 0) = (1, 0) + deriv Ψ 0 • (0, 1) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hφ_u, hφ_p, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) hh1) hbp_ne)
  have hΨ2 : iteratedDeriv 2 Ψ 0 =
      -(iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ^ 2 /
        (4 * h₁ * (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0)) := by
    let γ : ℝ → ℝ × ℝ := fun u ↦ (u, Ψ u)
    have hγ_cd : ContDiffAt ℝ 2 γ 0 := contDiffAt_id.prodMk (hΨ_cd.of_le (by norm_num))
    have hγ2 : iteratedDeriv 2 γ 0 = (0, iteratedDeriv 2 Ψ 0) := Prod.ext
      ((iteratedDeriv_two_clm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) hγ_cd).symm.trans (by
        rw [show (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ γ) = id from rfl, iteratedDeriv_succ,
          iteratedDeriv_one, deriv_id', deriv_const]))
      (iteratedDeriv_two_clm_comp (ContinuousLinearMap.snd ℝ ℝ ℝ) hγ_cd).symm
    have hcomp := TauCeti.iteratedDeriv_two_comp
      (by simpa [γ, hΨ0] using hφ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)) hγ_cd
    have hdγ : deriv γ 0 = (1, 0) := by
      have hdψ := ((hasDerivAt_id' (0 : ℝ)).prodMk
        (hΨ_cd.differentiableAt (by norm_num)).hasDerivAt).deriv
      change deriv γ 0 = (1, deriv Ψ 0) at hdψ; rwa [hΨ1] at hdψ
    have hφ_uu : fderiv ℝ (fderiv ℝ φ) (0, 0) (1, 0) (1, 0) =
        iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 := by
      rw [← iteratedDeriv_two_g_eq_fderiv (hφ_cd.of_le (by norm_num))]
      have hadd := iteratedDeriv_fun_add ((hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)).comp 0
        (f := fun u : ℝ ↦ (u, (0 : ℝ))) (contDiffAt_id.prodMk contDiffAt_const))
        ((contDiffAt_const (c := (2 : ℝ))).mul ((hh.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)).comp 0
          (f := fun u : ℝ ↦ (u, (0 : ℝ), (0 : ℝ)))
          (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))))
      rw [iteratedDeriv_const_mul_field] at hadd
      rw [show (fun x ↦ φ (x, 0)) = fun x ↦ g (x, 0) + 2 * h (x, 0, 0) from
        funext fun x ↦ by simp [φ, hb0]]; exact hadd
    have hev0 : (φ ∘ γ) =ᶠ[𝓝 0] 0 := hΨ_ev
    rw [show iteratedDeriv 2 (φ ∘ γ) 0 = 0 from by rw [hev0.iteratedDeriv_eq 2]; simp,
      show γ 0 = (0, 0) from Prod.ext rfl hΨ0, hdγ, hγ2, hφ_uu,
      show ((0 : ℝ), iteratedDeriv 2 Ψ 0) = iteratedDeriv 2 Ψ 0 • ((0 : ℝ), 1) by ext <;> simp,
      map_smul, smul_eq_mul, hφ_p] at hcomp
    have hden : 4 * h₁ * (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hh1) hxlam
    rw [eq_div_iff hden]
    have hmul := congrArg (· * (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0)) (by
        have : bp = _ := hb_deriv; simpa [bp, this] using hcomp.symm)
    simp only [zero_mul] at hmul; field_simp [hxx] at hmul; linarith
  exact ⟨Ψ, hΨ_cd, hΨ0, hΨ1, hΨ2, hzlam_comp⟩

private lemma fig4_z4_sndDeriv {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 4 g (0, 0)) (hh : ContDiffAt ℝ 4 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + 2 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    {b : ℝ → ℝ} (hb0 : b 0 = 0) (hb_cd : ContDiffAt ℝ 4 b 0)
    {z4 z_lam : ℝ → ℝ} (hz4_cd : ContDiffAt ℝ 4 z4 0) (hzlam_cd : ContDiffAt ℝ 4 z_lam 0)
    (hz4_0 : z4 0 = 0) (hzlam_0 : z_lam 0 = 0) (hz4_1 : deriv z4 0 = 0)
    (hzlam1 : deriv z_lam 0 = 0) (hzlam2 : iteratedDeriv 2 z_lam 0 = 0)
    (hz_ev : ∀ᶠ y in 𝓝 (0 : ℝ), tailSystem fig4W2 g h (b (z_lam y), ![z4 y, y], z_lam y) = 0) :
    iteratedDeriv 2 z4 0 =
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) /
        fderiv ℝ h (0, 0, 0) (1, 0, 0) := by
  let h₁ : ℝ := fderiv ℝ h (0, 0, 0) (1, 0, 0)
  have hΦ_at0 := (contDiffAt_tailSystem fig4W2 (fun _ ↦ hg) (fun _ ↦ hh)
    (fun _ _ ↦ hh)).of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)
  let γ : ℝ → ℝ × (Fin 2 → ℝ) × ℝ := fun y ↦ (b (z_lam y), ![z4 y, y], z_lam y)
  have hγ0 : γ 0 = (0, 0, 0) := Prod.ext (by simp [γ, hzlam_0, hb0])
    (Prod.ext (by ext i; fin_cases i <;> simp [γ, hz4_0]) hzlam_0)
  have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
    (((by simpa [hzlam_0] using hb_cd.of_le (by norm_num) :
        ContDiffAt ℝ 2 b (z_lam 0)).comp 0 (hzlam_cd.of_le (by norm_num))).prodMk
      ((contDiffAt_pi.mpr fun i ↦ by
        fin_cases i <;> [exact hz4_cd.of_le (by norm_num); exact contDiffAt_id]).prodMk
          (hzlam_cd.of_le (by norm_num))))
  have hdγ : deriv γ 0 = (0, ![0, 1], 0) := by
    have hb_d : HasDerivAt (fun y ↦ b (z_lam y)) 0 0 :=
      ((by rw [hzlam_0]; exact (hb_cd.differentiableAt (by norm_num)).hasDerivAt :
        HasDerivAt b (deriv b 0) (z_lam 0)).comp 0
          (hzlam_cd.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (by simp [hzlam1])
    have hx2_d : HasDerivAt (fun y ↦ (![z4 y, y] : Fin 2 → ℝ)) ![0, 1] 0 :=
      hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact (hz4_cd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hz4_1
        · exact hasDerivAt_id' 0
    exact (hb_d.prodMk (hx2_d.prodMk
      ((hzlam_cd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hzlam1))).deriv
  have hγ2 : iteratedDeriv 2 γ 0 = (0, ![iteratedDeriv 2 z4 0, 0], 0) := by
    let π₁ := ContinuousLinearMap.fst ℝ ℝ ((Fin 2 → ℝ) × ℝ)
    let π₂ := (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × ℝ))
    let π₃ := (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × ℝ))
    let proj (k : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
    have h1 : (iteratedDeriv 2 γ 0).1 = 0 := by
      have hc := TauCeti.iteratedDeriv_two_comp
        (by simpa [hzlam_0] using hb_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))
        (hzlam_cd.of_le (by norm_num))
      rw [hzlam_0, hzlam1, hzlam2, map_zero, map_zero, add_zero] at hc
      exact (iteratedDeriv_two_clm_comp π₁ hγ_cd).symm.trans hc
    have h2 : (iteratedDeriv 2 γ 0).2.1 = ![iteratedDeriv 2 z4 0, 0] := by
      ext i; fin_cases i
      · exact (iteratedDeriv_two_clm_comp ((proj 0).comp π₂) hγ_cd).symm
      · have hzero : iteratedDeriv 2 ((proj 1).comp π₂ ∘ γ) 0 = 0 := by
          rw [show ((proj 1).comp π₂ ∘ γ) = id from rfl, iteratedDeriv_succ,
            iteratedDeriv_one, deriv_id', deriv_const]
        exact (iteratedDeriv_two_clm_comp ((proj 1).comp π₂) hγ_cd).symm.trans hzero
    exact Prod.ext h1 (Prod.ext h2 ((iteratedDeriv_two_clm_comp π₃ hγ_cd).symm.trans hzlam2))
  have hcomp := TauCeti.iteratedDeriv_two_comp (by rw [hγ0]; exact hΦ_at0) hγ_cd
  have hbilin : fderiv ℝ (fderiv ℝ (tailSystem fig4W2 g h)) (0, 0, 0)
      (0, ![0, 1], 0) (0, ![0, 1], 0) = hessianQuadH fig4W2 g h ![0, 1] := by
    let ι : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) × ℝ :=
      (0 : _ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ _).prod 0)
    have hι0 : ι 0 = (0, 0, 0) := Prod.ext rfl (Prod.ext rfl rfl)
    have hff' := TauCeti.fderiv_fderiv_comp_apply (f := tailSystem fig4W2 g h) (φ := ι) (b := 0)
      (by rw [hι0]; exact hΦ_at0) ι.contDiff.contDiffAt ![0, 1] ![0, 1]
    have hι2 : fderiv ℝ (fderiv ℝ (⇑ι)) 0 = 0 := by
      rw [show fderiv ℝ (⇑ι) = Function.const _ ι from funext fun _ ↦ ι.fderiv, fderiv_const]; rfl
    rw [hι2, hι0] at hff'; simp only [ι.fderiv, zero_apply, map_zero, add_zero] at hff'
    rw [show (tailSystem fig4W2 g h ∘ ι) = fun y ↦ tailSystem fig4W2 g h (0, y, 0) from rfl,
      ← hessianQuadH_eq_sndFDeriv fig4W2 (hg.of_le (by norm_num)) (hh.of_le (by norm_num))
        ![0, 1]] at hff'
    exact hff'.symm
  have hev0 : (tailSystem fig4W2 g h ∘ γ) =ᶠ[𝓝 0] 0 := hz_ev
  rw [show iteratedDeriv 2 (tailSystem fig4W2 g h ∘ γ) 0 = 0 from by
      rw [hev0.iteratedDeriv_eq 2]; simp,
    hγ0, hdγ, hγ2, hbilin, fderiv_tailSystem_apply fig4W2 hdiff (hg.of_le (by norm_num))
    (hh.of_le (by norm_num)) hg0, (hessianQuadH_fig4W2 hdiff (hg.of_le (by norm_num))
      (hh.of_le (by norm_num))).1] at hcomp
  have h1 := congrFun hcomp.symm 1
  rw [zero_mul, zero_smul, zero_add, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    fig4W2_dropFirst_mulVec hcond] at h1
  simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
  exact eq_div_of_mul_eq hh1 (mul_comm (iteratedDeriv 2 z4 0) h₁ ▸ (by linarith))

/-- Implicit `C⁴` quartic curve `(z_4, z_λ)` solving
`tailSystem fig4W2 g h (b (z_λ y), ![z_4 y, y], z_λ y) = 0` near `y = 0` under `g_x + 2 h₁ = 0`,
together with its exact repaired Taylor jet (`main.tex:1804–1807`): `z'_4(0) = 0`, `z'_λ(0) = 0`,
`z''_4(0) = +(g_{xx} + 2 h_{11}) / h₁`, `z''_λ(0) = z'''_λ(0) = 0`, and
`z^{(4)}_λ(0) = -3 (g_{xx} + 2 h_{11})^4 / (4 h₁^3 (g_{xλ} + 2 h_{1λ}))`. -/
theorem fig4_quartic_implicit_derivs {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 5 g (0, 0)) (hh : ContDiffAt ℝ 5 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + 2 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0)
    {b : ℝ → ℝ} (hb0 : b 0 = 0) (hb_cd : ContDiffAt ℝ 4 b 0)
    (hb_deriv : deriv b 0 = -2 *
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0)) :
    ∃ (z4 z_lam : ℝ → ℝ),
      ContDiffAt ℝ 4 z4 0 ∧ ContDiffAt ℝ 4 z_lam 0 ∧ z4 0 = 0 ∧ z_lam 0 = 0 ∧
      (∀ᶠ y in 𝓝 (0 : ℝ), tailSystem fig4W2 g h (b (z_lam y), ![z4 y, y], z_lam y) = 0) ∧
      (∀ᶠ p : (Fin 2 → ℝ) × ℝ in 𝓝 (0, 0),
        tailSystem fig4W2 g h (b p.2, p.1, p.2) = 0 ↔
          p.1 0 = z4 (p.1 1) ∧ p.2 = z_lam (p.1 1)) ∧
      deriv z4 0 = 0 ∧ deriv z_lam 0 = 0 ∧
      iteratedDeriv 2 z4 0 =
        (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) /
          deriv (fun u ↦ h (u, 0, 0)) 0 ∧
      iteratedDeriv 2 z_lam 0 = 0 ∧ iteratedDeriv 3 z_lam 0 = 0 ∧
      iteratedDeriv 4 z_lam 0 =
        -3 * (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
            2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ^ 4 /
          (4 * (deriv (fun u ↦ h (u, 0, 0)) 0) ^ 3 *
            (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
              2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0)) := by
  have hg4 := hg.of_le (by norm_num : (4 : ℕ∞ω) ≤ 5)
  have hh4 := hh.of_le (by norm_num : (4 : ℕ∞ω) ≤ 5)
  have hg_d := (hg4.of_le (by norm_num)).differentiableAt one_ne_zero
  have hh_d := (hh4.of_le (by norm_num)).differentiableAt one_ne_zero
  have hcond_f : fderiv ℝ g (0, 0) (1, 0) + 2 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0 := by
    rw [← deriv_g_eq_fderiv hg_d, ← deriv_h_eq_fderiv hh_d]; exact hcond
  have hh1_f : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := by rw [← deriv_h_eq_fderiv hh_d]; exact hh1
  have hbp_ne : deriv b 0 ≠ 0 := by
    rw [hb_deriv]; exact div_ne_zero (mul_ne_zero (by norm_num) hxlam) hxx
  obtain ⟨z4, z_lam, hz4_cd, hzlam_cd, hz4_0, hzlam_0, hz_ev, hev_iff⟩ :=
    fig4_implicit_curve_exists hdiff hg4 hh4 hg0 hcond_f hh1_f hb0 hb_cd hbp_ne
  obtain ⟨Ψ, hΨ_cd, _, hΨ1, hΨ2, hzlam_comp⟩ :=
    fig4_row1_curve hdiff hg4 hh4 hg0 hcond_f hh1_f hb0 hb_cd hbp_ne hb_deriv hxx hxlam
      hz4_cd hzlam_cd hz4_0 hzlam_0 hz_ev
  have hzlam1 : deriv z_lam 0 = 0 := by
    rw [hzlam_comp.deriv_eq]
    simpa [hz4_0, hΨ1] using ((by simpa [hz4_0] using hΨ_cd.differentiableAt (by norm_num) :
      DifferentiableAt ℝ Ψ (z4 0)).hasDerivAt.comp 0
      (hz4_cd.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hz4_1 : deriv z4 0 = 0 := by
    have hΦ_cd := contDiffAt_tailSystem fig4W2 (fun _ ↦ hg4) (fun _ ↦ hh4) (fun _ _ ↦ hh4)
    have hγ0 : (b (z_lam 0), ![z4 0, (0 : ℝ)], z_lam 0) = (0, 0, 0) := Prod.ext
      (by simp [hzlam_0, hb0]) (Prod.ext (by ext i; fin_cases i <;> simp [hz4_0]) hzlam_0)
    have hb_d : HasDerivAt (fun y ↦ b (z_lam y)) 0 0 :=
      ((by rw [hzlam_0]; exact (hb_cd.differentiableAt (by norm_num)).hasDerivAt :
        HasDerivAt b (deriv b 0) (z_lam 0)).comp 0
          (hzlam_cd.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (by simp [hzlam1])
    have hx2_d : HasDerivAt (fun y ↦ (![z4 y, y] : Fin 2 → ℝ)) ![deriv z4 0, 1] 0 :=
      hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;>
        [exact (hz4_cd.differentiableAt (by norm_num)).hasDerivAt; exact hasDerivAt_id' 0]
    have hd_all := (by rw [hγ0]; exact (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt :
      HasFDerivAt (tailSystem fig4W2 g h) (fderiv ℝ (tailSystem fig4W2 g h) (0, 0, 0))
        (b (z_lam 0), ![z4 0, 0], z_lam 0)).comp_hasDerivAt 0 (hb_d.prodMk (hx2_d.prodMk
          ((hzlam_cd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hzlam1)))
    have hval := congrFun (hd_all.unique
      ((hasDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)).congr_of_eventuallyEq hz_ev)) 1
    rw [fderiv_tailSystem_apply fig4W2 hdiff (hg4.of_le (by norm_num)) (hh4.of_le (by norm_num))
      hg0, zero_mul, zero_smul, zero_add, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, fig4W2_dropFirst_mulVec hcond_f] at hval
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at hval
    exact (mul_eq_zero.mp hval).resolve_left (neg_ne_zero.mpr hh1_f)
  have hzlam2 : iteratedDeriv 2 z_lam 0 = 0 := by
    rw [hzlam_comp.iteratedDeriv_eq 2]
    have hc := TauCeti.iteratedDeriv_two_comp
      (by simpa [hz4_0] using hΨ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))
      (hz4_cd.of_le (by norm_num))
    have hfd : fderiv ℝ Ψ 0 = 0 := by
      have hh := (hΨ_cd.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.fderiv
      rwa [hΨ1, ContinuousLinearMap.toSpanSingleton_zero] at hh
    rw [hz4_0, hz4_1, hfd] at hc; simpa [zero_apply] using hc
  have hz4_2 : iteratedDeriv 2 z4 0 =
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) /
        deriv (fun u ↦ h (u, 0, 0)) 0 := by
    rw [deriv_h_eq_fderiv hh_d]
    exact fig4_z4_sndDeriv hdiff hg4 hh4 hg0 hcond_f hh1_f hb0 hb_cd hz4_cd hzlam_cd hz4_0
      hzlam_0 hz4_1 hzlam1 hzlam2 hz_ev
  rw [← deriv_h_eq_fderiv hh_d] at hΨ2
  have hcomp34 := iteratedDeriv_three_four_comp_of_deriv_zero hΨ_cd hz4_cd hz4_0 hz4_1 hΨ1
  have hzlam4 : iteratedDeriv 4 z_lam 0 =
      -3 * (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
          2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ^ 4 /
        (4 * (deriv (fun u ↦ h (u, 0, 0)) 0) ^ 3 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0)) := by
    rw [hzlam_comp.iteratedDeriv_eq 4, hcomp34.2, hΨ2, hz4_2]
    have hden : 4 * (deriv (fun u ↦ h (u, 0, 0)) 0) ^ 3 *
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hh1)) hxlam
    field_simp [hh1, hxlam, hden]
  exact ⟨z4, z_lam, hz4_cd, hzlam_cd, hz4_0, hzlam_0, hz_ev, hev_iff, hz4_1, hzlam1, hz4_2,
    hzlam2, (hzlam_comp.iteratedDeriv_eq 3).trans hcomp34.1, hzlam4⟩

/-- For `fig4W1` and `fig4W2` under `g_x + 2 h₁ = 0` with `h₁ ≠ 0`, `g_{xx} + 2 h_{11} ≠ 0`, and
`g_{xλ} + 2 h_{1λ} ≠ 0` (`L1768–1813`), the transcritical branch `(0, 0, b(λ))` extends to two
distinct quartic bifurcation branches of `F^{N₁ ∘ N₂}` on `[0, δ)` (when
`h₁ (g_{xλ} + 2 h_{1λ}) < 0`) or `(-δ, 0]` (when `h₁ (g_{xλ} + 2 h_{1λ}) > 0`), growing at rate
`|λ|^{1/4}` on cell `5` and `√|λ|` on cell `4`, alongside the linear branch `(0, 0, 0, 0, b(λ))`
extending `0`. -/
theorem exists_fig4_quartic_branches {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 5 g (0, 0)) (hh : ContDiffAt ℝ 5 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + 2 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (D₂ : Set ℝ) (b : ℝ → ℝ) (b₂₁ b₂₂ : ℝ → Fin 2 → ℝ),
      0 < δ ∧ ContDiffOn ℝ 4 b (Set.Ioo (-δ) δ) ∧ b 0 = 0 ∧ deriv b 0 ≠ 0 ∧
      ((deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) < 0 ∧ D₂ = Set.Ico 0 δ) ∨
        (0 < deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) ∧ D₂ = Set.Ioc (-δ) 0)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig4W1 fig4W2) g h)
        D₂ (fun lam ↦ joinVec ![0, 0] (b lam) (b₂₁ lam)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig4W1 fig4W2) g h)
        D₂ (fun lam ↦ joinVec ![0, 0] (b lam) (b₂₂ lam)) ∧
      (∀ lam ∈ D₂ \ {0}, b₂₁ lam ≠ b₂₂ lam) ∧
      (∃ c₅ > (0 : ℝ),
        Tendsto (fun lam ↦ |b₂₁ lam 1| / |lam| ^ ((1 : ℝ) / 4)) (𝓝[D₂ \ {0}] 0) (𝓝 c₅) ∧
        Tendsto (fun lam ↦ |b₂₂ lam 1| / |lam| ^ ((1 : ℝ) / 4)) (𝓝[D₂ \ {0}] 0) (𝓝 c₅)) ∧
      (∃ c₄ > (0 : ℝ),
        Tendsto (fun lam ↦ |b₂₁ lam 0| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c₄) ∧
        Tendsto (fun lam ↦ |b₂₂ lam 0| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c₄)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig4W1 fig4W2) g h)
        (Set.Ioo (-δ) δ) (fun lam ↦ ![0, 0, 0, 0, b lam]) := by
  obtain ⟨ε, b, hε, hb_cd, hb0, hb_deriv, hb_deriv_ne, hb_ne, hb_bif, -, -⟩ :=
    exists_fig4_transcritical_branch hdiff hg hh hg0 hcond hh1 hxx hxlam
  obtain ⟨z4, z_lam, hz4_cd, hzlam_cd, hz4_0, hzlam_0, hz_ev, -, hz4_1, hzlam1, hz4_2,
    hzlam2, hzlam3, hzlam4⟩ := fig4_quartic_implicit_derivs hdiff hg hh hg0 hcond hh1 hxx hxlam
      hb0 (hb_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)) hb_deriv
  have hzlam4_ne : iteratedDeriv 4 z_lam 0 ≠ 0 := by
    rw [hzlam4]; exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hxx))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hh1)) hxlam)
  obtain ⟨δ₀, D₂₀, tPos, tNeg, hδ₀, hD₂_sign, htPos0, htNeg0, htPos_cont, htNeg_cont, hz_inv,
    ht_ne, htp_tend, htn_tend, hrp5, hrn5⟩ :=
    exists_quartic_branches_of_ne_zero hzlam_cd hzlam_0 hzlam1 hzlam2 hzlam3 hzlam4_ne
  obtain ⟨r₀, hr₀, hr₀_good⟩ := Metric.eventually_nhds_iff.mp
    (hz_ev.and ((hz4_cd.eventually (by simp)).mono fun _ hy ↦ hy.continuousAt))
  have h0D₂₀ : (0 : ℝ) ∈ D₂₀ := by rcases hD₂_sign with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [hδ₀]
  obtain ⟨δ₁, hδ₁, hδ₁_good⟩ := exists_Ioo_forall_nhdsWithin
    (((by simpa [htPos0] using (htPos_cont 0 h0D₂₀).tendsto :
      Tendsto tPos (𝓝[D₂₀] 0) (𝓝 0)).eventually (Metric.ball_mem_nhds 0 hr₀)).and
     ((by simpa [htNeg0] using (htNeg_cont 0 h0D₂₀).tendsto :
      Tendsto tNeg (𝓝[D₂₀] 0) (𝓝 0)).eventually (Metric.ball_mem_nhds 0 hr₀)))
  let δ : ℝ := min (min δ₀ δ₁) ε; have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) hε
  have hδδ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε := min_le_right _ _
  let D₂ : Set ℝ := D₂₀ ∩ Set.Ioo (-δ) δ
  have hD₂_sign' : (0 < iteratedDeriv 4 z_lam 0 ∧ D₂ = Set.Ico 0 δ) ∨
      (iteratedDeriv 4 z_lam 0 < 0 ∧ D₂ = Set.Ioc (-δ) 0) := by
    rcases hD₂_sign with ⟨hp, rfl⟩ | ⟨hn, rfl⟩
    · exact .inl ⟨hp, Set.ext fun l ↦ by
        simp only [D₂, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_le hδδ₀⟩, ⟨by linarith, h.2⟩⟩⟩⟩
    · exact .inr ⟨hn, Set.ext fun l ↦ by
        simp only [D₂, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨by linarith, h.2⟩, ⟨h.1, by linarith⟩⟩⟩⟩
  have hD₂_dom : IsBranchDomain D₂ := by
    rcases hD₂_sign' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]; exacts [.Ico hδ, .Ioc hδ]
  have hδ_eps : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε :=
    fun _ hp ↦ ⟨by linarith [hp.1, hδε], by linarith [hp.2, hδε]⟩
  have hD₂_eps : D₂ ⊆ Set.Ioo (-ε) ε := fun _ hl ↦ hδ_eps hl.2
  have hD₂_mem (lam) (hl : lam ∈ D₂) : dist (tPos lam) 0 < r₀ ∧ dist (tNeg lam) 0 < r₀ :=
    hδ₁_good lam ⟨hl.1, by linarith [hl.2.1, hδδ₁], by linarith [hl.2.2, hδδ₁]⟩
  have hD₂_nhds : 𝓝[D₂ \ {0}] (0 : ℝ) = 𝓝[D₂₀ \ {0}] 0 := by
    rw [show D₂ \ {0} = (D₂₀ \ {0}) ∩ Set.Ioo (-δ) δ from by
      ext l; simp only [D₂, Set.mem_sdiff, Set.mem_inter_iff]; tauto]
    exact IsBranchDomain.nhdsWithin_inter_Ioo (D₂₀ \ {0}) hδ
  have hD₂_freq : ∃ᶠ lam in 𝓝[D₂] (0 : ℝ), lam ∈ D₂ \ {0} := by
    intro hev; obtain ⟨ρ, hρ, hbad⟩ := exists_Ioo_forall_nhdsWithin hev
    let η : ℝ := min ρ δ / 2; have hη : 0 < η := half_pos (lt_min hρ hδ)
    have hηρ : η < ρ := (half_lt_self (lt_min hρ hδ)).trans_le (min_le_left _ _)
    have hηδ : η < δ := (half_lt_self (lt_min hρ hδ)).trans_le (min_le_right _ _)
    rcases hD₂_sign' with ⟨_, hD⟩ | ⟨_, hD⟩
    · exact hbad η ⟨hD ▸ ⟨hη.le, hηδ⟩, ⟨by linarith, hηρ⟩⟩ ⟨hD ▸ ⟨hη.le, hηδ⟩, hη.ne'⟩
    · exact hbad (-η) ⟨hD ▸ ⟨neg_lt_neg hηδ, neg_nonpos.mpr hη.le⟩, ⟨neg_lt_neg hηρ, by linarith⟩⟩
        ⟨hD ▸ ⟨neg_lt_neg hηδ, neg_nonpos.mpr hη.le⟩, neg_ne_zero.mpr hη.ne'⟩
  have hlin : IsBifurcationBranch (admissibleSystem (coalesceMatrix fig4W1 fig4W2) g h)
      (Set.Ioo (-δ) δ) (fun lam ↦ ![0, 0, 0, 0, b lam]) := by
    have hzero1 : IsEquilibriumBranch (admissibleSystem fig4W1 g h) (Set.Ioo (-δ) δ)
        (fun _ ↦ Fin.snoc (α := fun _ ↦ ℝ) ![0, 0] 0) :=
      ⟨.Ioo hδ, by ext i; fin_cases i <;> rfl, continuousOn_const, fun p hp ↦ by
        have h0 := congrFun (hb_bif.1.2.2.2 p (hδ_eps hp)) 0
        simp only [admissibleSystem_fig4W1 g hdiff, Matrix.cons_val_zero, Pi.zero_apply] at h0
        rw [admissibleSystem_fig4W1 g hdiff]; ext i; fin_cases i <;> simp [h0, hdiff 0 p]⟩
    have hb_right : IsBifurcationBranch (admissibleSystem fig4W2 g h) (Set.Ioo (-δ) δ)
        (fun lam ↦ Fin.cons (α := fun _ ↦ ℝ) 0 ![0, b lam]) :=
      isBifurcationBranch_Ioo_coord hδ (by ext i; fin_cases i <;> simp [hb0])
        (continuousOn_pi.mpr fun i ↦ by fin_cases i <;>
          first | exact continuousOn_const | exact hb_cd.continuousOn.mono hδ_eps)
        (fun p hp ↦ by
          have h0 := congrFun (hb_bif.1.2.2.2 p (hδ_eps hp)) 0
          have h2 := congrFun (hb_bif.1.2.2.2 p (hδ_eps hp)) 2
          simp only [admissibleSystem_fig4W1 g hdiff, Matrix.cons_val_zero, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at h0 h2
          rw [admissibleSystem_fig4W2 g hdiff]; ext i; fin_cases i <;>
            simp [h0, hdiff 0 p]; simpa [add_assoc] using h2)
        2 (fun p hp hne ↦ by simpa using hb_ne p (hδ_eps hp) hne)
    convert isBifurcationBranch_coalesce_of_agree fig4W1 isFFCN_fig4W2 hdiff
      hzero1 hb_right.1 (.inr hb_right) using 1; ext p i; fin_cases i <;> rfl
  let b₂₁ : ℝ → Fin 2 → ℝ := fun lam ↦ ![z4 (tPos lam), tPos lam]
  let b₂₂ : ℝ → Fin 2 → ℝ := fun lam ↦ ![z4 (tNeg lam), tNeg lam]
  have mk_branch (tFn : ℝ → ℝ) (ht0 : tFn 0 = 0) (ht_cont : ContinuousOn tFn D₂)
      (hz_eq : ∀ lam ∈ D₂, z_lam (tFn lam) = lam) (ht_r : ∀ lam ∈ D₂, dist (tFn lam) 0 < r₀)
      (ht_ne0 : ∀ lam ∈ D₂ \ {0}, tFn lam ≠ 0) :
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig4W1 fig4W2) g h)
        D₂ (fun lam ↦ joinVec ![0, 0] (b lam) ![z4 (tFn lam), tFn lam]) := by
    refine ⟨⟨hD₂_dom, by rw [joinVec_eq_zero_iff]; exact ⟨by ext i; fin_cases i <;> rfl,
      hb0, by ext i; fin_cases i <;> simp [ht0, hz4_0]⟩,
      continuousOn_joinVec continuousOn_const (hb_cd.continuousOn.mono hD₂_eps)
        (continuousOn_pi.mpr fun i ↦ by
          fin_cases i <;> [exact fun l hl ↦ (hr₀_good (ht_r l hl)).2.comp_continuousWithinAt
            (ht_cont l hl); exact ht_cont]),
      fun l hl ↦ ?_⟩, hD₂_freq.mono fun l hl h0 ↦ ht_ne0 l hl ?_⟩
    · rw [admissibleSystem_coalesce_eq_zero_iff_of_isFFCN fig4W1 isFFCN_fig4W2 g hdiff]
      have hsn : Fin.snoc (α := fun _ ↦ ℝ) ![0, 0] (b l) = ![0, 0, b l] := by
        ext i; fin_cases i <;> rfl
      exact ⟨by simpa [hsn] using hb_bif.1.2.2.2 l (hD₂_eps hl),
        by simpa [hz_eq l hl] using (hr₀_good (ht_r l hl)).1⟩
    · obtain ⟨-, -, h2⟩ := joinVec_eq_zero_iff.mp h0; simpa using congrFun h2 1
  have hne : ∀ lam ∈ D₂ \ {0}, b₂₁ lam ≠ b₂₂ lam := fun lam hlam hEq ↦
    (ht_ne lam ⟨hlam.1.1, hlam.2⟩).1 (by simpa [b₂₁, b₂₂] using congrFun hEq 1)
  have hrate4 : ∃ c₄ > (0 : ℝ),
      Tendsto (fun lam ↦ |b₂₁ lam 0| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c₄) ∧
      Tendsto (fun lam ↦ |b₂₂ lam 0| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c₄) := by
    let c₄ : ℝ := (|iteratedDeriv 2 z4 0| / 2) * Real.sqrt (24 / |iteratedDeriv 4 z_lam 0|)
    have htay_z4 : Tendsto (fun y : ℝ ↦ |z4 y| / y ^ 2) (𝓝[≠] 0)
        (𝓝 (|iteratedDeriv 2 z4 0| / 2)) := by
      have htq : Tendsto (fun y : ℝ ↦ z4 y / y ^ 2) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 z4 0 / 2)) := by
        simpa [Nat.factorial] using tendsto_div_pow_taylor (n := 2) (hz4_cd.of_le (by norm_num))
          fun m hm ↦ by rcases m with _ | _ | m <;> first | simp [hz4_0, hz4_1] | omega
      exact ((by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] :
        |iteratedDeriv 2 z4 0 / 2| = |iteratedDeriv 2 z4 0| / 2) ▸
        (continuous_abs.continuousAt.tendsto.comp htq)).congr'
        (eventually_nhdsWithin_of_forall fun y _ ↦ by
          dsimp only [Function.comp_apply]; rw [abs_div, abs_pow, sq_abs])
    have hsq_tend {tFn : ℝ → ℝ} (ht_ne' : Tendsto tFn (𝓝[D₂₀ \ {0}] 0) (𝓝[≠] 0))
        (ht_r : Tendsto (fun lam ↦ |tFn lam| / |lam| ^ ((1 : ℝ) / 4)) (𝓝[D₂₀ \ {0}] 0)
          (𝓝 ((24 / |iteratedDeriv 4 z_lam 0|) ^ ((1 : ℝ) / 4)))) :
        Tendsto (fun lam ↦ |z4 (tFn lam)| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c₄) := by
      have ht2 : Tendsto (fun lam ↦ (tFn lam) ^ 2 / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0)
          (𝓝 (Real.sqrt (24 / |iteratedDeriv 4 z_lam 0|))) := by
        have hsq' := (continuous_pow 2).continuousAt.tendsto.comp (hD₂_nhds ▸ ht_r)
        rw [show ((24 / |iteratedDeriv 4 z_lam 0|) ^ ((1 : ℝ) / 4)) ^ 2 =
            Real.sqrt (24 / |iteratedDeriv 4 z_lam 0|) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
          norm_num] at hsq'
        exact hsq'.congr' (eventually_nhdsWithin_of_forall fun lam _ ↦ by
          dsimp only [Function.comp_apply]
          rw [div_pow, sq_abs, ← Real.rpow_natCast (|lam| ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul (abs_nonneg lam), show (1 : ℝ) / 4 * ↑(2 : ℕ) = 1 / 2 by norm_num,
            Real.sqrt_eq_rpow])
      refine ((htay_z4.comp (hD₂_nhds ▸ ht_ne')).mul ht2).congr' ?_
      filter_upwards [(hD₂_nhds ▸ ht_ne').eventually
        (eventually_nhdsWithin_of_forall fun _ hx ↦ hx)] with lam hl
      have hne' : tFn lam ≠ 0 := hl; dsimp only [Function.comp_apply]; field_simp [hne']
    exact ⟨c₄, mul_pos (div_pos (abs_pos.mpr (by rw [hz4_2]; exact div_ne_zero hxx hh1)) two_pos)
      (Real.sqrt_pos.mpr (div_pos (by norm_num) (abs_pos.mpr hzlam4_ne))),
      hsq_tend htp_tend hrp5, hsq_tend htn_tend hrn5⟩
  have hsign : (deriv (fun u ↦ h (u, 0, 0)) 0 *
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) < 0 ∧ D₂ = Set.Ico 0 δ) ∨
      (0 < deriv (fun u ↦ h (u, 0, 0)) 0 *
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) ∧ D₂ = Set.Ioc (-δ) 0) := by
    have hsign_aux := mul_sign_of_neg_div (c := 3 * (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
        2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ^ 4)
      (by positivity) (by norm_num : (0 : ℝ) < 4)
      (a := (deriv (fun u ↦ h (u, 0, 0)) 0) ^ 3)
      (b := deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0)
    have hsq : 0 < (deriv (fun u ↦ h (u, 0, 0)) 0) ^ 2 := sq_pos_of_ne_zero hh1
    have hcube : (deriv (fun u ↦ h (u, 0, 0)) 0) ^ 3 =
        (deriv (fun u ↦ h (u, 0, 0)) 0) ^ 2 * deriv (fun u ↦ h (u, 0, 0)) 0 := by ring
    rcases hD₂_sign' with ⟨hpos, hD2⟩ | ⟨hneg, hD2⟩
    · have hm := hsign_aux.1 (by rw [hzlam4, neg_mul] at hpos; exact hpos)
      rw [hcube, mul_assoc] at hm; exact .inl ⟨by nlinarith, hD2⟩
    · have hm := hsign_aux.2 (by rw [hzlam4, neg_mul] at hneg; exact hneg)
      rw [hcube, mul_assoc] at hm; exact .inr ⟨by nlinarith, hD2⟩
  exact ⟨δ, D₂, b, b₂₁, b₂₂, hδ, hb_cd.mono hδ_eps, hb0, hb_deriv_ne, hsign,
    mk_branch tPos htPos0 (htPos_cont.mono Set.inter_subset_left) (fun l hl ↦ (hz_inv l hl.1).1)
      (fun l hl ↦ (hD₂_mem l hl).1) (fun l hl ↦ (ht_ne l ⟨hl.1.1, hl.2⟩).2.1),
    mk_branch tNeg htNeg0 (htNeg_cont.mono Set.inter_subset_left) (fun l hl ↦ (hz_inv l hl.1).2)
      (fun l hl ↦ (hD₂_mem l hl).2) (fun l hl ↦ (ht_ne l ⟨hl.1.1, hl.2⟩).2.2),
    hne, ⟨(24 / |iteratedDeriv 4 z_lam 0|) ^ ((1 : ℝ) / 4),
      Real.rpow_pos_of_pos (div_pos (by norm_num) (abs_pos.mpr hzlam4_ne)) _,
      by simpa [b₂₁, hD₂_nhds] using hrp5, by simpa [b₂₂, hD₂_nhds] using hrn5⟩, hrate4, hlin⟩

/-- Explicit counterexample to the sign errors in `main.tex:1804,1807` for Example
`\label{ex_gener_1_bif}`: taking `g(x, p) = (-2 + p) * x + x ^ 2 / 2` and `h(u, v, p) = u - v`,
we have `h₁ = 1`, `g_{xλ} + 2 h_{1λ} = 1`, `g_{xx} + 2 h_{11} = 1`, and `b(p) = -2 p`, so
`main.tex:1804,1807` predicts `z''_4(0) = -1` and `z^{(4)}_λ(0) = +3/4 > 0`; yet the true values
are `z''_4(0) = +1` and `z^{(4)}_λ(0) = -3/4 < 0`, and
`tailSystem fig4W2 g h (-2 p, ![x₄, x₅], p) = 0` has no real solutions for `0 < p < 8` because the
first coordinate forces `x₄^2 / 2 + p x₄ + 4 p = 0`. -/
theorem fig4_quartic_direction_counterexample :
    let g : ℝ × ℝ → ℝ := fun q ↦ (-2 + q.2) * q.1 + q.1 ^ 2 / 2
    let h : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 - q.2.1
    IsDiffusive h ∧ deriv (fun u ↦ h (u, 0, 0)) 0 = 1 ∧
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) = 1 ∧
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
        2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) = 1 ∧
      (∀ (x₄ x₅ p : ℝ), tailSystem fig4W2 g h (-2 * p, ![x₄, x₅], p) = 0 →
        x₄ ^ 2 / 2 + p * x₄ + 4 * p = 0) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 8,
        ¬ ∃ x₄ x₅ : ℝ, tailSystem fig4W2 g h (-2 * p, ![x₄, x₅], p) = 0) := by
  intro g h; obtain ⟨hdiff, hh1, hxlam, hxx⟩ := quad_counterexample_derivs (-2) 2
  have hquad (x₄ x₅ p : ℝ) (hz : tailSystem fig4W2 g h (-2 * p, ![x₄, x₅], p) = 0) :
      x₄ ^ 2 / 2 + p * x₄ + 4 * p = 0 := by
    rw [tailSystem_fig4W2_apply] at hz; have h0 := congrFun hz 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, g, h] at h0; linarith
  refine ⟨hdiff, hh1, hxlam, hxx, hquad, fun p hp ⟨x₄, x₅, hz⟩ ↦ ?_⟩
  have hq := hquad x₄ x₅ p hz; have hsq : (x₄ + p) ^ 2 + p * (8 - p) = 0 := by linarith
  nlinarith [sq_nonneg (x₄ + p), hp.1, hp.2]

end Fig4Example

end Papers.arxiv_2311_13506
