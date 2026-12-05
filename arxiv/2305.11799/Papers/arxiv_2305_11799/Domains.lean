module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v1), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11799.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# Graph Slab Domains, Constant-Width Domains, and Class `A_ρ` for `arXiv:2305.11799`

Geometric carriers, Rellich compactness, area/perimeter formulas, and the domain family `A_ρ`
for Corentin Léna and Jonathan Rohleder, *"Estimates for the lowest Neumann eigenvalues of
parallelograms and domains of constant width"* (`arXiv:2305.11799v1`), Section 4.

## Main declarations

* `Papers.arxiv_2305_11799.GraphSlabDomain`: planar domains
  `Ω = { (x, y) : 0 < x < ℓ, g(x) < y < h(x) }` bounded by `C¹` functions `g, h ∈ C¹([0, ℓ])`
  with positive width `h(x) - g(x) > 0` (Assumption 4.1), together with openness, connectedness,
  boundedness, and Rellich compactness `W^{1,2}(Ω) ↪ L²(Ω)`.
* `Papers.arxiv_2305_11799.ConstantWidthDomain`: domains of constant vertical width `d > 0`
  (`h(x) = g(x) + d`), with `IsRectangle`, `areaFormula`, `perimeterFormula`, and exact area and
  perimeter identities `planarArea_toOpens` and `planarPerimeter_toOpens`.
* `Papers.arxiv_2305_11799.M_rho`, `Papers.arxiv_2305_11799.classA_rho`: the derivative bound
  `M_ρ = √((2 - ρ)² - 1)` and the class `A_ρ` of constant-width domains with `d / ℓ ≤ ρ` and
  `|g'(x)| ≤ M_ρ`.

## Source correspondence

Corresponds to Assumption 4.1 (`\label{ass}`, `main.tex:753-759`) and Section 4 (`main.tex:782-795`,
`main.tex:920-927`) of `main.tex` (`arXiv:2305.11799v1`).

## Formalization notes

See `Papers/arxiv_2305_11799/README.md` (`## Formalization Notes`) and `ConstantWidth.lean` for
the convexity claim at `main.tex:796` and Remark 4.6 (`main.tex:929-930`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Section 1: Graph Slab Domains (Assumption 4.1) -/

section GraphSlabDomains

/-- A planar domain `Ω = { (x, y) : 0 < x < ℓ, g(x) < y < h(x) }` bounded below and above by
`C¹` functions `g, h ∈ C¹([0, ℓ])` with positive width `h(x) - g(x) > 0` on `[0, ℓ]`
(Assumption 4.1 of `arXiv:2305.11799`). -/
structure GraphSlabDomain where
  /-- Horizontal interval length `ℓ > 0`. -/
  ℓ : ℝ
  /-- Positivity `0 < ℓ`. -/
  ℓ_pos : 0 < ℓ
  /-- Lower boundary graph function on `[0, ℓ]`. -/
  g : ℝ → ℝ
  /-- Upper boundary graph function on `[0, ℓ]`. -/
  h : ℝ → ℝ
  /-- `C¹` regularity of the lower boundary graph `g` on `[0, ℓ]`. -/
  g_contDiff : ContDiffOn ℝ 1 g (Icc 0 ℓ)
  /-- `C¹` regularity of the upper boundary graph `h` on `[0, ℓ]`. -/
  h_contDiff : ContDiffOn ℝ 1 h (Icc 0 ℓ)
  /-- Positivity of the vertical cross-section width `h(x) - g(x)` on `[0, ℓ]`. -/
  width_pos : ∀ x ∈ Icc 0 ℓ, 0 < h x - g x

/-- Vertical width `d(x) = h(x) - g(x)` at horizontal coordinate `x`. -/
def GraphSlabDomain.width (D : GraphSlabDomain) (x : ℝ) : ℝ := D.h x - D.g x
/-- Definitional unfolding of `GraphSlabDomain.width`. -/
theorem GraphSlabDomain.width_def (D : GraphSlabDomain) (x : ℝ) :
    D.width x = D.h x - D.g x := by exact rfl
@[simp] theorem GraphSlabDomain.width_apply (D : GraphSlabDomain) (x : ℝ) :
    D.width x = D.h x - D.g x := by exact rfl

/-- Underlying open set `{ x : E2 | 0 < x 0 ∧ x 0 < D.ℓ ∧ D.g (x 0) < x 1 ∧ x 1 < D.h (x 0) }`. -/
def GraphSlabDomain.set (D : GraphSlabDomain) : Set E2 :=
  { x : E2 | 0 < x 0 ∧ x 0 < D.ℓ ∧ D.g (x 0) < x 1 ∧ x 1 < D.h (x 0) }
/-- Definitional unfolding of `GraphSlabDomain.set`. -/
theorem GraphSlabDomain.set_def (D : GraphSlabDomain) :
    D.set = { x : E2 | 0 < x 0 ∧ x 0 < D.ℓ ∧ D.g (x 0) < x 1 ∧ x 1 < D.h (x 0) } := by exact rfl
@[simp] theorem GraphSlabDomain.mem_set_iff (D : GraphSlabDomain) (x : E2) :
    x ∈ D.set ↔ 0 < x 0 ∧ x 0 < D.ℓ ∧ D.g (x 0) < x 1 ∧ x 1 < D.h (x 0) := by exact Iff.rfl

/-- Openness of `D.set` in `E2`. -/
theorem GraphSlabDomain.isOpen_set (D : GraphSlabDomain) : IsOpen D.set := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  rw [GraphSlabDomain.mem_set_iff] at hx
  have hp0 : Continuous fun y : E2 ↦ y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hp1 : Continuous fun y : E2 ↦ y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hclamp : Continuous fun y : E2 ↦ max 0 (min D.ℓ (y 0)) := by fun_prop
  have hclamp_mem : ∀ y : E2, max 0 (min D.ℓ (y 0)) ∈ Icc 0 D.ℓ := fun y ↦
    ⟨le_max_left _ _, max_le D.ℓ_pos.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ y : E2, 0 < y 0 → y 0 < D.ℓ → max 0 (min D.ℓ (y 0)) = y 0 := fun y h0 h1 ↦ by
    rw [min_eq_right h1.le, max_eq_right h0.le]
  have hg_cont : Continuous fun y : E2 ↦ y 1 - D.g (max 0 (min D.ℓ (y 0))) :=
    hp1.sub (D.g_contDiff.continuousOn.comp_continuous hclamp hclamp_mem)
  have hh_cont : Continuous fun y : E2 ↦ D.h (max 0 (min D.ℓ (y 0))) - y 1 :=
    (D.h_contDiff.continuousOn.comp_continuous hclamp hclamp_mem).sub hp1
  have hstrip : { y : E2 | 0 < y 0 ∧ y 0 < D.ℓ } ∈ 𝓝 x :=
    ((isOpen_lt continuous_const hp0).inter
      (isOpen_lt hp0 continuous_const)).mem_nhds ⟨hx.1, hx.2.1⟩
  have hg_nhds : { y : E2 | 0 < y 1 - D.g (max 0 (min D.ℓ (y 0))) } ∈ 𝓝 x :=
    (isOpen_lt continuous_const hg_cont).mem_nhds (by
      change 0 < x 1 - D.g (max 0 (min D.ℓ (x 0)))
      rw [hclamp_eq x hx.1 hx.2.1]; linarith [hx.2.2.1])
  have hh_nhds : { y : E2 | 0 < D.h (max 0 (min D.ℓ (y 0))) - y 1 } ∈ 𝓝 x :=
    (isOpen_lt continuous_const hh_cont).mem_nhds (by
      change 0 < D.h (max 0 (min D.ℓ (x 0))) - x 1
      rw [hclamp_eq x hx.1 hx.2.1]; linarith [hx.2.2.2])
  refine Filter.mem_of_superset (Filter.inter_mem hstrip (Filter.inter_mem hg_nhds hh_nhds)) ?_
  rintro y ⟨⟨hy0, hy0'⟩, hgy, hhy⟩
  change 0 < y 1 - D.g (max 0 (min D.ℓ (y 0))) at hgy
  change 0 < D.h (max 0 (min D.ℓ (y 0))) - y 1 at hhy
  rw [hclamp_eq y hy0 hy0'] at hgy hhy
  exact ⟨hy0, hy0', sub_pos.mp hgy, sub_pos.mp hhy⟩

/-- Nonemptiness of `D.set`. -/
theorem GraphSlabDomain.nonempty_set (D : GraphSlabDomain) : D.set.Nonempty := by
  let x₀ := D.ℓ / 2
  have hw := D.width_pos x₀ ⟨by dsimp only [x₀]; linarith [D.ℓ_pos],
    by dsimp only [x₀]; linarith [D.ℓ_pos]⟩
  refine ⟨!₂[x₀, (D.g x₀ + D.h x₀) / 2], ?_⟩
  rw [GraphSlabDomain.mem_set_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by dsimp only [x₀]; linarith [D.ℓ_pos], by dsimp only [x₀]; linarith [D.ℓ_pos],
    by linarith, by linarith⟩

/-- Boundedness of `D.set` in `E2`. -/
theorem GraphSlabDomain.isBounded_set (D : GraphSlabDomain) : IsBounded D.set := by
  obtain ⟨m_g, hm_g⟩ := isCompact_Icc.bddBelow_image D.g_contDiff.continuousOn
  obtain ⟨M_h, hM_h⟩ := isCompact_Icc.bddAbove_image D.h_contDiff.continuousOn
  rw [isBounded_iff_forall_norm_le]; refine ⟨D.ℓ + |m_g| + |M_h|, fun x hx ↦ ?_⟩
  rw [GraphSlabDomain.mem_set_iff] at hx
  have hmg_le := hm_g ⟨x 0, ⟨hx.1.le, hx.2.1.le⟩, rfl⟩
  have hMh_ge := hM_h ⟨x 0, ⟨hx.1.le, hx.2.1.le⟩, rfl⟩
  have hx0_abs : |x 0| ≤ D.ℓ := by rw [abs_of_pos hx.1]; exact hx.2.1.le
  have hx1_abs : |x 1| ≤ |m_g| + |M_h| :=
    abs_le.mpr ⟨by linarith [neg_abs_le m_g, abs_nonneg M_h],
      by linarith [le_abs_self M_h, abs_nonneg m_g]⟩
  have hsq : ‖x‖ ^ 2 ≤ (D.ℓ + |m_g| + |M_h|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (x 0), ← sq_abs (x 1)]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), D.ℓ_pos, abs_nonneg m_g, abs_nonneg M_h]
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith [D.ℓ_pos, abs_nonneg m_g, abs_nonneg M_h])).mp hsq

/-- Connectedness of `D.set` in `E2`. -/
theorem GraphSlabDomain.isConnected_set (D : GraphSlabDomain) : IsConnected D.set := by
  let S : Set (ℝ × ℝ) := Ioo 0 D.ℓ ×ˢ Ioo 0 1
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  let f : ℝ × ℝ → E2 := fun p ↦ p.1 • e₀ + ((1 - p.2) * D.g p.1 + p.2 * D.h p.1) • e₁
  have hf_cont : ContinuousOn f S :=
    (continuous_fst.continuousOn.smul continuousOn_const).add
      ((((continuous_const.sub continuous_snd).continuousOn.mul
        (D.g_contDiff.continuousOn.comp continuous_fst.continuousOn
          fun _ hp ↦ Ioo_subset_Icc_self (by dsimp only [S] at hp; exact hp.1))).add
        (continuous_snd.continuousOn.mul
          (D.h_contDiff.continuousOn.comp continuous_fst.continuousOn
            fun _ hp ↦ Ioo_subset_Icc_self (by dsimp only [S] at hp; exact hp.1)))).smul
        continuousOn_const)
  have himg : f '' S = D.set := by
    ext x; simp only [mem_image, S, mem_prod, mem_Ioo, GraphSlabDomain.mem_set_iff, f]
    constructor
    · rintro ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
      have hw := D.width_pos s ⟨hs0.le, hs1.le⟩
      have h0 : (f (s, t)) 0 = s := by simp [f, e₀, e₁]
      have h1 : (f (s, t)) 1 = (1 - t) * D.g s + t * D.h s := by simp [f, e₀, e₁]
      exact ⟨h0.symm ▸ hs0, h0.symm ▸ hs1,
        by rw [h0, h1]; nlinarith, by rw [h0, h1]; nlinarith⟩
    · rintro ⟨hx0, hx0', hgx, hhx⟩
      let w := D.h (x 0) - D.g (x 0)
      have hw : 0 < w := sub_pos.mpr (lt_trans hgx hhx)
      refine ⟨(x 0, (x 1 - D.g (x 0)) / w),
        ⟨⟨hx0, hx0'⟩, ⟨div_pos (sub_pos.mpr hgx) hw, (div_lt_one hw).mpr (by linarith)⟩⟩, ?_⟩
      ext i; fin_cases i
      · simp [e₀, e₁]
      · have he₀1 : e₀ 1 = 0 := rfl
        have he₁1 : e₁ 1 = 1 := rfl
        simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀1, he₁1,
          mul_zero, mul_one, zero_add]
        field_simp [hw.ne']; ring
  rw [← himg]
  exact ((isConnected_Ioo D.ℓ_pos).prod (isConnected_Ioo zero_lt_one)).image f hf_cont

/-- The graph slab domain `D` viewed as an open subset `D.toOpens : Opens E2`. -/
def GraphSlabDomain.toOpens (D : GraphSlabDomain) : Opens E2 := ⟨D.set, D.isOpen_set⟩
/-- Coercion of `D.toOpens` to a subset of `E2`. -/
theorem GraphSlabDomain.toOpens_def (D : GraphSlabDomain) :
    (D.toOpens : Set E2) = D.set := by exact rfl
@[simp] theorem GraphSlabDomain.coe_toOpens (D : GraphSlabDomain) :
    (D.toOpens : Set E2) = D.set := by exact rfl

private def lowerTriLM (a b c : ℝ) : E2 →ₗ[ℝ] E2 where
  toFun x :=
    (a * x 0) • EuclideanSpace.single 0 1 + (b * x 0 + c * x 1) • EuclideanSpace.single 1 1
  map_add' x y := by simp only [PiLp.add_apply]; module
  map_smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module

private def lowerTriCLM (a b c : ℝ) : E2 →L[ℝ] E2 :=
  (lowerTriLM a b c).mkContinuous (|a| + |b| + |c|) fun x ↦ by
    have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
    have he0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)‖ = 1 := by simp
    have he1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2)‖ = 1 := by simp
    calc ‖lowerTriLM a b c x‖
        ≤ ‖(a * x 0) • (EuclideanSpace.single (0 : Fin 2) 1 : E2)‖ +
            ‖(b * x 0 + c * x 1) • (EuclideanSpace.single (1 : Fin 2) 1 : E2)‖ := norm_add_le _ _
      _ = |a| * |x 0| + |b * x 0 + c * x 1| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, he0, he1,
            mul_one, mul_one]
      _ ≤ |a| * |x 0| + (|b| * |x 0| + |c| * |x 1|) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|a| + |b| + |c|) * ‖x‖ := by nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

private theorem norm_lowerTriCLM_le (a b c : ℝ) : ‖lowerTriCLM a b c‖ ≤ |a| + |b| + |c| :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem det_lowerTriCLM (a b c : ℝ) : (lowerTriCLM a b c).det = a * c := by
  change LinearMap.det (lowerTriCLM a b c : E2 →ₗ[ℝ] E2) = a * c
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b₂, Matrix.det_fin_two, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp [b₂, lowerTriCLM, lowerTriLM, EuclideanSpace.basisFun_apply]

/-- Rellich–Kondrachov compactness of `W^{1,2}(D) ↪ L²(D)` for every graph slab domain `D`,
proved via the `C¹` straightening diffeomorphism `(0, 1)² ≃ D`. -/
theorem GraphSlabDomain.isCompactOperator_valueL (D : GraphSlabDomain) :
    IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := D.toOpens) (p := 2)) := by
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have he₀0 : e₀ 0 = 1 := rfl
  have he₀1 : e₀ 1 = 0 := rfl
  have he₁0 : e₁ 0 = 0 := rfl
  have he₁1 : e₁ 1 = 1 := rfl
  let L₀ : E2 →L[ℝ] ℝ := innerSL ℝ e₀; let L₁ : E2 →L[ℝ] ℝ := innerSL ℝ e₁
  have hL₀_app (z : E2) : L₀ z = z 0 := by simp [L₀, e₀, EuclideanSpace.inner_single_left]
  have hL₁_app (z : E2) : L₁ z = z 1 := by simp [L₁, e₁, EuclideanSpace.inner_single_left]
  have hlower_eq (a b c : ℝ) :
      lowerTriCLM a b c = (a • L₀).smulRight e₀ + (b • L₀ + c • L₁).smulRight e₁ := by
    ext1 v; ext i; fin_cases i <;> simp [lowerTriCLM, lowerTriLM, hL₀_app, hL₁_app, e₀, e₁]
  let w : ℝ → ℝ := fun s ↦ D.h s - D.g s
  have hw_cd : ContDiffOn ℝ 1 w (Icc 0 D.ℓ) := D.h_contDiff.sub D.g_contDiff
  obtain ⟨s_min, hs_min, hm_w⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr D.ℓ_pos.le) hw_cd.continuousOn
  obtain ⟨s_max, hs_max, hM_w⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr D.ℓ_pos.le) hw_cd.continuousOn
  have hm_pos : 0 < w s_min := D.width_pos s_min hs_min
  have hM_pos : 0 < w s_max := D.width_pos s_max hs_max
  obtain ⟨Mg', hMg'⟩ := isCompact_Icc.bddAbove_image
    ((D.g_contDiff.continuousOn_derivWithin (uniqueDiffOn_Icc D.ℓ_pos) le_rfl).norm)
  obtain ⟨Mw', hMw'⟩ := isCompact_Icc.bddAbove_image
    ((hw_cd.continuousOn_derivWithin (uniqueDiffOn_Icc D.ℓ_pos) le_rfl).norm)
  let Φ : E2 → E2 := fun x ↦ (D.ℓ * x 0) • e₀ + (D.g (D.ℓ * x 0) + x 1 * w (D.ℓ * x 0)) • e₁
  let Ψ : E2 → E2 := fun y ↦ (D.ℓ⁻¹ * y 0) • e₀ + ((y 1 - D.g (y 0)) / w (y 0)) • e₁
  have hΦ_fderiv : ∀ x ∈ (unitSquareOpen : Set E2),
      HasFDerivAt Φ
        (lowerTriCLM D.ℓ ((deriv D.g (D.ℓ * x 0) + x 1 * deriv w (D.ℓ * x 0)) * D.ℓ)
          (w (D.ℓ * x 0))) x := by
    intro x hx; rw [squareOpen_def] at hx; let s := D.ℓ * x 0
    have hs_oo : s ∈ Ioo 0 D.ℓ := ⟨mul_pos D.ℓ_pos hx.1, by nlinarith [D.ℓ_pos, hx.2.1]⟩
    have hs_nhds : Icc 0 D.ℓ ∈ 𝓝 s := Icc_mem_nhds hs_oo.1 hs_oo.2
    have hgs := ((D.g_contDiff.differentiableOn one_ne_zero).differentiableAt hs_nhds).hasDerivAt
    have hws := ((hw_cd.differentiableOn one_ne_zero).differentiableAt hs_nhds).hasDerivAt
    have hL0 : HasFDerivAt (fun z : E2 ↦ D.ℓ * z 0) (D.ℓ • L₀) x :=
      ((funext hL₀_app) ▸ L₀.hasFDerivAt).const_mul D.ℓ
    have hL1 : HasFDerivAt (fun z : E2 ↦ z 1) L₁ x := (funext hL₁_app) ▸ L₁.hasFDerivAt
    have h2g : HasFDerivAt (fun z : E2 ↦ D.g (D.ℓ * z 0)) ((deriv D.g s * D.ℓ) • L₀) x := by
      simpa [Function.comp_def, smul_smul] using hgs.comp_hasFDerivAt x hL0
    have h2w : HasFDerivAt (fun z : E2 ↦ w (D.ℓ * z 0)) ((deriv w s * D.ℓ) • L₀) x := by
      simpa [Function.comp_def, smul_smul] using hws.comp_hasFDerivAt x hL0
    have h2prod : HasFDerivAt (fun z : E2 ↦ z 1 * w (D.ℓ * z 0))
        ((x 1 * (deriv w s * D.ℓ)) • L₀ + w s • L₁) x := by
      convert hL1.mul h2w using 1; ext v; simp [hL₀_app, hL₁_app]; ring
    have h2 : HasFDerivAt (fun z : E2 ↦ (D.g (D.ℓ * z 0) + z 1 * w (D.ℓ * z 0)) • e₁)
        ((((deriv D.g s + x 1 * deriv w s) * D.ℓ) • L₀ + w s • L₁).smulRight e₁) x := by
      convert (h2g.add h2prod).smul_const e₁ using 2; ext v; simp [hL₀_app, hL₁_app]; ring
    rw [hlower_eq]; exact (hL0.smul_const e₀).add h2
  have hΦ_diff : DifferentiableOn ℝ Φ (unitSquareOpen : Set E2) := fun x hx ↦
    (hΦ_fderiv x hx).differentiableAt.differentiableWithinAt
  have hΦ_inj : InjOn Φ (unitSquareOpen : Set E2) := by
    intro x hx y hy hxy; rw [squareOpen_def] at hx hy
    have h0 := congrArg (fun z : E2 ↦ z 0) hxy
    simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₁0,
      mul_one, mul_zero, add_zero] at h0
    have hx0y0 : x 0 = y 0 := mul_left_cancel₀ D.ℓ_pos.ne' h0
    have h1 := congrArg (fun z : E2 ↦ z 1) hxy
    simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀1, he₁1,
      mul_one, mul_zero, zero_add, hx0y0] at h1
    have hw_pos' := D.width_pos (D.ℓ * y 0) ⟨mul_nonneg D.ℓ_pos.le hy.1.le,
      by nlinarith [D.ℓ_pos, hy.2.1]⟩
    have hx1y1 : x 1 = y 1 := mul_right_cancel₀ hw_pos'.ne' (add_left_cancel h1)
    ext i; fin_cases i <;> [exact hx0y0; exact hx1y1]
  have hΦ_maps : MapsTo Φ (unitSquareOpen : Set E2) (D.toOpens : Set E2) := by
    intro x hx; rw [squareOpen_def] at hx
    rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff]
    have hw_pos' := D.width_pos (D.ℓ * x 0) ⟨mul_nonneg D.ℓ_pos.le hx.1.le,
      by nlinarith [D.ℓ_pos, hx.2.1]⟩
    simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₀1, he₁0, he₁1,
      mul_one, mul_zero, add_zero, zero_add, w]
    exact ⟨mul_pos D.ℓ_pos hx.1, by nlinarith [D.ℓ_pos, hx.2.1],
      by nlinarith [hx.2.2.1], by nlinarith [hx.2.2.2]⟩
  let LΦ : ℝ := D.ℓ + (|Mg'| + |Mw'|) * D.ℓ + w s_max
  have hLΦ : ∀ x ∈ (unitSquareOpen : Set E2), ‖fderiv ℝ Φ x‖ ≤ LΦ := by
    intro x hx; rw [(hΦ_fderiv x hx).fderiv]; rw [squareOpen_def] at hx; let s := D.ℓ * x 0
    have hs_oo : s ∈ Ioo 0 D.ℓ := ⟨mul_pos D.ℓ_pos hx.1, by nlinarith [D.ℓ_pos, hx.2.1]⟩
    have hs_cc : s ∈ Icc 0 D.ℓ := Ioo_subset_Icc_self hs_oo
    have hg_le : |deriv D.g s| ≤ |Mg'| := by
      have h1 := hMg' ⟨s, hs_cc, rfl⟩; dsimp only at h1
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2), Real.norm_eq_abs] at h1
      exact h1.trans (le_abs_self _)
    have hw'_le : |deriv w s| ≤ |Mw'| := by
      have h1 := hMw' ⟨s, hs_cc, rfl⟩; dsimp only at h1
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2), Real.norm_eq_abs] at h1
      exact h1.trans (le_abs_self _)
    have hw_le : |w s| ≤ w s_max := by rw [abs_of_pos (D.width_pos s hs_cc)]; exact hM_w hs_cc
    have habs : |(deriv D.g s + x 1 * deriv w s) * D.ℓ| ≤ (|Mg'| + |Mw'|) * D.ℓ := by
      rw [abs_mul, abs_of_pos D.ℓ_pos]; refine mul_le_mul_of_nonneg_right ?_ D.ℓ_pos.le
      calc |deriv D.g s + x 1 * deriv w s|
          ≤ |deriv D.g s| + |x 1| * |deriv w s| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ |Mg'| + 1 * |Mw'| := by rw [abs_of_pos hx.2.2.1]; gcongr; exact hx.2.2.2.le
        _ = |Mg'| + |Mw'| := by ring
    exact (norm_lowerTriCLM_le _ _ _).trans (by rw [abs_of_pos D.ℓ_pos]; dsimp only [LΦ]; linarith)
  have hdetΦ : ∀ x ∈ (unitSquareOpen : Set E2), D.ℓ * w s_min ≤ |(fderiv ℝ Φ x).det| := by
    intro x hx; rw [(hΦ_fderiv x hx).fderiv, det_lowerTriCLM]; rw [squareOpen_def] at hx
    have hs_cc : D.ℓ * x 0 ∈ Icc 0 D.ℓ :=
      ⟨mul_nonneg D.ℓ_pos.le hx.1.le, by nlinarith [D.ℓ_pos, hx.2.1]⟩
    rw [abs_of_pos (mul_pos D.ℓ_pos (D.width_pos _ hs_cc))]
    exact mul_le_mul_of_nonneg_left (hm_w hs_cc) D.ℓ_pos.le
  let pullΦ := TauCeti.W1p.compL (mu := volume) (U := unitSquareOpen) (V := D.toOpens) Φ
    (p := 2) (by norm_num) hΦ_diff hΦ_inj hΦ_maps hLΦ (mul_pos D.ℓ_pos hm_pos) hdetΦ
  have hΨ_fderiv : ∀ y ∈ (D.toOpens : Set E2),
      ∃ α : ℝ, HasFDerivAt Ψ (lowerTriCLM D.ℓ⁻¹ α (w (y 0))⁻¹) y := by
    intro y hy; rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hy
    have hy0_nhds : Icc 0 D.ℓ ∈ 𝓝 (y 0) := Icc_mem_nhds hy.1 hy.2.1
    have hgy := ((D.g_contDiff.differentiableOn one_ne_zero).differentiableAt hy0_nhds).hasDerivAt
    have hwy := ((hw_cd.differentiableOn one_ne_zero).differentiableAt hy0_nhds).hasDerivAt
    have hw_ne : w (y 0) ≠ 0 := (D.width_pos (y 0) ⟨hy.1.le, hy.2.1.le⟩).ne'
    have hL0 : HasFDerivAt (fun z : E2 ↦ z 0) L₀ y := (funext hL₀_app) ▸ L₀.hasFDerivAt
    have hL1 : HasFDerivAt (fun z : E2 ↦ z 1) L₁ y := (funext hL₁_app) ▸ L₁.hasFDerivAt
    have hgy_fd : HasFDerivAt (fun z : E2 ↦ D.g (z 0)) (deriv D.g (y 0) • L₀) y := by
      simpa [Function.comp_def] using hgy.comp_hasFDerivAt y hL0
    have hwinv_fd : HasFDerivAt (fun z : E2 ↦ (w (z 0))⁻¹)
        ((-deriv w (y 0) / w (y 0) ^ 2) • L₀) y := by
      simpa [Function.comp_def] using (hwy.inv hw_ne).comp_hasFDerivAt y hL0
    have hdiv := (hL1.sub hgy_fd).mul hwinv_fd
    refine ⟨(-deriv D.g (y 0) * w (y 0) - (y 1 - D.g (y 0)) * deriv w (y 0)) / w (y 0) ^ 2, ?_⟩
    rw [hlower_eq]
    have h2 : HasFDerivAt (fun z : E2 ↦ ((z 1 - D.g (z 0)) / w (z 0)) • e₁)
        ((((-deriv D.g (y 0) * w (y 0) - (y 1 - D.g (y 0)) * deriv w (y 0)) / w (y 0) ^ 2) • L₀ +
          (w (y 0))⁻¹ • L₁).smulRight e₁) y := by
      simp_rw [div_eq_mul_inv]
      convert hdiv.smul_const e₁ using 2
      ext v; simp only [add_apply, smul_apply, sub_apply, Pi.sub_apply, smul_eq_mul, hL₀_app,
        hL₁_app, div_eq_mul_inv]
      field_simp [hw_ne]; ring
    exact ((hL0.const_mul D.ℓ⁻¹).smul_const e₀).add h2
  have hΨ_diff : DifferentiableOn ℝ Ψ (D.toOpens : Set E2) := fun y hy ↦ by
    obtain ⟨_, hfd⟩ := hΨ_fderiv y hy; exact hfd.differentiableAt.differentiableWithinAt
  have hΨ_inj : InjOn Ψ (D.toOpens : Set E2) := by
    intro x hx y hy hxy; rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hx hy
    have h0 := congrArg (fun z : E2 ↦ z 0) hxy
    simp only [Ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₁0,
      mul_one, mul_zero, add_zero] at h0
    have hx0y0 : x 0 = y 0 := mul_left_cancel₀ (inv_ne_zero D.ℓ_pos.ne') h0
    have h1 := congrArg (fun z : E2 ↦ z 1) hxy
    simp only [Ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀1, he₁1,
      mul_one, mul_zero, zero_add, hx0y0] at h1
    have hw_ne := (D.width_pos (y 0) ⟨hy.1.le, hy.2.1.le⟩).ne'
    have hx1y1 : x 1 = y 1 := by have := (div_left_inj₀ hw_ne).mp h1; linarith
    ext i; fin_cases i <;> [exact hx0y0; exact hx1y1]
  have hΨ_maps : MapsTo Ψ (D.toOpens : Set E2) (unitSquareOpen : Set E2) := by
    intro y hy
    rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hy
    rw [squareOpen_def]
    have hw_pos' := D.width_pos (y 0) ⟨hy.1.le, hy.2.1.le⟩
    simp only [Ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₀1, he₁0, he₁1,
      mul_one, mul_zero, add_zero, zero_add, mem_ofPred_eq, w]
    exact ⟨mul_pos (inv_pos.mpr D.ℓ_pos) hy.1, by rw [inv_mul_lt_iff₀ D.ℓ_pos]; simpa using hy.2.1,
      div_pos (sub_pos.mpr hy.2.2.1) hw_pos', (div_lt_one hw_pos').mpr (by linarith)⟩
  have hdetΨ : ∀ y ∈ (D.toOpens : Set E2), D.ℓ⁻¹ * (w s_max)⁻¹ ≤ |(fderiv ℝ Ψ y).det| := by
    intro y hy; obtain ⟨α, hfd⟩ := hΨ_fderiv y hy; rw [hfd.fderiv, det_lowerTriCLM]
    rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hy
    have hy0_cc : y 0 ∈ Icc 0 D.ℓ := ⟨hy.1.le, hy.2.1.le⟩
    have hw_pos' := D.width_pos (y 0) hy0_cc
    rw [abs_of_pos (mul_pos (inv_pos.mpr D.ℓ_pos) (inv_pos.mpr hw_pos'))]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hw_pos' (hM_w hy0_cc)) (inv_nonneg.mpr D.ℓ_pos.le)
  have hmapΨ := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume
    D.isOpen_set hΨ_diff hΨ_inj hΨ_maps (mul_pos (inv_pos.mpr D.ℓ_pos) (inv_pos.mpr hM_pos)) hdetΨ
  have hmΨ : AEMeasurable Ψ (volume.restrict (D.toOpens : Set E2)) :=
    hΨ_diff.continuousOn.aemeasurable D.isOpen_set.measurableSet
  let CΨ : ENNReal := (ENNReal.ofReal (D.ℓ⁻¹ * (w s_max)⁻¹))⁻¹
  have hCΨ : CΨ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
    (mul_pos (inv_pos.mpr D.ℓ_pos) (inv_pos.mpr hM_pos))).ne'
  have hmemΨ (f : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2))) :
      MemLp (fun y ↦ f (Ψ y)) 2 (volume.restrict (D.toOpens : Set E2)) := by
    rw [memLp_iff]; exact (MeasureTheory.eLpNorm_comp_le_of_map_le_smul hmΨ hmapΨ 2).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hCΨ)
        (Lp.eLpNorm_lt_top f))
  let backΨ : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (D.toOpens : Set E2)) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hmemΨ f).toLp _
        map_add' := fun f g ↦ by
          rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
          filter_upwards [MeasureTheory.ae_comp_of_map_absolutelyContinuous hmΨ
            (Measure.absolutelyContinuous_of_le_smul hmapΨ) (Lp.coeFn_add f g)] with y hy
          rw [hy, Pi.add_apply, Pi.add_apply]
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
          filter_upwards [MeasureTheory.ae_comp_of_map_absolutelyContinuous hmΨ
            (Measure.absolutelyContinuous_of_le_smul hmapΨ) (Lp.coeFn_smul c f)] with y hy
          rw [hy, Pi.smul_apply, Pi.smul_apply] }
      ((CΨ ^ (1 / (2 : ℝ≥0∞)).toReal).toReal) fun f ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hCΨ)
            (Lp.eLpNorm_ne_top f))
          (MeasureTheory.eLpNorm_comp_le_of_map_le_smul hmΨ hmapΨ 2)
  have hΦΨ : ∀ y ∈ (D.toOpens : Set E2), Φ (Ψ y) = y := by
    intro y hy; rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hy
    have hw_ne := (D.width_pos (y 0) ⟨hy.1.le, hy.2.1.le⟩).ne'
    ext i; fin_cases i
    · simp [Φ, Ψ, e₀, e₁, mul_inv_cancel_left₀ D.ℓ_pos.ne']
    · simp only [Φ, Ψ, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₀1,
        he₁0, he₁1, mul_zero, mul_one, add_zero, zero_add, mul_inv_cancel_left₀ D.ℓ_pos.ne', w]
      rw [div_mul_cancel₀ _ hw_ne]; ring
  have hKQ := TauCeti.PDE.isCompactOperator_valueL_of_convex (by omega)
    convex_unitSquareOpen isBounded_unitSquareOpen
  have hfac : TauCeti.W1p.valueL (mu := volume) (Omega := D.toOpens) (p := 2) =
      backΨ.comp ((TauCeti.W1p.valueL (mu := volume) (Omega := unitSquareOpen) (p := 2)).comp
        pullΦ) := by
    ext1 u; refine Lp.ext ?_
    filter_upwards [(hmemΨ (TauCeti.W1p.value (pullΦ u))).coeFn_toLp,
      MeasureTheory.ae_comp_of_map_absolutelyContinuous hmΨ
        (Measure.absolutelyContinuous_of_le_smul hmapΨ)
        (TauCeti.W1p.value_compL_ae (U := unitSquareOpen) (V := D.toOpens) _ _ _ _ _ _ _ _ u),
      ae_restrict_mem D.isOpen_set.measurableSet] with y h1 h2 hy
    simp only [TauCeti.W1p.valueL_apply, ContinuousLinearMap.comp_apply, backΨ,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1, h2, hΦΨ y hy]
  rw [hfac]; exact (hKQ.comp_clm pullΦ).clm_comp backΨ

end GraphSlabDomains

/-! ### Section 2: Domains of Constant Width and Class `A_ρ` -/

section ConstantWidthDomains

/-- A domain of constant width `d > 0`: a `GraphSlabDomain` with `h(x) = g(x) + d` on `[0, ℓ]`
(Section 4 of `arXiv:2305.11799`). -/
structure ConstantWidthDomain extends GraphSlabDomain where
  /-- Constant vertical width `d = h(x) - g(x) > 0`. -/
  d : ℝ
  /-- Positivity `0 < d` of the vertical cross-section width. -/
  d_pos : 0 < d
  /-- Constant-width relation `h(x) = g(x) + d` on `[0, ℓ]`. -/
  h_eq : ∀ x ∈ Icc 0 ℓ, h x = g x + d

/-- `D.IsRectangle` holds when `g` is constant on `[0, ℓ]`. -/
def ConstantWidthDomain.IsRectangle (D : ConstantWidthDomain) : Prop :=
  ∀ x ∈ Icc 0 D.ℓ, D.g x = D.g 0
/-- Definitional unfolding of `ConstantWidthDomain.IsRectangle`. -/
theorem ConstantWidthDomain.isRectangle_def (D : ConstantWidthDomain) :
    D.IsRectangle = (∀ x ∈ Icc 0 D.ℓ, D.g x = D.g 0) := by exact rfl
@[simp] theorem ConstantWidthDomain.isRectangle_iff (D : ConstantWidthDomain) :
    D.IsRectangle ↔ ∀ x ∈ Icc 0 D.ℓ, D.g x = D.g 0 := by exact Iff.rfl

/-- Area formula `ℓ · d` for a domain of constant width. -/
def ConstantWidthDomain.areaFormula (D : ConstantWidthDomain) : ℝ := D.ℓ * D.d
/-- Definitional unfolding of `ConstantWidthDomain.areaFormula`. -/
theorem ConstantWidthDomain.areaFormula_def (D : ConstantWidthDomain) :
    D.areaFormula = D.ℓ * D.d := by exact rfl
@[simp] theorem ConstantWidthDomain.areaFormula_apply (D : ConstantWidthDomain) :
    D.areaFormula = D.ℓ * D.d := by exact rfl

/-- Perimeter formula `2 d + 2 ∫₀^ℓ √(1 + g'(x)²) dx` for a domain of constant width. -/
def ConstantWidthDomain.perimeterFormula (D : ConstantWidthDomain) : ℝ :=
  2 * D.d + 2 * ∫ x in (0 : ℝ)..D.ℓ, Real.sqrt (1 + deriv D.g x ^ 2)
/-- Definitional unfolding of `ConstantWidthDomain.perimeterFormula`. -/
theorem ConstantWidthDomain.perimeterFormula_def (D : ConstantWidthDomain) :
    D.perimeterFormula = 2 * D.d + 2 * ∫ x in (0 : ℝ)..D.ℓ, Real.sqrt (1 + deriv D.g x ^ 2) := by
  exact rfl
@[simp] theorem ConstantWidthDomain.perimeterFormula_apply (D : ConstantWidthDomain) :
    D.perimeterFormula = 2 * D.d + 2 * ∫ x in (0 : ℝ)..D.ℓ, Real.sqrt (1 + deriv D.g x ^ 2) := by
  exact rfl

/-- The planar area of a constant-width domain `D` equals `D.areaFormula = ℓ d`. -/
theorem ConstantWidthDomain.planarArea_toOpens (D : ConstantWidthDomain) :
    planarArea D.toOpens = D.areaFormula := by
  rw [planarArea_apply, GraphSlabDomain.coe_toOpens, Measure.real]
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  let Sprod : Set (ℝ × ℝ) := { p | 0 < p.1 ∧ p.1 < D.ℓ ∧ D.g p.1 < p.2 ∧ p.2 < D.g p.1 + D.d }
  have hSprod_open : IsOpen Sprod := by
    have hpre_eq : Sprod = (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹' D.set := by
      ext p; simp only [mem_ofPred_eq, mem_preimage, GraphSlabDomain.mem_set_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, Sprod]
      exact ⟨fun hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, (D.h_eq p.1 ⟨hp.1.le, hp.2.1.le⟩).symm ▸ hp.2.2.2⟩,
        fun hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, (D.h_eq p.1 ⟨hp.1.le, hp.2.1.le⟩) ▸ hp.2.2.2⟩⟩
    rw [hpre_eq]; refine D.isOpen_set.preimage ?_
    have hvec : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : E2)) =
        fun p ↦ p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 := by
      ext p i; fin_cases i <;> simp
    rw [hvec]; fun_prop
  have hpre : D.set = WithLp.ofLp ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹' Sprod) := by
    ext x; simp only [GraphSlabDomain.mem_set_iff, mem_preimage, MeasurableEquiv.finTwoArrow_apply,
      mem_ofPred_eq, Sprod]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1, (D.h_eq (x 0) ⟨hx.1.le, hx.2.1.le⟩) ▸ hx.2.2.2⟩,
      fun hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1, (D.h_eq (x 0) ⟨hx.1.le, hx.2.1.le⟩).symm ▸ hx.2.2.2⟩⟩
  rw [hpre, hmp.measure_preimage
      ((volume_preserving_finTwoArrow ℝ).measurable hSprod_open.measurableSet).nullMeasurableSet,
    (volume_preserving_finTwoArrow ℝ).measure_preimage hSprod_open.measurableSet.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hSprod_open.measurableSet]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' Sprod) =
      (Ioo 0 D.ℓ).indicator (fun _ ↦ ENNReal.ofReal D.d) x := by
    intro x; by_cases hx : x ∈ Ioo 0 D.ℓ
    · rw [Set.indicator_of_mem hx]
      have hpre_x : Prod.mk x ⁻¹' Sprod = Ioo (D.g x) (D.g x + D.d) := by
        ext y; simp only [mem_preimage, mem_ofPred_eq, mem_Ioo, Sprod]
        exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hx.1, hx.2, h.1, h.2⟩⟩
      rw [hpre_x, Real.volume_Ioo]; ring_nf
    · rw [Set.indicator_of_notMem hx]
      have hpre_x : Prod.mk x ⁻¹' Sprod = ∅ := by
        ext y; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, Sprod]
        exact fun h ↦ hx ⟨h.1, h.2.1⟩
      rw [hpre_x, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal D.d_pos.le, ENNReal.toReal_ofReal D.ℓ_pos.le,
    mul_comm, ConstantWidthDomain.areaFormula_apply]

/-- The planar perimeter of a constant-width domain `D` equals `D.perimeterFormula`. -/
theorem ConstantWidthDomain.planarPerimeter_toOpens (D : ConstantWidthDomain) :
    planarPerimeter D.toOpens = D.perimeterFormula := by
  rw [planarPerimeter_apply, GraphSlabDomain.coe_toOpens]
  let clSet : Set E2 := { x : E2 | x 0 ∈ Icc 0 D.ℓ ∧ D.g (x 0) ≤ x 1 ∧ x 1 ≤ D.g (x 0) + D.d }
  have hcl : closure D.set = clSet := by
    refine subset_antisymm ?_ ?_
    · refine IsClosed.closure_subset_iff ?_ |>.mpr ?_
      · rw [← isSeqClosed_iff_isClosed]; intro u x hu hlim
        have hu0 : Tendsto (fun n ↦ (u n) 0) atTop (𝓝 (x 0)) :=
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x).comp hlim
        have hu1 : Tendsto (fun n ↦ (u n) 1) atTop (𝓝 (x 1)) :=
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto x).comp hlim
        have hx0 : x 0 ∈ Icc 0 D.ℓ :=
          isClosed_Icc.mem_of_tendsto hu0 (Eventually.of_forall fun n ↦ (hu n).1)
        have hgu : Tendsto (fun n ↦ D.g ((u n) 0)) atTop (𝓝 (D.g (x 0))) :=
          (D.g_contDiff.continuousOn.continuousWithinAt hx0).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0
              (Eventually.of_forall fun n ↦ (hu n).1))
        exact ⟨hx0, le_of_tendsto_of_tendsto hgu hu1 (Eventually.of_forall fun n ↦ (hu n).2.1),
          le_of_tendsto_of_tendsto hu1 (hgu.add tendsto_const_nhds)
            (Eventually.of_forall fun n ↦ (hu n).2.2)⟩
      · intro x hx; rw [GraphSlabDomain.mem_set_iff] at hx
        have hx0 : x 0 ∈ Icc 0 D.ℓ := ⟨hx.1.le, hx.2.1.le⟩
        exact ⟨hx0, hx.2.2.1.le, (D.h_eq (x 0) hx0 ▸ hx.2.2.2).le⟩
    · intro x hx
      let gExt : ℝ → ℝ := fun s ↦ D.g (max 0 (min D.ℓ s))
      have hgExt_cont : Continuous gExt :=
        D.g_contDiff.continuousOn.comp_continuous (by fun_prop) fun s ↦
          ⟨le_max_left _ _, max_le D.ℓ_pos.le (min_le_left _ _)⟩
      let γ : ℝ → E2 := fun t ↦
        !₂[(1 - t) * x 0 + t * (D.ℓ / 2),
           (1 - t) * (x 1 - D.g (x 0)) + t * (D.d / 2) + gExt ((1 - t) * x 0 + t * (D.ℓ / 2))]
      have hγ_cont : Continuous γ := by
        have hvec : γ = fun t ↦ ((1 - t) * x 0 + t * (D.ℓ / 2)) • EuclideanSpace.single 0 1 +
            ((1 - t) * (x 1 - D.g (x 0)) + t * (D.d / 2) +
              gExt ((1 - t) * x 0 + t * (D.ℓ / 2))) • EuclideanSpace.single 1 1 := by
          ext t i; fin_cases i <;> simp [γ]
        rw [hvec]; fun_prop
      have h0_mem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
      have hsub : γ '' Ioo (0 : ℝ) 1 ⊆ D.set := by
        rintro _ ⟨t, ht, rfl⟩; rw [GraphSlabDomain.mem_set_iff]
        simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hs_oo : (1 - t) * x 0 + t * (D.ℓ / 2) ∈ Ioo 0 D.ℓ :=
          ⟨by nlinarith [hx.1.1, D.ℓ_pos, ht.1, ht.2], by nlinarith [hx.1.2, D.ℓ_pos, ht.1, ht.2]⟩
        have hg_eq : gExt ((1 - t) * x 0 + t * (D.ℓ / 2)) =
            D.g ((1 - t) * x 0 + t * (D.ℓ / 2)) := by
          dsimp only [gExt]; rw [min_eq_right hs_oo.2.le, max_eq_right hs_oo.1.le]
        rw [hg_eq]
        have hh_eq := D.h_eq ((1 - t) * x 0 + t * (D.ℓ / 2)) (Ioo_subset_Icc_self hs_oo)
        exact ⟨hs_oo.1, hs_oo.2, by nlinarith [hx.2.1, D.d_pos, ht.1, ht.2],
          by rw [hh_eq]; nlinarith [hx.2.2, D.d_pos, ht.1, ht.2]⟩
      have hx0_eq : γ 0 = x := by
        ext i; fin_cases i
        · simp [γ]
        · have hg0 : gExt (x 0) = D.g (x 0) := by
            dsimp only [gExt]; rw [min_eq_right hx.1.2, max_eq_right hx.1.1]
          simp [γ, hg0]
      exact hx0_eq ▸ closure_mono hsub
        (image_closure_subset_closure_image hγ_cont ⟨0, h0_mem, rfl⟩)
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have he₀0 : e₀ 0 = 1 := rfl
  have he₀1 : e₀ 1 = 0 := rfl
  have he₁0 : e₁ 0 = 0 := rfl
  have he₁1 : e₁ 1 = 1 := rfl
  let L_left : Set E2 := (fun t : ℝ ↦ 0 • e₀ + (D.g 0 + t) • e₁) '' Icc 0 D.d
  let L_right : Set E2 := (fun t : ℝ ↦ D.ℓ • e₀ + (D.g D.ℓ + t) • e₁) '' Icc 0 D.d
  let Γ_bot : Set E2 := (fun t : ℝ ↦ t • e₀ + (D.g t + 0) • e₁) '' Icc 0 D.ℓ
  let Γ_top : Set E2 := (fun t : ℝ ↦ t • e₀ + (D.g t + D.d) • e₁) '' Icc 0 D.ℓ
  have hfront : frontier D.set = (L_left ∪ L_right) ∪ (Γ_bot ∪ Γ_top) := by
    rw [D.isOpen_set.frontier_eq, hcl]; ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq, GraphSlabDomain.mem_set_iff, mem_union, mem_image,
      mem_Icc, clSet, L_left, L_right, Γ_bot, Γ_top, e₀, e₁]
    constructor
    · rintro ⟨⟨⟨hx0, hx0'⟩, hgx, hhx⟩, hnot⟩
      by_cases h0 : x 0 = 0
      · refine Or.inl (Or.inl ⟨x 1 - D.g 0, ⟨by linarith [h0 ▸ hgx], by linarith [h0 ▸ hhx]⟩, ?_⟩)
        ext i; fin_cases i <;> simp [h0]
      · by_cases h0' : x 0 = D.ℓ
        · refine Or.inl (Or.inr ⟨x 1 - D.g D.ℓ,
            ⟨by linarith [h0' ▸ hgx], by linarith [h0' ▸ hhx]⟩, ?_⟩)
          ext i; fin_cases i <;> simp [h0']
        · by_cases hbot : x 1 = D.g (x 0)
          · refine Or.inr (Or.inl ⟨x 0, ⟨hx0, hx0'⟩, ?_⟩)
            ext i; fin_cases i <;> simp [hbot]
          · by_cases htop : x 1 = D.g (x 0) + D.d
            · refine Or.inr (Or.inr ⟨x 0, ⟨hx0, hx0'⟩, ?_⟩)
              ext i; fin_cases i <;> simp [htop]
            · exact (hnot ⟨lt_of_le_of_ne hx0 (Ne.symm h0), lt_of_le_of_ne hx0' h0',
                lt_of_le_of_ne hgx (Ne.symm hbot),
                (D.h_eq (x 0) ⟨hx0, hx0'⟩).symm ▸ lt_of_le_of_ne hhx htop⟩).elim
    · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩))
      · exact ⟨⟨⟨by simp, by simp [D.ℓ_pos.le]⟩, by simp [ht.1], by simp [ht.2]⟩,
          fun h ↦ by simp at h⟩
      · exact ⟨⟨⟨by simp [D.ℓ_pos.le], by simp⟩, by simp [ht.1], by simp [ht.2]⟩,
          fun h ↦ by simp at h⟩
      · exact ⟨⟨by simpa using ht, by simp, by simp [D.d_pos.le]⟩, fun h ↦ by simp at h⟩
      · refine ⟨⟨by simpa using ht, by simp [D.d_pos.le], by simp⟩, fun h ↦ ?_⟩
        have hh := D.h_eq t ht; simp [hh] at h
  rw [hfront]
  have hvert (x₀ y₀ : ℝ) :
      Measure.euclideanHausdorffMeasure 1 ((fun t : ℝ ↦ x₀ • e₀ + (y₀ + t) • e₁) '' Icc 0 D.d) =
        ENNReal.ofReal D.d := by
    let γ : ℝ → E2 := fun t ↦ x₀ • e₀ + (y₀ + t) • e₁
    have hinj : InjOn γ (Ioo 0 D.d) := fun s _ t _ hst ↦ by
      have h1 := congrArg (fun z : E2 ↦ z 1) hst
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀1, he₁1,
        mul_zero, mul_one, zero_add] at h1
      linarith
    have hder : ∀ t : ℝ, deriv γ t = e₁ := fun t ↦ by
      have hd : HasDerivAt γ ((1 : ℝ) • e₁) t :=
        (((hasDerivAt_id t).const_add y₀).smul_const e₁).const_add (x₀ • e₀)
      simpa using hd.deriv
    rw [euclideanHausdorffMeasure_image_Icc_eq D.d_pos (by fun_prop) hinj]
    have hnorm : ‖e₁‖ = 1 := by simp [e₁]
    simp [hder, hnorm]
  have hgraph (c : ℝ) :
      Measure.euclideanHausdorffMeasure 1 ((fun t : ℝ ↦ t • e₀ + (D.g t + c) • e₁) '' Icc 0 D.ℓ) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..D.ℓ, Real.sqrt (1 + deriv D.g t ^ 2)) := by
    let γ : ℝ → E2 := fun t ↦ t • e₀ + (D.g t + c) • e₁
    have hγ : ContDiffOn ℝ 1 γ (Icc 0 D.ℓ) :=
      (contDiffOn_id.smul contDiffOn_const).add
        ((D.g_contDiff.add contDiffOn_const).smul contDiffOn_const)
    have hinj : InjOn γ (Ioo 0 D.ℓ) := fun s _ t _ hst ↦ by
      simpa [γ, e₀, e₁] using congrArg (fun z : E2 ↦ z 0) hst
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc 0 D.ℓ →
        ‖deriv γ t‖ = Real.sqrt (1 + deriv D.g t ^ 2) := by
      rw [uIoc_of_le D.ℓ_pos.le]
      filter_upwards [volume.ae_ne D.ℓ] with t htl ht
      have hg_diff : DifferentiableAt ℝ D.g t :=
        (D.g_contDiff.differentiableOn one_ne_zero).differentiableAt
          (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htl))
      have hcomp : HasDerivAt γ ((1 : ℝ) • e₀ + deriv D.g t • e₁) t :=
        ((hasDerivAt_id t).smul_const e₀).add ((hg_diff.hasDerivAt.add_const c).smul_const e₁)
      rw [hcomp.deriv, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp [e₀, e₁, Real.norm_eq_abs, sq_abs]
    rw [euclideanHausdorffMeasure_image_Icc_eq D.ℓ_pos hγ hinj,
      intervalIntegral.integral_congr_ae hae]
  have hmeas_vert :
      MeasurableSet ((fun t : ℝ ↦ D.ℓ • e₀ + (D.g D.ℓ + t) • e₁) '' Icc 0 D.d) :=
    (isCompact_Icc.image (by fun_prop)).measurableSet
  have hmeas_graph (c : ℝ) :
      MeasurableSet ((fun t : ℝ ↦ t • e₀ + (D.g t + c) • e₁) '' Icc 0 D.ℓ) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_id.smul continuousOn_const).add
        ((D.g_contDiff.continuousOn.add continuousOn_const).smul continuousOn_const))).measurableSet
  have hLRBT := euclideanHausdorffMeasure_union_four
    (Set.disjoint_left.mpr fun x h1 h2 ↦ by
      change x ∈ (fun t : ℝ ↦ 0 • e₀ + (D.g 0 + t) • e₁) '' Icc 0 D.d at h1
      change x ∈ (fun t : ℝ ↦ D.ℓ • e₀ + (D.g D.ℓ + t) • e₁) '' Icc 0 D.d at h2
      rcases h1 with ⟨t₁, _, rfl⟩; rcases h2 with ⟨t₂, _, h2⟩
      have h0 := congrArg (fun z : E2 ↦ z 0) h2
      simp only [zero_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        he₀0, he₁0, mul_one, mul_zero, zero_add, add_zero] at h0
      linarith [D.ℓ_pos])
    (Set.disjoint_left.mpr fun x h1 h2 ↦ by
      change x ∈ (fun t : ℝ ↦ t • e₀ + (D.g t + 0) • e₁) '' Icc 0 D.ℓ at h1
      change x ∈ (fun t : ℝ ↦ t • e₀ + (D.g t + D.d) • e₁) '' Icc 0 D.ℓ at h2
      rcases h1 with ⟨t₁, _, rfl⟩; rcases h2 with ⟨t₂, _, h2⟩
      have h0 := congrArg (fun z : E2 ↦ z 0) h2; have h1' := congrArg (fun z : E2 ↦ z 1) h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        he₀0, he₀1, he₁0, he₁1, mul_one, mul_zero, add_zero, zero_add] at h0 h1'
      rw [h0] at h1'; linarith [D.d_pos])
    hmeas_vert (hmeas_graph 0) (hmeas_graph D.d)
    (p₁ := !₂[0, D.g 0]) (p₂ := !₂[0, D.g 0 + D.d])
    (p₃ := !₂[D.ℓ, D.g D.ℓ]) (p₄ := !₂[D.ℓ, D.g D.ℓ + D.d]) (by
      intro x ⟨hLRx, hBTx⟩
      change x ∈ ((fun t : ℝ ↦ 0 • e₀ + (D.g 0 + t) • e₁) '' Icc 0 D.d) ∪
        ((fun t : ℝ ↦ D.ℓ • e₀ + (D.g D.ℓ + t) • e₁) '' Icc 0 D.d) at hLRx
      change x ∈ ((fun t : ℝ ↦ t • e₀ + (D.g t + 0) • e₁) '' Icc 0 D.ℓ) ∪
        ((fun t : ℝ ↦ t • e₀ + (D.g t + D.d) • e₁) '' Icc 0 D.ℓ) at hBTx
      simp only [mem_union, mem_image] at hLRx hBTx
      have hx0 : x 0 = 0 ∨ x 0 = D.ℓ := by
        rcases hLRx with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
        · exact Or.inl (by simp [e₀, e₁])
        · exact Or.inr (by simp [e₀, e₁])
      have hx1 : x 1 = D.g (x 0) ∨ x 1 = D.g (x 0) + D.d := by
        rcases hBTx with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
        · exact Or.inl (by simp [e₀, e₁])
        · exact Or.inr (by simp [e₀, e₁])
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1])
  dsimp only [L_left, L_right, Γ_bot, Γ_top]
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..D.ℓ, Real.sqrt (1 + deriv D.g t ^ 2) :=
    intervalIntegral.integral_nonneg D.ℓ_pos.le fun _ _ ↦ Real.sqrt_nonneg _
  rw [hLRBT,
    show μHE[1] ((fun t : ℝ ↦ (0 : ℕ) • e₀ + (D.g 0 + t) • e₁) '' Icc 0 D.d) =
      ENNReal.ofReal D.d by simpa [Nat.cast_smul_eq_nsmul] using hvert 0 (D.g 0),
    show μHE[1] ((fun t : ℝ ↦ D.ℓ • e₀ + (D.g D.ℓ + t) • e₁) '' Icc 0 D.d) = ENNReal.ofReal D.d from
      hvert D.ℓ (D.g D.ℓ),
    show μHE[1] ((fun t : ℝ ↦ t • e₀ + (D.g t + 0) • e₁) '' Icc 0 D.ℓ) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..D.ℓ, Real.sqrt (1 + deriv D.g t ^ 2)) from hgraph 0,
    show μHE[1] ((fun t : ℝ ↦ t • e₀ + (D.g t + D.d) • e₁) '' Icc 0 D.ℓ) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..D.ℓ, Real.sqrt (1 + deriv D.g t ^ 2)) from hgraph D.d,
    ← ENNReal.ofReal_add D.d_pos.le D.d_pos.le, ← ENNReal.ofReal_add hint_nn hint_nn,
    ← ENNReal.ofReal_add (by linarith [D.d_pos]) (by linarith),
    ENNReal.toReal_ofReal (by linarith [D.d_pos]), ConstantWidthDomain.perimeterFormula_apply]
  ring

/-- The derivative bound constant `M_ρ = √((2 - ρ)² - 1)` for `ρ ∈ (0, 1)`. -/
def M_rho (ρ : ℝ) : ℝ := Real.sqrt ((2 - ρ) ^ 2 - 1)
/-- Definitional unfolding of `M_rho`. -/
theorem M_rho_def (ρ : ℝ) : M_rho ρ = Real.sqrt ((2 - ρ) ^ 2 - 1) := by exact rfl
@[simp] theorem M_rho_apply (ρ : ℝ) : M_rho ρ = Real.sqrt ((2 - ρ) ^ 2 - 1) := by exact rfl

/-- The class `A_ρ` of domains of constant width satisfying `d / ℓ ≤ ρ` and
`‖g'‖_∞ ≤ M_ρ` on `[0, ℓ]` (Proposition `prop:NonConvexClass` of `arXiv:2305.11799`). -/
def classA_rho (ρ : ℝ) : Set ConstantWidthDomain :=
  { D : ConstantWidthDomain | D.d / D.ℓ ≤ ρ ∧ ∀ x ∈ Icc 0 D.ℓ, |deriv D.g x| ≤ M_rho ρ }
/-- Definitional unfolding of `classA_rho`. -/
theorem classA_rho_def (ρ : ℝ) : classA_rho ρ =
    { D : ConstantWidthDomain | D.d / D.ℓ ≤ ρ ∧ ∀ x ∈ Icc 0 D.ℓ, |deriv D.g x| ≤ M_rho ρ } := by
  exact rfl
@[simp] theorem mem_classA_rho_iff (ρ : ℝ) (D : ConstantWidthDomain) :
    D ∈ classA_rho ρ ↔ D.d / D.ℓ ≤ ρ ∧ ∀ x ∈ Icc 0 D.ℓ, |deriv D.g x| ≤ M_rho ρ := by exact Iff.rfl

end ConstantWidthDomains

end Papers.arxiv_2305_11799
