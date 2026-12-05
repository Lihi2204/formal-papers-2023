module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00417/README.md.
-/

public import Papers.arxiv_2304_00417.Defs

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Nonnegative Heyde Functional Equations on Finite and Discrete Odd-Order Abelian Groups

This module establishes, under standard Lean axioms, the finite and discrete-group nonnegative
Heyde functional equation rigidity results underlying Gennadiy Feldman's characterization of shifts
of Haar distributions on compact open subgroups of compact Abelian groups (`arXiv:2304.00417v1`):

1. **Compact-dual and finite odd-order functional equations**:
   `eq_and_zero_or_one_of_compact_heyde` and `eq_and_zero_or_one_of_finite_odd_heyde`.
2. **Characteristic-function rigidity without elements of order $2$**:
   `charFun_eq_and_zero_or_one_of_finite_no_two_torsion` (Lemma 2.4) and
   `charFun_eq_and_zero_or_one_of_discrete_no_two_torsion` (Lemma 4.3).

## Main declarations

* `Papers.arxiv_2304_00417.eq_and_zero_or_one_of_compact_heyde`,
  `Papers.arxiv_2304_00417.eq_and_zero_or_one_of_finite_odd_heyde`,
  `Papers.arxiv_2304_00417.discreteContinuousAddEquiv`,
  `Papers.arxiv_2304_00417.charFun_eq_and_zero_or_one_of_finite_no_two_torsion`,
  `Papers.arxiv_2304_00417.charFun_eq_and_zero_or_one_of_discrete_no_two_torsion`.

## Source correspondence

* `main.tex` (`arXiv:2304.00417v1`):
  * Lemma 2.4: `charFun_eq_and_zero_or_one_of_finite_no_two_torsion`.
  * Lemma 4.3: `charFun_eq_and_zero_or_one_of_discrete_no_two_torsion`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Compact-Dual and Finite Odd-Order Nonnegative Heyde Functional Equations -/

section CompactAndFiniteHeyde

private lemma circle_eq_one_of_re_eq_one {z : Circle} (hz : (z : ℂ).re = 1) : z = 1 := by
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 : Complex.normSq (z : ℂ) = 1 := by simp
    simpa [Complex.normSq_apply, sq] using h1
  have him0 : (z : ℂ).im = 0 := by
    rw [hz, one_pow] at hnorm
    exact sq_eq_zero_iff.mp (by linarith)
  exact Circle.ext (Complex.ext hz him0)

private lemma lcaCharFun_neg_right {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (y : DualGroup X) :
    lcaCharFun μ (-y) = star (lcaCharFun μ y) := by
  rw [lcaCharFun_def, lcaCharFun_def, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change ((charPair x (-y) : Circle) : ℂ) = star ((charPair x y : Circle) : ℂ)
  rw [charPair_neg_right, Circle.coe_inv_eq_conj, RCLike.star_def]

private lemma lcaCharFun_add_eq_of_re_eq_one {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {w : DualGroup X} (hw : (lcaCharFun μ w).re = 1) (y : DualGroup X) :
    lcaCharFun μ (y + w) = lcaCharFun μ y := by
  have hint_re : Integrable (fun x : X ↦ (charPair x w : ℂ).re) μ :=
    Complex.reCLM.integrable_comp (integrable_charPair μ w)
  have hint : Integrable (fun x : X ↦ 1 - (charPair x w : ℂ).re) μ :=
    (integrable_const (1 : ℝ)).sub hint_re
  have hnonneg : ∀ x : X, 0 ≤ 1 - (charPair x w : ℂ).re := fun x ↦ by
    have hle : (charPair x w : ℂ).re ≤ 1 := by
      calc (charPair x w : ℂ).re
          ≤ ‖(charPair x w : ℂ)‖ := Complex.re_le_norm _
        _ = 1 := Circle.norm_coe _
    linarith
  have hint_zero : ∫ x : X, (1 - (charPair x w : ℂ).re) ∂μ = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint_re]
    have hre : ∫ x : X, (charPair x w : ℂ).re ∂μ = (lcaCharFun μ w).re :=
      Complex.reCLM.integral_comp_comm (integrable_charPair μ w)
    rw [hre, hw]
    simp
  have hae : (fun x : X ↦ 1 - (charPair x w : ℂ).re) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hint).mp hint_zero
  rw [lcaCharFun_def, lcaCharFun_def]
  refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  have h1 : charPair x w = 1 := circle_eq_one_of_re_eq_one (by dsimp at hx; linarith)
  change ((charPair x (y + w) : Circle) : ℂ) = ((charPair x y : Circle) : ℂ)
  rw [charPair_add_right, h1, mul_one]

private lemma measurePreserving_haarProb_of_surjective {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {φ : G →* G} (hcont : Continuous φ) (hsurj : Surjective φ) :
    MeasurePreserving φ (TauCeti.haarProb G) (TauCeti.haarProb G) := by
  let μ := TauCeti.haarProb G
  let μ' := μ.map φ
  have hmeas : Measurable φ := hcont.measurable
  have hleft : μ'.IsMulLeftInvariant :=
    { map_mul_left_eq_self := fun g ↦ by
        obtain ⟨x, rfl⟩ := hsurj g
        have hcomp : (fun z : G ↦ φ x * z) ∘ φ = φ ∘ (fun z : G ↦ x * z) :=
          funext fun z ↦ (map_mul φ x z).symm
        dsimp [μ']
        rw [Measure.map_map (measurable_const_mul (φ x)) hmeas, hcomp,
          ← Measure.map_map hmeas (measurable_const_mul x), map_mul_left_eq_self μ x] }
  have heq : μ' = μ := by
    refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ' μ ?_
    rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ]
  exact ⟨hmeas, heq⟩

private lemma eq_zero_of_continuous_nonneg_integral_haarProb_eq_zero {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {h : G → ℝ} (hcont : Continuous h) (hnonneg : ∀ z, 0 ≤ h z)
    (hint : ∫ z, h z ∂(TauCeti.haarProb G) = 0) :
    ∀ z : G, h z = 0 := fun z₀ ↦ by
  by_contra hne
  have hpos : 0 < h z₀ := lt_of_le_of_ne (hnonneg z₀) (Ne.symm hne)
  let μ := TauCeti.haarProb G
  let U : Set G := {z : G | h z₀ / 2 < h z}
  have hU_open : IsOpen U := isOpen_lt continuous_const hcont
  have hz₀ : z₀ ∈ U := by change h z₀ / 2 < h z₀; linarith
  have hμU_pos : 0 < μ U := hU_open.measure_pos μ ⟨z₀, hz₀⟩
  have hreal_pos : 0 < μ.real U :=
    ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ U)
  have hint_h : Integrable h μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  have hle1 : (h z₀ / 2) * μ.real U ≤ ∫ z in U, h z ∂μ := by
    have hconst : ∫ _ in U, (h z₀ / 2) ∂μ = μ.real U * (h z₀ / 2) := setIntegral_const _
    rw [mul_comm, ← hconst]
    exact setIntegral_mono_on (integrable_const _) hint_h.integrableOn hU_open.measurableSet
      fun z hz ↦ le_of_lt hz
  have hle2 : ∫ z in U, h z ∂μ ≤ ∫ z, h z ∂μ :=
    setIntegral_le_integral hint_h (Eventually.of_forall hnonneg)
  have hpos_prod : 0 < (h z₀ / 2) * μ.real U := mul_pos (half_pos hpos) hreal_pos
  linarith

private lemma clopen_eq_of_subset_of_haarProb_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {A B : Set G} (hsub : A ⊆ B) (hA_closed : IsClosed A) (hB_open : IsOpen B)
    (hmeas : TauCeti.haarProb G A = TauCeti.haarProb G B) :
    A = B := by
  refine Subset.antisymm hsub ?_
  have hdiff_open : IsOpen (B \ A) := hB_open.sdiff hA_closed
  have hdiff_zero : TauCeti.haarProb G (B \ A) = 0 := by
    rw [measure_sdiff hsub hA_closed.nullMeasurableSet (measure_ne_top _ A), hmeas, tsub_self]
  have hempty : B \ A = ∅ := by
    by_contra hne
    exact (hdiff_open.measure_pos (TauCeti.haarProb G) (nonempty_iff_ne_empty.mpr hne)).ne'
      hdiff_zero
  exact sdiff_eq_empty.mp hempty

/-- Abstract compact-group nonnegative Heyde functional equation theorem: on a compact Hausdorff
Abelian group $G$ where squaring $g \mapsto g^2$ is surjective and
$\beta : G \simeq_{\mathrm{top}}^* G$ satisfies that $g \mapsto g \cdot \beta(g)$ and
$g \mapsto g \cdot \beta(g)^{-1}$ are bijective, any continuous $[0, 1]$-valued functions
$f_1, f_2 : G \to \mathbb{R}$ with $f_j(1) = 1$, $f_1(g^{-1}) = f_1(g)$, $\{1\}$-level sets closed
under multiplication, and
$f_1(u v)\,f_2(u \cdot \beta(v)) = f_1(u v^{-1})\,f_2(u \cdot \beta(v)^{-1})$ satisfy $f_1 = f_2$,
take only the values $0$ and $1$, and have $\{1\}$-level set $E$ satisfying
$\beta(E) = (I \pm \beta)(E) = E$. -/
theorem eq_and_zero_or_one_of_compact_heyde {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (hsq_surj : Surjective (fun g : G ↦ g ^ 2)) (β : G ≃ₜ* G)
    (hI_mul : Bijective (fun g : G ↦ g * β g))
    (hI_div : Bijective (fun g : G ↦ g * (β g)⁻¹))
    {f₁ f₂ : G → ℝ} (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    (hf₁1 : f₁ 1 = 1) (hf₂1 : f₂ 1 = 1)
    (hf₁_bdd : ∀ g, 0 ≤ f₁ g ∧ f₁ g ≤ 1) (hf₂_bdd : ∀ g, 0 ≤ f₂ g ∧ f₂ g ≤ 1)
    (hf₁_inv : ∀ g, f₁ g⁻¹ = f₁ g)
    (hf₁_mul_one : ∀ a b, f₁ a = 1 → f₁ b = 1 → f₁ (a * b) = 1)
    (hf₂_mul_one : ∀ a b, f₂ a = 1 → f₂ b = 1 → f₂ (a * b) = 1)
    (heq : ∀ u v : G, f₁ (u * v) * f₂ (u * β v) = f₁ (u * v⁻¹) * f₂ (u * (β v)⁻¹)) :
    (∀ g, f₁ g = f₂ g) ∧ (∀ g, f₁ g = 0 ∨ f₁ g = 1) ∧
      β '' {g | f₁ g = 1 ∧ f₂ g = 1} = {g | f₁ g = 1 ∧ f₂ g = 1} ∧
      (fun g ↦ g * β g) '' {g | f₁ g = 1 ∧ f₂ g = 1} = {g | f₁ g = 1 ∧ f₂ g = 1} ∧
      (fun g ↦ g * (β g)⁻¹) '' {g | f₁ g = 1 ∧ f₂ g = 1} = {g | f₁ g = 1 ∧ f₂ g = 1} := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ := TauCeti.haarProb G
  let φPlus : G →* G :=
    { toFun := fun g ↦ g * β g
      map_one' := by simp
      map_mul' := fun a b ↦ by simp only [map_mul]; ac_rfl }
  let φMinus : G →* G :=
    { toFun := fun g ↦ g * (β g)⁻¹
      map_one' := by simp
      map_mul' := fun a b ↦ by simp only [map_mul, mul_inv_rev]; ac_rfl }
  let ψSq : G →* G :=
    { toFun := fun g ↦ g ^ 2
      map_one' := one_pow 2
      map_mul' := fun a b ↦ mul_pow a b 2 }
  let ψSqβ : G →* G := ψSq.comp β.toMonoidHom
  have hmp_plus : MeasurePreserving φPlus μ μ :=
    measurePreserving_haarProb_of_surjective (continuous_id.mul β.continuous) hI_mul.2
  have hmp_minus : MeasurePreserving φMinus μ μ :=
    measurePreserving_haarProb_of_surjective (continuous_id.mul β.continuous.inv) hI_div.2
  have hmp_sq : MeasurePreserving ψSq μ μ :=
    measurePreserving_haarProb_of_surjective (continuous_pow 2) hsq_surj
  have hmp_sqβ : MeasurePreserving ψSqβ μ μ :=
    measurePreserving_haarProb_of_surjective ((continuous_pow 2).comp β.continuous)
      (hsq_surj.comp β.surjective)
  have hmp_β : MeasurePreserving β.toMonoidHom μ μ :=
    measurePreserving_haarProb_of_surjective β.continuous β.surjective
  have heq4 : ∀ g : G, f₁ (φMinus g) = f₁ (φPlus g) * f₂ (ψSqβ g) := fun g ↦ by
    have h := heq (β g) g⁻¹
    have h1 : β g * g⁻¹ = (φMinus g)⁻¹ := by change β g * g⁻¹ = (g * (β g)⁻¹)⁻¹; group
    have h2 : β g * β g⁻¹ = 1 := by rw [map_inv, mul_inv_cancel]
    have h3 : β g * (g⁻¹)⁻¹ = φPlus g := by change β g * (g⁻¹)⁻¹ = g * β g; rw [inv_inv, mul_comm]
    have h4 : β g * (β g⁻¹)⁻¹ = ψSqβ g := by
      change β g * (β g⁻¹)⁻¹ = (β g) ^ 2; rw [map_inv, inv_inv, sq]
    rw [h1, hf₁_inv, h2, hf₂1, mul_one, h3, h4] at h
    exact h
  have heq5 : ∀ g : G, f₂ (φMinus g) = f₁ (ψSq g) * f₂ (φPlus g) := fun g ↦ by
    have h := heq g g⁻¹
    have h1 : g * g⁻¹ = 1 := mul_inv_cancel g
    have h2 : g * β g⁻¹ = φMinus g := by rw [map_inv]; rfl
    have h3 : g * (g⁻¹)⁻¹ = ψSq g := by change g * (g⁻¹)⁻¹ = g ^ 2; rw [inv_inv, sq]
    have h4 : g * (β g⁻¹)⁻¹ = φPlus g := by change g * (β g⁻¹)⁻¹ = g * β g; rw [map_inv, inv_inv]
    rw [h1, hf₁1, one_mul, h2, h3, h4] at h
    exact h
  have hint_f1 : Integrable f₁ μ :=
    hf₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f₁)
  have hint_f2 : Integrable f₂ μ :=
    hf₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f₂)
  have hprod1 : ∀ g : G, f₁ (φPlus g) * (1 - f₂ (ψSqβ g)) = 0 := by
    refine eq_zero_of_continuous_nonneg_integral_haarProb_eq_zero
      ((hf₁_cont.comp (continuous_id.mul β.continuous)).mul
        (continuous_const.sub (hf₂_cont.comp ((continuous_pow 2).comp β.continuous))))
      (fun g ↦ mul_nonneg (hf₁_bdd _).1 (sub_nonneg.mpr (hf₂_bdd _).2)) ?_
    have hexp : (fun g : G ↦ f₁ (φPlus g) * (1 - f₂ (ψSqβ g))) =
        fun g : G ↦ f₁ (φPlus g) - f₁ (φMinus g) := funext fun g ↦ by rw [heq4 g]; ring
    have hint1_plus : ∫ g, f₁ (φPlus g) ∂μ = ∫ g, f₁ g ∂μ := by
      have hm := integral_map hmp_plus.measurable.aemeasurable
        (hmp_plus.map_eq.symm ▸ hint_f1.aestronglyMeasurable)
      exact hm.symm.trans (congrArg (fun ν ↦ ∫ g, f₁ g ∂ν) hmp_plus.map_eq)
    have hint1_minus : ∫ g, f₁ (φMinus g) ∂μ = ∫ g, f₁ g ∂μ := by
      have hm := integral_map hmp_minus.measurable.aemeasurable
        (hmp_minus.map_eq.symm ▸ hint_f1.aestronglyMeasurable)
      exact hm.symm.trans (congrArg (fun ν ↦ ∫ g, f₁ g ∂ν) hmp_minus.map_eq)
    rw [hexp, integral_sub (f := fun g ↦ f₁ (φPlus g)) (g := fun g ↦ f₁ (φMinus g))
      ((hmp_plus.integrable_comp hint_f1.aestronglyMeasurable).mpr hint_f1)
      ((hmp_minus.integrable_comp hint_f1.aestronglyMeasurable).mpr hint_f1),
      hint1_plus, hint1_minus, sub_self]
  have hprod2 : ∀ g : G, f₂ (φPlus g) * (1 - f₁ (ψSq g)) = 0 := by
    refine eq_zero_of_continuous_nonneg_integral_haarProb_eq_zero
      ((hf₂_cont.comp (continuous_id.mul β.continuous)).mul
        (continuous_const.sub (hf₁_cont.comp (continuous_pow 2))))
      (fun g ↦ mul_nonneg (hf₂_bdd _).1 (sub_nonneg.mpr (hf₁_bdd _).2)) ?_
    have hexp : (fun g : G ↦ f₂ (φPlus g) * (1 - f₁ (ψSq g))) =
        fun g : G ↦ f₂ (φPlus g) - f₂ (φMinus g) := funext fun g ↦ by rw [heq5 g]; ring
    have hint2_plus : ∫ g, f₂ (φPlus g) ∂μ = ∫ g, f₂ g ∂μ := by
      have hm := integral_map hmp_plus.measurable.aemeasurable
        (hmp_plus.map_eq.symm ▸ hint_f2.aestronglyMeasurable)
      exact hm.symm.trans (congrArg (fun ν ↦ ∫ g, f₂ g ∂ν) hmp_plus.map_eq)
    have hint2_minus : ∫ g, f₂ (φMinus g) ∂μ = ∫ g, f₂ g ∂μ := by
      have hm := integral_map hmp_minus.measurable.aemeasurable
        (hmp_minus.map_eq.symm ▸ hint_f2.aestronglyMeasurable)
      exact hm.symm.trans (congrArg (fun ν ↦ ∫ g, f₂ g ∂ν) hmp_minus.map_eq)
    rw [hexp, integral_sub (f := fun g ↦ f₂ (φPlus g)) (g := fun g ↦ f₂ (φMinus g))
      ((hmp_plus.integrable_comp hint_f2.aestronglyMeasurable).mpr hint_f2)
      ((hmp_minus.integrable_comp hint_f2.aestronglyMeasurable).mpr hint_f2),
      hint2_plus, hint2_minus, sub_self]
  have hf₂_pm : ∀ g : G, f₂ (φMinus g) = f₂ (φPlus g) := fun g ↦ by linarith [heq5 g, hprod2 g]
  let U₁ : Set G := {g : G | 0 < f₁ g}
  let U₂ : Set G := {g : G | 0 < f₂ g}
  let E₁ : Set G := {g : G | f₁ g = 1}
  let E₂ : Set G := {g : G | f₂ g = 1}
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const hf₁_cont
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const hf₂_cont
  have hE₁_closed : IsClosed E₁ := isClosed_eq hf₁_cont continuous_const
  have hE₂_closed : IsClosed E₂ := isClosed_eq hf₂_cont continuous_const
  have hE₁_sub_U₁ : E₁ ⊆ U₁ := fun g hg ↦ by change 0 < f₁ g; rw [hg]; exact zero_lt_one
  have hE₂_sub_U₂ : E₂ ⊆ U₂ := fun g hg ↦ by change 0 < f₂ g; rw [hg]; exact zero_lt_one
  have hpre1 : φPlus ⁻¹' U₁ ⊆ ψSqβ ⁻¹' E₂ := fun g hg ↦ by
    change f₂ (ψSqβ g) = 1
    rcases mul_eq_zero.mp (hprod1 g) with h0 | h1
    · exfalso; exact (ne_of_gt hg) h0
    · linarith
  have hpre2 : φPlus ⁻¹' U₂ ⊆ ψSq ⁻¹' E₁ := fun g hg ↦ by
    change f₁ (ψSq g) = 1
    rcases mul_eq_zero.mp (hprod2 g) with h0 | h1
    · exfalso; exact (ne_of_gt hg) h0
    · linarith
  have hμ1 : μ U₁ ≤ μ E₂ := by
    rw [← hmp_plus.measure_preimage hU₁_open.nullMeasurableSet,
      ← hmp_sqβ.measure_preimage hE₂_closed.nullMeasurableSet]
    exact measure_mono hpre1
  have hμ2 : μ U₂ ≤ μ E₁ := by
    rw [← hmp_plus.measure_preimage hU₂_open.nullMeasurableSet,
      ← hmp_sq.measure_preimage hE₁_closed.nullMeasurableSet]
    exact measure_mono hpre2
  have hμE2_U2 : μ E₂ ≤ μ U₂ := measure_mono hE₂_sub_U₂
  have hμE1_U1 : μ E₁ ≤ μ U₁ := measure_mono hE₁_sub_U₁
  have hE₁_eq_U₁ : E₁ = U₁ :=
    clopen_eq_of_subset_of_haarProb_eq hE₁_sub_U₁ hE₁_closed hU₁_open
      (le_antisymm hμE1_U1 (hμ1.trans (hμE2_U2.trans hμ2)))
  have hE₂_eq_U₂ : E₂ = U₂ :=
    clopen_eq_of_subset_of_haarProb_eq hE₂_sub_U₂ hE₂_closed hU₂_open
      (le_antisymm hμE2_U2 (hμ2.trans (hμE1_U1.trans hμ1)))
  have hE₁_open : IsOpen E₁ := hE₁_eq_U₁ ▸ hU₁_open
  have hE₂_open : IsOpen E₂ := hE₂_eq_U₂ ▸ hU₂_open
  have hf₁_01 : ∀ g : G, f₁ g = 0 ∨ f₁ g = 1 := fun g ↦ by
    by_cases hpos : 0 < f₁ g
    · right
      have hgU : g ∈ U₁ := hpos
      exact (Set.ext_iff.mp hE₁_eq_U₁ g).mpr hgU
    · left; linarith [(hf₁_bdd g).1]
  have hf₂_01 : ∀ g : G, f₂ g = 0 ∨ f₂ g = 1 := fun g ↦ by
    by_cases hpos : 0 < f₂ g
    · right
      have hgU : g ∈ U₂ := hpos
      exact (Set.ext_iff.mp hE₂_eq_U₂ g).mpr hgU
    · left; linarith [(hf₂_bdd g).1]
  have hE₁_sq : ψSq ⁻¹' E₁ = E₁ := by
    refine (clopen_eq_of_subset_of_haarProb_eq (fun g hg ↦ ?_) hE₁_closed
      (hE₁_open.preimage (continuous_pow 2))
      (hmp_sq.measure_preimage hE₁_closed.nullMeasurableSet).symm).symm
    change f₁ (g ^ 2) = 1; rw [sq]; exact hf₁_mul_one g g hg hg
  have hE₂_sq : ψSq ⁻¹' E₂ = E₂ := by
    refine (clopen_eq_of_subset_of_haarProb_eq (fun g hg ↦ ?_) hE₂_closed
      (hE₂_open.preimage (continuous_pow 2))
      (hmp_sq.measure_preimage hE₂_closed.nullMeasurableSet).symm).symm
    change f₂ (g ^ 2) = 1; rw [sq]; exact hf₂_mul_one g g hg hg
  have hμE1_eq_E2 : μ E₁ = μ E₂ :=
    le_antisymm (hE₁_eq_U₁ ▸ hμ1) (hE₂_eq_U₂ ▸ hμ2)
  have hphi_E2_eq_E1 : φPlus ⁻¹' E₂ = E₁ := by
    have hsub : φPlus ⁻¹' E₂ ⊆ E₁ := by
      rw [hE₂_eq_U₂, ← hE₁_sq]; exact hpre2
    exact clopen_eq_of_subset_of_haarProb_eq hsub
      (hE₂_closed.preimage (continuous_id.mul β.continuous)) hE₁_open
      ((hmp_plus.measure_preimage hE₂_closed.nullMeasurableSet).trans hμE1_eq_E2.symm)
  have hE1_eq_E2 : E₁ = E₂ := by
    have hsub : E₁ ⊆ E₂ := fun g hg ↦ by
      have hp : φPlus g ∈ E₂ := (Set.ext_iff.mp hphi_E2_eq_E1 g).mpr hg
      have hm : φMinus g ∈ E₂ := by change f₂ (φMinus g) = 1; rw [hf₂_pm g]; exact hp
      have hsq_mem : g ^ 2 ∈ E₂ := by
        have hmul_eq : φPlus g * φMinus g = g ^ 2 := by
          change (g * β g) * (g * (β g)⁻¹) = g ^ 2
          rw [sq]
          calc (g * β g) * (g * (β g)⁻¹) = g * g * (β g * (β g)⁻¹) := by ac_rfl
            _ = g * g := by rw [mul_inv_cancel, mul_one]
        rw [← hmul_eq]; exact hf₂_mul_one _ _ hp hm
      exact (Set.ext_iff.mp hE₂_sq g).mp hsq_mem
    exact clopen_eq_of_subset_of_haarProb_eq hsub hE₁_closed hE₂_open hμE1_eq_E2
  have hf1_eq_f2 : ∀ g : G, f₁ g = f₂ g := fun g ↦ by
    rcases hf₁_01 g with h0 | h1
    · rcases hf₂_01 g with k0 | k1
      · rw [h0, k0]
      · exfalso
        have hgE1 : f₁ g = 1 := (Set.ext_iff.mp hE1_eq_E2 g).mpr k1
        linarith
    · have hgE2 : f₂ g = 1 := (Set.ext_iff.mp hE1_eq_E2 g).mp h1
      rw [h1, hgE2]
  have hE_eq : {g : G | f₁ g = 1 ∧ f₂ g = 1} = E₁ := by
    ext g; simp only [Set.mem_ofPred_eq, E₁, hf1_eq_f2 g, and_self]
  rw [hE_eq]
  have hphi_plus_E1 : φPlus ⁻¹' E₁ = E₁ := hE1_eq_E2 ▸ hphi_E2_eq_E1
  have hphi_minus_E1 : φMinus ⁻¹' E₁ = E₁ := by
    ext g
    change f₁ (φMinus g) = 1 ↔ g ∈ E₁
    rw [hf1_eq_f2 (φMinus g), hf₂_pm g, ← hf1_eq_f2 (φPlus g)]
    exact Set.ext_iff.mp hphi_plus_E1 g
  have hβ_pre_E1 : β ⁻¹' E₁ = E₁ := by
    have hsub : E₁ ⊆ β ⁻¹' E₁ := fun g hg ↦ by
      have hp : φPlus g ∈ E₁ := (Set.ext_iff.mp hphi_plus_E1 g).mpr hg
      have hgi : f₁ g⁻¹ = 1 := (hf₁_inv g).trans hg
      have hprod : g⁻¹ * (g * β g) ∈ E₁ := hf₁_mul_one _ _ hgi hp
      simpa [inv_mul_cancel_left] using hprod
    exact (clopen_eq_of_subset_of_haarProb_eq hsub hE₁_closed (hE₁_open.preimage β.continuous)
      (hmp_β.measure_preimage hE₁_closed.nullMeasurableSet).symm).symm
  refine ⟨hf1_eq_f2, hf₁_01, ?_, ?_, ?_⟩
  · exact (Equiv.image_eq_preimage_symm β.toEquiv E₁).trans <| by
      ext g
      change β.symm g ∈ E₁ ↔ g ∈ E₁
      rw [← Set.ext_iff.mp hβ_pre_E1 (β.symm g), mem_preimage, β.apply_symm_apply]
  · let ePlus := Equiv.ofBijective φPlus hI_mul
    change ePlus '' E₁ = E₁
    rw [Equiv.image_eq_preimage_symm ePlus E₁]
    ext g
    change ePlus.symm g ∈ E₁ ↔ g ∈ E₁
    rw [← Set.ext_iff.mp hphi_plus_E1 (ePlus.symm g), mem_preimage]
    have h_eq : φPlus (ePlus.symm g) = g := ePlus.apply_symm_apply g
    rw [h_eq]
  · let eMinus := Equiv.ofBijective φMinus hI_div
    change eMinus '' E₁ = E₁
    rw [Equiv.image_eq_preimage_symm eMinus E₁]
    ext g
    change eMinus.symm g ∈ E₁ ↔ g ∈ E₁
    rw [← Set.ext_iff.mp hphi_minus_E1 (eMinus.symm g), mem_preimage]
    have h_eq : φMinus (eMinus.symm g) = g := eMinus.apply_symm_apply g
    rw [h_eq]

/-- Abstract finite odd-order nonnegative Heyde functional equation theorem: on a finite
commutative group $G$ containing no elements of order $2$ and an automorphism $\beta : G \simeq^* G$
such that $g \mapsto g \cdot \beta(g)$ is bijective, any $[0, 1]$-valued functions
$f_1, f_2 : G \to \mathbb{R}$ taking the value $1$ at $1$, with $f_1(g^{-1}) = f_1(g)$, invariant
under multiplication by their $\{1\}$-level sets, and satisfying
$f_1(u v)\,f_2(u \cdot \beta(v)) = f_1(u v^{-1})\,f_2(u \cdot \beta(v)^{-1})$ satisfy $f_1 = f_2$,
take only the values $0$ and $1$, and have $\beta$-invariant $\{1\}$-level set. -/
theorem eq_and_zero_or_one_of_finite_odd_heyde {G : Type*} [CommGroup G] [Finite G]
    (h2 : ∀ g : G, g ^ 2 = 1 → g = 1) (β : G ≃* G)
    (hI_mul : Bijective (fun g : G ↦ g * β g))
    {f₁ f₂ : G → ℝ} (hf₁1 : f₁ 1 = 1) (hf₂1 : f₂ 1 = 1)
    (hf₁_bdd : ∀ g, 0 ≤ f₁ g ∧ f₁ g ≤ 1) (hf₂_bdd : ∀ g, 0 ≤ f₂ g ∧ f₂ g ≤ 1)
    (hf₁_inv : ∀ g, f₁ g⁻¹ = f₁ g)
    (hf₁_per : ∀ g w, f₁ w = 1 → f₁ (g * w) = f₁ g)
    (hf₂_per : ∀ g w, f₂ w = 1 → f₂ (g * w) = f₂ g)
    (heq : ∀ u v : G, f₁ (u * v) * f₂ (u * β v) = f₁ (u * v⁻¹) * f₂ (u * (β v)⁻¹)) :
    (∀ g, f₁ g = f₂ g) ∧ (∀ g, f₁ g = 0 ∨ f₁ g = 1) ∧ (∀ g, f₁ (β g) = 1 ↔ f₁ g = 1) := by
  suffices hmain : ∀ (n : ℕ) {G : Type _} [CommGroup G] [Finite G],
      Nat.card G = n →
      (∀ g : G, g ^ 2 = 1 → g = 1) → (β : G ≃* G) →
      Bijective (fun g : G ↦ g * β g) →
      ∀ {f₁ f₂ : G → ℝ}, f₁ 1 = 1 → f₂ 1 = 1 →
      (∀ g, 0 ≤ f₁ g ∧ f₁ g ≤ 1) → (∀ g, 0 ≤ f₂ g ∧ f₂ g ≤ 1) →
      (∀ g, f₁ g⁻¹ = f₁ g) →
      (∀ g w, f₁ w = 1 → f₁ (g * w) = f₁ g) →
      (∀ g w, f₂ w = 1 → f₂ (g * w) = f₂ g) →
      (∀ u v : G, f₁ (u * v) * f₂ (u * β v) = f₁ (u * v⁻¹) * f₂ (u * (β v)⁻¹)) →
      (∀ g, f₁ g = f₂ g) ∧ (∀ g, f₁ g = 0 ∨ f₁ g = 1) ∧ (∀ g, f₁ (β g) = 1 ↔ f₁ g = 1) from
    hmain (Nat.card G) rfl h2 β hI_mul hf₁1 hf₂1 hf₁_bdd hf₂_bdd hf₁_inv hf₁_per hf₂_per heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard h2 β hI_mul f₁ f₂ hf₁1 hf₂1 hf₁_bdd hf₂_bdd hf₁_inv hf₁_per
      hf₂_per heq
    let K : Subgroup G :=
      { carrier := {v : G | β v = v}
        one_mem' := map_one β
        mul_mem' := fun {a b} ha hb ↦ by change β (a * b) = a * b; rw [map_mul, ha, hb]
        inv_mem' := fun {a} ha ↦ by change β a⁻¹ = a⁻¹; rw [map_inv, ha] }
    by_cases hK : ∃ v₀ : G, v₀ ∈ K ∧ v₀ ≠ 1
    · obtain ⟨v₀, hv₀K, hv₀1⟩ := hK
      have hK_sq_bij : Bijective (fun k : K ↦ (⟨k.1 ^ 2, K.pow_mem k.2 2⟩ : K)) := by
        refine Finite.injective_iff_bijective.mp fun a b hab ↦ Subtype.ext ?_
        have hab' : a.1 ^ 2 = b.1 ^ 2 := congrArg Subtype.val hab
        exact mul_inv_eq_one.mp (h2 (a.1 * b.1⁻¹) (by rw [mul_pow, inv_pow, hab', mul_inv_cancel]))
      have hfK : ∀ w ∈ K, f₁ w = 1 ∧ f₂ w = 1 := fun w hw ↦ by
        obtain ⟨k, hk⟩ := hK_sq_bij.2 ⟨w, hw⟩
        have hkw : k.1 ^ 2 = w := congrArg Subtype.val hk
        have heval := heq k.1 k.1
        have hβk : β k.1 = k.1 := k.2
        rw [hβk, mul_inv_cancel, ← sq, hkw, hf₁1, hf₂1, one_mul] at heval
        have hb1 := hf₁_bdd w
        have hb2 := hf₂_bdd w
        refine ⟨?_, ?_⟩
        · by_contra hne1
          have hlt1 : f₁ w < 1 := lt_of_le_of_ne hb1.2 hne1
          have hprod_lt : f₁ w * f₂ w < 1 * 1 := by
            calc f₁ w * f₂ w ≤ f₁ w * 1 := mul_le_mul_of_nonneg_left hb2.2 hb1.1
              _ < 1 * 1 := by linarith
          linarith
        · by_contra hne2
          have hlt2 : f₂ w < 1 := lt_of_le_of_ne hb2.2 hne2
          have hprod_lt : f₁ w * f₂ w < 1 * 1 := by
            calc f₁ w * f₂ w ≤ 1 * f₂ w := mul_le_mul_of_nonneg_right hb1.2 hb2.1
              _ < 1 * 1 := by linarith
          linarith
      let F₁ : G ⧸ K → ℝ := fun q ↦ Quotient.liftOn' q f₁ fun a b hab ↦ by
        have hdiff : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
        have h1 : f₁ (a⁻¹ * b) = 1 := (hfK (a⁻¹ * b) hdiff).1
        have heq_b : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
        rw [← hf₁_per a (a⁻¹ * b) h1, heq_b]
      let F₂ : G ⧸ K → ℝ := fun q ↦ Quotient.liftOn' q f₂ fun a b hab ↦ by
        have hdiff : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
        have h1 : f₂ (a⁻¹ * b) = 1 := (hfK (a⁻¹ * b) hdiff).2
        have heq_b : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
        rw [← hf₂_per a (a⁻¹ * b) h1, heq_b]
      have hF₁_mk : ∀ g : G, F₁ (QuotientGroup.mk g) = f₁ g := fun _ ↦ rfl
      have hF₂_mk : ∀ g : G, F₂ (QuotientGroup.mk g) = f₂ g := fun _ ↦ rfl
      have hK_map : K.map β.toMonoidHom = K := by
        refine le_antisymm ?_ ?_
        · rintro _ ⟨k, hk, rfl⟩
          change β (β k) = β k
          exact congrArg β hk
        · intro k hk
          exact ⟨k, hk, hk⟩
      let βQ : (G ⧸ K) ≃* (G ⧸ K) := QuotientGroup.congr K K β hK_map
      have hβQ_mk : ∀ g : G, βQ (QuotientGroup.mk g) = QuotientGroup.mk (β g) := fun _ ↦ rfl
      have hQ_lt : Nat.card (G ⧸ K) < n := by
        rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup K]
        have hQ_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
        have hK_gt : 1 < Nat.card K := by
          have _ : Nontrivial K := ⟨⟨⟨v₀, hv₀K⟩, 1, fun h ↦ hv₀1 (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card
        exact lt_mul_of_one_lt_right hQ_pos hK_gt
      have h2Q : ∀ q : G ⧸ K, q ^ 2 = 1 → q = 1 := fun q hq ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
        have hβ2 : β (g ^ 2) = g ^ 2 := hq
        rw [map_pow] at hβ2
        have hdiff1 : β g * g⁻¹ = 1 :=
          h2 (β g * g⁻¹) (by rw [mul_pow, inv_pow, hβ2, mul_inv_cancel])
        exact (QuotientGroup.eq_one_iff g).mpr (mul_inv_eq_one.mp hdiff1)
      have hIβQ : Bijective (fun q : G ⧸ K ↦ q * βQ q) := by
        refine Finite.surjective_iff_bijective.mp fun q ↦ ?_
        obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨g, hg⟩ := hI_mul.2 z
        refine ⟨QuotientGroup.mk g, ?_⟩
        rw [hβQ_mk, ← QuotientGroup.mk_mul]
        exact congrArg QuotientGroup.mk hg
      have hres := ih (Nat.card (G ⧸ K)) hQ_lt rfl h2Q βQ hIβQ
        (hF₁_mk 1 ▸ hf₁1) (hF₂_mk 1 ▸ hf₂1)
        (fun q ↦ QuotientGroup.induction_on q hf₁_bdd)
        (fun q ↦ QuotientGroup.induction_on q hf₂_bdd)
        (fun q ↦ QuotientGroup.induction_on q hf₁_inv)
        (fun q w ↦ QuotientGroup.induction_on q fun g ↦
          QuotientGroup.induction_on w fun v hv ↦ hf₁_per g v hv)
        (fun q w ↦ QuotientGroup.induction_on q fun g ↦
          QuotientGroup.induction_on w fun v hv ↦ hf₂_per g v hv)
        (fun u v ↦ QuotientGroup.induction_on u fun a ↦
          QuotientGroup.induction_on v fun b ↦ heq a b)
      exact ⟨fun g ↦ hres.1 (QuotientGroup.mk g),
        fun g ↦ hres.2.1 (QuotientGroup.mk g),
        fun g ↦ hres.2.2 (QuotientGroup.mk g)⟩
    · push Not at hK
      have hI_div : Bijective (fun g : G ↦ g * (β g)⁻¹) := by
        refine Finite.injective_iff_bijective.mp fun a b hab ↦ ?_
        have hmem : a * b⁻¹ ∈ K := by
          change β (a * b⁻¹) = a * b⁻¹
          have h1 : β a * (β b)⁻¹ = a * b⁻¹ * ((a * (β a)⁻¹)⁻¹ * (b * (β b)⁻¹)) := by
            rw [mul_inv_rev, inv_inv]
            calc β a * (β b)⁻¹
                = (a * a⁻¹) * (b * b⁻¹) * (β a * (β b)⁻¹) := by
                    rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
              _ = a * b⁻¹ * (β a * a⁻¹ * (b * (β b)⁻¹)) := by ac_rfl
          have h2' : a * b⁻¹ * ((a * (β a)⁻¹)⁻¹ * (b * (β b)⁻¹)) = a * b⁻¹ := by
            rw [hab, inv_mul_cancel, mul_one]
          rw [map_mul, map_inv]
          exact h1.trans h2'
        exact mul_inv_eq_one.mp (hK (a * b⁻¹) hmem)
      let _ : TopologicalSpace G := ⊥
      have _ : DiscreteTopology G := ⟨rfl⟩
      have _ : IsTopologicalGroup G := {}
      have _ : CompactSpace G := Finite.compactSpace
      have hsq_surj : Surjective (fun g : G ↦ g ^ 2) := by
        refine (Finite.injective_iff_bijective.mp fun a b hab ↦ ?_).2
        exact mul_inv_eq_one.mp (h2 (a * b⁻¹) (by rw [mul_pow, inv_pow, hab, mul_inv_cancel]))
      let βTop : G ≃ₜ* G :=
        { β with
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology }
      obtain ⟨h12, h01, hβE, _, _⟩ := eq_and_zero_or_one_of_compact_heyde hsq_surj βTop
        hI_mul hI_div continuous_of_discreteTopology continuous_of_discreteTopology hf₁1 hf₂1
        hf₁_bdd hf₂_bdd hf₁_inv
        (fun a b ha hb ↦ (hf₁_per a b hb).trans ha)
        (fun a b ha hb ↦ (hf₂_per a b hb).trans ha) heq
      refine ⟨h12, h01, fun g ↦ ?_⟩
      constructor
      · intro hβg
        have hmem : βTop g ∈ {x : G | f₁ x = 1 ∧ f₂ x = 1} := ⟨hβg, (h12 (β g)).symm.trans hβg⟩
        rw [← hβE] at hmem
        obtain ⟨x, ⟨hx1, _⟩, hx_eq⟩ := hmem
        exact β.injective hx_eq ▸ hx1
      · intro hg
        have hmem : βTop g ∈ βTop '' {x : G | f₁ x = 1 ∧ f₂ x = 1} :=
          ⟨g, ⟨hg, (h12 g).symm.trans hg⟩, rfl⟩
        rw [hβE] at hmem
        exact hmem.1

/-- Lift an additive group automorphism of a discrete Abelian group to a topological group
automorphism. -/
def discreteContinuousAddEquiv {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] (α : X ≃+ X) : X ≃ₜ+ X where
  toAddEquiv := α
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp]
lemma discreteContinuousAddEquiv_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] (α : X ≃+ X) (x : X) :
    discreteContinuousAddEquiv α x = α x := rfl

private def mulEquivOfAdjoint {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (α : X ≃ₜ+ X) :
    PontryaginDual (Multiplicative X) ≃ₜ* PontryaginDual (Multiplicative X) where
  toFun χ := Additive.toMul (adjointAut α (Additive.ofMul χ))
  invFun χ := Additive.toMul ((adjointAut α).symm (Additive.ofMul χ))
  left_inv χ := ContinuousAddEquiv.symm_apply_apply (adjointAut α) χ
  right_inv χ := ContinuousAddEquiv.apply_symm_apply (adjointAut α) χ
  map_mul' χ₁ χ₂ := by rw [ofMul_mul, map_add, toMul_add]
  continuous_toFun := continuous_toMul.comp ((adjointAut α).continuous.comp continuous_ofMul)
  continuous_invFun := continuous_toMul.comp ((adjointAut α).symm.continuous.comp continuous_ofMul)

private lemma mulEquivOfAdjoint_id_add_bijective {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [DiscreteTopology X] (α : X ≃+ X)
    (hI : Bijective (fun x : X ↦ x + α x)) :
    Bijective (fun χ : PontryaginDual (Multiplicative X) ↦
      χ * mulEquivOfAdjoint (discreteContinuousAddEquiv α) χ) := by
  let αTop := discreteContinuousAddEquiv α
  let γTop := discreteContinuousAddEquiv
    (AddEquiv.ofBijective (AddMonoidHom.id X + α.toAddMonoidHom) hI)
  have hfun : (fun χ : PontryaginDual (Multiplicative X) ↦ χ * mulEquivOfAdjoint αTop χ) =
      mulEquivOfAdjoint γTop := funext fun χ ↦ by
    refine PontryaginDual.ext fun m ↦ ?_
    rw [PontryaginDual.mul_apply]
    change charPair m.toAdd (Additive.ofMul χ) *
        charPair m.toAdd (adjointAut αTop (Additive.ofMul χ)) =
      charPair m.toAdd (adjointAut γTop (Additive.ofMul χ))
    rw [charPair_adjointAut, charPair_adjointAut, ← charPair_add_left]
    rfl
  rw [hfun]
  exact (mulEquivOfAdjoint γTop).bijective

private lemma mulEquivOfAdjoint_id_sub_bijective {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [DiscreteTopology X] (α : X ≃+ X)
    (hI : Bijective (fun x : X ↦ x - α x)) :
    Bijective (fun χ : PontryaginDual (Multiplicative X) ↦
      χ * (mulEquivOfAdjoint (discreteContinuousAddEquiv α) χ)⁻¹) := by
  let αTop := discreteContinuousAddEquiv α
  let γTop := discreteContinuousAddEquiv
    (AddEquiv.ofBijective (AddMonoidHom.id X - α.toAddMonoidHom) hI)
  have hfun : (fun χ : PontryaginDual (Multiplicative X) ↦
      χ * (mulEquivOfAdjoint αTop χ)⁻¹) = mulEquivOfAdjoint γTop := funext fun χ ↦ by
    refine PontryaginDual.ext fun m ↦ ?_
    rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply]
    change charPair m.toAdd (Additive.ofMul χ) *
        (charPair m.toAdd (adjointAut αTop (Additive.ofMul χ)))⁻¹ =
      charPair m.toAdd (adjointAut γTop (Additive.ofMul χ))
    rw [charPair_adjointAut, charPair_adjointAut, ← charPair_neg_left, ← charPair_add_left,
      ← sub_eq_add_neg]
    rfl
  rw [hfun]
  exact (mulEquivOfAdjoint γTop).bijective

private lemma lift_charFun_eq_zero_or_one_image {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] {μ₁ μ₂ : Measure X}
    (hnonneg₁ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun μ₁ y).re ∧ (lcaCharFun μ₁ y).im = 0)
    (hnonneg₂ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun μ₂ y).re ∧ (lcaCharFun μ₂ y).im = 0)
    (h12 : ∀ χ : PontryaginDual (Multiplicative X),
      (lcaCharFun μ₁ (Additive.ofMul χ)).re = (lcaCharFun μ₂ (Additive.ofMul χ)).re)
    (h01 : ∀ χ : PontryaginDual (Multiplicative X),
      (lcaCharFun μ₁ (Additive.ofMul χ)).re = 0 ∨
        (lcaCharFun μ₁ (Additive.ofMul χ)).re = 1) :
    (∀ y : DualGroup X, lcaCharFun μ₁ y = lcaCharFun μ₂ y) ∧
      (∀ y : DualGroup X, lcaCharFun μ₁ y = 0 ∨ lcaCharFun μ₁ y = 1) := by
  have hc1 : ∀ y : DualGroup X, ((lcaCharFun μ₁ y).re : ℂ) = lcaCharFun μ₁ y := fun y ↦
    Complex.ext rfl (hnonneg₁ y).2.symm
  have hc2 : ∀ y : DualGroup X, ((lcaCharFun μ₂ y).re : ℂ) = lcaCharFun μ₂ y := fun y ↦
    Complex.ext rfl (hnonneg₂ y).2.symm
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [← hc1 y, ← hc2 y]; exact congrArg Complex.ofReal (h12 (Additive.toMul y))
  · rcases h01 (Additive.toMul y) with h0 | h1
    · left; rw [← hc1 y]; exact congrArg Complex.ofReal h0
    · right; rw [← hc1 y]; exact congrArg Complex.ofReal h1

private lemma lift_dual_image_eq {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] {μ₁ μ₂ : Measure X}
    (hnonneg₁ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun μ₁ y).re ∧ (lcaCharFun μ₁ y).im = 0)
    (hnonneg₂ : ∀ y : DualGroup X, 0 ≤ (lcaCharFun μ₂ y).re ∧ (lcaCharFun μ₂ y).im = 0)
    (φ : DualGroup X → DualGroup X)
    (φG : PontryaginDual (Multiplicative X) → PontryaginDual (Multiplicative X))
    (hcomm : ∀ χ, Additive.ofMul (φG χ) = φ (Additive.ofMul χ))
    (himg : φG '' {χ | (lcaCharFun μ₁ (Additive.ofMul χ)).re = 1 ∧
        (lcaCharFun μ₂ (Additive.ofMul χ)).re = 1} =
      {χ | (lcaCharFun μ₁ (Additive.ofMul χ)).re = 1 ∧
        (lcaCharFun μ₂ (Additive.ofMul χ)).re = 1}) :
    φ '' {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} =
      {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} := by
  let E : Set (DualGroup X) := {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1}
  let EG : Set (PontryaginDual (Multiplicative X)) :=
    {χ | (lcaCharFun μ₁ (Additive.ofMul χ)).re = 1 ∧ (lcaCharFun μ₂ (Additive.ofMul χ)).re = 1}
  have hEG_eq : EG = Additive.ofMul ⁻¹' E := by
    ext χ
    simp only [EG, E, Set.mem_ofPred_eq, mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Complex.ext h1 (hnonneg₁ _).2, Complex.ext h2 (hnonneg₂ _).2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨congrArg Complex.re h1, congrArg Complex.re h2⟩⟩
  ext y
  have hy : Additive.ofMul (Additive.toMul y) = y := rfl
  calc y ∈ φ '' E ↔ Additive.toMul y ∈ Additive.ofMul ⁻¹' (φ '' E) := Iff.rfl
    _ ↔ Additive.toMul y ∈ φG '' EG := by
        simp only [mem_preimage, mem_image, hEG_eq]
        exact ⟨fun ⟨w, hw, hwy⟩ ↦ ⟨Additive.toMul w, hw, Additive.ofMul.injective (by
          rw [hcomm]; exact hwy)⟩,
          fun ⟨χ, hχ, hχy⟩ ↦ ⟨Additive.ofMul χ, hχ, by rw [← hcomm, hχy, hy]⟩⟩
    _ ↔ Additive.toMul y ∈ EG := by rw [himg]
    _ ↔ y ∈ E := by rw [hEG_eq]; rfl

/-- For probability distributions $\mu_1, \mu_2$ on a finite Abelian group $X$ containing no
elements of order $2$, if $\alpha : X \simeq^+ X$ satisfies $I + \alpha \in \mathrm{Aut}(X)$ and
the characteristic functions $\hat{\mu}_1, \hat{\mu}_2$ are nonnegative and satisfy
$\hat{\mu}_1(u + v)\,\hat{\mu}_2(u + \tilde{\alpha}v) =
\hat{\mu}_1(u - v)\,\hat{\mu}_2(u - \tilde{\alpha}v)$, then $\hat{\mu}_1 = \hat{\mu}_2$, their
values lie in $\{0, 1\}$, and $\tilde{\alpha}(E) = E$ where
$E = \{y \in \widehat{X} : \hat{\mu}_1(y) = 1 \wedge \hat{\mu}_2(y) = 1\}$. -/
theorem charFun_eq_and_zero_or_one_of_finite_no_two_torsion {X : Type*} [AddCommGroup X]
    [Finite X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (h2 : ∀ x : X, 2 • x = 0 → x = 0) (α : X ≃+ X)
    (hIα : Bijective (fun x : X ↦ x + α x)) (μ₁ μ₂ : Measure X)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnonneg₁ : ∀ y, 0 ≤ (lcaCharFun μ₁ y).re ∧ (lcaCharFun μ₁ y).im = 0)
    (hnonneg₂ : ∀ y, 0 ≤ (lcaCharFun μ₂ y).re ∧ (lcaCharFun μ₂ y).im = 0)
    (heq : ∀ u v : DualGroup X,
      lcaCharFun μ₁ (u + v) *
          lcaCharFun μ₂ (u + adjointAut (discreteContinuousAddEquiv α) v) =
        lcaCharFun μ₁ (u - v) *
          lcaCharFun μ₂ (u - adjointAut (discreteContinuousAddEquiv α) v)) :
    (∀ y, lcaCharFun μ₁ y = lcaCharFun μ₂ y) ∧
      (∀ y, lcaCharFun μ₁ y = 0 ∨ lcaCharFun μ₁ y = 1) ∧
      adjointAut (discreteContinuousAddEquiv α) ''
          {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} =
        {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} := by
  have _ : CompactSpace (Multiplicative X) := Finite.compactSpace
  let αTop : X ≃ₜ+ X := discreteContinuousAddEquiv α
  let G := PontryaginDual (Multiplicative X)
  have h2X_surj : Surjective (fun x : X ↦ 2 • x) :=
    (Finite.injective_iff_bijective.mp fun a b hab ↦
      sub_eq_zero.mp (h2 (a - b) (by rw [smul_sub, hab, sub_self]))).2
  have h2G : ∀ χ : G, χ ^ 2 = 1 → χ = 1 := fun χ hχ ↦ by
    ext m
    obtain ⟨x, hx⟩ := h2X_surj (Multiplicative.toAdd m)
    have hx' : 2 • x = Multiplicative.toAdd m := hx
    have hxx : Multiplicative.ofAdd x * Multiplicative.ofAdd x = m := by
      rw [← ofAdd_add, ← two_smul ℕ x, hx', ofAdd_toAdd]
    have hmul : (χ * χ) (Multiplicative.ofAdd x) = 1 := by
      rw [← sq, hχ, PontryaginDual.one_apply]
    have hval : χ (Multiplicative.ofAdd x * Multiplicative.ofAdd x) = 1 := by
      rw [map_mul]; exact hmul
    rw [← hxx]
    exact congrArg Subtype.val hval
  let β := (mulEquivOfAdjoint αTop).toMulEquiv
  have hIβ : Bijective (fun χ : G ↦ χ * β χ) := mulEquivOfAdjoint_id_add_bijective α hIα
  let f₁ : G → ℝ := fun χ ↦ (lcaCharFun μ₁ (Additive.ofMul χ)).re
  let f₂ : G → ℝ := fun χ ↦ (lcaCharFun μ₂ (Additive.ofMul χ)).re
  have heqG : ∀ u v : G, f₁ (u * v) * f₂ (u * β v) = f₁ (u * v⁻¹) * f₂ (u * (β v)⁻¹) :=
    fun u v ↦ by
      have h := congrArg Complex.re (heq (Additive.ofMul u) (Additive.ofMul v))
      have hre : ∀ a b : DualGroup X,
          (lcaCharFun μ₁ a * lcaCharFun μ₂ b).re =
            (lcaCharFun μ₁ a).re * (lcaCharFun μ₂ b).re := fun a b ↦ by
        rw [Complex.mul_re, (hnonneg₁ a).2, (hnonneg₂ b).2, mul_zero, sub_zero]
      rw [hre, hre] at h
      exact h
  obtain ⟨h12, h01, hβE⟩ := eq_and_zero_or_one_of_finite_odd_heyde h2G β hIβ
    (by change (lcaCharFun μ₁ 0).re = 1; rw [lcaCharFun_zero_of_prob, Complex.one_re])
    (by change (lcaCharFun μ₂ 0).re = 1; rw [lcaCharFun_zero_of_prob, Complex.one_re])
    (fun χ ↦ ⟨(hnonneg₁ _).1, lcaCharFun_re_le_one μ₁ _⟩)
    (fun χ ↦ ⟨(hnonneg₂ _).1, lcaCharFun_re_le_one μ₂ _⟩)
    (fun χ ↦ by
      change (lcaCharFun μ₁ (-Additive.ofMul χ)).re = f₁ χ
      rw [lcaCharFun_neg_right, RCLike.star_def, Complex.conj_re])
    (fun χ ω hω ↦ by
      change (lcaCharFun μ₁ (Additive.ofMul χ + Additive.ofMul ω)).re = f₁ χ
      rw [lcaCharFun_add_eq_of_re_eq_one μ₁ hω])
    (fun χ ω hω ↦ by
      change (lcaCharFun μ₂ (Additive.ofMul χ + Additive.ofMul ω)).re = f₂ χ
      rw [lcaCharFun_add_eq_of_re_eq_one μ₂ hω])
    heqG
  obtain ⟨hchar_eq, hchar_01⟩ := lift_charFun_eq_zero_or_one_image hnonneg₁ hnonneg₂ h12 h01
  refine ⟨hchar_eq, hchar_01, ?_⟩
  have hβE' : β '' {χ | f₁ χ = 1 ∧ f₂ χ = 1} = {χ | f₁ χ = 1 ∧ f₂ χ = 1} := by
    ext χ
    simp only [mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ψ, ⟨hψ1, _⟩, hψ_eq⟩ ↦ ?_, fun ⟨hχ1, _⟩ ↦ ?_⟩
    · subst hψ_eq
      have h1 : f₁ (β ψ) = 1 := (hβE ψ).mpr hψ1
      exact ⟨h1, by dsimp [f₂]; rw [← h12 (β ψ)]; exact h1⟩
    · refine ⟨β.symm χ, ?_, β.apply_symm_apply χ⟩
      have h1 : f₁ (β.symm χ) = 1 := (hβE (β.symm χ)).mp (by rwa [β.apply_symm_apply])
      exact ⟨h1, by dsimp [f₂]; rw [← h12 (β.symm χ)]; exact h1⟩
  exact lift_dual_image_eq hnonneg₁ hnonneg₂ (adjointAut αTop) β (fun _ ↦ rfl) hβE'

/-- For probability distributions $\mu_1, \mu_2$ on a discrete second-countable Abelian group $X$
containing no elements of order $2$, if $\alpha : X \simeq^+ X$ satisfies
$I \pm \alpha \in \mathrm{Aut}(X)$ and the characteristic functions $\hat{\mu}_1, \hat{\mu}_2$
are nonnegative and satisfy $\hat{\mu}_1(u + v)\,\hat{\mu}_2(u + \tilde{\alpha}v) =
\hat{\mu}_1(u - v)\,\hat{\mu}_2(u - \tilde{\alpha}v)$, then $\hat{\mu}_1 = \hat{\mu}_2$, their
values lie in $\{0, 1\}$, and $\tilde{\alpha}(E) = (I \pm \tilde{\alpha})(E) = E$ where
$E = \{y \in \widehat{X} : \hat{\mu}_1(y) = 1 \wedge \hat{\mu}_2(y) = 1\}$. -/
theorem charFun_eq_and_zero_or_one_of_discrete_no_two_torsion {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [DiscreteTopology X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (h2 : ∀ x : X, 2 • x = 0 → x = 0) (α : X ≃+ X)
    (hI_add : Bijective (fun x : X ↦ x + α x)) (hI_sub : Bijective (fun x : X ↦ x - α x))
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hnonneg₁ : ∀ y, 0 ≤ (lcaCharFun μ₁ y).re ∧ (lcaCharFun μ₁ y).im = 0)
    (hnonneg₂ : ∀ y, 0 ≤ (lcaCharFun μ₂ y).re ∧ (lcaCharFun μ₂ y).im = 0)
    (heq : ∀ u v : DualGroup X,
      lcaCharFun μ₁ (u + v) *
          lcaCharFun μ₂ (u + adjointAut (discreteContinuousAddEquiv α) v) =
        lcaCharFun μ₁ (u - v) *
          lcaCharFun μ₂ (u - adjointAut (discreteContinuousAddEquiv α) v)) :
    (∀ y, lcaCharFun μ₁ y = lcaCharFun μ₂ y) ∧
      (∀ y, lcaCharFun μ₁ y = 0 ∨ lcaCharFun μ₁ y = 1) ∧
      adjointAut (discreteContinuousAddEquiv α) ''
          {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} =
        {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} ∧
      (fun y ↦ y + adjointAut (discreteContinuousAddEquiv α) y) ''
          {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} =
        {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} ∧
      (fun y ↦ y - adjointAut (discreteContinuousAddEquiv α) y) ''
          {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} =
        {y | lcaCharFun μ₁ y = 1 ∧ lcaCharFun μ₂ y = 1} := by
  let αTop : X ≃ₜ+ X := discreteContinuousAddEquiv α
  let G := PontryaginDual (Multiplicative X)
  let β : G ≃ₜ* G := mulEquivOfAdjoint αTop
  have hsq_surj : Surjective (fun χ : G ↦ χ ^ 2) := by
    let sqHom : G →* G :=
      { toFun := fun χ ↦ χ ^ 2
        map_one' := one_pow 2
        map_mul' := fun a b ↦ mul_pow a b 2 }
    have hclosed : IsClosed (sqHom.range : Set G) :=
      (isCompact_range (continuous_pow 2)).isClosed
    intro χ₀
    refine (PontryaginDual.forall_apply_eq_one_iff_mem_of_isClosed hclosed χ₀).mp fun Ψ hΨ ↦ ?_
    obtain ⟨m, hm⟩ :=
      PontryaginDual.surjective_bidualEvalHom_of_discreteTopology (Multiplicative X) Ψ
    have hm_zero : m = 1 := by
      have hsq_m : ∀ χ : G,
          PontryaginDual.bidualEvalHom (Multiplicative X) (m ^ 2) χ =
            PontryaginDual.bidualEvalHom (Multiplicative X) 1 χ := fun χ ↦ by
        have h1 : Ψ (χ ^ 2) = 1 := hΨ (χ ^ 2) ⟨χ, rfl⟩
        rw [← hm, PontryaginDual.bidualEvalHom_apply, sq, PontryaginDual.mul_apply,
          ← map_mul, ← sq] at h1
        rw [PontryaginDual.bidualEvalHom_apply, PontryaginDual.bidualEvalHom_apply, map_one]
        exact h1
      have hm2 : m ^ 2 = 1 :=
        PontryaginDual.injective_bidualEvalHom_of_discreteTopology (Multiplicative X)
          (PontryaginDual.ext hsq_m)
      have hx2 : 2 • Multiplicative.toAdd m = 0 := by
        have hm2' : m * m = 1 := by rwa [← sq]
        have hadd : m.toAdd + m.toAdd = 0 := by
          simpa [toAdd_mul] using congrArg Multiplicative.toAdd hm2'
        rwa [two_smul]
      exact Multiplicative.toAdd.injective (h2 _ hx2)
    rw [← hm, hm_zero, map_one, PontryaginDual.one_apply]
  let f₁ : G → ℝ := fun χ ↦ (lcaCharFun μ₁ (Additive.ofMul χ)).re
  let f₂ : G → ℝ := fun χ ↦ (lcaCharFun μ₂ (Additive.ofMul χ)).re
  have heqG : ∀ u v : G, f₁ (u * v) * f₂ (u * β v) = f₁ (u * v⁻¹) * f₂ (u * (β v)⁻¹) :=
    fun u v ↦ by
      have h := congrArg Complex.re (heq (Additive.ofMul u) (Additive.ofMul v))
      have hre : ∀ a b : DualGroup X,
          (lcaCharFun μ₁ a * lcaCharFun μ₂ b).re =
            (lcaCharFun μ₁ a).re * (lcaCharFun μ₂ b).re := fun a b ↦ by
        rw [Complex.mul_re, (hnonneg₁ a).2, (hnonneg₂ b).2, mul_zero, sub_zero]
      rw [hre, hre] at h
      exact h
  obtain ⟨h12, h01, hβE, hpE, hmE⟩ := eq_and_zero_or_one_of_compact_heyde hsq_surj β
    (mulEquivOfAdjoint_id_add_bijective α hI_add) (mulEquivOfAdjoint_id_sub_bijective α hI_sub)
    (Complex.continuous_re.comp ((continuous_lcaCharFun μ₁).comp continuous_ofMul))
    (Complex.continuous_re.comp ((continuous_lcaCharFun μ₂).comp continuous_ofMul))
    (by change (lcaCharFun μ₁ 0).re = 1; rw [lcaCharFun_zero_of_prob, Complex.one_re])
    (by change (lcaCharFun μ₂ 0).re = 1; rw [lcaCharFun_zero_of_prob, Complex.one_re])
    (fun χ ↦ ⟨(hnonneg₁ _).1, lcaCharFun_re_le_one μ₁ _⟩)
    (fun χ ↦ ⟨(hnonneg₂ _).1, lcaCharFun_re_le_one μ₂ _⟩)
    (fun χ ↦ by
      change (lcaCharFun μ₁ (-Additive.ofMul χ)).re = f₁ χ
      rw [lcaCharFun_neg_right, RCLike.star_def, Complex.conj_re])
    (fun a b ha hb ↦ by
      change (lcaCharFun μ₁ (Additive.ofMul a + Additive.ofMul b)).re = 1
      rw [lcaCharFun_add_eq_of_re_eq_one μ₁ hb]; exact ha)
    (fun a b ha hb ↦ by
      change (lcaCharFun μ₂ (Additive.ofMul a + Additive.ofMul b)).re = 1
      rw [lcaCharFun_add_eq_of_re_eq_one μ₂ hb]; exact ha)
    heqG
  obtain ⟨hchar_eq, hchar_01⟩ := lift_charFun_eq_zero_or_one_image hnonneg₁ hnonneg₂ h12 h01
  refine ⟨hchar_eq, hchar_01,
    lift_dual_image_eq hnonneg₁ hnonneg₂ (adjointAut αTop) β (fun _ ↦ rfl) hβE,
    lift_dual_image_eq hnonneg₁ hnonneg₂ (fun y ↦ y + adjointAut αTop y)
      (fun χ ↦ χ * β χ) (fun _ ↦ rfl) hpE,
    lift_dual_image_eq hnonneg₁ hnonneg₂ (fun y ↦ y - adjointAut αTop y)
      (fun χ ↦ χ * (β χ)⁻¹) (fun χ ↦ by simp [β, mulEquivOfAdjoint, sub_eq_add_neg]) hmE⟩

end CompactAndFiniteHeyde

end Papers.arxiv_2304_00417
