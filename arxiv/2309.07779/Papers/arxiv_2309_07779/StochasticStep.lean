module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07779.CovAndRisk
public import Papers.arxiv_2309_07779.OnlineAlgorithm
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Spectral.CompactPositiveScale
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Probabilistic Decoupling, $L^2$ Bounds, Mean Recursion, and One-Step Error Estimate

This module establishes the probabilistic foundations needed for Theorem 1 and
Sections 4.1–4.3 of `arXiv:2309.07779v5` (*Convergence analysis of online algorithms for
vector-valued kernel regression*, Michael Griebel & Peter Oswald):

1. **Prefix-sample independence and product-law decoupling**: any Borel measurable function `X` of
   the first `m` samples `samples 0, ..., samples (m - 1)` is independent of `samples m`
   (`IndepFun`), and `P`-expectations of joint functions `φ (X ω₀, samples m ω₀)` decouple into
   iterated integrals `∫ ω₀, ∫ z, φ (X ω₀, z) ∂μ ∂P`.
2. **$L^2(P)$ integrability of online iterates and errors**: inductive proof of
   `MemLp (onlineSeq ... m) 2 P` and `MemLp (onlineErr ... m) 2 P` for `(m : ℕ∞) ≤ N + 1`.
3. **Mean trajectory recursion**: `P[u^{(m+1)}] = α_m (I - μ_m P_ρ) P[u^{(m)}] + α_m μ_m g`
   for Section 4.3.
4. **Master one-step expected squared-error estimate**: proof of and its
   spectral-cutoff expansion (`\label{OnlineEst2}` step) for any step `m ≤ N` and `v : V`.

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 714–840 and line 1005.

## Formalization notes

None for the one-step conditional expectation bounds and mean recursion in this module.
-/

public section

namespace Papers.arxiv_2309_07779

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace

section Helpers

private lemma integral_comp_fst_eq {Ω Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (Ω × Y)} {f : Ω → E}
    (hf : AEStronglyMeasurable f μ.fst) :
    ∫ z : Ω × Y, f z.1 ∂μ = ∫ ω : Ω, f ω ∂μ.fst := by
  change ∫ z : Ω × Y, f (Prod.fst z) ∂μ = ∫ ω : Ω, f ω ∂(μ.map Prod.fst)
  exact (integral_map measurable_fst.aemeasurable hf).symm

private lemma isNonneg_bound_of_prob_measure {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hbdd : IsBoundedFeature R Λ) {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ] :
    0 ≤ Λ := by
  rcases isEmpty_or_nonempty Ω with hΩ | hne
  · exfalso
    have : IsEmpty (Ω × Y) := ⟨fun z ↦ hΩ.false z.1⟩
    exact IsProbabilityMeasure.ne_zero (μ := μ) (Measure.eq_zero_of_isEmpty μ)
  · obtain ⟨ω₀⟩ := hne
    exact (sq_nonneg ‖R ω₀‖).trans (norm_feature_sq_le hbdd ω₀)

private lemma le_of_add_one_le_add_one_enat {a : ℕ} {N : ℕ∞} (h : (a : ℕ∞) + 1 ≤ N + 1) :
    (a : ℕ∞) ≤ N := by
  cases N with
  | top => exact le_top
  | coe n =>
    norm_cast at h ⊢
    omega

/-- Cauchy–Schwarz / Jensen bound `P[‖X‖] ≤ √(P[‖X‖^2])` on a probability space. -/
theorem integral_norm_le_sqrt_integral_sq {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : Ω₀ → E} (hX : MemLp X 2 P) :
    ∫ ω₀, ‖X ω₀‖ ∂P ≤ Real.sqrt (∫ ω₀, ‖X ω₀‖ ^ 2 ∂P) := by
  have h1 : Integrable (fun ω₀ ↦ ‖X ω₀‖) P := (hX.integrable one_le_two).norm
  have h2 : Integrable (fun ω₀ ↦ ‖X ω₀‖ ^ 2) P := hX.norm.integrable_sq
  set c : ℝ := ∫ ω₀, ‖X ω₀‖ ∂P
  have hc0 : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  have hsq_nn : 0 ≤ ∫ ω₀, (‖X ω₀‖ - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ ω₀, (‖X ω₀‖ - c) ^ 2 = ‖X ω₀‖ ^ 2 - 2 * c * ‖X ω₀‖ + c ^ 2 := fun _ ↦ by ring
  have hint1 : Integrable (fun ω₀ ↦ ‖X ω₀‖ ^ 2 - 2 * c * ‖X ω₀‖) P := h2.sub (h1.const_mul (2 * c))
  have hint2 : Integrable (fun _ : Ω₀ ↦ c ^ 2) P := integrable_const _
  have hsub : ∫ ω₀, (‖X ω₀‖ ^ 2 - 2 * c * ‖X ω₀‖) ∂P =
      ∫ ω₀, ‖X ω₀‖ ^ 2 ∂P - ∫ ω₀, 2 * c * ‖X ω₀‖ ∂P := integral_sub h2 (h1.const_mul (2 * c))
  have hadd : ∫ ω₀, (‖X ω₀‖ ^ 2 - 2 * c * ‖X ω₀‖ + c ^ 2) ∂P =
      (∫ ω₀, (‖X ω₀‖ ^ 2 - 2 * c * ‖X ω₀‖) ∂P) + ∫ _ : Ω₀, c ^ 2 ∂P :=
    integral_add hint1 hint2
  simp_rw [hexp] at hsq_nn
  rw [hadd, hsub, integral_const_mul, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul] at hsq_nn
  have hcsq : c ^ 2 ≤ ∫ ω₀, ‖X ω₀‖ ^ 2 ∂P := by linarith
  exact Real.le_sqrt_of_sq_le hcsq

end Helpers

section Decoupling

theorem iIndepFun_subtype_of_iIndepFun {Ω₀ α : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace α] {P : Measure Ω₀} {N : ℕ∞} {samples : ℕ → Ω₀ → α}
    (hs : iIndepFun samples P) :
    iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P :=
  hs.precomp Subtype.val_injective

theorem indepFun_prefix_sample {Ω₀ α E : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace α] [MeasurableSpace E] {P : Measure Ω₀} {N : ℕ∞}
    {samples : ℕ → Ω₀ → α}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    {m : ℕ} (hmN : (m : ℕ∞) ≤ N)
    {F : (Fin m → α) → E} (hF : Measurable F) :
    IndepFun (fun ω₀ ↦ F (fun i : Fin m ↦ samples i.1 ω₀)) (samples m) P := by
  classical
  let ι := {k : ℕ // (k : ℕ∞) ≤ N}
  let toIdx : Fin m → ι := fun i ↦
    ⟨i.1, le_trans (ENat.natCast_le_natCast.mpr i.2.le) hmN⟩
  let S : Finset ι := Finset.univ.image toIdx
  let mIdx : ι := ⟨m, hmN⟩
  let T : Finset ι := {mIdx}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have hlt : i.1 < m := i.2
    have heq : i.1 = m := congrArg Subtype.val hi
    omega
  have hind := hs_indep.indepFun_finset S T hST (fun k ↦ hs_meas k.1 k.2)
  let g₁ : (S → α) → E := fun a ↦
    F (fun i : Fin m ↦ a ⟨toIdx i, Finset.mem_image_of_mem toIdx (Finset.mem_univ i)⟩)
  let g₂ : (T → α) → α := fun b ↦ b ⟨mIdx, Finset.mem_singleton_self mIdx⟩
  have hg₁ : Measurable g₁ :=
    hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  have hg₂ : Measurable g₂ := measurable_pi_apply _
  exact hind.comp hg₁ hg₂

private lemma integrable_map_norm_sq {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω₀}
    {X : Ω₀ → E} (hX_meas : Measurable X) (hX_mem : MemLp X 2 P) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) (P.map X) := by
  have hsm : StronglyMeasurable (fun x : E ↦ ‖x‖ ^ 2) := (continuous_norm.pow 2).stronglyMeasurable
  exact (integrable_map_measure hsm.aestronglyMeasurable hX_meas.aemeasurable).mpr
    hX_mem.norm.integrable_sq

theorem integrable_prod_of_bound {E₁ E₂ Ω Y : Type*}
    [NormedAddCommGroup E₁] [MeasurableSpace E₁]
    [NormedAddCommGroup E₂]
    [MeasurableSpace Ω] [NormedAddCommGroup Y] [MeasurableSpace Y]
    {ν₁ : Measure E₁} [IsFiniteMeasure ν₁]
    {ν₂ : Measure (Ω × Y)} [IsFiniteMeasure ν₂]
    (hnorm1 : Integrable (fun x : E₁ ↦ ‖x‖ ^ 2) ν₁)
    (hnorm2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) ν₂)
    {φ : E₁ × (Ω × Y) → E₂} (hφ : StronglyMeasurable φ)
    (A B C : ℝ) (hbound : ∀ x z, ‖φ (x, z)‖ ≤ A * ‖x‖ ^ 2 + B * ‖z.2‖ ^ 2 + C) :
    Integrable φ (ν₁.prod ν₂) := by
  refine Integrable.mono'
    (((hnorm1.const_mul A).comp_fst ν₂).add
      (((hnorm2.const_mul B).comp_snd ν₁).add (integrable_const C)))
    hφ.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have hle := hbound p.1 p.2
  have hnn : 0 ≤ A * ‖p.1‖ ^ 2 + B * ‖p.2.2‖ ^ 2 + C := (norm_nonneg _).trans hle
  simp only [Pi.add_apply]
  linarith

theorem decouple_prefix_sample {Ω₀ Ω Y E₁ E₂ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    {m : ℕ} (hmN : (m : ℕ∞) ≤ N)
    {X : Ω₀ → E₁} (hX_meas : Measurable X)
    {F : (Fin m → Ω × Y) → E₁} (hF : Measurable F)
    (hX_eq : ∀ ω₀, X ω₀ = F (fun i : Fin m ↦ samples i.1 ω₀))
    {φ : E₁ × (Ω × Y) → E₂} (hφ_sm : StronglyMeasurable φ)
    (hφ_int : Integrable φ ((P.map X).prod μ)) :
    Integrable (fun ω₀ ↦ φ (X ω₀, samples m ω₀)) P ∧
      Integrable (fun ω₀ ↦ ∫ z : Ω × Y, φ (X ω₀, z) ∂μ) P ∧
      ∫ ω₀, φ (X ω₀, samples m ω₀) ∂P = ∫ ω₀, (∫ z : Ω × Y, φ (X ω₀, z) ∂μ) ∂P := by
  have hind : IndepFun X (samples m) P := by
    have hX_fun : X = fun ω₀ ↦ F (fun i : Fin m ↦ samples i.1 ω₀) := funext hX_eq
    rw [hX_fun]
    exact indepFun_prefix_sample hs_meas hs_indep hmN hF
  have hX_law : HasLaw X (P.map X) P := hasLaw_map hX_meas.aemeasurable
  have hprod_law : HasLaw (fun ω₀ ↦ (X ω₀, samples m ω₀)) ((P.map X).prod μ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX_law (hs_law m hmN)).mp hind
  have h1 : Integrable (fun ω₀ ↦ φ (X ω₀, samples m ω₀)) P := hprod_law.integrable_comp hφ_int
  have hinner_sm : StronglyMeasurable (fun x : E₁ ↦ ∫ z : Ω × Y, φ (x, z) ∂μ) :=
    hφ_sm.integral_prod_right'
  have hinner_int : Integrable (fun x : E₁ ↦ ∫ z : Ω × Y, φ (x, z) ∂μ) (P.map X) :=
    hφ_int.integral_prod_left
  have h2 : Integrable (fun ω₀ ↦ ∫ z : Ω × Y, φ (X ω₀, z) ∂μ) P :=
    hX_law.integrable_comp hinner_int
  have heq : ∫ ω₀, φ (X ω₀, samples m ω₀) ∂P =
      ∫ ω₀, (∫ z : Ω × Y, φ (X ω₀, z) ∂μ) ∂P := by
    calc ∫ ω₀, φ (X ω₀, samples m ω₀) ∂P
        = ∫ p : E₁ × (Ω × Y), φ p ∂((P.map X).prod μ) :=
          hprod_law.integral_comp hφ_sm.aestronglyMeasurable
      _ = ∫ x : E₁, (∫ z : Ω × Y, φ (x, z) ∂μ) ∂(P.map X) := integral_prod φ hφ_int
      _ = ∫ ω₀, (∫ z : Ω × Y, φ (X ω₀, z) ∂μ) ∂P :=
          (hX_law.integral_comp hinner_sm.aestronglyMeasurable).symm
  exact ⟨h1, h2, heq⟩

end Decoupling

section L2Iterates

variable {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
  [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Ω₀]

theorem measurable_onlineSeq_le {R : Ω → Y →L[ℝ] V}
    (hmeas : IsWeaklyMeasurableFeature R) (α μ_step : ℕ → ℝ) (u₀ : V)
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    Measurable (fun ω₀ ↦ onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m) := by
  obtain ⟨F, hFm, hFeq⟩ := onlineSeq_factors_fin hmeas α μ_step u₀ m
  have heq : (fun ω₀ ↦ onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m) =
      F ∘ (fun ω₀ (i : Fin m) ↦ samples i.1 ω₀) := by
    funext ω₀
    exact hFeq (fun k ↦ samples k ω₀)
  rw [heq]
  refine hFm.comp (Measurable.of_eval fun i ↦ hs_meas i.1 ?_)
  have him : (i.1 + 1 : ℕ) ≤ m := i.2
  have him' : ((i.1 : ℕ∞) + 1) ≤ (m : ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_le_natCast.mpr him
  exact le_of_add_one_le_add_one_enat (him'.trans hm)

theorem measurable_onlineErr_le {R : Ω → Y →L[ℝ] V}
    (hmeas : IsWeaklyMeasurableFeature R) (α μ_step : ℕ → ℝ) (u₀ u : V)
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    Measurable (fun ω₀ ↦ onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) m) := by
  have heq : (fun ω₀ ↦ onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) m) =
      fun ω₀ ↦ u - onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m := by
    funext ω₀; exact onlineErr_def _ _ _ _ _ _ _
  rw [heq]
  exact measurable_const.sub (measurable_onlineSeq_le hmeas α μ_step u₀ hs_meas hm)

theorem memLp_onlineSeq {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (α μ_step : ℕ → ℝ) (u₀ : V) :
    ∀ m : ℕ, (m : ℕ∞) ≤ N + 1 →
      MemLp (fun ω₀ ↦ onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m) 2 P
  | 0, _ => by
      have heq : (fun ω₀ ↦ onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) 0) = fun _ ↦ u₀ := by
        funext ω₀; exact onlineSeq_zero _ _ _ _ _
      rw [heq]
      exact memLp_const u₀
  | m + 1, hm1 => by
      have hmN : (m : ℕ∞) ≤ N := by
        have h' : (m : ℕ∞) + 1 ≤ N + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hm1
        exact le_of_add_one_le_add_one_enat h'
      have hm : (m : ℕ∞) ≤ N + 1 := le_trans hmN (le_add_right le_rfl)
      have hv := memLp_onlineSeq hmeas hbdd hy2 hs_meas hs_law α μ_step u₀ m hm
      have hΛ : 0 ≤ Λ := isNonneg_bound_of_prob_measure hbdd (μ := μ)
      have hzm := hs_meas m hmN
      have hzl := hs_law m hmN
      have hz2_sm : AEStronglyMeasurable (fun ω₀ ↦ (samples m ω₀).2) P :=
        (continuous_id.stronglyMeasurable.comp_measurable
          (measurable_snd.comp hzm)).aestronglyMeasurable
      have hz2_sq : Integrable (fun ω₀ ↦ ‖(samples m ω₀).2‖ ^ 2) P := hzl.integrable_comp hy2
      have hz2 : MemLp (fun ω₀ ↦ (samples m ω₀).2) 2 P :=
        (memLp_two_iff_integrable_sq_norm hz2_sm).mpr hz2_sq
      set A₁ : ℝ := |α m| * (1 + |μ_step m| * Λ)
      set A₂ : ℝ := |α m| * |μ_step m| * √Λ
      let g : Ω₀ → ℝ := fun ω₀ ↦
        A₁ • ‖onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m‖ + A₂ • ‖(samples m ω₀).2‖
      have hg : MemLp g 2 P := (hv.norm.const_smul A₁).add (hz2.norm.const_smul A₂)
      have hsm_next : AEStronglyMeasurable
          (fun ω₀ ↦ onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) (m + 1)) P :=
        (continuous_id.stronglyMeasurable.comp_measurable
          (measurable_onlineSeq_le hmeas α μ_step u₀ hs_meas hm1)).aestronglyMeasurable
      refine MemLp.mono' hg hsm_next (ae_of_all P fun ω₀ ↦ ?_)
      rw [onlineSeq_succ, onlineStep_def]
      set v := onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m
      set z := samples m ω₀
      have hres : ‖R z.1 (z.2 - (R z.1).adjoint v)‖ ≤ √Λ * (‖z.2‖ + √Λ * ‖v‖) := by
        have h1 : ‖R z.1 (z.2 - (R z.1).adjoint v)‖ ≤ ‖R z.1‖ * ‖z.2 - (R z.1).adjoint v‖ :=
          (R z.1).le_opNorm _
        have h2 : ‖z.2 - (R z.1).adjoint v‖ ≤ ‖z.2‖ + ‖(R z.1).adjoint v‖ := norm_sub_le _ _
        have h3 : ‖(R z.1).adjoint v‖ ≤ √Λ * ‖v‖ :=
          ((R z.1).adjoint.le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (norm_featureAdjoint_le hbdd z.1) (norm_nonneg v))
        calc ‖R z.1 (z.2 - (R z.1).adjoint v)‖
            ≤ ‖R z.1‖ * (‖z.2‖ + √Λ * ‖v‖) :=
              h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (norm_nonneg _))
          _ ≤ √Λ * (‖z.2‖ + √Λ * ‖v‖) :=
              mul_le_mul_of_nonneg_right (norm_feature_le hbdd z.1) (by positivity)
      calc ‖α m • (v + μ_step m • R z.1 (z.2 - (R z.1).adjoint v))‖
          = |α m| * ‖v + μ_step m • R z.1 (z.2 - (R z.1).adjoint v)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |α m| * (‖v‖ + |μ_step m| * ‖R z.1 (z.2 - (R z.1).adjoint v)‖) := by
            gcongr
            exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ |α m| * (‖v‖ + |μ_step m| * (√Λ * (‖z.2‖ + √Λ * ‖v‖))) := by
            gcongr
        _ = g ω₀ := by
            simp only [g, A₁, A₂, smul_eq_mul]
            have hsq : √Λ * √Λ = Λ := Real.mul_self_sqrt hΛ
            calc |α m| * (‖v‖ + |μ_step m| * (√Λ * (‖z.2‖ + √Λ * ‖v‖)))
                = |α m| * (‖v‖ + |μ_step m| * (√Λ * √Λ) * ‖v‖ +
                    |μ_step m| * √Λ * ‖z.2‖) := by ring
              _ = |α m| * (1 + |μ_step m| * Λ) * ‖v‖ +
                    |α m| * |μ_step m| * √Λ * ‖z.2‖ := by rw [hsq]; ring

theorem memLp_onlineErr {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (α μ_step : ℕ → ℝ) (u₀ u : V) {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    MemLp (fun ω₀ ↦ onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) m) 2 P := by
  have heq : (fun ω₀ ↦ onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) m) =
      fun ω₀ ↦ u - onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m := by
    funext ω₀; exact onlineErr_def _ _ _ _ _ _ _
  rw [heq]
  exact (memLp_const u).sub (memLp_onlineSeq hmeas hbdd hy2 hs_meas hs_law α μ_step u₀ m hm)

end L2Iterates

section MeanAndOneStep

variable {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
  [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Ω₀]

/-- Mean trajectory recursion `E[u^{(m+1)}] = α_m (I - μ_m P_ρ) E[u^{(m)}] + α_m μ_m g`
(`CA_LearningPaper_Revision_Accepted_final.tex` line 1005). -/
theorem integral_onlineSeq_succ {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    (α μ_step : ℕ → ℝ) (u₀ : V) {m : ℕ} (hmN : (m : ℕ∞) ≤ N) :
    ∫ ω₀, onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) (m + 1) ∂P =
      (α m) • ((1 - (μ_step m) • covOp R μ.fst hmeas hbdd)
        (∫ ω₀, onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m ∂P)) +
        (α m * μ_step m) • meanFeatureOutput R μ := by
  have hΛ : 0 ≤ Λ := isNonneg_bound_of_prob_measure hbdd (μ := μ)
  have hm : (m : ℕ∞) ≤ N + 1 := le_trans hmN (le_add_right le_rfl)
  let X : Ω₀ → V := fun ω₀ ↦ onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) m
  have hX_meas : Measurable X := measurable_onlineSeq_le hmeas α μ_step u₀ hs_meas hm
  have hX_mem : MemLp X 2 P :=
    memLp_onlineSeq hmeas hbdd hy2 hs_meas hs_law α μ_step u₀ m hm
  have hX_int : Integrable X P := hX_mem.integrable one_le_two
  obtain ⟨F, hFm, hFeq⟩ := onlineSeq_factors_fin hmeas α μ_step u₀ m
  have hX_eq : ∀ ω₀, X ω₀ = F (fun i : Fin m ↦ samples i.1 ω₀) :=
    fun ω₀ ↦ hFeq (fun k ↦ samples k ω₀)
  let φ : V × (Ω × Y) → V := fun p ↦ onlineStep R (α m) (μ_step m) p.2 p.1
  have hφ_sm : StronglyMeasurable φ := by
    let swap : V × (Ω × Y) → (Ω × Y) × V := fun p ↦ (p.2, p.1)
    have hswap : Measurable swap := measurable_snd.prodMk measurable_fst
    exact (stronglyMeasurable_onlineStep hmeas (α m) (μ_step m)).comp_measurable hswap
  have hφ_int : Integrable φ ((P.map X).prod μ) := by
    have hnorm1 : Integrable (fun x : V ↦ ‖x‖ ^ 2) (P.map X) :=
      integrable_map_norm_sq hX_meas hX_mem
    let A : ℝ := |α m| * (1 + |μ_step m| * Λ)
    let B : ℝ := |α m| * |μ_step m| * √Λ
    refine integrable_prod_of_bound hnorm1 hy2 hφ_sm A B (A + B) fun x z ↦ ?_
    have h1 : ‖R z.1 (z.2 - (R z.1).adjoint x)‖ ≤ √Λ * (‖z.2‖ + √Λ * ‖x‖) := by
      have ha : ‖R z.1 (z.2 - (R z.1).adjoint x)‖ ≤ ‖R z.1‖ * ‖z.2 - (R z.1).adjoint x‖ :=
        (R z.1).le_opNorm _
      have hb : ‖z.2 - (R z.1).adjoint x‖ ≤ ‖z.2‖ + ‖(R z.1).adjoint x‖ := norm_sub_le _ _
      have hc : ‖(R z.1).adjoint x‖ ≤ √Λ * ‖x‖ :=
        ((R z.1).adjoint.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_featureAdjoint_le hbdd z.1) (norm_nonneg x))
      calc ‖R z.1 (z.2 - (R z.1).adjoint x)‖
          ≤ ‖R z.1‖ * (‖z.2‖ + √Λ * ‖x‖) :=
            ha.trans (mul_le_mul_of_nonneg_left (hb.trans (by linarith)) (norm_nonneg _))
        _ ≤ √Λ * (‖z.2‖ + √Λ * ‖x‖) :=
            mul_le_mul_of_nonneg_right (norm_feature_le hbdd z.1) (by positivity)
    have h2 : ‖φ (x, z)‖ ≤ A * ‖x‖ + B * ‖z.2‖ := by
      dsimp only [φ]
      rw [onlineStep_def]
      calc ‖α m • (x + μ_step m • R z.1 (z.2 - (R z.1).adjoint x))‖
          = |α m| * ‖x + μ_step m • R z.1 (z.2 - (R z.1).adjoint x)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |α m| * (‖x‖ + |μ_step m| * ‖R z.1 (z.2 - (R z.1).adjoint x)‖) := by
            gcongr; exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ |α m| * (‖x‖ + |μ_step m| * (√Λ * (‖z.2‖ + √Λ * ‖x‖))) := by gcongr
        _ = A * ‖x‖ + B * ‖z.2‖ := by
            have hsq : √Λ * √Λ = Λ := Real.mul_self_sqrt hΛ
            dsimp only [A, B]
            calc |α m| * (‖x‖ + |μ_step m| * (√Λ * (‖z.2‖ + √Λ * ‖x‖)))
                = |α m| * (‖x‖ + |μ_step m| * (√Λ * √Λ) * ‖x‖ +
                    |μ_step m| * √Λ * ‖z.2‖) := by ring
              _ = |α m| * (1 + |μ_step m| * Λ) * ‖x‖ +
                    |α m| * |μ_step m| * √Λ * ‖z.2‖ := by rw [hsq]; ring
    have hAx : ‖x‖ ≤ ‖x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have hBz : ‖z.2‖ ≤ ‖z.2‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖z.2‖ - 1)]
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    calc ‖φ (x, z)‖ ≤ A * ‖x‖ + B * ‖z.2‖ := h2
      _ ≤ A * (‖x‖ ^ 2 + 1) + B * (‖z.2‖ ^ 2 + 1) := by gcongr
      _ = A * ‖x‖ ^ 2 + B * ‖z.2‖ ^ 2 + (A + B) := by ring
  have ⟨_, _, hdec⟩ :=
    decouple_prefix_sample hs_meas hs_law hs_indep hmN hX_meas hFm hX_eq hφ_sm hφ_int
  have hnext : (fun ω₀ ↦ onlineSeq R α μ_step u₀ (fun k ↦ samples k ω₀) (m + 1)) =
      fun ω₀ ↦ φ (X ω₀, samples m ω₀) := by
    funext ω₀; exact onlineSeq_succ _ _ _ _ _ _
  let T : V →L[ℝ] V := (α m) • (1 - (μ_step m) • covOp R μ.fst hmeas hbdd)
  have hinner_eq : ∀ x : V,
      ∫ z : Ω × Y, φ (x, z) ∂μ = T x + (α m * μ_step m) • meanFeatureOutput R μ := by
    intro x
    have hpt : (fun z : Ω × Y ↦ φ (x, z)) =
        fun z : Ω × Y ↦
          ((α m) • x - (α m * μ_step m) • pointCovOp R z.1 x) +
            (α m * μ_step m) • R z.1 z.2 := by
      funext z
      dsimp only [φ]
      rw [onlineStep_def, map_sub, pointCovOp_apply]
      simp only [smul_add, smul_sub, smul_smul]
      abel
    have h1 : Integrable (fun _ : Ω × Y ↦ (α m) • x) μ := integrable_const _
    have h2 : Integrable (fun z : Ω × Y ↦ (α m * μ_step m) • pointCovOp R z.1 x) μ :=
      ((integrable_pointCovOp_apply hmeas hbdd μ.fst x).comp_measurable measurable_fst).smul _
    have h12 : Integrable (fun z : Ω × Y ↦ (α m) • x - (α m * μ_step m) • pointCovOp R z.1 x) μ :=
      by simpa only [Pi.sub_def] using h1.sub h2
    have h3 : Integrable (fun z : Ω × Y ↦ (α m * μ_step m) • R z.1 z.2) μ :=
      (integrable_feature_pair hmeas hbdd hy2).smul _
    rw [hpt, integral_add h12 h3, integral_sub h1 h2, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, integral_smul, integral_smul,
      integral_comp_fst_eq (integrable_pointCovOp_apply hmeas hbdd μ.fst x).aestronglyMeasurable,
      ← covOp_apply R μ.fst hmeas hbdd x, ← meanFeatureOutput_def]
    simp only [T, smul_apply, sub_apply, one_apply_eq_self, smul_sub, smul_smul]
  rw [hnext, hdec]
  simp_rw [hinner_eq]
  rw [integral_add (T.integrable_comp hX_int) (integrable_const _),
    T.integral_comp_comm hX_int, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]
  rfl

/-- Master one-step expected squared-error estimate (`\label{OnlineEst1}` + `\label{OnlineEst2}`
parameterized by `v : V`, corresponding to `h = P_ρ^{1/2} v`). -/
theorem expected_onlineErr_sq_succ_le {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    (α μ_step : ℕ → ℝ) (u₀ : V) {m : ℕ} (hmN : (m : ℕ∞) ≤ N)
    (hα0 : 0 ≤ α m) (hα1 : α m ≤ 1)
    (hμ_pos : 0 < μ_step m) (hμΛ : 2 * Λ * μ_step m ≤ 1) (v : V) :
    ∫ ω₀, ‖onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) (m + 1)‖ ^ 2 ∂P ≤
      (α m) ^ 2 *
        (∫ ω₀, ‖onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P +
          2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
        2 * (α m) * (1 - α m) * ‖u - (covOp R μ.fst hmeas hbdd).posSqrt v‖ *
          Real.sqrt (∫ ω₀, ‖onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P) +
        (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) := by
  have hΛ : 0 ≤ Λ := isNonneg_bound_of_prob_measure hbdd (μ := μ)
  have hm : (m : ℕ∞) ≤ N + 1 := le_trans hmN (le_add_right le_rfl)
  let e : Ω₀ → V := fun ω₀ ↦ onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) m
  have he_meas : Measurable e := measurable_onlineErr_le hmeas α μ_step u₀ u hs_meas hm
  have he_mem : MemLp e 2 P :=
    memLp_onlineErr hmeas hbdd hy2 hs_meas hs_law α μ_step u₀ u hm
  obtain ⟨F, hFm, hFeq⟩ := onlineSeq_factors_fin hmeas α μ_step u₀ m
  let F_err : (Fin m → Ω × Y) → V := fun a ↦ u - F a
  have hF_err_meas : Measurable F_err := measurable_const.sub hFm
  have he_eq : ∀ ω₀, e ω₀ = F_err (fun i : Fin m ↦ samples i.1 ω₀) := fun ω₀ ↦ by
    dsimp only [e, F_err]
    rw [onlineErr_def, hFeq (fun k ↦ samples k ω₀)]
  let φ : V × (Ω × Y) → ℝ := fun p ↦
    ‖noiselessStepErr R (α m) (μ_step m) u p.2.1 p.1 -
      (α m * μ_step m) • R p.2.1 (regResidual R u p.2)‖ ^ 2
  have hφ_sm : StronglyMeasurable φ := by
    have hsm_pc : StronglyMeasurable (fun p : V × (Ω × Y) ↦ pointCovOp R p.2.1 p.1) :=
      (stronglyMeasurable_pointCovOp_uncurry hmeas).comp_measurable
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
    have hsm_u : StronglyMeasurable (fun p : V × (Ω × Y) ↦ p.1) :=
      continuous_id.stronglyMeasurable.comp_measurable measurable_fst
    have hsm_nb : StronglyMeasurable (fun p : V × (Ω × Y) ↦
        noiselessStepErr R (α m) (μ_step m) u p.2.1 p.1) := by
      have heq : (fun p : V × (Ω × Y) ↦ noiselessStepErr R (α m) (μ_step m) u p.2.1 p.1) =
          fun p : V × (Ω × Y) ↦
            (α m) • (p.1 - (μ_step m) • pointCovOp R p.2.1 p.1) + (1 - α m) • u := by
        funext p; exact noiselessStepErr_def _ _ _ _ _ _
      rw [heq]
      exact ((hsm_u.sub (hsm_pc.const_smul _)).const_smul _).add stronglyMeasurable_const
    have hm_res : Measurable (fun p : V × (Ω × Y) ↦ (p.2.1, regResidual R u p.2)) := by
      have hm_y : Measurable (fun p : V × (Ω × Y) ↦ p.2.2) := measurable_snd.comp measurable_snd
      have hm_adj : Measurable (fun p : V × (Ω × Y) ↦ (R p.2.1).adjoint u) :=
        (measurable_evalFeature hmeas u).comp (measurable_fst.comp measurable_snd)
      have heq : (fun p : V × (Ω × Y) ↦ (p.2.1, regResidual R u p.2)) =
          fun p : V × (Ω × Y) ↦ (p.2.1, p.2.2 - (R p.2.1).adjoint u) := by
        funext p; rw [regResidual_apply]
      rw [heq]
      exact (measurable_fst.comp measurable_snd).prodMk (hm_y.sub hm_adj)
    have hsm_noise : StronglyMeasurable (fun p : V × (Ω × Y) ↦
        R p.2.1 (regResidual R u p.2)) :=
      (stronglyMeasurable_feature_uncurry hmeas).comp_measurable hm_res
    exact ((hsm_nb.sub (hsm_noise.const_smul _)).norm.pow 2)
  have hφ_int : Integrable φ ((P.map e).prod μ) := by
    have hnorm1 : Integrable (fun x : V ↦ ‖x‖ ^ 2) (P.map e) :=
      integrable_map_norm_sq he_meas he_mem
    let c₁ : ℝ := 2 * (α m) ^ 2 * (1 + μ_step m * Λ) ^ 2
    let c₂ : ℝ := 4 * (α m * μ_step m) ^ 2 * Λ
    let c₀ : ℝ := 2 * (1 - α m) ^ 2 * ‖u‖ ^ 2 + 4 * (α m * μ_step m) ^ 2 * Λ ^ 2 * ‖u‖ ^ 2
    refine integrable_prod_of_bound hnorm1 hy2 hφ_sm (2 * c₁) c₂ (c₀ + 2 * (1 - α m) ^ 2 * ‖u‖ ^ 2)
      fun x z ↦ ?_
    have hnb : ‖noiselessStepErr R (α m) (μ_step m) u z.1 x‖ ≤
        |α m| * (1 + μ_step m * Λ) * ‖x‖ + |1 - α m| * ‖u‖ := by
      rw [noiselessStepErr_def]
      have hpc : ‖pointCovOp R z.1 x‖ ≤ Λ * ‖x‖ :=
        ((pointCovOp R z.1).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_pointCovOp_le hbdd z.1) (norm_nonneg x))
      calc ‖α m • (x - μ_step m • pointCovOp R z.1 x) + (1 - α m) • u‖
          ≤ ‖α m • (x - μ_step m • pointCovOp R z.1 x)‖ + ‖(1 - α m) • u‖ := norm_add_le _ _
        _ = |α m| * ‖x - μ_step m • pointCovOp R z.1 x‖ + |1 - α m| * ‖u‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |α m| * (‖x‖ + μ_step m * ‖pointCovOp R z.1 x‖) + |1 - α m| * ‖u‖ := by
            gcongr
            exact (norm_sub_le _ _).trans (by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ_pos])
        _ ≤ |α m| * (‖x‖ + μ_step m * (Λ * ‖x‖)) + |1 - α m| * ‖u‖ := by gcongr
        _ = |α m| * (1 + μ_step m * Λ) * ‖x‖ + |1 - α m| * ‖u‖ := by ring
    have hns : ‖R z.1 (regResidual R u z)‖ ≤ √Λ * (‖z.2‖ + √Λ * ‖u‖) := by
      have ha : ‖R z.1 (regResidual R u z)‖ ≤ ‖R z.1‖ * ‖regResidual R u z‖ := (R z.1).le_opNorm _
      have hb : ‖regResidual R u z‖ ≤ ‖z.2‖ + ‖(R z.1).adjoint u‖ := by
        rw [regResidual_apply]; exact norm_sub_le _ _
      have hc : ‖(R z.1).adjoint u‖ ≤ √Λ * ‖u‖ :=
        ((R z.1).adjoint.le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (norm_featureAdjoint_le hbdd z.1) (norm_nonneg u))
      calc ‖R z.1 (regResidual R u z)‖
          ≤ ‖R z.1‖ * (‖z.2‖ + √Λ * ‖u‖) :=
            ha.trans (mul_le_mul_of_nonneg_left (hb.trans (by linarith)) (norm_nonneg _))
        _ ≤ √Λ * (‖z.2‖ + √Λ * ‖u‖) :=
            mul_le_mul_of_nonneg_right (norm_feature_le hbdd z.1) (by positivity)
    have htri : ‖noiselessStepErr R (α m) (μ_step m) u z.1 x -
        (α m * μ_step m) • R z.1 (regResidual R u z)‖ ≤
        ‖noiselessStepErr R (α m) (μ_step m) u z.1 x‖ +
          |α m * μ_step m| * ‖R z.1 (regResidual R u z)‖ := by
      exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    have hsq1 : ‖noiselessStepErr R (α m) (μ_step m) u z.1 x‖ ^ 2 ≤
        2 * (|α m| * (1 + μ_step m * Λ) * ‖x‖) ^ 2 + 2 * (|1 - α m| * ‖u‖) ^ 2 := by
      nlinarith [norm_nonneg (noiselessStepErr R (α m) (μ_step m) u z.1 x),
        sq_nonneg (|α m| * (1 + μ_step m * Λ) * ‖x‖ - |1 - α m| * ‖u‖),
        mul_nonneg (abs_nonneg (α m)) (by positivity : 0 ≤ (1 + μ_step m * Λ) * ‖x‖),
        mul_nonneg (abs_nonneg (1 - α m)) (norm_nonneg u)]
    have hsq2 : (|α m * μ_step m| * ‖R z.1 (regResidual R u z)‖) ^ 2 ≤
        2 * (α m * μ_step m) ^ 2 * Λ * ‖z.2‖ ^ 2 +
          2 * (α m * μ_step m) ^ 2 * Λ ^ 2 * ‖u‖ ^ 2 := by
      have hsq_in : ‖R z.1 (regResidual R u z)‖ ^ 2 ≤
          2 * Λ * ‖z.2‖ ^ 2 + 2 * Λ ^ 2 * ‖u‖ ^ 2 := by
        have h1 : ‖R z.1 (regResidual R u z)‖ ^ 2 ≤ (√Λ * (‖z.2‖ + √Λ * ‖u‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hns 2
        have h2 : (‖z.2‖ + √Λ * ‖u‖) ^ 2 ≤ 2 * ‖z.2‖ ^ 2 + 2 * (√Λ * ‖u‖) ^ 2 := by
          nlinarith [sq_nonneg (‖z.2‖ - √Λ * ‖u‖)]
        calc ‖R z.1 (regResidual R u z)‖ ^ 2
            ≤ (√Λ) ^ 2 * (‖z.2‖ + √Λ * ‖u‖) ^ 2 := by rw [← mul_pow]; exact h1
          _ = Λ * (‖z.2‖ + √Λ * ‖u‖) ^ 2 := by rw [Real.sq_sqrt hΛ]
          _ ≤ Λ * (2 * ‖z.2‖ ^ 2 + 2 * (√Λ * ‖u‖) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 hΛ
          _ = 2 * Λ * ‖z.2‖ ^ 2 + 2 * Λ * ((√Λ) ^ 2 * ‖u‖ ^ 2) := by ring
          _ = 2 * Λ * ‖z.2‖ ^ 2 + 2 * Λ ^ 2 * ‖u‖ ^ 2 := by rw [Real.sq_sqrt hΛ]; ring
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (α m * μ_step m)]
    have hsq_all : φ (x, z) ≤ 2 * ‖noiselessStepErr R (α m) (μ_step m) u z.1 x‖ ^ 2 +
        2 * (|α m * μ_step m| * ‖R z.1 (regResidual R u z)‖) ^ 2 := by
      dsimp only [φ]
      nlinarith [norm_nonneg (noiselessStepErr R (α m) (μ_step m) u z.1 x -
          (α m * μ_step m) • R z.1 (regResidual R u z)),
        norm_nonneg (noiselessStepErr R (α m) (μ_step m) u z.1 x),
        mul_nonneg (abs_nonneg (α m * μ_step m)) (norm_nonneg (R z.1 (regResidual R u z))),
        sq_nonneg (‖noiselessStepErr R (α m) (μ_step m) u z.1 x‖ -
          |α m * μ_step m| * ‖R z.1 (regResidual R u z)‖)]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc φ (x, z)
        ≤ 2 * (2 * (|α m| * (1 + μ_step m * Λ) * ‖x‖) ^ 2 + 2 * (|1 - α m| * ‖u‖) ^ 2) +
            2 * (2 * (α m * μ_step m) ^ 2 * Λ * ‖z.2‖ ^ 2 +
              2 * (α m * μ_step m) ^ 2 * Λ ^ 2 * ‖u‖ ^ 2) := by linarith
      _ = 2 * c₁ * ‖x‖ ^ 2 + c₂ * ‖z.2‖ ^ 2 + (c₀ + 2 * (1 - α m) ^ 2 * ‖u‖ ^ 2) := by
          simp only [c₁, c₂, c₀, mul_pow, sq_abs]
          ring
  have ⟨_, h_outer_int, hdec⟩ :=
    decouple_prefix_sample hs_meas hs_law hs_indep hmN he_meas hF_err_meas he_eq hφ_sm hφ_int
  have hnext_sq : (fun ω₀ ↦ ‖onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) (m + 1)‖ ^ 2) =
      fun ω₀ ↦ φ (e ω₀, samples m ω₀) := by
    funext ω₀
    dsimp only [φ, e]
    rw [onlineErr_succ_eq, regResidual_apply]
  let Pρ : V →L[ℝ] V := covOp R μ.fst hmeas hbdd
  have hPρ_pos : 0 ≤ Pρ := isPositive_covOp R μ.fst hmeas hbdd
  have hPρ_norm : ‖Pρ‖ ≤ Λ := norm_covOp_le R μ.fst hmeas hbdd hΛ
  have hμΛ₁ : μ_step m * ‖Pρ‖ ≤ 1 := by
    calc μ_step m * ‖Pρ‖ ≤ μ_step m * Λ := mul_le_mul_of_nonneg_left hPρ_norm hμ_pos.le
      _ ≤ 2 * (Λ * μ_step m) := by
          nlinarith [mul_nonneg hμ_pos.le hΛ]
      _ ≤ 1 := by linarith
  have h_pt_inner : ∀ x : V,
      ∫ z : Ω × Y, φ (x, z) ∂μ ≤
        (α m) ^ 2 * (‖x‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
          2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
          (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) := by
    intro x
    let φ₁ : Ω × Y → ℝ := fun z ↦ ‖noiselessStepErr R (α m) (μ_step m) u z.1 x‖ ^ 2
    let φ₂ : Ω × Y → ℝ := fun z ↦ -2 * (α m * μ_step m) *
      ⟪R z.1 (regResidual R u z), noiselessStepErr R (α m) (μ_step m) u z.1 x⟫
    let φ₃ : Ω × Y → ℝ := fun z ↦ (α m * μ_step m) ^ 2 * ‖R z.1 (regResidual R u z)‖ ^ 2
    have hsplit : (fun z : Ω × Y ↦ φ (x, z)) = fun z ↦ φ₁ z + φ₂ z + φ₃ z := by
      funext z
      dsimp only [φ, φ₁, φ₂, φ₃]
      rw [norm_sub_smul_sq_eq]
      ring
    have hpc_int : Integrable (fun z : Ω × Y ↦ pointCovOp R z.1 x) μ :=
      (integrable_pointCovOp_apply hmeas hbdd μ.fst x).comp_measurable measurable_fst
    have hpc_sq_int : Integrable (fun z : Ω × Y ↦ ‖pointCovOp R z.1 x‖ ^ 2) μ :=
      (integrable_pointCovOp_norm_sq hmeas hbdd μ.fst x).comp_measurable measurable_fst
    have hpc_inn_int : Integrable (fun z : Ω × Y ↦ ⟪u, pointCovOp R z.1 x⟫) μ :=
      hpc_int.inner_const u |>.congr (ae_of_all μ fun z ↦ real_inner_comm _ _)
    have hpc_x_int : Integrable (fun z : Ω × Y ↦ ⟪x, pointCovOp R z.1 x⟫) μ :=
      hpc_int.inner_const x |>.congr (ae_of_all μ fun z ↦ real_inner_comm _ _)
    have hφ₁_int : Integrable φ₁ μ := by
      have h1 : Integrable (fun _ : Ω × Y ↦ (1 - α m) ^ 2 * ‖u‖ ^ 2) μ := integrable_const _
      have h2 : Integrable (fun z : Ω × Y ↦
          2 * α m * (1 - α m) * ⟪u, x - μ_step m • pointCovOp R z.1 x⟫) μ := by
        have heq : (fun z : Ω × Y ↦ 2 * α m * (1 - α m) * ⟪u, x - μ_step m • pointCovOp R z.1 x⟫) =
            fun z : Ω × Y ↦ 2 * α m * (1 - α m) * ⟪u, x⟫ -
              (2 * α m * (1 - α m) * μ_step m) * ⟪u, pointCovOp R z.1 x⟫ := by
          funext z; rw [inner_sub_right, inner_smul_right]; ring
        rw [heq]
        exact (integrable_const _).sub (hpc_inn_int.const_mul _)
      have h3 : Integrable (fun z : Ω × Y ↦
          (α m) ^ 2 * (‖x‖ ^ 2 - 2 * μ_step m * ⟪x, pointCovOp R z.1 x⟫ +
            (μ_step m) ^ 2 * ‖pointCovOp R z.1 x‖ ^ 2)) μ := by
        exact ((integrable_const _).sub (hpc_x_int.const_mul (2 * μ_step m))).add
          (hpc_sq_int.const_mul ((μ_step m) ^ 2)) |>.const_mul ((α m) ^ 2)
      have heq1 : φ₁ = fun z : Ω × Y ↦
          (1 - α m) ^ 2 * ‖u‖ ^ 2 +
            2 * α m * (1 - α m) * ⟪u, x - μ_step m • pointCovOp R z.1 x⟫ +
            (α m) ^ 2 * (‖x‖ ^ 2 - 2 * μ_step m * ⟪x, pointCovOp R z.1 x⟫ +
              (μ_step m) ^ 2 * ‖pointCovOp R z.1 x‖ ^ 2) := by
        funext z; exact noiselessStepErr_norm_sq_eq _ _ _ _ _ _
      rw [heq1]
      exact (h1.add h2).add h3
    have hφ₃_int : Integrable φ₃ μ :=
      (integrable_feature_regResidual_sq hmeas hbdd hy2 u).const_mul ((α m * μ_step m) ^ 2)
    have hφ₂_int : Integrable φ₂ μ := by
      have heq2 : φ₂ = fun z : Ω × Y ↦
          -2 * (α m * μ_step m) * ⟪R z.1 (regResidual R u z), α m • x + (1 - α m) • u⟫ +
            2 * (α m * μ_step m) ^ 2 * ⟪R z.1 (regResidual R u z), pointCovOp R z.1 x⟫ := by
        funext z
        dsimp only [φ₂]
        have hs : noiselessStepErr R (α m) (μ_step m) u z.1 x =
            (α m • x + (1 - α m) • u) - (α m * μ_step m) • pointCovOp R z.1 x := by
          rw [noiselessStepErr_def, smul_sub, smul_smul]; abel
        rw [hs, inner_sub_right, inner_smul_right]
        ring
      have hint_w : Integrable
          (fun z : Ω × Y ↦ ⟪R z.1 (regResidual R u z), α m • x + (1 - α m) • u⟫) μ := by
        have heq_w : (fun z : Ω × Y ↦ ⟪R z.1 (regResidual R u z), α m • x + (1 - α m) • u⟫) =
            fun z : Ω × Y ↦ ⟪regResidual R u z, (R z.1).adjoint (α m • x + (1 - α m) • u)⟫ := by
          funext z; exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        rw [heq_w]
        exact integrable_inner_regResidual hmeas hbdd hy2 u _
      have hint_p : Integrable
          (fun z : Ω × Y ↦ ⟪R z.1 (regResidual R u z), pointCovOp R z.1 x⟫) μ := by
        have hsm_r : StronglyMeasurable (fun z : Ω × Y ↦ R z.1 (regResidual R u z)) := by
          have hm : Measurable (fun z : Ω × Y ↦ (z.1, regResidual R u z)) := by
            have heq : (fun z : Ω × Y ↦ (z.1, regResidual R u z)) =
                fun z : Ω × Y ↦ (z.1, z.2 - (R z.1).adjoint u) := by
              funext z; rw [regResidual_apply]
            rw [heq]
            exact measurable_fst.prodMk
              (measurable_snd.sub ((measurable_evalFeature hmeas u).comp measurable_fst))
          exact (stronglyMeasurable_feature_uncurry hmeas).comp_measurable hm
        have hsm_p : StronglyMeasurable (fun z : Ω × Y ↦ pointCovOp R z.1 x) :=
          (stronglyMeasurable_pointCovOp_apply hmeas x).comp_measurable measurable_fst
        refine Integrable.mono'
          ((integrable_feature_regResidual_sq hmeas hbdd hy2 u).add hpc_sq_int)
          (hsm_r.inner hsm_p).aestronglyMeasurable (ae_of_all μ fun z ↦ ?_)
        change ‖⟪R z.1 (regResidual R u z), pointCovOp R z.1 x⟫‖ ≤
          ‖R z.1 (regResidual R u z)‖ ^ 2 + ‖pointCovOp R z.1 x‖ ^ 2
        have hcs : ‖⟪R z.1 (regResidual R u z), pointCovOp R z.1 x⟫‖ ≤
            ‖R z.1 (regResidual R u z)‖ * ‖pointCovOp R z.1 x‖ := norm_inner_le_norm _ _
        nlinarith [sq_nonneg (‖R z.1 (regResidual R u z)‖ - ‖pointCovOp R z.1 x‖)]
      rw [heq2]
      exact (hint_w.const_mul _).add (hint_p.const_mul _)
    -- Now estimate `∫ φ₁`, `∫ φ₂`, `∫ φ₃` separately!
    have hI₃ : ∫ z : Ω × Y, φ₃ z ∂μ ≤ Λ * (α m) ^ 2 * (μ_step m) ^ 2 * noiseVar R μ u := by
      dsimp only [φ₃]
      rw [integral_const_mul]
      calc (α m * μ_step m) ^ 2 * ∫ z : Ω × Y, ‖R z.1 (regResidual R u z)‖ ^ 2 ∂μ
          ≤ (α m * μ_step m) ^ 2 * (Λ * noiseVar R μ u) :=
            mul_le_mul_of_nonneg_left (integral_norm_feature_regResidual_sq_le hmeas hbdd hy2 u)
              (sq_nonneg _)
        _ = Λ * (α m) ^ 2 * (μ_step m) ^ 2 * noiseVar R μ u := by ring
    have hI₂ : ∫ z : Ω × Y, φ₂ z ∂μ ≤
        Λ * (α m) ^ 2 * (μ_step m) ^ 2 * (noiseVar R μ u + ⟪Pρ x, x⟫) := by
      let w : V := α m • x + (1 - α m) • u
      let rhs₂ : Ω × Y → ℝ := fun z ↦
        -2 * (α m * μ_step m) * ⟪R z.1 (regResidual R u z), w⟫ +
          (α m * μ_step m) ^ 2 * (‖R z.1 (regResidual R u z)‖ ^ 2 + ‖pointCovOp R z.1 x‖ ^ 2)
      have hint_w : Integrable (fun z : Ω × Y ↦ ⟪R z.1 (regResidual R u z), w⟫) μ := by
        have heq_w : (fun z : Ω × Y ↦ ⟪R z.1 (regResidual R u z), w⟫) =
            fun z : Ω × Y ↦ ⟪regResidual R u z, (R z.1).adjoint w⟫ := by
          funext z; exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        rw [heq_w]
        exact integrable_inner_regResidual hmeas hbdd hy2 u w
      have hrhs₂_int : Integrable rhs₂ μ :=
        (hint_w.const_mul _).add
          (((integrable_feature_regResidual_sq hmeas hbdd hy2 u).add hpc_sq_int).const_mul _)
      have hmono₂ : ∫ z : Ω × Y, φ₂ z ∂μ ≤ ∫ z : Ω × Y, rhs₂ z ∂μ := by
        refine integral_mono hφ₂_int hrhs₂_int fun z ↦ ?_
        exact cross_noise_term_le R (α m) (μ_step m) u x z.1 (R z.1 (regResidual R u z))
      have hrhs₂_eq : ∫ z : Ω × Y, rhs₂ z ∂μ =
          (α m * μ_step m) ^ 2 *
            (∫ z : Ω × Y, ‖R z.1 (regResidual R u z)‖ ^ 2 ∂μ +
              ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ) := by
        have h1 : ∫ z : Ω × Y,
            (-2 * (α m * μ_step m) * ⟪R z.1 (regResidual R u z), w⟫ +
              (α m * μ_step m) ^ 2 *
                (‖R z.1 (regResidual R u z)‖ ^ 2 + ‖pointCovOp R z.1 x‖ ^ 2)) ∂μ =
            ∫ z : Ω × Y, -2 * (α m * μ_step m) * ⟪R z.1 (regResidual R u z), w⟫ ∂μ +
              ∫ z : Ω × Y, (α m * μ_step m) ^ 2 *
                (‖R z.1 (regResidual R u z)‖ ^ 2 + ‖pointCovOp R z.1 x‖ ^ 2) ∂μ :=
          integral_add (hint_w.const_mul _)
            (((integrable_feature_regResidual_sq hmeas hbdd hy2 u).add hpc_sq_int).const_mul _)
        dsimp only [rhs₂]
        rw [h1, integral_const_mul, integral_feature_regResidual_eq_zero hmeas hbdd hy2 hu w,
          mul_zero, zero_add, integral_const_mul,
          integral_add (integrable_feature_regResidual_sq hmeas hbdd hy2 u) hpc_sq_int]
      have hpc_sq_le : ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ ≤ Λ * ⟪Pρ x, x⟫ := by
        rw [integral_comp_fst_eq
          (integrable_pointCovOp_norm_sq hmeas hbdd μ.fst x).aestronglyMeasurable]
        exact integral_norm_pointCovOp_sq_le R μ.fst hmeas hbdd x
      have hr_sq_le := integral_norm_feature_regResidual_sq_le hmeas hbdd hy2 u
      calc ∫ z : Ω × Y, φ₂ z ∂μ
          ≤ ∫ z : Ω × Y, rhs₂ z ∂μ := hmono₂
        _ = (α m * μ_step m) ^ 2 *
              (∫ z : Ω × Y, ‖R z.1 (regResidual R u z)‖ ^ 2 ∂μ +
                ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ) := hrhs₂_eq
        _ ≤ (α m * μ_step m) ^ 2 * (Λ * noiseVar R μ u + Λ * ⟪Pρ x, x⟫) := by
            gcongr
        _ = Λ * (α m) ^ 2 * (μ_step m) ^ 2 * (noiseVar R μ u + ⟪Pρ x, x⟫) := by ring
    have hI₁ : ∫ z : Ω × Y, φ₁ z ∂μ ≤
        (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) +
          2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
          (α m) ^ 2 * (‖x‖ ^ 2 - μ_step m * (1 - Λ * μ_step m) * ⟪Pρ x, x⟫) := by
      have hpt1 : φ₁ = fun z : Ω × Y ↦
          (1 - α m) ^ 2 * ‖u‖ ^ 2 +
            (2 * α m * (1 - α m) * ⟪u, x⟫ -
              2 * α m * (1 - α m) * μ_step m * ⟪u, pointCovOp R z.1 x⟫) +
            ((α m) ^ 2 * ‖x‖ ^ 2 - 2 * (α m) ^ 2 * μ_step m * ⟪x, pointCovOp R z.1 x⟫ +
              (α m) ^ 2 * (μ_step m) ^ 2 * ‖pointCovOp R z.1 x‖ ^ 2) := by
        funext z
        dsimp only [φ₁]
        rw [noiselessStepErr_norm_sq_eq, inner_sub_right, inner_smul_right]
        ring
      have hpc_cov : ∫ z : Ω × Y, pointCovOp R z.1 x ∂μ = Pρ x := by
        rw [integral_comp_fst_eq
            (integrable_pointCovOp_apply hmeas hbdd μ.fst x).aestronglyMeasurable,
          ← covOp_apply]
      have hinn_u : ∫ z : Ω × Y, ⟪u, pointCovOp R z.1 x⟫ ∂μ = ⟪u, Pρ x⟫ := by
        rw [integral_inner hpc_int u, hpc_cov]
      have hinn_x : ∫ z : Ω × Y, ⟪x, pointCovOp R z.1 x⟫ ∂μ = ⟪Pρ x, x⟫ := by
        rw [integral_inner hpc_int x, hpc_cov, real_inner_comm]
      have hintA : Integrable (fun _ : Ω × Y ↦ (1 - α m) ^ 2 * ‖u‖ ^ 2) μ := integrable_const _
      have hintB1 : Integrable (fun _ : Ω × Y ↦ 2 * α m * (1 - α m) * ⟪u, x⟫) μ :=
        integrable_const _
      have hintB2 : Integrable
          (fun z : Ω × Y ↦ 2 * α m * (1 - α m) * μ_step m * ⟪u, pointCovOp R z.1 x⟫) μ :=
        hpc_inn_int.const_mul _
      have hintC1 : Integrable (fun _ : Ω × Y ↦ (α m) ^ 2 * ‖x‖ ^ 2) μ := integrable_const _
      have hintC2 : Integrable
          (fun z : Ω × Y ↦ 2 * (α m) ^ 2 * μ_step m * ⟪x, pointCovOp R z.1 x⟫) μ :=
        hpc_x_int.const_mul _
      have hintC3 : Integrable
          (fun z : Ω × Y ↦ (α m) ^ 2 * (μ_step m) ^ 2 * ‖pointCovOp R z.1 x‖ ^ 2) μ :=
        hpc_sq_int.const_mul _
      have hintB : Integrable (fun z : Ω × Y ↦
          2 * α m * (1 - α m) * ⟪u, x⟫ -
            2 * α m * (1 - α m) * μ_step m * ⟪u, pointCovOp R z.1 x⟫) μ :=
        by simpa only [Pi.sub_def] using hintB1.sub hintB2
      have hintAB : Integrable (fun z : Ω × Y ↦
          (1 - α m) ^ 2 * ‖u‖ ^ 2 +
            (2 * α m * (1 - α m) * ⟪u, x⟫ -
              2 * α m * (1 - α m) * μ_step m * ⟪u, pointCovOp R z.1 x⟫)) μ :=
        by simpa only [Pi.add_def] using hintA.add hintB
      have hintC12 : Integrable (fun z : Ω × Y ↦
          (α m) ^ 2 * ‖x‖ ^ 2 - 2 * (α m) ^ 2 * μ_step m * ⟪x, pointCovOp R z.1 x⟫) μ :=
        by simpa only [Pi.sub_def] using hintC1.sub hintC2
      have hintC : Integrable (fun z : Ω × Y ↦
          (α m) ^ 2 * ‖x‖ ^ 2 - 2 * (α m) ^ 2 * μ_step m * ⟪x, pointCovOp R z.1 x⟫ +
            (α m) ^ 2 * (μ_step m) ^ 2 * ‖pointCovOp R z.1 x‖ ^ 2) μ :=
        by simpa only [Pi.add_def] using hintC12.add hintC3
      have hφ₁_eq : ∫ z : Ω × Y, φ₁ z ∂μ =
          (1 - α m) ^ 2 * ‖u‖ ^ 2 +
            2 * α m * (1 - α m) * ⟪u, (1 - μ_step m • Pρ) x⟫ +
            (α m) ^ 2 * (‖x‖ ^ 2 - 2 * μ_step m * ⟪Pρ x, x⟫ +
              (μ_step m) ^ 2 * ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ) := by
        rw [hpt1, integral_add hintAB hintC, integral_add hintA hintB, integral_sub hintB1 hintB2,
          integral_add hintC12 hintC3, integral_sub hintC1 hintC2,
          integral_const, integral_const, integral_const, integral_const_mul, integral_const_mul,
          integral_const_mul, hinn_u, hinn_x, measureReal_def, measure_univ, ENNReal.toReal_one,
          one_smul]
        simp only [smul_eq_mul, sub_apply, one_apply_eq_self, smul_apply, inner_sub_right,
          inner_smul_right]
        ring
      have hpc_sq_le : ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ ≤ Λ * ⟪Pρ x, x⟫ := by
        rw [integral_comp_fst_eq
          (integrable_pointCovOp_norm_sq hmeas hbdd μ.fst x).aestronglyMeasurable]
        exact integral_norm_pointCovOp_sq_le R μ.fst hmeas hbdd x
      have hstep_quad :
          (1 - α m) ^ 2 * ‖u‖ ^ 2 +
            2 * α m * (1 - α m) * ⟪u, (1 - μ_step m • Pρ) x⟫ +
            (α m) ^ 2 * (‖x‖ ^ 2 - 2 * μ_step m * ⟪Pρ x, x⟫ +
              (μ_step m) ^ 2 * ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ) ≤
          (1 - α m) ^ 2 * ‖u‖ ^ 2 +
            2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
            (1 - α m) ^ 2 * (μ_step m)⁻¹ * ‖v‖ ^ 2 +
            (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫ +
            (α m) ^ 2 * (‖x‖ ^ 2 - μ_step m * (2 - Λ * μ_step m) * ⟪Pρ x, x⟫) := by
        have hμΛ₂ : μ_step m * Λ ≤ 2 := by nlinarith only [hμΛ, hμ_pos, hΛ]
        have hcontr_x : ‖(1 - μ_step m • Pρ) x‖ ≤ ‖x‖ :=
          ContinuousLinearMap.norm_one_sub_smul_le_of_nonneg hPρ_pos
            (inner_covOp_self_le R μ.fst hmeas hbdd hΛ) hμ_pos.le hμΛ₂ x
        have hcontr_v : ‖(1 - μ_step m • Pρ) v‖ ≤ ‖v‖ :=
          ContinuousLinearMap.norm_one_sub_smul_le_of_nonneg hPρ_pos
            (inner_covOp_self_le R μ.fst hmeas hbdd hΛ) hμ_pos.le hμΛ₂ v
        have hcomm : ⟪Pρ.posSqrt v, (1 - μ_step m • Pρ) x⟫ =
            ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫ := by
          have hPρ_sa : Pρ.adjoint = Pρ :=
            (ContinuousLinearMap.nonneg_iff_isPositive.mp hPρ_pos).isSelfAdjoint.adjoint_eq
          have hsqrt_sa : Pρ.posSqrt.adjoint = Pρ.posSqrt :=
            ContinuousLinearMap.adjoint_posSqrt Pρ
          have hsub_sa : (1 - μ_step m • Pρ).adjoint = 1 - μ_step m • Pρ := by
            rw [map_sub, ContinuousLinearMap.adjoint_one, map_smul, hPρ_sa]
          calc ⟪Pρ.posSqrt v, (1 - μ_step m • Pρ) x⟫
              = ⟪v, Pρ.posSqrt.adjoint ((1 - μ_step m • Pρ) x)⟫ :=
                (ContinuousLinearMap.adjoint_inner_right Pρ.posSqrt v _).symm
            _ = ⟪v, Pρ.posSqrt ((1 - μ_step m • Pρ) x)⟫ := by rw [hsqrt_sa]
            _ = ⟪v, (1 - μ_step m • Pρ) (Pρ.posSqrt x)⟫ := by
                congr 1
                simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul]
                have hP3 : Pρ.posSqrt (Pρ x) = Pρ (Pρ.posSqrt x) := by
                  rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hPρ_pos x,
                    ContinuousLinearMap.posSqrt_posSqrt_apply hPρ_pos (Pρ.posSqrt x)]
                rw [hP3]
            _ = ⟪(1 - μ_step m • Pρ).adjoint v, Pρ.posSqrt x⟫ :=
                (ContinuousLinearMap.adjoint_inner_left (1 - μ_step m • Pρ)
                  (Pρ.posSqrt x) v).symm
            _ = ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫ := by rw [hsub_sa]
        have hu_split : ⟪u, (1 - μ_step m • Pρ) x⟫ =
            ⟪u - Pρ.posSqrt v, (1 - μ_step m • Pρ) x⟫ + ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫ := by
          have : u = (u - Pρ.posSqrt v) + Pρ.posSqrt v := by abel
          conv_lhs => rw [this, inner_add_left, hcomm]
        have hterm1 : ⟪u - Pρ.posSqrt v, (1 - μ_step m • Pρ) x⟫ ≤ ‖u - Pρ.posSqrt v‖ * ‖x‖ :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hcontr_x (norm_nonneg _))
        have hterm2_mul :
            2 * α m * (1 - α m) * ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫ ≤
              (1 - α m) ^ 2 * (μ_step m)⁻¹ * ‖v‖ ^ 2 + (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫ := by
          have hnorm_sqrt : ‖Pρ.posSqrt x‖ ^ 2 = ⟪Pρ x, x⟫ := by
            simpa only [RCLike.re_to_real] using
              ContinuousLinearMap.norm_posSqrt_apply_sq hPρ_pos x
          have hcs : ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫ ≤ ‖v‖ * ‖Pρ.posSqrt x‖ :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hcontr_v (norm_nonneg _))
          have hα_nn : 0 ≤ 2 * α m * (1 - α m) := by nlinarith only [hα0, hα1]
          have hmul : 2 * α m * (1 - α m) * ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫ ≤
              2 * α m * (1 - α m) * (‖v‖ * ‖Pρ.posSqrt x‖) :=
            mul_le_mul_of_nonneg_left hcs hα_nn
          have ham_mul : 2 * α m * (1 - α m) * (‖v‖ * ‖Pρ.posSqrt x‖) * μ_step m ≤
              (1 - α m) ^ 2 * ‖v‖ ^ 2 + (α m) ^ 2 * (μ_step m) ^ 2 * ‖Pρ.posSqrt x‖ ^ 2 := by
            have hsq : 0 ≤ ((1 - α m) * ‖v‖ - α m * μ_step m * ‖Pρ.posSqrt x‖) ^ 2 := sq_nonneg _
            linarith only [hsq]
          have ham : 2 * α m * (1 - α m) * (‖v‖ * ‖Pρ.posSqrt x‖) ≤
              (1 - α m) ^ 2 * (μ_step m)⁻¹ * ‖v‖ ^ 2 +
                (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫ := by
            have hdiv := div_le_div_of_nonneg_right ham_mul hμ_pos.le
            have hμne : μ_step m ≠ 0 := hμ_pos.ne'
            rw [← hnorm_sqrt]
            calc 2 * α m * (1 - α m) * (‖v‖ * ‖Pρ.posSqrt x‖)
                = (2 * α m * (1 - α m) * (‖v‖ * ‖Pρ.posSqrt x‖) * μ_step m) / μ_step m := by
                  field_simp
              _ ≤ ((1 - α m) ^ 2 * ‖v‖ ^ 2 +
                    (α m) ^ 2 * (μ_step m) ^ 2 * ‖Pρ.posSqrt x‖ ^ 2) / μ_step m := hdiv
              _ = (1 - α m) ^ 2 * (μ_step m)⁻¹ * ‖v‖ ^ 2 +
                    (α m) ^ 2 * μ_step m * ‖Pρ.posSqrt x‖ ^ 2 := by field_simp
          exact hmul.trans ham
        have h3_quad : (α m) ^ 2 * (μ_step m) ^ 2 * ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ ≤
            (α m) ^ 2 * (μ_step m) ^ 2 * (Λ * ⟪Pρ x, x⟫) :=
          mul_le_mul_of_nonneg_left hpc_sq_le (by positivity)
        have hα_nn : 0 ≤ 2 * α m * (1 - α m) := by nlinarith only [hα0, hα1]
        rw [hu_split]
        have hsplit1 : 2 * α m * (1 - α m) * (⟪u - Pρ.posSqrt v, (1 - μ_step m • Pρ) x⟫ +
            ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫) ≤
            2 * α m * (1 - α m) * (‖u - Pρ.posSqrt v‖ * ‖x‖) +
              ((1 - α m) ^ 2 * (μ_step m)⁻¹ * ‖v‖ ^ 2 +
                (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫) := by
          have ha : 2 * α m * (1 - α m) * ⟪u - Pρ.posSqrt v, (1 - μ_step m • Pρ) x⟫ ≤
              2 * α m * (1 - α m) * (‖u - Pρ.posSqrt v‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left hterm1 hα_nn
          linarith only [ha, hterm2_mul]
        calc (1 - α m) ^ 2 * ‖u‖ ^ 2 +
              2 * α m * (1 - α m) * (⟪u - Pρ.posSqrt v, (1 - μ_step m • Pρ) x⟫ +
                ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫) +
              (α m) ^ 2 * (‖x‖ ^ 2 - 2 * μ_step m * ⟪Pρ x, x⟫ +
                (μ_step m) ^ 2 * ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ)
            = (1 - α m) ^ 2 * ‖u‖ ^ 2 +
                2 * α m * (1 - α m) * (⟪u - Pρ.posSqrt v, (1 - μ_step m • Pρ) x⟫ +
                  ⟪(1 - μ_step m • Pρ) v, Pρ.posSqrt x⟫) +
                ((α m) ^ 2 * ‖x‖ ^ 2 - 2 * (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫ +
                  (α m) ^ 2 * (μ_step m) ^ 2 * ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ) := by
              ring
          _ ≤ (1 - α m) ^ 2 * ‖u‖ ^ 2 +
                (2 * α m * (1 - α m) * (‖u - Pρ.posSqrt v‖ * ‖x‖) +
                  ((1 - α m) ^ 2 * (μ_step m)⁻¹ * ‖v‖ ^ 2 +
                    (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫)) +
                ((α m) ^ 2 * ‖x‖ ^ 2 - 2 * (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫ +
                  (α m) ^ 2 * (μ_step m) ^ 2 * (Λ * ⟪Pρ x, x⟫)) := by
              gcongr
          _ = (1 - α m) ^ 2 * ‖u‖ ^ 2 +
                2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
                (1 - α m) ^ 2 * (μ_step m)⁻¹ * ‖v‖ ^ 2 +
                (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫ +
                (α m) ^ 2 * (‖x‖ ^ 2 - μ_step m * (2 - Λ * μ_step m) * ⟪Pρ x, x⟫) := by
              ring
      rw [hφ₁_eq]
      calc (1 - α m) ^ 2 * ‖u‖ ^ 2 + 2 * α m * (1 - α m) * ⟪u, (1 - μ_step m • Pρ) x⟫ +
            (α m) ^ 2 * (‖x‖ ^ 2 - 2 * μ_step m * ⟪Pρ x, x⟫ +
              (μ_step m) ^ 2 * ∫ z : Ω × Y, ‖pointCovOp R z.1 x‖ ^ 2 ∂μ)
          ≤ (1 - α m) ^ 2 * ‖u‖ ^ 2 +
              2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
              (1 - α m) ^ 2 * (μ_step m)⁻¹ * ‖v‖ ^ 2 +
              (α m) ^ 2 * μ_step m * ⟪Pρ x, x⟫ +
              (α m) ^ 2 * (‖x‖ ^ 2 - μ_step m * (2 - Λ * μ_step m) * ⟪Pρ x, x⟫) := hstep_quad
        _ = (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) +
              2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
              (α m) ^ 2 * (‖x‖ ^ 2 - μ_step m * (1 - Λ * μ_step m) * ⟪Pρ x, x⟫) := by ring
    have hφ₁₂_int : Integrable (fun z : Ω × Y ↦ φ₁ z + φ₂ z) μ :=
      by simpa only [Pi.add_def] using hφ₁_int.add hφ₂_int
    have hint_φ : ∫ z : Ω × Y, φ (x, z) ∂μ =
        ∫ z : Ω × Y, φ₁ z ∂μ + ∫ z : Ω × Y, φ₂ z ∂μ + ∫ z : Ω × Y, φ₃ z ∂μ := by
      rw [hsplit, integral_add hφ₁₂_int hφ₃_int, integral_add hφ₁_int hφ₂_int]
    have hPρ_xx : 0 ≤ ⟪Pρ x, x⟫ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hPρ_pos).re_inner_nonneg_left x
    have hdrop : (α m) ^ 2 * μ_step m * (2 * Λ * μ_step m - 1) * ⟪Pρ x, x⟫ ≤ 0 := by
      have hnonpos : 2 * Λ * μ_step m - 1 ≤ 0 := by linarith only [hμΛ]
      have hleft : (α m) ^ 2 * μ_step m * (2 * Λ * μ_step m - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
      exact mul_nonpos_of_nonpos_of_nonneg hleft hPρ_xx
    rw [hint_φ]
    calc ∫ z : Ω × Y, φ₁ z ∂μ + ∫ z : Ω × Y, φ₂ z ∂μ + ∫ z : Ω × Y, φ₃ z ∂μ
        ≤ ((1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) +
              2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
              (α m) ^ 2 * (‖x‖ ^ 2 - μ_step m * (1 - Λ * μ_step m) * ⟪Pρ x, x⟫)) +
            Λ * (α m) ^ 2 * (μ_step m) ^ 2 * (noiseVar R μ u + ⟪Pρ x, x⟫) +
            Λ * (α m) ^ 2 * (μ_step m) ^ 2 * noiseVar R μ u := by
          gcongr
      _ = (α m) ^ 2 * (‖x‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
            2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
            (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) +
            (α m) ^ 2 * μ_step m * (2 * Λ * μ_step m - 1) * ⟪Pρ x, x⟫ := by
          ring
      _ ≤ (α m) ^ 2 * (‖x‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
            2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
            (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) + 0 := by
          gcongr
      _ = (α m) ^ 2 * (‖x‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
            2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖x‖ +
            (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) := add_zero _
  have hrhs_int : Integrable (fun ω₀ ↦
      (α m) ^ 2 * (‖e ω₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
        2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖ +
        (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2)) P := by
    have he1 : Integrable (fun ω₀ ↦ ‖e ω₀‖) P := (he_mem.integrable one_le_two).norm
    have he2 : Integrable (fun ω₀ ↦ ‖e ω₀‖ ^ 2) P := he_mem.norm.integrable_sq
    exact (((he2.add (integrable_const _)).const_mul ((α m) ^ 2)).add
      (he1.const_mul (2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖))).add (integrable_const _)
  have hmono_P : ∫ ω₀, (∫ z : Ω × Y, φ (e ω₀, z) ∂μ) ∂P ≤
      ∫ ω₀, ((α m) ^ 2 * (‖e ω₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
        2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖ +
        (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2)) ∂P :=
    integral_mono h_outer_int hrhs_int fun ω₀ ↦ h_pt_inner (e ω₀)
  have he1 : Integrable (fun ω₀ ↦ ‖e ω₀‖) P := (he_mem.integrable one_le_two).norm
  have he2 : Integrable (fun ω₀ ↦ ‖e ω₀‖ ^ 2) P := he_mem.norm.integrable_sq
  have hrhs_eq :
      ∫ ω₀, ((α m) ^ 2 * (‖e ω₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
        2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖ +
        (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2)) ∂P =
      (α m) ^ 2 * (∫ ω₀, ‖e ω₀‖ ^ 2 ∂P + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
        2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * (∫ ω₀, ‖e ω₀‖ ∂P) +
        (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) := by
    have ha : ∫ ω₀, ((α m) ^ 2 * (‖e ω₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
        2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖) ∂P =
        ∫ ω₀, (α m) ^ 2 * (‖e ω₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) ∂P +
          ∫ ω₀, 2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖ ∂P :=
      integral_add ((he2.add (integrable_const _)).const_mul _) (he1.const_mul _)
    have hb : ∫ ω₀, ((α m) ^ 2 * (‖e ω₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
        2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖ +
        (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2)) ∂P =
        (∫ ω₀, ((α m) ^ 2 * (‖e ω₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
          2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖) ∂P) +
          ∫ _ : Ω₀, (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) ∂P :=
      integral_add (((he2.add (integrable_const _)).const_mul _).add (he1.const_mul _))
        (integrable_const _)
    have hc : ∫ ω₀, 2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖ ∂P =
        2 * α m * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ∫ ω₀, ‖e ω₀‖ ∂P :=
      integral_const_mul _ _
    rw [hb, ha, integral_const_mul, integral_add he2 (integrable_const _), hc,
      integral_const, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul, one_smul]
  have hsqrt : ∫ ω₀, ‖e ω₀‖ ∂P ≤ Real.sqrt (∫ ω₀, ‖e ω₀‖ ^ 2 ∂P) :=
    integral_norm_le_sqrt_integral_sq he_mem
  have hcoef_nn : 0 ≤ 2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ := by
    exact mul_nonneg (by nlinarith) (norm_nonneg _)
  calc ∫ ω₀, ‖onlineErr R α μ_step u₀ u (fun k ↦ samples k ω₀) (m + 1)‖ ^ 2 ∂P
      = ∫ ω₀, φ (e ω₀, samples m ω₀) ∂P := by rw [hnext_sq]
    _ = ∫ ω₀, (∫ z : Ω × Y, φ (e ω₀, z) ∂μ) ∂P := hdec
    _ ≤ ∫ ω₀, ((α m) ^ 2 * (‖e ω₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
          2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * ‖e ω₀‖ +
          (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2)) ∂P := hmono_P
    _ = (α m) ^ 2 * (∫ ω₀, ‖e ω₀‖ ^ 2 ∂P + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
          2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * (∫ ω₀, ‖e ω₀‖ ∂P) +
          (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) := hrhs_eq
    _ ≤ (α m) ^ 2 * (∫ ω₀, ‖e ω₀‖ ^ 2 ∂P + 2 * Λ * noiseVar R μ u * (μ_step m) ^ 2) +
          2 * (α m) * (1 - α m) * ‖u - Pρ.posSqrt v‖ * Real.sqrt (∫ ω₀, ‖e ω₀‖ ^ 2 ∂P) +
          (1 - α m) ^ 2 * (‖u‖ ^ 2 + (μ_step m)⁻¹ * ‖v‖ ^ 2) := by
        gcongr

end MeanAndOneStep

end Papers.arxiv_2309_07779
