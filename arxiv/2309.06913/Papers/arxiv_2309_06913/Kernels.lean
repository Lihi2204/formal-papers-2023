module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dexter Kozen, Alexandra Silva, Erik Voogd,
   "Joint Distributions in Probabilistic Semantics", arXiv:2309.06913,
   https://arxiv.org/abs/2309.06913, DOI: https://doi.org/10.46298/entics.12279. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.Data.List.TFAE
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.TFAE

/-!
# Markov Kernels, the Category `Krn`, and Countable Measurable Partitions

This module formalizes Section 4 (`sec:notation`) of Kozen, Silva, and Voogd,
*Joint Distributions in Probabilistic Semantics* (`arXiv:2309.06913`), using Mathlib's
`ProbabilityTheory.Kernel`, `MeasureTheory.Measure.comp` (`∘ₘ`),
`MeasureTheory.Measure.compProd` (`⊗ₘ`), and TauCeti's `TauCeti.IsCoupling`.

## Main definitions

- `Papers.arxiv_2309_06913.subidKernel`: the subidentity kernel `A(s, B) = 1_X(s, A ∩ B)`.
- `Papers.arxiv_2309_06913.markovLift`: the input-remembering kernel `P' = Kernel.id ×ₖ P`
  (equation `eq:markovlift`).
- `Papers.arxiv_2309_06913.KernelEquiv`: kernel equivalence `P ≡_μ Q` modulo `μ`-nullsets
  (equation `eq:equivmu`).
- `Papers.arxiv_2309_06913.ProbSpace` and `Papers.arxiv_2309_06913.KrnHom`: objects and
  morphisms of the category `Krn` of probability spaces and `≡_μ`-equivalence classes of
  measure-preserving Markov kernels.
- `Papers.arxiv_2309_06913.CountableMeasurablePartition`: countable measurable partitions of a
  measurable space, forming an upper semilattice (`SemilatticeSup`) ordered by refinement with
  least common refinement as `⊔`.

## Main results

- `Papers.arxiv_2309_06913.comp_subidKernel_comp`: `(μ ; A ; P)(B) = ∫⁻ s in A, P s B ∂μ`
  (equation `eq:kerJ`).
- `Papers.arxiv_2309_06913.isCoupling_compProd`: `J P = μ ⊗ₘ P` is a coupling of `μ` and
  `P ∘ₘ μ`.
- `Papers.arxiv_2309_06913.kernelEquiv_tfae`: Lemma 1 (`lem:disintegrate2`) establishing the
  four-way equivalence of `(i)` `P ≡_μ Q`, `(ii)` `∀ ξ ≪ μ, P ≡_ξ Q`, `(iii)`
  `∀ A, μ ; A ; P = μ ; A ; Q`, and `(iv)` `J P = J Q` (proved without requiring `Y` to be
  countably generated).
- `Papers.arxiv_2309_06913.kernelEquiv_iff_ae_eq`: when `Y` is countably generated,
  `P ≡_μ Q ↔ P =ᵐ[μ] Q`.
- `Papers.arxiv_2309_06913.KrnHom.toJoint_injective`: faithfulness of `J` on `Krn`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2309_06913

section Kernels

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The subidentity kernel `A(s, B) = 1_X(s, A ∩ B)` associated to a measurable set `A`
(Section 4.1 of `arXiv:2309.06913`). -/
noncomputable def subidKernel {A : Set X} (hA : MeasurableSet A) : Kernel X X :=
  Kernel.id.restrict hA

/-- Applying the subidentity kernel `A` evaluates to `1` on `s ∈ A ∩ B` and `0` otherwise. -/
theorem subidKernel_apply {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (s : X) :
    subidKernel hA s B = Set.indicator (A ∩ B) (fun _ ↦ (1 : ℝ≥0∞)) s := by
  rw [subidKernel, Kernel.restrict_apply' _ _ _ hB, Kernel.id_apply,
    Measure.dirac_apply' s (hB.inter hA), Set.inter_comm]
  rfl

/-- Pushing `μ` through `subidKernel hA` restricts `μ` to `A`. -/
theorem subidKernel_comp_measure (μ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    subidKernel hA ∘ₘ μ = μ.restrict A := by
  ext B hB
  rw [Measure.bind_apply hB (subidKernel hA).aemeasurable, Measure.restrict_apply hB]
  simp_rw [subidKernel_apply hA hB]
  rw [lintegral_indicator (hA.inter hB), lintegral_const, one_mul, Measure.restrict_apply_univ,
    Set.inter_comm]

/-- Equation `eq:kerJ` of Section 4.1 (`arXiv:2309.06913`):
`(μ ; A ; P)(B) = ∫⁻ s in A, P s B ∂μ`. -/
theorem comp_subidKernel_comp (μ : Measure X) (P : Kernel X Y) {A : Set X} (hA : MeasurableSet A)
    {B : Set Y} (hB : MeasurableSet B) :
    ((P ∘ₖ subidKernel hA) ∘ₘ μ) B = ∫⁻ s in A, P s B ∂μ := by
  rw [← Measure.comp_assoc, subidKernel_comp_measure μ hA,
    Measure.bind_apply hB P.aemeasurable]

/-- The input-remembering Markov kernel `P' : X → X × Y` defined as `Kernel.id ×ₖ P`
(equation `eq:markovlift` in Section 4.2 of `arXiv:2309.06913`). -/
noncomputable def markovLift (P : Kernel X Y) : Kernel X (X × Y) :=
  Kernel.id ×ₖ P

/-- `markovLift P` is a Markov kernel whenever `P` is. -/
instance instIsMarkovKernelMarkovLift (P : Kernel X Y) [IsMarkovKernel P] :
    IsMarkovKernel (markovLift P) := by
  unfold markovLift
  infer_instance

/-- Equation `eq:markovlift` (`arXiv:2309.06913`): on measurable rectangles `A ×ˢ B`,
`P'(s, A × B)` is `P(s, B)` if `s ∈ A` and `0` otherwise. -/
theorem markovLift_apply_prod (P : Kernel X Y) [IsSFiniteKernel P] (s : X)
    {A : Set X} (hA : MeasurableSet A) (B : Set Y) :
    markovLift P s (A ×ˢ B) = Set.indicator A (fun t ↦ P t B) s := by
  rw [markovLift, Kernel.prod_apply_prod, Kernel.id_apply, Measure.dirac_apply' s hA]
  by_cases hs : s ∈ A <;> simp [hs]

/-- Equation `eq:JPdef` (`arXiv:2309.06913`): integrating `markovLift P` against `μ` yields
Mathlib's composition-product `μ ⊗ₘ P`. -/
theorem comp_markovLift_eq_compProd (μ : Measure X) [SFinite μ] (P : Kernel X Y)
    [IsSFiniteKernel P] :
    markovLift P ∘ₘ μ = μ ⊗ₘ P :=
  (Measure.compProd_eq_comp_prod μ P).symm

/-- `μ ⊗ₘ P` is a coupling (`TauCeti.IsCoupling`) of `μ` and `P ∘ₘ μ`
(Section 4.2 of `arXiv:2309.06913`). -/
theorem isCoupling_compProd (μ : Measure X) [SFinite μ] (P : Kernel X Y) [IsMarkovKernel P] :
    TauCeti.IsCoupling (μ ⊗ₘ P) μ (P ∘ₘ μ) :=
  ⟨Measure.fst_compProd μ P, Measure.snd_compProd μ P⟩

/-- Equivalence of Markov kernels modulo `μ`-nullsets (equation `eq:equivmu` in Section 4.2 of
`arXiv:2309.06913`): `P ≡_μ Q` iff `μ {s | P s B ≠ Q s B} = 0` for every measurable `B`. -/
def KernelEquiv (μ : Measure X) (P Q : Kernel X Y) : Prop :=
  ∀ B : Set Y, MeasurableSet B → μ {s | P s B ≠ Q s B} = 0

/-- Reflexivity of `KernelEquiv`. -/
theorem KernelEquiv.refl (μ : Measure X) (P : Kernel X Y) : KernelEquiv μ P P := by
  intro B _
  simp

/-- Symmetry of `KernelEquiv`. -/
theorem KernelEquiv.symm {μ : Measure X} {P Q : Kernel X Y} (h : KernelEquiv μ P Q) :
    KernelEquiv μ Q P := by
  intro B hB
  have hEq : {s | Q s B ≠ P s B} = {s | P s B ≠ Q s B} := by
    ext s
    exact ne_comm
  rw [hEq]
  exact h B hB

/-- Transitivity of `KernelEquiv`. -/
theorem KernelEquiv.trans {μ : Measure X} {P Q R : Kernel X Y}
    (hPQ : KernelEquiv μ P Q) (hQR : KernelEquiv μ Q R) : KernelEquiv μ P R := by
  intro B hB
  refine measure_mono_null (t := {s | P s B ≠ Q s B} ∪ {s | Q s B ≠ R s B}) ?_ ?_
  · intro s hs
    by_cases h1 : P s B = Q s B
    · exact Or.inr fun h2 ↦ hs (h1.trans h2)
    · exact Or.inl h1
  · exact measure_union_null (hPQ B hB) (hQR B hB)

/-- Almost-everywhere characterization of `KernelEquiv`. -/
theorem kernelEquiv_iff_forall_ae_eq {μ : Measure X} {P Q : Kernel X Y} :
    KernelEquiv μ P Q ↔ ∀ B : Set Y, MeasurableSet B → (fun s ↦ P s B) =ᵐ[μ] (fun s ↦ Q s B) := by
  rfl

private lemma kernelEquiv_imp_restrict_comp_eq {μ : Measure X} {P Q : Kernel X Y}
    (h : KernelEquiv μ P Q) (A : Set X) :
    P ∘ₘ (μ.restrict A) = Q ∘ₘ (μ.restrict A) := by
  ext B hB
  rw [Measure.bind_apply hB P.aemeasurable, Measure.bind_apply hB Q.aemeasurable]
  refine lintegral_congr_ae ?_
  exact ae_restrict_of_ae (h B hB)

private lemma restrict_comp_eq_imp_kernelEquiv {μ : Measure X} [IsFiniteMeasure μ]
    {P Q : Kernel X Y} [IsFiniteKernel P] [IsFiniteKernel Q]
    (h : ∀ A : Set X, MeasurableSet A → P ∘ₘ (μ.restrict A) = Q ∘ₘ (μ.restrict A)) :
    KernelEquiv μ P Q := by
  intro B hB
  have hlt_aux : ∀ {R S : Kernel X Y} [IsFiniteKernel R] [IsFiniteKernel S],
      (∀ A : Set X, MeasurableSet A → R ∘ₘ (μ.restrict A) = S ∘ₘ (μ.restrict A)) →
      μ {s | S s B < R s B} = 0 := by
    intro R S _ _ hRS
    set E := {s | S s B < R s B}
    have hE : MeasurableSet E := measurableSet_lt (Kernel.measurable_coe S hB)
      (Kernel.measurable_coe R hB)
    have hint_eq : ∫⁻ s in E, R s B ∂μ = ∫⁻ s in E, S s B ∂μ := by
      have hB_eq := congrArg (fun m ↦ m B) (hRS E hE)
      simpa only [Measure.bind_apply hB R.aemeasurable, Measure.bind_apply hB S.aemeasurable]
        using hB_eq
    have hS_fin : ∫⁻ s in E, S s B ∂μ ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (Kernel.bound_lt_top S)
        (measure_lt_top μ E)))
      calc
        ∫⁻ s in E, S s B ∂μ ≤ ∫⁻ _ in E, S.bound ∂μ :=
          setLIntegral_mono' hE fun s _ ↦ Kernel.measure_le_bound S s B
        _ = S.bound * μ E := by rw [setLIntegral_const]
    have hsplit : ∫⁻ s in E, R s B ∂μ =
        (∫⁻ s in E, S s B ∂μ) + ∫⁻ s in E, (R s B - S s B) ∂μ := by
      rw [← lintegral_add_left (Kernel.measurable_coe S hB)]
      refine setLIntegral_congr_fun hE fun s hs ↦ ?_
      exact (add_tsub_cancel_of_le (le_of_lt hs)).symm
    have hdiff_zero : ∫⁻ s in E, (R s B - S s B) ∂μ = 0 := by
      have hadd : (∫⁻ s in E, S s B ∂μ) + ∫⁻ s in E, (R s B - S s B) ∂μ =
          (∫⁻ s in E, S s B ∂μ) + 0 := by
        rw [add_zero, ← hsplit, hint_eq]
      exact (ENNReal.add_right_inj hS_fin).mp hadd
    have hsub_meas : Measurable (fun s ↦ R s B - S s B) :=
      (Kernel.measurable_coe R hB).sub (Kernel.measurable_coe S hB)
    rw [lintegral_eq_zero_iff hsub_meas] at hdiff_zero
    have hae_empty : ∀ᵐ s ∂(μ.restrict E), False := by
      filter_upwards [hdiff_zero, ae_restrict_mem hE] with s hs_zero hs_lt
      have hS_lt : S s B < ⊤ :=
        lt_of_le_of_lt (Kernel.measure_le_bound S s B) (Kernel.bound_lt_top S)
      have hpos : 0 < R s B - S s B := tsub_pos_iff_lt.mpr hs_lt
      exact (ne_of_gt hpos) hs_zero
    rw [ae_iff] at hae_empty
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hae_empty
  have h1 : μ {s | Q s B < P s B} = 0 := hlt_aux h
  have h2 : μ {s | P s B < Q s B} = 0 := hlt_aux fun A hA ↦ (h A hA).symm
  refine measure_mono_null (t := {s | Q s B < P s B} ∪ {s | P s B < Q s B}) ?_ ?_
  · intro s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  · exact measure_union_null h1 h2

/-- Lemma 1 (`lem:disintegrate2`) of Section 4.2 (`arXiv:2309.06913`), generalized to arbitrary
measurable spaces `X` and `Y` (without requiring `Y` to be countably generated): for Markov
kernels `P, Q : Kernel X Y` and a probability measure `μ` on `X`, the following are equivalent:
(i) `P ≡_μ Q`,
(ii) `P ≡_ξ Q` for all `ξ ≪ μ`,
(iii) `P ∘ₘ (μ.restrict A) = Q ∘ₘ (μ.restrict A)` for all measurable `A`,
(iv) `μ ⊗ₘ P = μ ⊗ₘ Q`. -/
theorem kernelEquiv_tfae (μ : Measure X) [IsProbabilityMeasure μ]
    (P Q : Kernel X Y) [IsMarkovKernel P] [IsMarkovKernel Q] :
    List.TFAE [
      KernelEquiv μ P Q,
      ∀ ξ : Measure X, ξ ≪ μ → KernelEquiv ξ P Q,
      ∀ A : Set X, MeasurableSet A → P ∘ₘ (μ.restrict A) = Q ∘ₘ (μ.restrict A),
      μ ⊗ₘ P = μ ⊗ₘ Q
    ] := by
  tfae_have 1 → 2 := fun h ξ hξ B hB ↦ hξ (h B hB)
  tfae_have 2 → 1 := fun h ↦ h μ Measure.AbsolutelyContinuous.rfl
  tfae_have 1 → 3 := fun h A _ ↦ kernelEquiv_imp_restrict_comp_eq h A
  tfae_have 3 → 1 := fun h ↦ restrict_comp_eq_imp_kernelEquiv h
  tfae_have 3 → 4 := by
    intro h
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB]
      have hB_eq := congrArg (fun m ↦ m B) (h A hA)
      simpa only [Measure.bind_apply hB P.aemeasurable, Measure.bind_apply hB Q.aemeasurable]
        using hB_eq
    · rw [Measure.compProd_apply_univ, Measure.compProd_apply_univ]
  tfae_have 4 → 3 := by
    intro h A hA
    ext B hB
    rw [Measure.bind_apply hB P.aemeasurable, Measure.bind_apply hB Q.aemeasurable,
      ← Measure.compProd_apply_prod hA hB, ← Measure.compProd_apply_prod hA hB, h]
  tfae_finish

/-- When `Y` is countably generated, `KernelEquiv μ P Q` is equivalent to `P =ᵐ[μ] Q`
(almost-everywhere equality of measures `P s = Q s`). -/
theorem kernelEquiv_iff_ae_eq [MeasurableSpace.CountablyGenerated Y]
    {μ : Measure X} {P Q : Kernel X Y} [IsMarkovKernel P] [IsMarkovKernel Q] :
    KernelEquiv μ P Q ↔ P =ᵐ[μ] Q := by
  constructor
  · intro h
    set 𝒞 : Set (Set Y) := ⋃ n : ℕ, MeasurableSpace.countablePartition Y n
    have h𝒞_count : 𝒞.Countable :=
      Set.countable_iUnion fun n ↦ (MeasurableSpace.finite_countablePartition Y n).countable
    have h𝒞_gen : MeasurableSpace.generateFrom 𝒞 = ‹MeasurableSpace Y› :=
      MeasurableSpace.generateFrom_iUnion_countablePartition Y
    have h𝒞_pi : IsPiSystem 𝒞 := by
      rintro s hs t ht hne
      rcases Set.mem_iUnion.mp hs with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp ht with ⟨n, hn⟩
      obtain ⟨y, hys, hyt⟩ := hne
      have hsub_le : ∀ {k l : ℕ} {a b : Set Y}, k ≤ l →
          a ∈ MeasurableSpace.countablePartition Y k →
          b ∈ MeasurableSpace.countablePartition Y l →
          y ∈ a → y ∈ b → b ⊆ a := by
        intro k l a b hkl ha hb hya hyb
        have ha_meas_l : MeasurableSet[MeasurableSpace.generateFrom
            (MeasurableSpace.countablePartition Y l)] a := by
          have hmono : MeasurableSpace.generateFrom (MeasurableSpace.countablePartition Y k) ≤
              MeasurableSpace.generateFrom (MeasurableSpace.countablePartition Y l) := by
            clear ha hb hya hyb
            induction hkl with
            | refl => exact le_rfl
            | step _ ih =>
              exact ih.trans (MeasurableSpace.generateFrom_countablePartition_le_succ Y _)
          exact hmono a (MeasurableSpace.measurableSet_generateFrom ha)
        obtain ⟨S, hS_sub, rfl⟩ :=
          (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff l a).mp ha_meas_l
        obtain ⟨c, hcS, hyc⟩ := Set.mem_sUnion.mp hya
        have hcb : c = b := by
          by_contra hne_cb
          exact Set.disjoint_left.mp
            (MeasurableSpace.disjoint_countablePartition (hS_sub hcS) hb hne_cb) hyc hyb
        subst hcb
        exact Set.subset_sUnion_of_mem hcS
      rcases le_total m n with hmn | hnm
      · have hts : t ⊆ s := hsub_le hmn hm hn hys hyt
        rw [Set.inter_eq_right.mpr hts]
        exact ht
      · have hst : s ⊆ t := hsub_le hnm hn hm hyt hys
        rw [Set.inter_eq_left.mpr hst]
        exact hs
    have hae_all : ∀ᵐ s ∂μ, ∀ B ∈ 𝒞, P s B = Q s B := by
      rw [ae_ball_iff h𝒞_count]
      intro B hB
      have hBm : MeasurableSet B := by
        rw [← h𝒞_gen]
        exact MeasurableSpace.measurableSet_generateFrom hB
      exact h B hBm
    filter_upwards [hae_all] with s hs
    refine ext_of_generate_finite 𝒞 h𝒞_gen.symm h𝒞_pi hs ?_
    simp
  · intro h B _
    change (fun s ↦ P s B) =ᵐ[μ] (fun s ↦ Q s B)
    filter_upwards [h] with s hs
    rw [hs]

/-- `KernelEquiv` is preserved under post-composition by any Markov kernel `R : Kernel Y Z`
(needed for well-definedness of composition in `Krn` on arbitrary measurable spaces). -/
theorem KernelEquiv.comp_left {μ : Measure X} {P₁ P₂ : Kernel X Y} (R : Kernel Y Z)
    (hP : KernelEquiv μ P₁ P₂) :
    KernelEquiv μ (R ∘ₖ P₁) (R ∘ₖ P₂) := by
  intro C hC
  change (fun s ↦ (R ∘ₖ P₁) s C) =ᵐ[μ] (fun s ↦ (R ∘ₖ P₂) s C)
  set f : Y → ℝ≥0∞ := fun y ↦ R y C
  have hf : Measurable f := Kernel.measurable_coe R hC
  let e : ℕ → SimpleFunc Y ℝ≥0∞ := SimpleFunc.eapprox f
  have hstep : ∀ n : ℕ, (fun s ↦ ∫⁻ y, e n y ∂P₁ s) =ᵐ[μ] (fun s ↦ ∫⁻ y, e n y ∂P₂ s) := by
    intro n
    have hrange : ∀ r ∈ (e n).range, (fun s ↦ P₁ s (e n ⁻¹' {r})) =ᵐ[μ]
        (fun s ↦ P₂ s (e n ⁻¹' {r})) := by
      intro r _
      exact hP (e n ⁻¹' {r}) ((e n).measurableSet_preimage {r})
    have hae : ∀ᵐ s ∂μ, ∀ r ∈ (e n).range, P₁ s (e n ⁻¹' {r}) = P₂ s (e n ⁻¹' {r}) :=
      (ae_ball_iff (e n).range.countable_toSet).mpr hrange
    filter_upwards [hae] with s hs
    rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.lintegral_eq_lintegral,
      SimpleFunc.lintegral, SimpleFunc.lintegral]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hs r hr]
  have hae_all : ∀ᵐ s ∂μ, ∀ n : ℕ, ∫⁻ y, e n y ∂P₁ s = ∫⁻ y, e n y ∂P₂ s :=
    ae_all_iff.mpr hstep
  filter_upwards [hae_all] with s hs
  rw [Kernel.comp_apply' R P₁ s hC, Kernel.comp_apply' R P₂ s hC]
  have hsup1 : ∫⁻ y, f y ∂P₁ s = ⨆ n, ∫⁻ y, e n y ∂P₁ s := by
    rw [← lintegral_iSup (fun n ↦ (e n).measurable) (SimpleFunc.monotone_eapprox f)]
    congr 1
    funext y
    exact (SimpleFunc.iSup_eapprox_apply hf y).symm
  have hsup2 : ∫⁻ y, f y ∂P₂ s = ⨆ n, ∫⁻ y, e n y ∂P₂ s := by
    rw [← lintegral_iSup (fun n ↦ (e n).measurable) (SimpleFunc.monotone_eapprox f)]
    congr 1
    funext y
    exact (SimpleFunc.iSup_eapprox_apply hf y).symm
  rw [hsup1, hsup2]
  exact iSup_congr hs

/-- `KernelEquiv` is preserved under pre-composition by any kernel `P : Kernel X Y`. -/
theorem KernelEquiv.comp_right {μ : Measure X} (P : Kernel X Y) {Q₁ Q₂ : Kernel Y Z}
    (hQ : KernelEquiv (P ∘ₘ μ) Q₁ Q₂) :
    KernelEquiv μ (Q₁ ∘ₖ P) (Q₂ ∘ₖ P) := by
  intro C hC
  change (fun s ↦ (Q₁ ∘ₖ P) s C) =ᵐ[μ] (fun s ↦ (Q₂ ∘ₖ P) s C)
  set N : Set Y := {y | Q₁ y C ≠ Q₂ y C}
  have hN : MeasurableSet N := (measurableSet_eq_fun (Kernel.measurable_coe Q₁ hC)
    (Kernel.measurable_coe Q₂ hC)).compl
  have hN_zero : (P ∘ₘ μ) N = 0 := hQ C hC
  rw [Measure.bind_apply hN P.aemeasurable, lintegral_eq_zero_iff (Kernel.measurable_coe P hN)]
    at hN_zero
  filter_upwards [hN_zero] with s hs
  rw [Kernel.comp_apply' Q₁ P s hC, Kernel.comp_apply' Q₂ P s hC]
  refine lintegral_congr_ae ?_
  exact hs

end Kernels

section CategoryKrn

universe u

/-- An object of the category `Krn` (Section 4.1 of `arXiv:2309.06913`): a probability space
`(X, 𝒜, μ)` with no standard-Borel or countable-generation restriction. -/
structure ProbSpace where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Measurable space structure on the carrier. -/
  meas : MeasurableSpace carrier
  /-- Probability measure on the carrier. -/
  measure : @Measure carrier meas
  /-- Proof that `measure` is a probability measure. -/
  isProb : @IsProbabilityMeasure carrier meas measure

attribute [instance] ProbSpace.meas ProbSpace.isProb

/-- A measure-preserving Markov kernel representing a morphism in `Krn`. -/
structure KrnRep (X Y : ProbSpace.{u}) where
  /-- Underlying Markov kernel. -/
  kernel : Kernel X.carrier Y.carrier
  /-- Proof that the kernel is a Markov kernel. -/
  isMarkov : IsMarkovKernel kernel
  /-- Measure preservation: `kernel ∘ₘ X.measure = Y.measure`. -/
  comp_eq : kernel ∘ₘ X.measure = Y.measure

attribute [instance] KrnRep.isMarkov

/-- Equivalence relation on `KrnRep X Y` given by `KernelEquiv X.measure`. -/
def krnSetoid (X Y : ProbSpace.{u}) : Setoid (KrnRep X Y) where
  r P Q := KernelEquiv X.measure P.kernel Q.kernel
  iseqv := ⟨fun P ↦ KernelEquiv.refl _ P.kernel,
    fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Morphisms in `Krn` (Section 4.1 of `arXiv:2309.06913`): equivalence classes of
measure-preserving Markov kernels modulo `X.measure`-nullsets. -/
def KrnHom (X Y : ProbSpace.{u}) : Type u :=
  Quotient (krnSetoid X Y)

namespace KrnHom

/-- Construct a `Krn` morphism from a measure-preserving Markov kernel. -/
def mk {X Y : ProbSpace.{u}} (P : KrnRep X Y) : KrnHom X Y :=
  Quotient.mk (krnSetoid X Y) P

/-- Identity morphism in `Krn`. -/
noncomputable def id (X : ProbSpace.{u}) : KrnHom X X :=
  mk ⟨Kernel.id, inferInstance, by
    ext s hs
    rw [Measure.bind_apply hs Kernel.id.aemeasurable]
    simp [Kernel.id_apply, hs]⟩

/-- Composition of morphisms in `Krn` (`[P]_μ ; [Q]_ν = [Q ∘ₖ P]_μ`), well-defined by
`KernelEquiv.comp_left` and `KernelEquiv.comp_right` (Section 6, line 736 of `arXiv:2309.06913`). -/
noncomputable def comp {X Y Z : ProbSpace.{u}} (f : KrnHom X Y) (g : KrnHom Y Z) : KrnHom X Z :=
  Quotient.liftOn₂ f g
    (fun P Q ↦ mk ⟨Q.kernel ∘ₖ P.kernel, inferInstance, by
      rw [← Measure.comp_assoc, P.comp_eq, Q.comp_eq]⟩)
    (fun P₁ Q₁ P₂ Q₂ hP hQ ↦ Quotient.sound <| by
      change KernelEquiv X.measure (Q₁.kernel ∘ₖ P₁.kernel) (Q₂.kernel ∘ₖ P₂.kernel)
      have h1 : KernelEquiv X.measure (Q₁.kernel ∘ₖ P₁.kernel) (Q₁.kernel ∘ₖ P₂.kernel) :=
        hP.comp_left Q₁.kernel
      have h2 : KernelEquiv X.measure (Q₁.kernel ∘ₖ P₂.kernel) (Q₂.kernel ∘ₖ P₂.kernel) := by
        refine KernelEquiv.comp_right P₂.kernel ?_
        rwa [P₂.comp_eq]
      exact h1.trans h2)

/-- The category `Krn` of arbitrary probability spaces and equivalence classes of Markov kernels
(Section 4.1 of `arXiv:2309.06913`). -/
noncomputable instance instCategoryProbSpace :
    CategoryTheory.Category.{u, u + 1} ProbSpace.{u} where
  Hom := KrnHom
  id := KrnHom.id
  comp := KrnHom.comp
  id_comp {X Y} f := by
    refine Quotient.inductionOn f fun P ↦ Quotient.sound ?_
    change KernelEquiv X.measure (P.kernel ∘ₖ Kernel.id) P.kernel
    rw [Kernel.comp_id]
    exact KernelEquiv.refl _ _
  comp_id {X Y} f := by
    refine Quotient.inductionOn f fun P ↦ Quotient.sound ?_
    change KernelEquiv X.measure (Kernel.id ∘ₖ P.kernel) P.kernel
    rw [Kernel.id_comp]
    exact KernelEquiv.refl _ _
  assoc {W X Y Z} f g h := by
    refine Quotient.inductionOn₃ f g h fun P Q R ↦ Quotient.sound ?_
    change KernelEquiv W.measure (R.kernel ∘ₖ (Q.kernel ∘ₖ P.kernel))
      ((R.kernel ∘ₖ Q.kernel) ∘ₖ P.kernel)
    rw [Kernel.comp_assoc]
    exact KernelEquiv.refl _ _

/-- Induction principle for `KrnHom` morphisms via representative kernels. -/
theorem induction_on {X Y : ProbSpace.{u}} {p : KrnHom X Y → Prop} (f : KrnHom X Y)
    (h : ∀ P : KrnRep X Y, p (mk P)) : p f :=
  Quotient.inductionOn f h

/-- Binary induction principle for `KrnHom` morphisms via representative kernels. -/
theorem induction_on₂ {X Y Z : ProbSpace.{u}} {p : KrnHom X Y → KrnHom Y Z → Prop}
    (f : KrnHom X Y) (g : KrnHom Y Z) (h : ∀ (P : KrnRep X Y) (Q : KrnRep Y Z), p (mk P) (mk Q)) :
    p f g :=
  Quotient.inductionOn₂ f g h

/-- The joint distribution `J([P]_μ) = μ ⊗ₘ P` induced by a `Krn` morphism, well-defined by
Lemma 1 (`lem:disintegrate2`). -/
noncomputable def toJoint {X Y : ProbSpace.{u}} (f : KrnHom X Y) :
    Measure (X.carrier × Y.carrier) :=
  Quotient.liftOn f (fun P ↦ X.measure ⊗ₘ P.kernel) fun P Q h ↦
    ((kernelEquiv_tfae X.measure P.kernel Q.kernel).out 1 4).mp h

/-- Evaluation of `toJoint` on a representative kernel. -/
@[simp]
theorem toJoint_mk {X Y : ProbSpace.{u}} (P : KrnRep X Y) :
    toJoint (mk P) = X.measure ⊗ₘ P.kernel := by
  unfold toJoint mk
  rfl

/-- Evaluation of `toJoint` on `KrnHom.id`. -/
theorem toJoint_id (X : ProbSpace.{u}) :
    toJoint (id X) = X.measure ⊗ₘ Kernel.id :=
  toJoint_mk _

/-- Evaluation of `toJoint` on `KrnHom.comp (mk P) (mk Q)`. -/
theorem toJoint_comp_mk {X Y Z : ProbSpace.{u}} (P : KrnRep X Y) (Q : KrnRep Y Z) :
    toJoint (comp (mk P) (mk Q)) = X.measure ⊗ₘ (Q.kernel ∘ₖ P.kernel) := by
  unfold comp mk toJoint
  rfl

/-- `toJoint f` is a coupling of `X.measure` and `Y.measure`. -/
theorem isCoupling_toJoint {X Y : ProbSpace.{u}} (f : KrnHom X Y) :
    TauCeti.IsCoupling (toJoint f) X.measure Y.measure := by
  refine Quotient.inductionOn f fun P ↦ ?_
  change TauCeti.IsCoupling (toJoint (mk P)) X.measure Y.measure
  rw [toJoint_mk, ← P.comp_eq]
  exact isCoupling_compProd X.measure P.kernel

/-- Faithfulness of `J : Krn → Couplings` on arbitrary probability spaces (Lemma 1 `(i) ↔ (iv)`):
if `J(f) = J(g)` then `f = g`. -/
theorem toJoint_injective {X Y : ProbSpace.{u}} :
    Function.Injective (toJoint (X := X) (Y := Y)) := by
  intro f g h
  refine Quotient.inductionOn₂ f g (fun P Q hPQ ↦ Quotient.sound ?_) h
  have hEq : X.measure ⊗ₘ P.kernel = X.measure ⊗ₘ Q.kernel := hPQ
  exact ((kernelEquiv_tfae X.measure P.kernel Q.kernel).out 4 1).mp hEq

end KrnHom

end CategoryKrn

section Partitions

/-- A countable measurable partition of a measurable space `(X, 𝒜)` (Section 4.2, line 465 of
`arXiv:2309.06913`), represented as a countable family of nonempty, pairwise disjoint measurable
sets covering `Set.univ`. -/
@[ext]
structure CountableMeasurablePartition (X : Type*) [MeasurableSpace X] where
  /-- The family of nonempty measurable cells of the partition. -/
  cells : Set (Set X)
  /-- The partition has countably many cells. -/
  countable : cells.Countable
  /-- Every cell is measurable. -/
  measurable : ∀ B ∈ cells, MeasurableSet B
  /-- Every cell is nonempty (ensuring antisymmetry of the refinement order). -/
  nonempty : ∀ B ∈ cells, B.Nonempty
  /-- Distinct cells are pairwise disjoint. -/
  pairwiseDisjoint : cells.PairwiseDisjoint id
  /-- The union of all cells is the whole space. -/
  sUnion_eq_univ : ⋃₀ cells = Set.univ

namespace CountableMeasurablePartition

variable {X : Type*} [MeasurableSpace X]

/-- Refinement preorder `D₁ ≤ D₂` (written `D₁ ⊑ D₂` in `arXiv:2309.06913`): every cell of `D₂`
is contained in a cell of `D₁`. -/
instance instLE : LE (CountableMeasurablePartition X) where
  le D₁ D₂ := ∀ B₂ ∈ D₂.cells, ∃ B₁ ∈ D₁.cells, B₂ ⊆ B₁

/-- Every point of `X` belongs to a unique cell of `D`. -/
theorem existsUnique_mem_cell (D : CountableMeasurablePartition X) (x : X) :
    ∃! B, B ∈ D.cells ∧ x ∈ B := by
  have hx : x ∈ ⋃₀ D.cells := by rw [D.sUnion_eq_univ]; trivial
  obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp hx
  refine ⟨B, ⟨hB, hxB⟩, ?_⟩
  rintro B' ⟨hB', hxB'⟩
  by_contra hne
  exact Set.disjoint_left.mp (D.pairwiseDisjoint hB' hB hne) hxB' hxB

/-- Refinement is a partial order on `CountableMeasurablePartition X`. -/
instance instPartialOrder : PartialOrder (CountableMeasurablePartition X) where
  le_refl D B hB := ⟨B, hB, Subset.rfl⟩
  le_trans D₁ D₂ D₃ h12 h23 B₃ hB₃ := by
    obtain ⟨B₂, hB₂, h32⟩ := h23 B₃ hB₃
    obtain ⟨B₁, hB₁, h21⟩ := h12 B₂ hB₂
    exact ⟨B₁, hB₁, h32.trans h21⟩
  le_antisymm D₁ D₂ h12 h21 := by
    ext B
    constructor
    · intro hB
      obtain ⟨B₂, hB₂, hBB₂⟩ := h21 B hB
      obtain ⟨B₁, hB₁, hB₂B₁⟩ := h12 B₂ hB₂
      obtain ⟨x, hx⟩ := D₁.nonempty B hB
      have hEq : B = B₁ := by
        by_contra hne
        exact Set.disjoint_left.mp (D₁.pairwiseDisjoint hB hB₁ hne) hx (hB₂B₁ (hBB₂ hx))
      subst hEq
      have hBB₂' : B = B₂ := Subset.antisymm hBB₂ hB₂B₁
      rwa [hBB₂']
    · intro hB
      obtain ⟨B₁, hB₁, hBB₁⟩ := h12 B hB
      obtain ⟨B₂, hB₂, hB₁B₂⟩ := h21 B₁ hB₁
      obtain ⟨x, hx⟩ := D₂.nonempty B hB
      have hEq : B = B₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (D₂.pairwiseDisjoint hB hB₂ hne) hx (hB₁B₂ (hBB₁ hx))
      subst hEq
      have hBB₁' : B = B₁ := Subset.antisymm hBB₁ hB₁B₂
      rwa [hBB₁']

/-- Least common refinement `D₁ ⊔ D₂` of two countable measurable partitions (Section 4.2,
line 465 of `arXiv:2309.06913`). -/
def sup (D₁ D₂ : CountableMeasurablePartition X) : CountableMeasurablePartition X where
  cells := {C | ∃ B₁ ∈ D₁.cells, ∃ B₂ ∈ D₂.cells, C = B₁ ∩ B₂ ∧ C.Nonempty}
  countable := by
    let f : D₁.cells × D₂.cells → Set X := fun p ↦ p.1.1 ∩ p.2.1
    have : Countable D₁.cells := D₁.countable.to_subtype
    have : Countable D₂.cells := D₂.countable.to_subtype
    refine (Set.countable_range f).mono ?_
    rintro C ⟨B₁, hB₁, B₂, hB₂, rfl, _⟩
    exact ⟨(⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩), rfl⟩
  measurable := by
    rintro C ⟨B₁, hB₁, B₂, hB₂, rfl, _⟩
    exact (D₁.measurable B₁ hB₁).inter (D₂.measurable B₂ hB₂)
  nonempty := by
    rintro C ⟨_, _, _, _, _, hne⟩
    exact hne
  pairwiseDisjoint := by
    rintro C ⟨B₁, hB₁, B₂, hB₂, rfl, _⟩ C' ⟨B₁', hB₁', B₂', hB₂', rfl, _⟩ hne
    refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
    have h1 : B₁ = B₁' := by
      by_contra h
      exact Set.disjoint_left.mp (D₁.pairwiseDisjoint hB₁ hB₁' h) hx.1 hx'.1
    have h2 : B₂ = B₂' := by
      by_contra h
      exact Set.disjoint_left.mp (D₂.pairwiseDisjoint hB₂ hB₂' h) hx.2 hx'.2
    exact hne (by rw [h1, h2])
  sUnion_eq_univ := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    obtain ⟨B₁, ⟨hB₁, hx₁⟩, _⟩ := D₁.existsUnique_mem_cell x
    obtain ⟨B₂, ⟨hB₂, hx₂⟩, _⟩ := D₂.existsUnique_mem_cell x
    exact ⟨B₁ ∩ B₂, ⟨B₁, hB₁, B₂, hB₂, rfl, ⟨x, hx₁, hx₂⟩⟩, hx₁, hx₂⟩

/-- Countable measurable partitions form an upper semilattice (`SemilatticeSup`) under
refinement (Section 4.2, line 465 of `arXiv:2309.06913`). -/
instance instSemilatticeSup : SemilatticeSup (CountableMeasurablePartition X) where
  sup := CountableMeasurablePartition.sup
  le_sup_left D₁ D₂ := by
    rintro C ⟨B₁, hB₁, B₂, _, rfl, _⟩
    exact ⟨B₁, hB₁, Set.inter_subset_left⟩
  le_sup_right D₁ D₂ := by
    rintro C ⟨B₁, _, B₂, hB₂, rfl, _⟩
    exact ⟨B₂, hB₂, Set.inter_subset_right⟩
  sup_le D₁ D₂ E h1 h2 := by
    intro C hC
    obtain ⟨B₁, hB₁, hCB₁⟩ := h1 C hC
    obtain ⟨B₂, hB₂, hCB₂⟩ := h2 C hC
    have hsub : C ⊆ B₁ ∩ B₂ := Set.subset_inter hCB₁ hCB₂
    exact ⟨B₁ ∩ B₂, ⟨B₁, hB₁, B₂, hB₂, rfl, (E.nonempty C hC).mono hsub⟩, hsub⟩

/-- The coarsest (trivial) partition of `X`, containing `Set.univ` iff `X` is nonempty. -/
def bot : CountableMeasurablePartition X where
  cells := {B | B = Set.univ ∧ B.Nonempty}
  countable := (Set.countable_singleton Set.univ).mono fun _ h ↦ h.1
  measurable := by rintro _ ⟨rfl, _⟩; exact MeasurableSet.univ
  nonempty := fun _ h ↦ h.2
  pairwiseDisjoint := by rintro _ ⟨rfl, _⟩ _ ⟨rfl, _⟩ hne; exact (hne rfl).elim
  sUnion_eq_univ := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨Set.univ, ⟨rfl, ⟨x, trivial⟩⟩, trivial⟩

/-- `CountableMeasurablePartition X` has a least element `⊥` (the trivial partition). -/
instance instOrderBot : OrderBot (CountableMeasurablePartition X) where
  bot := CountableMeasurablePartition.bot
  bot_le D B hB := by
    refine ⟨Set.univ, ?_, Set.subset_univ B⟩
    show Set.univ ∈ bot.cells
    exact ⟨rfl, (D.nonempty B hB).mono (Set.subset_univ B)⟩

instance instInhabited : Inhabited (CountableMeasurablePartition X) := ⟨⊥⟩

/-- Construct a countable measurable partition from any countable pairwise disjoint covering family
of measurable sets by discarding empty sets. -/
def ofIndexed {ι : Type*} [Countable ι] (B : ι → Set X) (hmeas : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hcover : ⋃ i, B i = Set.univ) :
    CountableMeasurablePartition X where
  cells := {C | ∃ i, B i = C ∧ C.Nonempty}
  countable := by
    refine (Set.countable_range B).mono ?_
    rintro C ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  measurable := by rintro C ⟨i, rfl, _⟩; exact hmeas i
  nonempty := fun _ ⟨_, _, hne⟩ ↦ hne
  pairwiseDisjoint := by
    rintro C ⟨i, rfl, _⟩ C' ⟨j, rfl, _⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg B h)
    exact hdisj hij
  sUnion_eq_univ := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ i, B i := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨B i, ⟨i, rfl, ⟨x, hi⟩⟩, hi⟩

/-- Membership characterization for cells of `ofIndexed`. -/
theorem mem_ofIndexed_cells_iff {ι : Type*} [Countable ι] {B : ι → Set X}
    {hmeas : ∀ i, MeasurableSet (B i)} {hdisj : Pairwise (Function.onFun Disjoint B)}
    {hcover : ⋃ i, B i = Set.univ} {C : Set X} :
    C ∈ (ofIndexed B hmeas hdisj hcover).cells ↔ ∃ i, B i = C ∧ C.Nonempty :=
  Iff.rfl

/-- The binary measurable partition `{A, Aᶜ}` (keeping only nonempty pieces). -/
def ofMeasurableSet {A : Set X} (hA : MeasurableSet A) : CountableMeasurablePartition X :=
  ofIndexed (fun b : Bool ↦ if b then A else Aᶜ)
    (fun b ↦ by cases b <;> simp [hA, hA.compl])
    (fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂
      · exact (h rfl).elim
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact (h rfl).elim)
    (by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ∈ A
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩)

/-- Every cell of a refinement of `ofMeasurableSet hA` is either a subset of `A` or disjoint
from `A`. -/
theorem subset_or_disjoint_of_ofMeasurableSet_le {A : Set X} (hA : MeasurableSet A)
    {D : CountableMeasurablePartition X} (hD : ofMeasurableSet hA ≤ D) {B : Set X}
    (hB : B ∈ D.cells) :
    B ⊆ A ∨ Disjoint B A := by
  obtain ⟨C, hC, hBC⟩ := hD B hB
  rcases hC with ⟨b, rfl, _⟩
  cases b
  · exact Or.inr (Set.disjoint_of_subset_left hBC disjoint_compl_left)
  · exact Or.inl hBC

/-- The union `F_D = ⋃ {B ∈ D | μ B > 0}` of positive-measure cells (equation `eq:fd`,
line 502 of `arXiv:2309.06913`). -/
def posUnion (μ : Measure X) (D : CountableMeasurablePartition X) : Set X :=
  ⋃₀ {B ∈ D.cells | 0 < μ B}

/-- Membership characterization for `posUnion μ D`. -/
theorem mem_posUnion_iff {μ : Measure X} {D : CountableMeasurablePartition X} {s : X} :
    s ∈ D.posUnion μ ↔ ∃ B ∈ D.cells, 0 < μ B ∧ s ∈ B := by
  unfold posUnion
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq, and_assoc]

/-- `posUnion μ D` is measurable. -/
@[measurability]
theorem measurableSet_posUnion (μ : Measure X) (D : CountableMeasurablePartition X) :
    MeasurableSet (D.posUnion μ) := by
  refine MeasurableSet.sUnion (D.countable.mono fun _ h ↦ h.1) ?_
  intro B hB
  exact D.measurable B hB.1

/-- `posUnion μ D` has full `μ`-measure: `μ (D.posUnion μ)ᶜ = 0` (Section 5, line 506 of
`arXiv:2309.06913`). -/
theorem measure_posUnion_compl (μ : Measure X) (D : CountableMeasurablePartition X) :
    μ (D.posUnion μ)ᶜ = 0 := by
  have hsub : (D.posUnion μ)ᶜ ⊆ ⋃₀ {B ∈ D.cells | μ B = 0} := by
    intro x hx
    obtain ⟨B, ⟨hB, hxB⟩, _⟩ := D.existsUnique_mem_cell x
    refine Set.mem_sUnion.mpr ⟨B, ⟨hB, ?_⟩, hxB⟩
    by_contra hne
    exact hx (Set.mem_sUnion.mpr ⟨B, ⟨hB, pos_iff_ne_zero.mpr hne⟩, hxB⟩)
  refine measure_mono_null hsub ?_
  have : Countable {B // B ∈ D.cells ∧ μ B = 0} :=
    (D.countable.mono (s₁ := {B | B ∈ D.cells ∧ μ B = 0}) fun _ h ↦ h.1).to_subtype
  have hEq : ⋃₀ {B ∈ D.cells | μ B = 0} = ⋃ B : {B // B ∈ D.cells ∧ μ B = 0}, B.1 := by
    ext x
    simp
  rw [hEq]
  exact measure_iUnion_null fun B ↦ B.2.2

/-- Refining a partition shrinks `posUnion μ D`: if `D₁ ≤ D₂` then
`D₂.posUnion μ ⊆ D₁.posUnion μ` (Section 5, line 551 of `arXiv:2309.06913`). -/
theorem posUnion_antitone (μ : Measure X) {D₁ D₂ : CountableMeasurablePartition X}
    (h : D₁ ≤ D₂) :
    D₂.posUnion μ ⊆ D₁.posUnion μ := by
  intro x hx
  obtain ⟨B₂, ⟨hB₂, hpos₂⟩, hx₂⟩ := Set.mem_sUnion.mp hx
  obtain ⟨B₁, hB₁, hsub⟩ := h B₂ hB₂
  exact Set.mem_sUnion.mpr ⟨B₁, ⟨hB₁, lt_of_lt_of_le hpos₂ (measure_mono hsub)⟩, hsub hx₂⟩

/-- Countable additivity of a measure over the cells of a partition `D`. -/
theorem tsum_measure_cells (μ : Measure X) (D : CountableMeasurablePartition X) (A : Set X) :
    (∑' B : D.cells, μ (A ∩ B.1)) = μ A := by
  have : Countable D.cells := D.countable.to_subtype
  have hmeas : ∀ B : D.cells, MeasurableSet B.1 := fun B ↦ D.measurable B.1 B.2
  have hunion_cells : (⋃ B : D.cells, B.1) = Set.univ := by
    rw [Set.iUnion_coe_set, ← Set.sUnion_eq_biUnion, D.sUnion_eq_univ]
  have hunion : (⋃ B : D.cells, A ∩ B.1) = A := by
    rw [← Set.inter_iUnion, hunion_cells, Set.inter_univ]
  have hEq : μ (⋃ B : D.cells, A ∩ B.1) = ∑' B : D.cells, μ (A ∩ B.1) := by
    have h1 : μ (⋃ B : D.cells, A ∩ B.1) = (μ.restrict A) (⋃ B : D.cells, B.1) := by
      rw [Measure.restrict_apply (by rw [hunion_cells]; exact MeasurableSet.univ),
        hunion, hunion_cells, Set.univ_inter]
    have h2 : (μ.restrict A) (⋃ B : D.cells, B.1) = ∑' B : D.cells, (μ.restrict A) B.1 := by
      refine measure_iUnion ?_ hmeas
      intro B₁ B₂ hne
      exact D.pairwiseDisjoint B₁.2 B₂.2 (fun h ↦ hne (Subtype.ext h))
    rw [h1, h2]
    refine tsum_congr fun B ↦ ?_
    rw [Measure.restrict_apply (hmeas B), Set.inter_comm]
  rw [← hEq, hunion]

/-- Summing `μ (A ∩ B)` over cells `B ∈ D` with `0 < μ B` equals `μ A`. -/
theorem tsum_measure_pos_cells (μ : Measure X) (D : CountableMeasurablePartition X) (A : Set X) :
    (∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, μ (A ∩ B.1)) = μ A := by
  have : Countable D.cells := D.countable.to_subtype
  have hsub := tsum_measure_cells μ D A
  let f : D.cells → ℝ≥0∞ := fun B ↦ μ (A ∩ B.1)
  have hzero : ∀ B : D.cells, ¬ (0 < μ B.1) → f B = 0 := by
    intro B hnot
    have hB0 : μ B.1 = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    exact measure_mono_null Set.inter_subset_right hB0
  rw [← hsub]
  let e : {B // B ∈ D.cells ∧ 0 < μ B} ≃ {B : D.cells // 0 < μ B.1} :=
    { toFun := fun B ↦ ⟨⟨B.1, B.2.1⟩, B.2.2⟩
      invFun := fun B ↦ ⟨B.1.1, B.1.2, B.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, μ (A ∩ B.1)
      = ∑' B : {B : D.cells // 0 < μ B.1}, f B.1 :=
        e.tsum_eq (fun B : {B : D.cells // 0 < μ B.1} ↦ f B.1)
    _ = ∑' B : D.cells, f B := by
        classical
        refine tsum_subtype_eq_of_support_subset (s := {B : D.cells | 0 < μ B.1}) ?_
        intro B hB
        by_contra hnot
        exact hB (hzero B hnot)

end CountableMeasurablePartition

end Partitions

end Papers.arxiv_2309_06913
