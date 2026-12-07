module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.StickBreaking
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.SetAlgebra
public import Papers.arxiv_2305_10083.Model

import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Exchangeability.ConditionallyIID.Moments

/-!
# Total-Variation Supremum Distance, Kernel Stick-Breaking Measures, and Pólya Sequences

This module defines the supremum total-variation distance `tvSupDist` between measures used in
Sariev and Savov (`arXiv:2305.10083v4`) and proves its reduction to a countable generating set
algebra and joint Giry measurability on countably generated spaces, defines
`kernelStickBreakingMeasure` driven by Sethuraman stick proportions, and proves the converse
Blackwell–MacQueen characterization
(`isMVPS_polya_of_isDirichletProcess_of_conditionallyIIDWith`) together with shared finite-product
and rectangle conditional-expectation helpers used by `StickBreakingLimit`.

## Main declarations

- `Papers.arxiv_2305_10083.tvSupDist`, `tvSupDist_eq_iSup_generateSetAlgebra`,
  `measurable_tvSupDist_probabilityMeasure`: total-variation supremum distance, countable
  generating-algebra reduction, and joint Giry measurability.
- `Papers.arxiv_2305_10083.kernelStickBreakingMeasure`, `measurable_kernelStickBreakingMeasure`,
  `ae_isProbabilityMeasure_kernelStickBreakingMeasure`: kernel stick-breaking superposition
  $\sum_{j=0}^\infty w_j(v) K_{z_j}$, Giry measurability, and almost-sure probability realizations.
- `Papers.arxiv_2305_10083.isMVPS_polya_of_isDirichletProcess_of_conditionallyIIDWith`:
  converse Blackwell–MacQueen characterization of Pólya sequences (`R = Kernel.id`).

## Source correspondence

- Section 2.2, Example 2.2 (lines 178–193) and Section 3.1, Theorem 3.9 (lines 249–255) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_10083

/-! ### 1. Total Variation Supremum Distance and Giry Measurability -/

section TotalVariationSup

variable {𝕏 : Type*} [m𝕏 : MeasurableSpace 𝕏]

/-- The **total-variation supremum distance** $\sup_{B \in \mathcal{X}} |\mu_1(B) - \mu_2(B)|$
between two measures on $(\mathbb{X}, \mathcal{X})$, evaluated via `Measure.real`. -/
def tvSupDist (μ₁ μ₂ : Measure 𝕏) : ℝ :=
  sSup { r : ℝ | ∃ B : Set 𝕏, MeasurableSet B ∧ r = |μ₁.real B - μ₂.real B| }

/-- Unfolding formula for `tvSupDist`. -/
lemma tvSupDist_def (μ₁ μ₂ : Measure 𝕏) :
    tvSupDist μ₁ μ₂ =
      sSup { r : ℝ | ∃ B : Set 𝕏, MeasurableSet B ∧ r = |μ₁.real B - μ₂.real B| } := by rfl

private lemma tvSupDist_set_nonempty (μ₁ μ₂ : Measure 𝕏) :
    { r : ℝ | ∃ B : Set 𝕏, MeasurableSet B ∧ r = |μ₁.real B - μ₂.real B| }.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩

private lemma tvSupDist_set_bddAbove (μ₁ μ₂ : Measure 𝕏) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] :
    BddAbove { r : ℝ | ∃ B : Set 𝕏, MeasurableSet B ∧ r = |μ₁.real B - μ₂.real B| } := by
  refine ⟨μ₁.real Set.univ + μ₂.real Set.univ, fun _ ⟨B, _, hr⟩ ↦ ?_⟩
  rw [hr, abs_le]
  exact ⟨by linarith [measureReal_nonneg (μ := μ₁) (s := B),
      measureReal_nonneg (μ := μ₁) (s := Set.univ),
      measureReal_mono (μ := μ₂) (Set.subset_univ B)],
    by linarith [measureReal_nonneg (μ := μ₂) (s := B),
      measureReal_nonneg (μ := μ₂) (s := Set.univ),
      measureReal_mono (μ := μ₁) (Set.subset_univ B)]⟩

/-- Nonnegativity of `tvSupDist`. -/
lemma tvSupDist_nonneg (μ₁ μ₂ : Measure 𝕏) : 0 ≤ tvSupDist μ₁ μ₂ := by
  rw [tvSupDist_def]; exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Zero self-distance for `tvSupDist`. -/
@[simp]
lemma tvSupDist_self (μ : Measure 𝕏) : tvSupDist μ μ = 0 := by
  rw [tvSupDist_def, show { r : ℝ | ∃ B : Set 𝕏, MeasurableSet B ∧ r = |μ.real B - μ.real B| } =
    {0} by ext r; simp only [sub_self, abs_zero, mem_ofPred_eq, mem_singleton_iff]
           exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨∅, MeasurableSet.empty, hr⟩⟩, csSup_singleton]

/-- Symmetry of `tvSupDist`. -/
lemma tvSupDist_comm (μ₁ μ₂ : Measure 𝕏) : tvSupDist μ₁ μ₂ = tvSupDist μ₂ μ₁ := by
  rw [tvSupDist_def, tvSupDist_def]; congr 1; ext r
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [abs_sub_comm]

/-- Pointwise upper bound on $|\mu_1(B) - \mu_2(B)|$ by `tvSupDist μ₁ μ₂` for finite measures. -/
lemma abs_measureReal_sub_le_tvSupDist {μ₁ μ₂ : Measure 𝕏} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {B : Set 𝕏} (hB : MeasurableSet B) :
    |μ₁.real B - μ₂.real B| ≤ tvSupDist μ₁ μ₂ :=
  le_csSup (tvSupDist_set_bddAbove μ₁ μ₂) ⟨B, hB, rfl⟩

/-- Upper-bound characterization of `tvSupDist` for finite measures. -/
lemma tvSupDist_le_iff {μ₁ μ₂ : Measure 𝕏} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {c : ℝ} (hc : 0 ≤ c) :
    tvSupDist μ₁ μ₂ ≤ c ↔ ∀ B : Set 𝕏, MeasurableSet B → |μ₁.real B - μ₂.real B| ≤ c := by
  have _ := hc
  rw [tvSupDist_def, csSup_le_iff (tvSupDist_set_bddAbove μ₁ μ₂) (tvSupDist_set_nonempty μ₁ μ₂)]
  exact ⟨fun h B hB ↦ h _ ⟨B, hB, rfl⟩, fun h _ ⟨B, hB, hr⟩ ↦ hr ▸ h B hB⟩

/-- Triangle inequality for `tvSupDist` on finite measures. -/
lemma tvSupDist_triangle (μ₁ μ₂ μ₃ : Measure 𝕏) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure μ₃] :
    tvSupDist μ₁ μ₃ ≤ tvSupDist μ₁ μ₂ + tvSupDist μ₂ μ₃ := by
  rw [tvSupDist_le_iff (add_nonneg (tvSupDist_nonneg _ _) (tvSupDist_nonneg _ _))]
  exact fun _ hB ↦ (abs_sub_le _ _ _).trans
    (add_le_add (abs_measureReal_sub_le_tvSupDist hB) (abs_measureReal_sub_le_tvSupDist hB))

/-- For probability measures $\mu_1, \mu_2$, `tvSupDist μ₁ μ₂ ≤ 1`. -/
lemma tvSupDist_le_one (μ₁ μ₂ : Measure 𝕏) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvSupDist μ₁ μ₂ ≤ 1 := by
  rw [tvSupDist_le_iff zero_le_one]; intro B _; rw [abs_le]
  exact ⟨by linarith [measureReal_nonneg (μ := μ₁) (s := B), measureReal_le_one (μ := μ₂) (s := B)],
    by linarith [measureReal_nonneg (μ := μ₂) (s := B), measureReal_le_one (μ := μ₁) (s := B)]⟩

/-- **Scheffé / Hahn-decomposition bridge to `MeasureTheory.tvDist`**: for finite measures
$\mu_1, \mu_2$ with equal total mass, the supremum distance $\sup_B |\mu_1(B) - \mu_2(B)|$ equals
one half of Mathlib's signed-measure total variation distance `MeasureTheory.tvDist μ₁ μ₂`. -/
theorem tvSupDist_eq_half_tvDist {μ₁ μ₂ : Measure 𝕏} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : μ₁ Set.univ = μ₂ Set.univ) :
    tvSupDist μ₁ μ₂ = (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ := by
  apply le_antisymm
  · rw [tvSupDist_le_iff (mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg)]
    intro B hB
    have hetv_top : MeasureTheory.etvDist μ₁ μ₂ ≠ ∞ := MeasureTheory.etvDist_ne_top μ₁ μ₂
    have hhalf_top : MeasureTheory.etvDist μ₁ μ₂ / 2 ≠ ∞ :=
      ENNReal.div_ne_top hetv_top (by norm_num)
    have h1 : μ₁ B ≤ μ₂ B + MeasureTheory.etvDist μ₁ μ₂ / 2 :=
      (MeasureTheory.etvDist_le_two_mul_iff h).mp
        (by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]) B hB
    have h2 : μ₂ B ≤ μ₁ B + MeasureTheory.etvDist μ₁ μ₂ / 2 :=
      (MeasureTheory.etvDist_le_two_mul_iff h.symm).mp
        (by rw [MeasureTheory.etvDist_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num)])
        B hB
    have hr1 : μ₁.real B ≤ μ₂.real B + (MeasureTheory.etvDist μ₁ μ₂ / 2).toReal := by
      simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top μ₂ B) hhalf_top] using
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ₂ B, hhalf_top⟩) h1
    have hr2 : μ₂.real B ≤ μ₁.real B + (MeasureTheory.etvDist μ₁ μ₂ / 2).toReal := by
      simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top μ₁ B) hhalf_top] using
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ₁ B, hhalf_top⟩) h2
    have hdiv : (MeasureTheory.etvDist μ₁ μ₂ / 2).toReal =
        (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ := by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, MeasureTheory.tvDist]
      ring
    rw [hdiv] at hr1 hr2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hbound : ∀ A, MeasurableSet A →
        μ₁ A ≤ μ₂ A + ENNReal.ofReal (tvSupDist μ₁ μ₂) := fun A hA ↦ by
      have hle : μ₁.real A ≤ μ₂.real A + tvSupDist μ₁ μ₂ := by
        linarith [(le_abs_self _).trans (abs_measureReal_sub_le_tvSupDist (μ₁ := μ₁) (μ₂ := μ₂) hA)]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ A),
        ← ENNReal.ofReal_toReal (measure_ne_top μ₂ A), ← measureReal_def, ← measureReal_def,
        ← ENNReal.ofReal_add measureReal_nonneg (tvSupDist_nonneg μ₁ μ₂)]
      exact ENNReal.ofReal_le_ofReal hle
    have hetv := (MeasureTheory.etvDist_le_two_mul_iff h).mpr hbound
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (tvSupDist_nonneg μ₁ μ₂)] at hr
    change MeasureTheory.tvDist μ₁ μ₂ ≤ 2 * tvSupDist μ₁ μ₂ at hr
    linarith

/-- For probability measures $\mu_1, \mu_2$, `tvSupDist μ₁ μ₂` equals one half of
`MeasureTheory.tvDist μ₁ μ₂`. -/
theorem tvSupDist_eq_half_tvDist_of_isProbabilityMeasure (μ₁ μ₂ : Measure 𝕏)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvSupDist μ₁ μ₂ = (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ :=
  tvSupDist_eq_half_tvDist (measure_univ.trans measure_univ.symm)

/-- Convergence in `tvSupDist` implies setwise convergence of `Measure.real` on measurable sets. -/
theorem tendsto_measureReal_of_tendsto_tvSupDist {ι : Type*} {l : Filter ι}
    {νs : ι → Measure 𝕏} {μ : Measure 𝕏} [∀ i, IsFiniteMeasure (νs i)] [IsFiniteMeasure μ]
    (h : Tendsto (fun i ↦ tvSupDist (νs i) μ) l (nhds 0)) {B : Set 𝕏} (hB : MeasurableSet B) :
    Tendsto (fun i ↦ (νs i).real B) l (nhds (μ.real B)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun _ ↦ by simpa only [Real.norm_eq_abs] using abs_measureReal_sub_le_tvSupDist hB) h

private lemma abs_measureReal_sub_le_symmDiff (η : Measure 𝕏) [IsFiniteMeasure η]
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |η.real A - η.real B| ≤ η.real (symmDiff A B) := by
  have h1 : η.real (A \ B) + η.real (A ∩ B) = η.real A := measureReal_sdiff_add_inter hB
  have h2 : η.real (B \ A) + η.real (A ∩ B) = η.real B := by
    simpa [Set.inter_comm] using measureReal_sdiff_add_inter (μ := η) (s := B) hA
  rw [symmDiff_def, measureReal_union disjoint_sdiff_sdiff (hB.diff hA), abs_le]
  exact ⟨by linarith [measureReal_nonneg (μ := η) (s := A \ B)],
    by linarith [measureReal_nonneg (μ := η) (s := B \ A)]⟩

omit m𝕏 in
private lemma symmDiff_biUnion_subset {ι : Type*} (s : Finset ι) (A B : ι → Set 𝕏) :
    symmDiff (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ⊆ ⋃ i ∈ s, symmDiff (A i) (B i) := fun _ hx ↦ by
  simp only [symmDiff_def, mem_union, Set.mem_sdiff, mem_iUnion] at hx ⊢
  rcases hx with ⟨⟨i, hi, hAi⟩, hnotB⟩ | ⟨⟨i, hi, hBi⟩, hnotA⟩
  · exact ⟨i, hi, Or.inl ⟨hAi, fun hBi ↦ hnotB ⟨i, hi, hBi⟩⟩⟩
  · exact ⟨i, hi, Or.inr ⟨hBi, fun hAi ↦ hnotA ⟨i, hi, hAi⟩⟩⟩

private lemma exists_generateSetAlgebra_symmDiff_lt [CountablyGenerated 𝕏]
    (η : Measure 𝕏) [IsFiniteMeasure η] {B : Set 𝕏} (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ generateSetAlgebra (countableGeneratingSet 𝕏), η.real (symmDiff A B) < ε := by
  let 𝒜 : Set (Set 𝕏) := generateSetAlgebra (countableGeneratingSet 𝕏)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  let mApprox : MeasurableSpace 𝕏 :=
    { MeasurableSet' := fun S ↦ MeasurableSet S ∧ ∀ δ > 0, ∃ A ∈ 𝒜, η.real (symmDiff A S) < δ
      measurableSet_empty := ⟨MeasurableSet.empty, fun _ hδ ↦ ⟨∅, h𝒜.empty_mem, by simpa⟩⟩
      measurableSet_compl := fun S ⟨hSm, hSapp⟩ ↦ ⟨hSm.compl, fun δ hδ ↦ by
        obtain ⟨A, hA, hlt⟩ := hSapp δ hδ
        refine ⟨Aᶜ, h𝒜.compl_mem hA, ?_⟩
        rwa [show symmDiff Aᶜ Sᶜ = symmDiff A S by
          ext; simp only [symmDiff_def, mem_union, Set.mem_sdiff, mem_compl_iff]; tauto]⟩
      measurableSet_iUnion := fun f hf ↦ by
        refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun δ hδ ↦ ?_⟩
        let U : Set 𝕏 := ⋃ n, f n
        let UN (N : ℕ) : Set 𝕏 := ⋃ n ∈ Finset.range N, f n
        have hUN_union : (⋃ N, UN N) = U := by
          ext; simp only [UN, U, mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
        have htend_real : Tendsto (fun N ↦ η.real (UN N)) atTop (nhds (η.real U)) := by
          simp_rw [measureReal_def]
          exact (ENNReal.tendsto_toReal (measure_ne_top η U)).comp (hUN_union ▸
            tendsto_measure_iUnion_atTop fun _ _ hMN ↦
              Set.biUnion_mono (Finset.range_mono hMN) fun _ _ ↦ Subset.rfl)
        have htend_diff : Tendsto (fun N ↦ η.real (U \ UN N)) atTop (nhds 0) := by
          rw [show (fun N ↦ η.real (U \ UN N)) = fun N ↦ η.real U - η.real (UN N) by
            ext N; have hadd := measureReal_sdiff_add_inter (μ := η) (s := U)
              ((Finset.range N).measurableSet_biUnion fun n _ ↦ (hf n).1)
            rw [Set.inter_eq_self_of_subset_right (hUN_union ▸ subset_iUnion UN N)] at hadd
            linarith, ← sub_self (η.real U)]
          exact tendsto_const_nhds.sub htend_real
        obtain ⟨N, hN⟩ := (tendsto_order.mp htend_diff).2 (δ / 2) (half_pos hδ) |>.exists
        choose A hA_mem hA_lt using fun n ↦ (hf n).2 ((δ / 2) / (N + 1 : ℝ)) (by positivity)
        let AN : Set 𝕏 := ⋃ n ∈ Finset.range N, A n
        refine ⟨AN, h𝒜.biUnion_mem (Finset.range N) fun n _ ↦ hA_mem n, ?_⟩
        have hUN_sub : UN N ⊆ U := hUN_union ▸ subset_iUnion UN N
        have hsymm_UN : symmDiff (UN N) U = U \ UN N := by
          ext; simp only [symmDiff_def, mem_union, Set.mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ (h2 (hUN_sub h1)).elim) id, Or.inr⟩
        have hle1 : η.real (symmDiff AN (UN N)) ≤ δ / 2 := by
          have hleN : (N : ℝ) / (N + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          refine (measureReal_mono (symmDiff_biUnion_subset (Finset.range N) A f)
            (measure_ne_top η _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
          refine (Finset.sum_le_sum fun n _ ↦ (hA_lt n).le).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show (N : ℝ) * (δ / 2 / (N + 1 : ℝ)) = ((N : ℝ) / (N + 1 : ℝ)) * (δ / 2) by ring]
          nlinarith
        exact ((measureReal_mono (hsymm_UN ▸ symmDiff_triangle AN (UN N) U)
          (measure_ne_top η _)).trans (measureReal_union_le _ _)).trans_lt
          ((add_lt_add_of_le_of_lt hle1 hN).trans_eq (add_halves δ)) }
  have hle : m𝕏 ≤ mApprox := by
    rw [← @generateFrom_countableGeneratingSet 𝕏 m𝕏 _]
    exact MeasurableSpace.generateFrom_le fun C hC ↦
      ⟨@measurableSet_countableGeneratingSet 𝕏 m𝕏 _ C hC, fun _ hδ ↦
        ⟨C, self_subset_generateSetAlgebra hC, by simpa⟩⟩
  exact (hle B hB).2 ε hε

/-- On a countably generated space, `tvSupDist` equals the supremum over
`generateSetAlgebra (countableGeneratingSet 𝕏)`. -/
theorem tvSupDist_eq_iSup_generateSetAlgebra [CountablyGenerated 𝕏]
    (μ₁ μ₂ : Measure 𝕏) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    tvSupDist μ₁ μ₂ =
      ⨆ A : generateSetAlgebra (countableGeneratingSet 𝕏), |μ₁.real A.1 - μ₂.real A.1| := by
  let 𝒜 := generateSetAlgebra (countableGeneratingSet 𝕏)
  have : Nonempty 𝒜 := ⟨⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩⟩
  have h𝒜_meas (A : 𝒜) : MeasurableSet A.1 := by
    rw [← generateFrom_countableGeneratingSet (α := 𝕏), ← generateFrom_generateSetAlgebra_eq]
    exact MeasurableSpace.measurableSet_generateFrom A.2
  have hbdd : BddAbove (Set.range fun A : 𝒜 ↦ |μ₁.real A.1 - μ₂.real A.1|) :=
    ⟨tvSupDist μ₁ μ₂, fun _ ⟨A, hr⟩ ↦ hr ▸ abs_measureReal_sub_le_tvSupDist (h𝒜_meas A)⟩
  refine le_antisymm ?_ (ciSup_le fun A ↦ abs_measureReal_sub_le_tvSupDist (h𝒜_meas A))
  rw [tvSupDist_le_iff ((abs_nonneg _).trans
    (le_ciSup hbdd ⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩))]
  intro B hB; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨A, hA_mem, hA_lt⟩ := exists_generateSetAlgebra_symmDiff_lt (μ₁ + μ₂) hB hε
  have hAm : MeasurableSet A := h𝒜_meas ⟨A, hA_mem⟩
  have hsum_real : (μ₁ + μ₂).real (symmDiff A B) =
      μ₁.real (symmDiff A B) + μ₂.real (symmDiff A B) := by
    simp [measureReal_def, ENNReal.toReal_add (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)]
  have h := abs_sub_abs_le_abs_sub (μ₁.real B - μ₂.real B) (μ₁.real A - μ₂.real A)
  have h' := abs_add_le (μ₁.real B - μ₁.real A) (μ₂.real A - μ₂.real B)
  rw [show (μ₁.real B - μ₂.real B) - (μ₁.real A - μ₂.real A) =
    (μ₁.real B - μ₁.real A) + (μ₂.real A - μ₂.real B) by ring] at h
  rw [abs_sub_comm (μ₁.real B)] at h'
  linarith [abs_measureReal_sub_le_symmDiff μ₁ hAm hB, abs_measureReal_sub_le_symmDiff μ₂ hAm hB,
    le_ciSup hbdd ⟨A, hA_mem⟩]

/-- Measurability of `a ↦ tvSupDist (f a) (g a)` for measurable finite-measure-valued maps on a
countably generated space. -/
theorem measurable_tvSupDist_of_measurable [CountablyGenerated 𝕏] {α : Type*}
    [MeasurableSpace α] {f g : α → Measure 𝕏} (hf : Measurable f) (hg : Measurable g)
    (hf_fin : ∀ a, IsFiniteMeasure (f a)) (hg_fin : ∀ a, IsFiniteMeasure (g a)) :
    Measurable fun a ↦ tvSupDist (f a) (g a) := by
  let 𝒜 := generateSetAlgebra (countableGeneratingSet 𝕏)
  have : Countable 𝒜 :=
    (countable_generateSetAlgebra countable_countableGeneratingSet).to_subtype
  have h𝒜_meas (A : 𝒜) : MeasurableSet A.1 := by
    rw [← generateFrom_countableGeneratingSet (α := 𝕏), ← generateFrom_generateSetAlgebra_eq]
    exact MeasurableSpace.measurableSet_generateFrom A.2
  rw [show (fun a ↦ tvSupDist (f a) (g a)) =
      fun a ↦ (⨆ A : 𝒜, ENNReal.ofReal |(f a).real A.1 - (g a).real A.1|).toReal by
    ext a; have := hf_fin a; have := hg_fin a
    rw [tvSupDist_eq_iSup_generateSetAlgebra, ENNReal.toReal_iSup fun _ ↦ ENNReal.ofReal_ne_top]
    congr 1; ext; exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm]
  exact ENNReal.measurable_toReal.comp (Measurable.iSup fun A ↦ ENNReal.measurable_ofReal.comp
    (((ENNReal.measurable_toReal.comp ((Measure.measurable_coe (h𝒜_meas A)).comp hf)).sub
      (ENNReal.measurable_toReal.comp ((Measure.measurable_coe (h𝒜_meas A)).comp hg))).norm))

/-- Joint Giry measurability of `tvSupDist` on `ProbabilityMeasure 𝕏 × ProbabilityMeasure 𝕏`. -/
theorem measurable_tvSupDist_probabilityMeasure [CountablyGenerated 𝕏] :
    Measurable fun p : ProbabilityMeasure 𝕏 × ProbabilityMeasure 𝕏 ↦
      tvSupDist (p.1 : Measure 𝕏) (p.2 : Measure 𝕏) :=
  measurable_tvSupDist_of_measurable (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp measurable_snd) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

end TotalVariationSup

/-! ### 2. Kernel Stick-Breaking Random Measure -/

section KernelStickBreaking

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

/-- The **kernel stick-breaking measure** $\sum_{j=0}^\infty w_j(v)\, K_{z_j}$ associated to a
transition kernel $K$, stick proportions $v : \mathbb{N} \to \mathbb{R}$, and atoms
$z : \mathbb{N} \to \mathbb{X}$. -/
def kernelStickBreakingMeasure (K : Kernel 𝕏 𝕏) (v : ℕ → ℝ) (z : ℕ → 𝕏) : Measure 𝕏 :=
  Measure.sum fun j ↦ ENNReal.ofReal (ProbabilityTheory.sethuramanWeight v j) • K (z j)

/-- Unfolding formula for `kernelStickBreakingMeasure`. -/
lemma kernelStickBreakingMeasure_def (K : Kernel 𝕏 𝕏) (v : ℕ → ℝ) (z : ℕ → 𝕏) :
    kernelStickBreakingMeasure K v z =
      Measure.sum fun j ↦ ENNReal.ofReal (ProbabilityTheory.sethuramanWeight v j) • K (z j) := by
  rfl

/-- Evaluation of `kernelStickBreakingMeasure` on a measurable set $B$. -/
@[simp, grind =]
lemma kernelStickBreakingMeasure_apply (K : Kernel 𝕏 𝕏) (v : ℕ → ℝ) (z : ℕ → 𝕏)
    {B : Set 𝕏} (hB : MeasurableSet B) :
    kernelStickBreakingMeasure K v z B =
      ∑' j, ENNReal.ofReal (ProbabilityTheory.sethuramanWeight v j) * K (z j) B := by
  simp [kernelStickBreakingMeasure, Measure.sum_apply _ hB, smul_apply, smul_eq_mul]

/-- For `Kernel.id`, `kernelStickBreakingMeasure` coincides with `sethuramanMeasure`. -/
@[simp]
theorem kernelStickBreakingMeasure_id_eq_sethuramanMeasure (v : ℕ → ℝ) (z : ℕ → 𝕏) :
    kernelStickBreakingMeasure Kernel.id v z = ProbabilityTheory.sethuramanMeasure v z := by
  ext B hB
  rw [kernelStickBreakingMeasure_apply _ _ _ hB, ProbabilityTheory.sethuramanMeasure_apply _ _ hB]
  exact tsum_congr fun _ ↦ by rw [Kernel.id_apply, Measure.dirac_apply' _ hB]

/-- Joint Giry measurability of `(v, z) ↦ kernelStickBreakingMeasure K v z`. -/
@[fun_prop]
theorem measurable_kernelStickBreakingMeasure (K : Kernel 𝕏 𝕏) :
    Measurable fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦ kernelStickBreakingMeasure K p.1 p.2 := by
  refine Measure.measurable_measure.mpr fun B hB ↦ ?_
  simp_rw [kernelStickBreakingMeasure_apply K _ _ hB]
  exact Measurable.tsum fun j ↦ (ENNReal.measurable_ofReal.comp
    ((ProbabilityTheory.measurable_sethuramanWeight j).comp measurable_fst)).mul
    ((K.measurable_coe hB).comp ((measurable_pi_apply j).comp measurable_snd))

/-- Pointwise probability-measure criterion for `kernelStickBreakingMeasure`. -/
lemma isProbabilityMeasure_kernelStickBreakingMeasure (K : Kernel 𝕏 𝕏) [IsMarkovKernel K]
    {v : ℕ → ℝ} (hv : ∀ j, v j ∈ Icc (0 : ℝ) 1)
    (hsum : HasSum (ProbabilityTheory.sethuramanWeight v) 1) (z : ℕ → 𝕏) :
    IsProbabilityMeasure (kernelStickBreakingMeasure K v z) := by
  refine ⟨?_⟩
  rw [kernelStickBreakingMeasure_apply K v z MeasurableSet.univ]
  have h1 (j : ℕ) : K (z j) Set.univ = 1 := by
    have := IsMarkovKernel.isProbabilityMeasure (κ := K) (z j); exact measure_univ
  simp only [h1, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (ProbabilityTheory.sethuramanWeight_nonneg hv) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

/-- Almost-sure probability-measure realization of `kernelStickBreakingMeasure` under mutually
independent $\mathrm{Beta}(1, c)$ stick proportions ($c > 0$) and a Markov kernel $K$. -/
theorem ae_isProbabilityMeasure_kernelStickBreakingMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    (K : Kernel 𝕏 𝕏) [IsMarkovKernel K] {c : ℝ} (hc : 0 < c)
    {V : ℕ → Ω → ℝ} (hVi : iIndepFun V P)
    (hVl : ∀ j, HasLaw (V j) (betaMeasure 1 c) P) (Z : ℕ → Ω → 𝕏) :
    ∀ᵐ ω ∂P, IsProbabilityMeasure
      (kernelStickBreakingMeasure K (fun j ↦ V j ω) (fun j ↦ Z j ω)) := by
  filter_upwards [ae_all_iff.mpr fun j ↦ (ae_map_iff (hVl j).aemeasurable measurableSet_Ioo).mp
      ((hVl j).map_eq ▸ TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 c),
    ProbabilityTheory.ae_hasSum_sethuramanWeight_eq_one hc hVi hVl] with ω h01 hsum
  exact isProbabilityMeasure_kernelStickBreakingMeasure K
    (fun j ↦ ⟨(h01 j).1.le, (h01 j).2.le⟩) hsum (fun j ↦ Z j ω)

end KernelStickBreaking

/-! ### 3. Dirichlet Posterior Moments and Converse Blackwell–MacQueen Characterization -/

section DirichletPosteriorMoments

private lemma prod_eval_eq_prod_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    ∀ (n : ℕ) (c : Fin n → ι),
      (∏ r : Fin n, x (c r)) = ∏ i : ι, x i ^ (∑ r : Fin n, if c r = i then 1 else 0)
  | 0, _ => by simp
  | n + 1, c => by
      rw [Fin.prod_univ_succ, prod_eval_eq_prod_pow x n (fun r ↦ c r.succ),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (c 0))]
      simp_rw [Fin.sum_univ_succ]
      let e (i : ι) : ℕ := (if c 0 = i then 1 else 0) + ∑ r : Fin n, if c r.succ = i then 1 else 0
      rw [← Finset.mul_prod_erase Finset.univ (fun i : ι ↦ x i ^ e i) (Finset.mem_univ (c 0))]
      dsimp only [e]; rw [ite_eq_left rfl, pow_add, pow_one, mul_assoc]
      congr 2; refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hi)), zero_add]

private lemma integral_prod_mul_eval_dirichletMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n : ℕ} (c : Fin n → ι) (j : ι) :
    ∫ x, (∏ r : Fin n, x (c r)) * x j ∂(TauCeti.Probability.dirichletMeasure a) =
      ((a j + ∑ r : Fin n, if c r = j then 1 else 0) / (∑ i, a i + n)) *
        ∫ x, (∏ r : Fin n, x (c r)) ∂(TauCeti.Probability.dirichletMeasure a) := by
  let k (i : ι) : ℕ := ∑ r : Fin n, if c r = i then 1 else 0
  let k' (i : ι) : ℕ := k i + if i = j then 1 else 0
  have hk_eq (x : EuclideanSpace ℝ ι) : (∏ r : Fin n, x (c r)) = ∏ i, x i ^ k i :=
    prod_eval_eq_prod_pow x n c
  have hk'_eq (x : EuclideanSpace ℝ ι) : (∏ r : Fin n, x (c r)) * x j = ∏ i, x i ^ k' i := by
    rw [hk_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ k' i) (Finset.mem_univ j)]
    have hrest : (∏ i ∈ Finset.univ.erase j, x i ^ k' i) = ∏ i ∈ Finset.univ.erase j, x i ^ k i :=
      Finset.prod_congr rfl fun i hi ↦ by
        dsimp only [k']; rw [ite_eq_right (Finset.ne_of_mem_erase hi), add_zero]
    rw [hrest]; dsimp only [k']; rw [ite_eq_left rfl, pow_add, pow_one]; ring
  have hsum_k : (∑ i, (k i : ℝ)) = n := by
    dsimp only [k]; simp_rw [Nat.cast_sum]; rw [Finset.sum_comm]; simp
  have hsum_k' : (∑ i, (k' i : ℝ)) = (n : ℝ) + 1 := by
    dsimp only [k']; simp_rw [Nat.cast_add]; rw [Finset.sum_add_distrib, hsum_k]; simp
  have hc_pos : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hden_pos : 0 < (∑ i, a i) + n := by positivity
  have haj_pos : 0 < a j + k j := add_pos_of_pos_of_nonneg (ha j) (Nat.cast_nonneg _)
  simp_rw [hk'_eq, hk_eq]
  rw [TauCeti.Probability.integral_prod_pow_dirichletMeasure ha k',
    TauCeti.Probability.integral_prod_pow_dirichletMeasure ha k, hsum_k', hsum_k,
    show (∑ i, a i) + ((n : ℝ) + 1) = ((∑ i, a i) + n) + 1 by ring,
    Real.Gamma_add_one hden_pos.ne',
    ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ Real.Gamma (a i + k' i) / Real.Gamma (a i)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ Real.Gamma (a i + k i) / Real.Gamma (a i)) (Finset.mem_univ j),
    show (∏ i ∈ Finset.univ.erase j, Real.Gamma (a i + k' i) / Real.Gamma (a i)) =
      ∏ i ∈ Finset.univ.erase j, Real.Gamma (a i + k i) / Real.Gamma (a i) from
      Finset.prod_congr rfl fun i hi ↦ by
        dsimp only [k']; rw [ite_eq_right (Finset.ne_of_mem_erase hi), add_zero],
    show Real.Gamma (a j + (k' j : ℝ)) = (a j + k j) * Real.Gamma (a j + k j) by
      dsimp only [k']; rw [ite_eq_left rfl, Nat.cast_add, Nat.cast_one, ← add_assoc,
        Real.Gamma_add_one haj_pos.ne'],
    ← show (k j : ℝ) = ∑ r : Fin n, if c r = j then (1 : ℝ) else 0 by
      dsimp only [k]; rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
  field_simp [hden_pos.ne', (Real.Gamma_pos_of_pos hden_pos).ne',
    (Real.Gamma_pos_of_pos (ha j)).ne']

private lemma integral_prod_mul_real_apply_of_isDirichletProcess {Ω 𝕏 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝕏] {P : Measure Ω} {D : Ω → Measure 𝕏} {α : Measure 𝕏}
    (hDP : ProbabilityTheory.IsDirichletProcess P D α) {n : ℕ}
    {A : Fin n → Set 𝕏} (hA : ∀ r, MeasurableSet (A r)) {B : Set 𝕏} (hB : MeasurableSet B) :
    ∫ ω, (∏ r : Fin n, (D ω).real (A r)) * (D ω).real B ∂P =
      (α.real B * ∫ ω, (∏ r : Fin n, (D ω).real (A r)) ∂P +
        ∑ r : Fin n, ∫ ω,
          (∏ r' : Fin n, (D ω).real (if r' = r then A r ∩ B else A r')) ∂P) /
        (α.real Set.univ + n) := by
  classical
  have : IsProbabilityMeasure P := hDP.isProbabilityMeasure
  have : IsFiniteMeasure α := hDP.isFiniteMeasure_base
  let I := (Fin n → Bool) × Bool
  let code : 𝕏 → I := fun x ↦ (fun r ↦ decide (x ∈ A r), decide (x ∈ B))
  have hcode : Measurable code := by
    rw [show code = fun x ↦
        (fun r ↦ if x ∈ A r then true else false, if x ∈ B then true else false) by
      ext x r <;> [by_cases hx : x ∈ A r; by_cases hx : x ∈ B] <;> simp [code, hx]]
    exact (Measurable.of_eval fun r ↦ Measurable.ite (hA r) measurable_const
      measurable_const).prodMk (Measurable.ite hB measurable_const measurable_const)
  have hDP' := hDP.map hcode
  let α' : Measure I := α.map code
  have : IsFiniteMeasure α' := hDP'.isFiniteMeasure_base
  let Ppos (u : I) : Prop := 0 < α'.real {u}
  let Ipos := {u : I // Ppos u}
  have hsum_α' : ∑ u : I, α'.real {u} = α'.real Set.univ := by
    conv_rhs => rw [show (Set.univ : Set I) = ⋃ u : I, ({u} : Set I) by ext; simp]
    exact (measureReal_iUnion_fintype (fun _ _ huv ↦ Set.disjoint_singleton.mpr huv)
      (fun u ↦ measurableSet_singleton u) fun u ↦ measure_ne_top α' {u}).symm
  have : Nonempty Ipos := by
    by_contra hne; rw [not_nonempty_iff] at hne
    have h0 : ∑ u : I, α'.real {u} = 0 := Finset.sum_eq_zero fun u _ ↦ le_antisymm
      (not_lt.mp fun hpos ↦ isEmptyElim (⟨u, hpos⟩ : Ipos)) measureReal_nonneg
    linarith [hsum_α', h0, hDP'.real_univ_pos]
  let u₀ : Ipos := Classical.arbitrary Ipos
  let proj (u : I) : Ipos := if hu : Ppos u then ⟨u, hu⟩ else u₀
  have hproj : Measurable proj := measurable_of_countable proj
  have hDP'' := hDP'.map hproj
  let α'' : Measure Ipos := α'.map proj
  have : IsFiniteMeasure α'' := hDP''.isFiniteMeasure_base
  let Nset : Set I := {u : I | ¬ Ppos u}
  have hN_null : α' Nset = 0 := by
    have hNeq : Nset = ⋃ u ∈ Finset.univ.filter (fun u ↦ ¬ Ppos u), ({u} : Set I) := by
      ext; simp [Nset]
    rw [hNeq, measure_biUnion_finset (fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv)
      (fun u _ ↦ measurableSet_singleton u)]
    exact Finset.sum_eq_zero fun u hu ↦ by_contra fun hne0 ↦
      (Finset.mem_filter.mp hu).2 (ENNReal.toReal_pos hne0 (measure_ne_top α' {u}))
  have hmap_proj_single (ν : Measure I) [IsFiniteMeasure ν] (hνN : ν Nset = 0) (v : Ipos) :
      (ν.map proj).real {v} = ν.real {v.1} := by
    rw [map_measureReal_apply hproj (measurableSet_singleton v), measureReal_def, measureReal_def]
    congr 1; symm; refine measure_eq_measure_of_null_sdiff (fun u hu ↦ ?_) ?_
    · rw [mem_singleton_iff] at hu; subst hu; simp [proj, v.2]
    · refine measure_mono_null (fun u ⟨hu_pre, hu_ne⟩ ↦ ?_) hνN
      intro hpos; rw [mem_preimage, mem_singleton_iff] at hu_pre
      dsimp only [proj] at hu_pre; rw [dite_eq_left hpos] at hu_pre
      exact hu_ne (congrArg Subtype.val hu_pre)
  have hfin_sum (ν : Measure I) [IsFiniteMeasure ν] (hνN : ν Nset = 0) (S : Set I) :
      ν.real S = ∑ v : Ipos, S.indicator (fun _ ↦ (1 : ℝ)) v.1 * (ν.map proj).real {v} := by
    have hS_eq : ν.real S = ∑ u : I, S.indicator (fun _ ↦ (1 : ℝ)) u * ν.real {u} := by
      conv_lhs => rw [show S = ⋃ u ∈ Finset.univ.filter (· ∈ S), ({u} : Set I) by ext; simp]
      rw [measureReal_biUnion_finset (fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv)
          (fun u _ ↦ measurableSet_singleton u), Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ S <;> simp [hu]
    rw [hS_eq]; symm
    refine (Finset.sum_congr rfl fun v _ ↦ by rw [hmap_proj_single ν hνN v]).trans <|
      (Finset.sum_subtype (Finset.univ.filter Ppos)
        (fun u ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u)))
        (fun u : I ↦ S.indicator (fun _ ↦ (1 : ℝ)) u * ν.real {u})).symm.trans <|
      Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦ by
        rw [Finset.mem_filter] at hu
        have h0 : ν {u} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr
          fun hp ↦ hu ⟨Finset.mem_univ u, hp⟩) hνN
        simp [measureReal_def, h0]
  have hcell_pos (v : Ipos) : 0 < α''.real {v} := (hmap_proj_single α' hN_null v).symm ▸ v.2
  have hY_law := hDP''.hasLaw_partition (fun v : Ipos ↦ measurableSet_singleton v)
    (fun _ _ hv ↦ Set.disjoint_singleton.mpr hv) (by ext; simp) hcell_pos
  let a (v : Ipos) : ℝ := α''.real {v}
  have hsum_a : ∑ v : Ipos, a v = α.real Set.univ := by
    rw [← show α''.real Set.univ = α.real Set.univ by
      rw [map_measureReal_apply hproj MeasurableSet.univ, preimage_univ,
        map_measureReal_apply hcode MeasurableSet.univ, preimage_univ],
      show (Set.univ : Set Ipos) = ⋃ v : Ipos, ({v} : Set Ipos) by ext; simp,
      measureReal_iUnion_fintype (fun _ _ hv ↦ Set.disjoint_singleton.mpr hv)
        (fun v ↦ measurableSet_singleton v) fun v ↦ measure_ne_top α'' {v}]
  let SA (r : Fin n) : Set I := {u | u.1 r = true}
  let SB : Set I := {u | u.2 = true}
  let indA (r : Fin n) (v : Ipos) : ℝ := (SA r).indicator (fun _ ↦ (1 : ℝ)) v.1
  let indB (v : Ipos) : ℝ := SB.indicator (fun _ ↦ (1 : ℝ)) v.1
  have hB_α : α.real B = ∑ v : Ipos, indB v * a v := by
    rw [← show code ⁻¹' SB = B by ext; simp [code, SB],
      ← map_measureReal_apply hcode (Set.toFinite _).measurableSet]
    exact hfin_sum α' hN_null SB
  have hae_decomp : ∀ᵐ ω ∂P,
      (∀ r : Fin n, (D ω).real (A r) =
        ∑ v : Ipos, indA r v * (((D ω).map code).map proj).real {v}) ∧
      ((D ω).real B = ∑ v : Ipos, indB v * (((D ω).map code).map proj).real {v}) ∧
      (∀ r : Fin n, (D ω).real (A r ∩ B) =
        ∑ v : Ipos, (indA r v * indB v) * (((D ω).map code).map proj).real {v}) := by
    filter_upwards [hDP'.ae_isProbabilityMeasure,
      hDP'.ae_apply_eq_zero (Set.toFinite Nset).measurableSet hN_null] with ω hprob hN0
    let _ : IsProbabilityMeasure ((D ω).map code) := hprob
    refine ⟨fun r ↦ ?_, ?_, fun r ↦ ?_⟩
    · rw [← show code ⁻¹' SA r = A r by ext; simp [code, SA],
        ← map_measureReal_apply hcode (Set.toFinite _).measurableSet]
      exact hfin_sum _ hN0 (SA r)
    · rw [← show code ⁻¹' SB = B by ext; simp [code, SB],
        ← map_measureReal_apply hcode (Set.toFinite _).measurableSet]
      exact hfin_sum _ hN0 SB
    · rw [← show code ⁻¹' (SA r ∩ SB) = A r ∩ B by ext; simp [code, SA, SB],
        ← map_measureReal_apply hcode (Set.toFinite _).measurableSet, hfin_sum _ hN0 (SA r ∩ SB)]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg (· * _) ?_
      dsimp only [indA, indB]; by_cases h1 : v.1 ∈ SA r <;> by_cases h2 : v.1 ∈ SB <;> simp [*]
  let μ := TauCeti.Probability.dirichletMeasure a
  have hint_mon {m : ℕ} (c : Fin m → Ipos) :
      Integrable (fun x : EuclideanSpace ℝ Ipos ↦ ∏ r : Fin m, x (c r)) μ :=
    (TauCeti.Probability.integrable_prod_pow_dirichletMeasure a _).congr
      (Eventually.of_forall fun x ↦ (prod_eval_eq_prod_pow x m c).symm)
  have hint_mon_mul (c : Fin n → Ipos) (j : Ipos) :
      Integrable (fun x : EuclideanSpace ℝ Ipos ↦ (∏ r : Fin n, x (c r)) * x j) μ := by
    let c' : Fin (n + 1) → Ipos := Fin.snoc c j
    simpa only [c', Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hint_mon c'
  have hint_prod (w : Fin n → Ipos → ℝ) :
      ∫ ω, (∏ r : Fin n, ∑ v : Ipos, w r v * (((D ω).map code).map proj).real {v}) ∂P =
        ∑ c : Fin n → Ipos, (∏ r : Fin n, w r (c r)) * ∫ x, (∏ r : Fin n, x (c r)) ∂μ := by
    let φ (x : EuclideanSpace ℝ Ipos) : ℝ := ∏ r : Fin n, ∑ v : Ipos, w r v * x v
    have h1 : ∫ ω, (∏ r : Fin n, ∑ v : Ipos, w r v * (((D ω).map code).map proj).real {v}) ∂P =
        ∫ x, φ x ∂μ := by
      rw [← hY_law.integral_comp (by fun_prop : Continuous φ).aestronglyMeasurable]; rfl
    have hexp (x : EuclideanSpace ℝ Ipos) :
        φ x = ∑ c : Fin n → Ipos, (∏ r : Fin n, w r (c r)) * (∏ r : Fin n, x (c r)) := by
      dsimp only [φ]; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
    rw [h1]; simp_rw [hexp]; rw [integral_finsetSum _ fun c _ ↦ (hint_mon c).const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  have hA_sum : ∫ ω, (∏ r : Fin n, (D ω).real (A r)) ∂P =
      ∑ c : Fin n → Ipos, (∏ r : Fin n, indA r (c r)) * ∫ x, (∏ r : Fin n, x (c r)) ∂μ :=
    (integral_congr_ae (hae_decomp.mono fun _ ⟨hAr, _, _⟩ ↦
      Finset.prod_congr rfl fun r _ ↦ hAr r)).trans (hint_prod indA)
  have hAB_sum (r : Fin n) :
      ∫ ω, (∏ r' : Fin n, (D ω).real (if r' = r then A r ∩ B else A r')) ∂P =
        ∑ c : Fin n → Ipos,
          ((∏ r' : Fin n, indA r' (c r')) * indB (c r)) * ∫ x, (∏ r' : Fin n, x (c r')) ∂μ := by
    refine (integral_congr_ae (hae_decomp.mono fun _ ⟨hAr, _, hABr⟩ ↦
      Finset.prod_congr rfl fun r' _ ↦ ?_)).trans
      ((hint_prod fun r' v ↦ if r' = r then indA r v * indB v else indA r' v).trans ?_)
    · by_cases hr' : r' = r
      · subst hr'; simp only [ite_true]; exact hABr r'
      · simp only [hr', ite_false]; exact hAr r'
    · refine Finset.sum_congr rfl fun c _ ↦ congrArg (· * _) ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ (fun r' ↦ indA r' (c r')) (Finset.mem_univ r),
        ite_eq_left rfl,
        Finset.prod_congr rfl fun r' hr' ↦ ite_eq_right (Finset.ne_of_mem_erase hr')]
      ring
  let φ_lhs (x : EuclideanSpace ℝ Ipos) : ℝ :=
    (∏ r : Fin n, ∑ v : Ipos, indA r v * x v) * ∑ j : Ipos, indB j * x j
  have hlhs_sum : ∫ ω, (∏ r : Fin n, (D ω).real (A r)) * (D ω).real B ∂P =
      ∑ c : Fin n → Ipos, ∑ j : Ipos,
        ((∏ r : Fin n, indA r (c r)) * indB j) *
          (((a j + ∑ r : Fin n, if c r = j then 1 else 0) / (∑ v : Ipos, a v + n)) *
            ∫ x, (∏ r : Fin n, x (c r)) ∂μ) := by
    have h1 : ∫ ω, (∏ r : Fin n, (D ω).real (A r)) * (D ω).real B ∂P = ∫ x, φ_lhs x ∂μ := by
      rw [← hY_law.integral_comp (by fun_prop : Continuous φ_lhs).aestronglyMeasurable]
      exact integral_congr_ae (hae_decomp.mono fun _ ⟨hAr, hBw, _⟩ ↦ by
        simp only [Function.comp_apply, φ_lhs, hBw, hAr]; rfl)
    have hexp (x : EuclideanSpace ℝ Ipos) :
        φ_lhs x = ∑ c : Fin n → Ipos, ∑ j : Ipos,
          ((∏ r : Fin n, indA r (c r)) * indB j) * ((∏ r : Fin n, x (c r)) * x j) := by
      dsimp only [φ_lhs]; rw [Fintype.prod_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.prod_mul_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]; simp_rw [hexp]
    rw [integral_finsetSum _ fun c _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_mon_mul c j).const_mul _]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_mon_mul c j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, integral_prod_mul_eval_dirichletMeasure hcell_pos c j]
  rw [hlhs_sum, hA_sum, hsum_a, hB_α, Finset.sum_congr rfl fun r _ ↦ hAB_sum r]
  have hden_pos : 0 < α.real Set.univ + n := by
    linarith [hDP.real_univ_pos, Nat.cast_nonneg (α := ℝ) n]
  rw [eq_div_iff hden_pos.ne', Finset.sum_mul, Finset.mul_sum,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin n → Ipos))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hj_sum : ∑ j : Ipos, indB j * (a j + ∑ r : Fin n, if c r = j then 1 else 0) =
      (∑ j : Ipos, indB j * a j) + ∑ r : Fin n, indB (c r) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [show ∀ j : Ipos, indB j * (if c r = j then 1 else 0) = if j = c r then indB j else 0
      from fun j ↦ by by_cases hj : j = c r <;> simp [hj, eq_comm]]
    rw [Finset.sum_ite_eq' Finset.univ (c r) indB, ite_eq_left (Finset.mem_univ _)]
  calc (∑ j : Ipos, (∏ r : Fin n, indA r (c r)) * indB j *
          ((a j + ∑ r : Fin n, if c r = j then 1 else 0) / (α.real Set.univ + n) *
            ∫ x, (∏ r : Fin n, x (c r)) ∂μ)) * (α.real Set.univ + n)
      = (∏ r : Fin n, indA r (c r)) *
          (∑ j : Ipos, indB j * (a j + ∑ r : Fin n, if c r = j then 1 else 0)) *
          ∫ x, (∏ r : Fin n, x (c r)) ∂μ := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hden_pos.ne']
    _ = (∑ j : Ipos, indB j * a j) *
          ((∏ r : Fin n, indA r (c r)) * ∫ x, (∏ r : Fin n, x (c r)) ∂μ) +
          ((∏ r : Fin n, indA r (c r)) * ∫ x, (∏ r : Fin n, x (c r)) ∂μ) *
            ∑ r : Fin n, indB (c r) := by rw [hj_sum]; ring
    _ = (∑ j : Ipos, indB j * a j) *
          ((∏ r : Fin n, indA r (c r)) * ∫ x, (∏ r : Fin n, x (c r)) ∂μ) +
          ∑ r : Fin n, ((∏ r' : Fin n, indA r' (c r')) * indB (c r)) *
            ∫ x, (∏ r' : Fin n, x (c r')) ∂μ := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end DirichletPosteriorMoments

section PolyaSequenceConverse

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

private lemma lintegral_fintype_prod_pi :
    ∀ (m : ℕ) (μ : Fin m → Measure 𝕏) [∀ r, IsProbabilityMeasure (μ r)]
      (f : Fin m → 𝕏 → ℝ≥0∞) (_ : ∀ r, Measurable (f r)),
      ∫⁻ ys : Fin m → 𝕏, (∏ r : Fin m, f r (ys r)) ∂(Measure.pi μ) =
        ∏ r : Fin m, ∫⁻ y, f r y ∂(μ r)
  | 0, _, _, _, _ => by simp
  | m + 1, μ, _, f, hf => by
      have hmp := measurePreserving_piFinSuccAbove μ 0
      have hm_tail : Measurable fun ys : Fin m → 𝕏 ↦ ∏ r : Fin m, f r.succ (ys r) :=
        Finset.measurable_prod Finset.univ fun r _ ↦ (hf r.succ).comp (measurable_pi_apply r)
      have hm_pair : Measurable fun p : 𝕏 × (Fin m → 𝕏) ↦
          f 0 p.1 * ∏ r : Fin m, f r.succ (p.2 r) :=
        ((hf 0).comp measurable_fst).fun_mul (hm_tail.comp measurable_snd)
      rw [show (∫⁻ ys : Fin (m + 1) → 𝕏, ∏ r, f r (ys r) ∂(Measure.pi μ)) =
          ∫⁻ ys, (fun p : 𝕏 × (Fin m → 𝕏) ↦ f 0 p.1 * ∏ r : Fin m, f r.succ (p.2 r))
            (MeasurableEquiv.piFinSuccAbove (fun _ ↦ 𝕏) 0 ys) ∂(Measure.pi μ) from
          lintegral_congr fun _ ↦ Fin.prod_univ_succ _,
        hmp.lintegral_comp hm_pair, lintegral_prod _ hm_pair.aemeasurable]
      simp_rw [lintegral_const_mul _ hm_tail]; simp only [Fin.succAbove_zero]
      rw [lintegral_mul_const _ (hf 0),
        lintegral_fintype_prod_pi m (fun r ↦ μ r.succ) (fun r ↦ f r.succ) (fun r ↦ hf r.succ),
        Fin.prod_univ_succ]

/-- Finite-product Lebesgue integral identity for a conditionally i.i.d. sequence. -/
theorem lintegral_prod_of_conditionallyIIDWith {P : Measure Ω}
    {X : ℕ → Ω → 𝕏} {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) {m : ℕ}
    {f : Fin m → 𝕏 → ℝ≥0∞} (hf : ∀ r, Measurable (f r)) :
    ∫⁻ ω, (∏ r : Fin m, f r (X r.1 ω)) ∂P =
      ∫⁻ ω, (∏ r : Fin m, ∫⁻ y, f r y ∂(P_tilde ω : Measure 𝕏)) ∂P := by
  let F : ProbabilityMeasure 𝕏 × (Fin m → 𝕏) → ℝ≥0∞ := fun z ↦ ∏ r : Fin m, f r (z.2 r)
  have hF : Measurable F := Finset.measurable_prod Finset.univ fun r _ ↦
    (hf r).comp ((measurable_pi_apply r).comp measurable_snd)
  have key := congrArg (fun μ ↦ ∫⁻ z, F z ∂μ)
    (hdir.jointLaw_eq_disintegration (fun r : Fin m ↦ r.1) Fin.val_injective)
  rw [lintegral_map' hF.aemeasurable (hdir.measurable_directing.aemeasurable.prodMk
      (AEMeasurable.of_eval fun r ↦ hdir.aemeasurable r.1)),
    Measure.lintegral_bind
      (TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure (m := m)
        P_tilde hdir.measurable_directing).aemeasurable hF.aemeasurable] at key
  refine key.trans (lintegral_congr fun ω ↦ ?_)
  rw [Measure.dirac_prod, lintegral_map hF measurable_prodMk_left, ProbabilityMeasure.toMeasure_pi]
  exact lintegral_fintype_prod_pi m (fun _ ↦ (P_tilde ω : Measure 𝕏)) f hf

private lemma measureReal_iInter_of_conditionallyIIDWith {P : Measure Ω}
    {X : ℕ → Ω → 𝕏} (hX : ∀ k, Measurable (X k)) {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) {m : ℕ}
    {D : Fin m → Set 𝕏} (hD : ∀ r, MeasurableSet (D r)) :
    P.real (⋂ r : Fin m, X r.1 ⁻¹' D r) =
      ∫ ω, ∏ r : Fin m, (P_tilde ω : Measure 𝕏).real (D r) ∂P := by
  have heq : P (⋂ r : Fin m, X r.1 ⁻¹' D r) =
      ∫⁻ ω, ∏ r : Fin m, (P_tilde ω : Measure 𝕏) (D r) ∂P := by
    rw [← lintegral_indicator_one (MeasurableSet.iInter fun r ↦ (hX r.1) (hD r))]
    refine (lintegral_congr fun ω ↦ ?_).trans
      ((lintegral_prod_of_conditionallyIIDWith hdir fun r ↦ measurable_one.indicator (hD r)).trans
        (lintegral_congr fun _ ↦ Finset.prod_congr rfl fun r _ ↦ lintegral_indicator_one (hD r)))
    by_cases hω : ω ∈ ⋂ r : Fin m, X r.1 ⁻¹' D r
    · rw [indicator_of_mem hω, Pi.one_apply, Finset.prod_eq_one fun r _ ↦ by
        simp [show X r.1 ω ∈ D r from mem_iInter.mp hω r]]
    · obtain ⟨r₀, hr₀⟩ := not_forall.mp (mt mem_iInter.mpr hω)
      rw [indicator_of_notMem hω, Finset.prod_eq_zero (Finset.mem_univ r₀) (by
        simp [show X r₀.1 ω ∉ D r₀ from hr₀])]
  have hm_prod : Measurable fun ω ↦ ∏ r : Fin m, (P_tilde ω : Measure 𝕏) (D r) :=
    Finset.measurable_prod Finset.univ fun r _ ↦
      ((Measure.measurable_coe (hD r)).comp measurable_subtype_coe).comp hdir.measurable_directing
  rw [measureReal_def, heq, ← integral_toReal hm_prod.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ measure_lt_top _ _)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [ENNReal.toReal_prod]; rfl)

/-- Identifying the conditional probability $P(X_n \in B \mid X_0, \dots, X_{n-1})$ from its
integrals over measurable finite-dimensional cylinder rectangles. -/
theorem condExp_prefixSigma_ae_eq_of_rectangles {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝕏} (hX : ∀ k, Measurable (X k)) {n : ℕ} {B : Set 𝕏} (hB : MeasurableSet B)
    {g_pred : (Fin n → 𝕏) → ℝ} (hg_meas : Measurable g_pred)
    (hg_01 : ∀ xs, 0 ≤ g_pred xs ∧ g_pred xs ≤ 1)
    (hrect_eq : ∀ A : Fin n → Set 𝕏, (∀ r, MeasurableSet (A r)) →
      ∫ ω in ⋂ r : Fin n, X r.1 ⁻¹' A r, g_pred (prefixTuple X n ω) ∂P =
        P.real ((⋂ r : Fin n, X r.1 ⁻¹' A r) ∩ (X n ⁻¹' B))) :
    P⟦X n ⁻¹' B | prefixSigma X n⟧ =ᵐ[P] fun ω ↦ g_pred (prefixTuple X n ω) := by
  let rhs (ω : Ω) : ℝ := g_pred (prefixTuple X n ω)
  have hrhs_sm : StronglyMeasurable[prefixSigma X n] rhs :=
    hg_meas.stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le (le_of_eq (prefixSigma_def X n).symm))
  have hrhs_int : Integrable rhs P :=
    Integrable.of_mem_Icc 0 1 (hg_meas.comp (measurable_prefixTuple hX n)).aemeasurable
      (Eventually.of_forall fun ω ↦ hg_01 (prefixTuple X n ω))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (prefixSigma_le hX n)
    ((integrable_const (1 : ℝ)).indicator ((hX n) hB))
    (fun _ _ _ ↦ hrhs_int.integrableOn) ?_ hrhs_sm.aestronglyMeasurable
  intro S hS _
  rw [prefixSigma_def] at hS
  rcases hS with ⟨T, hT, rfl⟩
  let μ₁ : Measure (Fin n → 𝕏) :=
    (P.withDensity fun ω ↦ ENNReal.ofReal (rhs ω)).map (prefixTuple X n)
  let μ₂ : Measure (Fin n → 𝕏) := (P.restrict (X n ⁻¹' B)).map (prefixTuple X n)
  have : IsFiniteMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (rhs ω)) :=
    isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt
      (lintegral_mono fun ω ↦ ENNReal.ofReal_le_one.mpr (hg_01 (prefixTuple X n ω)).2)
      (by simp : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P < ∞)))
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
  have hμ₁_real (U : Set (Fin n → 𝕏)) (hU : MeasurableSet U) :
      μ₁.real U = ∫ ω in prefixTuple X n ⁻¹' U, rhs ω ∂P := by
    rw [measureReal_def, Measure.map_apply (measurable_prefixTuple hX n) hU,
      withDensity_apply _ ((measurable_prefixTuple hX n) hU),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (hg_01 _).1)
        hrhs_int.aestronglyMeasurable.restrict]
  have hμ₂_real (U : Set (Fin n → 𝕏)) (hU : MeasurableSet U) :
      μ₂.real U = ∫ ω in prefixTuple X n ⁻¹' U, (X n ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [measureReal_def, Measure.map_apply (measurable_prefixTuple hX n) hU,
      Measure.restrict_apply ((measurable_prefixTuple hX n) hU),
      setIntegral_indicator ((hX n) hB), setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_comm, measureReal_def]
  have hμ_eq : μ₁ = μ₂ := by
    let C : Set (Set (Fin n → 𝕏)) :=
      {W | ∃ A : Fin n → Set 𝕏, (∀ r, MeasurableSet (A r)) ∧ W = Set.univ.pi A}
    have hpi : IsPiSystem C := fun _ ⟨A1, hA1, h1⟩ _ ⟨A2, hA2, h2⟩ _ ↦
      ⟨fun r ↦ A1 r ∩ A2 r, fun r ↦ (hA1 r).inter (hA2 r), by rw [h1, h2, Set.pi_inter_distrib]⟩
    have hgen : (inferInstance : MeasurableSpace (Fin n → 𝕏)) = MeasurableSpace.generateFrom C := by
      refine le_antisymm (iSup_le fun r ↦ comap_le_iff_le_map.mpr fun D hD ↦
        MeasurableSpace.measurableSet_generateFrom ?_)
        (MeasurableSpace.generateFrom_le fun _ ⟨A, hA, hW⟩ ↦ hW ▸ MeasurableSet.univ_pi hA)
      classical
      refine ⟨fun r' ↦ if r' = r then D else Set.univ, fun r' ↦ ?_, by ext; simp⟩
      dsimp only; split_ifs <;> [exact hD; exact MeasurableSet.univ]
    have hcell (A : Fin n → Set 𝕏) (hA : ∀ r, MeasurableSet (A r)) :
        μ₁ (Set.univ.pi A) = μ₂ (Set.univ.pi A) := by
      have hrect : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _),
        ← measureReal_def, ← measureReal_def, hμ₁_real _ hrect, hμ₂_real _ hrect,
        show prefixTuple X n ⁻¹' Set.univ.pi A = ⋂ r : Fin n, X r.1 ⁻¹' A r by ext; simp,
        setIntegral_indicator ((hX n) hB), setIntegral_const, smul_eq_mul, mul_one]
      exact hrect_eq A hA
    exact ext_of_generate_finite C hgen hpi (fun _ ⟨A, hA, hW⟩ ↦ hW ▸ hcell A hA)
      (by simpa using hcell (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ))
  rw [← hμ₁_real T hT, ← hμ₂_real T hT, hμ_eq]

/-- **Converse Blackwell–MacQueen characterization**: if $X$ is conditionally i.i.d. given a
directing random probability measure $\tilde{P} \sim \mathrm{DP}(\theta \nu)$, then $X$ is an
$\mathrm{MVPS}(\theta, \nu, \mathrm{Kernel.id})$. -/
theorem isMVPS_polya_of_isDirichletProcess_of_conditionallyIIDWith
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {P_tilde : Ω → ProbabilityMeasure 𝕏}
    {θ : ℝ} (hθ : 0 < θ) {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    (hDP : ProbabilityTheory.IsDirichletProcess P (fun ω ↦ (P_tilde ω : Measure 𝕏))
      (ENNReal.ofReal θ • ν))
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde)
    (hX : ∀ n, Measurable (X n)) :
    IsMVPS P X θ ν Kernel.id := by
  have : IsProbabilityMeasure P := hDP.isProbabilityMeasure
  have hR : IsReplacementKernel (Kernel.id : Kernel 𝕏 𝕏) :=
    isReplacementKernel_of_isMarkovKernel Kernel.id
  have hα_real (C : Set 𝕏) : (ENNReal.ofReal θ • ν).real C = θ * ν.real C := by
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hθ.le, measureReal_def]
  have h0 : HasLaw (X 0) ν P := by
    refine ⟨(hX 0).aemeasurable, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply (hX 0) hB]
    have h1 := hdir.lintegral_mul_indicator_single (g := fun _ ↦ 1) 0 measurable_const hB
    simp only [one_mul, lintegral_indicator_one ((hX 0) hB)] at h1
    have hbind := congrArg (fun μ : Measure 𝕏 ↦ μ B) hDP.bind_eq
    simp only [Measure.bind_apply hB hDP.measurable.aemeasurable, smul_apply, measure_univ,
      smul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top] at hbind
    exact h1.trans hbind
  rw [isMVPS_iff]
  refine ⟨‹_›, hθ, ‹_›, hR, hX, h0, fun n _ B hB ↦ ?_⟩
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν Kernel.id n) :=
    hR.isMarkovKernel_mvpsPredictiveKernel hθ ν n
  refine condExp_prefixSigma_ae_eq_of_rectangles
    (g_pred := fun xs ↦ (mvpsPredictiveKernel θ ν Kernel.id n xs).real B) hX hB
    (ENNReal.measurable_toReal.comp ((mvpsPredictiveKernel θ ν Kernel.id n).measurable_coe hB))
    (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) fun A hA ↦ ?_
  let E : Set Ω := ⋂ r : Fin n, X r.1 ⁻¹' A r
  have hlhs_rect : ∫ ω in E, (mvpsPredictiveKernel θ ν Kernel.id n (prefixTuple X n ω)).real B ∂P =
      ((θ * ν.real B) * P.real E + ∑ r : Fin n, P.real (E ∩ (X r.1 ⁻¹' B))) / (θ + n) := by
    have hexpand (ω : Ω) : (mvpsPredictiveKernel θ ν Kernel.id n (prefixTuple X n ω)).real B =
        (θ * ν.real B + ∑ r : Fin n, (X r.1 ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω) / (θ + n) := by
      rw [mvpsPredictiveKernel_real_apply hθ ν (fun _ ↦ inferInstance) n (prefixTuple X n ω) B,
        show (∑ i : Fin n, ((Kernel.id : Kernel 𝕏 𝕏) (prefixTuple X n ω i)).real Set.univ) =
          (n : ℝ) by simp [Kernel.id_apply]]
      congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Kernel.id_apply, prefixTuple_apply, measureReal_def, Measure.dirac_apply' _ hB]
      by_cases hxr : X r.1 ω ∈ B <;> simp [hxr]
    simp_rw [hexpand]
    have hind_r (r : Fin n) : IntegrableOn ((X r.1 ⁻¹' B).indicator fun _ : Ω ↦ (1 : ℝ)) E P :=
      ((integrable_const (1 : ℝ)).indicator ((hX r.1) hB)).integrableOn
    rw [MeasureTheory.integral_div,
      integral_add (integrableOn_const (by simp)) (integrable_finsetSum _ fun r _ ↦ hind_r r),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm (P.real E),
      integral_finsetSum _ fun r _ ↦ hind_r r]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [setIntegral_indicator ((hX r.1) hB), setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_comm]
  have hPEr (r : Fin n) : P.real (E ∩ (X r.1 ⁻¹' B)) =
      ∫ ω, ∏ r' : Fin n, (P_tilde ω : Measure 𝕏).real (if r' = r then A r ∩ B else A r') ∂P := by
    have hset : E ∩ (X r.1 ⁻¹' B) =
        ⋂ r' : Fin n, X r'.1 ⁻¹' (if r' = r then A r ∩ B else A r') := by
      ext ω; simp only [E, mem_inter_iff, mem_iInter, mem_preimage]
      refine ⟨fun ⟨h1, h2⟩ r' ↦ ?_, fun h ↦ ⟨fun r' ↦ ?_, ?_⟩⟩
      · by_cases hr' : r' = r
        · subst hr'; simp only [ite_true]; exact ⟨h1 r', h2⟩
        · simp [hr', h1 r']
      · have hr' := h r'
        by_cases heq : r' = r
        · subst heq; simp only [ite_true] at hr'; exact hr'.1
        · simpa [heq] using hr'
      · have hr := h r; simp only [ite_true] at hr; exact hr.2
    rw [hset]
    exact measureReal_iInter_of_conditionallyIIDWith hX hdir fun r' ↦ by
      by_cases hr' : r' = r <;> [subst hr'; skip] <;> simp [*]
  have hPEB : P.real (E ∩ (X n ⁻¹' B)) =
      ∫ ω, (∏ r : Fin n, (P_tilde ω : Measure 𝕏).real (A r)) *
        (P_tilde ω : Measure 𝕏).real B ∂P := by
    let Dsnoc : Fin (n + 1) → Set 𝕏 := Fin.snoc A B
    have hDm : ∀ j : Fin (n + 1), MeasurableSet (Dsnoc j) :=
      Fin.lastCases (by simpa [Dsnoc] using hB) (fun r ↦ by simpa [Dsnoc] using hA r)
    rw [show E ∩ (X n ⁻¹' B) = ⋂ j : Fin (n + 1), X j.1 ⁻¹' Dsnoc j by
      ext; simp [E, Dsnoc, Fin.forall_fin_succ'],
      measureReal_iInter_of_conditionallyIIDWith hX hdir hDm]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Dsnoc, Fin.prod_univ_castSucc])
  change ∫ ω in E, (mvpsPredictiveKernel θ ν Kernel.id n (prefixTuple X n ω)).real B ∂P =
    P.real (E ∩ (X n ⁻¹' B))
  rw [hlhs_rect, measureReal_iInter_of_conditionallyIIDWith hX hdir hA, hPEB]; simp_rw [hPEr]
  have hdp_mom := integral_prod_mul_real_apply_of_isDirichletProcess hDP hA hB
  rw [hα_real B, hα_real Set.univ, probReal_univ, mul_one] at hdp_mom
  exact hdp_mom.symm

end PolyaSequenceConverse

end Papers.arxiv_2305_10083
