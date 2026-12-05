module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.Defs

import PaperLib.InformationTheory.Renyi.Kernel
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# General Variable-Size Compressibility Tail Bounds

General KL and Rényi variable-size compressibility tail lemmas (`lem:tailKL`, `lem:tailRenyi`),
general tail bounds (`th:generalTail` Parts i & ii and lossless eq. `(23)`), and the stochastic
algorithm corollary (`cor:generalTailU` Parts i & ii) from
`main.tex`, together with guarded distortion-feasible kernel sets
and reusable variational helpers.

## Main declarations

* `Papers.«arxiv-2303.05369».tailDistortionSet`, `tailDistortionSet_def`,
  `mem_tailDistortionSet_iff`, `tailExpDistortionSet`, `tailExpDistortionSet_def`,
  `mem_tailExpDistortionSet_iff`, `probMeasureKernel`, `probMeasureKernel_def`,
  `probMeasureKernel_apply`: distortion-feasible Markov kernel sets $\mathcal{Q}(\nu_{S,W})$
  and $\mathcal{Q}(\nu_S \pi_S)$ with explicit integrability guards, and the Markov kernel induced
  by a measurable family of probability measures.
* `Papers.«arxiv-2303.05369».integral_sub_eq_of_mem_tailDistortionSet`,
  `integral_sub_eq_of_mem_tailExpDistortionSet`, `klDiv_cond_eq_of_nullMeasurableSet`,
  `prob_le_of_forall_log_add`, `frakTEReal_one_lt_variational`,
  `frakTRpowEReal_lt_variational`: distortion-expectation decompositions, KL divergence of
  conditioned probability measures, logarithmic-to-tail extraction, and guarded KL/Rényi
  variational inequalities.
* `Papers.«arxiv-2303.05369».log_measure_gt_le_lemTailKL`,
  `real_log_measure_gt_le_lemTailKL`, `log_measure_gt_le_lemTailRenyi`,
  `real_log_measure_gt_le_lemTailRenyi`: KL and Rényi tail lemmas in `EReal` (`ENNReal.log`) and
  positive-probability `Real.log` corollaries.
* `Papers.«arxiv-2303.05369».prob_le_of_cond_renyi_kl`, `prob_le_of_lossless_kl`,
  `prob_le_of_lossless_kl_llr`, `prob_le_of_cond_renyi_alpha`: general variable-size compressibility
  tail bounds (Parts i & ii and lossless eq. `(23)`).
* `Papers.«arxiv-2303.05369».prob_le_of_cond_renyi_kl_with_rand`,
  `prob_le_of_cond_renyi_alpha_with_rand`: general tail bounds incorporating independent algorithm
  stochasticity $U \sim P_U$.

## Source correspondence

* `\label{eq:ConditionRenyi}` & `\label{eq:tailDistortion}` (`main.tex`, eqs. `(20)`–`(21)`,
  ll. 228–233): `tailDistortionSet`, `prob_le_of_cond_renyi_kl`.
* `\label{eq:ConditionRenyiImproved}` (`main.tex`, eq. `(22)`, ll. 236–238):
  `prob_le_of_cond_renyi_alpha`.
* `\label{eq:ConditionRenyiSimpLoss}` (`main.tex`, eq. `(23)`, l. 251):
  `prob_le_of_lossless_kl`, `prob_le_of_lossless_kl_llr`.
* `\label{th:generalTail}` (`main.tex`, ll. 220–241; proof Appendix E.3, ll. 869–917):
  `prob_le_of_cond_renyi_kl`, `prob_le_of_cond_renyi_alpha`.
* `\label{cor:generalTailU}` (`main.tex`, Appendix C, eqs. `(42)`–`(44)`, ll. 655–676):
  `prob_le_of_cond_renyi_kl_with_rand`, `prob_le_of_cond_renyi_alpha_with_rand`.
* `\label{lem:tailKL}` (`main.tex`, Appendix E.3 & E.7, eq. `(45)`, ll. 875–880, 1272–1289):
  `log_measure_gt_le_lemTailKL`, `real_log_measure_gt_le_lemTailKL`.
* `\label{lem:tailRenyi}` (`main.tex`, Appendix E.3 & E.8, eq. `(48)`, ll. 901–906, 1297–1318):
  `log_measure_gt_le_lemTailRenyi`, `real_log_measure_gt_le_lemTailRenyi`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section DistortionSets

variable {S W Wh : Type*} [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]

/-- Distortion-feasible conditional Markov kernel set
$\mathcal{Q}(\nu_{S,W}) = \{p_{\hat{W}|S} \mid \mathbb{E}_{\nu_{S,W} p_{\hat{W}|S}}[\Delta - g]
\le \varepsilon\}$, guarded with explicit integrability of $\Delta - g$, $\Delta$, and $g$. -/
noncomputable def tailDistortionSet (ν : Measure (S × W)) (Δ : S → W → ℝ) (g : S → Wh → ℝ)
    (ε : ℝ) : Set (Kernel S Wh) :=
  {p : Kernel S Wh |
    IsMarkovKernel p ∧
    Integrable (fun z : (S × W) × Wh ↦ Δ z.1.1 z.1.2 - g z.1.1 z.2)
      (ν ⊗ₘ p.comap Prod.fst measurable_fst) ∧
    Integrable (Function.uncurry Δ) ν ∧
    Integrable (Function.uncurry g) (ν.fst ⊗ₘ p) ∧
    ∫ z : (S × W) × Wh, (Δ z.1.1 z.1.2 - g z.1.1 z.2)
      ∂(ν ⊗ₘ p.comap Prod.fst measurable_fst) ≤ ε}

/-- Definitional unfolding of `tailDistortionSet`. -/
theorem tailDistortionSet_def (ν : Measure (S × W)) (Δ : S → W → ℝ) (g : S → Wh → ℝ)
    (ε : ℝ) :
    tailDistortionSet ν Δ g ε =
      {p : Kernel S Wh |
        IsMarkovKernel p ∧
        Integrable (fun z : (S × W) × Wh ↦ Δ z.1.1 z.1.2 - g z.1.1 z.2)
          (ν ⊗ₘ p.comap Prod.fst measurable_fst) ∧
        Integrable (Function.uncurry Δ) ν ∧
        Integrable (Function.uncurry g) (ν.fst ⊗ₘ p) ∧
        ∫ z : (S × W) × Wh, (Δ z.1.1 z.1.2 - g z.1.1 z.2)
          ∂(ν ⊗ₘ p.comap Prod.fst measurable_fst) ≤ ε} := (rfl)

@[simp, grind =]
theorem mem_tailDistortionSet_iff {ν : Measure (S × W)} {Δ : S → W → ℝ} {g : S → Wh → ℝ}
    {ε : ℝ} {p : Kernel S Wh} :
    p ∈ tailDistortionSet ν Δ g ε ↔
      IsMarkovKernel p ∧
      Integrable (fun z : (S × W) × Wh ↦ Δ z.1.1 z.1.2 - g z.1.1 z.2)
        (ν ⊗ₘ p.comap Prod.fst measurable_fst) ∧
      Integrable (Function.uncurry Δ) ν ∧
      Integrable (Function.uncurry g) (ν.fst ⊗ₘ p) ∧
      ∫ z : (S × W) × Wh, (Δ z.1.1 z.1.2 - g z.1.1 z.2)
        ∂(ν ⊗ₘ p.comap Prod.fst measurable_fst) ≤ ε := Iff.rfl

/-- Distortion-feasible conditional Markov kernel set
$\mathcal{Q}(\nu_S \pi_S) = \{p_{\hat{W}|S} \mid \mathbb{E}_{\nu_S p_{\hat{W}|S}}[\Delta(S,\pi_S)
- g(S,\hat{W})] \le \varepsilon\}$, guarded with explicit integrability conditions. -/
noncomputable def tailExpDistortionSet (ν : Measure S) (π : S → ProbabilityMeasure W)
    (Δ : S → ProbabilityMeasure W → ℝ) (g : S → Wh → ℝ) (ε : ℝ) : Set (Kernel S Wh) :=
  {p : Kernel S Wh |
    IsMarkovKernel p ∧
    Integrable (fun z : S × Wh ↦ Δ z.1 (π z.1) - g z.1 z.2) (ν ⊗ₘ p) ∧
    Integrable (fun s ↦ Δ s (π s)) ν ∧
    Integrable (Function.uncurry g) (ν ⊗ₘ p) ∧
    ∫ z : S × Wh, (Δ z.1 (π z.1) - g z.1 z.2) ∂(ν ⊗ₘ p) ≤ ε}

/-- Definitional unfolding of `tailExpDistortionSet`. -/
theorem tailExpDistortionSet_def (ν : Measure S) (π : S → ProbabilityMeasure W)
    (Δ : S → ProbabilityMeasure W → ℝ) (g : S → Wh → ℝ) (ε : ℝ) :
    tailExpDistortionSet ν π Δ g ε =
      {p : Kernel S Wh |
        IsMarkovKernel p ∧
        Integrable (fun z : S × Wh ↦ Δ z.1 (π z.1) - g z.1 z.2) (ν ⊗ₘ p) ∧
        Integrable (fun s ↦ Δ s (π s)) ν ∧
        Integrable (Function.uncurry g) (ν ⊗ₘ p) ∧
        ∫ z : S × Wh, (Δ z.1 (π z.1) - g z.1 z.2) ∂(ν ⊗ₘ p) ≤ ε} := (rfl)

@[simp, grind =]
theorem mem_tailExpDistortionSet_iff {ν : Measure S} {π : S → ProbabilityMeasure W}
    {Δ : S → ProbabilityMeasure W → ℝ} {g : S → Wh → ℝ} {ε : ℝ} {p : Kernel S Wh} :
    p ∈ tailExpDistortionSet ν π Δ g ε ↔
      IsMarkovKernel p ∧
      Integrable (fun z : S × Wh ↦ Δ z.1 (π z.1) - g z.1 z.2) (ν ⊗ₘ p) ∧
      Integrable (fun s ↦ Δ s (π s)) ν ∧
      Integrable (Function.uncurry g) (ν ⊗ₘ p) ∧
      ∫ z : S × Wh, (Δ z.1 (π z.1) - g z.1 z.2) ∂(ν ⊗ₘ p) ≤ ε := Iff.rfl

/-- Markov kernel `Kernel S W` induced by a measurable family `π : S → ProbabilityMeasure W`. -/
noncomputable def probMeasureKernel (π : S → ProbabilityMeasure W) (hπ : Measurable π) :
    Kernel S W :=
  ⟨fun s ↦ (π s : Measure W), measurable_subtype_coe.comp hπ⟩

/-- Definitional unfolding of `probMeasureKernel`. -/
theorem probMeasureKernel_def (π : S → ProbabilityMeasure W) (hπ : Measurable π) :
    probMeasureKernel π hπ = ⟨fun s ↦ (π s : Measure W), measurable_subtype_coe.comp hπ⟩ := (rfl)

/-- Application of `probMeasureKernel` evaluates to the underlying probability measure. -/
@[simp, grind =]
theorem probMeasureKernel_apply (π : S → ProbabilityMeasure W) (hπ : Measurable π) (s : S) :
    probMeasureKernel π hπ s = (π s : Measure W) := (rfl)

/-- Every `probMeasureKernel` is a Markov kernel. -/
instance instIsMarkovKernelProbMeasureKernel (π : S → ProbabilityMeasure W) (hπ : Measurable π) :
    IsMarkovKernel (probMeasureKernel π hπ) :=
  ⟨fun s ↦ (π s).prop⟩

end DistortionSets

section VariationalHelpers

private lemma map_compProd_comap_fst_proj {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    (ν : Measure (S × W)) [IsFiniteMeasure ν] (p : Kernel S Wh) [IsMarkovKernel p] :
    (ν ⊗ₘ p.comap Prod.fst measurable_fst).map (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) =
      ν.fst ⊗ₘ p := by
  have hproj : Measurable (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply hproj hA, Measure.compProd_apply (hproj hA), Measure.compProd_apply hA,
    Measure.fst, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_fst]
  exact lintegral_congr fun x ↦ by rw [Kernel.comap_apply]; rfl

/-- Decomposition of the distortion integral for `p ∈ tailDistortionSet ν Δ g ε` into
`∫ Δ dν - ∫ g d(ν.fst ⊗ₘ p)`. -/
theorem integral_sub_eq_of_mem_tailDistortionSet {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    {ν : Measure (S × W)} [IsFiniteMeasure ν] {Δ : S → W → ℝ} {g : S → Wh → ℝ} {ε : ℝ}
    {p : Kernel S Wh} (hp : p ∈ tailDistortionSet ν Δ g ε) :
    ∫ z : (S × W) × Wh, (Δ z.1.1 z.1.2 - g z.1.1 z.2)
        ∂(ν ⊗ₘ p.comap Prod.fst measurable_fst) =
      ∫ z : S × W, Δ z.1 z.2 ∂ν - ∫ z : S × Wh, g z.1 z.2 ∂(ν.fst ⊗ₘ p) := by
  obtain ⟨_, _, hΔ, hg, _⟩ := (mem_tailDistortionSet_iff).1 hp
  let μ : Measure ((S × W) × Wh) := ν ⊗ₘ p.comap Prod.fst measurable_fst
  have hfst : μ.map Prod.fst = ν := Measure.fst_compProd ν (p.comap Prod.fst measurable_fst)
  have h13 : μ.map (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) = ν.fst ⊗ₘ p :=
    map_compProd_comap_fst_proj ν p
  have hmeas : Measurable (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hΔm : Integrable (Function.uncurry Δ) (μ.map Prod.fst) := by rw [hfst]; exact hΔ
  have hgm : Integrable (Function.uncurry g) (μ.map fun z : (S × W) × Wh ↦ (z.1.1, z.2)) := by
    rw [h13]; exact hg
  have hΔ_int := (integrable_map_measure hΔm.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hΔm
  have hg_int := (integrable_map_measure hgm.aestronglyMeasurable hmeas.aemeasurable).mp hgm
  have hΔ_eq : ∫ z : (S × W) × Wh, Δ z.1.1 z.1.2 ∂μ = ∫ z : S × W, Δ z.1 z.2 ∂ν := by
    calc ∫ z : (S × W) × Wh, Function.uncurry Δ (Prod.fst z) ∂μ
        = ∫ z : S × W, Function.uncurry Δ z ∂(μ.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hΔm.aestronglyMeasurable).symm
      _ = ∫ z : S × W, Δ z.1 z.2 ∂ν := by rw [hfst]; rfl
  have hg_eq : ∫ z : (S × W) × Wh, g z.1.1 z.2 ∂μ = ∫ z : S × Wh, g z.1 z.2 ∂(ν.fst ⊗ₘ p) := by
    calc ∫ z : (S × W) × Wh, Function.uncurry g ((fun q : (S × W) × Wh ↦ (q.1.1, q.2)) z) ∂μ
        = ∫ z : S × Wh, Function.uncurry g z ∂(μ.map fun q : (S × W) × Wh ↦ (q.1.1, q.2)) :=
          (integral_map hmeas.aemeasurable hgm.aestronglyMeasurable).symm
      _ = ∫ z : S × Wh, g z.1 z.2 ∂(ν.fst ⊗ₘ p) := by rw [h13]; rfl
  have hsub_eq := integral_sub hΔ_int hg_int
  dsimp only [Function.comp_apply, Function.uncurry] at hsub_eq
  rw [hΔ_eq, hg_eq] at hsub_eq
  exact hsub_eq

/-- Decomposition of the distortion integral for `p ∈ tailExpDistortionSet ν π Δ g ε` into
`∫ s, Δ s (π s) dν - ∫ g d(ν ⊗ₘ p)`. -/
theorem integral_sub_eq_of_mem_tailExpDistortionSet {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    {ν : Measure S} [IsFiniteMeasure ν] {π : S → ProbabilityMeasure W}
    {Δ : S → ProbabilityMeasure W → ℝ} {g : S → Wh → ℝ} {ε : ℝ}
    {p : Kernel S Wh} (hp : p ∈ tailExpDistortionSet ν π Δ g ε) :
    ∫ z : S × Wh, (Δ z.1 (π z.1) - g z.1 z.2) ∂(ν ⊗ₘ p) =
      ∫ s : S, Δ s (π s) ∂ν - ∫ z : S × Wh, g z.1 z.2 ∂(ν ⊗ₘ p) := by
  obtain ⟨_, _, hΔ, hg, _⟩ := (mem_tailExpDistortionSet_iff).1 hp
  have hfst : (ν ⊗ₘ p).map Prod.fst = ν := Measure.fst_compProd ν p
  have hΔm : Integrable (fun s ↦ Δ s (π s)) ((ν ⊗ₘ p).map Prod.fst) := by rw [hfst]; exact hΔ
  have hΔ_int := (integrable_map_measure hΔm.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hΔm
  have hΔ_eq : ∫ z : S × Wh, Δ z.1 (π z.1) ∂(ν ⊗ₘ p) = ∫ s : S, Δ s (π s) ∂ν := by
    calc ∫ z : S × Wh, (fun s ↦ Δ s (π s)) (Prod.fst z) ∂(ν ⊗ₘ p)
        = ∫ s : S, Δ s (π s) ∂((ν ⊗ₘ p).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hΔm.aestronglyMeasurable).symm
      _ = ∫ s : S, Δ s (π s) ∂ν := by rw [hfst]
  have hsub_eq := integral_sub hΔ_int hg
  dsimp only [Function.comp_apply, Function.uncurry] at hsub_eq
  rw [hsub_eq, hΔ_eq]

private lemma klDiv_fst_add_cond_eq {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] {P ν : Measure (S × W)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hkl : klDiv ν P ≠ ⊤) :
    klDiv ν P = klDiv ν.fst P.fst + klDiv ν (ν.fst ⊗ₘ P.condKernel) ∧
      klDiv ν.fst P.fst ≠ ⊤ ∧ klDiv ν (ν.fst ⊗ₘ P.condKernel) ≠ ⊤ := by
  have hchain : klDiv ν P = klDiv ν.fst P.fst + klDiv ν (ν.fst ⊗ₘ P.condKernel) := by
    rw [TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel]
    congr 1
    have hcomp := TauCeti.klDiv_compProd_right (μ := ν.fst) (κ := ν.condKernel) (η := P.condKernel)
    rw [ν.disintegrate ν.condKernel] at hcomp
    exact hcomp.symm
  exact ⟨hchain, fun htop ↦ hkl (by rw [hchain, htop, top_add]),
    fun htop ↦ hkl (by rw [hchain, htop, add_top])⟩

/-- Exact KL divergence of a conditioned probability measure `P[|B]` against `P` for any
`P`-null-measurable event `B` with `P B ≠ 0`:
`klDiv P[|B] P = ENNReal.ofReal (-Real.log (P.real B))`. -/
theorem klDiv_cond_eq_of_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {B : Set Ω} (_hB : NullMeasurableSet B P)
    (hPB : P B ≠ 0) :
    klDiv P[|B] P = ENNReal.ofReal (-Real.log (P.real B)) ∧
      -((klDiv P[|B] P : ℝ≥0∞) : EReal) = ENNReal.log (P B) := by
  have hPB_ne_top : P B ≠ ∞ := (measure_lt_top P B).ne
  have hPB_real_pos : 0 < P.real B := ENNReal.toReal_pos hPB hPB_ne_top
  have hPB_real_le_one : P.real B ≤ 1 := by
    simpa [measureReal_def] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := B))
  have hlog_nonneg : 0 ≤ -Real.log (P.real B) :=
    neg_nonneg.2 (Real.log_nonpos hPB_real_pos.le hPB_real_le_one)
  have hprob : IsProbabilityMeasure P[|B] := cond_isProbabilityMeasure hPB
  have hac : P[|B] ≪ P := cond_absolutelyContinuous
  let B₀ : Set Ω := toMeasurable P B
  have hB₀_meas : MeasurableSet B₀ := measurableSet_toMeasurable P B
  have hB₀_eq : P B₀ = P B := measure_toMeasurable B
  have hcond_eq : P[|B] = (P B₀)⁻¹ • P.restrict B₀ := by
    rw [← cond_toMeasurable_eq P (s := B)]; rfl
  have hrn : P[|B].rnDeriv P =ᵐ[P] fun x ↦ (P B₀)⁻¹ * B₀.indicator 1 x := by
    rw [hcond_eq]
    have hsm := Measure.rnDeriv_smul_left_of_ne_top (P.restrict B₀) P
      (ENNReal.inv_ne_top.2 (hB₀_eq ▸ hPB))
    filter_upwards [hsm, Measure.rnDeriv_restrict_self P hB₀_meas] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hmem_ae : ∀ᵐ x ∂P[|B], x ∈ B₀ := by
    rw [← cond_toMeasurable_eq P (s := B)]; exact ae_cond_mem hB₀_meas
  have hllr_ae : llr P[|B] P =ᵐ[P[|B]] fun _ ↦ -Real.log (P.real B) := by
    filter_upwards [hac.ae_le hrn, hmem_ae] with x hx1 hx2
    simp only [llr_def, hx1, Set.indicator_of_mem hx2, Pi.one_apply, mul_one, hB₀_eq,
      ENNReal.toReal_inv, Real.log_inv, measureReal_def]
  have hkl : klDiv P[|B] P = ENNReal.ofReal (-Real.log (P.real B)) := by
    have hllr_int : Integrable (llr P[|B] P) P[|B] :=
      (integrable_const (-Real.log (P.real B))).congr hllr_ae.symm
    rw [klDiv_of_ac_of_integrable hac hllr_int, integral_congr_ae hllr_ae, integral_const,
      show P[|B].real Set.univ = 1 from @probReal_univ _ _ P[|B] hprob,
      show P.real Set.univ = 1 from probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_right]
  refine ⟨hkl, ?_⟩
  rw [hkl, EReal.coe_ennreal_ofReal, max_eq_left hlog_nonneg, EReal.coe_neg, neg_neg,
    ENNReal.log_pos_real hPB hPB_ne_top, measureReal_def]

/-- Extracting `P B ≤ ENNReal.ofReal δ` from `∀ η > 0, ENNReal.log (P B) ≤ Real.log δ + η`. -/
theorem prob_le_of_forall_log_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {B : Set Ω} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ η : ℝ, 0 < η → ENNReal.log (P B) ≤ ((Real.log δ + η : ℝ) : EReal)) :
    P B ≤ ENNReal.ofReal δ := by
  by_cases hPB0 : P B = 0
  · simp [hPB0]
  have hPB_ne_top : P B ≠ ∞ := measure_ne_top P B
  have hreal_bound : ∀ η : ℝ, 0 < η → P.real B ≤ δ * Real.exp η := fun η hη ↦ by
    have hlog := hbound η hη
    rw [ENNReal.log_pos_real hPB0 hPB_ne_top, EReal.coe_le_coe_iff] at hlog
    have hexp := Real.exp_le_exp.2 hlog
    rwa [Real.exp_log (ENNReal.toReal_pos hPB0 hPB_ne_top), Real.exp_add, Real.exp_log hδ] at hexp
  have hreal_le : P.real B ≤ δ := by
    by_contra! hgt
    have hlt1 : 1 < P.real B / δ := (one_lt_div hδ).2 hgt
    have h := hreal_bound _ (half_pos (Real.log_pos hlt1))
    have hexp_lt : Real.exp (Real.log (P.real B / δ) / 2) < P.real B / δ := by
      have := Real.exp_lt_exp.2 (half_lt_self (Real.log_pos hlt1))
      rwa [Real.exp_log (lt_trans zero_lt_one hlt1)] at this
    have hmul_lt := mul_lt_mul_of_pos_left hexp_lt hδ
    rw [mul_div_cancel₀ _ hδ.ne'] at hmul_lt
    linarith
  rw [← ENNReal.ofReal_toReal hPB_ne_top]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Variational extraction for `frakTEReal 1`: when `frakTEReal 1 P ν p q (lam * g) - c < bound`,
all divergences and exponential integrals are finite and
`lam * ∫ g d(ν ⊗ₘ p) - (klDiv ν P).toReal < bound + c`. -/
theorem frakTEReal_one_lt_variational {S Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace Wh]
    {P ν : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hkl : klDiv ν P ≠ ⊤) {p q : Kernel S Wh} [IsMarkovKernel p] [IsMarkovKernel q]
    {g : S → Wh → ℝ} (hg : Measurable (Function.uncurry g))
    (hgp : Integrable (Function.uncurry g) (ν ⊗ₘ p)) {lam c bound : ℝ}
    (hval_lt : frakTEReal 1 P ν p q (fun s wh ↦ lam * g s wh) - (c : EReal) < (bound : EReal)) :
    lam * ∫ z : S × Wh, g z.1 z.2 ∂(ν ⊗ₘ p) - (klDiv ν P).toReal < bound + c := by
  have hfrak_ne_top : frakTEReal 1 P ν p q (fun s wh ↦ lam * g s wh) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_sub_coe] at hval_lt; exact (EReal.coe_lt_top _).not_ge hval_lt.le
  have hdiv_ne_top : ∫⁻ s, klDiv (p s) (q s) ∂ν ≠ ⊤ := fun hdiv_top ↦
    hfrak_ne_top (frakTEReal_of_eq_top _ (by simpa only [renyiDiv_one] using hdiv_top))
  have hdiv1 : ∫⁻ s, renyiDiv 1 (p s) (q s) ∂ν ≠ ⊤ := by simpa only [renyiDiv_one] using hdiv_ne_top
  rw [frakTEReal_of_ne_top _ hdiv1] at hval_lt
  have hexp_ne_top :
      ∫⁻ x : S × Wh, EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) ∂(P ⊗ₘ q) ≠ ⊤ := by
    intro hexp_top
    have hlog_top : ENNReal.log (∫⁻ x : S × Wh,
        EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) ∂(P ⊗ₘ q)) = ⊤ := by
      rw [hexp_top, ENNReal.log_top]
    rw [hlog_top, EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _), EReal.top_sub_coe]
      at hval_lt
    exact (EReal.coe_lt_top _).not_ge hval_lt.le
  have hexp_pos :
      0 < ∫⁻ x : S × Wh, EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) ∂(P ⊗ₘ q) := by
    by_contra! h0
    have hmeas : Measurable fun x : S × Wh ↦ EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) :=
      ((hg.const_mul lam).coe_real_ereal).ereal_exp
    obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff hmeas).1 (nonpos_iff_eq_zero.1 h0)).exists
    simp only [Pi.zero_apply, EReal.exp_coe, ENNReal.ofReal_eq_zero] at hx
    exact (Real.exp_pos _).not_ge hx
  obtain ⟨hνP, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hexp_ofReal : (fun x : S × Wh ↦ EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal)) =
      fun x : S × Wh ↦ ENNReal.ofReal (Real.exp (lam * g x.1 x.2)) := by ext x; rw [EReal.exp_coe]
  have hexp_int : Integrable (fun x : S × Wh ↦ Real.exp (lam * g x.1 x.2)) (P ⊗ₘ q) := by
    refine (lintegral_ofReal_ne_top_iff_integrable ((hg.const_mul lam).exp.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).1 ?_
    change ∫⁻ x : S × Wh, ENNReal.ofReal (Real.exp (lam * g x.1 x.2)) ∂(P ⊗ₘ q) ≠ ⊤
    rwa [← hexp_ofReal]
  have hJ_int : Integrable (fun s ↦ ∫ wh, Real.exp (lam * g s wh) ∂(q s)) P :=
    hexp_int.integral_compProd
  have hJ_ae_pos : ∀ᵐ s ∂P, 0 < ∫ wh, Real.exp (lam * g s wh) ∂(q s) :=
    hexp_int.ae_of_compProd.mono fun _ hs ↦ integral_exp_pos hs
  let A : S → ℝ := fun s ↦ lam * ∫ wh, g s wh ∂(p s)
  let J : S → ℝ := fun s ↦ ∫ wh, Real.exp (lam * g s wh) ∂(q s)
  let B : S → ℝ := fun s ↦ Real.log (J s)
  have hA_int : Integrable A ν := (hgp.integral_compProd).const_mul lam
  have hB_meas_P : AEMeasurable B P :=
    Real.measurable_log.comp_aemeasurable hJ_int.aestronglyMeasurable.aemeasurable
  have hB_meas_ν : AEMeasurable B ν := hB_meas_P.mono_ac hνP
  have hB_posPart_int : Integrable (fun s ↦ max (B s) 0) ν := by
    have hkl_int := (integrable_klFun_rnDeriv_iff hνP).2 hllr
    refine (integrable_toReal_rnDeriv_mul_iff hνP).1 <| (hkl_int.add hJ_int).mono'
      (((Measure.measurable_rnDeriv ν P).ennreal_toReal.aemeasurable.mul
        (hB_meas_P.max aemeasurable_const)).aestronglyMeasurable) ?_
    filter_upwards [hJ_ae_pos] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))]
    have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun
      (x := (ν.rnDeriv P s).toReal) ENNReal.toReal_nonneg (max (B s) 0)
    have hexp_le : Real.exp (max (B s) 0) ≤ J s + 1 := by
      rcases le_total (J s) 1 with h1 | h1
      · rw [max_eq_right (Real.log_nonpos hs.le h1), Real.exp_zero]; linarith [hs.le]
      · rw [max_eq_left (Real.log_nonneg h1), Real.exp_log hs]; linarith
    dsimp only [Pi.add_apply]; linarith
  have hpt : ∀ᵐ s ∂ν, ENNReal.ofReal (max (A s) 0) + ENNReal.ofReal (max (-B s) 0) ≤
      klDiv (p s) (q s) + (ENNReal.ofReal (max (-A s) 0) + ENNReal.ofReal (max (B s) 0)) := by
    filter_upwards [hgp.ae_of_compProd, hνP.ae_le hexp_int.ae_of_compProd] with s hgs hexs
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := p s) (ν := q s)
      (Integrable.const_mul hgs lam) hexs
    have hA_eq_s : ∫ wh, lam * g s wh ∂(p s) = A s := integral_const_mul lam _
    change ENNReal.ofReal (∫ wh, lam * g s wh ∂(p s) - B s) ≤ klDiv (p s) (q s) at hdv
    rw [hA_eq_s] at hdv
    have hreal_ineq : max (A s) 0 + max (-B s) 0 ≤
        max (A s - B s) 0 + (max (-A s) 0 + max (B s) 0) := by
      rcases le_total (A s) 0 with ha | ha <;> rcases le_total (B s) 0 with hb | hb <;>
        simp only [max_eq_left, max_eq_right, neg_nonneg, neg_nonpos, *] <;>
        rcases le_total (A s - B s) 0 with hab | hab <;>
        simp only [max_eq_left, max_eq_right, *] <;> linarith
    have hmax_sub : ENNReal.ofReal (max (A s - B s) 0) = ENNReal.ofReal (A s - B s) := by
      rcases le_total (A s - B s) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
      · rw [max_eq_left h]
    have h_ofReal := ENNReal.ofReal_le_ofReal hreal_ineq
    rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ENNReal.ofReal_add (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
      ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _), hmax_sub] at h_ofReal
    exact h_ofReal.trans (add_le_add hdv le_rfl)
  have hlint_mono := lintegral_mono_ae hpt
  have hA_neg_meas : AEMeasurable (fun s ↦ ENNReal.ofReal (max (-A s) 0)) ν :=
    (hA_int.aemeasurable.neg.max aemeasurable_const).ennreal_ofReal
  have hB_pos_meas : AEMeasurable (fun s ↦ ENNReal.ofReal (max (B s) 0)) ν :=
    hB_posPart_int.aemeasurable.ennreal_ofReal
  have hsplit_lhs : ∫⁻ s, (ENNReal.ofReal (max (A s) 0) + ENNReal.ofReal (max (-B s) 0)) ∂ν =
      ∫⁻ s, ENNReal.ofReal (max (A s) 0) ∂ν + ∫⁻ s, ENNReal.ofReal (max (-B s) 0) ∂ν := by
    have h := lintegral_add_right' (fun s ↦ ENNReal.ofReal (max (A s) 0))
      (hB_meas_ν.neg.max (aemeasurable_const (b := (0 : ℝ)))).ennreal_ofReal
    simpa only [Pi.add_apply, Pi.neg_apply] using h
  have hsplit_rhs :
      ∫⁻ s, (klDiv (p s) (q s) + (ENNReal.ofReal (max (-A s) 0) +
        ENNReal.ofReal (max (B s) 0))) ∂ν =
      ∫⁻ s, klDiv (p s) (q s) ∂ν +
        (∫⁻ s, ENNReal.ofReal (max (-A s) 0) ∂ν + ∫⁻ s, ENNReal.ofReal (max (B s) 0) ∂ν) := by
    have hr1 := lintegral_add_right' (fun s ↦ klDiv (p s) (q s)) (hA_neg_meas.add hB_pos_meas)
    have hr2 := lintegral_add_right' (fun s ↦ ENNReal.ofReal (max (-A s) 0)) hB_pos_meas
    simpa only [Pi.add_apply] using hr1.trans (congrArg (∫⁻ s, klDiv (p s) (q s) ∂ν + ·) hr2)
  rw [hsplit_lhs, hsplit_rhs] at hlint_mono
  have hA_pos_int := hA_int.pos_part
  have hA_neg_int := hA_int.neg.pos_part
  have hA_neg_top : ∫⁻ s, ENNReal.ofReal (max (-A s) 0) ∂ν ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hA_neg_int.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_max_right _ _)).2 hA_neg_int
  have hB_pos_top : ∫⁻ s, ENNReal.ofReal (max (B s) 0) ∂ν ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hB_posPart_int.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_max_right _ _)).2 hB_posPart_int
  have hB_neg_int : Integrable (fun s ↦ max (-B s) 0) ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hB_meas_ν.neg.max aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_max_right _ _)).1 ?_
    have hrhs_lt : ∫⁻ s, klDiv (p s) (q s) ∂ν +
        (∫⁻ s, ENNReal.ofReal (max (-A s) 0) ∂ν + ∫⁻ s, ENNReal.ofReal (max (B s) 0) ∂ν) < ⊤ :=
      ENNReal.add_lt_top.2 ⟨hdiv_ne_top.lt_top,
        ENNReal.add_lt_top.2 ⟨hA_neg_top.lt_top, hB_pos_top.lt_top⟩⟩
    exact ((le_add_self.trans hlint_mono).trans_lt hrhs_lt).ne
  have hB_int : Integrable B ν := by
    have hsplit : B = fun s ↦ max (B s) 0 - max (-B s) 0 := by
      ext s; rcases le_total (B s) 0 with hb | hb <;> simp [hb]
    rw [hsplit]; exact hB_posPart_int.sub hB_neg_int
  have hA_pos_eq : ∫⁻ s, ENNReal.ofReal (max (A s) 0) ∂ν = ENNReal.ofReal (∫ s, max (A s) 0 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hA_pos_int (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
  have hA_neg_eq : ∫⁻ s, ENNReal.ofReal (max (-A s) 0) ∂ν =
      ENNReal.ofReal (∫ s, max (-A s) 0 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hA_neg_int (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
  have hB_pos_eq : ∫⁻ s, ENNReal.ofReal (max (B s) 0) ∂ν = ENNReal.ofReal (∫ s, max (B s) 0 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hB_posPart_int
      (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
  have hB_neg_eq : ∫⁻ s, ENNReal.ofReal (max (-B s) 0) ∂ν =
      ENNReal.ofReal (∫ s, max (-B s) 0 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hB_neg_int (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
  rw [hA_pos_eq, hA_neg_eq, hB_pos_eq, hB_neg_eq, ← ENNReal.ofReal_toReal hdiv_ne_top] at hlint_mono
  have hsum1 : ENNReal.ofReal (∫ s, max (A s) 0 ∂ν) + ENNReal.ofReal (∫ s, max (-B s) 0 ∂ν) =
      ENNReal.ofReal (∫ s, max (A s) 0 ∂ν + ∫ s, max (-B s) 0 ∂ν) :=
    (ENNReal.ofReal_add (integral_nonneg fun _ ↦ le_max_right _ _)
      (integral_nonneg fun _ ↦ le_max_right _ _)).symm
  have hnnA : 0 ≤ ∫ s, max (-A s) 0 ∂ν := integral_nonneg fun _ ↦ le_max_right _ _
  have hnnB : 0 ≤ ∫ s, max (B s) 0 ∂ν := integral_nonneg fun _ ↦ le_max_right _ _
  have hsum2 : ENNReal.ofReal (∫⁻ s, klDiv (p s) (q s) ∂ν).toReal +
      (ENNReal.ofReal (∫ s, max (-A s) 0 ∂ν) + ENNReal.ofReal (∫ s, max (B s) 0 ∂ν)) =
      ENNReal.ofReal ((∫⁻ s, klDiv (p s) (q s) ∂ν).toReal +
        (∫ s, max (-A s) 0 ∂ν + ∫ s, max (B s) 0 ∂ν)) := by
    rw [← ENNReal.ofReal_add hnnA hnnB,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (add_nonneg hnnA hnnB)]
  rw [hsum1, hsum2, ENNReal.ofReal_le_ofReal_iff
    (add_nonneg ENNReal.toReal_nonneg (add_nonneg hnnA hnnB))] at hlint_mono
  have hA_split : ∫ s, A s ∂ν = ∫ s, max (A s) 0 ∂ν - ∫ s, max (-A s) 0 ∂ν := by
    have hA_neg_int' : Integrable (fun s ↦ max (-A s) 0) ν := hA_neg_int
    rw [← integral_sub hA_pos_int hA_neg_int']
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      rcases le_total (A s) 0 with h | h <;> simp [h])
  have hB_split : ∫ s, B s ∂ν = ∫ s, max (B s) 0 ∂ν - ∫ s, max (-B s) 0 ∂ν := by
    rw [← integral_sub hB_posPart_int hB_neg_int]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      rcases le_total (B s) 0 with h | h <;> simp [h])
  have hA_eq : ∫ s, A s ∂ν = lam * ∫ z : S × Wh, g z.1 z.2 ∂(ν ⊗ₘ p) := by
    dsimp only [A]; rw [integral_const_mul]; congr 1; exact (Measure.integral_compProd hgp).symm
  have hexp_B_ae : (fun s ↦ Real.exp (B s)) =ᵐ[P] J := hJ_ae_pos.mono fun _ hs ↦ Real.exp_log hs
  have hdv_S := (ENNReal.ofReal_le_iff_le_toReal hkl).1
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hB_int (hJ_int.congr hexp_B_ae.symm))
  have hJ_eq : ∫ s, Real.exp (B s) ∂P = ∫ x : S × Wh, Real.exp (lam * g x.1 x.2) ∂(P ⊗ₘ q) := by
    rw [integral_congr_ae hexp_B_ae, Measure.integral_compProd hexp_int]
  have hlog_eq : ENNReal.log (∫⁻ x : S × Wh, EReal.exp ((lam * g x.1 x.2 : ℝ) : EReal) ∂(P ⊗ₘ q)) =
      ((Real.log (∫ x : S × Wh, Real.exp (lam * g x.1 x.2) ∂(P ⊗ₘ q)) : ℝ) : EReal) := by
    rw [ENNReal.log_pos_real hexp_pos.ne' hexp_ne_top, hexp_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  have hdiv_eq : (∫⁻ s, renyiDiv 1 (p s) (q s) ∂ν).toReal =
      (∫⁻ s, klDiv (p s) (q s) ∂ν).toReal := by simp_rw [renyiDiv_one]
  rw [← ENNReal.ofReal_toReal hdiv1, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    hdiv_eq, hlog_eq, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hval_lt
  rw [hJ_eq] at hdv_S; rw [← hA_eq]; linarith

private lemma rpow_integral_le_integral_rpow {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] {f : W → ℝ} (hf0 : ∀ w, 0 ≤ f w)
    {r : ℝ} (hr : 1 ≤ r) (hf : Integrable f μ) (hfr : Integrable (fun w ↦ f w ^ r) μ) :
    (∫ w, f w ∂μ) ^ r ≤ ∫ w, f w ^ r ∂μ := by
  rcases hr.eq_or_lt with h1 | hr_lt
  · rw [← h1]; simp
  have hq : r.HolderConjugate (r / (r - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hr_lt).2 rfl
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq
    hf.aemeasurable.ennreal_ofReal (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [ENNReal.one_rpow, lintegral_one, measure_univ, mul_one] at hholder
  have hpow := ENNReal.rpow_le_rpow hholder (zero_lt_one.trans hr_lt).le
  simp only [Pi.mul_apply, mul_one] at hpow
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hr_lt).ne', ENNReal.rpow_one,
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0)] at hpow
  have hr_eq : (fun w ↦ ENNReal.ofReal (f w) ^ r) = fun w ↦ ENNReal.ofReal (f w ^ r) := by
    ext w; exact ENNReal.ofReal_rpow_of_nonneg (hf0 w) (zero_lt_one.trans hr_lt).le
  rw [hr_eq, ← ofReal_integral_eq_lintegral_ofReal hfr
    (ae_of_all _ fun w ↦ Real.rpow_nonneg (hf0 w) _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hf0) (zero_lt_one.trans hr_lt).le,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun w ↦ Real.rpow_nonneg (hf0 w) _)] at hpow
  exact hpow

/-- Variational extraction for `frakTRpowEReal`: when
`frakTRpowEReal (ENNReal.ofReal α) P ν κ q f lam - c < bound` with `1 < α` and
`α / (α - 1) ≤ lam`, establishes `ν`-integrability of `log ∫ f dκ` and
`lam * ∫ s, log ∫ f d(κ s) dν - (klDiv ν P).toReal < bound + c`. -/
theorem frakTRpowEReal_lt_variational {S W : Type*} [MeasurableSpace S] [MeasurableSpace W]
    [StandardBorelSpace W] {P ν : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hkl : klDiv ν P ≠ ⊤) {κ q : Kernel S W} [IsMarkovKernel κ] [IsMarkovKernel q]
    {α lam : ℝ} (hα : 1 < α) (hlam : α / (α - 1) ≤ lam)
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {ΔS : S → ℝ} (hΔ_pos : ∀ᵐ s ∂ν, 0 < ΔS s) (hΔ_log : Integrable (fun s ↦ Real.log (ΔS s)) ν)
    (hκ_f_int : ∀ᵐ s ∂ν, Integrable (f s) (κ s))
    (hκ_le : ∀ᵐ s ∂ν, ΔS s ≤ ∫ w, f s w ∂(κ s))
    {c bound : ℝ}
    (hval_lt : frakTRpowEReal (ENNReal.ofReal α) P ν κ q f lam - (c : EReal) < (bound : EReal)) :
    Integrable (fun s ↦ Real.log (∫ w, f s w ∂(κ s))) ν ∧
      lam * ∫ s, Real.log (∫ w, f s w ∂(κ s)) ∂ν - (klDiv ν P).toReal < bound + c := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hq_pos : 0 < α / (α - 1) := div_pos hα0 hsub
  have hC_pos : 0 < (α - 1) / α := div_pos hsub hα0
  have hlam_pos : 0 < lam := hq_pos.trans_le hlam
  let r : ℝ := lam * ((α - 1) / α)
  have hr1 : 1 ≤ r := by
    dsimp [r]; calc 1 = (α / (α - 1)) * ((α - 1) / α) := by field_simp [hα0.ne', hsub.ne']
      _ ≤ lam * ((α - 1) / α) := mul_le_mul_of_nonneg_right hlam hC_pos.le
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_mul : r * (α / (α - 1)) = lam := by dsimp [r]; field_simp [hα0.ne', hsub.ne']
  have hfrak_ne_top : frakTRpowEReal (ENNReal.ofReal α) P ν κ q f lam ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_sub_coe] at hval_lt; exact (EReal.coe_lt_top _).not_ge hval_lt.le
  have hdiv_ne_top : ∫⁻ s, renyiDiv (ENNReal.ofReal α) (κ s) (q s) ∂ν ≠ ⊤ := fun hdiv_top ↦
    hfrak_ne_top (by rw [frakTRpowEReal_def, ite_eq_left hdiv_top])
  rw [frakTRpowEReal_of_ne_top _ _ hdiv_ne_top] at hval_lt
  have hpow_ne_top : ∫⁻ x : S × W, ENNReal.ofReal (f x.1 x.2) ^ lam ∂(P ⊗ₘ q) ≠ ⊤ := by
    intro htop
    have hlog_top : ENNReal.log (∫⁻ x : S × W,
        ENNReal.ofReal (f x.1 x.2) ^ lam ∂(P ⊗ₘ q)) = ⊤ := by rw [htop, ENNReal.log_top]
    rw [hlog_top, EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _), EReal.top_sub_coe]
      at hval_lt
    exact (EReal.coe_lt_top _).not_ge hval_lt.le
  have hD_meas : Measurable (fun s ↦ renyiDiv (ENNReal.ofReal α) (κ s) (q s)) :=
    Kernel.measurable_renyiDiv κ q (ENNReal.ofReal α)
  have hD_ae : ∀ᵐ s ∂ν, renyiDiv (ENNReal.ofReal α) (κ s) (q s) ≠ ⊤ :=
    (ae_lt_top hD_meas hdiv_ne_top).mono fun _ h ↦ h.ne
  have hD_int : Integrable (fun s ↦ (renyiDiv (ENNReal.ofReal α) (κ s) (q s)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hD_meas.aemeasurable hdiv_ne_top
  have hD_toReal : (∫⁻ s, renyiDiv (ENNReal.ofReal α) (κ s) (q s) ∂ν).toReal =
      ∫ s, (renyiDiv (ENNReal.ofReal α) (κ s) (q s)).toReal ∂ν :=
    (integral_toReal hD_meas.aemeasurable (hD_ae.mono fun _ h ↦ h.lt_top)).symm
  let fPos : S → W → ℝ := fun s w ↦ max (f s w) 0
  have hfPos_meas : Measurable (Function.uncurry fPos) := hf.max measurable_const
  let h : S → W → ℝ := fun s w ↦ fPos s w ^ r
  have hh_meas : Measurable (Function.uncurry h) := hfPos_meas.pow_const r
  have hh_nn : ∀ s w, 0 ≤ h s w := fun s w ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hpow_eq : (fun x : S × W ↦ ENNReal.ofReal (f x.1 x.2) ^ lam) =
      fun x : S × W ↦ ENNReal.ofReal (h x.1 x.2 ^ (α / (α - 1))) := by
    ext x
    have hf_ofReal : ENNReal.ofReal (f x.1 x.2) = ENNReal.ofReal (fPos x.1 x.2) := by
      rcases le_total (f x.1 x.2) 0 with hx | hx
      · simp [fPos, max_eq_right hx, ENNReal.ofReal_of_nonpos hx]
      · simp [fPos, max_eq_left hx]
    rw [hf_ofReal, ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hlam_pos.le]
    congr 1; dsimp only [h]; rw [← Real.rpow_mul (le_max_right _ _), hr_mul]
  have hInt_h : Integrable (fun p : S × W ↦ h p.1 p.2 ^ (α / (α - 1))) (P ⊗ₘ q) := by
    refine (lintegral_ofReal_ne_top_iff_integrable ((hh_meas.pow_const _).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ Real.rpow_nonneg (hh_nn p.1 p.2) _)).1 ?_
    change ∫⁻ p : S × W, ENNReal.ofReal (h p.1 p.2 ^ (α / (α - 1))) ∂(P ⊗ₘ q) ≠ ⊤
    rwa [← hpow_eq]
  obtain ⟨hνP, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hInt_κ : ∀ᵐ s ∂ν, Integrable (h s) (κ s) := by
    filter_upwards [hD_ae, hνP.ae_le hInt_h.ae_of_compProd] with s hDs hqs
    simp only [Kernel.prodMkLeft_apply] at hqs
    exact integrable_of_rpow_integrable_of_renyiDiv_ne_top hα hDs
      (hh_meas.comp measurable_prodMk_left).aemeasurable (ae_of_all _ (hh_nn s)) hqs
  have hlog_pt : ∀ᵐ s ∂ν, Real.log (ΔS s) ≤ Real.log (∫ w, f s w ∂(κ s)) ∧
      r * Real.log (∫ w, f s w ∂(κ s)) ≤ Real.log (∫ w, h s w ∂(κ s)) ∧
      0 < ∫ w, h s w ∂(κ s) := by
    filter_upwards [hΔ_pos, hκ_f_int, hκ_le, hInt_κ] with s hΔs hfs hle hhs
    have hfPos_int : Integrable (fPos s) (κ s) := hfs.pos_part
    have hf_pos : 0 < ∫ w, f s w ∂(κ s) := hΔs.trans_le hle
    have hle_pos : ∫ w, f s w ∂(κ s) ≤ ∫ w, fPos s w ∂(κ s) :=
      integral_mono hfs hfPos_int fun w ↦ le_max_left _ _
    have hjensen :=
      rpow_integral_le_integral_rpow (κ s) (fun w ↦ le_max_right _ _) hr1 hfPos_int hhs
    have hpow_le : (∫ w, f s w ∂(κ s)) ^ r ≤ ∫ w, h s w ∂(κ s) :=
      (Real.rpow_le_rpow hf_pos.le hle_pos hr_pos.le).trans hjensen
    have hrpow_pos : 0 < (∫ w, f s w ∂(κ s)) ^ r := Real.rpow_pos_of_pos hf_pos r
    refine ⟨Real.log_le_log hΔs hle, ?_, hrpow_pos.trans_le hpow_le⟩
    rw [← Real.log_rpow hf_pos r]; exact Real.log_le_log hrpow_pos hpow_le
  have hpos_h : ∀ᵐ s ∂ν, 0 < ∫ w, h s w ∂(κ s) := hlog_pt.mono fun _ h ↦ h.2.2
  let J : S → ℝ := fun s ↦ ∫ w, h s w ^ (α / (α - 1)) ∂(q s)
  have hJ_int : Integrable J P := hInt_h.integral_compProd
  have hJ_nn : ∀ᵐ s ∂P, 0 ≤ J s :=
    (Measure.ae_ae_of_ae_compProd (ae_of_all _ fun p ↦ Real.rpow_nonneg (hh_nn p.1 p.2) _)).mono
      fun _ hs ↦ integral_nonneg_of_ae hs
  have hJ_pos_ν : ∀ᵐ s ∂ν, 0 < J s := by
    filter_upwards [hD_ae, hνP.ae_le hInt_h.ae_of_compProd, hpos_h] with s hDs hqs hκs
    simp only [Kernel.prodMkLeft_apply] at hqs
    have hle := integral_le_exp_renyiDiv_mul_integral_rpow hα hDs
      (hh_meas.comp measurable_prodMk_left).aemeasurable (ae_of_all _ (hh_nn s)) hqs
    dsimp only [Function.comp_def, Function.uncurry] at hle
    rcases (integral_nonneg fun w ↦ Real.rpow_nonneg (hh_nn s w) _ : 0 ≤ J s).eq_or_lt
      with h0 | hlt
    · change 0 = J s at h0
      rw [show ∫ w, h s w ^ (α / (α - 1)) ∂(q s) = J s from rfl, ← h0,
        Real.zero_rpow hC_pos.ne', mul_zero] at hle
      exact absurd (hκs.trans_le hle) (lt_irrefl 0)
    · exact hlt
  have hJ_log_pos_int : Integrable (fun s ↦ max (Real.log (J s)) 0) ν := by
    have hkl_int := (integrable_klFun_rnDeriv_iff hνP).2 hllr
    refine (integrable_toReal_rnDeriv_mul_iff hνP).1 <| (hkl_int.add hJ_int).mono'
      (((Measure.measurable_rnDeriv ν P).ennreal_toReal.aemeasurable.mul
        ((Real.measurable_log.comp_aemeasurable hJ_int.aestronglyMeasurable.aemeasurable).max
          aemeasurable_const)).aestronglyMeasurable) ?_
    filter_upwards [hJ_nn] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))]
    have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun
      (x := (ν.rnDeriv P s).toReal) ENNReal.toReal_nonneg (max (Real.log (J s)) 0)
    have hexp_le : Real.exp (max (Real.log (J s)) 0) ≤ J s + 1 := by
      rcases le_total (J s) 1 with h1 | h1
      · rw [max_eq_right (Real.log_nonpos hs h1), Real.exp_zero]; linarith
      · rw [max_eq_left (Real.log_nonneg h1), Real.exp_log (zero_lt_one.trans_le h1)]; linarith
    dsimp only [Pi.add_apply]; linarith
  let U : S → ℝ := fun s ↦ ((α - 1) / α) *
    ((renyiDiv (ENNReal.ofReal α) (κ s) (q s)).toReal + max (Real.log (J s)) 0)
  have hU_int : Integrable U ν := (hD_int.add hJ_log_pos_int).const_mul _
  have hpt_upper : ∀ᵐ s ∂ν, Real.log (∫ w, h s w ∂(κ s)) ≤ U s := by
    filter_upwards [hD_ae, hνP.ae_le hInt_h.ae_of_compProd, hpos_h] with s hDs hqs hκs
    simp only [Kernel.prodMkLeft_apply] at hqs
    exact (log_integral_rpow_le_renyiDiv hα hDs
      (hh_meas.comp measurable_prodMk_left).aemeasurable (ae_of_all _ (hh_nn s)) hqs hκs).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) hC_pos.le)
  have hInt_log_h : Integrable (fun s ↦ Real.log (∫ w, h s w ∂(κ s))) ν := by
    refine ((hΔ_log.const_mul r).norm.add hU_int.norm).mono'
      ((hh_meas.stronglyMeasurable.integral_kernel_prod_right).measurable.log
        |>.aestronglyMeasurable) ?_
    filter_upwards [hlog_pt, hpt_upper] with s ⟨hlo1, hlo2, _⟩ hhi
    have hlo : r * Real.log (ΔS s) ≤ Real.log (∫ w, h s w ∂(κ s)) :=
      (mul_le_mul_of_nonneg_left hlo1 hr_pos.le).trans hlo2
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (r * Real.log (ΔS s)), abs_nonneg (U s)],
      by linarith [le_abs_self (U s), abs_nonneg (r * Real.log (ΔS s))]⟩
  have hf_log_int : Integrable (fun s ↦ Real.log (∫ w, f s w ∂(κ s))) ν := by
    refine (hΔ_log.norm.add (hU_int.const_mul r⁻¹).norm).mono'
      ((hf.stronglyMeasurable.integral_kernel_prod_right).measurable.log.aestronglyMeasurable) ?_
    filter_upwards [hlog_pt, hpt_upper] with s ⟨hlo1, hlo2, _⟩ hhi
    have hhi' : Real.log (∫ w, f s w ∂(κ s)) ≤ r⁻¹ * U s := by
      have hm := mul_le_mul_of_nonneg_left (hlo2.trans hhi) (inv_nonneg.2 hr_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at hm
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (ΔS s)), abs_nonneg (r⁻¹ * U s)],
      by linarith [le_abs_self (r⁻¹ * U s), abs_nonneg (Real.log (ΔS s))]⟩
  have hvar := integral_log_integral_rpow_le_renyiDiv_add_klDiv (μ := P) (ν := ν) (κ := κ) (η := q)
    hα hkl hD_ae hD_int hh_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ hh_nn p.1 p.2)
    hInt_h hpos_h hInt_log_h
  have hmul := mul_le_mul_of_nonneg_left hvar hq_pos.le
  rw [← mul_assoc, show (α / (α - 1)) * ((α - 1) / α) = 1 by field_simp [hα0.ne', hsub.ne'],
    one_mul] at hmul
  have hf_le_h : lam * ∫ s, Real.log (∫ w, f s w ∂(κ s)) ∂ν ≤
      (α / (α - 1)) * ∫ s, Real.log (∫ w, h s w ∂(κ s)) ∂ν := by
    have hmono := integral_mono_ae (hf_log_int.const_mul r) hInt_log_h
      (hlog_pt.mono fun _ hx ↦ hx.2.1)
    rw [integral_const_mul] at hmono
    have hmul' := mul_le_mul_of_nonneg_left hmono hq_pos.le
    rw [← mul_assoc, mul_comm (α / (α - 1)) r, hr_mul] at hmul'
    exact hmul'
  have hpow_fun : (fun x : S × W ↦ h x.1 x.2 ^ (α / (α - 1))) =
      fun x : S × W ↦ fPos x.1 x.2 ^ lam := by
    ext x; dsimp only [h]; rw [← Real.rpow_mul (le_max_right _ _), hr_mul]
  have hpow_fun_pt : ∀ x : S × W, h x.1 x.2 ^ (α / (α - 1)) = fPos x.1 x.2 ^ lam := fun x ↦ by
    dsimp only [h]; rw [← Real.rpow_mul (le_max_right _ _), hr_mul]
  have hJ_int_pos : 0 < ∫ x : S × W, fPos x.1 x.2 ^ lam ∂(P ⊗ₘ q) := by
    rw [← hpow_fun, Measure.integral_compProd hInt_h]
    have hne : ∫ s, J s ∂P ≠ 0 := fun h0 ↦ by
      have hzero := (integral_eq_zero_iff_of_nonneg_ae hJ_nn hJ_int).1 h0
      obtain ⟨s, hsz, hsp⟩ := ((show ∀ᵐ s ∂ν, J s = 0 from hνP.ae_le hzero).and hJ_pos_ν).exists
      exact hsp.ne' hsz
    exact lt_of_le_of_ne (integral_nonneg_of_ae hJ_nn) hne.symm
  have hpow_lint_pos : 0 < ∫⁻ x : S × W, ENNReal.ofReal (f x.1 x.2) ^ lam ∂(P ⊗ₘ q) := by
    rw [hpow_eq]; simp_rw [hpow_fun_pt]
    rw [← ofReal_integral_eq_lintegral_ofReal (hpow_fun ▸ hInt_h)
      (ae_of_all _ fun p ↦ Real.rpow_nonneg (le_max_right _ _) _), ENNReal.ofReal_pos]
    exact hJ_int_pos
  have hlog_eq : ENNReal.log (∫⁻ x : S × W, ENNReal.ofReal (f x.1 x.2) ^ lam ∂(P ⊗ₘ q)) =
      ((Real.log (∫ x : S × W, fPos x.1 x.2 ^ lam ∂(P ⊗ₘ q)) : ℝ) : EReal) := by
    rw [ENNReal.log_pos_real hpow_lint_pos.ne' hpow_ne_top, hpow_eq]
    simp_rw [hpow_fun_pt]
    rw [← ofReal_integral_eq_lintegral_ofReal (hpow_fun ▸ hInt_h)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _)]
  rw [← ENNReal.ofReal_toReal hdiv_ne_top, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, hlog_eq, ← EReal.coe_add, ← EReal.coe_sub,
    EReal.coe_lt_coe_iff] at hval_lt
  rw [← hD_toReal] at hmul; simp_rw [hpow_fun_pt] at hmul
  exact ⟨hf_log_int, by linarith⟩

private lemma ereal_sub_coe_sub_coe (x : EReal) (b c : ℝ) :
    x - (b : EReal) - (c : EReal) = x - ((b + c : ℝ) : EReal) := by
  cases x with
  | bot => simp
  | top => simp
  | coe r => simp only [← EReal.coe_sub]; congr 1; ring

end VariationalHelpers

section TailLemmas

/-- **KL tail lemma** (`lem:tailKL`) in `EReal`. -/
theorem log_measure_gt_le_lemTailKL {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f Δ : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) (g : S → Wh → ℝ) {δ ε : ℝ} (hδ : 0 < δ) :
    ENNReal.log (P {p : S × W | Δ p.1 p.2 < f p.1 p.2}) ≤
      max (Real.log δ : EReal)
        (⨆ (ν : ProbabilityMeasure (S × W)) (_ : (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ),
          ⨅ (p : Kernel S Wh) (_ : p ∈ tailDistortionSet (ν : Measure (S × W)) Δ g ε)
            (lam : ℝ) (_ : 0 ≤ lam),
            -((klDiv (ν : Measure (S × W)) P : ℝ≥0∞) : EReal) -
              ((lam * (∫ z : S × W, Δ z.1 z.2 ∂(ν : Measure (S × W)) - ε -
                ∫ z : S × Wh, g z.1 z.2 ∂((ν : Measure (S × W)).fst ⊗ₘ p)) : ℝ) : EReal)) := by
  have _ := hδ
  let B : Set (S × W) := {p : S × W | Δ p.1 p.2 < f p.1 p.2}
  change ENNReal.log (P B) ≤ _
  by_cases hPB : P B = 0
  · rw [hPB, ENNReal.log_zero]; exact bot_le
  have hB_meas : MeasurableSet B := measurableSet_lt hΔ hf
  obtain ⟨-, hkl_log⟩ := klDiv_cond_eq_of_nullMeasurableSet P hB_meas.nullMeasurableSet hPB
  let νm : Measure (S × W) := P[|B]
  have hν_prob : IsProbabilityMeasure νm := cond_isProbabilityMeasure hPB
  let ν : ProbabilityMeasure (S × W) := ⟨νm, hν_prob⟩
  by_cases hδ_mem : (klDiv νm P : EReal) ≤ Real.log (1 / δ)
  · have hν_mem : (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ :=
      mem_fDeltaSet_iff.mpr ⟨hν_prob, hδ_mem, ae_cond_mem hB_meas⟩
    refine le_trans ?_ (le_max_right _ _)
    refine le_iSup_of_le ν (le_iSup_of_le hν_mem (le_iInf₂ fun p hp ↦ le_iInf₂ fun lam hlam ↦ ?_))
    have hdist := (mem_tailDistortionSet_iff.1 hp).2.2.2.2
    rw [integral_sub_eq_of_mem_tailDistortionSet hp] at hdist
    have hmul_nonpos : lam * (∫ z : S × W, Δ z.1 z.2 ∂(ν : Measure (S × W)) - ε -
        ∫ z : S × Wh, g z.1 z.2 ∂((ν : Measure (S × W)).fst ⊗ₘ p)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
    have hkl_ne_top : klDiv νm P ≠ ⊤ :=
      klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P δ f Δ hν_mem)
    change ENNReal.log (P B) ≤ -((klDiv νm P : ℝ≥0∞) : EReal) - _
    rw [← hkl_log, ← ENNReal.ofReal_toReal hkl_ne_top, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  · refine le_trans ?_ (le_max_left _ _)
    push Not at hδ_mem
    have hlog_inv : (Real.log (1 / δ) : EReal) = -(Real.log δ : EReal) := by
      rw [one_div, Real.log_inv, EReal.coe_neg]
    rw [hlog_inv] at hδ_mem
    have hlt := EReal.neg_lt_neg_iff.2 hδ_mem
    rw [neg_neg, hkl_log] at hlt; exact hlt.le

/-- Real-logarithm corollary of `log_measure_gt_le_lemTailKL` when
`0 < P {p | Δ p.1 p.2 < f p.1 p.2}`. -/
theorem real_log_measure_gt_le_lemTailKL {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f Δ : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) (g : S → Wh → ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hpos : 0 < P {p : S × W | Δ p.1 p.2 < f p.1 p.2}) :
    (Real.log (P.real {p : S × W | Δ p.1 p.2 < f p.1 p.2}) : EReal) ≤
      max (Real.log δ : EReal)
        (⨆ (ν : ProbabilityMeasure (S × W)) (_ : (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ),
          ⨅ (p : Kernel S Wh) (_ : p ∈ tailDistortionSet (ν : Measure (S × W)) Δ g ε)
            (lam : ℝ) (_ : 0 ≤ lam),
            -((klDiv (ν : Measure (S × W)) P : ℝ≥0∞) : EReal) -
              ((lam * (∫ z : S × W, Δ z.1 z.2 ∂(ν : Measure (S × W)) - ε -
                ∫ z : S × Wh, g z.1 z.2 ∂((ν : Measure (S × W)).fst ⊗ₘ p)) : ℝ) : EReal)) := by
  have h := log_measure_gt_le_lemTailKL P hf hΔ g (ε := ε) hδ
  rwa [ENNReal.log_pos_real hpos.ne' (measure_ne_top P _), ← measureReal_def] at h

/-- **Rényi tail lemma** (`lem:tailRenyi`) in `EReal`, guarding `0 < ∫ Δ`, `Integrable Δ`,
`Integrable f`, and `Integrable (log ∫ Δ)`. -/
theorem log_measure_gt_le_lemTailRenyi {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f Δ : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.log (P {p : S × W | Δ p.1 p.2 < f p.1 p.2}) ≤
      max (Real.log δ : EReal)
        (⨆ (ν : ProbabilityMeasure (S × W)) (_ : (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ),
          ⨅ (lam : ℝ) (_ : 0 ≤ lam)
            (_ : ∀ᵐ s ∂(ν : Measure (S × W)).fst,
              0 < ∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s))
            (_ : Integrable (Function.uncurry Δ) (ν : Measure (S × W)))
            (_ : ∀ᵐ s ∂(ν : Measure (S × W)).fst,
              Integrable (f s) ((ν : Measure (S × W)).condKernel s))
            (_ : Integrable (fun s ↦
              Real.log (∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s)))
              (ν : Measure (S × W)).fst)
            (_ : Integrable (fun s ↦
              Real.log (∫ w, f s w ∂((ν : Measure (S × W)).condKernel s)))
              (ν : Measure (S × W)).fst),
            -((klDiv (ν : Measure (S × W)) P : ℝ≥0∞) : EReal) -
              ((lam * ∫ s, (Real.log (∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s)) -
                Real.log (∫ w, f s w ∂((ν : Measure (S × W)).condKernel s)))
                ∂(ν : Measure (S × W)).fst : ℝ) : EReal)) := by
  have _ := hδ
  let B : Set (S × W) := {p : S × W | Δ p.1 p.2 < f p.1 p.2}
  change ENNReal.log (P B) ≤ _
  by_cases hPB : P B = 0
  · rw [hPB, ENNReal.log_zero]; exact bot_le
  have hB_meas : MeasurableSet B := measurableSet_lt hΔ hf
  obtain ⟨-, hkl_log⟩ := klDiv_cond_eq_of_nullMeasurableSet P hB_meas.nullMeasurableSet hPB
  let νm : Measure (S × W) := P[|B]
  have hν_prob : IsProbabilityMeasure νm := cond_isProbabilityMeasure hPB
  let ν : ProbabilityMeasure (S × W) := ⟨νm, hν_prob⟩
  by_cases hδ_mem : (klDiv νm P : EReal) ≤ Real.log (1 / δ)
  · have hν_mem : (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ :=
      mem_fDeltaSet_iff.mpr ⟨hν_prob, hδ_mem, ae_cond_mem hB_meas⟩
    refine le_trans ?_ (le_max_right _ _)
    refine le_iSup_of_le ν (le_iSup_of_le hν_mem ?_)
    refine le_iInf₂ fun lam hlam ↦ le_iInf fun hΔpos ↦ le_iInf fun hΔint ↦
      le_iInf fun hfint ↦ le_iInf fun hlogΔ ↦ le_iInf fun hlogf ↦ ?_
    have hdis : νm = νm.fst ⊗ₘ νm.condKernel := (νm.disintegrate νm.condKernel).symm
    have hlt_ae : ∀ᵐ s ∂νm.fst, ∀ᵐ w ∂(νm.condKernel s), Δ s w < f s w := by
      have hae : ∀ᵐ p ∂(νm.fst ⊗ₘ νm.condKernel), Δ p.1 p.2 < f p.1 p.2 := by
        rw [← hdis]; exact (mem_fDeltaSet_iff.1 hν_mem).2.2
      exact Measure.ae_ae_of_ae_compProd hae
    have hΔ_ker_int : ∀ᵐ s ∂νm.fst, Integrable (Δ s) (νm.condKernel s) := by
      have hc : Integrable (Function.uncurry Δ) (νm.fst ⊗ₘ νm.condKernel) := by
        rw [← hdis]; exact hΔint
      exact hc.ae_of_compProd
    have hle_pt : ∀ᵐ s ∂νm.fst, Real.log (∫ w, Δ s w ∂(νm.condKernel s)) -
        Real.log (∫ w, f s w ∂(νm.condKernel s)) ≤ 0 := by
      filter_upwards [hΔpos, hΔ_ker_int, hfint, hlt_ae] with s hpos hΔs hfs hlt
      exact sub_nonpos.2 (Real.log_le_log hpos
        (integral_mono_ae hΔs hfs (hlt.mono fun _ h ↦ h.le)))
    have hnonpos := integral_nonpos_of_ae hle_pt
    have hkl_ne_top : klDiv νm P ≠ ⊤ :=
      klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P δ f Δ hν_mem)
    change _ ≤ -((klDiv νm P : ℝ≥0∞) : EReal) -
      ((lam * ∫ s, (Real.log (∫ w, Δ s w ∂(νm.condKernel s)) -
        Real.log (∫ w, f s w ∂(νm.condKernel s))) ∂νm.fst : ℝ) : EReal)
    rw [← hkl_log, ← ENNReal.ofReal_toReal hkl_ne_top, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hlam hnonpos]
  · refine le_trans ?_ (le_max_left _ _)
    push Not at hδ_mem
    have hlog_inv : (Real.log (1 / δ) : EReal) = -(Real.log δ : EReal) := by
      rw [one_div, Real.log_inv, EReal.coe_neg]
    rw [hlog_inv] at hδ_mem
    have hlt := EReal.neg_lt_neg_iff.2 hδ_mem
    rw [neg_neg, hkl_log] at hlt; exact hlt.le

/-- Real-logarithm corollary of `log_measure_gt_le_lemTailRenyi` when
`0 < P {p | Δ p.1 p.2 < f p.1 p.2}`. -/
theorem real_log_measure_gt_le_lemTailRenyi {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f Δ : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) {δ : ℝ} (hδ : 0 < δ)
    (hpos : 0 < P {p : S × W | Δ p.1 p.2 < f p.1 p.2}) :
    (Real.log (P.real {p : S × W | Δ p.1 p.2 < f p.1 p.2}) : EReal) ≤
      max (Real.log δ : EReal)
        (⨆ (ν : ProbabilityMeasure (S × W)) (_ : (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ),
          ⨅ (lam : ℝ) (_ : 0 ≤ lam)
            (_ : ∀ᵐ s ∂(ν : Measure (S × W)).fst,
              0 < ∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s))
            (_ : Integrable (Function.uncurry Δ) (ν : Measure (S × W)))
            (_ : ∀ᵐ s ∂(ν : Measure (S × W)).fst,
              Integrable (f s) ((ν : Measure (S × W)).condKernel s))
            (_ : Integrable (fun s ↦
              Real.log (∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s)))
              (ν : Measure (S × W)).fst)
            (_ : Integrable (fun s ↦
              Real.log (∫ w, f s w ∂((ν : Measure (S × W)).condKernel s)))
              (ν : Measure (S × W)).fst),
            -((klDiv (ν : Measure (S × W)) P : ℝ≥0∞) : EReal) -
              ((lam * ∫ s, (Real.log (∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s)) -
                Real.log (∫ w, f s w ∂((ν : Measure (S × W)).condKernel s)))
                ∂(ν : Measure (S × W)).fst : ℝ) : EReal)) := by
  have h := log_measure_gt_le_lemTailRenyi P hf hΔ hδ
  rwa [ENNReal.log_pos_real hpos.ne' (measure_ne_top P _), ← measureReal_def] at h

end TailLemmas

section GeneralTail

/-- **General variable-size compressibility tail bound, Part i** (`th:generalTail` Part i,
eqs. `(20)`–`(21)`). -/
theorem prob_le_of_cond_renyi_kl {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [Nonempty W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f Δ : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) {g : S → Wh → ℝ}
    (hg : Measurable (Function.uncurry g)) {δ ε : ℝ} (hδ : 0 < δ)
    (hcond : ∀ (ν : ProbabilityMeasure (S × W)),
      (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ →
      (⨅ (p : Kernel S Wh) (_ : p ∈ tailDistortionSet (ν : Measure (S × W)) Δ g ε)
        (q : Kernel S Wh) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        frakTEReal 1 P.fst (ν : Measure (S × W)).fst p q (fun s wh ↦ lam * g s wh) -
          ((klDiv (ν : Measure (S × W))
            ((ν : Measure (S × W)).fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
          ((lam * (∫ z : S × W, Δ z.1 z.2 ∂(ν : Measure (S × W)) - ε) : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    P {p : S × W | Δ p.1 p.2 < f p.1 p.2} ≤ ENNReal.ofReal δ := by
  refine prob_le_of_forall_log_add P hδ fun η hη ↦
    (log_measure_gt_le_lemTailKL P hf hΔ g (ε := ε) hδ).trans ?_
  refine max_le (EReal.coe_le_coe_iff.2 (by linarith)) (iSup₂_le fun ν hν ↦ ?_)
  let νm : Measure (S × W) := (ν : Measure (S × W))
  have hkl_full : klDiv νm P ≠ ⊤ :=
    klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P δ f Δ hν)
  obtain ⟨hkl_chain, hkl_fst, hkl_cond⟩ := klDiv_fst_add_cond_eq hkl_full
  have hlt := (hcond ν hν).trans_lt
    (EReal.coe_lt_coe_iff.2 (by linarith : Real.log δ < Real.log δ + η))
  simp only [iInf_lt_iff] at hlt
  obtain ⟨p, hp, q, hq, lam, hlam, hval_lt⟩ := hlt
  have hval_lt' : frakTEReal 1 P.fst νm.fst p q (fun s wh ↦ lam * g s wh) -
      (((klDiv νm (νm.fst ⊗ₘ P.condKernel)).toReal +
        lam * (∫ z : S × W, Δ z.1 z.2 ∂νm - ε) : ℝ) : EReal) <
      ((Real.log δ + η : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_toReal hkl_cond, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg] at hval_lt
    rwa [ereal_sub_coe_sub_coe] at hval_lt
  have : IsMarkovKernel p := (mem_tailDistortionSet_iff.1 hp).1
  have hvar := frakTEReal_one_lt_variational hkl_fst hg
    (mem_tailDistortionSet_iff.1 hp).2.2.2.1 hval_lt'
  have hdist := (mem_tailDistortionSet_iff.1 hp).2.2.2.2
  rw [integral_sub_eq_of_mem_tailDistortionSet hp] at hdist
  refine iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le lam (iInf_le_of_le hlam.le ?_)))
  rw [← ENNReal.ofReal_toReal hkl_full, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff, hkl_chain,
    ENNReal.toReal_add hkl_fst hkl_cond]
  linarith

/-- **Lossless KL tail bound** (`main.tex` eq. `(23)` `\label{eq:ConditionRenyiSimpLoss}`). -/
theorem prob_le_of_lossless_kl {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f Δ : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) {δ : ℝ} (hδ : 0 < δ)
    (hcond : ∀ (ν : ProbabilityMeasure (S × W)),
      (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ →
      (⨅ (q : Kernel S W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam)
        (_ : Integrable (Function.uncurry f) (ν : Measure (S × W)))
        (_ : Integrable (Function.uncurry Δ) (ν : Measure (S × W))),
        frakTEReal 1 P.fst (ν : Measure (S × W)).fst (ν : Measure (S × W)).condKernel q
            (fun s w ↦ lam * f s w) -
          ((klDiv (ν : Measure (S × W))
            ((ν : Measure (S × W)).fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
          ((lam * ∫ z : S × W, Δ z.1 z.2 ∂(ν : Measure (S × W)) : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    P {p : S × W | Δ p.1 p.2 < f p.1 p.2} ≤ ENNReal.ofReal δ := by
  refine prob_le_of_cond_renyi_kl P hf hΔ hf (δ := δ) (ε := 0) hδ fun ν hν ↦ ?_
  let νm : Measure (S × W) := (ν : Measure (S × W))
  refine le_trans ?_ (hcond ν hν)
  refine le_iInf₂ fun q hq ↦ le_iInf₂ fun lam hlam ↦
    le_iInf fun hf_int ↦ le_iInf fun hΔ_int ↦ ?_
  let μ : Measure ((S × W) × W) := νm ⊗ₘ (νm.condKernel.comap Prod.fst measurable_fst)
  have hfst : μ.map Prod.fst = νm :=
    Measure.fst_compProd νm (νm.condKernel.comap Prod.fst measurable_fst)
  have hdis : νm.fst ⊗ₘ νm.condKernel = νm := νm.disintegrate νm.condKernel
  have h13' : μ.map (fun z : (S × W) × W ↦ (z.1.1, z.2)) = νm :=
    (map_compProd_comap_fst_proj νm νm.condKernel).trans hdis
  have hmeas : Measurable (fun z : (S × W) × W ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hΔm : Integrable (Function.uncurry Δ) (μ.map Prod.fst) := by rw [hfst]; exact hΔ_int
  have hfm : Integrable (Function.uncurry f) (μ.map fun z : (S × W) × W ↦ (z.1.1, z.2)) := by
    rw [h13']; exact hf_int
  have hΔ_int' := (integrable_map_measure hΔm.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hΔm
  have hf_int' := (integrable_map_measure hfm.aestronglyMeasurable hmeas.aemeasurable).mp hfm
  have hmem : νm.condKernel ∈ tailDistortionSet νm Δ f 0 := by
    refine ⟨inferInstance, hΔ_int'.sub hf_int', hΔ_int, ?_, ?_⟩
    · rw [hdis]; exact hf_int
    · have hΔ_eq : ∫ z : (S × W) × W, Δ z.1.1 z.1.2 ∂μ = ∫ z : S × W, Δ z.1 z.2 ∂νm := by
        calc ∫ z : (S × W) × W, Function.uncurry Δ (Prod.fst z) ∂μ
            = ∫ z : S × W, Function.uncurry Δ z ∂(μ.map Prod.fst) :=
              (integral_map measurable_fst.aemeasurable hΔm.aestronglyMeasurable).symm
          _ = ∫ z : S × W, Δ z.1 z.2 ∂νm := by rw [hfst]; rfl
      have hf_eq : ∫ z : (S × W) × W, f z.1.1 z.2 ∂μ = ∫ z : S × W, f z.1 z.2 ∂νm := by
        calc ∫ z : (S × W) × W, Function.uncurry f ((fun q : (S × W) × W ↦ (q.1.1, q.2)) z) ∂μ
            = ∫ z : S × W, Function.uncurry f z ∂(μ.map fun q : (S × W) × W ↦ (q.1.1, q.2)) :=
              (integral_map hmeas.aemeasurable hfm.aestronglyMeasurable).symm
          _ = ∫ z : S × W, f z.1 z.2 ∂νm := by rw [h13']; rfl
      have hsub_eq := integral_sub hΔ_int' hf_int'
      dsimp only [Function.comp_apply, Function.uncurry] at hsub_eq
      rw [hΔ_eq, hf_eq] at hsub_eq
      change ∫ z : (S × W) × W, (Δ z.1.1 z.1.2 - f z.1.1 z.2) ∂μ ≤ 0
      rw [hsub_eq]
      have hle := integral_mono_ae hΔ_int hf_int ((mem_fDeltaSet_iff.1 hν).2.2.mono fun _ h ↦ h.le)
      change ∫ z : S × W, Δ z.1 z.2 ∂νm ≤ ∫ z : S × W, f z.1 z.2 ∂νm at hle
      linarith
  refine iInf_le_of_le νm.condKernel (iInf_le_of_le hmem
    (iInf_le_of_le q (iInf_le_of_le hq (iInf_le_of_le lam (iInf_le_of_le hlam ?_)))))
  simp only [sub_zero]; exact le_rfl

/-- **Log-likelihood-ratio lossless KL tail bound** (`main.tex` eq. `(23)`), guarded with
`ν ≪ ν.fst ⊗ₘ q` and `Integrable` of `llr`. -/
theorem prob_le_of_lossless_kl_llr {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f Δ : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) {δ : ℝ} (hδ : 0 < δ)
    (hcond : ∀ (ν : ProbabilityMeasure (S × W)),
      (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ →
      (⨅ (q : Kernel S W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam)
        (_ : Integrable (Function.uncurry f) (ν : Measure (S × W)))
        (_ : Integrable (Function.uncurry Δ) (ν : Measure (S × W)))
        (_ : (ν : Measure (S × W)) ≪ (ν : Measure (S × W)).fst ⊗ₘ q)
        (_ : Integrable (llr ((ν : Measure (S × W)).fst ⊗ₘ P.condKernel)
          ((ν : Measure (S × W)).fst ⊗ₘ q)) (ν : Measure (S × W))),
        ((∫ z : S × W, llr ((ν : Measure (S × W)).fst ⊗ₘ P.condKernel)
            ((ν : Measure (S × W)).fst ⊗ₘ q) z ∂(ν : Measure (S × W)) : ℝ) : EReal) +
          ENNReal.log (∫⁻ z : S × W, EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q)) -
          ((lam * ∫ z : S × W, Δ z.1 z.2 ∂(ν : Measure (S × W)) : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    P {p : S × W | Δ p.1 p.2 < f p.1 p.2} ≤ ENNReal.ofReal δ := by
  refine prob_le_of_lossless_kl P hf hΔ hδ fun ν hν ↦ ?_
  let νm : Measure (S × W) := (ν : Measure (S × W))
  obtain ⟨-, -, hkl_cond⟩ := klDiv_fst_add_cond_eq
    (klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P δ f Δ hν))
  have hν_ac_P : νm ≪ νm.fst ⊗ₘ P.condKernel := (klDiv_ne_top_iff.1 hkl_cond).1
  have hν_llr_P : Integrable (llr νm (νm.fst ⊗ₘ P.condKernel)) νm := (klDiv_ne_top_iff.1 hkl_cond).2
  refine le_trans ?_ (hcond ν hν)
  refine le_iInf₂ fun q hq ↦ le_iInf₂ fun lam hlam ↦ le_iInf fun hf_int ↦ le_iInf fun hΔ_int ↦
    le_iInf fun hν_ac_q ↦ le_iInf fun hllr_Pq ↦ ?_
  have hchain_llr := TauCeti.llr_add_llr hν_ac_P hν_ac_q
  have hν_llr_q : Integrable (llr νm (νm.fst ⊗ₘ q)) νm :=
    (integrable_congr hchain_llr).1 (hν_llr_P.add hllr_Pq)
  have hkl_q_ne_top : klDiv νm (νm.fst ⊗ₘ q) ≠ ⊤ := klDiv_ne_top hν_ac_q hν_llr_q
  have hdiv_eq : ∫⁻ s, renyiDiv 1 (νm.condKernel s) (q s) ∂νm.fst = klDiv νm (νm.fst ⊗ₘ q) := by
    simp_rw [renyiDiv_one]
    rw [← TauCeti.klDiv_compProd_right (μ := νm.fst) (κ := νm.condKernel) (η := q),
      νm.disintegrate νm.condKernel]
  have hdiv_toReal : (klDiv νm (νm.fst ⊗ₘ q)).toReal =
      (klDiv νm (νm.fst ⊗ₘ P.condKernel)).toReal +
        ∫ z : S × W, llr (νm.fst ⊗ₘ P.condKernel) (νm.fst ⊗ₘ q) z ∂νm := by
    rw [toReal_klDiv_of_measure_eq hν_ac_q (by simp),
      toReal_klDiv_of_measure_eq hν_ac_P (by simp), ← integral_congr_ae hchain_llr,
      Pi.add_def, integral_add hν_llr_P hllr_Pq]
  refine iInf_le_of_le q (iInf_le_of_le hq (iInf_le_of_le lam (iInf_le_of_le hlam
    (iInf_le_of_le hf_int (iInf_le_of_le hΔ_int ?_)))))
  have hcancel : ∀ L : EReal, (((klDiv νm (νm.fst ⊗ₘ P.condKernel)).toReal : ℝ) : EReal) +
      ((∫ z : S × W, llr (νm.fst ⊗ₘ P.condKernel) (νm.fst ⊗ₘ q) z ∂νm : ℝ) : EReal) + L -
      (((klDiv νm (νm.fst ⊗ₘ P.condKernel)).toReal : ℝ) : EReal) =
      ((∫ z : S × W, llr (νm.fst ⊗ₘ P.condKernel) (νm.fst ⊗ₘ q) z ∂νm : ℝ) : EReal) + L := by
    intro L; cases L with
    | bot => simp
    | top => rw [← EReal.coe_add, EReal.coe_add_top, EReal.top_sub_coe, EReal.coe_add_top]
    | coe x =>
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  have hk : ((klDiv νm (νm.fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) =
      ((klDiv νm (νm.fst ⊗ₘ P.condKernel)).toReal : ℝ) := by
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hkl_cond, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg]
  have hmain : frakTEReal 1 P.fst νm.fst νm.condKernel q (fun s w ↦ lam * f s w) -
      ((klDiv νm (νm.fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) =
      ((∫ z : S × W, llr (νm.fst ⊗ₘ P.condKernel) (νm.fst ⊗ₘ q) z ∂νm : ℝ) : EReal) +
      ENNReal.log
        (∫⁻ z : S × W, EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q)) := by
    rw [frakTEReal_of_ne_top _ (hdiv_eq ▸ hkl_q_ne_top), hdiv_eq,
      ← ENNReal.ofReal_toReal hkl_q_ne_top, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, hdiv_toReal, EReal.coe_add, hk]
    exact hcancel _
  change (frakTEReal 1 P.fst νm.fst νm.condKernel q (fun s w ↦ lam * f s w) -
    ((klDiv νm (νm.fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
    ((lam * ∫ z : S × W, Δ z.1 z.2 ∂νm : ℝ) : EReal)) ≤ _
  rw [hmain]

/-- **General variable-size compressibility tail bound, Part ii** (`th:generalTail` Part ii,
eq. `(22)`), guarding `0 < ∫ Δ`, `Integrable Δ`, and `Integrable (log ∫ Δ)`. -/
theorem prob_le_of_cond_renyi_alpha {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f Δ : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) (hΔ0 : ∀ s w, 0 ≤ Δ s w)
    {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hcond : ∀ (ν : ProbabilityMeasure (S × W)),
      (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ →
      (⨅ (q : Kernel S W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : α / (α - 1) ≤ lam)
        (_ : ∀ᵐ s ∂(ν : Measure (S × W)).fst,
          0 < ∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s))
        (_ : Integrable (Function.uncurry Δ) (ν : Measure (S × W)))
        (_ : Integrable (fun s ↦
          Real.log (∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s)))
          (ν : Measure (S × W)).fst),
        frakTRpowEReal (ENNReal.ofReal α) P.fst (ν : Measure (S × W)).fst
            (ν : Measure (S × W)).condKernel q f lam -
          ((klDiv (ν : Measure (S × W))
            ((ν : Measure (S × W)).fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
          ((lam * ∫ s, Real.log (∫ w, Δ s w ∂((ν : Measure (S × W)).condKernel s))
            ∂(ν : Measure (S × W)).fst : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    P {p : S × W | Δ p.1 p.2 < f p.1 p.2} ≤ ENNReal.ofReal δ := by
  refine prob_le_of_forall_log_add P hδ fun η hη ↦
    (log_measure_gt_le_lemTailRenyi P hf hΔ hδ).trans ?_
  refine max_le (EReal.coe_le_coe_iff.2 (by linarith)) (iSup₂_le fun ν hν ↦ ?_)
  let νm : Measure (S × W) := (ν : Measure (S × W))
  have hkl_full : klDiv νm P ≠ ⊤ :=
    klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P δ f Δ hν)
  obtain ⟨hkl_chain, hkl_fst, hkl_cond⟩ := klDiv_fst_add_cond_eq hkl_full
  have hlt := (hcond ν hν).trans_lt
    (EReal.coe_lt_coe_iff.2 (by linarith : Real.log δ < Real.log δ + η))
  simp only [iInf_lt_iff] at hlt
  obtain ⟨q, hq, lam, hlam, hΔ_pos, hΔ_int, hΔ_log, hval_lt⟩ := hlt
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hlam_pos : 0 < lam := (div_pos hα0 hsub).trans_le hlam
  have hfrak_ne_top : frakTRpowEReal (ENNReal.ofReal α) P.fst νm.fst νm.condKernel q f lam ≠ ⊤ := by
    intro htop
    rw [htop, ← ENNReal.ofReal_toReal hkl_cond, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, EReal.top_sub_coe, EReal.top_sub_coe] at hval_lt
    exact (EReal.coe_lt_top _).not_ge hval_lt.le
  have hdiv_ne_top : ∫⁻ s, renyiDiv (ENNReal.ofReal α) (νm.condKernel s) (q s) ∂νm.fst ≠ ⊤ := by
    intro hdiv_top; exact hfrak_ne_top (by rw [frakTRpowEReal_def, ite_eq_left hdiv_top])
  have hpow_ne_top : ∫⁻ x : S × W, ENNReal.ofReal (f x.1 x.2) ^ lam ∂(P.fst ⊗ₘ q) ≠ ⊤ := by
    intro htop
    have hlog_top : ENNReal.log (∫⁻ x : S × W,
        ENNReal.ofReal (f x.1 x.2) ^ lam ∂(P.fst ⊗ₘ q)) = ⊤ := by rw [htop, ENNReal.log_top]
    rw [frakTRpowEReal_of_ne_top _ _ hdiv_ne_top, hlog_top,
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _), ← ENNReal.ofReal_toReal hkl_cond,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.top_sub_coe,
      EReal.top_sub_coe] at hval_lt
    exact (EReal.coe_lt_top _).not_ge hval_lt.le
  have hD_ae : ∀ᵐ s ∂νm.fst, renyiDiv (ENNReal.ofReal α) (νm.condKernel s) (q s) ≠ ⊤ :=
    (ae_lt_top (Kernel.measurable_renyiDiv νm.condKernel q (ENNReal.ofReal α)) hdiv_ne_top).mono
      fun _ h ↦ h.ne
  have hdis : νm = νm.fst ⊗ₘ νm.condKernel := (νm.disintegrate νm.condKernel).symm
  have hlt_ae : ∀ᵐ s ∂νm.fst, ∀ᵐ w ∂(νm.condKernel s), Δ s w < f s w := by
    have hae : ∀ᵐ p ∂(νm.fst ⊗ₘ νm.condKernel), Δ p.1 p.2 < f p.1 p.2 := by
      rw [← hdis]; exact (mem_fDeltaSet_iff.1 hν).2.2
    exact Measure.ae_ae_of_ae_compProd hae
  let r : ℝ := lam * ((α - 1) / α)
  have hr1 : 1 ≤ r := by
    dsimp [r]; calc 1 = (α / (α - 1)) * ((α - 1) / α) := by field_simp [hα0.ne', hsub.ne']
      _ ≤ lam * ((α - 1) / α) := mul_le_mul_of_nonneg_right hlam (div_pos hsub hα0).le
  let fPos : S → W → ℝ := fun s w ↦ max (f s w) 0
  have hfPos_meas : Measurable (Function.uncurry fPos) := hf.max measurable_const
  have hfPos_lam_int : Integrable (fun p : S × W ↦ fPos p.1 p.2 ^ lam) (P.fst ⊗ₘ q) := by
    refine (lintegral_ofReal_ne_top_iff_integrable ((hfPos_meas.pow_const lam).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ Real.rpow_nonneg (le_max_right _ _) _)).1 ?_
    have hpow_eq : (fun x : S × W ↦ ENNReal.ofReal (f x.1 x.2) ^ lam) =
        fun x : S × W ↦ ENNReal.ofReal (fPos x.1 x.2 ^ lam) := by
      ext x
      have hf_ofReal : ENNReal.ofReal (f x.1 x.2) = ENNReal.ofReal (fPos x.1 x.2) := by
        rcases le_total (f x.1 x.2) 0 with hx | hx
        · simp [fPos, max_eq_right hx, ENNReal.ofReal_of_nonpos hx]
        · simp [fPos, max_eq_left hx]
      rw [hf_ofReal, ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hlam_pos.le]
    change ∫⁻ p : S × W, ENNReal.ofReal (fPos p.1 p.2 ^ lam) ∂(P.fst ⊗ₘ q) ≠ ⊤
    rwa [← hpow_eq]
  have hνP_fst : νm.fst ≪ P.fst := (klDiv_ne_top_iff.1 hkl_fst).1
  have hf_ker_int : ∀ᵐ s ∂νm.fst, Integrable (f s) (νm.condKernel s) := by
    filter_upwards [hD_ae, hνP_fst.ae_le hfPos_lam_int.ae_of_compProd, hlt_ae]
      with s hDs hqs hlt_s
    simp only [Kernel.prodMkLeft_apply] at hqs
    have hq_lam : Integrable (fun w ↦ (fPos s w ^ r) ^ (α / (α - 1))) (q s) := by
      refine hqs.congr (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [← Real.rpow_mul (le_max_right _ _)]
      congr 1; dsimp only [r]; field_simp [hα0.ne', hsub.ne']
    have hr_int := integrable_of_rpow_integrable_of_renyiDiv_ne_top hα hDs
      ((hfPos_meas.comp measurable_prodMk_left).pow_const r).aemeasurable
      (ae_of_all _ fun w ↦ Real.rpow_nonneg (le_max_right _ _) _) hq_lam
    have hfPos_int : Integrable (fPos s) (νm.condKernel s) := by
      refine (integrable_const (1 : ℝ)).add hr_int |>.mono'
        (hfPos_meas.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      rcases le_or_gt (fPos s w) 1 with h1 | h1
      · exact h1.trans (le_add_of_nonneg_right (Real.rpow_nonneg (le_max_right _ _) _))
      · have hle := Real.rpow_le_rpow_of_exponent_le h1.le hr1
        rw [Real.rpow_one] at hle; exact hle.trans (le_add_of_nonneg_left zero_le_one)
    refine hfPos_int.congr (hlt_s.mono fun w hw ↦ ?_)
    simp [fPos, max_eq_left ((hΔ0 s w).trans hw.le)]
  have hle_pt : ∀ᵐ s ∂νm.fst, ∫ w, Δ s w ∂(νm.condKernel s) ≤ ∫ w, f s w ∂(νm.condKernel s) := by
    have hΔ_ker : ∀ᵐ s ∂νm.fst, Integrable (Δ s) (νm.condKernel s) := by
      have hΔ_comp : Integrable (Function.uncurry Δ) (νm.fst ⊗ₘ νm.condKernel) := by
        rw [← hdis]; exact hΔ_int
      exact hΔ_comp.ae_of_compProd
    filter_upwards [hΔ_ker, hf_ker_int, hlt_ae] with s hΔs hfs hlt_s
    exact integral_mono_ae hΔs hfs (hlt_s.mono fun _ h ↦ h.le)
  have hval_lt' : frakTRpowEReal (ENNReal.ofReal α) P.fst νm.fst νm.condKernel q f lam -
      (((klDiv νm (νm.fst ⊗ₘ P.condKernel)).toReal +
        lam * ∫ s, Real.log (∫ w, Δ s w ∂(νm.condKernel s)) ∂νm.fst : ℝ) : EReal) <
      ((Real.log δ + η : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_toReal hkl_cond, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg] at hval_lt
    rwa [ereal_sub_coe_sub_coe] at hval_lt
  obtain ⟨hf_log_int, hvar_f⟩ := frakTRpowEReal_lt_variational hkl_fst hα hlam hf
    hΔ_pos hΔ_log hf_ker_int hle_pt hval_lt'
  refine iInf_le_of_le lam (iInf_le_of_le hlam_pos.le (iInf_le_of_le hΔ_pos
    (iInf_le_of_le hΔ_int (iInf_le_of_le hf_ker_int (iInf_le_of_le hΔ_log
      (iInf_le_of_le hf_log_int ?_))))))
  rw [← ENNReal.ofReal_toReal hkl_full, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff,
    integral_sub hΔ_log hf_log_int, hkl_chain, ENNReal.toReal_add hkl_fst hkl_cond]
  linarith

end GeneralTail

section RandomizedTail

/-- **Randomized general tail bound, Part i** (`cor:generalTailU` Part i, eqs. `(42)`–`(43)`). -/
theorem prob_le_of_cond_renyi_kl_with_rand {U S W Wh : Type*}
    [MeasurableSpace U] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [Nonempty W]
    (P_U : Measure U) (P_S : Measure S) (P_W : Kernel (U × S) W)
    [IsProbabilityMeasure P_U] [IsProbabilityMeasure P_S] [IsMarkovKernel P_W]
    {f Δ : (U × S) → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) {g : (U × S) → Wh → ℝ}
    (hg : Measurable (Function.uncurry g)) {δ ε : ℝ} (hδ : 0 < δ)
    (hcond : ∀ (ν : ProbabilityMeasure ((U × S) × W)),
      (ν : Measure ((U × S) × W)) ∈ fDeltaSet ((P_U.prod P_S) ⊗ₘ P_W) δ f Δ →
      (⨅ (p : Kernel (U × S) Wh) (_ : p ∈ tailDistortionSet (ν : Measure ((U × S) × W)) Δ g ε)
        (q : Kernel (U × S) Wh) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        frakTEReal 1 (P_U.prod P_S) (ν : Measure ((U × S) × W)).fst p q
            (fun us wh ↦ lam * g us wh) -
          ((klDiv (ν : Measure ((U × S) × W))
            ((ν : Measure ((U × S) × W)).fst ⊗ₘ P_W) : ℝ≥0∞) : EReal) -
          ((lam * (∫ z : (U × S) × W, Δ z.1 z.2 ∂(ν : Measure ((U × S) × W)) - ε) : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    ((P_U.prod P_S) ⊗ₘ P_W) {p : (U × S) × W | Δ p.1 p.2 < f p.1 p.2} ≤ ENNReal.ofReal δ := by
  let P : Measure ((U × S) × W) := (P_U.prod P_S) ⊗ₘ P_W
  have hPfst : P.fst = P_U.prod P_S := Measure.fst_compProd (P_U.prod P_S) P_W
  have hPcond : P.condKernel =ᵐ[P_U.prod P_S] P_W := condKernel_compProd (P_U.prod P_S) P_W
  refine prob_le_of_cond_renyi_kl P hf hΔ hg (ε := ε) hδ fun ν hν ↦ ?_
  have hkl := klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P δ f Δ hν)
  have hν_fst_ac : (ν : Measure ((U × S) × W)).fst ≪ P_U.prod P_S :=
    hPfst ▸ (klDiv_ne_top_iff.1 hkl).1.map measurable_fst
  have hcomp_eq := Measure.compProd_congr (hν_fst_ac.ae_le hPcond)
  simpa only [hPfst, hcomp_eq] using hcond ν hν

/-- **Randomized general tail bound, Part ii** (`cor:generalTailU` Part ii, eq. `(44)`). -/
theorem prob_le_of_cond_renyi_alpha_with_rand {U S W : Type*}
    [MeasurableSpace U] [MeasurableSpace S] [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W]
    (P_U : Measure U) (P_S : Measure S) (P_W : Kernel (U × S) W)
    [IsProbabilityMeasure P_U] [IsProbabilityMeasure P_S] [IsMarkovKernel P_W]
    {f Δ : (U × S) → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hΔ : Measurable (Function.uncurry Δ)) (hΔ0 : ∀ us w, 0 ≤ Δ us w)
    {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hcond : ∀ (ν : ProbabilityMeasure ((U × S) × W)),
      (ν : Measure ((U × S) × W)) ∈ fDeltaSet ((P_U.prod P_S) ⊗ₘ P_W) δ f Δ →
      (⨅ (q : Kernel (U × S) W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : α / (α - 1) ≤ lam)
        (_ : ∀ᵐ us ∂(ν : Measure ((U × S) × W)).fst,
          0 < ∫ w, Δ us w ∂((ν : Measure ((U × S) × W)).condKernel us))
        (_ : Integrable (Function.uncurry Δ) (ν : Measure ((U × S) × W)))
        (_ : Integrable (fun us ↦
          Real.log (∫ w, Δ us w ∂((ν : Measure ((U × S) × W)).condKernel us)))
          (ν : Measure ((U × S) × W)).fst),
        frakTRpowEReal (ENNReal.ofReal α) (P_U.prod P_S) (ν : Measure ((U × S) × W)).fst
            (ν : Measure ((U × S) × W)).condKernel q f lam -
          ((klDiv (ν : Measure ((U × S) × W))
            ((ν : Measure ((U × S) × W)).fst ⊗ₘ P_W) : ℝ≥0∞) : EReal) -
          ((lam * ∫ us, Real.log (∫ w, Δ us w ∂((ν : Measure ((U × S) × W)).condKernel us))
            ∂(ν : Measure ((U × S) × W)).fst : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    ((P_U.prod P_S) ⊗ₘ P_W) {p : (U × S) × W | Δ p.1 p.2 < f p.1 p.2} ≤ ENNReal.ofReal δ := by
  let P : Measure ((U × S) × W) := (P_U.prod P_S) ⊗ₘ P_W
  have hPfst : P.fst = P_U.prod P_S := Measure.fst_compProd (P_U.prod P_S) P_W
  have hPcond : P.condKernel =ᵐ[P_U.prod P_S] P_W := condKernel_compProd (P_U.prod P_S) P_W
  refine prob_le_of_cond_renyi_alpha P hf hΔ hΔ0 hα hδ fun ν hν ↦ ?_
  have hkl := klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P δ f Δ hν)
  have hν_fst_ac : (ν : Measure ((U × S) × W)).fst ≪ P_U.prod P_S :=
    hPfst ▸ (klDiv_ne_top_iff.1 hkl).1.map measurable_fst
  have hcomp_eq := Measure.compProd_congr (hν_fst_ac.ae_le hPcond)
  simpa only [hPfst, hcomp_eq] using hcond ν hν

end RandomizedTail

end Papers.arxiv_2303_05369
