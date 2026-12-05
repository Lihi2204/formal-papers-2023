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

public import Mathlib.Probability.Kernel.RadonNikodym
public import Papers.arxiv_2303_05369.GeneralBounds

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.Renyi.Kernel
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# PAC-Bayes Applications of Variable-Size Compressibility

Formalization of Section 4.2 and Appendix E.6 (`\label{pr:PAClossy}`) of
*Data-dependent Generalization Bounds via Variable-Size Compressibility*
(`main.tex`).

## Main declarations

* `Papers.«arxiv-2303.05369».prop_PAClossy_part1_on`,
  `Papers.«arxiv-2303.05369».prop_PAClossy_part1`,
  `Papers.«arxiv-2303.05369».prob_forall_expectation_le_rivasplata`,
  `Papers.«arxiv-2303.05369».prob_le_rivasplata_disintegrated`,
  `Papers.«arxiv-2303.05369».prob_forall_expectation_le_begin_renyi`,
  `Papers.«arxiv-2303.05369».prop_PAClossy_part2`: lossy PAC-Bayes bounds
  (`Proposition \ref{prop:PAClossy}` Parts i & ii and Appendix E.6), Rivasplata et al.
  [Theorem 1.i & 1.ii], and Bégin et al. Rényi PAC-Bayes bounds.
* `Papers.«arxiv-2303.05369».exists_nontrivial_applicationsPAC_witness`.

(The Gaussian PAC-Bayes example and Lipschitz/bounded distortion criteria from Section 4.2
are formalized in `Papers/arxiv-2303.05369/ApplicationsPACExamples.lean`.)

## Source correspondence

* `\label{eq:ConditionTailExpSimp2}` (`main.tex`, eq. `(28)`, ll. 358–361):
  `prob_forall_expectation_le_rivasplata`.
* Disintegrated PAC-Bayes & Rényi PAC-Bayes (`main.tex`, l. 362):
  `prob_le_rivasplata_disintegrated`, `prob_forall_expectation_le_begin_renyi`.
* `\label{prop:PAClossy}`, `\label{eq:ConditionTailExpLoss2}`, `\label{eq:ConditionTailExpLoss}`,
  and Appendix E.6 (`\label{pr:PAClossy}`, ll. 366–379, 1004–1014):
  `prop_PAClossy_part1_on`, `prop_PAClossy_part1`, `prop_PAClossy_part2`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

section Helpers

private lemma measurable_popRisk {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [SFinite μ] {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (fun w : W ↦ popRisk μ ℓ w) := by
  simpa only [popRisk_def] using (hℓ.stronglyMeasurable.integral_prod_left (μ := μ)).measurable

private lemma measurable_empRisk_uncurry {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {n : ℕ} {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (empRisk (n := n) ℓ)) := by
  have heq : Function.uncurry (empRisk (n := n) ℓ) =
      fun p : (Fin n → Z) × W ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (p.1 i) p.2 := by
    ext ⟨s, w⟩; exact empRisk_def ℓ s w
  rw [heq]
  have hcoord : ∀ i : Fin n, Measurable (fun p : (Fin n → Z) × W ↦ (p.1 i, p.2)) :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hℓ.comp (hcoord i))

private lemma measurable_genError_uncurry {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {n : ℕ} (μ : Measure Z) [SFinite μ] {ℓ : Z → W → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (genError (n := n) μ ℓ)) := by
  have heq : Function.uncurry (genError (n := n) μ ℓ) =
      fun p : (Fin n → Z) × W ↦ popRisk μ ℓ p.2 - empRisk ℓ p.1 p.2 := by
    ext ⟨s, w⟩; exact genError_def μ ℓ s w
  rw [heq]
  exact ((measurable_popRisk μ hℓ).comp measurable_snd).sub (measurable_empRisk_uncurry hℓ)

private lemma integrable_genError_of_hasSubgaussianMGF {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ} {σ : ℝ≥0}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (P : Measure (Fin n → Z)) [IsProbabilityMeasure P]
    (hPfst : P = Measure.pi fun _ : Fin n ↦ μ)
    (Q : Measure W) [IsProbabilityMeasure Q] (lam : ℝ) :
    Integrable (fun p : (Fin n → Z) × W ↦ Real.exp (lam * genError μ ℓ p.1 p.2)) (P.prod Q) := by
  have hmeas : StronglyMeasurable
      (fun p : (Fin n → Z) × W ↦ Real.exp (lam * genError μ ℓ p.1 p.2)) :=
    (measurable_const.mul (measurable_genError_uncurry μ hℓ)).exp.stronglyMeasurable
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun w ↦ ?_, ?_⟩
  · rw [hPfst]; exact (genError_hasSubgaussianMGF hn (hsubG w)).integrable_exp_mul lam
  · refine Integrable.mono' (integrable_const (Real.exp ((σ : ℝ) ^ 2 / n * lam ^ 2 / 2)))
      (hmeas.norm.prod_swap.integral_prod_right' (ν := P)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    have heq_pos : ∫ s : Fin n → Z, ‖Real.exp (lam * genError μ ℓ s w)‖ ∂P =
        mgf (fun s : Fin n → Z ↦ genError μ ℓ s w) P lam := by
      rw [mgf]; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_pos, hPfst]
    have hmgf := (genError_hasSubgaussianMGF hn (hsubG w)).mgf_le lam
    simpa [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast] using hmgf

private lemma lintegral_exp_genError_compProd_le {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ} {σ : ℝ≥0}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (P : Measure (Fin n → Z)) [IsProbabilityMeasure P]
    (hPfst : P = Measure.pi fun _ : Fin n ↦ μ)
    (Q : Measure W) [IsProbabilityMeasure Q] (lam : ℝ) :
    ENNReal.log (∫⁻ p : (Fin n → Z) × W,
        EReal.exp ((lam * genError μ ℓ p.1 p.2 : ℝ) : EReal) ∂(P ⊗ₘ Kernel.const _ Q)) ≤
      ((lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) : ℝ) : EReal) := by
  have hint := integrable_genError_of_hasSubgaussianMGF hn hℓ hsubG P hPfst Q lam
  have hexp_eq : (fun p : (Fin n → Z) × W ↦ EReal.exp ((lam * genError μ ℓ p.1 p.2 : ℝ) : EReal)) =
      fun p ↦ ENNReal.ofReal (Real.exp (lam * genError μ ℓ p.1 p.2)) := by
    ext p; rw [EReal.exp_coe]
  rw [Measure.compProd_const, hexp_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos hint), EReal.coe_le_coe_iff]
  have hswap : ∫ p : (Fin n → Z) × W, Real.exp (lam * genError μ ℓ p.1 p.2) ∂(P.prod Q) =
      ∫ w : W, ∫ s : Fin n → Z, Real.exp (lam * genError μ ℓ s w) ∂P ∂Q :=
    integral_prod_symm _ hint
  have hpt : ∀ w : W, ∫ s : Fin n → Z, Real.exp (lam * genError μ ℓ s w) ∂P ≤
      Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n)) := fun w ↦ by
    rw [hPfst]
    have hmgf := (genError_hasSubgaussianMGF hn (hsubG w)).mgf_le lam
    rw [mgf] at hmgf
    have hpar : (((σ ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ) * lam ^ 2 / 2) =
        lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) := by
      rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]; ring
    rwa [hpar] at hmgf
  have hInt_bound : ∫ w : W, ∫ s : Fin n → Z, Real.exp (lam * genError μ ℓ s w) ∂P ∂Q ≤
      Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n)) := by
    simpa [integral_const, probReal_univ] using
      integral_mono_ae hint.integral_prod_right (integrable_const _) (ae_of_all _ hpt)
  rw [hswap]
  exact (Real.log_le_log (hswap ▸ integral_exp_pos hint) hInt_bound).trans (by rw [Real.log_exp])

private lemma map_compProd_comap_fst_proj' {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    (ν : Measure (S × W)) [IsFiniteMeasure ν] (p : Kernel S Wh) [IsMarkovKernel p] :
    (ν ⊗ₘ p.comap Prod.fst measurable_fst).map (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) =
      ν.fst ⊗ₘ p := by
  have hproj : Measurable (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply hproj hA, Measure.compProd_apply (hproj hA), Measure.compProd_apply hA,
    Measure.fst, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_fst]
  exact lintegral_congr fun _ ↦ by rw [Kernel.comap_apply]; rfl

private lemma map_compProd_comap_snd_proj {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [Nonempty W]
    (ν : Measure (S × W)) [IsProbabilityMeasure ν] (p : Kernel W Wh) [IsMarkovKernel p] :
    (ν ⊗ₘ p.comap Prod.snd measurable_snd).map (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) =
      ν.fst ⊗ₘ (p ∘ₖ ν.condKernel) := by
  let proj : (S × W) × Wh → S × Wh := fun z ↦ (z.1.1, z.2)
  have hproj : Measurable proj := measurable_fst.fst.prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply hproj hA, Measure.compProd_apply (hproj hA), Measure.compProd_apply hA]
  have hmeas_g : Measurable (fun z : S × W ↦ (p.comap Prod.snd measurable_snd) z
      (Prod.mk z ⁻¹' (proj ⁻¹' A))) :=
    Kernel.measurable_kernel_prodMk_left (κ := p.comap Prod.snd measurable_snd) (hproj hA)
  conv_lhs => rw [← ν.disintegrate ν.condKernel, Measure.lintegral_compProd hmeas_g]
  refine lintegral_congr fun s ↦ ?_
  rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hA)]
  exact lintegral_congr fun w ↦ by rw [Kernel.comap_apply]; rfl

private lemma integrable_and_integral_compProd_fst {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    {μ3 : Measure ((S × W) × Wh)} {ν : Measure (S × W)}
    (hfst : μ3.map Prod.fst = ν) {h : S → W → ℝ} (hh : Integrable (Function.uncurry h) ν) :
    Integrable (fun z : (S × W) × Wh ↦ h z.1.1 z.1.2) μ3 ∧
      ∫ z : (S × W) × Wh, h z.1.1 z.1.2 ∂μ3 = ∫ z : S × W, h z.1 z.2 ∂ν := by
  have hm : Integrable (Function.uncurry h) (μ3.map Prod.fst) := by rwa [hfst]
  have hint := (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp hm
  refine ⟨hint, ?_⟩
  calc ∫ z : (S × W) × Wh, Function.uncurry h (Prod.fst z) ∂μ3
      = ∫ z : S × W, Function.uncurry h z ∂(μ3.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ z : S × W, h z.1 z.2 ∂ν := by rw [hfst]; rfl

private lemma integrable_and_integral_compProd_proj13 {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    {μ3 : Measure ((S × W) × Wh)} {ν' : Measure (S × Wh)}
    (h13 : μ3.map (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) = ν')
    {g : S → Wh → ℝ} (hg : Integrable (Function.uncurry g) ν') :
    Integrable (fun z : (S × W) × Wh ↦ g z.1.1 z.2) μ3 ∧
      ∫ z : (S × W) × Wh, g z.1.1 z.2 ∂μ3 = ∫ z : S × Wh, g z.1 z.2 ∂ν' := by
  have hproj : Measurable (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hm : Integrable (Function.uncurry g)
      (μ3.map fun z : (S × W) × Wh ↦ (z.1.1, z.2)) := by rwa [h13]
  have hint := (integrable_map_measure hm.aestronglyMeasurable hproj.aemeasurable).mp hm
  refine ⟨hint, ?_⟩
  calc ∫ z : (S × W) × Wh, Function.uncurry g ((fun q : (S × W) × Wh ↦ (q.1.1, q.2)) z) ∂μ3
      = ∫ z : S × Wh, Function.uncurry g z ∂(μ3.map fun q : (S × W) × Wh ↦ (q.1.1, q.2)) :=
        (integral_map hproj.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ z : S × Wh, g z.1 z.2 ∂ν' := by rw [h13]; rfl

private lemma exp_lintegral_log_eq {S Wh : Type*} [MeasurableSpace S] [MeasurableSpace Wh]
    {M : Measure (S × Wh)} [IsProbabilityMeasure M] {g : S → Wh → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hexp : ∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂M ≠ ⊤) :
    ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂M) =
      ((ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂M)).toReal : EReal) := by
  have hexp_pos : 0 < ∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂M := by
    by_contra! h0
    obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff hg.coe_real_ereal.ereal_exp).1
      (nonpos_iff_eq_zero.1 h0)).exists
    simp only [Pi.zero_apply, EReal.exp_coe, ENNReal.ofReal_eq_zero] at hx
    exact (Real.exp_pos _).not_ge hx
  have hlog := ENNReal.log_pos_real hexp_pos.ne' hexp
  rw [hlog, EReal.toReal_coe]

private lemma measure_exists_probMeasure_le_of_bound {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure S) (D : S → ProbabilityMeasure W → ℝ≥0∞)
    (Q : S → ProbabilityMeasure W → Prop) {C : ℝ≥0∞}
    (hbound : ∀ N : ℕ, P {s : S | ∃ π : ProbabilityMeasure W,
      D s π ≤ ENNReal.ofReal N ∧ Q s π} ≤ C) :
    P {s : S | ∃ π : ProbabilityMeasure W, D s π ≠ ⊤ ∧ Q s π} ≤ C := by
  have hunion : {s : S | ∃ π : ProbabilityMeasure W, D s π ≠ ⊤ ∧ Q s π} =
      ⋃ N : ℕ, {s : S | ∃ π : ProbabilityMeasure W, D s π ≤ ENNReal.ofReal N ∧ Q s π} := by
    ext s; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨π, hD, hQ⟩ ↦ ?_, fun ⟨N, π, hDN, hQ⟩ ↦
      ⟨π, (hDN.trans_lt ENNReal.ofReal_lt_top).ne, hQ⟩⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (D s π).toReal
    exact ⟨N, π, (ENNReal.ofReal_toReal hD) ▸ ENNReal.ofReal_le_ofReal hN, hQ⟩
  have hmono : Monotone (fun N : ℕ ↦ {s : S | ∃ π : ProbabilityMeasure W,
      D s π ≤ ENNReal.ofReal N ∧ Q s π}) := fun m n hmn s ⟨π, hD, hQ⟩ ↦
    ⟨π, hD.trans (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn)), hQ⟩
  rw [hunion, hmono.measure_iUnion]; exact iSup_le hbound

private lemma measurable_integral_kernel_rnDeriv {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace Wh]
    (p_star q_wh : Kernel S Wh) (p_wh : Kernel W Wh) [IsMarkovKernel p_wh] :
    Measurable (fun z : S × W ↦
      ∫ wh : Wh, Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal) ∂(p_wh z.2)) := by
  have hrn : Measurable (fun z : S × Wh ↦ Real.log ((p_star.rnDeriv q_wh z.1 z.2).toReal)) :=
    (p_star.measurable_rnDeriv q_wh).ennreal_toReal.log
  let l_lift : (S × W) → Wh → ℝ := fun z wh ↦ Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal)
  have hl_meas : StronglyMeasurable (Function.uncurry l_lift) :=
    (hrn.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
  let p_lift : Kernel (S × W) Wh := p_wh.comap Prod.snd measurable_snd
  simpa only [p_lift, Kernel.comap_apply, l_lift] using
    (hl_meas.integral_kernel_prod_right (κ := p_lift)).measurable

end Helpers

section PACBayesBounds

/-- **Lossy PAC-Bayes bound, Part i** (`Proposition \ref{prop:PAClossy}` Part i,
`\label{eq:ConditionTailExpLoss2}`, `main.tex` ll. 368–372, Appendix E.6 l. 1005): for a
compressed Markov kernel `p : Kernel (S × ProbabilityMeasure W) Wh` and prior `q : Kernel S Wh`,
with `P`-probability at least `1 - δ`, for every posterior `π` satisfying
`𝔼_{W ~ π, Ŵ ~ p(S, π)}[f(S, W) - g(S, Ŵ)] ≤ ε`,
`𝔼_{W ~ π}[f(S, W)] ≤ D_KL(p(S, π) ‖ q(S)) + log 𝔼_{P_S q}[e^{g(S, Ŵ)}] + log(1 / δ) + ε`. -/
theorem prop_PAClossy_part1_on {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [StandardBorelSpace Wh] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {g : S → Wh → ℝ} (hg : Measurable (Function.uncurry g))
    (p : Kernel (S × ProbabilityMeasure W) Wh) [IsMarkovKernel p]
    (q : Kernel S Wh) [IsMarkovKernel q]
    (hexp : ∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P ⊗ₘ q) ≠ ⊤)
    {δ ε : ℝ} (hδ : 0 < δ) :
    let logZ : ℝ :=
      (ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P ⊗ₘ q))).toReal
    let Δ : S → ProbabilityMeasure W → ℝ := fun s π ↦
      (klDiv (p (s, π)) (q s)).toReal + logZ + Real.log (1 / δ) + ε
    P {s : S | ∃ π : ProbabilityMeasure W,
        Integrable (f s) (π : Measure W) ∧ Integrable (g s) (p (s, π)) ∧
        ∫ w, f s w ∂(π : Measure W) - ∫ wh, g s wh ∂(p (s, π)) ≤ ε ∧
        klDiv (p (s, π)) (q s) ≠ ⊤ ∧
        Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  intro logZ Δ
  have hkl_meas : Measurable (fun z : S × ProbabilityMeasure W ↦ klDiv (p z) (q z.1)) :=
    Kernel.measurable_klDiv p (q.comap Prod.fst measurable_fst)
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    (((hkl_meas.ennreal_toReal.add measurable_const).add measurable_const).add measurable_const)
  let g' : (S × ProbabilityMeasure W) → Wh → ℝ := fun z wh ↦ g z.1 wh
  have hg' : StronglyMeasurable (Function.uncurry g') :=
    (hg.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
  have hInt_g_meas := ProbabilityTheory.measurableSet_kernel_integrable (κ := p) hg'
  have hnorm_g : StronglyMeasurable (Function.uncurry fun z wh ↦ ‖g' z wh‖) := hg'.norm
  have hnorm_g_meas :=
    (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := p) hnorm_g).measurable
  let DomN : ℕ → S → ProbabilityMeasure W → Prop := fun N s π ↦
    klDiv (p (s, π)) (q s) ≤ ENNReal.ofReal N ∧
    Integrable (g s) (p (s, π)) ∧
    ∫ wh, ‖g s wh‖ ∂(p (s, π)) ≤ N ∧
    ∫ w, f s w ∂(π : Measure W) - ∫ wh, g s wh ∂(p (s, π)) ≤ ε
  let κ_eval : Kernel (S × ProbabilityMeasure W) W :=
    ⟨fun z ↦ (z.2 : Measure W), measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel κ_eval := ⟨fun z ↦ z.2.prop⟩
  let f' : (S × ProbabilityMeasure W) → W → ℝ := fun z w ↦ f z.1 w
  have hf' : StronglyMeasurable (Function.uncurry f') :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
  have hint_f_meas :=
    (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := κ_eval) hf').measurable
  have hint_g_meas :=
    (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := p) hg').measurable
  have hDomN_meas : ∀ N : ℕ, MeasurableSet {z : S × ProbabilityMeasure W | DomN N z.1 z.2} := by
    intro N
    have heq : {z : S × ProbabilityMeasure W | DomN N z.1 z.2} =
        {z : S × ProbabilityMeasure W | klDiv (p z) (q z.1) ≤ ENNReal.ofReal N} ∩
          ({z : S × ProbabilityMeasure W | Integrable (g' z) (p z)} ∩
            ({z : S × ProbabilityMeasure W | ∫ wh, ‖g z.1 wh‖ ∂(p z) ≤ N} ∩
              {z : S × ProbabilityMeasure W |
                ∫ w, f z.1 w ∂(z.2 : Measure W) - ∫ wh, g z.1 wh ∂(p z) ≤ ε})) := by
      ext ⟨s, π⟩; rfl
    rw [heq]
    exact (measurableSet_le hkl_meas measurable_const).inter
      (hInt_g_meas.inter ((measurableSet_le hnorm_g_meas measurable_const).inter
        (measurableSet_le (hint_f_meas.sub hint_g_meas) measurable_const)))
  have hlogZ_eq := exp_lintegral_log_eq hg hexp
  have hboundN : ∀ N : ℕ,
      P {s : S | ∃ π : ProbabilityMeasure W,
        DomN N s π ∧ Integrable (f s) (π : Measure W) ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
    intro N
    refine prob_forall_expectation_le_of_kl_on P hf hΔ_meas hg (hDomN_meas N) (ε := ε) hδ
      fun π hπ ν hν hdom ↦ ?_
    let νm : Measure S := (ν : Measure S)
    let p_π : Kernel S Wh := p.comap (fun s : S ↦ (s, π s)) (measurable_id.prodMk hπ)
    have hdiv_le : ∫⁻ s, renyiDiv 1 (p_π s) (q s) ∂νm ≤ ENNReal.ofReal N := by
      simp_rw [renyiDiv_one]
      have hle1 : ∫⁻ s, klDiv (p_π s) (q s) ∂νm ≤ ∫⁻ _, ENNReal.ofReal N ∂νm :=
        lintegral_mono_ae (hdom.mono fun s h ↦ by dsimp [p_π]; exact h.1.1)
      exact hle1.trans (by simp [lintegral_const, measure_univ])
    have hdiv_ne_top : ∫⁻ s, renyiDiv 1 (p_π s) (q s) ∂νm ≠ ⊤ :=
      (hdiv_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hkl_meas_s : Measurable (fun s : S ↦ klDiv (p (s, π s)) (q s)) :=
      hkl_meas.comp (measurable_id.prodMk hπ)
    have hkl_ae_lt : ∀ᵐ s ∂νm, klDiv (p (s, π s)) (q s) < ⊤ :=
      hdom.mono fun _ h ↦ h.1.1.trans_lt ENNReal.ofReal_lt_top
    have hkl_int_s : Integrable (fun s : S ↦ (klDiv (p (s, π s)) (q s)).toReal) νm := by
      refine integrable_toReal_of_lintegral_ne_top hkl_meas_s.aemeasurable ?_
      have hdiv_ne_top' := hdiv_ne_top
      simp_rw [renyiDiv_one] at hdiv_ne_top'
      exact hdiv_ne_top'
    have hΔ_int : Integrable (fun s : S ↦ Δ s (π s)) νm :=
      (((hkl_int_s.add (integrable_const _)).add (integrable_const _)).add (integrable_const _))
    have hg_int_comp : Integrable (Function.uncurry g) (νm ⊗ₘ p_π) := by
      rw [Measure.integrable_compProd_iff hg.aestronglyMeasurable]
      refine ⟨hdom.mono fun s h ↦ ?_, ?_⟩
      · dsimp [p_π]; exact h.1.2.1
      · refine Integrable.mono' (integrable_const (N : ℝ))
          ((show StronglyMeasurable (Function.uncurry fun s wh ↦ ‖g s wh‖) from
            hg.stronglyMeasurable.norm).integral_kernel_prod_right (κ := p_π)).aestronglyMeasurable
          ?_
        refine hdom.mono fun s h ↦ ?_
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        dsimp [p_π]; exact h.1.2.2.1
    have hfst_eq : (νm ⊗ₘ p_π).map Prod.fst = νm := Measure.fst_compProd νm p_π
    have hΔm : Integrable (fun s ↦ Δ s (π s)) ((νm ⊗ₘ p_π).map Prod.fst) := by
      rw [hfst_eq]; exact hΔ_int
    have hΔ_prod : Integrable (fun z : S × Wh ↦ Δ z.1 (π z.1)) (νm ⊗ₘ p_π) :=
      (integrable_map_measure hΔm.aestronglyMeasurable measurable_fst.aemeasurable).mp hΔm
    have hp_mem : p_π ∈ tailExpDistortionSet νm π Δ g ε := by
      refine mem_tailExpDistortionSet_iff.mpr ⟨inferInstance, hΔ_prod.sub hg_int_comp, hΔ_int,
        hg_int_comp, ?_⟩
      have hΔ_eq : ∫ z : S × Wh, Δ z.1 (π z.1) ∂(νm ⊗ₘ p_π) = ∫ s : S, Δ s (π s) ∂νm := by
        calc ∫ z : S × Wh, (fun s ↦ Δ s (π s)) (Prod.fst z) ∂(νm ⊗ₘ p_π)
            = ∫ s : S, Δ s (π s) ∂((νm ⊗ₘ p_π).map Prod.fst) :=
              (integral_map measurable_fst.aemeasurable hΔm.aestronglyMeasurable).symm
          _ = ∫ s : S, Δ s (π s) ∂νm := by rw [hfst_eq]
      have hsub_eq : ∫ z : S × Wh, Δ z.1 (π z.1) - g z.1 z.2 ∂(νm ⊗ₘ p_π) =
          ∫ z, Δ z.1 (π z.1) ∂(νm ⊗ₘ p_π) - ∫ z, Function.uncurry g z ∂(νm ⊗ₘ p_π) :=
        integral_sub hΔ_prod hg_int_comp
      rw [hsub_eq, hΔ_eq, Measure.integral_compProd hg_int_comp]
      have hpt : ∀ᵐ s ∂νm, Δ s (π s) - ∫ wh : Wh, g s wh ∂(p_π s) ≤ ε := by
        filter_upwards [(mem_fSupportSet_iff.1 hν.2).2, hdom] with s hs1 hs2
        dsimp [p_π]
        change 0 < ∫ w, f s w ∂(π s : Measure W) - Δ s (π s) at hs1
        have hdist_s := hs2.1.2.2.2; linarith
      have h_int_g_s : Integrable (fun s : S ↦ ∫ wh : Wh, g s wh ∂(p_π s)) νm :=
        hg_int_comp.integral_compProd
      have hsub_int : Integrable (fun s : S ↦ Δ s (π s) - ∫ wh : Wh, g s wh ∂(p_π s)) νm :=
        hΔ_int.sub h_int_g_s
      have hle := integral_mono_ae hsub_int (integrable_const ε) hpt
      rw [integral_sub hΔ_int h_int_g_s, integral_const, probReal_univ,
        smul_eq_mul, one_mul] at hle
      simpa only [Function.uncurry] using hle
    refine iInf_le_of_le p_π (iInf_le_of_le hp_mem (iInf_le_of_le q (iInf_le_of_le inferInstance
      (iInf_le_of_le 1 (iInf_le_of_le one_pos ?_)))))
    rw [frakTEReal_of_ne_top _ hdiv_ne_top]
    have hdiv_toReal : (∫⁻ s, renyiDiv 1 (p_π s) (q s) ∂νm).toReal =
        ∫ s, (klDiv (p (s, π s)) (q s)).toReal ∂νm := by
      dsimp only [p_π]
      simp_rw [renyiDiv_one, Kernel.comap_apply]
      exact (integral_toReal hkl_meas_s.aemeasurable hkl_ae_lt).symm
    have hΔ_sum : ∫ s, Δ s (π s) ∂νm =
        ∫ s, (klDiv (p (s, π s)) (q s)).toReal ∂νm + logZ + Real.log (1 / δ) + ε := by
      have hi1 : Integrable (fun s : S ↦ (klDiv (p (s, π s)) (q s)).toReal + logZ) νm :=
        hkl_int_s.add (integrable_const _)
      have hi2 : Integrable
          (fun s : S ↦ (klDiv (p (s, π s)) (q s)).toReal + logZ + Real.log (1 / δ)) νm :=
        hi1.add (integrable_const _)
      dsimp [Δ]
      rw [integral_add hi2 (integrable_const _), integral_add hi1 (integrable_const _),
        integral_add hkl_int_s (integrable_const _)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp only [one_mul]
    rw [← ENNReal.ofReal_toReal hdiv_ne_top, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, hdiv_toReal, hlogZ_eq, hΔ_sum,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, one_div, Real.log_inv]
    linarith
  have hsub_eq : {s : S | ∃ π : ProbabilityMeasure W,
      Integrable (f s) (π : Measure W) ∧ Integrable (g s) (p (s, π)) ∧
      ∫ w, f s w ∂(π : Measure W) - ∫ wh, g s wh ∂(p (s, π)) ≤ ε ∧
      klDiv (p (s, π)) (q s) ≠ ⊤ ∧
      Δ s π < ∫ w, f s w ∂(π : Measure W)} =
      {s : S | ∃ π : ProbabilityMeasure W,
        (klDiv (p (s, π)) (q s) + ENNReal.ofReal (∫ wh, ‖g s wh‖ ∂(p (s, π)))) ≠ ⊤ ∧
        Integrable (f s) (π : Measure W) ∧ Integrable (g s) (p (s, π)) ∧
        ∫ w, f s w ∂(π : Measure W) - ∫ wh, g s wh ∂(p (s, π)) ≤ ε ∧
        Δ s π < ∫ w, f s w ∂(π : Measure W)} := by
    ext s; simp only [mem_ofPred_eq, ne_eq, ENNReal.add_eq_top, ENNReal.ofReal_ne_top, or_false]
    exact ⟨fun ⟨π, a, b, c, d, e⟩ ↦ ⟨π, d, a, b, c, e⟩,
      fun ⟨π, d, a, b, c, e⟩ ↦ ⟨π, a, b, c, d, e⟩⟩
  rw [hsub_eq]
  refine measure_exists_probMeasure_le_of_bound P _ _ fun N ↦ (measure_mono ?_).trans (hboundN N)
  rintro s ⟨π, hsum_le, hintf, hintg, hdist, hlt⟩
  have h1 : klDiv (p (s, π)) (q s) ≤ ENNReal.ofReal N := le_self_add.trans hsum_le
  have h2 : ∫ wh, ‖g s wh‖ ∂(p (s, π)) ≤ N := by
    have h2' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_add_self.trans hsum_le)
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal (Nat.cast_nonneg N)] at h2'
  exact ⟨π, ⟨h1, hintg, h2, hdist⟩, hintf, hlt⟩

/-- **Lossy PAC-Bayes bound, Part i (global distortion form)** (`Proposition \ref{prop:PAClossy}`
Part i, `\label{eq:ConditionTailExpLoss2}`). -/
theorem prop_PAClossy_part1 {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [StandardBorelSpace Wh] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {g : S → Wh → ℝ} (hg : Measurable (Function.uncurry g))
    (p : Kernel (S × ProbabilityMeasure W) Wh) [IsMarkovKernel p]
    (q : Kernel S Wh) [IsMarkovKernel q]
    (hexp : ∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P ⊗ₘ q) ≠ ⊤)
    {δ ε : ℝ} (hδ : 0 < δ)
    (hdist : ∀ s (π : ProbabilityMeasure W),
      Integrable (f s) (π : Measure W) ∧ Integrable (g s) (p (s, π)) ∧
      ∫ w, f s w ∂(π : Measure W) - ∫ wh, g s wh ∂(p (s, π)) ≤ ε) :
    let logZ : ℝ :=
      (ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P ⊗ₘ q))).toReal
    let Δ : S → ProbabilityMeasure W → ℝ := fun s π ↦
      (klDiv (p (s, π)) (q s)).toReal + logZ + Real.log (1 / δ) + ε
    P {s : S | ∃ π : ProbabilityMeasure W,
        klDiv (p (s, π)) (q s) ≠ ⊤ ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  intro logZ Δ
  refine (measure_mono ?_).trans (prop_PAClossy_part1_on P hf hg p q hexp (ε := ε) hδ)
  rintro s ⟨π, hkl, hlt⟩
  obtain ⟨hintf, hintg, hd⟩ := hdist s π
  exact ⟨π, hintf, hintg, hd, hkl, hlt⟩

/-- **Rivasplata et al. [Theorem 1.ii] PAC-Bayes bound** (`\label{eq:ConditionTailExpSimp2}`,
`main.tex` eq. `(28)`, ll. 358–361): lossless specialization (`Wh = W`, `g = f`, `ε = 0`,
`p(s, π) = π`) of `prop_PAClossy_part1_on`. -/
theorem prob_forall_expectation_le_rivasplata {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (q : Kernel S W) [IsMarkovKernel q]
    (hexp : ∫⁻ x : S × W, EReal.exp (f x.1 x.2 : EReal) ∂(P ⊗ₘ q) ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    let logZ : ℝ := (ENNReal.log (∫⁻ x : S × W, EReal.exp (f x.1 x.2 : EReal) ∂(P ⊗ₘ q))).toReal
    let Δ : S → ProbabilityMeasure W → ℝ := fun s π ↦
      (klDiv (π : Measure W) (q s)).toReal + logZ + Real.log (1 / δ)
    P {s : S | ∃ π : ProbabilityMeasure W,
        klDiv (π : Measure W) (q s) ≠ ⊤ ∧ Integrable (f s) (π : Measure W) ∧
        Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  intro logZ Δ
  let p_id : Kernel (S × ProbabilityMeasure W) W :=
    ⟨fun z ↦ (z.2 : Measure W), measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel p_id := ⟨fun z ↦ z.2.prop⟩
  refine (measure_mono ?_).trans (prop_PAClossy_part1_on P hf hf p_id q hexp (ε := 0) hδ)
  let hp_id : ∀ z, p_id z = (z.2 : Measure W) := fun _ ↦ rfl
  rintro s ⟨π, hkl, hint, hlt⟩
  refine ⟨π, hint, hint, by simp [hp_id], hkl, ?_⟩
  simp only [EReal.exp_coe] at hlt ⊢
  dsimp [Δ, logZ] at hlt ⊢
  rw [hp_id]
  linarith

/-- **Rivasplata et al. [Theorem 1.i] disintegrated PAC-Bayes bound** (`main.tex`, l. 362):
deduced from `prob_le_of_lossless_kl_llr` (`th:generalTail` Part i with `λ = 1`). -/
theorem prob_le_rivasplata_disintegrated {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (q : Kernel S W) [IsMarkovKernel q]
    (hkl_Pq : klDiv P (P.fst ⊗ₘ q) ≠ ⊤)
    (hexp : ∫⁻ x : S × W, EReal.exp (f x.1 x.2 : EReal) ∂(P.fst ⊗ₘ q) ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ)
    (hInt : ∀ ν : ProbabilityMeasure (S × W), (ν : Measure (S × W)) ∈ gDeltaSet P δ →
      Integrable (Function.uncurry f) (ν : Measure (S × W)) ∧
      Integrable (llr P (P.fst ⊗ₘ q)) (ν : Measure (S × W))) :
    let logZ : ℝ :=
      (ENNReal.log (∫⁻ x : S × W, EReal.exp (f x.1 x.2 : EReal) ∂(P.fst ⊗ₘ q))).toReal
    let Δ : S → W → ℝ := fun s w ↦ llr P (P.fst ⊗ₘ q) (s, w) + logZ + Real.log (1 / δ)
    P {p : S × W | Δ p.1 p.2 < f p.1 p.2} ≤ ENNReal.ofReal δ := by
  intro logZ Δ
  have hllr_meas : Measurable (llr P (P.fst ⊗ₘ q)) :=
    (Measure.measurable_rnDeriv P (P.fst ⊗ₘ q)).ennreal_toReal.log
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    (hllr_meas.add measurable_const).add measurable_const
  have hlogZ_eq := exp_lintegral_log_eq hf hexp
  have hP_dis : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  have hP_cond_ac : ∀ᵐ s ∂P.fst, P.condKernel s ≪ q s := by
    have hlint : ∫⁻ s, klDiv (P.condKernel s) (q s) ∂P.fst ≠ ⊤ := by
      rw [← TauCeti.klDiv_compProd_right, hP_dis]; exact hkl_Pq
    exact (ae_lt_top (Kernel.measurable_klDiv P.condKernel q) hlint).mono fun s hs ↦
      (klDiv_ne_top_iff.1 hs.ne).1
  refine prob_le_of_lossless_kl_llr P hf hΔ_meas hδ fun ν hν ↦ ?_
  let νm : Measure (S × W) := (ν : Measure (S × W))
  have hν_g : νm ∈ gDeltaSet P δ := fDeltaSet_subset_gDeltaSet P δ _ _ hν
  obtain ⟨hf_int, hllr_P_int⟩ := hInt ν hν_g
  have hν_ac_P : νm ≪ P := ac_of_mem_gDeltaSet hν_g
  have hν_fst_ac : νm.fst ≪ P.fst := hν_ac_P.map measurable_fst
  have hcond_ac_q : νm.fst ⊗ₘ P.condKernel ≪ νm.fst ⊗ₘ q :=
    Measure.AbsolutelyContinuous.compProd Measure.AbsolutelyContinuous.rfl
      (hν_fst_ac.ae_le hP_cond_ac)
  have hcond_ac_P : νm.fst ⊗ₘ P.condKernel ≪ P := by
    conv_rhs => rw [← hP_dis]
    exact Measure.AbsolutelyContinuous.compProd hν_fst_ac
      (ae_of_all _ fun _ ↦ Measure.AbsolutelyContinuous.rfl)
  have hν_ac_cond : νm ≪ νm.fst ⊗ₘ P.condKernel := by
    have hkl_full : klDiv νm P ≠ ⊤ := klDiv_ne_top_of_mem_gDeltaSet hν_g
    have hchain : klDiv νm P = klDiv νm.fst P.fst + klDiv νm (νm.fst ⊗ₘ P.condKernel) := by
      rw [TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel]; congr 1
      have hcomp := TauCeti.klDiv_compProd_right (μ := νm.fst) (κ := νm.condKernel)
        (η := P.condKernel)
      rw [νm.disintegrate νm.condKernel] at hcomp; exact hcomp.symm
    exact (klDiv_ne_top_iff.1 fun htop ↦ hkl_full (by rw [hchain, htop, add_top])).1
  have hν_ac_q : νm ≪ νm.fst ⊗ₘ q := hν_ac_cond.trans hcond_ac_q
  have hrn_eq : (νm.fst ⊗ₘ P.condKernel).rnDeriv (νm.fst ⊗ₘ q) =ᵐ[νm] P.rnDeriv (P.fst ⊗ₘ q) := by
    have hrn1 := ProbabilityTheory.rnDeriv_measure_compProd_left νm.fst P.fst P.condKernel
    rw [hP_dis] at hrn1
    have hrn2 := ProbabilityTheory.rnDeriv_measure_compProd_left νm.fst P.fst q
    have hmul1 := Measure.rnDeriv_mul_rnDeriv (μ := νm.fst ⊗ₘ P.condKernel)
      (ν := νm.fst ⊗ₘ q) (κ := P.fst ⊗ₘ q) hcond_ac_q
    have hmul2 := Measure.rnDeriv_mul_rnDeriv (μ := νm.fst ⊗ₘ P.condKernel)
      (ν := P) (κ := P.fst ⊗ₘ q) hcond_ac_P
    have hPac : P ≪ P.fst ⊗ₘ q := (klDiv_ne_top_iff.1 hkl_Pq).1
    have hae_P : ∀ᵐ p ∂P,
        (νm.fst ⊗ₘ P.condKernel).rnDeriv (νm.fst ⊗ₘ q) p * (νm.fst ⊗ₘ q).rnDeriv (P.fst ⊗ₘ q) p =
          (νm.fst ⊗ₘ P.condKernel).rnDeriv P p * P.rnDeriv (P.fst ⊗ₘ q) p := by
      filter_upwards [hPac.ae_le hmul1, hPac.ae_le hmul2] with p h1 h2
      exact h1.trans (h2.symm.trans (Pi.mul_apply _ _ _))
    have hae_ν : ∀ᵐ p ∂νm,
        (νm.fst ⊗ₘ P.condKernel).rnDeriv (νm.fst ⊗ₘ q) p * νm.fst.rnDeriv P.fst p.1 =
          νm.fst.rnDeriv P.fst p.1 * P.rnDeriv (P.fst ⊗ₘ q) p := by
      filter_upwards [hν_ac_P hae_P, hν_ac_P hrn1, hν_ac_P (hPac.ae_le hrn2)] with p hp h1 h2
      rw [h1, h2] at hp; exact hp
    have hfst_pos : ∀ᵐ p ∂νm, νm.fst.rnDeriv P.fst p.1 ≠ 0 ∧ νm.fst.rnDeriv P.fst p.1 ≠ ⊤ := by
      have hs : ∀ᵐ s ∂νm.fst, νm.fst.rnDeriv P.fst s ≠ 0 ∧ νm.fst.rnDeriv P.fst s ≠ ⊤ := by
        filter_upwards [Measure.rnDeriv_pos hν_fst_ac,
            hν_fst_ac (Measure.rnDeriv_lt_top νm.fst P.fst)]
          with s hs1 hs2
        exact ⟨hs1.ne', hs2.ne⟩
      have hmeas_set : MeasurableSet
          {s : S | νm.fst.rnDeriv P.fst s ≠ 0 ∧ νm.fst.rnDeriv P.fst s ≠ ⊤} :=
        ((Measure.measurable_rnDeriv νm.fst P.fst (measurableSet_singleton 0)).compl).inter
          ((Measure.measurable_rnDeriv νm.fst P.fst (measurableSet_singleton ⊤)).compl)
      exact (ae_map_iff measurable_fst.aemeasurable hmeas_set).1 hs
    filter_upwards [hae_ν, hfst_pos] with p hp ⟨hne0, hnetop⟩
    rw [mul_comm (νm.fst.rnDeriv P.fst p.1)] at hp
    exact (ENNReal.mul_left_inj hne0 hnetop).1 hp
  have hllr_eq : llr (νm.fst ⊗ₘ P.condKernel) (νm.fst ⊗ₘ q) =ᵐ[νm] llr P (P.fst ⊗ₘ q) :=
    hrn_eq.mono fun p hp ↦ by simp only [llr_def, hp]
  have hllr_ν_int : Integrable (llr (νm.fst ⊗ₘ P.condKernel) (νm.fst ⊗ₘ q)) νm :=
    hllr_P_int.congr hllr_eq.symm
  refine iInf_le_of_le q (iInf_le_of_le inferInstance (iInf_le_of_le 1 (iInf_le_of_le one_pos
    (iInf_le_of_le hf_int (iInf_le_of_le
      ((hllr_P_int.add (integrable_const _)).add (integrable_const _))
      (iInf_le_of_le hν_ac_q (iInf_le_of_le hllr_ν_int ?_)))))))
  have hint_eq : ∫ z : S × W, llr (νm.fst ⊗ₘ P.condKernel) (νm.fst ⊗ₘ q) z ∂νm =
      ∫ z : S × W, llr P (P.fst ⊗ₘ q) z ∂νm := integral_congr_ae hllr_eq
  have hΔ_int_eq : ∫ z : S × W, Δ z.1 z.2 ∂νm =
      ∫ z : S × W, llr P (P.fst ⊗ₘ q) z ∂νm + logZ + Real.log (1 / δ) := by
    have h1 : Integrable (fun z : S × W ↦ llr P (P.fst ⊗ₘ q) z + logZ) νm :=
      hllr_P_int.add (integrable_const _)
    change ∫ z : S × W, llr P (P.fst ⊗ₘ q) z + logZ + Real.log (1 / δ) ∂νm = _
    rw [integral_add h1 (integrable_const _), integral_add hllr_P_int (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  dsimp only [νm] at hint_eq hΔ_int_eq ⊢
  simp only [one_mul]
  rw [hint_eq, hlogZ_eq, hΔ_int_eq, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff,
    one_div, Real.log_inv]
  linarith

/-- **Bégin et al. Rényi PAC-Bayes bound** (`main.tex`, l. 362): deduced from
`prob_forall_expectation_le_of_alpha_on` (`th:generalTailExp` Part ii with
`λ = α / (α - 1)` and `α > 1`). -/
theorem prob_forall_expectation_le_begin_renyi {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (q : Kernel S W) [IsMarkovKernel q]
    {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hpow_pos : 0 < ∫⁻ x : S × W, ENNReal.ofReal (f x.1 x.2) ^ (α / (α - 1)) ∂(P ⊗ₘ q))
    (hpow_ne_top : ∫⁻ x : S × W, ENNReal.ofReal (f x.1 x.2) ^ (α / (α - 1)) ∂(P ⊗ₘ q) ≠ ⊤) :
    let M : ℝ := (ENNReal.log
      (∫⁻ x : S × W, ENNReal.ofReal (f x.1 x.2) ^ (α / (α - 1)) ∂(P ⊗ₘ q))).toReal
    let Δ : S → ProbabilityMeasure W → ℝ := fun s π ↦ Real.exp (((α - 1) / α) *
      ((renyiDiv (ENNReal.ofReal α) (π : Measure W) (q s)).toReal + M + Real.log (1 / δ)))
    P {s : S | ∃ π : ProbabilityMeasure W,
        renyiDiv (ENNReal.ofReal α) (π : Measure W) (q s) ≠ ⊤ ∧
        Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  intro M Δ
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  let κ_eval : Kernel (S × ProbabilityMeasure W) W :=
    ⟨fun p ↦ (p.2 : Measure W), measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel κ_eval := ⟨fun p ↦ p.2.prop⟩
  have hD_meas : Measurable (fun p : S × ProbabilityMeasure W ↦
      renyiDiv (ENNReal.ofReal α) (p.2 : Measure W) (q p.1)) :=
    Kernel.measurable_renyiDiv κ_eval (q.comap Prod.fst measurable_fst) (ENNReal.ofReal α)
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    (((hD_meas.ennreal_toReal.add measurable_const).add measurable_const).const_mul _).exp
  have hM_eq : ENNReal.log (∫⁻ x : S × W, ENNReal.ofReal (f x.1 x.2) ^ (α / (α - 1)) ∂(P ⊗ₘ q)) =
      (M : EReal) := by
    have hlog := ENNReal.log_pos_real hpow_pos.ne' hpow_ne_top
    dsimp [M]; rw [hlog, EReal.toReal_coe]
  refine measure_exists_probMeasure_le_of_bound P _ _ fun N ↦ ?_
  refine prob_forall_expectation_le_of_alpha_on P hf hΔ_meas
    (measurableSet_le hD_meas measurable_const)
    (fun _ _ _ ↦ (Real.exp_pos _).le) hα hδ fun π hπ ν hν hdom ↦ ?_
  let νm : Measure S := (ν : Measure S)
  let p : Kernel S W := probMeasureKernel π hπ
  have hD_meas_s : Measurable (fun s : S ↦ renyiDiv (ENNReal.ofReal α) (π s : Measure W) (q s)) :=
    hD_meas.comp (measurable_id.prodMk hπ)
  have hdiv_le : ∫⁻ s, renyiDiv (ENNReal.ofReal α) (p s) (q s) ∂νm ≤ ENNReal.ofReal N := by
    dsimp only [p]; simp_rw [probMeasureKernel_apply]
    exact (lintegral_mono_ae hdom).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hdiv_ne_top : ∫⁻ s, renyiDiv (ENNReal.ofReal α) (p s) (q s) ∂νm ≠ ⊤ :=
    (hdiv_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hD_ae_lt : ∀ᵐ s ∂νm, renyiDiv (ENNReal.ofReal α) (π s : Measure W) (q s) < ⊤ :=
    hdom.mono fun _ h ↦ h.trans_lt ENNReal.ofReal_lt_top
  have hD_int_s : Integrable (fun s : S ↦
      (renyiDiv (ENNReal.ofReal α) (π s : Measure W) (q s)).toReal) νm := by
    refine integrable_toReal_of_lintegral_ne_top hD_meas_s.aemeasurable ?_
    have hdiv_ne_top' := hdiv_ne_top
    dsimp only [p] at hdiv_ne_top'
    simpa only [probMeasureKernel_apply] using hdiv_ne_top'
  have hpt : (fun s : S ↦ Real.log (Δ s (π s))) = fun s ↦ ((α - 1) / α) *
      ((renyiDiv (ENNReal.ofReal α) (π s : Measure W) (q s)).toReal + M + Real.log (1 / δ)) := by
    ext s; dsimp [Δ]; rw [Real.log_exp]
  have hlogΔ_int : Integrable (fun s : S ↦ Real.log (Δ s (π s))) νm := by
    rw [hpt]; exact ((hD_int_s.add (integrable_const _)).add (integrable_const _)).const_mul _
  refine iInf_le_of_le q (iInf_le_of_le inferInstance (iInf_le_of_le (α / (α - 1))
    (iInf_le_of_le le_rfl (iInf_le_of_le (ae_of_all _ fun _ ↦ Real.exp_pos _)
      (iInf_le_of_le hlogΔ_int ?_)))))
  rw [frakTRpowEReal_of_ne_top _ _ hdiv_ne_top, hM_eq]
  have hdiv_toReal : (∫⁻ s, renyiDiv (ENNReal.ofReal α) (p s) (q s) ∂νm).toReal =
      ∫ s, (renyiDiv (ENNReal.ofReal α) (π s : Measure W) (q s)).toReal ∂νm := by
    dsimp only [p]; simp_rw [probMeasureKernel_apply]
    exact (integral_toReal hD_meas_s.aemeasurable hD_ae_lt).symm
  have hlogΔ_sum : (α / (α - 1)) * ∫ s, Real.log (Δ s (π s)) ∂νm =
      ∫ s, (renyiDiv (ENNReal.ofReal α) (π s : Measure W) (q s)).toReal ∂νm +
        M + Real.log (1 / δ) := by
    rw [hpt, integral_const_mul, ← mul_assoc,
      show (α / (α - 1)) * ((α - 1) / α) = 1 by field_simp [hα0.ne', hsub.ne'], one_mul]
    have hD_add : Integrable (fun s : S ↦
        (renyiDiv (ENNReal.ofReal α) (π s : Measure W) (q s)).toReal + M) νm :=
      hD_int_s.add (integrable_const _)
    rw [integral_add hD_add (integrable_const _), integral_add hD_int_s (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← ENNReal.ofReal_toReal hdiv_ne_top, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, hdiv_toReal, hlogΔ_sum,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, one_div, Real.log_inv]
  linarith

/-- **Lossy PAC-Bayes bound, Part ii** (`Proposition \ref{prop:PAClossy}` Part ii,
`\label{eq:ConditionTailExpLoss}`, `main.tex` ll. 373–378, Proof E.6 `\label{pr:PAClossy}`,
ll. 1005–1014): for a Markov kernel `p_wh : Kernel W Wh` independent of `S` and induced
marginal conditional `p_star := p_wh ∘ₖ P.condKernel`, using `prob_le_of_cond_renyi_kl` and the
data processing inequality for KL divergence (`TauCeti.klDiv_compProd_right` and
`klDiv_comp_right_le`). -/
theorem prop_PAClossy_part2 {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [StandardBorelSpace Wh] [Nonempty W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {g : S → Wh → ℝ} (hg : Measurable (Function.uncurry g))
    (p_wh : Kernel W Wh) [IsMarkovKernel p_wh]
    (q_wh : Kernel S Wh) [IsMarkovKernel q_wh]
    (hexp : ∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P.fst ⊗ₘ q_wh) ≠ ⊤)
    {δ ε : ℝ} (hδ : 0 < δ)
    (hp_star_ac_q : ∀ s : S, (p_wh ∘ₖ P.condKernel) s ≪ q_wh s)
    (hdist : ∀ ν : ProbabilityMeasure (S × W),
      let p_star : Kernel S Wh := p_wh ∘ₖ P.condKernel
      let logZ : ℝ :=
        (ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P.fst ⊗ₘ q_wh))).toReal
      let Δ : S → W → ℝ := fun s w ↦
        (∫ wh, Real.log ((p_star.rnDeriv q_wh s wh).toReal) ∂(p_wh w)) +
          logZ + Real.log (1 / δ) + ε
      (ν : Measure (S × W)) ∈ fDeltaSet P δ f Δ →
      let νm : Measure (S × W) := (ν : Measure (S × W))
      let p_nu : Kernel S Wh := p_wh ∘ₖ νm.condKernel
      Integrable (Function.uncurry Δ) νm ∧
      Integrable (Function.uncurry g) (νm.fst ⊗ₘ p_nu) ∧
      Integrable (fun z : (S × W) × Wh ↦ Δ z.1.1 z.1.2 - g z.1.1 z.2)
        (νm ⊗ₘ p_wh.comap Prod.snd measurable_snd) ∧
      Integrable (fun z : S × Wh ↦ Real.log ((p_star.rnDeriv q_wh z.1 z.2).toReal))
        (νm.fst ⊗ₘ p_nu) ∧
      ∫ z : (S × W) × Wh, (Δ z.1.1 z.1.2 - g z.1.1 z.2)
        ∂(νm ⊗ₘ p_wh.comap Prod.snd measurable_snd) ≤ ε) :
    let p_star : Kernel S Wh := p_wh ∘ₖ P.condKernel
    let logZ : ℝ :=
      (ENNReal.log (∫⁻ x : S × Wh, EReal.exp (g x.1 x.2 : EReal) ∂(P.fst ⊗ₘ q_wh))).toReal
    let Δ : S → W → ℝ := fun s w ↦
      (∫ wh, Real.log ((p_star.rnDeriv q_wh s wh).toReal) ∂(p_wh w)) +
        logZ + Real.log (1 / δ) + ε
    P {p : S × W | Δ p.1 p.2 < f p.1 p.2} ≤ ENNReal.ofReal δ := by
  intro p_star logZ Δ
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    (((measurable_integral_kernel_rnDeriv p_star q_wh p_wh).add
      measurable_const).add measurable_const).add measurable_const
  have hlogZ_eq := exp_lintegral_log_eq hg hexp
  refine prob_le_of_cond_renyi_kl P hf hΔ_meas hg (δ := δ) (ε := ε) hδ fun ν hν ↦ ?_
  let νm : Measure (S × W) := (ν : Measure (S × W))
  let p_nu : Kernel S Wh := p_wh ∘ₖ νm.condKernel
  obtain ⟨hΔ_int, hg_int, _, hrn_nu_int, hdist_le⟩ := hdist ν hν
  let μ3 : Measure ((S × W) × Wh) := νm ⊗ₘ p_wh.comap Prod.snd measurable_snd
  have h13 : μ3.map (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) = νm.fst ⊗ₘ p_nu :=
    map_compProd_comap_snd_proj νm p_wh
  obtain ⟨hΔ_int3, hΔ_eq3⟩ :=
    integrable_and_integral_compProd_fst
      (Measure.fst_compProd νm (p_wh.comap Prod.snd measurable_snd)) hΔ_int
  obtain ⟨hg_int3, hg_eq3⟩ := integrable_and_integral_compProd_proj13 h13 hg_int
  have hp_mem : p_nu ∈ tailDistortionSet νm Δ g ε := by
    let μ3_fst : Measure ((S × W) × Wh) := νm ⊗ₘ p_nu.comap Prod.fst measurable_fst
    obtain ⟨hΔ', hΔ_eq'⟩ :=
      integrable_and_integral_compProd_fst
        (Measure.fst_compProd νm (p_nu.comap Prod.fst measurable_fst)) hΔ_int
    obtain ⟨hg', hg_eq'⟩ :=
      integrable_and_integral_compProd_proj13 (map_compProd_comap_fst_proj' νm p_nu) hg_int
    refine mem_tailDistortionSet_iff.mpr ⟨inferInstance, hΔ'.sub hg', hΔ_int, hg_int, ?_⟩
    rw [integral_sub hΔ' hg', hΔ_eq', hg_eq']
    rw [integral_sub hΔ_int3 hg_int3, hΔ_eq3, hg_eq3] at hdist_le
    exact hdist_le
  refine iInf_le_of_le p_nu (iInf_le_of_le hp_mem (iInf_le_of_le q_wh (iInf_le_of_le inferInstance
    (iInf_le_of_le 1 (iInf_le_of_le one_pos ?_)))))
  have hkl_full : klDiv νm P ≠ ⊤ :=
    klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P δ _ _ hν)
  have hkl_cond_ne_top : klDiv νm (νm.fst ⊗ₘ P.condKernel) ≠ ⊤ := by
    have hchain : klDiv νm P = klDiv νm.fst P.fst + klDiv νm (νm.fst ⊗ₘ P.condKernel) := by
      rw [TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel]; congr 1
      have hcomp := TauCeti.klDiv_compProd_right (μ := νm.fst) (κ := νm.condKernel)
        (η := P.condKernel)
      rw [νm.disintegrate νm.condKernel] at hcomp; exact hcomp.symm
    exact fun htop ↦ hkl_full (by rw [hchain, htop, add_top])
  have hdpi : klDiv (νm.fst ⊗ₘ p_nu) (νm.fst ⊗ₘ p_star) ≤
      klDiv νm (νm.fst ⊗ₘ P.condKernel) := by
    have hcomp := TauCeti.klDiv_compProd_right (μ := νm.fst) (κ := νm.condKernel)
      (η := P.condKernel)
    rw [νm.disintegrate νm.condKernel] at hcomp
    rw [TauCeti.klDiv_compProd_right, hcomp]
    refine lintegral_mono fun s ↦ ?_
    dsimp [p_nu, p_star]; rw [Kernel.comp_apply, Kernel.comp_apply]
    exact klDiv_comp_right_le (νm.condKernel s) (P.condKernel s) p_wh
  have hkl_star_ne_top : klDiv (νm.fst ⊗ₘ p_nu) (νm.fst ⊗ₘ p_star) ≠ ⊤ :=
    (hdpi.trans_lt hkl_cond_ne_top.lt_top).ne
  have hac_star : νm.fst ⊗ₘ p_nu ≪ νm.fst ⊗ₘ p_star := (klDiv_ne_top_iff.1 hkl_star_ne_top).1
  have hllr_star_int : Integrable (llr (νm.fst ⊗ₘ p_nu) (νm.fst ⊗ₘ p_star)) (νm.fst ⊗ₘ p_nu) :=
    (klDiv_ne_top_iff.1 hkl_star_ne_top).2
  have hac_star_q : νm.fst ⊗ₘ p_star ≪ νm.fst ⊗ₘ q_wh :=
    Measure.AbsolutelyContinuous.compProd Measure.AbsolutelyContinuous.rfl
      (ae_of_all _ hp_star_ac_q)
  have hllr_star_q_ae : llr (νm.fst ⊗ₘ p_star) (νm.fst ⊗ₘ q_wh) =ᵐ[νm.fst ⊗ₘ p_nu]
      fun z : S × Wh ↦ Real.log ((p_star.rnDeriv q_wh z.1 z.2).toReal) := by
    have hrn := hac_star_q.ae_le
      (ProbabilityTheory.rnDeriv_measure_compProd_right νm.fst p_star q_wh)
    filter_upwards [hac_star hrn] with z hz
    simp only [llr_def, hz]
  have hllr_star_q_int : Integrable (llr (νm.fst ⊗ₘ p_star) (νm.fst ⊗ₘ q_wh)) (νm.fst ⊗ₘ p_nu) :=
    hrn_nu_int.congr hllr_star_q_ae.symm
  have hchain_llr := TauCeti.llr_add_llr hac_star (hac_star.trans hac_star_q)
  have hllr_nu_q_int : Integrable (llr (νm.fst ⊗ₘ p_nu) (νm.fst ⊗ₘ q_wh)) (νm.fst ⊗ₘ p_nu) :=
    (integrable_congr hchain_llr).1 (hllr_star_int.add hllr_star_q_int)
  have hkl_q_ne_top : klDiv (νm.fst ⊗ₘ p_nu) (νm.fst ⊗ₘ q_wh) ≠ ⊤ :=
    klDiv_ne_top (hac_star.trans hac_star_q) hllr_nu_q_int
  have hkl_q_toReal : (klDiv (νm.fst ⊗ₘ p_nu) (νm.fst ⊗ₘ q_wh)).toReal =
      (klDiv (νm.fst ⊗ₘ p_nu) (νm.fst ⊗ₘ p_star)).toReal +
        ∫ z : S × Wh, Real.log ((p_star.rnDeriv q_wh z.1 z.2).toReal) ∂(νm.fst ⊗ₘ p_nu) := by
    rw [toReal_klDiv_of_measure_eq (hac_star.trans hac_star_q) (by simp),
      toReal_klDiv_of_measure_eq hac_star (by simp), ← integral_congr_ae hchain_llr,
      Pi.add_def, integral_add hllr_star_int hllr_star_q_int,
      integral_congr_ae hllr_star_q_ae]
  have hΔ_int_eq : ∫ z : S × W, Δ z.1 z.2 ∂νm =
      (∫ z : S × Wh, Real.log ((p_star.rnDeriv q_wh z.1 z.2).toReal) ∂(νm.fst ⊗ₘ p_nu)) +
        logZ + Real.log (1 / δ) + ε := by
    have hinner : ∫ z : S × W,
        (∫ wh : Wh, Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal) ∂(p_wh z.2)) ∂νm =
        ∫ z : S × Wh, Real.log ((p_star.rnDeriv q_wh z.1 z.2).toReal) ∂(νm.fst ⊗ₘ p_nu) := by
      obtain ⟨hint3, heq3⟩ := integrable_and_integral_compProd_proj13
        (g := fun s wh ↦ Real.log ((p_star.rnDeriv q_wh s wh).toReal)) h13 hrn_nu_int
      have hint3' : Integrable (Function.uncurry fun (z : S × W) (wh : Wh) ↦
          Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal)) μ3 := hint3
      calc ∫ z : S × W,
              (∫ wh : Wh, Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal) ∂(p_wh z.2)) ∂νm
          = ∫ z : S × W, (∫ wh : Wh, Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal)
              ∂(p_wh.comap Prod.snd measurable_snd z)) ∂νm := rfl
        _ = ∫ z : (S × W) × Wh, Real.log ((p_star.rnDeriv q_wh z.1.1 z.2).toReal) ∂μ3 :=
            (Measure.integral_compProd hint3').symm
        _ = ∫ z : S × Wh, Real.log ((p_star.rnDeriv q_wh z.1 z.2).toReal)
              ∂(νm.fst ⊗ₘ p_nu) := heq3
    have h1 : Integrable (fun z : S × W ↦
        ∫ wh : Wh, Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal) ∂(p_wh z.2)) νm := by
      have hsub := ((hΔ_int.sub (integrable_const ε)).sub (integrable_const (Real.log (1 / δ)))).sub
        (integrable_const logZ)
      refine hsub.congr (ae_of_all _ fun z ↦ ?_)
      dsimp only [Pi.sub_apply, Function.uncurry, p_star, logZ]; ring
    have h2 : Integrable (fun z : S × W ↦
        (∫ wh : Wh, Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal) ∂(p_wh z.2)) + logZ) νm :=
      h1.add (integrable_const _)
    have h3 : Integrable (fun z : S × W ↦
        (∫ wh : Wh, Real.log ((p_star.rnDeriv q_wh z.1 wh).toReal) ∂(p_wh z.2)) +
          logZ + Real.log (1 / δ)) νm :=
      h2.add (integrable_const _)
    dsimp [Δ]
    rw [integral_add h3 (integrable_const _), integral_add h2 (integrable_const _),
      integral_add h1 (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hinner]
  dsimp only [νm] at hkl_q_ne_top hkl_cond_ne_top hkl_q_toReal hΔ_int_eq hdpi ⊢
  rw [frakTEReal_one P.fst (ν : Measure (S × W)).fst p_nu q_wh _,
    ite_eq_right_iff.mpr fun h ↦ (hkl_q_ne_top h).elim,
    ← ENNReal.ofReal_toReal hkl_q_ne_top, ← ENNReal.ofReal_toReal hkl_cond_ne_top,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg]
  simp only [one_mul]
  rw [hkl_q_toReal, hlogZ_eq, hΔ_int_eq,
    ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff,
    one_div, Real.log_inv]
  have hdpi_real : (klDiv ((ν : Measure (S × W)).fst ⊗ₘ p_nu)
      ((ν : Measure (S × W)).fst ⊗ₘ p_star)).toReal ≤
      (klDiv (ν : Measure (S × W)) ((ν : Measure (S × W)).fst ⊗ₘ P.condKernel)).toReal :=
    ENNReal.toReal_mono hkl_cond_ne_top hdpi
  linarith

end PACBayesBounds

section Witness

/-- Explicit `[Nontrivial Bool]` non-vacuity witness exercising the Rivasplata PAC-Bayes bound
in this module. -/
theorem exists_nontrivial_applicationsPAC_witness :
    Nontrivial Bool ∧
      (let f : Bool → Bool → ℝ := fun s w ↦ if s = w then 1 else 0
       let q : Kernel Bool Bool := Kernel.const Bool uniformBoolMeasure
       let logZ : ℝ :=
         (ENNReal.log (∫⁻ x : Bool × Bool, EReal.exp (f x.1 x.2 : EReal)
           ∂(uniformBoolMeasure ⊗ₘ q))).toReal
       let Δ : Bool → ProbabilityMeasure Bool → ℝ := fun s π ↦
         (klDiv (π : Measure Bool) (q s)).toReal + logZ + Real.log (1 / (1 / 2))
       uniformBoolMeasure {s : Bool | ∃ π : ProbabilityMeasure Bool,
           klDiv (π : Measure Bool) (q s) ≠ ⊤ ∧ Integrable (f s) (π : Measure Bool) ∧
           Δ s π < ∫ w, f s w ∂(π : Measure Bool)} ≤
         ENNReal.ofReal (1 / 2)) := by
  refine ⟨inferInstance, ?_⟩
  intro f q logZ Δ
  have hexp : ∫⁻ x : Bool × Bool, EReal.exp (f x.1 x.2 : EReal)
      ∂(uniformBoolMeasure ⊗ₘ q) ≠ ⊤ := by
    have hle : ∫⁻ x : Bool × Bool, EReal.exp (f x.1 x.2 : EReal)
        ∂(uniformBoolMeasure ⊗ₘ q) ≤ ENNReal.ofReal (Real.exp 1) := by
      refine (lintegral_mono fun x ↦ ?_).trans
        (by rw [lintegral_const, measure_univ, mul_one])
      rw [EReal.exp_coe]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
        cases x.1 <;> cases x.2 <;> norm_num [f]))
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  exact prob_forall_expectation_le_rivasplata uniformBoolMeasure Measurable.of_discrete q hexp
    (by norm_num)

end Witness

end Papers.arxiv_2303_05369
