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

public import Papers.arxiv_2303_05369.GeneralBounds

import PaperLib.InformationTheory.Renyi.Kernel
import PaperLib.Probability.Concentration.MaurerKL
import PaperLib.Statistics.CoinBetting.BinaryInverseTolstikhin
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Rate-Distortion and Fast-Rate Binary-KL Applications

Formalization of Section 4.1 (`\label{eq:RDBound}` and fast-rate binary-KL bounds) of
*Data-dependent Generalization Bounds via Variable-Size Compressibility*
(`main.tex`).

## Main declarations

* `Papers.«arxiv-2303.05369».prob_genError_le_of_rdGenSup`: recovery of Sefidgaran et al.
  [Theorem 10] (`\label{eq:RDBound}`).
* `Papers.«arxiv-2303.05369».prob_genError_le_binaryKL`,
  `Papers.«arxiv-2303.05369».prob_genError_le_binaryKL_of_sigma`,
  `Papers.«arxiv-2303.05369».prob_genError_le_binaryKL_of_empRisk_zero`: fast-rate
  $\mathcal{O}(1/n)$ Seeger–Maurer–Tolstikhin–Seldin binary-KL generalization bounds.
* `Papers.«arxiv-2303.05369».exists_nontrivial_applicationsRD_witness`: `[Nontrivial Bool]` joint
  non-vacuity witness for `prob_genError_le_of_rdGenSup` and `prob_genError_le_binaryKL`.

## Source correspondence

* `\label{eq:RDBound}` (`main.tex`, ll. 335–346): `prob_genError_le_of_rdGenSup`.
* Fast-rate binary-KL bound (`main.tex`, ll. 348–349): `prob_genError_le_binaryKL`,
  `prob_genError_le_binaryKL_of_sigma`, `prob_genError_le_binaryKL_of_empRisk_zero`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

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

private lemma integrable_of_klDiv_ne_top_of_integrable_exp {Ω : Type*} [MeasurableSpace Ω]
    {ν P₀ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure P₀]
    (hkl : klDiv ν P₀ ≠ ⊤) {f : Ω → ℝ} (hf_meas : Measurable f)
    (hexp_pos : Integrable (fun x ↦ Real.exp (f x)) P₀)
    (hexp_neg : Integrable (fun x ↦ Real.exp (-f x)) P₀) :
    Integrable f ν := by
  obtain ⟨hνP, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hexp_abs : Integrable (fun x ↦ Real.exp |f x|) P₀ := by
    refine (hexp_pos.add hexp_neg).mono' hf_meas.norm.exp.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h]; dsimp only [Pi.add_apply]; linarith [Real.exp_pos (-f x)]
    · rw [abs_of_nonpos h]; dsimp only [Pi.add_apply]; linarith [Real.exp_pos (f x)]
  have h_abs : Integrable (fun x ↦ |f x|) ν := by
    refine (integrable_toReal_rnDeriv_mul_iff hνP).1 <|
      (((integrable_klFun_rnDeriv_iff hνP).2 hllr).add hexp_abs).mono'
      (((Measure.measurable_rnDeriv ν P₀).ennreal_toReal.mul hf_meas.norm).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
    have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun
      (x := (ν.rnDeriv P₀ x).toReal) ENNReal.toReal_nonneg |f x|
    dsimp only [Pi.add_apply]; linarith
  exact h_abs.mono'
    (hf_meas.aemeasurable.mono_ac hνP).aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)

private lemma integrable_genError_compProd_of_mutualInfo_ne_top {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    (hPfst : P.fst = Measure.pi fun _ : Fin n ↦ μ)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {σ : ℝ≥0}
    (hsubG : ∀ w : W, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    {ν : Measure ((Fin n → Z) × W)} [IsProbabilityMeasure ν]
    (hkl_fst : klDiv ν.fst P.fst ≠ ⊤)
    {p : Kernel (Fin n → Z) W} [IsMarkovKernel p]
    (hmi : mutualInfo (ν.fst ⊗ₘ p) ≠ ⊤) :
    Integrable (Function.uncurry (genError (n := n) μ ℓ)) (ν.fst ⊗ₘ p) := by
  let Q : Measure W := (ν.fst ⊗ₘ p).snd
  have hkl_prod : klDiv (ν.fst ⊗ₘ p) (P.fst.prod Q) ≠ ⊤ := by
    have hprodP : P.fst.prod Q = P.fst ⊗ₘ Kernel.const _ Q := Measure.compProd_const.symm
    have hprodν : ν.fst.prod Q = ν.fst ⊗ₘ Kernel.const _ Q := Measure.compProd_const.symm
    have hmi_eq : klDiv (ν.fst ⊗ₘ p) (ν.fst.prod Q) = mutualInfo (ν.fst ⊗ₘ p) := by
      have hfst : (ν.fst ⊗ₘ p).fst = ν.fst := Measure.fst_compProd ν.fst p
      dsimp [Q]; rw [mutualInfo_def, hfst]
    rw [hprodP, TauCeti.klDiv_compProd_eq_add_lintegral,
      ← TauCeti.klDiv_compProd_right (μ := ν.fst) (κ := p) (η := Kernel.const _ Q),
      ← hprodν, hmi_eq]
    exact ENNReal.add_ne_top.2 ⟨hkl_fst, hmi⟩
  have hexp_pos := integrable_genError_of_hasSubgaussianMGF hn hℓ hsubG P.fst hPfst Q 1
  have hexp_neg := integrable_genError_of_hasSubgaussianMGF hn hℓ hsubG P.fst hPfst Q (-1)
  simp only [one_mul, neg_one_mul] at hexp_pos hexp_neg
  exact integrable_of_klDiv_ne_top_of_integrable_exp hkl_prod
    (measurable_genError_uncurry μ hℓ) hexp_pos hexp_neg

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

private lemma ereal_coe_sub_ennreal_le (a : ℝ) (x : ℝ≥0∞) :
    (a : EReal) - (x : EReal) ≤ (a : EReal) := by
  cases x with
  | top => simp
  | coe r =>
    rw [← ENNReal.ofReal_toReal (ENNReal.coe_ne_top (r := r)), EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [ENNReal.toReal_nonneg (a := (r : ℝ≥0∞))]

private lemma lintegral_exp_card_mul_binaryKL_prod_le {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Z} [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    (P : Measure (Fin n → Z)) [IsProbabilityMeasure P]
    (hPfst : P = Measure.pi fun _ : Fin n ↦ μ)
    (Q : Measure W) [IsProbabilityMeasure Q] :
    ∫⁻ x : (Fin n → Z) × W,
        EReal.exp ((n : EReal) * (binaryKL
          (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (empRisk ℓ x.1 x.2))
          (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (popRisk μ ℓ x.2)) : EReal))
        ∂(P.prod Q) ≤
      ENNReal.ofReal (2 * Real.sqrt n) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩⟩
  have h1 : Measurable (fun x : (Fin n → Z) × W ↦
      Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (empRisk ℓ x.1 x.2)) :=
    (continuous_projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)).measurable.comp
      (measurable_empRisk_uncurry hℓ)
  have h2 : Measurable (fun x : (Fin n → Z) × W ↦
      Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (popRisk μ ℓ x.2)) :=
    (continuous_projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)).measurable.comp
      ((measurable_popRisk μ hℓ).comp measurable_snd)
  have hp12 : Measurable (fun x : (Fin n → Z) × W ↦
      (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (empRisk ℓ x.1 x.2),
       Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (popRisk μ ℓ x.2))) := h1.prodMk h2
  have hkl_meas : Measurable (fun x : (Fin n → Z) × W ↦
      EReal.exp ((n : EReal) * (binaryKL
        (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (empRisk ℓ x.1 x.2))
        (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (popRisk μ ℓ x.2)) : EReal))) :=
    ((lowerSemicontinuous_binaryKL.measurable.comp hp12).coe_ereal_ennreal.const_mul
      (n : EReal)).ereal_exp
  rw [lintegral_prod_symm _ hkl_meas.aemeasurable]
  have hpt : ∀ w : W, ∫⁻ s : Fin n → Z,
      EReal.exp ((n : EReal) * (binaryKL
        (Set.projIcc (0 : ℝ) 1 zero_le_one (empRisk ℓ s w))
        (Set.projIcc (0 : ℝ) 1 zero_le_one (popRisk μ ℓ w)) : EReal)) ∂P ≤
      ENNReal.ofReal (2 * Real.sqrt n) := fun w ↦ by
    rw [hPfst]
    have hℓw : AEMeasurable (fun z ↦ ℓ z w) μ :=
      (hℓ.comp (measurable_prodMk_right : Measurable fun z ↦ (z, w))).aemeasurable
    have hmem_pop := popRisk_mem_Icc (μ := μ) hℓw (ae_of_all _ fun z ↦ hℓ01 z w)
    have hmean : (Set.projIcc (0 : ℝ) 1 zero_le_one (popRisk μ ℓ w) : ℝ) = ∫ z, ℓ z w ∂μ := by
      rw [Set.coe_projIcc, min_eq_right hmem_pop.2, max_eq_right hmem_pop.1, popRisk_def]
    have hemp_eq : ∀ s : Fin n → Z,
        Set.projIcc (0 : ℝ) 1 zero_le_one (empRisk ℓ s w) =
          Set.projIcc (0 : ℝ) 1 zero_le_one
            ((∑ i : Fin n, ℓ (s i) w) / (Fintype.card (Fin n) : ℝ)) := fun s ↦ by
      congr 1; rw [empRisk_def, Fintype.card_fin, div_eq_inv_mul]
    simp_rw [hemp_eq]
    have hm := ProbabilityTheory.lintegral_exp_card_mul_binaryKL_pi_le (ι := Fin n) (ν := μ)
      (f := fun z ↦ ℓ z w) hℓw (ae_of_all _ fun z ↦ hℓ01 z w) hmean
    simpa only [Fintype.card_fin] using hm
  exact (lintegral_mono hpt).trans (by rw [lintegral_const, measure_univ, mul_one])

end Helpers

section RateDistortionBounds

/-- **Rate-distortion theoretic tail bound** (`\label{eq:RDBound}`, Section 4.1, ll. 335–346,
recovering Sefidgaran et al. [Theorem 10]): if `P.fst = μ^{⊗ n}` (`1 ≤ n`), `ℓ` is jointly
measurable and `σ`-sub-Gaussian (`0 < σ`), `0 < δ`, and `rdGenSup P μ ℓ δ ε < ⊤`, then with
`P`-probability at least `1 - δ`,
`gen(S, W) ≤ √(2 σ^2 (R(δ, ε) + log(1 / δ)) / n) + ε`. -/
theorem prob_genError_le_of_rdGenSup {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    (hPfst : P.fst = Measure.pi fun _ : Fin n ↦ μ)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {σ : ℝ≥0} (hσ : 0 < σ)
    (hsubG : ∀ w : W, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    {δ : ℝ} (hδ : 0 < δ) (ε : ℝ)
    (hfin : rdGenSup P μ ℓ δ ε < ⊤) :
    let Δ : ℝ := Real.sqrt
      (2 * (σ : ℝ) ^ 2 * ((rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ)) / n) + ε
    P {p : (Fin n → Z) × W | Δ < genError μ ℓ p.1 p.2} ≤ ENNReal.ofReal δ := by
  intro Δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := hσ
  let Δfn : (Fin n → Z) → W → ℝ := fun _ _ ↦ Δ
  have hf_meas := measurable_genError_uncurry (n := n) μ hℓ
  refine prob_le_of_cond_renyi_kl P (Δ := Δfn) hf_meas measurable_const hf_meas
    (δ := δ) (ε := ε) hδ fun ν hν ↦ ?_
  let νm : Measure ((Fin n → Z) × W) := (ν : Measure ((Fin n → Z) × W))
  have hν_g : νm ∈ gDeltaSet P δ := fDeltaSet_subset_gDeltaSet P δ _ _ hν
  have hrd_le : rdGen νm μ ℓ ε ≤ rdGenSup P μ ℓ δ ε := rdGen_le_rdGenSup hν_g
  have hrd_lt : rdGen νm μ ℓ ε < ⊤ := hrd_le.trans_lt hfin
  have hkl_fst : klDiv νm.fst P.fst ≠ ⊤ := klDiv_ne_top_of_mem_gDeltaSet (fst_mem_gDeltaSet hν_g)
  have hsub_eq : Δ - ε = Real.sqrt
      (2 * (σ : ℝ) ^ 2 * ((rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ)) / n) := by
    dsimp [Δ]; ring
  have hrad_nonneg : 0 ≤ 2 * (σ : ℝ) ^ 2 *
      ((rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ)) / n := by
    have hlog_ge : 0 ≤ (rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ) := by
      linarith [toReal_klDiv_le_of_mem_gDeltaSet hν_g, ENNReal.toReal_nonneg (a := klDiv νm P),
        ENNReal.toReal_nonneg (a := rdGenSup P μ ℓ δ ε)]
    positivity
  have hfeasible_of_mi : ∀ (p : Kernel (Fin n → Z) W) [IsMarkovKernel p],
      Integrable (fun z : ((Fin n → Z) × W) × W ↦ genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2)
        (νm ⊗ₘ p.comap Prod.fst measurable_fst) →
      ∫ z : ((Fin n → Z) × W) × W, genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2
        ∂(νm ⊗ₘ p.comap Prod.fst measurable_fst) ≤ ε →
      mutualInfo (νm.fst ⊗ₘ p) < ⊤ → p ∈ tailDistortionSet νm Δfn (genError μ ℓ) ε := by
    intro p _ hp_int hp_le hmi_lt
    have hg_int :=
      integrable_genError_compProd_of_mutualInfo_ne_top hn P hPfst hℓ hsubG hkl_fst hmi_lt.ne
    let μ3 : Measure (((Fin n → Z) × W) × W) := νm ⊗ₘ p.comap Prod.fst measurable_fst
    obtain ⟨hg_int3, _⟩ :=
      integrable_and_integral_compProd_proj13 (map_compProd_comap_fst_proj' νm p) hg_int
    have hf_int3 : Integrable (fun z : ((Fin n → Z) × W) × W ↦ genError μ ℓ z.1.1 z.1.2) μ3 :=
      (hp_int.add hg_int3).congr (ae_of_all _ fun z ↦ sub_add_cancel _ _)
    have hfst3 : μ3.map Prod.fst = νm := Measure.fst_compProd νm _
    have hf_int_fst : Integrable (Function.uncurry (genError (n := n) μ ℓ) ∘ Prod.fst) μ3 := hf_int3
    have hf_int_ν : Integrable (Function.uncurry (genError (n := n) μ ℓ)) νm := by
      rw [← hfst3]
      exact (integrable_map_measure hf_meas.aestronglyMeasurable
        measurable_fst.aemeasurable).mpr hf_int_fst
    obtain ⟨_, hf_eq3⟩ := integrable_and_integral_compProd_fst hfst3 hf_int_ν
    have hf_int_ν' : Integrable (fun z : (Fin n → Z) × W ↦ genError μ ℓ z.1 z.2) νm := hf_int_ν
    have hΔ_le_f : Δ ≤ ∫ z : (Fin n → Z) × W, genError μ ℓ z.1 z.2 ∂νm := by
      simpa [Δfn, integral_const, probReal_univ] using
        integral_mono_ae (integrable_const Δ) hf_int_ν'
          ((mem_fDeltaSet_iff.1 hν).2.2.mono fun _ h ↦ h.le)
    refine mem_tailDistortionSet_iff.mpr
      ⟨inferInstance, (integrable_const Δ).sub hg_int3, integrable_const Δ, hg_int, ?_⟩
    rw [integral_sub (integrable_const Δ) hg_int3, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    rw [integral_sub hf_int3 hg_int3, hf_eq3] at hp_le
    linarith
  have hterm_bound : ∀ (p : Kernel (Fin n → Z) W) [IsMarkovKernel p] (lam : ℝ),
      0 < lam → mutualInfo (νm.fst ⊗ₘ p) < ⊤ →
      let q : Kernel (Fin n → Z) W := Kernel.const (Fin n → Z) (νm.fst ⊗ₘ p).snd
      frakTEReal 1 P.fst νm.fst p q (fun s wh ↦ lam * genError μ ℓ s wh) -
        ((klDiv νm (νm.fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
        ((lam * (∫ z : (Fin n → Z) × W, Δfn z.1 z.2 ∂νm - ε) : ℝ) : EReal) ≤
      (((mutualInfo (νm.fst ⊗ₘ p)).toReal + lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) -
        lam * (Δ - ε) : ℝ) : EReal) := by
    intro p _ lam hlam hmi_lt q
    have hdiv_eq : klDiv (νm.fst ⊗ₘ p) (νm.fst ⊗ₘ q) = mutualInfo (νm.fst ⊗ₘ p) := by
      have hprod : νm.fst ⊗ₘ q = νm.fst.prod (νm.fst ⊗ₘ p).snd := Measure.compProd_const
      rw [hprod, mutualInfo_def, Measure.fst_compProd]
    rw [frakTEReal_one P.fst νm.fst p q _, hdiv_eq,
      ite_eq_right_iff.mpr fun h ↦ (hmi_lt.ne h).elim,
      show ∫ z : (Fin n → Z) × W, Δfn z.1 z.2 ∂νm - ε = Δ - ε by
        simp [Δfn, integral_const, probReal_univ]]
    nth_rw 1 [← ENNReal.ofReal_toReal hmi_lt.ne]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hadd := add_le_add
      (le_refl (((mutualInfo (νm.fst ⊗ₘ p)).toReal : ℝ) : EReal))
      (lintegral_exp_genError_compProd_le hn hℓ hsubG P.fst hPfst (νm.fst ⊗ₘ p).snd lam)
    rw [← EReal.coe_add] at hadd
    refine (EReal.sub_le_sub
      ((EReal.sub_le_sub hadd le_rfl).trans (ereal_coe_sub_ennreal_le _ _)) le_rfl).trans ?_
    rw [← EReal.coe_sub]
  have hgoal_forall : ∀ η : ℝ, 0 < η →
      (⨅ (p : Kernel (Fin n → Z) W) (_ : p ∈ tailDistortionSet νm Δfn (genError μ ℓ) ε)
        (q : Kernel (Fin n → Z) W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        frakTEReal 1 P.fst νm.fst p q (fun s wh ↦ lam * genError μ ℓ s wh) -
          ((klDiv νm (νm.fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
          ((lam * (∫ z : (Fin n → Z) × W, Δfn z.1 z.2 ∂νm - ε) : ℝ) : EReal)) ≤
        ((Real.log δ + η : ℝ) : EReal) := by
    intro η hη
    rcases hrad_nonneg.eq_or_lt with hrad0 | hrad_pos
    · have hsum0 : (rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ) = 0 := by
        have h2 : 2 * (σ : ℝ) ^ 2 / n ≠ 0 := by positivity
        have hprod0 : (2 * (σ : ℝ) ^ 2 / n) *
            ((rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ)) = 0 := by
          linear_combination -hrad0
        exact (mul_eq_zero.mp hprod0).resolve_left h2
      have hlog_le : Real.log (1 / δ) ≤ 0 := by
        linarith [ENNReal.toReal_nonneg (a := rdGenSup P μ ℓ δ ε)]
      have hR0 : (rdGenSup P μ ℓ δ ε).toReal = 0 := by
        have hkl_nu : 0 ≤ (klDiv νm P).toReal := ENNReal.toReal_nonneg
        linarith [toReal_klDiv_le_of_mem_gDeltaSet hν_g]
      have hrd0 : (rdGen νm μ ℓ ε).toReal = 0 :=
        le_antisymm ((ENNReal.toReal_mono hfin.ne hrd_le).trans_eq hR0) ENNReal.toReal_nonneg
      have hlog_eq0 : Real.log (1 / δ) = 0 := by linarith
      have hδ1 : δ = 1 := by
        have hpos1 : 0 < 1 / δ := one_div_pos.mpr hδ
        have h1 : 1 / δ = 1 := ((Real.log_eq_zero.mp hlog_eq0).resolve_left hpos1.ne').resolve_right
          (by linarith)
        rwa [one_div, inv_eq_one] at h1
      subst hδ1; rw [Real.log_one, zero_add]
      have hrd_lt' : rdGen νm μ ℓ ε < ENNReal.ofReal (η / 2) := by
        rw [← ENNReal.ofReal_toReal hrd_lt.ne, hrd0, ENNReal.ofReal_zero]
        exact ENNReal.ofReal_pos.mpr (half_pos hη)
      rw [rdGen_def, rdDistortion_def] at hrd_lt'
      simp only [iInf_lt_iff] at hrd_lt'
      obtain ⟨p, hp_markov, hp_dist, hp_mi⟩ := hrd_lt'
      have hmi_lt : mutualInfo (νm.fst ⊗ₘ p) < ⊤ := hp_mi.trans ENNReal.ofReal_lt_top
      let lam : ℝ := Real.sqrt (η * n / (2 * (σ : ℝ) ^ 2))
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
      refine iInf_le_of_le p (iInf_le_of_le (hfeasible_of_mi p hp_dist.1 hp_dist.2 hmi_lt)
        (iInf_le_of_le (Kernel.const (Fin n → Z) (νm.fst ⊗ₘ p).snd) (iInf_le_of_le inferInstance
          (iInf_le_of_le lam (iInf_le_of_le hlam_pos ?_)))))
      refine (hterm_bound p lam hlam_pos hmi_lt).trans (EReal.coe_le_coe_iff.mpr ?_)
      have hmi_real : (mutualInfo (νm.fst ⊗ₘ p)).toReal ≤ η / 2 := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp_mi.le
        rwa [ENNReal.toReal_ofReal (half_pos hη).le] at h1
      have hlam_sq : lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) = η / 4 := by
        dsimp [lam]; rw [Real.sq_sqrt (by positivity)]
        have hσ2 : (σ : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hσ2, hn_pos.ne']; ring
      rw [show Δ - ε = 0 by rw [hsub_eq, ← hrad0, Real.sqrt_zero], mul_zero, sub_zero]
      linarith
    · have hsub_pos : 0 < Δ - ε := by rw [hsub_eq]; exact Real.sqrt_pos.mpr hrad_pos
      have hrd_lt' : rdGen νm μ ℓ ε < ENNReal.ofReal ((rdGenSup P μ ℓ δ ε).toReal + η) := by
        refine hrd_le.trans_lt ?_
        nth_rw 1 [← ENNReal.ofReal_toReal hfin.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (by linarith [ENNReal.toReal_nonneg (a := rdGenSup P μ ℓ δ ε)])).2 (by linarith)
      rw [rdGen_def, rdDistortion_def] at hrd_lt'
      simp only [iInf_lt_iff] at hrd_lt'
      obtain ⟨p, hp_markov, hp_dist, hp_mi⟩ := hrd_lt'
      have hmi_lt : mutualInfo (νm.fst ⊗ₘ p) < ⊤ := hp_mi.trans ENNReal.ofReal_lt_top
      let lam : ℝ := n * (Δ - ε) / (σ : ℝ) ^ 2
      have hlam_pos : 0 < lam := by positivity
      refine iInf_le_of_le p (iInf_le_of_le (hfeasible_of_mi p hp_dist.1 hp_dist.2 hmi_lt)
        (iInf_le_of_le (Kernel.const (Fin n → Z) (νm.fst ⊗ₘ p).snd) (iInf_le_of_le inferInstance
          (iInf_le_of_le lam (iInf_le_of_le hlam_pos ?_)))))
      refine (hterm_bound p lam hlam_pos hmi_lt).trans (EReal.coe_le_coe_iff.mpr ?_)
      have hmi_real : (mutualInfo (νm.fst ⊗ₘ p)).toReal ≤ (rdGenSup P μ ℓ δ ε).toReal + η := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp_mi.le
        rwa [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := rdGenSup P μ ℓ δ ε)])]
          at h1
      have hquad : lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) - lam * (Δ - ε) =
          -((rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ)) := by
        have hsq : (Δ - ε) ^ 2 =
            2 * (σ : ℝ) ^ 2 * ((rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ)) / n := by
          rw [hsub_eq, Real.sq_sqrt hrad_nonneg]
        have hσ2 : (σ : ℝ) ^ 2 ≠ 0 := by positivity
        dsimp [lam]
        calc (n * (Δ - ε) / (σ : ℝ) ^ 2) ^ 2 * (σ : ℝ) ^ 2 / (2 * n) -
              (n * (Δ - ε) / (σ : ℝ) ^ 2) * (Δ - ε)
            = -(n * (Δ - ε) ^ 2 / (2 * (σ : ℝ) ^ 2)) := by field_simp [hσ2, hn_pos.ne']; ring
          _ = -((rdGenSup P μ ℓ δ ε).toReal + Real.log (1 / δ)) := by
              rw [hsq]; field_simp [hσ2, hn_pos.ne']
      have hlog_inv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      linarith
  by_contra! hlt
  obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real hlt
  have hη : 0 < b - Real.log δ := by rw [EReal.coe_lt_coe_iff] at hb1; linarith
  have hle := hgoal_forall (b - Real.log δ) hη
  rw [add_sub_cancel] at hle
  exact hb2.not_ge hle

/-- **Fast-rate binary-KL generalization bound** (`main.tex`, ll. 348–349, via Seeger's
binary-KL choice, Maurer's binomial-KL bound, and Tolstikhin–Seldin's inverse binary-KL bound):
for `[0, 1]`-valued loss `ℓ`, with `P`-probability at least `1 - δ`,
`gen(S, W) ≤ √(L̂(S, W) C / n) + C / n`, where `C = 2 (sup I(S; W) + log(2 √n / δ))`. -/
theorem prob_genError_le_binaryKL {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    (hPfst : P.fst = Measure.pi fun _ : Fin n ↦ μ)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hfin : (⨆ (ν : Measure ((Fin n → Z) × W)) (_ : ν ∈ gDeltaSet P δ), mutualInfo ν) < ⊤) :
    let miSup : ℝ≥0∞ := ⨆ (ν : Measure ((Fin n → Z) × W)) (_ : ν ∈ gDeltaSet P δ), mutualInfo ν
    let C : ℝ := 2 * (miSup.toReal + Real.log (2 * Real.sqrt n / δ))
    P {p : (Fin n → Z) × W |
        Real.sqrt (empRisk ℓ p.1 p.2 * C / n) + C / n < genError μ ℓ p.1 p.2} ≤
      ENNReal.ofReal δ := by
  intro miSup C
  by_cases hδ1 : 1 ≤ δ
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr hδ1)
  push Not at hδ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hlog_pos : 0 < Real.log (2 * Real.sqrt n / δ) :=
    Real.log_pos ((one_lt_div hδ).mpr (by nlinarith))
  let B : ℝ := miSup.toReal + Real.log (2 * Real.sqrt n / δ)
  have hB_pos : 0 < B := by dsimp [B]; linarith [ENNReal.toReal_nonneg (a := miSup)]
  let pIcc : (Fin n → Z) → W → unitInterval := fun s w ↦
    Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (empRisk ℓ s w)
  let qIcc : W → unitInterval := fun w ↦
    Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (popRisk μ ℓ w)
  let f : (Fin n → Z) → W → ℝ := fun s w ↦
    if binaryKL (pIcc s w) (qIcc w) = ⊤ then B + 1
    else min ((n : ℝ) * (binaryKL (pIcc s w) (qIcc w)).toReal) (B + 1)
  have hpIcc_meas : Measurable (fun x : (Fin n → Z) × W ↦ pIcc x.1 x.2) :=
    (continuous_projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)).measurable.comp
      (measurable_empRisk_uncurry hℓ)
  have hqIcc_meas : Measurable (fun x : (Fin n → Z) × W ↦ qIcc x.2) :=
    (continuous_projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)).measurable.comp
      ((measurable_popRisk μ hℓ).comp measurable_snd)
  have hpq_meas : Measurable (fun x : (Fin n → Z) × W ↦ (pIcc x.1 x.2, qIcc x.2)) :=
    hpIcc_meas.prodMk hqIcc_meas
  have hbkl_meas : Measurable (fun x : (Fin n → Z) × W ↦ binaryKL (pIcc x.1 x.2) (qIcc x.2)) :=
    lowerSemicontinuous_binaryKL.measurable.comp hpq_meas
  have hf_meas : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_eq_fun hbkl_meas measurable_const) measurable_const
      ((measurable_const.mul hbkl_meas.ennreal_toReal).min measurable_const)
  have hsub_event :
      {p : (Fin n → Z) × W |
        Real.sqrt (empRisk ℓ p.1 p.2 * C / n) + C / n < genError μ ℓ p.1 p.2} ⊆
      {p : (Fin n → Z) × W | B < f p.1 p.2} := by
    rintro ⟨s, w⟩ hgt
    change Real.sqrt (empRisk ℓ s w * C / n) + C / n < genError μ ℓ s w at hgt
    change B < f s w
    have hemp_mem := empRisk_mem_Icc hn fun i ↦ hℓ01 (s i) w
    have hpop_mem := popRisk_mem_Icc (μ := μ)
      (show AEMeasurable (fun z ↦ ℓ z w) μ from
        (hℓ.comp (measurable_prodMk_right : Measurable fun z ↦ (z, w))).aemeasurable)
      (ae_of_all _ fun z ↦ hℓ01 z w)
    have hp_val : (pIcc s w : ℝ) = empRisk ℓ s w := by
      dsimp [pIcc]; rw [Set.coe_projIcc, min_eq_right hemp_mem.2, max_eq_right hemp_mem.1]
    have hq_val : (qIcc w : ℝ) = popRisk μ ℓ w := by
      dsimp [qIcc]; rw [Set.coe_projIcc, min_eq_right hpop_mem.2, max_eq_right hpop_mem.1]
    have hkl_gt : ENNReal.ofReal (B / n) < binaryKL (pIcc s w) (qIcc w) := by
      by_contra! hkl_le
      have htol := le_add_sqrt_add_two_mul_of_binaryKL_le (div_nonneg hB_pos.le hn_pos.le) hkl_le
      rw [hp_val, hq_val] at htol
      have h2b1 : 2 * empRisk ℓ s w * (B / n) = empRisk ℓ s w * C / n := by dsimp [C, B]; ring
      have h2b2 : 2 * (B / n) = C / n := by dsimp [C, B]; ring
      rw [h2b1, h2b2] at htol; rw [genError_def] at hgt; linarith
    dsimp [f]; split_ifs with htop
    · linarith
    · refine lt_min ?_ (by linarith)
      exact (div_lt_iff₀' hn_pos).1
        ((ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg hB_pos.le hn_pos.le) htop).1 hkl_gt)
  refine (measure_mono hsub_event).trans ?_
  refine prob_le_of_lossless_kl P hf_meas (Δ := fun _ _ ↦ B) measurable_const hδ fun ν hν ↦ ?_
  let νm : Measure ((Fin n → Z) × W) := (ν : Measure ((Fin n → Z) × W))
  have hν_g : νm ∈ gDeltaSet P δ := fDeltaSet_subset_gDeltaSet P δ _ _ hν
  let q : Kernel (Fin n → Z) W := Kernel.const (Fin n → Z) νm.snd
  have hf_int : Integrable (Function.uncurry f) νm :=
    Integrable.of_mem_Icc 0 (B + 1) hf_meas.aemeasurable
      (ae_of_all _ fun x ↦ by
        simp only [Function.uncurry]; dsimp only [f]; split_ifs
        · exact ⟨by linarith, le_rfl⟩
        · exact ⟨le_min (mul_nonneg hn_pos.le ENNReal.toReal_nonneg) (by linarith),
            min_le_right _ _⟩)
  refine iInf_le_of_le q (iInf_le_of_le inferInstance (iInf_le_of_le 1 (iInf_le_of_le one_pos
    (iInf_le_of_le hf_int (iInf_le_of_le (integrable_const B) ?_)))))
  have hdiv_eq : klDiv (νm.fst ⊗ₘ νm.condKernel) (νm.fst ⊗ₘ q) = mutualInfo νm := by
    have hprod : νm.fst ⊗ₘ q = νm.fst.prod νm.snd := Measure.compProd_const
    rw [νm.disintegrate νm.condKernel, hprod, mutualInfo_def]
  rw [frakTEReal_one P.fst νm.fst νm.condKernel q _, hdiv_eq]
  have hmi_le : mutualInfo νm ≤ miSup := le_iSup_of_le νm (le_iSup_of_le hν_g le_rfl)
  have hmi_ne_top : mutualInfo νm ≠ ⊤ := (hmi_le.trans_lt hfin).ne
  rw [ite_eq_right_iff.mpr fun h ↦ (hmi_ne_top h).elim]
  have hexp_le : ∫⁻ x : (Fin n → Z) × W,
      EReal.exp ((1 * f x.1 x.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q) ≤ ENNReal.ofReal (2 * Real.sqrt n) := by
    rw [show P.fst ⊗ₘ q = P.fst.prod νm.snd from Measure.compProd_const]
    refine (lintegral_mono fun x ↦ ?_).trans
      (lintegral_exp_card_mul_binaryKL_prod_le hn hℓ hℓ01 P.fst hPfst νm.snd)
    rw [one_mul, EReal.exp_coe]
    dsimp [f]; split_ifs with htop
    · rw [htop, EReal.coe_ennreal_top, EReal.mul_top_of_pos (by exact_mod_cast hn_pos),
        EReal.exp_top]
      exact le_top
    · conv_rhs =>
        rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
      rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]
      exact min_le_left _ _
  have hlog_le : ENNReal.log (∫⁻ x : (Fin n → Z) × W,
      EReal.exp ((1 * f x.1 x.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q)) ≤
      ((Real.log (2 * Real.sqrt n) : ℝ) : EReal) :=
    (ENNReal.log_monotone hexp_le).trans_eq (ENNReal.log_ofReal_of_pos (by positivity))
  have hB_int : 1 * ∫ z : (Fin n → Z) × W, B ∂νm = B := by simp [integral_const, probReal_univ]
  rw [hB_int, ← ENNReal.ofReal_toReal hmi_ne_top, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg]
  have hmi_real : (mutualInfo νm).toReal ≤ miSup.toReal := ENNReal.toReal_mono hfin.ne hmi_le
  have hlog_div : Real.log (2 * Real.sqrt n / δ) = Real.log (2 * Real.sqrt n) - Real.log δ :=
    Real.log_div (by positivity) hδ.ne'
  have hadd := add_le_add (EReal.coe_le_coe_iff.mpr hmi_real) hlog_le
  rw [← EReal.coe_add] at hadd
  refine (EReal.sub_le_sub
    ((EReal.sub_le_sub hadd le_rfl).trans (ereal_coe_sub_ennreal_le _ _)) le_rfl).trans ?_
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; dsimp [B]; linarith

/-- **Variance-proxy parameterized fast-rate binary-KL bound** (`main.tex`, ll. 348–349): for
`1 / 2 ≤ σ` (`1 ≤ 4 σ^2`), replacing `C` in `prob_genError_le_binaryKL` by `4 σ^2 C` preserves the
`1 - δ` high-probability bound. -/
theorem prob_genError_le_binaryKL_of_sigma {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    (hPfst : P.fst = Measure.pi fun _ : Fin n ↦ μ)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {σ : ℝ≥0} (hσ : (1 / 2 : ℝ) ≤ (σ : ℝ))
    {δ : ℝ} (hδ : 0 < δ)
    (hfin : (⨆ (ν : Measure ((Fin n → Z) × W)) (_ : ν ∈ gDeltaSet P δ), mutualInfo ν) < ⊤) :
    let miSup : ℝ≥0∞ := ⨆ (ν : Measure ((Fin n → Z) × W)) (_ : ν ∈ gDeltaSet P δ), mutualInfo ν
    let C : ℝ := 4 * (σ : ℝ) ^ 2 * (2 * (miSup.toReal + Real.log (2 * Real.sqrt n / δ)))
    P {p : (Fin n → Z) × W |
        Real.sqrt (empRisk ℓ p.1 p.2 * C / n) + C / n < genError μ ℓ p.1 p.2} ≤
      ENNReal.ofReal δ := by
  intro miSup Cσ
  by_cases hδ1 : 1 ≤ δ
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr hδ1)
  push Not at hδ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hlog_pos : 0 < Real.log (2 * Real.sqrt n / δ) :=
    Real.log_pos ((one_lt_div hδ).mpr (by nlinarith))
  let C₀ : ℝ := 2 * (miSup.toReal + Real.log (2 * Real.sqrt n / δ))
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; linarith [ENNReal.toReal_nonneg (a := miSup)]
  have hC_le : C₀ ≤ Cσ := by
    calc C₀ = 1 * C₀ := (one_mul C₀).symm
      _ ≤ (4 * (σ : ℝ) ^ 2) * C₀ := mul_le_mul_of_nonneg_right (by nlinarith) hC₀_nonneg
      _ = Cσ := rfl
  refine (measure_mono ?_).trans (prob_genError_le_binaryKL hn P hPfst hℓ hℓ01 hδ hfin)
  rintro ⟨s, w⟩ hgt
  change Real.sqrt (empRisk ℓ s w * Cσ / n) + Cσ / n < genError μ ℓ s w at hgt
  change Real.sqrt (empRisk ℓ s w * C₀ / n) + C₀ / n < genError μ ℓ s w
  have hemp_nonneg : 0 ≤ empRisk ℓ s w := (empRisk_mem_Icc hn fun i ↦ hℓ01 (s i) w).1
  have h1 : Real.sqrt (empRisk ℓ s w * C₀ / n) ≤ Real.sqrt (empRisk ℓ s w * Cσ / n) := by
    refine Real.sqrt_le_sqrt ?_; gcongr
  have h2 : C₀ / n ≤ Cσ / n := div_le_div_of_nonneg_right hC_le hn_pos.le
  linarith

/-- **Zero-empirical-risk $\mathcal{O}(1/n)$ specialization** (`main.tex`, l. 349): when
`L̂(S, W) = 0`, the fast-rate binary-KL bound simplifies to `gen(S, W) ≤ C / n`. -/
theorem prob_genError_le_binaryKL_of_empRisk_zero {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    (hPfst : P.fst = Measure.pi fun _ : Fin n ↦ μ)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hfin : (⨆ (ν : Measure ((Fin n → Z) × W)) (_ : ν ∈ gDeltaSet P δ), mutualInfo ν) < ⊤) :
    let miSup : ℝ≥0∞ := ⨆ (ν : Measure ((Fin n → Z) × W)) (_ : ν ∈ gDeltaSet P δ), mutualInfo ν
    let C : ℝ := 2 * (miSup.toReal + Real.log (2 * Real.sqrt n / δ))
    P {p : (Fin n → Z) × W | empRisk ℓ p.1 p.2 = 0 ∧ C / n < genError μ ℓ p.1 p.2} ≤
      ENNReal.ofReal δ := by
  intro miSup C
  refine (measure_mono ?_).trans (prob_genError_le_binaryKL hn P hPfst hℓ hℓ01 hδ hfin)
  rintro ⟨s, w⟩ ⟨hemp0, hgt⟩
  change C / n < genError μ ℓ s w at hgt
  change Real.sqrt (empRisk ℓ s w * C / n) + C / n < genError μ ℓ s w
  rw [hemp0, zero_mul, zero_div, Real.sqrt_zero, zero_add]; exact hgt

end RateDistortionBounds

section Witness

private lemma bool_mutualInfo_le_of_mem_gDeltaSet {S : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {P : Measure (S × Bool)} [IsProbabilityMeasure P]
    (hP : P = P.fst.prod uniformBoolMeasure)
    {Q : Measure (S × Bool)} (hQ : Q ∈ gDeltaSet P (1 / 2)) :
    mutualInfo Q ≤ ENNReal.ofReal (Real.log 2) := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_gDeltaSet hQ
  have hkl_ne : klDiv Q P ≠ ⊤ := klDiv_ne_top_of_mem_gDeltaSet hQ
  have hkl_le : klDiv Q P ≤ ENNReal.ofReal (Real.log 2) := by
    have h := (mem_gDeltaSet_iff.1 hQ).2
    rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, ← ENNReal.ofReal_toReal hkl_ne,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff] at h
    rw [← ENNReal.ofReal_toReal hkl_ne]; exact ENNReal.ofReal_le_ofReal h
  have hP_comp : P = P.fst ⊗ₘ Kernel.const S uniformBoolMeasure := by
    nth_rw 1 [hP]; rw [Measure.compProd_const]
  have hQ_comp : Q = Q.fst ⊗ₘ Q.condKernel := (Q.disintegrate Q.condKernel).symm
  have hkl1 : klDiv Q (Q.fst.prod uniformBoolMeasure) ≤ klDiv Q P := by
    have hchain : klDiv Q P = klDiv Q.fst P.fst + klDiv Q (Q.fst.prod uniformBoolMeasure) := by
      conv_lhs => rw [hQ_comp, hP_comp]
      rw [TauCeti.klDiv_compProd_eq_add_lintegral,
        ← TauCeti.klDiv_compProd_right (μ := Q.fst) (κ := Q.condKernel)
          (η := Kernel.const S uniformBoolMeasure),
        Measure.compProd_const, ← hQ_comp]
    rw [hchain]; exact le_add_of_nonneg_left zero_le
  have hswap : klDiv Q (Q.fst.prod uniformBoolMeasure) =
      klDiv Q.snd uniformBoolMeasure + mutualInfo Q := by
    have hprod_swap : (Q.fst.prod uniformBoolMeasure).map Prod.swap =
        uniformBoolMeasure.prod Q.fst := Measure.prod_swap
    have hprod_swap' : (uniformBoolMeasure.prod Q.fst).map Prod.swap =
        Q.fst.prod uniformBoolMeasure := Measure.prod_swap
    have hmap : klDiv Q (Q.fst.prod uniformBoolMeasure) =
        klDiv (Q.map Prod.swap) (uniformBoolMeasure.prod Q.fst) := by
      refine le_antisymm ?_ ?_
      · have h1 := klDiv_map_le (Q.map Prod.swap) (uniformBoolMeasure.prod Q.fst) measurable_swap
        rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id,
          hprod_swap'] at h1
      · have h2 := klDiv_map_le Q (Q.fst.prod uniformBoolMeasure) measurable_swap
        rwa [hprod_swap] at h2
    have hfst_swap : (Q.map Prod.swap).fst = Q.snd := Measure.fst_map_swap
    have hsnd_swap : (Q.map Prod.swap).snd = Q.fst := Measure.snd_map_swap
    have hswap_comp : Q.map Prod.swap = Q.snd ⊗ₘ (Q.map Prod.swap).condKernel := by
      rw [← hfst_swap]; exact ((Q.map Prod.swap).disintegrate _).symm
    have hprod_comp : uniformBoolMeasure.prod Q.fst =
        uniformBoolMeasure ⊗ₘ Kernel.const Bool Q.fst := Measure.compProd_const.symm
    rw [hmap]
    conv_lhs => rw [hswap_comp, hprod_comp]
    rw [TauCeti.klDiv_compProd_eq_add_lintegral,
      ← TauCeti.klDiv_compProd_right (μ := Q.snd) (κ := (Q.map Prod.swap).condKernel)
        (η := Kernel.const Bool Q.fst),
      Measure.compProd_const, ← hswap_comp, ← hfst_swap,
      ← hsnd_swap, ← mutualInfo_def, mutualInfo_swap]
  rw [hswap] at hkl1
  exact (le_add_of_nonneg_left zero_le).trans (hkl1.trans hkl_le)

/-- Explicit `[Nontrivial Bool]` non-vacuity witness exercising `prob_genError_le_of_rdGenSup`
and `prob_genError_le_binaryKL`. -/
theorem exists_nontrivial_applicationsRD_witness :
    Nontrivial Bool ∧
      (let ℓ : Bool → Bool → ℝ := fun z w ↦ if z = w then 0 else 1
       let μ : Measure Bool := uniformBoolMeasure
       let P : Measure ((Fin 1 → Bool) × Bool) :=
         (Measure.pi fun _ : Fin 1 ↦ μ).prod uniformBoolMeasure
       let Δ_rd : ℝ := Real.sqrt
         (2 * ((1 / 2 : ℝ≥0) : ℝ) ^ 2 * ((rdGenSup P μ ℓ (1 / 2) 0).toReal +
           Real.log (1 / (1 / 2))) / 1) + 0
       P {p : (Fin 1 → Bool) × Bool | Δ_rd < genError μ ℓ p.1 p.2} ≤
         ENNReal.ofReal (1 / 2)) ∧
      (let ℓ : Bool → Bool → ℝ := fun z w ↦ if z = w then 0 else 1
       let μ : Measure Bool := uniformBoolMeasure
       let P : Measure ((Fin 1 → Bool) × Bool) :=
         (Measure.pi fun _ : Fin 1 ↦ μ).prod uniformBoolMeasure
       let miSup : ℝ≥0∞ := ⨆ (ν : Measure ((Fin 1 → Bool) × Bool))
         (_ : ν ∈ gDeltaSet P (1 / 2)), mutualInfo ν
       let C : ℝ := 2 * (miSup.toReal + Real.log (2 * Real.sqrt 1 / (1 / 2)))
       P {p : (Fin 1 → Bool) × Bool |
           Real.sqrt (empRisk ℓ p.1 p.2 * C / 1) + C / 1 < genError μ ℓ p.1 p.2} ≤
         ENNReal.ofReal (1 / 2)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro ℓ μ P Δ_rd
    have hPfst : P.fst = Measure.pi fun _ : Fin 1 ↦ μ := Measure.fst_prod
    have hP_eq : P = P.fst.prod uniformBoolMeasure := by rw [hPfst]
    have hsubG : ∀ w : Bool, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w)
        ((1 / 2 : ℝ≥0) ^ 2) μ := fun w ↦ by
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun z ↦ ℓ z w) (a := 0) (b := 1)
        Measurable.of_discrete.aemeasurable
        (ae_of_all _ fun z ↦ by cases z <;> cases w <;> dsimp [ℓ] <;> norm_num)
      have hpar : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by ext; norm_num
      simpa only [popRisk_def, hpar] using h
    have hfin : rdGenSup P μ ℓ (1 / 2) 0 < ⊤ := by
      rw [rdGenSup_def, rdDistortionSup_def]
      have hle : (⨆ (Q : Measure ((Fin 1 → Bool) × Bool)) (_ : Q ∈ gDeltaSet P (1 / 2)),
          rdDistortion Q (fun s w wh ↦ genError μ ℓ s w - genError μ ℓ s wh) 0) ≤
          ENNReal.ofReal (Real.log 2) := by
        refine iSup₂_le fun Q hQ ↦ ?_
        have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_gDeltaSet hQ
        have hzero : ∫ z : ((Fin 1 → Bool) × Bool) × Bool,
            (genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2)
            ∂(Q ⊗ₘ Q.condKernel.comap Prod.fst measurable_fst) ≤ 0 := by
          obtain ⟨hint1, heq1⟩ :=
            integrable_and_integral_compProd_fst
              (Measure.fst_compProd Q (Q.condKernel.comap Prod.fst measurable_fst))
              Integrable.of_finite
          have h13 : (Q ⊗ₘ Q.condKernel.comap Prod.fst measurable_fst).map
              (fun z : ((Fin 1 → Bool) × Bool) × Bool ↦ (z.1.1, z.2)) = Q := by
            rw [map_compProd_comap_fst_proj' Q Q.condKernel, Q.disintegrate Q.condKernel]
          obtain ⟨hint2, heq2⟩ := integrable_and_integral_compProd_proj13 h13 Integrable.of_finite
          rw [integral_sub hint1 hint2, heq1, heq2, sub_self]
        have hrd := rdDistortion_le_mutualInfo
          (d := fun s w wh ↦ genError μ ℓ s w - genError μ ℓ s wh) (ε := 0)
          Q.condKernel Integrable.of_finite hzero
        rw [Q.disintegrate Q.condKernel] at hrd
        exact hrd.trans (bool_mutualInfo_le_of_mem_gDeltaSet hP_eq hQ)
      exact hle.trans_lt ENNReal.ofReal_lt_top
    dsimp only [Δ_rd]
    simpa only [Nat.cast_one] using prob_genError_le_of_rdGenSup le_rfl P hPfst
      Measurable.of_discrete (by norm_num) hsubG (by norm_num) 0 hfin
  · intro ℓ μ P miSup C
    have hPfst : P.fst = Measure.pi fun _ : Fin 1 ↦ μ := Measure.fst_prod
    have hP_eq : P = P.fst.prod uniformBoolMeasure := by rw [hPfst]
    have hfin : miSup < ⊤ := by
      dsimp only [miSup]
      refine (iSup_le fun ν ↦ iSup_le fun (hν : ν ∈ gDeltaSet P (1 / 2)) ↦
        bool_mutualInfo_le_of_mem_gDeltaSet hP_eq hν).trans_lt ENNReal.ofReal_lt_top
    dsimp only [miSup, C]
    simpa only [Nat.cast_one] using prob_genError_le_binaryKL (ℓ := ℓ) le_rfl P hPfst
      Measurable.of_discrete (fun z w ↦ by cases z <;> cases w <;> dsimp [ℓ] <;> norm_num)
      (by norm_num) hfin

end Witness

end Papers.arxiv_2303_05369
