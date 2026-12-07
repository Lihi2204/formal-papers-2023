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

public import Papers.arxiv_2305_10083.Predictive

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Separable Support Transfer and Two-Step Quadratic Urn Identity

This module establishes null-set preservation for exchangeable measure-valued Pólya urn sequences
(MVPS) in Sariev and Savov (`arXiv:2305.10083v4`), separable pullback support transfer of two-step
predictive symmetry from `Measure.pi`-almost every prefix to all prefixes in a measurable
$\nu$-conull set $G$, and the denominator-cleared master quadratic identity on bounded-mass
rectangles.

## Main declarations

- `Papers.arxiv_2305_10083.IsMVPS.ae_apply_eq_zero_of_measure_eq_zero`:
  null-set preservation $R_x(B) = 0$ for $\nu$-a.e. $x$ whenever $\nu(B) = 0$.
- `Papers.arxiv_2305_10083.IsMVPS.ae_normalizeKernel_apply_eq_zero_of_measure_eq_zero`:
  null-set preservation for `normalizeKernel R`.
- `Papers.arxiv_2305_10083.twoStepMeasure`:
  two-step ahead predictive measure at a finite prefix.
- `Papers.arxiv_2305_10083.exists_conull_twoStepMeasure_symm`:
  separable pullback support transfer yielding a measurable $\nu$-conull set $G$ on which
  `twoStepMeasure` is swap-invariant for every finite prefix.
- `Papers.arxiv_2305_10083.master_symm_eq`:
  denominator-cleared quadratic urn identity on bounded-mass rectangles.

## Source correspondence

- Section 4 (proof preliminaries to Theorem 3.2 and Theorem 3.7) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2305_10083

/-! ### 1. Null-Set Preservation and Two-Step Predictive Symmetry -/

section NullSetAndTwoStep

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

private lemma map_coord_eq_of_exchangeable_aux' {P : Measure Ω} {X : ℕ → Ω → 𝕏} {ν : Measure 𝕏}
    (hX : ∀ n, Measurable (X n)) (h0 : P.map (X 0) = ν)
    (hexch : TauCeti.Probability.Exchangeable P X) (n : ℕ) :
    P.map (X n) = ν := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 (Fin.last n)
  have hperm := (hexch.exchangeableAt (n + 1)).permute σ
  have h1 : (TauCeti.Probability.blockLaw P X (fun j : Fin (n + 1) ↦ (σ j).val)).map
      (fun xs : Fin (n + 1) → 𝕏 ↦ xs 0) = P.map (X n) := by
    rw [TauCeti.Probability.blockLaw_def,
      Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun j ↦ hX (σ j).val)]
    exact congrArg (fun f ↦ P.map f) (by ext ω; simp [σ])
  have h2 : (TauCeti.Probability.prefixLaw P X (n + 1)).map
      (fun xs : Fin (n + 1) → 𝕏 ↦ xs 0) = ν := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_map (measurable_pi_apply 0)
        (Measurable.of_eval fun j : Fin (n + 1) ↦ hX j.val)]
    exact h0
  rw [← h1, hperm, h2]

/-- For an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$,
if $B \subseteq \mathbb{X}$ is measurable and $\nu(B) = 0$, then $R_x(B) = 0$ for $\nu$-almost
every $x \in \mathbb{X}$. -/
theorem IsMVPS.ae_apply_eq_zero_of_measure_eq_zero [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    {B : Set 𝕏} (hB : MeasurableSet B) (hνB : ν B = 0) :
    ∀ᵐ x ∂ν, R x B = 0 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hpair := prefixLaw_two_prod_apply h MeasurableSet.univ hB
  have hpre : (fun ω ↦ (X 0 ω, X 1 ω)) ⁻¹' (Set.univ ×ˢ B) = X 1 ⁻¹' B := by
    ext ω; simp
  have hmap1 : P.map (fun ω ↦ (X 0 ω, X 1 ω)) (Set.univ ×ˢ B) = ν B := by
    rw [Measure.map_apply ((h.measurable_coord 0).prodMk (h.measurable_coord 1))
      (MeasurableSet.univ.prod hB), hpre, ← Measure.map_apply (h.measurable_coord 1) hB,
      map_coord_eq_of_exchangeable_aux' h.measurable_coord h.hasLaw_zero.map_eq hexch 1]
  rw [hmap1, hνB, setLIntegral_univ] at hpair
  have hm_pred : Measurable fun x : 𝕏 ↦ mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B :=
    (Kernel.measurable_coe (mvpsPredictiveKernel θ ν R 1) hB).comp
      (Measurable.of_eval fun _ ↦ measurable_id)
  have hae0 := (lintegral_eq_zero_iff hm_pred).mp hpair.symm
  filter_upwards [hae0] with x hx
  rw [Pi.zero_apply, mvpsPredictiveKernel_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
    measure_univ, mul_one, hνB, mul_zero, zero_add, mul_eq_zero] at hx
  rcases hx with hinv | hRB
  · have htop : ENNReal.ofReal θ + R x Set.univ ≠ ∞ :=
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        h.isReplacementKernel.measure_univ_lt_top x⟩).ne
    exact False.elim (ENNReal.inv_ne_zero.mpr htop hinv)
  · exact hRB

/-- For an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$,
if $B \subseteq \mathbb{X}$ is measurable and $\nu(B) = 0$, then `normalizeKernel R x B = 0` for
$\nu$-almost every $x \in \mathbb{X}$. -/
theorem IsMVPS.ae_normalizeKernel_apply_eq_zero_of_measure_eq_zero [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    {B : Set 𝕏} (hB : MeasurableSet B) (hνB : ν B = 0) :
    ∀ᵐ x ∂ν, normalizeKernel R x B = 0 := by
  filter_upwards [h.ae_apply_eq_zero_of_measure_eq_zero hexch hB hνB] with x hx
  simp [hx]

/-- One-step ahead transition kernel at fixed prefix `xs : Fin n → 𝕏` sending `u` to
`mvpsPredictiveKernel θ ν R (n + 1) (Fin.snoc xs u)`. -/
def nextStepKernel (θ : ℝ) (ν : Measure 𝕏) (R : Kernel 𝕏 𝕏) {n : ℕ}
    (xs : Fin n → 𝕏) : Kernel 𝕏 𝕏 :=
  (mvpsPredictiveKernel θ ν R (n + 1)).comap (fun u : 𝕏 ↦ Fin.snoc xs u)
    (by
      have hm : Measurable (fun u : 𝕏 ↦ prodSnocEquiv 𝕏 n (xs, u)) :=
        (prodSnocEquiv 𝕏 n).measurable.comp (measurable_const.prodMk measurable_id)
      simpa only [prodSnocEquiv_apply] using hm)

lemma nextStepKernel_apply (θ : ℝ) (ν : Measure 𝕏) (R : Kernel 𝕏 𝕏) {n : ℕ}
    (xs : Fin n → 𝕏) (u : 𝕏) :
    nextStepKernel θ ν R xs u = mvpsPredictiveKernel θ ν R (n + 1) (Fin.snoc xs u) := by
  rfl

lemma isMarkovKernel_nextStepKernel {θ : ℝ} (hθ : 0 < θ) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R) {n : ℕ}
    (xs : Fin n → 𝕏) :
    IsMarkovKernel (nextStepKernel θ ν R xs) := by
  have hmk : IsMarkovKernel (mvpsPredictiveKernel θ ν R (n + 1)) :=
    hR.isMarkovKernel_mvpsPredictiveKernel hθ ν (n + 1)
  exact ⟨fun u ↦ by
    rw [nextStepKernel_apply]
    exact hmk.isProbabilityMeasure (Fin.snoc xs u)⟩

/-- Two-step ahead predictive measure on $\mathbb{X} \times \mathbb{X}$ at prefix
`xs : Fin n → 𝕏`. -/
def twoStepMeasure (θ : ℝ) (ν : Measure 𝕏) (R : Kernel 𝕏 𝕏) {n : ℕ}
    (xs : Fin n → 𝕏) : Measure (𝕏 × 𝕏) :=
  mvpsPredictiveKernel θ ν R n xs ⊗ₘ nextStepKernel θ ν R xs

lemma isProbabilityMeasure_twoStepMeasure {θ : ℝ} (hθ : 0 < θ) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R) {n : ℕ}
    (xs : Fin n → 𝕏) :
    IsProbabilityMeasure (twoStepMeasure θ ν R xs) := by
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    hR.isMarkovKernel_mvpsPredictiveKernel hθ ν n
  have : IsMarkovKernel (nextStepKernel θ ν R xs) :=
    isMarkovKernel_nextStepKernel hθ ν hR xs
  rw [twoStepMeasure]
  infer_instance

/-- Two-step ahead rectangle probability at prefix `xs : Fin n → 𝕏`. -/
def twoStepProb (θ : ℝ) (ν : Measure 𝕏) (R : Kernel 𝕏 𝕏) (n : ℕ)
    (xs : Fin n → 𝕏) (A B : Set 𝕏) : ℝ :=
  ∫ u in A, (mvpsPredictiveKernel θ ν R (n + 1) (Fin.snoc xs u)).real B
    ∂(mvpsPredictiveKernel θ ν R n xs)

lemma twoStepMeasure_real_prod {θ : ℝ} (hθ : 0 < θ) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R) {n : ℕ}
    (xs : Fin n → 𝕏) {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (twoStepMeasure θ ν R xs).real (A ×ˢ B) = twoStepProb θ ν R n xs A B := by
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    hR.isMarkovKernel_mvpsPredictiveKernel hθ ν n
  have : IsMarkovKernel (nextStepKernel θ ν R xs) :=
    isMarkovKernel_nextStepKernel hθ ν hR xs
  rw [measureReal_def, twoStepMeasure, Measure.compProd_apply_prod hA hB]
  have hm : Measurable fun u : 𝕏 ↦ nextStepKernel θ ν R xs u B :=
    (nextStepKernel θ ν R xs).measurable_coe hB
  rw [← integral_toReal hm.aemeasurable.restrict
    (Eventually.of_forall fun u ↦ measure_lt_top _ _)]
  rfl

private lemma measurable_twoStepProb {θ : ℝ} (hθ : 0 < θ) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R) (n : ℕ)
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun xs : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs A B := by
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    hR.isMarkovKernel_mvpsPredictiveKernel hθ ν n
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R (n + 1)) :=
    hR.isMarkovKernel_mvpsPredictiveKernel hθ ν (n + 1)
  let η : Kernel ((Fin n → 𝕏) × 𝕏) 𝕏 :=
    (mvpsPredictiveKernel θ ν R (n + 1)).comap (prodSnocEquiv 𝕏 n)
      (prodSnocEquiv 𝕏 n).measurable
  let K₂ : Kernel (Fin n → 𝕏) (𝕏 × 𝕏) := mvpsPredictiveKernel θ ν R n ⊗ₖ η
  have h_eq : (fun xs : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs A B) =
      fun xs ↦ (K₂ xs (A ×ˢ B)).toReal := by
    ext xs
    have : IsMarkovKernel (nextStepKernel θ ν R xs) :=
      isMarkovKernel_nextStepKernel hθ ν hR xs
    dsimp only [K₂]
    rw [Kernel.compProd_apply_prod hA hB, ← twoStepMeasure_real_prod hθ ν hR xs hA hB,
      measureReal_def, twoStepMeasure, Measure.compProd_apply_prod hA hB]
    congr 1
    refine lintegral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [nextStepKernel_apply]
    simp [η, prodSnocEquiv_apply]
  rw [h_eq]
  exact (K₂.measurable_coe (hA.prod hB)).ennreal_toReal

private lemma setIntegral_twoStep_eq [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (n : ℕ) {T : Set (Fin n → 𝕏)} (hT : MeasurableSet T)
    {D1 D2 : Set 𝕏} (hD1 : MeasurableSet D1) (hD2 : MeasurableSet D2) :
    ∫ ω in prefixTuple X n ⁻¹' T,
      ((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (D1 ×ˢ D2)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ xs in T, twoStepProb θ ν R n xs D1 D2 ∂(P.map (prefixTuple X n)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν n
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R (n + 1)) :=
    h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν (n + 1)
  let SA : Set Ω := (prefixTuple X n ⁻¹' T) ∩ (X n ⁻¹' D1)
  have hSA_meas1 : MeasurableSet[prefixSigma X (n + 1)] SA := by
    have hS_le : MeasurableSet[prefixSigma X (n + 1)] (prefixTuple X n ⁻¹' T) :=
      prefixSigma_mono (X := X) (Nat.le_succ n) _ (by rw [prefixSigma_def]; exact ⟨T, hT, rfl⟩)
    have hD1_le : MeasurableSet[prefixSigma X (n + 1)] (X n ⁻¹' D1) := by
      rw [prefixSigma_def]
      refine ⟨(fun xs : Fin (n + 1) → 𝕏 ↦ xs (Fin.last n)) ⁻¹' D1,
        (measurable_pi_apply (Fin.last n)) hD1, ?_⟩
      ext ω; simp [prefixTuple_apply]
    exact @MeasurableSet.inter Ω (prefixSigma X (n + 1)) _ _ hS_le hD1_le
  have hle_m : prefixSigma X (n + 1) ≤ _ := prefixSigma_le h.measurable_coord (n + 1)
  have hcond_n1 : ∫ ω in prefixTuple X n ⁻¹' T,
      ((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (D1 ×ˢ D2)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ ω in SA, (mvpsPredictiveKernel θ ν R (n + 1) (prefixTuple X (n + 1) ω)).real D2 ∂P := by
    have hpre_eq : ((prefixTuple X n ⁻¹' T) ∩
        ((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (D1 ×ˢ D2))) = SA ∩ (X (n + 1) ⁻¹' D2) := by
      ext ω; simp [SA, and_assoc]
    rw [← integral_indicator ((h.measurable_prefixTuple n) hT),
      Set.indicator_indicator, hpre_eq, ← Set.indicator_indicator,
      integral_indicator (hle_m _ hSA_meas1),
      ← setIntegral_condExp hle_m
        (Integrable.indicator (integrable_const 1) ((h.measurable_coord (n + 1)) hD2))
        hSA_meas1]
    exact setIntegral_congr_ae (hle_m _ hSA_meas1)
      ((h.condExp_eq (Nat.succ_pos n) hD2).mono fun ω hω _ ↦ hω)
  rw [hcond_n1]
  let g_pair : (Fin n → 𝕏) × 𝕏 → ℝ := fun p ↦
    (mvpsPredictiveKernel θ ν R (n + 1) (Fin.snoc p.1 p.2)).real D2
  have hm_g : Measurable g_pair := by
    have hmeas_snoc :
        Measurable (fun p : (Fin n → 𝕏) × 𝕏 ↦ Fin.snoc (α := fun _ ↦ 𝕏) p.1 p.2) := by
      have h_eq : (fun p : (Fin n → 𝕏) × 𝕏 ↦ Fin.snoc (α := fun _ ↦ 𝕏) p.1 p.2) =
          ⇑(prodSnocEquiv 𝕏 n) :=
        funext fun p ↦ (prodSnocEquiv_apply n p).symm
      rw [h_eq]
      exact (prodSnocEquiv 𝕏 n).measurable
    exact ((mvpsPredictiveKernel θ ν R (n + 1)).measurable_coe hD2).ennreal_toReal.comp
      hmeas_snoc
  have hpref_snoc : ∀ ω, prefixTuple X (n + 1) ω = Fin.snoc (prefixTuple X n ω) (X n ω) := by
    intro ω
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [prefixTuple_apply, Fin.val_castSucc]
  have hSA_pre : SA = (fun ω ↦ (prefixTuple X n ω, X n ω)) ⁻¹' (T ×ˢ D1) := rfl
  have h_eq_g : ∫ ω in SA,
      (mvpsPredictiveKernel θ ν R (n + 1) (prefixTuple X (n + 1) ω)).real D2 ∂P =
      ∫ ω in SA, g_pair (prefixTuple X n ω, X n ω) ∂P := by
    refine setIntegral_congr_ae (hle_m _ hSA_meas1) (Eventually.of_forall fun ω _ ↦ ?_)
    dsimp only [g_pair]
    rw [← hpref_snoc ω]
  rw [h_eq_g, hSA_pre,
    ← setIntegral_map (hT.prod hD1) hm_g.aestronglyMeasurable
      ((h.measurable_prefixTuple n).prodMk (h.measurable_coord n)).aemeasurable,
    (h.hasCondDistrib n).map_eq]
  have hg_int : IntegrableOn g_pair (T ×ˢ D1)
      (P.map (prefixTuple X n) ⊗ₘ mvpsPredictiveKernel θ ν R n) :=
    (Integrable.of_mem_Icc 0 1 hm_g.aemeasurable
      (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)).integrableOn
  rw [Measure.setIntegral_compProd hT hD1 hg_int]
  rfl

private lemma ae_pi_twoStepProb_symm [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) (n : ℕ)
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∀ᵐ xs ∂Measure.pi (fun _ : Fin n ↦ ν),
      twoStepProb θ ν R n xs A B = twoStepProb θ ν R n xs B A := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : Nonempty 𝕏 := h.nonempty_state
  have h_pref_ae : ∀ᵐ xs ∂TauCeti.Probability.prefixLaw P X n,
      twoStepProb θ ν R n xs A B = twoStepProb θ ν R n xs B A := by
    rw [← map_prefixTuple_eq_prefixLaw]
    have hmAB := measurable_twoStepProb h.theta_pos ν h.isReplacementKernel n hA hB
    have hmBA := measurable_twoStepProb h.theta_pos ν h.isReplacementKernel n hB hA
    have hintAB : Integrable (fun xs ↦ twoStepProb θ ν R n xs A B) (P.map (prefixTuple X n)) :=
      Integrable.of_mem_Icc 0 1 hmAB.aemeasurable (Eventually.of_forall fun xs ↦ by
        have := isProbabilityMeasure_twoStepMeasure h.theta_pos ν h.isReplacementKernel xs
        rw [← twoStepMeasure_real_prod h.theta_pos ν h.isReplacementKernel xs hA hB]
        exact ⟨measureReal_nonneg, measureReal_le_one⟩)
    have hintBA : Integrable (fun xs ↦ twoStepProb θ ν R n xs B A) (P.map (prefixTuple X n)) :=
      Integrable.of_mem_Icc 0 1 hmBA.aemeasurable (Eventually.of_forall fun xs ↦ by
        have := isProbabilityMeasure_twoStepMeasure h.theta_pos ν h.isReplacementKernel xs
        rw [← twoStepMeasure_real_prod h.theta_pos ν h.isReplacementKernel xs hB hA]
        exact ⟨measureReal_nonneg, measureReal_le_one⟩)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hintAB.integrableOn) (fun _ _ _ ↦ hintBA.integrableOn) fun T hT _ ↦ ?_
    rw [← setIntegral_twoStep_eq h n hT hA hB, ← setIntegral_twoStep_eq h n hT hB hA]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hpair := ((exchangeable_iff_predictive_characterization h.measurable_coord).mp hexch).1
      by_cases hmem : (Fin.elim0 : Fin 0 → 𝕏) ∈ T
      · have hpreT : prefixTuple X 0 ⁻¹' T = Set.univ := by
          ext ω; simp [Subsingleton.elim (prefixTuple X 0 ω) Fin.elim0, hmem]
        have hswap_pre : (fun ω ↦ (X 0 ω, X 1 ω)) ⁻¹' (B ×ˢ A) =
            (fun ω ↦ (X 1 ω, X 0 ω)) ⁻¹' (A ×ˢ B) := by
          ext ω; simp [and_comm]
        rw [hpreT, setIntegral_univ, setIntegral_univ,
          integral_indicator (((h.measurable_coord 0).prodMk (h.measurable_coord 1))
            (hA.prod hB)),
          integral_indicator (((h.measurable_coord 0).prodMk (h.measurable_coord 1))
            (hB.prod hA)),
          setIntegral_const, setIntegral_const]
        simp only [smul_eq_mul, mul_one, measureReal_def]
        rw [← Measure.map_apply ((h.measurable_coord 0).prodMk (h.measurable_coord 1))
          (hA.prod hB), hpair,
          Measure.map_apply ((h.measurable_coord 1).prodMk (h.measurable_coord 0)) (hA.prod hB),
          hswap_pre]
      · have hpreT : prefixTuple X 0 ⁻¹' T = ∅ := by
          ext ω; simp [Subsingleton.elim (prefixTuple X 0 ω) Fin.elim0, hmem]
        simp [hpreT]
    · have htwo :=
        ((exchangeable_iff_predictive_characterization h.measurable_coord).mp hexch).2.1
          n hn A B hA hB
      have hle_n : prefixSigma X n ≤ _ := prefixSigma_le h.measurable_coord n
      have hTm : MeasurableSet[prefixSigma X n] (prefixTuple X n ⁻¹' T) := by
        rw [prefixSigma_def]; exact ⟨T, hT, rfl⟩
      have hf1 : Integrable
          (((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ))) P :=
        Integrable.indicator (integrable_const 1)
          (((h.measurable_coord n).prodMk (h.measurable_coord (n + 1))) (hA.prod hB))
      have hf2 : Integrable
          (((fun ω ↦ (X (n + 1) ω, X n ω)) ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ))) P :=
        Integrable.indicator (integrable_const 1)
          (((h.measurable_coord (n + 1)).prodMk (h.measurable_coord n)) (hA.prod hB))
      have hswap_pre : (fun ω ↦ (X (n + 1) ω, X n ω)) ⁻¹' (A ×ˢ B) =
          (fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (B ×ˢ A) := by
        ext ω; simp [and_comm]
      rw [← hswap_pre, ← setIntegral_condExp hle_n hf1 hTm,
        ← setIntegral_condExp hle_n hf2 hTm]
      exact setIntegral_congr_ae (hle_n _ hTm) (htwo.mono fun ω hω _ ↦ hω)
  exact h.pi_absolutelyContinuous_prefixLaw n h_pref_ae

end NullSetAndTwoStep

/-! ### 2. Separable Pullback Support Transfer and Master Quadratic Identity -/

section SeparableSupportAndMasterIdentity

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

private abbrev supportEmbedSpace : Type := (Fin 3 ⊕ (Fin 4 × ℚ)) → ℝ

private def supportEmbedMap (θ : ℝ) (R : Kernel 𝕏 𝕏) (A B : Set 𝕏) (x : 𝕏) :
    supportEmbedSpace
  | Sum.inl 0 => (R x).real Set.univ
  | Sum.inl 1 => (R x).real A
  | Sum.inl 2 => (R x).real B
  | Sum.inr (0, q) => ∫ u in A, (max θ q + (R u).real Set.univ)⁻¹ ∂(R x)
  | Sum.inr (1, q) => ∫ u in B, (max θ q + (R u).real Set.univ)⁻¹ ∂(R x)
  | Sum.inr (2, q) => ∫ u in A, (R u).real B / (max θ q + (R u).real Set.univ) ∂(R x)
  | Sum.inr (3, q) => ∫ u in B, (R u).real A / (max θ q + (R u).real Set.univ) ∂(R x)

lemma measurable_setIntegral_replacement {R : Kernel 𝕏 𝕏}
    (hR : IsReplacementKernel R) {D : Set 𝕏} (hD : MeasurableSet D)
    {g : 𝕏 → ℝ} (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) :
    Measurable fun x : 𝕏 ↦ ∫ u in D, g u ∂(R x) := by
  have : IsSFiniteKernel R := hR.isSFiniteKernel
  have h_eq : (fun x : 𝕏 ↦ ∫ u in D, g u ∂(R x)) =
      fun x ↦ (∫⁻ u, ENNReal.ofReal (D.indicator g u) ∂(R x)).toReal := by
    ext x
    have := hR.isFiniteMeasure x
    rw [← integral_indicator hD, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun u ↦ Set.indicator_nonneg (fun _ _ ↦ hg0 _) u)
      (hg.indicator hD).aestronglyMeasurable]
  rw [h_eq]
  have hm_prod : Measurable fun p : 𝕏 × 𝕏 ↦ ENNReal.ofReal (D.indicator g p.2) :=
    (ENNReal.measurable_ofReal.comp (hg.indicator hD)).comp measurable_snd
  exact (hm_prod.lintegral_kernel_prod_right).ennreal_toReal

private lemma measurable_supportEmbedMap {θ : ℝ} (hθ : 0 < θ) {R : Kernel 𝕏 𝕏}
    (hR : IsReplacementKernel R) {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable (supportEmbedMap θ R A B) := by
  have hf : Measurable fun u : 𝕏 ↦ (R u).real Set.univ :=
    (R.measurable_coe .univ).ennreal_toReal
  have hRA : Measurable fun u : 𝕏 ↦ (R u).real A := (R.measurable_coe hA).ennreal_toReal
  have hRB : Measurable fun u : 𝕏 ↦ (R u).real B := (R.measurable_coe hB).ennreal_toReal
  refine Measurable.of_eval fun idx ↦ ?_
  rcases idx with i | ⟨j, q⟩
  · fin_cases i
    · exact hf
    · exact hRA
    · exact hRB
  · have hmax_pos : 0 < max θ q := lt_of_lt_of_le hθ (le_max_left _ _)
    have hden_pos : ∀ u, 0 < max θ q + (R u).real Set.univ := fun u ↦ by
      have := hR.measureReal_univ_pos u; linarith
    fin_cases j
    · exact measurable_setIntegral_replacement hR hA (measurable_const.add hf).inv
        (fun u ↦ inv_nonneg.mpr (hden_pos u).le)
    · exact measurable_setIntegral_replacement hR hB (measurable_const.add hf).inv
        (fun u ↦ inv_nonneg.mpr (hden_pos u).le)
    · exact measurable_setIntegral_replacement hR hA (hRB.div (measurable_const.add hf))
        (fun u ↦ div_nonneg measureReal_nonneg (hden_pos u).le)
    · exact measurable_setIntegral_replacement hR hB (hRA.div (measurable_const.add hf))
        (fun u ↦ div_nonneg measureReal_nonneg (hden_pos u).le)

private lemma integrable_inv_urn {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {s : ℝ} (hs : 0 < s) (μ : Measure 𝕏) [IsFiniteMeasure μ] :
    Integrable (fun u : 𝕏 ↦ (s + (R u).real Set.univ)⁻¹) μ := by
  have hf : Measurable fun u : 𝕏 ↦ (R u).real Set.univ :=
    (R.measurable_coe .univ).ennreal_toReal
  refine Integrable.of_mem_Icc 0 s⁻¹ (measurable_const.add hf).inv.aemeasurable
    (Eventually.of_forall fun u ↦ ?_)
  have hfu := hR.measureReal_univ_pos u
  exact ⟨inv_nonneg.mpr (by positivity), inv_anti₀ hs (by linarith)⟩

private lemma integrable_div_urn {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {B : Set 𝕏} (hB : MeasurableSet B) {s : ℝ} (hs : 0 < s) (μ : Measure 𝕏)
    [IsFiniteMeasure μ] :
    Integrable (fun u : 𝕏 ↦ (R u).real B / (s + (R u).real Set.univ)) μ := by
  have hf : Measurable fun u : 𝕏 ↦ (R u).real Set.univ :=
    (R.measurable_coe .univ).ennreal_toReal
  have hRB : Measurable fun u : 𝕏 ↦ (R u).real B := (R.measurable_coe hB).ennreal_toReal
  refine Integrable.of_mem_Icc 0 1 (hRB.div (measurable_const.add hf)).aemeasurable
    (Eventually.of_forall fun u ↦ ?_)
  have := hR.isFiniteMeasure u
  have hfu := hR.measureReal_univ_pos u
  have hle : (R u).real B ≤ (R u).real Set.univ := measureReal_mono (Set.subset_univ B)
  exact ⟨div_nonneg measureReal_nonneg (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

private lemma twoStepProb_eq_expanded {θ : ℝ} (hθ : 0 < θ) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {n : ℕ} (xs : Fin n → 𝕏) {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let S := θ + ∑ i : Fin n, (R (xs i)).real Set.univ
    twoStepProb θ ν R n xs A B =
      ((θ * ν.real B + ∑ j : Fin n, (R (xs j)).real B) *
          (θ * ∫ u in A, (S + (R u).real Set.univ)⁻¹ ∂ν +
            ∑ i : Fin n, ∫ u in A, (S + (R u).real Set.univ)⁻¹ ∂(R (xs i))) +
        (θ * ∫ u in A, (R u).real B / (S + (R u).real Set.univ) ∂ν +
          ∑ i : Fin n, ∫ u in A, (R u).real B / (S + (R u).real Set.univ) ∂(R (xs i)))) / S := by
  intro S
  have hS_ge : θ ≤ S := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ (hR.measureReal_univ_pos (xs i)).le)
  have hS_pos : 0 < S := lt_of_lt_of_le hθ hS_ge
  let MB : ℝ := θ * ν.real B + ∑ j : Fin n, (R (xs j)).real B
  have hsnoc_eq : ∀ u : 𝕏,
      (mvpsPredictiveKernel θ ν R (n + 1) (Fin.snoc xs u)).real B =
        MB * (S + (R u).real Set.univ)⁻¹ + (R u).real B / (S + (R u).real Set.univ) := by
    intro u
    rw [mvpsPredictiveKernel_real_apply hθ ν hR.isFiniteMeasure (n + 1) (Fin.snoc xs u) B,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hden_eq : θ + ((∑ i : Fin n, (R (xs i)).real Set.univ) + (R u).real Set.univ) =
        S + (R u).real Set.univ := by dsimp [S]; ring
    have hnum_eq : θ * ν.real B + ((∑ i : Fin n, (R (xs i)).real B) + (R u).real B) =
        MB + (R u).real B := by dsimp [MB]; ring
    rw [hden_eq, hnum_eq, add_div, div_eq_mul_inv]
  have hpred_measure : mvpsPredictiveKernel θ ν R n xs =
      ENNReal.ofReal S⁻¹ • (ENNReal.ofReal θ • ν + ∑ i : Fin n, R (xs i)) := by
    rw [mvpsPredictiveKernel_apply_measure, mvpsUrnMeasure_def]
    have huniv : mvpsUrnMeasure θ ν R xs Set.univ = ENNReal.ofReal S := by
      rw [← ENNReal.ofReal_toReal
        (mvpsUrnMeasure_univ_ne_top θ ν hR.isFiniteMeasure xs),
        ← measureReal_def, mvpsUrnMeasure_real_univ hθ.le ν hR.isFiniteMeasure xs]
    rw [← mvpsUrnMeasure_def, huniv, ENNReal.ofReal_inv_of_pos hS_pos]
  let g : 𝕏 → ℝ := fun u ↦
    MB * (S + (R u).real Set.univ)⁻¹ + (R u).real B / (S + (R u).real Set.univ)
  have hg_int : ∀ (μ : Measure 𝕏) [IsFiniteMeasure μ], IntegrableOn g A μ := fun μ _ ↦
    (((integrable_inv_urn hR hS_pos μ).const_mul MB).add
      (integrable_div_urn hR hB hS_pos μ)).integrableOn
  have hfin_i : ∀ i : Fin n, IsFiniteMeasure (R (xs i)) := fun i ↦ hR.isFiniteMeasure (xs i)
  have hrestrict_sum : (∑ i : Fin n, R (xs i)).restrict A =
      ∑ i : Fin n, (R (xs i)).restrict A := by
    ext E hE; simp [Measure.restrict_apply hE]
  have hint_sum : IntegrableOn g A (∑ i : Fin n, R (xs i)) := by
    rw [IntegrableOn, hrestrict_sum]
    exact integrable_finsetSum_measure.mpr fun i _ ↦ hg_int (R (xs i))
  rw [twoStepProb, setIntegral_congr_ae hA (Eventually.of_forall fun u _ ↦ hsnoc_eq u),
    hpred_measure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hS_pos.le), Measure.restrict_add,
    Measure.restrict_smul,
    integral_add_measure ((hg_int ν).smul_measure ENNReal.ofReal_lt_top.ne) hint_sum,
    integral_smul_measure, ENNReal.toReal_ofReal hθ.le, hrestrict_sum,
    integral_finsetSum_measure fun i _ ↦ hg_int (R (xs i))]
  have hterm : ∀ (μ : Measure 𝕏) [IsFiniteMeasure μ],
      ∫ u in A, g u ∂μ =
        MB * (∫ u in A, (S + (R u).real Set.univ)⁻¹ ∂μ) +
          ∫ u in A, (R u).real B / (S + (R u).real Set.univ) ∂μ := fun μ _ ↦ by
    dsimp only [g]
    rw [integral_add (((integrable_inv_urn hR hS_pos μ).const_mul MB).integrableOn)
      (integrable_div_urn hR hB hS_pos μ).integrableOn, integral_const_mul]
  rw [hterm ν]
  have hsum_split : (∑ i : Fin n, ∫ u in A, g u ∂(R (xs i))) =
      MB * (∑ i : Fin n, ∫ u in A, (S + (R u).real Set.univ)⁻¹ ∂(R (xs i))) +
        ∑ i : Fin n, ∫ u in A, (R u).real B / (S + (R u).real Set.univ) ∂(R (xs i)) := by
    calc (∑ i : Fin n, ∫ u in A, g u ∂(R (xs i))) =
        ∑ i : Fin n, (MB * (∫ u in A, (S + (R u).real Set.univ)⁻¹ ∂(R (xs i))) +
          ∫ u in A, (R u).real B / (S + (R u).real Set.univ) ∂(R (xs i))) :=
        Finset.sum_congr rfl fun i _ ↦ hterm (R (xs i))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change S⁻¹ • (θ • (MB * ∫ u in A, (S + (R u).real Set.univ)⁻¹ ∂ν +
      ∫ u in A, (R u).real B / (S + (R u).real Set.univ) ∂ν) +
    ∑ i : Fin n, ∫ u in A, g u ∂(R (xs i))) = _
  rw [hsum_split]
  simp only [smul_eq_mul, div_eq_inv_mul]
  dsimp only [MB]
  ring

private lemma abs_setIntegral_inv_sub_le {θ s₁ s₂ : ℝ} (hθ : 0 < θ) (hs₁ : θ ≤ s₁)
    (hs₂ : θ ≤ s₂) {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R) (D : Set 𝕏)
    (μ : Measure 𝕏) [IsFiniteMeasure μ] :
    |(∫ u in D, (s₁ + (R u).real Set.univ)⁻¹ ∂μ) -
        ∫ u in D, (s₂ + (R u).real Set.univ)⁻¹ ∂μ| ≤
      (|s₁ - s₂| / θ ^ 2) * μ.real Set.univ := by
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hθ hs₁
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le hθ hs₂
  rw [← integral_sub (integrable_inv_urn hR hs₁_pos μ).integrableOn
    (integrable_inv_urn hR hs₂_pos μ).integrableOn]
  calc |∫ u in D, ((s₁ + (R u).real Set.univ)⁻¹ - (s₂ + (R u).real Set.univ)⁻¹) ∂μ|
      ≤ ∫ u in D, |(s₁ + (R u).real Set.univ)⁻¹ - (s₂ + (R u).real Set.univ)⁻¹| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in D, (|s₁ - s₂| / θ ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _).integrableOn (Eventually.of_forall fun u ↦ ?_)
        have hfu := hR.measureReal_univ_pos u
        have hd1 : 0 < s₁ + (R u).real Set.univ := by linarith
        have hd2 : 0 < s₂ + (R u).real Set.univ := by linarith
        have hθ2 : θ ^ 2 ≤ (s₁ + (R u).real Set.univ) * (s₂ + (R u).real Set.univ) := by
          nlinarith
        dsimp only
        rw [inv_sub_inv hd1.ne' hd2.ne', abs_div, abs_of_pos (mul_pos hd1 hd2),
          show s₂ + (R u).real Set.univ - (s₁ + (R u).real Set.univ) = -(s₁ - s₂) by ring,
          abs_neg]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hθ2
    _ = (|s₁ - s₂| / θ ^ 2) * μ.real D := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (|s₁ - s₂| / θ ^ 2) * μ.real Set.univ :=
        mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ D)) (by positivity)

private lemma abs_setIntegral_div_sub_le {θ s₁ s₂ : ℝ} (hθ : 0 < θ) (hs₁ : θ ≤ s₁)
    (hs₂ : θ ≤ s₂) {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R) (D : Set 𝕏)
    {E : Set 𝕏} (hE : MeasurableSet E) (μ : Measure 𝕏) [IsFiniteMeasure μ] :
    |(∫ u in D, (R u).real E / (s₁ + (R u).real Set.univ) ∂μ) -
        ∫ u in D, (R u).real E / (s₂ + (R u).real Set.univ) ∂μ| ≤
      (|s₁ - s₂| / θ) * μ.real Set.univ := by
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hθ hs₁
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le hθ hs₂
  rw [← integral_sub (integrable_div_urn hR hE hs₁_pos μ).integrableOn
    (integrable_div_urn hR hE hs₂_pos μ).integrableOn]
  calc |∫ u in D, ((R u).real E / (s₁ + (R u).real Set.univ) -
          (R u).real E / (s₂ + (R u).real Set.univ)) ∂μ|
      ≤ ∫ u in D, |(R u).real E / (s₁ + (R u).real Set.univ) -
          (R u).real E / (s₂ + (R u).real Set.univ)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in D, (|s₁ - s₂| / θ) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _).integrableOn (Eventually.of_forall fun u ↦ ?_)
        have := hR.isFiniteMeasure u
        have hfu := hR.measureReal_univ_pos u
        have hRE_le : (R u).real E ≤ (R u).real Set.univ := measureReal_mono (Set.subset_univ E)
        have hd1 : 0 < s₁ + (R u).real Set.univ := by linarith
        have hd2 : 0 < s₂ + (R u).real Set.univ := by linarith
        dsimp only
        have hdiff : (R u).real E / (s₁ + (R u).real Set.univ) -
            (R u).real E / (s₂ + (R u).real Set.univ) =
            (R u).real E * (-(s₁ - s₂)) /
              ((s₁ + (R u).real Set.univ) * (s₂ + (R u).real Set.univ)) := by
          field_simp [hd1.ne', hd2.ne']; ring
        rw [hdiff, abs_div, abs_mul, abs_neg, abs_of_nonneg measureReal_nonneg,
          abs_of_pos (mul_pos hd1 hd2)]
        have hnum_le : (R u).real E * |s₁ - s₂| * θ ≤
            |s₁ - s₂| * ((s₁ + (R u).real Set.univ) * (s₂ + (R u).real Set.univ)) := by
          have h1 : (R u).real E * θ ≤
              (s₁ + (R u).real Set.univ) * (s₂ + (R u).real Set.univ) := by nlinarith
          nlinarith [abs_nonneg (s₁ - s₂)]
        exact (div_le_div_iff₀ (mul_pos hd1 hd2) hθ).mpr (by linarith)
    _ = (|s₁ - s₂| / θ) * μ.real D := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (|s₁ - s₂| / θ) * μ.real Set.univ :=
        mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ D)) (by positivity)

private lemma tendsto_twoStepProb_comap {θ : ℝ} (hθ : 0 < θ) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {n : ℕ} (xs : Fin n → 𝕏) {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun xs' : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs' A B)
      (Filter.comap (fun xs' (i : Fin n) ↦ supportEmbedMap θ R A B (xs' i))
        (𝓝 (fun i ↦ supportEmbedMap θ R A B (xs i))))
      (𝓝 (twoStepProb θ ν R n xs A B)) ∧
    Tendsto (fun xs' : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs' B A)
      (Filter.comap (fun xs' (i : Fin n) ↦ supportEmbedMap θ R A B (xs' i))
        (𝓝 (fun i ↦ supportEmbedMap θ R A B (xs i))))
      (𝓝 (twoStepProb θ ν R n xs B A)) := by
  let τ := supportEmbedMap θ R A B
  let L : Filter (Fin n → 𝕏) :=
    Filter.comap (fun xs' (i : Fin n) ↦ τ (xs' i)) (𝓝 (fun i ↦ τ (xs i)))
  have hcoord : ∀ (i : Fin n) (idx : Fin 3 ⊕ (Fin 4 × ℚ)),
      Tendsto (fun xs' : Fin n → 𝕏 ↦ τ (xs' i) idx) L (𝓝 (τ (xs i) idx)) := fun i idx ↦
    ((continuous_apply idx).comp (continuous_apply i)).tendsto (fun j ↦ τ (xs j))
      |>.comp tendsto_comap
  have tendsto_fin_sum : ∀ {g : Fin n → (Fin n → 𝕏) → ℝ} {l : Fin n → ℝ},
      (∀ i, Tendsto (g i) L (𝓝 (l i))) →
      Tendsto (fun xs' : Fin n → 𝕏 ↦ ∑ i : Fin n, g i xs') L (𝓝 (∑ i : Fin n, l i)) := by
    intro g l hg
    have hsum : ∀ s : Finset (Fin n),
        Tendsto (fun xs' : Fin n → 𝕏 ↦ ∑ i ∈ s, g i xs') L (𝓝 (∑ i ∈ s, l i)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert a s has ih =>
        simp only [Finset.sum_insert has]
        exact (hg a).add ih
    exact hsum Finset.univ
  have hf_tend : ∀ i : Fin n,
      Tendsto (fun xs' : Fin n → 𝕏 ↦ (R (xs' i)).real Set.univ) L
        (𝓝 ((R (xs i)).real Set.univ)) := fun i ↦ hcoord i (Sum.inl 0)
  have hRA_tend : ∀ i : Fin n,
      Tendsto (fun xs' : Fin n → 𝕏 ↦ (R (xs' i)).real A) L (𝓝 ((R (xs i)).real A)) :=
    fun i ↦ hcoord i (Sum.inl 1)
  have hRB_tend : ∀ i : Fin n,
      Tendsto (fun xs' : Fin n → 𝕏 ↦ (R (xs' i)).real B) L (𝓝 ((R (xs i)).real B)) :=
    fun i ↦ hcoord i (Sum.inl 2)
  let S_fn : (Fin n → 𝕏) → ℝ := fun xs' ↦ θ + ∑ i : Fin n, (R (xs' i)).real Set.univ
  have hS_tend : Tendsto S_fn L (𝓝 (S_fn xs)) :=
    tendsto_const_nhds.add (tendsto_fin_sum hf_tend)
  have hS_ge : ∀ xs' : Fin n → 𝕏, θ ≤ S_fn xs' := fun xs' ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (hR.measureReal_univ_pos (xs' i)).le)
  have hS_pos : 0 < S_fn xs := lt_of_lt_of_le hθ (hS_ge xs)
  have h_inv_nu : ∀ D : Set 𝕏,
      Tendsto (fun xs' : Fin n → 𝕏 ↦ ∫ u in D, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂ν) L
        (𝓝 (∫ u in D, (S_fn xs + (R u).real Set.univ)⁻¹ ∂ν)) := fun D ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ xs' in L, (|S_fn xs' - S_fn xs| / θ ^ 2) * ν.real Set.univ < ε := by
      have h0 : Tendsto (fun xs' ↦ (|S_fn xs' - S_fn xs| / θ ^ 2) * ν.real Set.univ) L (𝓝 0) := by
        simpa [sub_self, abs_zero] using
          (((hS_tend.sub (tendsto_const_nhds (x := S_fn xs))).abs).div_const (θ ^ 2)).mul_const
            (ν.real Set.univ)
      exact h0.eventually (gt_mem_nhds hε)
    filter_upwards [h1] with xs' hxs'
    rw [Real.dist_eq]
    exact (abs_setIntegral_inv_sub_le hθ (hS_ge xs') (hS_ge xs) hR D ν).trans_lt hxs'
  have h_div_nu : ∀ (D E : Set 𝕏), MeasurableSet E →
      Tendsto (fun xs' : Fin n → 𝕏 ↦
          ∫ u in D, (R u).real E / (S_fn xs' + (R u).real Set.univ) ∂ν) L
        (𝓝 (∫ u in D, (R u).real E / (S_fn xs + (R u).real Set.univ) ∂ν)) := fun D E hE ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ xs' in L, (|S_fn xs' - S_fn xs| / θ) * ν.real Set.univ < ε := by
      have h0 : Tendsto (fun xs' ↦ (|S_fn xs' - S_fn xs| / θ) * ν.real Set.univ) L (𝓝 0) := by
        simpa [sub_self, abs_zero] using
          (((hS_tend.sub (tendsto_const_nhds (x := S_fn xs))).abs).div_const θ).mul_const
            (ν.real Set.univ)
      exact h0.eventually (gt_mem_nhds hε)
    filter_upwards [h1] with xs' hxs'
    rw [Real.dist_eq]
    exact (abs_setIntegral_div_sub_le hθ (hS_ge xs') (hS_ge xs) hR D hE ν).trans_lt hxs'
  have h_inv_R : ∀ (D : Set 𝕏) (j : Fin 4) (i : Fin n),
      (∀ (x : 𝕏) (q : ℚ), τ x (Sum.inr (j, q)) =
        ∫ u in D, (max θ q + (R u).real Set.univ)⁻¹ ∂(R x)) →
      Tendsto (fun xs' : Fin n → 𝕏 ↦
          ∫ u in D, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) L
        (𝓝 (∫ u in D, (S_fn xs + (R u).real Set.univ)⁻¹ ∂(R (xs i)))) := by
    intro D j i hτ_eq
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hfi_pos : 0 < (R (xs i)).real Set.univ := hR.measureReal_univ_pos (xs i)
    let δ : ℝ := (ε / 4) * θ ^ 2 / (R (xs i)).real Set.univ
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (S_fn xs) hδ_pos)
    have hθ_le_q : θ ≤ (q : ℝ) := (hS_ge xs).trans hq_gt.le
    have hmax_q : max θ (q : ℝ) = (q : ℝ) := max_eq_right hθ_le_q
    have hq_dist : |(q : ℝ) - S_fn xs| < δ := by
      rw [abs_of_pos (sub_pos.mpr hq_gt)]; linarith
    have hlim1 : Tendsto (fun xs' : Fin n → 𝕏 ↦
        (|S_fn xs' - (q : ℝ)| / θ ^ 2) * (R (xs' i)).real Set.univ) L
        (𝓝 ((|S_fn xs - (q : ℝ)| / θ ^ 2) * (R (xs i)).real Set.univ)) :=
      (((hS_tend.sub tendsto_const_nhds).abs).div_const (θ ^ 2)).mul (hf_tend i)
    have hlt1 : (|S_fn xs - (q : ℝ)| / θ ^ 2) * (R (xs i)).real Set.univ < ε / 3 := by
      rw [abs_sub_comm]
      have hle : (|(q : ℝ) - S_fn xs| / θ ^ 2) * (R (xs i)).real Set.univ <
          (δ / θ ^ 2) * (R (xs i)).real Set.univ := by
        have hfac : 0 < ((R (xs i)).real Set.univ) / θ ^ 2 := by positivity
        have hq_dist' : |(q : ℝ) - S_fn xs| < δ := hq_dist
        calc (|(q : ℝ) - S_fn xs| / θ ^ 2) * (R (xs i)).real Set.univ
            = |(q : ℝ) - S_fn xs| * ((R (xs i)).real Set.univ / θ ^ 2) := by ring
          _ < δ * ((R (xs i)).real Set.univ / θ ^ 2) := mul_lt_mul_of_pos_right hq_dist' hfac
          _ = (δ / θ ^ 2) * (R (xs i)).real Set.univ := by ring
      have hδ_eval : (δ / θ ^ 2) * (R (xs i)).real Set.univ = ε / 4 := by
        dsimp [δ]; field_simp [hθ.ne', hfi_pos.ne']
      linarith
    have hev1 : ∀ᶠ xs' in L,
        (|S_fn xs' - (q : ℝ)| / θ ^ 2) * (R (xs' i)).real Set.univ < ε / 3 :=
      hlim1.eventually (gt_mem_nhds hlt1)
    have hev2 : ∀ᶠ xs' in L, |τ (xs' i) (Sum.inr (j, q)) - τ (xs i) (Sum.inr (j, q))| < ε / 3 := by
      have h0 : Tendsto (fun xs' ↦ |τ (xs' i) (Sum.inr (j, q)) - τ (xs i) (Sum.inr (j, q))|) L
          (𝓝 0) := by
        have hx0 := ((hcoord i (Sum.inr (j, q))).sub
          (tendsto_const_nhds (x := τ (xs i) (Sum.inr (j, q))))).abs
        simpa [sub_self, abs_zero] using hx0
      exact h0.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev1, hev2] with xs' h1 h2
    have := hR.isFiniteMeasure (xs' i)
    have := hR.isFiniteMeasure (xs i)
    have hb1 := abs_setIntegral_inv_sub_le hθ (hS_ge xs') hθ_le_q hR D (R (xs' i))
    have hb3 := abs_setIntegral_inv_sub_le hθ hθ_le_q (hS_ge xs) hR D (R (xs i))
    have hb2 : |(∫ u in D, ((q : ℝ) + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) -
        ∫ u in D, ((q : ℝ) + (R u).real Set.univ)⁻¹ ∂(R (xs i))| < ε / 3 := by
      have he1 := hτ_eq (xs' i) q
      have he2 := hτ_eq (xs i) q
      rw [hmax_q] at he1 he2
      rwa [← he1, ← he2]
    rw [Real.dist_eq]
    have htri : |(∫ u in D, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) -
          ∫ u in D, (S_fn xs + (R u).real Set.univ)⁻¹ ∂(R (xs i))| ≤
        |(∫ u in D, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) -
          ∫ u in D, ((q : ℝ) + (R u).real Set.univ)⁻¹ ∂(R (xs' i))| +
        |(∫ u in D, ((q : ℝ) + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) -
          ∫ u in D, ((q : ℝ) + (R u).real Set.univ)⁻¹ ∂(R (xs i))| +
        |(∫ u in D, ((q : ℝ) + (R u).real Set.univ)⁻¹ ∂(R (xs i))) -
          ∫ u in D, (S_fn xs + (R u).real Set.univ)⁻¹ ∂(R (xs i))| := by
      have : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := fun a b c d ↦ by
        calc |a - d| = |(a - b) + (b - c) + (c - d)| := by ring_nf
          _ ≤ |a - b + (b - c)| + |c - d| := abs_add_le _ _
          _ ≤ (|a - b| + |b - c|) + |c - d| := add_le_add_left (abs_add_le _ _) _
          _ = |a - b| + |b - c| + |c - d| := by ring
      exact this _ _ _ _
    have hb3_lt : (|(q : ℝ) - S_fn xs| / θ ^ 2) * (R (xs i)).real Set.univ < ε / 3 := by
      rwa [abs_sub_comm] at hlt1
    linarith
  have h_div_R : ∀ (D E : Set 𝕏), MeasurableSet E → ∀ (j : Fin 4) (i : Fin n),
      (∀ (x : 𝕏) (q : ℚ), τ x (Sum.inr (j, q)) =
        ∫ u in D, (R u).real E / (max θ q + (R u).real Set.univ) ∂(R x)) →
      Tendsto (fun xs' : Fin n → 𝕏 ↦
          ∫ u in D, (R u).real E / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i))) L
        (𝓝 (∫ u in D, (R u).real E / (S_fn xs + (R u).real Set.univ) ∂(R (xs i)))) := by
    intro D E hE j i hτ_eq
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hfi_pos : 0 < (R (xs i)).real Set.univ := hR.measureReal_univ_pos (xs i)
    let δ : ℝ := (ε / 4) * θ / (R (xs i)).real Set.univ
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (S_fn xs) hδ_pos)
    have hθ_le_q : θ ≤ (q : ℝ) := (hS_ge xs).trans hq_gt.le
    have hmax_q : max θ (q : ℝ) = (q : ℝ) := max_eq_right hθ_le_q
    have hlim1 : Tendsto (fun xs' : Fin n → 𝕏 ↦
        (|S_fn xs' - (q : ℝ)| / θ) * (R (xs' i)).real Set.univ) L
        (𝓝 ((|S_fn xs - (q : ℝ)| / θ) * (R (xs i)).real Set.univ)) :=
      (((hS_tend.sub tendsto_const_nhds).abs).div_const θ).mul (hf_tend i)
    have hlt1 : (|S_fn xs - (q : ℝ)| / θ) * (R (xs i)).real Set.univ < ε / 3 := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq_gt)]
      have hq_lt' : (q : ℝ) - S_fn xs < δ := by linarith
      have hle : (((q : ℝ) - S_fn xs) / θ) * (R (xs i)).real Set.univ <
          (δ / θ) * (R (xs i)).real Set.univ := by
        have hfac : 0 < (R (xs i)).real Set.univ / θ := by positivity
        calc (((q : ℝ) - S_fn xs) / θ) * (R (xs i)).real Set.univ
            = ((q : ℝ) - S_fn xs) * ((R (xs i)).real Set.univ / θ) := by ring
          _ < δ * ((R (xs i)).real Set.univ / θ) := mul_lt_mul_of_pos_right hq_lt' hfac
          _ = (δ / θ) * (R (xs i)).real Set.univ := by ring
      have hδ_eval : (δ / θ) * (R (xs i)).real Set.univ = ε / 4 := by
        dsimp [δ]; field_simp [hθ.ne', hfi_pos.ne']
      linarith
    have hev1 : ∀ᶠ xs' in L,
        (|S_fn xs' - (q : ℝ)| / θ) * (R (xs' i)).real Set.univ < ε / 3 :=
      hlim1.eventually (gt_mem_nhds hlt1)
    have hev2 : ∀ᶠ xs' in L, |τ (xs' i) (Sum.inr (j, q)) - τ (xs i) (Sum.inr (j, q))| < ε / 3 := by
      have h0 : Tendsto (fun xs' ↦ |τ (xs' i) (Sum.inr (j, q)) - τ (xs i) (Sum.inr (j, q))|) L
          (𝓝 0) := by
        have hx0 := ((hcoord i (Sum.inr (j, q))).sub
          (tendsto_const_nhds (x := τ (xs i) (Sum.inr (j, q))))).abs
        simpa [sub_self, abs_zero] using hx0
      exact h0.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev1, hev2] with xs' h1 h2
    have := hR.isFiniteMeasure (xs' i)
    have := hR.isFiniteMeasure (xs i)
    have hb1 := abs_setIntegral_div_sub_le hθ (hS_ge xs') hθ_le_q hR D hE (R (xs' i))
    have hb3 := abs_setIntegral_div_sub_le hθ hθ_le_q (hS_ge xs) hR D hE (R (xs i))
    have hb2 : |(∫ u in D, (R u).real E / ((q : ℝ) + (R u).real Set.univ) ∂(R (xs' i))) -
        ∫ u in D, (R u).real E / ((q : ℝ) + (R u).real Set.univ) ∂(R (xs i))| < ε / 3 := by
      have he1 := hτ_eq (xs' i) q
      have he2 := hτ_eq (xs i) q
      rw [hmax_q] at he1 he2
      rwa [← he1, ← he2]
    rw [Real.dist_eq]
    have htri : |(∫ u in D, (R u).real E / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i))) -
          ∫ u in D, (R u).real E / (S_fn xs + (R u).real Set.univ) ∂(R (xs i))| ≤
        |(∫ u in D, (R u).real E / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i))) -
          ∫ u in D, (R u).real E / ((q : ℝ) + (R u).real Set.univ) ∂(R (xs' i))| +
        |(∫ u in D, (R u).real E / ((q : ℝ) + (R u).real Set.univ) ∂(R (xs' i))) -
          ∫ u in D, (R u).real E / ((q : ℝ) + (R u).real Set.univ) ∂(R (xs i))| +
        |(∫ u in D, (R u).real E / ((q : ℝ) + (R u).real Set.univ) ∂(R (xs i))) -
          ∫ u in D, (R u).real E / (S_fn xs + (R u).real Set.univ) ∂(R (xs i))| := by
      have : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := fun a b c d ↦ by
        calc |a - d| = |(a - b) + (b - c) + (c - d)| := by ring_nf
          _ ≤ |a - b + (b - c)| + |c - d| := abs_add_le _ _
          _ ≤ (|a - b| + |b - c|) + |c - d| := add_le_add_left (abs_add_le _ _) _
          _ = |a - b| + |b - c| + |c - d| := by ring
      exact this _ _ _ _
    have hb3_lt : (|(q : ℝ) - S_fn xs| / θ) * (R (xs i)).real Set.univ < ε / 3 := by
      rwa [abs_sub_comm] at hlt1
    linarith
  constructor
  · have hfn : (fun xs' : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs' A B) = fun xs' ↦
        ((θ * ν.real B + ∑ j : Fin n, (R (xs' j)).real B) *
            (θ * ∫ u in A, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂ν +
              ∑ i : Fin n, ∫ u in A, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) +
          (θ * ∫ u in A, (R u).real B / (S_fn xs' + (R u).real Set.univ) ∂ν +
            ∑ i : Fin n, ∫ u in A, (R u).real B / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i)))) /
          S_fn xs' :=
      funext fun xs' ↦ twoStepProb_eq_expanded hθ ν hR xs' hA hB
    rw [hfn]
    have hnum_AB : Tendsto (fun xs' : Fin n → 𝕏 ↦
        ((θ * ν.real B + ∑ j : Fin n, (R (xs' j)).real B) *
            (θ * ∫ u in A, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂ν +
              ∑ i : Fin n, ∫ u in A, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) +
          (θ * ∫ u in A, (R u).real B / (S_fn xs' + (R u).real Set.univ) ∂ν +
            ∑ i : Fin n,
              ∫ u in A, (R u).real B / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i))))) L
        (𝓝 ((θ * ν.real B + ∑ j : Fin n, (R (xs j)).real B) *
            (θ * ∫ u in A, (S_fn xs + (R u).real Set.univ)⁻¹ ∂ν +
              ∑ i : Fin n, ∫ u in A, (S_fn xs + (R u).real Set.univ)⁻¹ ∂(R (xs i))) +
          (θ * ∫ u in A, (R u).real B / (S_fn xs + (R u).real Set.univ) ∂ν +
            ∑ i : Fin n,
              ∫ u in A, (R u).real B / (S_fn xs + (R u).real Set.univ) ∂(R (xs i))))) := by
      refine Tendsto.add (Tendsto.mul ?_ ?_) (Tendsto.add ?_ ?_)
      · exact tendsto_const_nhds.add (tendsto_fin_sum hRB_tend)
      · exact (tendsto_const_nhds.mul (h_inv_nu A)).add
          (tendsto_fin_sum fun i ↦ h_inv_R A 0 i (fun _ _ ↦ rfl))
      · exact tendsto_const_nhds.mul (h_div_nu A B hB)
      · exact tendsto_fin_sum fun i ↦ h_div_R A B hB 2 i (fun _ _ ↦ rfl)
    have hdiv_AB := Tendsto.div hnum_AB hS_tend hS_pos.ne'
    have hres : Tendsto (fun xs' : Fin n → 𝕏 ↦
        ((θ * ν.real B + ∑ j : Fin n, (R (xs' j)).real B) *
            (θ * ∫ u in A, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂ν +
              ∑ i : Fin n, ∫ u in A, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) +
          (θ * ∫ u in A, (R u).real B / (S_fn xs' + (R u).real Set.univ) ∂ν +
            ∑ i : Fin n,
              ∫ u in A, (R u).real B / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i)))) /
          S_fn xs') L (𝓝 (twoStepProb θ ν R n xs A B)) := by
      rw [twoStepProb_eq_expanded hθ ν hR xs hA hB]
      exact hdiv_AB
    exact hres
  · have hfn : (fun xs' : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs' B A) = fun xs' ↦
        ((θ * ν.real A + ∑ j : Fin n, (R (xs' j)).real A) *
            (θ * ∫ u in B, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂ν +
              ∑ i : Fin n, ∫ u in B, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) +
          (θ * ∫ u in B, (R u).real A / (S_fn xs' + (R u).real Set.univ) ∂ν +
            ∑ i : Fin n, ∫ u in B, (R u).real A / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i)))) /
          S_fn xs' :=
      funext fun xs' ↦ twoStepProb_eq_expanded hθ ν hR xs' hB hA
    rw [hfn]
    have hnum_BA : Tendsto (fun xs' : Fin n → 𝕏 ↦
        ((θ * ν.real A + ∑ j : Fin n, (R (xs' j)).real A) *
            (θ * ∫ u in B, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂ν +
              ∑ i : Fin n, ∫ u in B, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) +
          (θ * ∫ u in B, (R u).real A / (S_fn xs' + (R u).real Set.univ) ∂ν +
            ∑ i : Fin n,
              ∫ u in B, (R u).real A / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i))))) L
        (𝓝 ((θ * ν.real A + ∑ j : Fin n, (R (xs j)).real A) *
            (θ * ∫ u in B, (S_fn xs + (R u).real Set.univ)⁻¹ ∂ν +
              ∑ i : Fin n, ∫ u in B, (S_fn xs + (R u).real Set.univ)⁻¹ ∂(R (xs i))) +
          (θ * ∫ u in B, (R u).real A / (S_fn xs + (R u).real Set.univ) ∂ν +
            ∑ i : Fin n,
              ∫ u in B, (R u).real A / (S_fn xs + (R u).real Set.univ) ∂(R (xs i))))) := by
      refine Tendsto.add (Tendsto.mul ?_ ?_) (Tendsto.add ?_ ?_)
      · exact tendsto_const_nhds.add (tendsto_fin_sum hRA_tend)
      · exact (tendsto_const_nhds.mul (h_inv_nu B)).add
          (tendsto_fin_sum fun i ↦ h_inv_R B 1 i (fun _ _ ↦ rfl))
      · exact tendsto_const_nhds.mul (h_div_nu B A hA)
      · exact tendsto_fin_sum fun i ↦ h_div_R B A hA 3 i (fun _ _ ↦ rfl)
    have hdiv_BA := Tendsto.div hnum_BA hS_tend hS_pos.ne'
    have hres : Tendsto (fun xs' : Fin n → 𝕏 ↦
        ((θ * ν.real A + ∑ j : Fin n, (R (xs' j)).real A) *
            (θ * ∫ u in B, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂ν +
              ∑ i : Fin n, ∫ u in B, (S_fn xs' + (R u).real Set.univ)⁻¹ ∂(R (xs' i))) +
          (θ * ∫ u in B, (R u).real A / (S_fn xs' + (R u).real Set.univ) ∂ν +
            ∑ i : Fin n,
              ∫ u in B, (R u).real A / (S_fn xs' + (R u).real Set.univ) ∂(R (xs' i)))) /
          S_fn xs') L (𝓝 (twoStepProb θ ν R n xs B A)) := by
      rw [twoStepProb_eq_expanded hθ ν hR xs hB hA]
      exact hdiv_BA
    exact hres

private lemma pointwise_twoStepProb_symm_on_supportGoodSet [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let G_AB := supportEmbedMap θ R A B ⁻¹' (ν.map (supportEmbedMap θ R A B)).support
    MeasurableSet G_AB ∧ ν G_ABᶜ = 0 ∧
      ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G_AB) →
        twoStepProb θ ν R n xs A B = twoStepProb θ ν R n xs B A := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  let τ := supportEmbedMap θ R A B
  have hτ : Measurable τ := measurable_supportEmbedMap h.theta_pos h.isReplacementKernel hA hB
  let G_AB : Set 𝕏 := τ ⁻¹' (ν.map τ).support
  have hG_meas : MeasurableSet G_AB := hτ (ν.map τ).isClosed_support.measurableSet
  have hG_null : ν G_ABᶜ = 0 := by
    have hpre : G_ABᶜ = τ ⁻¹' (ν.map τ).supportᶜ := rfl
    rw [hpre, ← Measure.map_apply hτ (ν.map τ).isOpen_compl_support.measurableSet,
      Measure.measure_compl_support]
  refine ⟨hG_meas, hG_null, fun n xs hxs ↦ ?_⟩
  let E : Set (Fin n → 𝕏) :=
    {xs' | twoStepProb θ ν R n xs' A B = twoStepProb θ ν R n xs' B A}
  have hE_null : Measure.pi (fun _ : Fin n ↦ ν) Eᶜ = 0 :=
    ae_pi_twoStepProb_symm h hexch n hA hB
  let L : Filter (Fin n → 𝕏) :=
    Filter.comap (fun xs' (i : Fin n) ↦ τ (xs' i)) (𝓝 (fun i ↦ τ (xs i)))
  have hne : (L ⊓ 𝓟 E).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    rcases Filter.mem_comap.mp hS with ⟨V, hV_nhds, hV_sub⟩
    rw [nhds_pi, Filter.mem_pi'] at hV_nhds
    rcases hV_nhds with ⟨I, t, ht_mem, ht_sub⟩
    have hU : ∀ i : Fin n, ∃ U : Set supportEmbedSpace,
        IsOpen U ∧ τ (xs i) ∈ U ∧ U ⊆ t i := fun i ↦ by
      rcases mem_nhds_iff.mp (ht_mem i) with ⟨U, hUt, hU_open, hxU⟩
      exact ⟨U, hU_open, hxU, hUt⟩
    choose U hU_open hxU hUt using hU
    let box : Set (Fin n → 𝕏) := Set.univ.pi fun i ↦ τ ⁻¹' U i
    have hbox_sub : box ⊆ S := fun xs' hxs' ↦
      hV_sub (ht_sub fun i _ ↦ hUt i (hxs' i trivial))
    have hbox_pos : 0 < Measure.pi (fun _ : Fin n ↦ ν) box := by
      rw [Measure.pi_pi]
      refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      have hmem_supp : τ (xs i) ∈ (ν.map τ).support := hxs i
      rw [Measure.support_eq_forall_isOpen] at hmem_supp
      have hpos := hmem_supp (U i) (hxU i) (hU_open i)
      rw [Measure.map_apply hτ (hU_open i).measurableSet] at hpos
      exact hpos.ne'
    by_contra hdisj
    have hsub_compl : box ⊆ Eᶜ := fun xs' hxs' hxs'E ↦
      hdisj ⟨xs', hbox_sub hxs', hxs'E⟩
    exact hbox_pos.ne' (measure_mono_null hsub_compl hE_null)
  obtain ⟨htAB, htBA⟩ := tendsto_twoStepProb_comap h.theta_pos ν h.isReplacementKernel xs hA hB
  have ht1 : Tendsto (fun xs' : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs' A B) (L ⊓ 𝓟 E)
      (𝓝 (twoStepProb θ ν R n xs A B)) := htAB.mono_left inf_le_left
  have ht2 : Tendsto (fun xs' : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs' B A) (L ⊓ 𝓟 E)
      (𝓝 (twoStepProb θ ν R n xs B A)) := htBA.mono_left inf_le_left
  have ht1' : Tendsto (fun xs' : Fin n → 𝕏 ↦ twoStepProb θ ν R n xs' B A) (L ⊓ 𝓟 E)
      (𝓝 (twoStepProb θ ν R n xs A B)) :=
    ht1.congr' (Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h))
  exact tendsto_nhds_unique ht1' ht2

/-- Separable support transfer: for any exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard
Borel space, there exists a measurable $\nu$-conull set $G \subseteq \mathbb{X}$ such that for
every $n \in \mathbb{N}$ and every prefix $x \in G^n$, the two-step measure
`twoStepMeasure θ ν R x` is invariant under `Prod.swap`. -/
theorem exists_conull_twoStepMeasure_symm [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ G : Set 𝕏, MeasurableSet G ∧ ν Gᶜ = 0 ∧
      ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G) →
        twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  let C₁ : Set (Set 𝕏) := insert Set.univ (countableGeneratingSet 𝕏)
  have hC₁_meas : ∀ A ∈ C₁, MeasurableSet A := by
    rintro A (rfl | hA)
    · exact MeasurableSet.univ
    · exact measurableSet_countableGeneratingSet hA
  have hC₁_gen : MeasurableSpace.generateFrom C₁ = (inferInstance : MeasurableSpace 𝕏) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le hC₁_meas) ?_
    rw [← generateFrom_countableGeneratingSet (α := 𝕏)]
    exact MeasurableSpace.generateFrom_mono (Set.subset_insert Set.univ _)
  let 𝒜 := generateSetAlgebra C₁
  have : Countable 𝒜 :=
    (countable_generateSetAlgebra (countable_countableGeneratingSet.insert Set.univ)).to_subtype
  have h𝒜_meas : ∀ A : 𝒜, MeasurableSet A.1 := fun A ↦ by
    change MeasurableSet[(inferInstance : MeasurableSpace 𝕏)] A.1
    rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
    exact MeasurableSpace.measurableSet_generateFrom A.2
  let G_pair : 𝒜 × 𝒜 → Set 𝕏 := fun p ↦
    supportEmbedMap θ R p.1.1 p.2.1 ⁻¹'
      (ν.map (supportEmbedMap θ R p.1.1 p.2.1)).support
  have hpair_props : ∀ p : 𝒜 × 𝒜,
      MeasurableSet (G_pair p) ∧ ν (G_pair p)ᶜ = 0 ∧
        ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G_pair p) →
          twoStepProb θ ν R n xs p.1.1 p.2.1 = twoStepProb θ ν R n xs p.2.1 p.1.1 :=
    fun p ↦ pointwise_twoStepProb_symm_on_supportGoodSet h hexch (h𝒜_meas p.1) (h𝒜_meas p.2)
  let G : Set 𝕏 := ⋂ p : 𝒜 × 𝒜, G_pair p
  have hG_meas : MeasurableSet G := MeasurableSet.iInter fun p ↦ (hpair_props p).1
  have hG_null : ν Gᶜ = 0 := by
    rw [Set.compl_iInter, measure_iUnion_null_iff]
    exact fun p ↦ (hpair_props p).2.1
  have hgen_rect :
      MeasurableSpace.generateFrom {S : Set (𝕏 × 𝕏) | ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, S = A ×ˢ B} =
        (inferInstance : MeasurableSpace (𝕏 × 𝕏)) := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, hA, B, hB, rfl⟩
      exact (h𝒜_meas ⟨A, hA⟩).prod (h𝒜_meas ⟨B, hB⟩)
    · refine sup_le ?_ ?_
      · change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace 𝕏) ≤ _
        rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁), comap_le_iff_le_map]
        refine MeasurableSpace.generateFrom_le fun A hA ↦
          MeasurableSpace.measurableSet_generateFrom
            ⟨A, hA, Set.univ, self_subset_generateSetAlgebra (Set.mem_insert _ _),
              by ext ⟨x, y⟩; simp⟩
      · change MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace 𝕏) ≤ _
        rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁), comap_le_iff_le_map]
        refine MeasurableSpace.generateFrom_le fun B hB ↦
          MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, self_subset_generateSetAlgebra (Set.mem_insert _ _), B, hB,
              by ext ⟨x, y⟩; simp⟩
  have hπ : IsPiSystem {S : Set (𝕏 × 𝕏) | ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, S = A ×ˢ B} := by
    rintro _ ⟨A1, hA1, B1, hB1, rfl⟩ _ ⟨A2, hA2, B2, hB2, rfl⟩ _
    exact ⟨A1 ∩ A2, isSetAlgebra_generateSetAlgebra.inter_mem hA1 hA2,
      B1 ∩ B2, isSetAlgebra_generateSetAlgebra.inter_mem hB1 hB2, Set.prod_inter_prod⟩
  refine ⟨G, hG_meas, hG_null, fun n xs hxs ↦ ?_⟩
  have : IsProbabilityMeasure (twoStepMeasure θ ν R xs) :=
    isProbabilityMeasure_twoStepMeasure h.theta_pos ν h.isReplacementKernel xs
  have : IsProbabilityMeasure ((twoStepMeasure θ ν R xs).map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap .univ]; simp⟩
  refine ext_of_generate_finite _ hgen_rect.symm hπ ?_ (by simp [measure_univ])
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have hAm := h𝒜_meas ⟨A, hA⟩
  have hBm := h𝒜_meas ⟨B, hB⟩
  rw [Measure.map_apply measurable_swap (hAm.prod hBm)]
  have hswap_pre : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext ⟨u, v⟩; simp [and_comm]
  rw [hswap_pre, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def,
    twoStepMeasure_real_prod h.theta_pos ν h.isReplacementKernel xs hAm hBm,
    twoStepMeasure_real_prod h.theta_pos ν h.isReplacementKernel xs hBm hAm]
  exact (hpair_props (⟨A, hA⟩, ⟨B, hB⟩)).2.2 n xs fun i ↦ Set.mem_iInter.mp (hxs i) _

/-- Clearing denominators on bounded-mass rectangles: whenever `twoStepMeasure θ ν R xs` is
swap-invariant and $(R_z(\mathbb{X}))_{\mathbb{R}} \le K$ on measurable sets $A, B$, the quadratic
urn identity holds at $M = \mathrm{mvpsUrnMeasure}\,\theta\,\nu\,R\,xs$ and
$S = (M(\mathbb{X}))_{\mathbb{R}}$. -/
lemma master_symm_eq {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {n : ℕ} {xs : Fin n → 𝕏}
    (hsymm : twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAK : ∀ z ∈ A, (R z).real Set.univ ≤ K) (hBK : ∀ z ∈ B, (R z).real Set.univ ≤ K) :
    let M := mvpsUrnMeasure θ ν R xs
    let S := θ + ∑ i : Fin n, (R (xs i)).real Set.univ
    let f := fun z : 𝕏 ↦ (R z).real Set.univ
    M.real A * (∫ v in B, f v ∂M) + S * (∫ u in A, (R u).real B ∂M) +
        ∫ u in A, (∫ v in B, f v ∂(R u)) ∂M =
      M.real B * (∫ u in A, f u ∂M) + S * (∫ v in B, (R v).real A ∂M) +
        ∫ v in B, (∫ u in A, f u ∂(R v)) ∂M := by
  intro M S f
  have : IsFiniteMeasure M := isFiniteMeasure_mvpsUrnMeasure θ ν hR.isFiniteMeasure xs
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    hR.isMarkovKernel_mvpsPredictiveKernel hθ ν n
  have : IsMarkovKernel (nextStepKernel θ ν R xs) :=
    isMarkovKernel_nextStepKernel hθ ν hR xs
  have : IsProbabilityMeasure (twoStepMeasure θ ν R xs) :=
    isProbabilityMeasure_twoStepMeasure hθ ν hR xs
  have hS_pos : 0 < S := lt_of_lt_of_le hθ (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ (hR.measureReal_univ_pos (xs i)).le))
  have hf_meas : Measurable f := (R.measurable_coe .univ).ennreal_toReal
  let W : 𝕏 × 𝕏 → ℝ := fun p ↦ S * (S + f p.1) * (S + f p.2)
  have hW_meas : Measurable W :=
    ((measurable_const.mul (measurable_const.add (hf_meas.comp measurable_fst))).mul
      (measurable_const.add (hf_meas.comp measurable_snd)))
  have heval_J : ∀ (D1 D2 : Set 𝕏), MeasurableSet D1 → MeasurableSet D2 →
      (∀ z ∈ D1, f z ≤ K) → (∀ z ∈ D2, f z ≤ K) →
      ∫ p in D1 ×ˢ D2, W p ∂(twoStepMeasure θ ν R xs) =
        S * M.real D1 * M.real D2 + M.real D1 * (∫ v in D2, f v ∂M) +
          S * (∫ u in D1, (R u).real D2 ∂M) + ∫ u in D1, (∫ v in D2, f v ∂(R u)) ∂M := by
    intro D1 D2 hD1 hD2 hD1K hD2K
    have hW_int : IntegrableOn W (D1 ×ˢ D2) (twoStepMeasure θ ν R xs) := by
      rw [← integrable_indicator_iff (hD1.prod hD2)]
      refine Integrable.of_mem_Icc 0 (S * (S + K) * (S + K))
        (hW_meas.indicator (hD1.prod hD2)).aemeasurable (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ D1 ×ˢ D2
      · simp only [Set.indicator_of_mem hp, W]
        have h1 := (hR.measureReal_univ_pos p.1).le
        have h2 := (hR.measureReal_univ_pos p.2).le
        have h1K := hD1K p.1 hp.1
        have h2K := hD2K p.2 hp.2
        refine ⟨by positivity, ?_⟩
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hS_pos.le) (by linarith)
          (by positivity) (by positivity)
      · simp only [Set.indicator_of_notMem hp]
        exact ⟨le_rfl, by positivity⟩
    rw [twoStepMeasure, Measure.setIntegral_compProd hD1 hD2 hW_int]
    have hinner : ∀ u ∈ D1,
        ∫ v in D2, W (u, v) ∂(nextStepKernel θ ν R xs u) =
          S * (S * M.real D2 + ∫ v in D2, f v ∂M) +
            S * (S * (R u).real D2 + ∫ v in D2, f v ∂(R u)) := by
      intro u _
      have := hR.isFiniteMeasure u
      have hSu_pos : 0 < S + f u := by have := hR.measureReal_univ_pos u; linarith
      have hnext_eq : nextStepKernel θ ν R xs u =
          ENNReal.ofReal (S + f u)⁻¹ • (M + R u) := by
        rw [nextStepKernel_apply, mvpsPredictiveKernel_apply_measure]
        have huniv : mvpsUrnMeasure θ ν R (Fin.snoc xs u) Set.univ =
            ENNReal.ofReal (S + f u) := by
          rw [← ENNReal.ofReal_toReal
            (mvpsUrnMeasure_univ_ne_top θ ν hR.isFiniteMeasure (Fin.snoc xs u)),
            ← measureReal_def,
            mvpsUrnMeasure_real_univ hθ.le ν hR.isFiniteMeasure (Fin.snoc xs u),
            Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          dsimp [S, f]; ring_nf
        have hurn_add : mvpsUrnMeasure θ ν R (Fin.snoc xs u) = M + R u := by
          ext E _; simp [mvpsUrnMeasure_apply, M, Fin.sum_univ_castSucc, add_assoc]
        rw [huniv, hurn_add, ENNReal.ofReal_inv_of_pos hSu_pos]
      have hf_int_on : ∀ (μ : Measure 𝕏) [IsFiniteMeasure μ], IntegrableOn f D2 μ := fun μ _ ↦ by
        rw [← integrable_indicator_iff hD2]
        exact Integrable.of_mem_Icc 0 K (hf_meas.indicator hD2).aemeasurable
          (Eventually.of_forall fun v ↦ by
            by_cases hv : v ∈ D2
            · simp only [Set.indicator_of_mem hv]
              exact ⟨(hR.measureReal_univ_pos v).le, hD2K v hv⟩
            · simp [hv, hK])
      have hSf_int : ∀ (μ : Measure 𝕏) [IsFiniteMeasure μ],
          IntegrableOn (fun v ↦ S * (S + f u) * (S + f v)) D2 μ := fun μ _ ↦
        ((integrableOn_const (by simp)).add (hf_int_on μ)).const_mul _
      rw [hnext_eq, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hSu_pos.le), Measure.restrict_add,
        integral_add_measure (hSf_int M) (hSf_int (R u))]
      have heval_μ : ∀ (μ : Measure 𝕏) [IsFiniteMeasure μ],
          ∫ v in D2, W (u, v) ∂μ =
            S * (S + f u) * (S * μ.real D2 + ∫ v in D2, f v ∂μ) := fun μ _ ↦ by
        dsimp only [W]
        rw [integral_const_mul, integral_add (integrableOn_const (by simp)) (hf_int_on μ),
          MeasureTheory.setIntegral_const, smul_eq_mul]
        ring
      rw [heval_μ M, heval_μ (R u)]
      simp only [smul_eq_mul]
      field_simp [hSu_pos.ne']
    rw [setIntegral_congr_ae hD1 (Eventually.of_forall hinner)]
    have hpred_eq : mvpsPredictiveKernel θ ν R n xs = ENNReal.ofReal S⁻¹ • M := by
      rw [mvpsPredictiveKernel_apply_measure]
      have huniv : M Set.univ = ENNReal.ofReal S := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top M Set.univ), ← measureReal_def,
          mvpsUrnMeasure_real_univ hθ.le ν hR.isFiniteMeasure xs]
      rw [huniv, ENNReal.ofReal_inv_of_pos hS_pos]
    have hRD2_int : IntegrableOn (fun u ↦ (R u).real D2) D1 M := by
      rw [← integrable_indicator_iff hD1]
      refine Integrable.of_mem_Icc 0 K
        (((R.measurable_coe hD2).ennreal_toReal).indicator hD1).aemeasurable
        (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ D1
      · have := hR.isFiniteMeasure u
        simp only [Set.indicator_of_mem hu]
        exact ⟨measureReal_nonneg,
          (measureReal_mono (Set.subset_univ D2)).trans (hD1K u hu)⟩
      · simp [hu, hK]
    have hRf_int : IntegrableOn (fun u ↦ ∫ v in D2, f v ∂(R u)) D1 M := by
      rw [← integrable_indicator_iff hD1]
      have hm_Rf : Measurable fun u : 𝕏 ↦ ∫ v in D2, f v ∂(R u) :=
        measurable_setIntegral_replacement hR hD2 hf_meas
          (fun v ↦ (hR.measureReal_univ_pos v).le)
      refine Integrable.of_mem_Icc 0 (K * K) (hm_Rf.indicator hD1).aemeasurable
        (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ D1
      · have := hR.isFiniteMeasure u
        simp only [Set.indicator_of_mem hu]
        have h0 : 0 ≤ ∫ v in D2, f v ∂(R u) :=
          setIntegral_nonneg hD2 fun v _ ↦ (hR.measureReal_univ_pos v).le
        have hbd : ∫ v in D2, f v ∂(R u) ≤ K * K := by
          calc ∫ v in D2, f v ∂(R u) ≤ ∫ _ in D2, K ∂(R u) := by
                refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) hD2 hD2K
                rw [← integrable_indicator_iff hD2]
                exact Integrable.of_mem_Icc 0 K (hf_meas.indicator hD2).aemeasurable
                  (Eventually.of_forall fun v ↦ by
                    by_cases hv : v ∈ D2
                    · simp only [Set.indicator_of_mem hv]
                      exact ⟨(hR.measureReal_univ_pos v).le, hD2K v hv⟩
                    · simp [hv, hK])
            _ = K * (R u).real D2 := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ K * K := mul_le_mul_of_nonneg_left
                ((measureReal_mono (Set.subset_univ D2)).trans (hD1K u hu)) hK
        exact ⟨h0, hbd⟩
      · simp [hu, mul_nonneg hK hK]
    rw [hpred_eq, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hS_pos.le)]
    have hsum_int : IntegrableOn
        (fun u ↦ S * (R u).real D2 + ∫ v in D2, f v ∂(R u)) D1 M :=
      (hRD2_int.const_mul S).add hRf_int
    rw [integral_add (integrableOn_const (by simp)) (hsum_int.const_mul S),
      MeasureTheory.setIntegral_const, smul_eq_mul, integral_const_mul,
      integral_add (hRD2_int.const_mul S) hRf_int, integral_const_mul]
    simp only [smul_eq_mul]
    field_simp [hS_pos.ne']
    ring
  have hswap_J : ∫ p in A ×ˢ B, W p ∂(twoStepMeasure θ ν R xs) =
      ∫ p in B ×ˢ A, W p ∂(twoStepMeasure θ ν R xs) := by
    conv_lhs => rw [hsymm]
    rw [setIntegral_map (hA.prod hB) hW_meas.aestronglyMeasurable measurable_swap.aemeasurable]
    have hpre : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext ⟨u, v⟩; simp [and_comm]
    rw [hpre]
    refine setIntegral_congr_ae (hB.prod hA) (Eventually.of_forall fun ⟨u, v⟩ _ ↦ ?_)
    dsimp only [W, Prod.swap]
    ring
  rw [heval_J A B hA hB hAK hBK, heval_J B A hB hA hBK hAK] at hswap_J
  linarith

end SeparableSupportAndMasterIdentity

end Papers.arxiv_2305_10083
