module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2306_06715.Defs

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# History $\sigma$-Algebras, Iterate Independence, and $L^2$ Regularity for FedDec

Establishes the probabilistic independence and $L^2(\mu_P)$ regularity foundations for the
convergence analysis of FedDec (`arXiv:2306.06715v1`):
1. Two-variable Fubini/Tonelli conditional second-moment and orthogonality lemmas for independent
   random variables.
2. History $\sigma$-algebra measurability showing that at round $t$, `fedDecZ` is independent of
   fresh mini-batch draws $\xi_i^t$, `fedDecXHalfAt` is independent of the fresh mixing matrix
   $W^t$, and `fedDecX` is independent of fresh server samples $\mathcal{S}_t$.
3. Automatic $L^2(\mu_P)$ integrability of all FedDec iterates and stochastic gradients under
   $L$-smoothness and bounded local gradient variance, plus conditional Tonelli transfer of
   bounded-domain gradient energy bounds along bounded iterate trajectories.

## Main declarations

- **Independent Fubini/Tonelli utilities**:
  - `Papers.arxiv_2306_06715.memLp_two_of_indepFun_sub_sq_le`
  - `Papers.arxiv_2306_06715.integral_norm_sq_le_of_indepFun_mem`
  - `Papers.arxiv_2306_06715.integral_inner_eq_zero_of_indepFun`
- **Iterate independence**:
  - `Papers.arxiv_2306_06715.indepFun_fedDecZ_batch`
  - `Papers.arxiv_2306_06715.indepFun_fedDecZ_batch_pair`
  - `Papers.arxiv_2306_06715.indepFun_fedDecXHalfAt_mix`
  - `Papers.arxiv_2306_06715.indepFun_fedDecX_server`
  - `Papers.arxiv_2306_06715.indepFun_fedDecX_server_pair`
- **$L^2$ regularity & trajectory gradient energy**:
  - `Papers.arxiv_2306_06715.memLp_fedDec_iterates_of_bounded_var`
  - `Papers.arxiv_2306_06715.traj_grad_energy_le_of_mem_domain`

## Source correspondence

- `versions/arxiv/3_model_and_algorithm.tex` (Algorithm 1, lines 42–88, 127–130).
- `versions/arxiv/8_A2_proofs.tex` (lines 21–23, 105–106, 118–119, 157–162).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

/-! ### Section 1: Two-Variable `IndepFun` Fubini/Tonelli Expectations -/

section IndepFunFubini

private lemma memLp_finset_sum_ii {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μP) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma lintegral_enorm_sq_eq_ofReal_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μP) :
    ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μP = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂μP) := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μP :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [← Real.rpow_natCast ‖f ω‖ 2, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ofReal_norm]
  norm_cast

private lemma measurable_eval_fin_ii {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] {n : ℕ} :
    Measurable (fun p : (Fin n → α) × Fin n ↦ p.1 p.2) := by
  have heq : (fun p : (Fin n → α) × Fin n ↦ p.1 p.2) =
      fun p ↦ ∑ i : Fin n, ((Prod.snd ⁻¹' {i}) : Set ((Fin n → α) × Fin n)).indicator
        (fun q : (Fin n → α) × Fin n ↦ q.1 i) p := by
    ext ⟨x, j⟩
    rw [sum_eq_single j]
    · simp
    · intro i _ hi; simp [Set.indicator_of_notMem, hi.symm]
    · intro h; exact absurd (mem_univ _) h
  rw [heq]
  refine Finset.measurable_sum univ fun i _ ↦ ?_
  exact ((measurable_pi_apply i).comp measurable_fst).indicator
    (measurable_snd (measurableSet_singleton i))

/-- Conditional second-moment bound via Tonelli's theorem for independent random variables:
if `X ⟂ᵢ Y`, `h (X ·) ∈ L²`, `g x (Y ·) ∈ L²` for all `x`, and
`𝔼[‖g x (Y) - h x‖²] ≤ σSq` uniformly in `x`, then `g (X ·) (Y ·) ∈ L²` and
`𝔼[‖g (X) (Y) - h (X)‖²] ≤ σSq`. -/
theorem memLp_two_of_indepFun_sub_sq_le {Ω α β E : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} [IsProbabilityMeasure μP] [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μP) (hX : Measurable X) (hY : Measurable Y)
    {g : α → β → E} (hg : Measurable (Function.uncurry g)) {h : α → E} (hh : Measurable h)
    (hh_L2 : MemLp (fun ω ↦ h (X ω)) 2 μP) (hg_pt_L2 : ∀ x, MemLp (fun ω ↦ g x (Y ω)) 2 μP)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (hvar : ∀ x, ∫ ω, ‖g x (Y ω) - h x‖ ^ 2 ∂μP ≤ σSq) :
    MemLp (fun ω ↦ g (X ω) (Y ω)) 2 μP ∧ ∫ ω, ‖g (X ω) (Y ω) - h (X ω)‖ ^ 2 ∂μP ≤ σSq := by
  let diff : α × β → E := fun p ↦ g p.1 p.2 - h p.1
  have hdiff_meas : Measurable diff := hg.sub (hh.comp measurable_fst)
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hcomp_meas : Measurable (fun ω ↦ g (X ω) (Y ω) - h (X ω)) := hdiff_meas.comp hXY_meas
  have hmap_prod : μP.map (fun ω ↦ (X ω, Y ω)) = (μP.map X).prod (μP.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hlint_le : ∫⁻ ω, ‖g (X ω) (Y ω) - h (X ω)‖ₑ ^ (2 : ℝ) ∂μP ≤ ENNReal.ofReal σSq := by
    rw [← lintegral_map (f := fun p ↦ ‖diff p‖ₑ ^ (2 : ℝ))
      (hdiff_meas.eNorm.pow_const (2 : ℝ)) hXY_meas, hmap_prod,
      lintegral_prod _ (hdiff_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
    calc ∫⁻ x, ∫⁻ y, ‖diff (x, y)‖ₑ ^ (2 : ℝ) ∂(μP.map Y) ∂(μP.map X)
        ≤ ∫⁻ _x, ENNReal.ofReal σSq ∂(μP.map X) := by
          refine lintegral_mono fun x ↦ ?_
          have hgx_meas : Measurable (fun y ↦ ‖g x y - h x‖ₑ ^ (2 : ℝ)) :=
            ((hg.comp (measurable_const.prodMk measurable_id)).sub
              measurable_const).eNorm.pow_const (2 : ℝ)
          have hsub_x : MemLp (fun ω ↦ g x (Y ω) - h x) 2 μP :=
            (hg_pt_L2 x).sub (memLp_const (h x))
          rw [lintegral_map hgx_meas hY, lintegral_enorm_sq_eq_ofReal_integral_norm_sq hsub_x]
          exact ENNReal.ofReal_le_ofReal (hvar x)
      _ = ENNReal.ofReal σSq := by
          rw [lintegral_const, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
            measure_univ, mul_one]
  have hdiff_L2 : MemLp (fun ω ↦ g (X ω) (Y ω) - h (X ω)) 2 μP := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hcomp_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · have heq : (fun ω ↦ g (X ω) (Y ω)) = fun ω ↦ (g (X ω) (Y ω) - h (X ω)) + h (X ω) := by
      ext ω; abel
    rw [heq]; exact hdiff_L2.add hh_L2
  · rw [← ENNReal.ofReal_le_ofReal_iff hσ, ← lintegral_enorm_sq_eq_ofReal_integral_norm_sq hdiff_L2]
    exact hlint_le

/-- Conditional second-moment bound on an invariant set `D` via Tonelli's theorem:
if `X ⟂ᵢ Y`, `X ω ∈ D` for all `ω`, and `𝔼[‖g x (Y)‖²] ≤ G²` for every `x ∈ D`, then
`g (X ·) (Y ·) ∈ L²` and `𝔼[‖g (X) (Y)‖²] ≤ G²`. -/
theorem integral_norm_sq_le_of_indepFun_mem {Ω α β E : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} [IsProbabilityMeasure μP] [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {D : Set α} {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μP)
    (hX : Measurable X) (hX_mem : ∀ ω, X ω ∈ D) (hY : Measurable Y)
    {g : α → β → E} (hg : Measurable (Function.uncurry g))
    (hg_pt_L2 : ∀ x ∈ D, MemLp (fun ω ↦ g x (Y ω)) 2 μP)
    {G : ℝ} (henergy : ∀ x ∈ D, ∫ ω, ‖g x (Y ω)‖ ^ 2 ∂μP ≤ G ^ 2) :
    MemLp (fun ω ↦ g (X ω) (Y ω)) 2 μP ∧ ∫ ω, ‖g (X ω) (Y ω)‖ ^ 2 ∂μP ≤ G ^ 2 := by
  let Xsub : Ω → D := fun ω ↦ ⟨X ω, hX_mem ω⟩
  have hXsub_meas : Measurable Xsub := hX.subtype_mk
  have hval_Xsub : Subtype.val ∘ Xsub = X := rfl
  have hXsub_Y : IndepFun Xsub Y μP := by
    rw [IndepFun_iff_Indep] at hXY ⊢
    have hcomap : MeasurableSpace.comap Xsub inferInstance =
        MeasurableSpace.comap X inferInstance := by
      rw [← hval_Xsub, ← MeasurableSpace.comap_comp]
      rfl
    rwa [hcomap]
  let gsub : D → β → E := fun x y ↦ g x.1 y
  have hgsub_meas : Measurable (Function.uncurry gsub) :=
    hg.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hres := memLp_two_of_indepFun_sub_sq_le hXsub_Y hXsub_meas hY hgsub_meas
    (h := fun _ : D ↦ (0 : E)) measurable_const (memLp_const 0)
    (fun x ↦ hg_pt_L2 x.1 x.2) (sq_nonneg G)
    (fun x ↦ by simpa only [gsub, sub_zero] using henergy x.1 x.2)
  exact ⟨hres.1, by simpa only [gsub, Xsub, sub_zero] using hres.2⟩

/-- Zero-mean orthogonality via Fubini's theorem for independent random variables:
if `X ⟂ᵢ Y`, `u (X ·) ∈ L²`, `v (X ·) (Y ·) ∈ L²`, and `𝔼[v x (Y)] = 0` for every `x`, then
`⟪u (X ·), v (X ·) (Y ·)⟫` is integrable and has integral `0`. -/
theorem integral_inner_eq_zero_of_indepFun {Ω α β E : Type*} [MeasurableSpace Ω]
    {μP : Measure Ω} [IsProbabilityMeasure μP] [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μP) (hX : Measurable X) (hY : Measurable Y)
    {u : α → E} (hu : Measurable u) (hu_L2 : MemLp (fun ω ↦ u (X ω)) 2 μP)
    {v : α → β → E} (hv : Measurable (Function.uncurry v))
    (hv_L2 : MemLp (fun ω ↦ v (X ω) (Y ω)) 2 μP)
    (hv_pt_int : ∀ x, Integrable (fun ω ↦ v x (Y ω)) μP)
    (hv_zero : ∀ x, ∫ ω, v x (Y ω) ∂μP = 0) :
    Integrable (fun ω ↦ ⟪u (X ω), v (X ω) (Y ω)⟫) μP ∧
      ∫ ω, ⟪u (X ω), v (X ω) (Y ω)⟫ ∂μP = 0 := by
  have hu_sq := (memLp_two_iff_integrable_sq_norm hu_L2.aestronglyMeasurable).mp hu_L2
  have hv_sq := (memLp_two_iff_integrable_sq_norm hv_L2.aestronglyMeasurable).mp hv_L2
  let f : α × β → ℝ := fun p ↦ ⟪u p.1, v p.1 p.2⟫
  have hf_meas : Measurable f :=
    continuous_inner.measurable.comp ((hu.comp measurable_fst).prodMk hv)
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hint : Integrable (fun ω ↦ ⟪u (X ω), v (X ω) (Y ω)⟫) μP := by
    refine ((hu_sq.add hv_sq).div_const 2).mono' (hf_meas.comp hXY_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hcs := abs_real_inner_le_norm (u (X ω)) (v (X ω) (Y ω))
    have hsq : 0 ≤ (‖u (X ω)‖ - ‖v (X ω) (Y ω)‖) ^ 2 := sq_nonneg _
    nlinarith
  have hmap_prod : μP.map (fun ω ↦ (X ω, Y ω)) = (μP.map X).prod (μP.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hf_int_prod : Integrable f ((μP.map X).prod (μP.map Y)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hXY_meas.aemeasurable).mpr hint
  refine ⟨hint, ?_⟩
  rw [show ∫ ω, ⟪u (X ω), v (X ω) (Y ω)⟫ ∂μP = ∫ p, f p ∂(μP.map (fun ω ↦ (X ω, Y ω))) from
    (integral_map hXY_meas.aemeasurable hf_meas.aestronglyMeasurable).symm,
    hmap_prod, integral_prod f hf_int_prod]
  have hinner_zero : ∀ x : α, ∫ y, f (x, y) ∂(μP.map Y) = 0 := fun x ↦ by
    have hvx_meas : Measurable (fun y ↦ v x y) := hv.comp (measurable_const.prodMk measurable_id)
    have hvx_int : Integrable (fun y ↦ v x y) (μP.map Y) :=
      (integrable_map_measure hvx_meas.aestronglyMeasurable hY.aemeasurable).mpr (hv_pt_int x)
    change ∫ y, ⟪u x, v x y⟫ ∂(μP.map Y) = 0
    rw [integral_inner hvx_int (u x), integral_map hY.aemeasurable hvx_meas.aestronglyMeasurable,
      hv_zero x, inner_zero_right]
  simp [hinner_zero]

end IndepFunFubini

/-! ### Section 2: History $\sigma$-Algebras and Independence of FedDec Iterates -/

section IterateIndependence

variable {Ω Ξ : Type*} [MeasurableSpace Ξ] {d n K : ℕ}

@[instance_reducible]
private def randIdxSigma {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Fin n → Ω → Ξ} {S : ℕ → Fin K → Ω → Fin n}
    (idx : FedDecRandIdx n K) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fedDecRandFamily W ξ S idx) inferInstance

@[instance_reducible]
private def sigmaOfSet {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Fin n → Ω → Ξ} {S : ℕ → Fin K → Ω → Fin n}
    (A : Set (FedDecRandIdx n K)) : MeasurableSpace Ω :=
  ⨆ idx ∈ A, randIdxSigma (W := W) (ξ := ξ) (S := S) idx

private lemma sigmaOfSet_mono {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Fin n → Ω → Ξ} {S : ℕ → Fin K → Ω → Fin n}
    {A B : Set (FedDecRandIdx n K)} (hAB : A ⊆ B) :
    sigmaOfSet (W := W) (ξ := ξ) (S := S) A ≤ sigmaOfSet (W := W) (ξ := ξ) (S := S) B :=
  biSup_mono hAB

private lemma measurable_mix_wrt {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Fin n → Ω → Ξ} {S : ℕ → Fin K → Ω → Fin n}
    {A : Set (FedDecRandIdx n K)} {t : ℕ} (ht : FedDecRandIdx.mix t ∈ A) :
    Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A] (fun ω (i j : Fin n) ↦ W t ω i j) := by
  have h1 : Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A]
      (fedDecRandFamily W ξ S (.mix t)) :=
    (comap_measurable _).mono
      (le_biSup (fun idx ↦ randIdxSigma (W := W) (ξ := ξ) (S := S) idx) ht) le_rfl
  rw [fedDecRandFamily_mix] at h1
  exact measurable_down.comp h1

private lemma measurable_batch_wrt {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Fin n → Ω → Ξ} {S : ℕ → Fin K → Ω → Fin n}
    {A : Set (FedDecRandIdx n K)} {t : ℕ} {i : Fin n} (ht : FedDecRandIdx.batch t i ∈ A) :
    Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A] (ξ t i) := by
  have h1 : Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A]
      (fedDecRandFamily W ξ S (.batch t i)) :=
    (comap_measurable _).mono
      (le_biSup (fun idx ↦ randIdxSigma (W := W) (ξ := ξ) (S := S) idx) ht) le_rfl
  rwa [fedDecRandFamily_batch] at h1

private lemma measurable_server_wrt {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Fin n → Ω → Ξ} {S : ℕ → Fin K → Ω → Fin n}
    {A : Set (FedDecRandIdx n K)} {t : ℕ} {l : Fin K} (ht : FedDecRandIdx.server t l ∈ A) :
    Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A] (S t l) := by
  have h1 : Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A]
      (fedDecRandFamily W ξ S (.server t l)) :=
    (comap_measurable _).mono
      (le_biSup (fun idx ↦ randIdxSigma (W := W) (ξ := ξ) (S := S) idx) ht) le_rfl
  rw [fedDecRandFamily_server] at h1
  exact measurable_down.comp h1

private def histZSet (t : ℕ) : Set (FedDecRandIdx n K) :=
  {idx | match idx with | .mix s => s < t | .batch s _ => s < t | .server s _ => s ≤ t}

private def histXHalfSet (t : ℕ) : Set (FedDecRandIdx n K) :=
  {idx | match idx with | .mix s => s < t | .batch s _ => s ≤ t | .server s _ => s ≤ t}

private def histXSet (t : ℕ) : Set (FedDecRandIdx n K) :=
  {idx | match idx with | .mix s => s < t | .batch s _ => s < t | .server s _ => s < t}

private lemma histXSet_subset_histZSet (t : ℕ) :
    (histXSet (n := n) (K := K) t) ⊆ histZSet t := by
  intro idx hidx
  cases idx with
  | mix s => exact hidx
  | batch s i => exact hidx
  | server s l => exact le_of_lt (show s < t from hidx)

private lemma histZSet_subset_histXHalfSet (t : ℕ) :
    (histZSet (n := n) (K := K) t) ⊆ histXHalfSet t := by
  intro idx hidx
  cases idx with
  | mix s => exact hidx
  | batch s i => exact le_of_lt (show s < t from hidx)
  | server s l => exact hidx

private lemma histXHalfSet_subset_histXSet_succ (t : ℕ) :
    (histXHalfSet (n := n) (K := K) t) ⊆ histXSet (t + 1) := by
  intro idx hidx
  cases idx with
  | mix s => exact Nat.lt_succ_of_lt (show s < t from hidx)
  | batch s i => exact Nat.lt_succ_of_le (show s ≤ t from hidx)
  | server s l => exact Nat.lt_succ_of_le (show s ≤ t from hidx)

private lemma measurable_wrt_pi {ι α : Type*} [MeasurableSpace α] {m : MeasurableSpace Ω}
    {f : Ω → ι → α} (hf : ∀ i, Measurable[m] (fun ω ↦ f ω i)) :
    Measurable[m] f :=
  let _ : MeasurableSpace Ω := m
  measurable_pi_iff.mpr hf

private lemma measurable_wrt_prodMk {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : MeasurableSpace Ω} {f : Ω → α} {g : Ω → β}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ (f ω, g ω)) :=
  let _ : MeasurableSpace Ω := m
  hf.prodMk hg

private lemma measurable_wrt_sub {α : Type*} [MeasurableSpace α] [Sub α] [MeasurableSub₂ α]
    {m : MeasurableSpace Ω} {f g : Ω → α}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ f ω - g ω) :=
  let _ : MeasurableSpace Ω := m
  hf.sub hg

private lemma measurable_wrt_sum {ι α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] {m : MeasurableSpace Ω} (s : Finset ι) {f : ι → Ω → α}
    (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) :=
  let _ : MeasurableSpace Ω := m
  Finset.measurable_sum s hf

private lemma measurable_fedDecZ_and_fedDecX_wrt (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Fin n → Ω → Ξ) (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) :
    ∀ t : ℕ,
      Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) (histZSet t)]
        (fedDecZ H z₁ gradEst W ξ S η t) ∧
      Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) (histXSet t)]
        (fedDecX H z₁ gradEst W ξ S η t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · have heq : fedDecZ H z₁ gradEst W ξ S η 0 = fun _ _ ↦ z₁ :=
        funext fun ω ↦ funext (fedDecZ_zero H z₁ gradEst W ξ S η ω)
      rw [heq]; exact measurable_const
    · have heq : fedDecX H z₁ gradEst W ξ S η 0 = fun _ _ ↦ z₁ :=
        funext fun ω ↦ funext (fedDecX_zero H z₁ gradEst W ξ S η ω)
      rw [heq]; exact measurable_const
  | succ t ih =>
    cases t with
    | zero =>
      refine ⟨?_, ?_⟩
      · have heq : fedDecZ H z₁ gradEst W ξ S η 1 = fun _ _ ↦ z₁ :=
          funext fun ω ↦ funext (fedDecZ_one H z₁ gradEst W ξ S η ω)
        rw [heq]; exact measurable_const
      · have heq : fedDecX H z₁ gradEst W ξ S η 1 = fun _ _ ↦ z₁ :=
          funext fun ω ↦ funext (fedDecX_one H z₁ gradEst W ξ S η ω)
        rw [heq]; exact measurable_const
    | succ m =>
      let mXH := sigmaOfSet (W := W) (ξ := ξ) (S := S) (histXHalfSet (m + 1))
      let mX2 := sigmaOfSet (W := W) (ξ := ξ) (S := S) (histXSet (m + 2))
      let mZ2 := sigmaOfSet (W := W) (ξ := ξ) (S := S) (histZSet (m + 2))
      have hZ_prev : Measurable[mXH] (fedDecZ H z₁ gradEst W ξ S η (m + 1)) :=
        ih.1.mono (sigmaOfSet_mono (histZSet_subset_histXHalfSet (m + 1))) le_rfl
      have hXHalf : ∀ j : Fin n,
          Measurable[mXH] (fun ω ↦ fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω j) := fun j ↦ by
        simp only [fedDecXHalfAt_def]
        have hz_j : Measurable[mXH] (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η (m + 1) ω j) :=
          (measurable_pi_apply j).comp hZ_prev
        have hξ_j : Measurable[mXH] (ξ (m + 1) j) :=
          measurable_batch_wrt (show m + 1 ≤ m + 1 from le_rfl)
        exact measurable_wrt_sub hz_j
          ((continuous_const_smul (η (m + 1))).measurable.comp
            ((hgrad_meas j).comp (measurable_wrt_prodMk hz_j hξ_j)))
      have hX_succ : Measurable[mX2] (fedDecX H z₁ gradEst W ξ S η (m + 2)) := by
        refine measurable_wrt_pi fun i ↦ ?_
        have heqX : (fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω i) =
            fun ω ↦ ∑ j : Fin n, W (m + 1) ω i j •
              fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω j := by
          ext ω; rw [fedDecX_succ (H := H) z₁ gradEst W ξ S η (Nat.succ_pos m), fedDecMix_apply]
        rw [heqX]
        have hW_m : Measurable[mX2] (fun ω (r c : Fin n) ↦ W (m + 1) ω r c) :=
          measurable_mix_wrt (show m + 1 < m + 2 from Nat.lt_succ_self (m + 1))
        refine measurable_wrt_sum univ fun j _ ↦ ?_
        have hWij : Measurable[mX2] (fun ω ↦ W (m + 1) ω i j) :=
          (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hW_m)
        have hXH_j : Measurable[mX2] (fun ω ↦ fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω j) :=
          (hXHalf j).mono (sigmaOfSet_mono (histXHalfSet_subset_histXSet_succ (m + 1))) le_rfl
        exact continuous_smul.measurable.comp (measurable_wrt_prodMk hWij hXH_j)
      have hZ_succ : Measurable[mZ2] (fedDecZ H z₁ gradEst W ξ S η (m + 2)) := by
        have hX_in_Z : Measurable[mZ2] (fedDecX H z₁ gradEst W ξ S η (m + 2)) :=
          hX_succ.mono (sigmaOfSet_mono (histXSet_subset_histZSet (m + 2))) le_rfl
        have hstep : fedDecZ H z₁ gradEst W ξ S η (m + 2) = fun ω ↦
            fedDecBroadcast K H (fun l ↦ S (m + 2) l ω) (m + 2)
              (fedDecX H z₁ gradEst W ξ S η (m + 2) ω) :=
          funext (fedDecZ_succ (H := H) z₁ gradEst W ξ S η (Nat.succ_pos m))
        rw [hstep]
        refine measurable_wrt_pi fun i ↦ ?_
        by_cases hdvd : H ∣ m + 2
        · simp only [fedDecBroadcast_of_dvd _ hdvd]
          refine (continuous_const_smul (K : ℝ)⁻¹).measurable.comp
            (measurable_wrt_sum univ fun l _ ↦ ?_)
          have hS_l : Measurable[mZ2] (S (m + 2) l) :=
            measurable_server_wrt (show m + 2 ≤ m + 2 from le_rfl)
          exact measurable_eval_fin_ii.comp (measurable_wrt_prodMk hX_in_Z hS_l)
        · simp only [fedDecBroadcast_of_not_dvd _ hdvd]
          exact (measurable_pi_apply i).comp hX_in_Z
      exact ⟨hZ_succ, hX_succ⟩

private lemma measurable_fedDecXHalfAt_wrt (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    (W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Fin n → Ω → Ξ) (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ) (t : ℕ) :
    Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) (histXHalfSet t)]
      (fedDecXHalfAt H z₁ gradEst W ξ S η t) := by
  let mXH := sigmaOfSet (W := W) (ξ := ξ) (S := S) (histXHalfSet t)
  have hZ : Measurable[mXH] (fedDecZ H z₁ gradEst W ξ S η t) :=
    (measurable_fedDecZ_and_fedDecX_wrt H z₁ hgrad_meas W ξ S η t).1.mono
      (sigmaOfSet_mono (histZSet_subset_histXHalfSet t)) le_rfl
  refine measurable_wrt_pi fun i ↦ ?_
  simp only [fedDecXHalfAt_def]
  have hz_i : Measurable[mXH] (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η t ω i) :=
    (measurable_pi_apply i).comp hZ
  have hξ_i : Measurable[mXH] (ξ t i) := measurable_batch_wrt (show t ≤ t from le_rfl)
  exact measurable_wrt_sub hz_i
    ((continuous_const_smul (η t)).measurable.comp
      ((hgrad_meas i).comp (measurable_wrt_prodMk hz_i hξ_i)))

variable [MeasurableSpace Ω] {μP : Measure Ω}

private lemma randIdxSigma_le {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (idx : FedDecRandIdx n K) :
    randIdxSigma (W := W) (ξ := ξ) (S := S) idx ≤ ‹MeasurableSpace Ω› :=
  (measurable_fedDecRandFamily hW_meas hξ_meas hS_meas idx).comap_le

private lemma indepFun_of_sigmaOfSet_disjoint {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {A B : Set (FedDecRandIdx n K)} (hAB : Disjoint A B)
    {f : Ω → α} {g : Ω → β}
    (hf : Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A] f)
    (hg : Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) B] g) :
    IndepFun f g μP := by
  rw [IndepFun_iff_Indep]
  have hind : Indep (sigmaOfSet (W := W) (ξ := ξ) (S := S) A)
      (sigmaOfSet (W := W) (ξ := ξ) (S := S) B) μP :=
    indep_iSup_of_disjoint (randIdxSigma_le hW_meas hξ_meas hS_meas) h_indep.iIndep hAB
  exact indep_of_indep_of_le hind hf.comap_le hg.comap_le

/-- At round `t`, the iterate `fedDecZ ... t` is independent of the fresh mini-batch draw `ξ t i`.
-/
theorem indepFun_fedDecZ_batch (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP) (t : ℕ) (i : Fin n) :
    IndepFun (fedDecZ H z₁ gradEst W ξ S η t) (ξ t i) μP := by
  refine indepFun_of_sigmaOfSet_disjoint hW_meas hξ_meas hS_meas h_indep
    (A := histZSet t) (B := {FedDecRandIdx.batch t i}) ?_
    (measurable_fedDecZ_and_fedDecX_wrt H z₁ hgrad_meas W ξ S η t).1
    (measurable_batch_wrt (Set.mem_singleton _))
  rw [Set.disjoint_singleton_right]
  exact fun hmem ↦ lt_irrefl t hmem

/-- For distinct agents `i ≠ j`, the pair `(fedDecZ ... t, ξ t i)` is independent of `ξ t j`. -/
theorem indepFun_fedDecZ_batch_pair (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP) (t : ℕ)
    {i j : Fin n} (hij : i ≠ j) :
    IndepFun (fun ω ↦ (fedDecZ H z₁ gradEst W ξ S η t ω, ξ t i ω)) (ξ t j) μP := by
  let A : Set (FedDecRandIdx n K) := insert (FedDecRandIdx.batch t i) (histZSet t)
  have hZ : Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A]
      (fedDecZ H z₁ gradEst W ξ S η t) :=
    (measurable_fedDecZ_and_fedDecX_wrt H z₁ hgrad_meas W ξ S η t).1.mono
      (sigmaOfSet_mono (Set.subset_insert _ _)) le_rfl
  refine indepFun_of_sigmaOfSet_disjoint hW_meas hξ_meas hS_meas h_indep
    (A := A) (B := {FedDecRandIdx.batch t j}) ?_
    (measurable_wrt_prodMk hZ (measurable_batch_wrt (Set.mem_insert _ _)))
    (measurable_batch_wrt (Set.mem_singleton _))
  rw [Set.disjoint_singleton_right]
  rintro (heq | hmem)
  · injection heq with _ hji; exact hij hji.symm
  · exact lt_irrefl t hmem

/-- At round `t`, `fedDecXHalfAt ... t` is independent of the mixing matrix `W t`. -/
theorem indepFun_fedDecXHalfAt_mix (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP) (t : ℕ) :
    IndepFun (fedDecXHalfAt H z₁ gradEst W ξ S η t) (fun ω (i j : Fin n) ↦ W t ω i j) μP := by
  refine indepFun_of_sigmaOfSet_disjoint hW_meas hξ_meas hS_meas h_indep
    (A := histXHalfSet t) (B := {FedDecRandIdx.mix t}) ?_
    (measurable_fedDecXHalfAt_wrt H z₁ hgrad_meas W ξ S η t)
    (measurable_mix_wrt (Set.mem_singleton _))
  rw [Set.disjoint_singleton_right]
  exact fun hmem ↦ lt_irrefl t hmem

/-- At round `t`, `fedDecX ... t` is independent of the server sample `S t l`. -/
theorem indepFun_fedDecX_server (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP) (t : ℕ) (l : Fin K) :
    IndepFun (fedDecX H z₁ gradEst W ξ S η t) (S t l) μP := by
  refine indepFun_of_sigmaOfSet_disjoint hW_meas hξ_meas hS_meas h_indep
    (A := histXSet t) (B := {FedDecRandIdx.server t l}) ?_
    (measurable_fedDecZ_and_fedDecX_wrt H z₁ hgrad_meas W ξ S η t).2
    (measurable_server_wrt (Set.mem_singleton _))
  rw [Set.disjoint_singleton_right]
  exact fun hmem ↦ lt_irrefl t hmem

/-- For distinct server slots `l₁ ≠ l₂`, `(fedDecX ... t, S t l₁)` is independent of `S t l₂`. -/
theorem indepFun_fedDecX_server_pair (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP) (t : ℕ)
    {l₁ l₂ : Fin K} (hl : l₁ ≠ l₂) :
    IndepFun (fun ω ↦ (fedDecX H z₁ gradEst W ξ S η t ω, S t l₁ ω)) (S t l₂) μP := by
  let A : Set (FedDecRandIdx n K) := insert (FedDecRandIdx.server t l₁) (histXSet t)
  have hX : Measurable[sigmaOfSet (W := W) (ξ := ξ) (S := S) A]
      (fedDecX H z₁ gradEst W ξ S η t) :=
    (measurable_fedDecZ_and_fedDecX_wrt H z₁ hgrad_meas W ξ S η t).2.mono
      (sigmaOfSet_mono (Set.subset_insert _ _)) le_rfl
  refine indepFun_of_sigmaOfSet_disjoint hW_meas hξ_meas hS_meas h_indep
    (A := A) (B := {FedDecRandIdx.server t l₂}) ?_
    (measurable_wrt_prodMk hX (measurable_server_wrt (Set.mem_insert _ _)))
    (measurable_server_wrt (Set.mem_singleton _))
  rw [Set.disjoint_singleton_right]
  rintro (heq | hmem)
  · injection heq with _ hl21; exact hl hl21.symm
  · exact lt_irrefl t hmem

end IterateIndependence

/-! ### Section 3: Automatic $L^2(\mu_P)$ Regularity and Trajectory Gradient Energy -/

section IterateMemLp

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μP : Measure Ω} {d n K : ℕ}

/-- Composition of an `L`-Lipschitz gradient map with an $L^2(\mu_P)$ random vector stays in
$L^2(\mu_P)$ on a finite measure space. -/
theorem memLp_gradient_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsFiniteMeasure μP] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) {Z : Ω → E} (hZ : MemLp Z 2 μP) :
    MemLp (fun ω ↦ g (Z ω)) 2 μP := by
  have hdom : ∀ ω : Ω, ‖g (Z ω)‖ ≤ ‖g 0‖ + L * ‖Z ω‖ := fun ω ↦ by
    have htri : ‖g (Z ω)‖ ≤ ‖g (Z ω) - g 0‖ + ‖g 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g (Z ω) - g 0) (g 0)
    have hlip := hf.lipschitz (Z ω) 0
    rw [sub_zero] at hlip
    linarith
  exact ((memLp_const ‖g 0‖).add (hZ.norm.const_mul L)).mono'
    (hf.continuous_grad.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Filter.Eventually.of_forall hdom)

/-- Under Assumption 1 ($L$-smoothness and bounded local stochastic gradient variance) together with
doubly-stochastic mixing matrices and mutually independent randomness `fedDecRandFamily W ξ S`,
every FedDec iterate `fedDecZ t · i`, `fedDecX t · i`, and stochastic gradient
`gradEst i (fedDecZ t · i) (ξ t i ·)` automatically belongs to $L^2(\mu_P)$ for all `t`. -/
theorem memLp_fedDec_iterates_of_bounded_var [IsProbabilityMeasure μP]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2) :
    ∀ t : ℕ,
      (∀ i : Fin n, MemLp (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η t ω i) 2 μP) ∧
      (∀ i : Fin n, MemLp (fun ω ↦ fedDecX H z₁ gradEst W ξ S η t ω i) 2 μP) ∧
      (1 ≤ t → ∀ i : Fin n,
        MemLp (fun ω ↦ gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)) 2 μP) := by
  have hm := measurable_fedDecZ_and_fedDecX H z₁ hgrad_meas hW_meas hξ_meas hS_meas η
  have hgrad_from_Z : ∀ t, 1 ≤ t →
      (∀ i : Fin n, MemLp (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η t ω i) 2 μP) →
      ∀ i : Fin n,
        MemLp (fun ω ↦ gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)) 2 μP := by
    intro t ht hZ_L2 i
    have hind_i := (indepFun_fedDecZ_batch H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep t
      i).comp (measurable_pi_apply i) measurable_id
    exact (memLp_two_of_indepFun_sub_sq_le hind_i ((measurable_pi_apply i).comp (hm t).1)
      (hξ_meas t i) (hgrad_meas i) (hF_smooth i).continuous_grad.measurable
      (memLp_gradient_comp (hF_smooth i) (hZ_L2 i)) (hgrad_pt_L2 t ht i)
      (sq_nonneg (σ i)) (hgrad_var t ht i)).1
  intro t
  induction t with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun h0 ↦ absurd h0 (by omega)⟩
    · simp only [fedDecZ_zero]; exact memLp_const z₁
    · simp only [fedDecX_zero]; exact memLp_const z₁
  | succ t ih =>
    cases t with
    | zero =>
      have hZ1 : ∀ i : Fin n, MemLp (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η 1 ω i) 2 μP := by
        intro i; simp only [fedDecZ_one]; exact memLp_const z₁
      have hX1 : ∀ i : Fin n, MemLp (fun ω ↦ fedDecX H z₁ gradEst W ξ S η 1 ω i) 2 μP := by
        intro i; simp only [fedDecX_one]; exact memLp_const z₁
      exact ⟨hZ1, hX1, fun ht1 ↦ hgrad_from_Z 1 ht1 hZ1⟩
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hXHalf_L2 : ∀ i : Fin n, MemLp (fun ω ↦
          fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω i) 2 μP := fun i ↦ by
        simp only [fedDecXHalfAt_def]
        exact (ih.1 i).sub ((ih.2.2 hm1 i).const_smul (η (m + 1)))
      have hX_L2 : ∀ i : Fin n,
          MemLp (fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω i) 2 μP := fun i ↦ by
        have hdom : ∀ ω : Ω, ‖fedDecX H z₁ gradEst W ξ S η (m + 2) ω i‖ ≤
            ∑ j : Fin n, ‖fedDecXHalfAt H z₁ gradEst W ξ S η (m + 1) ω j‖ := fun ω ↦ by
          rw [fedDecX_succ (H := H) z₁ gradEst W ξ S η hm1, fedDecMix_apply]
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg
            (nonneg_of_mem_doublyStochastic (hW_ds (m + 1) hm1 ω))]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (le_one_of_mem_doublyStochastic (hW_ds (m + 1) hm1 ω))
        exact (memLp_finset_sum_ii univ fun j _ ↦ (hXHalf_L2 j).norm).mono'
          ((measurable_pi_apply i).comp (hm (m + 2)).2).aestronglyMeasurable
          (Filter.Eventually.of_forall hdom)
      have hZ_L2 : ∀ i : Fin n,
          MemLp (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η (m + 2) ω i) 2 μP := fun i ↦ by
        by_cases hdvd : H ∣ m + 2
        · have hdom : ∀ ω : Ω, ‖fedDecZ H z₁ gradEst W ξ S η (m + 2) ω i‖ ≤
              (K : ℝ)⁻¹ * ∑ _l : Fin K, ∑ j : Fin n,
                ‖fedDecX H z₁ gradEst W ξ S η (m + 2) ω j‖ := fun ω ↦ by
            rw [fedDecZ_succ (H := H) z₁ gradEst W ξ S η hm1, fedDecBroadcast_of_dvd _ hdvd,
              norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ ?_))
              (inv_nonneg.mpr (Nat.cast_nonneg K))
            exact single_le_sum (fun j _ ↦ norm_nonneg _) (mem_univ (S (m + 2) l ω))
          exact ((memLp_finset_sum_ii univ fun _ _ ↦
            memLp_finset_sum_ii univ fun j _ ↦ (hX_L2 j).norm).const_mul _).mono'
              ((measurable_pi_apply i).comp (hm (m + 2)).1).aestronglyMeasurable
              (Filter.Eventually.of_forall hdom)
        · have heq : (fun ω ↦ fedDecZ H z₁ gradEst W ξ S η (m + 2) ω i) =
              fun ω ↦ fedDecX H z₁ gradEst W ξ S η (m + 2) ω i := by
            ext ω
            rw [fedDecZ_succ (H := H) z₁ gradEst W ξ S η hm1, fedDecBroadcast_of_not_dvd _ hdvd]
          rw [heq]; exact hX_L2 i
      exact ⟨hZ_L2, hX_L2, fun ht2 ↦ hgrad_from_Z (m + 2) ht2 hZ_L2⟩

/-- Conditional Tonelli transfer of the bounded-energy assumption (`3_model_and_algorithm.tex:80-88`
and `8_A2_proofs.tex:118-119`): if all FedDec iterates `fedDecZ ... t ω i` stay in a set `D` on
which `𝔼[‖gradEst i x (ξ t i)‖²] ≤ G²`, then along the trajectory
`𝔼[‖gradEst i (fedDecZ ... t · i) (ξ t i ·)‖²] ≤ G²`. -/
theorem traj_grad_energy_le_of_mem_domain [IsProbabilityMeasure μP]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    {t : ℕ} (i : Fin n)
    (hz_mem : ∀ ω, fedDecZ H z₁ gradEst W ξ S η t ω i ∈ D)
    (hgrad_pt_L2 : ∀ x ∈ D, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_energy : ∀ x ∈ D, ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2) :
    ∫ ω, ‖gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2 := by
  have hZ_meas := measurable_fedDecZ H z₁ hgrad_meas hW_meas hξ_meas hS_meas η t
  have hind_i := (indepFun_fedDecZ_batch H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep t
    i).comp (measurable_pi_apply i) measurable_id
  exact (integral_norm_sq_le_of_indepFun_mem hind_i ((measurable_pi_apply i).comp hZ_meas)
    hz_mem (hξ_meas t i) (hgrad_meas i) hgrad_pt_L2 hgrad_energy).2

end IterateMemLp

end Papers.arxiv_2306_06715
