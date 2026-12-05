module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngkyu Lee, Jongho Park, Chang-Ock Lee,
   "Balanced Group Convolution: An Improved Group Convolution Based on Approximability
   Estimates", arXiv:2310.12461 (v1), https://arxiv.org/abs/2310.12461v1, DOI:
   https://doi.org/10.1007/s10044-025-01542-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12461.Defs
public import Papers.arxiv_2310_12461.YoungInequality

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximability Estimates for Group Convolution and Balanced Group Convolution

Formalizes the expected squared `ℓ²` approximability definitions (`\eqref{eqn:app_err}`),
the group convolution approximability estimates, the intergroup mean
variance identity (`\eqref{thm2:2}`), the balanced group convolution approximability estimates,
and the bound comparisons from Section 3.2 of Lee, Park, and Lee
(`arXiv:2310.12461v1`).

## Main declarations

- `groupConvExpectedSqErr`, `groupConvApproxGivenWeights`, `groupConvApproximability`:
  approximability of group convolution relative to standard convolution (`\eqref{eqn:app_err}`).
- `balancedGroupConvExpectedSqErr`, `balancedGroupConvApproxGivenWeights`,
  `balancedGroupConvApproximability`: approximability of balanced group convolution.
- `groupConvApproximability_le_of_data` and `groupConvApproximability_le_of_input`:
  approximability bounds for group convolution.
- `expectation_sub_intergroupMean_norm_sq`, `expectation_intergroupMean_norm_sq`,
  `expectation_sub_intergroupMean_norm_sq_le`: intergroup mean variance identities
  (`\eqref{thm2:2}`).
- `balancedGroupConvApproximability_le_of_data` and `balancedGroupConvApproximability_le_of_input`:
  improved approximability bounds for balanced group convolution.
- `input_bound_le_data_bound_gc`, `input_bound_le_data_bound_bgc`,
  `bgc_bound_le_gc_bound_data`, `bgc_bound_le_gc_bound_input`: bound comparisons.

## Source correspondence

- `elsarticle-template-harv.tex` (`\eqref{eqn:app_err}`, `\eqref{thm1:2}`, `\eqref{thm2:2}`).
-/

namespace Papers.arxiv_2310_12461

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

public section

/-- Expected squared `ℓ²` approximation error `𝔼_x[‖W₀ x - W_{gp} x‖²]` between a fixed
standard convolution `W₀` and a group convolution `W_{gp}` (`\eqref{eqn:app_err}`). -/
noncomputable def groupConvExpectedSqErr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D)
    (Wgp : GroupConvWeights N mN nN K) : ℝ :=
  ∫ ω, ‖stdConvApply spec W₀ (x ω) - groupConvApply spec Wgp (x ω)‖ ^ 2 ∂P

/-- Definition-unfolding equation for `groupConvExpectedSqErr`. -/
theorem groupConvExpectedSqErr_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D)
    (Wgp : GroupConvWeights N mN nN K) :
    groupConvExpectedSqErr P spec W₀ x Wgp =
      ∫ ω, ‖stdConvApply spec W₀ (x ω) - groupConvApply spec Wgp (x ω)‖ ^ 2 ∂P := by
  unfold groupConvExpectedSqErr; rfl

/-- Best expected squared `ℓ²` group-convolution approximation error
`inf_{W_{gp}} 𝔼_x[‖W₀ x - W_{gp} x‖²]` for a fixed standard convolution `W₀`. -/
noncomputable def groupConvApproxGivenWeights {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D) : ℝ :=
  ⨅ Wgp : GroupConvWeights N mN nN K, groupConvExpectedSqErr P spec W₀ x Wgp

/-- Definition-unfolding equation for `groupConvApproxGivenWeights`. -/
theorem groupConvApproxGivenWeights_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D) :
    groupConvApproxGivenWeights P spec W₀ x =
      ⨅ Wgp : GroupConvWeights N mN nN K, groupConvExpectedSqErr P spec W₀ x Wgp := by
  unfold groupConvApproxGivenWeights; rfl

/-- Approximability `𝔼_W[inf_{W_{gp}} 𝔼_x[‖W x - W_{gp} x‖²]]` of group convolution relative to
standard convolution (`\eqref{eqn:app_err}`). -/
noncomputable def groupConvApproximability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W : Ω → StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D) : ℝ :=
  ∫ ω, groupConvApproxGivenWeights P spec (W ω) x ∂P

/-- Definition-unfolding equation for `groupConvApproximability`. -/
theorem groupConvApproximability_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W : Ω → StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D) :
    groupConvApproximability P spec W x =
      ∫ ω, groupConvApproxGivenWeights P spec (W ω) x ∂P := by
  unfold groupConvApproximability; rfl

/-- Expected squared `ℓ²` approximation error `𝔼_x[‖W₀ x - W_{bal} x‖²]` between a fixed
standard convolution `W₀` and a balanced group convolution `W_{bal}` (`\eqref{eqn:app_err}`). -/
noncomputable def balancedGroupConvExpectedSqErr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D)
    (Wbal : BalancedGroupConvWeights N mN nN K) : ℝ :=
  ∫ ω, ‖stdConvApply spec W₀ (x ω) - balancedGroupConvApply spec Wbal (x ω)‖ ^ 2 ∂P

/-- Definition-unfolding equation for `balancedGroupConvExpectedSqErr`. -/
theorem balancedGroupConvExpectedSqErr_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D)
    (Wbal : BalancedGroupConvWeights N mN nN K) :
    balancedGroupConvExpectedSqErr P spec W₀ x Wbal =
      ∫ ω, ‖stdConvApply spec W₀ (x ω) - balancedGroupConvApply spec Wbal (x ω)‖ ^ 2 ∂P := by
  unfold balancedGroupConvExpectedSqErr; rfl

/-- Best expected squared `ℓ²` balanced-group-convolution approximation error
`inf_{W_{bal}} 𝔼_x[‖W₀ x - W_{bal} x‖²]` for a fixed standard convolution `W₀`. -/
noncomputable def balancedGroupConvApproxGivenWeights {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D) : ℝ :=
  ⨅ Wbal : BalancedGroupConvWeights N mN nN K,
    balancedGroupConvExpectedSqErr P spec W₀ x Wbal

/-- Definition-unfolding equation for `balancedGroupConvApproxGivenWeights`. -/
theorem balancedGroupConvApproxGivenWeights_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D) :
    balancedGroupConvApproxGivenWeights P spec W₀ x =
      ⨅ Wbal : BalancedGroupConvWeights N mN nN K,
        balancedGroupConvExpectedSqErr P spec W₀ x Wbal := by
  unfold balancedGroupConvApproxGivenWeights; rfl

/-- Approximability `𝔼_W[inf_{W_{bal}} 𝔼_x[‖W x - W_{bal} x‖²]]` of balanced group convolution
relative to standard convolution (`\eqref{eqn:app_err}`). -/
noncomputable def balancedGroupConvApproximability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W : Ω → StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D) : ℝ :=
  ∫ ω, balancedGroupConvApproxGivenWeights P spec (W ω) x ∂P

/-- Definition-unfolding equation for `balancedGroupConvApproximability`. -/
theorem balancedGroupConvApproximability_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W : Ω → StdConvWeights (N * mN) (N * nN) K)
    (x : Ω → MultiChannelVec (N * nN) D) :
    balancedGroupConvApproximability P spec W x =
      ∫ ω, balancedGroupConvApproxGivenWeights P spec (W ω) x ∂P := by
  unfold balancedGroupConvApproximability; rfl

end

private lemma continuous_sum_finset_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum]; exact h1.add h2

private lemma memLp_finset_sum_local {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun ω ↦ ∑ j ∈ insert i s, f j ω) = fun ω ↦ f i ω + ∑ j ∈ s, f j ω := by
      ext ω; exact Finset.sum_insert hi
    rw [hsum]; exact h1.add h2

private def offDiagIdx {N : ℕ} (hN : 1 ≤ N) (k : Fin N) (a : Fin (N - 1)) : Fin N :=
  let eN : Fin ((N - 1) + 1) ≃ Fin N := finCongr (Nat.sub_add_cancel hN)
  eN ((eN.symm k).succAbove a)

private lemma offDiagIdx_injective {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    Function.Injective (offDiagIdx hN k) := by
  intro a b hab
  dsimp only [offDiagIdx] at hab
  exact Fin.succAbove_right_inj.mp ((finCongr (Nat.sub_add_cancel hN)).injective hab)

private lemma offDiagIdx_ne {N : ℕ} (hN : 1 ≤ N) (k : Fin N) (a : Fin (N - 1)) :
    offDiagIdx hN k a ≠ k := by
  intro h
  let eN : Fin ((N - 1) + 1) ≃ Fin N := finCongr (Nat.sub_add_cancel hN)
  have h1 : eN ((eN.symm k).succAbove a) = eN (eN.symm k) :=
    h.trans (eN.apply_symm_apply k).symm
  exact Fin.succAbove_ne _ a (eN.injective h1)

private lemma image_offDiagIdx_eq_erase {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    Finset.univ.image (offDiagIdx hN k) = Finset.univ.erase k := by
  ext l
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨a, rfl⟩; exact offDiagIdx_ne hN k a
  · intro hne
    let eN : Fin ((N - 1) + 1) ≃ Fin N := finCongr (Nat.sub_add_cancel hN)
    rcases Fin.exists_succAbove_eq (fun h ↦ hne (eN.symm.injective h)) with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    dsimp only [offDiagIdx]; rw [ha, Equiv.apply_symm_apply]

private lemma sum_erase_eq_sum_offDiagIdx {M : Type*} [AddCommMonoid M] {N : ℕ}
    (hN : 1 ≤ N) (k : Fin N) (f : Fin N → M) :
    ∑ l ∈ Finset.univ.erase k, f l = ∑ a : Fin (N - 1), f (offDiagIdx hN k a) := by
  rw [← image_offDiagIdx_eq_erase hN k,
    Finset.sum_image (fun a _ b _ hab ↦ offDiagIdx_injective hN k hab)]

private def offDiagWeights {N mN nN K : ℕ} (hN : 1 ≤ N)
    (W₀ : StdConvWeights (N * mN) (N * nN) K) (k : Fin N) :
    StdConvWeights mN ((N - 1) * nN) K :=
  fun r idx ↦
    let p := finProdFinEquiv.symm idx
    groupBlock W₀ k (offDiagIdx hN k p.1) r p.2

private def offDiagSlice {N nN D : ℕ} (hN : 1 ≤ N)
    (v : MultiChannelVec (N * nN) D) (k : Fin N) :
    MultiChannelVec ((N - 1) * nN) D :=
  WithLp.toLp 2 fun idx : Fin ((N - 1) * nN) ↦
    let p := finProdFinEquiv.symm idx
    (groupSlice (offDiagIdx hN k p.1) v).ofLp p.2

private lemma stdConvApply_offDiagWeights_offDiagSlice {D K N mN nN : ℕ} (hN : 1 ≤ N)
    (spec : ConvKernelSpec D K) (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (v : MultiChannelVec (N * nN) D) (k : Fin N) :
    stdConvApply spec (offDiagWeights hN W₀ k) (offDiagSlice hN v k) =
      ∑ l ∈ Finset.univ.erase k, stdConvApply spec (groupBlock W₀ k l) (groupSlice l v) := by
  ext r d
  rw [sum_erase_eq_sum_offDiagIdx hN]
  simp only [stdConvApply_apply, offDiagWeights, offDiagSlice, WithLp.ofLp_sum, Finset.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Equiv.symm_apply_apply]

private lemma paramNormSq_offDiagWeights {N mN nN K : ℕ} (hN : 1 ≤ N)
    (W₀ : StdConvWeights (N * mN) (N * nN) K) (k : Fin N) :
    paramNormSq (offDiagWeights hN W₀ k) =
      ∑ l ∈ Finset.univ.erase k, paramNormSq (groupBlock W₀ k l) := by
  rw [sum_erase_eq_sum_offDiagIdx hN, paramNormSq_def]
  simp_rw [paramNormSq_def]
  have hrow : ∀ r : Fin mN,
      (∑ idx : Fin ((N - 1) * nN), ‖offDiagWeights hN W₀ k r idx‖ ^ 2) =
      ∑ a : Fin (N - 1), ∑ s : Fin nN, ‖groupBlock W₀ k (offDiagIdx hN k a) r s‖ ^ 2 := by
    intro r
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [offDiagWeights, Equiv.symm_apply_apply]
  simp_rw [hrow]
  rw [Finset.sum_comm]

private lemma norm_sq_offDiagSlice {N nN D : ℕ} (hN : 1 ≤ N)
    (v : MultiChannelVec (N * nN) D) (k : Fin N) :
    ‖offDiagSlice hN v k‖ ^ 2 = ∑ l ∈ Finset.univ.erase k, ‖groupSlice l v‖ ^ 2 := by
  rw [sum_erase_eq_sum_offDiagIdx hN, PiLp.norm_sq_eq_of_L2]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [offDiagSlice, Equiv.symm_apply_apply]

private lemma measurable_offDiagWeights {Ω : Type*} [MeasurableSpace Ω] {N mN nN K : ℕ}
    (hN : 1 ≤ N) {W : Ω → StdConvWeights (N * mN) (N * nN) K} (hmW : Measurable W)
    (k : Fin N) : Measurable (fun ω ↦ offDiagWeights hN (W ω) k) := by
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun idx ↦ ?_
  let p := finProdFinEquiv.symm idx
  have hfun : (fun ω ↦ offDiagWeights hN (W ω) k r idx) =
      fun ω ↦ W ω (finProdFinEquiv (k, r)) (finProdFinEquiv (offDiagIdx hN k p.1, p.2)) := by
    ext ω; simp only [offDiagWeights, groupBlock_apply, p]
  rw [hfun]
  exact (measurable_pi_apply (finProdFinEquiv (offDiagIdx hN k p.1, p.2))).comp
    ((measurable_pi_apply (finProdFinEquiv (k, r))).comp hmW)

private lemma measurable_offDiagSlice {Ω : Type*} [MeasurableSpace Ω] {N nN D : ℕ}
    (hN : 1 ≤ N) {x : Ω → MultiChannelVec (N * nN) D} (hmx : Measurable x) (k : Fin N) :
    Measurable (fun ω ↦ offDiagSlice hN (x ω) k) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun idx ↦ ?_)
  let p := finProdFinEquiv.symm idx
  have hfun : (fun c : Ω ↦
      let q := finProdFinEquiv.symm idx
      (groupSlice (offDiagIdx hN k q.1) (x c)).ofLp q.2) =
      fun ω ↦ (x ω).ofLp (finProdFinEquiv (offDiagIdx hN k p.1, p.2)) := by
    ext ω; simp only [groupSlice_apply, p]
  rw [hfun]
  exact (measurable_pi_apply (finProdFinEquiv (offDiagIdx hN k p.1, p.2))).comp
    ((PiLp.continuous_ofLp 2 _).measurable.comp hmx)

private lemma memLp_offDiagWeights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N mN nN K : ℕ} (hN : 1 ≤ N) {W : Ω → StdConvWeights (N * mN) (N * nN) K}
    (hW_mem : ∀ i j, MemLp (fun ω ↦ W ω i j) 2 P) (k : Fin N) (r : Fin mN)
    (idx : Fin ((N - 1) * nN)) :
    MemLp (fun ω ↦ offDiagWeights hN (W ω) k r idx) 2 P := by
  let p := finProdFinEquiv.symm idx
  have hfun : (fun ω ↦ offDiagWeights hN (W ω) k r idx) =
      fun ω ↦ W ω (finProdFinEquiv (k, r)) (finProdFinEquiv (offDiagIdx hN k p.1, p.2)) := by
    ext ω; simp only [offDiagWeights, groupBlock_apply, p]
  rw [hfun]
  exact hW_mem (finProdFinEquiv (k, r)) (finProdFinEquiv (offDiagIdx hN k p.1, p.2))

private lemma memLp_offDiagSlice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N nN D : ℕ} (hN : 1 ≤ N) {x : Ω → MultiChannelVec (N * nN) D}
    (hx_mem : ∀ j, MemLp (fun ω ↦ (x ω).ofLp j) 2 P) (k : Fin N)
    (idx : Fin ((N - 1) * nN)) :
    MemLp (fun ω ↦ (offDiagSlice hN (x ω) k).ofLp idx) 2 P := by
  let p := finProdFinEquiv.symm idx
  have hfun : (fun ω ↦ (offDiagSlice hN (x ω) k).ofLp idx) =
      fun ω ↦ (x ω).ofLp (finProdFinEquiv (offDiagIdx hN k p.1, p.2)) := by
    ext ω; simp only [offDiagSlice, groupSlice_apply, p]
  rw [hfun]
  exact hx_mem (finProdFinEquiv (offDiagIdx hN k p.1, p.2))

private lemma identDistrib_offDiagSlice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N nN D : ℕ} (hN : 1 ≤ N) {x : Ω → MultiChannelVec (N * nN) D}
    (hx_id : ∀ j₁ j₂, IdentDistrib (fun ω ↦ (x ω).ofLp j₁) (fun ω ↦ (x ω).ofLp j₂) P P)
    (k : Fin N) (idx₁ idx₂ : Fin ((N - 1) * nN)) :
    IdentDistrib (fun ω ↦ (offDiagSlice hN (x ω) k).ofLp idx₁)
      (fun ω ↦ (offDiagSlice hN (x ω) k).ofLp idx₂) P P := by
  let p₁ := finProdFinEquiv.symm idx₁
  let p₂ := finProdFinEquiv.symm idx₂
  have h1 : (fun ω ↦ (offDiagSlice hN (x ω) k).ofLp idx₁) =
      fun ω ↦ (x ω).ofLp (finProdFinEquiv (offDiagIdx hN k p₁.1, p₁.2)) := by
    ext ω; simp only [offDiagSlice, groupSlice_apply, p₁]
  have h2 : (fun ω ↦ (offDiagSlice hN (x ω) k).ofLp idx₂) =
      fun ω ↦ (x ω).ofLp (finProdFinEquiv (offDiagIdx hN k p₂.1, p₂.2)) := by
    ext ω; simp only [offDiagSlice, groupSlice_apply, p₂]
  rw [h1, h2]
  exact hx_id _ _

private lemma indepFun_offDiagWeights_offDiagSlice {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N mN nN K D : ℕ} (hN : 1 ≤ N)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hind : IndepFun W x P) (k : Fin N) :
    IndepFun (fun ω ↦ offDiagWeights hN (W ω) k) (fun ω ↦ offDiagSlice hN (x ω) k) P :=
  hind.comp (measurable_offDiagWeights hN measurable_id k)
    (measurable_offDiagSlice hN measurable_id k)

private lemma inputAssumptions_offDiagWeights {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N mN nN K : ℕ} (hN : 1 ≤ N)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K}
    (hinp : InputAssumptions P W) (k : Fin N) :
    InputAssumptions P (fun ω ↦ offDiagWeights hN (W ω) k) where
  indep_W := by
    let g : Fin mN × Fin ((N - 1) * nN) → Fin (N * mN) × Fin (N * nN) := fun q ↦
      let p := finProdFinEquiv.symm q.2
      (finProdFinEquiv (k, q.1), finProdFinEquiv (offDiagIdx hN k p.1, p.2))
    have hg : Function.Injective g := by
      intro q₁ q₂ hq
      have h1 := finProdFinEquiv.injective (congrArg Prod.fst hq)
      have h2 := finProdFinEquiv.injective (congrArg Prod.snd hq)
      have h2_fst : offDiagIdx hN k (finProdFinEquiv.symm q₁.2).1 =
          offDiagIdx hN k (finProdFinEquiv.symm q₂.2).1 := congrArg Prod.fst h2
      have h2_snd : (finProdFinEquiv.symm q₁.2).2 = (finProdFinEquiv.symm q₂.2).2 :=
        congrArg (Prod.snd : Fin N × Fin nN → Fin nN) h2
      have hp : finProdFinEquiv.symm q₁.2 = finProdFinEquiv.symm q₂.2 :=
        Prod.ext (offDiagIdx_injective hN k h2_fst) h2_snd
      exact Prod.ext (congrArg Prod.snd h1) (finProdFinEquiv.symm.injective hp)
    have hfun : (fun (ij : Fin mN × Fin ((N - 1) * nN)) (ω : Ω) ↦
        offDiagWeights hN (W ω) k ij.1 ij.2) =
        fun ij ω ↦ W ω (g ij).1 (g ij).2 := by
      ext ij ω; simp only [offDiagWeights, groupBlock_apply, g]
    rw [hfun]
    exact hinp.indep_W.precomp hg
  identDistrib_W r₁ idx₁ r₂ idx₂ := by
    let p₁ := finProdFinEquiv.symm idx₁
    let p₂ := finProdFinEquiv.symm idx₂
    have h1 : (fun ω ↦ offDiagWeights hN (W ω) k r₁ idx₁) =
        fun ω ↦ W ω (finProdFinEquiv (k, r₁)) (finProdFinEquiv (offDiagIdx hN k p₁.1, p₁.2)) := by
      ext ω; simp only [offDiagWeights, groupBlock_apply, p₁]
    have h2 : (fun ω ↦ offDiagWeights hN (W ω) k r₂ idx₂) =
        fun ω ↦ W ω (finProdFinEquiv (k, r₂)) (finProdFinEquiv (offDiagIdx hN k p₂.1, p₂.2)) := by
      ext ω; simp only [offDiagWeights, groupBlock_apply, p₂]
    rw [h1, h2]
    exact hinp.identDistrib_W _ _ _ _
  zero_mean_W r idx := by
    let p := finProdFinEquiv.symm idx
    have h1 : (fun ω ↦ offDiagWeights hN (W ω) k r idx) =
        fun ω ↦ W ω (finProdFinEquiv (k, r)) (finProdFinEquiv (offDiagIdx hN k p.1, p.2)) := by
      ext ω; simp only [offDiagWeights, groupBlock_apply, p]
    rw [h1]
    exact hinp.zero_mean_W _ _

private lemma integral_paramNormSq_groupBlock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N mN nN K : ℕ} {W : Ω → StdConvWeights (N * mN) (N * nN) K}
    (hW_mem : ∀ i j, MemLp (fun ω ↦ W ω i j) 2 P)
    (hW_id : ∀ i₁ j₁ i₂ j₂, IdentDistrib (fun ω ↦ W ω i₁ j₁) (fun ω ↦ W ω i₂ j₂) P P)
    (k l : Fin N) :
    ∫ ω, paramNormSq (groupBlock (W ω) k l) ∂P =
      (1 / (N : ℝ) ^ 2) * ∫ ω, paramNormSq (W ω) ∂P := by
  by_cases hN0 : N = 0
  · subst hN0; exact Fin.elim0 k
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hint_blk : ∀ a b : Fin N, Integrable (fun ω ↦ paramNormSq (groupBlock (W ω) a b)) P := by
    intro a b; simp_rw [paramNormSq_def, groupBlock_apply]
    exact integrable_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ (hW_mem _ _).integrable_norm_pow'
  have hblock_eq : ∀ a b : Fin N,
      ∫ ω, paramNormSq (groupBlock (W ω) a b) ∂P =
        ∫ ω, paramNormSq (groupBlock (W ω) k l) ∂P := by
    intro a b; simp_rw [paramNormSq_def, groupBlock_apply]
    rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
        (hW_mem _ _).integrable_norm_pow',
      integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
        (hW_mem _ _).integrable_norm_pow']
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ (hW_mem _ _).integrable_norm_pow',
      integral_finsetSum _ fun s _ ↦ (hW_mem _ _).integrable_norm_pow']
    exact Finset.sum_congr rfl fun s _ ↦
      ((hW_id _ _ _ _).comp (continuous_norm.pow 2).measurable).integral_eq
  have hsum : ∫ ω, paramNormSq (W ω) ∂P =
      (N : ℝ) ^ 2 * ∫ ω, paramNormSq (groupBlock (W ω) k l) ∂P := by
    simp_rw [paramNormSq_eq_sum_blocks]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_blk a b]
    simp_rw [integral_finsetSum _ fun b _ ↦ hint_blk _ b, hblock_eq]
    simp [Finset.sum_const, Finset.card_univ, sq, mul_assoc]
  rw [hsum]; field_simp [hN_pos.ne']

private lemma integral_norm_sq_groupSlice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N nN D : ℕ} {x : Ω → MultiChannelVec (N * nN) D}
    (hx_mem : ∀ j, MemLp (fun ω ↦ (x ω).ofLp j) 2 P)
    (hx_id : ∀ j₁ j₂, IdentDistrib (fun ω ↦ (x ω).ofLp j₁) (fun ω ↦ (x ω).ofLp j₂) P P)
    (l : Fin N) :
    ∫ ω, ‖groupSlice l (x ω)‖ ^ 2 ∂P = (1 / (N : ℝ)) * ∫ ω, ‖x ω‖ ^ 2 ∂P := by
  by_cases hN0 : N = 0
  · subst hN0; exact Fin.elim0 l
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have heq : ∀ b : Fin N, (fun ω ↦ ‖groupSlice b (x ω)‖ ^ 2) =
      fun ω ↦ ∑ r : Fin nN, ‖(x ω).ofLp (finProdFinEquiv (b, r))‖ ^ 2 := by
    intro b; ext ω; rw [PiLp.norm_sq_eq_of_L2]; simp [groupSlice_apply]
  have hsl_eq : ∀ a : Fin N,
      ∫ ω, ‖groupSlice a (x ω)‖ ^ 2 ∂P = ∫ ω, ‖groupSlice l (x ω)‖ ^ 2 ∂P := by
    intro a
    rw [heq a, heq l,
      integral_finsetSum _ fun r _ ↦ (hx_mem _).integrable_norm_pow',
      integral_finsetSum _ fun r _ ↦ (hx_mem _).integrable_norm_pow']
    exact Finset.sum_congr rfl fun r _ ↦
      ((hx_id _ _).comp (continuous_norm.pow 2).measurable).integral_eq
  have hsum : ∫ ω, ‖x ω‖ ^ 2 ∂P = (N : ℝ) * ∫ ω, ‖groupSlice l (x ω)‖ ^ 2 ∂P := by
    simp_rw [norm_sq_eq_sum_groups]
    rw [integral_finsetSum _ fun a _ ↦ by
      rw [heq a]; exact integrable_finsetSum _ fun r _ ↦ (hx_mem _).integrable_norm_pow']
    simp_rw [hsl_eq]; simp [Finset.sum_const, Finset.card_univ]
  rw [hsum]; field_simp [hN_pos.ne']

private lemma integral_paramNormSq_offDiagWeights {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N mN nN K : ℕ} (hN : 1 ≤ N)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K}
    (hW_mem : ∀ i j, MemLp (fun ω ↦ W ω i j) 2 P)
    (hW_id : ∀ i₁ j₁ i₂ j₂, IdentDistrib (fun ω ↦ W ω i₁ j₁) (fun ω ↦ W ω i₂ j₂) P P)
    (k : Fin N) :
    ∫ ω, paramNormSq (offDiagWeights hN (W ω) k) ∂P =
      (((N : ℝ) - 1) / (N : ℝ) ^ 2) * ∫ ω, paramNormSq (W ω) ∂P := by
  simp_rw [paramNormSq_offDiagWeights hN]
  rw [integral_finsetSum _ fun l _ ↦ by
    simp_rw [paramNormSq_def, groupBlock_apply]
    exact integrable_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ (hW_mem _ _).integrable_norm_pow']
  simp_rw [integral_paramNormSq_groupBlock P hW_mem hW_id k]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  ring

private lemma integral_norm_sq_offDiagSlice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N nN D : ℕ} (hN : 1 ≤ N)
    {x : Ω → MultiChannelVec (N * nN) D}
    (hx_mem : ∀ j, MemLp (fun ω ↦ (x ω).ofLp j) 2 P)
    (hx_id : ∀ j₁ j₂, IdentDistrib (fun ω ↦ (x ω).ofLp j₁) (fun ω ↦ (x ω).ofLp j₂) P P)
    (k : Fin N) :
    ∫ ω, ‖offDiagSlice hN (x ω) k‖ ^ 2 ∂P =
      (((N : ℝ) - 1) / (N : ℝ)) * ∫ ω, ‖x ω‖ ^ 2 ∂P := by
  simp_rw [norm_sq_offDiagSlice hN]
  rw [integral_finsetSum _ fun l _ ↦ by
    have heq : (fun ω ↦ ‖groupSlice l (x ω)‖ ^ 2) =
        fun ω ↦ ∑ r : Fin nN, ‖(x ω).ofLp (finProdFinEquiv (l, r))‖ ^ 2 := by
      ext ω; rw [PiLp.norm_sq_eq_of_L2]; simp [groupSlice_apply]
    rw [heq]; exact integrable_finsetSum _ fun r _ ↦ (hx_mem _).integrable_norm_pow']
  simp_rw [integral_norm_sq_groupSlice P hx_mem hx_id]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  ring

private def diagGroupWeights {N mN nN K : ℕ}
    (W₀ : StdConvWeights (N * mN) (N * nN) K) : GroupConvWeights N mN nN K :=
  fun k ↦ groupBlock W₀ k k

private lemma norm_sq_stdConvApply_sub_diag {D K N mN nN : ℕ} (hN : 1 ≤ N)
    (spec : ConvKernelSpec D K) (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (v : MultiChannelVec (N * nN) D) :
    ‖stdConvApply spec W₀ v - groupConvApply spec (diagGroupWeights W₀) v‖ ^ 2 =
      ∑ k : Fin N, ‖stdConvApply spec (offDiagWeights hN W₀ k) (offDiagSlice hN v k)‖ ^ 2 := by
  rw [norm_sq_eq_sum_groups]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : groupSlice k (stdConvApply spec W₀ v - groupConvApply spec (diagGroupWeights W₀) v) =
      groupSlice k (stdConvApply spec W₀ v) -
        groupSlice k (groupConvApply spec (diagGroupWeights W₀) v) := by
    ext r d; simp only [groupSlice_apply, WithLp.ofLp_sub, Pi.sub_apply]
  rw [hsub, stdConvApply_groupSlice, groupConvApply_groupSlice, diagGroupWeights,
    stdConvApply_offDiagWeights_offDiagSlice hN,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k), add_sub_cancel_right]

private lemma continuous_stdConvApply_pair_local {D K m n : ℕ} (spec : ConvKernelSpec D K) :
    Continuous (fun p : StdConvWeights m n K × MultiChannelVec n D ↦
      stdConvApply spec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d ↦ ?_)
  have heq : (fun p : StdConvWeights m n K × MultiChannelVec n D ↦
      ((stdConvApply spec p.1 p.2).ofLp i).ofLp d) =
      fun p ↦ ∑ j : Fin n, ∑ k : Fin K,
        paramMatrix spec (p.2.ofLp j) d k * (p.1 i j).ofLp k := by
    ext p; rw [stdConvApply_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ convKernelSpec_op_apply spec (p.1 i j) (p.2.ofLp j) d
  rw [heq]
  refine continuous_sum_finset_local Finset.univ fun j _ ↦
    continuous_sum_finset_local Finset.univ fun k _ ↦ ?_
  have hlin : Continuous (fun u : ChannelVec D ↦ paramMatrix spec u d k) := by
    have h1 : (fun u : ChannelVec D ↦ paramMatrix spec u d k) =
        fun u ↦ (spec.op (EuclideanSpace.single k 1) u).ofLp d := by
      ext u; exact paramMatrix_apply spec u d k
    rw [h1]
    exact (continuous_apply d).comp ((PiLp.continuous_ofLp 2 _).comp
      (LinearMap.continuous_of_finiteDimensional (spec.op (EuclideanSpace.single k 1))))
  exact (hlin.comp ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))).mul
    ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))))

private lemma continuous_groupConvApply_diag_pair {D K N mN nN : ℕ}
    (spec : ConvKernelSpec D K) :
    Continuous (fun p : StdConvWeights (N * mN) (N * nN) K × MultiChannelVec (N * nN) D ↦
      groupConvApply spec (diagGroupWeights p.1) p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  let q := finProdFinEquiv.symm idx
  have heq : (fun p : StdConvWeights (N * mN) (N * nN) K × MultiChannelVec (N * nN) D ↦
      (groupConvApply spec (diagGroupWeights p.1) p.2).ofLp idx) =
      fun p ↦ (stdConvApply spec (diagGroupWeights p.1 q.1) (groupSlice q.1 p.2)).ofLp q.2 := by
    ext p; rw [← Equiv.apply_symm_apply finProdFinEquiv idx, ← groupSlice_apply,
      groupConvApply_groupSlice]
  rw [heq]
  have hblk : Continuous (fun w : StdConvWeights (N * mN) (N * nN) K ↦
      diagGroupWeights w q.1) :=
    continuous_pi fun r ↦ continuous_pi fun s ↦ by
      have hfun : (fun w : StdConvWeights (N * mN) (N * nN) K ↦ diagGroupWeights w q.1 r s) =
          fun w ↦ w (finProdFinEquiv (q.1, r)) (finProdFinEquiv (q.1, s)) := by
        ext w d; exact congrArg (·.ofLp d) (groupBlock_apply w q.1 q.1 r s)
      rw [hfun]; exact (continuous_apply _).comp (continuous_apply _)
  have hsl : Continuous (fun v : MultiChannelVec (N * nN) D ↦ groupSlice q.1 v) := by
    have hfun : (fun v : MultiChannelVec (N * nN) D ↦ groupSlice q.1 v) =
        fun v ↦ WithLp.toLp 2 fun s : Fin nN ↦ v.ofLp (finProdFinEquiv (q.1, s)) := by
      ext v s d; exact congrArg (·.ofLp d) (groupSlice_apply q.1 v s)
    rw [hfun]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦
      (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))
  exact (continuous_apply q.2).comp ((PiLp.continuous_ofLp 2 _).comp
    ((continuous_stdConvApply_pair_local spec).comp
      ((hblk.comp continuous_fst).prodMk (hsl.comp continuous_snd))))

private lemma integrable_paramNormSq_local {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {m n K : ℕ} {W : Ω → StdConvWeights m n K}
    (hW_mem : ∀ i j, MemLp (fun ω ↦ W ω i j) 2 P) :
    Integrable (fun ω ↦ paramNormSq (W ω)) P := by
  simp_rw [paramNormSq_def]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hW_mem i j).integrable_norm_pow'

private lemma integrable_norm_sq_local {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {n D : ℕ} {x : Ω → MultiChannelVec n D}
    (hx_mem : ∀ j, MemLp (fun ω ↦ (x ω).ofLp j) 2 P) :
    Integrable (fun ω ↦ ‖x ω‖ ^ 2) P := by
  have heq : (fun ω ↦ ‖x ω‖ ^ 2) = fun ω ↦ ∑ j : Fin n, ‖(x ω).ofLp j‖ ^ 2 := by
    ext ω; exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ChannelVec D) (x ω)
  rw [heq]; exact integrable_finsetSum _ fun j _ ↦ (hx_mem j).integrable_norm_pow'

private lemma measurable_paramNormSq_local {m n K : ℕ} :
    Measurable (fun w : StdConvWeights m n K ↦ paramNormSq w) := by
  have heq : (fun w : StdConvWeights m n K ↦ paramNormSq w) =
      fun w ↦ ∑ i : Fin m, ∑ j : Fin n, ‖w i j‖ ^ 2 := by
    ext w; exact paramNormSq_def w
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      (continuous_norm.pow 2).measurable.comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma integral_approx_le_diag_offDiag_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {y : Ω → MultiChannelVec (N * nN) D}
    (hmW : Measurable W) (hmy : Measurable y)
    (hW_mem : ∀ i j, MemLp (fun ω ↦ W ω i j) 2 P)
    (hy_mem : ∀ j, MemLp (fun ω ↦ (y ω).ofLp j) 2 P)
    (hind_Wy : IndepFun W y P) (hN : 1 ≤ N)
    {approx : StdConvWeights (N * mN) (N * nN) K → ℝ}
    (happrox_nonneg : ∀ W₀, 0 ≤ approx W₀)
    (happrox_le : ∀ W₀, approx W₀ ≤ groupConvExpectedSqErr P spec W₀ y (diagGroupWeights W₀)) :
    ∫ ω, approx (W ω) ∂P ≤
      ∑ k : Fin N,
        ∫ ω, ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2 ∂P := by
  let Φ : StdConvWeights (N * mN) (N * nN) K × MultiChannelVec (N * nN) D → ℝ :=
    fun p ↦ ‖stdConvApply spec p.1 p.2 - groupConvApply spec (diagGroupWeights p.1) p.2‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    ((continuous_stdConvApply_pair_local spec).sub
      (continuous_groupConvApply_diag_pair spec)).norm.pow 2
  have hΦ_le : ∀ p, Φ p ≤ (K : ℝ) * (N : ℝ) * paramNormSq p.1 * ‖p.2‖ ^ 2 := by
    intro p; dsimp only [Φ]; rw [norm_sq_stdConvApply_sub_diag hN]
    calc ∑ k : Fin N,
          ‖stdConvApply spec (offDiagWeights hN p.1 k) (offDiagSlice hN p.2 k)‖ ^ 2
        ≤ ∑ k : Fin N,
            (K : ℝ) * paramNormSq (offDiagWeights hN p.1 k) * ‖offDiagSlice hN p.2 k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ young_conv_norm_sq_le spec _ _
      _ ≤ ∑ k : Fin N, (K : ℝ) * paramNormSq p.1 * ‖offDiagSlice hN p.2 k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hblk_le : paramNormSq (offDiagWeights hN p.1 k) ≤ paramNormSq p.1 := by
            rw [paramNormSq_offDiagWeights hN, paramNormSq_eq_sum_blocks]
            calc ∑ l ∈ Finset.univ.erase k, paramNormSq (groupBlock p.1 k l)
                ≤ ∑ l : Fin N, paramNormSq (groupBlock p.1 k l) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    (fun _ _ _ ↦ paramNormSq_nonneg _)
              _ ≤ ∑ a : Fin N, ∑ l : Fin N, paramNormSq (groupBlock p.1 a l) :=
                  Finset.single_le_sum
                    (f := fun a : Fin N ↦ ∑ l : Fin N, paramNormSq (groupBlock p.1 a l))
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ paramNormSq_nonneg _)
                    (Finset.mem_univ k)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hblk_le (Nat.cast_nonneg K)) (sq_nonneg _)
      _ = (K : ℝ) * paramNormSq p.1 * ∑ k : Fin N, ‖offDiagSlice hN p.2 k‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (K : ℝ) * (N : ℝ) * paramNormSq p.1 * ‖p.2‖ ^ 2 := by
          have hsum_sl : ∑ k : Fin N, ‖offDiagSlice hN p.2 k‖ ^ 2 ≤ (N : ℝ) * ‖p.2‖ ^ 2 := by
            have hk_le : ∀ k : Fin N, ‖offDiagSlice hN p.2 k‖ ^ 2 ≤ ‖p.2‖ ^ 2 := by
              intro k
              rw [norm_sq_offDiagSlice hN, norm_sq_eq_sum_groups]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun l : Fin N ↦ ‖groupSlice l p.2‖ ^ 2)
                (Finset.erase_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
            calc ∑ k : Fin N, ‖offDiagSlice hN p.2 k‖ ^ 2
                ≤ ∑ _k : Fin N, ‖p.2‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hk_le k
              _ = (N : ℝ) * ‖p.2‖ ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc (K : ℝ) * paramNormSq p.1 * ∑ k : Fin N, ‖offDiagSlice hN p.2 k‖ ^ 2
              ≤ (K : ℝ) * paramNormSq p.1 * ((N : ℝ) * ‖p.2‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_sl
                  (mul_nonneg (Nat.cast_nonneg K) (paramNormSq_nonneg p.1))
            _ = (K : ℝ) * (N : ℝ) * paramNormSq p.1 * ‖p.2‖ ^ 2 := by ring
  have hint_Φ : Integrable (fun ω ↦ Φ (W ω, y ω)) P := by
    have hind_norm : IndepFun (fun ω ↦ paramNormSq (W ω)) (fun ω ↦ ‖y ω‖ ^ 2) P :=
      hind_Wy.comp measurable_paramNormSq_local (continuous_norm.pow 2).measurable
    have hdom : Integrable (fun ω ↦ ((K : ℝ) * (N : ℝ)) * (paramNormSq (W ω) * ‖y ω‖ ^ 2)) P :=
      (hind_norm.integrable_mul (integrable_paramNormSq_local P hW_mem)
        (integrable_norm_sq_local P hy_mem)).const_mul ((K : ℝ) * (N : ℝ))
    refine Integrable.mono' hdom
      (hΦ_cont.measurable.comp (hmW.prodMk hmy)).aestronglyMeasurable ?_
    filter_upwards with ω; rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [hΦ_le (W ω, y ω)]
  have hmap_prod : P.map (fun ω ↦ (W ω, y ω)) = (P.map W).prod (P.map y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmW.aemeasurable hmy.aemeasurable).mp hind_Wy
  have hint_Φ_prod : Integrable Φ ((P.map W).prod (P.map y)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hΦ_cont.measurable.aestronglyMeasurable
      (hmW.prodMk hmy).aemeasurable).mpr hint_Φ
  have hslice_eq : (fun ω ↦ ∫ ω', Φ (W ω, y ω') ∂P) = fun ω ↦ ∫ v, Φ (W ω, v) ∂(P.map y) := by
    ext ω
    exact (integral_map hmy.aemeasurable
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable).symm
  have houter_int : Integrable (fun ω ↦ ∫ ω', Φ (W ω, y ω') ∂P) P := by
    rw [hslice_eq]
    exact (integrable_map_measure hint_Φ_prod.integral_prod_left.aestronglyMeasurable
      hmW.aemeasurable).mp hint_Φ_prod.integral_prod_left
  have hfubini : ∫ ω, ∫ ω', Φ (W ω, y ω') ∂P ∂P = ∫ ω, Φ (W ω, y ω) ∂P := by
    rw [hslice_eq,
      ← integral_map hmW.aemeasurable hint_Φ_prod.integral_prod_left.aestronglyMeasurable,
      ← integral_prod Φ hint_Φ_prod, ← hmap_prod,
      integral_map (hmW.prodMk hmy).aemeasurable hΦ_cont.measurable.aestronglyMeasurable]
  have hout_sum : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦
        ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2) P := by
    intro k _
    have hind := (indepFun_offDiagWeights_offDiagSlice hN hind_Wy k).comp
      measurable_paramNormSq_local (continuous_norm.pow 2).measurable
    have hdom : Integrable (fun ω ↦
        (K : ℝ) * (paramNormSq (offDiagWeights hN (W ω) k) *
          ‖offDiagSlice hN (y ω) k‖ ^ 2)) P :=
      (hind.integrable_mul (integrable_paramNormSq_local P (memLp_offDiagWeights hN hW_mem k))
        (integrable_norm_sq_local P (memLp_offDiagSlice hN hy_mem k))).const_mul (K : ℝ)
    have haesm : AEStronglyMeasurable (fun ω ↦
        ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2) P :=
      (((continuous_stdConvApply_pair_local spec).norm.pow 2).measurable.comp
        ((measurable_offDiagWeights hN hmW k).prodMk
          (measurable_offDiagSlice hN hmy k))).aestronglyMeasurable
    refine Integrable.mono' hdom haesm ?_
    filter_upwards with ω; rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [young_conv_norm_sq_le spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)]
  calc ∫ ω, approx (W ω) ∂P
      ≤ ∫ ω, ∫ ω', Φ (W ω, y ω') ∂P ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ happrox_nonneg (W ω)) houter_int
          (ae_of_all _ fun ω ↦ happrox_le (W ω))
    _ = ∫ ω, Φ (W ω, y ω) ∂P := hfubini
    _ = ∫ ω, ∑ k : Fin N,
          ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2 ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ norm_sq_stdConvApply_sub_diag hN spec (W ω) (y ω))
    _ = ∑ k : Fin N,
          ∫ ω, ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2 ∂P :=
        integral_finsetSum _ hout_sum

private lemma offDiag_sum_le_of_coeff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {y : Ω → MultiChannelVec (N * nN) D}
    (hW_mem : ∀ i j, MemLp (fun ω ↦ W ω i j) 2 P)
    (hy_mem : ∀ j, MemLp (fun ω ↦ (y ω).ofLp j) 2 P)
    (hW_id : ∀ i₁ j₁ i₂ j₂, IdentDistrib (fun ω ↦ W ω i₁ j₁) (fun ω ↦ W ω i₂ j₂) P P)
    (hy_id : ∀ j₁ j₂, IdentDistrib (fun ω ↦ (y ω).ofLp j₁) (fun ω ↦ (y ω).ofLp j₂) P P)
    (hN : 0 < N) (C : ℝ)
    (hterm : ∀ k : Fin N,
      ∫ ω, ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2 ∂P ≤
        C * (∫ ω, paramNormSq (offDiagWeights hN (W ω) k) ∂P) *
          (∫ ω, ‖offDiagSlice hN (y ω) k‖ ^ 2 ∂P)) :
    (∑ k : Fin N,
      ∫ ω, ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2 ∂P) ≤
      C * (N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) ^ 2) * (((N : ℝ) - 1) / (N : ℝ)) *
        (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖y ω‖ ^ 2 ∂P) := by
  have hN1 : 1 ≤ N := hN
  calc ∑ k : Fin N,
        ∫ ω, ‖stdConvApply spec (offDiagWeights hN1 (W ω) k) (offDiagSlice hN1 (y ω) k)‖ ^ 2 ∂P
      ≤ ∑ _k : Fin N,
          C * ((((N : ℝ) - 1) / (N : ℝ) ^ 2) * ∫ ω, paramNormSq (W ω) ∂P) *
            ((((N : ℝ) - 1) / (N : ℝ)) * ∫ ω, ‖y ω‖ ^ 2 ∂P) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := hterm k
        rw [integral_paramNormSq_offDiagWeights P hN1 hW_mem hW_id k,
          integral_norm_sq_offDiagSlice P hN1 hy_mem hy_id k] at hk
        exact hk
    _ = C * (N : ℝ) * (((N : ℝ) - 1) / (N : ℝ) ^ 2) * (((N : ℝ) - 1) / (N : ℝ)) *
          (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖y ω‖ ^ 2 ∂P) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma offDiag_sum_le_of_data {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {y : Ω → MultiChannelVec (N * nN) D}
    (hmW : Measurable W) (hmy : Measurable y)
    (hW_mem : ∀ i j, MemLp (fun ω ↦ W ω i j) 2 P)
    (hy_mem : ∀ j, MemLp (fun ω ↦ (y ω).ofLp j) 2 P)
    (hW_id : ∀ i₁ j₁ i₂ j₂, IdentDistrib (fun ω ↦ W ω i₁ j₁) (fun ω ↦ W ω i₂ j₂) P P)
    (hy_id : ∀ j₁ j₂, IdentDistrib (fun ω ↦ (y ω).ofLp j₁) (fun ω ↦ (y ω).ofLp j₂) P P)
    (hind_Wy : IndepFun W y P) (hN : 0 < N) :
    (∑ k : Fin N,
      ∫ ω, ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2 ∂P) ≤
      (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 *
        (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖y ω‖ ^ 2 ∂P) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (offDiag_sum_le_of_coeff P spec hW_mem hy_mem hW_id hy_id hN (K : ℝ) fun k ↦
    young_conv_expectation_le P spec
      (measurable_offDiagWeights hN hmW k) (measurable_offDiagSlice hN hmy k)
      (memLp_offDiagWeights hN hW_mem k) (memLp_offDiagSlice hN hy_mem k)
      (indepFun_offDiagWeights_offDiagSlice hN hind_Wy k)).trans_eq ?_
  field_simp [hN_pos.ne']

private lemma offDiag_sum_le_of_input {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {y : Ω → MultiChannelVec (N * nN) D}
    (hmW : Measurable W) (hmy : Measurable y)
    (hW_mem : ∀ i j, MemLp (fun ω ↦ W ω i j) 2 P)
    (hy_mem : ∀ j, MemLp (fun ω ↦ (y ω).ofLp j) 2 P)
    (hW_id : ∀ i₁ j₁ i₂ j₂, IdentDistrib (fun ω ↦ W ω i₁ j₁) (fun ω ↦ W ω i₂ j₂) P P)
    (hy_id : ∀ j₁ j₂, IdentDistrib (fun ω ↦ (y ω).ofLp j₁) (fun ω ↦ (y ω).ofLp j₂) P P)
    (hind_Wy : IndepFun W y P) (hinp : InputAssumptions P W)
    (hN2 : 2 ≤ N) (hnN : 0 < nN) :
    (∑ k : Fin N,
      ∫ ω, ‖stdConvApply spec (offDiagWeights (by omega : 1 ≤ N) (W ω) k)
        (offDiagSlice (by omega : 1 ≤ N) (y ω) k)‖ ^ 2 ∂P) ≤
      ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) *
        (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖y ω‖ ^ 2 ∂P) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnN_pos : (0 : ℝ) < (nN : ℝ) := Nat.cast_pos.mpr hnN
  have hNm1_ne : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2; linarith
  refine (offDiag_sum_le_of_coeff P spec hW_mem hy_mem hW_id hy_id (by omega)
    ((K : ℝ) / (((N - 1) * nN : ℕ) : ℝ)) fun k ↦
    young_conv_improved_expectation_le P spec
      (measurable_offDiagWeights hN1 hmW k) (measurable_offDiagSlice hN1 hmy k)
      (memLp_offDiagWeights hN1 hW_mem k) (memLp_offDiagSlice hN1 hy_mem k)
      (inputAssumptions_offDiagWeights hN1 hinp k) (identDistrib_offDiagSlice hN1 hy_id k)
      (indepFun_offDiagWeights_offDiagSlice hN1 hind_Wy k)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_one]
  field_simp [hN_pos.ne', hnN_pos.ne', hNm1_ne]

public section

/-- Approximability estimate for group convolution under Assumption 3.1:
`𝔼_W[inf_{W_{gp}} 𝔼_x[‖W x - W_{gp} x‖²]] ≤ K (1 - 1/N)² 𝔼[‖W‖_{par}²] 𝔼[‖x‖²]`. -/
theorem groupConvApproximability_le_of_data {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hdata : DataAssumptions P W x) (hN : 0 < N) :
    groupConvApproximability P spec W x ≤
      (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 *
        (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
  refine (integral_approx_le_diag_offDiag_sum P spec hdata.measurable_W hdata.measurable_x
    hdata.memLp_W hdata.memLp_x hdata.indep_W_x hN
    (fun W₀ ↦ le_ciInf (f := groupConvExpectedSqErr P spec W₀ x)
      fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun W₀ ↦ ciInf_le ⟨0, by rintro _ ⟨Wgp, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
      (diagGroupWeights W₀))).trans ?_
  exact offDiag_sum_le_of_data P spec hdata.measurable_W hdata.measurable_x
    hdata.memLp_W hdata.memLp_x hdata.identDistrib_W hdata.identDistrib_x hdata.indep_W_x hN

/-- Improved approximability estimate for group convolution under Assumptions 3.1 and 3.2:
`𝔼_W[inf_{W_{gp}} 𝔼_x[‖W x - W_{gp} x‖²]] ≤ (K / n) (1 - 1/N) 𝔼[‖W‖_{par}²] 𝔼[‖x‖²]`. -/
theorem groupConvApproximability_le_of_input {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hdata : DataAssumptions P W x) (hinp : InputAssumptions P W)
    (hN : 0 < N) (hnN : 0 < nN) :
    groupConvApproximability P spec W x ≤
      ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) *
        (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
  by_cases hN1_eq : N = 1
  · subst hN1_eq
    have h := groupConvApproximability_le_of_data P spec hdata hN
    simp only [Nat.cast_one, div_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul] at h ⊢
    exact h
  have hN2 : 2 ≤ N := by omega
  refine (integral_approx_le_diag_offDiag_sum P spec hdata.measurable_W hdata.measurable_x
    hdata.memLp_W hdata.memLp_x hdata.indep_W_x hN
    (fun W₀ ↦ le_ciInf (f := groupConvExpectedSqErr P spec W₀ x)
      fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun W₀ ↦ ciInf_le ⟨0, by rintro _ ⟨Wgp, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
      (diagGroupWeights W₀))).trans ?_
  exact offDiag_sum_le_of_input P spec hdata.measurable_W hdata.measurable_x
    hdata.memLp_W hdata.memLp_x hdata.identDistrib_W hdata.identDistrib_x hdata.indep_W_x
    hinp hN2 hnN

end

private lemma norm_sq_sub_intergroupMean_pointwise {N nN D : ℕ}
    (v : MultiChannelVec (N * nN) D) :
    ‖v - groupMerge (fun _ ↦ intergroupMean v)‖ ^ 2 =
      ‖v‖ ^ 2 - (N : ℝ) * ‖intergroupMean v‖ ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    have hv0 : v = 0 := by
      ext idx
      have hlt : idx.val < 0 := by simpa using idx.isLt
      exact False.elim (Nat.not_lt_zero _ hlt)
    have hm0 :
        groupMerge (fun _ : Fin 0 ↦ intergroupMean (0 : MultiChannelVec (0 * nN) D)) = 0 := by
      ext idx
      have hlt : idx.val < 0 := by simpa using idx.isLt
      exact False.elim (Nat.not_lt_zero _ hlt)
    rw [hv0, hm0]; simp
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hsum_eq : ∑ k : Fin N, groupSlice k v = (N : ℝ) • intergroupMean v := by
    rw [intergroupMean_def, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  rw [norm_sq_eq_sum_groups]
  have hterm : ∀ k : Fin N,
      ‖groupSlice k (v - groupMerge (fun _ ↦ intergroupMean v))‖ ^ 2 =
        ‖groupSlice k v‖ ^ 2 - 2 * inner ℝ (groupSlice k v) (intergroupMean v) +
          ‖intergroupMean v‖ ^ 2 := by
    intro k
    have hgk : groupSlice k (v - groupMerge (fun _ ↦ intergroupMean v)) =
        groupSlice k v - intergroupMean v := by
      ext r d
      simp only [groupSlice_apply, WithLp.ofLp_sub, Pi.sub_apply, groupMerge_apply,
        Equiv.symm_apply_apply]
    rw [hgk, norm_sub_sq_real]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← norm_sq_eq_sum_groups]
  have hcross : ∑ k : Fin N, 2 * inner ℝ (groupSlice k v) (intergroupMean v) =
      2 * (N : ℝ) * ‖intergroupMean v‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, ← sum_inner, hsum_eq, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    ring
  rw [hcross, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma integrable_intergroupMean_norm_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N nN D : ℕ} {x : Ω → MultiChannelVec (N * nN) D}
    (hx_mem : ∀ j : Fin (N * nN), MemLp (fun ω ↦ (x ω).ofLp j) 2 P) :
    Integrable (fun ω ↦ ‖intergroupMean (x ω)‖ ^ 2) P := by
  have heq : (fun ω ↦ ‖intergroupMean (x ω)‖ ^ 2) =
      fun ω ↦ ∑ r : Fin nN, ‖(intergroupMean (x ω)).ofLp r‖ ^ 2 := by
    ext ω; exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin nN ↦ ChannelVec D) (intergroupMean (x ω))
  rw [heq]
  refine integrable_finsetSum _ fun r _ ↦ ?_
  have hmem_r : MemLp (fun ω ↦ (intergroupMean (x ω)).ofLp r) 2 P := by
    have hfun : (fun ω ↦ (intergroupMean (x ω)).ofLp r) =
        ((N : ℝ)⁻¹) • (fun ω ↦ ∑ k : Fin N, (x ω).ofLp (finProdFinEquiv (k, r))) := by
      ext ω; simp [intergroupMean_def, groupSlice_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rw [hfun]
    exact (memLp_finset_sum_local Finset.univ fun k _ ↦
      hx_mem (finProdFinEquiv (k, r))).const_smul _
  exact hmem_r.integrable_norm_pow'

private noncomputable def channelCoordCLM {D : ℕ} (d : Fin D) : ChannelVec D →L[ℝ] ℝ :=
  let L : ChannelVec D →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u.ofLp d
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

private lemma channelCoordCLM_apply {D : ℕ} (d : Fin D) (u : ChannelVec D) :
    channelCoordCLM d u = u.ofLp d :=
  rfl

private noncomputable def coordChannelCLM {nN D : ℕ} (r : Fin nN) (d : Fin D) :
    MultiChannelVec nN D →L[ℝ] ℝ :=
  let L : MultiChannelVec nN D →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (v.ofLp r).ofLp d
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

private lemma coordChannelCLM_apply {nN D : ℕ} (r : Fin nN) (d : Fin D)
    (v : MultiChannelVec nN D) :
    coordChannelCLM r d v = (v.ofLp r).ofLp d :=
  rfl

private lemma groupSlice_inner_eq_sum_coords {N nN D : ℕ}
    (v : MultiChannelVec (N * nN) D) (k₁ k₂ : Fin N) :
    inner ℝ (groupSlice k₁ v) (groupSlice k₂ v) =
      ∑ r : Fin nN, ∑ d : Fin D,
        coordChannelCLM r d (groupSlice k₁ v) * coordChannelCLM r d (groupSlice k₂ v) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [coordChannelCLM_apply, mul_comm]

public section

/-- Expectation decomposition of the deviation from the intergroup mean (`\eqref{thm1:2}`):
`𝔼[‖x - \bar{x}‖²] = 𝔼[‖x‖²] - N 𝔼[‖\bar{x}‖²]`. -/
theorem expectation_sub_intergroupMean_norm_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N nN D : ℕ} {x : Ω → MultiChannelVec (N * nN) D}
    (hx_mem : ∀ j : Fin (N * nN), MemLp (fun ω ↦ (x ω).ofLp j) 2 P) :
    ∫ ω, ‖x ω - groupMerge (fun _ ↦ intergroupMean (x ω))‖ ^ 2 ∂P =
      ∫ ω, ‖x ω‖ ^ 2 ∂P - (N : ℝ) * ∫ ω, ‖intergroupMean (x ω)‖ ^ 2 ∂P := by
  have hint_x := integrable_norm_sq_local P hx_mem
  have hint_m := (integrable_intergroupMean_norm_sq P hx_mem).const_mul (N : ℝ)
  simp_rw [norm_sq_sub_intergroupMean_pointwise]
  rw [integral_sub hint_x hint_m, integral_const_mul]

/-- Second moment identity for the intergroup mean (`\eqref{thm2:2}`):
`𝔼[‖\bar{x}‖²] = (1/N²) 𝔼[‖x‖²] + ((N - 1)/N) ‖𝔼[x¹]‖²`. -/
theorem expectation_intergroupMean_norm_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m nN K D N : ℕ}
    {W : Ω → StdConvWeights m (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hdata : DataAssumptions P W x) (hN : 0 < N) :
    ∫ ω, ‖intergroupMean (x ω)‖ ^ 2 ∂P =
      (1 / (N : ℝ) ^ 2) * (∫ ω, ‖x ω‖ ^ 2 ∂P) +
        (((N : ℝ) - 1) / (N : ℝ)) * ‖∫ ω, groupSlice ⟨0, hN⟩ (x ω) ∂P‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let k₀ : Fin N := ⟨0, hN⟩
  have hcoord_eq : ∀ (k : Fin N) (r : Fin nN) (d : Fin D),
      (fun ω ↦ coordChannelCLM r d (groupSlice k (x ω))) =
        fun ω ↦ channelCoordCLM d ((x ω).ofLp (finProdFinEquiv (k, r))) := by
    intro k r d; ext ω; simp [channelCoordCLM_apply, coordChannelCLM_apply, groupSlice_apply]
  have hcoord_mem : ∀ (k : Fin N) (r : Fin nN) (d : Fin D),
      MemLp (fun ω ↦ coordChannelCLM r d (groupSlice k (x ω))) 2 P := by
    intro k r d; rw [hcoord_eq]
    exact (hdata.memLp_x (finProdFinEquiv (k, r))).continuousLinearMap_comp (channelCoordCLM d)
  have hsl_int : ∀ k : Fin N, Integrable (fun ω ↦ groupSlice k (x ω)) P := by
    intro k
    have hfun : (fun ω ↦ groupSlice k (x ω)) =
        fun ω ↦ WithLp.toLp 2 fun r : Fin nN ↦ (x ω).ofLp (finProdFinEquiv (k, r)) := by
      ext ω r d; exact congrArg (·.ofLp d) (groupSlice_apply k (x ω) r)
    rw [hfun]
    have haesm : AEStronglyMeasurable
        (fun ω ↦ (WithLp.toLp 2 fun r : Fin nN ↦ (x ω).ofLp (finProdFinEquiv (k, r)) :
          MultiChannelVec nN D)) P :=
      ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun r ↦
        (measurable_pi_apply _).comp
          ((PiLp.continuous_ofLp 2 _).measurable.comp hdata.measurable_x))).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ (1 : ℝ) + ∑ r : Fin nN,
        ‖(x ω).ofLp (finProdFinEquiv (k, r))‖ ^ 2) P :=
      (integrable_const _).add (integrable_finsetSum _ fun r _ ↦
        (hdata.memLp_x (finProdFinEquiv (k, r))).integrable_norm_pow')
    refine Integrable.mono' hdom haesm ?_
    filter_upwards with ω
    have hsq : ‖(WithLp.toLp 2 fun r : Fin nN ↦ (x ω).ofLp (finProdFinEquiv (k, r)) :
        MultiChannelVec nN D)‖ ^ 2 =
        ∑ r : Fin nN, ‖(x ω).ofLp (finProdFinEquiv (k, r))‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun r : Fin nN ↦
      (x ω).ofLp (finProdFinEquiv (k, r)) : MultiChannelVec nN D)]
  have hinner_int : ∀ k₁ k₂ : Fin N,
      Integrable (fun ω ↦ inner ℝ (groupSlice k₁ (x ω)) (groupSlice k₂ (x ω))) P := by
    intro k₁ k₂
    simp_rw [groupSlice_inner_eq_sum_coords]
    exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun d _ ↦
      (hcoord_mem k₁ r d).integrable_mul (hcoord_mem k₂ r d)
  have hoff_eq : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ →
      ∫ ω, inner ℝ (groupSlice k₁ (x ω)) (groupSlice k₂ (x ω)) ∂P =
        ‖∫ ω, groupSlice k₀ (x ω) ∂P‖ ^ 2 := by
    intro k₁ k₂ hne
    simp_rw [groupSlice_inner_eq_sum_coords]
    rw [integral_finsetSum (f := fun r ω ↦ ∑ d : Fin D,
        coordChannelCLM r d (groupSlice k₁ (x ω)) * coordChannelCLM r d (groupSlice k₂ (x ω))) _
      fun r _ ↦ integrable_finsetSum _ fun d _ ↦
        (hcoord_mem k₁ r d).integrable_mul (hcoord_mem k₂ r d)]
    have hrow_r : ∀ r : Fin nN,
        (∫ ω, ∑ d : Fin D,
          coordChannelCLM r d (groupSlice k₁ (x ω)) *
            coordChannelCLM r d (groupSlice k₂ (x ω)) ∂P) =
        ∑ d : Fin D, (coordChannelCLM r d (∫ ω, groupSlice k₀ (x ω) ∂P)) ^ 2 := by
      intro r
      rw [integral_finsetSum (f := fun d ω ↦
          coordChannelCLM r d (groupSlice k₁ (x ω)) * coordChannelCLM r d (groupSlice k₂ (x ω))) _
        fun d _ ↦ (hcoord_mem k₁ r d).integrable_mul (hcoord_mem k₂ r d)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      let ψ := channelCoordCLM d
      have hidx_ne : finProdFinEquiv (k₁, r) ≠ finProdFinEquiv (k₂, r) :=
        fun h ↦ hne (congrArg Prod.fst (finProdFinEquiv.injective h))
      have hind_c : IndepFun (fun ω ↦ ψ ((x ω).ofLp (finProdFinEquiv (k₁, r))))
          (fun ω ↦ ψ ((x ω).ofLp (finProdFinEquiv (k₂, r)))) P :=
        (hdata.indep_x.indepFun hidx_ne).comp
          ((continuous_apply d).comp (PiLp.continuous_ofLp 2 _)).measurable
          ((continuous_apply d).comp (PiLp.continuous_ofLp 2 _)).measurable
      have hm1 := (hdata.memLp_x (finProdFinEquiv (k₁, r))).continuousLinearMap_comp ψ
      have hm2 := (hdata.memLp_x (finProdFinEquiv (k₂, r))).continuousLinearMap_comp ψ
      have hid1 : IdentDistrib (fun ω ↦ ψ ((x ω).ofLp (finProdFinEquiv (k₁, r))))
          (fun ω ↦ ψ ((x ω).ofLp (finProdFinEquiv (k₀, r)))) P P :=
        (hdata.identDistrib_x (finProdFinEquiv (k₁, r)) (finProdFinEquiv (k₀, r))).comp
          ((continuous_apply d).comp (PiLp.continuous_ofLp 2 _)).measurable
      have hid2 : IdentDistrib (fun ω ↦ ψ ((x ω).ofLp (finProdFinEquiv (k₂, r))))
          (fun ω ↦ ψ ((x ω).ofLp (finProdFinEquiv (k₀, r)))) P P :=
        (hdata.identDistrib_x (finProdFinEquiv (k₂, r)) (finProdFinEquiv (k₀, r))).comp
          ((continuous_apply d).comp (PiLp.continuous_ofLp 2 _)).measurable
      have hprod_eval :
          (∫ ω, coordChannelCLM r d (groupSlice k₁ (x ω)) *
            coordChannelCLM r d (groupSlice k₂ (x ω)) ∂P) =
          ∫ ω, ψ ((x ω).ofLp (finProdFinEquiv (k₁, r))) *
            ψ ((x ω).ofLp (finProdFinEquiv (k₂, r))) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only [ψ]
        simp only [channelCoordCLM_apply, coordChannelCLM_apply, groupSlice_apply]
      have hmul :
          (∫ ω, ψ ((x ω).ofLp (finProdFinEquiv (k₁, r))) *
            ψ ((x ω).ofLp (finProdFinEquiv (k₂, r))) ∂P) =
          (∫ ω, ψ ((x ω).ofLp (finProdFinEquiv (k₁, r))) ∂P) *
            ∫ ω, ψ ((x ω).ofLp (finProdFinEquiv (k₂, r))) ∂P :=
        hind_c.integral_mul_eq_mul_integral hm1.aestronglyMeasurable hm2.aestronglyMeasurable
      rw [hprod_eval, hmul, hid1.integral_eq, hid2.integral_eq, ← sq, ← hcoord_eq k₀ r d,
        ← (coordChannelCLM r d).integral_comp_comm (hsl_int k₀)]
    simp_rw [hrow_r]
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [coordChannelCLM_apply, Real.norm_eq_abs, sq_abs]
  have hexpand : (fun ω ↦ ‖intergroupMean (x ω)‖ ^ 2) =
      fun ω ↦ ((N : ℝ)⁻¹) ^ 2 *
        ∑ k₁ : Fin N, ∑ k₂ : Fin N, inner ℝ (groupSlice k₁ (x ω)) (groupSlice k₂ (x ω)) := by
    ext ω
    rw [intergroupMean_def, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    refine congrArg (((N : ℝ)⁻¹) ^ 2 * ·) (Finset.sum_congr rfl fun k₁ _ ↦ ?_)
    rw [inner_sum]
  rw [hexpand, integral_const_mul,
    integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hinner_int k₁ k₂]
  simp_rw [integral_finsetSum _ fun k₂ _ ↦ hinner_int _ k₂]
  have hrow_sum : ∀ k₁ : Fin N,
      (∑ k₂ : Fin N, ∫ ω, inner ℝ (groupSlice k₁ (x ω)) (groupSlice k₂ (x ω)) ∂P) =
        (1 / (N : ℝ)) * (∫ ω, ‖x ω‖ ^ 2 ∂P) +
          ((N : ℝ) - 1) * ‖∫ ω, groupSlice k₀ (x ω) ∂P‖ ^ 2 := by
    intro k₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
    have hdiag : ∫ ω, inner ℝ (groupSlice k₁ (x ω)) (groupSlice k₁ (x ω)) ∂P =
        (1 / (N : ℝ)) * ∫ ω, ‖x ω‖ ^ 2 ∂P := by
      simp_rw [real_inner_self_eq_norm_sq]
      exact integral_norm_sq_groupSlice P hdata.memLp_x hdata.identDistrib_x k₁
    rw [hdiag, Finset.sum_congr rfl (fun k₂ hk₂ ↦ hoff_eq k₁ k₂ (Finset.ne_of_mem_erase hk₂).symm),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  simp_rw [hrow_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (1 / (N : ℝ) * ∫ ω, ‖x ω‖ ^ 2 ∂P +
      ((N : ℝ) - 1) * ‖∫ ω, groupSlice k₀ (x ω) ∂P‖ ^ 2)) =
    1 / (N : ℝ) ^ 2 * ∫ ω, ‖x ω‖ ^ 2 ∂P +
      ((N : ℝ) - 1) / (N : ℝ) * ‖∫ ω, groupSlice k₀ (x ω) ∂P‖ ^ 2
  field_simp [hN_pos.ne']

/-- Upper bound `𝔼[‖x - \bar{x}‖²] ≤ (1 - 1/N) 𝔼[‖x‖²]` following from `\eqref{thm2:2}`. -/
theorem expectation_sub_intergroupMean_norm_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m nN K D N : ℕ}
    {W : Ω → StdConvWeights m (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hdata : DataAssumptions P W x) (hN : 0 < N) :
    ∫ ω, ‖x ω - groupMerge (fun _ ↦ intergroupMean (x ω))‖ ^ 2 ∂P ≤
      (1 - 1 / (N : ℝ)) * ∫ ω, ‖x ω‖ ^ 2 ∂P := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNm1_nonneg : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith
  have hmean_ge : (1 / (N : ℝ) ^ 2) * ∫ ω, ‖x ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖intergroupMean (x ω)‖ ^ 2 ∂P := by
    rw [expectation_intergroupMean_norm_sq P hdata hN]
    have hnonneg : 0 ≤ (((N : ℝ) - 1) / (N : ℝ)) * ‖∫ ω, groupSlice ⟨0, hN⟩ (x ω) ∂P‖ ^ 2 :=
      mul_nonneg (div_nonneg hNm1_nonneg hN_pos.le) (sq_nonneg _)
    linarith
  rw [expectation_sub_intergroupMean_norm_sq P hdata.memLp_x]
  have hmul := mul_le_mul_of_nonneg_left hmean_ge hN_pos.le
  have halg : (N : ℝ) * ((1 / (N : ℝ) ^ 2) * ∫ ω, ‖x ω‖ ^ 2 ∂P) =
      (1 / (N : ℝ)) * ∫ ω, ‖x ω‖ ^ 2 ∂P := by
    field_simp [hN_pos.ne']
  linarith

end

private noncomputable def centerIntergroupMap (N nN D : ℕ) :
    MultiChannelVec (N * nN) D →L[ℝ] MultiChannelVec (N * nN) D :=
  let L : MultiChannelVec (N * nN) D →ₗ[ℝ] MultiChannelVec (N * nN) D :=
    { toFun := fun v ↦ v - groupMerge (fun _ ↦ intergroupMean v)
      map_add' := fun a b ↦ by
        ext idx
        simp [intergroupMean_def, groupSlice_apply, add_sub_add_comm, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext idx
        simp [intergroupMean_def, groupSlice_apply, Finset.smul_sum, smul_sub, smul_comm c] }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

private lemma centered_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N nN D : ℕ} {x : Ω → MultiChannelVec (N * nN) D}
    (hx_mem : ∀ j, MemLp (fun ω ↦ (x ω).ofLp j) 2 P) (j : Fin (N * nN)) :
    MemLp (fun ω ↦ (x ω - groupMerge (fun _ ↦ intergroupMean (x ω))).ofLp j) 2 P := by
  let p := finProdFinEquiv.symm j
  have heq : (fun ω ↦ (x ω - groupMerge (fun _ ↦ intergroupMean (x ω))).ofLp j) =
      fun ω ↦ (x ω).ofLp j -
        (((N : ℝ)⁻¹) • fun ω' ↦ ∑ k : Fin N, (x ω').ofLp (finProdFinEquiv (k, p.2))) ω := by
    ext ω; simp [intergroupMean_def, groupSlice_apply, WithLp.ofLp_sum, Finset.sum_apply, p]
  rw [heq]
  exact (hx_mem j).sub
    ((memLp_finset_sum_local Finset.univ fun k _ ↦
      hx_mem (finProdFinEquiv (k, p.2))).const_smul _)

private lemma centered_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m nN K D N : ℕ} {W : Ω → StdConvWeights m (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hdata : DataAssumptions P W x) (j₁ j₂ : Fin (N * nN)) :
    IdentDistrib (fun ω ↦ (x ω - groupMerge (fun _ ↦ intergroupMean (x ω))).ofLp j₁)
      (fun ω ↦ (x ω - groupMerge (fun _ ↦ intergroupMean (x ω))).ofLp j₂) P P := by
  let p₁ := finProdFinEquiv.symm j₁
  let p₂ := finProdFinEquiv.symm j₂
  let σ : Fin N ≃ Fin N := Equiv.swap p₁.1 p₂.1
  let X : Fin N → Ω → ChannelVec D := fun k ω ↦ (x ω).ofLp (finProdFinEquiv (k, p₁.2))
  let Y : Fin N → Ω → ChannelVec D := fun k ω ↦ (x ω).ofLp (finProdFinEquiv (σ k, p₂.2))
  have hX_meas : ∀ k : Fin N, Measurable (X k) := fun k ↦
    (measurable_pi_apply _).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hdata.measurable_x)
  have hY_meas : ∀ k : Fin N, Measurable (Y k) := fun k ↦
    (measurable_pi_apply _).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hdata.measurable_x)
  have hX_ind : iIndepFun X P :=
    hdata.indep_x.precomp fun a b h ↦ congrArg Prod.fst (finProdFinEquiv.injective h)
  have hY_ind : iIndepFun Y P :=
    hdata.indep_x.precomp fun a b h ↦ σ.injective (congrArg Prod.fst (finProdFinEquiv.injective h))
  have hpi_id : IdentDistrib (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P P := by
    refine ⟨(Measurable.of_eval hX_meas).aemeasurable,
      (Measurable.of_eval hY_meas).aemeasurable, ?_⟩
    rw [hX_ind.map_fun_eq_pi_map (fun k ↦ (hX_meas k).aemeasurable),
      hY_ind.map_fun_eq_pi_map (fun k ↦ (hY_meas k).aemeasurable)]
    congr 1; funext k; exact (hdata.identDistrib_x _ _).map_eq
  let f : (Fin N → ChannelVec D) → ChannelVec D :=
    fun u ↦ u p₁.1 - ((N : ℝ)⁻¹) • ∑ k : Fin N, u k
  have hf_cont : Continuous f := by
    have hsum_cont : Continuous (fun u : Fin N → ChannelVec D ↦ ∑ k : Fin N, u k) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d ↦ ?_)
      convert continuous_sum_finset_local
        (f := fun k (u : Fin N → ChannelVec D) ↦ (u k).ofLp d) Finset.univ fun k _ ↦
        (continuous_apply d).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply k)) using 1
      ext u; change (∑ k : Fin N, u k).ofLp d = _; rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact (continuous_apply p₁.1).sub (hsum_cont.const_smul ((N : ℝ)⁻¹))
  have hcomp := hpi_id.comp hf_cont.measurable
  have hLHS : (f ∘ fun ω k ↦ X k ω) =
      fun ω ↦ (x ω - groupMerge (fun _ ↦ intergroupMean (x ω))).ofLp j₁ := by
    ext ω d
    have hj₁ : finProdFinEquiv (p₁.1, p₁.2) = j₁ := Equiv.apply_symm_apply finProdFinEquiv j₁
    simp only [Function.comp_apply, f, X, WithLp.ofLp_sub, Pi.sub_apply, groupMerge_apply,
      intergroupMean_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, groupSlice_apply]
    change ((x ω).ofLp (finProdFinEquiv (p₁.1, p₁.2))).ofLp d - _ =
      ((x ω).ofLp j₁).ofLp d - _
    rw [hj₁]
  have hRHS : (f ∘ fun ω k ↦ Y k ω) =
      fun ω ↦ (x ω - groupMerge (fun _ ↦ intergroupMean (x ω))).ofLp j₂ := by
    ext ω d
    have hswap : σ p₁.1 = p₂.1 := Equiv.swap_apply_left p₁.1 p₂.1
    have hj₂ : finProdFinEquiv (p₂.1, p₂.2) = j₂ := Equiv.apply_symm_apply finProdFinEquiv j₂
    have hsum : (∑ k : Fin N, ((x ω).ofLp (finProdFinEquiv (σ k, p₂.2))).ofLp d) =
        ∑ k : Fin N, ((x ω).ofLp (finProdFinEquiv (k, p₂.2))).ofLp d :=
      Equiv.sum_comp σ (fun k : Fin N ↦ ((x ω).ofLp (finProdFinEquiv (k, p₂.2))).ofLp d)
    simp only [Function.comp_apply, f, Y, hswap, WithLp.ofLp_sub, Pi.sub_apply, groupMerge_apply,
      intergroupMean_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, groupSlice_apply, hsum]
    change ((x ω).ofLp (finProdFinEquiv (p₂.1, p₂.2))).ofLp d - _ =
      ((x ω).ofLp j₂).ofLp d - _
    rw [hj₂]
  rwa [hLHS, hRHS] at hcomp

private def balancedGroupWeightsWitness {N mN nN K : ℕ}
    (W₀ : StdConvWeights (N * mN) (N * nN) K) : BalancedGroupConvWeights N mN nN K where
  diag k := groupBlock W₀ k k
  bal k r s := ∑ l ∈ Finset.univ.erase k, groupBlock W₀ k l r s

private lemma stdConvApply_sub_balancedGroupConvApply_witness {D K N mN nN : ℕ}
    (spec : ConvKernelSpec D K) (W₀ : StdConvWeights (N * mN) (N * nN) K)
    (v : MultiChannelVec (N * nN) D) :
    stdConvApply spec W₀ v - balancedGroupConvApply spec (balancedGroupWeightsWitness W₀) v =
      stdConvApply spec W₀ (v - groupMerge (fun _ ↦ intergroupMean v)) -
        groupConvApply spec (diagGroupWeights W₀)
          (v - groupMerge (fun _ ↦ intergroupMean v)) := by
  ext idx d
  let q := finProdFinEquiv.symm idx
  have hidx : finProdFinEquiv q = idx := Equiv.apply_symm_apply finProdFinEquiv idx
  have hslice_eq : ∀ y : MultiChannelVec (N * mN) D,
      y.ofLp idx = (groupSlice q.1 y).ofLp q.2 := by
    intro y; rw [← hidx, groupSlice_apply]
  rw [hslice_eq, hslice_eq]
  have hsub1 : groupSlice q.1
      (stdConvApply spec W₀ v -
        balancedGroupConvApply spec (balancedGroupWeightsWitness W₀) v) =
      groupSlice q.1 (stdConvApply spec W₀ v) -
        groupSlice q.1 (balancedGroupConvApply spec (balancedGroupWeightsWitness W₀) v) := by
    ext r d'; simp only [groupSlice_apply, WithLp.ofLp_sub, Pi.sub_apply]
  have hsub2 : groupSlice q.1
      (stdConvApply spec W₀ (v - groupMerge (fun _ ↦ intergroupMean v)) -
        groupConvApply spec (diagGroupWeights W₀)
          (v - groupMerge (fun _ ↦ intergroupMean v))) =
      groupSlice q.1 (stdConvApply spec W₀ (v - groupMerge (fun _ ↦ intergroupMean v))) -
        groupSlice q.1 (groupConvApply spec (diagGroupWeights W₀)
          (v - groupMerge (fun _ ↦ intergroupMean v))) := by
    ext r d'; simp only [groupSlice_apply, WithLp.ofLp_sub, Pi.sub_apply]
  rw [hsub1, hsub2, stdConvApply_groupSlice, balancedGroupConvApply_groupSlice,
    stdConvApply_groupSlice, groupConvApply_groupSlice]
  simp only [balancedGroupWeightsWitness, diagGroupWeights, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, stdConvApply_apply,
    groupSlice_apply, groupMerge_apply, Equiv.symm_apply_apply]
  have hbal_expand :
      (∑ j : Fin nN, (spec.op (∑ l ∈ Finset.univ.erase q.1, groupBlock W₀ q.1 l q.2 j)
        ((intergroupMean v).ofLp j)).ofLp d) =
      ∑ l ∈ Finset.univ.erase q.1,
        ∑ j : Fin nN, (spec.op (groupBlock W₀ q.1 l q.2 j) ((intergroupMean v).ofLp j)).ofLp d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [hbal_expand, ← Finset.sum_erase_add _ _ (Finset.mem_univ q.1),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ q.1)]
  have hlin_sub :
      (∑ l ∈ Finset.univ.erase q.1,
        ∑ j : Fin nN, (spec.op (groupBlock W₀ q.1 l q.2 j)
          (v.ofLp (finProdFinEquiv (l, j)) - (intergroupMean v).ofLp j)).ofLp d) =
      (∑ l ∈ Finset.univ.erase q.1,
        ∑ j : Fin nN, (spec.op (groupBlock W₀ q.1 l q.2 j)
          (v.ofLp (finProdFinEquiv (l, j)))).ofLp d) -
      (∑ l ∈ Finset.univ.erase q.1,
        ∑ j : Fin nN, (spec.op (groupBlock W₀ q.1 l q.2 j)
          ((intergroupMean v).ofLp j)).ofLp d) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub (spec.op (groupBlock W₀ q.1 l q.2 j)), WithLp.ofLp_sub, Pi.sub_apply]
  rw [hlin_sub]; ring

private lemma centered_measurable {Ω : Type*} [MeasurableSpace Ω]
    {N nN D : ℕ} {x : Ω → MultiChannelVec (N * nN) D} (hmx : Measurable x) :
    Measurable (fun ω ↦ x ω - groupMerge (fun _ ↦ intergroupMean (x ω))) :=
  (centerIntergroupMap N nN D).continuous.measurable.comp hmx

private lemma centered_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Type*} [MeasurableSpace α] {N nN D : ℕ}
    {W : Ω → α} {x : Ω → MultiChannelVec (N * nN) D} (hind : IndepFun W x P) :
    IndepFun W (fun ω ↦ x ω - groupMerge (fun _ ↦ intergroupMean (x ω))) P :=
  hind.comp measurable_id (centerIntergroupMap N nN D).continuous.measurable

private lemma balancedGroupConvApproximability_le_centered_diag {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hdata : DataAssumptions P W x) (hN : 1 ≤ N) :
    balancedGroupConvApproximability P spec W x ≤
      ∑ k : Fin N,
        ∫ ω, ‖stdConvApply spec (offDiagWeights hN (W ω) k)
          (offDiagSlice hN (x ω - groupMerge (fun _ ↦ intergroupMean (x ω))) k)‖ ^ 2 ∂P := by
  refine integral_approx_le_diag_offDiag_sum P spec hdata.measurable_W
    (centered_measurable hdata.measurable_x) hdata.memLp_W (centered_memLp hdata.memLp_x)
    (centered_indepFun hdata.indep_W_x) hN
    (fun W₀ ↦ by
      have hne : Nonempty (BalancedGroupConvWeights N mN nN K) :=
        ⟨balancedGroupWeightsWitness W₀⟩
      exact le_ciInf (f := balancedGroupConvExpectedSqErr P spec W₀ x)
        fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun W₀ ↦ ?_)
  have hbdd : BddBelow (Set.range (balancedGroupConvExpectedSqErr P spec W₀ x)) :=
    ⟨0, by rintro _ ⟨Wbal, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  refine (ciInf_le hbdd (balancedGroupWeightsWitness W₀)).trans_eq ?_
  dsimp only [balancedGroupConvExpectedSqErr, groupConvExpectedSqErr]
  exact integral_congr_ae (ae_of_all _ fun ω' ↦
    congrArg (‖·‖ ^ 2) (stdConvApply_sub_balancedGroupConvApply_witness spec W₀ (x ω')))

public section

/-- Approximability estimate for balanced group convolution under Assumption 3.1:
`𝔼_W[inf_{W_{bal}} 𝔼_x[‖W x - W_{bal} x‖²]] ≤ K (1 - 1/N)³ 𝔼[‖W‖_{par}²] 𝔼[‖x‖²]`. -/
theorem balancedGroupConvApproximability_le_of_data {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hdata : DataAssumptions P W x) (hN : 0 < N) :
    balancedGroupConvApproximability P spec W x ≤
      (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 3 *
        (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
  let y : Ω → MultiChannelVec (N * nN) D :=
    fun ω ↦ x ω - groupMerge (fun _ ↦ intergroupMean (x ω))
  have hcoeff_nonneg :
      0 ≤ (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 * ∫ ω, paramNormSq (W ω) ∂P :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg K) (sq_nonneg _))
      (integral_nonneg fun ω ↦ paramNormSq_nonneg (W ω))
  calc balancedGroupConvApproximability P spec W x
      ≤ ∑ k : Fin N,
          ∫ ω, ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2 ∂P :=
        balancedGroupConvApproximability_le_centered_diag P spec hdata hN
    _ ≤ (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 *
          (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖y ω‖ ^ 2 ∂P) :=
        offDiag_sum_le_of_data P spec hdata.measurable_W (centered_measurable hdata.measurable_x)
          hdata.memLp_W (centered_memLp hdata.memLp_x) hdata.identDistrib_W
          (centered_identDistrib hdata) (centered_indepFun hdata.indep_W_x) hN
    _ ≤ ((K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 * ∫ ω, paramNormSq (W ω) ∂P) *
          ((1 - 1 / (N : ℝ)) * ∫ ω, ‖x ω‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left (expectation_sub_intergroupMean_norm_sq_le P hdata hN)
          hcoeff_nonneg
    _ = (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 3 *
          (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by ring

/-- Improved approximability estimate for balanced group convolution under Assumptions 3.1 and 3.2:
`𝔼_W[inf_{W_{bal}} 𝔼_x[‖W x - W_{bal} x‖²]] ≤ (K / n) (1 - 1/N)² 𝔼[‖W‖_{par}²] 𝔼[‖x‖²]`. -/
theorem balancedGroupConvApproximability_le_of_input {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights (N * mN) (N * nN) K} {x : Ω → MultiChannelVec (N * nN) D}
    (hdata : DataAssumptions P W x) (hinp : InputAssumptions P W)
    (hN : 0 < N) (hnN : 0 < nN) :
    balancedGroupConvApproximability P spec W x ≤
      ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) ^ 2 *
        (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
  by_cases hN1_eq : N = 1
  · subst hN1_eq
    have h := balancedGroupConvApproximability_le_of_data P spec hdata hN
    simp only [Nat.cast_one, div_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul] at h ⊢
    exact h
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let y : Ω → MultiChannelVec (N * nN) D :=
    fun ω ↦ x ω - groupMerge (fun _ ↦ intergroupMean (x ω))
  have hcoeff_nonneg :
      0 ≤ ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) *
        ∫ ω, paramNormSq (W ω) ∂P := by
    have h1 : 0 ≤ 1 - 1 / (N : ℝ) := by
      have : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN) hN_pos.le; linarith
    refine mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg _)) h1) ?_
    exact integral_nonneg fun ω ↦ paramNormSq_nonneg (W ω)
  calc balancedGroupConvApproximability P spec W x
      ≤ ∑ k : Fin N,
          ∫ ω, ‖stdConvApply spec (offDiagWeights hN (W ω) k) (offDiagSlice hN (y ω) k)‖ ^ 2 ∂P :=
        balancedGroupConvApproximability_le_centered_diag P spec hdata hN
    _ ≤ ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) *
          (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖y ω‖ ^ 2 ∂P) :=
        offDiag_sum_le_of_input P spec hdata.measurable_W (centered_measurable hdata.measurable_x)
          hdata.memLp_W (centered_memLp hdata.memLp_x) hdata.identDistrib_W
          (centered_identDistrib hdata) (centered_indepFun hdata.indep_W_x) hinp hN2 hnN
    _ ≤ (((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) *
          ∫ ω, paramNormSq (W ω) ∂P) * ((1 - 1 / (N : ℝ)) * ∫ ω, ‖x ω‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left (expectation_sub_intergroupMean_norm_sq_le P hdata hN)
          hcoeff_nonneg
    _ = ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) ^ 2 *
          (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by ring

/-- Bound comparison for group convolution (Remark 3.7): adding Assumption 3.2 yields a sharper
bound `(K / n)(1 - 1/N) ≤ K (1 - 1/N)²` since `n = N n_N ≥ N`. -/
theorem input_bound_le_data_bound_gc (K N nN : ℕ) (hN : 1 ≤ N) (hnN : 1 ≤ nN) :
    ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) ≤
      (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 := by
  by_cases hN1 : N = 1
  · subst hN1; simp
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub_nonneg : 0 ≤ 1 - 1 / (N : ℝ) := by
    have : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN) hN_pos.le; linarith
  have hinv_le : 1 / (N : ℝ) ≤ 1 - 1 / (N : ℝ) := by
    have h2 : (2 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.ofNat_le_cast.mpr hN2)
    linarith [show (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) by ring]
  have hdiv_le : (K : ℝ) / ((N * nN : ℕ) : ℝ) ≤ (K : ℝ) / (N : ℝ) := by
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg K) hN_pos
      (le_mul_of_one_le_right hN_pos.le (Nat.one_le_cast.mpr hnN))
  have hcoeff : (K : ℝ) / ((N * nN : ℕ) : ℝ) ≤ (K : ℝ) * (1 - 1 / (N : ℝ)) := by
    calc (K : ℝ) / ((N * nN : ℕ) : ℝ)
        ≤ (K : ℝ) / (N : ℝ) := hdiv_le
      _ = (K : ℝ) * (1 / (N : ℝ)) := by ring
      _ ≤ (K : ℝ) * (1 - 1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg K)
  calc ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ))
      ≤ ((K : ℝ) * (1 - 1 / (N : ℝ))) * (1 - 1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff hsub_nonneg
    _ = (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 := by ring

/-- Bound comparison for balanced group convolution (Remark 3.7): adding Assumption 3.2 yields a
sharper bound `(K / n)(1 - 1/N)² ≤ K (1 - 1/N)³` since `n = N n_N ≥ N`. -/
theorem input_bound_le_data_bound_bgc (K N nN : ℕ) (hN : 1 ≤ N) (hnN : 1 ≤ nN) :
    ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) ^ 2 ≤
      (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 3 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub_nonneg : 0 ≤ 1 - 1 / (N : ℝ) := by
    have : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN) hN_pos.le; linarith
  have hmul := mul_le_mul_of_nonneg_right (input_bound_le_data_bound_gc K N nN hN hnN) hsub_nonneg
  linarith [show ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) =
      ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) ^ 2 by ring,
    show (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 * (1 - 1 / (N : ℝ)) =
      (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 3 by ring]

/-- Comparison between balanced group convolution and group convolution under Assumption 3.1
(Remark 3.7): `K (1 - 1/N)³ ≤ K (1 - 1/N)²`. -/
theorem bgc_bound_le_gc_bound_data (K N : ℕ) (hN : 1 ≤ N) :
    (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 3 ≤ (K : ℝ) * (1 - 1 / (N : ℝ)) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub_le1 : 1 - 1 / (N : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (N : ℝ) := div_nonneg zero_le_one hN_pos.le; linarith
  have hmul := mul_le_mul_of_nonneg_left hsub_le1 (sq_nonneg (1 - 1 / (N : ℝ)))
  have hpow : (1 - 1 / (N : ℝ)) ^ 3 ≤ (1 - 1 / (N : ℝ)) ^ 2 := by
    linarith [show (1 - 1 / (N : ℝ)) ^ 2 * (1 - 1 / (N : ℝ)) = (1 - 1 / (N : ℝ)) ^ 3 by ring]
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K)

/-- Comparison between balanced group convolution and group convolution under Assumptions 3.1
and 3.2 (Remark 3.7): `(K / n)(1 - 1/N)² ≤ (K / n)(1 - 1/N)`. -/
theorem bgc_bound_le_gc_bound_input (K N nN : ℕ) (hN : 1 ≤ N) :
    ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) ^ 2 ≤
      ((K : ℝ) / ((N * nN : ℕ) : ℝ)) * (1 - 1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub_nonneg : 0 ≤ 1 - 1 / (N : ℝ) := by
    have : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN) hN_pos.le; linarith
  have hsub_le1 : 1 - 1 / (N : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (N : ℝ) := div_nonneg zero_le_one hN_pos.le; linarith
  have hsq : (1 - 1 / (N : ℝ)) ^ 2 ≤ 1 - 1 / (N : ℝ) := by nlinarith
  exact mul_le_mul_of_nonneg_left hsq (div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg _))

end

end Papers.arxiv_2310_12461
