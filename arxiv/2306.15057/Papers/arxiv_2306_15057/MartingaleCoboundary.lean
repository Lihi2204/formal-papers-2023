module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Yaofeng Su,
   "Estimates of constants in the limit theorems for chaotic dynamical systems",
   arXiv:2306.15057 (v1), https://arxiv.org/abs/2306.15057. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2306_15057.ShiftTransfer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
/-!
# Martingale Coboundary Decomposition, Regularity, and Asymptotic Variance

Formalizes under standard Lean axioms the coboundary decomposition $H_n$ and reverse martingale
difference sequence $(\psi_n \circ \sigma^n)_{n \ge 0}$, the time-reversed forward martingale
embedding, uniform $L^\infty$ and symbolic Lipschitz bounds, and asymptotic variance $\Sigma^2$
convergence rates from Leonid A. Bunimovich and Yaofeng Su, *Estimates of constants in the limit
theorems for chaotic dynamical systems*, `arXiv:2306.15057v1`.

## Main declarations

- `coboundaryH`, `revMartingaleDiff`, `transferOp_revMartingaleDiff_eq_zero`,
  `sum_revMartingaleDiff_comp_eq`, `coboundaryH_comp_ae_eq_condExp_sum`,
  `condExp_revMartingaleDiff_comp_eq_zero`.
- `revFiltration`, `fwdFiltration`, `fwdMartingaleDiff`, `fwdMartingale`,
  `martingale_fwdMartingale`, `fwdMartingale_eq_sum_revMartingaleDiff`.
- `mixingScaleD`, `abs_coboundaryH_le`, `abs_revMartingaleDiff_le`,
  `transferOp_iterate_sub_le_lipschitz`, `coboundaryH_sub_le_lipschitz`,
  `revMartingaleDiff_sub_le_lipschitz`.
- `asymptoticVar`, `asymptoticVar_nonneg`, `abs_birkhoff_sq_div_sub_asymptoticVar_le`,
  `abs_revMartingaleDiff_sq_div_sub_asymptoticVar_le`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2306.15057v1`), Section 2
Definition `\label{clt}` (line 252) and Section 3 Proof of Theorem `\label{clt}` (lines 305–342,
equations `(1)`–`(5)`).

## Formalization Notes

None in this module.
-/
@[expose] public section
open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2306_15057
/-! ### 1. Coboundary $H_n$ and reverse martingale differences $\psi_n$ -/
section Coboundary

variable {S : Type*} [Fintype S]

/-- Coboundary potential $H_n = \sum_{i=1}^n P^i \phi = \sum_{i=0}^{n-1} P^{n-i}\phi$. -/
noncomputable def coboundaryH (ϕ_p ϕ : ShiftSpace S → ℝ) (n : ℕ) (x : ShiftSpace S) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, (transferOp ϕ_p)^[i] ϕ x

@[simp, grind =]
lemma coboundaryH_zero (ϕ_p ϕ : ShiftSpace S → ℝ) (x : ShiftSpace S) :
    coboundaryH ϕ_p ϕ 0 x = 0 := by
  simp [coboundaryH]

lemma coboundaryH_succ (ϕ_p ϕ : ShiftSpace S → ℝ) (n : ℕ) (x : ShiftSpace S) :
    coboundaryH ϕ_p ϕ (n + 1) x = coboundaryH ϕ_p ϕ n x + (transferOp ϕ_p)^[n + 1] ϕ x := by
  rw [coboundaryH, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]; rfl

lemma coboundaryH_succ_eq_add_transferOp (ϕ_p ϕ : ShiftSpace S → ℝ) (n : ℕ) (x : ShiftSpace S) :
    coboundaryH ϕ_p ϕ (n + 1) x = transferOp ϕ_p ϕ x + transferOp ϕ_p (coboundaryH ϕ_p ϕ n) x := by
  induction n with
  | zero => simp [coboundaryH]
  | succ n ih =>
    rw [coboundaryH_succ, ih, Function.iterate_succ_apply',
      show coboundaryH ϕ_p ϕ (n + 1) = fun y ↦ coboundaryH ϕ_p ϕ n y + (transferOp ϕ_p)^[n + 1] ϕ y
        from funext (coboundaryH_succ ϕ_p ϕ n),
      transferOp_add]
    ring

private lemma integrable_finset_sum_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, ∑ i ∈ s, f i x ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma condExp_finset_sum_real {α : Type*} {m m₀ : MeasurableSpace α} {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ν[fun x ↦ ∑ i ∈ s, f i x | m] =ᵐ[ν] ∑ i ∈ s, ν[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact EventuallyEq.of_eq condExp_zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hadd := condExp_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m
    filter_upwards [hadd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with x hx1 hx2
    change ν[f a + fun x ↦ ∑ i ∈ s, f i x | m] x = (ν[f a | m] + ∑ c ∈ s, ν[f c | m]) x
    rw [hx1, Pi.add_apply, Pi.add_apply, hx2]

private lemma eventuallyEq_finset_sum_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, f i =ᵐ[ν] 0) :
    (fun x ↦ ∑ i ∈ s, f i x) =ᵐ[ν] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact EventuallyEq.rfl
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with x hx1 hx2
    simp [hx1, hx2]

lemma continuous_coboundaryH {ϕ_p ϕ : ShiftSpace S → ℝ} (hϕ_p : Continuous ϕ_p)
    (hϕ : Continuous ϕ) (n : ℕ) : Continuous (coboundaryH ϕ_p ϕ n) := by
  classical
  unfold coboundaryH
  induction (Finset.Icc 1 n) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_transferOp_iterate hϕ_p hϕ a).add ih

lemma measurable_coboundaryH {ϕ_p ϕ : ShiftSpace S → ℝ} (hϕ_p : Continuous ϕ_p)
    (hϕ : Continuous ϕ) (n : ℕ) : Measurable (coboundaryH ϕ_p ϕ n) :=
  (continuous_coboundaryH hϕ_p hϕ n).measurable

/-- Reverse martingale difference generator $\psi_n = \phi + H_n - H_{n+1} \circ \sigma$. -/
noncomputable def revMartingaleDiff (ϕ_p ϕ : ShiftSpace S → ℝ) (n : ℕ) (x : ShiftSpace S) : ℝ :=
  ϕ x + coboundaryH ϕ_p ϕ n x - coboundaryH ϕ_p ϕ (n + 1) (leftShift x)

lemma revMartingaleDiff_def (ϕ_p ϕ : ShiftSpace S → ℝ) (n : ℕ) :
    revMartingaleDiff ϕ_p ϕ n =
      fun x ↦ ϕ x + coboundaryH ϕ_p ϕ n x - coboundaryH ϕ_p ϕ (n + 1) (leftShift x) := rfl

lemma continuous_revMartingaleDiff {ϕ_p ϕ : ShiftSpace S → ℝ} (hϕ_p : Continuous ϕ_p)
    (hϕ : Continuous ϕ) (n : ℕ) : Continuous (revMartingaleDiff ϕ_p ϕ n) :=
  (hϕ.add (continuous_coboundaryH hϕ_p hϕ n)).sub
    ((continuous_coboundaryH hϕ_p hϕ (n + 1)).comp continuous_leftShift)

lemma measurable_revMartingaleDiff {ϕ_p ϕ : ShiftSpace S → ℝ} (hϕ_p : Continuous ϕ_p)
    (hϕ : Continuous ϕ) (n : ℕ) : Measurable (revMartingaleDiff ϕ_p ϕ n) :=
  (continuous_revMartingaleDiff hϕ_p hϕ n).measurable

/-- Pointwise kernel identity $P(\psi_n)(x) = 0$ for every normalized potential $\phi_p$. -/
theorem transferOp_revMartingaleDiff_eq_zero {ϕ_p : ShiftSpace S → ℝ}
    (hnorm : IsNormalizedPotential ϕ_p) (ϕ : ShiftSpace S → ℝ) (n : ℕ) (x : ShiftSpace S) :
    transferOp ϕ_p (revMartingaleDiff ϕ_p ϕ n) x = 0 := by
  rw [revMartingaleDiff_def, transferOp_sub, transferOp_add]
  dsimp only
  rw [transferOp_comp_leftShift hnorm (coboundaryH ϕ_p ϕ (n + 1)) x,
    coboundaryH_succ_eq_add_transferOp]
  ring

/-- Telescoping coboundary identity (equation `(1)`):
$\sum_{k=0}^{N-1} \psi_k(\sigma^k x) = \sum_{k=0}^{N-1} \phi(\sigma^k x) - H_N(\sigma^N x)$. -/
theorem sum_revMartingaleDiff_comp_eq (ϕ_p ϕ : ShiftSpace S → ℝ) (N : ℕ) (x : ShiftSpace S) :
    ∑ k ∈ Finset.range N, revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) =
      ∑ k ∈ Finset.range N, ϕ (leftShift^[k] x) - coboundaryH ϕ_p ϕ N (leftShift^[N] x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, revMartingaleDiff,
      ← Function.iterate_succ_apply' leftShift N x]
    ring

/-- Inverse-shift filtration $\mathcal{F}_n = \sigma^{-n}\mathcal{B}$ on `ShiftSpace S`. -/
@[instance_reducible]
def revFiltration (S : Type*) (n : ℕ) : MeasurableSpace (ShiftSpace S) :=
  MeasurableSpace.comap (leftShift^[n]) inferInstance

lemma antitone_revFiltration (S : Type*) : Antitone (revFiltration S) := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hcomp :
      (leftShift (S := S))^[m + k] = (leftShift (S := S))^[k] ∘ (leftShift (S := S))^[m] := by
    rw [Nat.add_comm m k, Function.iterate_add]
  rw [revFiltration, revFiltration, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_leftShift.iterate k).comap_le

lemma revFiltration_le (S : Type*) (n : ℕ) :
    revFiltration S n ≤ (inferInstance : MeasurableSpace (ShiftSpace S)) :=
  (measurable_leftShift.iterate n).comap_le

/-- Conditional-expectation identity $H_n \circ \sigma^n = \sum_{i < n} \mu[\phi \circ \sigma^i \mid
\sigma^{-n}\mathcal{B}]$ almost everywhere. -/
theorem coboundaryH_comp_ae_eq_condExp_sum {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (n : ℕ) :
    (fun x ↦ coboundaryH ϕ_p ϕ n (leftShift^[n] x)) =ᵐ[μ]
      ∑ i ∈ Finset.range n, μ[fun x ↦ ϕ (leftShift^[i] x) | revFiltration S n] := by
  have : IsProbabilityMeasure μ := hμ.1
  have hϕ_int : Integrable ϕ μ :=
    hϕ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_eq : ∀ x : ShiftSpace S, coboundaryH ϕ_p ϕ n (leftShift^[n] x) =
      ∑ i ∈ Finset.range n, (transferOp ϕ_p)^[n - i] ϕ (leftShift^[n] x) := fun x ↦ by
    rw [coboundaryH]
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨n - i, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [show n - (n - k) = k by omega]
  have h_each : ∀ i ∈ Finset.range n,
      (fun x ↦ (transferOp ϕ_p)^[n - i] ϕ (leftShift^[n] x)) =ᵐ[μ]
        μ[fun x ↦ ϕ (leftShift^[i] x) | revFiltration S n] := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hmp_i : MeasurePreserving (leftShift^[i]) μ μ := hμ.2.1.iterate i
    have hPn_int : Integrable ((transferOp ϕ_p)^[n - i] ϕ) μ :=
      ((hμ.isTransferOperator hcont hnorm).iterate hμ.2.1 (n - i)).integrable hϕ_int
    have hcomp_int : Integrable (fun x ↦ (transferOp ϕ_p)^[n - i] ϕ (leftShift^[n] x)) μ :=
      (hμ.2.1.iterate n).integrable_comp_of_integrable hPn_int
    have hcomp_meas : StronglyMeasurable[revFiltration S n]
        (fun x ↦ (transferOp ϕ_p)^[n - i] ϕ (leftShift^[n] x)) :=
      ((continuous_transferOp_iterate hcont hϕ (n - i)).measurable.comp
        (comap_measurable (leftShift^[n]))).stronglyMeasurable
    refine ae_eq_condExp_of_forall_setIntegral_eq (revFiltration_le S n)
      (hmp_i.integrable_comp_of_integrable hϕ_int)
      (fun _ _ _ ↦ hcomp_int.integrableOn) (fun s hs _ ↦ ?_) hcomp_meas.aestronglyMeasurable
    rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨s', hs', rfl⟩
    have hsplit :
        (leftShift (S := S))^[n] = (leftShift (S := S))^[n - i] ∘ (leftShift (S := S))^[i] := by
      rw [← Function.iterate_add, Nat.sub_add_cancel hi'.le]
    have hpre : leftShift^[n] ⁻¹' s' = leftShift^[i] ⁻¹' (leftShift^[n - i] ⁻¹' s') := by
      rw [hsplit, Set.preimage_comp]
    have hmap_Pn : AEStronglyMeasurable ((transferOp ϕ_p)^[n - i] ϕ) (μ.map (leftShift^[n])) := by
      rw [(hμ.2.1.iterate n).map_eq]; exact hPn_int.aestronglyMeasurable
    have hmap_ϕ : AEStronglyMeasurable ϕ (μ.map (leftShift^[i])) := by
      rw [hmp_i.map_eq]; exact hϕ_int.aestronglyMeasurable
    calc ∫ x in leftShift^[n] ⁻¹' s', (transferOp ϕ_p)^[n - i] ϕ (leftShift^[n] x) ∂μ
        = ∫ y in s', (transferOp ϕ_p)^[n - i] ϕ y ∂(μ.map (leftShift^[n])) :=
          (setIntegral_map hs' hmap_Pn (hμ.2.1.iterate n).aemeasurable).symm
      _ = ∫ y in s', (transferOp ϕ_p)^[n - i] ϕ y ∂μ := by rw [(hμ.2.1.iterate n).map_eq]
      _ = ∫ y in leftShift^[n - i] ⁻¹' s', ϕ y ∂μ :=
          ((hμ.isTransferOperator hcont hnorm).iterate hμ.2.1 (n - i)).integral_set
            (measurable_leftShift.iterate (n - i)) hϕ_int hs'
      _ = ∫ y in leftShift^[n - i] ⁻¹' s', ϕ y ∂(μ.map (leftShift^[i])) := by rw [hmp_i.map_eq]
      _ = ∫ x in leftShift^[i] ⁻¹' (leftShift^[n - i] ⁻¹' s'), ϕ (leftShift^[i] x) ∂μ :=
          setIntegral_map ((measurable_leftShift.iterate (n - i)) hs') hmap_ϕ hmp_i.aemeasurable
      _ = ∫ x in leftShift^[n] ⁻¹' s', ϕ (leftShift^[i] x) ∂μ := by rw [← hpre]
  have hsub0 : (fun x ↦ ∑ i ∈ Finset.range n,
      ((transferOp ϕ_p)^[n - i] ϕ (leftShift^[n] x) -
        μ[fun y ↦ ϕ (leftShift^[i] y) | revFiltration S n] x)) =ᵐ[μ] 0 := by
    refine eventuallyEq_finset_sum_real (Finset.range n) _ fun i hi ↦ ?_
    filter_upwards [h_each i hi] with x hx
    exact sub_eq_zero.mpr hx
  filter_upwards [hsub0] with x hx
  rw [hsum_eq x, Finset.sum_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  exact hx

/-- Reverse martingale difference identity $\mu[\psi_n \circ \sigma^n \mid \mathcal{F}_{n+1}] = 0$
almost everywhere. -/
theorem condExp_revMartingaleDiff_comp_eq_zero {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (n : ℕ) :
    μ[fun x ↦ revMartingaleDiff ϕ_p ϕ n (leftShift^[n] x) | revFiltration S (n + 1)] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hμ.1
  have hψ_cont : Continuous (revMartingaleDiff ϕ_p ϕ n) :=
    continuous_revMartingaleDiff hcont hϕ n
  have hψ_int : Integrable (revMartingaleDiff ϕ_p ϕ n) μ :=
    hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmp_n : MeasurePreserving (leftShift^[n]) μ μ := hμ.2.1.iterate n
  refine (ae_eq_condExp_of_forall_setIntegral_eq (revFiltration_le S (n + 1))
    (hmp_n.integrable_comp_of_integrable hψ_int) (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn)
    (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨s', hs', rfl⟩
  have hsplit : @Nat.iterate (ShiftSpace S) leftShift (n + 1) =
      @Function.comp (ShiftSpace S) (ShiftSpace S) (ShiftSpace S) leftShift
        (@Nat.iterate (ShiftSpace S) leftShift n) :=
    Function.iterate_succ' leftShift n
  have hpre : leftShift^[n + 1] ⁻¹' s' = leftShift^[n] ⁻¹' (leftShift ⁻¹' s') := by
    rw [hsplit, Set.preimage_comp]
  have hmap_ψ : AEStronglyMeasurable (revMartingaleDiff ϕ_p ϕ n) (μ.map (leftShift^[n])) := by
    rw [hmp_n.map_eq]; exact hψ_int.aestronglyMeasurable
  simp only [Pi.zero_apply, integral_zero]
  symm
  calc ∫ x in leftShift^[n + 1] ⁻¹' s', revMartingaleDiff ϕ_p ϕ n (leftShift^[n] x) ∂μ
      = ∫ x in leftShift^[n] ⁻¹' (leftShift ⁻¹' s'),
          revMartingaleDiff ϕ_p ϕ n (leftShift^[n] x) ∂μ := by rw [hpre]
    _ = ∫ y in leftShift ⁻¹' s', revMartingaleDiff ϕ_p ϕ n y ∂(μ.map (leftShift^[n])) :=
        (setIntegral_map (measurable_leftShift hs') hmap_ψ hmp_n.aemeasurable).symm
    _ = ∫ y in leftShift ⁻¹' s', revMartingaleDiff ϕ_p ϕ n y ∂μ := by rw [hmp_n.map_eq]
    _ = ∫ y in s', transferOp ϕ_p (revMartingaleDiff ϕ_p ϕ n) y ∂μ :=
        ((hμ.isTransferOperator hcont hnorm).integral_set measurable_leftShift hψ_int hs').symm
    _ = 0 := by
        simp_rw [transferOp_revMartingaleDiff_eq_zero hnorm]
        simp

end Coboundary

/-! ### 2. Time-reversed forward filtration and martingale on finite horizons -/

section ForwardMartingale

variable {S : Type*} [Fintype S]

/-- Forward filtration obtained by reversing `(revFiltration S k)_{0 ≤ k ≤ M}` on horizon `M`. -/
def fwdFiltration (S : Type*) (M : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ShiftSpace S)) where
  seq
    | 0 => ⊥
    | j + 1 => if j ≤ M then revFiltration S (M - j) else inferInstance
  mono' := by
    intro i j hij
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        dsimp only
        split_ifs with hi hj hj
        · exact antitone_revFiltration S (by omega)
        · exact revFiltration_le S (M - i)
        · omega
        · exact le_rfl
  le' := by
    intro j
    cases j with
    | zero => exact bot_le
    | succ j =>
      change (if j ≤ M then revFiltration S (M - j) else
        (inferInstance : MeasurableSpace (ShiftSpace S))) ≤
        (inferInstance : MeasurableSpace (ShiftSpace S))
      split_ifs
      · exact revFiltration_le S (M - j)
      · exact le_rfl

/-- Time-reversed forward martingale difference $Y_j = \psi_{M - j} \circ \sigma^{M - j}$ for
$0 \le j \le M$ (and $0$ for $j > M$). -/
noncomputable def fwdMartingaleDiff (ϕ_p ϕ : ShiftSpace S → ℝ) (M j : ℕ)
    (x : ShiftSpace S) : ℝ :=
  if j ≤ M then revMartingaleDiff ϕ_p ϕ (M - j) (leftShift^[M - j] x) else 0

lemma fwdMartingaleDiff_of_le (ϕ_p ϕ : ShiftSpace S → ℝ) {M j : ℕ} (hj : j ≤ M)
    (x : ShiftSpace S) :
    fwdMartingaleDiff ϕ_p ϕ M j x = revMartingaleDiff ϕ_p ϕ (M - j) (leftShift^[M - j] x) := by
  simp [fwdMartingaleDiff, hj]

lemma fwdMartingaleDiff_of_gt (ϕ_p ϕ : ShiftSpace S → ℝ) {M j : ℕ} (hj : M < j)
    (x : ShiftSpace S) :
    fwdMartingaleDiff ϕ_p ϕ M j x = 0 := by
  simp [fwdMartingaleDiff, not_le.mpr hj]

lemma stronglyMeasurable_fwdMartingaleDiff {ϕ_p ϕ : ShiftSpace S → ℝ}
    (hϕ_p : Continuous ϕ_p) (hϕ : Continuous ϕ) (M j : ℕ) :
    StronglyMeasurable[fwdFiltration S M (j + 1)] (fwdMartingaleDiff ϕ_p ϕ M j) := by
  by_cases hj : j ≤ M
  · have hm : fwdFiltration S M (j + 1) = revFiltration S (M - j) := by
      simp [fwdFiltration, hj]
    have hf : fwdMartingaleDiff ϕ_p ϕ M j =
        fun x ↦ revMartingaleDiff ϕ_p ϕ (M - j) (leftShift^[M - j] x) :=
      funext (fwdMartingaleDiff_of_le ϕ_p ϕ hj)
    rw [hm, hf]
    exact ((measurable_revMartingaleDiff hϕ_p hϕ (M - j)).comp
      (comap_measurable (leftShift^[M - j]))).stronglyMeasurable
  · have hf : fwdMartingaleDiff ϕ_p ϕ M j = 0 :=
      funext (fwdMartingaleDiff_of_gt ϕ_p ϕ (by omega))
    rw [hf]
    exact stronglyMeasurable_const

lemma integral_fwdMartingaleDiff_eq_zero {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (M j : ℕ) :
    ∫ x, fwdMartingaleDiff ϕ_p ϕ M j x ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hμ.1
  simp only [fwdMartingaleDiff]
  split_ifs with hj
  · have hψ_int : Integrable (revMartingaleDiff ϕ_p ϕ (M - j)) μ :=
      (continuous_revMartingaleDiff hcont hϕ (M - j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_map ((measurable_leftShift.iterate (M - j)).aemeasurable)
        (by rw [(hμ.2.1.iterate (M - j)).map_eq]; exact hψ_int.aestronglyMeasurable),
      (hμ.2.1.iterate (M - j)).map_eq, ← hμ.integral_transferOp hcont hnorm hψ_int]
    simp_rw [transferOp_revMartingaleDiff_eq_zero hnorm]
    simp
  · simp

lemma condExp_fwdMartingaleDiff_eq_zero {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (M j : ℕ) :
    μ[fwdMartingaleDiff ϕ_p ϕ M j | fwdFiltration S M j] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hμ.1
  cases j with
  | zero =>
    have hbot : fwdFiltration S M 0 = ⊥ := rfl
    have h0 : fwdMartingaleDiff ϕ_p ϕ M 0 =
        fun x ↦ revMartingaleDiff ϕ_p ϕ M (leftShift^[M] x) :=
      funext (fwdMartingaleDiff_of_le ϕ_p ϕ (Nat.zero_le M))
    have h0_int : ∫ x, revMartingaleDiff ϕ_p ϕ M (leftShift^[M] x) ∂μ = 0 := by
      simpa [fwdMartingaleDiff] using integral_fwdMartingaleDiff_eq_zero hcont hnorm hμ hϕ M 0
    rw [hbot, h0, condExp_bot']
    simp only [h0_int, smul_zero]
    rfl
  | succ j =>
    have hfl : fwdFiltration S M (j + 1) =
        if j ≤ M then revFiltration S (M - j) else inferInstance := rfl
    rw [hfl]
    split_ifs with hj
    · by_cases hj1 : j + 1 ≤ M
      · have hd : fwdMartingaleDiff ϕ_p ϕ M (j + 1) =
            fun x ↦ revMartingaleDiff ϕ_p ϕ (M - (j + 1)) (leftShift^[M - (j + 1)] x) :=
          funext (fwdMartingaleDiff_of_le ϕ_p ϕ hj1)
        rw [hd, show M - j = M - (j + 1) + 1 by omega]
        exact condExp_revMartingaleDiff_comp_eq_zero hcont hnorm hμ hϕ (M - (j + 1))
      · have hd0 : fwdMartingaleDiff ϕ_p ϕ M (j + 1) = 0 :=
          funext (fwdMartingaleDiff_of_gt ϕ_p ϕ (by omega))
        rw [hd0]
        exact EventuallyEq.of_eq condExp_zero
    · have hd0 : fwdMartingaleDiff ϕ_p ϕ M (j + 1) = 0 :=
        funext (fwdMartingaleDiff_of_gt ϕ_p ϕ (by omega))
      rw [hd0]
      exact EventuallyEq.of_eq condExp_zero

/-- Time-reversed forward martingale $S_k = \sum_{j < k} Y_j$ on horizon `M`. -/
noncomputable def fwdMartingale (ϕ_p ϕ : ShiftSpace S → ℝ) (M k : ℕ) (x : ShiftSpace S) : ℝ :=
  ∑ j ∈ Finset.range k, fwdMartingaleDiff ϕ_p ϕ M j x

@[simp, grind =]
lemma fwdMartingale_zero (ϕ_p ϕ : ShiftSpace S → ℝ) (M : ℕ) (x : ShiftSpace S) :
    fwdMartingale ϕ_p ϕ M 0 x = 0 := by
  simp [fwdMartingale]

private lemma continuous_fwdMartingaleDiff {ϕ_p ϕ : ShiftSpace S → ℝ}
    (hcont : Continuous ϕ_p) (hϕ : Continuous ϕ) (M j : ℕ) :
    Continuous (fwdMartingaleDiff ϕ_p ϕ M j) := by
  change Continuous (fun x ↦ if j ≤ M then revMartingaleDiff ϕ_p ϕ (M - j) (leftShift^[M - j] x)
    else 0)
  split_ifs
  · exact (continuous_revMartingaleDiff hcont hϕ (M - j)).comp
      (continuous_leftShift.iterate (M - j))
  · exact continuous_const

private lemma continuous_fwdMartingale {ϕ_p ϕ : ShiftSpace S → ℝ}
    (hcont : Continuous ϕ_p) (hϕ : Continuous ϕ) (M k : ℕ) :
    Continuous (fwdMartingale ϕ_p ϕ M k) := by
  induction k with
  | zero =>
    change Continuous (fun _ : ShiftSpace S ↦ (0 : ℝ))
    exact continuous_const
  | succ k ih =>
    have heq : fwdMartingale ϕ_p ϕ M (k + 1) =
        fun x ↦ fwdMartingale ϕ_p ϕ M k x + fwdMartingaleDiff ϕ_p ϕ M k x := by
      ext x; exact Finset.sum_range_succ _ k
    rw [heq]
    exact ih.add (continuous_fwdMartingaleDiff hcont hϕ M k)

/-- Reversing the time order identifies `fwdMartingale ϕ_p ϕ M (M + 1)` with the reverse
martingale difference sum $\sum_{k=0}^M \psi_k \circ \sigma^k$. -/
theorem fwdMartingale_eq_sum_revMartingaleDiff (ϕ_p ϕ : ShiftSpace S → ℝ) (M : ℕ)
    (x : ShiftSpace S) :
    fwdMartingale ϕ_p ϕ M (M + 1) x =
      ∑ k ∈ Finset.range (M + 1), revMartingaleDiff ϕ_p ϕ k (leftShift^[k] x) := by
  rw [fwdMartingale, ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [fwdMartingaleDiff_of_le ϕ_p ϕ (by omega : M - j ≤ M), show M - (M - j) = j by omega]

/-- `fwdMartingale ϕ_p ϕ M` is a genuine forward martingale with respect to `fwdFiltration S M`. -/
theorem martingale_fwdMartingale {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (M : ℕ) :
    Martingale (fwdMartingale ϕ_p ϕ M) (fwdFiltration S M) μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hadapt : StronglyAdapted (fwdFiltration S M) (fwdMartingale ϕ_p ϕ M) := fun k ↦
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (stronglyMeasurable_fwdMartingaleDiff hcont hϕ M j).mono
        ((fwdFiltration S M).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  have hdiff : fwdMartingale ϕ_p ϕ M t =
      fwdMartingale ϕ_p ϕ M s + fun x ↦ ∑ j ∈ Finset.Ico s t, fwdMartingaleDiff ϕ_p ϕ M j x := by
    ext x; simp only [fwdMartingale, Pi.add_apply]; rw [← Finset.sum_range_add_sum_Ico _ hst]
  have hint_s : Integrable (fwdMartingale ϕ_p ϕ M s) μ :=
    (continuous_fwdMartingale hcont hϕ M s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_j : ∀ j : ℕ, Integrable (fwdMartingaleDiff ϕ_p ϕ M j) μ := fun j ↦
    (continuous_fwdMartingaleDiff hcont hϕ M j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_ico : Integrable (fun x ↦ ∑ j ∈ Finset.Ico s t, fwdMartingaleDiff ϕ_p ϕ M j x) μ :=
    integrable_finset_sum_real _ _ fun j _ ↦ hint_j j
  rw [hdiff]
  refine (condExp_add hint_s hint_ico _).trans ?_
  have hs_ce : μ[fwdMartingale ϕ_p ϕ M s | fwdFiltration S M s] =ᵐ[μ]
      fwdMartingale ϕ_p ϕ M s :=
    (condExp_of_stronglyMeasurable ((fwdFiltration S M).le s) (hadapt s) hint_s).eventuallyEq
  have hico_ce : μ[fun x ↦ ∑ j ∈ Finset.Ico s t, fwdMartingaleDiff ϕ_p ϕ M j x |
      fwdFiltration S M s] =ᵐ[μ] 0 := by
    refine (condExp_finset_sum_real (Finset.Ico s t) _ fun j _ ↦ hint_j j).trans ?_
    have hzero_each : ∀ j ∈ Finset.Ico s t,
        μ[fwdMartingaleDiff ϕ_p ϕ M j | fwdFiltration S M s] =ᵐ[μ] 0 := fun j hj ↦ by
      have hsj : s ≤ j := (Finset.mem_Ico.mp hj).1
      calc μ[fwdMartingaleDiff ϕ_p ϕ M j | fwdFiltration S M s]
          =ᵐ[μ] μ[μ[fwdMartingaleDiff ϕ_p ϕ M j | fwdFiltration S M j] | fwdFiltration S M s] :=
            (condExp_condExp_of_le ((fwdFiltration S M).mono hsj)
              ((fwdFiltration S M).le j)).symm
        _ =ᵐ[μ] μ[0 | fwdFiltration S M s] :=
            condExp_congr_ae (condExp_fwdMartingaleDiff_eq_zero hcont hnorm hμ hϕ M j)
        _ =ᵐ[μ] 0 := EventuallyEq.of_eq condExp_zero
    filter_upwards [eventuallyEq_finset_sum_real (Finset.Ico s t) _ hzero_each] with x hx
    simpa using hx
  filter_upwards [hs_ce, hico_ce] with x h1 h2
  simp [h1, h2]

end ForwardMartingale

/-! ### 3. Explicit $L^\infty$ and symbolic Lipschitz bounds `(2)`, `(3)`, and `(5)` -/

section ExplicitBounds

variable {S : Type*} [Fintype S]

/-- Denominator scale $D = (1 - z_0^{-1/2})(1 - a - \varepsilon)\ln\sqrt{z_0} \in (0, 1)$. -/
noncomputable def mixingScaleD (θ C_p ε z₀ : ℝ) : ℝ :=
  (1 - z₀ ^ (-(1 / 2 : ℝ))) * (1 - mixingParamA θ C_p - ε) * Real.log (Real.sqrt z₀)

/-- Explicit formula for `mixingScaleD`. -/
lemma mixingScaleD_def (θ C_p ε z₀ : ℝ) :
    mixingScaleD θ C_p ε z₀ =
      (1 - z₀ ^ (-(1 / 2 : ℝ))) * (1 - mixingParamA θ C_p - ε) * Real.log (Real.sqrt z₀) := rfl

lemma mixingScaleD_pos {θ C_p ε z₀ : ℝ}
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) :
    0 < mixingScaleD θ C_p ε z₀ := by
  have hq_lt1 : z₀ ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)
  have h1aε : 0 < 1 - mixingParamA θ C_p - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
  have hs_gt1 : 1 < Real.sqrt z₀ := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1
  exact mul_pos (mul_pos (sub_pos.mpr hq_lt1) h1aε) (Real.log_pos hs_gt1)

lemma mixingScaleD_lt_one {θ C_p ε z₀ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) :
    mixingScaleD θ C_p ε z₀ < 1 := by
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  have hq_pos : 0 < z₀ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hz₀_pos _
  have hq_lt1 : z₀ ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)
  have ha := mixingParamA_mem_Ioo hθ hCp
  have h1aε_pos : 0 < 1 - mixingParamA θ C_p - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
  have h1aε_lt1 : 1 - mixingParamA θ C_p - ε < 1 := by linarith [ha.1, hε.1]
  have hz₀_lt_e2 : z₀ < Real.exp 2 := by
    rw [mixingUpperBoundZ0_def] at hz₀
    exact hz₀.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs_lt_e : Real.sqrt z₀ < Real.exp 1 := (Real.sqrt_lt_sqrt hz₀_pos.le hz₀_lt_e2).trans_eq
    (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos 1).le])
  have hlog_pos : 0 < Real.log (Real.sqrt z₀) :=
    Real.log_pos (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1)
  have hlog_lt1 : Real.log (Real.sqrt z₀) < 1 :=
    (Real.log_lt_log (Real.sqrt_pos.mpr hz₀_pos) hs_lt_e).trans_eq (Real.log_exp 1)
  have h12 : (1 - z₀ ^ (-(1 / 2 : ℝ))) * (1 - mixingParamA θ C_p - ε) < 1 := by nlinarith
  rw [mixingScaleD]; nlinarith

private lemma rpow_neg_half_eq_inv_sqrt {z₀ : ℝ} (hz₀ : 0 ≤ z₀) :
    z₀ ^ (-(1 / 2 : ℝ)) = (Real.sqrt z₀)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz₀]

/-- Uniform coboundary sup-norm bound (equation `(2)`):
$|H_n(x)| \le \frac{C_\phi z_0^{-1/2}}{D}$. -/
theorem abs_coboundaryH_le {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (n : ℕ) (x : ShiftSpace S) :
    |coboundaryH ϕ_p ϕ n x| ≤ C_ϕ * z₀ ^ (-(1 / 2 : ℝ)) / mixingScaleD θ C_p ε z₀ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  set q : ℝ := z₀ ^ (-(1 / 2 : ℝ))
  have hq_nn : 0 ≤ q := Real.rpow_nonneg hz₀_pos.le _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)
  set K : ℝ := C_ϕ / (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε))
  have hK_nn : 0 ≤ K := div_nonneg (zero_le_one.trans hϕ.1)
    (mul_nonneg (Real.log_pos (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1)).le
      (by linarith [hε.2.trans_le (min_le_left _ _)]))
  have hterm : ∀ i ∈ Finset.Icc 1 n, |(transferOp ϕ_p)^[i] ϕ x| ≤ K * q ^ i := fun i _ ↦ by
    have hdec := correlation_decay_error_le hθ hnorm hϕ_p hμ hϕ hε hz₀ i
    have habs : |(transferOp ϕ_p)^[i] ϕ x| ≤
        supNorm (fun y ↦ (transferOp ϕ_p)^[i] (fun z ↦ ϕ z - ∫ w, ϕ w ∂μ) y) := by
      simp only [hmean, sub_zero]
      exact abs_le_supNorm (continuous_transferOp_iterate (hϕ_p.continuous hθ)
        (hϕ.continuous hθ) i) x
    refine habs.trans (hdec.trans_eq ?_)
    rw [Real.rpow_neg (Real.sqrt_nonneg z₀), Real.rpow_natCast, ← inv_pow,
      ← rpow_neg_half_eq_inv_sqrt hz₀_pos.le]
    dsimp [K]; ring
  have hsum_q : ∑ i ∈ Finset.Icc 1 n, q ^ i ≤ q / (1 - q) := by
    have hIcc : ∑ i ∈ Finset.Icc 1 n, q ^ i = q * ∑ j ∈ Finset.range n, q ^ j := by
      rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext k; simp,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm, pow_succ']
    rw [hIcc, geom_sum_eq hq_lt1.ne,
      show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
        have hne : q - 1 ≠ 0 := by linarith
        have hne' : 1 - q ≠ 0 := by linarith
        field_simp [hne, hne']; ring, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hq_nn
      (by linarith [pow_nonneg hq_nn n])) (sub_pos.mpr hq_lt1).le
  calc |coboundaryH ϕ_p ϕ n x|
      ≤ ∑ i ∈ Finset.Icc 1 n, |(transferOp ϕ_p)^[i] ϕ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 n, K * q ^ i := Finset.sum_le_sum hterm
    _ = K * ∑ i ∈ Finset.Icc 1 n, q ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (q / (1 - q)) := mul_le_mul_of_nonneg_left hsum_q hK_nn
    _ = C_ϕ * z₀ ^ (-(1 / 2 : ℝ)) / mixingScaleD θ C_p ε z₀ := by
        dsimp [K, q, mixingScaleD]; field_simp

/-- Uniform reverse-martingale-difference bound (equation `(3)`):
$|\psi_n(x)| \le \frac{3 C_\phi}{D}$. -/
theorem abs_revMartingaleDiff_le {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (n : ℕ) (x : ShiftSpace S) :
    |revMartingaleDiff ϕ_p ϕ n x| ≤ 3 * C_ϕ / mixingScaleD θ C_p ε z₀ := by
  have hD_pos := mixingScaleD_pos hε hz₀
  have hCϕ_nn : 0 ≤ C_ϕ := zero_le_one.trans hϕ.1
  have hH1 := abs_coboundaryH_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ n x
  have hH2 := abs_coboundaryH_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ (n + 1) (leftShift x)
  have hϕ_le : C_ϕ ≤ C_ϕ / mixingScaleD θ C_p ε z₀ :=
    le_div_self hCϕ_nn hD_pos (mixingScaleD_lt_one hθ hϕ_p.1 hε hz₀).le
  have hH_le : C_ϕ * z₀ ^ (-(1 / 2 : ℝ)) / mixingScaleD θ C_p ε z₀ ≤
      C_ϕ / mixingScaleD θ C_p ε z₀ :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hCϕ_nn
      (Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)).le) hD_pos.le
  rw [revMartingaleDiff, sub_eq_add_neg]
  have htri1 := abs_add_le (ϕ x + coboundaryH ϕ_p ϕ n x) (-coboundaryH ϕ_p ϕ (n + 1) (leftShift x))
  rw [abs_neg] at htri1
  have htri2 := abs_add_le (ϕ x) (coboundaryH ϕ_p ϕ n x)
  linarith [hϕ.2.1 x, hH1, hH2, hϕ_le, hH_le,
    show C_ϕ / mixingScaleD θ C_p ε z₀ + C_ϕ / mixingScaleD θ C_p ε z₀ +
      C_ϕ / mixingScaleD θ C_p ε z₀ = 3 * C_ϕ / mixingScaleD θ C_p ε z₀ by ring]

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    linarith
  · rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hu)), abs_of_neg hu, neg_sub]
    have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    have hu_nn : 0 ≤ -u := by linarith
    exact h1.trans (le_mul_of_one_le_right hu_nn (Real.one_le_exp hu_nn))

/-- Symbolic Lipschitz regularity of $P^n \phi$ for $n \ge 1$ (lines 330–337):
$|(P^n \phi)(x_1) - (P^n \phi)(x_2)| \le 2 \theta C_\phi e^{C_p \theta (1-\theta)^{-1}} C_p
(1-\theta)^{-1} d_\theta(x_1, x_2)$. -/
theorem transferOp_iterate_sub_le_lipschitz {θ C_p C_ϕ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ)
    {n : ℕ} (hn : 1 ≤ n) (x₁ x₂ : ShiftSpace S) :
    |(transferOp ϕ_p)^[n] ϕ x₁ - (transferOp ϕ_p)^[n] ϕ x₂| ≤
      2 * θ * C_ϕ * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * (1 - θ)⁻¹ * shiftDist θ x₁ x₂ := by
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hinv_nn : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr h1θ_pos.le
  have hCp_pos : 0 < C_p := zero_lt_one.trans_le hϕ_p.1
  have harg_nn : 0 ≤ C_p * θ * (1 - θ)⁻¹ := mul_nonneg (mul_nonneg hCp_pos.le hθ.1.le) hinv_nn
  have hCϕ_nn : 0 ≤ C_ϕ := zero_le_one.trans hϕ.1
  have hd_nn : 0 ≤ shiftDist θ x₁ x₂ := shiftDist_nonneg hθ.1.le x₁ x₂
  have hd_le1 : shiftDist θ x₁ x₂ ≤ 1 := shiftDist_le_one hθ x₁ x₂
  rw [transferOp_iterate_eq_sum_prependWord, transferOp_iterate_eq_sum_prependWord,
    ← Finset.sum_sub_distrib]
  let A : (Fin n → S) → ShiftSpace S → ℝ := fun w x ↦
    ∑ i : Fin n, ϕ_p (leftShift^[i.val] (prependWord w x))
  have hA_diff : ∀ w : Fin n → S,
      |A w x₁ - A w x₂| ≤ C_p * θ * (1 - θ)⁻¹ * shiftDist θ x₁ x₂ := fun w ↦ by
    dsimp only [A]; rw [← Finset.sum_sub_distrib]
    have hstep : ∀ i : Fin n,
        |ϕ_p (leftShift^[i.val] (prependWord w x₁)) -
          ϕ_p (leftShift^[i.val] (prependWord w x₂))| ≤
        C_p * θ ^ (n - i.val) * shiftDist θ x₁ x₂ := fun i ↦ by
      have hid : shiftDist θ (leftShift^[i.val] (prependWord w x₁))
          (leftShift^[i.val] (prependWord w x₂)) ≤ θ ^ (n - i.val) * shiftDist θ x₁ x₂ := by
        by_cases hxy : x₁ = x₂
        · subst hxy; simp
        · obtain ⟨m, hm⟩ : ∃ m, shiftDist θ x₁ x₂ = θ ^ m :=
            ⟨sInf {k : ℕ | x₁ k ≠ x₂ k}, shiftDist_of_ne θ hxy⟩
          rw [hm, ← pow_add, shiftDist_le_pow_iff hθ]
          intro k hk
          simp only [leftShift_iterate_apply]
          have hlt_or : k + i.val < n ∨ n ≤ k + i.val := lt_or_ge _ _
          rcases hlt_or with hlt | hge
          · simp [prependWord_apply_lt _ _ hlt]
          · rw [prependWord_apply_ge _ _ hge, prependWord_apply_ge _ _ hge]
            exact ((shiftDist_le_pow_iff hθ).mp hm.le) (k + i.val - n) (by omega)
      exact (hϕ_p.2.2 _ _).trans ((mul_le_mul_of_nonneg_left hid hCp_pos.le).trans_eq (by ring))
    have hsum_pow : ∑ i : Fin n, θ ^ (n - i.val) ≤ θ * (1 - θ)⁻¹ := by
      have hre : ∑ i : Fin n, θ ^ (n - i.val) = ∑ j ∈ Finset.range n, θ ^ (j + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ θ ^ (n - j)),
          ← Finset.sum_range_reflect (fun j ↦ θ ^ (n - j)) n]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj; congr 1; omega
      rw [hre]
      simp_rw [pow_succ', ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (((summable_geometric_of_lt_one hθ.1.le hθ.2).sum_le_tsum (Finset.range n)
          (fun k _ ↦ pow_nonneg hθ.1.le k)).trans_eq
          (tsum_geometric_of_lt_one hθ.1.le hθ.2)) hθ.1.le
    calc |∑ i : Fin n, (ϕ_p (leftShift^[i.val] (prependWord w x₁)) -
            ϕ_p (leftShift^[i.val] (prependWord w x₂)))|
        ≤ ∑ i : Fin n, |ϕ_p (leftShift^[i.val] (prependWord w x₁)) -
            ϕ_p (leftShift^[i.val] (prependWord w x₂))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, C_p * θ ^ (n - i.val) * shiftDist θ x₁ x₂ :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = C_p * (∑ i : Fin n, θ ^ (n - i.val)) * shiftDist θ x₁ x₂ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C_p * (θ * (1 - θ)⁻¹) * shiftDist θ x₁ x₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_pow hCp_pos.le) hd_nn
      _ = C_p * θ * (1 - θ)⁻¹ * shiftDist θ x₁ x₂ := by ring
  have hterm : ∀ w : Fin n → S,
      |Real.exp (A w x₁) * ϕ (prependWord w x₁) - Real.exp (A w x₂) * ϕ (prependWord w x₂)| ≤
        Real.exp (A w x₂) * (C_ϕ * (Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹ +
          θ ^ n) * shiftDist θ x₁ x₂) := fun w ↦ by
    have hsplit : Real.exp (A w x₁) * ϕ (prependWord w x₁) -
        Real.exp (A w x₂) * ϕ (prependWord w x₂) =
        Real.exp (A w x₂) * (ϕ (prependWord w x₁) * (Real.exp (A w x₁ - A w x₂) - 1) +
          (ϕ (prependWord w x₁) - ϕ (prependWord w x₂))) := by
      rw [Real.exp_sub]; field_simp [Real.exp_ne_zero]; ring
    rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hAd := hA_diff w
    have hAd_cap : |A w x₁ - A w x₂| ≤ C_p * θ * (1 - θ)⁻¹ :=
      hAd.trans (mul_le_of_le_one_right harg_nn hd_le1)
    have hexp_term : |ϕ (prependWord w x₁)| * |Real.exp (A w x₁ - A w x₂) - 1| ≤
        C_ϕ * (Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹ * shiftDist θ x₁ x₂) := by
      refine (mul_le_mul (hϕ.2.1 _) ((abs_exp_sub_one_le _).trans
        (mul_le_mul hAd (Real.exp_le_exp.mpr hAd_cap) (Real.exp_pos _).le
          (mul_nonneg harg_nn hd_nn)))
        (abs_nonneg _) hCϕ_nn).trans_eq (by ring)
    have hϕ_term : |ϕ (prependWord w x₁) - ϕ (prependWord w x₂)| ≤
        C_ϕ * θ ^ n * shiftDist θ x₁ x₂ :=
      (hϕ.2.2 _ _).trans_eq (by rw [shiftDist_prependWord]; ring)
    calc |ϕ (prependWord w x₁) * (Real.exp (A w x₁ - A w x₂) - 1) +
            (ϕ (prependWord w x₁) - ϕ (prependWord w x₂))|
        ≤ |ϕ (prependWord w x₁) * (Real.exp (A w x₁ - A w x₂) - 1)| +
            |ϕ (prependWord w x₁) - ϕ (prependWord w x₂)| := abs_add_le _ _
      _ = |ϕ (prependWord w x₁)| * |Real.exp (A w x₁ - A w x₂) - 1| +
            |ϕ (prependWord w x₁) - ϕ (prependWord w x₂)| := by rw [abs_mul]
      _ ≤ C_ϕ * (Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹ * shiftDist θ x₁ x₂) +
            C_ϕ * θ ^ n * shiftDist θ x₁ x₂ := add_le_add hexp_term hϕ_term
      _ = C_ϕ * (Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹ + θ ^ n) *
            shiftDist θ x₁ x₂ := by ring
  have hsum_w := sum_exp_prependWord_eq_one hnorm n x₂
  have hθn_le : θ ^ n ≤ Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹ := by
    have hpow1 : θ ^ n ≤ θ := by
      simpa using pow_le_pow_of_le_one hθ.1.le hθ.2.le hn
    have h1_le_exp : 1 ≤ Real.exp (C_p * θ * (1 - θ)⁻¹) := Real.one_le_exp harg_nn
    have h1_le_inv : 1 ≤ (1 - θ)⁻¹ := (one_le_inv₀ h1θ_pos).mpr (by linarith [hθ.1])
    have hb0 : 0 ≤ Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le hCp_pos.le) hθ.1.le
    exact hpow1.trans (by
      simpa using mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul h1_le_exp hϕ_p.1 zero_le_one (Real.exp_pos _).le) hθ.1.le)
        h1_le_inv zero_le_one hb0)
  calc |∑ w : Fin n → S, (Real.exp (A w x₁) * ϕ (prependWord w x₁) -
          Real.exp (A w x₂) * ϕ (prependWord w x₂))|
      ≤ ∑ w : Fin n → S, |Real.exp (A w x₁) * ϕ (prependWord w x₁) -
          Real.exp (A w x₂) * ϕ (prependWord w x₂)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Fin n → S, Real.exp (A w x₂) *
          (C_ϕ * (Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹ + θ ^ n) *
            shiftDist θ x₁ x₂) := Finset.sum_le_sum fun w _ ↦ hterm w
    _ = (∑ w : Fin n → S, Real.exp (A w x₂)) *
          (C_ϕ * (Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹ + θ ^ n) *
            shiftDist θ x₁ x₂) := (Finset.sum_mul _ _ _).symm
    _ = C_ϕ * (Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹ + θ ^ n) *
          shiftDist θ x₁ x₂ := by rw [hsum_w, one_mul]
    _ ≤ C_ϕ * (2 * (Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * θ * (1 - θ)⁻¹)) *
          shiftDist θ x₁ x₂ := by
        have hCp_nn : 0 ≤ C_ϕ := hCϕ_nn
        gcongr
        linarith
    _ = 2 * θ * C_ϕ * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * (1 - θ)⁻¹ * shiftDist θ x₁ x₂ := by
        ring

/-- Symbolic Lipschitz bound for the coboundary $H_n$ (line 339):
$|H_n(x_1) - H_n(x_2)| \le 2 n \theta C_\phi e^{C_p \theta (1-\theta)^{-1}} C_p (1-\theta)^{-1}
d_\theta(x_1, x_2)$. -/
theorem coboundaryH_sub_le_lipschitz {θ C_p C_ϕ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ)
    (n : ℕ) (x₁ x₂ : ShiftSpace S) :
    |coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ n x₂| ≤
      2 * (n : ℝ) * θ * C_ϕ * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * (1 - θ)⁻¹ *
        shiftDist θ x₁ x₂ := by
  rw [coboundaryH, coboundaryH, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi ↦ transferOp_iterate_sub_le_lipschitz hθ hnorm hϕ_p hϕ
    (Finset.mem_Icc.mp hi).1 x₁ x₂).trans_eq ?_
  simp [Nat.card_Icc]; ring

lemma mul_shiftDist_leftShift_le {S' : Type*} {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (x₁ x₂ : ShiftSpace S') :
    θ * shiftDist θ (leftShift x₁) (leftShift x₂) ≤ shiftDist θ x₁ x₂ := by
  by_cases h12 : x₁ = x₂
  · subst h12; simp
  · by_cases h0 : x₁ 0 = x₂ 0
    · have heq : prepend (x₁ 0) (leftShift x₁) = x₁ := prepend_zero_leftShift x₁
      have heq' : prepend (x₁ 0) (leftShift x₂) = x₂ := by
        calc prepend (x₁ 0) (leftShift x₂) = prepend (x₂ 0) (leftShift x₂) := by rw [h0]
          _ = x₂ := prepend_zero_leftShift x₂
      have hd_eq : θ * shiftDist θ (leftShift x₁) (leftShift x₂) = shiftDist θ x₁ x₂ := by
        calc θ * shiftDist θ (leftShift x₁) (leftShift x₂)
            = shiftDist θ (prepend (x₁ 0) (leftShift x₁)) (prepend (x₁ 0) (leftShift x₂)) :=
              (shiftDist_prepend_same θ (x₁ 0) (leftShift x₁) (leftShift x₂)).symm
          _ = shiftDist θ x₁ x₂ := by rw [heq, heq']
      exact hd_eq.le
    · have hd1 : shiftDist θ x₁ x₂ = 1 := by
        rw [shiftDist_of_ne θ h12]
        have hs0 : sInf {n : ℕ | x₁ n ≠ x₂ n} = 0 :=
          Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
        simp [hs0]
      calc θ * shiftDist θ (leftShift x₁) (leftShift x₂)
          ≤ θ * 1 := mul_le_mul_of_nonneg_left (shiftDist_le_one hθ _ _) hθ.1.le
        _ ≤ 1 := by linarith [hθ.2]
        _ = shiftDist θ x₁ x₂ := hd1.symm

/-- Symbolic Lipschitz regularity of $\psi_n$ (equation `(5)`, line 341):
$|\psi_n(x_1) - \psi_n(x_2)| \le (4n + 3) C_\phi e^{C_p \theta (1-\theta)^{-1}} C_p (1-\theta)^{-1}
d_\theta(x_1, x_2)$. -/
theorem revMartingaleDiff_sub_le_lipschitz {θ C_p C_ϕ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ)
    (n : ℕ) (x₁ x₂ : ShiftSpace S) :
    |revMartingaleDiff ϕ_p ϕ n x₁ - revMartingaleDiff ϕ_p ϕ n x₂| ≤
      (4 * (n : ℝ) + 3) * C_ϕ * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * (1 - θ)⁻¹ *
        shiftDist θ x₁ x₂ := by
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hinv_nn : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr h1θ_pos.le
  have hCp_nn : 0 ≤ C_p := zero_le_one.trans hϕ_p.1
  have hCϕ_nn : 0 ≤ C_ϕ := zero_le_one.trans hϕ.1
  have hd_nn : 0 ≤ shiftDist θ x₁ x₂ := shiftDist_nonneg hθ.1.le x₁ x₂
  set K : ℝ := C_ϕ * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * (1 - θ)⁻¹
  have hK_ge_Cϕ : C_ϕ ≤ K := by
    have h1 : 1 ≤ Real.exp (C_p * θ * (1 - θ)⁻¹) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hCp_nn hθ.1.le) hinv_nn)
    have h2 : 1 ≤ (1 - θ)⁻¹ := (one_le_inv₀ h1θ_pos).mpr (by linarith [hθ.1])
    calc C_ϕ = C_ϕ * 1 * 1 * 1 := by ring
      _ ≤ C_ϕ * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * (1 - θ)⁻¹ := by
          gcongr
          exact hϕ_p.1
  have hK_nn : 0 ≤ K := hCϕ_nn.trans hK_ge_Cϕ
  have hϕ_diff : |ϕ x₁ - ϕ x₂| ≤ K * shiftDist θ x₁ x₂ :=
    (hϕ.2.2 x₁ x₂).trans (mul_le_mul_of_nonneg_right hK_ge_Cϕ hd_nn)
  have hHn_diff : |coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ n x₂| ≤
      2 * (n : ℝ) * K * shiftDist θ x₁ x₂ := by
    refine (coboundaryH_sub_le_lipschitz hθ hnorm hϕ_p hϕ n x₁ x₂).trans ?_
    calc 2 * (n : ℝ) * θ * C_ϕ * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * (1 - θ)⁻¹ *
          shiftDist θ x₁ x₂
        = 2 * (n : ℝ) * θ * K * shiftDist θ x₁ x₂ := by dsimp [K]; ring
      _ ≤ 2 * (n : ℝ) * 1 * K * shiftDist θ x₁ x₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hθ.2.le (by positivity)) hK_nn) hd_nn
      _ = 2 * (n : ℝ) * K * shiftDist θ x₁ x₂ := by ring
  have hHn1_diff : |coboundaryH ϕ_p ϕ (n + 1) (leftShift x₁) -
      coboundaryH ϕ_p ϕ (n + 1) (leftShift x₂)| ≤ (2 * (n : ℝ) + 2) * K * shiftDist θ x₁ x₂ := by
    have h1 := coboundaryH_sub_le_lipschitz hθ hnorm hϕ_p hϕ (n + 1) (leftShift x₁) (leftShift x₂)
    have h2 := mul_shiftDist_leftShift_le hθ x₁ x₂
    calc |coboundaryH ϕ_p ϕ (n + 1) (leftShift x₁) -
            coboundaryH ϕ_p ϕ (n + 1) (leftShift x₂)|
        ≤ (2 * ((n + 1 : ℕ) : ℝ) * K) * (θ * shiftDist θ (leftShift x₁) (leftShift x₂)) :=
          h1.trans_eq (by dsimp [K]; ring)
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ) * K) * shiftDist θ x₁ x₂ :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * (n : ℝ) + 2) * K * shiftDist θ x₁ x₂ := by push_cast; ring
  rw [revMartingaleDiff, revMartingaleDiff]
  have htri : |(ϕ x₁ + coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ (n + 1) (leftShift x₁)) -
      (ϕ x₂ + coboundaryH ϕ_p ϕ n x₂ - coboundaryH ϕ_p ϕ (n + 1) (leftShift x₂))| ≤
      |ϕ x₁ - ϕ x₂| + |coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ n x₂| +
        |coboundaryH ϕ_p ϕ (n + 1) (leftShift x₁) - coboundaryH ϕ_p ϕ (n + 1) (leftShift x₂)| := by
    have heq : (ϕ x₁ + coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ (n + 1) (leftShift x₁)) -
        (ϕ x₂ + coboundaryH ϕ_p ϕ n x₂ - coboundaryH ϕ_p ϕ (n + 1) (leftShift x₂)) =
        ((ϕ x₁ - ϕ x₂) + (coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ n x₂)) +
          (-(coboundaryH ϕ_p ϕ (n + 1) (leftShift x₁) -
            coboundaryH ϕ_p ϕ (n + 1) (leftShift x₂))) := by ring
    rw [heq]
    have h1 := abs_add_le ((ϕ x₁ - ϕ x₂) + (coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ n x₂))
      (-(coboundaryH ϕ_p ϕ (n + 1) (leftShift x₁) -
        coboundaryH ϕ_p ϕ (n + 1) (leftShift x₂)))
    have h2 := abs_add_le (ϕ x₁ - ϕ x₂) (coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ n x₂)
    rw [abs_neg] at h1
    linarith
  calc |ϕ x₁ + coboundaryH ϕ_p ϕ n x₁ - coboundaryH ϕ_p ϕ (n + 1) (leftShift x₁) -
          (ϕ x₂ + coboundaryH ϕ_p ϕ n x₂ - coboundaryH ϕ_p ϕ (n + 1) (leftShift x₂))|
      ≤ K * shiftDist θ x₁ x₂ + 2 * (n : ℝ) * K * shiftDist θ x₁ x₂ +
          (2 * (n : ℝ) + 2) * K * shiftDist θ x₁ x₂ := by linarith
    _ = (4 * (n : ℝ) + 3) * C_ϕ * Real.exp (C_p * θ * (1 - θ)⁻¹) * C_p * (1 - θ)⁻¹ *
          shiftDist θ x₁ x₂ := by dsimp [K]; ring

end ExplicitBounds

/-! ### 4. Asymptotic variance $\Sigma^2$ and Green–Kubo convergence bounds `(4)` -/

section AsymptoticVariance

/-- Green–Kubo asymptotic variance
$\Sigma^2 = \mathbb{E}[\phi^2] + 2 \sum_{i \ge 1} \mathbb{E}[\phi \cdot (\phi \circ \sigma^i)]$. -/
noncomputable def asymptoticVar {S : Type*} (ϕ : ShiftSpace S → ℝ) (μ : Measure (ShiftSpace S)) :
    ℝ :=
  (∫ x, ϕ x ^ 2 ∂μ) + 2 * ∑' i : ℕ, ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ

lemma asymptoticVar_def {S : Type*} (ϕ : ShiftSpace S → ℝ) (μ : Measure (ShiftSpace S)) :
    asymptoticVar ϕ μ =
      (∫ x, ϕ x ^ 2 ∂μ) + 2 * ∑' i : ℕ, ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ := rfl

variable {S : Type*} [Fintype S]

lemma abs_integral_mul_iterate_le {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (k : ℕ) :
    |∫ x, ϕ x * ϕ (leftShift^[k] x) ∂μ| ≤
      C_ϕ ^ 2 * (z₀ ^ (-(1 / 2 : ℝ))) ^ k /
        (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  have hϕ_cont : Continuous ϕ := hϕ.continuous hθ
  have hϕ_int : Integrable ϕ μ :=
    hϕ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hϕ_mem : MemLp ϕ ∞ μ :=
    memLp_top_of_bound hϕ_int.aestronglyMeasurable C_ϕ (Eventually.of_forall hϕ.2.1)
  have hdual : ∫ x, ϕ x * ϕ (leftShift^[k] x) ∂μ = ∫ x, ϕ x * (transferOp ϕ_p)^[k] ϕ x ∂μ := by
    have hd := ((hμ.isTransferOperator (hϕ_p.continuous hθ) hnorm).iterate hμ.2.1 k).integral_mul
      hϕ_int hϕ_mem
    simpa [mul_comm] using hd.symm
  have hPn_bdd : ∀ x, |(transferOp ϕ_p)^[k] ϕ x| ≤
      (Real.sqrt z₀) ^ (-(k : ℝ)) /
        (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) * C_ϕ := fun x ↦ by
    have hdec := correlation_decay_error_le hθ hnorm hϕ_p hμ hϕ hε hz₀ k
    have habs : |(transferOp ϕ_p)^[k] ϕ x| ≤
        supNorm (fun y ↦ (transferOp ϕ_p)^[k] (fun z ↦ ϕ z - ∫ w, ϕ w ∂μ) y) := by
      simp only [hmean, sub_zero]
      exact abs_le_supNorm (continuous_transferOp_iterate (hϕ_p.continuous hθ) hϕ_cont k) x
    exact habs.trans hdec
  have hprod_int : Integrable (fun x ↦ ϕ x * (transferOp ϕ_p)^[k] ϕ x) μ :=
    (hϕ_cont.mul (continuous_transferOp_iterate (hϕ_p.continuous hθ)
      hϕ_cont k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M : ℝ := C_ϕ * ((Real.sqrt z₀) ^ (-(k : ℝ)) /
    (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) * C_ϕ)
  rw [hdual, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hprod_int.norm (integrable_const M) fun x ↦ ?_).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hϕ.2.1 x) (hPn_bdd x) (abs_nonneg _) (zero_le_one.trans hϕ.1)
  · dsimp [M]
    have hL_pos : 0 < Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε) :=
      mul_pos (Real.log_pos (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1))
        (by linarith [hε.2.trans_le (min_le_left _ _)])
    rw [integral_const, probReal_univ, one_smul, Real.rpow_neg (Real.sqrt_nonneg z₀),
      Real.rpow_natCast, ← inv_pow, ← rpow_neg_half_eq_inv_sqrt hz₀_pos.le]
    field_simp [hL_pos.ne']; exact le_rfl

lemma summable_autocovariance {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) :
    Summable fun i : ℕ ↦ ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ := by
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  set q : ℝ := z₀ ^ (-(1 / 2 : ℝ))
  have hq_nn : 0 ≤ q := Real.rpow_nonneg hz₀_pos.le _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left
    (C_ϕ ^ 2 * q / (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)))) fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_integral_mul_iterate_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ (i + 1)).trans_eq
    (by dsimp [q]; rw [pow_succ']; ring)

lemma integral_birkhoff_sq_eq {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (N : ℕ) :
    ∫ x, (∑ k ∈ Finset.range N, ϕ (leftShift^[k] x)) ^ 2 ∂μ =
      (N : ℝ) * ∫ x, ϕ x ^ 2 ∂μ +
        2 * ∑ i ∈ Finset.Icc 1 (N - 1), ((N - i : ℕ) : ℝ) * ∫ x, ϕ x * ϕ (leftShift^[i] x) ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hint_pair : ∀ a b : ℕ,
      Integrable (fun x ↦ ϕ (leftShift^[a] x) * ϕ (leftShift^[b] x)) μ := fun a b ↦
    ((hϕ.comp (continuous_leftShift.iterate a)).mul
      (hϕ.comp (continuous_leftShift.iterate b))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcov : ∀ a b : ℕ, a ≤ b →
      ∫ x, ϕ (leftShift^[a] x) * ϕ (leftShift^[b] x) ∂μ =
        ∫ x, ϕ x * ϕ (leftShift^[b - a] x) ∂μ := fun a b hab ↦ by
    have hgi : Integrable (fun y ↦ ϕ y * ϕ (leftShift^[b - a] y)) μ :=
      (hϕ.mul (hϕ.comp (continuous_leftShift.iterate (b - a)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ x, ϕ (leftShift^[a] x) * ϕ (leftShift^[b] x) ∂μ =
        ∫ x, (fun y ↦ ϕ y * ϕ (leftShift^[b - a] y)) (leftShift^[a] x) ∂μ := by
      congr 1; ext x; simp [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
    rw [h1, ← integral_map (f := fun y ↦ ϕ y * ϕ (leftShift^[b - a] y))
        ((measurable_leftShift.iterate a).aemeasurable)
        (by rw [(hμ.2.1.iterate a).map_eq]; exact hgi.aestronglyMeasurable),
      (hμ.2.1.iterate a).map_eq]
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finset_sum_real _ _ fun a _ ↦
    integrable_finset_sum_real _ _ fun b _ ↦ hint_pair a b]
  simp_rw [integral_finset_sum_real _ _ fun b _ ↦ hint_pair _ b]
  have hdiag : ∑ a ∈ Finset.range N, (if True then ∫ x, ϕ x ^ 2 ∂μ else 0) =
      (N : ℝ) * ∫ x, ϕ x ^ 2 ∂μ := by simp [nsmul_eq_mul]
  have hoff : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      (if a < b then ∫ x, ϕ x * ϕ (leftShift^[b - a] x) ∂μ else 0) =
      ∑ i ∈ Finset.Icc 1 (N - 1), ((N - i : ℕ) : ℝ) * ∫ x, ϕ x * ϕ (leftShift^[i] x) ∂μ := by
    have hfib : (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        if a < b then ∫ x, ϕ x * ϕ (leftShift^[b - a] x) ∂μ else 0) =
        ∑ i ∈ Finset.Icc 1 (N - 1), ∑ a ∈ Finset.range N,
          if a + i < N then ∫ x, ϕ x * ϕ (leftShift^[i] x) ∂μ else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha' := Finset.mem_range.mp ha
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ ↦ b - a)
        (fun b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hb ⊢; omega)
        (fun b₁ hb₁ b₂ hb₂ h ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂; omega)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi
          exact ⟨a + i, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩)
        (fun b hb ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hb; congr 2)
    conv_lhs => rw [hfib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter,
      show (Finset.range N).filter (fun a ↦ a + i < N) = Finset.range (N - i) by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      ∫ x, ϕ (leftShift^[a] x) * ϕ (leftShift^[b] x) ∂μ =
      (∑ a ∈ Finset.range N, (if True then ∫ x, ϕ x ^ 2 ∂μ else 0)) +
      ((∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          if a < b then ∫ x, ϕ x * ϕ (leftShift^[b - a] x) ∂μ else 0) +
       (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          if b < a then ∫ x, ϕ x * ϕ (leftShift^[a - b] x) ∂μ else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdiag_a : (if True then ∫ x, ϕ x ^ 2 ∂μ else 0) =
        ∑ b ∈ Finset.range N, if b = a then ∫ x, ϕ x ^ 2 ∂μ else 0 := by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
        ite_eq_left_iff.mpr (fun h ↦ absurd trivial h)]
    rw [hdiag_a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne'),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_gt), zero_add, add_zero]
      exact hcov a b hlt.le
    · rw [hcov a a le_rfl, Nat.sub_self, Function.iterate_zero]; simp [sq]
    · have hcomm : ∫ x, ϕ (leftShift^[a] x) * ϕ (leftShift^[b] x) ∂μ =
          ∫ x, ϕ x * ϕ (leftShift^[a - b] x) ∂μ := by
        simp_rw [mul_comm (ϕ (leftShift^[a] _))]
        exact hcov b a hgt.le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hgt h), zero_add, zero_add]
      exact hcomm
  rw [hsplit, hdiag, Finset.sum_comm (f := fun a b ↦
    if b < a then ∫ x, ϕ x * ϕ (leftShift^[a - b] x) ∂μ else 0), ← two_mul, hoff]
  simp [sq]

private lemma sum_nat_mul_rpow_le {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) * q ^ (i + 1) ≤ q / (1 - q) ^ 2 := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hid : (1 - q) ^ 2 * ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) * q ^ (i + 1) =
      q * (1 - ((m + 1 : ℕ) : ℝ) * q ^ m + (m : ℝ) * q ^ (m + 1)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [le_div_iff₀' (sq_pos_of_pos h1q_pos), hid]
  refine mul_le_of_le_one_right hq_nn ?_
  have h1 : (m : ℝ) * q ^ (m + 1) ≤ (m : ℝ) * q ^ m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_nn hq_lt1.le (Nat.le_succ m))
      (Nat.cast_nonneg m)
  push_cast at *; nlinarith [pow_nonneg hq_nn m]

private lemma abs_head_autocov_sum_le {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (N : ℕ) :
    |∑ i ∈ Finset.range (N - 1), ((i + 1 : ℕ) : ℝ) *
      ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ| ≤
      (C_ϕ ^ 2 / (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε))) *
        (z₀ ^ (-(1 / 2 : ℝ)) / (1 - z₀ ^ (-(1 / 2 : ℝ))) ^ 2) := by
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  set q : ℝ := z₀ ^ (-(1 / 2 : ℝ))
  have hq_nn : 0 ≤ q := Real.rpow_nonneg hz₀_pos.le _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)
  set L₀ : ℝ := Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)
  have hL₀_pos : 0 < L₀ := mul_pos
    (Real.log_pos (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1))
    (by linarith [hε.2.trans_le (min_le_left _ _)])
  have hcov := abs_integral_mul_iterate_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀
  calc |∑ i ∈ Finset.range (N - 1), ((i + 1 : ℕ) : ℝ) *
          ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ|
      ≤ ∑ i ∈ Finset.range (N - 1), |((i + 1 : ℕ) : ℝ) *
          ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (N - 1), ((i + 1 : ℕ) : ℝ) * (C_ϕ ^ 2 * q ^ (i + 1) / L₀) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hcov (i + 1)) (Nat.cast_nonneg _)
    _ = (C_ϕ ^ 2 / L₀) * ∑ i ∈ Finset.range (N - 1), ((i + 1 : ℕ) : ℝ) * q ^ (i + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (C_ϕ ^ 2 / L₀) * (q / (1 - q) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_nat_mul_rpow_le hq_nn hq_lt1 (N - 1)) (by positivity)

private lemma abs_tail_autocov_tsum_le {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) {N : ℕ} (hN : 1 ≤ N) :
    |∑' j : ℕ, ∫ x, ϕ x * ϕ (leftShift^[j + (N - 1) + 1] x) ∂μ| ≤
      (C_ϕ ^ 2 / (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε))) *
        ((z₀ ^ (-(1 / 2 : ℝ))) ^ N / (1 - z₀ ^ (-(1 / 2 : ℝ)))) := by
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  set q : ℝ := z₀ ^ (-(1 / 2 : ℝ))
  have hq_nn : 0 ≤ q := Real.rpow_nonneg hz₀_pos.le _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)
  set L₀ : ℝ := Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)
  have hcov := abs_integral_mul_iterate_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀
  have hsum := summable_autocovariance hθ hnorm hϕ_p hμ hϕ hmean hε hz₀
  have hsum_shift : Summable fun j : ℕ ↦ ‖∫ x, ϕ x * ϕ (leftShift^[j + (N - 1) + 1] x) ∂μ‖ :=
    ((summable_nat_add_iff (N - 1)).mpr hsum).norm
  have hdom : ∀ j : ℕ, ‖∫ x, ϕ x * ϕ (leftShift^[j + (N - 1) + 1] x) ∂μ‖ ≤
      (C_ϕ ^ 2 * q ^ N / L₀) * q ^ j := fun j ↦ by
    rw [Real.norm_eq_abs]
    refine (hcov (j + (N - 1) + 1)).trans_eq ?_
    have hexp : j + (N - 1) + 1 = N + j := by omega
    rw [hexp, pow_add]; ring
  refine (norm_tsum_le_tsum_norm hsum_shift).trans ?_
  refine (Summable.tsum_le_tsum hdom hsum_shift
    ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]; ring

/-- Finite-sample variance convergence rate (equation `(4)`, first display):
$\left|\frac{1}{N} \mathbb{E}\left[\left(\sum_{k < N} \phi \circ \sigma^k\right)^2\right] -
\Sigma^2\right| \le \frac{2 C_\phi^2 z_0^{-1/2}}{N D (1 - z_0^{-1/2})} +
\frac{2 C_\phi^2 z_0^{-N/2}}{D}$. -/
theorem abs_birkhoff_sq_div_sub_asymptoticVar_le {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) {N : ℕ} (hN : 1 ≤ N) :
    |(∫ x, (∑ k ∈ Finset.range N, ϕ (leftShift^[k] x)) ^ 2 ∂μ) / (N : ℝ) -
      asymptoticVar ϕ μ| ≤
      2 * C_ϕ ^ 2 * z₀ ^ (-(1 / 2 : ℝ)) /
          ((N : ℝ) * (1 - z₀ ^ (-(1 / 2 : ℝ))) * mixingScaleD θ C_p ε z₀) +
        2 * C_ϕ ^ 2 * (z₀ ^ (-(1 / 2 : ℝ))) ^ N / mixingScaleD θ C_p ε z₀ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set q : ℝ := z₀ ^ (-(1 / 2 : ℝ))
  set L₀ : ℝ := Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)
  have hsum := summable_autocovariance hθ hnorm hϕ_p hμ hϕ hmean hε hz₀
  rw [integral_birkhoff_sq_eq hμ (hϕ.continuous hθ) N, asymptoticVar, add_div,
    mul_div_cancel_left₀ _ hN_pos.ne']
  have htsum_split : (∑' i : ℕ, ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ) =
      (∑ i ∈ Finset.range (N - 1), ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ) +
        ∑' j : ℕ, ∫ x, ϕ x * ϕ (leftShift^[j + (N - 1) + 1] x) ∂μ :=
    (hsum.sum_add_tsum_nat_add (N - 1)).symm
  set S_head := ∑ i ∈ Finset.range (N - 1),
    ((i + 1 : ℕ) : ℝ) * ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ
  set S_tail := ∑' j : ℕ, ∫ x, ϕ x * ϕ (leftShift^[j + (N - 1) + 1] x) ∂μ
  have hfin_eq : (∑ i ∈ Finset.Icc 1 (N - 1), ((N - i : ℕ) : ℝ) *
      ∫ x, ϕ x * ϕ (leftShift^[i] x) ∂μ) / (N : ℝ) =
      (∑ i ∈ Finset.range (N - 1), ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ) -
        (1 / (N : ℝ)) * S_head := by
    rw [show Finset.Icc 1 (N - 1) = Finset.Ico 1 N by ext k; simp; omega,
      Finset.sum_Ico_eq_sum_range, Finset.sum_div]
    symm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i + 1 < N := by have := Finset.mem_range.mp hi; omega
    rw [Nat.add_comm 1 i, Nat.cast_sub hi'.le]; field_simp [hN_pos.ne']
  rw [htsum_split, mul_div_assoc, hfin_eq]
  have hdiff_eq : (∫ x, ϕ x ^ 2 ∂μ) + 2 * ((∑ i ∈ Finset.range (N - 1),
      ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ) - (1 / (N : ℝ)) * S_head) -
      ((∫ x, ϕ x ^ 2 ∂μ) + 2 * ((∑ i ∈ Finset.range (N - 1),
        ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ) + S_tail)) =
      (-(2 / (N : ℝ)) * S_head) + (-(2 * S_tail)) := by ring
  rw [hdiff_eq]
  have hhead_bound : |S_head| ≤ (C_ϕ ^ 2 / L₀) * (q / (1 - q) ^ 2) :=
    abs_head_autocov_sum_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ N
  have htail_bound : |S_tail| ≤ (C_ϕ ^ 2 / L₀) * (q ^ N / (1 - q)) :=
    abs_tail_autocov_tsum_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ hN
  calc |(-(2 / (N : ℝ)) * S_head) + (-(2 * S_tail))|
      ≤ |-(2 / (N : ℝ)) * S_head| + |-(2 * S_tail)| := abs_add_le _ _
    _ = (2 / (N : ℝ)) * |S_head| + 2 * |S_tail| := by
        simp only [abs_mul, abs_neg, abs_of_pos (div_pos two_pos hN_pos),
          abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    _ ≤ (2 / (N : ℝ)) * ((C_ϕ ^ 2 / L₀) * (q / (1 - q) ^ 2)) +
          2 * ((C_ϕ ^ 2 / L₀) * (q ^ N / (1 - q))) := by
        linarith [mul_le_mul_of_nonneg_left hhead_bound (div_nonneg two_pos.le hN_pos.le),
          mul_le_mul_of_nonneg_left htail_bound two_pos.le]
    _ = 2 * C_ϕ ^ 2 * z₀ ^ (-(1 / 2 : ℝ)) /
          ((N : ℝ) * (1 - z₀ ^ (-(1 / 2 : ℝ))) * mixingScaleD θ C_p ε z₀) +
        2 * C_ϕ ^ 2 * (z₀ ^ (-(1 / 2 : ℝ))) ^ N / mixingScaleD θ C_p ε z₀ := by
        have h1q_pos : 0 < 1 - q :=
          sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num))
        have hD_pos := mixingScaleD_pos hε hz₀
        dsimp [q, L₀, mixingScaleD]; field_simp [hN_pos.ne', h1q_pos.ne', hD_pos.ne']

/-- Nonnegativity of the asymptotic variance $\Sigma^2 \ge 0$. -/
theorem asymptoticVar_nonneg {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) :
    0 ≤ asymptoticVar ϕ μ := by
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  set q : ℝ := z₀ ^ (-(1 / 2 : ℝ))
  have hD_pos := mixingScaleD_pos hε hz₀
  have h1q_pos : 0 < 1 - q := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num))
  have htend : Tendsto (fun N : ℕ ↦
      -((2 * C_ϕ ^ 2 * q / ((1 - q) * mixingScaleD θ C_p ε z₀)) * (((N + 1 : ℕ) : ℝ))⁻¹ +
        (2 * C_ϕ ^ 2 * q / mixingScaleD θ C_p ε z₀) * q ^ N)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      Filter.Tendsto.inv_tendsto_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hpow : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hz₀_pos.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num))
    simpa using ((hinv.const_mul (2 * C_ϕ ^ 2 * q / ((1 - q) * mixingScaleD θ C_p ε z₀))).add
      (hpow.const_mul (2 * C_ϕ ^ 2 * q / mixingScaleD θ C_p ε z₀))).neg
  refine le_of_tendsto' htend fun N ↦ ?_
  have hbd := abs_birkhoff_sq_div_sub_asymptoticVar_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀
    (Nat.le_add_left 1 N)
  have hnonneg_N : 0 ≤ (∫ x, (∑ k ∈ Finset.range (N + 1), ϕ (leftShift^[k] x)) ^ 2 ∂μ) /
      ((N + 1 : ℕ) : ℝ) :=
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg (N + 1))
  have heq : (2 * C_ϕ ^ 2 * q / ((1 - q) * mixingScaleD θ C_p ε z₀)) * (((N + 1 : ℕ) : ℝ))⁻¹ +
      (2 * C_ϕ ^ 2 * q / mixingScaleD θ C_p ε z₀) * q ^ N =
      2 * C_ϕ ^ 2 * q / (((N + 1 : ℕ) : ℝ) * (1 - q) * mixingScaleD θ C_p ε z₀) +
      2 * C_ϕ ^ 2 * q ^ (N + 1) / mixingScaleD θ C_p ε z₀ := by
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ']; field_simp [hN1, h1q_pos.ne', hD_pos.ne']; ring
  linarith [(abs_le.mp hbd).2]

/-- Martingale-difference variance identity $\mathbb{E}[(\sum_{k < N} \phi \circ \sigma^k)^2] =
\sum_{k < N} \mathbb{E}[\psi_k^2] + \mathbb{E}[H_N^2]$ and convergence to $\Sigma^2$
(equation `(4)`, second display). -/
theorem integral_birkhoff_sq_eq_sum_revMartingaleDiff_sq_add {ϕ_p ϕ : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hϕ : Continuous ϕ) (N : ℕ) :
    (∫ x, (∑ k ∈ Finset.range N, ϕ (leftShift^[k] x)) ^ 2 ∂μ) =
      (∑ k ∈ Finset.range N, ∫ x, revMartingaleDiff ϕ_p ϕ k x ^ 2 ∂μ) +
        ∫ x, coboundaryH ϕ_p ϕ N x ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hint_cont : ∀ f : ShiftSpace S → ℝ, Continuous f → Integrable f μ := fun _ hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmp_int : ∀ (m : ℕ) (g : ShiftSpace S → ℝ), Continuous g →
      ∫ x, g (leftShift^[m] x) ∂μ = ∫ x, g x ∂μ := fun m g hg ↦ by
    have hgi := hint_cont g hg
    rw [← integral_map ((measurable_leftShift.iterate m).aemeasurable)
        (by rw [(hμ.2.1.iterate m).map_eq]; exact hgi.aestronglyMeasurable),
      (hμ.2.1.iterate m).map_eq]
  cases N with
  | zero => simp
  | succ M =>
    have hS_eq : ∀ x : ShiftSpace S, ∑ k ∈ Finset.range (M + 1), ϕ (leftShift^[k] x) =
        fwdMartingale ϕ_p ϕ M (M + 1) x + coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x) :=
      fun x ↦ by rw [fwdMartingale_eq_sum_revMartingaleDiff, sum_revMartingaleDiff_comp_eq]; ring
    have hM := martingale_fwdMartingale hcont hnorm hμ hϕ M
    have hHN_meas : StronglyMeasurable[revFiltration S (M + 1)]
        (fun x ↦ coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x)) :=
      ((measurable_coboundaryH hcont hϕ (M + 1)).comp
        (comap_measurable (leftShift^[M + 1]))).stronglyMeasurable
    have hMN_int : Integrable (fwdMartingale ϕ_p ϕ M (M + 1)) μ := hM.integrable (M + 1)
    have hMN2_int := hint_cont _ ((continuous_fwdMartingale hcont hϕ M (M + 1)).pow 2)
    have hHN2_int := hint_cont _ (((continuous_coboundaryH hcont hϕ (M + 1)).comp
      (continuous_leftShift.iterate (M + 1))).pow 2)
    have hcross_int := hint_cont _ ((continuous_fwdMartingale hcont hϕ M (M + 1)).mul
      ((continuous_coboundaryH hcont hϕ (M + 1)).comp (continuous_leftShift.iterate (M + 1))))
    have horth : ∫ x, fwdMartingale ϕ_p ϕ M (M + 1) x *
        coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x) ∂μ = 0 := by
      rw [← integral_condExp (revFiltration_le S (M + 1))]
      have hpull := condExp_mul_of_stronglyMeasurable_right hHN_meas hcross_int hMN_int
      have hM0 : μ[fwdMartingale ϕ_p ϕ M (M + 1) | revFiltration S (M + 1)] =ᵐ[μ] 0 := by
        refine (condExp_finset_sum_real (Finset.range (M + 1)) _ fun j _ ↦
          hint_cont _ (continuous_fwdMartingaleDiff hcont hϕ M j)).trans ?_
        have hzero_j : ∀ j ∈ Finset.range (M + 1),
            μ[fwdMartingaleDiff ϕ_p ϕ M j | revFiltration S (M + 1)] =ᵐ[μ] 0 := fun j hj ↦ by
          have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hle : revFiltration S (M + 1) ≤ revFiltration S (M - j + 1) :=
            antitone_revFiltration S (by omega)
          have hbase : μ[fwdMartingaleDiff ϕ_p ϕ M j | revFiltration S (M - j + 1)] =ᵐ[μ] 0 := by
            have heq : fwdMartingaleDiff ϕ_p ϕ M j =
                fun x ↦ revMartingaleDiff ϕ_p ϕ (M - j) (leftShift^[M - j] x) :=
              funext (fwdMartingaleDiff_of_le ϕ_p ϕ hj')
            rw [heq]
            exact condExp_revMartingaleDiff_comp_eq_zero hcont hnorm hμ hϕ (M - j)
          calc μ[fwdMartingaleDiff ϕ_p ϕ M j | revFiltration S (M + 1)]
              =ᵐ[μ] μ[μ[fwdMartingaleDiff ϕ_p ϕ M j | revFiltration S (M - j + 1)] |
                  revFiltration S (M + 1)] :=
                (condExp_condExp_of_le hle (revFiltration_le S (M - j + 1))).symm
            _ =ᵐ[μ] μ[0 | revFiltration S (M + 1)] := condExp_congr_ae hbase
            _ =ᵐ[μ] 0 := EventuallyEq.of_eq condExp_zero
        filter_upwards [eventuallyEq_finset_sum_real (Finset.range (M + 1)) _ hzero_j] with x hx
        simpa using hx
      have hzero : μ[fun x ↦ fwdMartingale ϕ_p ϕ M (M + 1) x *
          coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x) |
          revFiltration S (M + 1)] =ᵐ[μ] 0 := by
        filter_upwards [hpull, hM0] with x hx1 hx2
        change μ[fwdMartingale ϕ_p ϕ M (M + 1) *
            fun x ↦ coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x) |
            revFiltration S (M + 1)] x = 0
        rw [hx1, Pi.mul_apply, hx2, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hzero]; simp
    have hfwd_sq : ∫ x, fwdMartingale ϕ_p ϕ M (M + 1) x ^ 2 ∂μ =
        ∑ k ∈ Finset.range (M + 1), ∫ x, revMartingaleDiff ϕ_p ϕ k x ^ 2 ∂μ := by
      have hiter : ∀ k ≤ M + 1, ∫ x, fwdMartingale ϕ_p ϕ M k x ^ 2 ∂μ =
          ∑ j ∈ Finset.range k, ∫ x, fwdMartingaleDiff ϕ_p ϕ M j x ^ 2 ∂μ := fun k hk ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep_eq : ∀ x, fwdMartingale ϕ_p ϕ M (k + 1) x ^ 2 =
              (fwdMartingale ϕ_p ϕ M k x ^ 2 + 2 * (fwdMartingale ϕ_p ϕ M k x *
                fwdMartingaleDiff ϕ_p ϕ M k x)) + fwdMartingaleDiff ϕ_p ϕ M k x ^ 2 := fun x ↦ by
            rw [fwdMartingale, Finset.sum_range_succ]; dsimp [fwdMartingale]; ring
          have hMk2 := hint_cont _ ((continuous_fwdMartingale hcont hϕ M k).pow 2)
          have hYk := hint_cont _ (continuous_fwdMartingaleDiff hcont hϕ M k)
          have hYk2 := hint_cont _ ((continuous_fwdMartingaleDiff hcont hϕ M k).pow 2)
          have hcr_k := hint_cont _ ((continuous_fwdMartingale hcont hϕ M k).mul
            (continuous_fwdMartingaleDiff hcont hϕ M k))
          have horth_k : ∫ x, fwdMartingale ϕ_p ϕ M k x * fwdMartingaleDiff ϕ_p ϕ M k x ∂μ = 0 := by
            rw [← integral_condExp ((fwdFiltration S M).le k)]
            have hpull := condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable k)
              hcr_k hYk
            have hY0 := condExp_fwdMartingaleDiff_eq_zero hcont hnorm hμ hϕ M k
            have hzero : μ[fun x ↦ fwdMartingale ϕ_p ϕ M k x * fwdMartingaleDiff ϕ_p ϕ M k x |
                fwdFiltration S M k] =ᵐ[μ] 0 := by
              filter_upwards [hpull, hY0] with x hx1 hx2
              change μ[fwdMartingale ϕ_p ϕ M k * fwdMartingaleDiff ϕ_p ϕ M k |
                  fwdFiltration S M k] x = 0
              rw [hx1, Pi.mul_apply, hx2, Pi.zero_apply, mul_zero]
            rw [integral_congr_ae hzero]; simp
          have h12 : Integrable (fun x ↦ fwdMartingale ϕ_p ϕ M k x ^ 2 +
              2 * (fwdMartingale ϕ_p ϕ M k x * fwdMartingaleDiff ϕ_p ϕ M k x)) μ :=
            hMk2.add (hcr_k.const_mul 2)
          simp_rw [hstep_eq]
          rw [integral_add (f := fun x ↦ fwdMartingale ϕ_p ϕ M k x ^ 2 +
              2 * (fwdMartingale ϕ_p ϕ M k x * fwdMartingaleDiff ϕ_p ϕ M k x))
            (g := fun x ↦ fwdMartingaleDiff ϕ_p ϕ M k x ^ 2) h12 hYk2,
            integral_add (f := fun x ↦ fwdMartingale ϕ_p ϕ M k x ^ 2)
              (g := fun x ↦ 2 * (fwdMartingale ϕ_p ϕ M k x * fwdMartingaleDiff ϕ_p ϕ M k x))
              hMk2 (hcr_k.const_mul 2),
            integral_const_mul, horth_k, mul_zero, add_zero, ih (Nat.le_of_succ_le hk),
            Finset.sum_range_succ]
      rw [hiter (M + 1) le_rfl, ← Finset.sum_flip]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp_rw [fwdMartingaleDiff_of_le ϕ_p ϕ (by omega : M - k ≤ M)]
      have hsub : M - (M - k) = k := by omega
      rw [hsub]
      exact hmp_int k _ ((continuous_revMartingaleDiff hcont hϕ k).pow 2)
    have hH_inv : ∫ x, coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x) ^ 2 ∂μ =
        ∫ x, coboundaryH ϕ_p ϕ (M + 1) x ^ 2 ∂μ :=
      hmp_int (M + 1) _ ((continuous_coboundaryH hcont hϕ (M + 1)).pow 2)
    simp_rw [hS_eq]
    have hsq_exp : ∀ x, (fwdMartingale ϕ_p ϕ M (M + 1) x +
        coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x)) ^ 2 =
        (fwdMartingale ϕ_p ϕ M (M + 1) x ^ 2 + 2 * (fwdMartingale ϕ_p ϕ M (M + 1) x *
          coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x))) +
          coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x) ^ 2 := fun _ ↦ by ring
    simp_rw [hsq_exp]
    rw [integral_add (f := fun x ↦ fwdMartingale ϕ_p ϕ M (M + 1) x ^ 2 +
        2 * (fwdMartingale ϕ_p ϕ M (M + 1) x *
          coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x)))
      (g := fun x ↦ coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x) ^ 2)
      (hMN2_int.add (hcross_int.const_mul 2)) hHN2_int,
      integral_add (f := fun x ↦ fwdMartingale ϕ_p ϕ M (M + 1) x ^ 2)
        (g := fun x ↦ 2 * (fwdMartingale ϕ_p ϕ M (M + 1) x *
          coboundaryH ϕ_p ϕ (M + 1) (leftShift^[M + 1] x)))
        hMN2_int (hcross_int.const_mul 2), integral_const_mul,
      horth, mul_zero, add_zero, hfwd_sq, hH_inv]

/-- Convergence of the average martingale-difference variance to $\Sigma^2$
(equation `(4)`, second display). -/
theorem abs_revMartingaleDiff_sq_div_sub_asymptoticVar_le {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) {N : ℕ} (hN : 1 ≤ N) :
    |(∑ k ∈ Finset.range N, ∫ x, revMartingaleDiff ϕ_p ϕ k x ^ 2 ∂μ) / (N : ℝ) -
      asymptoticVar ϕ μ| ≤
      3 * C_ϕ ^ 2 * z₀ ^ (-(1 / 2 : ℝ)) / ((N : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) +
        2 * C_ϕ ^ 2 * (z₀ ^ (-(1 / 2 : ℝ))) ^ N / mixingScaleD θ C_p ε z₀ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hD_pos := mixingScaleD_pos hε hz₀
  set q : ℝ := z₀ ^ (-(1 / 2 : ℝ))
  have hq_nn : 0 ≤ q := Real.rpow_nonneg hz₀_pos.le _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hCϕ_nn : 0 ≤ C_ϕ := zero_le_one.trans hϕ.1
  have hH_sq_le : ∫ x, coboundaryH ϕ_p ϕ N x ^ 2 ∂μ ≤
      C_ϕ ^ 2 * q / mixingScaleD θ C_p ε z₀ ^ 2 := by
    have hH_int : Integrable (fun x ↦ coboundaryH ϕ_p ϕ N x ^ 2) μ :=
      ((continuous_coboundaryH (hϕ_p.continuous hθ) (hϕ.continuous hθ)
        N).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ x, coboundaryH ϕ_p ϕ N x ^ 2 ≤
        (C_ϕ * q / mixingScaleD θ C_p ε z₀) ^ 2 := fun x ↦ by
      rw [← sq_abs]
      refine sq_le_sq.mpr ?_
      rw [abs_abs, abs_of_nonneg (div_nonneg (mul_nonneg hCϕ_nn hq_nn) hD_pos.le)]
      exact abs_coboundaryH_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ N x
    refine (integral_mono hH_int (integrable_const _) hpt).trans ?_
    rw [integral_const, probReal_univ, one_smul, div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    calc (C_ϕ * q) ^ 2 = (C_ϕ ^ 2 * q) * q := by ring
      _ ≤ (C_ϕ ^ 2 * q) * 1 := mul_le_mul_of_nonneg_left hq_lt1.le (by positivity)
      _ = C_ϕ ^ 2 * q := mul_one _
  have hD_le_1q : mixingScaleD θ C_p ε z₀ ≤ 1 - q := by
    have ha := mixingParamA_mem_Ioo hθ hϕ_p.1
    have hz₀_lt_e2 : z₀ < Real.exp 2 := by
      rw [mixingUpperBoundZ0_def] at hz₀
      exact hz₀.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlog_le1 : Real.log (Real.sqrt z₀) ≤ 1 :=
      ((Real.log_lt_log (Real.sqrt_pos.mpr hz₀_pos)
        ((Real.sqrt_lt_sqrt hz₀_pos.le hz₀_lt_e2).trans_eq (by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq,
            Real.sqrt_sq (Real.exp_pos 1).le]))).trans_eq (Real.log_exp 1)).le
    have h1q_eq : 1 - z₀ ^ (-(1 / 2 : ℝ)) = 1 - q := rfl
    rw [mixingScaleD, h1q_eq]
    exact (mul_le_of_le_one_right
      (mul_nonneg h1q_pos.le (by linarith [hε.2.trans_le (min_le_left _ _)])) hlog_le1).trans
      (mul_le_of_le_one_right h1q_pos.le (by linarith [ha.1, hε.1]))
  have h1_le : 2 * C_ϕ ^ 2 * q / ((N : ℝ) * (1 - q) * mixingScaleD θ C_p ε z₀) ≤
      2 * C_ϕ ^ 2 * q / ((N : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc (N : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2
        = (N : ℝ) * mixingScaleD θ C_p ε z₀ * mixingScaleD θ C_p ε z₀ := by ring
      _ ≤ (N : ℝ) * (1 - q) * mixingScaleD θ C_p ε z₀ := by gcongr
  have hid := integral_birkhoff_sq_eq_sum_revMartingaleDiff_sq_add (hϕ_p.continuous hθ) hnorm hμ
    (hϕ.continuous hθ) N
  have h1 := abs_birkhoff_sq_div_sub_asymptoticVar_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ hN
  have hH_div_nn : 0 ≤ (∫ x, coboundaryH ϕ_p ϕ N x ^ 2 ∂μ) / (N : ℝ) :=
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hN_pos.le
  have hH_div_le : (∫ x, coboundaryH ϕ_p ϕ N x ^ 2 ∂μ) / (N : ℝ) ≤
      C_ϕ ^ 2 * q / ((N : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) :=
    (div_le_div_of_nonneg_right hH_sq_le hN_pos.le).trans_eq
      (by field_simp [hN_pos.ne', hD_pos.ne'])
  rw [show (∑ k ∈ Finset.range N, ∫ x, revMartingaleDiff ϕ_p ϕ k x ^ 2 ∂μ) / (N : ℝ) -
      asymptoticVar ϕ μ =
      ((∫ x, (∑ k ∈ Finset.range N, ϕ (leftShift^[k] x)) ^ 2 ∂μ) / (N : ℝ) -
        asymptoticVar ϕ μ) - (∫ x, coboundaryH ϕ_p ϕ N x ^ 2 ∂μ) / (N : ℝ) by
    rw [hid, add_div]; ring]
  refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg hH_div_nn]
  have hfinal : (2 * C_ϕ ^ 2 * q / ((N : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) +
      2 * C_ϕ ^ 2 * q ^ N / mixingScaleD θ C_p ε z₀) +
      C_ϕ ^ 2 * q / ((N : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) =
      3 * C_ϕ ^ 2 * z₀ ^ (-(1 / 2 : ℝ)) / ((N : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) +
      2 * C_ϕ ^ 2 * (z₀ ^ (-(1 / 2 : ℝ))) ^ N / mixingScaleD θ C_p ε z₀ := by dsimp [q]; ring
  linarith

end AsymptoticVariance
end Papers.arxiv_2306_15057
