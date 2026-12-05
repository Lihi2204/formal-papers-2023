module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Sargent, John Stachurski,
   "Dynamic Programs on Partially Ordered Sets", arXiv:2308.02148,
   https://arxiv.org/abs/2308.02148, DOI: https://doi.org/10.1137/24m1696159. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.KreinRutman.Irreducible
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2308_02148.Optimality
public import TauCeti.MeasureTheory.Function.Lp.Order

import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
import PaperLib.MeasureTheory.Function.L1DunfordPettis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Probability.Kernel.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Firm Valuation with Endogenous Exit in $L^1(\varphi)$

Formalizes the firm valuation model with state-dependent discounting and endogenous exit from
John Stachurski and Thomas J. Sargent, *Dynamic Programs on Partially Ordered Sets*
(`arXiv:2308.02148`, `adps_3.tex`, Section 7.2 `\label{ss:firmex}`,
lines 1464–1626), proved under standard Lean axioms on canonical `MeasureTheory.Lp ℝ 1 φ`.

## Main declarations & source correspondence
- Eqs. `\label{eq:febell}`–`\label{eq:fe_modbell}` & exit policies (lines 1478–1538):
  `FirmExitPolicy`, `firmExitCLM`, `firmContinueCLM`, `firmGreedyPolicy`, `firmKernelDiscountCLM`,
  `firmKernelDiscount_bound_of_bind_le`, `firmKernelDiscount_bound_of_fintype_count`.
- Assumption 7.1 `\label{a:firms}`, Eq. `\label{eq:fppol}` & Proposition 7.2 `\label{p:firms}`:
  `firmAmbientOp`, `firmNonnegOp`, `firmUpperBound`, `FirmValueSpace`, `firmPolicyOp`,
  `fundamentalOptimality_and_convergence_firmPolicyOp`.
- Proposition 7.3 `\label{p:firm_nec}` & witnesses (lines 1603–1626):
  `gelfandRadius_lt_one_of_isWellPosed_firmNonnegOp`, `firmValuation_joint_witness`,
  `gelfandRadius_lt_one_of_isWellPosed_firmSubspace`,
  `exists_isWellPosed_firmAmbientOp_not_gelfandRadius_lt_one`.

## Formalization Notes
In `adps_3.tex` lines 1541–1545, $V = [0, \bar v]$ uses $\bar v = (I - K)^{-1}(\pi + K q)$ under
Assumption 7.1 (`\label{a:firms}`, $\rho(K) < 1$). Proposition 7.3 (`\label{p:firm_nec}`, lines
1603–1626) states a converse ("if $(V, \mathbb{T})$ is well-posed, then Assumption 7.1 holds") via
$v \ge 0$ for the fixed point of $T_0 v = \pi + K v$. Non-circular statement requires a
$\rho(K)$-independent nonnegative domain (`FirmNonnegSpace φ` or any $\mathbb{T}$-invariant
$S \subseteq L^1_+(\varphi)$), where Proposition 7.3 holds verbatim. On the signed ambient ADP
$(L^1(\varphi), \mathbb{T})$ (line 1538), well-posedness does not imply $\rho(K) < 1$: on
$(\mathrm{Bool}, \mathrm{count})$ with $\pi \equiv 1$, $q = 0$, and $(Kv)(b) = 2 v(\neg b)$,
`firmAmbientOp` is well-posed (fixed points $(1, 1)$, $(3, 1)$, $(1, 3)$, $(-1, -1)$), yet
$\rho(K) = 2 \ge 1$ (`exists_isWellPosed_firmAmbientOp_not_gelfandRadius_lt_one`).
-/
public section
namespace Papers.arxiv_2308_02148
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Measurable `{0, 1}` Exit Policies and `L¹(φ)` Indicator Multiplication -/

section ExitPolicies
/-- Measurable firm exit policy `s : X → {0, 1}` (`1` denotes exit, `0` denotes continuation). -/
@[expose] def FirmExitPolicy (X : Type*) [MeasurableSpace X] : Type _ :=
  {s : X → ℝ // Measurable s ∧ ∀ x, s x = 0 ∨ s x = 1}
variable {X : Type*} [MeasurableSpace X]
@[ext] theorem FirmExitPolicy.ext {s t : FirmExitPolicy X} (h : ∀ x, s.1 x = t.1 x) : s = t :=
  Subtype.ext (funext h)
/-- The never-exit policy `σ ≡ 0`. -/
@[expose] def exitPolicyZero : FirmExitPolicy X := ⟨0, measurable_const, fun _ ↦ Or.inl rfl⟩
@[simp, grind =] theorem exitPolicyZero_apply (x : X) : (exitPolicyZero (X := X)).1 x = 0 := rfl
/-- The always-exit policy `σ ≡ 1`. -/
@[expose] def exitPolicyOne : FirmExitPolicy X := ⟨1, measurable_const, fun _ ↦ Or.inr rfl⟩
@[simp, grind =] theorem exitPolicyOne_apply (x : X) : (exitPolicyOne (X := X)).1 x = 1 := rfl
/-- Exit policy `x ↦ 1_S(x)` associated to a measurable exit set `S ⊆ X`. -/
@[expose] noncomputable def exitPolicyOfSet {S : Set X} (hS : MeasurableSet S) :
    FirmExitPolicy X := ⟨S.indicator 1, measurable_const.indicator hS, fun x ↦ by
  classical by_cases hx : x ∈ S <;> simp [hx]⟩
@[simp, grind =] theorem exitPolicyOfSet_apply {S : Set X} (hS : MeasurableSet S) (x : X) :
    (exitPolicyOfSet hS).1 x = S.indicator 1 x := rfl
private noncomputable def lpInd (φ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (v : Lp ℝ 1 φ) : Lp ℝ 1 φ :=
  ((Lp.memLp v).indicator hS.nullMeasurableSet).toLp (S.indicator (v : X → ℝ))
private lemma lpInd_coeFn (φ : Measure X) {S : Set X} (hS : MeasurableSet S) (v : Lp ℝ 1 φ) :
    (lpInd φ hS v : X → ℝ) =ᵐ[φ] S.indicator (v : X → ℝ) :=
  ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp
private noncomputable def lpIndicatorCLM (φ : Measure X) {S : Set X} (hS : MeasurableSet S) :
    Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ :=
  LinearMap.mkContinuous
    { toFun := lpInd φ hS
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [lpInd_coeFn φ hS (u + v), Lp.coeFn_add u v, Lp.coeFn_add (lpInd φ hS u)
          (lpInd φ hS v), lpInd_coeFn φ hS u, lpInd_coeFn φ hS v] with x huv hadd hout hu hv
        rw [huv, hout, Pi.add_apply, hu, hv]; by_cases hxS : x ∈ S <;>
          [simp only [hxS, indicator_of_mem, hadd, Pi.add_apply];
           simp only [hxS, not_false_eq_true, indicator_of_notMem, add_zero]]
      map_smul' := fun r v ↦ Lp.ext <| by
        filter_upwards [lpInd_coeFn φ hS (r • v), Lp.coeFn_smul r v,
          Lp.coeFn_smul r (lpInd φ hS v), lpInd_coeFn φ hS v] with x hrv hin hout hv
        rw [RingHom.id_apply, hrv, hout, Pi.smul_apply, hv]; by_cases hxS : x ∈ S <;>
          [simp only [hxS, indicator_of_mem, hin, Pi.smul_apply];
           simp only [hxS, not_false_eq_true, indicator_of_notMem, smul_zero]] }
    1 fun v ↦ by
      rw [one_mul]; refine Lp.norm_le_norm_of_ae_le ((lpInd_coeFn φ hS v).mono fun x hx ↦ ?_)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [hx]
      exact norm_indicator_le_norm_self (v : X → ℝ) x
/-- Continuous positive linear operator `v ↦ σ v` on `Lp ℝ 1 φ` induced by exit policy `s`. -/
noncomputable def firmExitCLM (φ : Measure X) (s : FirmExitPolicy X) : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ :=
  lpIndicatorCLM φ (s.2.1 (measurableSet_singleton 1))
/-- Continuous positive linear operator `v ↦ (1 - σ) v` on `Lp ℝ 1 φ` from exit policy `s`. -/
noncomputable def firmContinueCLM (φ : Measure X) (s : FirmExitPolicy X) :
    Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ := lpIndicatorCLM φ (s.2.1 (measurableSet_singleton 0))
/-- Almost-everywhere evaluation `(firmExitCLM φ s v)(x) = s(x) v(x)`. -/
theorem firmExitCLM_coeFn (φ : Measure X) (s : FirmExitPolicy X) (v : Lp ℝ 1 φ) :
    (firmExitCLM φ s v : X → ℝ) =ᵐ[φ] fun x ↦ s.1 x * (v : X → ℝ) x :=
  (lpInd_coeFn φ (s.2.1 (measurableSet_singleton 1)) v).mono fun x hx ↦
    hx.trans (by rcases s.2.2 x with h | h <;> simp [h])
/-- Almost-everywhere evaluation `(firmContinueCLM φ s v)(x) = (1 - s(x)) v(x)`. -/
theorem firmContinueCLM_coeFn (φ : Measure X) (s : FirmExitPolicy X) (v : Lp ℝ 1 φ) :
    (firmContinueCLM φ s v : X → ℝ) =ᵐ[φ] fun x ↦ (1 - s.1 x) * (v : X → ℝ) x :=
  (lpInd_coeFn φ (s.2.1 (measurableSet_singleton 0)) v).mono fun x hx ↦
    hx.trans (by rcases s.2.2 x with h | h <;> simp [h])
/-- Partition of unity `firmExitCLM φ s + firmContinueCLM φ s = id` on `Lp ℝ 1 φ`. -/
@[simp, grind =] theorem firmExitCLM_add_firmContinueCLM (φ : Measure X) (s : FirmExitPolicy X) :
    firmExitCLM φ s + firmContinueCLM φ s = ContinuousLinearMap.id ℝ (Lp ℝ 1 φ) := by
  ext v : 1; refine Lp.ext ?_; filter_upwards [Lp.coeFn_add (firmExitCLM φ s v)
    (firmContinueCLM φ s v), firmExitCLM_coeFn φ s v, firmContinueCLM_coeFn φ s v] with x ha h1 h0
  simp only [add_apply, ContinuousLinearMap.id_apply]; rw [ha, Pi.add_apply, h1, h0]; ring
@[simp, grind =] theorem firmExitCLM_exitPolicyZero (φ : Measure X) :
    firmExitCLM φ (exitPolicyZero (X := X)) = 0 := by
  ext v : 1; refine Lp.ext ?_; filter_upwards [firmExitCLM_coeFn φ exitPolicyZero v,
    Lp.coeFn_zero ℝ 1 φ] with x hx h0
  rw [zero_apply, hx, h0, exitPolicyZero_apply, zero_mul, Pi.zero_apply]
@[simp, grind =] theorem firmContinueCLM_exitPolicyZero (φ : Measure X) :
    firmContinueCLM φ (exitPolicyZero (X := X)) = ContinuousLinearMap.id ℝ (Lp ℝ 1 φ) := by
  simpa using firmExitCLM_add_firmContinueCLM φ (exitPolicyZero (X := X))
@[simp, grind =] theorem firmContinueCLM_exitPolicyOne (φ : Measure X) :
    firmContinueCLM φ (exitPolicyOne (X := X)) = 0 := by
  ext v : 1; refine Lp.ext ?_; filter_upwards [firmContinueCLM_coeFn φ exitPolicyOne v,
    Lp.coeFn_zero ℝ 1 φ] with x hx h0
  rw [zero_apply, hx, h0, exitPolicyOne_apply, sub_self, zero_mul, Pi.zero_apply]
/-- Positivity of `firmExitCLM φ s` on `Lp ℝ 1 φ`. -/
theorem firmExitCLM_nonneg (φ : Measure X) (s : FirmExitPolicy X) {v : Lp ℝ 1 φ} (hv : 0 ≤ v) :
    0 ≤ firmExitCLM φ s v := by
  rw [← Lp.coeFn_nonneg] at hv ⊢; filter_upwards [firmExitCLM_coeFn φ s v, hv] with x hx hvx
  rw [Pi.zero_apply, hx]; rcases s.2.2 x with h0 | h1 <;> [simp [h0]; simpa [h1] using hvx]
/-- Positivity of `firmContinueCLM φ s` on `Lp ℝ 1 φ`. -/
theorem firmContinueCLM_nonneg (φ : Measure X) (s : FirmExitPolicy X) {v : Lp ℝ 1 φ}
    (hv : 0 ≤ v) : 0 ≤ firmContinueCLM φ s v := by
  rw [← Lp.coeFn_nonneg] at hv ⊢; filter_upwards [firmContinueCLM_coeFn φ s v, hv] with x hx hvx
  rw [Pi.zero_apply, hx]; rcases s.2.2 x with h0 | h1 <;> [simpa [h0] using hvx; simp [h1]]
/-- Domination `firmExitCLM φ s v ≤ v` for `0 ≤ v`. -/
theorem firmExitCLM_le_self (φ : Measure X) (s : FirmExitPolicy X) {v : Lp ℝ 1 φ} (hv : 0 ≤ v) :
    firmExitCLM φ s v ≤ v :=
  (le_add_of_nonneg_right (firmContinueCLM_nonneg φ s hv)).trans_eq <|
    congrFun (congrArg DFunLike.coe (firmExitCLM_add_firmContinueCLM φ s)) v
/-- Domination `firmContinueCLM φ s v ≤ v` for `0 ≤ v`. -/
theorem firmContinueCLM_le_self (φ : Measure X) (s : FirmExitPolicy X) {v : Lp ℝ 1 φ}
    (hv : 0 ≤ v) : firmContinueCLM φ s v ≤ v :=
  (le_add_of_nonneg_left (firmExitCLM_nonneg φ s hv)).trans_eq <|
    congrFun (congrArg DFunLike.coe (firmExitCLM_add_firmContinueCLM φ s)) v
/-- Upper bound `firmExitCLM φ s q + firmContinueCLM φ s v ≤ q ⊔ v` for any exit policy `s`. -/
theorem firmExitCLM_add_firmContinueCLM_le_sup (φ : Measure X) (s : FirmExitPolicy X)
    (q v : Lp ℝ 1 φ) : firmExitCLM φ s q + firmContinueCLM φ s v ≤ q ⊔ v := by
  rw [← Lp.coeFn_le]; filter_upwards [Lp.coeFn_add (firmExitCLM φ s q) (firmContinueCLM φ s v),
    firmExitCLM_coeFn φ s q, firmContinueCLM_coeFn φ s v, Lp.coeFn_sup q v] with x hadd hq hv hsup
  rw [hadd, Pi.add_apply, hq, hv, hsup, Pi.sup_apply]; rcases s.2.2 x with h | h <;> simp [h]
/-- Measurable greedy exit policy `1_{v_mk ≤ q_mk}` built from measurable representatives. -/
noncomputable def firmGreedyPolicy (φ : Measure X) (q v : Lp ℝ 1 φ) : FirmExitPolicy X :=
  exitPolicyOfSet <| measurableSet_le (Lp.aestronglyMeasurable v).aemeasurable.measurable_mk
    (Lp.aestronglyMeasurable q).aemeasurable.measurable_mk
/-- Exact greedy supremum identity `σ* q + (1 - σ*) v = q ⊔ v` on arbitrary `(X, φ)`. -/
@[simp, grind =] theorem firmExitCLM_add_firmContinueCLM_firmGreedyPolicy (φ : Measure X)
    (q v : Lp ℝ 1 φ) : firmExitCLM φ (firmGreedyPolicy φ q v) q +
      firmContinueCLM φ (firmGreedyPolicy φ q v) v = q ⊔ v := by
  set s := firmGreedyPolicy φ q v; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (firmExitCLM φ s q) (firmContinueCLM φ s v),
    firmExitCLM_coeFn φ s q, firmContinueCLM_coeFn φ s v, Lp.coeFn_sup q v,
    (Lp.aestronglyMeasurable q).aemeasurable.ae_eq_mk,
    (Lp.aestronglyMeasurable v).aemeasurable.ae_eq_mk] with x hadd hsq hsv hsup hq_mk hv_mk
  rw [hadd, Pi.add_apply, hsq, hsv, hsup, Pi.sup_apply]; dsimp only [s, firmGreedyPolicy]
  rw [exitPolicyOfSet_apply]; classical
  by_cases hle : (Lp.aestronglyMeasurable v).aemeasurable.mk v x ≤
      (Lp.aestronglyMeasurable q).aemeasurable.mk q x
  · have hle' : (v : X → ℝ) x ≤ (q : X → ℝ) x := by rwa [hv_mk, hq_mk]
    simp [Set.mem_ofPred_eq, hle, sup_eq_left.mpr hle']
  · have hle' : (q : X → ℝ) x ≤ (v : X → ℝ) x := le_of_not_ge (by rwa [← hv_mk, ← hq_mk] at hle)
    simp [Set.mem_ofPred_eq, hle, sup_eq_right.mpr hle']
end ExitPolicies
/-! ### 2. Stochastic-Kernel Discount Operator on `L¹(φ)` -/
section KernelDiscount
variable {X : Type*} [MeasurableSpace X]
private abbrev KernelL1Bdd (φ : Measure X) (P : Kernel X X) (β : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, Integrable f φ →
    Integrable (fun x ↦ β x * ∫ x', f x' ∂(P x)) φ ∧
    ∫ x, |β x * ∫ x', f x' ∂(P x)| ∂φ ≤ C * ∫ x, |f x| ∂φ
private lemma kernelDiscount_ae_null {φ : Measure X} (P : Kernel X X) [IsMarkovKernel P]
    {β : X → ℝ} (hbdd : KernelL1Bdd φ P β) {N : Set X} (hN : φ N = 0) :
    ∀ᵐ x ∂φ, β x = 0 ∨ P x N = 0 := by
  obtain ⟨_, _, hC⟩ := hbdd; let M : Set X := toMeasurable φ N
  have hf0 : (M.indicator (1 : X → ℝ)) =ᵐ[φ] 0 := ae_iff.mpr <|
    measure_mono_null (fun x hx ↦ by by_contra hxM; exact hx (indicator_of_notMem hxM _))
      ((measure_toMeasurable N).trans hN)
  obtain ⟨hg_int, hg_le⟩ := hC (M.indicator 1) ((integrable_zero X ℝ φ).congr hf0.symm)
  have hint0 : ∫ x, |M.indicator (1 : X → ℝ) x| ∂φ = 0 :=
    integral_eq_zero_of_ae (hf0.mono fun x hx ↦ by simp [hx])
  rw [hint0, mul_zero] at hg_le; filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun _ ↦ abs_nonneg _) hg_int.abs).mp (le_antisymm hg_le
      (integral_nonneg fun _ ↦ abs_nonneg _))] with x hx
  simp only [Pi.zero_apply, abs_eq_zero, mul_eq_zero] at hx; refine hx.imp id fun h0 ↦ ?_
  rw [integral_indicator_one (measurableSet_toMeasurable φ N), Measure.real_def,
    ENNReal.toReal_eq_zero_iff] at h0
  exact measure_mono_null (subset_toMeasurable φ N) (h0.resolve_right (measure_ne_top (P x) M))
private lemma kernelDiscount_ae_congr {φ : Measure X} (P : Kernel X X) [IsMarkovKernel P]
    {β : X → ℝ} (hbdd : KernelL1Bdd φ P β) {u v : X → ℝ} (huv : u =ᵐ[φ] v) :
    (fun x ↦ β x * ∫ x', u x' ∂(P x)) =ᵐ[φ] fun x ↦ β x * ∫ x', v x' ∂(P x) := by
  filter_upwards [kernelDiscount_ae_null P hbdd (ae_iff.mp huv)] with x hx
  rcases hx with hβ0 | hPN <;> [simp [hβ0]; rw [integral_congr_ae (ae_iff.mpr hPN)]]
private lemma kernelDiscount_ae_integrable {φ : Measure X} (P : Kernel X X) [IsMarkovKernel P]
    {β : X → ℝ} (hβ_meas : Measurable β) (hβ_nonneg : ∀ x, 0 ≤ β x)
    (hbdd : KernelL1Bdd φ P β) {f : X → ℝ} (hf : Integrable f φ) :
    ∀ᵐ x ∂φ, β x = 0 ∨ Integrable f (P x) := by
  have ⟨C, hC0, hC⟩ := hbdd; set u : X → ℝ := hf.aestronglyMeasurable.aemeasurable.mk f
  have hu_meas : Measurable u := hf.aestronglyMeasurable.aemeasurable.measurable_mk
  have hfu : f =ᵐ[φ] u := hf.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hu_int : Integrable u φ := hf.congr hfu; let un (n : ℕ) (x' : X) := min |u x'| (n : ℝ)
  have hun_meas (n : ℕ) : Measurable (un n) := hu_meas.norm.min measurable_const
  have hun_nn (n : ℕ) (x' : X) : 0 ≤ un n x' := le_min (abs_nonneg _) (Nat.cast_nonneg n)
  have hun_int (n : ℕ) : Integrable (un n) φ := hu_int.abs.mono' (hun_meas n).aestronglyMeasurable
    (Eventually.of_forall fun x' ↦ (Real.norm_of_nonneg (hun_nn n x')).trans_le (min_le_left _ _))
  let fn (n : ℕ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (β x) * ∫⁻ x', ENNReal.ofReal (un n x') ∂(P x)
  have hlint_n (n : ℕ) : ∫⁻ x, fn n x ∂φ ≤ ENNReal.ofReal (C * ∫ x', |u x'| ∂φ) := by
    obtain ⟨hgn_int, hgn_le⟩ := hC (un n) (hun_int n)
    have hgn_nn (x : X) : 0 ≤ β x * ∫ x', un n x' ∂(P x) :=
      mul_nonneg (hβ_nonneg x) (integral_nonneg (hun_nn n))
    have h_eq (x : X) : fn n x = ENNReal.ofReal (β x * ∫ x', un n x' ∂(P x)) := by
      rw [ENNReal.ofReal_mul (hβ_nonneg x), ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound (hun_meas n).aestronglyMeasurable n (Eventually.of_forall fun x' ↦
          (Real.norm_of_nonneg (hun_nn n x')).trans_le (min_le_right _ _)))
        (Eventually.of_forall (hun_nn n))]
    simp_rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal hgn_int (Eventually.of_forall hgn_nn)]
    rw [← integral_congr_ae (Eventually.of_forall fun x ↦ abs_of_nonneg (hgn_nn x))]
    exact ENNReal.ofReal_le_ofReal (hgn_le.trans (mul_le_mul_of_nonneg_left (integral_mono
      (hun_int n).abs hu_int.abs fun y ↦ (abs_of_nonneg (hun_nn n y)).trans_le (min_le_left _ _))
      hC0))
  have hiSup_u (x' : X) : (⨆ n : ℕ, ENNReal.ofReal (un n x')) = ENNReal.ofReal |u x'| := by
    refine le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |u x'|
    exact le_trans (by simp [un, min_eq_left hn]) (le_iSup (fun k ↦ ENNReal.ofReal (un k x')) n)
  have hmono : Monotone (fun n x' ↦ ENNReal.ofReal (un n x')) := fun _ _ hab _ ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hab))
  have hkm {g : X → ℝ≥0∞} (hg : Measurable g) : Measurable (fun x ↦ ∫⁻ x', g x' ∂(P x)) :=
    (show Measurable (Function.uncurry fun (_ : X) x' ↦ g x') from
      hg.comp measurable_snd).lintegral_kernel_prod_right
  let F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (β x) * ∫⁻ x', ENNReal.ofReal |u x'| ∂(P x)
  have hF_meas : Measurable F :=
    hβ_meas.ennreal_ofReal.mul (hkm (continuous_abs.measurable.comp hu_meas).ennreal_ofReal)
  have hlint_u : ∫⁻ x, F x ∂φ < ∞ := by
    have h_step : F = fun x ↦ ⨆ n : ℕ, fn n x := by
      ext x; simp_rw [F, fn, ← hiSup_u]
      rw [lintegral_iSup (fun n ↦ (hun_meas n).ennreal_ofReal) hmono, ENNReal.mul_iSup]
    have hfn_meas (n : ℕ) : Measurable (fn n) :=
      hβ_meas.ennreal_ofReal.mul (hkm (hun_meas n).ennreal_ofReal)
    have h_int_eq : (∫⁻ x, F x ∂φ) = ∫⁻ x, ⨆ n, fn n x ∂φ := by simp_rw [h_step]
    rw [h_int_eq, lintegral_iSup hfn_meas
      (fun _ _ hab _ ↦ mul_le_mul_of_nonneg_left (lintegral_mono (hmono hab)) zero_le)]
    exact (iSup_le hlint_n).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hF_meas hlint_u.ne,
    kernelDiscount_ae_null P hbdd (ae_iff.mp hfu)] with x hlt hnull
  by_cases hβ0 : β x = 0
  · exact Or.inl hβ0
  · refine Or.inr (Integrable.congr ⟨hu_meas.aestronglyMeasurable, ?_⟩
      (Filter.EventuallyEq.symm (ae_iff.mpr (hnull.resolve_left hβ0))))
    rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_eq_ofReal_abs]; by_contra htop
    rw [not_lt, top_le_iff] at htop; dsimp only [F] at hlt
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (lt_of_le_of_ne (hβ_nonneg x) (Ne.symm hβ0))).ne'] at hlt; exact lt_irrefl ∞ hlt
private noncomputable def kernelDiscountToLp (φ : Measure X) (P : Kernel X X) (β : X → ℝ)
    (hbdd : KernelL1Bdd φ P β) (v : Lp ℝ 1 φ) : Lp ℝ 1 φ :=
  (memLp_one_iff_integrable.mpr (hbdd.choose_spec.2 v (L1.integrable_coeFn v)).1).toLp
    (fun x ↦ β x * ∫ x', (v : X → ℝ) x' ∂(P x))
private lemma kernelDiscountToLp_coeFn (φ : Measure X) (P : Kernel X X) (β : X → ℝ)
    (hbdd : KernelL1Bdd φ P β) (v : Lp ℝ 1 φ) :
    (kernelDiscountToLp φ P β hbdd v : X → ℝ) =ᵐ[φ] fun x ↦ β x * ∫ x', (v : X → ℝ) x' ∂(P x) :=
  (memLp_one_iff_integrable.mpr (hbdd.choose_spec.2 v (L1.integrable_coeFn v)).1).coeFn_toLp
/-- Continuous linear discount operator `(K v)(x) = β(x) ∫ v(x') P(x, dx')` on `Lp ℝ 1 φ`. -/
noncomputable def firmKernelDiscountCLM (φ : Measure X) (P : Kernel X X) [IsMarkovKernel P]
    (β : X → ℝ) (hβ_meas : Measurable β) (hβ_nonneg : ∀ x, 0 ≤ β x)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, Integrable f φ →
      Integrable (fun x ↦ β x * ∫ x', f x' ∂(P x)) φ ∧
      ∫ x, |β x * ∫ x', f x' ∂(P x)| ∂φ ≤ C * ∫ x, |f x| ∂φ) : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ :=
  LinearMap.mkContinuous
    { toFun := kernelDiscountToLp φ P β hbdd
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [kernelDiscountToLp_coeFn φ P β hbdd (u + v),
          kernelDiscount_ae_congr P hbdd (Lp.coeFn_add u v),
          kernelDiscount_ae_integrable P hβ_meas hβ_nonneg hbdd (L1.integrable_coeFn u),
          kernelDiscount_ae_integrable P hβ_meas hβ_nonneg hbdd (L1.integrable_coeFn v),
          Lp.coeFn_add (kernelDiscountToLp φ P β hbdd u) (kernelDiscountToLp φ P β hbdd v),
          kernelDiscountToLp_coeFn φ P β hbdd u,
          kernelDiscountToLp_coeFn φ P β hbdd v] with x huv hcongr hu_Px hv_Px hout hu hv
        rw [huv, hcongr, hout, Pi.add_apply, hu, hv]; by_cases hβ0 : β x = 0 <;>
          [simp [hβ0]; rw [Pi.add_def, integral_add (hu_Px.resolve_left hβ0)
            (hv_Px.resolve_left hβ0), mul_add]]
      map_smul' := fun r v ↦ Lp.ext <| by
        filter_upwards [kernelDiscountToLp_coeFn φ P β hbdd (r • v),
          kernelDiscount_ae_congr P hbdd (Lp.coeFn_smul r v),
          Lp.coeFn_smul r (kernelDiscountToLp φ P β hbdd v),
          kernelDiscountToLp_coeFn φ P β hbdd v] with x hrv hcongr hout hv
        rw [RingHom.id_apply, hrv, hcongr, hout, Pi.smul_apply, hv]
        simp only [Pi.smul_def, smul_eq_mul, integral_const_mul]; ring }
    hbdd.choose fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [L1.norm_eq_integral_norm,
        L1.norm_eq_integral_norm, integral_congr_ae ((kernelDiscountToLp_coeFn φ P β hbdd v).mono
          fun x hx ↦ by rw [hx, Real.norm_eq_abs])]
      simpa only [Real.norm_eq_abs] using (hbdd.choose_spec.2 v (L1.integrable_coeFn v)).2
section KernelDiscountProps
variable (φ : Measure X) (P : Kernel X X) [IsMarkovKernel P] (β : X → ℝ) (hβ_meas : Measurable β)
  (hβ_nonneg : ∀ x, 0 ≤ β x) (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, Integrable f φ →
    Integrable (fun x ↦ β x * ∫ x', f x' ∂(P x)) φ ∧
    ∫ x, |β x * ∫ x', f x' ∂(P x)| ∂φ ≤ C * ∫ x, |f x| ∂φ)
/-- Almost-everywhere evaluation `(firmKernelDiscountCLM ... v)(x) = β(x) ∫ v(x') P(x, dx')`. -/
theorem firmKernelDiscountCLM_coeFn (v : Lp ℝ 1 φ) :
    (firmKernelDiscountCLM φ P β hβ_meas hβ_nonneg hbdd v : X → ℝ) =ᵐ[φ]
      fun x ↦ β x * ∫ x', (v : X → ℝ) x' ∂(P x) := kernelDiscountToLp_coeFn φ P β hbdd v
/-- Positivity of `firmKernelDiscountCLM` on `Lp ℝ 1 φ`. -/
theorem firmKernelDiscountCLM_nonneg (v : Lp ℝ 1 φ) (hv : 0 ≤ v) :
    0 ≤ firmKernelDiscountCLM φ P β hβ_meas hβ_nonneg hbdd v := by
  have hv_max : (v : X → ℝ) =ᵐ[φ] fun x' ↦ max ((v : X → ℝ) x') 0 :=
    ((Lp.coeFn_nonneg v).mpr hv).mono fun x' hx' ↦ (max_eq_left hx').symm
  rw [← Lp.coeFn_nonneg]; filter_upwards [firmKernelDiscountCLM_coeFn φ P β hβ_meas hβ_nonneg
    hbdd v, kernelDiscount_ae_congr P hbdd hv_max] with x hx hmax
  rw [Pi.zero_apply, hx, hmax]; exact mul_nonneg (hβ_nonneg x) (integral_nonneg fun _ ↦
    le_max_right _ _)
end KernelDiscountProps
/-- Automatic `L¹(φ)`-boundedness under `0 ≤ β ≤ B` and `P`-subinvariance `φ.bind P ≤ c • φ`. -/
theorem firmKernelDiscount_bound_of_bind_le {φ : Measure X} (P : Kernel X X) {β : X → ℝ}
    (hβ_meas : Measurable β) (hβ_nonneg : ∀ x, 0 ≤ β x) {B : ℝ} (hβ_le : ∀ x, β x ≤ B)
    {c : ℝ≥0} (hsub : φ.bind P ≤ c • φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, Integrable f φ →
      Integrable (fun x ↦ β x * ∫ x', f x' ∂(P x)) φ ∧
      ∫ x, |β x * ∫ x', f x' ∂(P x)| ∂φ ≤ C * ∫ x, |f x| ∂φ := by
  set B' : ℝ := max B 0; have hB'0 : 0 ≤ B' := le_max_right B 0
  have hβ_le' (x : X) : β x ≤ B' := (hβ_le x).trans (le_max_left B 0)
  refine ⟨B' * (c : ℝ), by positivity, fun f hf ↦ ?_⟩
  have hf_cφ : Integrable f (c • φ) := hf.smul_measure ENNReal.coe_ne_top
  have hf_bind : Integrable f (φ.bind P) := hf_cφ.mono_measure hsub
  have hg_int0 := Measure.integrable_integral_bind P.measurable hf_bind
  have hg_int : Integrable (fun x ↦ β x * ∫ x', f x' ∂(P x)) φ :=
    (hg_int0.norm.const_mul B').mono' (hβ_meas.aestronglyMeasurable.mul
      hg_int0.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hβ_nonneg x)]
        exact mul_le_mul_of_nonneg_right (hβ_le' x) (norm_nonneg _))
  refine ⟨hg_int, (integral_mono hg_int.abs
    ((Measure.integrable_integral_bind P.measurable hf_bind.abs).const_mul B') fun x ↦ by
      rw [abs_mul, abs_of_nonneg (hβ_nonneg x)]; exact mul_le_mul (hβ_le' x)
        ((Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))))
        (abs_nonneg _) hB'0).trans ?_⟩
  rw [integral_const_mul, ← Measure.integral_bind P.aemeasurable hf_bind.abs]
  refine (mul_le_mul_of_nonneg_left (integral_mono_measure hsub
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hf_cφ.abs) hB'0).trans_eq ?_
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_assoc]
/-- Automatic `L¹` operator-norm bound on any finite discrete space `X` with counting measure. -/
theorem firmKernelDiscount_bound_of_fintype_count [Finite X] [MeasurableSingletonClass X]
    (P : Kernel X X) [IsMarkovKernel P] {β : X → ℝ} (hβ_nonneg : ∀ x, 0 ≤ β x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, Integrable f Measure.count →
      Integrable (fun x ↦ β x * ∫ x', f x' ∂(P x)) Measure.count ∧
      ∫ x, |β x * ∫ x', f x' ∂(P x)| ∂Measure.count ≤ C * ∫ x, |f x| ∂Measure.count := by
  cases nonempty_fintype X; have hβ_le (x : X) : β x ≤ ∑ y : X, |β y| := (le_abs_self (β x)).trans
    (Finset.single_le_sum (fun y _ ↦ abs_nonneg (β y)) (Finset.mem_univ x))
  have hsub : Measure.count.bind P ≤ (Fintype.card X : ℝ≥0) • (Measure.count : Measure X) := by
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    rw [Measure.bind_apply hS P.aemeasurable, lintegral_count, tsum_fintype, smul_apply,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_natCast]
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩ <;> [simp;
      exact (Finset.sum_le_sum fun _ _ ↦ ((measure_mono (Set.subset_univ S)).trans_eq
        measure_univ).trans ((Measure.count_singleton x₀).symm.trans_le
          (measure_mono (Set.singleton_subset_iff.mpr hx₀)))).trans_eq (by simp)]
  exact firmKernelDiscount_bound_of_bind_le P (measurable_of_countable β) hβ_nonneg hβ_le hsub
end KernelDiscount
/-! ### 3. Ambient, Nonnegative-Cone, and Order-Interval Firm Valuation ADPs -/
section FirmValuationADP
variable {X : Type*} [MeasurableSpace X] {φ : Measure X}
private lemma monotone_of_pos_clm (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ)
    (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) : Monotone K := fun u v huv ↦ by
  rw [← sub_nonneg] at huv ⊢; simpa only [map_sub] using hK_pos (v - u) huv
/-- Ambient firm policy operator family `s ↦ (v ↦ π + K (σ q + (1 - σ) v))` on `Lp ℝ 1 φ`. -/
@[expose] noncomputable def firmAmbientOp (π q : Lp ℝ 1 φ) (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ)
    (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) : FirmExitPolicy X → Lp ℝ 1 φ →o Lp ℝ 1 φ := fun s ↦
  { toFun := fun v ↦ π + K (firmExitCLM φ s q + firmContinueCLM φ s v)
    monotone' := by
      intro u v huv; exact add_le_add_right (monotone_of_pos_clm K hK_pos
        (add_le_add_right (monotone_of_pos_clm _ (fun _ hw ↦ firmContinueCLM_nonneg φ s hw) huv)
          _)) π }
section AmbientProps
variable (π q : Lp ℝ 1 φ) (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ) (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v)
theorem firmAmbientOp_def (s : FirmExitPolicy X) :
    (firmAmbientOp π q K hK_pos s : Lp ℝ 1 φ → Lp ℝ 1 φ) =
      fun v ↦ π + K (firmExitCLM φ s q + firmContinueCLM φ s v) := rfl
@[simp, grind =] theorem firmAmbientOp_apply (s : FirmExitPolicy X) (v : Lp ℝ 1 φ) :
    firmAmbientOp π q K hK_pos s v = π + K (firmExitCLM φ s q + firmContinueCLM φ s v) := rfl
/-- Under `exitPolicyZero` (`σ ≡ 0`), `firmAmbientOp` reduces to `v ↦ π + K v`. -/
theorem firmAmbientOp_exitPolicyZero (v : Lp ℝ 1 φ) :
    firmAmbientOp π q K hK_pos exitPolicyZero v = π + K v := by simp
private lemma isGreedy_firmGreedyPolicy (v : Lp ℝ 1 φ) :
    IsGreedy (firmAmbientOp π q K hK_pos) v (firmGreedyPolicy φ q v) :=
  isGreedy_iff.mpr fun t ↦ by
    simp only [firmAmbientOp_apply, firmExitCLM_add_firmContinueCLM_firmGreedyPolicy]
    exact add_le_add_right
      (monotone_of_pos_clm K hK_pos (firmExitCLM_add_firmContinueCLM_le_sup φ t q v)) π
/-- Regularity of the ambient firm valuation ADP `firmAmbientOp` on `Lp ℝ 1 φ`. -/
theorem isRegular_firmAmbientOp : IsRegular (firmAmbientOp π q K hK_pos) :=
  fun v ↦ ⟨firmGreedyPolicy φ q v, isGreedy_firmGreedyPolicy π q K hK_pos v⟩
/-- Bellman operator formula `bellmanOp (firmAmbientOp ...) ... v = π + K (q ⊔ v)`. -/
@[simp, grind =] theorem bellmanOp_firmAmbientOp_apply (v : Lp ℝ 1 φ) :
    bellmanOp (firmAmbientOp π q K hK_pos) (isRegular_firmAmbientOp π q K hK_pos).hasBellmanSup
      v = π + K (q ⊔ v) := by
  simpa using ((apply_eq_bellmanOp_iff_isGreedy (isRegular_firmAmbientOp π q K
    hK_pos).hasBellmanSup v (firmGreedyPolicy φ q v)).mpr
      (isGreedy_firmGreedyPolicy π q K hK_pos v)).symm
/-- Bellman equation equivalence `SatisfiesBellman (firmAmbientOp ...) v ↔ v = π + K (q ⊔ v)`. -/
theorem satisfiesBellman_firmAmbientOp_iff (v : Lp ℝ 1 φ) :
    SatisfiesBellman (firmAmbientOp π q K hK_pos) v ↔ v = π + K (q ⊔ v) := by
  rw [satisfiesBellman_iff_bellmanOp_eq (isRegular_firmAmbientOp π q K hK_pos).hasBellmanSup,
    bellmanOp_firmAmbientOp_apply, eq_comm]
end AmbientProps
/-- Nonnegativity preservation of `firmAmbientOp` when `0 ≤ π` and `0 ≤ q`. -/
theorem firmAmbientOp_nonneg {π : Lp ℝ 1 φ} (hπ : 0 ≤ π) {q : Lp ℝ 1 φ} (hq : 0 ≤ q)
    (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ) (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v)
    (s : FirmExitPolicy X) {v : Lp ℝ 1 φ} (hv : 0 ≤ v) : 0 ≤ firmAmbientOp π q K hK_pos s v :=
  add_nonneg hπ <|
    hK_pos _ (add_nonneg (firmExitCLM_nonneg φ s hq) (firmContinueCLM_nonneg φ s hv))
/-- Nonnegative cone `{v : Lp ℝ 1 φ // 0 ≤ v}`, independent of `gelfandRadius K`. -/
abbrev FirmNonnegSpace (φ : Measure X) : Type _ := {v : Lp ℝ 1 φ // 0 ≤ v}
/-- Nonnegative-cone firm policy operator family on `FirmNonnegSpace φ`. -/
@[expose] noncomputable def firmNonnegOp (π : Lp ℝ 1 φ) (hπ : 0 ≤ π) (q : Lp ℝ 1 φ) (hq : 0 ≤ q)
    (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ) (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) :
    FirmExitPolicy X → FirmNonnegSpace φ →o FirmNonnegSpace φ := fun s ↦
  { toFun := fun v ↦ ⟨firmAmbientOp π q K hK_pos s v.1, firmAmbientOp_nonneg hπ hq K hK_pos s v.2⟩
    monotone' := fun _ _ huv ↦ (firmAmbientOp π q K hK_pos s).monotone huv }
@[simp, grind =] theorem firmNonnegOp_coe (π : Lp ℝ 1 φ) (hπ : 0 ≤ π) (q : Lp ℝ 1 φ) (hq : 0 ≤ q)
    (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ) (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (s : FirmExitPolicy X)
    (v : FirmNonnegSpace φ) : (firmNonnegOp π hπ q hq K hK_pos s v : Lp ℝ 1 φ) =
      π + K (firmExitCLM φ s q + firmContinueCLM φ s v.1) := rfl
/-- Resolvent upper bound `v̄ = (I - K)⁻¹(π + K q)` on `Lp ℝ 1 φ` when `gelfandRadius K < 1`. -/
noncomputable def firmUpperBound (π q : Lp ℝ 1 φ) (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ)
    (hr : gelfandRadius K < 1) : Lp ℝ 1 φ := ContinuousLinearMap.neumannInv K hr (π + K q)
theorem firmUpperBound_def (π q : Lp ℝ 1 φ) (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ) (hr : gelfandRadius K < 1)
    : firmUpperBound π q K hr = ContinuousLinearMap.neumannInv K hr (π + K q) := by rfl
/-- Nonnegativity `0 ≤ firmUpperBound π q K hr` when `0 ≤ π`, `0 ≤ q`, and `K` is positive. -/
theorem firmUpperBound_nonneg {π : Lp ℝ 1 φ} (hπ : 0 ≤ π) {q : Lp ℝ 1 φ} (hq : 0 ≤ q)
    {K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ} (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (hr : gelfandRadius K < 1) :
    0 ≤ firmUpperBound π q K hr := ContinuousLinearMap.neumannInv_nonneg hK_pos hr
  (add_nonneg hπ (hK_pos q hq))
/-- Fixed-point identity `v̄ = π + K (q + v̄)` for `firmUpperBound`. -/
theorem firmUpperBound_fixed_eq (π q : Lp ℝ 1 φ) (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ)
    (hr : gelfandRadius K < 1) :
    firmUpperBound π q K hr = π + K (q + firmUpperBound π q K hr) := by
  rw [map_add, ← add_assoc]; exact (ContinuousLinearMap.affine_fixedPoint_iff_eq_neumannInv hr
    (π + K q) _).mpr rfl
/-- Spectral radius bound `gelfandRadius (K ∘ (1 - σ)) ≤ gelfandRadius K` for positive `K`. -/
theorem gelfandRadius_comp_firmContinueCLM_le (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ)
    (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (s : FirmExitPolicy X) :
    gelfandRadius (K.comp (firmContinueCLM φ s)) ≤ gelfandRadius K :=
  ContinuousLinearMap.gelfandRadius_le_of_nonneg_le (fun _ hv ↦ hK_pos _
    (firmContinueCLM_nonneg φ s hv)) fun _ hv ↦ monotone_of_pos_clm K hK_pos
      (firmContinueCLM_le_self φ s hv)
/-- Every policy operator `firmAmbientOp π q K hK_pos s` maps `[0, v̄]` into itself. -/
theorem mapsTo_firmAmbientOp_firmValueSpace {π : Lp ℝ 1 φ} (hπ : 0 ≤ π) {q : Lp ℝ 1 φ}
    (hq : 0 ≤ q) {K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ} (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v)
    (hr : gelfandRadius K < 1) (s : FirmExitPolicy X) :
    Set.MapsTo (firmAmbientOp π q K hK_pos s) (Set.Icc (0 : Lp ℝ 1 φ) (firmUpperBound π q K hr))
      (Set.Icc (0 : Lp ℝ 1 φ) (firmUpperBound π q K hr)) := by
  rintro v ⟨hv0, hvv⟩; refine ⟨firmAmbientOp_nonneg hπ hq K hK_pos s hv0, ?_⟩
  exact (add_le_add_right (monotone_of_pos_clm K hK_pos (add_le_add (firmExitCLM_le_self φ s hq)
    ((firmContinueCLM_le_self φ s hv0).trans hvv))) π).trans_eq
    (firmUpperBound_fixed_eq π q K hr).symm
/-- Order-interval value space `V = [0, v̄]` in `Lp ℝ 1 φ`. -/
@[expose] def FirmValueSpace (π : Lp ℝ 1 φ) (_hπ : 0 ≤ π) (q : Lp ℝ 1 φ) (_hq : 0 ≤ q)
    (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ) (_hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v)
    (hr : gelfandRadius K < 1) : Type _ := Set.Icc (0 : Lp ℝ 1 φ) (firmUpperBound π q K hr)
section OrderIntervalADP
variable (π : Lp ℝ 1 φ) (hπ : 0 ≤ π) (q : Lp ℝ 1 φ) (hq : 0 ≤ q)
  (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ) (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (hr : gelfandRadius K < 1)
/-- Coercion from `FirmValueSpace` to `Lp ℝ 1 φ`. -/
instance instCoeOutFirmValueSpace :
    CoeOut (FirmValueSpace π hπ q hq K hK_pos hr) (Lp ℝ 1 φ) := ⟨Subtype.val⟩
/-- Partial order on `FirmValueSpace = [0, v̄]`. -/
instance instPartialOrderFirmValueSpace :
    PartialOrder (FirmValueSpace π hπ q hq K hK_pos hr) := Subtype.partialOrder _
/-- Bounded order structure on `FirmValueSpace = [0, v̄]` with `⊥ = 0` and `⊤ = v̄`. -/
noncomputable instance instBoundedOrderFirmValueSpace :
    BoundedOrder (FirmValueSpace π hπ q hq K hK_pos hr) where
  bot := ⟨0, le_rfl, firmUpperBound_nonneg hπ hq hK_pos hr⟩; bot_le v := v.2.1; le_top v := v.2.2
  top := ⟨firmUpperBound π q K hr, firmUpperBound_nonneg hπ hq hK_pos hr, le_rfl⟩
/-- Chain completeness of `FirmValueSpace = [0, v̄]` via order-continuous norm of `Lp ℝ 1 φ`. -/
instance instIsChainCompleteFirmValueSpace :
    Order.IsChainComplete (FirmValueSpace π hπ q hq K hK_pos hr) where
  exists_isLUB C hne hchain := by
    have : HasOrderContinuousNorm (Lp ℝ 1 φ) :=
      MeasureTheory.Lp.hasOrderContinuousNorm ENNReal.one_ne_top
    obtain ⟨s, hs_lub, _, _⟩ := BanachLattice.exists_isLUB_Icc_and_tendsto_of_isChain
      (C := (C : Set (Set.Icc 0 (firmUpperBound π q K hr)))) hne hchain; exact ⟨s, hs_lub⟩
/-- Countable (`ω`-) chain completeness of `FirmValueSpace = [0, v̄]`. -/
instance instIsOmegaChainCompleteFirmValueSpace :
    Order.IsOmegaChainComplete (FirmValueSpace π hπ q hq K hK_pos hr) := inferInstance
/-- Order-interval firm policy operator family `firmPolicyOp` on `FirmValueSpace`. -/
@[expose] noncomputable def firmPolicyOp : FirmExitPolicy X →
    FirmValueSpace π hπ q hq K hK_pos hr →o FirmValueSpace π hπ q hq K hK_pos hr := fun s ↦
  { toFun := fun v ↦ ⟨firmAmbientOp π q K hK_pos s v.1,
      mapsTo_firmAmbientOp_firmValueSpace hπ hq hK_pos hr s v.2⟩
    monotone' := fun _ _ huv ↦ (firmAmbientOp π q K hK_pos s).monotone huv }
@[simp, grind =] theorem firmPolicyOp_coe (s : FirmExitPolicy X)
    (v : FirmValueSpace π hπ q hq K hK_pos hr) : (firmPolicyOp π hπ q hq K hK_pos hr s v :
      Lp ℝ 1 φ) = π + K (firmExitCLM φ s q + firmContinueCLM φ s v.1) := rfl
private lemma policyFixed_iff (s : FirmExitPolicy X) (u : Lp ℝ 1 φ) :
    u = π + K (firmExitCLM φ s q + firmContinueCLM φ s u) ↔
      u = ContinuousLinearMap.neumannInv (K.comp (firmContinueCLM φ s))
        ((gelfandRadius_comp_firmContinueCLM_le K hK_pos s).trans_lt hr)
        (π + K (firmExitCLM φ s q)) := by
  rw [map_add, ← add_assoc]; exact ContinuousLinearMap.affine_fixedPoint_iff_eq_neumannInv
    ((gelfandRadius_comp_firmContinueCLM_le K hK_pos s).trans_lt hr) _ u
/-- Well-posedness of `firmPolicyOp` on `FirmValueSpace` under `gelfandRadius K < 1`. -/
theorem isWellPosed_firmPolicyOp : IsWellPosed (firmPolicyOp π hπ q hq K hK_pos hr) :=
  isWellPosed_iff.mpr fun s ↦ by
    obtain ⟨v₀, hv₀⟩ := Order.nonempty_fixedPoints_of_isChainComplete
      (firmPolicyOp π hπ q hq K hK_pos hr s).monotone
    exact ⟨v₀, hv₀, fun v hv ↦ Subtype.ext <|
      ((policyFixed_iff π q K hK_pos hr s v.1).mp (congrArg Subtype.val hv.symm)).trans
        ((policyFixed_iff π q K hK_pos hr s v₀.1).mp (congrArg Subtype.val hv₀.symm)).symm⟩
/-- Regularity of `firmPolicyOp` on `FirmValueSpace`. -/
theorem isRegular_firmPolicyOp : IsRegular (firmPolicyOp π hπ q hq K hK_pos hr) :=
  fun v ↦ ⟨firmGreedyPolicy φ q v.1, isGreedy_iff.mpr fun t ↦
    (isGreedy_firmGreedyPolicy π q K hK_pos v.1).le t⟩
/-- Bellman operator formula `(bellmanOp ... v : Lp ℝ 1 φ) = π + K (q ⊔ v.1)`. -/
@[simp, grind =] theorem bellmanOp_firmPolicyOp_coe (v : FirmValueSpace π hπ q hq K hK_pos hr) :
    (bellmanOp (firmPolicyOp π hπ q hq K hK_pos hr) (isRegular_firmPolicyOp π hπ q hq K hK_pos
      hr).hasBellmanSup v : Lp ℝ 1 φ) = π + K (q ⊔ v.1) := by
  have hg : IsGreedy (firmPolicyOp π hπ q hq K hK_pos hr) v (firmGreedyPolicy φ q v.1) :=
    isGreedy_iff.mpr fun t ↦ (isGreedy_firmGreedyPolicy π q K hK_pos v.1).le t
  simpa using congrArg Subtype.val ((apply_eq_bellmanOp_iff_isGreedy (isRegular_firmPolicyOp π hπ
    q hq K hK_pos hr).hasBellmanSup v (firmGreedyPolicy φ q v.1)).mpr hg).symm
/-- Bellman equation equivalence `SatisfiesBellman ... v ↔ (v : Lp ℝ 1 φ) = π + K (q ⊔ v.1)`. -/
theorem satisfiesBellman_firmPolicyOp_iff (v : FirmValueSpace π hπ q hq K hK_pos hr) :
    SatisfiesBellman (firmPolicyOp π hπ q hq K hK_pos hr) v ↔
      (v : Lp ℝ 1 φ) = π + K (q ⊔ v.1) := by
  rw [satisfiesBellman_iff_bellmanOp_eq (isRegular_firmPolicyOp π hπ q hq K hK_pos
    hr).hasBellmanSup]; exact ⟨fun h ↦ (congrArg Subtype.val h).symm.trans
    (bellmanOp_firmPolicyOp_coe π hπ q hq K hK_pos hr v), fun h ↦
    Subtype.ext ((bellmanOp_firmPolicyOp_coe π hπ q hq K hK_pos hr v).trans h.symm)⟩
/-- `ω`-order continuity of `firmPolicyOp` on `FirmValueSpace = [0, v̄]`. -/
theorem isADPOmegaContinuous_firmPolicyOp :
    IsADPOmegaContinuous (firmPolicyOp π hπ q hq K hK_pos hr) := by
  have : HasOrderContinuousNorm (Lp ℝ 1 φ) :=
    MeasureTheory.Lp.hasOrderContinuousNorm ENNReal.one_ne_top
  refine isADPOmegaContinuous_iff.mpr fun s ↦ Order.isOmegaContinuous_iff_isLUB.mpr
    fun u x hu hx ↦ (BanachLattice.tendsto_and_isLUB_Icc_map_of_continuous_monotone
      (mapsTo_firmAmbientOp_firmValueSpace hπ hq hK_pos hr s)
      (firmAmbientOp π q K hK_pos s).monotone (continuous_const.add
        (K.continuous.comp (continuous_const.add (firmContinueCLM φ s).continuous)))
      (u := u) hu (s := x) hx).2.2
/-- Under `gelfandRadius K < 1`, fundamental ADP optimality holds and VFI, HPI, OPI converge. -/
theorem fundamentalOptimality_and_convergence_firmPolicyOp :
    ∃ hFO : FundamentalOptimalityHolds (firmPolicyOp π hπ q hq K hK_pos hr)
        (isWellPosed_firmPolicyOp π hπ q hq K hK_pos hr),
      VFIConverges (firmPolicyOp π hπ q hq K hK_pos hr)
        (isRegular_firmPolicyOp π hπ q hq K hK_pos hr).hasBellmanSup
        (valueFunction (firmPolicyOp π hπ q hq K hK_pos hr) hFO) ∧
      ∀ g : FirmValueSpace π hπ q hq K hK_pos hr → FirmExitPolicy X,
        IsGreedySelector (firmPolicyOp π hπ q hq K hK_pos hr) g →
          HPIConverges (firmPolicyOp π hπ q hq K hK_pos hr)
            (isWellPosed_firmPolicyOp π hπ q hq K hK_pos hr) g
            (valueFunction (firmPolicyOp π hπ q hq K hK_pos hr) hFO) ∧
          ∀ m ≥ 1, OPIConverges (firmPolicyOp π hπ q hq K hK_pos hr) g m
            (valueFunction (firmPolicyOp π hπ q hq K hK_pos hr) hFO) :=
  fundamentalOptimality_and_convergence_of_isOmegaContinuous (isRegular_firmPolicyOp π hπ q hq K
    hK_pos hr) (isWellPosed_firmPolicyOp π hπ q hq K hK_pos hr)
    (isADPOmegaContinuous_firmPolicyOp π hπ q hq K hK_pos hr)
/-- Well-posedness of `firmNonnegOp` on `FirmNonnegSpace φ` whenever `gelfandRadius K < 1`. -/
theorem isWellPosed_firmNonnegOp_of_gelfandRadius_lt_one (hr' : gelfandRadius K < 1) :
    IsWellPosed (firmNonnegOp π hπ q hq K hK_pos) :=
  isWellPosed_iff.mpr fun s ↦ ⟨⟨_, ContinuousLinearMap.neumannInv_nonneg
    (fun u hu ↦ hK_pos (firmContinueCLM φ s u) (firmContinueCLM_nonneg φ s hu))
    ((gelfandRadius_comp_firmContinueCLM_le K hK_pos s).trans_lt hr')
    (add_nonneg hπ (hK_pos _ (firmExitCLM_nonneg φ s hq)))⟩,
    Subtype.ext ((policyFixed_iff π q K hK_pos hr' s _).mpr rfl).symm, fun y hy ↦ Subtype.ext
      ((policyFixed_iff π q K hK_pos hr' s y.1).mp (congrArg Subtype.val hy.symm))⟩
end OrderIntervalADP
end FirmValuationADP
/-! ### 4. Necessity of `gelfandRadius K < 1`, Signed-`L¹` Counterexample, and Joint Witness -/
section Necessity
variable {X : Type*} [MeasurableSpace X] {φ : Measure X}
/-- Positive weakly compact irreducible `K` with `0 ≤ v = π + K v`, `π > 0` has `ρ(K) < 1`. -/
theorem gelfandRadius_lt_one_of_exists_nonneg_fixedPoint {π : Lp ℝ 1 φ} (hπ : 0 ≤ π)
    (hπ_ne : π ≠ 0) {K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ} (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v)
    (hK_wc : K.IsWeaklyCompact) (hK_irr : K.IsIdealIrreducible)
    (hex : ∃ v : Lp ℝ 1 φ, 0 ≤ v ∧ v = π + K v) : gelfandRadius K < 1 :=
  let ⟨_, hv0, hv_eq⟩ := hex
  ContinuousLinearMap.gelfandRadius_lt_one_of_eq_add_pos_of_isWeaklyCompact
    (MeasureTheory.Lp.hasDunfordPettisProperty_one φ) hK_pos hK_irr hK_wc hπ hπ_ne hv0 hv_eq
/-- Restriction of `firmAmbientOp` to any invariant subset `S : Set (Lp ℝ 1 φ)`. -/
@[expose] noncomputable def firmSubspaceOp (π q : Lp ℝ 1 φ) (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ)
    (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (S : Set (Lp ℝ 1 φ))
    (hS_maps : ∀ s : FirmExitPolicy X, Set.MapsTo (firmAmbientOp π q K hK_pos s) S S) :
    FirmExitPolicy X → S →o S := fun s ↦
  { toFun := fun v ↦ ⟨firmAmbientOp π q K hK_pos s v.1, hS_maps s v.2⟩
    monotone' := fun _ _ huv ↦ (firmAmbientOp π q K hK_pos s).monotone huv }
@[simp, grind =] theorem firmSubspaceOp_coe (π q : Lp ℝ 1 φ) (K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ)
    (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (S : Set (Lp ℝ 1 φ))
    (hS_maps : ∀ s : FirmExitPolicy X, Set.MapsTo (firmAmbientOp π q K hK_pos s) S S)
    (s : FirmExitPolicy X) (v : S) : (firmSubspaceOp π q K hK_pos S hS_maps s v : Lp ℝ 1 φ) =
      π + K (firmExitCLM φ s q + firmContinueCLM φ s v.1) := rfl
/-- Well-posedness of `firmSubspaceOp` on any invariant `S ⊆ {v | 0 ≤ v}` implies `ρ(K) < 1`. -/
theorem gelfandRadius_lt_one_of_isWellPosed_firmSubspace {π : Lp ℝ 1 φ} (hπ : 0 ≤ π)
    (hπ_ne : π ≠ 0) (q : Lp ℝ 1 φ) {K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ}
    (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (hK_wc : K.IsWeaklyCompact) (hK_irr : K.IsIdealIrreducible)
    {S : Set (Lp ℝ 1 φ)} (hS_nonneg : ∀ v ∈ S, 0 ≤ v)
    (hS_maps : ∀ s : FirmExitPolicy X, Set.MapsTo (firmAmbientOp π q K hK_pos s) S S)
    (hWP : IsWellPosed (firmSubspaceOp π q K hK_pos S hS_maps)) : gelfandRadius K < 1 :=
  let ⟨v, hv_fix, _⟩ := isWellPosed_iff.mp hWP exitPolicyZero
  gelfandRadius_lt_one_of_exists_nonneg_fixedPoint hπ hπ_ne hK_pos hK_wc hK_irr
    ⟨v.1, hS_nonneg v.1 v.2, by simpa using congrArg Subtype.val hv_fix.symm⟩
/-- Under weak compactness and irreducibility, well-posed `firmNonnegOp` implies `ρ(K) < 1`. -/
theorem gelfandRadius_lt_one_of_isWellPosed_firmNonnegOp {π : Lp ℝ 1 φ} (hπ : 0 ≤ π)
    (hπ_ne : π ≠ 0) {q : Lp ℝ 1 φ} (hq : 0 ≤ q) {K : Lp ℝ 1 φ →L[ℝ] Lp ℝ 1 φ}
    (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (hK_wc : K.IsWeaklyCompact) (hK_irr : K.IsIdealIrreducible)
    (hWP : IsWellPosed (firmNonnegOp π hπ q hq K hK_pos)) : gelfandRadius K < 1 :=
  let ⟨v, hv_fix, _⟩ := isWellPosed_iff.mp hWP exitPolicyZero
  gelfandRadius_lt_one_of_exists_nonneg_fixedPoint hπ hπ_ne hK_pos hK_wc hK_irr
    ⟨v.1, v.2, by simpa using congrArg Subtype.val hv_fix.symm⟩
end Necessity
section BoolWitnesses
private noncomputable abbrev boolCount : Measure Bool := Measure.count
private noncomputable def toBoolL1 (f : Bool → ℝ) : Lp ℝ 1 boolCount :=
  (memLp_one_iff_integrable.mpr (Integrable.of_finite (μ := boolCount) (f := f))).toLp f
private lemma toBoolL1_apply (f : Bool → ℝ) (b : Bool) : (toBoolL1 f : Bool → ℝ) b = f b :=
  Measure.ae_count_iff.mp (memLp_one_iff_integrable.mpr
    (Integrable.of_finite (μ := boolCount) (f := f))).coeFn_toLp b
private lemma boolL1_ext_iff {u v : Lp ℝ 1 boolCount} :
    u = v ↔ ∀ b : Bool, (u : Bool → ℝ) b = (v : Bool → ℝ) b := ⟨fun h _ ↦ h ▸ rfl,
  fun h ↦ Lp.ext (Measure.ae_count_iff.mpr h)⟩
private lemma boolL1_add_apply (u v : Lp ℝ 1 boolCount) (b : Bool) :
    ((u + v : Lp ℝ 1 boolCount) : Bool → ℝ) b = (u : Bool → ℝ) b + (v : Bool → ℝ) b :=
  Measure.ae_count_iff.mp (Lp.coeFn_add u v) b
private lemma boolL1_smul_apply (r : ℝ) (v : Lp ℝ 1 boolCount) (b : Bool) :
    ((r • v : Lp ℝ 1 boolCount) : Bool → ℝ) b = r * (v : Bool → ℝ) b :=
  Measure.ae_count_iff.mp (Lp.coeFn_smul r v) b
private lemma boolL1_zero_apply (b : Bool) : ((0 : Lp ℝ 1 boolCount) : Bool → ℝ) b = 0 :=
  Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ 1 boolCount) b
private lemma boolL1_le_iff {u v : Lp ℝ 1 boolCount} : u ≤ v ↔ ∀ b : Bool,
    (u : Bool → ℝ) b ≤ (v : Bool → ℝ) b := (Lp.coeFn_le u v).symm.trans Measure.ae_count_iff
private lemma toBoolL1_const_pos {c : ℝ} (hc : 0 < c) :
    0 ≤ toBoolL1 (fun _ ↦ c) ∧ toBoolL1 (fun _ ↦ c) ≠ 0 :=
  ⟨boolL1_le_iff.mpr fun _ ↦ by rw [boolL1_zero_apply, toBoolL1_apply]; exact hc.le, fun h0 ↦
    hc.ne' <| by simpa [boolL1_zero_apply, toBoolL1_apply] using (boolL1_ext_iff.mp h0) false⟩
private noncomputable abbrev boolSwapKernel : Kernel Bool Bool :=
  Kernel.deterministic Bool.not (measurable_of_countable Bool.not)
private noncomputable def boolSwapDiscountCLM (c : ℝ) (hc : 0 ≤ c) :
    Lp ℝ 1 boolCount →L[ℝ] Lp ℝ 1 boolCount := firmKernelDiscountCLM boolCount boolSwapKernel
  (fun _ ↦ c) measurable_const (fun _ ↦ hc)
  (firmKernelDiscount_bound_of_fintype_count boolSwapKernel (fun _ ↦ hc))
private lemma boolSwapDiscountCLM_apply (c : ℝ) (hc : 0 ≤ c) (v : Lp ℝ 1 boolCount) (b : Bool) :
    (boolSwapDiscountCLM c hc v : Bool → ℝ) b = c * (v : Bool → ℝ) (!b) := by
  rw [boolSwapDiscountCLM, Measure.ae_count_iff.mp (firmKernelDiscountCLM_coeFn boolCount
    boolSwapKernel (fun _ ↦ c) measurable_const (fun _ ↦ hc)
    (firmKernelDiscount_bound_of_fintype_count boolSwapKernel (fun _ ↦ hc)) v) b]
  dsimp only [boolSwapKernel]; rw [Kernel.deterministic_apply, integral_dirac]
private lemma boolSwapDiscountCLM_props {c : ℝ} (hc : 0 < c) :
    (∀ v, 0 ≤ v → 0 ≤ boolSwapDiscountCLM c hc.le v) ∧
      (boolSwapDiscountCLM c hc.le).IsWeaklyCompact ∧
      (boolSwapDiscountCLM c hc.le).IsIdealIrreducible ∧
      gelfandRadius (boolSwapDiscountCLM c hc.le) = c := by
  set K := boolSwapDiscountCLM c hc.le
  have : FiniteDimensional ℝ (Lp ℝ 1 boolCount) := FiniteDimensional.of_injective
    ({ toFun := fun u b ↦ (u : Bool → ℝ) b, map_add' := fun u v ↦ funext (boolL1_add_apply u v),
       map_smul' := fun r v ↦ funext (boolL1_smul_apply r v) } :
      Lp ℝ 1 boolCount →ₗ[ℝ] (Bool → ℝ)) fun _ _ h ↦ boolL1_ext_iff.mpr (congrFun h)
  let eb (b₀ : Bool) : Lp ℝ 1 boolCount := toBoolL1 fun b ↦ if b = b₀ then 1 else 0
  have : Nontrivial (Lp ℝ 1 boolCount) := ⟨eb false, 0, fun h0 ↦ by
    simpa [eb, boolL1_zero_apply, toBoolL1_apply] using (boolL1_ext_iff.mp h0) false⟩
  have hsq : K ^ 2 = (c ^ 2) • (1 : Lp ℝ 1 boolCount →L[ℝ] Lp ℝ 1 boolCount) := by
    ext v : 1; refine boolL1_ext_iff.mpr fun b ↦ ?_; change (K (K v) : Bool → ℝ) b = _
    rw [boolSwapDiscountCLM_apply, boolSwapDiscountCLM_apply, Bool.not_not, smul_apply,
      one_apply_eq_self, boolL1_smul_apply]; ring
  have hgr : gelfandRadius K = c := by
    have hpow := gelfandRadius_pow_of_ne_zero K (by decide : (2 : ℕ) ≠ 0)
    rw [hsq, gelfandRadius_smul, gelfandRadius_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c),
      mul_one] at hpow; nlinarith [gelfandRadius_nonneg K]
  refine ⟨firmKernelDiscountCLM_nonneg _ _ _ _ _ _, (isCompactOperator_of_locallyCompactSpace_dom
    K).isWeaklyCompact, fun I _ hideal hinv ↦ ?_, hgr⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun v _ ↦ ?_)
    obtain ⟨y, hyI, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have heb_of (z : Lp ℝ 1 boolCount) (hzI : z ∈ I) (b₀ : Bool) (hz : (z : Bool → ℝ) b₀ ≠ 0) :
        eb b₀ ∈ I := hideal (by
      refine boolL1_le_iff.mpr fun b ↦ ?_
      have habs (w : Lp ℝ 1 boolCount) : ((|w| : Lp ℝ 1 boolCount) : Bool → ℝ) b =
          |(w : Bool → ℝ) b| := by simpa using Measure.ae_count_iff.mp (Lp.coeFn_abs w) b
      rw [habs, habs, boolL1_smul_apply, toBoolL1_apply]; by_cases hb : b = b₀ <;>
        [simp [hb, abs_mul, inv_mul_cancel₀ (abs_ne_zero.mpr hz)];
         (simp only [hb, ↓reduceIte, abs_zero, abs_mul, abs_inv, abs_abs, ge_iff_le]; positivity)])
      (I.smul_mem |(z : Bool → ℝ) b₀|⁻¹ hzI)
    obtain ⟨b₀, hyb₀⟩ : ∃ b₀ : Bool, (y : Bool → ℝ) b₀ ≠ 0 := by
      by_contra! hall; exact hy_ne (boolL1_ext_iff.mpr fun b ↦
        (hall b).trans (boolL1_zero_apply b).symm)
    have hb₀I : eb b₀ ∈ I := heb_of y hyI b₀ hyb₀
    have hnb₀I : eb (!b₀) ∈ I := heb_of (K (eb b₀)) (hinv _ hb₀I) (!b₀) <| by
      rw [boolSwapDiscountCLM_apply, Bool.not_not, toBoolL1_apply]; simp [hc.ne']
    have hdecomp : v = (v : Bool → ℝ) false • eb false + (v : Bool → ℝ) true • eb true :=
      boolL1_ext_iff.mpr fun b ↦ by
        rw [boolL1_add_apply, boolL1_smul_apply, boolL1_smul_apply, toBoolL1_apply]
        rw [toBoolL1_apply]; cases b <;> simp
    cases b₀ <;> [exact hdecomp ▸ I.add_mem (I.smul_mem _ hb₀I) (I.smul_mem _ hnb₀I);
      exact hdecomp ▸ I.add_mem (I.smul_mem _ hnb₀I) (I.smul_mem _ hb₀I)]
/-- Signed-`L¹` counterexample on `(Bool, count)`: well-posed `firmAmbientOp` with `2 ≤ ρ(K)`. -/
theorem exists_isWellPosed_firmAmbientOp_not_gelfandRadius_lt_one :
    ∃ (π q : Lp ℝ 1 (Measure.count : Measure Bool))
      (K : Lp ℝ 1 (Measure.count : Measure Bool) →L[ℝ] Lp ℝ 1 (Measure.count : Measure Bool))
      (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v), 0 ≤ π ∧ π ≠ 0 ∧ 0 ≤ q ∧ K.IsWeaklyCompact ∧
      K.IsIdealIrreducible ∧ IsWellPosed (firmAmbientOp π q K hK_pos) ∧
      2 ≤ gelfandRadius K ∧ ¬ gelfandRadius K < 1 := by
  let π : Lp ℝ 1 boolCount := toBoolL1 fun _ ↦ 1; let q : Lp ℝ 1 boolCount := 0
  obtain ⟨hπ0, hπ_ne⟩ := toBoolL1_const_pos (c := 1) one_pos
  set K := boolSwapDiscountCLM 2 (by norm_num)
  obtain ⟨hK_pos, hK_wc, hK_irr, hK_gr⟩ := boolSwapDiscountCLM_props (c := 2) (by norm_num)
  have hWP : IsWellPosed (firmAmbientOp π q K hK_pos) := isWellPosed_iff.mpr fun s ↦ by
    have hop (v : Lp ℝ 1 boolCount) (b : Bool) : (firmAmbientOp π q K hK_pos s v : Bool → ℝ) b =
        1 + 2 * ((1 - s.1 (!b)) * (v : Bool → ℝ) (!b)) := by
      rw [firmAmbientOp_apply, boolL1_add_apply, toBoolL1_apply, boolSwapDiscountCLM_apply,
        map_zero (firmExitCLM boolCount s), zero_add,
        Measure.ae_count_iff.mp (firmContinueCLM_coeFn boolCount s v) (!b)]
    set a₀ : ℝ := 1 - s.1 false; set a₁ : ℝ := 1 - s.1 true
    have hden : 1 - 4 * a₀ * a₁ ≠ 0 := by
      rcases s.2.2 false with hf | hf <;> rcases s.2.2 true with ht | ht <;>
        norm_num [a₀, a₁, hf, ht]
    set vf : ℝ := (1 + 2 * a₁) / (1 - 4 * a₀ * a₁); set vt : ℝ := 1 + 2 * (a₀ * vf)
    have hvf_eq : vf * (1 - 4 * a₀ * a₁) = 1 + 2 * a₁ := div_mul_cancel₀ _ hden
    refine ⟨toBoolL1 (fun b ↦ if b then vt else vf), boolL1_ext_iff.mpr fun b ↦ ?_, fun y hy ↦
      boolL1_ext_iff.mpr fun b ↦ ?_⟩
    · rw [hop, toBoolL1_apply, toBoolL1_apply]; cases b
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        change 1 + 2 * (a₁ * vt) = vf; dsimp only [vt]; linear_combination -hvf_eq
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hf := (boolL1_ext_iff.mp hy) false; have ht := (boolL1_ext_iff.mp hy) true
      rw [hop, Bool.not_false] at hf; rw [hop, Bool.not_true] at ht
      change 1 + 2 * (a₁ * (y : Bool → ℝ) true) = (y : Bool → ℝ) false at hf
      change 1 + 2 * (a₀ * (y : Bool → ℝ) false) = (y : Bool → ℝ) true at ht
      have hyf : (y : Bool → ℝ) false = vf := (eq_div_iff hden).mpr
        (by linear_combination -hf - 2 * a₁ * ht); rw [toBoolL1_apply]; cases b <;>
        simp [hyf, ← ht, vt]
  exact ⟨π, q, K, hK_pos, hπ0, hπ_ne, le_rfl, hK_wc, hK_irr, hWP, hK_gr.ge, by linarith [hK_gr]⟩
/-- Intended-domain joint non-vacuity witness on `(Bool, Measure.count)`. -/
theorem firmValuation_joint_witness :
    ∃ (π : Lp ℝ 1 (Measure.count : Measure Bool)) (hπ : 0 ≤ π)
      (q : Lp ℝ 1 (Measure.count : Measure Bool)) (hq : 0 ≤ q)
      (K : Lp ℝ 1 (Measure.count : Measure Bool) →L[ℝ] Lp ℝ 1 (Measure.count : Measure Bool))
      (hK_pos : ∀ v, 0 ≤ v → 0 ≤ K v) (hr : gelfandRadius K < 1),
      π ≠ 0 ∧ q ≠ 0 ∧ K.IsWeaklyCompact ∧ K.IsIdealIrreducible ∧
      IsWellPosed (firmNonnegOp π hπ q hq K hK_pos) ∧
      FundamentalOptimalityHolds (firmPolicyOp π hπ q hq K hK_pos hr)
        (isWellPosed_firmPolicyOp π hπ q hq K hK_pos hr) := by
  obtain ⟨hπ, hπ_ne⟩ := toBoolL1_const_pos (c := 1) one_pos
  obtain ⟨hq, hq_ne⟩ := toBoolL1_const_pos (c := 1 / 2) (by norm_num)
  obtain ⟨hK_pos, hK_wc, hK_irr, hK_gr⟩ := boolSwapDiscountCLM_props (c := 1 / 2) (by norm_num)
  have hr : gelfandRadius (boolSwapDiscountCLM (1 / 2) (by norm_num)) < 1 := by linarith [hK_gr]
  exact ⟨_, hπ, _, hq, _, hK_pos, hr, hπ_ne, hq_ne, hK_wc, hK_irr,
    isWellPosed_firmNonnegOp_of_gelfandRadius_lt_one _ hπ _ hq _ hK_pos hr,
    (fundamentalOptimality_and_convergence_firmPolicyOp _ hπ _ hq _ hK_pos hr).choose⟩
end BoolWitnesses
end Papers.arxiv_2308_02148
