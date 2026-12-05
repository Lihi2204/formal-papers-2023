module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.Defs
public import Papers.arxiv_2301_11388.KreinResolvent
public import Papers.arxiv_2301_11388.HalfLineJost
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unbounded Schrödinger Operators, Krein Resolvents, and Eigenvalue Simplicity

Realizes the unbounded 1D Schrödinger operators `H_V^D` (decoupled Dirichlet) and
`H_V^{\mathcal{A}}` (generalized point interaction) as genuine `LinearPMap` operators on
`TwoEdgeL2`, constructs their bounded integral resolvents via `TauCeti.integralOperatorLp` and
Krein's rank-two formula, proves `IsResolventAt`, characterizes the resolvent set and eigenvalues
on the upper half-plane, and establishes geometric and analytic simplicity of negative eigenvalues.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2301_11388

/-! ### Auxiliary Measure, Continuity, and Carathéodory Helpers -/
theorem ae_eq_on_uIoc_of_ae_eq_halfLine {f g : ℝ → ℂ} (h : f =ᵐ[halfLineMeasure] g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ᵐ t ∂volume, t ∈ uIoc a b → f t = g t := by
  rw [Filter.EventuallyEq, halfLineMeasure_def, ae_restrict_iff' measurableSet_Ioi] at h
  filter_upwards [h] with t ht hm; exact ht (lt_of_le_of_lt (le_min ha hb) hm.1)
theorem intervalIntegrable_coe_halfLineL2 (g : HalfLineL2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (g : ℝ → ℂ) volume a b := by
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have h : IntegrableOn (g : ℝ → ℂ) (uIoc a b) volume := ((Lp.memLp g).mono_measure
    (Measure.restrict_mono (fun _ (ht : _ ∈ uIoc a b) ↦ lt_of_le_of_lt (le_min ha hb) ht.1)
      le_rfl)).integrable one_le_two
  exact ⟨h.mono_set Ioc_subset_uIoc, h.mono_set Ioc_subset_uIoc'⟩
private lemma integrableOn_mul_cont {a b : ℝ} {p q : ℝ → ℂ}
    (hp : IntegrableOn p (Ioc a b) volume) (hq : ContinuousOn q (Icc a b)) :
    IntegrableOn (fun t ↦ p t * q t) (Ioc a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  refine (hp.norm.mul_const C).mono' (hp.aestronglyMeasurable.mul
    ((hq.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
theorem integrableOn_cont_mul {a b : ℝ} {p q : ℝ → ℂ}
    (hp : ContinuousOn p (Icc a b)) (hq : IntegrableOn q (Ioc a b) volume) :
    IntegrableOn (fun t ↦ p t * q t) (Ioc a b) volume :=
  (integrableOn_mul_cont hq hp).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc
theorem integrableOn_V_mul_continuousOn {V : ℝ → ℝ} (hV : IsL1Potential V) {ψ : ℝ → ℂ}
    (hψ : ContinuousOn ψ (Ici (0 : ℝ))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (V t : ℂ) * ψ t) volume a b := by
  have hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → IntegrableOn (fun t ↦ (V t : ℂ) * ψ t) (Ioc x y) volume :=
    fun hx _ ↦ integrableOn_mul_cont (Complex.ofRealCLM.integrable_comp
      ((isL1Potential_iff.mp hV).mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx))))
      (hψ.mono fun _ ht ↦ le_trans hx ht.1)
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hle ha hab)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr (hle hb hba)).symm
private lemma continuousOn_eq_of_ae_eq_Ioi {ψ₁ ψ₂ : ℝ → ℂ}
    (h₁ : ContinuousOn ψ₁ (Ici (0 : ℝ))) (h₂ : ContinuousOn ψ₂ (Ici (0 : ℝ)))
    (hae : ψ₁ =ᵐ[halfLineMeasure] ψ₂) : ∀ x : ℝ, 0 ≤ x → ψ₁ x = ψ₂ x := by
  have hIoi : ∀ x : ℝ, 0 < x → ψ₁ x = ψ₂ x := fun x hx ↦ by
    by_contra hne
    have hpos := (((h₁.sub h₂).mono Ioi_subset_Ici_self).isOpen_inter_preimage isOpen_Ioi
      isOpen_compl_singleton).measure_pos volume ⟨x, hx, sub_ne_zero.mpr hne⟩
    have hzero : halfLineMeasure {t : ℝ | ψ₁ t ≠ ψ₂ t} = 0 := hae
    rw [halfLineMeasure_def, Measure.restrict_apply' measurableSet_Ioi] at hzero
    exact hpos.ne' (by rwa [Set.inter_comm, show (ψ₁ - ψ₂) ⁻¹' {0}ᶜ = {t : ℝ | ψ₁ t ≠ ψ₂ t} by
      ext t; simp [sub_ne_zero]])
  intro x hx; rcases eq_or_lt_of_le hx with rfl | hpos
  · exact tendsto_nhds_unique ((h₁ 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (((h₂ 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hIoi t ht).symm))
  · exact hIoi x hpos
private lemma ae_eq_zero_halfLine_of_forall_intervalIntegral_eq_zero {h : ℝ → ℂ}
    (hint : ∀ R : ℝ, 0 ≤ R → IntegrableOn h (Ioc (0 : ℝ) R) volume)
    (hzero : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ t in a..b, h t = 0) : h =ᵐ[halfLineMeasure] 0 := by
  have hd : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ uIcc (0 : ℝ) n →
      HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, h s) (h x) x := fun n ↦
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mpr
      (hint n (Nat.cast_nonneg n))).ae_hasDerivAt_integral).mono fun _ hx hm ↦ hx hm 0 left_mem_uIcc
  rw [Filter.EventuallyEq, halfLineMeasure_def, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hd] with x hx hpos; obtain ⟨n, hn⟩ := exists_nat_ge x
  exact (hx n (by rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨hpos.le, hn⟩)).unique
    ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦ hzero 0 t le_rfl ht.le))

/-! ### Section 1: Carathéodory Domain and Genuine `LinearPMap` Schrödinger Operators -/

/-- Carathéodory domain characterization on `[0, \infty)`: `\psi, \psi' \in C([0, \infty))`,
`u = \psi` a.e., `\psi(b) - \psi(a) = \int_a^b \psi'`, `\psi'(b) - \psi'(a) = \int_a^b (V\psi - g)`.
-/
def HalfLineDomProp (V : ℝ → ℝ) (u g : HalfLineL2) (ψ ψ' : ℝ → ℂ) : Prop :=
  ContinuousOn ψ (Ici (0 : ℝ)) ∧ ContinuousOn ψ' (Ici (0 : ℝ)) ∧
  (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ψ ∧ (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ψ b - ψ a = ∫ t in a..b, ψ' t) ∧
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ψ' b - ψ' a = ∫ t in a..b, ((V t : ℂ) * ψ t - (g : ℝ → ℂ) t))
theorem halfLineDomProp_def (V : ℝ → ℝ) (u g : HalfLineL2) (ψ ψ' : ℝ → ℂ) :
    HalfLineDomProp V u g ψ ψ' = (ContinuousOn ψ (Ici (0 : ℝ)) ∧ ContinuousOn ψ' (Ici (0 : ℝ)) ∧
      (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ψ ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ψ b - ψ a = ∫ t in a..b, ψ' t) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        ψ' b - ψ' a = ∫ t in a..b, ((V t : ℂ) * ψ t - (g : ℝ → ℂ) t))) := by rw [HalfLineDomProp]
@[grind =]
theorem halfLineDomProp_iff {V : ℝ → ℝ} {u g : HalfLineL2} {ψ ψ' : ℝ → ℂ} :
    HalfLineDomProp V u g ψ ψ' ↔ ContinuousOn ψ (Ici (0 : ℝ)) ∧ ContinuousOn ψ' (Ici (0 : ℝ)) ∧
      (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ψ ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ψ b - ψ a = ∫ t in a..b, ψ' t) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        ψ' b - ψ' a = ∫ t in a..b, ((V t : ℂ) * ψ t - (g : ℝ → ℂ) t)) := by rw [HalfLineDomProp]
private lemma HalfLineDomProp.hasDerivWithinAt {V : ℝ → ℝ} {u g : HalfLineL2} {ψ ψ' : ℝ → ℂ}
    (h : HalfLineDomProp V u g ψ ψ') {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt ψ (ψ' x) (Ici (0 : ℝ)) x := by
  rcases halfLineDomProp_iff.mp h with ⟨_, hψ'C, _, hψ_int, _⟩
  set f' : ℝ → ℂ := fun t ↦ ψ' (max t 0)
  have hf' : Continuous f' :=
    hψ'C.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have heq : EqOn ψ (fun y : ℝ ↦ ψ 0 + ∫ t in (0 : ℝ)..y, f' t) (Ici 0) := fun y hy ↦ by
    dsimp only; rw [intervalIntegral.integral_congr (f := f') (g := ψ') fun t ht ↦ by
      rw [uIcc_of_le hy] at ht; simp [f', max_eq_left ht.1], ← hψ_int 0 y le_rfl hy]; ring
  exact (show HasDerivAt (fun y : ℝ ↦ ψ 0 + ∫ t in (0 : ℝ)..y, f' t) (ψ' x) x by
    simpa [f', max_eq_left hx] using (intervalIntegral.integral_hasDerivAt_right
      (hf'.intervalIntegrable 0 x) (hf'.stronglyMeasurableAtFilter volume (𝓝 x))
      hf'.continuousAt).const_add (ψ 0)).hasDerivWithinAt.congr heq (heq hx)
private lemma HalfLineDomProp.unique_of_intervalIntegrable {V : ℝ → ℝ} {u g₁ g₂ : HalfLineL2}
    {ψ₁ ψ₁' ψ₂ ψ₂' : ℝ → ℂ} (h₁ : HalfLineDomProp V u g₁ ψ₁ ψ₁')
    (h₂ : HalfLineDomProp V u g₂ ψ₂ ψ₂')
    (hVψ : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun t ↦ (V t : ℂ) * ψ₁ t) volume a b) :
    (∀ x : ℝ, 0 ≤ x → ψ₁ x = ψ₂ x) ∧ (∀ x : ℝ, 0 ≤ x → ψ₁' x = ψ₂' x) ∧ g₁ = g₂ := by
  rcases halfLineDomProp_iff.mp h₁ with ⟨hψ₁C, hψ₁'C, hu₁, _, hψ₁'int⟩
  rcases halfLineDomProp_iff.mp h₂ with ⟨hψ₂C, hψ₂'C, hu₂, _, hψ₂'int⟩
  have hψ_eq := continuousOn_eq_of_ae_eq_Ioi hψ₁C hψ₂C (hu₁.symm.trans hu₂)
  have hψ'_eq := continuousOn_eq_of_ae_eq_Ioi hψ₁'C hψ₂'C (by
    rw [Filter.EventuallyEq, halfLineMeasure_def, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx ↦ ((h₁.hasDerivWithinAt hx.le).hasDerivAt (Ici_mem_nhds hx)).unique
      (((h₂.hasDerivWithinAt hx.le).hasDerivAt (Ici_mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ici_mem_nhds hx) fun t ht ↦ hψ_eq t ht)))
  refine ⟨hψ_eq, hψ'_eq, ?_⟩
  have hdiff_ae := ae_eq_zero_halfLine_of_forall_intervalIntegral_eq_zero
    (h := fun t ↦ (g₂ : ℝ → ℂ) t - (g₁ : ℝ → ℂ) t)
    (fun R hR ↦ ((intervalIntegrable_coe_halfLineL2 g₂ le_rfl hR).sub
      (intervalIntegrable_coe_halfLineL2 g₁ le_rfl hR)).1) fun a b ha hab ↦ by
    have hb := le_trans ha hab; have h1 := hψ₁'int a b ha hb; rw [hψ'_eq b hb, hψ'_eq a ha] at h1
    have h2' : ψ₂' b - ψ₂' a = ∫ t in a..b, ((V t : ℂ) * ψ₁ t - (g₂ : ℝ → ℂ) t) :=
      (hψ₂'int a b ha hb).trans (intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab] at ht; rw [← hψ_eq t (le_trans ha ht.1)])
    have hdiff := intervalIntegral.integral_sub
      ((hVψ a b ha hb).sub (intervalIntegrable_coe_halfLineL2 g₁ ha hb))
      ((hVψ a b ha hb).sub (intervalIntegrable_coe_halfLineL2 g₂ ha hb))
    rw [← h1, ← h2', sub_self] at hdiff
    exact (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans hdiff
  ext1; filter_upwards [hdiff_ae] with t ht; exact (sub_eq_zero.mp ht).symm

/-- Uniqueness of the Carathéodory representatives and output `g` in `HalfLineDomProp`. -/
theorem HalfLineDomProp.unique {V : ℝ → ℝ} (hV : IsL1Potential V) {u g₁ g₂ : HalfLineL2}
    {ψ₁ ψ₁' ψ₂ ψ₂' : ℝ → ℂ} (h₁ : HalfLineDomProp V u g₁ ψ₁ ψ₁')
    (h₂ : HalfLineDomProp V u g₂ ψ₂ ψ₂') :
    (∀ x : ℝ, 0 ≤ x → ψ₁ x = ψ₂ x) ∧ (∀ x : ℝ, 0 ≤ x → ψ₁' x = ψ₂' x) ∧ g₁ = g₂ :=
  h₁.unique_of_intervalIntegrable h₂ fun _ _ ha hb ↦
    integrableOn_V_mul_continuousOn hV (halfLineDomProp_iff.mp h₁).1 ha hb
private lemma HalfLineDomProp.zero (V : ℝ → ℝ) : HalfLineDomProp V 0 0 0 0 :=
  halfLineDomProp_iff.mpr ⟨continuousOn_const, continuousOn_const, Lp.coeFn_zero _ _ _,
    fun _ _ _ _ ↦ by simp, fun a b ha hb ↦ by
      simp only [Pi.zero_apply, mul_zero, zero_sub, sub_self]; symm
      exact (intervalIntegral.integral_congr_ae ((ae_eq_on_uIoc_of_ae_eq_halfLine
        (Lp.coeFn_zero ℂ 2 halfLineMeasure) ha hb).mono fun _ ht hm ↦ by rw [ht hm]; simp)).trans
        intervalIntegral.integral_zero⟩
theorem HalfLineDomProp.add {V : ℝ → ℝ} {u₁ u₂ g₁ g₂ : HalfLineL2} {ψ₁ ψ₁' ψ₂ ψ₂' : ℝ → ℂ}
    (h₁ : HalfLineDomProp V u₁ g₁ ψ₁ ψ₁') (h₂ : HalfLineDomProp V u₂ g₂ ψ₂ ψ₂')
    (hV₁ : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun t ↦ (V t : ℂ) * ψ₁ t) volume a b)
    (hV₂ : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun t ↦ (V t : ℂ) * ψ₂ t) volume a b) :
    HalfLineDomProp V (u₁ + u₂) (g₁ + g₂) (ψ₁ + ψ₂) (ψ₁' + ψ₂') := by
  rcases halfLineDomProp_iff.mp h₁ with ⟨h1C, h1'C, hu1, h1i, h1'i⟩
  rcases halfLineDomProp_iff.mp h₂ with ⟨h2C, h2'C, hu2, h2i, h2'i⟩; rw [halfLineDomProp_iff]
  refine ⟨h1C.add h2C, h1'C.add h2'C, (Lp.coeFn_add u₁ u₂).trans (hu1.add hu2), fun a b ha hb ↦ by
    have hs : uIcc a b ⊆ Ici (0 : ℝ) := fun _ ht ↦ le_trans (le_min ha hb) ht.1
    simp only [Pi.add_apply]; rw [intervalIntegral.integral_add (h1'C.mono hs).intervalIntegrable
      (h2'C.mono hs).intervalIntegrable, ← h1i a b ha hb, ← h2i a b ha hb]; ring, fun a b ha hb ↦ by
    rw [intervalIntegral.integral_congr_ae ((ae_eq_on_uIoc_of_ae_eq_halfLine (Lp.coeFn_add g₁ g₂)
        ha hb).mono fun t ht hm ↦ by simp only [Pi.add_apply, ht hm]; ring :
        ∀ᵐ t ∂volume, t ∈ uIoc a b → ((V t : ℂ) * (ψ₁ + ψ₂) t - ((g₁ + g₂ : HalfLineL2) : ℝ → ℂ) t)
          = ((V t : ℂ) * ψ₁ t - (g₁ : ℝ → ℂ) t) + ((V t : ℂ) * ψ₂ t - (g₂ : ℝ → ℂ) t)),
      intervalIntegral.integral_add
        ((hV₁ a b ha hb).sub (intervalIntegrable_coe_halfLineL2 g₁ ha hb))
        ((hV₂ a b ha hb).sub (intervalIntegrable_coe_halfLineL2 g₂ ha hb)),
      ← h1'i a b ha hb, ← h2'i a b ha hb]; simp only [Pi.add_apply]; ring⟩
theorem HalfLineDomProp.smul {V : ℝ → ℝ} (c : ℂ) {u g : HalfLineL2} {ψ ψ' : ℝ → ℂ}
    (h : HalfLineDomProp V u g ψ ψ') : HalfLineDomProp V (c • u) (c • g) (c • ψ) (c • ψ') := by
  rcases halfLineDomProp_iff.mp h with ⟨hC, h'C, hu, hi, h'i⟩; rw [halfLineDomProp_iff]
  refine ⟨hC.const_smul c, h'C.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c),
    fun a b ha hb ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul, ← hi a b ha hb]
      ring, fun a b ha hb ↦ by
      rw [intervalIntegral.integral_congr_ae ((ae_eq_on_uIoc_of_ae_eq_halfLine
          (Lp.coeFn_smul c g) ha hb).mono fun t ht hm ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, ht hm]; ring :
          ∀ᵐ t ∂volume, t ∈ uIoc a b → ((V t : ℂ) * (c • ψ) t - ((c • g : HalfLineL2) : ℝ → ℂ) t)
            = c * ((V t : ℂ) * ψ t - (g : ℝ → ℂ) t)),
        intervalIntegral.integral_const_mul, ← h'i a b ha hb]
      simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
private def schrodingerGraphAux (V₁ V₂ : ℝ → ℝ) (P : ℂ → ℂ → ℂ → ℂ → Prop) (hP0 : P 0 0 0 0)
    (hPadd : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂, P a₁ b₁ c₁ d₁ → P a₂ b₂ c₂ d₂ →
      P (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂))
    (hPsmul : ∀ (s : ℂ) a b c d, P a b c d → P (s * a) (s * b) (s * c) (s * d)) :
    Submodule ℂ (TwoEdgeL2 × TwoEdgeL2) where
  carrier := {p | ∃ ψ₁ ψ₁' ψ₂ ψ₂' : ℝ → ℂ,
    HalfLineDomProp V₁ (WithLp.ofLp p.1).1 (WithLp.ofLp p.2).1 ψ₁ ψ₁' ∧
    HalfLineDomProp V₂ (WithLp.ofLp p.1).2 (WithLp.ofLp p.2).2 ψ₂ ψ₂' ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun t ↦ (V₁ t : ℂ) * ψ₁ t) volume a b) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun t ↦ (V₂ t : ℂ) * ψ₂ t) volume a b) ∧
    P (ψ₁ 0) (ψ₁' 0) (ψ₂ 0) (ψ₂' 0)}
  zero_mem' := ⟨0, 0, 0, 0, .zero V₁, .zero V₂, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, hP0⟩
  add_mem' := fun ⟨_, _, _, _, h1, h2, hi1, hi2, hp1⟩ ⟨_, _, _, _, k1, k2, ki1, ki2, hp2⟩ ↦
    ⟨_, _, _, _, h1.add k1 hi1 ki1, h2.add k2 hi2 ki2,
      fun a b ha hb ↦ by simpa [mul_add] using (hi1 a b ha hb).add (ki1 a b ha hb),
      fun a b ha hb ↦ by simpa [mul_add] using (hi2 a b ha hb).add (ki2 a b ha hb),
      hPadd _ _ _ _ _ _ _ _ hp1 hp2⟩
  smul_mem' := fun s _ ⟨_, _, _, _, h1, h2, hi1, hi2, hp⟩ ↦
    ⟨_, _, _, _, h1.smul s, h2.smul s,
      fun a b ha hb ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using (hi1 a b ha hb).const_mul s,
      fun a b ha hb ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using (hi2 a b ha hb).const_mul s,
      hPsmul s _ _ _ _ hp⟩
private lemma schrodingerGraphAux_functional (V₁ V₂ : ℝ → ℝ) (P : ℂ → ℂ → ℂ → ℂ → Prop)
    (h0 hadd hsmul) : ∀ x ∈ schrodingerGraphAux V₁ V₂ P h0 hadd hsmul, x.1 = 0 → x.2 = 0 := by
  rintro ⟨u, g⟩ ⟨_, _, _, _, h1, h2, _, _, _⟩ hu; dsimp only at hu h1 h2; subst hu
  exact WithLp.ofLp_injective 2 (Prod.ext
    ((HalfLineDomProp.zero V₁).unique_of_intervalIntegrable h1 fun _ _ _ _ ↦ by simp).2.2.symm
    ((HalfLineDomProp.zero V₂).unique_of_intervalIntegrable h2 fun _ _ _ _ ↦ by simp).2.2.symm)
private lemma mem_schrodingerGraphAux_iff {V₁ V₂ : ℝ → ℝ} {P : ℂ → ℂ → ℂ → ℂ → Prop} {h0 hadd hsmul}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {p : TwoEdgeL2 × TwoEdgeL2} :
    p ∈ schrodingerGraphAux V₁ V₂ P h0 hadd hsmul ↔ ∃ ψ₁ ψ₁' ψ₂ ψ₂' : ℝ → ℂ,
      HalfLineDomProp V₁ (WithLp.ofLp p.1).1 (WithLp.ofLp p.2).1 ψ₁ ψ₁' ∧
      HalfLineDomProp V₂ (WithLp.ofLp p.1).2 (WithLp.ofLp p.2).2 ψ₂ ψ₂' ∧
      P (ψ₁ 0) (ψ₁' 0) (ψ₂ 0) (ψ₂' 0) :=
  ⟨fun ⟨ψ₁, ψ₁', ψ₂, ψ₂', h1, h2, _, _, hp⟩ ↦ ⟨ψ₁, ψ₁', ψ₂, ψ₂', h1, h2, hp⟩,
   fun ⟨ψ₁, ψ₁', ψ₂, ψ₂', h1, h2, hp⟩ ↦ ⟨ψ₁, ψ₁', ψ₂, ψ₂', h1, h2,
     fun _ _ ha hb ↦ integrableOn_V_mul_continuousOn hV₁ (halfLineDomProp_iff.mp h1).1 ha hb,
     fun _ _ ha hb ↦ integrableOn_V_mul_continuousOn hV₂ (halfLineDomProp_iff.mp h2).1 ha hb, hp⟩⟩

/-- The graph submodule of the decoupled Dirichlet Schrödinger operator `H_V^D` on `TwoEdgeL2`. -/
def schrodingerGraphD (V₁ V₂ : ℝ → ℝ) : Submodule ℂ (TwoEdgeL2 × TwoEdgeL2) :=
  schrodingerGraphAux V₁ V₂ (fun w₁ _ w₂ _ ↦ w₁ = 0 ∧ w₂ = 0) ⟨rfl, rfl⟩
    (fun _ _ _ _ _ _ _ _ h1 h2 ↦ ⟨by simp [h1.1, h2.1], by simp [h1.2, h2.2]⟩)
    (fun _ _ _ _ _ h ↦ ⟨by simp [h.1], by simp [h.2]⟩)
/-- The unbounded decoupled Dirichlet Schrödinger operator `H_V^D` on `TwoEdgeL2`. -/
noncomputable def schrodingerOpD (V₁ V₂ : ℝ → ℝ) : TwoEdgeL2 →ₗ.[ℂ] TwoEdgeL2 :=
  (schrodingerGraphD V₁ V₂).toLinearPMap
theorem schrodingerOpD_def (V₁ V₂ : ℝ → ℝ) :
    schrodingerOpD V₁ V₂ = (schrodingerGraphD V₁ V₂).toLinearPMap := by rw [schrodingerOpD]
theorem schrodingerOpD_graph (V₁ V₂ : ℝ → ℝ) :
    (schrodingerOpD V₁ V₂).graph = schrodingerGraphD V₁ V₂ :=
  schrodingerOpD_def V₁ V₂ ▸
    Submodule.toLinearPMap_graph_eq _ (schrodingerGraphAux_functional _ _ _ _ _ _)
theorem mem_schrodingerOpD_graph_iff {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁)
    (hV₂ : IsL1Potential V₂) {p : TwoEdgeL2 × TwoEdgeL2} :
    p ∈ (schrodingerOpD V₁ V₂).graph ↔ ∃ ψ₁ ψ₁' ψ₂ ψ₂' : ℝ → ℂ,
      HalfLineDomProp V₁ (WithLp.ofLp p.1).1 (WithLp.ofLp p.2).1 ψ₁ ψ₁' ∧
      HalfLineDomProp V₂ (WithLp.ofLp p.1).2 (WithLp.ofLp p.2).2 ψ₂ ψ₂' ∧
      ψ₁ 0 = 0 ∧ ψ₂ 0 = 0 := by
  rw [schrodingerOpD_graph, schrodingerGraphD, mem_schrodingerGraphAux_iff hV₁ hV₂]
/-- The graph submodule of the point-interaction Schrödinger operator `H_V^{\mathcal{A}}`. -/
def schrodingerGraphA (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) : Submodule ℂ (TwoEdgeL2 × TwoEdgeL2) :=
  schrodingerGraphAux V₁ V₂ (PointInteractionBC ϕ a b c d) (by simp [pointInteractionBC_iff])
    (fun _ _ _ _ _ _ _ _ h1 h2 ↦ by
      rw [pointInteractionBC_iff] at h1 h2 ⊢
      exact ⟨by linear_combination h1.1 + h2.1, by linear_combination h1.2 + h2.2⟩)
    (fun s _ _ _ _ h ↦ by
      rw [pointInteractionBC_iff] at h ⊢
      exact ⟨by linear_combination s * h.1, by linear_combination s * h.2⟩)
/-- The unbounded Schrödinger operator `H_V^{\mathcal{A}}` with generalized point interaction. -/
noncomputable def schrodingerOpA (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) : TwoEdgeL2 →ₗ.[ℂ] TwoEdgeL2 :=
  (schrodingerGraphA ϕ a b c d V₁ V₂).toLinearPMap
theorem schrodingerOpA_def (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) :
    schrodingerOpA ϕ a b c d V₁ V₂ = (schrodingerGraphA ϕ a b c d V₁ V₂).toLinearPMap := by
  rw [schrodingerOpA]
theorem schrodingerOpA_graph (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) :
    (schrodingerOpA ϕ a b c d V₁ V₂).graph = schrodingerGraphA ϕ a b c d V₁ V₂ :=
  schrodingerOpA_def ϕ a b c d V₁ V₂ ▸
    Submodule.toLinearPMap_graph_eq _ (schrodingerGraphAux_functional _ _ _ _ _ _)
theorem mem_schrodingerOpA_graph_iff {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} (hV₁ : IsL1Potential V₁)
    (hV₂ : IsL1Potential V₂) {p : TwoEdgeL2 × TwoEdgeL2} :
    p ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph ↔ ∃ ψ₁ ψ₁' ψ₂ ψ₂' : ℝ → ℂ,
      HalfLineDomProp V₁ (WithLp.ofLp p.1).1 (WithLp.ofLp p.2).1 ψ₁ ψ₁' ∧
      HalfLineDomProp V₂ (WithLp.ofLp p.1).2 (WithLp.ofLp p.2).2 ψ₂ ψ₂' ∧
      PointInteractionBC ϕ a b c d (ψ₁ 0) (ψ₁' 0) (ψ₂ 0) (ψ₂' 0) := by
  rw [schrodingerOpA_graph, schrodingerGraphA, mem_schrodingerGraphAux_iff hV₁ hV₂]
/-- The free (`V = 0`) Schrödinger operator `H_0^{\mathcal{A}}`. -/
noncomputable def freeSchrodingerOpA (ϕ a b c d : ℝ) : TwoEdgeL2 →ₗ.[ℂ] TwoEdgeL2 :=
  schrodingerOpA ϕ a b c d 0 0
theorem freeSchrodingerOpA_def (ϕ a b c d : ℝ) :
    freeSchrodingerOpA ϕ a b c d = schrodingerOpA ϕ a b c d 0 0 := by rw [freeSchrodingerOpA]
/-- The free (`V = 0`) decoupled Dirichlet Schrödinger operator `H_0^D`. -/
noncomputable def freeSchrodingerOpD : TwoEdgeL2 →ₗ.[ℂ] TwoEdgeL2 := schrodingerOpD 0 0
theorem freeSchrodingerOpD_def : freeSchrodingerOpD = schrodingerOpD 0 0 := by
  rw [freeSchrodingerOpD]
/-- The decoupled Dirichlet resolvent `R_V^D(z) = (H_V^D - z)^{-1}`. -/
noncomputable def resolventD (V₁ V₂ : ℝ → ℝ) (z : ℂ) : TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  -(schrodingerOpD V₁ V₂).resolvent z
theorem resolventD_def (V₁ V₂ : ℝ → ℝ) (z : ℂ) :
    resolventD V₁ V₂ z = -(schrodingerOpD V₁ V₂).resolvent z := by rw [resolventD]
/-- The point-interaction resolvent `R_V^{\mathcal{A}}(z) = (H_V^{\mathcal{A}} - z)^{-1}`. -/
noncomputable def resolventA (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (z : ℂ) :
    TwoEdgeL2 →L[ℂ] TwoEdgeL2 := -(schrodingerOpA ϕ a b c d V₁ V₂).resolvent z
theorem resolventA_def (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (z : ℂ) :
    resolventA ϕ a b c d V₁ V₂ z = -(schrodingerOpA ϕ a b c d V₁ V₂).resolvent z := by
  rw [resolventA]
/-- The free (`V = 0`) point-interaction resolvent `R_0^{\mathcal{A}}(z)`. -/
noncomputable def freeResolventA (ϕ a b c d : ℝ) (z : ℂ) : TwoEdgeL2 →L[ℂ] TwoEdgeL2 :=
  resolventA ϕ a b c d 0 0 z
theorem freeResolventA_def (ϕ a b c d : ℝ) (z : ℂ) :
    freeResolventA ϕ a b c d z = resolventA ϕ a b c d 0 0 z := by rw [freeResolventA]
/-- The free (`V = 0`) decoupled Dirichlet resolvent `R_0^D(z)`. -/
noncomputable def freeResolventD (z : ℂ) : TwoEdgeL2 →L[ℂ] TwoEdgeL2 := resolventD 0 0 z
theorem freeResolventD_def (z : ℂ) : freeResolventD z = resolventD 0 0 z := by rw [freeResolventD]

/-! ### Section 2: Carathéodory IBP, Eigenvalue Characterization, and Simplicity -/
theorem sub_eq_integral_of_le_symm {f g : ℝ → ℂ}
    (hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → f y - f x = ∫ t in x..y, g t) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : f b - f a = ∫ t in a..b, g t :=
  (le_total a b).elim (hle ha) fun hba ↦ by rw [intervalIntegral.integral_symm, ← hle hb hba]; ring
private lemma caratheodory_ibp {a b : ℝ} (hab : a ≤ b) {u u' v' g : ℝ → ℂ}
    (huC : ContinuousOn u (Icc a b)) (hv'C : ContinuousOn v' (Icc a b))
    (hu'_int : IntegrableOn u' (Ioc a b) volume) (hg_int : IntegrableOn g (Ioc a b) volume)
    (hu_eq : ∀ y ∈ Icc a b, u y - u a = ∫ t in a..y, u' t)
    (hv'_eq : ∀ y ∈ Icc a b, v' y - v' a = ∫ s in a..y, g s) :
    u b * v' b - u a * v' a = ∫ t in a..b, (u' t * v' t + u t * g t) := by
  have hu'_v' := integrableOn_mul_cont hu'_int hv'C; have hu_g := integrableOn_cont_mul huC hg_int
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun t s : ℝ ↦ if s ≤ t then u' t * g s else 0)
    (μ := volume.restrict (Ioc a b)) (ν := volume.restrict (Ioc a b)) <|
    (hu'_int.norm.mul_prod hg_int.norm).mono'
      (((hu'_int.aestronglyMeasurable.comp_fst.mul hg_int.aestronglyMeasurable.comp_snd).indicator
        (measurableSet_le measurable_snd measurable_fst)).congr (ae_of_all _ fun p ↦ by
          by_cases h : p.2 ≤ p.1 <;> simp [Function.uncurry, Set.indicator, h]))
      (ae_of_all _ fun p ↦ by by_cases h : p.2 ≤ p.1 <;> simp [Function.uncurry, h, mul_nonneg])
  have hub : ∫ t in Ioc a b, u' t = u b - u a := by
    rw [← intervalIntegral.integral_of_le hab, ← hu_eq b ⟨hab, le_rfl⟩]
  have hvb : ∫ s in Ioc a b, g s = v' b - v' a := by
    rw [← intervalIntegral.integral_of_le hab, ← hv'_eq b ⟨hab, le_rfl⟩]
  have hL : (∫ t in Ioc a b, ∫ s in Ioc a b, if s ≤ t then u' t * g s else 0) =
      (∫ t in Ioc a b, u' t * v' t) - (u b - u a) * v' a := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ u' t * v' t - u' t * v' a) fun t ht ↦
      by
        rw [show (∫ s in Ioc a b, if s ≤ t then u' t * g s else 0) = u' t * ∫ s in Ioc a t, g s by
          rw [← integral_const_mul, show Ioc a t = Ioc a b ∩ Iic t from Set.ext fun _ ↦
              ⟨fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩,
            ← setIntegral_indicator measurableSet_Iic]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
            by_cases h : s ≤ t <;> simp [h],
          ← intervalIntegral.integral_of_le ht.1.le, ← hv'_eq t (Ioc_subset_Icc_self ht)]; ring,
      integral_sub hu'_v' (hu'_int.mul_const (v' a)), integral_mul_const, hub]
  have hR : (∫ s in Ioc a b, ∫ t in Ioc a b, if s ≤ t then u' t * g s else 0) =
      u b * (v' b - v' a) - ∫ s in Ioc a b, u s * g s := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s ↦ u b * g s - u s * g s) fun s hs ↦ by
      have hsum : (∫ t in Ioc a b, u' t) = (∫ t in Ioc a s, u' t) + ∫ t in Ioc s b, u' t := by
        rw [← Ioc_union_Ioc_eq_Ioc hs.1.le hs.2, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc a s) (h2 : _ ∈ Ioc s b) ↦ not_lt_of_ge h1.2 h2.1)
          measurableSet_Ioc (hu'_int.mono_set (Ioc_subset_Ioc_right hs.2))
          (hu'_int.mono_set (Ioc_subset_Ioc_left hs.1.le))]
      rw [hub, ← intervalIntegral.integral_of_le hs.1.le,
        ← hu_eq s (Ioc_subset_Icc_self hs)] at hsum
      rw [show (∫ t in Ioc a b, if s ≤ t then u' t * g s else 0) = (∫ t in Ioc s b, u' t) * g s by
        rw [← integral_mul_const, show Ioc s b = Ioc a b ∩ Ioi s from Set.ext fun _ ↦
            ⟨fun h ↦ ⟨⟨lt_trans hs.1 h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩,
          ← setIntegral_indicator measurableSet_Ioi]
        exact setIntegral_congr_ae measurableSet_Ioc ((show ∀ᵐ t ∂volume, t ≠ s by
          simp [ae_iff]).mono fun t htne _ ↦ by
          by_cases hst : s < t
          · simp [hst, hst.le]
          · simp [hst, show ¬s ≤ t from fun hle ↦ hst (lt_of_le_of_ne hle htne.symm)]),
        show ∫ t in Ioc s b, u' t = u b - u s by linear_combination -hsum]; ring,
      integral_sub (hg_int.const_mul (u b)) hu_g, integral_const_mul, hvb]
  rw [hL, hR] at hswap
  rw [intervalIntegral.integral_of_le hab, integral_add hu'_v' hu_g]; linear_combination -hswap
theorem caratheodory_ibp_pair {a b : ℝ} (hab : a ≤ b) {u u' v v' A gA B gB : ℝ → ℂ}
    (huC : ContinuousOn u (Icc a b)) (hvC : ContinuousOn v (Icc a b))
    (hAC : ContinuousOn A (Icc a b)) (hBC : ContinuousOn B (Icc a b))
    (hu'I : IntegrableOn u' (Ioc a b) volume) (hv'I : IntegrableOn v' (Ioc a b) volume)
    (hgAI : IntegrableOn gA (Ioc a b) volume) (hgBI : IntegrableOn gB (Ioc a b) volume)
    (hu : ∀ y ∈ Icc a b, u y - u a = ∫ t in a..y, u' t)
    (hv : ∀ y ∈ Icc a b, v y - v a = ∫ t in a..y, v' t)
    (hA : ∀ y ∈ Icc a b, A y - A a = ∫ t in a..y, gA t)
    (hB : ∀ y ∈ Icc a b, B y - B a = ∫ t in a..y, gB t) :
    (u b * A b + v b * B b) - (u a * A a + v a * B a) =
      ∫ t in a..b, ((u' t * A t + u t * gA t) + (v' t * B t + v t * gB t)) := by
  rw [show (u b * A b + v b * B b) - (u a * A a + v a * B a) =
      (u b * A b - u a * A a) + (v b * B b - v a * B a) by ring,
    caratheodory_ibp hab huC hAC hu'I hgAI hu hA, caratheodory_ibp hab hvC hBC hv'I hgBI hv hB]
  exact (intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((integrableOn_mul_cont hu'I hAC).add (integrableOn_cont_mul huC hgAI)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((integrableOn_mul_cont hv'I hBC).add (integrableOn_cont_mul hvC hgBI)))).symm
private lemma sub_eq_integral_of_hasDerivWithinAt {f f' : ℝ → ℂ}
    (hfC : ContinuousOn f (Ici 0)) (hf'C : ContinuousOn f' (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f b - f a = ∫ t in a..b, f' t :=
  sub_eq_integral_of_le_symm (fun {x y} hx hxy ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (hfC.mono fun _ ht ↦ le_trans hx ht.1) (fun t ht ↦ hd t (lt_of_le_of_lt hx ht.1))
      ((hf'C.mono fun _ (ht : _ ∈ Icc x y) ↦ le_trans hx ht.1).intervalIntegrable_of_Icc hxy)).symm)
    ha hb
/-- Carathéodory solution of the half-line Schrödinger ODE `-φ'' + V φ = z φ` on `[0, \infty)`. -/
structure CaratheodorySol (V : ℝ → ℝ) (z : ℂ) (φ φ' : ℝ → ℂ) : Prop where
  cont : ContinuousOn φ (Ici 0)
  contDeriv : ContinuousOn φ' (Ici 0)
  eq_int : ∀ a b, 0 ≤ a → 0 ≤ b → φ b - φ a = ∫ t in a..b, φ' t
  deriv_eq_int : ∀ a b, 0 ≤ a → 0 ≤ b → φ' b - φ' a = ∫ t in a..b, ((V t : ℂ) - z) * φ t
theorem caratheodorySol_halfLineJost {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) : CaratheodorySol V (ζ ^ 2) (halfLineJost V ζ) (halfLineJostDeriv V ζ) :=
  ⟨continuousOn_halfLineJost hV hζ, continuousOn_halfLineJostDeriv hV hζ,
   fun _ _ ha hb ↦ sub_eq_integral_of_hasDerivWithinAt (continuousOn_halfLineJost hV hζ)
     (continuousOn_halfLineJostDeriv hV hζ) (fun _ hx ↦ hasDerivAt_halfLineJost hV hζ hx) ha hb,
   fun _ _ ha hb ↦ halfLineJostDeriv_sub_eq_integral hV hζ ha hb⟩
theorem caratheodorySol_halfLineReg {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) : CaratheodorySol V (ζ ^ 2) (halfLineReg V ζ) (halfLineRegDeriv V ζ) :=
  ⟨continuousOn_halfLineReg hV hζ, continuousOn_halfLineRegDeriv hV hζ,
   fun _ _ ha hb ↦ sub_eq_integral_of_hasDerivWithinAt (continuousOn_halfLineReg hV hζ)
     (continuousOn_halfLineRegDeriv hV hζ)
     (fun _ hx ↦ (hasDerivWithinAt_halfLineReg hV hζ hx.le).hasDerivAt (Ici_mem_nhds hx)) ha hb,
   fun _ _ ha hb ↦ halfLineRegDeriv_sub_eq_integral hV hζ ha hb⟩
theorem integrableOn_V_sub_const_mul {V : ℝ → ℝ} (hV : IsL1Potential V) {w : ℝ → ℂ} (c : ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hw : ContinuousOn w (Ici 0)) :
    IntegrableOn (fun t : ℝ ↦ ((V t : ℂ) - c) * w t) (Ioc a b) volume :=
  (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (integrableOn_V_mul_continuousOn hV hw ha (le_trans ha hab))).sub
    (((hw.mono fun _ (ht : _ ∈ Icc a b) ↦ le_trans ha ht.1).const_mul c).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioc
private lemma wronskian_caratheodory_sub {V : ℝ → ℝ} (hV : IsL1Potential V) {z₁ z₂ : ℂ}
    {u u' v v' : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : CaratheodorySol V z₁ u u') (hv : CaratheodorySol V z₂ v v') :
    wronskian u u' v v' b - wronskian u u' v v' a = (z₁ - z₂) * ∫ t in a..b, u t * v t := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ ht ↦ le_trans ha ht.1
  have hpair := caratheodory_ibp_pair hab (hu.cont.mono hsub) (hv.cont.mono hsub)
    (hv.contDeriv.mono hsub) (hu.contDeriv.mono hsub).neg
    ((hu.contDeriv.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hv.contDeriv.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (integrableOn_V_sub_const_mul hV z₂ ha hab hv.cont)
    (integrableOn_V_sub_const_mul hV z₁ ha hab hu.cont).neg
    (fun y hy ↦ hu.eq_int a y ha (hsub hy)) (fun y hy ↦ hv.eq_int a y ha (hsub hy))
    (fun y hy ↦ hv.deriv_eq_int a y ha (hsub hy)) (fun y hy ↦ by
      simp only [Pi.neg_apply, intervalIntegral.integral_neg]
      rw [← hu.deriv_eq_int a y ha (hsub hy)]; ring)
  rw [wronskian_apply, wronskian_apply,
    show (u b * v' b - u' b * v b) - (u a * v' a - u' a * v a) =
      (u b * v' b + v b * (-u') b) - (u a * v' a + v a * (-u') a) by simp [Pi.neg_apply]; ring,
    hpair, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.neg_apply]; ring
theorem wronskian_caratheodory_const {V : ℝ → ℝ} (hV : IsL1Potential V) {z : ℂ}
    {u u' v v' : ℝ → ℂ} (hu : CaratheodorySol V z u u') (hv : CaratheodorySol V z v v')
    {x : ℝ} (hx : 0 ≤ x) : wronskian u u' v v' x = wronskian u u' v v' 0 := by
  simpa [sub_eq_zero] using wronskian_caratheodory_sub hV le_rfl hx hu hv
/-- Right-shifted potential `t ↦ V (t - 1)` on `(1, \infty)` and `0` on `(-\infty, 1]`. -/
noncomputable def shiftedPot (V : ℝ → ℝ) (t : ℝ) : ℝ := if 1 < t then V (t - 1) else 0
theorem isL1Potential_shiftedPot {V : ℝ → ℝ} (hV : IsL1Potential V) :
    IsL1Potential (shiftedPot V) := by
  rw [isL1Potential_iff]
  have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr
    (isL1Potential_iff.mp hV)).comp_sub_right 1
  rw [show (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator V (t - 1)) = shiftedPot V from
    funext fun t ↦ by simp [shiftedPot, Set.indicator, sub_pos]] at h1; exact h1.integrableOn
theorem sin_div_ne_zero_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) : Complex.sin ζ / ζ ≠ 0 := by
  refine div_ne_zero (fun h0 ↦ ?_) (fun h ↦ by simp [h] at hζ); rw [Complex.sin] at h0
  have h2 : ‖exp (-ζ * I)‖ = ‖exp (ζ * I)‖ := congrArg norm (sub_eq_zero.mp
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right two_ne_zero)).resolve_right I_ne_zero))
  simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, sub_neg_eq_add, zero_add] at h2
  linarith [Real.exp_injective h2]
theorem halfLineShiftReg_caratheodory {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) :
    CaratheodorySol V (ζ ^ 2) (fun x ↦ halfLineReg (shiftedPot V) ζ (x + 1))
      (fun x ↦ halfLineRegDeriv (shiftedPot V) ζ (x + 1)) ∧
    halfLineReg (shiftedPot V) ζ 1 = Complex.sin ζ / ζ := by
  have hs := caratheodorySol_halfLineReg (isL1Potential_shiftedPot hV) hζ
  refine ⟨⟨hs.cont.comp (continuous_id.add continuous_const).continuousOn
      fun _ hx ↦ add_nonneg hx zero_le_one,
    hs.contDeriv.comp (continuous_id.add continuous_const).continuousOn
      fun _ hx ↦ add_nonneg hx zero_le_one,
    fun a b ha hb ↦ by
      rw [intervalIntegral.integral_comp_add_right (f := halfLineRegDeriv (shiftedPot V) ζ) 1]
      exact hs.eq_int (a + 1) (b + 1) (by linarith) (by linarith),
    fun a b ha hb ↦ by
      rw [hs.deriv_eq_int (a + 1) (b + 1) (by linarith) (by linarith),
        ← intervalIntegral.integral_comp_add_right
          (f := fun t ↦ ((shiftedPot V t : ℂ) - ζ ^ 2) * halfLineReg (shiftedPot V) ζ t) 1]
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
        simp [shiftedPot, lt_add_of_pos_left 1 (lt_of_le_of_lt (le_min ha hb) ht.1)])⟩, ?_⟩
  rw [halfLineReg_def, tsum_eq_single 0 fun n hn ↦ ?_, regTerm_zero, freeRegular_def]; · simp
  rcases n with _ | k; · exact absurd rfl hn
  rw [regTerm_succ]; exact (intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht; simp [shiftedPot, not_lt.mpr ht.2]).trans
    intervalIntegral.integral_zero
private lemma caratheodory_eq_smul_of_zero {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) {u u' v v' : ℝ → ℂ} {c : ℂ} (hu : CaratheodorySol V (ζ ^ 2) u u')
    (hv : CaratheodorySol V (ζ ^ 2) v v') (h0 : u 0 = c * v 0) (h'0 : u' 0 = c * v' 0) :
    ∀ x : ℝ, 0 ≤ x → u x = c * v x ∧ u' x = c * v' x := by
  set φ₁ := halfLineReg V ζ; set φ₁' := halfLineRegDeriv V ζ
  set φ₂ := fun x ↦ halfLineReg (shiftedPot V) ζ (x + 1)
  set φ₂' := fun x ↦ halfLineRegDeriv (shiftedPot V) ζ (x + 1)
  have h1 := caratheodorySol_halfLineReg hV hζ
  rcases halfLineShiftReg_caratheodory hV hζ with ⟨h2, h20⟩; intro x hx
  have hW12 : wronskian φ₁ φ₁' φ₂ φ₂' x ≠ 0 := by
    rw [wronskian_caratheodory_const hV h1 h2 hx, wronskian_apply, halfLineReg_zero,
      halfLineRegDeriv_zero, zero_add, h20, zero_mul, one_mul, zero_sub]
    exact neg_ne_zero.mpr (sin_div_ne_zero_of_im_pos hζ)
  have hA : wronskian u u' φ₂ φ₂' x = c * wronskian v v' φ₂ φ₂' x := by
    rw [wronskian_caratheodory_const hV hu h2 hx, wronskian_caratheodory_const hV hv h2 hx,
      wronskian_apply, wronskian_apply, h0, h'0]; ring
  have hB : wronskian φ₁ φ₁' u u' x = c * wronskian φ₁ φ₁' v v' x := by
    rw [wronskian_caratheodory_const hV h1 hu hx, wronskian_caratheodory_const hV h1 hv hx,
      wronskian_apply, wronskian_apply, h0, h'0]; ring
  simp only [wronskian_apply] at hW12 hA hB
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination φ₁ x * hA + φ₂ x * hB :
      (φ₁ x * φ₂' x - φ₁' x * φ₂ x) * (u x - c * v x) = 0)).resolve_left hW12),
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination φ₁' x * hA + φ₂' x * hB :
      (φ₁ x * φ₂' x - φ₁' x * φ₂ x) * (u' x - c * v' x) = 0)).resolve_left hW12)⟩
theorem halfLineJost_and_deriv_zero_ne_zero {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) : halfLineJost V ζ 0 ≠ 0 ∨ halfLineJostDeriv V ζ 0 ≠ 0 := by
  by_contra h; push Not at h
  have hall := caratheodory_eq_smul_of_zero (v := 0) (v' := 0) (c := 0) hV hζ
    (caratheodorySol_halfLineJost hV hζ)
    ⟨continuousOn_const, continuousOn_const, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
    (by simp [h.1]) (by simp [h.2])
  exact one_ne_zero (tendsto_nhds_unique (tendsto_halfLineJost_mul_exp_atTop hV hζ)
    (tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ by
      simp [(hall x hx).1])))
private lemma halfLineJost_toLp_ne_zero {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    (memLp_halfLineJost hV hζ).toLp (halfLineJost V ζ) ≠ 0 := fun h0 ↦ by
  have hae : halfLineJost V ζ =ᵐ[halfLineMeasure] (fun _ : ℝ ↦ (0 : ℂ)) :=
    (memLp_halfLineJost hV hζ).coeFn_toLp.symm.trans (by rw [h0]; exact Lp.coeFn_zero _ _ _)
  have hall := continuousOn_eq_of_ae_eq_Ioi (continuousOn_halfLineJost hV hζ) continuousOn_const hae
  exact one_ne_zero (tendsto_nhds_unique (tendsto_halfLineJost_mul_exp_atTop hV hζ)
    (tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ by
      simp [hall x hx])))
theorem halfLineJost_domProp {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V) (hζ : 0 < ζ.im) :
    let u := (memLp_halfLineJost hV hζ).toLp (halfLineJost V ζ)
    HalfLineDomProp V u (ζ ^ 2 • u) (halfLineJost V ζ) (halfLineJostDeriv V ζ) := by
  dsimp only; set u := (memLp_halfLineJost hV hζ).toLp (halfLineJost V ζ)
  have hu := (memLp_halfLineJost hV hζ).coeFn_toLp; rw [halfLineDomProp_iff]
  refine ⟨continuousOn_halfLineJost hV hζ, continuousOn_halfLineJostDeriv hV hζ, hu,
    (caratheodorySol_halfLineJost hV hζ).eq_int, fun a b ha hb ↦
      (halfLineJostDeriv_sub_eq_integral hV hζ ha hb).trans (intervalIntegral.integral_congr_ae
        ((ae_eq_on_uIoc_of_ae_eq_halfLine ((Lp.coeFn_smul (ζ ^ 2) u).trans
          (hu.const_smul (ζ ^ 2))) ha hb).mono fun _ ht hm ↦ by
            rw [ht hm]; simp only [Pi.smul_apply, smul_eq_mul]; ring))⟩

/-- **Key Kernel Characterization**: Every `L^2([0, \infty))` Carathéodory solution of
`-\psi'' + V \psi = \zeta^2 \psi` with `\mathrm{Im}\,\zeta > 0` is a scalar multiple of the
half-line Jost solution `halfLineJost V ζ`. -/
theorem eq_smul_halfLineJost_of_mem_ker {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) {u : HalfLineL2} {ψ ψ' : ℝ → ℂ} (hdom : HalfLineDomProp V u (ζ ^ 2 • u) ψ ψ') :
    ∃ c : ℂ, ∀ x : ℝ, 0 ≤ x →
      ψ x = c * halfLineJost V ζ x ∧ ψ' x = c * halfLineJostDeriv V ζ x := by
  rcases halfLineDomProp_iff.mp hdom with ⟨hψC, hψ'C, huψ, hψ_int, hψ'_int⟩
  have hψ_sol : CaratheodorySol V (ζ ^ 2) ψ ψ' := ⟨hψC, hψ'C, hψ_int, fun a b ha hb ↦
    (hψ'_int a b ha hb).trans (intervalIntegral.integral_congr_ae ((ae_eq_on_uIoc_of_ae_eq_halfLine
      ((Lp.coeFn_smul (ζ ^ 2) u).trans (huψ.const_smul (ζ ^ 2))) ha hb).mono fun _ ht hm ↦ by
        rw [ht hm]; simp only [Pi.smul_apply, smul_eq_mul]; ring))⟩
  set θ := halfLineJost V ζ; set θ' := halfLineJostDeriv V ζ; set W := wronskian θ θ' ψ ψ' 0
  have hW_zero : W = 0 := by
    by_contra hW_ne; set m : ℝ → ℂ := fun x ↦ θ x * exp (-I * ζ * (x : ℂ))
    have hm_inv : Tendsto (fun x ↦ (m x ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa only [m, one_pow, inv_one] using
        ((tendsto_halfLineJost_mul_exp_atTop hV hζ).pow 2).inv₀ (by norm_num)
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      (((tendsto_iff_norm_sub_tendsto_zero.mp hm_inv).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_ge_atTop (0 : ℝ)))
    have hX₁0 : 0 ≤ X₁ := (hX₁ X₁ le_rfl).2
    have hm_ne : ∀ x, X₁ ≤ x → m x ≠ 0 := fun x hx h0 ↦ by
      have h := (hX₁ x hx).1; rw [h0, zero_pow two_ne_zero, inv_zero, zero_sub, norm_neg,
        norm_one] at h; linarith
    have hθ_ne : ∀ x, X₁ ≤ x → θ x ≠ 0 := fun x hx h0 ↦ hm_ne x hx (by simp [m, h0])
    have hm2_eq : ∀ t : ℝ, m t ^ 2 = θ t ^ 2 * exp (-(2 * I * ζ * (t : ℂ))) := fun t ↦ by
      simp only [m, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    set q : ℝ → ℂ := fun t ↦ exp (2 * I * ζ * (t : ℂ)) * (ψ t / θ t)
    have hs0 : Ici X₁ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hX₁0
    have hqC : ContinuousOn q (Ici X₁) :=
      (by fun_prop : Continuous fun t : ℝ ↦ exp (2 * I * ζ * (t : ℂ))).continuousOn.mul
        ((hψC.mono hs0).div ((continuousOn_halfLineJost hV hζ).mono hs0) hθ_ne)
    have hmC : ContinuousOn (fun t ↦ (m t ^ 2)⁻¹) (Ici X₁) :=
      ((((continuousOn_halfLineJost hV hζ).mono hs0).mul
        (by fun_prop : Continuous fun t : ℝ ↦ exp (-I * ζ * (t : ℂ))).continuousOn).pow 2).inv₀
        fun t ht ↦ pow_ne_zero 2 (hm_ne t ht)
    have hq_int : IntegrableOn q (Ioi X₁) volume := by
      have hθψ : IntegrableOn (fun t ↦ θ t * ψ t) (Ioi 0) volume :=
        (memLp_halfLineJost hV hζ).integrable_mul ((Lp.memLp u).ae_eq huψ)
      refine ((hθψ.mono_set (Ioi_subset_Ioi hX₁0)).norm.const_mul (3 / 2)).mono'
        ((hqC.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [show q t = (θ t * ψ t) * (m t ^ 2)⁻¹ by
            rw [hm2_eq t, mul_inv, Complex.exp_neg, inv_inv]; dsimp only [q]
            field_simp [hθ_ne t ht.le], norm_mul, mul_comm (3 / 2)]
          exact mul_le_mul_of_nonneg_left (by
            linarith [(hX₁ t ht.le).1, norm_le_insert' ((m t ^ 2)⁻¹) (1 : ℂ), norm_one (α := ℂ)])
            (norm_nonneg _))
    set M := ∫ t in Ioi X₁, ‖q t‖
    have hq_lb : ∀ R ≥ X₁, ‖W‖ * ((R - X₁) / 2) ≤ ‖q R‖ + ‖q X₁‖ + ‖2 * I * ζ‖ * M := fun R hR ↦ by
      have hsub : Icc X₁ R ⊆ Ici X₁ := fun _ ht ↦ ht.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f' := fun t ↦ 2 * I * ζ * q t + W * (m t ^ 2)⁻¹) hR (hqC.mono hsub) (fun t ht ↦ by
          have ht0 : 0 < t := lt_of_le_of_lt hX₁0 ht.1
          have he : HasDerivAt (fun s : ℝ ↦ exp (2 * I * ζ * (s : ℂ)))
              (2 * I * ζ * exp (2 * I * ζ * (t : ℂ))) t :=
            ((Complex.hasDerivAt_exp _).comp t
              ((Complex.ofRealCLM.hasDerivAt).const_mul (2 * I * ζ))).congr_deriv
                (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring)
          refine (he.mul (((hdom.hasDerivWithinAt ht0.le).hasDerivAt (Ici_mem_nhds ht0)).div
            (hasDerivAt_halfLineJost hV hζ ht0) (hθ_ne t ht.1.le))).congr_deriv ?_
          have hW := wronskian_caratheodory_const hV
            (caratheodorySol_halfLineJost hV hζ) hψ_sol ht0.le
          rw [wronskian_apply] at hW; rw [Pi.div_apply, hm2_eq t, mul_inv, Complex.exp_neg, inv_inv]
          dsimp only [q, θ]; linear_combination exp (2 * I * ζ * (t : ℂ)) * (θ t ^ 2)⁻¹ * hW)
        ((((hqC.mono hsub).const_mul _).add ((hmC.mono hsub).const_mul W)).intervalIntegrable_of_Icc
          hR)
      rw [intervalIntegral.integral_add (((hqC.mono hsub).const_mul _).intervalIntegrable_of_Icc hR)
        (((hmC.mono hsub).const_mul _).intervalIntegrable_of_Icc hR),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
      have hm_lb : (R - X₁) / 2 ≤ ‖∫ t in X₁..R, (m t ^ 2)⁻¹‖ := by
        have herr := intervalIntegral.norm_integral_le_of_norm_le_const (a := X₁) (b := R)
          (C := 1 / 2) (f := fun t ↦ (m t ^ 2)⁻¹ - 1) fun t ht ↦ (hX₁ t (uIoc_of_le hR ▸ ht).1.le).1
        rw [abs_of_nonneg (sub_nonneg.mpr hR), intervalIntegral.integral_sub
          ((hmC.mono hsub).intervalIntegrable_of_Icc hR) intervalIntegrable_const,
          intervalIntegral.integral_const, Complex.real_smul, mul_one] at herr
        have htri := norm_sub_norm_le ((R - X₁ : ℝ) : ℂ) (∫ t in X₁..R, (m t ^ 2)⁻¹)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hR),
          norm_sub_rev] at htri; linarith
      have hq_ub : ‖∫ t in X₁..R, q t‖ ≤ M := by
        rw [intervalIntegral.integral_of_le hR]
        exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hq_int.norm
          (ae_of_all _ fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall Ioc_subset_Ioi_self))
      have htri : ‖W‖ * ‖∫ t in X₁..R, (m t ^ 2)⁻¹‖ ≤
          ‖q R‖ + ‖q X₁‖ + ‖2 * I * ζ‖ * ‖∫ t in X₁..R, q t‖ := by
        rw [← norm_mul, show W * ∫ t in X₁..R, (m t ^ 2)⁻¹ =
          (q R - q X₁) - (2 * I * ζ) * ∫ t in X₁..R, q t by linear_combination hftc]
        exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (by rw [norm_mul]))).trans_eq
          (by ring)
      nlinarith [norm_nonneg W, norm_nonneg (2 * I * ζ)]
    have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
    set X₂ := X₁ + 2 * (1 + ‖q X₁‖ + ‖2 * I * ζ‖ * M) / ‖W‖
    have hX₁2 : X₁ ≤ X₂ := le_add_of_nonneg_right (by positivity)
    simpa [Real.volume_Ioi] using (integrableOn_const_iff (C := (1 : ℝ))).mp
      ((hq_int.mono_set (Ioi_subset_Ioi hX₁2)).norm.mono' aestronglyMeasurable_const
        (ae_restrict_of_forall_mem measurableSet_Ioi fun R hR ↦ by
          rw [Real.norm_of_nonneg zero_le_one]
          have h3 := mul_le_mul_of_nonneg_left (show 2 * (1 + ‖q X₁‖ + ‖2 * I * ζ‖ * M) / ‖W‖ ≤
            R - X₁ by linarith [hR.le]) hW_pos.le
          rw [mul_div_cancel₀ _ hW_pos.ne'] at h3; linarith [hq_lb R (le_trans hX₁2 hR.le)]))
  have hW0 : θ 0 * ψ' 0 - θ' 0 * ψ 0 = 0 := by simpa [W, wronskian_apply] using hW_zero
  obtain ⟨c, h0, h'0⟩ : ∃ c : ℂ, ψ 0 = c * θ 0 ∧ ψ' 0 = c * θ' 0 :=
    (halfLineJost_and_deriv_zero_ne_zero hV hζ).elim
      (fun hw : θ 0 ≠ 0 ↦ ⟨ψ 0 / θ 0, (div_mul_cancel₀ _ hw).symm,
        mul_left_cancel₀ hw (by field_simp [hw]; linear_combination hW0)⟩)
      (fun hw' : θ' 0 ≠ 0 ↦ ⟨ψ' 0 / θ' 0, mul_left_cancel₀ hw'
        (by field_simp [hw']; linear_combination -hW0), (div_mul_cancel₀ _ hw').symm⟩)
  exact ⟨c, caratheodory_eq_smul_of_zero hV hζ hψ_sol (caratheodorySol_halfLineJost hV hζ) h0 h'0⟩
theorem eq_smul_jostToLp_of_mem_ker {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) {u : HalfLineL2} {ψ ψ' : ℝ → ℂ} (hdom : HalfLineDomProp V u (ζ ^ 2 • u) ψ ψ') :
    ∃ c : ℂ, u = c • (memLp_halfLineJost hV hζ).toLp (halfLineJost V ζ) ∧
      ψ 0 = c * halfLineJost V ζ 0 ∧ ψ' 0 = c * halfLineJostDeriv V ζ 0 := by
  obtain ⟨c, hc⟩ := eq_smul_halfLineJost_of_mem_ker hV hζ hdom
  refine ⟨c, ?_, (hc 0 le_rfl).1, (hc 0 le_rfl).2⟩
  ext1; refine (halfLineDomProp_iff.mp hdom).2.2.1.trans ((?_ : ψ =ᵐ[halfLineMeasure] _).trans
    (((memLp_halfLineJost hV hζ).coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul c _).symm))
  rw [Filter.EventuallyEq, halfLineMeasure_def, ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ fun t ht ↦ (hc t ht.le).1
private lemma mem_graphA_eig_exists_scalars {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hζ : 0 < ζ.im) {u : TwoEdgeL2}
    (hmem : (u, ζ ^ 2 • u) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph) :
    ∃ c₁ c₂ : ℂ, u = WithLp.toLp 2 (c₁ • (memLp_halfLineJost hV₁ hζ).toLp (halfLineJost V₁ ζ),
        c₂ • (memLp_halfLineJost hV₂ hζ).toLp (halfLineJost V₂ ζ)) ∧
      c₁ * halfLineJost V₁ ζ 0 = c₂ * (exp (I * (ϕ : ℂ)) *
        ((a : ℂ) * halfLineJost V₂ ζ 0 + (b : ℂ) * halfLineJostDeriv V₂ ζ 0)) ∧
      c₁ * halfLineJostDeriv V₁ ζ 0 = c₂ * (exp (I * (ϕ : ℂ)) *
        ((c : ℂ) * halfLineJost V₂ ζ 0 + (d : ℂ) * halfLineJostDeriv V₂ ζ 0)) := by
  rcases (mem_schrodingerOpA_graph_iff hV₁ hV₂).mp hmem with ⟨_, _, _, _, h1, h2, hbc⟩
  obtain ⟨c₁, hu1, h10, h1'0⟩ := eq_smul_jostToLp_of_mem_ker hV₁ hζ h1
  obtain ⟨c₂, hu2, h20, h2'0⟩ := eq_smul_jostToLp_of_mem_ker hV₂ hζ h2
  rw [pointInteractionBC_iff, h10, h1'0, h20, h2'0] at hbc
  exact ⟨c₁, c₂, WithLp.ofLp_injective 2 (Prod.ext hu1 hu2),
    by linear_combination hbc.1, by linear_combination hbc.2⟩
private lemma exists_uhp_sqrt_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    ∃ ζ : ℂ, 0 < ζ.im ∧ ζ ^ 2 = z := by
  set w := exp (Complex.log z / 2)
  have hw2 : w ^ 2 = z := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log fun h ↦ hz (by simp [h])]
  exact (lt_or_gt_of_ne fun him : w.im = 0 ↦ hz (by rw [← hw2, sq, Complex.mul_im, him]; ring)).elim
    (fun hlt ↦ ⟨-w, by simp [hlt], by rw [neg_sq, hw2]⟩) fun hgt ↦ ⟨w, hgt, hw2⟩
private lemma ibp_conj_self_zero_of_decay {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) : (starRingEnd ℂ (halfLineJost V ζ 0) * halfLineJostDeriv V ζ 0 -
      starRingEnd ℂ (halfLineJostDeriv V ζ 0) * halfLineJost V ζ 0) +
    (starRingEnd ℂ (ζ ^ 2) - ζ ^ 2) *
      ((∫ t in Ioi (0 : ℝ), ‖halfLineJost V ζ t‖ ^ 2 : ℝ) : ℂ) = 0 := by
  set θ := halfLineJost V ζ; set θ' := halfLineJostDeriv V ζ
  set u := fun t ↦ starRingEnd ℂ (θ t); set u' := fun t ↦ starRingEnd ℂ (θ' t)
  have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le hζ ((le_abs_self _).trans (Complex.abs_im_le_norm ζ))
  have hconj : ∀ (f : ℝ → ℂ) (a b : ℝ),
      starRingEnd ℂ (∫ t in a..b, f t) = ∫ t in a..b, starRingEnd ℂ (f t) := fun f a b ↦
    (le_total a b).elim (fun h ↦ by simp only [intervalIntegral.integral_of_le h, integral_conj])
      fun h ↦ by rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm b a, map_neg,
        intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h, integral_conj]
  have hsol := caratheodorySol_halfLineJost hV hζ
  have hu_sol : CaratheodorySol V (starRingEnd ℂ (ζ ^ 2)) u u' :=
    ⟨Complex.continuous_conj.comp_continuousOn hsol.cont,
     Complex.continuous_conj.comp_continuousOn hsol.contDeriv,
     fun a b ha hb ↦ by dsimp only [u, u']; rw [← map_sub, hsol.eq_int a b ha hb, hconj],
     fun a b ha hb ↦ by
       dsimp only [u, u']; rw [← map_sub, hsol.deriv_eq_int a b ha hb, hconj]
       exact intervalIntegral.integral_congr fun _ _ ↦ by simp [θ]⟩
  have hR_eq : ∀ R ≥ 0, wronskian u u' θ θ' R - wronskian u u' θ θ' 0 =
      (starRingEnd ℂ (ζ ^ 2) - ζ ^ 2) * ∫ t in (0 : ℝ)..R, ((‖θ t‖ ^ 2 : ℝ) : ℂ) := fun R hR ↦ by
    rw [wronskian_caratheodory_sub hV le_rfl hR hu_sol hsol]; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [u, θ, Complex.conj_mul', Complex.ofReal_pow]
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-ζ.im * x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -ζ.im < 0))
  have htail : ∀ x ≥ 0, Real.exp (tailL1 V x / ‖ζ‖) ≤ Real.exp (tailL1 V 0 / ‖ζ‖) := fun _ hx ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (tailL1_antitone hV le_rfl hx) hζ_pos.le)
  have hθ_t : Tendsto θ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ (norm_halfLineJost_le hV hζ hx).trans
      (mul_le_mul_of_nonneg_left (htail x hx) (Real.exp_nonneg _)))
    (by simpa using hexp0.mul_const _))
  have hθ'_t : Tendsto θ' atTop (𝓝 0) := by
    have hsub : Tendsto (fun x ↦ θ' x - I * ζ * θ x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦
          (norm_halfLineJostDeriv_sub_free_le hV hζ hx).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (tailL1_antitone hV le_rfl hx) (htail x hx) (Real.exp_nonneg _)
              (tailL1_nonneg V 0)) (Real.exp_nonneg _)))
        (by simpa using hexp0.const_mul _))
    simpa using hsub.add (hθ_t.const_mul (I * ζ))
  have hsq : IntegrableOn (fun t : ℝ ↦ ‖halfLineJost V ζ t‖ ^ 2) (Ioi 0) volume := by
    rw [IntegrableOn, ← halfLineMeasure_def]
    exact (memLp_two_iff_integrable_sq_norm (memLp_halfLineJost hV hζ).aestronglyMeasurable).mp
      (memLp_halfLineJost hV hζ)
  have heq := tendsto_nhds_unique (((show Tendsto (wronskian u u' θ θ') atTop (𝓝 0) by
    simpa only [mul_zero, sub_self, u, u', Function.comp_def] using
      ((((Complex.continuous_conj.tendsto 0).comp hθ_t).mul hθ'_t).sub
        (((Complex.continuous_conj.tendsto 0).comp hθ'_t).mul hθ_t)).congr
        fun R ↦ (wronskian_apply _ _ _ _ R).symm).sub_const _).congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono hR_eq)) ((intervalIntegral_tendsto_integral_Ioi 0
      (Complex.ofRealCLM.integrable_comp hsq) tendsto_id).const_mul _)
  rw [zero_sub, wronskian_apply, Complex.ofRealCLM.integral_comp_comm hsq,
    Complex.ofRealCLM_apply] at heq; linear_combination -heq
private lemma integral_Ioi_halfLineJost_norm_sq_pos {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) : 0 < ∫ t in Ioi (0 : ℝ), ‖halfLineJost V ζ t‖ ^ 2 := by
  have hint := (memLp_two_iff_integrable_sq_norm (memLp_halfLineJost hV hζ).aestronglyMeasurable).mp
    (memLp_halfLineJost hV hζ)
  by_contra hle; push Not at hle
  have hae : halfLineJost V ζ =ᵐ[halfLineMeasure] (0 : ℝ → ℂ) :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp
      (le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _))).mono fun _ ht ↦ by simpa using ht
  exact halfLineJost_toLp_ne_zero hV hζ (by
    ext1; exact (memLp_halfLineJost hV hζ).coeFn_toLp.trans (hae.trans (Lp.coeFn_zero _ _ _).symm))
/-- Symmetry of the single-edge Dirichlet Schrödinger operator: any eigenvalue is real. -/
theorem schrodingerOpD_symm_im_eq_zero {V : ℝ → ℝ} (hV : IsL1Potential V) {z : ℂ}
    {u : HalfLineL2} {ψ ψ' : ℝ → ℂ} (hdom : HalfLineDomProp V u (z • u) ψ ψ') (hbc : ψ 0 = 0)
    (hu : u ≠ 0) : z.im = 0 := by
  by_contra hz; obtain ⟨ζ, hζ, hζ2⟩ := exists_uhp_sqrt_of_im_ne_zero hz
  rw [← hζ2] at hdom; obtain ⟨c, hu_eq, h0, _⟩ := eq_smul_jostToLp_of_mem_ker hV hζ hdom
  have hw0 : halfLineJost V ζ 0 = 0 :=
    (mul_eq_zero.mp (h0.symm.trans hbc)).resolve_left fun hc0 ↦ hu (by rw [hu_eq, hc0, zero_smul])
  have hibp := ibp_conj_self_zero_of_decay hV hζ
  rw [hw0, map_zero, zero_mul, mul_zero, sub_self, zero_add] at hibp
  have hconj := (mul_eq_zero.mp hibp).resolve_right
    (Complex.ofReal_ne_zero.mpr (integral_Ioi_halfLineJost_norm_sq_pos hV hζ).ne')
  rw [hζ2] at hconj; have him : (starRingEnd ℂ z - z).im = 0 := by rw [hconj]; simp
  simp only [Complex.sub_im, Complex.conj_im] at him; exact hz (by linarith)
/-- For `L^1` potentials and `\mathrm{Im}\,\zeta > 0`, if `\mathrm{Im}(\zeta^2) \neq 0` then
the Jost function `w(\zeta) = \theta(0, \zeta)` is nonzero. -/
theorem halfLineJost_zero_ne_zero_of_im_sq_ne_zero {V : ℝ → ℝ} {ζ : ℂ} (hV : IsL1Potential V)
    (hζ : 0 < ζ.im) (hne : (ζ ^ 2).im ≠ 0) : halfLineJost V ζ 0 ≠ 0 :=
  fun h0 ↦ hne (schrodingerOpD_symm_im_eq_zero hV (halfLineJost_domProp hV hζ) h0
    (halfLineJost_toLp_ne_zero hV hζ))
/-- Eigenvalue characterization for `H_V^{\mathcal{A}}` on the upper half-plane. -/
theorem isEigenvalue_schrodingerOpA_iff {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (_hdet : a * d - b * c = -1)
    (hζ : 0 < ζ.im) :
    (∃ u : TwoEdgeL2, u ≠ 0 ∧ (u, ζ ^ 2 • u) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph) ↔
      charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
        (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) = 0 := by
  set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
  constructor
  · rintro ⟨u, hu_ne, hmem⟩
    obtain ⟨c₁, c₂, hu_eq, h1, h2⟩ := mem_graphA_eig_exists_scalars hV₁ hV₂ hζ hmem
    by_cases hc₂ : c₂ = 0
    · rw [hc₂, zero_mul] at h1 h2
      have hc₁ : c₁ ≠ 0 := fun h0 ↦ hu_ne (by rw [hu_eq, h0, hc₂]; simp)
      rw [charNumN_def]; dsimp only [w₁, w₁']
      rw [(mul_eq_zero.mp h1).resolve_left hc₁, (mul_eq_zero.mp h2).resolve_left hc₁]; ring
    · exact (mul_eq_zero.mp (show c₂ * exp (I * (ϕ : ℂ)) * charNumN a b c d w₁ w₁' w₂ w₂' = 0 by
        rw [charNumN_def]; linear_combination w₁' * (-h1) + w₁ * h2)).resolve_left
        (mul_ne_zero hc₂ (Complex.exp_ne_zero _))
  · intro hN; rw [charNumN_def] at hN
    set v₁ := exp (I * (ϕ : ℂ)) * ((a : ℂ) * w₂ + (b : ℂ) * w₂')
    set v₂ := exp (I * (ϕ : ℂ)) * ((c : ℂ) * w₂ + (d : ℂ) * w₂')
    have hrel : w₁' * v₁ = w₁ * v₂ := by
      simp only [v₁, v₂]; linear_combination exp (I * (ϕ : ℂ)) * hN
    obtain ⟨c₁, c₂, hc₂_ne, hbc1, hbc2⟩ :
        ∃ c₁ c₂ : ℂ, c₂ ≠ 0 ∧ c₁ * w₁ = c₂ * v₁ ∧ c₁ * w₁' = c₂ * v₂ := by
      by_cases hw₁ : w₁ = 0
      · have hw₁' := (halfLineJost_and_deriv_zero_ne_zero hV₁ hζ).resolve_left (not_not.mpr hw₁)
        have hv₁ := (mul_eq_zero.mp (by rw [hw₁, zero_mul] at hrel; exact hrel)).resolve_left hw₁'
        exact ⟨v₂, w₁', hw₁', by rw [hw₁, hv₁, mul_zero, mul_zero], by ring⟩
      · exact ⟨v₁, w₁, hw₁, by ring, by linear_combination hrel⟩
    set u : TwoEdgeL2 := WithLp.toLp 2 (c₁ • (memLp_halfLineJost hV₁ hζ).toLp (halfLineJost V₁ ζ),
      c₂ • (memLp_halfLineJost hV₂ hζ).toLp (halfLineJost V₂ ζ))
    refine ⟨u, fun hu0 ↦ (smul_eq_zero.mp (by
        simpa [u] using congrArg (fun x : TwoEdgeL2 ↦ (WithLp.ofLp x).2) hu0)).elim
      hc₂_ne (halfLineJost_toLp_ne_zero hV₂ hζ), (mem_schrodingerOpA_graph_iff hV₁ hV₂).mpr
      ⟨_, _, _, _,
        by simpa only [u, WithLp.ofLp_smul, Prod.smul_fst, smul_comm (ζ ^ 2) c₁] using
          (halfLineJost_domProp hV₁ hζ).smul c₁,
        by simpa only [u, WithLp.ofLp_smul, Prod.smul_snd, smul_comm (ζ ^ 2) c₂] using
          (halfLineJost_domProp hV₂ hζ).smul c₂,
        pointInteractionBC_iff.mpr
          ⟨by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination hbc1,
           by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination hbc2⟩⟩⟩
/-- For real parameters with `a d - b c = -1`, `charNumN` on half-line Jost functions has no
zeros in the upper half-plane outside the imaginary axis. -/
theorem charNumN_halfLineJost_ne_zero_of_re_ne_zero {a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hdet : a * d - b * c = -1)
    (hζ : 0 < ζ.im) (hre : ζ.re ≠ 0) :
    charNumN a b c d (halfLineJost V₁ ζ 0) (halfLineJostDeriv V₁ ζ 0)
      (halfLineJost V₂ ζ 0) (halfLineJostDeriv V₂ ζ 0) ≠ 0 := by
  intro hN; set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
  obtain ⟨u, hu_ne, hmem⟩ := (isEigenvalue_schrodingerOpA_iff (ϕ := 0) hV₁ hV₂ hdet hζ).mpr hN
  obtain ⟨c₁, c₂, hu_eq, h1, h2⟩ := mem_graphA_eig_exists_scalars hV₁ hV₂ hζ hmem
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h1 h2
  have hdetC : (a : ℂ) * d - (b : ℂ) * c = -1 := by exact_mod_cast hdet
  have hbdry : (starRingEnd ℂ (c₁ * w₁) * (c₁ * w₁') - starRingEnd ℂ (c₁ * w₁') * (c₁ * w₁)) +
      (starRingEnd ℂ (c₂ * w₂) * (c₂ * w₂') - starRingEnd ℂ (c₂ * w₂') * (c₂ * w₂)) = 0 := by
    rw [h1, h2]; simp only [map_add, map_mul, Complex.conj_ofReal]
    linear_combination (starRingEnd ℂ c₂ * c₂ *
      (starRingEnd ℂ w₂ * w₂' - starRingEnd ℂ w₂' * w₂)) * hdetC
  have hsum : (starRingEnd ℂ (ζ ^ 2) - ζ ^ 2) *
      ((((‖c₁‖ ^ 2 * ∫ t in Ioi (0 : ℝ), ‖halfLineJost V₁ ζ t‖ ^ 2) +
        (‖c₂‖ ^ 2 * ∫ t in Ioi (0 : ℝ), ‖halfLineJost V₂ ζ t‖ ^ 2) : ℝ) : ℂ)) = 0 := by
    have h1i := congrArg (starRingEnd ℂ c₁ * c₁ * ·) (ibp_conj_self_zero_of_decay hV₁ hζ)
    have h2i := congrArg (starRingEnd ℂ c₂ * c₂ * ·) (ibp_conj_self_zero_of_decay hV₂ hζ)
    simp only [mul_zero, map_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul', w₁, w₁', w₂, w₂'] at h1i h2i hbdry ⊢
    linear_combination h1i + h2i - hbdry
  have hpos : (0 : ℝ) < (‖c₁‖ ^ 2 * ∫ t in Ioi (0 : ℝ), ‖halfLineJost V₁ ζ t‖ ^ 2) +
      (‖c₂‖ ^ 2 * ∫ t in Ioi (0 : ℝ), ‖halfLineJost V₂ ζ t‖ ^ 2) := by
    have hI1 := integral_Ioi_halfLineJost_norm_sq_pos hV₁ hζ
    have hI2 := integral_Ioi_halfLineJost_norm_sq_pos hV₂ hζ
    by_cases hc₁ : c₁ = 0
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (show c₂ ≠ 0 from fun h0 ↦
        hu_ne (by rw [hu_eq, hc₁, h0]; simp)))]
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hc₁), sq_nonneg ‖c₂‖]
  have him : (starRingEnd ℂ (ζ ^ 2) - ζ ^ 2).im = 0 := by
    rw [(mul_eq_zero.mp hsum).resolve_right (Complex.ofReal_ne_zero.mpr hpos.ne')]; simp
  simp only [Complex.sub_im, Complex.conj_im, sq, Complex.mul_im] at him
  exact hre (mul_right_cancel₀ hζ.ne' (by linarith : ζ.re * ζ.im = 0 * ζ.im))
/-- Analytic simplicity of negative eigenvalues: at any positive-imaginary zero `\zeta = i \kappa`
(`\kappa > 0`) of `charNumN`, its complex derivative is nonzero. -/
theorem deriv_charNumN_halfLineJost_ne_zero_of_eq_zero {a b c d : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hdet : a * d - b * c = -1) {κ : ℝ}
    (hκ : 0 < κ) (hN : charNumN a b c d (halfLineJost V₁ (I * (κ : ℂ)) 0)
      (halfLineJostDeriv V₁ (I * (κ : ℂ)) 0)
      (halfLineJost V₂ (I * (κ : ℂ)) 0) (halfLineJostDeriv V₂ (I * (κ : ℂ)) 0) = 0) :
    deriv (fun ξ : ℂ ↦ charNumN a b c d (halfLineJost V₁ ξ 0) (halfLineJostDeriv V₁ ξ 0)
      (halfLineJost V₂ ξ 0) (halfLineJostDeriv V₂ ξ 0)) (I * (κ : ℂ)) ≠ 0 := by
  set ζ : ℂ := I * (κ : ℂ); have hζ : 0 < ζ.im := by simp [ζ, hκ]
  have hrJ : ∀ (V : ℝ → ℝ) (x : ℝ), ((halfLineJost V ζ x).re : ℂ) = halfLineJost V ζ x :=
    fun V x ↦ Complex.conj_eq_iff_re.mp (by rw [← halfLineJost_neg_conj]; simp [ζ])
  have hrD : ∀ (V : ℝ → ℝ) (x : ℝ), ((halfLineJostDeriv V ζ x).re : ℂ) = halfLineJostDeriv V ζ x :=
    fun V x ↦ Complex.conj_eq_iff_re.mp (by rw [← halfLineJostDeriv_neg_conj]; simp [ζ])
  set w₁ := halfLineJost V₁ ζ 0; set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0; set w₂' := halfLineJostDeriv V₂ ζ 0
  set w₁D := deriv (fun ξ ↦ halfLineJost V₁ ξ 0) ζ; set w₂D := deriv (fun ξ ↦ halfLineJost V₂ ξ 0) ζ
  set w₁'D := deriv (fun ξ ↦ halfLineJostDeriv V₁ ξ 0) ζ
  set w₂'D := deriv (fun ξ ↦ halfLineJostDeriv V₂ ξ 0) ζ
  have hop : {z : ℂ | 0 < z.im} ∈ 𝓝 ζ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ
  have hdN : HasDerivAt (fun ξ : ℂ ↦ charNumN a b c d (halfLineJost V₁ ξ 0)
      (halfLineJostDeriv V₁ ξ 0) (halfLineJost V₂ ξ 0) (halfLineJostDeriv V₂ ξ 0))
      (w₁'D * ((a : ℂ) * w₂ + (b : ℂ) * w₂') - w₁D * ((c : ℂ) * w₂ + (d : ℂ) * w₂') +
        w₂D * ((a : ℂ) * w₁' - (c : ℂ) * w₁) + w₂'D * ((b : ℂ) * w₁' - (d : ℂ) * w₁)) ζ := by
    rw [show (fun ξ : ℂ ↦ charNumN a b c d (halfLineJost V₁ ξ 0) (halfLineJostDeriv V₁ ξ 0)
        (halfLineJost V₂ ξ 0) (halfLineJostDeriv V₂ ξ 0)) =
      fun ξ ↦ ((a : ℂ) * halfLineJostDeriv V₁ ξ 0) * halfLineJost V₂ ξ 0 -
        ((d : ℂ) * halfLineJost V₁ ξ 0) * halfLineJostDeriv V₂ ξ 0 +
        ((b : ℂ) * halfLineJostDeriv V₁ ξ 0) * halfLineJostDeriv V₂ ξ 0 -
        ((c : ℂ) * halfLineJost V₁ ξ 0) * halfLineJost V₂ ξ 0 from funext fun _ ↦ charNumN_def ..]
    have h1 := ((differentiableOn_halfLineJost hV₁ le_rfl).differentiableAt hop).hasDerivAt
    have h1' := ((differentiableOn_halfLineJostDeriv hV₁ le_rfl).differentiableAt hop).hasDerivAt
    have h2 := ((differentiableOn_halfLineJost hV₂ le_rfl).differentiableAt hop).hasDerivAt
    have h2' := ((differentiableOn_halfLineJostDeriv hV₂ le_rfl).differentiableAt hop).hasDerivAt
    exact (((((h1'.const_mul (a : ℂ)).mul h2).sub ((h1.const_mul (d : ℂ)).mul h2')).add
      ((h1'.const_mul (b : ℂ)).mul h2')).sub ((h1.const_mul (c : ℂ)).mul h2)).congr_deriv (by ring)
  rw [hdN.deriv]; rw [charNumN_def] at hN
  have hdetC : (a : ℂ) * d - (b : ℂ) * c = -1 := by exact_mod_cast hdet
  obtain ⟨c₁, c₂, hc₂, e1, e2⟩ : ∃ c₁ c₂ : ℝ, c₂ ≠ 0 ∧
      (c₁ : ℂ) * w₁ = (c₂ : ℂ) * ((a : ℂ) * w₂ + (b : ℂ) * w₂') ∧
      (c₁ : ℂ) * w₁' = (c₂ : ℂ) * ((c : ℂ) * w₂ + (d : ℂ) * w₂') := by
    by_cases hw₁ : w₁ = 0
    · have hw₁' := (halfLineJost_and_deriv_zero_ne_zero hV₁ hζ).resolve_left (not_not.mpr hw₁)
      refine ⟨c * w₂.re + d * w₂'.re, w₁'.re,
        fun h0 ↦ hw₁' (by rw [← hrD V₁ 0, h0, Complex.ofReal_zero]), ?_, by
          push_cast; rw [hrD V₁ 0, hrJ V₂ 0, hrD V₂ 0]; ring⟩
      push_cast; rw [hrD V₁ 0, hrJ V₂ 0, hrD V₂ 0, hw₁, mul_zero,
        (mul_eq_zero.mp (show w₁' * ((a : ℂ) * w₂ + (b : ℂ) * w₂') = 0 by
          rw [hw₁] at hN; linear_combination hN)).resolve_left hw₁', mul_zero]
    · exact ⟨a * w₂.re + b * w₂'.re, w₁.re,
        fun h0 ↦ hw₁ (by dsimp only [w₁]; rw [← hrJ V₁ 0, h0, Complex.ofReal_zero]),
        by push_cast; rw [hrJ V₁ 0, hrJ V₂ 0, hrD V₂ 0]; ring,
        by push_cast; rw [hrJ V₁ 0, hrJ V₂ 0, hrD V₂ 0]; linear_combination hN⟩
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.ofReal_zero, zero_mul] at e1 e2
    have h1 := (mul_eq_zero.mp e1.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc₂)
    have h2 := (mul_eq_zero.mp e2.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc₂)
    exact (halfLineJost_and_deriv_zero_ne_zero hV₂ hζ).elim
      (· (by linear_combination -d * h1 + b * h2 + w₂ * hdetC))
      (· (by linear_combination c * h1 - a * h2 + w₂' * hdetC))
  have hsq : ∀ {V : ℝ → ℝ} (hV : IsL1Potential V),
      halfLineJost V ζ 0 * deriv (fun ξ ↦ halfLineJostDeriv V ξ 0) ζ -
      halfLineJostDeriv V ζ 0 * deriv (fun ξ ↦ halfLineJost V ξ 0) ζ =
      2 * ζ * ((∫ x in Ioi (0 : ℝ), ‖halfLineJost V ζ x‖ ^ 2 : ℝ) : ℂ) := fun {V} hV ↦ by
    have h := integral_Ioi_halfLineJost_sq hV hζ
    rw [eq_div_iff (show 2 * ζ ≠ 0 by simp [ζ, hκ.ne', I_ne_zero])] at h
    have hint : IntegrableOn (fun x : ℝ ↦ ‖halfLineJost V ζ x‖ ^ 2) (Ioi 0) volume := by
      rw [IntegrableOn, ← halfLineMeasure_def]
      exact (memLp_two_iff_integrable_sq_norm
        (memLp_halfLineJost hV hζ).aestronglyMeasurable).mp (memLp_halfLineJost hV hζ)
    rw [show (∫ x in Ioi (0 : ℝ), halfLineJost V ζ x ^ 2) =
        ((∫ x in Ioi (0 : ℝ), ‖halfLineJost V ζ x‖ ^ 2 : ℝ) : ℂ) by
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [← hrJ V x, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofRealCLM_apply,
          Complex.ofReal_pow]] at h; linear_combination h.symm
  intro h0
  have hcomb : (c₁ : ℂ) ^ 2 * (w₁ * w₁'D - w₁' * w₁D) +
      (c₂ : ℂ) ^ 2 * (w₂ * w₂'D - w₂' * w₂D) = 0 := by
    linear_combination (c₁ : ℂ) * w₁'D * e1 - (c₁ : ℂ) * w₁D * e2 -
      (c₂ : ℂ) * w₂D * (a * e2 - c * e1 + (c₂ : ℂ) * w₂' * hdetC) -
      (c₂ : ℂ) * w₂'D * (b * e2 - d * e1 - (c₂ : ℂ) * w₂ * hdetC) + (c₁ : ℂ) * (c₂ : ℂ) * h0
  rw [hsq hV₁, hsq hV₂] at hcomb
  have hpos : (0 : ℝ) < (c₁ ^ 2 * ∫ x in Ioi (0 : ℝ), ‖halfLineJost V₁ ζ x‖ ^ 2) +
      (c₂ ^ 2 * ∫ x in Ioi (0 : ℝ), ‖halfLineJost V₂ ζ x‖ ^ 2) :=
    add_pos (mul_pos (sq_pos_of_ne_zero hc₁) (integral_Ioi_halfLineJost_norm_sq_pos hV₁ hζ))
      (mul_pos (sq_pos_of_ne_zero hc₂) (integral_Ioi_halfLineJost_norm_sq_pos hV₂ hζ))
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hκ.ne')) (Complex.ofReal_ne_zero.mpr hpos.ne')) (by
      simp only [ζ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] at hcomb ⊢
      linear_combination hcomb)
/-- Geometric eigenspace `\{u \mid (u, z u) \in \mathrm{graph}(H_V^{\mathcal{A}})\}`. -/
def eigenspaceOpA (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (z : ℂ) : Submodule ℂ TwoEdgeL2 where
  carrier := {u : TwoEdgeL2 | (u, z • u) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph}
  zero_mem' := by
    change ((0 : TwoEdgeL2), z • (0 : TwoEdgeL2)) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph
    rw [smul_zero]; exact Submodule.zero_mem _
  add_mem' := fun {u v} hu hv ↦ by
    change (u + v, z • (u + v)) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph
    rw [smul_add]; exact (schrodingerOpA ϕ a b c d V₁ V₂).graph.add_mem hu hv
  smul_mem' := fun s u hu ↦ by
    change (s • u, z • (s • u)) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph
    rw [smul_comm z s]; exact (schrodingerOpA ϕ a b c d V₁ V₂).graph.smul_mem s hu
@[simp, grind =]
theorem mem_eigenspaceOpA_iff {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ} {z : ℂ} {u : TwoEdgeL2} :
    u ∈ eigenspaceOpA ϕ a b c d V₁ V₂ z ↔
      (u, z • u) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).graph := Iff.rfl
/-- Geometric simplicity of negative eigenvalues: at any negative eigenvalue `z = -\kappa^2`
(`\kappa > 0`), the geometric eigenspace of `H_V^{\mathcal{A}}` has complex dimension `1`. -/
theorem finrank_eigenspace_schrodingerOpA_eq_one {ϕ a b c d : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) (hdet : a * d - b * c = -1) {κ : ℝ}
    (hκ : 0 < κ) (hN : charNumN a b c d (halfLineJost V₁ (I * (κ : ℂ)) 0)
      (halfLineJostDeriv V₁ (I * (κ : ℂ)) 0)
      (halfLineJost V₂ (I * (κ : ℂ)) 0) (halfLineJostDeriv V₂ (I * (κ : ℂ)) 0) = 0) :
    Module.finrank ℂ (eigenspaceOpA ϕ a b c d V₁ V₂ (-(κ : ℂ) ^ 2)) = 1 := by
  set ζ : ℂ := I * (κ : ℂ); have hζ : 0 < ζ.im := by simp [ζ, hκ]
  rw [show -(κ : ℂ) ^ 2 = ζ ^ 2 by simp only [ζ, mul_pow, Complex.I_sq]; ring]
  obtain ⟨u₀, hu₀_ne, hu₀_mem⟩ := (isEigenvalue_schrodingerOpA_iff (ϕ := ϕ) hV₁ hV₂ hdet hζ).mpr hN
  obtain ⟨c₁, c₂, hu₀_eq, hbc1, hbc2⟩ := mem_graphA_eig_exists_scalars hV₁ hV₂ hζ hu₀_mem
  have hc₂_ne : c₂ ≠ 0 := fun hc₂0 ↦ hu₀_ne (by
    rw [hc₂0, zero_mul] at hbc1 hbc2
    have hc₁0 := (halfLineJost_and_deriv_zero_ne_zero hV₁ hζ).elim
      (fun hw₁ ↦ (mul_eq_zero.mp hbc1).resolve_right hw₁)
      (fun hw₁' ↦ (mul_eq_zero.mp hbc2).resolve_right hw₁')
    rw [hu₀_eq, hc₁0, hc₂0]; simp)
  rw [show eigenspaceOpA ϕ a b c d V₁ V₂ (ζ ^ 2) = Submodule.span ℂ {u₀} from
    le_antisymm (fun u hu ↦ by
      obtain ⟨d₁, d₂, hu_eq, hdbc1, hdbc2⟩ := mem_graphA_eig_exists_scalars hV₁ hV₂ hζ hu
      have hprop : d₁ * c₂ = d₂ * c₁ := (halfLineJost_and_deriv_zero_ne_zero hV₁ hζ).elim
        (fun hw₁ ↦ sub_eq_zero.mp ((mul_eq_zero.mp (show (d₁ * c₂ - d₂ * c₁) *
          halfLineJost V₁ ζ 0 = 0 by linear_combination c₂ * hdbc1 - d₂ * hbc1)).resolve_right hw₁))
        (fun hw₁' ↦ sub_eq_zero.mp ((mul_eq_zero.mp (show (d₁ * c₂ - d₂ * c₁) *
          halfLineJostDeriv V₁ ζ 0 = 0 by
            linear_combination c₂ * hdbc2 - d₂ * hbc2)).resolve_right hw₁'))
      refine Submodule.mem_span_singleton.mpr ⟨d₂ / c₂, ?_⟩
      rw [hu_eq, hu₀_eq]; apply WithLp.ofLp_injective 2; ext1
      · simp only [WithLp.ofLp_smul, Prod.smul_fst, smul_smul,
          show (d₂ / c₂) * c₁ = d₁ by field_simp [hc₂_ne]; linear_combination -hprop]
      · simp only [WithLp.ofLp_smul, Prod.smul_snd, smul_smul, div_mul_cancel₀ _ hc₂_ne])
      (Submodule.span_le.mpr (by simpa using hu₀_mem)),
    finrank_span_singleton hu₀_ne]


end Papers.arxiv_2301_11388
