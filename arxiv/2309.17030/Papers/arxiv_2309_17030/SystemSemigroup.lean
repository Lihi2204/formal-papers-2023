module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Operator
public import PaperLib.Analysis.Noncompactness.Semigroup
public import PaperLib.Analysis.Semigroups.DatkoPazy
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2309_17030.Basic
public import Papers.arxiv_2309_17030.Diffusion
public import Papers.arxiv_2309_17030.MildPerturbation
public import Papers.arxiv_2309_17030.MildPerturbationSemigroup
public import Papers.arxiv_2309_17030.PositivityMass
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Analysis.Semigroups.Resolvent.Perturbation
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Return-to-Home Product Space, Diagonal Semigroup, and Compact Coupling Operator

Formalizes the abstract Cauchy problem setup in Section 4.1 (`Magal-article.tex:1140-1221`) of
Pierre Magal's return-to-home model (`arXiv:2309.17030v1`) under standard Lean axioms:

1. Product Banach space `SystemSpace := ℝ ×₁ (L¹(ℝ²) ×₁ L¹(ℝ²))`, positive cone `systemPosCone`,
   and total mass functional `systemMass`.
2. Uncoupled diagonal operator `diagSysGen` (`𝒜_y`), explicit semigroup `diagSysSemigroup`
   `(4.5)`, generator identification, growth/essential growth bounds, and positivity.
3. Finite-rank compact coupling operator `compactCouplingOp` (`𝒞_y`) and positivity.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set TauCeti TauCeti.Semigroups Topology
open scoped ENNReal NNReal Real

private lemma fact_one_le_one : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

private lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(a * s))) (-a * Real.exp (-(a * t))) t :=
  ((Real.hasDerivAt_exp (-(a * t))).comp t
    ((((hasDerivAt_id t).const_mul a).congr_deriv (mul_one a)).neg)).congr_deriv (mul_comm _ (-a))

private lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t :=
  ((Real.hasDerivAt_exp (a * t)).comp t
    (((hasDerivAt_id t).const_mul a).congr_deriv (mul_one a))).congr_deriv (mul_comm _ a)

private lemma linearPMap_apply_congr {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] {A B : X →ₗ.[𝕜] Y} (hAB : A = B) {x y : X} (hxy : x = y)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) : A ⟨x, hx⟩ = B ⟨y, hy⟩ := by
  subst hAB hxy; rfl

private lemma exp_sub_mul_exp (χ α t s : ℝ) :
    Real.exp (-(χ * t)) * Real.exp ((χ - α) * s) =
      Real.exp (-(χ * (t - s))) * Real.exp (-(α * s)) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma norm_fullOp_apply_le {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (t : ℝ) (v : L1R2) : ‖fullOp hε C hC t v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using
    (fullOp hε C hC t).le_of_opNorm_le (norm_fullOp_le_one hε C hC t) v

/-! ### Section 1: Product space `SystemSpace`, `systemPosCone`, and `systemMass` -/

/-- Product Banach space `X = ℝ × L¹(ℝ²) × L¹(ℝ²)` equipped with the `L¹` product norm
`‖(u, v, w)‖ = |u| + ‖v‖ + ‖w‖`. -/
abbrev SystemSpace : Type := WithLp 1 (ℝ × WithLp 1 (L1R2 × L1R2))

/-- Constructor `sysMk u v w = (u, v, w)` in `SystemSpace`. -/
def sysMk (u : ℝ) (v w : L1R2) : SystemSpace := WithLp.toLp 1 (u, WithLp.toLp 1 (v, w))

/-- First coordinate `u : ℝ` of `x ∈ SystemSpace`. -/
def sysU (x : SystemSpace) : ℝ := (WithLp.ofLp x).1

/-- Second coordinate `v ∈ L¹(ℝ²)` of `x ∈ SystemSpace`. -/
def sysV (x : SystemSpace) : L1R2 := (WithLp.ofLp (WithLp.ofLp x).2).1

/-- Third coordinate `w ∈ L¹(ℝ²)` of `x ∈ SystemSpace`. -/
def sysW (x : SystemSpace) : L1R2 := (WithLp.ofLp (WithLp.ofLp x).2).2

/-- Continuous linear first-coordinate projection `SystemSpace →L[ℝ] ℝ`. -/
def sysUL : SystemSpace →L[ℝ] ℝ := WithLp.fstL 1 ℝ ℝ (WithLp 1 (L1R2 × L1R2))

/-- Continuous linear second-coordinate projection `SystemSpace →L[ℝ] L¹(ℝ²)`. -/
def sysVL : SystemSpace →L[ℝ] L1R2 :=
  (WithLp.fstL 1 ℝ L1R2 L1R2).comp (WithLp.sndL 1 ℝ ℝ (WithLp 1 (L1R2 × L1R2)))

/-- Continuous linear third-coordinate projection `SystemSpace →L[ℝ] L¹(ℝ²)`. -/
def sysWL : SystemSpace →L[ℝ] L1R2 :=
  (WithLp.sndL 1 ℝ L1R2 L1R2).comp (WithLp.sndL 1 ℝ ℝ (WithLp 1 (L1R2 × L1R2)))

@[simp] theorem sysU_sysMk (u : ℝ) (v w : L1R2) : sysU (sysMk u v w) = u := (rfl)
@[simp] theorem sysV_sysMk (u : ℝ) (v w : L1R2) : sysV (sysMk u v w) = v := (rfl)
@[simp] theorem sysW_sysMk (u : ℝ) (v w : L1R2) : sysW (sysMk u v w) = w := (rfl)
@[simp] theorem sysMk_eta (x : SystemSpace) : sysMk (sysU x) (sysV x) (sysW x) = x := (rfl)
@[simp] theorem sysUL_apply (x : SystemSpace) : sysUL x = sysU x := (rfl)
@[simp] theorem sysVL_apply (x : SystemSpace) : sysVL x = sysV x := (rfl)
@[simp] theorem sysWL_apply (x : SystemSpace) : sysWL x = sysW x := (rfl)

@[simp]
theorem sysMk_add (u₁ u₂ : ℝ) (v₁ v₂ w₁ w₂ : L1R2) :
    sysMk u₁ v₁ w₁ + sysMk u₂ v₂ w₂ = sysMk (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) := (rfl)

@[simp]
theorem sysMk_smul (c : ℝ) (u : ℝ) (v w : L1R2) :
    c • sysMk u v w = sysMk (c * u) (c • v) (c • w) := (rfl)

@[ext]
theorem systemSpace_ext {x y : SystemSpace} (hu : sysU x = sysU y) (hv : sysV x = sysV y)
    (hw : sysW x = sysW y) : x = y := by
  rw [← sysMk_eta x, ← sysMk_eta y, hu, hv, hw]

theorem norm_systemSpace_eq (x : SystemSpace) : ‖x‖ = |sysU x| + ‖sysV x‖ + ‖sysW x‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := fact_one_le_one
  rw [WithLp.prod_norm_eq_of_L1 x, WithLp.prod_norm_eq_of_L1 x.snd, Real.norm_eq_abs, add_assoc]
  rfl

theorem norm_sysMk (u : ℝ) (v w : L1R2) : ‖sysMk u v w‖ = |u| + ‖v‖ + ‖w‖ := by
  rw [norm_systemSpace_eq, sysU_sysMk, sysV_sysMk, sysW_sysMk]

/-- Positive cone `X₊ = ℝ₊ × L¹₊(ℝ²) × L¹₊(ℝ²)` in `SystemSpace`. -/
def systemPosCone : ConvexCone ℝ SystemSpace where
  carrier := {x : SystemSpace | 0 ≤ sysU x ∧ sysV x ∈ l1PosCone ∧ sysW x ∈ l1PosCone}
  smul_mem' c hc _ hx := by
    rw [Set.mem_ofPred] at hx ⊢
    exact ⟨mul_nonneg hc.le hx.1, l1PosCone.smul_mem hc hx.2.1, l1PosCone.smul_mem hc hx.2.2⟩
  add_mem' _ hx _ hy := by
    rw [Set.mem_ofPred] at hx hy ⊢
    exact ⟨add_nonneg hx.1 hy.1, l1PosCone.add_mem hx.2.1 hy.2.1,
      l1PosCone.add_mem hx.2.2 hy.2.2⟩

@[simp]
theorem mem_systemPosCone_iff (x : SystemSpace) :
    x ∈ systemPosCone ↔ 0 ≤ sysU x ∧ sysV x ∈ l1PosCone ∧ sysW x ∈ l1PosCone := by
  simp [systemPosCone]

theorem mem_systemPosCone_coe_iff (x : SystemSpace) :
    x ∈ (systemPosCone : Set SystemSpace) ↔
      0 ≤ sysU x ∧ sysV x ∈ l1PosCone ∧ sysW x ∈ l1PosCone := by
  simp [systemPosCone]

theorem isClosed_systemPosCone : IsClosed (systemPosCone : Set SystemSpace) := by
  rw [show (systemPosCone : Set SystemSpace) =
      (sysUL ⁻¹' Set.Ici 0) ∩ ((sysVL ⁻¹' (l1PosCone : Set L1R2)) ∩
        (sysWL ⁻¹' (l1PosCone : Set L1R2))) by ext x; simp]
  exact (isClosed_Ici.preimage sysUL.continuous).inter
    ((isClosed_l1PosCone.preimage sysVL.continuous).inter
      (isClosed_l1PosCone.preimage sysWL.continuous))

/-- Total population mass `u + ∫ v dx + ∫ w dx` on `SystemSpace`. -/
def systemMass : SystemSpace →L[ℝ] ℝ := sysUL + l1Mass.comp sysVL + l1Mass.comp sysWL

@[simp]
theorem systemMass_apply (x : SystemSpace) :
    systemMass x = sysU x + l1Mass (sysV x) + l1Mass (sysW x) := (rfl)

theorem systemMass_sysMk (u : ℝ) (v w : L1R2) :
    systemMass (sysMk u v w) = u + l1Mass v + l1Mass w := (rfl)

theorem systemMass_nonneg_of_mem {x : SystemSpace} (hx : x ∈ systemPosCone) :
    0 ≤ systemMass x := by
  rw [mem_systemPosCone_iff] at hx; rw [systemMass_apply]
  linarith [l1Mass_nonneg_of_mem hx.2.1, l1Mass_nonneg_of_mem hx.2.2]

theorem systemMass_eq_norm_of_mem {x : SystemSpace} (hx : x ∈ systemPosCone) :
    systemMass x = ‖x‖ := by
  rw [mem_systemPosCone_iff] at hx
  rw [systemMass_apply, norm_systemSpace_eq, abs_of_nonneg hx.1,
    l1Mass_eq_norm_of_mem hx.2.1, l1Mass_eq_norm_of_mem hx.2.2]

theorem norm_systemMass_le : ‖systemMass‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, systemMass_apply, norm_systemSpace_eq, Real.norm_eq_abs]
  have hv : |l1Mass (sysV x)| ≤ ‖sysV x‖ := by
    simpa only [Real.norm_eq_abs, one_mul] using l1Mass.le_of_opNorm_le norm_l1Mass_le (sysV x)
  have hw : |l1Mass (sysW x)| ≤ ‖sysW x‖ := by
    simpa only [Real.norm_eq_abs, one_mul] using l1Mass.le_of_opNorm_le norm_l1Mass_le (sysW x)
  linarith [abs_add_le (sysU x + l1Mass (sysV x)) (l1Mass (sysW x)),
    abs_add_le (sysU x) (l1Mass (sysV x))]

/-! ### Section 2: Diagonal operator `𝒜_y` and explicit semigroup `(4.5)` -/

theorem sysU_add (x y : SystemSpace) : sysU (x + y) = sysU x + sysU y := sysUL.map_add x y
theorem sysV_add (x y : SystemSpace) : sysV (x + y) = sysV x + sysV y := sysVL.map_add x y
theorem sysW_add (x y : SystemSpace) : sysW (x + y) = sysW x + sysW y := sysWL.map_add x y
theorem sysU_sub (x y : SystemSpace) : sysU (x - y) = sysU x - sysU y := sysUL.map_sub x y
theorem sysV_sub (x y : SystemSpace) : sysV (x - y) = sysV x - sysV y := sysVL.map_sub x y
theorem sysW_sub (x y : SystemSpace) : sysW (x - y) = sysW x - sysW y := sysWL.map_sub x y
theorem sysU_smul (c : ℝ) (x : SystemSpace) : sysU (c • x) = c * sysU x := sysUL.map_smul c x
theorem sysV_smul (c : ℝ) (x : SystemSpace) : sysV (c • x) = c • sysV x := sysVL.map_smul c x
theorem sysW_smul (c : ℝ) (x : SystemSpace) : sysW (c • x) = c • sysW x := sysWL.map_smul c x

theorem mem_diffConvGen_of_mem {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {v : L1R2} (hv : v ∈ (diffGen ε).domain) :
    v ∈ (diffConvGen hε C hC).domain :=
  (diffConvGen_domain_eq hε C hC).symm ▸ hv

/-- Uncoupled diagonal operator `𝒜_y` (`Magal-article.tex:1177-1182`) on
`D(𝒜_y) = ℝ × D(A) × L¹(ℝ²)`. -/
def diagSysGen {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) : SystemSpace →ₗ.[ℝ] SystemSpace where
  domain := (diffGen ε).domain.comap sysVL.toLinearMap
  toFun :=
    { toFun := fun x ↦
        sysMk (-γ * sysU x.1)
          (diffConvGen hε C hC ⟨sysV x.1, mem_diffConvGen_of_mem hε C hC x.2⟩ - α • sysV x.1)
          (α • sysV x.1 - χ • sysW x.1)
      map_add' := fun x y ↦ by
        have hv : sysV (x + y).1 = sysV x.1 + sysV y.1 := sysV_add x.1 y.1
        have hu : sysU (x + y).1 = sysU x.1 + sysU y.1 := sysU_add x.1 y.1
        have hw : sysW (x + y).1 = sysW x.1 + sysW y.1 := sysW_add x.1 y.1
        have hsub : (⟨sysV (x + y).1, mem_diffConvGen_of_mem hε C hC (x + y).2⟩ :
            (diffConvGen hε C hC).domain) =
            ⟨sysV x.1, mem_diffConvGen_of_mem hε C hC x.2⟩ +
              ⟨sysV y.1, mem_diffConvGen_of_mem hε C hC y.2⟩ := Subtype.ext hv
        have hdv : diffConvGen hε C hC ⟨sysV (x + y).1, mem_diffConvGen_of_mem hε C hC (x + y).2⟩ =
            diffConvGen hε C hC ⟨sysV x.1, mem_diffConvGen_of_mem hε C hC x.2⟩ +
              diffConvGen hε C hC ⟨sysV y.1, mem_diffConvGen_of_mem hε C hC y.2⟩ := by
          rw [hsub]; exact (diffConvGen hε C hC).map_add _ _
        rw [sysMk_add]
        congr 1
        · rw [hu]; ring
        · rw [hdv, hv, smul_add, add_sub_add_comm]
        · rw [hv, hw, smul_add, smul_add, add_sub_add_comm]
      map_smul' := fun c x ↦ by
        have hv : sysV (c • x).1 = c • sysV x.1 := sysV_smul c x.1
        have hu : sysU (c • x).1 = c * sysU x.1 := sysU_smul c x.1
        have hw : sysW (c • x).1 = c • sysW x.1 := sysW_smul c x.1
        have hsub : (⟨sysV (c • x).1, mem_diffConvGen_of_mem hε C hC (c • x).2⟩ :
            (diffConvGen hε C hC).domain) =
            c • ⟨sysV x.1, mem_diffConvGen_of_mem hε C hC x.2⟩ := Subtype.ext hv
        have hdv : diffConvGen hε C hC ⟨sysV (c • x).1, mem_diffConvGen_of_mem hε C hC (c • x).2⟩ =
            c • diffConvGen hε C hC ⟨sysV x.1, mem_diffConvGen_of_mem hε C hC x.2⟩ := by
          rw [hsub]; exact (diffConvGen hε C hC).map_smul c _
        change sysMk _ _ _ = c • sysMk _ _ _
        rw [sysMk_smul]
        congr 1
        · rw [hu]; ring
        · rw [hdv, hv, smul_sub, smul_comm c α]
        · rw [hv, hw, smul_sub, smul_comm c α, smul_comm c χ] }

@[simp]
theorem mem_diagSysGen_domain_iff {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (γ α χ : ℝ) (x : SystemSpace) :
    x ∈ (diagSysGen hε C hC γ α χ).domain ↔ sysV x ∈ (diffGen ε).domain := Iff.rfl

theorem diagSysGen_domain_iff {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (γ α χ : ℝ) (x : SystemSpace) :
    x ∈ (diagSysGen hε C hC γ α χ).domain ↔ sysV x ∈ (diffGen ε).domain := Iff.rfl

@[simp]
theorem diagSysGen_apply_u {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) (x : (diagSysGen hε C hC γ α χ).domain) :
    sysU (diagSysGen hε C hC γ α χ x) = -γ * sysU x.1 := (rfl)

@[simp]
theorem diagSysGen_apply_v {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) (x : (diagSysGen hε C hC γ α χ).domain) :
    sysV (diagSysGen hε C hC γ α χ x) =
      diffConvGen hε C hC
        ⟨sysV x.1, (diffConvGen_domain_eq hε C hC).symm ▸
          ((mem_diagSysGen_domain_iff hε C hC γ α χ x.1).mp x.2)⟩ - α • sysV x.1 := (rfl)

@[simp]
theorem diagSysGen_apply_w {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) (x : (diagSysGen hε C hC γ α χ).domain) :
    sysW (diagSysGen hε C hC γ α χ x) = α • sysV x.1 - χ • sysW x.1 := (rfl)

private lemma continuous_diagSysIntegrand {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (α χ t : ℝ) (v₀ : L1R2) :
    Continuous (fun s : ℝ ↦
      (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) • fullOp hε C hC s v₀) :=
  ((continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_sub_left t)).neg))).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id').neg)).smul
    (continuous_fullOp_apply hε C hC v₀)

private def diagSysWIntegral {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (α χ t : ℝ) (v₀ : L1R2) : L1R2 :=
  ∫ s in Set.Ioc (0 : ℝ) t,
    (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) • fullOp hε C hC s v₀

private def diagSysWCoupling {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (α χ t : ℝ) : L1R2 →L[ℝ] L1R2 :=
  LinearMap.mkContinuous
    { toFun := fun v₀ ↦ diagSysWIntegral hε C hC α χ t v₀
      map_add' := fun v₁ v₂ ↦ by
        dsimp only [diagSysWIntegral]
        have hi : ∀ v : L1R2, IntegrableOn (fun s : ℝ ↦
            (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) • fullOp hε C hC s v)
            (Set.Ioc 0 t) (volume : Measure ℝ) := fun v ↦
          ((continuous_diagSysIntegrand hε C hC α χ t v).continuousOn.integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        rw [show (fun s : ℝ ↦ (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) •
              fullOp hε C hC s (v₁ + v₂)) = fun s ↦ _ + _ from
            funext fun s ↦ by rw [map_add, smul_add], integral_add (hi v₁) (hi v₂)]
      map_smul' := fun c v₀ ↦ by
        dsimp only [diagSysWIntegral]
        rw [show (fun s : ℝ ↦ (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) •
              fullOp hε C hC s (c • v₀)) = fun s ↦ c • _ from
            funext fun s ↦ by rw [map_smul, smul_comm], integral_smul, RingHom.id_apply] }
    (|α| * Real.exp (max (-χ) (-α) * max t 0) * max t 0) fun v₀ ↦ by
      change ‖diagSysWIntegral hε C hC α χ t v₀‖ ≤ _
      rcases le_or_gt t 0 with ht | ht
      · dsimp only [diagSysWIntegral]
        rw [Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty, norm_zero, max_eq_right ht,
          mul_zero, zero_mul]
      · have hle : ∀ s ∈ Set.Ioc (0 : ℝ) t,
            ‖(α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) • fullOp hε C hC s v₀‖ ≤
              (|α| * Real.exp (max (-χ) (-α) * max t 0)) * ‖v₀‖ := fun s hs ↦ by
          have hexp : Real.exp (-(χ * (t - s))) * Real.exp (-(α * s)) ≤
              Real.exp (max (-χ) (-α) * max t 0) := by
            rw [← Real.exp_add, max_eq_left ht.le]
            exact Real.exp_le_exp.mpr <| by
              nlinarith [hs.1, hs.2, sub_nonneg.mpr hs.2,
                le_max_left (-χ) (-α), le_max_right (-χ) (-α)]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _), mul_assoc |α|]
          exact (mul_le_mul_of_nonneg_left (norm_fullOp_apply_le hε C hC s v₀)
            (by positivity)).trans (by gcongr)
        have hint := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 t)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hle
        rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le] at hint
        rw [max_eq_left ht.le] at hint ⊢
        exact hint.trans_eq (by ring)

private def diagSysCLM {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ t : ℝ) : SystemSpace →L[ℝ] SystemSpace :=
  let uP := Real.exp (-(γ * t)) • sysUL
  let vP := (Real.exp (-(α * t)) • fullOp hε C hC t).comp sysVL
  let wP := Real.exp (-(χ * t)) • sysWL + (diagSysWCoupling hε C hC α χ t).comp sysVL
  let p2 :=
    ((WithLp.prodContinuousLinearEquiv 1 ℝ L1R2 L1R2).symm.toContinuousLinearMap).comp (vP.prod wP)
  ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (WithLp 1 (L1R2 × L1R2))).symm.toContinuousLinearMap)
    |>.comp (uP.prod p2)

private lemma diagSysCLM_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ t : ℝ) (x : SystemSpace) :
    diagSysCLM hε C hC γ α χ t x =
      sysMk (Real.exp (-(γ * t)) * sysU x)
        (Real.exp (-(α * t)) • fullOp hε C hC t (sysV x))
        (Real.exp (-(χ * t)) • sysW x + diagSysWIntegral hε C hC α χ t (sysV x)) := (rfl)

private lemma diagSysWIntegral_add {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (α χ : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (v₀ : L1R2) :
    diagSysWIntegral hε C hC α χ (t₁ + t₂) v₀ =
      Real.exp (-(χ * t₁)) • diagSysWIntegral hε C hC α χ t₂ v₀ +
        diagSysWIntegral hε C hC α χ t₁ (Real.exp (-(α * t₂)) • fullOp hε C hC t₂ v₀) := by
  let f : ℝ → L1R2 := fun s ↦
    (α * Real.exp (-(χ * (t₁ + t₂ - s))) * Real.exp (-(α * s))) • fullOp hε C hC s v₀
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (continuous_diagSysIntegrand hε C hC α χ (t₁ + t₂) v₀).intervalIntegrable a b
  have hsplit : diagSysWIntegral hε C hC α χ (t₁ + t₂) v₀ =
      (∫ s in (0 : ℝ)..t₂, f s) + ∫ s in t₂..(t₁ + t₂), f s := by
    dsimp only [diagSysWIntegral]
    rw [← intervalIntegral.integral_of_le (add_nonneg ht₁ ht₂)]
    exact (intervalIntegral.integral_add_adjacent_intervals (hf_int 0 t₂)
      (hf_int t₂ (t₁ + t₂))).symm
  have hleft : ∫ s in (0 : ℝ)..t₂, f s =
      Real.exp (-(χ * t₁)) • diagSysWIntegral hε C hC α χ t₂ v₀ := by
    have hfun : f = fun s ↦ Real.exp (-(χ * t₁)) •
        ((α * Real.exp (-(χ * (t₂ - s))) * Real.exp (-(α * s))) • fullOp hε C hC s v₀) := by
      ext1 s; dsimp only [f]; rw [smul_smul]; congr 1
      rw [show Real.exp (-(χ * (t₁ + t₂ - s))) =
          Real.exp (-(χ * t₁)) * Real.exp (-(χ * (t₂ - s))) by rw [← Real.exp_add]; congr 1; ring]
      ring
    rw [hfun, intervalIntegral.integral_smul, intervalIntegral.integral_of_le ht₂]; rfl
  have hright : ∫ s in t₂..(t₁ + t₂), f s =
      diagSysWIntegral hε C hC α χ t₁ (Real.exp (-(α * t₂)) • fullOp hε C hC t₂ v₀) := by
    have hshift := intervalIntegral.integral_comp_add_right f t₂ (a := 0) (b := t₁)
    rw [zero_add] at hshift
    rw [← hshift, intervalIntegral.integral_of_le ht₁]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    dsimp only [f]
    rw [fullOp_add_apply hε C hC hr.1.le ht₂ v₀, map_smul, smul_smul]; congr 1
    rw [show Real.exp (-(α * (r + t₂))) = Real.exp (-(α * r)) * Real.exp (-(α * t₂)) by
      rw [← Real.exp_add]; congr 1; ring, show t₁ + t₂ - (r + t₂) = t₁ - r by ring]; ring
  rw [hsplit, hleft, hright]

/-- Diagonal semigroup `{T_{𝒜_y}(t)}_{t ≥ 0}` (`(4.5)`, `Magal-article.tex:1183-1208`) on
`SystemSpace`. -/
def diagSysSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) : StronglyContinuousSemigroup SystemSpace where
  toFun t := diagSysCLM hε C hC γ α χ t
  map_zero' := by
    ext1 x; rw [diagSysCLM_apply]
    simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_mul, one_smul,
      fullOp_zero, ContinuousLinearMap.id_apply]
    dsimp only [diagSysWIntegral]; rw [Set.Ioc_self, setIntegral_empty, add_zero, sysMk_eta]
  map_add' t₁ t₂ := by
    ext1 x; simp only [ContinuousLinearMap.comp_apply, diagSysCLM_apply]
    apply systemSpace_ext
    · simp only [sysU_sysMk, NNReal.coe_add, mul_add, neg_add, Real.exp_add, mul_assoc]
    · simp only [sysV_sysMk, NNReal.coe_add, mul_add, neg_add, Real.exp_add,
        fullOp_add_apply hε C hC t₁.coe_nonneg t₂.coe_nonneg, map_smul, smul_smul]
    · simp only [sysW_sysMk, sysV_sysMk, NNReal.coe_add]
      rw [diagSysWIntegral_add hε C hC α χ t₁.coe_nonneg t₂.coe_nonneg (sysV x),
        show Real.exp (-(χ * ((t₁ : ℝ) + (t₂ : ℝ)))) • sysW x =
          Real.exp (-(χ * (t₁ : ℝ))) • (Real.exp (-(χ * (t₂ : ℝ))) • sysW x) by
            rw [smul_smul, ← Real.exp_add]; congr 2; ring, smul_add]
      abel
  continuousAt_zero' x := by
    have hcg : Continuous (fun s : ℝ ↦
        (α * Real.exp ((χ - α) * s)) • fullOp hε C hC s (sysV x)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id'))).smul (continuous_fullOp_apply hε C hC (sysV x))
    have hci : Continuous (fun t : ℝ ↦ Real.exp (-(χ * t)) • ∫ s in (0 : ℝ)..t,
        (α * Real.exp ((χ - α) * s)) • fullOp hε C hC s (sysV x)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id').neg).smul
        (intervalIntegral.continuous_primitive
          (fun a b ↦ hcg.intervalIntegrable (μ := volume) a b) 0)
    have hw2 : Continuous (fun t : ℝ ↦ diagSysWIntegral hε C hC α χ t (sysV x)) := by
      rw [show (fun t : ℝ ↦ diagSysWIntegral hε C hC α χ t (sysV x)) = fun t ↦
          if 0 ≤ t then Real.exp (-(χ * t)) • ∫ s in (0 : ℝ)..t,
            (α * Real.exp ((χ - α) * s)) • fullOp hε C hC s (sysV x) else 0 by
        ext1 t; split_ifs with ht <;> dsimp only [diagSysWIntegral]
        · rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_smul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [smul_smul]; congr 1; rw [mul_assoc α, ← exp_sub_mul_exp χ α t s]; ring
        · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge ht)), setIntegral_empty]]
      refine Continuous.if (fun t ht ↦ ?_) hci continuous_const
      rw [show ({x : ℝ | 0 ≤ x} : Set ℝ) = Set.Ici 0 from rfl,
        frontier_Ici, Set.mem_singleton_iff] at ht
      subst ht; simp
    have hcont : Continuous (fun t : ℝ ↦ diagSysCLM hε C hC γ α χ t x) := by
      simp_rw [diagSysCLM_apply]
      exact (WithLp.prod_continuous_toLp 1 ℝ (WithLp 1 (L1R2 × L1R2))).comp
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id').neg).mul
          continuous_const).prodMk ((WithLp.prod_continuous_toLp 1 L1R2 L1R2).comp
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id').neg).smul
              (continuous_fullOp_apply hε C hC (sysV x))).prodMk
              (((Real.continuous_exp.comp (continuous_const.mul continuous_id').neg).smul
                continuous_const).add hw2))))
    exact (hcont.continuousAt (x := ((0 : ℝ≥0) : ℝ))).comp continuous_subtype_val.continuousAt

/-- Real-time diagonal semigroup operator `T_{𝒜_y}(t)` (`t ≤ 0` extended as `id`). -/
def diagSysOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ t : ℝ) : SystemSpace →L[ℝ] SystemSpace :=
  (diagSysSemigroup hε C hC γ α χ).realOperator t

theorem diagSysOp_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ t : ℝ) :
    diagSysOp hε C hC γ α χ t = (diagSysSemigroup hε C hC γ α χ).realOperator t := (rfl)

@[simp]
theorem diagSysOp_zero {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) :
    diagSysOp hε C hC γ α χ 0 = ContinuousLinearMap.id ℝ SystemSpace :=
  (diagSysSemigroup hε C hC γ α χ).realOperator_zero

theorem diagSysOp_of_nonpos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    diagSysOp hε C hC γ α χ t = ContinuousLinearMap.id ℝ SystemSpace :=
  (diagSysSemigroup hε C hC γ α χ).realOperator_of_nonpos ht

@[simp]
theorem sysU_diagSysOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : SystemSpace) :
    sysU (diagSysOp hε C hC γ α χ t x) = Real.exp (-(γ * t)) * sysU x := by
  rw [diagSysOp_def, StronglyContinuousSemigroup.realOperator_def]
  change sysU (diagSysCLM hε C hC γ α χ (t.toNNReal : ℝ) x) = _
  rw [Real.coe_toNNReal t ht, diagSysCLM_apply, sysU_sysMk]

@[simp]
theorem sysV_diagSysOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : SystemSpace) :
    sysV (diagSysOp hε C hC γ α χ t x) = Real.exp (-(α * t)) • fullOp hε C hC t (sysV x) := by
  rw [diagSysOp_def, StronglyContinuousSemigroup.realOperator_def]
  change sysV (diagSysCLM hε C hC γ α χ (t.toNNReal : ℝ) x) = _
  rw [Real.coe_toNNReal t ht, diagSysCLM_apply, sysV_sysMk]

@[simp]
theorem sysW_diagSysOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (γ α χ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : SystemSpace) :
    sysW (diagSysOp hε C hC γ α χ t x) =
      Real.exp (-(χ * t)) • sysW x +
        ∫ s in Set.Ioc (0 : ℝ) t,
          (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) •
            fullOp hε C hC s (sysV x) := by
  rw [diagSysOp_def, StronglyContinuousSemigroup.realOperator_def]
  change sysW (diagSysCLM hε C hC γ α χ (t.toNNReal : ℝ) x) = _
  rw [Real.coe_toNNReal t ht, diagSysCLM_apply, sysW_sysMk]; rfl

private lemma diagSysGen_le_generator {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (γ α χ : ℝ) :
    diagSysGen hε C hC γ α χ ≤ (diagSysSemigroup hε C hC γ α χ).generator := by
  refine (diagSysSemigroup hε C hC γ α χ).le_generator_of_forall_tendsto fun x ↦ ?_
  have hx_mem : sysV x.1 ∈ (diffGen ε).domain :=
    (mem_diagSysGen_domain_iff hε C hC γ α χ x.1).mp x.2
  have hU_tend : Tendsto (fun t : ℝ ↦ (1 / t) • (Real.exp (-(γ * t)) * sysU x.1 - sysU x.1))
      (𝓝[>] 0) (𝓝 (-γ * sysU x.1)) :=
    (by simpa using (hasDerivAt_exp_neg_mul γ 0).mul_const (sysU x.1) :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-(γ * t)) * sysU x.1) (-γ * sysU x.1) 0)
      |>.tendsto_slope_zero_right.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t _; simp [smul_eq_mul])
  have hV_tend : Tendsto (fun t : ℝ ↦ (1 / t) •
      (Real.exp (-(α * t)) • fullOp hε C hC t (sysV x.1) - sysV x.1))
      (𝓝[>] 0) (𝓝 (diffConvGen hε C hC
        ⟨sysV x.1, mem_diffConvGen_of_mem hε C hC hx_mem⟩ - α • sysV x.1)) := by
    have hv_mem : sysV x.1 ∈ (fullSemigroup hε C hC).domain := by
      rw [← StronglyContinuousSemigroup.generator_domain, fullSemigroup_generator hε C hC,
        diffConvGen_domain_eq hε C hC]
      exact hx_mem
    have hlim_gen := linearPMap_apply_congr (fullSemigroup_generator hε C hC) rfl
      (by rw [StronglyContinuousSemigroup.generator_domain]; exact hv_mem)
      (mem_diffConvGen_of_mem hε C hC hx_mem)
    have hd_prod : HasDerivWithinAt
        (fun t : ℝ ↦ Real.exp (-(α * t)) • fullOp hε C hC t (sysV x.1))
        (diffConvGen hε C hC ⟨sysV x.1, mem_diffConvGen_of_mem hε C hC hx_mem⟩ -
          α • sysV x.1) (Set.Ici 0) 0 :=
      (((hasDerivAt_exp_neg_mul α 0).hasDerivWithinAt.smul
        ((fullSemigroup hε C hC).realOperator_hasDerivWithinAt_zero
          ⟨sysV x.1, hv_mem⟩)).congr_deriv (by
        simp only [mul_zero, neg_zero, Real.exp_zero, one_smul,
          StronglyContinuousSemigroup.realOperator_zero, ContinuousLinearMap.id_apply, hlim_gen]
        rw [mul_one, neg_smul]; module)).congr
          (fun s _ ↦ by dsimp [Pi.smul_apply]; rw [fullOp_def])
          (by dsimp [Pi.smul_apply]; rw [fullOp_def])
    refine ((hasDerivWithinAt_iff_tendsto_slope'
      (Set.notMem_Ioi.mpr le_rfl : (0 : ℝ) ∉ Set.Ioi 0)).mp
        (hd_prod.mono Set.Ioi_subset_Ici_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_module, one_div]
  have hW_tend : Tendsto (fun t : ℝ ↦ (1 / t) •
      (Real.exp (-(χ * t)) • sysW x.1 + diagSysWIntegral hε C hC α χ t (sysV x.1) - sysW x.1))
      (𝓝[>] 0) (𝓝 (α • sysV x.1 - χ • sysW x.1)) := by
    let g : ℝ → L1R2 := fun s ↦ (α * Real.exp ((χ - α) * s)) • fullOp hε C hC s (sysV x.1)
    have hg_cont : Continuous g :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id'))).smul (continuous_fullOp_apply hε C hC (sysV x.1))
    have hprod := (by simpa using (hasDerivAt_exp_neg_mul χ 0).hasDerivWithinAt :
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-(χ * t))) (-χ) (Set.Ici 0) 0).smul
        (by simpa [g] using (intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable 0 0) (hg_cont.stronglyMeasurableAtFilter _ _)
          hg_cont.continuousAt).hasDerivWithinAt (s := Set.Ici (0 : ℝ)))
    simp only [mul_zero, neg_zero, Real.exp_zero, one_smul, intervalIntegral.integral_same,
      smul_zero, add_zero] at hprod
    have hd_int : HasDerivWithinAt (fun t : ℝ ↦ diagSysWIntegral hε C hC α χ t (sysV x.1))
        (α • sysV x.1) (Set.Ici 0) 0 := by
      refine hprod.congr (fun t (ht : 0 ≤ t) ↦ ?_) (by simp [diagSysWIntegral])
      change diagSysWIntegral hε C hC α χ t (sysV x.1) =
        Real.exp (-(χ * t)) • ∫ s in (0 : ℝ)..t, g s
      dsimp only [diagSysWIntegral]
      rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [g]; rw [smul_smul]; congr 1; rw [mul_assoc α, ← exp_sub_mul_exp χ α t s]; ring
    have hsum : HasDerivWithinAt (fun t : ℝ ↦
        Real.exp (-(χ * t)) • sysW x.1 + diagSysWIntegral hε C hC α χ t (sysV x.1))
        (α • sysV x.1 - χ • sysW x.1) (Set.Ici 0) 0 :=
      (((by simpa using ((hasDerivAt_exp_neg_mul χ 0).smul_const (sysW x.1)).hasDerivWithinAt :
        HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-(χ * t)) • sysW x.1) ((-χ) • sysW x.1)
          (Set.Ici 0) 0)).add hd_int).congr_deriv (by module)
    refine ((hasDerivWithinAt_iff_tendsto_slope'
      (Set.notMem_Ioi.mpr le_rfl : (0 : ℝ) ∉ Set.Ioi 0)).mp
        (hsum.mono Set.Ioi_subset_Ici_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_module, one_div, diagSysWIntegral]
  have hmk : Tendsto (fun t : ℝ ↦ sysMk
      ((1 / t) • (Real.exp (-(γ * t)) * sysU x.1 - sysU x.1))
      ((1 / t) • (Real.exp (-(α * t)) • fullOp hε C hC t (sysV x.1) - sysV x.1))
      ((1 / t) • (Real.exp (-(χ * t)) • sysW x.1 + diagSysWIntegral hε C hC α χ t (sysV x.1) -
        sysW x.1)))
      (𝓝[>] 0) (𝓝 (diagSysGen hε C hC γ α χ x)) := by
    have hcmk : Continuous (fun p : ℝ × L1R2 × L1R2 ↦ sysMk p.1 p.2.1 p.2.2) :=
      (WithLp.prod_continuous_toLp 1 ℝ (WithLp 1 (L1R2 × L1R2))).comp
        (continuous_fst.prodMk ((WithLp.prod_continuous_toLp 1 L1R2 L1R2).comp continuous_snd))
    rw [show diagSysGen hε C hC γ α χ x = sysMk (-γ * sysU x.1)
        (diffConvGen hε C hC ⟨sysV x.1, mem_diffConvGen_of_mem hε C hC hx_mem⟩ - α • sysV x.1)
        (α • sysV x.1 - χ • sysW x.1) by apply systemSpace_ext <;> simp]
    have hp := hU_tend.prodMk (hV_tend.prodMk hW_tend)
    rw [← nhds_prod_eq, ← nhds_prod_eq] at hp
    exact hcmk.continuousAt.tendsto.comp hp
  refine hmk.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change sysMk _ _ _ = (1 / t) • ((diagSysSemigroup hε C hC γ α χ).realOperator t x.1 - x.1)
  rw [← diagSysOp_def]; apply systemSpace_ext
  · rw [sysU_sysMk, sysU_smul, sysU_sub, sysU_diagSysOp hε C hC γ α χ ht.le x.1]; rfl
  · rw [sysV_sysMk, sysV_smul, sysV_sub, sysV_diagSysOp hε C hC γ α χ ht.le x.1]
  · rw [sysW_sysMk, sysW_smul, sysW_sub, sysW_diagSysOp hε C hC γ α χ ht.le x.1]; rfl

/-- Generator identification (`Magal-article.tex:1183-1208`): the generator of `diagSysSemigroup`
equals `diagSysGen`. -/
theorem diagSysSemigroup_generator {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (γ α χ : ℝ) :
    (diagSysSemigroup hε C hC γ α χ).generator = diagSysGen hε C hC γ α χ := by
  let S := diagSysSemigroup hε C hC γ α χ
  obtain ⟨ωS, _, hbS⟩ := S.existsGrowthBound
  let μ : ℝ := max (max (-γ) (max (-α) (-χ))) (max ωS 0) + 1
  have hμ_γ : 0 < μ + γ := by
    have := (le_max_left (-γ) (max (-α) (-χ))).trans (le_max_left _ (max ωS 0))
    dsimp only [μ]; linarith
  have hμ_α : 0 < μ + α := by
    have := ((le_max_left (-α) (-χ)).trans (le_max_right (-γ) _)).trans (le_max_left _ (max ωS 0))
    dsimp only [μ]; linarith
  have hμ_χ : 0 < μ + χ := by
    have := ((le_max_right (-α) (-χ)).trans (le_max_right (-γ) _)).trans
      (le_max_left _ (max ωS 0))
    dsimp only [μ]; linarith
  have hμ_S : ωS < μ := by
    have := (le_max_left ωS 0).trans (le_max_right (max (-γ) (max (-α) (-χ))) _)
    dsimp only [μ]; linarith
  have hres_full : μ + α ∈ LinearPMap.resolventSet (diffConvGen hε C hC) := by
    rw [← fullSemigroup_generator hε C hC]
    exact (fullSemigroup hε C hC).mem_resolventSet_generator
      (fullSemigroup_hasGrowthBound hε C hC) hμ_α
  let Rf := LinearPMap.resolvent (diffConvGen hε C hC) (μ + α)
  let Ru := (μ + γ)⁻¹ • sysUL
  let Rv := Rf.comp sysVL
  let Rw := (μ + χ)⁻¹ • (sysWL + α • Rv)
  let e₂ := (WithLp.prodContinuousLinearEquiv 1 ℝ L1R2 L1R2).symm.toContinuousLinearMap
  let R :=
    ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (WithLp 1 (L1R2 × L1R2))).symm.toContinuousLinearMap)
      |>.comp (Ru.prod (e₂.comp (Rv.prod Rw)))
  have hR_mem : ∀ y : SystemSpace, R y ∈ (diagSysGen hε C hC γ α χ).domain := fun y ↦ by
    rw [mem_diagSysGen_domain_iff]; change Rf (sysV y) ∈ (diffGen ε).domain
    rw [← diffConvGen_domain_eq hε C hC]; exact LinearPMap.resolvent_mem_domain hres_full (sysV y)
  have hR_is : LinearPMap.IsResolventAt (diagSysGen hε C hC γ α χ) μ R := by
    refine ⟨hR_mem, fun y ↦ ?_, fun x ↦ ?_⟩
    · apply systemSpace_ext
      · rw [sysU_sub, sysU_smul, diagSysGen_apply_u]
        change μ * ((μ + γ)⁻¹ * sysU y) - -γ * ((μ + γ)⁻¹ * sysU y) = sysU y
        field_simp [hμ_γ.ne']; ring
      · rw [sysV_sub, sysV_smul, diagSysGen_apply_v]
        have hdom_v := LinearPMap.resolvent_mem_domain hres_full (sysV y)
        have hdom_R : sysV (R y) ∈ (diffConvGen hε C hC).domain :=
          mem_diffConvGen_of_mem hε C hC ((mem_diagSysGen_domain_iff hε C hC γ α χ (R y)).mp
            (hR_mem y))
        rw [linearPMap_apply_congr rfl (rfl : sysV (R y) = Rf (sysV y)) hdom_R hdom_v]
        change μ • Rf (sysV y) - (diffConvGen hε C hC ⟨Rf (sysV y), hdom_v⟩ - α • Rf (sysV y)) = _
        have hleft := LinearPMap.smul_sub_apply_resolvent hres_full (sysV y)
        rw [add_smul] at hleft
        exact (by abel : μ • Rf (sysV y) - (diffConvGen hε C hC ⟨Rf (sysV y), hdom_v⟩ -
          α • Rf (sysV y)) = μ • Rf (sysV y) + α • Rf (sysV y) -
          diffConvGen hε C hC ⟨Rf (sysV y), hdom_v⟩).trans hleft
      · rw [sysW_sub, sysW_smul, diagSysGen_apply_w]
        change μ • ((μ + χ)⁻¹ • (sysW y + α • Rf (sysV y))) -
            (α • Rf (sysV y) - χ • ((μ + χ)⁻¹ • (sysW y + α • Rf (sysV y)))) = _
        rw [show μ • ((μ + χ)⁻¹ • (sysW y + α • Rf (sysV y))) -
              (α • Rf (sysV y) - χ • ((μ + χ)⁻¹ • (sysW y + α • Rf (sysV y)))) =
            ((μ + χ) * (μ + χ)⁻¹) • (sysW y + α • Rf (sysV y)) - α • Rf (sysV y) by module,
          mul_inv_cancel₀ hμ_χ.ne', one_smul, add_sub_cancel_right]
    · have hRv_x : Rf (sysV (μ • x.1 - diagSysGen hε C hC γ α χ x)) = sysV x.1 := by
        rw [sysV_sub, sysV_smul, diagSysGen_apply_v]
        have hx_v : sysV x.1 ∈ (diffConvGen hε C hC).domain :=
          mem_diffConvGen_of_mem hε C hC ((mem_diagSysGen_domain_iff hε C hC γ α χ x.1).mp x.2)
        rw [linearPMap_apply_congr rfl rfl _ hx_v,
          show μ • sysV x.1 - (diffConvGen hε C hC ⟨sysV x.1, hx_v⟩ - α • sysV x.1) =
            (μ + α) • sysV x.1 - diffConvGen hε C hC ⟨sysV x.1, hx_v⟩ by module]
        exact LinearPMap.resolvent_smul_sub_apply hres_full ⟨sysV x.1, hx_v⟩
      apply systemSpace_ext
      · change (μ + γ)⁻¹ * sysU (μ • x.1 - diagSysGen hε C hC γ α χ x) = _
        rw [sysU_sub, sysU_smul, diagSysGen_apply_u,
          show (μ + γ)⁻¹ * (μ * sysU x.1 - -γ * sysU x.1) =
            ((μ + γ)⁻¹ * (μ + γ)) * sysU x.1 by ring, inv_mul_cancel₀ hμ_γ.ne', one_mul]
      · exact hRv_x
      · change (μ + χ)⁻¹ • (sysW (μ • x.1 - diagSysGen hε C hC γ α χ x) +
            α • Rf (sysV (μ • x.1 - diagSysGen hε C hC γ α χ x))) = _
        rw [hRv_x, sysW_sub, sysW_smul, diagSysGen_apply_w,
          show (μ + χ)⁻¹ • (μ • sysW x.1 - (α • sysV x.1 - χ • sysW x.1) + α • sysV x.1) =
            ((μ + χ)⁻¹ * (μ + χ)) • sysW x.1 by module, inv_mul_cancel₀ hμ_χ.ne', one_smul]
  exact (LinearPMap.eq_of_le_of_mem_resolventSet (diagSysGen_le_generator hε C hC γ α χ)
    hR_is.mem_resolventSet (S.mem_resolventSet_generator hbS hμ_S)).symm

/-- For every `ω > -min γ (min α χ)`, `diagSysSemigroup` has a growth bound `(ω, 1 + |α| / δ)`
with `δ = min (ω + γ) (min (ω + α) (ω + χ)) > 0`. -/
theorem diagSysSemigroup_hasGrowthBound_of_gt {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {γ α χ ω : ℝ} (hω : -min γ (min α χ) < ω) :
    let δ : ℝ := min (ω + γ) (min (ω + α) (ω + χ))
    (diagSysSemigroup hε C hC γ α χ).HasGrowthBound ω (1 + |α| / δ) := by
  intro δ
  have hδγ : δ ≤ ω + γ := min_le_left _ _
  have hδα : δ ≤ ω + α := (min_le_right _ _).trans (min_le_left _ _)
  have hδχ : δ ≤ ω + χ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < δ := by
    have h1 := (neg_le_neg (min_le_left γ (min α χ))).trans_lt hω
    have h2 := (neg_le_neg ((min_le_right γ (min α χ)).trans (min_le_left α χ))).trans_lt hω
    have h3 := (neg_le_neg ((min_le_right γ (min α χ)).trans (min_le_right α χ))).trans_lt hω
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg α) hδ.le)) fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [← diagSysOp_def, norm_systemSpace_eq, sysU_diagSysOp hε C hC γ α χ ht,
    sysV_diagSysOp hε C hC γ α χ ht, sysW_diagSysOp hε C hC γ α χ ht]
  have hu : |Real.exp (-(γ * t)) * sysU x| ≤ Real.exp (ω * t) * |sysU x| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [ht, hδγ, hδ])) (abs_nonneg _)
  have hv : ‖Real.exp (-(α * t)) • fullOp hε C hC t (sysV x)‖ ≤ Real.exp (ω * t) * ‖sysV x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (norm_fullOp_apply_le hε C hC t (sysV x))
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [ht, hδα, hδ])) (norm_nonneg _))
  have hw1 : ‖Real.exp (-(χ * t)) • sysW x‖ ≤ Real.exp (ω * t) * ‖sysW x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht, hδχ, hδ]))
      (norm_nonneg _)
  have hw2 : ‖∫ s in Set.Ioc (0 : ℝ) t,
      (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) • fullOp hε C hC s (sysV x)‖ ≤
      (|α| / δ) * Real.exp (ω * t) * ‖sysV x‖ := by
    have hte : t * Real.exp (-(δ * t)) ≤ δ⁻¹ := by
      have hexp' : δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
      calc t * Real.exp (-(δ * t)) = (δ * t) * (δ⁻¹ * (Real.exp (δ * t))⁻¹) := by
            rw [Real.exp_neg]; field_simp [hδ.ne']
        _ ≤ Real.exp (δ * t) * (δ⁻¹ * (Real.exp (δ * t))⁻¹) := by gcongr
        _ = δ⁻¹ := by field_simp [(Real.exp_pos (δ * t)).ne']
    have hle : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        ‖(α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) • fullOp hε C hC s (sysV x)‖ ≤
          (|α| * Real.exp (ω * t - δ * t)) * ‖sysV x‖ := fun s hs ↦ by
      have hexp : Real.exp (-(χ * (t - s))) * Real.exp (-(α * s)) ≤
          Real.exp (ω * t - δ * t) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, sub_nonneg.mpr hs.2, hδχ, hδα])
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _), mul_assoc |α|]
      exact (mul_le_mul_of_nonneg_left (norm_fullOp_apply_le hε C hC s (sysV x))
        (by positivity)).trans (by gcongr)
    have hint := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 t)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hle
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht] at hint
    calc ‖∫ s in Set.Ioc (0 : ℝ) t,
          (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) • fullOp hε C hC s (sysV x)‖
        ≤ (|α| * Real.exp (ω * t - δ * t)) * ‖sysV x‖ * t := hint
      _ = |α| * (t * Real.exp (-(δ * t))) * Real.exp (ω * t) * ‖sysV x‖ := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ |α| * δ⁻¹ * Real.exp (ω * t) * ‖sysV x‖ := by gcongr
      _ = (|α| / δ) * Real.exp (ω * t) * ‖sysV x‖ := by rw [div_eq_mul_inv]
  have hw := (norm_add_le _ _).trans (add_le_add hw1 hw2)
  have hnorm_v : ‖sysV x‖ ≤ |sysU x| + ‖sysV x‖ + ‖sysW x‖ := by
    linarith [abs_nonneg (sysU x), norm_nonneg (sysW x)]
  have hc : 0 ≤ (|α| / δ) * Real.exp (ω * t) := by positivity
  rw [norm_systemSpace_eq x]
  nlinarith [mul_le_mul_of_nonneg_left hnorm_v hc]

/-- Uniform growth bound of `diagSysSemigroup`: `ω₀(T_{𝒜_y}) ≤ -min(γ, α, χ)`. -/
theorem diagSysSemigroup_growthBound_le {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (γ α χ : ℝ) :
    (diagSysSemigroup hε C hC γ α χ).growthBound ≤ ((-min γ (min α χ) : ℝ) : EReal) :=
  EReal.le_of_forall_lt_iff_le.mp fun _ hω ↦
    StronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound
      (diagSysSemigroup_hasGrowthBound_of_gt hε C hC (EReal.coe_lt_coe_iff.mp hω))

/-- Essential growth bound of `diagSysSemigroup`: `ω_ess(T_{𝒜_y}) ≤ -min(γ, α, χ)`. -/
theorem diagSysSemigroup_essentialGrowthBound_le {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (γ α χ : ℝ) :
    (diagSysSemigroup hε C hC γ α χ).essentialGrowthBound ≤ ((-min γ (min α χ) : ℝ) : EReal) :=
  ((diagSysSemigroup hε C hC γ α χ).essentialGrowthBound_le_growthBound).trans
    (diagSysSemigroup_growthBound_le hε C hC γ α χ)

/-- Positivity of `diagSysOp`: for `0 ≤ α` and `0 ≤ t`, `T_{𝒜_y}(t)(X₊) ⊆ X₊`. -/
theorem diagSysOp_mapsTo_posCone {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {γ α χ t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    MapsTo (diagSysOp hε C hC γ α χ t) (systemPosCone : Set SystemSpace)
      (systemPosCone : Set SystemSpace) := by
  intro x hx
  rw [mem_systemPosCone_coe_iff] at hx ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [sysU_diagSysOp hε C hC γ α χ ht]; exact mul_nonneg (Real.exp_pos _).le hx.1
  · rw [sysV_diagSysOp hε C hC γ α χ ht]
    exact l1PosCone.smul_mem (Real.exp_pos _) (th3_12 hε C hC hx.2.1 ht)
  · rw [sysW_diagSysOp hε C hC γ α χ ht]
    refine l1PosCone.add_mem (l1PosCone.smul_mem (Real.exp_pos _) hx.2.2) ?_
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [Set.Ioc_self, setIntegral_empty]; exact (mem_l1PosCone_iff 0).mpr le_rfl
    · rcases hα.eq_or_lt with rfl | _
      · simp only [zero_mul, zero_smul, integral_zero]; exact (mem_l1PosCone_iff 0).mpr le_rfl
      · let g : ℝ → L1R2 := fun s ↦
          (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) • fullOp hε C hC s (sysV x)
        have hg_int : IntegrableOn g (Set.Ioc 0 t) (volume : Measure ℝ) :=
          ((continuous_diagSysIntegrand hε C hC α χ t (sysV x)).continuousOn.integrableOn_Icc
            (a := 0) (b := t)).mono_set Set.Ioc_subset_Icc_self
        have havg : (⨍ s in Set.Ioc (0 : ℝ) t, g s ∂volume) ∈ (l1PosCone : Set L1R2) := by
          refine l1PosCone.convex.set_average_mem isClosed_l1PosCone
            (by rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.mpr ht_pos).ne')
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne) ?_ hg_int
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s (hs : s ∈ Set.Ioc 0 t)
          exact l1PosCone.smul_mem (by positivity) (th3_12 hε C hC hx.2.1 hs.1.le)
        rw [show (∫ s in Set.Ioc (0 : ℝ) t, (α * Real.exp (-(χ * (t - s))) * Real.exp (-(α * s))) •
            fullOp hε C hC s (sysV x)) = t • ⨍ s in Set.Ioc (0 : ℝ) t, g s ∂volume by
          rw [setAverage_eq, Real.volume_real_Ioc_of_le ht_pos.le, sub_zero, smul_smul,
            mul_inv_cancel₀ ht_pos.ne', one_smul]]
        exact l1PosCone.smul_mem ht_pos havg

/-! ### Section 3: Compact coupling operator `𝒞_y` -/

/-- Bounded linear finite-rank coupling operator `𝒞_y` (`Magal-article.tex:1209-1221`). -/
def compactCouplingOp (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ χ : ℝ) :
    SystemSpace →L[ℝ] SystemSpace :=
  let uP : SystemSpace →L[ℝ] ℝ := χ • l1Mass.comp sysWL
  let vP : SystemSpace →L[ℝ] L1R2 := (γ • sysUL).smulRight (homeGaussianLp σ hσ y)
  let p2 :=
    ((WithLp.prodContinuousLinearEquiv 1 ℝ L1R2 L1R2).symm.toContinuousLinearMap).comp
      (vP.prod (0 : SystemSpace →L[ℝ] L1R2))
  ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (WithLp 1 (L1R2 × L1R2))).symm.toContinuousLinearMap)
    |>.comp (uP.prod p2)

@[simp]
theorem compactCouplingOp_apply (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ χ : ℝ) (x : SystemSpace) :
    compactCouplingOp σ hσ y γ χ x =
      sysMk (χ * l1Mass (sysW x)) ((γ * sysU x) • homeGaussianLp σ hσ y) 0 := (rfl)

/-- `compactCouplingOp` has rank at most `2` and is therefore a compact linear operator. -/
theorem isCompactOperator_compactCouplingOp (σ : ℝ) (hσ : 0 < σ) (y : R2) (γ χ : ℝ) :
    IsCompactOperator (compactCouplingOp σ hσ y γ χ) := by
  let B : SystemSpace →ₗ[ℝ] SystemSpace := compactCouplingOp σ hσ y γ χ
  let e₁ : SystemSpace := sysMk 1 0 0
  let e₂ : SystemSpace := sysMk 0 (homeGaussianLp σ hσ y) 0
  have hle : LinearMap.range B ≤ Submodule.span ℝ ({e₁, e₂} : Set SystemSpace) := by
    rintro _ ⟨x, rfl⟩
    change compactCouplingOp σ hσ y γ χ x ∈ Submodule.span ℝ ({e₁, e₂} : Set SystemSpace)
    rw [show compactCouplingOp σ hσ y γ χ x =
        (χ * l1Mass (sysW x)) • e₁ + (γ * sysU x) • e₂ by
      rw [compactCouplingOp_apply]; apply systemSpace_ext <;> simp [e₁, e₂]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact ((LinearMap.hasFiniteRange_iff_range.mpr (Submodule.FG.of_le
    (Submodule.fg_span (Set.toFinite ({e₁, e₂} : Set SystemSpace))) hle)).isCompactOperator)

/-- Positivity of `compactCouplingOp`: for `0 ≤ γ` and `0 ≤ χ`, `𝒞_y(X₊) ⊆ X₊`. -/
theorem compactCouplingOp_mapsTo_posCone (σ : ℝ) (hσ : 0 < σ) (y : R2) {γ χ : ℝ}
    (hγ : 0 ≤ γ) (hχ : 0 ≤ χ) :
    MapsTo (compactCouplingOp σ hσ y γ χ) (systemPosCone : Set SystemSpace)
      (systemPosCone : Set SystemSpace) := by
  intro x hx
  rw [mem_systemPosCone_coe_iff] at hx
  rw [mem_systemPosCone_coe_iff, compactCouplingOp_apply, sysU_sysMk, sysV_sysMk, sysW_sysMk]
  refine ⟨mul_nonneg hχ (l1Mass_nonneg_of_mem hx.2.2), ?_, (mem_l1PosCone_iff 0).mpr le_rfl⟩
  rcases (mul_nonneg hγ hx.1).eq_or_lt with h0 | hpos
  · rw [← h0, zero_smul]; exact (mem_l1PosCone_iff 0).mpr le_rfl
  · exact l1PosCone.smul_mem hpos (homeGaussianLp_mem_pos hσ y)

end Papers.arxiv_2309_17030

end
