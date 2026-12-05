module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.MainConvergence
public import Papers.arxiv_2306_14235.TrafficApplications

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Constrained BPR Network Design and Signal Control Witnesses for `arXiv:2306.14235`

This module constructs an explicit strictly constrained BPR transportation network design instance
`bprData : ProblemData Unit (fun _ ↦ Fin 2) (Fin 2)` (Sections 4.1–4.2 and 4.4) satisfying all
assumptions `(U1)–(U2)` and `(L1)–(L6)`, `C¹`/`C²` regularity, and lower-level convexity, and
instantiates `constrained_convergence` non-vacuously (`constrained_convergence_nonvacuous`) on
`bprData.C ≠ Set.univ`. It also proves nonemptiness of the traffic signal control polyhedron
`trafficControlSet` (Section 4.3) under cyclic precedence and cycle-feasibility assumptions.
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace Matrix Topology ContDiff NNReal

section BPRDefinitions

/-- Link-use predicate for the two-link parallel BPR network design instance. -/
def bprUses (_ : Unit) (j a : Fin 2) : Prop := j = a

theorem bprUses_def (i : Unit) (j a : Fin 2) : bprUses i j a ↔ j = a := Iff.rfl

/-- Decidable relation instance for `bprUses`. -/
local instance instDecidableBprUses (i : Unit) (j a : Fin 2) : Decidable (bprUses i j a) :=
  inferInstanceAs (Decidable (j = a))

/-- Weighted path-link incidence matrix `Δ` for the unit-demand parallel BPR network. -/
def bprDelta : Matrix (Σ _ : Unit, Fin 2) (Fin 2) ℝ :=
  weightedIncidence bprUses (fun _ : Unit ↦ (1 : ℝ))

theorem bprDelta_def : bprDelta = weightedIncidence bprUses (fun _ ↦ (1 : ℝ)) := (rfl)

@[simp] theorem bprDelta_apply (i : Unit) (j a : Fin 2) :
    bprDelta ⟨i, j⟩ a = if j = a then 1 else 0 := by
  rw [bprDelta_def, weightedIncidence_apply]
  simp [bprUses_def]

theorem totalLinkFlow_bprDelta (h : LowerSpace Unit (fun _ ↦ Fin 2)) (a : Fin 2) :
    totalLinkFlow bprDelta h a = h.ofLp ⟨(), a⟩ := by
  rw [totalLinkFlow_apply, Fintype.sum_sigma, Fintype.sum_unique]
  simp [bprDelta_apply]

theorem bprDelta_nonneg (p : Σ _ : Unit, Fin 2) (a : Fin 2) : 0 ≤ bprDelta p a :=
  weightedIncidence_nonneg bprUses (fun _ ↦ zero_le_one) p a

/-- Free-flow travel time parameter `A_a = 1`. -/
def bprA (_ : Fin 2) : ℝ := 1

theorem bprA_def (a : Fin 2) : bprA a = 1 := (rfl)

@[simp] theorem bprA_apply (a : Fin 2) : bprA a = 1 := (rfl)

/-- BPR congestion coefficient `B_a = 1`. -/
def bprB (_ : Fin 2) : ℝ := 1

theorem bprB_def (a : Fin 2) : bprB a = 1 := (rfl)

@[simp] theorem bprB_apply (a : Fin 2) : bprB a = 1 := (rfl)

/-- Baseline link capacity `K_a = 2`. -/
def bprK (_ : Fin 2) : ℝ := 2

theorem bprK_def (a : Fin 2) : bprK a = 2 := (rfl)

@[simp] theorem bprK_apply (a : Fin 2) : bprK a = 2 := (rfl)

/-- Quadratic link capacity investment cost `G_a(y_a) = y_a ^ 2`. -/
def bprInvest (_ : Fin 2) (r : ℝ) : ℝ := r ^ 2

theorem bprInvest_def (a : Fin 2) (r : ℝ) : bprInvest a r = r ^ 2 := (rfl)

@[simp] theorem bprInvest_apply (a : Fin 2) (r : ℝ) : bprInvest a r = r ^ 2 := (rfl)

/-- Investment weight `θ = 1`. -/
def bprTheta : ℝ := 1

theorem bprTheta_def : bprTheta = 1 := (rfl)

/-- Upper capacity expansion bound `u_a = 1`. -/
def bprCap (_ : Fin 2) : ℝ := 1

theorem bprCap_def (a : Fin 2) : bprCap a = 1 := (rfl)

@[simp] theorem bprCap_apply (a : Fin 2) : bprCap a = 1 := (rfl)

/-- Upper-level box constraint set `𝒞 = [0, 1]^2` for the BPR network design witness. -/
def bprC : Set (UpperSpace (Fin 2)) := networkDesignSet bprCap

theorem bprC_def : bprC = networkDesignSet bprCap := (rfl)

@[simp] theorem mem_bprC_iff (y : UpperSpace (Fin 2)) :
    y ∈ bprC ↔ ∀ a, 0 ≤ y.ofLp a ∧ y.ofLp a ≤ 1 := by
  simp [bprC_def]

/-- Open lower-level neighborhood `U_h = ℝ^2`. -/
def bprUh : Set (LowerSpace Unit (fun _ ↦ Fin 2)) := Set.univ

theorem bprUh_def : bprUh = Set.univ := (rfl)

/-- Open upper-level neighborhood `U_y = {y | ∀ a, -1 < y_a}` containing `[0, 1]^2`. -/
def bprUy : Set (UpperSpace (Fin 2)) := {y | ∀ a, -1 < y.ofLp a}

theorem bprUy_def : bprUy = {y : UpperSpace (Fin 2) | ∀ a, -1 < y.ofLp a} := (rfl)

@[simp] theorem mem_bprUy_iff (y : UpperSpace (Fin 2)) : y ∈ bprUy ↔ ∀ a, -1 < y.ofLp a :=
  Iff.rfl

theorem isOpen_bprUy : IsOpen bprUy := by
  have heq : bprUy = ⋂ a : Fin 2, {y : UpperSpace (Fin 2) | -1 < y.ofLp a} := by
    ext y; simp [bprUy_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ a)

theorem bprC_subset_bprUy : bprC ⊆ bprUy := fun y hy a ↦ by
  linarith [((mem_bprC_iff y).mp hy a).1]

theorem zero_mem_bprC : (0 : UpperSpace (Fin 2)) ∈ bprC := by
  rw [bprC_def, mem_networkDesignSet_iff]
  intro a; simp [bprCap_apply]

/-- Lower-level BPR routing potential `g(h, y)` for the network design witness. -/
noncomputable def bprG : JointSpace Unit (fun _ ↦ Fin 2) (Fin 2) → ℝ :=
  routingPotential bprDelta (bprLinkCost bprA bprB bprK)

theorem bprG_def : bprG = routingPotential bprDelta (bprLinkCost bprA bprB bprK) := (rfl)

/-- Upper-level BPR network design objective `f(h, y)` for the network design witness. -/
noncomputable def bprF (z : JointSpace Unit (fun _ ↦ Fin 2) (Fin 2)) : ℝ :=
  networkDesignObj bprDelta (fun a x r ↦ bprA a + bprB a * (x / (bprK a + r)) ^ 4)
    bprInvest bprTheta (fstLower z) (sndUpper z)

theorem bprF_def (z : JointSpace Unit (fun _ ↦ Fin 2) (Fin 2)) :
    bprF z = networkDesignObj bprDelta (fun a x r ↦ bprA a + bprB a * (x / (bprK a + r)) ^ 4)
      bprInvest bprTheta (fstLower z) (sndUpper z) := (rfl)

theorem bprG_eq (z : JointSpace Unit (fun _ ↦ Fin 2) (Fin 2)) :
    bprG z = ∑ a : Fin 2, ((fstLower z).ofLp ⟨(), a⟩ +
      (1 / 5 : ℝ) * (fstLower z).ofLp ⟨(), a⟩ ^ 5 / (2 + (sndUpper z).ofLp a) ^ 4) := by
  rw [bprG_def, routingPotential_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [totalLinkFlow_bprDelta]
  set x := (fstLower z).ofLp ⟨(), a⟩
  set d := 2 + (sndUpper z).ofLp a
  let F : ℝ → ℝ := fun u ↦ u + (1 / 5 : ℝ) * u ^ 5 / d ^ 4
  have hderiv : ∀ u ∈ Set.uIcc 0 x,
      HasDerivAt F (bprLinkCost bprA bprB bprK a u (sndUpper z)) u := fun u _ ↦ by
    have h1 : HasDerivAt F (1 + u ^ 4 / d ^ 4) u := by
      have hp := ((hasDerivAt_pow 5 u).const_mul (1 / 5 : ℝ)).div_const (d ^ 4)
      exact ((hasDerivAt_id u).add hp).congr_deriv (by ring)
    refine h1.congr_deriv ?_
    simp [bprLinkCost_apply, bprA_apply, bprB_apply, bprK_apply, d, div_pow]
  have hint : IntervalIntegrable (fun u ↦ bprLinkCost bprA bprB bprK a u (sndUpper z))
      MeasureTheory.volume 0 x := by
    have hc : Continuous (fun u ↦ bprLinkCost bprA bprB bprK a u (sndUpper z)) := by
      simp only [bprLinkCost_def, bprA_apply, bprB_apply, bprK_apply]
      exact continuous_const.add (continuous_const.mul ((continuous_id.div_const _).pow 4))
    exact hc.intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

theorem bprF_eq (z : JointSpace Unit (fun _ ↦ Fin 2) (Fin 2)) :
    bprF z = ∑ a : Fin 2, ((fstLower z).ofLp ⟨(), a⟩ +
      (fstLower z).ofLp ⟨(), a⟩ ^ 5 / (2 + (sndUpper z).ofLp a) ^ 4 +
      (sndUpper z).ofLp a ^ 2) := by
  rw [bprF_def, networkDesignObj_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [totalLinkFlow_bprDelta, bprA_apply, bprB_apply, bprK_apply, bprInvest_apply, bprTheta_def]
  rw [div_pow]
  ring

end BPRDefinitions

section BPRRegularityAndDerivatives

private noncomputable def bprXMap (a : Fin 2) :
    JointSpace Unit (fun _ ↦ Fin 2) (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj ⟨(), a⟩).comp fstLowerCLM

private noncomputable def bprYMap (a : Fin 2) :
    JointSpace Unit (fun _ ↦ Fin 2) (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp sndUpperCLM

private lemma bprXMap_apply (a : Fin 2) (z : JointSpace Unit (fun _ ↦ Fin 2) (Fin 2)) :
    bprXMap a z = (fstLower z).ofLp ⟨(), a⟩ := by
  simp [bprXMap]

private lemma bprYMap_apply (a : Fin 2) (z : JointSpace Unit (fun _ ↦ Fin 2) (Fin 2)) :
    bprYMap a z = (sndUpper z).ofLp a := by
  simp [bprYMap]

private lemma two_add_pos_of_mem_bprUy {y : UpperSpace (Fin 2)} (hy : y ∈ bprUy) (a : Fin 2) :
    0 < 2 + y.ofLp a := by
  linarith [(mem_bprUy_iff y).mp hy a]

theorem bprG_contDiffOn :
    ContDiffOn ℝ 2 bprG {z | fstLower z ∈ bprUh ∧ sndUpper z ∈ bprUy} := by
  rw [show bprG = fun z ↦ ∑ a : Fin 2, ((bprXMap a z) +
      (1 / 5 : ℝ) * (bprXMap a z) ^ 5 / (2 + bprYMap a z) ^ 4) from
    funext fun z ↦ by simp only [bprG_eq z, bprXMap_apply, bprYMap_apply]]
  refine ContDiffOn.sum fun a _ ↦ ?_
  have hx : ContDiffOn ℝ 2 (bprXMap a) {z | fstLower z ∈ bprUh ∧ sndUpper z ∈ bprUy} :=
    (bprXMap a).contDiff.contDiffOn
  have hy : ContDiffOn ℝ 2 (fun z ↦ 2 + bprYMap a z)
      {z | fstLower z ∈ bprUh ∧ sndUpper z ∈ bprUy} :=
    contDiffOn_const.add (bprYMap a).contDiff.contDiffOn
  refine hx.add ((contDiffOn_const.mul (hx.pow 5)).div (hy.pow 4) fun z hz ↦ ?_)
  rw [bprYMap_apply]
  exact pow_ne_zero 4 (two_add_pos_of_mem_bprUy hz.2 a).ne'

theorem bprF_differentiableOn :
    DifferentiableOn ℝ bprF {z | fstLower z ∈ bprUh ∧ sndUpper z ∈ bprUy} := by
  rw [show bprF = fun z ↦ ∑ a : Fin 2, ((bprXMap a z) +
      (bprXMap a z) ^ 5 * ((2 + bprYMap a z) ^ 4)⁻¹ + (bprYMap a z) ^ 2) from
    funext fun z ↦ by simp only [bprF_eq z, bprXMap_apply, bprYMap_apply, div_eq_mul_inv]]
  refine DifferentiableOn.fun_sum fun a _ ↦ ?_
  have hx : DifferentiableOn ℝ (bprXMap a) {z | fstLower z ∈ bprUh ∧ sndUpper z ∈ bprUy} :=
    (bprXMap a).differentiable.differentiableOn
  have hy : DifferentiableOn ℝ (bprYMap a) {z | fstLower z ∈ bprUh ∧ sndUpper z ∈ bprUy} :=
    (bprYMap a).differentiable.differentiableOn
  have hden : DifferentiableOn ℝ (fun z ↦ (2 + bprYMap a z) ^ 4)
      {z | fstLower z ∈ bprUh ∧ sndUpper z ∈ bprUy} :=
    ((differentiableOn_const 2).add hy).pow 4
  refine (hx.add ((hx.pow 5).mul (hden.inv fun z hz ↦ ?_))).add (hy.pow 2)
  rw [bprYMap_apply]
  exact pow_ne_zero 4 (two_add_pos_of_mem_bprUy hz.2 a).ne'

theorem bprG_convexOn :
    ∀ y ∈ bprUy, ConvexOn ℝ (nonnegOrthant Unit (fun _ ↦ Fin 2)) (fun h ↦ bprG (joinZY h y)) :=
  fun y hy ↦ by
    rw [bprG_def]
    refine convexOn_nonnegOrthant_routingPotential_of_deriv_nonneg
      bprDelta_nonneg (bprLinkCost bprA bprB bprK) y (fun a ↦ ?_) (fun a x hx ↦ ?_)
    · simp only [bprLinkCost_def, bprA_apply, bprB_apply, bprK_apply]
      exact (differentiable_const (1 : ℝ)).add
        (differentiable_const _ |>.mul ((differentiable_id.div_const _).pow 4))
    · rw [deriv_bprLinkCost]
      have hd : 0 < bprK a + y.ofLp a := by rw [bprK_apply]; exact two_add_pos_of_mem_bprUy hy a
      rw [bprB_apply]
      positivity

theorem gradH_bprG (h : LowerSpace Unit (fun _ ↦ Fin 2)) {y : UpperSpace (Fin 2)}
    (hy : y ∈ bprUy) :
    gradH bprG h y = WithLp.toLp 2 fun p ↦ 1 + h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4 := by
  have hc : ∀ a, ContDiffOn ℝ 1
      (fun p : ℝ × UpperSpace (Fin 2) ↦ bprLinkCost bprA bprB bprK a p.1 p.2)
      (Set.univ ×ˢ bprUy) := fun a ↦
    (contDiffOn_bprLinkCost bprA bprB bprK a).mono
      (Set.prod_mono Subset.rfl fun y' hy' b ↦ by
        rw [bprK_apply]; exact two_add_pos_of_mem_bprUy hy' b)
  rw [bprG_def, gradH_routingPotential bprDelta (bprLinkCost bprA bprB bprK) h
    (isOpen_bprUy.mem_nhds hy) hc]
  ext ⟨i, j⟩
  cases i
  simp only [Matrix.mulVec, dotProduct, bprDelta_apply, totalLinkFlow_bprDelta,
    bprLinkCost_apply, bprA_apply, bprB_apply, bprK_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, div_pow]

theorem hessianH_bprG (h : LowerSpace Unit (fun _ ↦ Fin 2)) {y : UpperSpace (Fin 2)}
    (hy : y ∈ bprUy) :
    hessianH bprG h y =
      Matrix.diagonal fun p ↦ 4 * h.ofLp p ^ 3 / (2 + y.ofLp p.2) ^ 4 := by
  have hc : ∀ a, ContDiffOn ℝ 1
      (fun p : ℝ × UpperSpace (Fin 2) ↦ bprLinkCost bprA bprB bprK a p.1 p.2)
      (Set.univ ×ˢ bprUy) := fun a ↦
    (contDiffOn_bprLinkCost bprA bprB bprK a).mono
      (Set.prod_mono Subset.rfl fun y' hy' b ↦ by
        rw [bprK_apply]; exact two_add_pos_of_mem_bprUy hy' b)
  rw [bprG_def, hessianH_routingPotential bprDelta (bprLinkCost bprA bprB bprK) h
    (isOpen_bprUy.mem_nhds hy) hc]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  cases i₁; cases i₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, bprDelta_apply,
    deriv_bprLinkCost, totalLinkFlow_bprDelta, bprB_apply, bprK_apply, mul_one]
  by_cases h12 : j₁ = j₂
  · subst h12
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro a _ ha; simp [ha.symm]
    · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
  · have hsig : (⟨(), j₁⟩ : Σ _ : Unit, Fin 2) ≠ ⟨(), j₂⟩ := fun h' ↦ h12 (by cases h'; rfl)
    simp only [hsig, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ ↦ by
      by_cases hj : j₁ = a
      · subst hj; simp [Ne.symm h12]
      · simp [hj]

theorem crossHessianYH_bprG (h : LowerSpace Unit (fun _ ↦ Fin 2)) {y : UpperSpace (Fin 2)}
    (hy : y ∈ bprUy) :
    crossHessianYH bprG h y =
      Matrix.of fun p a ↦ if p.2 = a then -4 * h.ofLp p ^ 4 / (2 + y.ofLp a) ^ 5 else 0 := by
  let L_toLp : ((Σ _ : Unit, Fin 2) → ℝ) →L[ℝ] LowerSpace Unit (fun _ ↦ Fin 2) :=
    ((EuclideanSpace.equiv (Σ _ : Unit, Fin 2) ℝ).symm :
      ((Σ _ : Unit, Fin 2) → ℝ) →L[ℝ] LowerSpace Unit (fun _ ↦ Fin 2))
  have hnear : (fun y' ↦ gradH bprG h y') =ᶠ[𝓝 y]
      fun y' ↦ L_toLp (fun p ↦ 1 + h.ofLp p ^ 4 / (2 + y'.ofLp p.2) ^ 4) := by
    filter_upwards [isOpen_bprUy.mem_nhds hy] with y' hy'
    exact gradH_bprG h hy'
  have hcoord (p : Σ _ : Unit, Fin 2) :
      HasFDerivAt (fun y' : UpperSpace (Fin 2) ↦ 1 + h.ofLp p ^ 4 / (2 + y'.ofLp p.2) ^ 4)
        ((-4 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 5) •
          (EuclideanSpace.proj p.2 : UpperSpace (Fin 2) →L[ℝ] ℝ)) y := by
    have hd : 2 + y.ofLp p.2 ≠ 0 := (two_add_pos_of_mem_bprUy hy p.2).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + h.ofLp p ^ 4 / (2 + t) ^ 4)
        (-4 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 5) (y.ofLp p.2) := by
      have hpow : HasDerivAt (fun t : ℝ ↦ (2 + t) ^ 4) (4 * (2 + y.ofLp p.2) ^ 3)
          (y.ofLp p.2) :=
        (((hasDerivAt_id' (y.ofLp p.2 : ℝ)).const_add 2).pow 4).congr_deriv (by ring)
      have hquot := (hasDerivAt_const (y.ofLp p.2) (h.ofLp p ^ 4)).div hpow (pow_ne_zero 4 hd)
      refine ((hasDerivAt_const (y.ofLp p.2) (1 : ℝ)).add hquot).congr_deriv ?_
      field_simp [hd]
      ring
    have hproj : HasFDerivAt (fun y' : UpperSpace (Fin 2) ↦ y'.ofLp p.2)
        (EuclideanSpace.proj p.2 : UpperSpace (Fin 2) →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj p.2 : UpperSpace (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hcomp : HasFDerivAt
        ((fun t : ℝ ↦ 1 + h.ofLp p ^ 4 / (2 + t) ^ 4) ∘
          (fun y' : UpperSpace (Fin 2) ↦ y'.ofLp p.2))
        ((-4 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 5) •
          (EuclideanSpace.proj p.2 : UpperSpace (Fin 2) →L[ℝ] ℝ)) y :=
      h1.comp_hasFDerivAt y hproj
    exact hcomp
  have hfd : HasFDerivAt (fun y' ↦ gradH bprG h y')
      (L_toLp.comp (ContinuousLinearMap.pi fun p ↦
        (-4 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 5) •
          (EuclideanSpace.proj p.2 : UpperSpace (Fin 2) →L[ℝ] ℝ))) y :=
    (L_toLp.hasFDerivAt.comp y (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq hnear
  ext p a
  rw [crossHessianYH_apply, hfd.fderiv]
  by_cases hpa : p.2 = a <;> simp [hpa, L_toLp]

private lemma hasGradientAt_bprF (h : LowerSpace Unit (fun _ ↦ Fin 2))
    {y : UpperSpace (Fin 2)} (hy : y ∈ bprUy) :
    HasGradientAt bprF
      (joinZY
        (WithLp.toLp 2 fun p ↦ 1 + 5 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4)
        (WithLp.toLp 2 fun a ↦ -4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 + 2 * y.ofLp a))
      (joinZY h y) := by
  let z₀ := joinZY h y
  let gh : LowerSpace Unit (fun _ ↦ Fin 2) :=
    WithLp.toLp 2 fun p ↦ 1 + 5 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4
  let gy : UpperSpace (Fin 2) :=
    WithLp.toLp 2 fun a ↦ -4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 + 2 * y.ofLp a
  have hterm : ∀ a : Fin 2, HasFDerivAt
      (fun z ↦ bprXMap a z + (bprXMap a z) ^ 5 * (1 / (2 + bprYMap a z) ^ 4) +
        (bprYMap a z) ^ 2)
      ((1 + 5 * h.ofLp ⟨(), a⟩ ^ 4 / (2 + y.ofLp a) ^ 4) • bprXMap a +
        (-4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 + 2 * y.ofLp a) • bprYMap a) z₀ :=
    fun a ↦ by
      have hd : 2 + y.ofLp a ≠ 0 := (two_add_pos_of_mem_bprUy hy a).ne'
      have hx := (bprXMap a).hasFDerivAt (x := z₀)
      have hyM := (bprYMap a).hasFDerivAt (x := z₀)
      have hx5 : HasFDerivAt (fun z ↦ (bprXMap a z) ^ 5)
          ((5 * h.ofLp ⟨(), a⟩ ^ 4) • bprXMap a) z₀ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * h.ofLp ⟨(), a⟩ ^ 4) (bprXMap a z₀) := by
          rw [bprXMap_apply, fstLower_joinZY]
          exact (hasDerivAt_pow 5 (h.ofLp ⟨(), a⟩)).congr_deriv (by simp)
        exact h1.comp_hasFDerivAt z₀ hx
      have hinv : HasFDerivAt (fun z ↦ 1 / (2 + bprYMap a z) ^ 4)
          ((-4 / (2 + y.ofLp a) ^ 5) • bprYMap a) z₀ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 / (2 + t) ^ 4) (-4 / (2 + y.ofLp a) ^ 5)
            (bprYMap a z₀) := by
          rw [bprYMap_apply, sndUpper_joinZY]
          have hpow : HasDerivAt (fun t : ℝ ↦ (2 + t) ^ 4) (4 * (2 + y.ofLp a) ^ 3)
              (y.ofLp a) :=
            (((hasDerivAt_const (y.ofLp a) (2 : ℝ)).add
              (hasDerivAt_id' (y.ofLp a))).pow 4).congr_deriv (by simp)
          refine ((hasDerivAt_const (y.ofLp a) (1 : ℝ)).div hpow (pow_ne_zero 4 hd)).congr_deriv ?_
          field_simp [hd]
          ring
        exact h1.comp_hasFDerivAt z₀ hyM
      have hy2 : HasFDerivAt (fun z ↦ (bprYMap a z) ^ 2) ((2 * y.ofLp a) • bprYMap a) z₀ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y.ofLp a) (bprYMap a z₀) := by
          rw [bprYMap_apply, sndUpper_joinZY]
          exact (hasDerivAt_pow 2 (y.ofLp a)).congr_deriv (by simp)
        exact h1.comp_hasFDerivAt z₀ hyM
      have hprod := hx5.mul hinv
      refine ((hx.add hprod).add hy2).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, bprXMap_apply, bprYMap_apply, z₀,
        fstLower_joinZY, sndUpper_joinZY]
      field_simp [hd]
      ring
  have hsum := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
  rw [show (fun z ↦ ∑ a : Fin 2,
      (bprXMap a z + bprXMap a z ^ 5 * (1 / (2 + bprYMap a z) ^ 4) + bprYMap a z ^ 2)) =
      bprF from
    funext fun z ↦ by
      simp only [bprF_eq z, bprXMap_apply, bprYMap_apply, mul_one_div]] at hsum
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    bprXMap_apply, bprYMap_apply, InnerProductSpace.toDual_apply_apply]
  conv_rhs =>
    rw [← joinZY_fstLower_sndUpper v, inner_joinZY, PiLp.inner_apply, PiLp.inner_apply,
      Fintype.sum_sigma, Fintype.sum_unique]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
  · simp [mul_comm]
  · simp [mul_comm]

theorem gradient_bprF_eq (h : LowerSpace Unit (fun _ ↦ Fin 2)) {y : UpperSpace (Fin 2)}
    (hy : y ∈ bprUy) :
    gradient bprF (joinZY h y) = joinZY
      (WithLp.toLp 2 fun p ↦ 1 + 5 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4)
      (WithLp.toLp 2 fun a ↦ -4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 + 2 * y.ofLp a) :=
  (hasGradientAt_bprF h hy).gradient

theorem gradH_bprF (h : LowerSpace Unit (fun _ ↦ Fin 2)) {y : UpperSpace (Fin 2)}
    (hy : y ∈ bprUy) :
    gradH bprF h y = WithLp.toLp 2 fun p ↦ 1 + 5 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4 := by
  rw [gradH_def, gradient_bprF_eq h hy, fstLower_joinZY]

theorem gradY_bprF (h : LowerSpace Unit (fun _ ↦ Fin 2)) {y : UpperSpace (Fin 2)}
    (hy : y ∈ bprUy) :
    gradY bprF h y =
      WithLp.toLp 2 fun a ↦ -4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 + 2 * y.ofLp a := by
  rw [gradY_def, gradient_bprF_eq h hy, sndUpper_joinZY]

end BPRRegularityAndDerivatives

section BPRBounds

private lemma abs_pow_sub_pow_le {x₁ x₂ : ℝ} (h₁0 : 0 ≤ x₁) (h₁1 : x₁ ≤ 1)
    (h₂0 : 0 ≤ x₂) (h₂1 : x₂ ≤ 1) (n : ℕ) :
    |x₁ ^ n - x₂ ^ n| ≤ (n : ℝ) * |x₁ - x₂| := by
  rw [← geom_sum₂_mul x₁ x₂ n, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |∑ i ∈ Finset.range n, x₁ ^ i * x₂ ^ (n - 1 - i)|
      ≤ ∑ i ∈ Finset.range n, |x₁ ^ i * x₂ ^ (n - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg h₁0 _) (pow_nonneg h₂0 _))]
        exact (mul_le_mul (pow_le_one₀ h₁0 h₁1) (pow_le_one₀ h₂0 h₂1)
          (pow_nonneg h₂0 _) zero_le_one).trans_eq (one_mul 1)
    _ = (n : ℝ) := by simp

private lemma abs_inv_two_add_pow_sub_le {y₁ y₂ : ℝ} (h₁ : 0 ≤ y₁) (h₂ : 0 ≤ y₂)
    {m : ℕ} (hm : m ≤ 5) :
    |(2 + y₁)⁻¹ ^ m - (2 + y₂)⁻¹ ^ m| ≤ 2 * |y₁ - y₂| := by
  have hd₁ : 2 ≤ 2 + y₁ := by linarith
  have hd₂ : 2 ≤ 2 + y₂ := by linarith
  have hu₁0 : 0 ≤ (2 + y₁)⁻¹ := by positivity
  have hu₁1 : (2 + y₁)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  have hu₂0 : 0 ≤ (2 + y₂)⁻¹ := by positivity
  have hu₂1 : (2 + y₂)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  have hdiff : |(2 + y₁)⁻¹ - (2 + y₂)⁻¹| ≤ (1 / 4 : ℝ) * |y₁ - y₂| := by
    rw [show (2 + y₁)⁻¹ - (2 + y₂)⁻¹ = (y₂ - y₁) / ((2 + y₁) * (2 + y₂)) by
      field_simp [(by linarith : 2 + y₁ ≠ 0), (by linarith : 2 + y₂ ≠ 0)]; ring,
      abs_div, abs_of_pos (by positivity : 0 < (2 + y₁) * (2 + y₂)), abs_sub_comm]
    calc |y₁ - y₂| / ((2 + y₁) * (2 + y₂))
        ≤ |y₁ - y₂| / 4 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (by nlinarith)
      _ = (1 / 4 : ℝ) * |y₁ - y₂| := by ring
  have hm4 : (m : ℝ) * (1 / 4 : ℝ) ≤ 2 := by
    have : (m : ℝ) ≤ 5 := by exact_mod_cast hm
    linarith
  calc |(2 + y₁)⁻¹ ^ m - (2 + y₂)⁻¹ ^ m|
      ≤ (m : ℝ) * |(2 + y₁)⁻¹ - (2 + y₂)⁻¹| := abs_pow_sub_pow_le hu₁0 hu₁1 hu₂0 hu₂1 m
    _ ≤ (m : ℝ) * ((1 / 4 : ℝ) * |y₁ - y₂|) := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg m)
    _ ≤ 2 * |y₁ - y₂| := by nlinarith [abs_nonneg (y₁ - y₂)]

private lemma abs_div_pow_sub_div_pow_le {x₁ x₂ y₁ y₂ : ℝ} (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ ≤ 1)
    (hx₂0 : 0 ≤ x₂) (hx₂1 : x₂ ≤ 1) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) {n m : ℕ} (hm : m ≤ 5) :
    |x₁ ^ n / (2 + y₁) ^ m - x₂ ^ n / (2 + y₂) ^ m| ≤
      (n : ℝ) * |x₁ - x₂| + 2 * |y₁ - y₂| := by
  have hd₁ : 1 ≤ 2 + y₁ := by linarith
  have hi₁ : (2 + y₁)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) ((inv_le_one₀ (by linarith)).mpr hd₁)
  have hx₂m : x₂ ^ n ≤ 1 := pow_le_one₀ hx₂0 hx₂1
  have hid : x₁ ^ n / (2 + y₁) ^ m - x₂ ^ n / (2 + y₂) ^ m =
      (x₁ ^ n - x₂ ^ n) * (2 + y₁)⁻¹ ^ m +
        x₂ ^ n * ((2 + y₁)⁻¹ ^ m - (2 + y₂)⁻¹ ^ m) := by
    simp only [div_eq_mul_inv, inv_pow]; ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ (2 + y₁)⁻¹) m),
    abs_of_nonneg (pow_nonneg hx₂0 n)]
  have h1 := mul_le_mul (abs_pow_sub_pow_le hx₁0 hx₁1 hx₂0 hx₂1 n) hi₁
    (pow_nonneg (by positivity : 0 ≤ (2 + y₁)⁻¹) m) (by positivity)
  have h2 := mul_le_mul hx₂m (abs_inv_two_add_pow_sub_le hy₁ hy₂ hm) (abs_nonneg _) zero_le_one
  linarith

private lemma mem_simplexProd_coord_bounds {h : LowerSpace Unit (fun _ ↦ Fin 2)}
    (hh : h ∈ simplexProd Unit (fun _ ↦ Fin 2)) (a : Fin 2) :
    0 ≤ h.ofLp ⟨(), a⟩ ∧ h.ofLp ⟨(), a⟩ ≤ 1 := by
  have hi := (mem_simplexProd_iff.mp hh) ()
  exact ⟨hi.1 a,
    by simpa [hi.2] using Finset.single_le_sum (fun j _ ↦ hi.1 j) (Finset.mem_univ a)⟩

private lemma spectralNorm_diagSigma_le (d : Fin 2 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ a, |d a| ≤ C) :
    Matrix.spectralNorm (Matrix.of fun (p : Σ _ : Unit, Fin 2) (a : Fin 2) ↦
      if p.2 = a then d a else 0) ≤ C := by
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma,
    Fintype.sum_unique, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hrow : ((Matrix.of fun (p : Σ _ : Unit, Fin 2) (b : Fin 2) ↦
      if p.2 = b then d b else 0).toEuclideanLin x).ofLp ⟨(), a⟩ = d a * x.ofLp a := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hrow, norm_mul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd a) 2) (sq_nonneg _)

private lemma norm_lower_le_joinZY {h₁ h₂ : LowerSpace Unit (fun _ ↦ Fin 2)}
    {y₁ y₂ : UpperSpace (Fin 2)} (a : Fin 2) :
    |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| ≤ ‖joinZY h₁ y₁ - joinZY h₂ y₂‖ := by
  have h1 : |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| ≤ ‖h₁ - h₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h₁ - h₂) ⟨(), a⟩
  rw [← joinZY_sub]
  exact h1.trans (by simpa using norm_fstLower_le (joinZY (h₁ - h₂) (y₁ - y₂)))

private lemma norm_upper_le_joinZY {h₁ h₂ : LowerSpace Unit (fun _ ↦ Fin 2)}
    {y₁ y₂ : UpperSpace (Fin 2)} (a : Fin 2) :
    |y₁.ofLp a - y₂.ofLp a| ≤ ‖joinZY h₁ y₁ - joinZY h₂ y₂‖ := by
  have h1 : |y₁.ofLp a - y₂.ofLp a| ≤ ‖y₁ - y₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) a
  rw [← joinZY_sub]
  exact h1.trans (by simpa using norm_sndUpper_le (joinZY (h₁ - h₂) (y₁ - y₂)))

private lemma bpr_hU1 :
    ∀ h₁ ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ y₁ ∈ bprC,
      ∀ h₂ ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ y₂ ∈ bprC,
        ‖gradient bprF (joinZY h₁ y₁) - gradient bprF (joinZY h₂ y₂)‖ ≤
          200 * ‖joinZY h₁ y₁ - joinZY h₂ y₂‖ := by
  intro h₁ hh₁ y₁ hy₁ h₂ hh₂ y₂ hy₂
  rw [gradient_bprF_eq h₁ (bprC_subset_bprUy hy₁), gradient_bprF_eq h₂ (bprC_subset_bprUy hy₂),
    ← joinZY_sub]
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (by norm_num) (norm_nonneg (joinZY h₁ y₁ - joinZY h₂ y₂)))).mp ?_
  rw [norm_sq_joinZY, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sigma, Fintype.sum_unique, mul_pow]
  set N := ‖joinZY h₁ y₁ - joinZY h₂ y₂‖
  have hdh (a : Fin 2) :
      ‖(WithLp.toLp 2 (fun p ↦ 1 + 5 * h₁.ofLp p ^ 4 / (2 + y₁.ofLp p.2) ^ 4) -
        WithLp.toLp 2 (fun p ↦ 1 + 5 * h₂.ofLp p ^ 4 / (2 + y₂.ofLp p.2) ^ 4)).ofLp
          ⟨(), a⟩‖ ^ 2 ≤ (50 * N) ^ 2 := by
    have hx₁ := mem_simplexProd_coord_bounds hh₁ a
    have hx₂ := mem_simplexProd_coord_bounds hh₂ a
    have hy₁a := (mem_bprC_iff y₁).mp hy₁ a
    have hy₂a := (mem_bprC_iff y₂).mp hy₂ a
    have hdiff := abs_div_pow_sub_div_pow_le hx₁.1 hx₁.2 hx₂.1 hx₂.2 hy₁a.1 hy₂a.1
      (n := 4) (m := 4) (by omega)
    norm_num at hdiff
    have hbd : |5 * (h₁.ofLp ⟨(), a⟩ ^ 4 / (2 + y₁.ofLp a) ^ 4 -
        h₂.ofLp ⟨(), a⟩ ^ 4 / (2 + y₂.ofLp a) ^ 4)| ≤ 50 * N := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      have hha : |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| ≤ N := norm_lower_le_joinZY a
      have hya : |y₁.ofLp a - y₂.ofLp a| ≤ N := norm_upper_le_joinZY a
      linarith [norm_nonneg (joinZY h₁ y₁ - joinZY h₂ y₂)]
    have hcoord :
        ((WithLp.toLp 2 (fun p ↦ 1 + 5 * h₁.ofLp p ^ 4 / (2 + y₁.ofLp p.2) ^ 4) -
          WithLp.toLp 2 (fun p ↦ 1 + 5 * h₂.ofLp p ^ 4 / (2 + y₂.ofLp p.2) ^ 4)).ofLp
            ⟨(), a⟩) =
        5 * (h₁.ofLp ⟨(), a⟩ ^ 4 / (2 + y₁.ofLp a) ^ 4 -
          h₂.ofLp ⟨(), a⟩ ^ 4 / (2 + y₂.ofLp a) ^ 4) := by
      simp only [PiLp.sub_apply]; ring
    rw [hcoord, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hdy (a : Fin 2) :
      ‖(WithLp.toLp 2 (fun a ↦ -4 * h₁.ofLp ⟨(), a⟩ ^ 5 / (2 + y₁.ofLp a) ^ 5 + 2 * y₁.ofLp a) -
        WithLp.toLp 2 (fun a ↦ -4 * h₂.ofLp ⟨(), a⟩ ^ 5 / (2 + y₂.ofLp a) ^ 5 + 2 * y₂.ofLp a)).ofLp
          a‖ ^ 2 ≤ (50 * N) ^ 2 := by
    have hx₁ := mem_simplexProd_coord_bounds hh₁ a
    have hx₂ := mem_simplexProd_coord_bounds hh₂ a
    have hy₁a := (mem_bprC_iff y₁).mp hy₁ a
    have hy₂a := (mem_bprC_iff y₂).mp hy₂ a
    have hdiff := abs_div_pow_sub_div_pow_le hx₁.1 hx₁.2 hx₂.1 hx₂.2 hy₁a.1 hy₂a.1
      (n := 5) (m := 5) (by omega)
    norm_num at hdiff
    have hcoord :
        ((WithLp.toLp 2
            (fun a ↦ -4 * h₁.ofLp ⟨(), a⟩ ^ 5 / (2 + y₁.ofLp a) ^ 5 + 2 * y₁.ofLp a) -
          WithLp.toLp 2
            (fun a ↦ -4 * h₂.ofLp ⟨(), a⟩ ^ 5 / (2 + y₂.ofLp a) ^ 5 + 2 * y₂.ofLp a)).ofLp a) =
        (-4) * (h₁.ofLp ⟨(), a⟩ ^ 5 / (2 + y₁.ofLp a) ^ 5 -
          h₂.ofLp ⟨(), a⟩ ^ 5 / (2 + y₂.ofLp a) ^ 5) + 2 * (y₁.ofLp a - y₂.ofLp a) := by
      simp only [PiLp.sub_apply]; ring
    have hbd : |(-4) * (h₁.ofLp ⟨(), a⟩ ^ 5 / (2 + y₁.ofLp a) ^ 5 -
        h₂.ofLp ⟨(), a⟩ ^ 5 / (2 + y₂.ofLp a) ^ 5) + 2 * (y₁.ofLp a - y₂.ofLp a)| ≤ 50 * N := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hha : |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| ≤ N := norm_lower_le_joinZY a
      have hya : |y₁.ofLp a - y₂.ofLp a| ≤ N := norm_upper_le_joinZY a
      linarith [norm_nonneg (joinZY h₁ y₁ - joinZY h₂ y₂)]
    rw [hcoord, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hs1 : ∑ a : Fin 2, ‖(WithLp.toLp 2 (fun p ↦ 1 + 5 * h₁.ofLp p ^ 4 / (2 + y₁.ofLp p.2) ^ 4) -
      WithLp.toLp 2 (fun p ↦ 1 + 5 * h₂.ofLp p ^ 4 / (2 + y₂.ofLp p.2) ^ 4)).ofLp ⟨(), a⟩‖ ^ 2 ≤
      2 * (50 * N) ^ 2 := by
    calc ∑ a : Fin 2, _ ≤ ∑ _a : Fin 2, (50 * N) ^ 2 := Finset.sum_le_sum fun a _ ↦ hdh a
      _ = 2 * (50 * N) ^ 2 := by simp
  have hs2 : ∑ a : Fin 2, ‖(WithLp.toLp 2
      (fun a ↦ -4 * h₁.ofLp ⟨(), a⟩ ^ 5 / (2 + y₁.ofLp a) ^ 5 + 2 * y₁.ofLp a) -
      WithLp.toLp 2
      (fun a ↦ -4 * h₂.ofLp ⟨(), a⟩ ^ 5 / (2 + y₂.ofLp a) ^ 5 + 2 * y₂.ofLp a)).ofLp a‖ ^ 2 ≤
      2 * (50 * N) ^ 2 := by
    calc ∑ a : Fin 2, _ ≤ ∑ _a : Fin 2, (50 * N) ^ 2 := Finset.sum_le_sum fun a _ ↦ hdy a
      _ = 2 * (50 * N) ^ 2 := by simp
  calc _ ≤ 2 * (50 * N) ^ 2 + 2 * (50 * N) ^ 2 := add_le_add hs1 hs2
    _ ≤ 200 ^ 2 * N ^ 2 := by
      rw [show (50 * N) ^ 2 = 2500 * N ^ 2 by ring]
      linarith [sq_nonneg N]

private lemma bpr_hU2 :
    ∀ h ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ y ∈ bprC,
      ‖gradient bprF (joinZY h y)‖ ≤ 50 := by
  intro h hh y hy
  rw [gradient_bprF_eq h (bprC_subset_bprUy hy)]
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [norm_sq_joinZY, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sigma, Fintype.sum_unique]
  have h1 (a : Fin 2) :
      ‖(WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦
          1 + 5 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4)).ofLp ⟨(), a⟩‖ ^ 2 ≤ 4 := by
    have hx := mem_simplexProd_coord_bounds hh a
    have hya := (mem_bprC_iff y).mp hy a
    have h2 : (2 : ℝ) ≤ 2 + y.ofLp a := by linarith [hya.1]
    have hden : (16 : ℝ) ≤ (2 + y.ofLp a) ^ 4 :=
      (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) h2 4)
    have hnum : 5 * h.ofLp ⟨(), a⟩ ^ 4 ≤ (2 + y.ofLp a) ^ 4 := by
      have hp4 : h.ofLp ⟨(), a⟩ ^ 4 ≤ 1 := pow_le_one₀ hx.1 hx.2
      linarith
    have hfrac : 5 * h.ofLp ⟨(), a⟩ ^ 4 / (2 + y.ofLp a) ^ 4 ≤ 1 :=
      div_le_one_of_le₀ hnum (by positivity)
    have hpos : 0 ≤ 1 + 5 * h.ofLp ⟨(), a⟩ ^ 4 / (2 + y.ofLp a) ^ 4 := by positivity
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact (pow_le_pow_left₀ hpos
      (by linarith : 1 + 5 * h.ofLp ⟨(), a⟩ ^ 4 / (2 + y.ofLp a) ^ 4 ≤ 2) 2).trans_eq
      (by norm_num)
  have h2 (a : Fin 2) :
      ‖(WithLp.toLp 2 (fun a ↦
          -4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 + 2 * y.ofLp a)).ofLp a‖ ^ 2 ≤ 16 := by
    have hx := mem_simplexProd_coord_bounds hh a
    have hya := (mem_bprC_iff y).mp hy a
    have hy2 : 0 ≤ 2 + y.ofLp a := by linarith [hya.1]
    have hden : (1 : ℝ) ≤ (2 + y.ofLp a) ^ 5 := one_le_pow₀ (by linarith)
    have hfrac : h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 ≤ 1 :=
      div_le_one_of_le₀ ((pow_le_one₀ hx.1 hx.2).trans hden) (by positivity)
    have hfrac0 : 0 ≤ h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 :=
      div_nonneg (pow_nonneg hx.1 _) (pow_nonneg hy2 _)
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs]
    have habs : |-4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 + 2 * y.ofLp a| ≤ 4 := by
      rw [show -4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 =
        -4 * (h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5) by ring, abs_le]
      constructor <;> linarith [hya.1, hya.2]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)
  calc (∑ a : Fin 2, ‖(WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦
        1 + 5 * h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4)).ofLp ⟨(), a⟩‖ ^ 2) +
      ∑ a : Fin 2, ‖(WithLp.toLp 2 (fun a ↦
        -4 * h.ofLp ⟨(), a⟩ ^ 5 / (2 + y.ofLp a) ^ 5 + 2 * y.ofLp a)).ofLp a‖ ^ 2
      ≤ (∑ _a : Fin 2, (4 : ℝ)) + ∑ _a : Fin 2, (16 : ℝ) :=
        add_le_add (Finset.sum_le_sum fun a _ ↦ h1 a) (Finset.sum_le_sum fun a _ ↦ h2 a)
    _ ≤ 50 ^ 2 := by norm_num

private lemma bpr_hL1 :
    ∀ h₁ ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ h₂ ∈ simplexProd Unit (fun _ ↦ Fin 2),
      ∀ y ∈ bprC, ‖gradH bprG h₁ y - gradH bprG h₂ y‖ ≤ 50 * ‖h₁ - h₂‖ := by
  intro h₁ hh₁ h₂ hh₂ y hy
  rw [gradH_bprG h₁ (bprC_subset_bprUy hy), gradH_bprG h₂ (bprC_subset_bprUy hy)]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  conv_lhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fintype.sum_unique]
  conv_rhs => rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fintype.sum_unique,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hx₁ := mem_simplexProd_coord_bounds hh₁ a
  have hx₂ := mem_simplexProd_coord_bounds hh₂ a
  have hya := (mem_bprC_iff y).mp hy a
  have hden : (1 : ℝ) ≤ (2 + y.ofLp a) ^ 4 := one_le_pow₀ (by linarith)
  have hdiff := abs_pow_sub_pow_le hx₁.1 hx₁.2 hx₂.1 hx₂.2 4
  have hcoord :
      ((WithLp.toLp 2 (fun p ↦ 1 + h₁.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4) -
        WithLp.toLp 2 (fun p ↦ 1 + h₂.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4)).ofLp ⟨(), a⟩) =
      (h₁.ofLp ⟨(), a⟩ ^ 4 - h₂.ofLp ⟨(), a⟩ ^ 4) / (2 + y.ofLp a) ^ 4 := by
    simp only [PiLp.sub_apply]; ring
  rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [abs_div, abs_of_pos (by positivity : 0 < (2 + y.ofLp a) ^ 4)]
  calc |h₁.ofLp ⟨(), a⟩ ^ 4 - h₂.ofLp ⟨(), a⟩ ^ 4| / (2 + y.ofLp a) ^ 4
      ≤ |h₁.ofLp ⟨(), a⟩ ^ 4 - h₂.ofLp ⟨(), a⟩ ^ 4| :=
        div_le_self (abs_nonneg _) hden
    _ ≤ 4 * |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| := by simpa using hdiff
    _ ≤ 50 * |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| := by
      linarith [abs_nonneg (h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩)]

private lemma bpr_hL2 :
    ∀ h ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ y ∈ bprC, ‖gradH bprG h y‖ ≤ 10 := by
  intro h hh y hy
  rw [gradH_bprG h (bprC_subset_bprUy hy)]
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fintype.sum_unique]
  have h1 (a : Fin 2) :
      ‖(WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦
          1 + h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4)).ofLp ⟨(), a⟩‖ ^ 2 ≤ 4 := by
    have hx := mem_simplexProd_coord_bounds hh a
    have hya := (mem_bprC_iff y).mp hy a
    have hden : (1 : ℝ) ≤ (2 + y.ofLp a) ^ 4 := one_le_pow₀ (by linarith)
    have hfrac : h.ofLp ⟨(), a⟩ ^ 4 / (2 + y.ofLp a) ^ 4 ≤ 1 :=
      div_le_one_of_le₀ ((pow_le_one₀ hx.1 hx.2).trans hden) (by positivity)
    have hpos : 0 ≤ 1 + h.ofLp ⟨(), a⟩ ^ 4 / (2 + y.ofLp a) ^ 4 := by positivity
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_of_nonneg hpos]
    nlinarith
  calc ∑ a : Fin 2, ‖(WithLp.toLp 2 (fun p : Σ _ : Unit, Fin 2 ↦
        1 + h.ofLp p ^ 4 / (2 + y.ofLp p.2) ^ 4)).ofLp ⟨(), a⟩‖ ^ 2
      ≤ ∑ _a : Fin 2, (4 : ℝ) := Finset.sum_le_sum fun a _ ↦ h1 a
    _ ≤ 10 ^ 2 := by norm_num

private lemma bpr_hL3_cross :
    ∀ h₁ ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ h₂ ∈ simplexProd Unit (fun _ ↦ Fin 2),
      ∀ y ∈ bprC,
        Matrix.spectralNorm (crossHessianYH bprG h₁ y - crossHessianYH bprG h₂ y) ≤
          50 * ‖h₁ - h₂‖ := by
  intro h₁ hh₁ h₂ hh₂ y hy
  rw [crossHessianYH_bprG h₁ (bprC_subset_bprUy hy),
    crossHessianYH_bprG h₂ (bprC_subset_bprUy hy)]
  rw [show (Matrix.of fun (p : Σ _ : Unit, Fin 2) a ↦
        if p.2 = a then -4 * h₁.ofLp p ^ 4 / (2 + y.ofLp a) ^ 5 else 0) -
      (Matrix.of fun (p : Σ _ : Unit, Fin 2) a ↦
        if p.2 = a then -4 * h₂.ofLp p ^ 4 / (2 + y.ofLp a) ^ 5 else 0) =
      Matrix.of fun (p : Σ _ : Unit, Fin 2) a ↦
        if p.2 = a then -4 * (h₁.ofLp ⟨(), a⟩ ^ 4 - h₂.ofLp ⟨(), a⟩ ^ 4) / (2 + y.ofLp a) ^ 5
          else 0 by
    ext ⟨i, j⟩ a; cases i; by_cases hja : j = a <;> simp [hja]; ring]
  refine spectralNorm_diagSigma_le _ (mul_nonneg (by norm_num) (norm_nonneg _)) fun a ↦ ?_
  have hx₁ := mem_simplexProd_coord_bounds hh₁ a
  have hx₂ := mem_simplexProd_coord_bounds hh₂ a
  have hya := (mem_bprC_iff y).mp hy a
  have hden : (1 : ℝ) ≤ (2 + y.ofLp a) ^ 5 := one_le_pow₀ (by linarith)
  have hdiff := abs_pow_sub_pow_le hx₁.1 hx₁.2 hx₂.1 hx₂.2 4
  norm_num at hdiff
  have ha : |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| ≤ ‖h₁ - h₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h₁ - h₂) ⟨(), a⟩
  rw [abs_div, abs_mul, show |(-4 : ℝ)| = 4 by norm_num,
    abs_of_pos (by positivity : 0 < (2 + y.ofLp a) ^ 5)]
  calc 4 * |h₁.ofLp ⟨(), a⟩ ^ 4 - h₂.ofLp ⟨(), a⟩ ^ 4| / (2 + y.ofLp a) ^ 5
      ≤ 4 * |h₁.ofLp ⟨(), a⟩ ^ 4 - h₂.ofLp ⟨(), a⟩ ^ 4| :=
        div_le_self (by positivity) hden
    _ ≤ 16 * |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| := by linarith
    _ ≤ 50 * ‖h₁ - h₂‖ := by linarith [norm_nonneg (h₁ - h₂)]

private lemma bpr_hL3_hess :
    ∀ h₁ ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ h₂ ∈ simplexProd Unit (fun _ ↦ Fin 2),
      ∀ y ∈ bprC,
        Matrix.spectralNorm (hessianH bprG h₁ y - hessianH bprG h₂ y) ≤ 50 * ‖h₁ - h₂‖ := by
  intro h₁ hh₁ h₂ hh₂ y hy
  rw [hessianH_bprG h₁ (bprC_subset_bprUy hy), hessianH_bprG h₂ (bprC_subset_bprUy hy)]
  rw [show (Matrix.diagonal fun p ↦ 4 * h₁.ofLp p ^ 3 / (2 + y.ofLp p.2) ^ 4) -
      (Matrix.diagonal fun p ↦ 4 * h₂.ofLp p ^ 3 / (2 + y.ofLp p.2) ^ 4) =
      Matrix.diagonal fun p ↦
        4 * (h₁.ofLp p ^ 3 - h₂.ofLp p ^ 3) / (2 + y.ofLp p.2) ^ 4 by
    ext p q; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring]
  refine spectralNorm_diagonal_le _ (mul_nonneg (by norm_num) (norm_nonneg _)) fun ⟨i, a⟩ ↦ ?_
  cases i
  have hx₁ := mem_simplexProd_coord_bounds hh₁ a
  have hx₂ := mem_simplexProd_coord_bounds hh₂ a
  have hya := (mem_bprC_iff y).mp hy a
  have hden : (1 : ℝ) ≤ (2 + y.ofLp a) ^ 4 := one_le_pow₀ (by linarith)
  have hdiff := abs_pow_sub_pow_le hx₁.1 hx₁.2 hx₂.1 hx₂.2 3
  norm_num at hdiff
  have ha : |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| ≤ ‖h₁ - h₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h₁ - h₂) ⟨(), a⟩
  rw [abs_div, abs_mul, abs_of_nonneg (by norm_num),
    abs_of_pos (by positivity : 0 < (2 + y.ofLp a) ^ 4)]
  calc 4 * |h₁.ofLp ⟨(), a⟩ ^ 3 - h₂.ofLp ⟨(), a⟩ ^ 3| / (2 + y.ofLp a) ^ 4
      ≤ 4 * |h₁.ofLp ⟨(), a⟩ ^ 3 - h₂.ofLp ⟨(), a⟩ ^ 3| :=
        div_le_self (by positivity) hden
    _ ≤ 12 * |h₁.ofLp ⟨(), a⟩ - h₂.ofLp ⟨(), a⟩| := by linarith
    _ ≤ 50 * ‖h₁ - h₂‖ := by linarith [norm_nonneg (h₁ - h₂)]

private lemma bpr_hL4 :
    ∀ h ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ y ∈ bprC,
      Matrix.spectralNorm (hessianH bprG h y) ≤ 50 := by
  intro h hh y hy
  rw [hessianH_bprG h (bprC_subset_bprUy hy)]
  refine spectralNorm_diagonal_le _ (by norm_num) fun ⟨i, a⟩ ↦ ?_
  cases i
  dsimp only
  have hx := mem_simplexProd_coord_bounds hh a
  have hya := (mem_bprC_iff y).mp hy a
  have hy2 : 0 < 2 + y.ofLp a := by linarith [hya.1]
  have h2 : (2 : ℝ) ≤ 2 + y.ofLp a := by linarith [hya.1]
  have hden : (16 : ℝ) ≤ (2 + y.ofLp a) ^ 4 :=
    (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) h2 4)
  have hnum : 4 * h.ofLp ⟨(), a⟩ ^ 3 ≤ (2 + y.ofLp a) ^ 4 := by
    have hp3 : h.ofLp ⟨(), a⟩ ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx.1 3))
    (pow_nonneg hy2.le 4))]
  exact (div_le_one_of_le₀ hnum (pow_nonneg hy2.le 4)).trans (by norm_num)

private lemma bpr_hL5 :
    ∀ h ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ y ∈ bprC,
      Matrix.spectralNorm (crossHessianYH bprG h y) ≤ 50 := by
  intro h hh y hy
  rw [crossHessianYH_bprG h (bprC_subset_bprUy hy),
    show (Matrix.of fun (p : Σ _ : Unit, Fin 2) a ↦
        if p.2 = a then -4 * h.ofLp p ^ 4 / (2 + y.ofLp a) ^ 5 else 0) =
      Matrix.of fun (p : Σ _ : Unit, Fin 2) a ↦
        if p.2 = a then -4 * h.ofLp ⟨(), a⟩ ^ 4 / (2 + y.ofLp a) ^ 5 else 0 from by
      ext ⟨i, j⟩ a; cases i; by_cases hja : j = a <;> simp [hja]]
  refine spectralNorm_diagSigma_le _ (by norm_num) fun a ↦ ?_
  have hx := mem_simplexProd_coord_bounds hh a
  have hya := (mem_bprC_iff y).mp hy a
  have hy2 : 0 < 2 + y.ofLp a := by linarith [hya.1]
  have hden : (1 : ℝ) ≤ (2 + y.ofLp a) ^ 5 := one_le_pow₀ (by linarith)
  rw [abs_div, abs_mul, show |(-4 : ℝ)| = 4 by norm_num,
    abs_of_nonneg (pow_nonneg hx.1 4), abs_of_pos (by positivity : 0 < (2 + y.ofLp a) ^ 5)]
  refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
  have hnum : 4 * h.ofLp ⟨(), a⟩ ^ 4 ≤ 4 := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) (by norm_num : (0 : ℝ) ≤ 4)
  have hmul : 50 ≤ 50 * (2 + y.ofLp a) ^ 5 := by
    simpa using mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 50)
  linarith

private lemma bpr_hL6_cross :
    ∀ h ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ y₁ ∈ bprC, ∀ y₂ ∈ bprC,
      Matrix.spectralNorm (crossHessianYH bprG h y₁ - crossHessianYH bprG h y₂) ≤
        50 * ‖y₁ - y₂‖ := by
  intro h hh y₁ hy₁ y₂ hy₂
  rw [crossHessianYH_bprG h (bprC_subset_bprUy hy₁),
    crossHessianYH_bprG h (bprC_subset_bprUy hy₂)]
  rw [show (Matrix.of fun (p : Σ _ : Unit, Fin 2) a ↦
        if p.2 = a then -4 * h.ofLp p ^ 4 / (2 + y₁.ofLp a) ^ 5 else 0) -
      (Matrix.of fun (p : Σ _ : Unit, Fin 2) a ↦
        if p.2 = a then -4 * h.ofLp p ^ 4 / (2 + y₂.ofLp a) ^ 5 else 0) =
      Matrix.of fun (p : Σ _ : Unit, Fin 2) a ↦
        if p.2 = a then -4 * h.ofLp ⟨(), a⟩ ^ 4 *
          ((2 + y₁.ofLp a)⁻¹ ^ 5 - (2 + y₂.ofLp a)⁻¹ ^ 5) else 0 by
    ext ⟨i, j⟩ a; cases i
    by_cases hja : j = a
    · simp only [Matrix.sub_apply, Matrix.of_apply, hja, ↓reduceIte, div_eq_mul_inv, inv_pow]
      ring
    · simp only [Matrix.sub_apply, Matrix.of_apply, hja, ↓reduceIte, sub_self]]
  refine spectralNorm_diagSigma_le _ (mul_nonneg (by norm_num) (norm_nonneg _)) fun a ↦ ?_
  have hx := mem_simplexProd_coord_bounds hh a
  have hy₁a := (mem_bprC_iff y₁).mp hy₁ a
  have hy₂a := (mem_bprC_iff y₂).mp hy₂ a
  have hdiff := abs_inv_two_add_pow_sub_le hy₁a.1 hy₂a.1 (m := 5) (by omega)
  have ha : |y₁.ofLp a - y₂.ofLp a| ≤ ‖y₁ - y₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) a
  rw [abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num,
    abs_of_nonneg (pow_nonneg hx.1 4)]
  calc 4 * h.ofLp ⟨(), a⟩ ^ 4 * |(2 + y₁.ofLp a)⁻¹ ^ 5 - (2 + y₂.ofLp a)⁻¹ ^ 5|
      ≤ 4 * 1 * (2 * |y₁.ofLp a - y₂.ofLp a|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) (by norm_num))
          hdiff (abs_nonneg _) (by norm_num)
    _ ≤ 50 * ‖y₁ - y₂‖ := by linarith [norm_nonneg (y₁ - y₂)]

private lemma bpr_hL6_hess :
    ∀ h ∈ simplexProd Unit (fun _ ↦ Fin 2), ∀ y₁ ∈ bprC, ∀ y₂ ∈ bprC,
      Matrix.spectralNorm (hessianH bprG h y₁ - hessianH bprG h y₂) ≤ 50 * ‖y₁ - y₂‖ := by
  intro h hh y₁ hy₁ y₂ hy₂
  rw [hessianH_bprG h (bprC_subset_bprUy hy₁), hessianH_bprG h (bprC_subset_bprUy hy₂)]
  rw [show (Matrix.diagonal fun p ↦ 4 * h.ofLp p ^ 3 / (2 + y₁.ofLp p.2) ^ 4) -
      (Matrix.diagonal fun p ↦ 4 * h.ofLp p ^ 3 / (2 + y₂.ofLp p.2) ^ 4) =
      Matrix.diagonal fun p ↦
        4 * h.ofLp p ^ 3 * ((2 + y₁.ofLp p.2)⁻¹ ^ 4 - (2 + y₂.ofLp p.2)⁻¹ ^ 4) by
    ext p q; simp only [Matrix.sub_apply, Matrix.diagonal_apply, div_eq_mul_inv, inv_pow]
    split_ifs <;> ring]
  refine spectralNorm_diagonal_le _ (mul_nonneg (by norm_num) (norm_nonneg _)) fun ⟨i, a⟩ ↦ ?_
  cases i
  have hx := mem_simplexProd_coord_bounds hh a
  have hy₁a := (mem_bprC_iff y₁).mp hy₁ a
  have hy₂a := (mem_bprC_iff y₂).mp hy₂ a
  have hdiff := abs_inv_two_add_pow_sub_le hy₁a.1 hy₂a.1 (m := 4) (by omega)
  have ha : |y₁.ofLp a - y₂.ofLp a| ≤ ‖y₁ - y₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) a
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg hx.1 3)]
  calc 4 * h.ofLp ⟨(), a⟩ ^ 3 * |(2 + y₁.ofLp a)⁻¹ ^ 4 - (2 + y₂.ofLp a)⁻¹ ^ 4|
      ≤ 4 * 1 * (2 * |y₁.ofLp a - y₂.ofLp a|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) (by norm_num))
          hdiff (abs_nonneg _) (by norm_num)
    _ ≤ 50 * ‖y₁ - y₂‖ := by linarith [norm_nonneg (y₁ - y₂)]

end BPRBounds

section BPRWitnessAndConvergence

/-- Complete `ProblemData` instance for the strictly constrained two-link BPR network design
problem (`𝒞 = [0, 1]^2`). -/
noncomputable def bprData : ProblemData Unit (fun _ ↦ Fin 2) (Fin 2) where
  f := bprF
  g := bprG
  C := bprC
  Uh := bprUh
  Uy := bprUy
  η := 1
  Lf := 200
  Ωf := 50
  Lg := 50
  Ωg := 10
  τgh := 50
  τgy := 50
  ρgh := 50
  ρgy := 50
  Λgyh := 50
  hC_nonempty := ⟨0, zero_mem_bprC⟩
  hC_closed := bprC_def ▸ isClosed_networkDesignSet bprCap
  hC_convex := bprC_def ▸ convex_networkDesignSet bprCap
  hUh_open := bprUh_def ▸ isOpen_univ
  hUh_cov := bprUh_def ▸ subset_univ _
  hUy_open := isOpen_bprUy
  hUy_cov := bprC_subset_bprUy
  hf_diff := bprF_differentiableOn
  hg_contDiff := bprG_contDiffOn
  hg_convex := bprG_convexOn
  hη_pos := zero_lt_one
  hLf_pos := by norm_num
  hΩf_nonneg := by norm_num
  hLg_nonneg := by norm_num
  hΩg_pos := by norm_num
  hτgh_nonneg := by norm_num
  hτgy_nonneg := by norm_num
  hρgh_nonneg := by norm_num
  hρgy_nonneg := by norm_num
  hΛgyh_pos := by norm_num
  hU1 := bpr_hU1
  hU2 := bpr_hU2
  hL1 := bpr_hL1
  hL2 := bpr_hL2
  hL3_cross := bpr_hL3_cross
  hL3_hess := bpr_hL3_hess
  hL4 := bpr_hL4
  hL5 := bpr_hL5
  hL6_cross := bpr_hL6_cross
  hL6_hess := bpr_hL6_hess

@[simp] theorem bprData_f : bprData.f = bprF := by dsimp [bprData]
@[simp] theorem bprData_g : bprData.g = bprG := by dsimp [bprData]
@[simp] theorem bprData_C : bprData.C = bprC := by dsimp [bprData]
@[simp] theorem bprData_Uh : bprData.Uh = bprUh := by dsimp [bprData]
@[simp] theorem bprData_Uy : bprData.Uy = bprUy := by dsimp [bprData]
@[simp] theorem bprData_eta : bprData.η = 1 := by dsimp [bprData]
@[simp] theorem bprData_OmegaG : bprData.Ωg = 10 := by dsimp [bprData]

theorem bprData_C_ne_univ : bprData.C ≠ Set.univ := by
  intro hEq
  have hmem : WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ bprData.C := by
    rw [hEq]; exact Set.mem_univ _
  rw [bprData_C, mem_bprC_iff] at hmem
  linarith [(hmem 0).2]

theorem bprData_FObj_nonneg {y : UpperSpace (Fin 2)} (hy : y ∈ bprData.C) : 0 ≤ FObj bprData y := by
  rw [FObj_def, bprData_f, bprF_eq, fstLower_joinZY, sndUpper_joinZY]
  have hh : ∀ p, 0 ≤ (hStar bprData y).ofLp p :=
    mem_nonnegOrthant_iff.mp (simplexProd_subset_nonnegOrthant (hStar_mem_simplexProd bprData y))
  have hy0 : ∀ a, 0 ≤ y.ofLp a := fun a ↦ ((mem_bprC_iff y).mp (bprData_C ▸ hy) a).1
  refine Finset.sum_nonneg fun a _ ↦ ?_
  have hxa : 0 ≤ (hStar bprData y).ofLp ⟨(), a⟩ := hh ⟨(), a⟩
  have hya : 0 ≤ y.ofLp a := hy0 a
  positivity

/-- Non-vacuity witness instantiating `constrained_convergence bprData` with explicit
`y0 := 0 ∈ bprData.C`, `h0 := barycenterSimplexProd _ _`, and `FInf := 0` on the strictly
constrained set `bprData.C ≠ Set.univ`. -/
theorem constrained_convergence_nonvacuous :
    bprData.C ≠ Set.univ ∧
      ∃ barα underlineβ overlineβ : ℝ,
        0 < barα ∧ 0 < underlineβ ∧ underlineβ < overlineβ ∧
        ∀ {aStep bStep : ℝ}, 0 < aStep → aStep ≤ barα →
          underlineβ ≤ bStep → bStep ≤ overlineβ →
          ∃ (D0 : ℕ) (lam : ℝ) (c1 c2 : ℝ),
            0 < lam ∧ lam < 1 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧
            ∀ {D K : ℕ}, D0 ≤ D → 0 < K →
              (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
                Metric.infDist (-gradient (FObj bprData)
                  (algoY bprData D (fun _ ↦ aStep) (fun _ ↦ bStep)
                    (barycenterSimplexProd Unit (fun _ ↦ Fin 2)) (0 : UpperSpace (Fin 2)) k))
                  (Optimization.normalCone bprData.C
                    (algoY bprData D (fun _ ↦ aStep) (fun _ ↦ bStep)
                      (barycenterSimplexProd Unit (fun _ ↦ Fin 2))
                      (0 : UpperSpace (Fin 2)) k)) ^ 2 ≤
                c1 / (K : ℝ) + c2 * lam ^ D := by
  refine ⟨bprData_C_ne_univ, ?_⟩
  obtain ⟨barα, underlineβ, overlineβ, hα, hβ1, hβ2, hconv⟩ := constrained_convergence bprData
  refine ⟨barα, underlineβ, overlineβ, hα, hβ1, hβ2, ?_⟩
  intro aStep bStep ha_pos ha_le hb_lo hb_hi
  obtain ⟨D0, lam, hlam0, hlam1, hrest⟩ := hconv ha_pos ha_le hb_lo hb_hi
  have hy0 : (0 : UpperSpace (Fin 2)) ∈ bprData.C := by rw [bprData_C]; exact zero_mem_bprC
  have hh0 : barycenterSimplexProd Unit (fun _ ↦ Fin 2) ∈
      interiorSimplexProd Unit (fun _ ↦ Fin 2) bprData.Ωg bprData.η :=
    barycenterSimplexProd_mem_interiorSimplexProd Unit (fun _ ↦ Fin 2)
      bprData.hΩg_pos.le bprData.hη_pos
  obtain ⟨c1, c2, hc1, hc2, hrate⟩ :=
    hrest hy0 hh0 (fun y hy ↦ bprData_FObj_nonneg hy)
  exact ⟨D0, lam, c1, c2, hlam0, hlam1, hc1, hc2, hrate⟩

end BPRWitnessAndConvergence

section TrafficSignalControlNonempty

/-- Nonemptiness of the traffic signal control polyhedron `trafficControlSet` (Section 4.3) under
cyclic phase precedence `Ω` and cycle-feasibility of minimum green plus clearance times. -/
theorem nonempty_trafficControlSet {M : Type*} {γ : M → Type*}
    [∀ m, Fintype (γ m)] [∀ m, LinearOrder (γ m)]
    {ςMin ςMax lambdaMin : ℝ} {τ Ω : ∀ m, γ m → γ m → ℝ}
    (hς0 : 0 ≤ ςMin) (hς : ςMin ≤ ςMax) (hlam0 : 0 ≤ lambdaMin)
    (hlam1 : lambdaMin * ςMin ≤ 1)
    (hΩ : ∀ m j l, j ≠ l → Ω m j l = if j < l then 0 else 1)
    (hcycle : ∀ m,
      ∑ j : γ m,
        (lambdaMin + (Finset.univ.sup (fun l ↦ Real.toNNReal (τ m j l)) : ℝ≥0)) * ςMin ≤ 1) :
    (trafficControlSet ςMin ςMax lambdaMin τ Ω).Nonempty := by
  classical
  let sLT : ∀ m, γ m → Finset (γ m) := fun m x ↦ Finset.univ.filter (fun k ↦ k < x)
  let w : ∀ m, γ m → ℝ := fun m j ↦
    (lambdaMin + (Finset.univ.sup (fun l ↦ Real.toNNReal (τ m j l)) : ℝ≥0)) * ςMin
  have hw_nn : ∀ m j, 0 ≤ w m j := fun m j ↦
    mul_nonneg (add_nonneg hlam0 (NNReal.coe_nonneg _)) hς0
  let y : UpperSpace (SignalIndex M γ) := WithLp.toLp 2 fun
    | .inl () => ςMin
    | .inr (.inl ⟨m, j⟩) => ∑ k ∈ sLT m j, w m k
    | .inr (.inr ⟨_, _⟩) => lambdaMin * ςMin
  refine ⟨y, (mem_trafficControlSet_iff ςMin ςMax lambdaMin τ Ω y).mpr ?_⟩
  refine ⟨le_rfl, hς, fun m j ↦ ⟨le_rfl, hlam1⟩, fun m j l hjl ↦ ?_⟩
  have hτ : lambdaMin * ςMin + τ m j l * ςMin ≤ w m j := by
    have hle : τ m j l ≤ (Finset.univ.sup (fun l' ↦ Real.toNNReal (τ m j l')) : ℝ≥0) :=
      (Real.le_coe_toNNReal (τ m j l)).trans
        (NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun l' ↦ Real.toNNReal (τ m j l')) (Finset.mem_univ l)))
    calc lambdaMin * ςMin + τ m j l * ςMin = (lambdaMin + τ m j l) * ςMin := by ring
      _ ≤ w m j := mul_le_mul_of_nonneg_right (add_le_add le_rfl hle) hς0
  have hj_notMem : j ∉ sLT m j := by simp [sLT]
  change (∑ k ∈ sLT m j, w m k) + lambdaMin * ςMin + τ m j l * ςMin ≤
    (∑ k ∈ sLT m l, w m k) + Ω m j l
  rw [hΩ m j l hjl]
  rcases lt_or_gt_of_ne hjl with hlt | hgt
  · simp only [hlt, ↓reduceIte, add_zero]
    have hsub : insert j (sLT m j) ⊆ sLT m l := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hk').2.trans hlt⟩
    have hsum : (∑ k ∈ sLT m j, w m k) + w m j ≤ ∑ k ∈ sLT m l, w m k := by
      rw [add_comm, ← Finset.sum_insert hj_notMem]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hw_nn m k
    linarith
  · simp only [not_lt_of_gt hgt, ↓reduceIte]
    have hsum_le : (∑ k ∈ sLT m j, w m k) + w m j ≤ ∑ k : γ m, w m k := by
      rw [add_comm, ← Finset.sum_insert hj_notMem]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hw_nn m k
    have hl_nn : 0 ≤ ∑ k ∈ sLT m l, w m k := Finset.sum_nonneg fun k _ ↦ hw_nn m k
    linarith [hcycle m]

end TrafficSignalControlNonempty

end Papers.arxiv_2306_14235

