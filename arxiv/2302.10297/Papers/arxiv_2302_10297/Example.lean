module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Bilal Moustaid, Mohamed Laghdir,
   Issam Dali, Ahmed Rikouane, "Sequential Henig proper optimality conditions for multiobjective
   fractional programming problems via sequential proper subdifferential calculus",
   arXiv:2302.10297, https://arxiv.org/abs/2302.10297. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10297.SequentialOptimality
public import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Illustrative Example 1 (`(Q)`), KKT Failure Variant, and Hilbert-Space Witness

This module formalizes Example 1 (`(Q)`, paper lines 787–807) of Moustaid, Laghdir, Dali, and
Rikouane (`arXiv:2302.10297v1`), together with an unrestricted-first-coordinate variant `(Q_unres)`
demonstrating classical KKT failure in the absence of Slater constraint qualification `(C.Q.M₀.R₀)`,
and a concrete infinite-dimensional witness on the reflexive Hilbert space `ℓ²(ℕ, ℝ)` showing that
all hypotheses of Theorems 5, 6, 7, 8, and 9 are jointly satisfiable.

## Main declarations

* Problem data for Example 1 (`(Q)` and prose `(Q_prose)`, lines 789–795): `exampleC`,
  `convex_exampleC`, `isClosed_exampleC`, `exampleH`, `isVecProper_exampleH`,
  `isConeConvex_exampleH`, `isConeEpiClosed_exampleH`, `isStrictStarConeLsc_exampleH`,
  `exampleF`, `exampleFProse`, `exampleG`, `exampleXBar`.
* Feasible set, CQ failure, and sequential optimality (`\label{4.2}`, lines 795–807):
  `fracFeasibleSet_example_eq`, `not_hasMoreauRockafellarCQ_example`,
  `isHenigProperlyEfficient_exampleQ`, `isHenigProperlyEfficient_exampleQProse`.
* Classical KKT failure without CQ (`(Q_unres)`): `exampleCUnres`,
  `fracFeasibleSet_exampleUnres_eq`, `isHenigProperlyEfficient_exampleQUnres`,
  `not_kkt_exampleQUnres`.
* Infinite-dimensional joint witness (`ℓ²(ℕ, ℝ)`): `exists_hilbert_joint_witness`.

## Source correspondence & errata

Read against `Sequential_Henig_proper_optimality_conditions__1_.tex`
(`arXiv:2302.10297v1`, lines 785–807). Display `(Q)` (line 790) writes objective
`(2x/(y+3), 2x/(y²+1))` (`exampleF`, `exampleG`), whereas line 794 writes `f₂(x,y) = -2x`
(`exampleFProse`) and `g₂(x,y) = -y²-1`. Both `exampleF` and `exampleFProse` are proved Henig
properly efficient at `(0, 1/2)` via Theorem 6 (`\label{4.2}`) using explicit conjugate-epigraph
sequences (`c^*_n = (-4, 1/(n+1))` for `exampleF` and `c^*_n = (0, 1/(n+1))` for `exampleFProse`).
-/

namespace Papers.arxiv_2302_10297

open Set Topology Filter
open scoped ENNReal

public section
noncomputable section

private abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2

private def evalL2 (k : ℕ) : L2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k

private lemma reflL2 : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ L2) :=
  ⟨(NormedSpace.inclusionInDoubleDualLi ℝ (E := L2)).injective,
    lp.surjective_inclusionInDoubleDual (p := 2) (by norm_num) (by norm_num)⟩

private lemma reflFin2 :
    Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨(NormedSpace.inclusionInDoubleDualLi ℝ (E := EuclideanSpace ℝ (Fin 2))).injective,
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional⟩

/-! ### Private coordinate and functional helpers on `EuclideanSpace ℝ (Fin 2)` -/

private lemma fin2_add_apply (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (x + y) i = x i + y i := rfl
private lemma fin2_sub_apply (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (x - y) i = x i - y i := rfl
private lemma fin2_smul_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (c • x) i = c * x i := rfl
private lemma fin2_single_apply (i j : Fin 2) (a : ℝ) :
    EuclideanSpace.single i a j = if j = i then a else 0 := Pi.single_apply i a j

private lemma fin2_norm_single_zero : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp

private def fin2Dual (a b : ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  a • EuclideanSpace.proj 0 + b • EuclideanSpace.proj 1

private lemma fin2Dual_apply (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fin2Dual a b p = a * p 0 + b * p 1 := rfl

private lemma fin2Dual_zero_zero :
    fin2Dual 0 0 = (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) := by
  ext p; simp [fin2Dual_apply]

private lemma tendsto_one_div_add_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private lemma tendsto_fin2Dual_zero {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n ↦ fin2Dual (a n) (b n)) atTop (𝓝 0) := by
  have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) =
      (0 : ℝ) • EuclideanSpace.proj 0 + (0 : ℝ) • EuclideanSpace.proj 1 := by simp
  rw [h0]
  exact (ha.smul_const (EuclideanSpace.proj 0)).add (hb.smul_const (EuclideanSpace.proj 1))

private lemma isClosed_orthantPointedCone2 :
    IsClosed (orthantPointedCone 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq : (orthantPointedCone 2 : Set (EuclideanSpace ℝ (Fin 2))) =
      {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} ∩ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} := by
    ext z; simp [Fin.forall_fin_two]
  rw [heq]
  exact (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)

private lemma sq_max_zero_convex {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (max 0 (a * u + b * v)) ^ 2 ≤ a * (max 0 u) ^ 2 + b * (max 0 v) ^ 2 := by
  have h1 : max 0 (a * u + b * v) ≤ a * max 0 u + b * max 0 v :=
    max_le (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 u) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 v) hb))
  have h2 := sq_le_sq' (by linarith [le_max_left 0 (a * u + b * v)]) h1
  have hid : a * (max 0 u) ^ 2 + b * (max 0 v) ^ 2 - (a * max 0 u + b * max 0 v) ^ 2 =
      a * b * (max 0 u - max 0 v) ^ 2 := by
    calc a * (max 0 u) ^ 2 + b * (max 0 v) ^ 2 - (a * max 0 u + b * max 0 v) ^ 2
        = (a + b) * (a * (max 0 u) ^ 2 + b * (max 0 v) ^ 2) -
            (a * max 0 u + b * max 0 v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (max 0 u - max 0 v) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max 0 u - max 0 v))]

private lemma norm2_convex_comb {a b x₁ y₁ x₂ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt ((a * x₁ + b * x₂) ^ 2 + (a * y₁ + b * y₂) ^ 2) ≤
      a * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + b * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
  set s₁ := Real.sqrt (x₁ ^ 2 + y₁ ^ 2); set s₂ := Real.sqrt (x₂ ^ 2 + y₂ ^ 2)
  have hs₁ : 0 ≤ s₁ := Real.sqrt_nonneg _; have hs₂ : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hsq₁ : s₁ ^ 2 = x₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq₂ : s₂ ^ 2 = x₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : x₁ * x₂ + y₁ * y₂ ≤ s₁ * s₂ := by
    rcases le_total (x₁ * x₂ + y₁ * y₂) 0 with hneg | hpos
    · exact hneg.trans (mul_nonneg hs₁ hs₂)
    · have hsq : (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ (s₁ * s₂) ^ 2 := by
        rw [mul_pow, hsq₁, hsq₂]; nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
      nlinarith [mul_nonneg hs₁ hs₂]
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have hexp : (a * s₁ + b * s₂) ^ 2 =
      a ^ 2 * (x₁ ^ 2 + y₁ ^ 2) + b ^ 2 * (x₂ ^ 2 + y₂ ^ 2) + 2 * a * b * (s₁ * s₂) := by
    calc (a * s₁ + b * s₂) ^ 2 = a ^ 2 * s₁ ^ 2 + b ^ 2 * s₂ ^ 2 + 2 * a * b * (s₁ * s₂) := by ring
      _ = _ := by rw [hsq₁, hsq₂]
  have hdiff : (a * s₁ + b * s₂) ^ 2 - ((a * x₁ + b * x₂) ^ 2 + (a * y₁ + b * y₂) ^ 2) =
      2 * a * b * (s₁ * s₂ - (x₁ * x₂ + y₁ * y₂)) := by rw [hexp]; ring
  nlinarith [mul_nonneg (show 0 ≤ 2 * a * b by positivity) (sub_nonneg.mpr hcs)]

/-! ### Section 1: Problem Data for Example 1 (`(Q)` and `(Q_prose)`, lines 787–795) -/

/-- The constraint set `C = ℝ_+ × [0, 1]` of Example 1 (`(Q)`, paper line 792). -/
def exampleC : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

/-- Unfolding lemma for `exampleC`. -/
theorem exampleC_def :
    exampleC = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
  unfold exampleC; rfl

/-- Membership characterization for `exampleC`. -/
@[simp] theorem mem_exampleC_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ exampleC ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by unfold exampleC; exact Iff.rfl

/-- `exampleC` is convex. -/
theorem convex_exampleC : Convex ℝ exampleC := by
  intro p hp q hq a b ha hb hab
  rw [mem_exampleC_iff] at hp hq ⊢; simp only [fin2_add_apply, fin2_smul_apply]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- `exampleC` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_exampleC : IsClosed exampleC := by
  have heq : exampleC = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0} ∩
      ({p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1} ∩ {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ 1}) := by
    ext p; simp
  rw [heq]
  exact (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
    ((isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).inter
      (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const))

private def exampleHVal (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(max 0 (p 0)) ^ 2, Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) - p 1]

private lemma exampleHVal_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    exampleHVal p 0 = (max 0 (p 0)) ^ 2 := rfl
private lemma exampleHVal_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    exampleHVal p 1 = Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) - p 1 := rfl

private lemma continuous_exampleHVal : Continuous exampleHVal := by
  have heq : exampleHVal = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((max 0 (p 0)) ^ 2) • EuclideanSpace.single 0 1 +
        (Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) - p 1) • EuclideanSpace.single 1 1 := by
    ext p i; fin_cases i <;> simp [exampleHVal_apply_zero, exampleHVal_apply_one]
  rw [heq]
  exact (((continuous_const.max (EuclideanSpace.proj 0).continuous).pow 2).smul
      continuous_const).add
    (((((EuclideanSpace.proj 0).continuous.pow 2).add
        ((EuclideanSpace.proj 1).continuous.pow 2)).sqrt.sub
      (EuclideanSpace.proj 1).continuous).smul continuous_const)

/-- The vector constraint mapping `h(x, y) = ((max {0, x})², √(x² + y²) - y)` of Example 1
(paper line 794). -/
def exampleH (p : EuclideanSpace ℝ (Fin 2)) : WithTop (EuclideanSpace ℝ (Fin 2)) :=
  (WithLp.toLp 2 ![(max 0 (p 0)) ^ 2, Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) - p 1] :
    WithTop (EuclideanSpace ℝ (Fin 2)))

/-- Unfolding lemma for `exampleH`. -/
theorem exampleH_def (p : EuclideanSpace ℝ (Fin 2)) :
    exampleH p = (WithLp.toLp 2 ![(max 0 (p 0)) ^ 2,
      Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) - p 1] : WithTop (EuclideanSpace ℝ (Fin 2))) := by
  unfold exampleH; rfl

/-- Evaluation lemma for `exampleH`. -/
@[simp] theorem exampleH_apply (p : EuclideanSpace ℝ (Fin 2)) :
    exampleH p = (WithLp.toLp 2 ![(max 0 (p 0)) ^ 2,
      Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) - p 1] : WithTop (EuclideanSpace ℝ (Fin 2))) := by
  unfold exampleH; rfl

private lemma exampleH_eq_coe_exampleHVal (p : EuclideanSpace ℝ (Fin 2)) :
    exampleH p = (exampleHVal p : WithTop (EuclideanSpace ℝ (Fin 2))) := rfl

/-- `exampleH` is proper (`dom exampleH = univ`). -/
theorem isVecProper_exampleH : IsVecProper exampleH :=
  (isVecProper_iff _).mpr ⟨0, mem_vecDom_iff.mpr (by simp)⟩

/-- `exampleH` is `ℝ²_+`-convex (`IsConeConvex (orthantPointedCone 2) exampleH`). -/
theorem isConeConvex_exampleH : IsConeConvex (orthantPointedCone 2) exampleH := by
  rw [isConeConvex_iff]; intro p₁ p₂ a b ha hb hab
  simp only [exampleH_eq_coe_exampleHVal, extConeSmul_coe, ← WithTop.coe_add,
    coe_extConeLe_coe_iff, coneLe_iff, mem_orthantPointedCone_iff, fin2_sub_apply, fin2_add_apply,
    fin2_smul_apply]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, exampleHVal_apply_zero, fin2_add_apply, fin2_smul_apply]
    linarith [sq_max_zero_convex (u := p₁ 0) (v := p₂ 0) ha hb hab]
  · simp only [Fin.mk_one, exampleHVal_apply_one, fin2_add_apply, fin2_smul_apply]
    linarith [norm2_convex_comb (x₁ := p₁ 0) (y₁ := p₁ 1) (x₂ := p₂ 0) (y₂ := p₂ 1) ha hb]

/-- `exampleH` is `ℝ²_+`-epi-closed (`IsConeEpiClosed (orthantPointedCone 2) exampleH`). -/
theorem isConeEpiClosed_exampleH : IsConeEpiClosed (orthantPointedCone 2) exampleH := by
  rw [isConeEpiClosed_iff]
  have heq : vecEpigraph (orthantPointedCone 2) exampleH =
      ⋂ i : Fin 2, {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        0 ≤ q.2 i - exampleHVal q.1 i} := by
    ext ⟨p, z⟩
    simp only [mem_vecEpigraph_iff, exampleH_eq_coe_exampleHVal, WithTop.coe_eq_coe,
      exists_eq_left', coneLe_iff, mem_orthantPointedCone_iff, fin2_sub_apply, mem_iInter,
      mem_ofPred_eq]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  exact ((EuclideanSpace.proj i).continuous.comp continuous_snd).sub
    ((EuclideanSpace.proj i).continuous.comp (continuous_exampleHVal.comp continuous_fst))

/-- `exampleH` is strict-star `ℝ²_+`-lower semicontinuous. -/
theorem isStrictStarConeLsc_exampleH : IsStrictStarConeLsc (orthantPointedCone 2) exampleH := by
  rw [isStrictStarConeLsc_iff]; intro zStar _
  have heq : vecScalarize zStar exampleH = fun p ↦ ((zStar (exampleHVal p) : ℝ) : EReal) := by
    ext p; exact vecScalarize_apply_coe zStar exampleH (exampleH_eq_coe_exampleHVal p)
  rw [heq]
  exact continuous_coe_real_ereal.comp_lowerSemicontinuous
    (zStar.continuous.comp continuous_exampleHVal).lowerSemicontinuous
    (fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h)

/-- The numerator functions `f₁(x, y) = 2x`, `f₂(x, y) = 2x` matching display `(Q)`
(paper line 790). -/
def exampleF : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun p ↦ 2 * p 0, fun p ↦ 2 * p 0]

/-- Evaluation of `exampleF` at index `0`. -/
@[simp] theorem exampleF_zero (p : EuclideanSpace ℝ (Fin 2)) : exampleF 0 p = 2 * p 0 := by
  simp [exampleF]
/-- Evaluation of `exampleF` at index `1`. -/
@[simp] theorem exampleF_one (p : EuclideanSpace ℝ (Fin 2)) : exampleF 1 p = 2 * p 0 := by
  simp [exampleF]

/-- The prose numerator functions `f₁(x, y) = 2x`, `f₂(x, y) = -2x` (paper line 794). -/
def exampleFProse : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun p ↦ 2 * p 0, fun p ↦ -(2 * p 0)]

/-- Evaluation of `exampleFProse` at index `0`. -/
@[simp] theorem exampleFProse_zero (p : EuclideanSpace ℝ (Fin 2)) :
    exampleFProse 0 p = 2 * p 0 := by simp [exampleFProse]
/-- Evaluation of `exampleFProse` at index `1`. -/
@[simp] theorem exampleFProse_one (p : EuclideanSpace ℝ (Fin 2)) :
    exampleFProse 1 p = -(2 * p 0) := by simp [exampleFProse]

/-- The denominator functions `g₁(x, y) = y + 3`, `g₂(x, y) = y² + 1` of display `(Q)`
(paper line 790). -/
def exampleG : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun p ↦ p 1 + 3, fun p ↦ (p 1) ^ 2 + 1]

/-- Evaluation of `exampleG` at index `0`. -/
@[simp] theorem exampleG_zero (p : EuclideanSpace ℝ (Fin 2)) : exampleG 0 p = p 1 + 3 := by
  simp [exampleG]
/-- Evaluation of `exampleG` at index `1`. -/
@[simp] theorem exampleG_one (p : EuclideanSpace ℝ (Fin 2)) : exampleG 1 p = (p 1) ^ 2 + 1 := by
  simp [exampleG]

/-- The reference feasible point `(x̄, ȳ) = (0, 1/2)` of Example 1 (paper line 795). -/
def exampleXBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]

/-- Coordinate `0` of `exampleXBar`. -/
@[simp] theorem exampleXBar_zero : exampleXBar 0 = 0 := by simp [exampleXBar]
/-- Coordinate `1` of `exampleXBar`. -/
@[simp] theorem exampleXBar_one : exampleXBar 1 = 1 / 2 := by simp [exampleXBar]

/-! ### Section 2: Feasible Set, Failure of CQ, and Sequential Optimality for `(Q)` -/

private lemma exampleH_neg_mem_orthant_iff (p : EuclideanSpace ℝ (Fin 2)) (hy0 : 0 ≤ p 1) :
    -exampleHVal p ∈ orthantPointedCone 2 ↔ p 0 = 0 := by
  rw [mem_orthantPointedCone_iff]; constructor
  · intro hcone
    have h1 := hcone 1; change 0 ≤ -(exampleHVal p 1) at h1
    rw [exampleHVal_apply_one, neg_sub] at h1
    have hsq : (p 0) ^ 2 + (p 1) ^ 2 ≤ (p 1) ^ 2 := (Real.sqrt_le_iff.mp (by linarith)).2
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (p 0)])
  · rintro hp0 i; fin_cases i
    · change 0 ≤ -(exampleHVal p 0); simp [exampleHVal_apply_zero, hp0]
    · change 0 ≤ -(exampleHVal p 1); simp [exampleHVal_apply_one, hp0, Real.sqrt_sq hy0]

/-- The feasible set of Example 1 (`(Q)`) equals `{0} × [0, 1]` (paper line 795). -/
theorem fracFeasibleSet_example_eq :
    fracFeasibleSet exampleC (orthantPointedCone 2) exampleH =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
  ext p
  simp only [mem_fracFeasibleSet_iff, mem_exampleC_iff, exampleH_eq_coe_exampleHVal,
    WithTop.coe_eq_coe, exists_eq_left', mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hy0, hy1⟩, hcone⟩
    exact ⟨(exampleH_neg_mem_orthant_iff p hy0).mp hcone, hy0, hy1⟩
  · rintro ⟨hp0, hy0, hy1⟩
    exact ⟨⟨by linarith, hy0, hy1⟩, (exampleH_neg_mem_orthant_iff p hy0).mpr hp0⟩

/-- Coordinatewise membership characterization of `fracFeasibleSet exampleC ...`. -/
theorem mem_fracFeasibleSet_example_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ fracFeasibleSet exampleC (orthantPointedCone 2) exampleH ↔
      p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by rw [fracFeasibleSet_example_eq]; exact Iff.rfl

/-- `exampleXBar = (0, 1/2)` belongs to the feasible set of `(Q)`. -/
theorem exampleXBar_mem_fracFeasibleSet_example :
    exampleXBar ∈ fracFeasibleSet exampleC (orthantPointedCone 2) exampleH := by
  rw [mem_fracFeasibleSet_example_iff]; norm_num

private lemma not_hasMoreauRockafellarCQ_of_exampleH (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ HasMoreauRockafellarCQ S (orthantPointedCone 2) exampleH := by
  intro hcq
  obtain ⟨a, -, y, hay, hy_int⟩ := (hasMoreauRockafellarCQ_iff _ _ _).mp hcq
  rw [exampleH_eq_coe_exampleHVal, WithTop.coe_eq_coe] at hay; subst hay
  have hy0 : 0 ≤ exampleHVal a 0 := by rw [exampleHVal_apply_zero]; exact sq_nonneg _
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  let z : EuclideanSpace ℝ (Fin 2) := -exampleHVal a - (δ / 2) • EuclideanSpace.single 0 1
  have hz_dist : dist z (-exampleHVal a) < δ := by
    rw [dist_eq_norm, show z - (-exampleHVal a) = -(δ / 2) • EuclideanSpace.single (0 : Fin 2) 1
      by dsimp [z]; module, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith),
      fin2_norm_single_zero, mul_one]
    linarith
  have hz_orth := mem_orthantPointedCone_iff.mp (hball hz_dist) 0
  have hz0 : z 0 = -exampleHVal a 0 - δ / 2 := by dsimp [z]; simp
  linarith

/-- Slater constraint qualification `(C.Q.M₀.R₀)` fails for Example 1 (`(Q)`), because
`h(x, y) ∈ ℝ²_+` for every `(x, y) ∈ C` while `interior (ℝ²_+)` requires strictly positive
coordinates (paper line 795). -/
theorem not_hasMoreauRockafellarCQ_example :
    ¬ HasMoreauRockafellarCQ exampleC (orthantPointedCone 2) exampleH :=
  not_hasMoreauRockafellarCQ_of_exampleH exampleC

private lemma fin2Dual_zero_mem_conjEpigraph_zero :
    (fin2Dual 0 0, (0 : ℝ)) ∈
      conjEpigraph (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ((0 : ℝ) : EReal)) := by
  rw [mem_conjEpigraph_iff, TauCeti.fenchelConjugate_apply]
  exact iSup_le fun p ↦ by
    rw [LinearMap.flip_apply, topDualPairing_apply, fin2Dual_zero_zero,
      zero_apply, EReal.coe_zero, sub_zero]

private lemma fin2Dual_linear_x_mem_conjEpigraph (c : ℝ) (n : ℕ) :
    (fin2Dual c 0, (1 : ℝ) / ((n : ℝ) + 1)) ∈
      conjEpigraph (fun p : EuclideanSpace ℝ (Fin 2) ↦ (((1 : ℝ) * (c * p 0) : ℝ) : EReal)) := by
  rw [mem_conjEpigraph_iff, TauCeti.fenchelConjugate_apply]
  refine iSup_le fun p ↦ ?_
  rw [LinearMap.flip_apply, topDualPairing_apply, fin2Dual_apply, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]

private lemma fin2Dual_zero_one_div_mem_conjEpigraph_zero (n : ℕ) :
    (fin2Dual 0 0, (1 : ℝ) / ((n : ℝ) + 1)) ∈
      conjEpigraph (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (((1 : ℝ) * (0 / (1 : ℝ)) * (-1) : ℝ) : EReal)) := by
  have hfn : (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      (((1 : ℝ) * (0 / (1 : ℝ)) * (-1) : ℝ) : EReal)) = fun _ ↦ (0 : EReal) := by ext p; norm_num
  rw [hfn, mem_conjEpigraph_iff]
  exact ((mem_conjEpigraph_iff).mp fin2Dual_zero_mem_conjEpigraph_zero).trans
    (EReal.coe_le_coe_iff.mpr (by positivity))

private lemma cStar_exampleC_mem_conjEpigraph (a : ℝ) (n : ℕ) (ha : a ≤ 0) :
    (fin2Dual a (1 / ((n : ℝ) + 1)), (1 : ℝ) / ((n : ℝ) + 1)) ∈
      conjEpigraph (TauCeti.erealIndicator exampleC) := by
  rw [mem_conjEpigraph_iff, TauCeti.fenchelConjugate_apply]; refine iSup_le fun p ↦ ?_
  classical
  by_cases hpC : p ∈ exampleC
  · obtain ⟨hx0, _, hy1⟩ := mem_exampleC_iff.mp hpC
    rw [LinearMap.flip_apply, topDualPairing_apply, TauCeti.erealIndicator_of_mem hpC,
      sub_zero, fin2Dual_apply, EReal.coe_le_coe_iff]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hx0,
      show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
  · rw [TauCeti.erealIndicator_of_notMem hpC, EReal.sub_top]; exact bot_le

private lemma exampleG_pos_bounds (p : EuclideanSpace ℝ (Fin 2))
    (hp : p ∈ fracFeasibleSet exampleC (orthantPointedCone 2) exampleH) (i : Fin 2) :
    (1 : ℝ) ≤ exampleG i p ∧ exampleG i p ≤ 4 := by
  obtain ⟨_, hy0, hy1⟩ := mem_fracFeasibleSet_example_iff.mp hp
  fin_cases i
  · simp only [Fin.zero_eta, exampleG_zero]; constructor <;> linarith
  · simp only [Fin.mk_one, exampleG_one]; exact ⟨by nlinarith [sq_nonneg (p 1)], by nlinarith⟩

private lemma isHenigProperlyEfficient_example_of_linear
    (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (c₁ c₂ a : ℝ)
    (hf₀ : f 0 = fun p ↦ c₁ * p 0) (hf₁ : f 1 = fun p ↦ c₂ * p 0)
    (hc_sum : c₁ + c₂ + a = 0) (ha_le : a ≤ 0) :
    IsHenigProperlyEfficient (orthantPointedCone 2)
      (paramObj f exampleG exampleXBar)
      (fracFeasibleSet exampleC (orthantPointedCone 2) exampleH) exampleXBar := by
  let gUnit : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
  have hparam_eq : paramObj f exampleG exampleXBar = paramObj f gUnit exampleXBar := by
    ext p; rw [paramObj_apply, paramObj_apply]; congr 1; ext i
    fin_cases i <;> simp [hf₀, hf₁, gUnit]
  rw [hparam_eq, isHenigProperlyEfficient_paramObj_iff_seq_conjEpigraph reflFin2 reflFin2
    (by norm_num) isClosed_exampleC convex_exampleC isClosed_orthantPointedCone2
    (fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, hf₀]
        exact (c₁ • (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).convexOn convex_univ
      · simp only [Fin.mk_one, hf₁]
        exact (c₂ • (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).convexOn convex_univ)
    (fun _ ↦ concaveOn_const 1 convex_univ)
    (fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, hf₀]
        exact (continuous_const.mul (EuclideanSpace.proj 0).continuous).lowerSemicontinuous
      · simp only [Fin.mk_one, hf₁]
        exact (continuous_const.mul (EuclideanSpace.proj 0).continuous).lowerSemicontinuous)
    (fun _ ↦ lowerSemicontinuous_const)
    (fun i ↦ by fin_cases i <;> simp [hf₀, hf₁]) (fun _ ↦ zero_lt_one)
    isVecProper_exampleH isConeConvex_exampleH isConeEpiClosed_exampleH
    exampleXBar_mem_fracFeasibleSet_example (exampleH_eq_coe_exampleHVal exampleXBar)]
  refine ⟨![1, 1], fun i _ ↦ ![fin2Dual c₁ 0, fin2Dual c₂ 0] i, fun _ _ ↦ fin2Dual 0 0,
    fun _ n ↦ 1 / ((n : ℝ) + 1), fun _ n ↦ 1 / ((n : ℝ) + 1),
    fun n ↦ fin2Dual a (1 / ((n : ℝ) + 1)), fun _ ↦ fin2Dual 0 0,
    fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ 0, fun n ↦ 1 / ((n : ℝ) + 1),
    fun _ ↦ fin2Dual 0 0, fun _ ↦ fin2Dual 0 0,
    fun i ↦ by fin_cases i <;> norm_num,
    fun i n ↦ by
      fin_cases i
      · simpa [hf₀] using fin2Dual_linear_x_mem_conjEpigraph c₁ n
      · simpa [hf₁] using fin2Dual_linear_x_mem_conjEpigraph c₂ n,
    fun i n ↦ by
      fin_cases i
      · simpa [hf₀, gUnit] using fin2Dual_zero_one_div_mem_conjEpigraph_zero n
      · simpa [hf₁, gUnit] using fin2Dual_zero_one_div_mem_conjEpigraph_zero n,
    fun n ↦ cStar_exampleC_mem_conjEpigraph a n ha_le,
    fun _ ↦ (mem_dualCone_iff).mpr fun _ _ ↦ by simp [fin2Dual_zero_zero],
    fun _ ↦ by positivity,
    fun _ ↦ (mem_dualCone_iff).mpr fun _ _ ↦ by simp [fin2Dual_zero_zero],
    fun _ ↦ by
      have hvec : vecScalarize (-fin2Dual 0 0) exampleH = fun _ ↦ (0 : EReal) := by
        ext p; rw [vecScalarize_apply_coe _ exampleH (exampleH_eq_coe_exampleHVal p)]
        simp [fin2Dual_zero_zero]
      rw [hvec]; exact fin2Dual_zero_mem_conjEpigraph_zero, ?_, ?_, ?_⟩
  · have hsum_eq : (fun n : ℕ ↦ ∑ i : Fin 2, ![fin2Dual c₁ 0, fin2Dual c₂ 0] i +
        ∑ _ : Fin 2, fin2Dual 0 0 + fin2Dual a (1 / ((n : ℝ) + 1)) + fin2Dual 0 0) =
        fun n : ℕ ↦ fin2Dual 0 (1 / ((n : ℝ) + 1)) := by
      ext n p; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, fin2Dual_apply]
      linear_combination (p 0) * hc_sum
    rw [hsum_eq]; exact tendsto_fin2Dual_zero tendsto_const_nhds tendsto_one_div_add_one
  · simp [fin2Dual_zero_zero]
  · have hsum_r : (fun n : ℕ ↦ ∑ _ : Fin 2, (1 : ℝ) / ((n : ℝ) + 1) +
        ∑ _ : Fin 2, (1 : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) + 0 + 1 / ((n : ℝ) + 1)) =
        fun n : ℕ ↦ 6 * ((1 : ℝ) / ((n : ℝ) + 1)) := by ext n; simp; ring
    rw [hsum_r]; simpa using tendsto_one_div_add_one.const_mul 6

/-- **Example 1 (`(Q)`, paper lines 789–807)**: `(x̄, ȳ) = (0, 1/2)` is a Henig properly
efficient solution of `(Q)` despite the failure of `(C.Q.M₀.R₀)`, verified via Lemma 2
(`isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds`) and Theorem 6 (`\label{4.2}`,
`isHenigProperlyEfficient_paramObj_iff_seq_conjEpigraph`) using the explicit conjugate-epigraph
sequences `λ = (1, 1)`, `x^*_{1,n} = (2, 0)`, `x^*_{2,n} = (2, 0)`, `w^*_{i,n} = (0, 0)`,
`c^*_n = (-4, 1/(n+1))`, `u^*_n = (0, 0)`, `y^*_n = v^*_n = (0, 0)`. -/
theorem isHenigProperlyEfficient_exampleQ :
    IsHenigProperlyEfficient (orthantPointedCone 2) (fracObj exampleF exampleG)
      (fracFeasibleSet exampleC (orthantPointedCone 2) exampleH) exampleXBar := by
  rw [isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds (by norm_num)
    (c := 1) (C_hi := 4) zero_lt_one exampleG_pos_bounds exampleXBar]
  exact isHenigProperlyEfficient_example_of_linear exampleF 2 2 (-4)
    (by ext p; exact exampleF_zero p) (by ext p; exact exampleF_one p)
    (by norm_num) (by norm_num)

/-- **Example 1 prose variant (`exampleFProse`, paper lines 794–807)**: `(0, 1/2)` is Henig
properly efficient for the parametric problem associated with `f₁(x,y) = 2x`, `f₂(x,y) = -2x`,
verified via Theorem 6 (`isHenigProperlyEfficient_paramObj_iff_seq_conjEpigraph`) with
`x^*_{1,n} = (2, 0)`, `x^*_{2,n} = (-2, 0)`, and `c^*_n = (0, 1/(n+1))`. -/
theorem isHenigProperlyEfficient_exampleQProse :
    IsHenigProperlyEfficient (orthantPointedCone 2)
      (paramObj exampleFProse exampleG exampleXBar)
      (fracFeasibleSet exampleC (orthantPointedCone 2) exampleH) exampleXBar :=
  isHenigProperlyEfficient_example_of_linear exampleFProse 2 (-2) 0
    (by ext p; exact exampleFProse_zero p) (by ext p; rw [exampleFProse_one]; ring)
    (by norm_num) le_rfl

/-! ### Section 3: Variant `(Q_unres)` — Sequential Optimality vs. Classical KKT Failure -/

/-- The unrestricted-first-coordinate set `C_unres = ℝ × [0, 1]` for variant `(Q_unres)`. -/
def exampleCUnres : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 1 ∧ p 1 ≤ 1}

/-- Unfolding lemma for `exampleCUnres`. -/
theorem exampleCUnres_def :
    exampleCUnres = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ p 1 ≤ 1} := by
  unfold exampleCUnres; rfl

/-- Membership characterization for `exampleCUnres`. -/
@[simp] theorem mem_exampleCUnres_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ exampleCUnres ↔ 0 ≤ p 1 ∧ p 1 ≤ 1 := by unfold exampleCUnres; exact Iff.rfl

/-- `exampleCUnres` is convex. -/
theorem convex_exampleCUnres : Convex ℝ exampleCUnres := by
  intro p hp q hq a b ha hb hab
  rw [mem_exampleCUnres_iff] at hp hq ⊢; simp only [fin2_add_apply, fin2_smul_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- `exampleCUnres` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_exampleCUnres : IsClosed exampleCUnres :=
  (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).inter
    (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const)

/-- Relaxing `x ≥ 0` to `x ∈ ℝ` leaves the feasible set `{0} × [0, 1]` unchanged because
`√(x² + y²) - y ≤ 0` with `y ≥ 0` forces `x = 0`. -/
theorem fracFeasibleSet_exampleUnres_eq :
    fracFeasibleSet exampleCUnres (orthantPointedCone 2) exampleH =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
  ext p
  simp only [mem_fracFeasibleSet_iff, mem_exampleCUnres_iff, exampleH_eq_coe_exampleHVal,
    WithTop.coe_eq_coe, exists_eq_left', mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hy0, hy1⟩, hcone⟩
    exact ⟨(exampleH_neg_mem_orthant_iff p hy0).mp hcone, hy0, hy1⟩
  · rintro ⟨hp0, hy0, hy1⟩
    exact ⟨⟨hy0, hy1⟩, (exampleH_neg_mem_orthant_iff p hy0).mpr hp0⟩

/-- Slater constraint qualification `(C.Q.M₀.R₀)` also fails for `(Q_unres)`. -/
theorem not_hasMoreauRockafellarCQ_exampleUnres :
    ¬ HasMoreauRockafellarCQ exampleCUnres (orthantPointedCone 2) exampleH :=
  not_hasMoreauRockafellarCQ_of_exampleH exampleCUnres

/-- `(x̄, ȳ) = (0, 1/2)` remains Henig properly efficient for `(Q_unres)`. -/
theorem isHenigProperlyEfficient_exampleQUnres :
    IsHenigProperlyEfficient (orthantPointedCone 2) (fracObj exampleF exampleG)
      (fracFeasibleSet exampleCUnres (orthantPointedCone 2) exampleH) exampleXBar := by
  rw [fracFeasibleSet_exampleUnres_eq, ← fracFeasibleSet_example_eq]
  exact isHenigProperlyEfficient_exampleQ

/-- **Failure of classical KKT conditions without CQ on `(Q_unres)`**: although `(0, 1/2)` is
Henig properly efficient for `(Q_unres)`, there exist no `λ₁, λ₂ > 0` and `y^* ∈ ℝ²_+`
satisfying the KKT subdifferential inclusion of Theorem 9 (`\label{optimalite classic}`),
because `h(x, 1/2) = (0, √(x² + 1/4) - 1/2) = O(x²)` for `x < 0` while
`λ₁ f₁(x, 1/2) + λ₂ f₂(x, 1/2) = 2(λ₁ + λ₂) x < 0`. -/
theorem not_kkt_exampleQUnres :
    ¬ ∃ (lam : Fin 2 → ℝ), (∀ i, 0 < lam i) ∧
      ∃ yStar ∈ dualCone (orthantPointedCone 2),
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∈
          TauCeti.subdifferential (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
            (fun x ↦
              ((∑ i : Fin 2, lam i * (exampleF i x -
                (exampleF i exampleXBar / exampleG i exampleXBar) * exampleG i x) : ℝ) : EReal) +
                TauCeti.erealIndicator exampleCUnres x + vecScalarize yStar exampleH x)
            exampleXBar := by
  rintro ⟨lam, hlam_pos, yStar, hyStar_dual, hsub⟩
  set μ₁ : ℝ := yStar (EuclideanSpace.single 1 1)
  have hμ₁_nonneg : 0 ≤ μ₁ := (mem_dualCone_iff.mp hyStar_dual) _
    (mem_orthantPointedCone_iff.mpr fun i ↦ by fin_cases i <;> simp)
  set t : ℝ := (lam 0 + lam 1) / (μ₁ + 1)
  have ht_pos : 0 < t := div_pos (add_pos (hlam_pos 0) (hlam_pos 1)) (by linarith)
  let xTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-t, 1 / 2]
  have hxTest_C : xTest ∈ exampleCUnres := by
    rw [mem_exampleCUnres_iff]; change 0 ≤ (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 ≤ 1; norm_num
  have hxBar_C : exampleXBar ∈ exampleCUnres := by rw [mem_exampleCUnres_iff]; norm_num
  have hxBar_h0 : exampleH exampleXBar = ((0 : EuclideanSpace ℝ (Fin 2)) : WithTop _) := by
    rw [exampleH_eq_coe_exampleHVal, WithTop.coe_eq_coe]; ext i; fin_cases i <;> simp [exampleHVal]
  have hxTest_h : exampleHVal xTest =
      (Real.sqrt (t ^ 2 + 1 / 4) - 1 / 2) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i
    · simp [exampleHVal_apply_zero, xTest, max_eq_left (by linarith : -t ≤ 0)]
    · simp only [Fin.mk_one, exampleHVal_apply_one, xTest, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_sq, fin2_smul_apply, fin2_single_apply, ↓reduceIte, mul_one]
      norm_num
  have hineq :=
    ((TauCeti.mem_subdifferential_iff (B := (topDualPairing ℝ _).flip)).mp hsub).2.2 xTest
  simp only [EReal.coe_zero, add_zero, hxBar_C, TauCeti.erealIndicator_of_mem, hxTest_C,
    vecScalarize_apply_coe yStar exampleH hxBar_h0, map_zero,
    vecScalarize_apply_coe yStar exampleH (exampleH_eq_coe_exampleHVal xTest),
    hxTest_h, map_smul, smul_eq_mul] at hineq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hineq
  simp only [exampleF_zero, exampleF_one, exampleXBar_zero, mul_zero, zero_div, zero_mul,
    sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  change 0 + 0 ≤ lam 0 * (2 * (-t)) + lam 1 * (2 * (-t)) +
    (Real.sqrt (t ^ 2 + 1 / 4) - 1 / 2) * μ₁ at hineq
  have hsqrt_le : Real.sqrt (t ^ 2 + 1 / 4) ≤ 1 / 2 + t ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (t ^ 2)]⟩
  have hmul : (Real.sqrt (t ^ 2 + 1 / 4) - 1 / 2) * μ₁ ≤ t ^ 2 * μ₁ :=
    mul_le_mul_of_nonneg_right (by linarith) hμ₁_nonneg
  have hlin : 2 * (lam 0 + lam 1) ≤ μ₁ * t := by
    have hnonneg := nonneg_of_mul_nonneg_right
      (show 0 ≤ t * (μ₁ * t - 2 * (lam 0 + lam 1)) by linarith) ht_pos
    linarith
  have hlt : μ₁ * t < 2 * (lam 0 + lam 1) := by
    rw [show μ₁ * t = (μ₁ / (μ₁ + 1)) * (lam 0 + lam 1) by dsimp [t]; ring]
    nlinarith [(div_lt_one (by linarith)).mpr (by linarith : μ₁ < μ₁ + 1),
      add_pos (hlam_pos 0) (hlam_pos 1)]
  linarith

/-! ### Section 4: Infinite-Dimensional Reflexive Hilbert Witness (`ℓ²(ℕ, ℝ)`) -/

private lemma hilbert_norm_sq_convex : ConvexOn ℝ Set.univ (fun x : L2 ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hn := convexOn_univ_norm.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hn ⊢
  have hsq := sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) hn
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    linear_combination -(a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]

private lemma hilbert_coord_concave (k : ℕ) :
    ConcaveOn ℝ Set.univ (fun x : L2 ↦ 3 / 2 - (1 / 2) * evalL2 k x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination (3 / 2 : ℝ) * hab

private lemma hilbert_coord_bounds (k : ℕ) {x : L2} (hx : x ∈ Metric.closedBall (0 : L2) 1) :
    (1 : ℝ) ≤ 3 / 2 - (1 / 2) * evalL2 k x ∧ 3 / 2 - (1 / 2) * evalL2 k x ≤ 2 := by
  change (1 : ℝ) ≤ 3 / 2 - (1 / 2) * (x : ℕ → ℝ) k ∧ 3 / 2 - (1 / 2) * (x : ℕ → ℝ) k ≤ 2
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  obtain ⟨hlo, hhi⟩ := abs_le.mp (by
    simpa [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x k).trans hx)
  constructor <;> linarith

/-- **Joint non-vacuity witness on the infinite-dimensional reflexive Hilbert space
`X = ℓ²(ℕ, ℝ)` and `Y = ℝ` (`m = 2`)**: with `C = closedBall 0 1`, `KY = ℝ_+`,
`f₁(x) = ‖x‖²`, `f₂(x) = ‖x‖`, `g₁(x) = 3/2 - (1/2) x₀`, `g₂(x) = 3/2 - (1/2) x₁`, and
`h(x) = -1`, all hypotheses of Theorems 5, 6, 7, 8, and 9 (including Slater CQ `(C.Q.M₀.R₀)`)
hold jointly, and `x̄ = 0` is Henig properly efficient. -/
theorem exists_hilbert_joint_witness :
    ∃ (C : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (KY : PointedCone ℝ ℝ)
      (f g : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (h : lp (fun _ : ℕ ↦ ℝ) 2 → WithTop ℝ),
      Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      IsClosed C ∧ Convex ℝ C ∧ (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ C ∧ IsClosed (KY : Set ℝ) ∧
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ (∀ i, ConcaveOn ℝ Set.univ (g i)) ∧
      (∀ i, LowerSemicontinuous (f i)) ∧ (∀ i, LowerSemicontinuous (fun x ↦ -g i x)) ∧
      (∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x) ∧
      (∀ x ∈ fracFeasibleSet C KY h, ∀ i, (1 : ℝ) ≤ g i x ∧ g i x ≤ 2) ∧
      IsVecProper h ∧ IsConeConvex KY h ∧ IsConeEpiClosed KY h ∧
      (∀ yStar ∈ dualCone KY, LowerSemicontinuous (vecScalarize yStar h)) ∧
      HasMoreauRockafellarCQ C KY h ∧
      (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ fracFeasibleSet C KY h ∧
      h (0 : lp (fun _ : ℕ ↦ ℝ) 2) = ((-1 : ℝ) : WithTop ℝ) ∧
      IsHenigProperlyEfficient (orthantPointedCone 2) (fracObj f g)
        (fracFeasibleSet C KY h) (0 : lp (fun _ : ℕ ↦ ℝ) 2) := by
  let C : Set L2 := Metric.closedBall 0 1
  let KY : PointedCone ℝ ℝ := PointedCone.positive ℝ ℝ
  let f : Fin 2 → L2 → ℝ := ![fun x ↦ ‖x‖ ^ 2, fun x ↦ ‖x‖]
  let g : Fin 2 → L2 → ℝ := ![fun x ↦ 3 / 2 - (1 / 2) * evalL2 0 x,
    fun x ↦ 3 / 2 - (1 / 2) * evalL2 1 x]
  let h : L2 → WithTop ℝ := fun _ ↦ ((-1 : ℝ) : WithTop ℝ)
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have h0C : (0 : L2) ∈ C := Metric.mem_closedBall_self zero_le_one
  have hKY_set : (KY : Set ℝ) = Set.Ici (0 : ℝ) := by ext r; rfl
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i; exacts [hilbert_norm_sq_convex, convexOn_univ_norm]
  have hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i) := fun i ↦ by
    fin_cases i; exacts [hilbert_coord_concave 0, hilbert_coord_concave 1]
  have hf_nonneg : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, 0 ≤ f i x := fun x _ i ↦ by
    fin_cases i; exacts [sq_nonneg _, norm_nonneg _]
  have hg_bounds : ∀ x ∈ fracFeasibleSet C KY h, ∀ i, (1 : ℝ) ≤ g i x ∧ g i x ≤ 2 :=
    fun x hx i ↦ by
      fin_cases i
      exacts [hilbert_coord_bounds 0 (mem_fracFeasibleSet_iff.mp hx).1,
        hilbert_coord_bounds 1 (mem_fracFeasibleSet_iff.mp hx).1]
  have hh_conv : IsConeConvex KY h := by
    rw [isConeConvex_iff]; intro _ _ a b _ _ hab
    simp only [h, extConeSmul_coe, ← WithTop.coe_add, coe_extConeLe_coe_iff, coneLe_iff]
    change 0 ≤ (a * (-1) + b * (-1)) - (-1); linarith
  have hh_epi : IsConeEpiClosed KY h := by
    rw [isConeEpiClosed_iff]
    have heq : vecEpigraph KY h = Set.univ ×ˢ Set.Ici (-1 : ℝ) := by
      ext ⟨x, y⟩
      simp only [mem_vecEpigraph_iff, h, WithTop.coe_eq_coe, exists_eq_left', coneLe_iff,
        mem_prod, mem_univ, true_and, mem_Ici]
      change 0 ≤ y - (-1) ↔ -1 ≤ y; constructor <;> intro <;> linarith
    rw [heq]; exact isClosed_univ.prod isClosed_Ici
  have hcq : HasMoreauRockafellarCQ C KY h := by
    rw [hasMoreauRockafellarCQ_iff]
    refine ⟨0, ⟨h0C, mem_vecDom_iff.mpr (by simp [h])⟩, -1, rfl, ?_⟩
    rw [hKY_set, interior_Ici]; norm_num
  have hxBar : (0 : L2) ∈ fracFeasibleSet C KY h :=
    mem_fracFeasibleSet_iff.mpr ⟨h0C, -1, rfl, by change (0 : ℝ) ≤ -(-1); norm_num⟩
  have hopt : IsHenigProperlyEfficient (orthantPointedCone 2) (fracObj f g)
      (fracFeasibleSet C KY h) (0 : L2) := by
    rw [isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds (by norm_num)
      zero_lt_one hg_bounds (0 : L2),
      isHenigProperlyEfficient_paramObj_iff_kkt_of_cq (by norm_num) hC_conv hf_conv hg_conc
        hf_nonneg (fun x hx i ↦ lt_of_lt_of_le zero_lt_one (hg_bounds x hx i).1)
        hh_conv hcq hxBar rfl]
    refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, 0,
      (mem_dualCone_iff).mpr fun _ _ ↦ by simp, by simp, ?_⟩
    rw [TauCeti.mem_subdifferential_iff (B := (topDualPairing ℝ _).flip)]
    refine ⟨by simp [h0C, h, f], by simp [h0C, h, f], fun x ↦ ?_⟩
    simp only [LinearMap.flip_apply, topDualPairing_apply, zero_apply, EReal.coe_zero, add_zero,
      h0C, TauCeti.erealIndicator_of_mem, vecScalarize_apply_coe (0 : StrongDual ℝ ℝ) h rfl]
    classical
    by_cases hxC : x ∈ C
    · simp only [hxC, TauCeti.erealIndicator_of_mem, add_zero, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, f, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, zero_mul, sub_zero, one_mul, EReal.coe_le_coe_iff]
      linarith [sq_nonneg ‖x‖, norm_nonneg x]
    · rw [TauCeti.erealIndicator_of_notMem hxC]; exact le_top
  exact ⟨C, KY, f, g, h, reflL2,
    ⟨(NormedSpace.inclusionInDoubleDualLi ℝ (E := ℝ)).injective,
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional⟩,
    hC_closed, hC_conv, h0C, by rw [hKY_set]; exact isClosed_Ici, hf_conv, hg_conc,
    fun i ↦ by fin_cases i; exacts [(continuous_norm.pow 2).lowerSemicontinuous,
      continuous_norm.lowerSemicontinuous],
    fun i ↦ by fin_cases i <;>
      exact ((continuous_const.sub
        (continuous_const.mul (evalL2 _).continuous)).neg).lowerSemicontinuous,
    hf_nonneg, hg_bounds, (isVecProper_iff _).mpr ⟨0, mem_vecDom_iff.mpr (by simp [h])⟩,
    hh_conv, hh_epi,
    fun yStar _ ↦ by
      have heq : vecScalarize yStar h = fun _ ↦ ((yStar (-1) : ℝ) : EReal) := by
        ext x; exact vecScalarize_apply_coe yStar h rfl
      rw [heq]; exact lowerSemicontinuous_const,
    hcq, hxBar, rfl, hopt⟩

end
end

end arxiv_2302_10297

end Papers
