module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, Miguel A. Lejeune,
   "Risk-Adaptive Local Decision Rules", arXiv:2310.09844, https://arxiv.org/abs/2310.09844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09844.Defs
public import Papers.arxiv_2310_09844.TrainingProblems
public import Papers.arxiv_2310_09844.RiskMeasures
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Nonasymptotic Error Bounds, MDR, AMDR, and Sign-Constancy Regimes

This module formalizes Section 4 of *Risk-Adaptive Local Decision Rules* (`arXiv:2310.09844`,
Royset and Lejeune, `RoysetLejeune_decisionrules_revision2a.tex`, submitted 2023-10-15): the
uniform lower bound on actual-problem optimal values (`thm:lower`), the Minimum Decision Rule
(MDR) and Adaptive Minimum Decision Rule (AMDR), the nonasymptotic suboptimality guarantees
(`thm:error` parts (i)–(iii)), the Lipschitz sign-constancy regimes (`κ_G · diam Ξ < ε` on `Ξ`
and `< 2ε` on training points), and a concrete non-vacuous intended-domain witness. All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09844.thm_lower`: uniform lower bound on `actualMinVal` across compact
  `Ξ` (`RoysetLejeune_decisionrules_revision2a.tex`, lines 410–470).
- `Papers.arxiv_2310_09844.IsMdrIndex`, `Papers.arxiv_2310_09844.mdrOmega`,
  `Papers.arxiv_2310_09844.mdrDecision`, `Papers.arxiv_2310_09844.IsAmdrIndex`,
  `Papers.arxiv_2310_09844.amdrOmega`, `Papers.arxiv_2310_09844.amdrRule`:
  MDR and AMDR selectors and decision rules (`lines 485–497`).
- `Papers.arxiv_2310_09844.thm_error_i`, `Papers.arxiv_2310_09844.thm_error_ii`,
  `Papers.arxiv_2310_09844.thm_error_iii`: nonasymptotic suboptimality guarantees for MDR, AMDR,
  and direct `(F^ν, G^ν)` evaluations (`lines 502–595`).
- `Papers.arxiv_2310_09844.heaviside_const_on_domain_of_diam_lt_eps`,
  `Papers.arxiv_2310_09844.heaviside_const_on_training_of_diam_lt_two_eps`: Lipschitz
  sign-constancy results (`line 599`).
- `Papers.arxiv_2310_09844.exists_nonvacuous_error_bounds_witness`: concrete non-degenerate
  witness simultaneously satisfying all hypotheses of `thm_lower` and `thm_error_i`–`iii`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set

namespace Papers.arxiv_2310_09844

/-! ### Uniform lower bound (`thm:lower`) -/

section LowerBound

private lemma map_sub_const_of_convexOn_constancy {Ω : Type*} {R₀ : (Ω → ℝ) → ℝ}
    (hR₀_conv : ConvexOn ℝ Set.univ R₀) (hR₀_const : IsRealRiskConstancy R₀)
    (η : Ω → ℝ) (c : ℝ) :
    R₀ (fun ω ↦ η ω - c) = R₀ η - c := by
  have hconst : ∀ d : ℝ, R₀ (d • (1 : Ω → ℝ)) = d := fun d ↦ by
    have hd : d • (1 : Ω → ℝ) = fun _ ↦ d := by ext _; simp
    rw [hd, isRealRiskConstancy_iff.mp hR₀_const d]
  have heq : η = (fun ω ↦ η ω - c) + c • (1 : Ω → ℝ) := by ext ω; simp
  have htr := map_add_smul_of_convexOn_constancy hR₀_conv hconst (fun ω ↦ η ω - c) c
  rw [← heq] at htr
  linarith

variable {Ω : Type*} {r n m : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))} (hΞ : IsCompact Ξ)
variable (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
  (hC : ∀ xy ∈ C, xy.2 ∈ binaryVecSet m)
variable (ψ₀ ψ₀ν : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
  EuclideanSpace ℝ (Fin m) → ℝ)
variable (R₀ : (Ω → ℝ) → ℝ) (hR₀_mono : Monotone R₀) (hR₀_conv : ConvexOn ℝ Set.univ R₀)
  (hR₀_const : IsRealRiskConstancy R₀)
variable (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))) (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
variable (hFset_zero : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin n))) ∈ Fset)
  (hFset_add : ∀ F ∈ Fset, ∀ a : EuclideanSpace ℝ (Fin n), F + ContinuousMap.const ↥Ξ a ∈ Fset)
variable (hGset_zero : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin m))) ∈ Gset)
  (hGset_add : ∀ G ∈ Gset, ∀ b : EuclideanSpace ℝ (Fin m), G + ContinuousMap.const ↥Ξ b ∈ Gset)
variable (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
  (hh_const : ∀ x y, h (ContinuousMap.const ↥Ξ x, ContinuousMap.const ↥Ξ y) = 0)
variable (ξ : Ω → ↥Ξ) (ε : ℝ) (hε : 0 < ε) (δν : EReal) (hδν : (ε : EReal) ≤ δν)
variable {σν κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
variable (hψ₀_lip : ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x y, (x, y) ∈ C →
  |ψ₀ (ξ₁, x, y) - ψ₀ (ξ₂, x, y)| ≤ κ₀ * dist ξ₁ ξ₂)
variable (hψ₀_approx : ∀ ξ₁ ∈ Ξ, ∀ x y, (x, y) ∈ C → |ψ₀ν (ξ₁, x, y) - ψ₀ (ξ₁, x, y)| ≤ σν)

include hΞ hC hR₀_mono hR₀_conv hR₀_const hFset_zero hFset_add hGset_zero hGset_add hh_const
  hε hδν hκ₀ hψ₀_lip hψ₀_approx in
private lemma tpContMinVal_le_actual_add
    {ξ' : EuclideanSpace ℝ (Fin r)} (hξ' : ξ' ∈ Ξ)
    {xbar : EuclideanSpace ℝ (Fin n)} {ybar : EuclideanSpace ℝ (Fin m)} (hxy : (xbar, ybar) ∈ C) :
    tpContMinVal C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Gset h ξ ε δν ≤
      ((ψ₀ (ξ', xbar, ybar) + σν + κ₀ * Metric.diam Ξ : ℝ) : EReal) := by
  obtain ⟨v, hv_margin, hv_heav⟩ := exists_mem_marginSet_heaviside_eq hε hδν (hC _ hxy)
  let Fconst : C(↥Ξ, EuclideanSpace ℝ (Fin n)) := ContinuousMap.const ↥Ξ xbar
  let Gconst : C(↥Ξ, EuclideanSpace ℝ (Fin m)) := ContinuousMap.const ↥Ξ v
  have hfeas : IsTpContFeasible C Fin.elim0 Fin.elim0 Fset Gset ξ ε δν Fconst Gconst := by
    rw [isTpContFeasible_finZero_iff]
    refine ⟨by simpa only [zero_add] using hFset_add 0 hFset_zero xbar,
      by simpa only [zero_add] using hGset_add 0 hGset_zero v, fun ω ↦ ?_, fun ω ↦ ?_⟩
    · simpa only [Fconst, Gconst, ContinuousMap.const_apply, hv_heav] using hxy
    · simpa only [Gconst, ContinuousMap.const_apply] using hv_margin
  refine (tpContMinVal_le_of_feasible (ψ₀ := ψ₀ν) (R₀ := R₀) (h := h) hfeas).trans
    (EReal.coe_le_coe_iff.mpr ?_)
  rw [tpContObj_apply, hh_const xbar v, add_zero]
  have hsub := map_sub_const_of_convexOn_constancy hR₀_conv hR₀_const
    (fun ω ↦ ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fconst (ξ ω), heaviside (Gconst (ξ ω))))
    (ψ₀ (ξ', xbar, ybar))
  have hpt : ∀ ω : Ω,
      ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fconst (ξ ω), heaviside (Gconst (ξ ω))) -
        ψ₀ (ξ', xbar, ybar) ≤ σν + κ₀ * Metric.diam Ξ := fun ω ↦ by
    simp only [Fconst, Gconst, ContinuousMap.const_apply, hv_heav]
    have h1 := (abs_sub_le_iff.mp (hψ₀_approx (ξ ω) (ξ ω).property xbar ybar hxy)).1
    have h2 := (abs_sub_le_iff.mp (hψ₀_lip (ξ ω) (ξ ω).property ξ' hξ' xbar ybar hxy)).1
    have hdist := Metric.dist_le_diam_of_mem hΞ.isBounded (ξ ω).property hξ'
    linarith [mul_le_mul_of_nonneg_left hdist hκ₀]
  have hR_le := (hR₀_mono hpt).trans_eq
    (isRealRiskConstancy_iff.mp hR₀_const (σν + κ₀ * Metric.diam Ξ))
  linarith

include hΞ hC hR₀_mono hR₀_conv hR₀_const hFset_zero hFset_add hGset_zero hGset_add hh_const
  hε hδν hκ₀ hψ₀_lip hψ₀_approx in
/-- **Uniform lower bound** (`thm:lower`, lines 410–470): under monotone convex risk constancy of
`R₀`, vanishing regularization on constant decision rules, `κ₀`-Lipschitzness of `ψ₀`, uniform
`σν`-approximation `|ψ₀ν - ψ₀| ≤ σν`, and constant-shift closure of `(Fset, Gset)` containing
`0`, the continuous training minimum value bounds `actualMinVal` from below uniformly over compact
`Ξ`. -/
theorem thm_lower :
    ∀ ξ' ∈ Ξ,
      tpContMinVal C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Gset h ξ ε δν -
        (σν : EReal) - ((κ₀ * Metric.diam Ξ : ℝ) : EReal) ≤
          actualMinVal C ψ₀ Fin.elim0 ξ' := by
  intro ξ' hξ'
  set m_tp := tpContMinVal C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Gset h ξ ε δν
  set m_act := actualMinVal C ψ₀ Fin.elim0 ξ'
  have hle_of_lt : ∀ b : ℝ, m_act < (b : EReal) →
      m_tp ≤ ((b + σν + κ₀ * Metric.diam Ξ : ℝ) : EReal) := fun b hb ↦ by
    change actualMinVal C ψ₀ Fin.elim0 ξ' < (b : EReal) at hb
    rw [actualMinVal_def, iInf_lt_iff] at hb
    obtain ⟨xy, hxy_lt⟩ := hb
    have hfeas : IsActualFeasible C Fin.elim0 ξ' xy.1 xy.2 :=
      actualPhi_lt_top_iff.mp (hxy_lt.trans (EReal.coe_lt_top _))
    rw [actualPhi_of_feasible hfeas, EReal.coe_lt_coe_iff] at hxy_lt
    exact (tpContMinVal_le_actual_add hΞ C hC ψ₀ ψ₀ν R₀ hR₀_mono hR₀_conv hR₀_const
      Fset Gset hFset_zero hFset_add hGset_zero hGset_add h hh_const ξ ε hε δν hδν
      hκ₀ hψ₀_lip hψ₀_approx hξ' (isActualFeasible_finZero_iff.mp hfeas)).trans
      (EReal.coe_le_coe_iff.mpr (by linarith))
  rcases eq_or_ne m_act ⊤ with htop | hntop
  · rw [htop]; exact le_top
  rcases eq_or_ne m_act ⊥ with hbot | hnbot
  · have hm_tp_le : ∀ M : ℝ, m_tp ≤ (M : EReal) := fun M ↦ by
      have h1 := hle_of_lt (M - σν - κ₀ * Metric.diam Ξ) (hbot ▸ EReal.bot_lt_coe _)
      rwa [show M - σν - κ₀ * Metric.diam Ξ + σν + κ₀ * Metric.diam Ξ = M by ring] at h1
    have hm_tp_bot : m_tp = ⊥ := by
      by_contra hne
      rcases eq_or_ne m_tp ⊤ with htp_top | htp_ntop
      · exact (EReal.coe_lt_top 0).not_ge (htp_top ▸ hm_tp_le 0)
      · set r : ℝ := m_tp.toReal
        have hcoe : (r : EReal) = m_tp := EReal.coe_toReal htp_ntop hne
        have h1 := hm_tp_le (r - 1)
        rw [← hcoe, EReal.coe_le_coe_iff] at h1; linarith
    rw [hm_tp_bot, hbot, EReal.bot_sub, EReal.bot_sub]
  · set m_act_r : ℝ := m_act.toReal
    have hr : (m_act_r : EReal) = m_act := EReal.coe_toReal hntop hnbot
    have hm_tp_add : ∀ γ : ℝ, 0 < γ →
        m_tp ≤ ((m_act_r + γ + σν + κ₀ * Metric.diam Ξ : ℝ) : EReal) := fun γ hγ ↦
      hle_of_lt (m_act_r + γ) (by rw [← hr, EReal.coe_lt_coe_iff]; linarith)
    rcases eq_or_ne m_tp ⊥ with htp_bot | htp_nbot
    · rw [htp_bot, EReal.bot_sub, EReal.bot_sub]; exact bot_le
    rcases eq_or_ne m_tp ⊤ with htp_top | htp_ntop
    · exact absurd (htp_top ▸ hm_tp_add 1 zero_lt_one) (EReal.coe_lt_top _).not_ge
    · set m_tp_r : ℝ := m_tp.toReal
      have ht : (m_tp_r : EReal) = m_tp := EReal.coe_toReal htp_ntop htp_nbot
      have ht_le : m_tp_r ≤ m_act_r + σν + κ₀ * Metric.diam Ξ :=
        le_of_forall_pos_le_add fun γ hγ ↦ by
          have hbound := hm_tp_add γ hγ
          rw [← ht, EReal.coe_le_coe_iff] at hbound; linarith
      rw [← ht, ← hr, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith

end LowerBound

/-! ### MDR and AMDR decision rules -/

section MdrAndAmdr

variable {Ω : Type*} {r n m : ℕ}
variable {Ξ : Set (EuclideanSpace ℝ (Fin r))}
variable (ψ₀ ψ₀ν : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
  EuclideanSpace ℝ (Fin m) → ℝ)
variable (ξ : Ω → ↥Ξ) (Fν : C(↥Ξ, EuclideanSpace ℝ (Fin n)))
  (Gν : C(↥Ξ, EuclideanSpace ℝ (Fin m)))

/-- Predicate asserting that `ων : Ω` minimizes `ω ↦ ψ₀ν (ξ ω, Fν (ξ ω), heaviside (Gν (ξ ω)))`
over `Ω` (`\label{eqn:MDRdef}`, lines 487–489). -/
def IsMdrIndex (ων : Ω) : Prop :=
  ∀ ω : Ω, ψ₀ν ((ξ ων : EuclideanSpace ℝ (Fin r)), Fν (ξ ων), heaviside (Gν (ξ ων))) ≤
    ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω)))

lemma isMdrIndex_def (ων : Ω) :
    IsMdrIndex ψ₀ν ξ Fν Gν ων =
      (∀ ω : Ω, ψ₀ν ((ξ ων : EuclideanSpace ℝ (Fin r)), Fν (ξ ων), heaviside (Gν (ξ ων))) ≤
        ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω)))) :=
  rfl

@[simp, grind =]
lemma isMdrIndex_iff {ψ₀ν : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : Ω → ↥Ξ} {Fν : C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gν : C(↥Ξ, EuclideanSpace ℝ (Fin m))} {ων : Ω} :
    IsMdrIndex ψ₀ν ξ Fν Gν ων ↔
      ∀ ω : Ω, ψ₀ν ((ξ ων : EuclideanSpace ℝ (Fin r)), Fν (ξ ων), heaviside (Gν (ξ ων))) ≤
        ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))) :=
  Iff.rfl

/-- Existence of an MDR minimizing scenario on a nonempty finite space `Ω`. -/
lemma exists_isMdrIndex [Finite Ω] [Nonempty Ω] : ∃ ων : Ω, IsMdrIndex ψ₀ν ξ Fν Gν ων := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨ων, _, hmin⟩ := Finset.univ.exists_min_image
    (fun ω : Ω ↦ ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))))
    Finset.univ_nonempty
  exact ⟨ων, fun ω ↦ hmin ω (Finset.mem_univ ω)⟩

/-- Canonical choice of an MDR minimizing scenario `ω^ν` on `Ω`. -/
def mdrOmega [Finite Ω] [Nonempty Ω] : Ω := (exists_isMdrIndex ψ₀ν ξ Fν Gν).choose

/-- `mdrOmega` satisfies `IsMdrIndex`. -/
lemma isMdrIndex_mdrOmega [Finite Ω] [Nonempty Ω] :
    IsMdrIndex ψ₀ν ξ Fν Gν (mdrOmega ψ₀ν ξ Fν Gν) :=
  (exists_isMdrIndex ψ₀ν ξ Fν Gν).choose_spec

/-- Constant decision `(x^ν, y^ν)` prescribed by the Minimum Decision Rule (MDR). -/
def mdrDecision [Finite Ω] [Nonempty Ω] :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let ων := mdrOmega ψ₀ν ξ Fν Gν
  (Fν (ξ ων), heaviside (Gν (ξ ων)))

lemma mdrDecision_def [Finite Ω] [Nonempty Ω] :
    mdrDecision ψ₀ν ξ Fν Gν =
      (Fν (ξ (mdrOmega ψ₀ν ξ Fν Gν)), heaviside (Gν (ξ (mdrOmega ψ₀ν ξ Fν Gν)))) :=
  rfl

/-- Predicate asserting that `ωbar : Ω` minimizes `ω ↦ ψ₀ (ξ', Fν (ξ ω), heaviside (Gν (ξ ω)))`
at `ξ' : ↥Ξ` (`\label{eqn:AMDRdef}`, lines 493–496). -/
def IsAmdrIndex (ξ' : ↥Ξ) (ωbar : Ω) : Prop :=
  ∀ ω : Ω, ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν (ξ ωbar), heaviside (Gν (ξ ωbar))) ≤
    ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω)))

lemma isAmdrIndex_def (ξ' : ↥Ξ) (ωbar : Ω) :
    IsAmdrIndex ψ₀ ξ Fν Gν ξ' ωbar =
      (∀ ω : Ω, ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν (ξ ωbar), heaviside (Gν (ξ ωbar))) ≤
        ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω)))) :=
  rfl

@[simp, grind =]
lemma isAmdrIndex_iff {ψ₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) → ℝ}
    {ξ : Ω → ↥Ξ} {Fν : C(↥Ξ, EuclideanSpace ℝ (Fin n))}
    {Gν : C(↥Ξ, EuclideanSpace ℝ (Fin m))} {ξ' : ↥Ξ} {ωbar : Ω} :
    IsAmdrIndex ψ₀ ξ Fν Gν ξ' ωbar ↔
      ∀ ω : Ω, ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν (ξ ωbar), heaviside (Gν (ξ ωbar))) ≤
        ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))) :=
  Iff.rfl

/-- Existence of an AMDR minimizing scenario for every `ξ' : ↥Ξ`. -/
lemma exists_isAmdrIndex [Finite Ω] [Nonempty Ω] (ξ' : ↥Ξ) :
    ∃ ωbar : Ω, IsAmdrIndex ψ₀ ξ Fν Gν ξ' ωbar := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨ωbar, _, hmin⟩ := Finset.univ.exists_min_image
    (fun ω : Ω ↦ ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))))
    Finset.univ_nonempty
  exact ⟨ωbar, fun ω ↦ hmin ω (Finset.mem_univ ω)⟩

/-- Canonical choice of an AMDR minimizing scenario `\barω(ξ')` on `Ω`. -/
def amdrOmega [Finite Ω] [Nonempty Ω] (ξ' : ↥Ξ) : Ω :=
  (exists_isAmdrIndex ψ₀ ξ Fν Gν ξ').choose

/-- `amdrOmega` satisfies `IsAmdrIndex`. -/
lemma isAmdrIndex_amdrOmega [Finite Ω] [Nonempty Ω] (ξ' : ↥Ξ) :
    IsAmdrIndex ψ₀ ξ Fν Gν ξ' (amdrOmega ψ₀ ξ Fν Gν ξ') :=
  (exists_isAmdrIndex ψ₀ ξ Fν Gν ξ').choose_spec

/-- Adaptive Minimum Decision Rule `(Fbar, Gbar)` on `↥Ξ`. -/
def amdrRule [Finite Ω] [Nonempty Ω] :
    (↥Ξ → EuclideanSpace ℝ (Fin n)) × (↥Ξ → EuclideanSpace ℝ (Fin m)) :=
  (fun ξ' ↦ Fν (ξ (amdrOmega ψ₀ ξ Fν Gν ξ')), fun ξ' ↦ Gν (ξ (amdrOmega ψ₀ ξ Fν Gν ξ')))

lemma amdrRule_def [Finite Ω] [Nonempty Ω] :
    amdrRule ψ₀ ξ Fν Gν =
      (fun ξ' ↦ Fν (ξ (amdrOmega ψ₀ ξ Fν Gν ξ')),
        fun ξ' ↦ Gν (ξ (amdrOmega ψ₀ ξ Fν Gν ξ'))) :=
  rfl

@[simp, grind =]
lemma amdrRule_fst_apply [Finite Ω] [Nonempty Ω] (ξ' : ↥Ξ) :
    (amdrRule ψ₀ ξ Fν Gν).1 ξ' = Fν (ξ (amdrOmega ψ₀ ξ Fν Gν ξ')) :=
  rfl

@[simp, grind =]
lemma amdrRule_snd_apply [Finite Ω] [Nonempty Ω] (ξ' : ↥Ξ) :
    (amdrRule ψ₀ ξ Fν Gν).2 ξ' = Gν (ξ (amdrOmega ψ₀ ξ Fν Gν ξ')) :=
  rfl

end MdrAndAmdr

/-! ### Nonasymptotic suboptimality guarantees (`thm:error`) -/

section ErrorBounds

variable {Ω : Type*} {r n m : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))} (hΞ : IsCompact Ξ)
variable (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
  (hC : ∀ xy ∈ C, xy.2 ∈ binaryVecSet m)
variable (ψ₀ ψ₀ν : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin n) ×
  EuclideanSpace ℝ (Fin m) → ℝ)
variable (R₀ : (Ω → ℝ) → ℝ) (hR₀_mono : Monotone R₀) (hR₀_conv : ConvexOn ℝ Set.univ R₀)
  (hR₀_const : IsRealRiskConstancy R₀)
variable (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin n))) (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin m)))
variable (hFset_zero : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin n))) ∈ Fset)
  (hFset_add : ∀ F ∈ Fset, ∀ a : EuclideanSpace ℝ (Fin n), F + ContinuousMap.const ↥Ξ a ∈ Fset)
variable (hGset_zero : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin m))) ∈ Gset)
  (hGset_add : ∀ G ∈ Gset, ∀ b : EuclideanSpace ℝ (Fin m), G + ContinuousMap.const ↥Ξ b ∈ Gset)
variable (h : C(↥Ξ, EuclideanSpace ℝ (Fin n)) × C(↥Ξ, EuclideanSpace ℝ (Fin m)) → ℝ)
  (hh_const : ∀ x y, h (ContinuousMap.const ↥Ξ x, ContinuousMap.const ↥Ξ y) = 0)
  (hh_nonneg : ∀ F G, 0 ≤ h (F, G))
variable (ξ : Ω → ↥Ξ) (ε : ℝ) (hε : 0 < ε) (δν : EReal) (hδν : (ε : EReal) ≤ δν)
variable {σν τν κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
variable (hψ₀_lip : ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x y, (x, y) ∈ C →
  |ψ₀ (ξ₁, x, y) - ψ₀ (ξ₂, x, y)| ≤ κ₀ * dist ξ₁ ξ₂)
variable (hψ₀_approx : ∀ ξ₁ ∈ Ξ, ∀ x y, (x, y) ∈ C → |ψ₀ν (ξ₁, x, y) - ψ₀ (ξ₁, x, y)| ≤ σν)
variable (Fν : C(↥Ξ, EuclideanSpace ℝ (Fin n))) (Gν : C(↥Ξ, EuclideanSpace ℝ (Fin m)))
variable (hmin : IsTpContTauMinimizer C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Gset h ξ ε δν τν (Fν, Gν))

include hΞ hC hR₀_mono hR₀_conv hR₀_const hFset_zero hFset_add hGset_zero hGset_add
  hh_const hh_nonneg hε hδν hκ₀ hψ₀_lip hψ₀_approx hmin in
private lemma isActualTauMinimizer_of_tpContTauMinimizer_of_pointwise_lower
    {ξ' : EuclideanSpace ℝ (Fin r)} (hξ' : ξ' ∈ Ξ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hxy : (x, y) ∈ C) {δ_err : ℝ}
    (h_pt : ∀ ω : Ω, ψ₀ (ξ', x, y) - δ_err ≤
      ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω)))) :
    IsActualTauMinimizer C ψ₀ Fin.elim0 ξ' (σν + τν + κ₀ * Metric.diam Ξ + δ_err) x y := by
  rw [isActualTauMinimizer_iff, isActualFeasible_finZero_iff]
  refine ⟨hxy, ?_⟩
  rw [isTpContTauMinimizer_iff] at hmin
  set m_act := actualMinVal C ψ₀ Fin.elim0 ξ'
  set m_tp := tpContMinVal C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Gset h ξ ε δν
  have hm_act_lt : m_act < ⊤ := (actualMinVal_le_of_feasible (ψ₀ := ψ₀)
    (isActualFeasible_finZero_iff.mpr hxy)).trans_lt (EReal.coe_lt_top _)
  have hm_tp_lt : m_tp < ⊤ := (tpContMinVal_le_of_feasible (ψ₀ := ψ₀ν) (R₀ := R₀) (h := h)
    hmin.1).trans_lt (EReal.coe_lt_top _)
  have hm_tp_nbot : m_tp ≠ ⊥ := fun hbot ↦ by
    have hle := hmin.2; rw [hbot, EReal.bot_add] at hle; exact (EReal.bot_lt_coe _).not_ge hle
  have hlower := thm_lower hΞ C hC ψ₀ ψ₀ν R₀ hR₀_mono hR₀_conv hR₀_const
    Fset Gset hFset_zero hFset_add hGset_zero hGset_add h hh_const ξ ε hε δν hδν
    hκ₀ hψ₀_lip hψ₀_approx ξ' hξ'
  have hm_act_nbot : m_act ≠ ⊥ := fun hbot ↦ by
    change m_tp - (σν : EReal) - ((κ₀ * Metric.diam Ξ : ℝ) : EReal) ≤ m_act at hlower
    rw [hbot, ← EReal.coe_toReal hm_tp_lt.ne hm_tp_nbot, ← EReal.coe_sub, ← EReal.coe_sub]
      at hlower
    exact (EReal.bot_lt_coe _).not_ge hlower
  set m_act_r : ℝ := m_act.toReal; set m_tp_r : ℝ := m_tp.toReal
  have hr : (m_act_r : EReal) = m_act := EReal.coe_toReal hm_act_lt.ne hm_act_nbot
  have ht : (m_tp_r : EReal) = m_tp := EReal.coe_toReal hm_tp_lt.ne hm_tp_nbot
  have ht_le : m_tp_r - σν - κ₀ * Metric.diam Ξ ≤ m_act_r := by
    change m_tp - (σν : EReal) - ((κ₀ * Metric.diam Ξ : ℝ) : EReal) ≤ m_act at hlower
    rwa [← ht, ← hr, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hlower
  have hobj_le : tpContObj ψ₀ν R₀ h ξ Fν Gν ≤ m_tp_r + τν := by
    have hle := hmin.2; rwa [← ht, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hR_upper : R₀ (fun ω ↦
      ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω)))) ≤
      m_act_r + σν + τν + κ₀ * Metric.diam Ξ := by
    rw [tpContObj_apply] at hobj_le; linarith [hh_nonneg Fν Gν]
  have hsub := map_sub_const_of_convexOn_constancy hR₀_conv hR₀_const
    (fun ω ↦ ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))))
    (ψ₀ (ξ', x, y))
  have hR_lower : -δ_err ≤ R₀ (fun ω ↦
      ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω)))) -
      ψ₀ (ξ', x, y) := by
    rw [← hsub, ← isRealRiskConstancy_iff.mp hR₀_const (-δ_err)]
    exact hR₀_mono fun ω ↦ by linarith [h_pt ω]
  rw [← hr, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

include hΞ hC hR₀_mono hR₀_conv hR₀_const hFset_zero hFset_add hGset_zero hGset_add
  hh_const hh_nonneg hε hδν hκ₀ hψ₀_lip hψ₀_approx hmin in
/-- **Decision rule guarantee (i) for any MDR minimizing index** (`thm:error`, lines 502–547):
for any `ων` attaining the MDR minimum, `(Fν (ξ ων), heaviside (Gν (ξ ων)))` is a
`(2 * σν + τν + 2 * κ₀ * diam Ξ)`-minimizer of `(AP)(ξ')` for every `ξ' ∈ Ξ`. -/
theorem thm_error_i_of_isMdrIndex (ων : Ω) (hων : IsMdrIndex ψ₀ν ξ Fν Gν ων) :
    ∀ ξ' ∈ Ξ,
      IsActualTauMinimizer C ψ₀ Fin.elim0 ξ' (2 * σν + τν + 2 * κ₀ * Metric.diam Ξ)
        (Fν (ξ ων)) (heaviside (Gν (ξ ων))) := by
  intro ξ' hξ'
  have hxy : (Fν (ξ ων), heaviside (Gν (ξ ων))) ∈ C :=
    (isTpContFeasible_finZero_iff.mp (isTpContTauMinimizer_iff.mp hmin).1).2.2.1 ων
  have hpt : ∀ ω : Ω, ψ₀ (ξ', Fν (ξ ων), heaviside (Gν (ξ ων))) - (σν + κ₀ * Metric.diam Ξ) ≤
      ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))) := fun ω ↦ by
    have h1 := (abs_sub_le_iff.mp (hψ₀_lip ξ' hξ' (ξ ων) (ξ ων).property _ _ hxy)).1
    have hdist := Metric.dist_le_diam_of_mem hΞ.isBounded hξ' (ξ ων).property
    have h2 := (abs_sub_le_iff.mp (hψ₀_approx (ξ ων) (ξ ων).property _ _ hxy)).2
    have h3 := isMdrIndex_iff.mp hων ω
    linarith [mul_le_mul_of_nonneg_left hdist hκ₀]
  have hres := isActualTauMinimizer_of_tpContTauMinimizer_of_pointwise_lower hΞ C hC ψ₀ ψ₀ν R₀
    hR₀_mono hR₀_conv hR₀_const Fset Gset hFset_zero hFset_add hGset_zero hGset_add h hh_const
    hh_nonneg ξ ε hε δν hδν hκ₀ hψ₀_lip hψ₀_approx Fν Gν hmin hξ' hxy hpt
  rwa [show σν + τν + κ₀ * Metric.diam Ξ + (σν + κ₀ * Metric.diam Ξ) =
    2 * σν + τν + 2 * κ₀ * Metric.diam Ξ by ring] at hres

include hΞ hC hR₀_mono hR₀_conv hR₀_const hFset_zero hFset_add hGset_zero hGset_add
  hh_const hh_nonneg hε hδν hκ₀ hψ₀_lip hψ₀_approx hmin in
/-- **Decision rule guarantee (i) for `mdrDecision`** (`thm:error`, lines 502–547). -/
theorem thm_error_i [Finite Ω] [Nonempty Ω] :
    ∀ ξ' ∈ Ξ,
      IsActualTauMinimizer C ψ₀ Fin.elim0 ξ' (2 * σν + τν + 2 * κ₀ * Metric.diam Ξ)
        (mdrDecision ψ₀ν ξ Fν Gν).1 (mdrDecision ψ₀ν ξ Fν Gν).2 :=
  thm_error_i_of_isMdrIndex hΞ C hC ψ₀ ψ₀ν R₀ hR₀_mono hR₀_conv hR₀_const
    Fset Gset hFset_zero hFset_add hGset_zero hGset_add h hh_const hh_nonneg ξ ε hε δν hδν
    hκ₀ hψ₀_lip hψ₀_approx Fν Gν hmin (mdrOmega ψ₀ν ξ Fν Gν)
    (isMdrIndex_mdrOmega ψ₀ν ξ Fν Gν)

include hΞ hC hR₀_mono hR₀_conv hR₀_const hFset_zero hFset_add hGset_zero hGset_add
  hh_const hh_nonneg hε hδν hκ₀ hψ₀_lip hψ₀_approx hmin in
/-- **Decision rule guarantee (ii) for any AMDR selector** (`thm:error`, lines 508–572):
for any `ωbar : ↥Ξ → Ω` attaining the AMDR minimum at each `ξ' : ↥Ξ`,
`(Fν (ξ (ωbar ξ')), heaviside (Gν (ξ (ωbar ξ'))))` is a
`(2 * σν + τν + 2 * κ₀ * diam Ξ)`-minimizer of `(AP)(ξ')`. -/
theorem thm_error_ii_of_isAmdrIndex
    (ωbar : ↥Ξ → Ω) (hωbar : ∀ ξ' : ↥Ξ, IsAmdrIndex ψ₀ ξ Fν Gν ξ' (ωbar ξ')) :
    ∀ ξ' : ↥Ξ,
      IsActualTauMinimizer C ψ₀ Fin.elim0 (ξ' : EuclideanSpace ℝ (Fin r))
        (2 * σν + τν + 2 * κ₀ * Metric.diam Ξ)
        (Fν (ξ (ωbar ξ'))) (heaviside (Gν (ξ (ωbar ξ')))) := by
  intro ξ'
  have hxy_ω : ∀ ω : Ω, (Fν (ξ ω), heaviside (Gν (ξ ω))) ∈ C :=
    (isTpContFeasible_finZero_iff.mp (isTpContTauMinimizer_iff.mp hmin).1).2.2.1
  have hpt : ∀ ω : Ω,
      ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν (ξ (ωbar ξ')), heaviside (Gν (ξ (ωbar ξ')))) -
        (σν + κ₀ * Metric.diam Ξ) ≤
      ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))) := fun ω ↦ by
    have h1 := isAmdrIndex_iff.mp (hωbar ξ') ω
    have h2 := (abs_sub_le_iff.mp
      (hψ₀_lip ξ' ξ'.property (ξ ω) (ξ ω).property _ _ (hxy_ω ω))).1
    have hdist := Metric.dist_le_diam_of_mem hΞ.isBounded ξ'.property (ξ ω).property
    have h3 := (abs_sub_le_iff.mp
      (hψ₀_approx (ξ ω) (ξ ω).property (Fν (ξ ω)) (heaviside (Gν (ξ ω))) (hxy_ω ω))).2
    linarith [mul_le_mul_of_nonneg_left hdist hκ₀]
  have hres := isActualTauMinimizer_of_tpContTauMinimizer_of_pointwise_lower hΞ C hC ψ₀ ψ₀ν R₀
    hR₀_mono hR₀_conv hR₀_const Fset Gset hFset_zero hFset_add hGset_zero hGset_add h hh_const
    hh_nonneg ξ ε hε δν hδν hκ₀ hψ₀_lip hψ₀_approx Fν Gν hmin ξ'.property
    (hxy_ω (ωbar ξ')) hpt
  rwa [show σν + τν + κ₀ * Metric.diam Ξ + (σν + κ₀ * Metric.diam Ξ) =
    2 * σν + τν + 2 * κ₀ * Metric.diam Ξ by ring] at hres

include hΞ hC hR₀_mono hR₀_conv hR₀_const hFset_zero hFset_add hGset_zero hGset_add
  hh_const hh_nonneg hε hδν hκ₀ hψ₀_lip hψ₀_approx hmin in
/-- **Decision rule guarantee (ii) for `amdrRule`** (`thm:error`, lines 508–572). -/
theorem thm_error_ii [Finite Ω] [Nonempty Ω] :
    ∀ ξ' : ↥Ξ,
      IsActualTauMinimizer C ψ₀ Fin.elim0 (ξ' : EuclideanSpace ℝ (Fin r))
        (2 * σν + τν + 2 * κ₀ * Metric.diam Ξ)
        ((amdrRule ψ₀ ξ Fν Gν).1 ξ') (heaviside ((amdrRule ψ₀ ξ Fν Gν).2 ξ')) :=
  thm_error_ii_of_isAmdrIndex hΞ C hC ψ₀ ψ₀ν R₀ hR₀_mono hR₀_conv hR₀_const
    Fset Gset hFset_zero hFset_add hGset_zero hGset_add h hh_const hh_nonneg ξ ε hε δν hδν
    hκ₀ hψ₀_lip hψ₀_approx Fν Gν hmin (amdrOmega ψ₀ ξ Fν Gν)
    (isAmdrIndex_amdrOmega ψ₀ ξ Fν Gν)

include hΞ hC hR₀_mono hR₀_conv hR₀_const hFset_zero hFset_add hGset_zero hGset_add
  hh_const hh_nonneg hε hδν hκ₀ hψ₀_lip hψ₀_approx hmin in
/-- **Decision rule guarantee (iii) for direct `(Fν, Gν)` evaluation** (`thm:error`,
lines 512–595): for any `ξ' : ↥Ξ` where `(Fν ξ', heaviside (Gν ξ')) ∈ C` and
`heaviside (Gν ξ') = heaviside (Gν (ξ ω))` for all `ω`, `(Fν ξ', heaviside (Gν ξ'))` is a
`(2 * σν + τν + (κ₀ + κ₀' * √(1 + lam²)) * diam Ξ)`-minimizer of `(AP)(ξ')`. -/
theorem thm_error_iii {κ₀' lam : ℝ} (hκ₀' : 0 ≤ κ₀')
    (hFν_lip : ∀ ξ₁ ξ₂ : ↥Ξ, dist (Fν ξ₁) (Fν ξ₂) ≤ lam * dist ξ₁ ξ₂)
    (hψ₀_joint : ∀ ξ'' ∈ Ξ, ∀ ξ' ∈ Ξ, ∀ x'' x' y, (x'', y) ∈ C → (x', y) ∈ C →
      |ψ₀ (ξ'', x'', y) - ψ₀ (ξ', x', y)| ≤
        κ₀' * Real.sqrt (dist ξ'' ξ' ^ 2 + dist x'' x' ^ 2))
    (ξ' : ↥Ξ) (hξ'_C : (Fν ξ', heaviside (Gν ξ')) ∈ C)
    (hGν_const : ∀ ω : Ω, heaviside (Gν ξ') = heaviside (Gν (ξ ω))) :
    IsActualTauMinimizer C ψ₀ Fin.elim0 (ξ' : EuclideanSpace ℝ (Fin r))
      (2 * σν + τν + (κ₀ + κ₀' * Real.sqrt (1 + lam ^ 2)) * Metric.diam Ξ)
      (Fν ξ') (heaviside (Gν ξ')) := by
  have hxy_ω : ∀ ω : Ω, (Fν (ξ ω), heaviside (Gν (ξ ω))) ∈ C :=
    (isTpContFeasible_finZero_iff.mp (isTpContTauMinimizer_iff.mp hmin).1).2.2.1
  have hpt : ∀ ω : Ω,
      ψ₀ ((ξ' : EuclideanSpace ℝ (Fin r)), Fν ξ', heaviside (Gν ξ')) -
        (σν + κ₀' * Real.sqrt (1 + lam ^ 2) * Metric.diam Ξ) ≤
      ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))) := fun ω ↦ by
    have hC_ω : (Fν (ξ ω), heaviside (Gν ξ')) ∈ C := hGν_const ω ▸ hxy_ω ω
    have h1 := (abs_sub_le_iff.mp (hψ₀_joint ξ' ξ'.property (ξ ω) (ξ ω).property
      (Fν ξ') (Fν (ξ ω)) (heaviside (Gν ξ')) hξ'_C hC_ω)).1
    have hdist := Metric.dist_le_diam_of_mem hΞ.isBounded ξ'.property (ξ ω).property
    have hF_sq : dist (Fν ξ') (Fν (ξ ω)) ^ 2 ≤
        lam ^ 2 * dist (ξ' : EuclideanSpace ℝ (Fin r)) (ξ ω : EuclideanSpace ℝ (Fin r)) ^ 2 := by
      have hsq : dist (Fν ξ') (Fν (ξ ω)) ^ 2 ≤ (lam * dist ξ' (ξ ω)) ^ 2 := by
        nlinarith [hFν_lip ξ' (ξ ω), dist_nonneg (x := Fν ξ') (y := Fν (ξ ω))]
      simpa only [Subtype.dist_eq, mul_pow] using hsq
    have hdist_sq : dist (ξ' : EuclideanSpace ℝ (Fin r)) (ξ ω : EuclideanSpace ℝ (Fin r)) ^ 2 ≤
        Metric.diam Ξ ^ 2 := by
      nlinarith [dist_nonneg (x := (ξ' : EuclideanSpace ℝ (Fin r)))
        (y := (ξ ω : EuclideanSpace ℝ (Fin r)))]
    have hsum_sq : dist (ξ' : EuclideanSpace ℝ (Fin r)) (ξ ω : EuclideanSpace ℝ (Fin r)) ^ 2 +
        dist (Fν ξ') (Fν (ξ ω)) ^ 2 ≤ (1 + lam ^ 2) * Metric.diam Ξ ^ 2 := by
      nlinarith [sq_nonneg lam]
    have h2 : κ₀' * Real.sqrt
        (dist (ξ' : EuclideanSpace ℝ (Fin r)) (ξ ω : EuclideanSpace ℝ (Fin r)) ^ 2 +
          dist (Fν ξ') (Fν (ξ ω)) ^ 2) ≤ κ₀' * Real.sqrt (1 + lam ^ 2) * Metric.diam Ξ := by
      calc κ₀' * Real.sqrt _
          ≤ κ₀' * Real.sqrt ((1 + lam ^ 2) * Metric.diam Ξ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_sq) hκ₀'
        _ = κ₀' * Real.sqrt (1 + lam ^ 2) * Metric.diam Ξ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq Metric.diam_nonneg, mul_assoc]
    have h3 := (abs_sub_le_iff.mp
      (hψ₀_approx (ξ ω) (ξ ω).property (Fν (ξ ω)) (heaviside (Gν (ξ ω))) (hxy_ω ω))).2
    have heq' : ψ₀ ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν ξ')) =
        ψ₀ ((ξ ω : EuclideanSpace ℝ (Fin r)), Fν (ξ ω), heaviside (Gν (ξ ω))) := by
      rw [hGν_const ω]
    linarith
  have hres := isActualTauMinimizer_of_tpContTauMinimizer_of_pointwise_lower hΞ C hC ψ₀ ψ₀ν R₀
    hR₀_mono hR₀_conv hR₀_const Fset Gset hFset_zero hFset_add hGset_zero hGset_add h hh_const
    hh_nonneg ξ ε hε δν hδν hκ₀ hψ₀_lip hψ₀_approx Fν Gν hmin ξ'.property hξ'_C hpt
  rwa [show σν + τν + κ₀ * Metric.diam Ξ + (σν + κ₀' * Real.sqrt (1 + lam ^ 2) * Metric.diam Ξ) =
    2 * σν + τν + (κ₀ + κ₀' * Real.sqrt (1 + lam ^ 2)) * Metric.diam Ξ by ring] at hres

end ErrorBounds

/-! ### Lipschitz sign-constancy lemmas (`line 599`) -/

section SignConstancy

/-- If `Ξ` is bounded, `G (ξ ω) ∈ marginSet m ε δν` for some training point `ω`, `G` has
componentwise Lipschitz modulus `κG`, and `κG * diam Ξ < ε`, then every component `G · i` has
constant strict sign across all of `Ξ` and `heaviside (G ξ') = heaviside (G (ξ ω))` for all
`ξ' ∈ Ξ` and `ω ∈ Ω`. -/
theorem heaviside_const_on_domain_of_diam_lt_eps {Ω : Type*} [Nonempty Ω] {r m : ℕ}
    {Ξ : Set (EuclideanSpace ℝ (Fin r))} (hΞ : Bornology.IsBounded Ξ)
    {ξ : Ω → ↥Ξ} {G : ↥Ξ → EuclideanSpace ℝ (Fin m)} {ε κG : ℝ} {δν : EReal}
    (hmargin : ∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δν)
    (hG_lip : ∀ ξ₁ ξ₂ : ↥Ξ, ∀ i : Fin m, |G ξ₁ i - G ξ₂ i| ≤ κG * dist ξ₁ ξ₂)
    (hdiam : κG * Metric.diam Ξ < ε) :
    (∀ i : Fin m, (∀ ξ'' : ↥Ξ, 0 < G ξ'' i) ∨ (∀ ξ'' : ↥Ξ, G ξ'' i < 0)) ∧
      (∀ ξ' : ↥Ξ, ∀ ω : Ω, heaviside (G ξ') = heaviside (G (ξ ω))) := by
  let ω₀ : Ω := Classical.arbitrary Ω
  have hsign : ∀ i : Fin m,
      (∀ ξ'' : ↥Ξ, 0 < G ξ'' i) ∨ (∀ ξ'' : ↥Ξ, G ξ'' i < 0) := fun i ↦ by
    have hdiff_lt : ∀ ξ'' : ↥Ξ, |G ξ'' i - G (ξ ω₀) i| < ε := fun ξ'' ↦ by
      by_cases hκ : 0 ≤ κG
      · have hdist : dist ξ'' (ξ ω₀) ≤ Metric.diam Ξ := by
          rw [Subtype.dist_eq]
          exact Metric.dist_le_diam_of_mem hΞ ξ''.property (ξ ω₀).property
        exact (hG_lip ξ'' (ξ ω₀) i).trans_lt
          ((mul_le_mul_of_nonneg_left hdist hκ).trans_lt hdiam)
      · have hκ_neg : κG < 0 := lt_of_not_ge hκ
        have h_eq : ∀ ξ₁ ξ₂ : ↥Ξ, G ξ₁ i = G ξ₂ i := fun ξ₁ ξ₂ ↦
          sub_eq_zero.mp (abs_nonpos_iff.mp ((hG_lip ξ₁ ξ₂ i).trans
            (mul_nonpos_of_nonpos_of_nonneg hκ_neg.le (dist_nonneg (x := ξ₁) (y := ξ₂)))))
        have hdiam_zero : Metric.diam Ξ = 0 := by
          refine le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy ↦ ?_)
            Metric.diam_nonneg
          by_contra! hpos
          have hle := hG_lip ⟨x, hx⟩ ⟨y, hy⟩ i
          have hneg : κG * dist (⟨x, hx⟩ : ↥Ξ) ⟨y, hy⟩ < 0 := by
            rw [Subtype.dist_eq]; exact mul_neg_of_neg_of_pos hκ_neg hpos
          linarith [abs_nonneg (G ⟨x, hx⟩ i - G ⟨y, hy⟩ i)]
        rw [h_eq ξ'' (ξ ω₀), sub_self, abs_zero]
        rwa [hdiam_zero, mul_zero] at hdiam
    rcases mem_marginSet_iff.mp (hmargin ω₀) i with ⟨_, hle⟩ | ⟨hle, _⟩
    · refine Or.inr fun ξ'' ↦ ?_
      have hω₀_le : G (ξ ω₀) i ≤ -ε := by exact_mod_cast hle
      linarith [(abs_sub_lt_iff.mp (hdiff_lt ξ'')).1]
    · refine Or.inl fun ξ'' ↦ ?_
      have hε_le : ε ≤ G (ξ ω₀) i := by exact_mod_cast hle
      linarith [(abs_sub_lt_iff.mp (hdiff_lt ξ'')).2]
  refine ⟨hsign, fun ξ' ω ↦ heaviside_congr_sign fun i ↦ ?_⟩
  rcases hsign i with hpos | hneg
  · exact ⟨fun hle ↦ absurd hle (hpos ξ').not_ge, fun hle ↦ absurd hle (hpos (ξ ω)).not_ge⟩
  · exact ⟨fun _ ↦ (hneg (ξ ω)).le, fun _ ↦ (hneg ξ').le⟩

/-- On training points `ξ ω`, the weaker margin condition `κG * diam Ξ < 2 * ε` already forces
`heaviside (G (ξ ω₁)) = heaviside (G (ξ ω₂))` for all `ω₁, ω₂ : Ω`. -/
theorem heaviside_const_on_training_of_diam_lt_two_eps {Ω : Type*} {r m : ℕ}
    {Ξ : Set (EuclideanSpace ℝ (Fin r))} (hΞ : Bornology.IsBounded Ξ)
    {ξ : Ω → ↥Ξ} {G : ↥Ξ → EuclideanSpace ℝ (Fin m)} {ε κG : ℝ} {δν : EReal}
    (hmargin : ∀ ω : Ω, G (ξ ω) ∈ marginSet m ε δν)
    (hG_lip : ∀ ω₁ ω₂ : Ω, ∀ i : Fin m, |G (ξ ω₁) i - G (ξ ω₂) i| ≤ κG * dist (ξ ω₁) (ξ ω₂))
    (hdiam : κG * Metric.diam Ξ < 2 * ε) :
    ∀ ω₁ ω₂ : Ω, heaviside (G (ξ ω₁)) = heaviside (G (ξ ω₂)) := by
  intro ω₁ ω₂
  refine heaviside_congr_sign fun i ↦ ?_
  by_cases hκ : 0 ≤ κG
  · have hdist : dist (ξ ω₁) (ξ ω₂) ≤ Metric.diam Ξ := by
      rw [Subtype.dist_eq]
      exact Metric.dist_le_diam_of_mem hΞ (ξ ω₁).property (ξ ω₂).property
    have hdiff_lt : |G (ξ ω₁) i - G (ξ ω₂) i| < 2 * ε :=
      (hG_lip ω₁ ω₂ i).trans_lt ((mul_le_mul_of_nonneg_left hdist hκ).trans_lt hdiam)
    have hε : 0 < ε := by linarith [mul_nonneg hκ (Metric.diam_nonneg : 0 ≤ Metric.diam Ξ)]
    rcases mem_marginSet_iff.mp (hmargin ω₁) i with ⟨_, h1⟩ | ⟨h1, _⟩ <;>
      rcases mem_marginSet_iff.mp (hmargin ω₂) i with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact ⟨fun _ ↦ by linarith [show G (ξ ω₂) i ≤ -ε by exact_mod_cast h2],
        fun _ ↦ by linarith [show G (ξ ω₁) i ≤ -ε by exact_mod_cast h1]⟩
    · linarith [show G (ξ ω₁) i ≤ -ε by exact_mod_cast h1,
        show ε ≤ G (ξ ω₂) i by exact_mod_cast h2, (abs_sub_lt_iff.mp hdiff_lt).2]
    · linarith [show ε ≤ G (ξ ω₁) i by exact_mod_cast h1,
        show G (ξ ω₂) i ≤ -ε by exact_mod_cast h2, (abs_sub_lt_iff.mp hdiff_lt).1]
    · exact ⟨fun hla ↦ absurd hla (by linarith [show ε ≤ G (ξ ω₁) i by exact_mod_cast h1]),
        fun hlb ↦ absurd hlb (by linarith [show ε ≤ G (ξ ω₂) i by exact_mod_cast h2])⟩
  · have hκ_neg : κG < 0 := lt_of_not_ge hκ
    have hle := (hG_lip ω₁ ω₂ i).trans
      (mul_nonpos_of_nonpos_of_nonneg hκ_neg.le (dist_nonneg (x := ξ ω₁) (y := ξ ω₂)))
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp hle)]

end SignConstancy

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuity

private lemma affineContRule_add_const {r n : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))}
    (A : Matrix (Fin n) (Fin r) ℝ) (a₀ a : EuclideanSpace ℝ (Fin n)) :
    affineContRule Ξ A a₀ + ContinuousMap.const ↥Ξ a = affineContRule Ξ A (a₀ + a) := by
  ext ξ i; simp [affineContRule_apply, affineRule_apply, add_assoc]

private lemma affineContRule_zero {r n : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin r))} :
    affineContRule Ξ (0 : Matrix (Fin n) (Fin r) ℝ) 0 = 0 := by
  ext ξ i; simp [affineContRule_apply, affineRule_apply]

/-- Concrete joint intended-domain non-vacuity check: on the non-singleton compact interval
`Ξ = Metric.closedBall 0 (1 / 2) ⊂ EuclideanSpace ℝ (Fin 1)`, `Ω = Fin 2`, mixed-binary set
`C = Set.univ ×ˢ binaryVecSet 1`, non-constant `ψ₀`, `finCVaR` risk `R₀`, `ε = 1 / 4`,
`δν = 1`, affine decision rule classes `(Fset, Gset)`, and `h = 0`, all hypotheses and conclusions
of `thm_lower` and `thm_error_i`–`iii` hold simultaneously. -/
theorem exists_nonvacuous_error_bounds_witness :
    ∃ (Ξ : Set (EuclideanSpace ℝ (Fin 1)))
      (C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ψ₀ ψ₀ν : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) → ℝ)
      (R₀ : (Fin 2 → ℝ) → ℝ)
      (Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (Gset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (h : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) × C(↥Ξ, EuclideanSpace ℝ (Fin 1)) → ℝ)
      (ξ : Fin 2 → ↥Ξ) (Fν Gν : C(↥Ξ, EuclideanSpace ℝ (Fin 1)))
      (ε σν τν κ₀ κ₀' lam : ℝ) (δν : EReal),
      IsCompact Ξ ∧ 0 < Metric.diam Ξ ∧ (∀ xy ∈ C, xy.2 ∈ binaryVecSet 1) ∧
        IsTpContTauMinimizer C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Gset h ξ ε δν τν (Fν, Gν) ∧
        (∀ ξ' ∈ Ξ,
          tpContMinVal C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Gset h ξ ε δν -
            (σν : EReal) - ((κ₀ * Metric.diam Ξ : ℝ) : EReal) ≤
              actualMinVal C ψ₀ Fin.elim0 ξ') ∧
        (∀ ξ' ∈ Ξ,
          IsActualTauMinimizer C ψ₀ Fin.elim0 ξ' (2 * σν + τν + 2 * κ₀ * Metric.diam Ξ)
            (mdrDecision ψ₀ν ξ Fν Gν).1 (mdrDecision ψ₀ν ξ Fν Gν).2) ∧
        (∀ ξ' : ↥Ξ,
          IsActualTauMinimizer C ψ₀ Fin.elim0 (ξ' : EuclideanSpace ℝ (Fin 1))
            (2 * σν + τν + 2 * κ₀ * Metric.diam Ξ)
            ((amdrRule ψ₀ ξ Fν Gν).1 ξ') (heaviside ((amdrRule ψ₀ ξ Fν Gν).2 ξ'))) ∧
        (∀ ξ' : ↥Ξ,
          IsActualTauMinimizer C ψ₀ Fin.elim0 (ξ' : EuclideanSpace ℝ (Fin 1))
            (2 * σν + τν + (κ₀ + κ₀' * Real.sqrt (1 + lam ^ 2)) * Metric.diam Ξ)
            (Fν ξ') (heaviside (Gν ξ'))) := by
  let Ξ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
  have hΞ : IsCompact Ξ := isCompact_closedBall 0 (1 / 2)
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ)
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)
  have hmem : ∀ c : ℝ, |c| ≤ 1 / 2 → (WithLp.toLp 2 fun _ : Fin 1 ↦ c) ∈ Ξ := fun c hc ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hc
  have hx₀ : x₀ ∈ Ξ := hmem (-1 / 2) (by norm_num)
  have hx₁ : x₁ ∈ Ξ := hmem (1 / 2) (by norm_num)
  have hdiam_pos : 0 < Metric.diam Ξ := by
    have hne : x₀ ≠ x₁ := fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      dsimp only [x₀, x₁] at h0; norm_num at h0
    exact (dist_pos.mpr hne).trans_le (Metric.dist_le_diam_of_mem hΞ.isBounded hx₀ hx₁)
  let C : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    Set.univ ×ˢ binaryVecSet 1
  let ψ₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) → ℝ := fun (ξv, x, y) ↦ |x 0 - ξv 0| + y 0
  let ψ₀ν : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ ψ₀ p + 1 / 8
  let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP : IsProbDist P := ⟨fun _ ↦ by norm_num, by simp [P]⟩
  let R₀ : (Fin 2 → ℝ) → ℝ := finCVaR P (1 / 2)
  have hR₀_mono : Monotone R₀ := (isCoherentRiskMeasure_finCVaR hP (1 / 2)).monotone
  have hR₀_conv : ConvexOn ℝ Set.univ R₀ := (isConvexRiskMeasure_finCVaR hP (1 / 2)).convexOn
  have hR₀_const : IsRealRiskConstancy R₀ := isRealRiskConstancy_finCVaR hP (1 / 2)
  let Fset : Set C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := {F | ∃ A a, F = affineContRule Ξ A a}
  have hFset_zero : (0 : C(↥Ξ, EuclideanSpace ℝ (Fin 1))) ∈ Fset := ⟨0, 0, affineContRule_zero.symm⟩
  have hFset_add : ∀ F ∈ Fset, ∀ a : EuclideanSpace ℝ (Fin 1),
      F + ContinuousMap.const ↥Ξ a ∈ Fset := by
    rintro F ⟨A, a₀, rfl⟩ a; exact ⟨A, a₀ + a, affineContRule_add_const A a₀ a⟩
  let h : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) × C(↥Ξ, EuclideanSpace ℝ (Fin 1)) → ℝ := 0
  let ξ : Fin 2 → ↥Ξ := fun ω ↦ if ω = 0 then ⟨x₀, hx₀⟩ else ⟨x₁, hx₁⟩
  let Fν : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := affineContRule Ξ 1 0
  let bν : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 / 2 : ℝ)
  let Gν : C(↥Ξ, EuclideanSpace ℝ (Fin 1)) := affineContRule Ξ 0 bν
  let ε : ℝ := 1 / 4; let σν : ℝ := 1 / 8; let τν : ℝ := 0
  let κ₀ : ℝ := 1; let κ₀' : ℝ := Real.sqrt 2; let lam : ℝ := 1; let δν : EReal := (1 : EReal)
  have hδν : (ε : EReal) ≤ δν := by
    change ((1 / 4 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
  have hψ₀_lip : ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x y, (x, y) ∈ C →
      |ψ₀ (ξ₁, x, y) - ψ₀ (ξ₂, x, y)| ≤ κ₀ * dist ξ₁ ξ₂ := fun ξ₁ _ ξ₂ _ x y _ ↦ by
    dsimp only [ψ₀, κ₀]; rw [add_sub_add_right_eq_sub, one_mul]
    have h1 := abs_abs_sub_abs_le_abs_sub (x 0 - ξ₁ 0) (x 0 - ξ₂ 0)
    have h2 : |(x 0 - ξ₁ 0) - (x 0 - ξ₂ 0)| = |ξ₁ 0 - ξ₂ 0| := by
      rw [show (x 0 - ξ₁ 0) - (x 0 - ξ₂ 0) = -(ξ₁ 0 - ξ₂ 0) by ring, abs_neg]
    exact h1.trans (h2 ▸ by simpa only [Real.dist_eq] using PiLp.dist_apply_le ξ₁ ξ₂ 0)
  have hψ₀_approx : ∀ ξ₁ ∈ Ξ, ∀ x y, (x, y) ∈ C →
      |ψ₀ν (ξ₁, x, y) - ψ₀ (ξ₁, x, y)| ≤ σν := fun _ _ _ _ _ ↦ by dsimp only [ψ₀ν, σν]; norm_num
  have hFν_eval : ∀ ξ' : ↥Ξ, Fν ξ' = (ξ' : EuclideanSpace ℝ (Fin 1)) := fun ξ' ↦ by
    ext i; fin_cases i; simp [Fν, affineContRule_apply, affineRule_apply]
  have hFν_lip : ∀ ξ₁ ξ₂ : ↥Ξ, dist (Fν ξ₁) (Fν ξ₂) ≤ lam * dist ξ₁ ξ₂ := fun ξ₁ ξ₂ ↦ by
    rw [hFν_eval ξ₁, hFν_eval ξ₂, Subtype.dist_eq]; simp [lam]
  have hψ₀_joint : ∀ ξ'' ∈ Ξ, ∀ ξ' ∈ Ξ, ∀ x'' x' y, (x'', y) ∈ C → (x', y) ∈ C →
      |ψ₀ (ξ'', x'', y) - ψ₀ (ξ', x', y)| ≤
        κ₀' * Real.sqrt (dist ξ'' ξ' ^ 2 + dist x'' x' ^ 2) :=
    fun ξ'' _ ξ' _ x'' x' y _ _ ↦ by
      dsimp only [ψ₀, κ₀']; rw [add_sub_add_right_eq_sub]
      have h1 := abs_abs_sub_abs_le_abs_sub (x'' 0 - ξ'' 0) (x' 0 - ξ' 0)
      have h2 : |(x'' 0 - ξ'' 0) - (x' 0 - ξ' 0)| ≤ |x'' 0 - x' 0| + |ξ'' 0 - ξ' 0| := by
        rw [show (x'' 0 - ξ'' 0) - (x' 0 - ξ' 0) = (x'' 0 - x' 0) - (ξ'' 0 - ξ' 0) by ring]
        exact abs_sub _ _
      have hdx : |x'' 0 - x' 0| ≤ dist x'' x' := by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le x'' x' 0
      have hdξ : |ξ'' 0 - ξ' 0| ≤ dist ξ'' ξ' := by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le ξ'' ξ' 0
      have hsqrt : dist ξ'' ξ' + dist x'' x' ≤
          Real.sqrt 2 * Real.sqrt (dist ξ'' ξ' ^ 2 + dist x'' x' ^ 2) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist ξ'' ξ' - dist x'' x')])
      linarith
  have hGν_eval : ∀ ξ' : ↥Ξ, heaviside (Gν ξ') = 0 := fun ξ' ↦ by
    ext i; fin_cases i
    rw [PiLp.zero_apply, heaviside_eq_zero_iff, affineContRule_apply, affineRule_apply]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, bν]; norm_num
  have hGν_margin : ∀ ω : Fin 2, Gν (ξ ω) ∈ marginSet 1 ε δν := fun ω i ↦ by
    fin_cases i; rw [affineContRule_apply, affineRule_apply]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, bν]
    refine Or.inl ⟨?_, by rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; norm_num⟩
    change ((-1 : ℝ) : EReal) ≤ ((-1 / 2 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
  have hFν_C : ∀ ξ' : ↥Ξ, (Fν ξ', heaviside (Gν ξ')) ∈ C := fun ξ' ↦ by
    rw [hGν_eval ξ']; exact ⟨Set.mem_univ _, fun i ↦ Or.inl rfl⟩
  have hmin : IsTpContTauMinimizer C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Fset h ξ ε δν τν (Fν, Gν) := by
    rw [isTpContTauMinimizer_iff]
    have hfeas : IsTpContFeasible C Fin.elim0 Fin.elim0 Fset Fset ξ ε δν Fν Gν := by
      rw [isTpContFeasible_finZero_iff]
      exact ⟨⟨1, 0, rfl⟩, ⟨0, bν, rfl⟩, fun ω ↦ hFν_C (ξ ω), hGν_margin⟩
    have hobj_eq : tpContObj ψ₀ν R₀ h ξ Fν Gν = 1 / 8 := by
      rw [tpContObj_apply]
      have hfn : (fun ω ↦ ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin 1)), Fν (ξ ω),
          heaviside (Gν (ξ ω)))) = fun _ ↦ (1 / 8 : ℝ) := by
        ext ω; rw [hFν_eval (ξ ω), hGν_eval (ξ ω)]; simp [ψ₀ν, ψ₀]
      rw [hfn, isRealRiskConstancy_iff.mp hR₀_const (1 / 8)]; simp [h]
    have hmin_ge : ((1 / 8 : ℝ) : EReal) ≤
        tpContMinVal C ψ₀ν Fin.elim0 R₀ Fin.elim0 Fset Fset h ξ ε δν := by
      rw [le_tpContMinVal_iff]; intro F G hFG; rw [isTpContFeasible_finZero_iff] at hFG
      rw [EReal.coe_le_coe_iff, tpContObj_apply]
      have hpt_ge : ∀ ω : Fin 2, (1 / 8 : ℝ) ≤
          ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin 1)), F (ξ ω), heaviside (G (ξ ω))) := fun ω ↦ by
        dsimp only [ψ₀ν, ψ₀]
        rcases (hFG.2.2.1 ω).2 0 with h0 | h1 <;>
          linarith [abs_nonneg (F (ξ ω) 0 - (ξ ω : EuclideanSpace ℝ (Fin 1)) 0)]
      have hR_ge : (1 / 8 : ℝ) ≤ R₀ (fun ω ↦
          ψ₀ν ((ξ ω : EuclideanSpace ℝ (Fin 1)), F (ξ ω), heaviside (G (ξ ω)))) := by
        rw [← isRealRiskConstancy_iff.mp hR₀_const (1 / 8)]; exact hR₀_mono hpt_ge
      linarith [show (0 : ℝ) ≤ h (F, G) from le_rfl]
    have hmin_le := tpContMinVal_le_of_feasible (ψ₀ := ψ₀ν) (R₀ := R₀) (h := h) hfeas
    refine ⟨hfeas, ?_⟩
    rw [hobj_eq, le_antisymm (hobj_eq ▸ hmin_le) hmin_ge, show (τν : EReal) = 0 from rfl, add_zero]
  exact ⟨Ξ, C, ψ₀, ψ₀ν, R₀, Fset, Fset, h, ξ, Fν, Gν, ε, σν, τν, κ₀, κ₀', lam, δν,
    hΞ, hdiam_pos, fun _ hxy ↦ hxy.2, hmin,
    thm_lower hΞ C (fun _ hxy ↦ hxy.2) ψ₀ ψ₀ν R₀ hR₀_mono hR₀_conv hR₀_const Fset Fset
      hFset_zero hFset_add hFset_zero hFset_add h (fun _ _ ↦ rfl) ξ ε (by norm_num) δν hδν
      (by norm_num) hψ₀_lip hψ₀_approx,
    thm_error_i hΞ C (fun _ hxy ↦ hxy.2) ψ₀ ψ₀ν R₀ hR₀_mono hR₀_conv hR₀_const Fset Fset
      hFset_zero hFset_add hFset_zero hFset_add h (fun _ _ ↦ rfl) (fun _ _ ↦ le_rfl) ξ ε
      (by norm_num) δν hδν (by norm_num) hψ₀_lip hψ₀_approx Fν Gν hmin,
    thm_error_ii hΞ C (fun _ hxy ↦ hxy.2) ψ₀ ψ₀ν R₀ hR₀_mono hR₀_conv hR₀_const Fset Fset
      hFset_zero hFset_add hFset_zero hFset_add h (fun _ _ ↦ rfl) (fun _ _ ↦ le_rfl) ξ ε
      (by norm_num) δν hδν (by norm_num) hψ₀_lip hψ₀_approx Fν Gν hmin,
    fun ξ' ↦ thm_error_iii hΞ C (fun _ hxy ↦ hxy.2) ψ₀ ψ₀ν R₀ hR₀_mono hR₀_conv hR₀_const
      Fset Fset hFset_zero hFset_add hFset_zero hFset_add h (fun _ _ ↦ rfl) (fun _ _ ↦ le_rfl)
      ξ ε (by norm_num) δν hδν (by norm_num) hψ₀_lip hψ₀_approx Fν Gν hmin
      (Real.sqrt_nonneg 2) hFν_lip hψ₀_joint ξ' (hFν_C ξ') fun ω ↦ by
        rw [hGν_eval ξ', hGν_eval (ξ ω)]⟩

end NonVacuity

end Papers.arxiv_2310_09844

end
