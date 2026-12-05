module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical modeling of heat process in a
   cylindrical domain with nonlinear thermal coefficients and a heat source on the axis",
   arXiv:2311.03086v1, https://arxiv.org/abs/2311.03086. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03086.LipschitzBounds
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contraction Operators and Fixed-Point Theorem (Section 3.1)

Self-mappings `Uop`, `Wop`, and `PsiOp` on `C[0, α₀]`, `targetSubset α₀`, and their product,
proofs of Lemmas 3 (`lem3`) and 4 (`lemW`), monotonicity and limiting behavior of `phi` and
`phiHat`, existence and uniqueness of the contraction thresholds `alpha01` and `alpha02`, and
complete proofs of Theorem 1 (`teo:existfixedpoint`) and Corollary 1 (`f1Sol`, `f2Sol`).

## Main declarations

* `Uop`, `WopFun`, `Wop`, `PsiOp`: Integral fixed-point operators (`e34`, `e35`, `Psi`).
* `Uop_dist_le`, `Wop_dist_le`, `PsiOp_dist_le`: Lemmas 3 (`lem3`) and 4 (`lemW`).
* `alpha01`, `alpha02`: Unique solutions to `phiHat tc c α₀₁ = 1` and `phi tc c α₀₂ = 1`, with
  `phiHat_lt_one_iff`, `phi_lt_one_iff`, and `hipQ0_iff_alpha01_lt_alpha02`.
* `existsUnique_fixedPoint_PsiOp`, `f1Sol`, `f2Sol`: Theorem 1 and Corollary 1.

## Source correspondence

Formalizes Section 3.1, Lemmas 3–4, Theorem 1, and Corollary 1 of `BoBrKhNa-ArXiv-6-11-23.tex`
(`arXiv:2311.03086v1`, equations `e34`–`e35`, `e56`–`e57`, `hipQ0`).

## Formalization notes

Corrects the typo `W^{α₀}(f₂^*)(η)` on the left-hand side of the display in the proof of Lemma 4
to `W^{α₀}(f₂^*)(ξ)`.
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction NNReal Topology

section Operators

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

private theorem continuousOn_Icc_IciExtend {α₀ : ℝ} (f₂ : Cb α₀) :
    ContinuousOn (Set.IciExtend f₂) (Set.Ici α₀) := by
  have hp : Continuous (Set.projIci α₀) :=
    Continuous.subtype_mk (continuous_const.max continuous_id) _
  exact (f₂.continuous.comp hp).continuousOn

/-- Liquid-phase integral operator `U^{α₀} : C[0, α₀] → C[0, α₀]` (`e34`). -/
noncomputable def Uop (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₁ : C0 α₀) : C0 α₀ :=
  let g : Set.Icc (0 : ℝ) α₀ → ℝ := fun η =>
    tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁) -
      F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁))
  have hcont : Continuous g := by
    have hF : ContinuousOn (fun η => F1 L₁ N₁ tc.a α₀ η (Set.IccExtend hα₀.le f₁))
        (Set.Icc 0 α₀) :=
      continuousOn_F1 tc.a_pos hα₀ _ (hb.L1_cont f₁) (hb.N1_cont f₁)
        (hb.L1_bounds f₁) (hb.N1_bounds f₁)
    exact continuous_const.mul (continuous_const.sub (continuousOn_iff_continuous_domRestrict.1 hF))
  have hbd : ∀ x y : Set.Icc (0 : ℝ) α₀,
      dist (g x) (g y) ≤ tc.DStar * (α₀ ^ c.μ / (c.L1m * c.μ)) := by
    intro x y
    have hx := F1_bounds tc.a_pos hα₀ hb f₁ x.2.1 x.2.2
    have hy := F1_bounds tc.a_pos hα₀ hb f₁ y.2.1 y.2.2
    have hx0 : 0 ≤ F1 L₁ N₁ tc.a α₀ x.1 (Set.IccExtend hα₀.le f₁) :=
      le_trans (div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg x.2.1 _))
        (mul_pos c.L1M_pos c.μ_pos).le) hx.1
    have hy0 : 0 ≤ F1 L₁ N₁ tc.a α₀ y.1 (Set.IccExtend hα₀.le f₁) :=
      le_trans (div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg y.2.1 _))
        (mul_pos c.L1M_pos c.μ_pos).le) hy.1
    have hx1 : F1 L₁ N₁ tc.a α₀ x.1 (Set.IccExtend hα₀.le f₁) ≤ α₀ ^ c.μ / (c.L1m * c.μ) :=
      hx.2.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow x.2.1 x.2.2 c.μ_pos.le) (mul_pos c.L1m_pos c.μ_pos).le)
    have hy1 : F1 L₁ N₁ tc.a α₀ y.1 (Set.IccExtend hα₀.le f₁) ≤ α₀ ^ c.μ / (c.L1m * c.μ) :=
      hy.2.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow y.2.1 y.2.2 c.μ_pos.le) (mul_pos c.L1m_pos c.μ_pos).le)
    rw [Real.dist_eq]
    have hdiff : g x - g y = tc.DStar * (F1 L₁ N₁ tc.a α₀ y.1 (Set.IccExtend hα₀.le f₁) -
        F1 L₁ N₁ tc.a α₀ x.1 (Set.IccExtend hα₀.le f₁)) := by
      dsimp only [g]; ring
    rw [hdiff, abs_mul, abs_of_pos tc.DStar_pos]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) tc.DStar_pos.le
  BoundedContinuousFunction.mkOfBound ⟨g, hcont⟩ (tc.DStar * (α₀ ^ c.μ / (c.L1m * c.μ))) hbd

@[simp]
theorem Uop_apply (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₁ : C0 α₀)
    (η : Set.Icc (0 : ℝ) α₀) :
    Uop tc hα₀ hb f₁ η = tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁) -
      F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁)) := by
  unfold Uop
  rw [BoundedContinuousFunction.mkOfBound_coe]
  rfl

theorem Uop_at_alpha0 (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₁ : C0 α₀) :
    Uop tc hα₀ hb f₁ ⟨α₀, Set.right_mem_Icc.2 hα₀.le⟩ = 0 := by
  simp

/-- Solid-phase operator `W^{α₀}` landing in `Cb α₀` for `f₂ ∈ targetSubset α₀` (`e35`). -/
noncomputable def WopFun (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₂ : targetSubset α₀) : Cb α₀ :=
  let g : Set.Ici α₀ → ℝ := fun ξ =>
    -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1)
  have hcont : Continuous g := by
    have hF : ContinuousOn (fun ξ => F2 L₂ N₂ tc.a α₀ ξ (Set.IciExtend f₂.1)) (Set.Ici α₀) :=
      continuousOn_F2 tc.a_pos hα₀ _ (hb.L2_cont f₂.1 f₂.2) (hb.N2_cont f₂.1 f₂.2)
        (hb.L2_bounds f₂.1 f₂.2) (hb.N2_bounds f₂.1 f₂.2)
    exact ((continuousOn_iff_continuous_domRestrict.1 hF).neg).div_const _
  have hbd : ∀ x y : Set.Ici α₀, dist (g x) (g y) ≤ 1 := by
    intro x y
    have hpos : 0 < F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) :=
      F2Inf_pos_of_raw tc.a_pos hα₀ _ (hb.L2_cont f₂.1 f₂.2) (hb.N2_cont f₂.1 f₂.2)
        (hb.L2_bounds f₂.1 f₂.2) (hb.N2_bounds f₂.1 f₂.2)
    have hx := F2_nonneg_and_le_F2Inf tc.a_pos hα₀ _ (hb.L2_cont f₂.1 f₂.2)
      (hb.N2_cont f₂.1 f₂.2) (hb.L2_bounds f₂.1 f₂.2) (hb.N2_bounds f₂.1 f₂.2) x.2
    have hy := F2_nonneg_and_le_F2Inf tc.a_pos hα₀ _ (hb.L2_cont f₂.1 f₂.2)
      (hb.N2_cont f₂.1 f₂.2) (hb.L2_bounds f₂.1 f₂.2) (hb.N2_bounds f₂.1 f₂.2) y.2
    have hx_le : -1 ≤ g x ∧ g x ≤ 0 := by
      dsimp only [g]
      constructor
      · rw [neg_div, neg_le_neg_iff]
        exact (div_le_one hpos).2 hx.2
      · rw [neg_div, neg_nonpos]
        exact div_nonneg hx.1 hpos.le
    have hy_le : -1 ≤ g y ∧ g y ≤ 0 := by
      dsimp only [g]
      constructor
      · rw [neg_div, neg_le_neg_iff]
        exact (div_le_one hpos).2 hy.2
      · rw [neg_div, neg_nonpos]
        exact div_nonneg hy.1 hpos.le
    rw [Real.dist_eq]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  BoundedContinuousFunction.mkOfBound ⟨g, hcont⟩ 1 hbd

@[simp]
theorem WopFun_apply (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₂ : targetSubset α₀) (ξ : Set.Ici α₀) :
    WopFun tc hα₀ hb f₂ ξ =
      -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) := by
  unfold WopFun
  rw [BoundedContinuousFunction.mkOfBound_coe]
  rfl

/-- `WopFun` maps `targetSubset α₀` into `targetSubset α₀`. -/
theorem WopFun_mem_targetSubset (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₂ : targetSubset α₀) :
    WopFun tc hα₀ hb f₂ ∈ targetSubset α₀ := by
  rw [mem_targetSubset_iff]
  constructor
  · simp
  · have ht := tendsto_F2_F2Inf tc.a_pos hα₀ _ (hb.L2_cont f₂.1 f₂.2) (hb.N2_cont f₂.1 f₂.2)
      (hb.L2_bounds f₂.1 f₂.2) (hb.N2_bounds f₂.1 f₂.2)
    have hval : Tendsto (Subtype.val : Set.Ici α₀ → ℝ) atTop atTop :=
      tendsto_atTop.2 fun b => eventually_atTop.2 ⟨⟨max α₀ b, le_max_left _ _⟩, fun x hx =>
        le_trans (le_max_right _ _) hx⟩
    have hlim := ((ht.comp hval).neg.div_const (F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1)))
    have hpos := F2Inf_pos_of_raw tc.a_pos hα₀ _ (hb.L2_cont f₂.1 f₂.2)
      (hb.N2_cont f₂.1 f₂.2) (hb.L2_bounds f₂.1 f₂.2) (hb.N2_bounds f₂.1 f₂.2)
    have hdiv : -F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) /
        F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) = -1 := by
      rw [neg_div, div_self hpos.ne']
    rw [hdiv] at hlim
    exact hlim.congr fun ξ => (WopFun_apply tc hα₀ hb f₂ ξ).symm

/-- Solid-phase self-mapping `W^{α₀} : ℳ → ℳ` (`e35`). -/
noncomputable def Wop (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₂ : targetSubset α₀) :
    targetSubset α₀ :=
  ⟨WopFun tc hα₀ hb f₂, WopFun_mem_targetSubset tc hα₀ hb f₂⟩

@[simp]
theorem Wop_coe_apply (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₂ : targetSubset α₀) (ξ : Set.Ici α₀) :
    (Wop tc hα₀ hb f₂).1 ξ =
      -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) := by
  unfold Wop
  exact WopFun_apply tc hα₀ hb f₂ ξ

/-- Combined product self-mapping `Ψ^{α₀} : 𝒦 → 𝒦` (`Psi`). -/
noncomputable def PsiOp (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    C0 α₀ × targetSubset α₀ → C0 α₀ × targetSubset α₀ :=
  fun p => (Uop tc hα₀ hb p.1, Wop tc hα₀ hb p.2)

@[simp]
theorem PsiOp_apply (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (p : C0 α₀ × targetSubset α₀) :
    PsiOp tc hα₀ hb p = (Uop tc hα₀ hb p.1, Wop tc hα₀ hb p.2) := by
  unfold PsiOp; rfl

theorem phi_nonneg (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    0 ≤ phi tc c α₀ := by
  rw [phi_def]
  exact mul_nonneg (mul_nonneg zero_le_two tc.DStar_pos.le) (F1Bar_nonneg tc.a_pos.le hα₀)

theorem phiHat_nonneg (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    0 ≤ phiHat tc c α₀ := by
  rw [phiHat_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two c.L2M_pos.le)
    (Real.rpow_nonneg hα₀.le _)) c.β_pos.le) (F2Bar_nonneg tc.a_pos.le hα₀.le))
    (Real.exp_pos _).le

end Operators

section Contractions

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

/-- **Lemma 3 (`lem3`)**: `‖U^{α₀}(f₁) - U^{α₀}(f₁^*)‖ ≤ φ(α₀) ‖f₁ - f₁^*‖`. -/
theorem Uop_dist_le (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₁ f₁' : C0 α₀) :
    dist (Uop tc hα₀ hb f₁) (Uop tc hα₀ hb f₁') ≤ phi tc c α₀ * dist f₁ f₁' := by
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (phi_nonneg tc c hα₀.le) dist_nonneg)]
  intro η
  rw [Real.dist_eq, Uop_apply, Uop_apply]
  have h1 := F1_lip tc.a_pos hα₀ hb f₁ f₁' (η := α₀) hα₀.le le_rfl
  have h2 := F1_lip tc.a_pos hα₀ hb f₁ f₁' (η := η.1) η.2.1 η.2.2
  have hre : tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁) -
        F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁)) -
      tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁') -
        F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁')) =
      tc.DStar * ((F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁) -
          F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁')) -
        (F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁) -
          F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁'))) := by ring
  rw [hre, abs_mul, abs_of_pos tc.DStar_pos, phi_def]
  calc
    tc.DStar * |(F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁) -
          F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁')) -
        (F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁) -
          F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁'))| ≤
        tc.DStar * (|F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁) -
            F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁')| +
          |F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁) -
            F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁')|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) tc.DStar_pos.le
    _ ≤ tc.DStar * (F1Bar c tc.a α₀ * dist f₁ f₁' + F1Bar c tc.a α₀ * dist f₁ f₁') :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) tc.DStar_pos.le
    _ = 2 * tc.DStar * F1Bar c tc.a α₀ * dist f₁ f₁' := by ring

theorem lipschitzWith_Uop (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    LipschitzWith ⟨phi tc c α₀, phi_nonneg tc c hα₀.le⟩ (Uop tc hα₀ hb) :=
  LipschitzWith.of_dist_le_mul (Uop_dist_le tc hα₀ hb)

/-- **Lemma 4 (`lemW`)**: `‖W^{α₀}(f₂) - W^{α₀}(f₂^*)‖ ≤ φ̂(α₀) ‖f₂ - f₂^*‖`. -/
theorem Wop_dist_le (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (f₂ f₂' : targetSubset α₀) :
    dist (Wop tc hα₀ hb f₂) (Wop tc hα₀ hb f₂') ≤ phiHat tc c α₀ * dist f₂ f₂' := by
  change dist (Wop tc hα₀ hb f₂).1 (Wop tc hα₀ hb f₂').1 ≤
    phiHat tc c α₀ * dist f₂.1 f₂'.1
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (phiHat_nonneg tc c hα₀) dist_nonneg)]
  intro ξ
  rw [Real.dist_eq, Wop_coe_apply, Wop_coe_apply]
  have hpos1 := F2Inf_pos_of_raw tc.a_pos hα₀ _ (hb.L2_cont f₂.1 f₂.2) (hb.N2_cont f₂.1 f₂.2)
    (hb.L2_bounds f₂.1 f₂.2) (hb.N2_bounds f₂.1 f₂.2)
  have hpos2 := F2Inf_pos_of_raw tc.a_pos hα₀ _ (hb.L2_cont f₂'.1 f₂'.2) (hb.N2_cont f₂'.1 f₂'.2)
    (hb.L2_bounds f₂'.1 f₂'.2) (hb.N2_bounds f₂'.1 f₂'.2)
  have hF1 := F2_nonneg_and_le_F2Inf tc.a_pos hα₀ _ (hb.L2_cont f₂.1 f₂.2)
    (hb.N2_cont f₂.1 f₂.2) (hb.L2_bounds f₂.1 f₂.2) (hb.N2_bounds f₂.1 f₂.2) ξ.2
  have hF2_lip := F2_lip tc.a_pos hα₀ hb f₂.2 f₂'.2 ξ.2
  have hF2Inf_lip := F2Inf_lip tc.a_pos hα₀ hb f₂.2 f₂'.2
  have hbd2 := F2Inf_bounds tc.a_pos hα₀ hb f₂'.2
  have hinv_le : 1 / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1) ≤
      c.L2M * α₀ ^ c.β * c.β *
        Real.exp (tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) / α₀ ^ (c.β - (c.σ + 2))) := by
    have hlo_pos : 0 < Real.exp (-(tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) /
        α₀ ^ (c.β - c.σ - 2))) / (c.L2M * c.β * α₀ ^ c.β) :=
      div_pos (Real.exp_pos _) (mul_pos (mul_pos c.L2M_pos c.β_pos) (Real.rpow_pos_of_pos hα₀ _))
    have hdiv := one_div_le_one_div_of_le hlo_pos hbd2.1
    refine hdiv.trans_eq ?_
    rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]
    have hpow : α₀ ^ (c.β - c.σ - 2) = α₀ ^ (c.β - (c.σ + 2)) := by congr 1; ring
    have hexp_eq : -(tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2)) =
        -(tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) / α₀ ^ (c.β - (c.σ + 2))) := by
      rw [hpow]
      have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
      have hb1 : c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β]
      have hb1' : c.β - (c.σ + 1) = c.β - c.σ - 1 := by ring
      rw [hb1']
      field_simp [hL2m, hb1]
    rw [hexp_eq, neg_neg]
    ring
  have hdiff : -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) /
        F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) -
      -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂'.1) /
        F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1) =
      (F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂'.1) - F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1)) /
        F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1) +
      (F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1)) *
        ((F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) -
            F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1)) /
          F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1)) := by
    field_simp [hpos1.ne', hpos2.ne']
    ring
  rw [hdiff]
  have hr1 : F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) /
      F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) ≤ 1 := (div_le_one hpos1).2 hF1.2
  have hr0 : 0 ≤ F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) /
      F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) := div_nonneg hF1.1 hpos1.le
  calc
    |(F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂'.1) - F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1)) /
        F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1) +
      (F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1)) *
        ((F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) -
            F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1)) /
          F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1))| ≤
        |F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂'.1) - F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1)| /
          F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1) +
        (F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂.1) / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1)) *
          (|F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂.1) -
              F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1)| /
            F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1)) := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_div, abs_of_pos hpos2, abs_mul, abs_of_nonneg hr0, abs_div, abs_of_pos hpos2]
    _ ≤ (F2Bar c tc.a α₀ * dist f₂.1 f₂'.1) / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1) +
        1 * ((F2Bar c tc.a α₀ * dist f₂.1 f₂'.1) /
          F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1)) := by
      refine add_le_add (div_le_div_of_nonneg_right ?_ hpos2.le)
        (mul_le_mul hr1 (div_le_div_of_nonneg_right hF2Inf_lip hpos2.le)
          (div_nonneg (abs_nonneg _) hpos2.le) zero_le_one)
      rw [abs_sub_comm]
      exact hF2_lip
    _ = 2 * (1 / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂'.1)) *
        (F2Bar c tc.a α₀ * dist f₂.1 f₂'.1) := by ring
    _ ≤ 2 * (c.L2M * α₀ ^ c.β * c.β *
          Real.exp (tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) / α₀ ^ (c.β - (c.σ + 2)))) *
        (F2Bar c tc.a α₀ * dist f₂.1 f₂'.1) := by
      gcongr
      exact mul_nonneg (F2Bar_nonneg tc.a_pos.le hα₀.le) dist_nonneg
    _ = phiHat tc c α₀ * dist f₂.1 f₂'.1 := by
      rw [phiHat_def]; ring

theorem lipschitzWith_Wop (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    LipschitzWith ⟨phiHat tc c α₀, phiHat_nonneg tc c hα₀⟩ (Wop tc hα₀ hb) :=
  LipschitzWith.of_dist_le_mul (Wop_dist_le tc hα₀ hb)

theorem PsiOp_dist_le (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) (p q : C0 α₀ × targetSubset α₀) :
    dist (PsiOp tc hα₀ hb p) (PsiOp tc hα₀ hb q) ≤
      max (phi tc c α₀) (phiHat tc c α₀) * dist p q := by
  have hm0 : 0 ≤ max (phi tc c α₀) (phiHat tc c α₀) :=
    le_max_of_le_left (phi_nonneg tc c hα₀.le)
  rw [PsiOp_apply, PsiOp_apply, Prod.dist_eq, Prod.dist_eq, max_le_iff]
  constructor
  · exact (Uop_dist_le tc hα₀ hb p.1 q.1).trans
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg hm0)
  · exact (Wop_dist_le tc hα₀ hb p.2 q.2).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg hm0)

theorem lipschitzWith_PsiOp (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    LipschitzWith ⟨max (phi tc c α₀) (phiHat tc c α₀),
      le_max_of_le_left (phi_nonneg tc c hα₀.le)⟩ (PsiOp tc hα₀ hb) :=
  LipschitzWith.of_dist_le_mul (PsiOp_dist_le tc hα₀ hb)

end Contractions

section Thresholds

theorem F1Bar_pos {c : GrowthExponents} {a α₀ : ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) :
    0 < F1Bar c a α₀ := by
  rw [F1Bar_def]
  have h1 : 0 ≤ (α₀ * a / c.L1m ^ 2) *
      (c.N1Bar * α₀ ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) :=
    mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) (sq_nonneg _))
      (div_nonneg (mul_nonneg c.N1Bar_nonneg (Real.rpow_nonneg hα₀.le _))
        (mul_pos (by linarith [c.μ_pos]) (by linarith [c.μ_pos])).le)
  have h2 : 0 ≤ (α₀ * a / c.L1m ^ 2) *
      ((c.L1Bar * c.N1M / c.L1m) * α₀ ^ (3 * c.μ - c.ν + 1) /
        ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) :=
    mul_nonneg (div_nonneg (mul_nonneg hα₀.le ha.le) (sq_nonneg _))
      (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le) c.L1m_pos.le)
        (Real.rpow_nonneg hα₀.le _))
        (mul_pos (by linarith [c.one_lt_μ, c.ν_lt_μ]) (by linarith [c.one_lt_μ, c.ν_lt_μ])).le)
  have h3 : 0 ≤ (c.L1Bar / c.L1m ^ 2) * (α₀ ^ (2 * c.μ) / (2 * c.μ)) :=
    mul_nonneg (div_nonneg c.L1Bar_nonneg (sq_nonneg _))
      (div_nonneg (Real.rpow_nonneg hα₀.le _) (by linarith [c.μ_pos]))
  rcases lt_or_ge 0 c.L1Bar with hL | hL
  · have h3_pos : 0 < (c.L1Bar / c.L1m ^ 2) * (α₀ ^ (2 * c.μ) / (2 * c.μ)) :=
      mul_pos (div_pos hL (sq_pos_of_pos c.L1m_pos))
        (div_pos (Real.rpow_pos_of_pos hα₀ _) (by linarith [c.μ_pos]))
    linarith
  · have hN : 0 < c.N1Bar := by linarith [c.L1Bar_add_N1Bar_pos]
    have h1_pos : 0 < (α₀ * a / c.L1m ^ 2) *
        (c.N1Bar * α₀ ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) :=
      mul_pos (div_pos (mul_pos hα₀ ha) (sq_pos_of_pos c.L1m_pos))
        (div_pos (mul_pos hN (Real.rpow_pos_of_pos hα₀ _))
          (mul_pos (by linarith [c.μ_pos]) (by linarith [c.μ_pos])))
    linarith

theorem phi_pos (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    0 < phi tc c α₀ := by
  rw [phi_def]
  exact mul_pos (mul_pos zero_lt_two tc.DStar_pos) (F1Bar_pos tc.a_pos hα₀)

theorem phi_zero (tc : ThermalConstants) (c : GrowthExponents) : phi tc c 0 = 0 := by
  have h2μ : 2 * c.μ ≠ 0 := by linarith [c.μ_pos]
  rw [phi_def, F1Bar_def, Real.zero_rpow h2μ]
  ring

theorem strictMonoOn_phi (tc : ThermalConstants) (c : GrowthExponents) :
    StrictMonoOn (phi tc c) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [phi_def, phi_def, F1Bar_def, F1Bar_def]
  have h1 : x ^ (2 * c.μ + 1) < y ^ (2 * c.μ + 1) :=
    Real.rpow_lt_rpow hx hxy (by linarith [c.μ_pos])
  have h2 : x ^ (3 * c.μ - c.ν + 1) < y ^ (3 * c.μ - c.ν + 1) :=
    Real.rpow_lt_rpow hx hxy (by linarith [c.one_lt_μ, c.ν_lt_μ])
  have h3 : x ^ (2 * c.μ) < y ^ (2 * c.μ) :=
    Real.rpow_lt_rpow hx hxy (by linarith [c.μ_pos])
  have hy0 : 0 < y := lt_of_le_of_lt hx hxy
  have hA : (x * tc.a / c.L1m ^ 2) *
      (c.N1Bar * x ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) ≤
      (y * tc.a / c.L1m ^ 2) *
        (c.N1Bar * y ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) := by
    have hx_le := hxy.le
    have hp1 := h1.le
    have hN := c.N1Bar_nonneg
    have ha := tc.a_pos.le
    have hL2 := (sq_pos_of_pos c.L1m_pos).le
    have hd1 : 0 ≤ (c.μ + 1) * (2 * c.μ + 1) :=
      (mul_pos (by linarith [c.μ_pos]) (by linarith [c.μ_pos])).le
    have hpow0 : 0 ≤ x ^ (2 * c.μ + 1) := Real.rpow_nonneg hx _
    gcongr
  have hB : (x * tc.a / c.L1m ^ 2) *
      ((c.L1Bar * c.N1M / c.L1m) * x ^ (3 * c.μ - c.ν + 1) /
        ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) ≤
      (y * tc.a / c.L1m ^ 2) *
        ((c.L1Bar * c.N1M / c.L1m) * y ^ (3 * c.μ - c.ν + 1) /
          ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) := by
    have hx_le := hxy.le
    have hp2 := h2.le
    have hLN : 0 ≤ c.L1Bar * c.N1M / c.L1m :=
      div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le) c.L1m_pos.le
    have ha := tc.a_pos.le
    have hd2 : 0 ≤ (2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1) :=
      (mul_pos (by linarith [c.one_lt_μ, c.ν_lt_μ]) (by linarith [c.one_lt_μ, c.ν_lt_μ])).le
    have hpow0 : 0 ≤ x ^ (3 * c.μ - c.ν + 1) := Real.rpow_nonneg hx _
    gcongr
  have hC : (c.L1Bar / c.L1m ^ 2) * (x ^ (2 * c.μ) / (2 * c.μ)) ≤
      (c.L1Bar / c.L1m ^ 2) * (y ^ (2 * c.μ) / (2 * c.μ)) := by
    have hp3 := h3.le
    have hL := div_nonneg c.L1Bar_nonneg (sq_nonneg c.L1m)
    have hm : 0 ≤ 2 * c.μ := by linarith [c.μ_pos]
    gcongr
  have hstrict : (x * tc.a / c.L1m ^ 2) *
        (c.N1Bar * x ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) +
          (c.L1Bar * c.N1M / c.L1m) * x ^ (3 * c.μ - c.ν + 1) /
            ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) +
        (c.L1Bar / c.L1m ^ 2) * (x ^ (2 * c.μ) / (2 * c.μ)) <
      (y * tc.a / c.L1m ^ 2) *
        (c.N1Bar * y ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) +
          (c.L1Bar * c.N1M / c.L1m) * y ^ (3 * c.μ - c.ν + 1) /
            ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) +
        (c.L1Bar / c.L1m ^ 2) * (y ^ (2 * c.μ) / (2 * c.μ)) := by
    rcases lt_or_ge 0 c.L1Bar with hL | hL
    · have hC_lt : (c.L1Bar / c.L1m ^ 2) * (x ^ (2 * c.μ) / (2 * c.μ)) <
          (c.L1Bar / c.L1m ^ 2) * (y ^ (2 * c.μ) / (2 * c.μ)) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h3 (by linarith [c.μ_pos]))
          (div_pos hL (sq_pos_of_pos c.L1m_pos))
      linarith
    · have hN : 0 < c.N1Bar := by linarith [c.L1Bar_add_N1Bar_pos]
      have hsub1 : (x * tc.a / c.L1m ^ 2) *
          (c.N1Bar * x ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) <
          (y * tc.a / c.L1m ^ 2) *
            (c.N1Bar * y ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) := by
        have hxA : x * tc.a / c.L1m ^ 2 < y * tc.a / c.L1m ^ 2 :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy tc.a_pos) (sq_pos_of_pos c.L1m_pos)
        have hrhs_pos : 0 < c.N1Bar * y ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) :=
          div_pos (mul_pos hN (Real.rpow_pos_of_pos hy0 _))
            (mul_pos (by linarith [c.μ_pos]) (by linarith [c.μ_pos]))
        have hterm : c.N1Bar * x ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) ≤
            c.N1Bar * y ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1.le hN.le)
            (mul_pos (by linarith [c.μ_pos]) (by linarith [c.μ_pos])).le
        have h0 : 0 ≤ x * tc.a / c.L1m ^ 2 :=
          div_nonneg (mul_nonneg hx tc.a_pos.le) (sq_nonneg _)
        calc
          (x * tc.a / c.L1m ^ 2) * (c.N1Bar * x ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) ≤
              (x * tc.a / c.L1m ^ 2) *
                (c.N1Bar * y ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) :=
            mul_le_mul_of_nonneg_left hterm h0
          _ < (y * tc.a / c.L1m ^ 2) *
                (c.N1Bar * y ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1))) :=
            mul_lt_mul_of_pos_right hxA hrhs_pos
      linarith
  exact mul_lt_mul_of_pos_left hstrict (mul_pos zero_lt_two tc.DStar_pos)

theorem continuous_phi (tc : ThermalConstants) (c : GrowthExponents) : Continuous (phi tc c) := by
  have heq : (phi tc c) = fun x =>
      2 * tc.DStar * ((x * tc.a / c.L1m ^ 2) *
          (c.N1Bar * x ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) +
            (c.L1Bar * c.N1M / c.L1m) * x ^ (3 * c.μ - c.ν + 1) /
              ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) +
        (c.L1Bar / c.L1m ^ 2) * (x ^ (2 * c.μ) / (2 * c.μ))) :=
    funext fun x => by rw [phi_def, F1Bar_def]
  rw [heq]
  have hc1 : Continuous fun x : ℝ => x ^ (2 * c.μ + 1) :=
    Real.continuous_rpow_const (by linarith [c.μ_pos])
  have hc2 : Continuous fun x : ℝ => x ^ (3 * c.μ - c.ν + 1) :=
    Real.continuous_rpow_const (by linarith [c.one_lt_μ, c.ν_lt_μ])
  have hc3 : Continuous fun x : ℝ => x ^ (2 * c.μ) :=
    Real.continuous_rpow_const (by linarith [c.μ_pos])
  fun_prop

theorem tendsto_phi_atTop (tc : ThermalConstants) (c : GrowthExponents) :
    Tendsto (phi tc c) atTop atTop := by
  rcases lt_or_ge 0 c.L1Bar with hL | hL
  · set K := 2 * tc.DStar * ((c.L1Bar / c.L1m ^ 2) / (2 * c.μ))
    have hK : 0 < K := mul_pos (mul_pos zero_lt_two tc.DStar_pos)
      (div_pos (div_pos hL (sq_pos_of_pos c.L1m_pos)) (by linarith [c.μ_pos]))
    have hlim : Tendsto (fun x : ℝ => K * x ^ (2 * c.μ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith [c.μ_pos])).const_mul_atTop hK
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [phi_def, F1Bar_def]
    have hnonneg : 0 ≤ (x * tc.a / c.L1m ^ 2) *
        (c.N1Bar * x ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)) +
          (c.L1Bar * c.N1M / c.L1m) * x ^ (3 * c.μ - c.ν + 1) /
            ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) :=
      mul_nonneg (div_nonneg (mul_nonneg hx tc.a_pos.le) (sq_nonneg _))
        (add_nonneg
          (div_nonneg (mul_nonneg c.N1Bar_nonneg (Real.rpow_nonneg hx _))
            (mul_pos (by linarith [c.μ_pos]) (by linarith [c.μ_pos])).le)
          (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le)
              c.L1m_pos.le) (Real.rpow_nonneg hx _))
            (mul_pos (by linarith [c.one_lt_μ, c.ν_lt_μ])
              (by linarith [c.one_lt_μ, c.ν_lt_μ])).le))
    calc
      K * x ^ (2 * c.μ) =
          2 * tc.DStar * ((c.L1Bar / c.L1m ^ 2) * (x ^ (2 * c.μ) / (2 * c.μ))) := by
        dsimp only [K]; ring
      _ ≤ 2 * tc.DStar * _ := mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg zero_le_two tc.DStar_pos.le)
  · have hN : 0 < c.N1Bar := by linarith [c.L1Bar_add_N1Bar_pos]
    set K := 2 * tc.DStar * ((tc.a / c.L1m ^ 2) * (c.N1Bar / ((c.μ + 1) * (2 * c.μ + 1))))
    have hK : 0 < K := mul_pos (mul_pos zero_lt_two tc.DStar_pos)
      (mul_pos (div_pos tc.a_pos (sq_pos_of_pos c.L1m_pos))
        (div_pos hN (mul_pos (by linarith [c.μ_pos]) (by linarith [c.μ_pos]))))
    have hlim : Tendsto (fun x : ℝ => K * x ^ (2 * c.μ + 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith [c.μ_pos])).const_mul_atTop hK
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hxpos : 0 < x := by linarith
    rw [phi_def, F1Bar_def]
    have hnonneg2 : 0 ≤ (x * tc.a / c.L1m ^ 2) *
        ((c.L1Bar * c.N1M / c.L1m) * x ^ (3 * c.μ - c.ν + 1) /
          ((2 * c.μ - c.ν + 1) * (3 * c.μ - c.ν + 1))) :=
      mul_nonneg (div_nonneg (mul_nonneg hx0 tc.a_pos.le) (sq_nonneg _))
        (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg c.L1Bar_nonneg c.N1M_pos.le)
            c.L1m_pos.le) (Real.rpow_nonneg hx0 _))
          (mul_pos (by linarith [c.one_lt_μ, c.ν_lt_μ])
            (by linarith [c.one_lt_μ, c.ν_lt_μ])).le)
    have hnonneg3 : 0 ≤ (c.L1Bar / c.L1m ^ 2) * (x ^ (2 * c.μ) / (2 * c.μ)) :=
      mul_nonneg (div_nonneg c.L1Bar_nonneg (sq_nonneg _))
        (div_nonneg (Real.rpow_nonneg hx0 _) (by linarith [c.μ_pos]))
    have hpow : x * x ^ (2 * c.μ + 1) = x ^ (2 * c.μ + 2) := by
      conv_rhs =>
        rw [show 2 * c.μ + 2 = 1 + (2 * c.μ + 1) by ring, Real.rpow_add hxpos, Real.rpow_one]
    calc
      K * x ^ (2 * c.μ + 2) =
          2 * tc.DStar * ((x * tc.a / c.L1m ^ 2) *
            (c.N1Bar * x ^ (2 * c.μ + 1) / ((c.μ + 1) * (2 * c.μ + 1)))) := by
        dsimp only [K]; rw [← hpow]; ring
      _ ≤ 2 * tc.DStar * _ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two tc.DStar_pos.le)
        rw [mul_add]
        linarith

private theorem existsUnique_phi_eq_one (tc : ThermalConstants) (c : GrowthExponents) :
    ∃! α₀ : ℝ, 0 < α₀ ∧ phi tc c α₀ = 1 := by
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 (tendsto_phi_atTop tc c) 2).exists_forall_of_atTop
  have hMpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM2 : (2 : ℝ) ≤ phi tc c (max M 1) := hM (max M 1) (le_max_left _ _)
  have hmem : (1 : ℝ) ∈ Set.Icc (phi tc c 0) (phi tc c (max M 1)) := by
    rw [phi_zero]
    exact ⟨zero_le_one, by linarith⟩
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := isPreconnected_Icc.intermediate_value
    (Set.left_mem_Icc.2 hMpos.le) (Set.right_mem_Icc.2 hMpos.le)
    (continuous_phi tc c).continuousOn hmem
  have hα₀_pos : 0 < α₀ := by
    rcases lt_or_eq_of_le hα₀_mem.1 with h | h
    · exact h
    · exfalso; rw [← h, phi_zero] at hα₀_eq; norm_num at hα₀_eq
  refine ⟨α₀, ⟨hα₀_pos, hα₀_eq⟩, fun y ⟨hy0, hy1⟩ => ?_⟩
  exact (strictMonoOn_phi tc c).injOn hy0.le hα₀_pos.le (hy1.trans hα₀_eq.symm)

/-- Unique solution `α₀₂ > 0` of `φ(α₀₂) = 1` (Theorem 1). -/
noncomputable def alpha02 (tc : ThermalConstants) (c : GrowthExponents) : ℝ :=
  Classical.choose (existsUnique_phi_eq_one tc c)

theorem alpha02_pos (tc : ThermalConstants) (c : GrowthExponents) : 0 < alpha02 tc c :=
  (Classical.choose_spec (existsUnique_phi_eq_one tc c)).1.1

theorem phi_alpha02 (tc : ThermalConstants) (c : GrowthExponents) :
    phi tc c (alpha02 tc c) = 1 :=
  (Classical.choose_spec (existsUnique_phi_eq_one tc c)).1.2

theorem alpha02_unique (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (h : phi tc c α₀ = 1) : α₀ = alpha02 tc c :=
  (Classical.choose_spec (existsUnique_phi_eq_one tc c)).2 α₀ ⟨hα₀, h⟩

theorem phi_lt_one_iff (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    phi tc c α₀ < 1 ↔ α₀ < alpha02 tc c := by
  rw [← phi_alpha02 tc c]
  exact (strictMonoOn_phi tc c).lt_iff_lt hα₀.le (alpha02_pos tc c).le

theorem one_lt_phi_iff (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    1 < phi tc c α₀ ↔ alpha02 tc c < α₀ := by
  rw [← phi_alpha02 tc c]
  exact (strictMonoOn_phi tc c).lt_iff_lt (alpha02_pos tc c).le hα₀.le

private theorem phiHat_eq_of_pos (tc : ThermalConstants) (c : GrowthExponents) {x : ℝ}
    (hx : 0 < x) :
    phiHat tc c x =
      ((2 * c.L2M * tc.a / c.L2m ^ 2) * (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
          (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) * x ^ (-(2 * c.β - c.σ - 2))) +
        (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β)) *
      Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) * x ^ (-(c.β - (c.σ + 2)))) := by
  rw [phiHat_def, F2Bar_def]
  have h1 : x / x ^ (c.β - 1) = x ^ (-(c.β - 2)) := by
    calc
      x / x ^ (c.β - 1) = x ^ (1 : ℝ) / x ^ (c.β - 1) := by rw [Real.rpow_one]
      _ = x ^ (-(c.β - 2)) := by rw [← Real.rpow_sub hx]; congr 1; ring
  have h2 : x / x ^ (2 * c.β - c.σ - 1) = x ^ (-(2 * c.β - c.σ - 2)) := by
    calc
      x / x ^ (2 * c.β - c.σ - 1) = x ^ (1 : ℝ) / x ^ (2 * c.β - c.σ - 1) := by rw [Real.rpow_one]
      _ = x ^ (-(2 * c.β - c.σ - 2)) := by rw [← Real.rpow_sub hx]; congr 1; ring
  have h3 : x ^ c.β / x ^ (2 * c.β) = x ^ (-c.β) := by
    rw [← Real.rpow_sub hx]; congr 1; ring
  have h4 : 1 / x ^ (c.β - (c.σ + 2)) = x ^ (-(c.β - (c.σ + 2))) := by
    rw [Real.rpow_neg hx.le, one_div]
  have hxb : x ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hbet : c.β ≠ 0 := c.β_pos.ne'
  calc
    2 * c.L2M * x ^ c.β * c.β *
          ((x * tc.a / (c.β * c.L2m ^ 2)) *
              (c.N2Bar / (c.β - 1) / x ^ (c.β - 1) +
                (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) /
                  x ^ (2 * c.β - c.σ - 1)) / x ^ c.β +
            c.L2Bar / (2 * c.β * c.L2m ^ 2) / x ^ (2 * c.β)) *
          Real.exp (tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) / x ^ (c.β - (c.σ + 2))) =
        ((2 * c.L2M * tc.a / c.L2m ^ 2) *
            (c.N2Bar / (c.β - 1) * (x / x ^ (c.β - 1)) +
              (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
                (x / x ^ (2 * c.β - c.σ - 1))) +
          (c.L2M * c.L2Bar / c.L2m ^ 2) * (x ^ c.β / x ^ (2 * c.β))) *
        Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) *
          (1 / x ^ (c.β - (c.σ + 2)))) := by
      field_simp [hxb, hbet]
    _ = _ := by rw [h1, h2, h3, h4]

theorem phiHat_pos (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    0 < phiHat tc c α₀ := by
  rw [phiHat_eq_of_pos tc c hα₀]
  refine mul_pos ?_ (Real.exp_pos _)
  have hc1 : 0 < 2 * c.L2M * tc.a / c.L2m ^ 2 :=
    div_pos (mul_pos (mul_pos zero_lt_two c.L2M_pos) tc.a_pos) (sq_pos_of_pos c.L2m_pos)
  have ht1 : 0 ≤ c.N2Bar / (c.β - 1) * α₀ ^ (-(c.β - 2)) :=
    mul_nonneg (div_nonneg c.N2Bar_nonneg (by linarith [c.two_lt_β]))
      (Real.rpow_nonneg hα₀.le _)
  have ht2 : 0 ≤ (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
      α₀ ^ (-(2 * c.β - c.σ - 2)) :=
    mul_nonneg (div_nonneg (mul_nonneg c.L2Bar_nonneg c.N2M_pos.le)
      (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β, c.β_pos])).le)
      (Real.rpow_nonneg hα₀.le _)
  have ht3 : 0 ≤ (c.L2M * c.L2Bar / c.L2m ^ 2) * α₀ ^ (-c.β) :=
    mul_nonneg (div_nonneg (mul_nonneg c.L2M_pos.le c.L2Bar_nonneg) (sq_nonneg _))
      (Real.rpow_nonneg hα₀.le _)
  rcases lt_or_ge 0 c.L2Bar with hL | hL
  · have h3 : 0 < (c.L2M * c.L2Bar / c.L2m ^ 2) * α₀ ^ (-c.β) :=
      mul_pos (div_pos (mul_pos c.L2M_pos hL) (sq_pos_of_pos c.L2m_pos))
        (Real.rpow_pos_of_pos hα₀ _)
    nlinarith
  · have hN : 0 < c.N2Bar := by linarith [c.L2Bar_add_N2Bar_pos]
    have h1 : 0 < c.N2Bar / (c.β - 1) * α₀ ^ (-(c.β - 2)) :=
      mul_pos (div_pos hN (by linarith [c.two_lt_β])) (Real.rpow_pos_of_pos hα₀ _)
    nlinarith

theorem strictAntiOn_phiHat (tc : ThermalConstants) (c : GrowthExponents) :
    StrictAntiOn (phiHat tc c) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  rw [phiHat_eq_of_pos tc c hx0, phiHat_eq_of_pos tc c hy]
  have hp1 : y ^ (-(c.β - 2)) < x ^ (-(c.β - 2)) :=
    Real.rpow_lt_rpow_of_neg hx0 hxy (by linarith [c.two_lt_β])
  have hp2 : y ^ (-(2 * c.β - c.σ - 2)) < x ^ (-(2 * c.β - c.σ - 2)) :=
    Real.rpow_lt_rpow_of_neg hx0 hxy (by linarith [c.σ_add_two_lt_β, c.β_pos])
  have hp3 : y ^ (-c.β) < x ^ (-c.β) :=
    Real.rpow_lt_rpow_of_neg hx0 hxy (by linarith [c.β_pos])
  have hp4 : y ^ (-(c.β - (c.σ + 2))) < x ^ (-(c.β - (c.σ + 2))) :=
    Real.rpow_lt_rpow_of_neg hx0 hxy (by linarith [c.σ_add_two_lt_β])
  have hc_exp : 0 < tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) :=
    div_pos (mul_pos tc.a_pos c.N2M_pos) (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β]))
  have hexp_lt : Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) *
        y ^ (-(c.β - (c.σ + 2)))) <
      Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) *
        x ^ (-(c.β - (c.σ + 2)))) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hp4 hc_exp)
  have hc_pre : 0 < 2 * c.L2M * tc.a / c.L2m ^ 2 :=
    div_pos (mul_pos (mul_pos zero_lt_two c.L2M_pos) tc.a_pos) (sq_pos_of_pos c.L2m_pos)
  have hpre_lt : ((2 * c.L2M * tc.a / c.L2m ^ 2) * (c.N2Bar / (c.β - 1) * y ^ (-(c.β - 2)) +
        (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) * y ^ (-(2 * c.β - c.σ - 2))) +
      (c.L2M * c.L2Bar / c.L2m ^ 2) * y ^ (-c.β)) <
      ((2 * c.L2M * tc.a / c.L2m ^ 2) * (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
        (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) * x ^ (-(2 * c.β - c.σ - 2))) +
      (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β)) := by
    have hA : c.N2Bar / (c.β - 1) * y ^ (-(c.β - 2)) ≤
        c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) :=
      mul_le_mul_of_nonneg_left hp1.le (div_nonneg c.N2Bar_nonneg (by linarith [c.two_lt_β]))
    have hB : (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
        y ^ (-(2 * c.β - c.σ - 2)) ≤
        (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
          x ^ (-(2 * c.β - c.σ - 2)) :=
      mul_le_mul_of_nonneg_left hp2.le (div_nonneg (mul_nonneg c.L2Bar_nonneg c.N2M_pos.le)
        (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β, c.β_pos])).le)
    have hC : (c.L2M * c.L2Bar / c.L2m ^ 2) * y ^ (-c.β) ≤
        (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β) :=
      mul_le_mul_of_nonneg_left hp3.le
        (div_nonneg (mul_nonneg c.L2M_pos.le c.L2Bar_nonneg) (sq_nonneg _))
    rcases lt_or_ge 0 c.L2Bar with hL | hL
    · have hC_lt : (c.L2M * c.L2Bar / c.L2m ^ 2) * y ^ (-c.β) <
          (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β) :=
        mul_lt_mul_of_pos_left hp3
          (div_pos (mul_pos c.L2M_pos hL) (sq_pos_of_pos c.L2m_pos))
      nlinarith
    · have hN : 0 < c.N2Bar := by linarith [c.L2Bar_add_N2Bar_pos]
      have hA_lt : c.N2Bar / (c.β - 1) * y ^ (-(c.β - 2)) <
          c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) :=
        mul_lt_mul_of_pos_left hp1 (div_pos hN (by linarith [c.two_lt_β]))
      nlinarith
  have hy_pre_pos : 0 < (2 * c.L2M * tc.a / c.L2m ^ 2) *
      (c.N2Bar / (c.β - 1) * y ^ (-(c.β - 2)) +
        (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) * y ^ (-(2 * c.β - c.σ - 2))) +
      (c.L2M * c.L2Bar / c.L2m ^ 2) * y ^ (-c.β) := by
    have h1 := phiHat_pos tc c hy
    rw [phiHat_eq_of_pos tc c hy] at h1
    exact pos_of_mul_pos_left h1 (Real.exp_pos _).le
  exact mul_lt_mul hpre_lt hexp_lt.le (Real.exp_pos _) (by linarith)

theorem continuousOn_phiHat (tc : ThermalConstants) (c : GrowthExponents) :
    ContinuousOn (phiHat tc c) (Set.Ioi 0) := by
  intro x hx
  have hxne : x ≠ 0 := ne_of_gt hx
  have hcont : ContinuousAt (phiHat tc c) x := by
    have h1 : ContinuousAt (fun t : ℝ => t ^ c.β) x :=
      Real.continuousAt_rpow_const x _ (Or.inl hxne)
    have h2 : ContinuousAt (fun t : ℝ => t ^ (c.β - 1)) x :=
      Real.continuousAt_rpow_const x _ (Or.inl hxne)
    have h3 : ContinuousAt (fun t : ℝ => t ^ (2 * c.β - c.σ - 1)) x :=
      Real.continuousAt_rpow_const x _ (Or.inl hxne)
    have h4 : ContinuousAt (fun t : ℝ => t ^ (2 * c.β)) x :=
      Real.continuousAt_rpow_const x _ (Or.inl hxne)
    have h5 : ContinuousAt (fun t : ℝ => t ^ (c.β - (c.σ + 2))) x :=
      Real.continuousAt_rpow_const x _ (Or.inl hxne)
    have hz1 : x ^ (c.β - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hz2 : x ^ (2 * c.β - c.σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hz3 : x ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hz4 : x ^ (2 * c.β) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hz5 : x ^ (c.β - (c.σ + 2)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have heq : (phiHat tc c) = fun t =>
        2 * c.L2M * t ^ c.β * c.β *
          ((t * tc.a / (c.β * c.L2m ^ 2)) *
              (c.N2Bar / (c.β - 1) / t ^ (c.β - 1) +
                (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) /
                  t ^ (2 * c.β - c.σ - 1)) / t ^ c.β +
            c.L2Bar / (2 * c.β * c.L2m ^ 2) / t ^ (2 * c.β)) *
          Real.exp (tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) / t ^ (c.β - (c.σ + 2))) :=
      funext fun t => by rw [phiHat_def, F2Bar_def]
    rw [heq]
    fun_prop (disch := assumption)
  exact hcont.continuousWithinAt

theorem tendsto_phiHat_atTop (tc : ThermalConstants) (c : GrowthExponents) :
    Tendsto (phiHat tc c) atTop (𝓝 0) := by
  have hev : ∀ᶠ x in atTop, phiHat tc c x =
      ((2 * c.L2M * tc.a / c.L2m ^ 2) * (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
          (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) * x ^ (-(2 * c.β - c.σ - 2))) +
        (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β)) *
      Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) * x ^ (-(c.β - (c.σ + 2)))) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx => phiHat_eq_of_pos tc c hx
  rw [tendsto_congr' hev]
  have hp1 : Tendsto (fun x : ℝ => x ^ (-(c.β - 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith [c.two_lt_β])
  have hp2 : Tendsto (fun x : ℝ => x ^ (-(2 * c.β - c.σ - 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith [c.σ_add_two_lt_β, c.β_pos])
  have hp3 : Tendsto (fun x : ℝ => x ^ (-c.β)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop c.β_pos
  have hp4 : Tendsto (fun x : ℝ => x ^ (-(c.β - (c.σ + 2)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith [c.σ_add_two_lt_β])
  have hpre : Tendsto (fun x : ℝ =>
      (2 * c.L2M * tc.a / c.L2m ^ 2) * (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
        (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) * x ^ (-(2 * c.β - c.σ - 2))) +
      (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β)) atTop (𝓝 0) := by
    have h0 := ((hp1.const_mul (c.N2Bar / (c.β - 1))).add
      (hp2.const_mul (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))))).const_mul
        (2 * c.L2M * tc.a / c.L2m ^ 2) |>.add
      (hp3.const_mul (c.L2M * c.L2Bar / c.L2m ^ 2))
    simpa using h0
  have hexp : Tendsto (fun x : ℝ =>
      Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) * x ^ (-(c.β - (c.σ + 2)))))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ =>
        Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) * x ^ (-(c.β - (c.σ + 2)))))
        atTop (𝓝 (Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) * 0))) :=
      (Real.continuous_exp.tendsto _).comp
        (hp4.const_mul (tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))))
    simpa using h0
  simpa using hpre.mul hexp

theorem tendsto_phiHat_nhdsGT_zero (tc : ThermalConstants) (c : GrowthExponents) :
    Tendsto (phiHat tc c) (𝓝[>] 0) atTop := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), phiHat tc c x =
      ((2 * c.L2M * tc.a / c.L2m ^ 2) * (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
          (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) * x ^ (-(2 * c.β - c.σ - 2))) +
        (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β)) *
      Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) * x ^ (-(c.β - (c.σ + 2)))) :=
    eventually_nhdsWithin_of_forall fun _ hx => phiHat_eq_of_pos tc c hx
  rw [tendsto_congr' hev]
  have hrpow_atTop : ∀ {r : ℝ}, 0 < r → Tendsto (fun x : ℝ => x ^ (-r)) (𝓝[>] 0) atTop := by
    intro r hr
    have h1 : Tendsto (fun x : ℝ => x ^ r) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun x hx => Real.rpow_pos_of_pos hx _⟩
      have hc : ContinuousAt (fun x : ℝ => x ^ r) 0 :=
        (Real.continuous_rpow_const hr.le).continuousAt
      rw [ContinuousAt, Real.zero_rpow hr.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have h2 := h1.inv_tendsto_nhdsGT_zero
    refine h2.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    exact (Real.rpow_neg (le_of_lt hx) r).symm
  rcases lt_or_ge 0 c.L2Bar with hL | hL
  · set K := c.L2M * c.L2Bar / c.L2m ^ 2
    have hK : 0 < K := div_pos (mul_pos c.L2M_pos hL) (sq_pos_of_pos c.L2m_pos)
    have hlim : Tendsto (fun x : ℝ => K * x ^ (-c.β)) (𝓝[>] 0) atTop :=
      (hrpow_atTop c.β_pos).const_mul_atTop hK
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h1_nn : 0 ≤ (2 * c.L2M * tc.a / c.L2m ^ 2) *
        (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
          (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
            x ^ (-(2 * c.β - c.σ - 2))) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two c.L2M_pos.le) tc.a_pos.le)
        (sq_nonneg _))
        (add_nonneg (mul_nonneg (div_nonneg c.N2Bar_nonneg (by linarith [c.two_lt_β]))
          (Real.rpow_nonneg hx.le _))
          (mul_nonneg (div_nonneg (mul_nonneg c.L2Bar_nonneg c.N2M_pos.le)
            (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β, c.β_pos])).le)
            (Real.rpow_nonneg hx.le _)))
    have hexp_ge : 1 ≤ Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) *
        x ^ (-(c.β - (c.σ + 2)))) :=
      Real.one_le_exp_iff.2 (mul_nonneg (div_nonneg (mul_nonneg tc.a_pos.le c.N2M_pos.le)
        (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β])).le) (Real.rpow_nonneg hx.le _))
    have hle1 : K * x ^ (-c.β) ≤ (2 * c.L2M * tc.a / c.L2m ^ 2) *
        (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
          (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
            x ^ (-(2 * c.β - c.σ - 2))) + K * x ^ (-c.β) := le_add_of_nonneg_left h1_nn
    exact hle1.trans (le_mul_of_one_le_right (add_nonneg h1_nn (mul_nonneg hK.le
      (Real.rpow_nonneg hx.le _))) hexp_ge)
  · have hN : 0 < c.N2Bar := by linarith [c.L2Bar_add_N2Bar_pos]
    set K := (2 * c.L2M * tc.a / c.L2m ^ 2) * (c.N2Bar / (c.β - 1))
    have hK : 0 < K := mul_pos (div_pos (mul_pos (mul_pos zero_lt_two c.L2M_pos) tc.a_pos)
      (sq_pos_of_pos c.L2m_pos)) (div_pos hN (by linarith [c.two_lt_β]))
    have hlim : Tendsto (fun x : ℝ => K * x ^ (-(c.β - 2))) (𝓝[>] 0) atTop :=
      (hrpow_atTop (by linarith [c.two_lt_β])).const_mul_atTop hK
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h2_nn : 0 ≤ (2 * c.L2M * tc.a / c.L2m ^ 2) *
        ((c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
          x ^ (-(2 * c.β - c.σ - 2))) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two c.L2M_pos.le) tc.a_pos.le)
        (sq_nonneg _))
        (mul_nonneg (div_nonneg (mul_nonneg c.L2Bar_nonneg c.N2M_pos.le)
          (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β, c.β_pos])).le)
          (Real.rpow_nonneg hx.le _))
    have h3_nn : 0 ≤ (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β) :=
      mul_nonneg (div_nonneg (mul_nonneg c.L2M_pos.le c.L2Bar_nonneg) (sq_nonneg _))
        (Real.rpow_nonneg hx.le _)
    have hexp_ge : 1 ≤ Real.exp ((tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1)))) *
        x ^ (-(c.β - (c.σ + 2)))) :=
      Real.one_le_exp_iff.2 (mul_nonneg (div_nonneg (mul_nonneg tc.a_pos.le c.N2M_pos.le)
        (mul_pos c.L2m_pos (by linarith [c.σ_add_two_lt_β])).le) (Real.rpow_nonneg hx.le _))
    have hsum_ge : K * x ^ (-(c.β - 2)) ≤ (2 * c.L2M * tc.a / c.L2m ^ 2) *
        (c.N2Bar / (c.β - 1) * x ^ (-(c.β - 2)) +
          (c.L2Bar * c.N2M / (c.L2m * (2 * c.β - c.σ - 1))) *
            x ^ (-(2 * c.β - c.σ - 2))) + (c.L2M * c.L2Bar / c.L2m ^ 2) * x ^ (-c.β) := by
      rw [mul_add]; dsimp only [K]; linarith
    exact hsum_ge.trans (le_mul_of_one_le_right (le_trans (mul_nonneg hK.le
      (Real.rpow_nonneg hx.le _)) hsum_ge) hexp_ge)

private theorem existsUnique_phiHat_eq_one (tc : ThermalConstants) (c : GrowthExponents) :
    ∃! α₀ : ℝ, 0 < α₀ ∧ phiHat tc c α₀ = 1 := by
  have hgt : ∃ a ∈ Set.Ioi (0 : ℝ), 2 ≤ phiHat tc c a := by
    have hmem := (tendsto_atTop.1 (tendsto_phiHat_nhdsGT_zero tc c) 2)
    obtain ⟨x, hx2, hx⟩ := (hmem.and self_mem_nhdsWithin).exists
    exact ⟨x, hx, hx2⟩
  have hlt : ∃ b ∈ Set.Ioi (0 : ℝ), phiHat tc c b ≤ (1 / 2 : ℝ) := by
    have hmem := (tendsto_order.1 (tendsto_phiHat_atTop tc c)).2 (1 / 2) (by norm_num)
    obtain ⟨y, hy0, hy2⟩ := (hmem.and (eventually_gt_atTop 0)).exists
    exact ⟨y, hy2, hy0.le⟩
  rcases hgt with ⟨a0, ha0, ha2⟩
  rcases hlt with ⟨b0, hb0, hb2⟩
  have hmem : (1 : ℝ) ∈ Set.Icc (phiHat tc c b0) (phiHat tc c a0) := ⟨by linarith, by linarith⟩
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := isPreconnected_Ioi.intermediate_value hb0 ha0
    (continuousOn_phiHat tc c) hmem
  refine ⟨α₀, ⟨hα₀_mem, hα₀_eq⟩, fun y ⟨hy0, hy1⟩ => ?_⟩
  exact (strictAntiOn_phiHat tc c).injOn hy0 hα₀_mem (hy1.trans hα₀_eq.symm)

/-- Unique solution `α₀₁ > 0` of `φ̂(α₀₁) = 1` (Theorem 1). -/
noncomputable def alpha01 (tc : ThermalConstants) (c : GrowthExponents) : ℝ :=
  Classical.choose (existsUnique_phiHat_eq_one tc c)

theorem alpha01_pos (tc : ThermalConstants) (c : GrowthExponents) : 0 < alpha01 tc c :=
  (Classical.choose_spec (existsUnique_phiHat_eq_one tc c)).1.1

theorem phiHat_alpha01 (tc : ThermalConstants) (c : GrowthExponents) :
    phiHat tc c (alpha01 tc c) = 1 :=
  (Classical.choose_spec (existsUnique_phiHat_eq_one tc c)).1.2

theorem alpha01_unique (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (h : phiHat tc c α₀ = 1) : α₀ = alpha01 tc c :=
  (Classical.choose_spec (existsUnique_phiHat_eq_one tc c)).2 α₀ ⟨hα₀, h⟩

theorem phiHat_lt_one_iff (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    phiHat tc c α₀ < 1 ↔ alpha01 tc c < α₀ := by
  rw [← phiHat_alpha01 tc c]
  exact (strictAntiOn_phiHat tc c).lt_iff_gt hα₀ (alpha01_pos tc c)

theorem one_lt_phiHat_iff (tc : ThermalConstants) (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    1 < phiHat tc c α₀ ↔ α₀ < alpha01 tc c := by
  rw [← phiHat_alpha01 tc c]
  exact (strictAntiOn_phiHat tc c).lt_iff_gt (alpha01_pos tc c) hα₀

/-- Hypothesis (`hipQ0`) `Q₀ < 2 π λ₀ θ_m / F̄₁(α₀₁)` is equivalent to `φ(α₀₁) < 1`. -/
theorem hipQ0_iff_phi_lt_one (tc : ThermalConstants) (c : GrowthExponents) :
    tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c) ↔
      phi tc c (alpha01 tc c) < 1 := by
  have hF : 0 < F1Bar c tc.a (alpha01 tc c) := F1Bar_pos tc.a_pos (alpha01_pos tc c)
  have hden : 0 < 2 * Real.pi * tc.lam0 * tc.θm :=
    mul_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) tc.lam0_pos) tc.θm_pos
  rw [phi_def, tc.DStar_def]
  have heq : 2 * (tc.Q₀ / (4 * Real.pi * tc.lam0 * tc.θm)) * F1Bar c tc.a (alpha01 tc c) =
      tc.Q₀ / (2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c)) := by
    field_simp [hF.ne', hden.ne']; ring
  rw [heq, div_lt_one (div_pos hden hF)]

/-- Hypothesis (`hipQ0`) is equivalent to `α₀₁ < α₀₂`. -/
theorem hipQ0_iff_alpha01_lt_alpha02 (tc : ThermalConstants) (c : GrowthExponents) :
    tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c) ↔
      alpha01 tc c < alpha02 tc c :=
  (hipQ0_iff_phi_lt_one tc c).trans (phi_lt_one_iff tc c (alpha01_pos tc c))

end Thresholds

section Theorem1AndCorollary1

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

local instance instCompleteSpaceTargetSubset (α₀ : ℝ) : CompleteSpace (targetSubset α₀) :=
  completeSpace_coe_iff_isComplete.2 (isComplete_targetSubset α₀)

local instance instNonemptyTargetSubset (α₀ : ℝ) : Nonempty (targetSubset α₀) :=
  (nonempty_targetSubset α₀).to_subtype

theorem contractingWith_Uop (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_lt : α₀ < alpha02 tc c) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    ContractingWith ⟨phi tc c α₀, phi_nonneg tc c hα₀.le⟩ (Uop tc hα₀ hb) :=
  ⟨(phi_lt_one_iff tc c hα₀).2 hα₀_lt, lipschitzWith_Uop tc hα₀ hb⟩

theorem contractingWith_Wop (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_gt : alpha01 tc c < α₀) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    ContractingWith ⟨phiHat tc c α₀, phiHat_nonneg tc c hα₀⟩ (Wop tc hα₀ hb) :=
  ⟨(phiHat_lt_one_iff tc c hα₀).2 hα₀_gt, lipschitzWith_Wop tc hα₀ hb⟩

theorem contractingWith_PsiOp (tc : ThermalConstants) {α₀ : ℝ}
    (hα₀_mem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hα₀_mem.1)) :
    ContractingWith ⟨max (phi tc c α₀) (phiHat tc c α₀),
        le_max_of_le_left (phi_nonneg tc c (lt_trans (alpha01_pos tc c) hα₀_mem.1).le)⟩
      (PsiOp tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb) := by
  have hα₀ : 0 < α₀ := lt_trans (alpha01_pos tc c) hα₀_mem.1
  have hmax : max (phi tc c α₀) (phiHat tc c α₀) < 1 :=
    max_lt ((phi_lt_one_iff tc c hα₀).2 hα₀_mem.2) ((phiHat_lt_one_iff tc c hα₀).2 hα₀_mem.1)
  exact ⟨hmax, lipschitzWith_PsiOp tc hα₀ hb⟩

/-- **Theorem 1 (`teo:existfixedpoint`)**: under (`e36`)–(`e43`), (`hipQ0`), and
`α₀ ∈ (α₀₁, α₀₂)`, `Ψ^{α₀}` has a unique fixed point in `𝒦`. -/
theorem existsUnique_fixedPoint_PsiOp (tc : ThermalConstants) {α₀ : ℝ}
    (_hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (hα₀_mem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hα₀_mem.1)) :
    ∃! p : C0 α₀ × targetSubset α₀,
      Function.IsFixedPt (PsiOp tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb) p := by
  have hc := contractingWith_PsiOp tc hα₀_mem hb
  refine ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun p hp => hc.fixedPoint_unique hp⟩

/-- **Theorem 1 (`teo:existfixedpoint`)** formulated directly inside `𝒦 ⊆ C[0, α₀] × C_b[α₀, ∞)`. -/
theorem existsUnique_fixedPoint_calK (tc : ThermalConstants) {α₀ : ℝ}
    (hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (hα₀_mem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hα₀_mem.1)) :
    ∃! p : C0 α₀ × Cb α₀, p ∈ calK α₀ ∧
      p.1 = Uop tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb p.1 ∧
      ∀ h2 : p.2 ∈ targetSubset α₀,
        p.2 = WopFun tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb ⟨p.2, h2⟩ := by
  obtain ⟨⟨p1, p2⟩, hp_fix, hp_uniq⟩ := existsUnique_fixedPoint_PsiOp tc hQ0 hα₀_mem hb
  have hfix1 : p1 = Uop tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb p1 := by
    have := congrArg Prod.fst hp_fix
    exact this.symm
  have hfix2 : p2.1 = WopFun tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb p2 := by
    have := congrArg (fun q : C0 α₀ × targetSubset α₀ => q.2.1) hp_fix
    exact this.symm
  refine ⟨(p1, p2.1), ⟨by simp [p2.2], hfix1, fun _ => hfix2⟩, ?_⟩
  rintro ⟨q1, q2⟩ ⟨hqK, hq1, hq2⟩
  have hq2m : q2 ∈ targetSubset α₀ := by simpa [mem_calK_iff] using hqK
  have hq_fix : Function.IsFixedPt (PsiOp tc (lt_trans (alpha01_pos tc c) hα₀_mem.1) hb)
      (q1, ⟨q2, hq2m⟩) :=
    Prod.ext hq1.symm (Subtype.ext (hq2 hq2m).symm)
  have heq := hp_uniq (q1, ⟨q2, hq2m⟩) hq_fix
  exact Prod.ext (congrArg (fun x : C0 α₀ × targetSubset α₀ => x.1) heq)
    (congrArg (fun x : C0 α₀ × targetSubset α₀ => x.2.1) heq)

/-- Unique fixed point `f₁^{α₀} ∈ C[0, α₀]` of `U^{α₀}` (Corollary 1). -/
noncomputable def f1Sol (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_lt : α₀ < alpha02 tc c) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) : C0 α₀ :=
  (contractingWith_Uop tc hα₀ hα₀_lt hb).fixedPoint _

/-- Unique fixed point `f₂^{α₀} ∈ ℳ` of `W^{α₀}` (Corollary 1). -/
noncomputable def f2Sol (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_gt : alpha01 tc c < α₀) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    targetSubset α₀ :=
  (contractingWith_Wop tc hα₀ hα₀_gt hb).fixedPoint _

theorem f1Sol_eq_Uop (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_lt : α₀ < alpha02 tc c) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    f1Sol tc hα₀ hα₀_lt hb = Uop tc hα₀ hb (f1Sol tc hα₀ hα₀_lt hb) :=
  (contractingWith_Uop tc hα₀ hα₀_lt hb).fixedPoint_isFixedPt.symm

@[simp]
theorem f1Sol_apply (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_lt : α₀ < alpha02 tc c) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
    (η : Set.Icc (0 : ℝ) α₀) :
    f1Sol tc hα₀ hα₀_lt hb η =
      tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le (f1Sol tc hα₀ hα₀_lt hb)) -
        F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le (f1Sol tc hα₀ hα₀_lt hb))) := by
  conv_lhs => rw [f1Sol_eq_Uop tc hα₀ hα₀_lt hb]
  rw [Uop_apply]

theorem f1Sol_at_alpha0 (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_lt : α₀ < alpha02 tc c) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    f1Sol tc hα₀ hα₀_lt hb ⟨α₀, Set.right_mem_Icc.2 hα₀.le⟩ = 0 := by
  simp

/-- Any `f₁ ∈ C[0, α₀]` satisfying `(e25)` equals `f1Sol` (Corollary 1). -/
theorem f1Sol_unique (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_lt : α₀ < alpha02 tc c) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
    {f₁ : C0 α₀}
    (hf₁ : ∀ η : Set.Icc (0 : ℝ) α₀,
      f₁ η = tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁) -
        F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁))) :
    f₁ = f1Sol tc hα₀ hα₀_lt hb :=
  (contractingWith_Uop tc hα₀ hα₀_lt hb).fixedPoint_unique
    (BoundedContinuousFunction.ext fun η => (hf₁ η).symm)

theorem f2Sol_eq_Wop (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_gt : alpha01 tc c < α₀) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    f2Sol tc hα₀ hα₀_gt hb = Wop tc hα₀ hb (f2Sol tc hα₀ hα₀_gt hb) :=
  (contractingWith_Wop tc hα₀ hα₀_gt hb).fixedPoint_isFixedPt.symm

@[simp]
theorem f2Sol_coe_apply (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_gt : alpha01 tc c < α₀) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
    (ξ : Set.Ici α₀) :
    (f2Sol tc hα₀ hα₀_gt hb).1 ξ =
      -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend (f2Sol tc hα₀ hα₀_gt hb).1) /
        F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend (f2Sol tc hα₀ hα₀_gt hb).1) := by
  conv_lhs => rw [f2Sol_eq_Wop tc hα₀ hα₀_gt hb]
  rw [Wop_coe_apply]

theorem f2Sol_at_alpha0 (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_gt : alpha01 tc c < α₀) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    (f2Sol tc hα₀ hα₀_gt hb).1 ⟨α₀, le_rfl⟩ = 0 := by
  simp

theorem f2Sol_tendsto_neg_one (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_gt : alpha01 tc c < α₀) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀) :
    Tendsto (f2Sol tc hα₀ hα₀_gt hb).1 atTop (𝓝 (-1)) :=
  ((mem_targetSubset_iff).1 (f2Sol tc hα₀ hα₀_gt hb).2).2

/-- Any `f₂ ∈ ℳ` satisfying `(e26)` equals `(f2Sol).1` (Corollary 1). -/
theorem f2Sol_unique (tc : ThermalConstants) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₀_gt : alpha01 tc c < α₀) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
    {f₂ : Cb α₀} (hf₂_mem : f₂ ∈ targetSubset α₀)
    (hf₂ : ∀ ξ : Set.Ici α₀,
      f₂ ξ = -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂) / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂)) :
    f₂ = (f2Sol tc hα₀ hα₀_gt hb).1 := by
  have hfix : Function.IsFixedPt (Wop tc hα₀ hb) ⟨f₂, hf₂_mem⟩ := by
    ext ξ
    exact (hf₂ ξ).symm
  exact congrArg Subtype.val ((contractingWith_Wop tc hα₀ hα₀_gt hb).fixedPoint_unique hfix)

end Theorem1AndCorollary1

end Papers.arxiv_2311_03086

end
