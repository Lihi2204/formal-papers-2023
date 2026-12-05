module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansoor Davoodi, Ana Batista,
   Abhishek Senapati, and Justin M. Calabrese, "Personnel Scheduling and Testing Strategy
   during Pandemics: The case of COVID-19", arXiv:2301.03382 (v1),
   https://arxiv.org/abs/2301.03382v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical models, statements, and proofs formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2301_03382.InfectionDynamics

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-Concave Operator Theory and Arbitrary-Weight T-Transform Inequality

This module formalizes order-concave operators on `[0, 1]^n`, establishes order-concavity for
morning testing, presence-gated workplace contact updates, one-day update steps, and multi-day
scheduled trajectories, and proves the two-stage arbitrary-weight T-transform inequality supporting
the comparison between Model 1 and Model 2 in Mansoor Davoodi, Ana Batista, Abhishek Senapati, and
Justin M. Calabrese, *Personnel Scheduling and Testing Strategy during Pandemics: The case of
COVID-19* (`arXiv:2301.03382v1`).

## Main declarations

- **Order-concave maps on `[0, 1]^n` and projection/closure API**:
  - `Papers.arxiv_2301_03382.IsOrderConcaveMap`,
    `Papers.arxiv_2301_03382.isOrderConcaveMap_def`,
    `Papers.arxiv_2301_03382.isOrderConcaveMap_iff`,
    `Papers.arxiv_2301_03382.isOrderConcaveMap_id`.
  - `Papers.arxiv_2301_03382.IsOrderConcaveMap.map_zero`,
    `Papers.arxiv_2301_03382.IsOrderConcaveMap.mapsTo_unit`,
    `Papers.arxiv_2301_03382.IsOrderConcaveMap.mono_unit`,
    `Papers.arxiv_2301_03382.IsOrderConcaveMap.concave_ordered`.
  - `Papers.arxiv_2301_03382.isOrderConcaveMap_smul`,
    `Papers.arxiv_2301_03382.IsOrderConcaveMap.comp`,
    `Papers.arxiv_2301_03382.IsOrderConcaveMap.smul_le`,
    `Papers.arxiv_2301_03382.IsOrderConcaveMap.smul_convex_comb_le`.
- **Order-concavity of epidemic testing, contact, and trajectory operators**:
  - `Papers.arxiv_2301_03382.isOrderConcaveMap_applyScheduledTest`,
    `Papers.arxiv_2301_03382.isOrderConcaveMap_applyRandomTest`,
    `Papers.arxiv_2301_03382.isOrderConcaveMap_contactGraphUpdate`,
    `Papers.arxiv_2301_03382.isOrderConcaveMap_scheduledUpdateStep`,
    `Papers.arxiv_2301_03382.isOrderConcaveMap_randomUpdateStep`,
    `Papers.arxiv_2301_03382.isOrderConcaveMap_scheduledTrajectory`.
- **Two-stage arbitrary-weight T-transform inequality**:
  - `Papers.arxiv_2301_03382.IsOrderConcaveMap.tTransform_le`.

## Source correspondence

- `template.tex`:
  - Subsection 3.1 and Subsection 3.2 (line 369 dominance of Model 1 over Model 2):
    order-concavity of the update operators (`isOrderConcaveMap_contactGraphUpdate`,
    `isOrderConcaveMap_scheduledUpdateStep`, `isOrderConcaveMap_randomUpdateStep`,
    `isOrderConcaveMap_scheduledTrajectory`) and the arbitrary-weight T-transform inequality
    (`IsOrderConcaveMap.tTransform_le`) used to prove `model1OptVal_le_model2OptVal` in
    `Papers.arxiv_2301_03382.SchedulingModels`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_03382

private lemma unit_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

private lemma contactWeight_mem_Icc {n : ℕ} {G : WorkplaceGraph n} {x : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (i j : Fin n) :
    0 ≤ G.contactProb i j * G.transProb i * x i * x j ∧
      G.contactProb i j * G.transProb i * x i * x j ≤ 1 :=
  ⟨mul_nonneg (mul_nonneg (mul_nonneg (hG.contactProb_nonneg i j) (hG.transProb_nonneg i))
      (hx.nonneg i)) (hx.nonneg j),
    unit_mul_le_one (unit_mul_le_one (unit_mul_le_one (hG.contactProb_le_one i j)
      (hG.transProb_nonneg i) (hG.transProb_le_one i)) (hx.nonneg i) (hx.le_one i))
      (hx.nonneg j) (hx.le_one j)⟩

/-! ### 6. Order-concave maps on `[0, 1]^n` and arbitrary-weight T-transform inequality -/

private lemma prod_convex_comb_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {θ : ℝ}
    (hb0 : ∀ k ∈ s, 0 ≤ b k) (hba : ∀ k ∈ s, b k ≤ a k) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∏ k ∈ s, ((1 - θ) * a k + θ * b k)) ≤ (1 - θ) * (∏ k ∈ s, a k) + θ * (∏ k ∈ s, b k) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact le_of_eq (by ring)
  | insert k₀ s hk₀ ih =>
    rw [Finset.prod_insert hk₀, Finset.prod_insert hk₀, Finset.prod_insert hk₀]
    have hb0_s : ∀ k ∈ s, 0 ≤ b k := fun k hk ↦ hb0 k (Finset.mem_insert_of_mem hk)
    have hba_s : ∀ k ∈ s, b k ≤ a k := fun k hk ↦ hba k (Finset.mem_insert_of_mem hk)
    have hb0_k : 0 ≤ b k₀ := hb0 k₀ (Finset.mem_insert_self k₀ s)
    have hba_k : b k₀ ≤ a k₀ := hba k₀ (Finset.mem_insert_self k₀ s)
    have hBA : (∏ k ∈ s, b k) ≤ ∏ k ∈ s, a k := Finset.prod_le_prod₀ hb0_s hba_s
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have h_mix0 : 0 ≤ (1 - θ) * a k₀ + θ * b k₀ :=
      add_nonneg (mul_nonneg h1θ (hb0_k.trans hba_k)) (mul_nonneg hθ0 hb0_k)
    calc ((1 - θ) * a k₀ + θ * b k₀) * (∏ k ∈ s, ((1 - θ) * a k + θ * b k))
        ≤ ((1 - θ) * a k₀ + θ * b k₀) * ((1 - θ) * (∏ k ∈ s, a k) + θ * (∏ k ∈ s, b k)) :=
          mul_le_mul_of_nonneg_left (ih hb0_s hba_s) h_mix0
      _ = (1 - θ) * (a k₀ * ∏ k ∈ s, a k) + θ * (b k₀ * ∏ k ∈ s, b k) -
            θ * (1 - θ) * (a k₀ - b k₀) * ((∏ k ∈ s, a k) - (∏ k ∈ s, b k)) := by ring
      _ ≤ (1 - θ) * (a k₀ * ∏ k ∈ s, a k) + θ * (b k₀ * ∏ k ∈ s, b k) := by
          linarith [mul_nonneg (mul_nonneg (mul_nonneg hθ0 h1θ) (sub_nonneg.mpr hba_k))
            (sub_nonneg.mpr hBA)]

private lemma mul_div_linear_comb {μ c₁ c₂ x y : ℝ} (hμ : μ ≠ 0) :
    μ * (c₁ / μ * x + c₂ / μ * y) = c₁ * x + c₂ * y := by
  calc μ * (c₁ / μ * x + c₂ / μ * y)
      = (μ * (c₁ / μ)) * x + (μ * (c₂ / μ)) * y := by ring
    _ = c₁ * x + c₂ * y := by rw [mul_div_cancel₀ _ hμ, mul_div_cancel₀ _ hμ]

/-- An operator `F : (Fin n → ℝ) → (Fin n → ℝ)` is order-concave on `[0, 1]^n` if it fixes `0`,
preserves `[0, 1]^n`, is coordinatewise monotone on `[0, 1]^n`, and is coordinatewise concave along
every ordered segment `q₁ ≤ q₂` in `[0, 1]^n`. -/
def IsOrderConcaveMap {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  F 0 = 0 ∧ (∀ q, IsUnitVec q → IsUnitVec (F q)) ∧
  (∀ q₁ q₂, IsUnitVec q₁ → IsUnitVec q₂ → q₁ ≤ q₂ → F q₁ ≤ F q₂) ∧
  (∀ q₁ q₂, IsUnitVec q₁ → IsUnitVec q₂ → q₁ ≤ q₂ →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (1 - θ) • F q₁ + θ • F q₂ ≤ F ((1 - θ) • q₁ + θ • q₂))

section OrderConcave

variable {n : ℕ}

/-- Definitional expansion of `IsOrderConcaveMap`. -/
theorem isOrderConcaveMap_def (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsOrderConcaveMap F =
      (F 0 = 0 ∧ (∀ q, IsUnitVec q → IsUnitVec (F q)) ∧
        (∀ q₁ q₂, IsUnitVec q₁ → IsUnitVec q₂ → q₁ ≤ q₂ → F q₁ ≤ F q₂) ∧
        (∀ q₁ q₂, IsUnitVec q₁ → IsUnitVec q₂ → q₁ ≤ q₂ →
          ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
            (1 - θ) • F q₁ + θ • F q₂ ≤ F ((1 - θ) • q₁ + θ • q₂))) := by
  rw [IsOrderConcaveMap]

@[simp, grind =]
theorem isOrderConcaveMap_iff {F : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsOrderConcaveMap F ↔
      F 0 = 0 ∧ (∀ q, IsUnitVec q → IsUnitVec (F q)) ∧
        (∀ q₁ q₂, IsUnitVec q₁ → IsUnitVec q₂ → q₁ ≤ q₂ → F q₁ ≤ F q₂) ∧
        (∀ q₁ q₂, IsUnitVec q₁ → IsUnitVec q₂ → q₁ ≤ q₂ →
          ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
            (1 - θ) • F q₁ + θ • F q₂ ≤ F ((1 - θ) • q₁ + θ • q₂)) := by
  rw [isOrderConcaveMap_def]

end OrderConcave

/-- The identity map on `Fin n → ℝ` is order-concave on `[0, 1]^n`. -/
theorem isOrderConcaveMap_id (n : ℕ) : IsOrderConcaveMap (fun q : Fin n → ℝ ↦ q) := by
  rw [isOrderConcaveMap_def]
  exact ⟨rfl, fun _ hq ↦ hq, fun _ _ _ _ hle ↦ hle, fun _ _ _ _ _ _ _ _ ↦ le_rfl⟩

section OrderConcave

variable {n : ℕ}

/-- Zero-preservation projection of `IsOrderConcaveMap`. -/
theorem IsOrderConcaveMap.map_zero {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : IsOrderConcaveMap F) :
    F 0 = 0 := (isOrderConcaveMap_iff.mp hF).1

/-- `[0, 1]^n`-invariance projection of `IsOrderConcaveMap`. -/
theorem IsOrderConcaveMap.mapsTo_unit {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : IsOrderConcaveMap F)
    {q : Fin n → ℝ} (hq : IsUnitVec q) : IsUnitVec (F q) := (isOrderConcaveMap_iff.mp hF).2.1 q hq

/-- Monotonicity projection of `IsOrderConcaveMap` on `[0, 1]^n`. -/
theorem IsOrderConcaveMap.mono_unit {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : IsOrderConcaveMap F)
    {q₁ q₂ : Fin n → ℝ} (hq₁ : IsUnitVec q₁) (hq₂ : IsUnitVec q₂) (hle : q₁ ≤ q₂) :
    F q₁ ≤ F q₂ := (isOrderConcaveMap_iff.mp hF).2.2.1 q₁ q₂ hq₁ hq₂ hle

/-- Ordered-segment concavity projection of `IsOrderConcaveMap`. -/
theorem IsOrderConcaveMap.concave_ordered {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : IsOrderConcaveMap F) {q₁ q₂ : Fin n → ℝ}
    (hq₁ : IsUnitVec q₁) (hq₂ : IsUnitVec q₂) (hle : q₁ ≤ q₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) • F q₁ + θ • F q₂ ≤ F ((1 - θ) • q₁ + θ • q₂) :=
  (isOrderConcaveMap_iff.mp hF).2.2.2 q₁ q₂ hq₁ hq₂ hle θ hθ0 hθ1

/-- Scalar multiplication by `u ∈ [0, 1]` is an order-concave map on `[0, 1]^n`. -/
theorem isOrderConcaveMap_smul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsOrderConcaveMap (fun q : Fin n → ℝ ↦ u • q) := by
  rw [isOrderConcaveMap_iff]
  refine ⟨smul_zero u, fun q hq ↦ hq.smul hu0 hu1,
    fun q₁ q₂ _ _ hle i ↦ mul_le_mul_of_nonneg_left (hle i) hu0, fun q₁ q₂ _ _ _ θ _ _ i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact le_of_eq (by ring)

/-- Coordinatewise morning testing `applyScheduledTest fn t` is an order-concave map whenever
`fn ∈ [0, 1]` and `t ∈ [0, 1]^n`. -/
theorem isOrderConcaveMap_applyScheduledTest {fn : ℝ} {t : Fin n → ℝ}
    (hfn0 : 0 ≤ fn) (hfn1 : fn ≤ 1) (ht : IsUnitVec t) :
    IsOrderConcaveMap (applyScheduledTest fn t) := by
  rw [isOrderConcaveMap_iff]
  refine ⟨by ext i; simp, fun q hq ↦ isUnitVec_applyScheduledTest hfn0 hfn1 ht hq,
    fun q₁ q₂ _ _ hle i ↦ applyTestScalar_mono_prob hfn0 (ht.nonneg i) (ht.le_one i) (hle i),
    fun q₁ q₂ _ _ _ θ _ _ i ↦ ?_⟩
  simp only [applyScheduledTest_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact le_of_eq (by ring)

end OrderConcave

/-- Random morning testing `applyRandomTest fn prTest` is an order-concave map whenever
`fn, prTest ∈ [0, 1]`. -/
theorem isOrderConcaveMap_applyRandomTest (n : ℕ) {fn prTest : ℝ}
    (hfn0 : 0 ≤ fn) (hfn1 : fn ≤ 1) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) :
    IsOrderConcaveMap (applyRandomTest (n := n) fn prTest) := by
  have h_eq : applyRandomTest (n := n) fn prTest = applyScheduledTest fn (fun _ ↦ prTest) := by
    ext q i; rw [applyRandomTest_eq_applyScheduledTest]
  rw [h_eq]
  exact isOrderConcaveMap_applyScheduledTest hfn0 hfn1 (isUnitVec_uniformInitRisk n hp0 hp1)

section OrderConcave

variable {n : ℕ}

/-- Composition of two order-concave maps on `[0, 1]^n` is order-concave. -/
theorem IsOrderConcaveMap.comp {F H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : IsOrderConcaveMap F) (hH : IsOrderConcaveMap H) :
    IsOrderConcaveMap (fun q ↦ F (H q)) := by
  rw [isOrderConcaveMap_iff]
  refine ⟨by rw [hH.map_zero, hF.map_zero],
    fun q hq ↦ hF.mapsTo_unit (hH.mapsTo_unit hq),
    fun q₁ q₂ hq₁ hq₂ hle ↦
      hF.mono_unit (hH.mapsTo_unit hq₁) (hH.mapsTo_unit hq₂) (hH.mono_unit hq₁ hq₂ hle),
    fun q₁ q₂ hq₁ hq₂ hle θ hθ0 hθ1 ↦ ?_⟩
  have hu₁ := hH.mapsTo_unit hq₁
  have hu₂ := hH.mapsTo_unit hq₂
  exact (hF.concave_ordered hu₁ hu₂ (hH.mono_unit hq₁ hq₂ hle) hθ0 hθ1).trans
    (hF.mono_unit (hu₁.convex_comb hu₂ hθ0 hθ1) (hH.mapsTo_unit (hq₁.convex_comb hq₂ hθ0 hθ1))
      (hH.concave_ordered hq₁ hq₂ hle hθ0 hθ1))

/-- Subhomogeneity of an order-concave map: `lam • F q ≤ F (lam • q)` for `q ∈ [0, 1]^n` and
`lam ∈ [0, 1]`. -/
theorem IsOrderConcaveMap.smul_le {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : IsOrderConcaveMap F)
    {q : Fin n → ℝ} (hq : IsUnitVec q) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    lam • F q ≤ F (lam • q) := by
  simpa [hF.map_zero] using hF.concave_ordered (isUnitVec_zero n) hq (fun i ↦ hq.nonneg i) hl0 hl1

/-- Concavity along scalar multiples `a • q ≤ b • q` for `0 ≤ a ≤ b ≤ 1` and `lam ∈ [0, 1]`. -/
theorem IsOrderConcaveMap.smul_convex_comb_le {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : IsOrderConcaveMap F) {q : Fin n → ℝ} (hq : IsUnitVec q)
    {a b lam : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - lam) • F (a • q) + lam • F (b • q) ≤ F (((1 - lam) * a + lam * b) • q) := by
  have h_eq : (1 - lam) • (a • q) + lam • (b • q) = ((1 - lam) * a + lam * b) • q := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [← h_eq]
  exact hF.concave_ordered (hq.smul ha0 (hab.trans hb1)) (hq.smul (ha0.trans hab) hb1)
    (fun i ↦ mul_le_mul_of_nonneg_right hab (hq.nonneg i)) hl0 hl1

/-- The presence-gated workplace contact update `contactGraphUpdate G x` is an order-concave map on
`[0, 1]^n` for every probability-bounded workplace graph `G` and presence vector `x ∈ [0, 1]^n`. -/
theorem isOrderConcaveMap_contactGraphUpdate {G : WorkplaceGraph n} {x : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) : IsOrderConcaveMap (contactGraphUpdate G x) := by
  rw [isOrderConcaveMap_iff]
  refine ⟨contactGraphUpdate_zero_prob G x, fun q hq ↦ isUnitVec_contactGraphUpdate hG hx hq,
    fun q₁ q₂ hq₁ hq₂ hle ↦ contactGraphUpdate_mono_prob hG hx hq₁ hq₂ hle,
    fun q₁ q₂ hq₁ hq₂ hle θ hθ0 hθ1 i ↦ ?_⟩
  let c : Fin n → ℝ := fun k ↦
    if k = i then 1 else G.contactProb i k * G.transProb i * x i * x k
  have hc_mem : ∀ k, 0 ≤ c k ∧ c k ≤ 1 := fun k ↦ by
    dsimp only [c]; split_ifs; · exact ⟨zero_le_one, le_rfl⟩
    · exact contactWeight_mem_Icc hG hx i k
  have hprod_eq : ∀ q : Fin n → ℝ,
      (1 - q i) * (∏ j ∈ Finset.univ.erase i,
        (1 - G.contactProb i j * G.transProb i * x i * x j * q j)) =
      ∏ k : Fin n, (1 - c k * q k) := fun q ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 - c k * q k) (Finset.mem_univ i)]
    congr 1; · simp [c]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [c, (Finset.mem_erase.mp hj).1, mul_assoc]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    contactGraphUpdate_apply, contactGraphUpdate_apply, contactGraphUpdate_apply,
    hprod_eq q₁, hprod_eq q₂, hprod_eq ((1 - θ) • q₁ + θ • q₂)]
  have h_lin : (∏ k : Fin n, (1 - c k * (((1 - θ) • q₁ + θ • q₂) k))) =
      ∏ k : Fin n, ((1 - θ) * (1 - c k * q₁ k) + θ * (1 - c k * q₂ k)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h_lin]
  have hb0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ 1 - c k * q₂ k := fun k _ ↦
    sub_nonneg.mpr (unit_mul_le_one (hc_mem k).2 (hq₂.nonneg k) (hq₂.le_one k))
  have hba : ∀ k ∈ (Finset.univ : Finset (Fin n)), 1 - c k * q₂ k ≤ 1 - c k * q₁ k := fun k _ ↦
    sub_le_sub_left (mul_le_mul_of_nonneg_left (hle k) (hc_mem k).1) 1
  linarith [prod_convex_comb_le Finset.univ hb0 hba hθ0 hθ1]

/-- One-day scheduled update `scheduledUpdateStep G x t` is an order-concave map on `[0, 1]^n`
whenever `G` is probability-bounded and `x, t ∈ [0, 1]^n`. -/
theorem isOrderConcaveMap_scheduledUpdateStep {G : WorkplaceGraph n} {x t : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (ht : IsUnitVec t) :
    IsOrderConcaveMap (scheduledUpdateStep G x t) :=
  (isOrderConcaveMap_contactGraphUpdate hG hx).comp
    (isOrderConcaveMap_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one ht)

/-- One-day random update `randomUpdateStep G x prTest` is an order-concave map on `[0, 1]^n`
whenever `G` is probability-bounded, `x ∈ [0, 1]^n`, and `prTest ∈ [0, 1]`. -/
theorem isOrderConcaveMap_randomUpdateStep {G : WorkplaceGraph n} {x : Fin n → ℝ}
    {prTest : ℝ} (hG : G.IsProbBounded) (hx : IsUnitVec x) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) :
    IsOrderConcaveMap (randomUpdateStep G x prTest) :=
  (isOrderConcaveMap_contactGraphUpdate hG hx).comp
    (isOrderConcaveMap_applyRandomTest n hG.falseNeg_nonneg hG.falseNeg_le_one hp0 hp1)

/-- Two-stage arbitrary-weight T-transform inequality for order-concave maps `M` and `G` on
`[0, 1]^n`: for `q ∈ [0, 1]^n`, `0 ≤ a ≤ b ≤ 1`, and `lam ∈ [0, 1]`, setting
`μ₁ = (1 - lam) * a + lam * b` and `μ₂ = (1 - lam) * b + lam * a`, we have
1. `a • M (b • q) ≤ b • M (a • q)`,
2. `(1 - lam) • (b • M (a • q)) + lam • (a • M (b • q)) ≤ μ₂ • M (μ₁ • q)`, and
3. `(1 - lam) • G (b • M (a • q)) + lam • G (a • M (b • q)) ≤ G (μ₂ • M (μ₁ • q))`. -/
theorem IsOrderConcaveMap.tTransform_le {M G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hM : IsOrderConcaveMap M) (hG : IsOrderConcaveMap G) {q : Fin n → ℝ} (hq : IsUnitVec q)
    {a b lam : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let μ₁ := (1 - lam) * a + lam * b
    let μ₂ := (1 - lam) * b + lam * a
    a • M (b • q) ≤ b • M (a • q) ∧
    (1 - lam) • (b • M (a • q)) + lam • (a • M (b • q)) ≤ μ₂ • M (μ₁ • q) ∧
    (1 - lam) • G (b • M (a • q)) + lam • G (a • M (b • q)) ≤ G (μ₂ • M (μ₁ • q)) := by
  dsimp only
  set μ₁ := (1 - lam) * a + lam * b
  set μ₂ := (1 - lam) * b + lam * a
  have hb0 : 0 ≤ b := ha0.trans hab
  have ha1 : a ≤ 1 := hab.trans hb1
  have h1l : 0 ≤ 1 - lam := sub_nonneg.mpr hl1
  have hpart1 : a • M (b • q) ≤ b • M (a • q) := by
    rcases hb0.eq_or_lt with rfl | hb_pos
    · have ha0' : a = 0 := le_antisymm hab ha0
      subst ha0'; simp
    · have hsub := hM.smul_le (hq.smul hb0 hb1) (div_nonneg ha0 hb0) ((div_le_one hb_pos).mpr hab)
      rw [smul_smul, div_mul_cancel₀ a hb_pos.ne'] at hsub
      intro i
      have hi := mul_le_mul_of_nonneg_left (hsub i) hb0
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      rwa [← mul_assoc, mul_div_cancel₀ a hb_pos.ne'] at hi
  have hpart2 : (1 - lam) • (b • M (a • q)) + lam • (a • M (b • q)) ≤ μ₂ • M (μ₁ • q) := by
    have hμ₂_nonneg : 0 ≤ μ₂ := add_nonneg (mul_nonneg h1l hb0) (mul_nonneg hl0 ha0)
    rcases hμ₂_nonneg.eq_or_lt with hμ₂_zero | hμ₂_pos
    · have h1lb : (1 - lam) * b = 0 :=
        le_antisymm (by linarith [mul_nonneg hl0 ha0]) (mul_nonneg h1l hb0)
      have hla : lam * a = 0 :=
        le_antisymm (by linarith [mul_nonneg h1l hb0]) (mul_nonneg hl0 ha0)
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, h1lb, hla, ← hμ₂_zero,
        zero_mul, add_zero, le_rfl]
    · let θ : ℝ := (lam * a) / μ₂
      have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hl0 ha0) hμ₂_nonneg
      have hθ1 : θ ≤ 1 := (div_le_one hμ₂_pos).mpr (by linarith [mul_nonneg h1l hb0])
      have h1θ : 1 - θ = ((1 - lam) * b) / μ₂ := by
        rw [eq_div_iff hμ₂_pos.ne']; dsimp only [θ, μ₂]
        rw [sub_mul, div_mul_cancel₀ _ hμ₂_pos.ne']; ring
      let w : ℝ := (1 - θ) * a + θ * b
      have hw0 : 0 ≤ w := add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) ha0) (mul_nonneg hθ0 hb0)
      have hw_le_μ₁ : w ≤ μ₁ := by
        have hmul_w : μ₂ * w = a * b := by
          dsimp only [w]; rw [h1θ]; dsimp only [θ]
          exact (mul_div_linear_comb hμ₂_pos.ne').trans (by ring)
        have hid : μ₂ * μ₁ - a * b = lam * (1 - lam) * (b - a) ^ 2 := by dsimp only [μ₁, μ₂]; ring
        have hdiff : 0 ≤ μ₂ * (μ₁ - w) := by
          linarith [mul_nonneg (mul_nonneg hl0 h1l) (sq_nonneg (b - a))]
        linarith [nonneg_of_mul_nonneg_right hdiff hμ₂_pos]
      have hμ₁_le1 : μ₁ ≤ 1 := by dsimp only [μ₁]; nlinarith
      have hconc := hM.concave_ordered (hq.smul ha0 ha1) (hq.smul hb0 hb1)
        (fun i ↦ mul_le_mul_of_nonneg_right hab (hq.nonneg i)) hθ0 hθ1
      have hw_eq : (1 - θ) • (a • q) + θ • (b • q) = w • q := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]; ring
      rw [hw_eq] at hconc
      have hcomb := hconc.trans (hM.mono_unit (hq.smul hw0 (hw_le_μ₁.trans hμ₁_le1))
        (hq.smul (hw0.trans hw_le_μ₁) hμ₁_le1)
        (fun i ↦ mul_le_mul_of_nonneg_right hw_le_μ₁ (hq.nonneg i)))
      intro i
      have hi := mul_le_mul_of_nonneg_left (hcomb i) hμ₂_nonneg
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hlhs : μ₂ * ((1 - θ) * M (a • q) i + θ * M (b • q) i) =
          (1 - lam) * (b * M (a • q) i) + lam * (a * M (b • q) i) := by
        rw [h1θ]; dsimp only [θ]; exact (mul_div_linear_comb hμ₂_pos.ne').trans (by ring)
      rwa [hlhs] at hi
  refine ⟨hpart1, hpart2, ?_⟩
  have hu₁ : IsUnitVec (a • M (b • q)) := (hM.mapsTo_unit (hq.smul hb0 hb1)).smul ha0 ha1
  have hu₂ : IsUnitVec (b • M (a • q)) := (hM.mapsTo_unit (hq.smul ha0 ha1)).smul hb0 hb1
  have hrhs_unit : IsUnitVec (μ₂ • M (μ₁ • q)) :=
    (hM.mapsTo_unit (hq.smul (by dsimp only [μ₁]; nlinarith) (by dsimp only [μ₁]; nlinarith))).smul
      (by dsimp only [μ₂]; nlinarith) (by dsimp only [μ₂]; nlinarith)
  have hG_conc := hG.concave_ordered hu₁ hu₂ hpart1 h1l (sub_le_self 1 hl0)
  have hG_mono := hG.mono_unit (hu₂.convex_comb hu₁ hl0 hl1) hrhs_unit hpart2
  have harg_eq : (1 - (1 - lam)) • (a • M (b • q)) + (1 - lam) • (b • M (a • q)) =
      (1 - lam) • (b • M (a • q)) + lam • (a • M (b • q)) := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [harg_eq] at hG_conc
  intro i
  have hc_i := hG_conc i
  have hm_i := hG_mono i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc_i hm_i ⊢
  linarith

end OrderConcave

/-- Multi-day trajectory evaluation `q0 ↦ scheduledTrajectory G q0 x t d` is an order-concave map
on `[0, 1]^n` for every day `d : Fin (D + 1)`. -/
theorem isOrderConcaveMap_scheduledTrajectory {D n : ℕ} {G : WorkplaceGraph n}
    {x t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) (d : Fin (D + 1)) :
    IsOrderConcaveMap (fun q0 ↦ scheduledTrajectory G q0 x t d) := by
  induction d using Fin.induction with
  | zero => exact isOrderConcaveMap_id n
  | succ k ih => exact (isOrderConcaveMap_scheduledUpdateStep hG (hx k) (ht k)).comp ih

end Papers.arxiv_2301_03382
