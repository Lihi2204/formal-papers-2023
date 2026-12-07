module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity

/-!
# Two-Stage Shipment Planning Formulation

Formalizes the two-stage shipment planning problem, its feasible constraint set, joint convexity,
global Lipschitz continuity, and concrete paper-parameter witness ($F = 4$, $L = 12$, $p_1 = 5$,
$p_2 = 100$, $a = 90$) from Section 7.2 of Dimitris Bertsimas and Kimberly Villalobos Carballo,
*"Multistage Stochastic Optimization via Kernels"* (`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.shipmentPlanningCost`,
  `Papers.arxiv_2303_06515.shipmentDemandFeasible`,
  `Papers.arxiv_2303_06515.IsShipmentFeasible`.
* `Papers.arxiv_2303_06515.convex_setOf_isShipmentFeasible`,
  `Papers.arxiv_2303_06515.convexOn_shipmentPlanningCost`,
  `Papers.arxiv_2303_06515.abs_shipmentPlanningCost_sub_le`,
  `Papers.arxiv_2303_06515.lipschitzWith_shipmentPlanningCost`.
* `Papers.arxiv_2303_06515.exists_feasible_shipment_of_nonneg`,
  `Papers.arxiv_2303_06515.shipmentPlanning_benchmark_witness`: non-vacuity and concrete
  benchmark verification for $F = 4, L = 12, p_1 = 5, p_2 = 100, a = 90$.

## Source correspondence

* Section 7.2 (lines 630–637): `shipmentPlanningCost`, `shipmentDemandFeasible`,
  `IsShipmentFeasible`, `convexOn_shipmentPlanningCost`, `lipschitzWith_shipmentPlanningCost`.

## Formalization Notes

None in Section 7.2.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2303_06515

/-- Two-stage shipment planning objective across $F$ facilities and $L$ demand locations:
$p_1 \sum_{f=1}^F u_{1,f} - a \sum_{\ell=1}^L w_\ell +
p_2 \sum_{f=1}^F \left[\sum_{\ell=1}^L u_{2,f,\ell} - u_{1,f}\right]^+ +
\sum_{f=1}^F \sum_{\ell=1}^L c_{f,\ell} u_{2,f,\ell}$. -/
def shipmentPlanningCost {F L : ℕ} (p₁ p₂ a : ℝ) (cShip : Fin F → Fin L → ℝ)
    (u₁ : Fin F → ℝ) (u₂ : Fin F → Fin L → ℝ) (w : Fin L → ℝ) : ℝ :=
  p₁ * ∑ f : Fin F, u₁ f - a * ∑ ℓ : Fin L, w ℓ +
    p₂ * ∑ f : Fin F, max ((∑ ℓ : Fin L, u₂ f ℓ) - u₁ f) 0 +
    ∑ f : Fin F, ∑ ℓ : Fin L, cShip f ℓ * u₂ f ℓ

theorem shipmentPlanningCost_def {F L : ℕ} (p₁ p₂ a : ℝ) (cShip : Fin F → Fin L → ℝ)
    (u₁ : Fin F → ℝ) (u₂ : Fin F → Fin L → ℝ) (w : Fin L → ℝ) :
    shipmentPlanningCost p₁ p₂ a cShip u₁ u₂ w =
      p₁ * ∑ f : Fin F, u₁ f - a * ∑ ℓ : Fin L, w ℓ +
        p₂ * ∑ f : Fin F, max ((∑ ℓ : Fin L, u₂ f ℓ) - u₁ f) 0 +
        ∑ f : Fin F, ∑ ℓ : Fin L, cShip f ℓ * u₂ f ℓ := by rw [shipmentPlanningCost]

/-- Second-stage demand satisfaction constraint $\sum_{f=1}^F u_{2,f,\ell} \ge w_\ell$. -/
def shipmentDemandFeasible {F L : ℕ} (u₂ : Fin F → Fin L → ℝ) (w : Fin L → ℝ) : Prop :=
  ∀ ℓ : Fin L, w ℓ ≤ ∑ f : Fin F, u₂ f ℓ

@[simp, grind =]
theorem shipmentDemandFeasible_iff {F L : ℕ} (u₂ : Fin F → Fin L → ℝ) (w : Fin L → ℝ) :
    shipmentDemandFeasible u₂ w ↔ ∀ ℓ : Fin L, w ℓ ≤ ∑ f : Fin F, u₂ f ℓ := Iff.rfl

/-- Full two-stage shipment planning feasibility: nonnegative production and shipments together
with demand satisfaction at every location. -/
def IsShipmentFeasible {F L : ℕ} (u₁ : Fin F → ℝ) (u₂ : Fin F → Fin L → ℝ)
    (w : Fin L → ℝ) : Prop :=
  (∀ f, 0 ≤ u₁ f) ∧ (∀ f ℓ, 0 ≤ u₂ f ℓ) ∧ shipmentDemandFeasible u₂ w

@[simp, grind =]
theorem isShipmentFeasible_iff {F L : ℕ} (u₁ : Fin F → ℝ) (u₂ : Fin F → Fin L → ℝ)
    (w : Fin L → ℝ) :
    IsShipmentFeasible u₁ u₂ w ↔
      (∀ f, 0 ≤ u₁ f) ∧ (∀ f ℓ, 0 ≤ u₂ f ℓ) ∧ shipmentDemandFeasible u₂ w := Iff.rfl

/-- Convexity of the set of feasible two-stage production and shipment pairs. -/
theorem convex_setOf_isShipmentFeasible {F L : ℕ} (w : Fin L → ℝ) :
    Convex ℝ {u : (Fin F → ℝ) × (Fin F → Fin L → ℝ) | IsShipmentFeasible u.1 u.2 w} := by
  rintro ⟨u₁, u₂⟩ hu ⟨v₁, v₂⟩ hv α β hα hβ hαβ
  simp only [Set.mem_ofPred_eq, isShipmentFeasible_iff, shipmentDemandFeasible_iff] at hu hv ⊢
  refine ⟨fun f ↦ add_nonneg (mul_nonneg hα (hu.1 f)) (mul_nonneg hβ (hv.1 f)),
    fun f ℓ ↦ add_nonneg (mul_nonneg hα (hu.2.1 f ℓ)) (mul_nonneg hβ (hv.2.1 f ℓ)), fun ℓ ↦ ?_⟩
  simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  calc w ℓ = (α + β) * w ℓ := by rw [hαβ, one_mul]
    _ = α * w ℓ + β * w ℓ := add_mul α β (w ℓ)
    _ ≤ α * ∑ f : Fin F, u₂ f ℓ + β * ∑ f : Fin F, v₂ f ℓ :=
      add_le_add (mul_le_mul_of_nonneg_left (hu.2.2 ℓ) hα)
        (mul_le_mul_of_nonneg_left (hv.2.2 ℓ) hβ)

/-- Joint convexity of `(u₁, u₂) ↦ shipmentPlanningCost p₁ p₂ a cShip u₁ u₂ w` when `0 ≤ p₂`. -/
theorem convexOn_shipmentPlanningCost {F L : ℕ} (p₁ : ℝ) {p₂ : ℝ} (hp₂ : 0 ≤ p₂) (a : ℝ)
    (cShip : Fin F → Fin L → ℝ) (w : Fin L → ℝ) :
    ConvexOn ℝ Set.univ
      (fun u : (Fin F → ℝ) × (Fin F → Fin L → ℝ) ↦
        shipmentPlanningCost p₁ p₂ a cShip u.1 u.2 w) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [shipmentPlanningCost_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hmax : ∑ f : Fin F,
        max ((∑ ℓ : Fin L, (α * u.2 f ℓ + β * v.2 f ℓ)) - (α * u.1 f + β * v.1 f)) 0 ≤
      α * ∑ f : Fin F, max ((∑ ℓ : Fin L, u.2 f ℓ) - u.1 f) 0 +
        β * ∑ f : Fin F, max ((∑ ℓ : Fin L, v.2 f ℓ) - v.1 f) 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    rw [show (∑ ℓ : Fin L, (α * u.2 f ℓ + β * v.2 f ℓ)) - (α * u.1 f + β * v.1 f) =
      α * ((∑ ℓ : Fin L, u.2 f ℓ) - u.1 f) + β * ((∑ ℓ : Fin L, v.2 f ℓ) - v.1 f) by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)) (by positivity)
  have hship : (∑ f : Fin F, ∑ ℓ : Fin L, cShip f ℓ * (α * u.2 f ℓ + β * v.2 f ℓ)) =
      α * (∑ f : Fin F, ∑ ℓ : Fin L, cShip f ℓ * u.2 f ℓ) +
        β * (∑ f : Fin F, ∑ ℓ : Fin L, cShip f ℓ * v.2 f ℓ) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm _ α, mul_left_comm _ β]
  have hu1 : (∑ f : Fin F, (α * u.1 f + β * v.1 f)) =
      α * ∑ f : Fin F, u.1 f + β * ∑ f : Fin F, v.1 f := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hw_const : a * ∑ ℓ : Fin L, w ℓ = (α + β) * (a * ∑ ℓ : Fin L, w ℓ) := by rw [hαβ, one_mul]
  have hp2max := mul_le_mul_of_nonneg_left hmax hp₂
  rw [hu1, hship]
  linarith

/-- Explicit coordinatewise Lipschitz estimate on `shipmentPlanningCost` in `(u₁, u₂)`. -/
theorem abs_shipmentPlanningCost_sub_le {F L : ℕ} (p₁ p₂ a : ℝ)
    (cShip : Fin F → Fin L → ℝ) (u₁ v₁ : Fin F → ℝ)
    (u₂ v₂ : Fin F → Fin L → ℝ) (w : Fin L → ℝ) :
    |shipmentPlanningCost p₁ p₂ a cShip u₁ u₂ w -
        shipmentPlanningCost p₁ p₂ a cShip v₁ v₂ w| ≤
      (|p₁| + |p₂|) * (∑ f : Fin F, |u₁ f - v₁ f|) +
        ∑ f : Fin F, ∑ ℓ : Fin L, (|p₂| + |cShip f ℓ|) * |u₂ f ℓ - v₂ f ℓ| := by
  have hsplit : shipmentPlanningCost p₁ p₂ a cShip u₁ u₂ w -
      shipmentPlanningCost p₁ p₂ a cShip v₁ v₂ w =
    p₁ * (∑ f : Fin F, (u₁ f - v₁ f)) +
      p₂ * (∑ f : Fin F,
        (max ((∑ ℓ : Fin L, u₂ f ℓ) - u₁ f) 0 - max ((∑ ℓ : Fin L, v₂ f ℓ) - v₁ f) 0)) +
      ∑ f : Fin F, ∑ ℓ : Fin L, cShip f ℓ * (u₂ f ℓ - v₂ f ℓ) := by
    simp only [shipmentPlanningCost_def, Finset.sum_sub_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have h1 : |p₁ * ∑ f : Fin F, (u₁ f - v₁ f)| ≤ |p₁| * ∑ f : Fin F, |u₁ f - v₁ f| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
  have h2 : |p₂ * ∑ f : Fin F,
        (max ((∑ ℓ : Fin L, u₂ f ℓ) - u₁ f) 0 - max ((∑ ℓ : Fin L, v₂ f ℓ) - v₁ f) 0)| ≤
      |p₂| * (∑ f : Fin F, |u₁ f - v₁ f|) +
        ∑ f : Fin F, ∑ ℓ : Fin L, |p₂| * |u₂ f ℓ - v₂ f ℓ| := by
    rw [abs_mul]
    calc |p₂| * |∑ f : Fin F,
            (max ((∑ ℓ : Fin L, u₂ f ℓ) - u₁ f) 0 - max ((∑ ℓ : Fin L, v₂ f ℓ) - v₁ f) 0)|
        ≤ |p₂| * ∑ f : Fin F, (|u₁ f - v₁ f| + ∑ ℓ : Fin L, |u₂ f ℓ - v₂ f ℓ|) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun f _ ↦ (abs_max_sub_max_le_abs _ _ 0).trans ?_)) (abs_nonneg _)
          rw [show ((∑ ℓ : Fin L, u₂ f ℓ) - u₁ f) - ((∑ ℓ : Fin L, v₂ f ℓ) - v₁ f) =
            (∑ ℓ : Fin L, (u₂ f ℓ - v₂ f ℓ)) - (u₁ f - v₁ f) by
              rw [Finset.sum_sub_distrib]; ring]
          exact (abs_sub _ _).trans
            (by rw [add_comm]; exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
      _ = |p₂| * (∑ f : Fin F, |u₁ f - v₁ f|) +
            ∑ f : Fin F, ∑ ℓ : Fin L, |p₂| * |u₂ f ℓ - v₂ f ℓ| := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have h3 : |∑ f : Fin F, ∑ ℓ : Fin L, cShip f ℓ * (u₂ f ℓ - v₂ f ℓ)| ≤
      ∑ f : Fin F, ∑ ℓ : Fin L, |cShip f ℓ| * |u₂ f ℓ - v₂ f ℓ| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ by rw [abs_mul]))
  have hcomb : ∑ f : Fin F, ∑ ℓ : Fin L, |p₂| * |u₂ f ℓ - v₂ f ℓ| +
      ∑ f : Fin F, ∑ ℓ : Fin L, |cShip f ℓ| * |u₂ f ℓ - v₂ f ℓ| =
    ∑ f : Fin F, ∑ ℓ : Fin L, (|p₂| + |cShip f ℓ|) * |u₂ f ℓ - v₂ f ℓ| := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  linarith [(abs_add_le
    (p₁ * (∑ f : Fin F, (u₁ f - v₁ f)) +
      p₂ * (∑ f : Fin F,
        (max ((∑ ℓ : Fin L, u₂ f ℓ) - u₁ f) 0 - max ((∑ ℓ : Fin L, v₂ f ℓ) - v₁ f) 0)))
    (∑ f : Fin F, ∑ ℓ : Fin L, cShip f ℓ * (u₂ f ℓ - v₂ f ℓ))).trans
    (add_le_add_left (abs_add_le _ _) _)]

/-- Global Lipschitz continuity of `(u₁, u₂) ↦ shipmentPlanningCost p₁ p₂ a cShip u₁ u₂ w`. -/
theorem lipschitzWith_shipmentPlanningCost {F L : ℕ} (p₁ p₂ a : ℝ)
    (cShip : Fin F → Fin L → ℝ) (w : Fin L → ℝ) :
    LipschitzWith
      (Real.toNNReal ((|p₁| + |p₂|) * F + ∑ f : Fin F, ∑ ℓ : Fin L, (|p₂| + |cShip f ℓ|)))
      (fun u : (Fin F → ℝ) × (Fin F → Fin L → ℝ) ↦
        shipmentPlanningCost p₁ p₂ a cShip u.1 u.2 w) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), add_mul]
  refine (abs_shipmentPlanningCost_sub_le p₁ p₂ a cShip u.1 v.1 u.2 v.2 w).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ f : Fin F, |u.1 f - v.1 f|
        ≤ ∑ _f : Fin F, dist u v := Finset.sum_le_sum fun f _ ↦ by
          rw [← Real.dist_eq]; exact (dist_le_pi_dist u.1 v.1 f).trans (le_max_left _ _)
      _ = (F : ℝ) * dist u v := by simp
  · simp_rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun ℓ _ ↦
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (u.2 f) (v.2 f) ℓ).trans
      ((dist_le_pi_dist u.2 v.2 f).trans (le_max_right _ _))

/-- Whenever $F > 0$ and demands $\mathbf{w} \ge 0$, there exists a feasible two-stage schedule
matching initial production to a single facility. -/
theorem exists_feasible_shipment_of_nonneg {F L : ℕ} (hF : 0 < F) {w : Fin L → ℝ}
    (hw : ∀ ℓ, 0 ≤ w ℓ) :
    ∃ (u₁ : Fin F → ℝ) (u₂ : Fin F → Fin L → ℝ), IsShipmentFeasible u₁ u₂ w := by
  let f₀ : Fin F := ⟨0, hF⟩
  refine ⟨fun f ↦ if f = f₀ then ∑ ℓ : Fin L, w ℓ else 0,
    fun f ℓ ↦ if f = f₀ then w ℓ else 0, ?_⟩
  refine (isShipmentFeasible_iff _ _ _).mpr ⟨fun f ↦ ?_, fun f ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · split_ifs
    · exact Finset.sum_nonneg fun ℓ _ ↦ hw ℓ
    · exact le_rfl
  · split_ifs
    · exact hw ℓ
    · exact le_rfl
  · simp [f₀]

/-- Non-vacuity and convexity/Lipschitz check on the paper's benchmark regime
$F = 4, L = 12, p_1 = 5, p_2 = 100, a = 90$. -/
theorem shipmentPlanning_benchmark_witness :
    let cShip : Fin 4 → Fin 12 → ℝ := fun _ _ ↦ 1
    let w : Fin 12 → ℝ := fun _ ↦ 10
    ∃ (u₁ : Fin 4 → ℝ) (u₂ : Fin 4 → Fin 12 → ℝ),
      IsShipmentFeasible u₁ u₂ w ∧
      ConvexOn ℝ Set.univ
        (fun u : (Fin 4 → ℝ) × (Fin 4 → Fin 12 → ℝ) ↦
          shipmentPlanningCost 5 100 90 cShip u.1 u.2 w) ∧
      shipmentPlanningCost 5 100 90 cShip u₁ u₂ w < 0 := by
  dsimp only
  let u₁ : Fin 4 → ℝ := fun f ↦ if f = 0 then 120 else 0
  let u₂ : Fin 4 → Fin 12 → ℝ := fun f _ ↦ if f = 0 then 10 else 0
  refine ⟨u₁, u₂, ?_, convexOn_shipmentPlanningCost 5 (by norm_num) 90 _ _, ?_⟩
  · refine (isShipmentFeasible_iff u₁ u₂ _).mpr ⟨fun f ↦ ?_, fun f _ ↦ ?_, fun ℓ ↦ ?_⟩
    · dsimp [u₁]; split_ifs <;> norm_num
    · dsimp [u₂]; split_ifs <;> norm_num
    · simp [u₂]
  · simp [shipmentPlanningCost_def, u₁, u₂]
    norm_num

end Papers.arxiv_2303_06515
