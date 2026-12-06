module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2301_12115.SequentialProcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sample-Space Splitting, Structural Invariants, and Sequential Coupling

Provides:
- Independent even/odd sample subsequences (`renyiLeftSample`, `renyiRightSample`) on
  `(ℕ → ℝ, renyiSampleMeasure)` and their independence with `renyiRoot` and `renyiFirstPoint`.
- Structural invariants of `renyiFinset` (`renyiFinset_of_le`, `renyiFinset_induct`,
  `lt_of_mem_renyiFinset_left`, `lt_of_mem_renyiFinset_right`, `disjoint_renyiFinset_left_right`,
  `sum_insert_union_renyiFinset`, `card_insert_union_renyiFinset`,
  `one_le_abs_sub_of_mem_renyiFinset`, `mem_renyiSet`, and `measurable_sum_renyiFinset` /
  `measurable_sum_insert_union_renyiFinset`).
- Diagonal measurability on `PointConfig ℝ × PointConfig ℝ` (`measurableSet_eq_pointConfig_uncurry`)
  and the recursive sequential splitting coupling `map_renyiRun_split_pair` used to prove Lemma 2.
-/

public section

namespace Papers.arxiv_2301_12115

open Bornology Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Independent Left/Right Sample Subsequences and First-Point Coupling -/

/-- Left subsequence `n ↦ ω (2 * n + 1)` on `ℕ → ℝ`. -/
def renyiLeftSample (ω : ℕ → ℝ) : ℕ → ℝ := fun n ↦ ω (2 * n + 1)

theorem renyiLeftSample_def (ω : ℕ → ℝ) :
    renyiLeftSample ω = fun n ↦ ω (2 * n + 1) := (rfl)

@[simp, grind =] theorem renyiLeftSample_apply (ω : ℕ → ℝ) (n : ℕ) :
    renyiLeftSample ω n = ω (2 * n + 1) := (rfl)

/-- Right subsequence `n ↦ ω (2 * n + 2)` on `ℕ → ℝ`. -/
def renyiRightSample (ω : ℕ → ℝ) : ℕ → ℝ := fun n ↦ ω (2 * n + 2)

theorem renyiRightSample_def (ω : ℕ → ℝ) :
    renyiRightSample ω = fun n ↦ ω (2 * n + 2) := (rfl)

@[simp, grind =] theorem renyiRightSample_apply (ω : ℕ → ℝ) (n : ℕ) :
    renyiRightSample ω n = ω (2 * n + 2) := (rfl)

@[simp] theorem renyiLeftSample_mirrorSample (ω : ℕ → ℝ) :
    renyiLeftSample (renyiMirrorSample ω) = renyiMirrorSample (renyiLeftSample ω) := by
  ext n; simp

@[simp] theorem renyiRightSample_mirrorSample (ω : ℕ → ℝ) :
    renyiRightSample (renyiMirrorSample ω) = renyiMirrorSample (renyiRightSample ω) := by
  ext n; simp

/-- Measurability of `renyiLeftSample`. -/
@[fun_prop] theorem measurable_renyiLeftSample : Measurable renyiLeftSample :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (2 * n + 1)

/-- Measurability of `renyiRightSample`. -/
@[fun_prop] theorem measurable_renyiRightSample : Measurable renyiRightSample :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (2 * n + 2)

/-- The left subsequence shift preserves `renyiSampleMeasure`. -/
theorem measurePreserving_renyiLeftSample :
    MeasurePreserving renyiLeftSample renyiSampleMeasure renyiSampleMeasure :=
  ⟨measurable_renyiLeftSample, renyiSampleMeasure_def ▸ Measure.map_infinitePi_infinitePi_of_inj
    (f := fun n : ℕ ↦ 2 * n + 1) fun a b h ↦ by dsimp at h; omega⟩

/-- The right subsequence shift preserves `renyiSampleMeasure`. -/
theorem measurePreserving_renyiRightSample :
    MeasurePreserving renyiRightSample renyiSampleMeasure renyiSampleMeasure :=
  ⟨measurable_renyiRightSample, renyiSampleMeasure_def ▸ Measure.map_infinitePi_infinitePi_of_inj
    (f := fun n : ℕ ↦ 2 * n + 2) fun a b h ↦ by dsimp at h; omega⟩

/-- Under `renyiSampleMeasure`, `renyiLeftSample` and `renyiRightSample` are independent. -/
theorem indepFun_renyiLeftSample_renyiRightSample :
    IndepFun renyiLeftSample renyiRightSample renyiSampleMeasure := by
  let S₁ : Set ℕ := {w | ∃ n, w = 2 * n + 1}
  let S₂ : Set ℕ := {w | ∃ n, w = 2 * n + 2}
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by omega
  rw [renyiSampleMeasure_def]
  exact (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) hdisj).comp
    (φ := fun (x : S₁ → ℝ) n ↦ x ⟨2 * n + 1, ⟨n, rfl⟩⟩)
    (ψ := fun (y : S₂ → ℝ) n ↦ y ⟨2 * n + 2, ⟨n, rfl⟩⟩)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Joint pushforward law of `(renyiLeftSample, renyiRightSample)` under `renyiSampleMeasure`. -/
theorem map_renyiLeftSample_renyiRightSample :
    renyiSampleMeasure.map (fun ω ↦ (renyiLeftSample ω, renyiRightSample ω)) =
      renyiSampleMeasure.prod renyiSampleMeasure := by
  rw [indepFun_renyiLeftSample_renyiRightSample.map_prod_eq_prod_map_map
    measurable_renyiLeftSample.aemeasurable measurable_renyiRightSample.aemeasurable,
    measurePreserving_renyiLeftSample.map_eq, measurePreserving_renyiRightSample.map_eq]

/-- Independence of `renyiRoot` and `(renyiLeftSample, renyiRightSample)`. -/
theorem indepFun_renyiRoot_pair :
    IndepFun renyiRoot (fun ω ↦ (renyiLeftSample ω, renyiRightSample ω)) renyiSampleMeasure := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {w | w ≠ 0}
  let φ : (S → ℝ) → ℝ := fun x ↦ x ⟨0, rfl⟩
  let ψ : (T → ℝ) → (ℕ → ℝ) × (ℕ → ℝ) :=
    fun y ↦ (fun n ↦ y ⟨2 * n + 1, by dsimp [T]; omega⟩, fun n ↦ y ⟨2 * n + 2, by dsimp [T]; omega⟩)
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ :=
    (measurable_pi_iff.mpr fun n ↦
        measurable_pi_apply (⟨2 * n + 1, by dsimp [T]; omega⟩ : T)).prodMk
      (measurable_pi_iff.mpr fun n ↦
        measurable_pi_apply (⟨2 * n + 2, by dsimp [T]; omega⟩ : T))
  have hL : renyiRoot = φ ∘ fun ω : ℕ → ℝ ↦ S.domRestrict ω := by
    ext ω; simp [φ, renyiRoot_def]
  have hR : (fun ω ↦ (renyiLeftSample ω, renyiRightSample ω)) =
      ψ ∘ fun ω : ℕ → ℝ ↦ T.domRestrict ω := by
    funext ω; apply Prod.ext <;> ext n <;> simp [ψ]
  rw [hL, hR, renyiSampleMeasure_def]
  exact (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
      (disjoint_left.mpr fun _ hwS hwT ↦ hwT hwS : Disjoint S T)).comp hφ hψ

/-- Joint product law of `(renyiRoot ω, (renyiLeftSample ω, renyiRightSample ω))`. -/
theorem map_renyiRoot_pair :
    renyiSampleMeasure.map (fun ω ↦ (renyiRoot ω, (renyiLeftSample ω, renyiRightSample ω))) =
      (uniformMeasure 0 1).prod (renyiSampleMeasure.prod renyiSampleMeasure) := by
  rw [indepFun_renyiRoot_pair.map_prod_eq_prod_map_map measurable_renyiRoot.aemeasurable
    (measurable_renyiLeftSample.prodMk measurable_renyiRightSample).aemeasurable,
    hasLaw_renyiRoot.map_eq, map_renyiLeftSample_renyiRightSample]

/-! ### 2. `renyiFirstPoint` and `renyiFinset` Structural Properties -/

/-- Joint measurability of `(a, b, ω) ↦ renyiFirstPoint a b ω`. -/
@[fun_prop] theorem measurable_renyiFirstPoint_uncurry :
    Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiFirstPoint p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiFirstPoint p.1 p.2.1 p.2.2) =
      fun p ↦ if 1 ≤ p.2.1 - p.1 then
        p.1 + (p.2.1 - 1 - p.1) * unitClamp (p.2.2 0) else 0 := by
    ext p
    rw [renyiFirstPoint_def]
    by_cases h : 1 ≤ p.2.1 - p.1
    · simp [nextPoint_empty h, h]
    · simp [nextPoint_def, h]
  rw [heq]
  exact Measurable.ite
    (measurableSet_le measurable_const ((measurable_fst.comp measurable_snd).sub measurable_fst))
    (measurable_fst.add
      ((((measurable_fst.comp measurable_snd).sub measurable_const).sub measurable_fst).mul
        (measurable_unitClamp.comp
          ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))))
    measurable_const

/-- When `1 ≤ b - a`, `renyiFirstPoint a b ω` lies in `[a, b - 1]`. -/
theorem renyiFirstPoint_mem_Icc {a b : ℝ} (hab : 1 ≤ b - a) (ω : ℕ → ℝ) :
    renyiFirstPoint a b ω ∈ Set.Icc a (b - 1) := by
  rw [renyiFirstPoint_def, nextPoint_empty hab, Option.getD_some]
  have hu := unitClamp_mem_Icc (ω 0)
  exact ⟨by nlinarith [hu.1, hab], by nlinarith [hu.2, hab]⟩

/-- Shift equivariance of `renyiFirstPoint` when `1 ≤ b - a`. -/
theorem renyiFirstPoint_add_const {a b : ℝ} (hab : 1 ≤ b - a) (t : ℝ) (ω : ℕ → ℝ) :
    renyiFirstPoint (a + t) (b + t) ω = t + renyiFirstPoint a b ω := by
  rw [renyiFirstPoint_def, nextPoint_empty (by linarith), Option.getD_some,
    renyiFirstPoint_def, nextPoint_empty hab, Option.getD_some]
  ring

/-- Mirror reflection equivariance of `renyiFirstPoint` when `1 ≤ b - a`. -/
theorem renyiFirstPoint_mirrorSample {a b : ℝ} (hab : 1 ≤ b - a) (ω : ℕ → ℝ) :
    renyiFirstPoint a b (renyiMirrorSample ω) = a + b - 1 - renyiFirstPoint a b ω := by
  rw [renyiFirstPoint_def, nextPoint_empty hab, Option.getD_some,
    renyiFirstPoint_def, nextPoint_empty hab, Option.getD_some,
    renyiMirrorSample_apply, unitClamp_one_sub]
  ring

/-- Joint law of `(renyiFirstPoint a b ω, (renyiLeftSample ω, renyiRightSample ω))`. -/
theorem map_renyiFirstPoint_pair {a b : ℝ} (hab : a + 1 < b) :
    renyiSampleMeasure.map
        (fun ω ↦ (renyiFirstPoint a b ω, (renyiLeftSample ω, renyiRightSample ω))) =
      (uniformMeasure a (b - 1)).prod (renyiSampleMeasure.prod renyiSampleMeasure) := by
  have heq : (fun ω : ℕ → ℝ ↦ (renyiFirstPoint a b ω, (renyiLeftSample ω, renyiRightSample ω))) =
      fun ω ↦ (a + (b - 1 - a) * unitClamp (renyiRoot ω),
        (renyiLeftSample ω, renyiRightSample ω)) := by
    funext ω
    refine Prod.ext ?_ rfl
    rw [renyiFirstPoint_def, nextPoint_empty (by linarith), Option.getD_some, renyiRoot_def]
  rw [heq]
  have hind : IndepFun (fun ω ↦ a + (b - 1 - a) * unitClamp (renyiRoot ω))
      (fun ω ↦ (renyiLeftSample ω, renyiRightSample ω)) renyiSampleMeasure :=
    indepFun_renyiRoot_pair.comp (φ := fun u : ℝ ↦ a + (b - 1 - a) * unitClamp u) (ψ := id)
      (by fun_prop) measurable_id
  have h1 : (fun ω ↦ a + (b - 1 - a) * unitClamp (renyiRoot ω)) = renyiFirstPoint a b := by
    ext ω; rw [renyiFirstPoint_def, nextPoint_empty (by linarith), Option.getD_some, renyiRoot_def]
  rw [hind.map_prod_eq_prod_map_map (by fun_prop)
    (measurable_renyiLeftSample.prodMk measurable_renyiRightSample).aemeasurable,
    h1, (hasLaw_renyiFirstPoint hab).map_eq, map_renyiLeftSample_renyiRightSample]

/-- Decomposition of `renyiFinset a b ω` around `renyiFirstPoint a b ω` when `1 ≤ b - a`. -/
theorem renyiFinset_of_le {a b : ℝ} (h : 1 ≤ b - a) (ω : ℕ → ℝ) :
    renyiFinset a b ω = insert (renyiFirstPoint a b ω)
      ((renyiFinset a b ω).filter (· < renyiFirstPoint a b ω) ∪
        (renyiFinset a b ω).filter (renyiFirstPoint a b ω < ·)) := by
  have hmem : renyiFirstPoint a b ω ∈ renyiFinset a b ω := by
    rw [renyiFinset_def, renyiRun_succ, nextPoint_empty h, renyiFirstPoint_def, nextPoint_empty h,
      Option.getD_some]
    exact subset_renyiRun _ _ _ (Finset.mem_singleton_self _)
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hx
    rcases lt_trichotomy x (renyiFirstPoint a b ω) with hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨hx, hlt⟩)
    · exact Or.inl heq
    · exact Or.inr (Or.inr ⟨hx, hgt⟩)
  · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption

private lemma floor_lt_floor_of_add_one_le {x z : ℝ} (hx : 0 ≤ x) (hxz : x + 1 ≤ z) :
    Nat.floor x < Nat.floor z := by
  rw [← Nat.add_one_le_iff]; exact Nat.le_floor <| by push_cast; linarith [Nat.floor_le hx]

/-- Structural induction principle over intervals `[a, b]` splitting at `renyiFirstPoint a b ω`. -/
theorem renyiFinset_induct {P : ℝ → ℝ → (ℕ → ℝ) → Prop} (a b : ℝ) (ω : ℕ → ℝ)
    (h_lt : ∀ a b ω, b - a < 1 → P a b ω)
    (h_le : ∀ a b ω, 1 ≤ b - a →
      (∀ ω₁, P a (renyiFirstPoint a b ω) ω₁) →
      (∀ ω₂, P (renyiFirstPoint a b ω + 1) b ω₂) → P a b ω) : P a b ω := by
  suffices ∀ (n : ℕ) (a b : ℝ) (ω : ℕ → ℝ), Nat.floor (b - a) = n → P a b ω from
    this (Nat.floor (b - a)) a b ω rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ω hn
    by_cases h : 1 ≤ b - a
    · have hy := renyiFirstPoint_mem_Icc h ω
      refine h_le a b ω h ?_ ?_
      · intro ω₁
        exact ih (Nat.floor (renyiFirstPoint a b ω - a))
          (hn ▸ floor_lt_floor_of_add_one_le (by linarith [hy.1]) (by linarith [hy.2]))
          a (renyiFirstPoint a b ω) ω₁ rfl
      · intro ω₂
        exact ih (Nat.floor (b - (renyiFirstPoint a b ω + 1)))
          (hn ▸ floor_lt_floor_of_add_one_le (by linarith [hy.2]) (by linarith [hy.1]))
          (renyiFirstPoint a b ω + 1) b ω₂ rfl
    · exact h_lt a b ω (lt_of_not_ge h)

/-- Every point of `renyiFinset a y ω₁` is strictly less than `y`. -/
theorem lt_of_mem_renyiFinset_left {a y x : ℝ} {ω₁ : ℕ → ℝ}
    (hx : x ∈ renyiFinset a y ω₁) : x < y := by
  linarith [(renyiFinset_subset_Icc a y ω₁ hx).2]

/-- Every point of `renyiFinset (y + 1) b ω₂` is strictly greater than `y`. -/
theorem lt_of_mem_renyiFinset_right {y b z : ℝ} {ω₂ : ℕ → ℝ}
    (hz : z ∈ renyiFinset (y + 1) b ω₂) : y < z := by
  linarith [(renyiFinset_subset_Icc (y + 1) b ω₂ hz).1]

/-- `y` never belongs to the left sub-configuration `renyiFinset a y ω₁`. -/
theorem notMem_renyiFinset_left (a y : ℝ) (ω₁ : ℕ → ℝ) : y ∉ renyiFinset a y ω₁ :=
  fun hy ↦ (lt_of_mem_renyiFinset_left hy).false

/-- `y` never belongs to the right sub-configuration `renyiFinset (y + 1) b ω₂`. -/
theorem notMem_renyiFinset_right (y b : ℝ) (ω₂ : ℕ → ℝ) : y ∉ renyiFinset (y + 1) b ω₂ :=
  fun hy ↦ (lt_of_mem_renyiFinset_right hy).false

/-- Disjointness of `renyiFinset a y ω₁` and `renyiFinset (y + 1) b ω₂`. -/
theorem disjoint_renyiFinset_left_right (a b y : ℝ) (ω₁ ω₂ : ℕ → ℝ) :
    Disjoint (renyiFinset a y ω₁) (renyiFinset (y + 1) b ω₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    ((lt_of_mem_renyiFinset_left hx₁).trans (lt_of_mem_renyiFinset_right hx₂)).false

private lemma notMem_union_renyiFinset_left_right (a b y : ℝ) (ω₁ ω₂ : ℕ → ℝ) :
    y ∉ renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂ :=
  Finset.mem_union.not.mpr <| not_or.mpr ⟨notMem_renyiFinset_left a y ω₁,
    notMem_renyiFinset_right y b ω₂⟩

/-- Sum decomposition over `insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂)`. -/
theorem sum_insert_union_renyiFinset {M : Type*} [AddCommMonoid M] (h : ℝ → M) (a b y : ℝ)
    (ω₁ ω₂ : ℕ → ℝ) :
    (∑ x ∈ insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂), h x) =
      h y + (∑ x ∈ renyiFinset a y ω₁, h x) + ∑ x ∈ renyiFinset (y + 1) b ω₂, h x := by
  rw [Finset.sum_insert (notMem_union_renyiFinset_left_right a b y ω₁ ω₂),
    Finset.sum_union (disjoint_renyiFinset_left_right a b y ω₁ ω₂), add_assoc]

/-- Cardinality decomposition of `insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂)`. -/
theorem card_insert_union_renyiFinset (a b y : ℝ) (ω₁ ω₂ : ℕ → ℝ) :
    (insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂)).card =
      (renyiFinset a y ω₁).card + (renyiFinset (y + 1) b ω₂).card + 1 := by
  rw [Finset.card_insert_of_notMem (notMem_union_renyiFinset_left_right a b y ω₁ ω₂),
    Finset.card_union_of_disjoint (disjoint_renyiFinset_left_right a b y ω₁ ω₂)]

/-- Distinct left endpoints in `renyiFinset a b ω` are separated by distance at least `1`. -/
theorem one_le_abs_sub_of_mem_renyiFinset {a b x z : ℝ} {ω : ℕ → ℝ}
    (hx : x ∈ renyiFinset a b ω) (hz : z ∈ renyiFinset a b ω) (hxz : x ≠ z) : 1 ≤ |x - z| :=
  disjoint_carInterval_iff_one_le_abs_sub.mp
    (pairwiseDisjoint_carInterval_renyiFinset a b ω hx hz hxz)

/-- Measurability of `ω ↦ ∑ x ∈ renyiFinset a b ω, f x` for fixed endpoints `a, b : ℝ`. -/
theorem measurable_sum_renyiFinset {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : ℝ → E} (hf : Measurable f) (a b : ℝ) :
    Measurable fun ω : ℕ → ℝ ↦ ∑ x ∈ renyiFinset a b ω, f x :=
  (measurable_sum_renyiFinset_uncurry hf).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Joint measurability of `(y, ω₁, ω₂) ↦ ∑ x ∈ insert y (renyiFinset a y ω₁ ∪ ...), f x`. -/
theorem measurable_sum_insert_union_renyiFinset {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) (a b : ℝ) :
    Measurable fun p : ℝ × (ℕ → ℝ) × (ℕ → ℝ) ↦
      ∑ x ∈ insert p.1 (renyiFinset a p.1 p.2.1 ∪ renyiFinset (p.1 + 1) b p.2.2), f x := by
  simp_rw [sum_insert_union_renyiFinset]
  exact ((hf.comp measurable_fst).add ((measurable_sum_renyiFinset_uncurry hf).comp
    (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))).add
    ((measurable_sum_renyiFinset_uncurry hf).comp
      ((measurable_fst.add measurable_const).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_snd))))

@[simp, grind =] theorem mem_renyiSet {a b x : ℝ} {ω : ℕ → ℝ} :
    x ∈ renyiSet a b ω ↔ x ∈ renyiFinset a b ω := by
  rw [renyiSet_def]; exact Finset.mem_coe

/-! ### 3. Diagonal Measurability on `PointConfig ℝ` and Sequential Splitting Coupling -/

/-- Equality on `PointConfig ℝ × PointConfig ℝ` is measurable, being determined by window counts
over open intervals with rational endpoints. -/
theorem measurableSet_eq_pointConfig_uncurry :
    MeasurableSet {p : PointConfig ℝ × PointConfig ℝ | p.1 = p.2} := by
  have hsub : ∀ ξ₁ ξ₂ : PointConfig ℝ,
      (∀ p q : ℚ, windowCount (Set.Ioo (p : ℝ) (q : ℝ)) ξ₁ =
        windowCount (Set.Ioo (p : ℝ) (q : ℝ)) ξ₂) → ξ₁.pts ⊆ ξ₂.pts := by
    intro ξ₁ ξ₂ h x hx
    let F : Set ℝ := ((ξ₁.pts ∪ ξ₂.pts) ∩ Set.Ioo (x - 1) (x + 1)) \ {x}
    have hFfin : F.Finite :=
      ((ξ₁.finite_inter (Metric.isBounded_Ioo (x - 1) (x + 1))).union
        (ξ₂.finite_inter (Metric.isBounded_Ioo (x - 1) (x + 1)))).subset fun z hz ↦ by
        rcases hz.1 with ⟨hx1 | hx2, hxI⟩
        · exact Or.inl ⟨hx1, hxI⟩
        · exact Or.inr ⟨hx2, hxI⟩
    have hUopen : IsOpen (Fᶜ ∩ Set.Ioo (x - 1) (x + 1)) :=
      hFfin.isClosed.isOpen_compl.inter isOpen_Ioo
    have hxU : x ∈ Fᶜ ∩ Set.Ioo (x - 1) (x + 1) :=
      ⟨fun hxF ↦ hxF.2 rfl, ⟨by linarith, by linarith⟩⟩
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hIoo_sub : Set.Ioo (p : ℝ) (q : ℝ) ⊆ Fᶜ ∩ Set.Ioo (x - 1) (x + 1) := by
      intro z hz
      exact hball (Metric.mem_ball.mpr (abs_lt.mpr
        ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    have h1eq : ξ₁.pts ∩ Set.Ioo (p : ℝ) (q : ℝ) = {x} := by
      ext z
      refine ⟨fun ⟨hz1, hzI⟩ ↦ ?_, fun hz ↦ ?_⟩
      · by_contra hne
        have hzU := hIoo_sub hzI
        exact hzU.1 ⟨⟨Or.inl hz1, hzU.2⟩, hne⟩
      · rw [Set.mem_singleton_iff] at hz; subst hz
        exact ⟨hx, hp2, hq1⟩
    have h2sub : ξ₂.pts ∩ Set.Ioo (p : ℝ) (q : ℝ) ⊆ {x} := by
      intro z ⟨hz2, hzI⟩
      by_contra hne
      have hzU := hIoo_sub hzI
      exact hzU.1 ⟨⟨Or.inr hz2, hzU.2⟩, hne⟩
    have hnc : (ξ₂.pts ∩ Set.Ioo (p : ℝ) (q : ℝ)).ncard = 1 := by
      have heq := (h p q).symm
      simp only [windowCount_def] at heq
      rw [heq, h1eq, Set.ncard_singleton]
    have hne : (ξ₂.pts ∩ Set.Ioo (p : ℝ) (q : ℝ)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.ncard_empty] at hnc
      exact absurd hnc (by norm_num)
    rcases hne with ⟨z, hz2, hzI⟩
    have hzx : z = x := Set.mem_singleton_iff.mp (h2sub ⟨hz2, hzI⟩)
    exact hzx ▸ hz2
  have heq : {p : PointConfig ℝ × PointConfig ℝ | p.1 = p.2} =
      ⋂ p : ℚ, ⋂ q : ℚ, {ξp : PointConfig ℝ × PointConfig ℝ |
        windowCount (Set.Ioo (p : ℝ) (q : ℝ)) ξp.1 =
          windowCount (Set.Ioo (p : ℝ) (q : ℝ)) ξp.2} := by
    ext ⟨ξ₁, ξ₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro rfl p q; rfl
    · intro h
      ext x
      exact ⟨fun hx ↦ hsub ξ₁ ξ₂ h hx, fun hx ↦ hsub ξ₂ ξ₁ (fun p q ↦ (h p q).symm) hx⟩
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦ ?_
  have hm := measurable_windowCount_of_isBounded
    (Metric.isBounded_Ioo (p : ℝ) (q : ℝ)) measurableSet_Ioo
  exact measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)

/-- Splits a `Finset ℝ` around `y` into left (`· < y`) and right (`y < ·`) `PointConfig ℝ`s. -/
noncomputable def splitCfg (y : ℝ) (T : Finset ℝ) : PointConfig ℝ × PointConfig ℝ :=
  (PointConfig.ofFinset (T.filter (· < y)), PointConfig.ofFinset (T.filter (y < ·)))

theorem splitCfg_def (y : ℝ) (T : Finset ℝ) :
    splitCfg y T =
      (PointConfig.ofFinset (T.filter (· < y)), PointConfig.ofFinset (T.filter (y < ·))) := (rfl)

private noncomputable def projSplit (y : ℝ) (ξ : PointConfig ℝ) : PointConfig ℝ × PointConfig ℝ :=
  (ξ.window (Set.Iio y), ξ.window (Set.Ioi y))

private lemma projSplit_ofFinset (y : ℝ) (T : Finset ℝ) :
    projSplit y (PointConfig.ofFinset T) = splitCfg y T := by
  classical
  simp only [projSplit, splitCfg, pointConfig_window_ofFinset]; rfl

private lemma measurable_projSplit (y : ℝ) : Measurable (projSplit y) :=
  (measurable_window_of_measurableSet measurableSet_Iio).prodMk
    (measurable_window_of_measurableSet measurableSet_Ioi)

private lemma measurable_sampleAtLength_const :
    ∀ (I : List (ℝ × ℝ)) {t : ℝ → ℝ}, Measurable t →
      Measurable fun u ↦ sampleAtLength I (t u)
  | [], _, _ => by simp_rw [sampleAtLength_nil]; exact measurable_const
  | [p], _, ht => by
    simp_rw [sampleAtLength_singleton]
    exact measurable_const.add (measurable_const.min (measurable_const.max ht))
  | p :: q :: rest, _, ht => by
    simp_rw [sampleAtLength_cons_cons]
    exact Measurable.ite ((measurableSet_le ht measurable_const).inter (MeasurableSet.const _))
      (measurable_const.add (measurable_const.max ht))
      (measurable_sampleAtLength_const (q :: rest) (ht.sub measurable_const))

theorem measurable_nextPoint_getD (a b : ℝ) (S : Finset ℝ) :
    Measurable fun u : ℝ ↦ (nextPoint a b S u).getD 0 := by
  have heq : (fun u : ℝ ↦ (nextPoint a b S u).getD 0) = fun u ↦
      if 0 < totalLength (gapIntervals a b S) then
        sampleAtLength (gapIntervals a b S) (unitClamp u * totalLength (gapIntervals a b S))
      else (firstLeOpt (gapIntervals a b S)).getD 0 := by
    ext u
    rw [nextPoint_eq_on_gapIntervals]
    dsimp only
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite (MeasurableSet.const _)
    (measurable_sampleAtLength_const (gapIntervals a b S)
      (measurable_unitClamp.mul measurable_const))
    measurable_const

theorem nextPoint_eq_some_getD {a b : ℝ} {S : Finset ℝ}
    (hL : 0 < totalLength (gapIntervals a b S)) (u : ℝ) :
    nextPoint a b S u = some ((nextPoint a b S u).getD 0) := by
  cases h : nextPoint a b S u with
  | some y => rfl
  | none =>
    exfalso
    rw [nextPoint_eq_on_gapIntervals] at h
    simp [hL] at h

private lemma uniformMeasure_zero_one_eq_convex {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    uniformMeasure 0 1 =
      ENNReal.ofReal p • (uniformMeasure 0 1).map (fun v ↦ p * v) +
        ENNReal.ofReal (1 - p) • (uniformMeasure 0 1).map (fun v ↦ p + (1 - p) * v) := by
  have hp_eq : (fun v : ℝ ↦ p * v) = fun x ↦ 0 + (p - 0) * x := by ext x; ring
  rw [hp_eq, map_uniformMeasure_affine (a := (0 : ℝ)) (b := p) hp0,
    map_uniformMeasure_affine (a := p) (b := (1 : ℝ)) hp1]
  ext s hs
  simp only [add_apply, smul_apply, smul_eq_mul, uniformMeasure_eq_smul,
    Measure.restrict_apply hs, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1p_ne0 : ENNReal.ofReal (1 - p) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have h1p_neTop : ENNReal.ofReal (1 - p) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← mul_assoc, ENNReal.mul_inv_cancel hp_ne0 hp_neTop, one_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel h1p_ne0 h1p_neTop, one_mul]
  have hsplit : s ∩ Set.Ioc 0 1 = (s ∩ Set.Ioc 0 p) ∪ (s ∩ Set.Ioc p 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_union]
    exact ⟨fun ⟨hxs, hx0, hx1⟩ ↦ (le_or_gt x p).imp (fun h ↦ ⟨hxs, hx0, h⟩)
        (fun h ↦ ⟨hxs, h, hx1⟩),
      fun h ↦ h.elim (fun ⟨hxs, hx0, hxp⟩ ↦ ⟨hxs, hx0, hxp.trans hp1.le⟩)
        (fun ⟨hxs, hpx, hx1⟩ ↦ ⟨hxs, hp0.trans hpx, hx1⟩)⟩
  have hdisj : Disjoint (s ∩ Set.Ioc 0 p) (s ∩ Set.Ioc p 1) :=
    Set.disjoint_left.mpr fun x ⟨_, _, hxp⟩ ⟨_, hpx, _⟩ ↦ not_lt_of_ge hxp hpx
  rw [hsplit, measure_union hdisj (hs.inter measurableSet_Ioc)]

theorem ae_Ioc_zero_one_uniformMeasure :
    ∀ᵐ v ∂(uniformMeasure 0 1), v ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_iff, uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioc]
  have h0 : {a : ℝ | a ∉ Set.Ioc (0 : ℝ) 1} ∩ Set.Ioc 0 1 = ∅ := by ext x; simp
  rw [h0, measure_empty, mul_zero]

private lemma splitCfg_insert_union {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {T_L T_R : Finset ℝ} (hTL : IsValidCarSet a y T_L) (hTR : IsValidCarSet (y + 1) b T_R) :
    splitCfg y (insert y (T_L ∪ T_R)) = (PointConfig.ofFinset T_L, PointConfig.ofFinset T_R) := by
  have hL_lt : ∀ x ∈ T_L, x < y := fun x hx ↦ by
    linarith [((isValidCarSet_def _ _ _).mp hTL).1 hx |>.2]
  have hR_gt : ∀ z ∈ T_R, y < z := fun z hz ↦ by
    linarith [((isValidCarSet_def _ _ _).mp hTR).1 hz |>.1]
  have hL : (insert y (T_L ∪ T_R)).filter (· < y) = T_L := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    refine ⟨?_, fun hxL ↦ ⟨Or.inr (Or.inl hxL), hL_lt x hxL⟩⟩
    rintro ⟨rfl | hxL | hxR, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact hxL
    · exact absurd (lt_trans (hR_gt x hxR) hlt) (lt_irrefl _)
  have hR : (insert y (T_L ∪ T_R)).filter (y < ·) = T_R := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    refine ⟨?_, fun hzR ↦ ⟨Or.inr (Or.inr hzR), hR_gt z hzR⟩⟩
    rintro ⟨rfl | hzL | hzR, hgt⟩
    · exact absurd hgt (lt_irrefl _)
    · exact absurd (lt_trans hgt (hL_lt z hzL)) (lt_irrefl _)
    · exact hzR
  simp only [splitCfg, hL, hR]

theorem floor_add_floor_add_one_le {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    Nat.floor (y - a) + Nat.floor (b - (y + 1)) + 1 ≤ Nat.floor (b - a) :=
  Nat.le_floor <| by
    push_cast
    linarith [Nat.floor_le (by linarith [hy.1] : 0 ≤ y - a),
      Nat.floor_le (by linarith [hy.2] : 0 ≤ b - (y + 1))]

theorem measurable_splitRun {a b y : ℝ} (fuel : ℕ) {S : Finset ℝ} (hS : IsValidCarSet a b S) :
    Measurable fun ω : ℕ → ℝ ↦ splitCfg y (renyiRun a b fuel S ω) := by
  have heq : (fun ω : ℕ → ℝ ↦ splitCfg y (renyiRun a b fuel S ω)) =
      projSplit y ∘ fun ω ↦ PointConfig.ofFinset (renyiRun a b fuel S ω) := by
    ext ω : 1; exact (projSplit_ofFinset y _).symm
  rw [heq]
  exact (measurable_projSplit y).comp (measurable_renyiRun_pointConfig_fixed a b fuel hS)

private lemma map_apply_eq_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {E : Set β} (hE : MeasurableSet E) :
    (μ.map f) E = ∫⁻ a, E.indicator 1 (f a) ∂μ := by
  rw [Measure.map_apply hf hE, ← lintegral_indicator_one (hE.preimage hf)]
  rfl

private lemma map_apply_prod_mk_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {f : α → γ} (hf : Measurable f) (x : β)
    {E : Set (β × γ)} (hE : MeasurableSet E) :
    (μ.map f) (Prod.mk x ⁻¹' E) = ∫⁻ a, E.indicator 1 (x, f a) ∂μ := by
  rw [Measure.map_apply hf (measurable_prodMk_left hE),
    ← lintegral_indicator_one ((measurable_prodMk_left hE).preimage hf)]
  rfl

private lemma map_apply_prod_mk_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {f : α → β} (hf : Measurable f) (y : γ)
    {E : Set (β × γ)} (hE : MeasurableSet E) :
    (μ.map f) ((fun x ↦ (x, y)) ⁻¹' E) = ∫⁻ a, E.indicator 1 (f a, y) ∂μ := by
  rw [Measure.map_apply hf (measurable_prodMk_right hE),
    ← lintegral_indicator_one ((measurable_prodMk_right hE).preimage hf)]
  rfl

private lemma measurable_splitRun_insert {a b y : ℝ} (fuel : ℕ) {S : Finset ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) (hins : ∀ u, IsValidCarSet a b (insert (g u) S)) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦
      splitCfg y (renyiRun a b fuel (insert (g p.1) S) p.2) := by
  have heq : (fun p : ℝ × (ℕ → ℝ) ↦ splitCfg y (renyiRun a b fuel (insert (g p.1) S) p.2)) =
      projSplit y ∘ fun p ↦ PointConfig.ofFinset (renyiRun a b fuel (insert (g p.1) S) p.2) := by
    ext p : 1; exact (projSplit_ofFinset y _).symm
  rw [heq]
  exact (measurable_projSplit y).comp (measurable_renyiRun_pointConfig_insert a b fuel hg hins)

theorem map_renyiRun_split_pair {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    ∀ (fuel : ℕ) {S_L S_R : Finset ℝ},
      IsValidCarSet a y S_L → IsValidCarSet (y + 1) b S_R →
      Nat.floor (b - a) + 1 ≤ (insert y (S_L ∪ S_R)).card + fuel →
      renyiSampleMeasure.map
          (fun ω ↦ splitCfg y (renyiRun a b fuel (insert y (S_L ∪ S_R)) ω)) =
        (renyiSampleMeasure.map (fun ω ↦ PointConfig.ofFinset (renyiRun a y fuel S_L ω))).prod
          (renyiSampleMeasure.map
            (fun ω ↦ PointConfig.ofFinset (renyiRun (y + 1) b fuel S_R ω)))
  | 0, S_L, S_R, hSL, hSR, hfuel => by
    exfalso; have := card_le_floor_of_isValidCarSet (isValidCarSet_split hy hSL hSR); omega
  | fuel + 1, S_L, S_R, hSL, hSR, hfuel => by
    let S := insert y (S_L ∪ S_R)
    have hS : IsValidCarSet a b S := isValidCarSet_split hy hSL hSR
    have hcard_S : (insert y (S_L ∪ S_R)).card = 1 + S_L.card + S_R.card :=
      card_insert_union_split hSL hSR
    have hfl := floor_add_floor_add_one_le hy
    have hcardL := card_le_floor_of_isValidCarSet hSL
    have hcardR := card_le_floor_of_isValidCarSet hSR
    have hfuelL : Nat.floor (y - a) + 1 ≤ S_L.card + (fuel + 1) := by omega
    have hfuelR : Nat.floor (b - (y + 1)) + 1 ≤ S_R.card + (fuel + 1) := by omega
    let L_L := totalLength (gapIntervals a y S_L)
    let L_R := totalLength (gapIntervals (y + 1) b S_R)
    rcases eq_or_lt_of_le (totalLength_nonneg (gapIntervals a y S_L)) with hLL0 | hLL_pos <;>
        rcases eq_or_lt_of_le (totalLength_nonneg (gapIntervals (y + 1) b S_R)) with
          hLR0 | hLR_pos
    · have hLL0' : L_L = 0 := hLL0.symm; have hLR0' : L_R = 0 := hLR0.symm
      have hLS0 : totalLength (gapIntervals a b S) = 0 := by
        rw [gapIntervals_split hy hSL hSR, totalLength_append]
        change L_L + L_R = 0; simp [hLL0', hLR0']
      let T_L := renyiRun a y (fuel + 1) S_L (fun _ ↦ 0)
      let T_R := renyiRun (y + 1) b (fuel + 1) S_R (fun _ ↦ 0)
      have hT_L_set : (T_L : Set ℝ) = (S_L : Set ℝ) ∪ availableLocus a y S_L :=
        renyiRun_of_zero_totalLength (fuel + 1) (fun _ ↦ 0) hSL hLL0' hfuelL
      have hT_R_set : (T_R : Set ℝ) = (S_R : Set ℝ) ∪ availableLocus (y + 1) b S_R :=
        renyiRun_of_zero_totalLength (fuel + 1) (fun _ ↦ 0) hSR hLR0' hfuelR
      have hT_L_eq : ∀ ω, renyiRun a y (fuel + 1) S_L ω = T_L := fun ω ↦
        Finset.coe_injective ((renyiRun_of_zero_totalLength (fuel + 1) ω hSL hLL0' hfuelL).trans
          hT_L_set.symm)
      have hT_R_eq : ∀ ω, renyiRun (y + 1) b (fuel + 1) S_R ω = T_R := fun ω ↦
        Finset.coe_injective ((renyiRun_of_zero_totalLength (fuel + 1) ω hSR hLR0' hfuelR).trans
          hT_R_set.symm)
      have hS_const : ∀ ω, renyiRun a b (fuel + 1) S ω = insert y (T_L ∪ T_R) := fun ω ↦
        Finset.coe_injective <| by
          have hrun := renyiRun_of_zero_totalLength (fuel + 1) ω hS hLS0 hfuel
          rw [availableLocus_split hy hSL hSR] at hrun
          simp only [Finset.coe_insert, Finset.coe_union, hT_L_set, hT_R_set, S] at hrun ⊢
          rw [hrun]
          ext z; simp only [Set.mem_insert_iff, Set.mem_union, Finset.mem_coe]; tauto
      have hsplit_const : (fun ω : ℕ → ℝ ↦ splitCfg y (renyiRun a b (fuel + 1) S ω)) =
          fun _ ↦ (PointConfig.ofFinset T_L, PointConfig.ofFinset T_R) := by
        ext ω : 1
        rw [hS_const ω, splitCfg_insert_union hy (isValidCarSet_renyiRun _ _ hSL)
          (isValidCarSet_renyiRun _ _ hSR)]
      have hL_const : (fun ω : ℕ → ℝ ↦ PointConfig.ofFinset (renyiRun a y (fuel + 1) S_L ω)) =
          fun _ ↦ PointConfig.ofFinset T_L := by ext ω : 1; rw [hT_L_eq ω]
      have hR_const : (fun ω : ℕ → ℝ ↦ PointConfig.ofFinset (renyiRun (y + 1) b (fuel + 1) S_R ω)) =
          fun _ ↦ PointConfig.ofFinset T_R := by ext ω : 1; rw [hT_R_eq ω]
      rw [hsplit_const, hL_const, hR_const, Measure.map_const, Measure.map_const, Measure.map_const,
        measure_univ, one_smul, one_smul, one_smul, Measure.dirac_prod_dirac]
    · have hLL0' : L_L = 0 := hLL0.symm
      let gR : ℝ → ℝ := fun u ↦ (nextPoint (y + 1) b S_R u).getD 0
      have hgR_meas : Measurable gR := measurable_nextPoint_getD (y + 1) b S_R
      have hgR_some : ∀ u, nextPoint (y + 1) b S_R u = some (gR u) := nextPoint_eq_some_getD hLR_pos
      have hgR_nmem : ∀ u, gR u ∉ S_R := fun u hmem ↦ by
        rcases disjoint_carInterval_iff.mp
          ((mem_availableLocus.mp (nextPoint_mem_availableLocus hSR (hgR_some u))).2 _ hmem) with
          h1 | h2 <;> linarith
      have hgR_valid : ∀ u, IsValidCarSet (y + 1) b (insert (gR u) S_R) := fun u ↦
        isValidCarSet_insert hSR (nextPoint_mem_availableLocus hSR (hgR_some u))
      have hcardR_ins : ∀ u, (insert (gR u) S_R).card = S_R.card + 1 := fun u ↦
        Finset.card_insert_of_notMem (hgR_nmem u)
      have hfuelL_tail : Nat.floor (y - a) + 1 ≤ S_L.card + fuel := by
        have hle := card_le_floor_of_isValidCarSet (hgR_valid 0); rw [hcardR_ins 0] at hle; omega
      let T_L := renyiRun a y (fuel + 1) S_L (fun _ ↦ 0)
      have hT_L_set : (T_L : Set ℝ) = (S_L : Set ℝ) ∪ availableLocus a y S_L :=
        renyiRun_of_zero_totalLength (fuel + 1) (fun _ ↦ 0) hSL hLL0' hfuelL
      have hT_L_eq : ∀ ω, renyiRun a y (fuel + 1) S_L ω = T_L := fun ω ↦
        Finset.coe_injective ((renyiRun_of_zero_totalLength (fuel + 1) ω hSL hLL0' hfuelL).trans
          hT_L_set.symm)
      have hT_L_fuel : ∀ ω, renyiRun a y fuel S_L ω = T_L := fun ω ↦
        (renyiRun_fuel_indep fuel (fuel + 1) ω hSL hfuelL_tail hfuelL).trans (hT_L_eq ω)
      have hL_const : (fun ω : ℕ → ℝ ↦ PointConfig.ofFinset (renyiRun a y (fuel + 1) S_L ω)) =
          fun _ ↦ PointConfig.ofFinset T_L := by ext ω : 1; rw [hT_L_eq ω]
      rw [hL_const, Measure.map_const, measure_univ, one_smul]
      ext E hE
      have hm_lhs := measurable_splitRun (y := y) (fuel + 1) hS
      have hm_R := measurable_renyiRun_pointConfig_fixed (y + 1) b (fuel + 1) hSR
      rw [map_apply_eq_lintegral hm_lhs hE, Measure.prod_apply hE, lintegral_dirac,
        map_apply_prod_mk_left hm_R (PointConfig.ofFinset T_L) hE]
      have hm_F : Measurable fun p : ℝ × (ℕ → ℝ) ↦
          E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gR p.1) S) p.2)) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
          (measurable_splitRun_insert (a := a) (b := b) (y := y) fuel hgR_meas fun u ↦ by
            rw [show insert (gR u) S = insert y (S_L ∪ insert (gR u) S_R) by
              ext z; simp [S]; tauto]
            exact isValidCarSet_split hy hSL (hgR_valid u))
      have hae_step : ∀ᵐ ω ∂renyiSampleMeasure, renyiRoot ω ∈ Set.Ioc (0 : ℝ) 1 :=
        ae_of_ae_map measurable_renyiRoot.aemeasurable
          (hasLaw_renyiRoot.map_eq ▸ ae_Ioc_zero_one_uniformMeasure)
      have hstep_lhs : (∫⁻ ω, E.indicator 1 (splitCfg y (renyiRun a b (fuel + 1) S ω))
            ∂renyiSampleMeasure) =
          ∫⁻ u, (∫⁻ ω', E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gR u) S) ω'))
            ∂renyiSampleMeasure) ∂uniformMeasure 0 1 := by
        rw [← lintegral_prod _ hm_F.aemeasurable, ← map_renyiRoot_tail,
          lintegral_map hm_F (measurable_renyiRoot.prodMk measurable_renyiTail)]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_step] with ω hω
        have hnext : nextPoint a b S (renyiRoot ω) = some (gR (renyiRoot ω)) := by
          rw [renyiRoot_def]; change nextPoint a b (insert y (S_L ∪ S_R)) (ω 0) = _
          rw [← renyiRoot_def ω, nextPoint_split_right_of_zero hy hSL hSR hLL0' hLR_pos hω,
            hgR_some]
        rw [renyiRun_succ, ← renyiRoot_def ω, hnext]
      have hih_congr : ∀ u : ℝ,
          (∫⁻ ω', E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gR u) S) ω'))
              ∂renyiSampleMeasure) =
            ∫⁻ ω', E.indicator 1 (PointConfig.ofFinset T_L,
              PointConfig.ofFinset (renyiRun (y + 1) b fuel (insert (gR u) S_R) ω'))
              ∂renyiSampleMeasure := fun u ↦ by
        have hins_eq : insert (gR u) S = insert y (S_L ∪ insert (gR u) S_R) := by
          ext z; simp [S]; tauto
        have ih := map_renyiRun_split_pair hy fuel hSL (hgR_valid u) (by
          rw [card_insert_union_split hSL (hgR_valid u), hcardR_ins u]; omega)
        have hm_split :=
          measurable_splitRun (y := y) fuel (isValidCarSet_split hy hSL (hgR_valid u))
        have hL_f : renyiSampleMeasure.map
              (fun ω' ↦ PointConfig.ofFinset (renyiRun a y fuel S_L ω')) =
            Measure.dirac (PointConfig.ofFinset T_L) := by
          have : (fun ω' : ℕ → ℝ ↦ PointConfig.ofFinset (renyiRun a y fuel S_L ω')) =
              fun _ ↦ PointConfig.ofFinset T_L := by ext ω'; rw [hT_L_fuel ω']
          rw [this, Measure.map_const, measure_univ, one_smul]
        simp_rw [hins_eq]
        rw [← map_apply_eq_lintegral hm_split hE, ih, Measure.prod_apply hE, hL_f, lintegral_dirac,
          map_apply_prod_mk_left
            (measurable_renyiRun_pointConfig_fixed (y + 1) b fuel (hgR_valid u)) _ hE]
      rw [hstep_lhs]; simp_rw [hih_congr]
      have hm_FR : Measurable fun p : ℝ × (ℕ → ℝ) ↦
          E.indicator 1 (PointConfig.ofFinset T_L,
            PointConfig.ofFinset (renyiRun (y + 1) b fuel (insert (gR p.1) S_R) p.2)) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
          ((measurable_const (a := PointConfig.ofFinset T_L)).prodMk
            (measurable_renyiRun_pointConfig_insert (y + 1) b fuel hgR_meas hgR_valid))
      rw [← lintegral_prod _ hm_FR.aemeasurable, ← map_renyiRoot_tail,
        lintegral_map hm_FR (measurable_renyiRoot.prodMk measurable_renyiTail)]
      refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [renyiRun_succ, ← renyiRoot_def ω, hgR_some]
    · have hLR0' : L_R = 0 := hLR0.symm
      let gL : ℝ → ℝ := fun u ↦ (nextPoint a y S_L u).getD 0
      have hgL_meas : Measurable gL := measurable_nextPoint_getD a y S_L
      have hgL_some : ∀ u, nextPoint a y S_L u = some (gL u) := nextPoint_eq_some_getD hLL_pos
      have hgL_nmem : ∀ u, gL u ∉ S_L := fun u hmem ↦ by
        rcases disjoint_carInterval_iff.mp
          ((mem_availableLocus.mp (nextPoint_mem_availableLocus hSL (hgL_some u))).2 _ hmem) with
          h1 | h2 <;> linarith
      have hgL_valid : ∀ u, IsValidCarSet a y (insert (gL u) S_L) := fun u ↦
        isValidCarSet_insert hSL (nextPoint_mem_availableLocus hSL (hgL_some u))
      have hcardL_ins : ∀ u, (insert (gL u) S_L).card = S_L.card + 1 := fun u ↦
        Finset.card_insert_of_notMem (hgL_nmem u)
      have hfuelR_tail : Nat.floor (b - (y + 1)) + 1 ≤ S_R.card + fuel := by
        have hle := card_le_floor_of_isValidCarSet (hgL_valid 0); rw [hcardL_ins 0] at hle; omega
      let T_R := renyiRun (y + 1) b (fuel + 1) S_R (fun _ ↦ 0)
      have hT_R_set : (T_R : Set ℝ) = (S_R : Set ℝ) ∪ availableLocus (y + 1) b S_R :=
        renyiRun_of_zero_totalLength (fuel + 1) (fun _ ↦ 0) hSR hLR0' hfuelR
      have hT_R_eq : ∀ ω, renyiRun (y + 1) b (fuel + 1) S_R ω = T_R := fun ω ↦
        Finset.coe_injective ((renyiRun_of_zero_totalLength (fuel + 1) ω hSR hLR0' hfuelR).trans
          hT_R_set.symm)
      have hT_R_fuel : ∀ ω, renyiRun (y + 1) b fuel S_R ω = T_R := fun ω ↦
        (renyiRun_fuel_indep fuel (fuel + 1) ω hSR hfuelR_tail hfuelR).trans (hT_R_eq ω)
      have hR_const : (fun ω : ℕ → ℝ ↦ PointConfig.ofFinset (renyiRun (y + 1) b (fuel + 1) S_R ω)) =
          fun _ ↦ PointConfig.ofFinset T_R := by ext ω : 1; rw [hT_R_eq ω]
      rw [hR_const, Measure.map_const, measure_univ, one_smul]
      ext E hE
      have hm_lhs := measurable_splitRun (y := y) (fuel + 1) hS
      have hm_L := measurable_renyiRun_pointConfig_fixed a y (fuel + 1) hSL
      rw [map_apply_eq_lintegral hm_lhs hE, Measure.prod_apply_symm hE, lintegral_dirac,
        map_apply_prod_mk_right hm_L (PointConfig.ofFinset T_R) hE]
      have hm_F : Measurable fun p : ℝ × (ℕ → ℝ) ↦
          E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gL p.1) S) p.2)) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
          (measurable_splitRun_insert (a := a) (b := b) (y := y) fuel hgL_meas fun u ↦ by
            rw [show insert (gL u) S = insert y (insert (gL u) S_L ∪ S_R) by
              ext z; simp [S]; tauto]
            exact isValidCarSet_split hy (hgL_valid u) hSR)
      have hstep_lhs : (∫⁻ ω, E.indicator 1 (splitCfg y (renyiRun a b (fuel + 1) S ω))
            ∂renyiSampleMeasure) =
          ∫⁻ u, (∫⁻ ω', E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gL u) S) ω'))
            ∂renyiSampleMeasure) ∂uniformMeasure 0 1 := by
        rw [← lintegral_prod _ hm_F.aemeasurable, ← map_renyiRoot_tail,
          lintegral_map hm_F (measurable_renyiRoot.prodMk measurable_renyiTail)]
        refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
        have hnext : nextPoint a b S (renyiRoot ω) = some (gL (renyiRoot ω)) := by
          rw [renyiRoot_def]; change nextPoint a b (insert y (S_L ∪ S_R)) (ω 0) = _
          rw [nextPoint_split_left_of_zero hy hSL hSR hLL_pos hLR0' (ω 0), hgL_some]
        dsimp only
        rw [renyiRun_succ, ← renyiRoot_def ω, hnext]
      have hih_congr : ∀ u : ℝ,
          (∫⁻ ω', E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gL u) S) ω'))
              ∂renyiSampleMeasure) =
            ∫⁻ ω', E.indicator 1
              (PointConfig.ofFinset (renyiRun a y fuel (insert (gL u) S_L) ω'),
                PointConfig.ofFinset T_R)
              ∂renyiSampleMeasure := fun u ↦ by
        have hins_eq : insert (gL u) S = insert y (insert (gL u) S_L ∪ S_R) := by
          ext z; simp [S]; tauto
        have ih := map_renyiRun_split_pair hy fuel (hgL_valid u) hSR (by
          rw [card_insert_union_split (hgL_valid u) hSR, hcardL_ins u]; omega)
        have hm_split :=
          measurable_splitRun (y := y) fuel (isValidCarSet_split hy (hgL_valid u) hSR)
        have hR_f : renyiSampleMeasure.map
              (fun ω' ↦ PointConfig.ofFinset (renyiRun (y + 1) b fuel S_R ω')) =
            Measure.dirac (PointConfig.ofFinset T_R) := by
          have : (fun ω' : ℕ → ℝ ↦ PointConfig.ofFinset (renyiRun (y + 1) b fuel S_R ω')) =
              fun _ ↦ PointConfig.ofFinset T_R := by ext ω'; rw [hT_R_fuel ω']
          rw [this, Measure.map_const, measure_univ, one_smul]
        simp_rw [hins_eq]
        rw [← map_apply_eq_lintegral hm_split hE, ih, Measure.prod_apply_symm hE, hR_f,
          lintegral_dirac, map_apply_prod_mk_right
            (measurable_renyiRun_pointConfig_fixed a y fuel (hgL_valid u)) _ hE]
      rw [hstep_lhs]; simp_rw [hih_congr]
      have hm_FL : Measurable fun p : ℝ × (ℕ → ℝ) ↦
          E.indicator 1 (PointConfig.ofFinset (renyiRun a y fuel (insert (gL p.1) S_L) p.2),
            PointConfig.ofFinset T_R) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
          ((measurable_renyiRun_pointConfig_insert a y fuel hgL_meas hgL_valid).prodMk
            (measurable_const (a := PointConfig.ofFinset T_R)))
      rw [← lintegral_prod _ hm_FL.aemeasurable, ← map_renyiRoot_tail,
        lintegral_map hm_FL (measurable_renyiRoot.prodMk measurable_renyiTail)]
      refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [renyiRun_succ, ← renyiRoot_def ω, hgL_some]
    · let L := L_L + L_R
      let p := L_L / L
      have hL_pos : 0 < L := add_pos hLL_pos hLR_pos
      have hp0 : 0 < p := div_pos hLL_pos hL_pos
      have hp1 : p < 1 := (div_lt_one hL_pos).mpr (lt_add_of_pos_right _ hLR_pos)
      let gL : ℝ → ℝ := fun u ↦ (nextPoint a y S_L u).getD 0
      let gR : ℝ → ℝ := fun u ↦ (nextPoint (y + 1) b S_R u).getD 0
      have hgL_meas : Measurable gL := measurable_nextPoint_getD a y S_L
      have hgR_meas : Measurable gR := measurable_nextPoint_getD (y + 1) b S_R
      have hgL_some : ∀ u, nextPoint a y S_L u = some (gL u) := nextPoint_eq_some_getD hLL_pos
      have hgR_some : ∀ u, nextPoint (y + 1) b S_R u = some (gR u) := nextPoint_eq_some_getD hLR_pos
      have hgL_nmem : ∀ u, gL u ∉ S_L := fun u hmem ↦ by
        rcases disjoint_carInterval_iff.mp
          ((mem_availableLocus.mp (nextPoint_mem_availableLocus hSL (hgL_some u))).2 _ hmem) with
          h1 | h2 <;> linarith
      have hgR_nmem : ∀ u, gR u ∉ S_R := fun u hmem ↦ by
        rcases disjoint_carInterval_iff.mp
          ((mem_availableLocus.mp (nextPoint_mem_availableLocus hSR (hgR_some u))).2 _ hmem) with
          h1 | h2 <;> linarith
      have hgL_valid : ∀ u, IsValidCarSet a y (insert (gL u) S_L) := fun u ↦
        isValidCarSet_insert hSL (nextPoint_mem_availableLocus hSL (hgL_some u))
      have hgR_valid : ∀ u, IsValidCarSet (y + 1) b (insert (gR u) S_R) := fun u ↦
        isValidCarSet_insert hSR (nextPoint_mem_availableLocus hSR (hgR_some u))
      have hcardL_ins : ∀ u, (insert (gL u) S_L).card = S_L.card + 1 := fun u ↦
        Finset.card_insert_of_notMem (hgL_nmem u)
      have hcardR_ins : ∀ u, (insert (gR u) S_R).card = S_R.card + 1 := fun u ↦
        Finset.card_insert_of_notMem (hgR_nmem u)
      have hfuelL_tail : Nat.floor (y - a) + 1 ≤ S_L.card + fuel := by
        have hle := card_le_floor_of_isValidCarSet (hgR_valid 0); rw [hcardR_ins 0] at hle; omega
      have hfuelR_tail : Nat.floor (b - (y + 1)) + 1 ≤ S_R.card + fuel := by
        have hle := card_le_floor_of_isValidCarSet (hgL_valid 0); rw [hcardL_ins 0] at hle; omega
      let μ_L := renyiSampleMeasure.map
        (fun ω ↦ PointConfig.ofFinset (renyiRun a y (fuel + 1) S_L ω))
      let μ_R := renyiSampleMeasure.map
        (fun ω ↦ PointConfig.ofFinset (renyiRun (y + 1) b (fuel + 1) S_R ω))
      have hm_L := measurable_renyiRun_pointConfig_fixed a y (fuel + 1) hSL
      have hm_R := measurable_renyiRun_pointConfig_fixed (y + 1) b (fuel + 1) hSR
      have hμL_fuel :
          renyiSampleMeasure.map
              (fun ω ↦ PointConfig.ofFinset (renyiRun a y fuel S_L ω)) = μ_L := by
        congr 1; ext ω : 1; rw [renyiRun_fuel_indep fuel (fuel + 1) ω hSL hfuelL_tail hfuelL]
      have hμR_fuel :
          renyiSampleMeasure.map
              (fun ω ↦ PointConfig.ofFinset (renyiRun (y + 1) b fuel S_R ω)) = μ_R := by
        congr 1; ext ω : 1; rw [renyiRun_fuel_indep fuel (fuel + 1) ω hSR hfuelR_tail hfuelR]
      ext E hE
      have hm_lhs := measurable_splitRun (y := y) (fuel + 1) hS
      rw [map_apply_eq_lintegral hm_lhs hE]
      let gS : ℝ → ℝ := fun u ↦ (nextPoint a b S u).getD 0
      have hgS_meas : Measurable gS := measurable_nextPoint_getD a b S
      have hLS_pos : 0 < totalLength (gapIntervals a b S) := by
        rw [gapIntervals_split hy hSL hSR, totalLength_append]; exact hL_pos
      have hgS_some : ∀ u, nextPoint a b S u = some (gS u) := nextPoint_eq_some_getD hLS_pos
      have hgS_valid : ∀ u, IsValidCarSet a b (insert (gS u) S) := fun u ↦
        isValidCarSet_insert hS (nextPoint_mem_availableLocus hS (hgS_some u))
      have hm_step : Measurable fun q : ℝ × (ℕ → ℝ) ↦
          E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gS q.1) S) q.2)) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
          (measurable_splitRun_insert (a := a) (b := b) (y := y) fuel hgS_meas hgS_valid)
      have hmap_lhs :
          (∫⁻ ω, E.indicator 1 (splitCfg y (renyiRun a b (fuel + 1) S ω)) ∂renyiSampleMeasure) =
            ∫⁻ u, (∫⁻ ω', E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gS u) S) ω'))
              ∂renyiSampleMeasure) ∂uniformMeasure 0 1 := by
        rw [← lintegral_prod _ hm_step.aemeasurable, ← map_renyiRoot_tail,
          lintegral_map hm_step (measurable_renyiRoot.prodMk measurable_renyiTail)]
        refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [renyiRun_succ, ← renyiRoot_def ω, hgS_some]
      rw [hmap_lhs]
      let Φ_u : ℝ → ℝ≥0∞ := fun u ↦
        ∫⁻ ω', E.indicator 1 (splitCfg y (renyiRun a b fuel (insert (gS u) S) ω'))
          ∂renyiSampleMeasure
      have hΦ_meas : Measurable Φ_u := hm_step.lintegral_prod_right'
      change (∫⁻ u, Φ_u u ∂uniformMeasure 0 1) = (μ_L.prod μ_R) E
      rw [uniformMeasure_zero_one_eq_convex hp0 hp1, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure,
        lintegral_map hΦ_meas (show Measurable fun v : ℝ ↦ p * v by fun_prop),
        lintegral_map hΦ_meas (show Measurable fun v : ℝ ↦ p + (1 - p) * v by fun_prop)]
      have hleft_branch : (∫⁻ v, Φ_u (p * v) ∂uniformMeasure 0 1) = (μ_L.prod μ_R) E := by
        have hcongr_v : ∀ᵐ v ∂uniformMeasure 0 1,
            Φ_u (p * v) = ∫⁻ ξ₂, (∫⁻ ω', E.indicator 1
                (PointConfig.ofFinset (renyiRun a y fuel (insert (gL v) S_L) ω'), ξ₂)
              ∂renyiSampleMeasure) ∂μ_R := by
          filter_upwards [ae_Ioc_zero_one_uniformMeasure] with v hv
          have hgS_eq : gS (p * v) = gL v := by
            have := nextPoint_split_left_scaled hy hSL hSR hLL_pos hLR_pos hv
            dsimp only at this; rw [hgS_some, hgL_some] at this; exact Option.some.inj this
          dsimp only [Φ_u]
          have hins_eq : insert (gS (p * v)) S = insert y (insert (gL v) S_L ∪ S_R) := by
            rw [hgS_eq]; ext z; simp [S]; tauto
          have ih := map_renyiRun_split_pair hy fuel (hgL_valid v) hSR (by
            rw [card_insert_union_split (hgL_valid v) hSR, hcardL_ins v]; omega)
          have hm_split :=
            measurable_splitRun (y := y) fuel (isValidCarSet_split hy (hgL_valid v) hSR)
          simp_rw [hins_eq]
          rw [← map_apply_eq_lintegral hm_split hE, ih, hμR_fuel, Measure.prod_apply_symm hE]
          refine lintegral_congr_ae (.of_forall fun ξ₂ ↦ ?_)
          exact map_apply_prod_mk_right
            (measurable_renyiRun_pointConfig_fixed a y fuel (hgL_valid v)) ξ₂ hE
        rw [lintegral_congr_ae hcongr_v]
        let FL : ℝ × (ℕ → ℝ) → PointConfig ℝ :=
          fun q ↦ PointConfig.ofFinset (renyiRun a y fuel (insert (gL q.1) S_L) q.2)
        have hFL_meas : Measurable FL :=
          measurable_renyiRun_pointConfig_insert a y fuel hgL_meas hgL_valid
        let G_L : (ℝ × PointConfig ℝ) × (ℕ → ℝ) → ℝ≥0∞ :=
          fun q ↦ E.indicator 1 (FL (q.1.1, q.2), q.1.2)
        have hG_L_meas : Measurable G_L :=
          ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
            ((hFL_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
              (measurable_snd.comp measurable_fst))
        have hG_L_prod : Measurable (Function.uncurry fun (v : ℝ) (ξ₂ : PointConfig ℝ) ↦
            ∫⁻ ω', G_L ((v, ξ₂), ω') ∂renyiSampleMeasure) := hG_L_meas.lintegral_prod_right'
        change (∫⁻ v, ∫⁻ ξ₂, (∫⁻ ω', G_L ((v, ξ₂), ω') ∂renyiSampleMeasure) ∂μ_R
            ∂uniformMeasure 0 1) = (μ_L.prod μ_R) E
        rw [lintegral_lintegral_swap hG_L_prod.aemeasurable, Measure.prod_apply_symm hE]
        refine lintegral_congr_ae (.of_forall fun ξ₂ ↦ ?_)
        have hm_Lv : Measurable fun q : ℝ × (ℕ → ℝ) ↦ E.indicator 1 (FL q, ξ₂) :=
          ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
            (hFL_meas.prodMk measurable_const)
        change (∫⁻ v, ∫⁻ ω', E.indicator 1 (FL (v, ω'), ξ₂) ∂renyiSampleMeasure
            ∂uniformMeasure 0 1) = _
        rw [← lintegral_prod _ hm_Lv.aemeasurable, ← map_renyiRoot_tail,
          lintegral_map hm_Lv (measurable_renyiRoot.prodMk measurable_renyiTail)]
        have hcongr_L : (∫⁻ ω, E.indicator 1 (FL (renyiRoot ω, renyiTail ω), ξ₂)
              ∂renyiSampleMeasure) =
            ∫⁻ ω, E.indicator 1 (PointConfig.ofFinset (renyiRun a y (fuel + 1) S_L ω), ξ₂)
              ∂renyiSampleMeasure := by
          refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only [FL]; rw [renyiRun_succ, ← renyiRoot_def ω, hgL_some]
        rw [hcongr_L]; exact (map_apply_prod_mk_right hm_L ξ₂ hE).symm
      have hright_branch :
          (∫⁻ v, Φ_u (p + (1 - p) * v) ∂uniformMeasure 0 1) = (μ_L.prod μ_R) E := by
        have hcongr_v : ∀ᵐ v ∂uniformMeasure 0 1,
            Φ_u (p + (1 - p) * v) = ∫⁻ ξ₁, (∫⁻ ω', E.indicator 1
                (ξ₁, PointConfig.ofFinset (renyiRun (y + 1) b fuel (insert (gR v) S_R) ω'))
              ∂renyiSampleMeasure) ∂μ_L := by
          filter_upwards [ae_Ioc_zero_one_uniformMeasure] with v hv
          have hgS_eq : gS (p + (1 - p) * v) = gR v := by
            have := nextPoint_split_right_scaled hy hSL hSR hLL_pos hLR_pos hv
            dsimp only at this; rw [hgS_some, hgR_some] at this; exact Option.some.inj this
          dsimp only [Φ_u]
          have hins_eq : insert (gS (p + (1 - p) * v)) S = insert y (S_L ∪ insert (gR v) S_R) := by
            rw [hgS_eq]; ext z; simp [S]; tauto
          have ih := map_renyiRun_split_pair hy fuel hSL (hgR_valid v) (by
            rw [card_insert_union_split hSL (hgR_valid v), hcardR_ins v]; omega)
          have hm_split :=
            measurable_splitRun (y := y) fuel (isValidCarSet_split hy hSL (hgR_valid v))
          simp_rw [hins_eq]
          rw [← map_apply_eq_lintegral hm_split hE, ih, hμL_fuel, Measure.prod_apply hE]
          refine lintegral_congr_ae (.of_forall fun ξ₁ ↦ ?_)
          exact map_apply_prod_mk_left
            (measurable_renyiRun_pointConfig_fixed (y + 1) b fuel (hgR_valid v)) ξ₁ hE
        rw [lintegral_congr_ae hcongr_v]
        let FR : ℝ × (ℕ → ℝ) → PointConfig ℝ :=
          fun q ↦ PointConfig.ofFinset (renyiRun (y + 1) b fuel (insert (gR q.1) S_R) q.2)
        have hFR_meas : Measurable FR :=
          measurable_renyiRun_pointConfig_insert (y + 1) b fuel hgR_meas hgR_valid
        let G_R : (ℝ × PointConfig ℝ) × (ℕ → ℝ) → ℝ≥0∞ :=
          fun q ↦ E.indicator 1 (q.1.2, FR (q.1.1, q.2))
        have hG_R_meas : Measurable G_R :=
          ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
            ((measurable_snd.comp measurable_fst).prodMk
              (hFR_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        have hG_R_prod : Measurable (Function.uncurry fun (v : ℝ) (ξ₁ : PointConfig ℝ) ↦
            ∫⁻ ω', G_R ((v, ξ₁), ω') ∂renyiSampleMeasure) := hG_R_meas.lintegral_prod_right'
        change (∫⁻ v, ∫⁻ ξ₁, (∫⁻ ω', G_R ((v, ξ₁), ω') ∂renyiSampleMeasure) ∂μ_L
            ∂uniformMeasure 0 1) = (μ_L.prod μ_R) E
        rw [lintegral_lintegral_swap hG_R_prod.aemeasurable, Measure.prod_apply hE]
        refine lintegral_congr_ae (.of_forall fun ξ₁ ↦ ?_)
        have hm_Rv : Measurable fun q : ℝ × (ℕ → ℝ) ↦ E.indicator 1 (ξ₁, FR q) :=
          ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp
            (measurable_const.prodMk hFR_meas)
        change (∫⁻ v, ∫⁻ ω', E.indicator 1 (ξ₁, FR (v, ω')) ∂renyiSampleMeasure
            ∂uniformMeasure 0 1) = _
        rw [← lintegral_prod _ hm_Rv.aemeasurable, ← map_renyiRoot_tail,
          lintegral_map hm_Rv (measurable_renyiRoot.prodMk measurable_renyiTail)]
        have hcongr_R : (∫⁻ ω, E.indicator 1 (ξ₁, FR (renyiRoot ω, renyiTail ω))
              ∂renyiSampleMeasure) =
            ∫⁻ ω, E.indicator 1 (ξ₁, PointConfig.ofFinset (renyiRun (y + 1) b (fuel + 1) S_R ω))
              ∂renyiSampleMeasure := by
          refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only [FR]; rw [renyiRun_succ, ← renyiRoot_def ω, hgR_some]
        rw [hcongr_R]; exact (map_apply_prod_mk_left hm_R ξ₁ hE).symm
      rw [hleft_branch, hright_branch]
      simp only [smul_eq_mul, ← add_mul, ← ENNReal.ofReal_add hp0.le (by linarith : 0 ≤ 1 - p)]
      simp

end Papers.arxiv_2301_12115
