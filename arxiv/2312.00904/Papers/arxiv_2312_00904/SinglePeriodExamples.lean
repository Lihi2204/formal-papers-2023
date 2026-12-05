module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v1),
   https://arxiv.org/abs/2312.00904v1, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00904.SinglePeriodStructure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Examples and Counterexamples for Single-Period Discrete Kyle Games

Formalizes the three Section 3 examples and remarks of Kühn and Lorenz, *Insider trading in
discrete time Kyle games* (`arXiv:2312.00904v1`):

- `example_boundary_equilibrium`: a family of single-period games parameterized by positive `n`
  with arbitrarily large active insider orders `±2n` executing at the extreme values `±1`.
- `remark_boundary_dependence`: a single-period equilibrium where rational pricing reaches the
  bound at the upper noise boundary `z = 1` while staying strictly below it for `z < 1`.
- `example_S_not_monotone_exists` and `example_S_not_monotone_unique`: existence and uniqueness
  of a single-period equilibrium with a strictly decreasing rational price step `S(1) < S(0)`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2312_00904

open DiscreteKyleGame

section CommonHelpers

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.2 fun hn ↦ absurd h hn

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.2 fun hp ↦ absurd hp h

private lemma singlePeriod_isRationalPricing_iff {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) (ξ : BehaviourStrategySpace G) (S : PricingSpace G) :
    G.IsRationalPricing ξ S ↔
      S ∈ PricingSet G ∧
        ∀ (y : ℝ) (hy : y ∈ G.EY), 0 < singlePeriodMarginalProb G ξ y →
          singlePeriodPrice G S y = ∑ i : Fin G.N,
            (G.orderFlowJointProb ξ ⟨0, G.T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) /
              singlePeriodMarginalProb G ξ y) * G.v i := by
  rw [isSinglePeriodKyleGame_iff] at hsp
  rw [isRationalPricing_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy hm ↦ ?_, fun h t y hm ↦ ?_⟩
  · have hm' : 0 < G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) := by
      rwa [← singlePeriodMarginalProb_apply ξ hy]
    have hs := h ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) hm'
    rw [singlePeriodPrice_apply S hy, hs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condBeliefProb_def, singlePeriodMarginalProb_apply ξ hy]
  · have ht0 : t = ⟨0, G.T_pos⟩ := Fin.ext (Nat.lt_one_iff.1 (hsp.1 ▸ t.2))
    subst ht0
    let y₀ := (y ⟨0, zero_lt_one⟩).1
    have hy₀ : y₀ ∈ G.EY := (y ⟨0, zero_lt_one⟩).2
    have hy_eq : y = fun _ ↦ ⟨y₀, hy₀⟩ := funext fun s ↦ by
      rw [show s = ⟨0, zero_lt_one⟩ from Fin.ext (Nat.lt_one_iff.1 s.2)]
    rw [hy_eq] at hm ⊢
    have hm' : 0 < singlePeriodMarginalProb G ξ y₀ := by
      rwa [singlePeriodMarginalProb_apply ξ hy₀]
    have hs := h y₀ hy₀ hm'
    rw [← singlePeriodPrice_apply S hy₀, hs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condBeliefProb_def, singlePeriodMarginalProb_apply ξ hy₀]

private lemma split_mem_pair {a b x : ℝ} (hx : x ∈ ({a, b} : Finset ℝ)) : x = a ∨ x = b := by
  rcases Finset.mem_insert.1 hx with rfl | hx'
  · exact Or.inl rfl
  · rw [Finset.mem_singleton.1 hx']; exact Or.inr rfl

private lemma split_mem_triple {a b c x : ℝ} (hx : x ∈ ({a, b, c} : Finset ℝ)) :
    x = a ∨ x = b ∨ x = c := by
  rcases Finset.mem_insert.1 hx with rfl | hx'
  · exact Or.inl rfl
  · rcases Finset.mem_insert.1 hx' with rfl | hx''
    · exact Or.inr (Or.inl rfl)
    · rw [Finset.mem_singleton.1 hx'']; exact Or.inr (Or.inr rfl)

private lemma sum_triple_real {s : Finset ℝ} (h : s = {-1, 0, 1}) (f : ℝ → ℝ) :
    (∑ x ∈ s, f x) = f (-1) + f 0 + f 1 := by
  rw [h, Finset.sum_insert (by norm_num : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ)),
    Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]
  ring

private lemma sum_coe_triple_real {s : Finset ℝ} (h : s = {-1, 0, 1}) (f : ℝ → ℝ) :
    (∑ x : ↥s, f x.1) = f (-1) + f 0 + f 1 := by
  rw [Finset.sum_coe_sort s f, sum_triple_real h f]

private lemma singlePeriod_jointProb_dirac {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} {i : Fin G.N}
    {x₀ : ↥G.EX} (hdir : ξ (nodeOfState G i) = diracSimplex x₀)
    {y : ℝ} (hy : y ∈ G.EY) :
    G.orderFlowJointProb ξ ⟨0, G.T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) =
      G.nu i * ∑ z : ↥G.EZ with x₀.1 + z.1 = y, G.zeta z := by
  rw [singlePeriod_jointProb_eq hsp ξ i hy, Finset.sum_eq_single x₀]
  · simp only [hdir, diracSimplex_apply, ↓reduceIte, one_mul]
  · intro x _ hx; exact Finset.sum_eq_zero fun z _ ↦ by simp [hdir, hx]
  · intro hm; exact absurd (Finset.mem_univ x₀) hm

end CommonHelpers

section ExampleBoundaryEquilibrium

/-- Symmetric single-period game with `v = ±1`, `ζ = (δ_{-1} + δ₁) / 2`, and insider grid
`{-2n, ..., 2n}`. -/
def boundaryExGame (n : ℕ) (_ : 0 < n) : DiscreteKyleGame where
  T := 1
  T_pos := zero_lt_one
  N := 2
  N_pos := zero_lt_two
  v := ![1, -1]
  v_antitone i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  EX := (Finset.Icc (-(n : ℤ)) (n : ℤ)).image fun k : ℤ ↦ (2 * (k : ℝ))
  EX_nonempty := ⟨0, Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩⟩
  EZ := {-1, 1}
  EZ_nonempty := ⟨-1, by simp⟩
  infoPart _ := ⊥
  infoPart_antitone _ _ _ := le_rfl
  nu := ![1 / 2, 1 / 2]
  nu_pos i := by fin_cases i <;> norm_num
  nu_sum := by rw [Fin.sum_univ_two]; norm_num
  zeta _ := 1 / 2
  zeta_pos _ := by norm_num
  zeta_sum := by
    rw [Finset.sum_coe_sort ({-1, 1} : Finset ℝ) (fun _ ↦ (1 / 2 : ℝ)),
      Finset.sum_pair (by norm_num : (-1 : ℝ) ≠ 1)]
    norm_num

private lemma two_mul_mem_boundaryEx_EX (n : ℕ) (hn : 0 < n) :
    (2 * (n : ℝ)) ∈ (boundaryExGame n hn).EX :=
  Finset.mem_image.2 ⟨(n : ℤ), Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, by push_cast; rfl⟩

private lemma neg_two_mul_mem_boundaryEx_EX (n : ℕ) (hn : 0 < n) :
    -(2 * (n : ℝ)) ∈ (boundaryExGame n hn).EX :=
  Finset.mem_image.2 ⟨-(n : ℤ), Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by push_cast; ring⟩

private lemma zero_mem_boundaryEx_EX (n : ℕ) (hn : 0 < n) :
    (0 : ℝ) ∈ (boundaryExGame n hn).EX :=
  Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩

/-- Insider strategy placing unit mass on `2n` when `v = 1` and `-2n` when `v = -1`. -/
def boundaryExStrategy (n : ℕ) (hn : 0 < n) :
    BehaviourStrategySpace (boundaryExGame n hn) :=
  fun τ ↦
    if τ = nodeOfState (boundaryExGame n hn) 0 then
      diracSimplex ⟨2 * (n : ℝ), two_mul_mem_boundaryEx_EX n hn⟩
    else diracSimplex ⟨-(2 * (n : ℝ)), neg_two_mul_mem_boundaryEx_EX n hn⟩

/-- Threshold equilibrium price rule `S(y) = -1_{(y < 0)} + 1_{(y > 0)}`. -/
def boundaryExPrice (n : ℕ) (hn : 0 < n) : PricingSpace (boundaryExGame n hn) :=
  fun t y ↦
    let r := (y ⟨0, Nat.succ_pos t.1⟩).1
    if r < 0 then -1 else if 0 < r then 1 else 0

lemma boundaryExGame_isSinglePeriod (n : ℕ) (hn : 0 < n) :
    IsSinglePeriodKyleGame (boundaryExGame n hn) := by
  rw [isSinglePeriodKyleGame_iff]; exact ⟨rfl, rfl⟩

lemma boundaryExGame_isBounded (n : ℕ) (hn : 0 < n) :
    IsSinglePeriodBoundedSetup (boundaryExGame n hn) := by
  rw [isSinglePeriodBoundedSetup_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, zero_mem_boundaryEx_EX n hn⟩
  · change z ∈ ({-1, 1} : Finset ℝ)
    rcases hz with rfl | rfl <;> simp
  · change z ∈ ({-1, 1} : Finset ℝ) at hz
    rcases split_mem_pair hz with rfl | rfl <;> norm_num

lemma boundaryExGame_grid (n : ℕ) (hn : 0 < n) :
    SinglePeriodGridAssump (boundaryExGame n hn) := by
  rw [singlePeriodGridAssump_iff]
  intro x₁ hx₁ x₂ hx₂ z₁ hz₁ hI
  rcases Finset.mem_image.1 hx₁ with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.1 hx₂ with ⟨k₂, _, rfl⟩
  change z₁ ∈ ({-1, 1} : Finset ℝ) at hz₁
  have hmem : ∀ z : ℝ, z = -1 ∨ z = 1 → z ∈ (boundaryExGame n hn).EZ := by
    rintro z (rfl | rfl) <;> simp [boundaryExGame]
  rcases split_mem_pair hz₁ with rfl | rfl
  · have hle1 : k₁ - 1 ≤ k₂ := by
      exact_mod_cast (by push_cast; linarith [hI.1] : ((k₁ - 1 : ℤ) : ℝ) ≤ k₂)
    have hle2 : k₂ ≤ k₁ := by exact_mod_cast (by linarith [hI.2] : (k₂ : ℝ) ≤ k₁)
    rcases (by omega : k₂ = k₁ ∨ k₂ = k₁ - 1) with rfl | rfl
    · exact ⟨-1, hmem (-1) (Or.inl rfl), by ring⟩
    · exact ⟨1, hmem 1 (Or.inr rfl), by push_cast; ring⟩
  · have hle1 : k₁ ≤ k₂ := by exact_mod_cast (by linarith [hI.1] : (k₁ : ℝ) ≤ k₂)
    have hle2 : k₂ ≤ k₁ + 1 := by
      exact_mod_cast (by push_cast; linarith [hI.2] : (k₂ : ℝ) ≤ ((k₁ + 1 : ℤ) : ℝ))
    rcases (by omega : k₂ = k₁ ∨ k₂ = k₁ + 1) with rfl | rfl
    · exact ⟨1, hmem 1 (Or.inr rfl), by ring⟩
    · exact ⟨-1, hmem (-1) (Or.inl rfl), by push_cast; ring⟩

private lemma boundaryEx_fin2_cases {n : ℕ} {hn : 0 < n}
    (i : Fin (boundaryExGame n hn).N) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma boundaryEx_sum_fin2 {n : ℕ} {hn : 0 < n}
    (f : Fin (boundaryExGame n hn).N → ℝ) : (∑ i, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma boundaryEx_zeta_apply (n : ℕ) (hn : 0 < n) (z : ↥(boundaryExGame n hn).EZ) :
    (boundaryExGame n hn).zeta z = 1 / 2 := rfl

private lemma boundaryEx_v_zero (n : ℕ) (hn : 0 < n) : (boundaryExGame n hn).v 0 = 1 := rfl
private lemma boundaryEx_v_one (n : ℕ) (hn : 0 < n) : (boundaryExGame n hn).v 1 = -1 := rfl

private lemma boundaryExPrice_eval (n : ℕ) (hn : 0 < n) (t : Fin (boundaryExGame n hn).T)
    (y : Fin (t.1 + 1) → ↥(boundaryExGame n hn).EY) :
    boundaryExPrice n hn t y =
      if (y ⟨0, Nat.succ_pos t.1⟩).1 < 0 then -1
      else if 0 < (y ⟨0, Nat.succ_pos t.1⟩).1 then 1 else 0 := rfl

private lemma boundaryExStrategy_node_zero (n : ℕ) (hn : 0 < n) :
    boundaryExStrategy n hn (nodeOfState (boundaryExGame n hn) 0) =
      diracSimplex ⟨2 * (n : ℝ), two_mul_mem_boundaryEx_EX n hn⟩ :=
  ite_true_eq rfl _ _

private lemma boundaryExStrategy_node_one (n : ℕ) (hn : 0 < n) :
    boundaryExStrategy n hn (nodeOfState (boundaryExGame n hn) 1) =
      diracSimplex ⟨-(2 * (n : ℝ)), neg_two_mul_mem_boundaryEx_EX n hn⟩ :=
  ite_false_eq
    (fun h ↦ Nat.one_ne_zero (congrArg Fin.val
      (nodeOfState_injective (boundaryExGame_isSinglePeriod n hn) h))) _ _

private lemma boundaryExStrategy_mem_Xi (n : ℕ) (hn : 0 < n) :
    boundaryExStrategy n hn ∈ Xi (boundaryExGame n hn) :=
  mem_Xi_iff.2 fun τ ↦ by
    rcases eq_nodeOfState_of_isSinglePeriod (boundaryExGame_isSinglePeriod n hn) τ with
      ⟨i, hi, _⟩
    subst hi
    rcases boundaryEx_fin2_cases i with rfl | rfl
    · rw [boundaryExStrategy_node_zero]; exact diracSimplex_mem_probSimplex _
    · rw [boundaryExStrategy_node_one]; exact diracSimplex_mem_probSimplex _

private lemma boundaryExPrice_mem_PricingSet (n : ℕ) (hn : 0 < n) :
    boundaryExPrice n hn ∈ PricingSet (boundaryExGame n hn) := by
  rw [mem_PricingSet_iff]
  intro t y
  have hvmin : (boundaryExGame n hn).vMin = -1 := by rw [vMin_def]; rfl
  have hvmax : (boundaryExGame n hn).vMax = 1 := by rw [vMax_def]; rfl
  rw [hvmin, hvmax, Set.mem_Icc, boundaryExPrice_eval]
  split_ifs <;> norm_num

private lemma boundaryExStrategy_zero_apply (n : ℕ) (hn : 0 < n) (x : ℝ) :
    singlePeriodStrategy (boundaryExGame n hn) (boundaryExStrategy n hn) 0 x =
      if x = 2 * (n : ℝ) then 1 else 0 := by
  by_cases hx : x ∈ (boundaryExGame n hn).EX
  · rw [singlePeriodStrategy_apply _ 0 hx, boundaryExStrategy_node_zero, diracSimplex_apply]
    simp [Subtype.ext_iff]
  · have hne : x ≠ 2 * (n : ℝ) := fun h ↦ hx (h ▸ two_mul_mem_boundaryEx_EX n hn)
    rw [singlePeriodStrategy_eq_zero_of_notMem _ 0 hx, ite_false_eq hne]

private lemma boundaryExStrategy_one_apply (n : ℕ) (hn : 0 < n) (x : ℝ) :
    singlePeriodStrategy (boundaryExGame n hn) (boundaryExStrategy n hn) 1 x =
      if x = -(2 * (n : ℝ)) then 1 else 0 := by
  by_cases hx : x ∈ (boundaryExGame n hn).EX
  · rw [singlePeriodStrategy_apply _ 1 hx, boundaryExStrategy_node_one, diracSimplex_apply]
    simp [Subtype.ext_iff]
  · have hne : x ≠ -(2 * (n : ℝ)) := fun h ↦ hx (h ▸ neg_two_mul_mem_boundaryEx_EX n hn)
    rw [singlePeriodStrategy_eq_zero_of_notMem _ 1 hx, ite_false_eq hne]

private lemma singlePeriodPrice_boundaryExPrice (n : ℕ) (hn : 0 < n) {y : ℝ}
    (hy : y ∈ (boundaryExGame n hn).EY) :
    singlePeriodPrice (boundaryExGame n hn) (boundaryExPrice n hn) y =
      if y < 0 then -1 else if 0 < y then 1 else 0 := by
  rw [singlePeriodPrice_apply _ hy, boundaryExPrice_eval]

private lemma expectedNoisePrice_boundaryExPrice (n : ℕ) (hn : 0 < n) {x : ℝ}
    (hx : x ∈ (boundaryExGame n hn).EX) :
    expectedNoisePrice (boundaryExGame n hn) (boundaryExPrice n hn) x =
      if 0 < x then 1 else if x < 0 then -1 else 0 := by
  rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
  have hz_neg : (-1 : ℝ) ∈ (boundaryExGame n hn).EZ := by simp [boundaryExGame]
  have hz_pos : (1 : ℝ) ∈ (boundaryExGame n hn).EZ := by simp [boundaryExGame]
  have hy1 : 2 * (k : ℝ) + (-1) ∈ (boundaryExGame n hn).EY := by
    rw [EY_def]; exact Finset.mem_image₂_of_mem hx hz_neg
  have hy2 : 2 * (k : ℝ) + 1 ∈ (boundaryExGame n hn).EY := by
    rw [EY_def]; exact Finset.mem_image₂_of_mem hx hz_pos
  rw [expectedNoisePrice_def]
  simp_rw [boundaryEx_zeta_apply]
  rw [Finset.sum_coe_sort (boundaryExGame n hn).EZ
    (fun z ↦ (1 / 2 : ℝ) *
      singlePeriodPrice (boundaryExGame n hn) (boundaryExPrice n hn) (2 * (k : ℝ) + z))]
  change (∑ z ∈ ({-1, 1} : Finset ℝ), (1 / 2 : ℝ) *
      singlePeriodPrice (boundaryExGame n hn) (boundaryExPrice n hn) (2 * (k : ℝ) + z)) = _
  rw [Finset.sum_pair (by norm_num : (-1 : ℝ) ≠ 1),
    singlePeriodPrice_boundaryExPrice n hn hy1, singlePeriodPrice_boundaryExPrice n hn hy2]
  rcases lt_trichotomy k 0 with hklt | rfl | hkgt
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
    have hk1 : 2 * (k : ℝ) + (-1) < 0 := by linarith
    have hk2 : 2 * (k : ℝ) + 1 < 0 := by linarith
    have hxk : 2 * (k : ℝ) < 0 := by linarith
    rw [ite_true_eq hk1, ite_true_eq hk2, ite_false_eq (not_lt.2 (le_of_lt hxk)), ite_true_eq hxk]
    norm_num
  · simp only [Int.cast_zero, mul_zero, zero_add]
    norm_num
  · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hkgt
    have hk1 : 0 < 2 * (k : ℝ) + (-1) := by linarith
    have hk2 : 0 < 2 * (k : ℝ) + 1 := by linarith
    have hxk : 0 < 2 * (k : ℝ) := by linarith
    rw [ite_false_eq (not_lt.2 (le_of_lt hk1)), ite_true_eq hk1,
      ite_false_eq (not_lt.2 (le_of_lt hk2)), ite_true_eq hk2, ite_true_eq hxk]
    norm_num

/-- **Unnumbered Example** (`main.tex` Section 3): for every `n > 0`, `(boundaryExStrategy n hn,
boundaryExPrice n hn)` is a Kyle equilibrium of `boundaryExGame n hn`, with arbitrarily large
active insider orders `±2n` executing at the extreme values `±1`. -/
theorem example_boundary_equilibrium (n : ℕ) (hn : 0 < n) :
    (boundaryExGame n hn).IsKyleEquilibrium (boundaryExStrategy n hn) (boundaryExPrice n hn) ∧
      (2 * (n : ℝ)) ∈ activeOrders (boundaryExGame n hn) (boundaryExStrategy n hn) ∧
      -(2 * (n : ℝ)) ∈ activeOrders (boundaryExGame n hn) (boundaryExStrategy n hn) := by
  have hsp := boundaryExGame_isSinglePeriod n hn
  have hb := boundaryExGame_isBounded n hn
  have hξ := boundaryExStrategy_mem_Xi n hn
  have hS := boundaryExPrice_mem_PricingSet n hn
  have h2n : (2 * (n : ℝ)) ∈ (boundaryExGame n hn).EX := two_mul_mem_boundaryEx_EX n hn
  have hm2n : -(2 * (n : ℝ)) ∈ (boundaryExGame n hn).EX := neg_two_mul_mem_boundaryEx_EX n hn
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hopt : ∀ ξ' ∈ Xi (boundaryExGame n hn),
      (boundaryExGame n hn).expectedUtility ξ' (boundaryExPrice n hn) ≤
        (boundaryExGame n hn).expectedUtility (boundaryExStrategy n hn)
          (boundaryExPrice n hn) := by
    refine (singlePeriod_optimal_iff hsp hξ (boundaryExPrice n hn)).2 fun i x hx hpos x' hx' ↦ ?_
    rw [expectedNoisePrice_boundaryExPrice n hn hx, expectedNoisePrice_boundaryExPrice n hn hx']
    rcases boundaryEx_fin2_cases i with rfl | rfl
    · rw [boundaryExStrategy_zero_apply] at hpos
      have hx_eq : x = 2 * (n : ℝ) := by
        by_contra h; rw [ite_false_eq h] at hpos; exact lt_irrefl 0 hpos
      rw [hx_eq, ite_true_eq (by linarith : 0 < 2 * (n : ℝ)), boundaryEx_v_zero, sub_self,
        mul_zero]
      split_ifs <;> nlinarith
    · rw [boundaryExStrategy_one_apply] at hpos
      have hx_eq : x = -(2 * (n : ℝ)) := by
        by_contra h; rw [ite_false_eq h] at hpos; exact lt_irrefl 0 hpos
      have hneg : -(2 * (n : ℝ)) < 0 := by linarith
      rw [hx_eq, ite_false_eq (not_lt.2 (le_of_lt hneg)), ite_true_eq hneg, boundaryEx_v_one,
        sub_self, mul_zero]
      split_ifs <;> nlinarith
  have hrat : (boundaryExGame n hn).IsRationalPricing
      (boundaryExStrategy n hn) (boundaryExPrice n hn) := by
    refine (singlePeriod_isRationalPricing_iff hsp _ _).2 ⟨hS, fun y hy hm ↦ ?_⟩
    obtain ⟨x, hxact, z, hzEZ, rfl⟩ := (singlePeriodMarginalProb_pos_iff hsp hξ y).1 hm
    rw [mem_activeOrders_iff] at hxact
    obtain ⟨_, i, hi⟩ := hxact
    have hz_I := hb.mem_Icc_of_mem_EZ hzEZ
    have hm_sum : singlePeriodMarginalProb (boundaryExGame n hn) (boundaryExStrategy n hn)
        (x + z) =
        (boundaryExGame n hn).orderFlowJointProb (boundaryExStrategy n hn)
          ⟨0, (boundaryExGame n hn).T_pos⟩ 0 (fun _ ↦ ⟨x + z, hy⟩) +
        (boundaryExGame n hn).orderFlowJointProb (boundaryExStrategy n hn)
          ⟨0, (boundaryExGame n hn).T_pos⟩ 1 (fun _ ↦ ⟨x + z, hy⟩) := by
      rw [singlePeriodMarginalProb_apply _ hy, orderFlowMarginalProb_def, boundaryEx_sum_fin2]
    rcases boundaryEx_fin2_cases i with rfl | rfl
    · rw [boundaryExStrategy_zero_apply] at hi
      have hx_eq : x = 2 * (n : ℝ) := by
        by_contra h; rw [ite_false_eq h] at hi; exact lt_irrefl 0 hi
      subst hx_eq
      have hy_pos : 0 < 2 * (n : ℝ) + z := by linarith [hz_I.1]
      have hjp1 : (boundaryExGame n hn).orderFlowJointProb (boundaryExStrategy n hn)
          ⟨0, (boundaryExGame n hn).T_pos⟩ 1 (fun _ ↦ ⟨2 * (n : ℝ) + z, hy⟩) = 0 := by
        rw [singlePeriod_jointProb_dirac hsp (boundaryExStrategy_node_one n hn) hy,
          Finset.sum_eq_zero, mul_zero]
        intro z' hz'
        have hz'I := hb.mem_Icc_of_mem_EZ z'.2
        have heq := (Finset.mem_filter.1 hz').2
        linarith [hz_I.1, hz'I.2]
      rw [boundaryEx_sum_fin2, hjp1, hm_sum, hjp1, singlePeriodPrice_boundaryExPrice n hn hy,
        ite_false_eq (not_lt.2 (le_of_lt hy_pos)), ite_true_eq hy_pos, boundaryEx_v_zero,
        boundaryEx_v_one]
      have h0_ne : (boundaryExGame n hn).orderFlowJointProb (boundaryExStrategy n hn)
          ⟨0, (boundaryExGame n hn).T_pos⟩ 0 (fun _ ↦ ⟨2 * (n : ℝ) + z, hy⟩) ≠ 0 := by
        linarith [hm, hm_sum, hjp1]
      rw [add_zero, zero_div, zero_mul, add_zero, mul_one, div_self h0_ne]
    · rw [boundaryExStrategy_one_apply] at hi
      have hx_eq : x = -(2 * (n : ℝ)) := by
        by_contra h; rw [ite_false_eq h] at hi; exact lt_irrefl 0 hi
      subst hx_eq
      have hy_neg : -(2 * (n : ℝ)) + z < 0 := by linarith [hz_I.2]
      have hjp0 : (boundaryExGame n hn).orderFlowJointProb (boundaryExStrategy n hn)
          ⟨0, (boundaryExGame n hn).T_pos⟩ 0 (fun _ ↦ ⟨-(2 * (n : ℝ)) + z, hy⟩) = 0 := by
        rw [singlePeriod_jointProb_dirac hsp (boundaryExStrategy_node_zero n hn) hy,
          Finset.sum_eq_zero, mul_zero]
        intro z' hz'
        have hz'I := hb.mem_Icc_of_mem_EZ z'.2
        have heq := (Finset.mem_filter.1 hz').2
        linarith [hz_I.2, hz'I.1]
      rw [boundaryEx_sum_fin2, hjp0, hm_sum, hjp0, singlePeriodPrice_boundaryExPrice n hn hy,
        ite_true_eq hy_neg, boundaryEx_v_zero, boundaryEx_v_one]
      have h1_ne : (boundaryExGame n hn).orderFlowJointProb (boundaryExStrategy n hn)
          ⟨0, (boundaryExGame n hn).T_pos⟩ 1 (fun _ ↦ ⟨-(2 * (n : ℝ)) + z, hy⟩) ≠ 0 := by
        linarith [hm, hm_sum, hjp0]
      rw [zero_add, zero_div, zero_mul, zero_add, div_self h1_ne]; norm_num
  rw [isKyleEquilibrium_iff, mem_activeOrders_iff, mem_activeOrders_iff]
  refine ⟨⟨hξ, hS, hopt, hrat⟩, ⟨h2n, 0, ?_⟩, ⟨hm2n, 1, ?_⟩⟩
  · rw [boundaryExStrategy_zero_apply]; simp
  · rw [boundaryExStrategy_one_apply]; simp

end ExampleBoundaryEquilibrium

section RemarkBoundaryDependence

/-- Single-period Kyle game illustrating boundary dependence of `S(x₁ + 1) ≥ v⋆`:
`v = (1, 0)` uniformly, `E_X = {0, 1}`, `E_Z = {-1, 0, 1}`, `ζ = (1/4, 1/2, 1/4)`. -/
def boundaryDepGame : DiscreteKyleGame where
  T := 1
  T_pos := zero_lt_one
  N := 2
  N_pos := zero_lt_two
  v := ![1, 0]
  v_antitone i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  EX := {0, 1}
  EX_nonempty := ⟨0, by simp⟩
  EZ := {-1, 0, 1}
  EZ_nonempty := ⟨0, by simp⟩
  infoPart _ := ⊥
  infoPart_antitone _ _ _ := le_rfl
  nu := ![1 / 2, 1 / 2]
  nu_pos i := by fin_cases i <;> norm_num
  nu_sum := by rw [Fin.sum_univ_two]; norm_num
  zeta z := if z.1 = 0 then 1 / 2 else 1 / 4
  zeta_pos z := by split_ifs <;> norm_num
  zeta_sum := by
    rw [sum_coe_triple_real (rfl : ({-1, 0, 1} : Finset ℝ) = {-1, 0, 1})
      (fun r ↦ if r = 0 then (1 / 2 : ℝ) else 1 / 4)]
    norm_num

/-- Separating insider strategy `ξ(1) = δ₁`, `ξ(0) = δ₀`. -/
def boundaryDepXi : BehaviourStrategySpace boundaryDepGame :=
  fun τ ↦
    if τ = nodeOfState boundaryDepGame 0 then
      diracSimplex ⟨1, by simp [boundaryDepGame]⟩
    else diracSimplex ⟨0, by simp [boundaryDepGame]⟩

/-- Rational pricing function `S(-1) = 0, S(0) = 1/3, S(1) = 2/3, S(2) = 1`. -/
def boundaryDepS : PricingSpace boundaryDepGame :=
  fun t y ↦
    let r := (y ⟨0, Nat.succ_pos t.1⟩).1
    if r = -1 then 0 else if r = 0 then 1 / 3 else if r = 1 then 2 / 3 else 1

lemma boundaryDepGame_isSinglePeriod : IsSinglePeriodKyleGame boundaryDepGame := by
  rw [isSinglePeriodKyleGame_iff]; exact ⟨rfl, rfl⟩

lemma boundaryDepGame_isBounded : IsSinglePeriodBoundedSetup boundaryDepGame := by
  rw [isSinglePeriodBoundedSetup_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, by simp [boundaryDepGame]⟩
  · rcases hz with rfl | rfl <;> simp [boundaryDepGame]
  · change z ∈ ({-1, 0, 1} : Finset ℝ) at hz
    rcases split_mem_triple hz with rfl | rfl | rfl <;> norm_num

lemma boundaryDepGame_grid : SinglePeriodGridAssump boundaryDepGame := by
  rw [singlePeriodGridAssump_iff]
  intro x₁ hx₁ x₂ hx₂ z₁ hz₁ hI
  have hmem : ∀ z : ℝ, z = -1 ∨ z = 0 ∨ z = 1 → z ∈ boundaryDepGame.EZ := by
    rintro z (rfl | rfl | rfl) <;> simp [boundaryDepGame]
  change x₁ ∈ ({0, 1} : Finset ℝ) at hx₁
  change x₂ ∈ ({0, 1} : Finset ℝ) at hx₂
  change z₁ ∈ ({-1, 0, 1} : Finset ℝ) at hz₁
  have hz2 : (x₁ + z₁) - x₂ = -1 ∨ (x₁ + z₁) - x₂ = 0 ∨ (x₁ + z₁) - x₂ = 1 := by
    rcases split_mem_pair hx₁ with rfl | rfl <;>
      rcases split_mem_pair hx₂ with rfl | rfl <;>
      rcases split_mem_triple hz₁ with rfl | rfl | rfl <;>
      solve
      | exfalso; linarith [hI.1, hI.2]
      | left; norm_num
      | right; left; norm_num
      | right; right; norm_num
  exact ⟨(x₁ + z₁) - x₂, hmem _ hz2, by ring⟩

private lemma boundaryDep_fin2_cases (i : Fin boundaryDepGame.N) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma boundaryDep_sum_fin2 (f : Fin boundaryDepGame.N → ℝ) :
    (∑ i, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma boundaryDep_zeta_apply (z : ↥boundaryDepGame.EZ) :
    boundaryDepGame.zeta z = if z.1 = 0 then 1 / 2 else 1 / 4 := rfl

private lemma boundaryDep_v_zero : boundaryDepGame.v 0 = 1 := rfl
private lemma boundaryDep_v_one : boundaryDepGame.v 1 = 0 := rfl

private lemma boundaryDepS_eval (t : Fin boundaryDepGame.T)
    (y : Fin (t.1 + 1) → ↥boundaryDepGame.EY) :
    boundaryDepS t y =
      if (y ⟨0, Nat.succ_pos t.1⟩).1 = -1 then 0
      else if (y ⟨0, Nat.succ_pos t.1⟩).1 = 0 then 1 / 3
      else if (y ⟨0, Nat.succ_pos t.1⟩).1 = 1 then 2 / 3 else 1 := rfl

private lemma boundaryDepXi_node_0 :
    boundaryDepXi (nodeOfState boundaryDepGame 0) =
      diracSimplex ⟨1, by simp [boundaryDepGame]⟩ :=
  ite_true_eq rfl _ _

private lemma boundaryDepXi_node_1 :
    boundaryDepXi (nodeOfState boundaryDepGame 1) =
      diracSimplex ⟨0, by simp [boundaryDepGame]⟩ :=
  ite_false_eq
    (fun h ↦ Nat.one_ne_zero (congrArg Fin.val
      (nodeOfState_injective boundaryDepGame_isSinglePeriod h))) _ _

private lemma boundaryDepXi_mem_Xi : boundaryDepXi ∈ Xi boundaryDepGame :=
  mem_Xi_iff.2 fun τ ↦ by
    rcases eq_nodeOfState_of_isSinglePeriod boundaryDepGame_isSinglePeriod τ with ⟨i, hi, _⟩
    subst hi
    rcases boundaryDep_fin2_cases i with rfl | rfl
    · rw [boundaryDepXi_node_0]; exact diracSimplex_mem_probSimplex _
    · rw [boundaryDepXi_node_1]; exact diracSimplex_mem_probSimplex _

private lemma boundaryDepS_mem_PricingSet : boundaryDepS ∈ PricingSet boundaryDepGame := by
  rw [mem_PricingSet_iff]
  intro t y
  have hvmin : boundaryDepGame.vMin = 0 := by rw [vMin_def]; rfl
  have hvmax : boundaryDepGame.vMax = 1 := by rw [vMax_def]; rfl
  rw [hvmin, hvmax, Set.mem_Icc, boundaryDepS_eval]
  split_ifs <;> norm_num

private lemma boundaryDepS_apply {y : ℝ} (hy : y ∈ boundaryDepGame.EY) :
    singlePeriodPrice boundaryDepGame boundaryDepS y =
      if y = -1 then 0 else if y = 0 then 1 / 3 else if y = 1 then 2 / 3 else 1 := by
  rw [singlePeriodPrice_apply _ hy, boundaryDepS_eval]

private lemma expectedNoisePrice_boundaryDepS_eval (x : ℝ) :
    expectedNoisePrice boundaryDepGame boundaryDepS x =
      (1 / 4 : ℝ) * singlePeriodPrice boundaryDepGame boundaryDepS (x - 1) +
        (1 / 2 : ℝ) * singlePeriodPrice boundaryDepGame boundaryDepS x +
        (1 / 4 : ℝ) * singlePeriodPrice boundaryDepGame boundaryDepS (x + 1) := by
  rw [expectedNoisePrice_def]
  simp_rw [boundaryDep_zeta_apply]
  rw [sum_coe_triple_real (rfl : boundaryDepGame.EZ = {-1, 0, 1})
    (fun z ↦ (if z = 0 then (1 / 2 : ℝ) else 1 / 4) *
      singlePeriodPrice boundaryDepGame boundaryDepS (x + z))]
  simp only [← sub_eq_add_neg, add_zero]
  norm_num

private lemma expectedNoisePrice_boundaryDepS_zero :
    expectedNoisePrice boundaryDepGame boundaryDepS 0 = 1 / 3 := by
  have hx : (0 : ℝ) ∈ boundaryDepGame.EX := by simp [boundaryDepGame]
  have hym1 : (0 : ℝ) - 1 ∈ boundaryDepGame.EY := by
    rw [EY_def, show (0 : ℝ) - 1 = 0 + (-1) by ring]
    exact Finset.mem_image₂_of_mem hx (by simp [boundaryDepGame])
  have hy0 : (0 : ℝ) ∈ boundaryDepGame.EY := by
    rw [EY_def, show (0 : ℝ) = 0 + 0 by ring]
    exact Finset.mem_image₂_of_mem hx (by simp [boundaryDepGame])
  have hy1 : (0 : ℝ) + 1 ∈ boundaryDepGame.EY := by
    rw [EY_def]; exact Finset.mem_image₂_of_mem hx (by simp [boundaryDepGame])
  rw [expectedNoisePrice_boundaryDepS_eval 0, boundaryDepS_apply hym1,
    boundaryDepS_apply hy0, boundaryDepS_apply hy1]
  norm_num

private lemma expectedNoisePrice_boundaryDepS_one :
    expectedNoisePrice boundaryDepGame boundaryDepS 1 = 2 / 3 := by
  have hx : (1 : ℝ) ∈ boundaryDepGame.EX := by simp [boundaryDepGame]
  have hy0 : (1 : ℝ) - 1 ∈ boundaryDepGame.EY := by
    rw [EY_def, show (1 : ℝ) - 1 = 1 + (-1) by ring]
    exact Finset.mem_image₂_of_mem hx (by simp [boundaryDepGame])
  have hy1 : (1 : ℝ) ∈ boundaryDepGame.EY := by
    rw [EY_def, show (1 : ℝ) = 1 + 0 by ring]
    exact Finset.mem_image₂_of_mem hx (by simp [boundaryDepGame])
  have hy2 : (1 : ℝ) + 1 ∈ boundaryDepGame.EY := by
    rw [EY_def]; exact Finset.mem_image₂_of_mem hx (by simp [boundaryDepGame])
  rw [expectedNoisePrice_boundaryDepS_eval 1, boundaryDepS_apply hy0,
    boundaryDepS_apply hy1, boundaryDepS_apply hy2]
  norm_num

private lemma boundaryDep_joint_eq {i : Fin boundaryDepGame.N} {x₀ : ↥boundaryDepGame.EX}
    (hdir : boundaryDepXi (nodeOfState boundaryDepGame i) = diracSimplex x₀)
    {y : ℝ} (hy : y ∈ boundaryDepGame.EY) :
    boundaryDepGame.orderFlowJointProb boundaryDepXi ⟨0, boundaryDepGame.T_pos⟩ i
        (fun _ ↦ ⟨y, hy⟩) =
      (1 / 2 : ℝ) *
        ((if x₀.1 + (-1) = y then (1 / 4 : ℝ) else 0) +
          (if x₀.1 + 0 = y then 1 / 2 else 0) +
          (if x₀.1 + 1 = y then 1 / 4 else 0)) := by
  rw [singlePeriod_jointProb_dirac boundaryDepGame_isSinglePeriod hdir hy]
  have hnu : boundaryDepGame.nu i = 1 / 2 := by
    rcases boundaryDep_fin2_cases i with rfl | rfl <;> rfl
  simp_rw [boundaryDep_zeta_apply]
  rw [hnu, Finset.sum_filter,
    sum_coe_triple_real (rfl : boundaryDepGame.EZ = {-1, 0, 1})
      (fun z ↦ if x₀.1 + z = y then (if z = 0 then (1 / 2 : ℝ) else 1 / 4) else 0)]
  norm_num

/-- **Unnumbered Remark** (`main.tex` Section 3): in `boundaryDepGame`, `(boundaryDepXi,
boundaryDepS)` is a Kyle equilibrium where order `x₁ = 1` has `expectedNoisePrice ... 1 = 2/3 <
vMax = 1` and `v⋆ = 1`; the bound `S(x₁ + z) ≥ v⋆` holds at `z = 1` (`S(2) = 1`) yet fails
strictly for `z < 1` (`S(1) = 2/3 < 1`, `S(0) = 1/3 < 1`). -/
theorem remark_boundary_dependence :
    boundaryDepGame.IsKyleEquilibrium boundaryDepXi boundaryDepS ∧
      0 < singlePeriodStrategy boundaryDepGame boundaryDepXi 0 1 ∧
      expectedNoisePrice boundaryDepGame boundaryDepS 1 = 2 / 3 ∧
      expectedNoisePrice boundaryDepGame boundaryDepS 1 < boundaryDepGame.vMax ∧
      boundaryDepGame.v 0 = 1 ∧
      1 ≤ singlePeriodPrice boundaryDepGame boundaryDepS (1 + 1) ∧
      ∃ z ∈ boundaryDepGame.EZ, z < 1 ∧
        singlePeriodPrice boundaryDepGame boundaryDepS (1 + z) < 1 := by
  have hsp := boundaryDepGame_isSinglePeriod
  have hξ := boundaryDepXi_mem_Xi
  have hS := boundaryDepS_mem_PricingSet
  have hopt : ∀ ξ' ∈ Xi boundaryDepGame,
      boundaryDepGame.expectedUtility ξ' boundaryDepS ≤
        boundaryDepGame.expectedUtility boundaryDepXi boundaryDepS := by
    refine (singlePeriod_optimal_iff hsp hξ boundaryDepS).2 fun i x hx hpos x' hx' ↦ ?_
    change x ∈ ({0, 1} : Finset ℝ) at hx
    change x' ∈ ({0, 1} : Finset ℝ) at hx'
    rcases boundaryDep_fin2_cases i with rfl | rfl
    · have hx1 : x = 1 := by
        rw [singlePeriodStrategy_apply _ 0 hx, boundaryDepXi_node_0, diracSimplex_apply] at hpos
        by_contra hne; simp [Subtype.ext_iff, hne] at hpos
      subst hx1
      rcases split_mem_pair hx' with rfl | rfl <;>
        simp only [expectedNoisePrice_boundaryDepS_zero, expectedNoisePrice_boundaryDepS_one,
          boundaryDep_v_zero] <;> norm_num
    · have hx0 : x = 0 := by
        rw [singlePeriodStrategy_apply _ 1 hx, boundaryDepXi_node_1, diracSimplex_apply] at hpos
        by_contra hne0; simp [Subtype.ext_iff, hne0] at hpos
      subst hx0
      rcases split_mem_pair hx' with rfl | rfl <;>
        simp only [expectedNoisePrice_boundaryDepS_zero, expectedNoisePrice_boundaryDepS_one,
          boundaryDep_v_one] <;> norm_num
  have hrat : boundaryDepGame.IsRationalPricing boundaryDepXi boundaryDepS := by
    refine (singlePeriod_isRationalPricing_iff hsp _ _).2 ⟨hS, fun y hy _ ↦ ?_⟩
    have hm_eq : singlePeriodMarginalProb boundaryDepGame boundaryDepXi y =
        boundaryDepGame.orderFlowJointProb boundaryDepXi ⟨0, boundaryDepGame.T_pos⟩ 0
          (fun _ ↦ ⟨y, hy⟩) +
        boundaryDepGame.orderFlowJointProb boundaryDepXi ⟨0, boundaryDepGame.T_pos⟩ 1
          (fun _ ↦ ⟨y, hy⟩) := by
      rw [singlePeriodMarginalProb_apply _ hy, orderFlowMarginalProb_def, boundaryDep_sum_fin2]
    rw [boundaryDep_sum_fin2, hm_eq, boundaryDep_joint_eq boundaryDepXi_node_0 hy,
      boundaryDep_joint_eq boundaryDepXi_node_1 hy, boundaryDep_v_zero, boundaryDep_v_one]
    rw [EY_def] at hy
    change y ∈ Finset.image₂ (· + ·) ({0, 1} : Finset ℝ) ({-1, 0, 1} : Finset ℝ) at hy
    rcases Finset.mem_image₂.1 hy with ⟨x₀, hx₀, z₀, hz₀, rfl⟩
    have hy_mem : x₀ + z₀ ∈ boundaryDepGame.EY := by
      rw [EY_def]; exact Finset.mem_image₂_of_mem hx₀ hz₀
    rw [boundaryDepS_apply hy_mem]
    rcases split_mem_pair hx₀ with rfl | rfl <;>
      rcases split_mem_triple hz₀ with rfl | rfl | rfl <;>
      norm_num
  have hstrat : 0 < singlePeriodStrategy boundaryDepGame boundaryDepXi 0 1 := by
    rw [singlePeriodStrategy_apply _ 0 (by simp [boundaryDepGame]), boundaryDepXi_node_0,
      diracSimplex_apply]
    simp
  have hvmax : boundaryDepGame.vMax = 1 := by rw [vMax_def]; rfl
  have hy2 : (1 : ℝ) + 1 ∈ boundaryDepGame.EY := by
    rw [EY_def]; exact Finset.mem_image₂_of_mem (by simp [boundaryDepGame])
      (by simp [boundaryDepGame])
  have hy1 : (1 : ℝ) + 0 ∈ boundaryDepGame.EY := by
    rw [EY_def]; exact Finset.mem_image₂_of_mem (by simp [boundaryDepGame])
      (by simp [boundaryDepGame])
  rw [isKyleEquilibrium_iff]
  refine ⟨⟨hξ, hS, hopt, hrat⟩, hstrat, expectedNoisePrice_boundaryDepS_one, ?_,
    boundaryDep_v_zero, ?_, 0, by simp [boundaryDepGame], by norm_num, ?_⟩
  · rw [expectedNoisePrice_boundaryDepS_one, hvmax]; norm_num
  · rw [boundaryDepS_apply hy2]; norm_num
  · rw [boundaryDepS_apply hy1]; norm_num

end RemarkBoundaryDependence

section ExampleSNotMonotone

/-- Bearish-noise single-period Kyle game with `v = (1, 1/2, 0)` uniformly, `E_X = E_Z = {-1, 0,
1}`, and `ζ = (6/8) δ_{-1} + (1/8) δ₀ + (1/8) δ₁`. -/
def nonMonotoneGame : DiscreteKyleGame where
  T := 1
  T_pos := zero_lt_one
  N := 3
  N_pos := by norm_num
  v := ![1, 1 / 2, 0]
  v_antitone i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  EX := {-1, 0, 1}
  EX_nonempty := ⟨0, by simp⟩
  EZ := {-1, 0, 1}
  EZ_nonempty := ⟨0, by simp⟩
  infoPart _ := ⊥
  infoPart_antitone _ _ _ := le_rfl
  nu := ![1 / 3, 1 / 3, 1 / 3]
  nu_pos i := by fin_cases i <;> norm_num
  nu_sum := by rw [Fin.sum_univ_three]; norm_num
  zeta z := if z.1 = -1 then 6 / 8 else 1 / 8
  zeta_pos z := by split_ifs <;> norm_num
  zeta_sum := by
    rw [sum_coe_triple_real (rfl : ({-1, 0, 1} : Finset ℝ) = {-1, 0, 1})
      (fun r ↦ if r = -1 then (6 / 8 : ℝ) else 1 / 8)]
    norm_num

/-- Separating insider strategy `ξ(v, ·) = δ_{2v - 1}`. -/
def nonMonotoneXi : BehaviourStrategySpace nonMonotoneGame :=
  fun τ ↦
    if τ = nodeOfState nonMonotoneGame 0 then
      diracSimplex ⟨1, by simp [nonMonotoneGame]⟩
    else if τ = nodeOfState nonMonotoneGame 1 then
      diracSimplex ⟨0, by simp [nonMonotoneGame]⟩
    else diracSimplex ⟨-1, by simp [nonMonotoneGame]⟩

/-- Unique equilibrium price function: `S(-2) = 0, S(-1) = 3/7, S(0) = 13/16, S(1) = 3/4,
S(2) = 1`. -/
def nonMonotoneS : PricingSpace nonMonotoneGame :=
  fun t y ↦
    let r := (y ⟨0, Nat.succ_pos t.1⟩).1
    if r = -2 then 0
    else if r = -1 then 3 / 7
    else if r = 0 then 13 / 16
    else if r = 1 then 3 / 4
    else 1

lemma nonMonotoneGame_isSinglePeriod : IsSinglePeriodKyleGame nonMonotoneGame := by
  rw [isSinglePeriodKyleGame_iff]; exact ⟨rfl, rfl⟩

lemma nonMonotoneGame_isBounded : IsSinglePeriodBoundedSetup nonMonotoneGame := by
  rw [isSinglePeriodBoundedSetup_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, by simp [nonMonotoneGame]⟩
  · rcases hz with rfl | rfl <;> simp [nonMonotoneGame]
  · change z ∈ ({-1, 0, 1} : Finset ℝ) at hz
    rcases split_mem_triple hz with rfl | rfl | rfl <;> norm_num

lemma nonMonotoneGame_grid : SinglePeriodGridAssump nonMonotoneGame := by
  rw [singlePeriodGridAssump_iff]
  intro x₁ hx₁ x₂ hx₂ z₁ hz₁ hI
  have hmem : ∀ z : ℝ, z = -1 ∨ z = 0 ∨ z = 1 → z ∈ nonMonotoneGame.EZ := by
    rintro z (rfl | rfl | rfl) <;> simp [nonMonotoneGame]
  change x₁ ∈ ({-1, 0, 1} : Finset ℝ) at hx₁
  change x₂ ∈ ({-1, 0, 1} : Finset ℝ) at hx₂
  change z₁ ∈ ({-1, 0, 1} : Finset ℝ) at hz₁
  have hz2 : (x₁ + z₁) - x₂ = -1 ∨ (x₁ + z₁) - x₂ = 0 ∨ (x₁ + z₁) - x₂ = 1 := by
    rcases split_mem_triple hx₁ with rfl | rfl | rfl <;>
      rcases split_mem_triple hx₂ with rfl | rfl | rfl <;>
      rcases split_mem_triple hz₁ with rfl | rfl | rfl <;>
      solve
      | exfalso; linarith [hI.1, hI.2]
      | left; norm_num
      | right; left; norm_num
      | right; right; norm_num
  exact ⟨(x₁ + z₁) - x₂, hmem _ hz2, by ring⟩

private lemma nonMonotone_fin3_cases (i : Fin nonMonotoneGame.N) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma nonMonotone_sum_fin3 (f : Fin nonMonotoneGame.N → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma nonMonotone_zeta_apply (z : ↥nonMonotoneGame.EZ) :
    nonMonotoneGame.zeta z = if z.1 = -1 then 6 / 8 else 1 / 8 := rfl

private lemma nonMonotone_v_zero : nonMonotoneGame.v 0 = 1 := rfl
private lemma nonMonotone_v_one : nonMonotoneGame.v 1 = 1 / 2 := rfl
private lemma nonMonotone_v_two : nonMonotoneGame.v 2 = 0 := rfl

private lemma nonMonotone_node_ne {i j : Fin nonMonotoneGame.N} (h : i.1 ≠ j.1) :
    nodeOfState nonMonotoneGame i ≠ nodeOfState nonMonotoneGame j :=
  fun heq ↦ h (congrArg Fin.val (nodeOfState_injective nonMonotoneGame_isSinglePeriod heq))

private lemma nonMonotoneXi_node_0 :
    nonMonotoneXi (nodeOfState nonMonotoneGame 0) =
      diracSimplex ⟨1, by simp [nonMonotoneGame]⟩ :=
  ite_true_eq rfl _ _

private lemma nonMonotoneXi_node_1 :
    nonMonotoneXi (nodeOfState nonMonotoneGame 1) =
      diracSimplex ⟨0, by simp [nonMonotoneGame]⟩ := by
  rw [nonMonotoneXi, ite_false_eq (nonMonotone_node_ne (by change 1 ≠ 0; omega)),
    ite_true_eq rfl]

private lemma nonMonotoneXi_node_2 :
    nonMonotoneXi (nodeOfState nonMonotoneGame 2) =
      diracSimplex ⟨-1, by simp [nonMonotoneGame]⟩ := by
  rw [nonMonotoneXi, ite_false_eq (nonMonotone_node_ne (by change 2 ≠ 0; omega)),
    ite_false_eq (nonMonotone_node_ne (by change 2 ≠ 1; omega))]

private lemma nonMonotoneS_eval (t : Fin nonMonotoneGame.T)
    (y : Fin (t.1 + 1) → ↥nonMonotoneGame.EY) :
    nonMonotoneS t y =
      if (y ⟨0, Nat.succ_pos t.1⟩).1 = -2 then 0
      else if (y ⟨0, Nat.succ_pos t.1⟩).1 = -1 then 3 / 7
      else if (y ⟨0, Nat.succ_pos t.1⟩).1 = 0 then 13 / 16
      else if (y ⟨0, Nat.succ_pos t.1⟩).1 = 1 then 3 / 4 else 1 := rfl

private lemma nonMonotoneXi_mem_Xi : nonMonotoneXi ∈ Xi nonMonotoneGame :=
  mem_Xi_iff.2 fun τ ↦ by
    rcases eq_nodeOfState_of_isSinglePeriod nonMonotoneGame_isSinglePeriod τ with ⟨i, hi, _⟩
    subst hi
    rcases nonMonotone_fin3_cases i with rfl | rfl | rfl
    · rw [nonMonotoneXi_node_0]; exact diracSimplex_mem_probSimplex _
    · rw [nonMonotoneXi_node_1]; exact diracSimplex_mem_probSimplex _
    · rw [nonMonotoneXi_node_2]; exact diracSimplex_mem_probSimplex _

private lemma nonMonotoneS_mem_PricingSet : nonMonotoneS ∈ PricingSet nonMonotoneGame := by
  rw [mem_PricingSet_iff]
  intro t y
  have hvmin : nonMonotoneGame.vMin = 0 := by rw [vMin_def]; rfl
  have hvmax : nonMonotoneGame.vMax = 1 := by rw [vMax_def]; rfl
  rw [hvmin, hvmax, Set.mem_Icc, nonMonotoneS_eval]
  split_ifs <;> norm_num

private lemma nonMonotone_EY_mem {x z : ℝ} (hx : x ∈ ({-1, 0, 1} : Finset ℝ))
    (hz : z ∈ ({-1, 0, 1} : Finset ℝ)) : x + z ∈ nonMonotoneGame.EY := by
  rw [EY_def]; exact Finset.mem_image₂_of_mem hx hz

private lemma nonMonotone_EY_m2 : (-2 : ℝ) ∈ nonMonotoneGame.EY := by
  simpa [show (-1 : ℝ) + (-1) = -2 by norm_num] using
    nonMonotone_EY_mem (x := -1) (z := -1) (by simp) (by simp)

private lemma nonMonotone_EY_m1 : (-1 : ℝ) ∈ nonMonotoneGame.EY := by
  simpa using nonMonotone_EY_mem (x := -1) (z := 0) (by simp) (by simp)

private lemma nonMonotone_EY_0 : (0 : ℝ) ∈ nonMonotoneGame.EY := by
  simpa using nonMonotone_EY_mem (x := 0) (z := 0) (by simp) (by simp)

private lemma nonMonotone_EY_1 : (1 : ℝ) ∈ nonMonotoneGame.EY := by
  simpa using nonMonotone_EY_mem (x := 1) (z := 0) (by simp) (by simp)

private lemma nonMonotone_EY_2 : (2 : ℝ) ∈ nonMonotoneGame.EY := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
    nonMonotone_EY_mem (x := 1) (z := 1) (by simp) (by simp)

private lemma nonMonotoneS_apply {y : ℝ} (hy : y ∈ nonMonotoneGame.EY) :
    singlePeriodPrice nonMonotoneGame nonMonotoneS y =
      if y = -2 then 0 else if y = -1 then 3 / 7 else if y = 0 then 13 / 16 else
        if y = 1 then 3 / 4 else 1 := by
  rw [singlePeriodPrice_apply _ hy, nonMonotoneS_eval]

private lemma expectedNoisePrice_nonMonotone_expand (S : PricingSpace nonMonotoneGame) (x : ℝ) :
    expectedNoisePrice nonMonotoneGame S x =
      (6 / 8 : ℝ) * singlePeriodPrice nonMonotoneGame S (x - 1) +
        (1 / 8 : ℝ) * singlePeriodPrice nonMonotoneGame S x +
        (1 / 8 : ℝ) * singlePeriodPrice nonMonotoneGame S (x + 1) := by
  rw [expectedNoisePrice_def]
  simp_rw [nonMonotone_zeta_apply]
  rw [sum_coe_triple_real (rfl : nonMonotoneGame.EZ = {-1, 0, 1})
    (fun z ↦ (if z = -1 then (6 / 8 : ℝ) else 1 / 8) * singlePeriodPrice nonMonotoneGame S (x + z))]
  simp only [← sub_eq_add_neg, add_zero]
  norm_num

private lemma expectedNoisePrice_nonMonotoneS_neg_one :
    expectedNoisePrice nonMonotoneGame nonMonotoneS (-1) = 139 / 896 := by
  rw [expectedNoisePrice_nonMonotone_expand, show (-1 : ℝ) - 1 = -2 by norm_num,
    show (-1 : ℝ) + 1 = 0 by norm_num, nonMonotoneS_apply nonMonotone_EY_m2,
    nonMonotoneS_apply nonMonotone_EY_m1, nonMonotoneS_apply nonMonotone_EY_0]
  norm_num

private lemma expectedNoisePrice_nonMonotoneS_zero :
    expectedNoisePrice nonMonotoneGame nonMonotoneS 0 = 463 / 896 := by
  rw [expectedNoisePrice_nonMonotone_expand, show (0 : ℝ) - 1 = -1 by norm_num,
    show (0 : ℝ) + 1 = 1 by norm_num, nonMonotoneS_apply nonMonotone_EY_m1,
    nonMonotoneS_apply nonMonotone_EY_0, nonMonotoneS_apply nonMonotone_EY_1]
  norm_num

private lemma expectedNoisePrice_nonMonotoneS_one :
    expectedNoisePrice nonMonotoneGame nonMonotoneS 1 = 53 / 64 := by
  rw [expectedNoisePrice_nonMonotone_expand, show (1 : ℝ) - 1 = 0 by norm_num,
    show (1 : ℝ) + 1 = 2 by norm_num, nonMonotoneS_apply nonMonotone_EY_0,
    nonMonotoneS_apply nonMonotone_EY_1, nonMonotoneS_apply nonMonotone_EY_2]
  norm_num

private lemma nonMonotone_jointProb_expand (ξ : BehaviourStrategySpace nonMonotoneGame)
    (i : Fin nonMonotoneGame.N) {y : ℝ} (hy : y ∈ nonMonotoneGame.EY) :
    nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) =
      (1 / 3 : ℝ) *
        (((if (-1 : ℝ) + (-1) = y then 6 / 8 else 0) +
            (if (-1 : ℝ) + 0 = y then 1 / 8 else 0) +
            (if (-1 : ℝ) + 1 = y then 1 / 8 else 0)) *
          singlePeriodStrategy nonMonotoneGame ξ i (-1) +
        ((if (0 : ℝ) + (-1) = y then 6 / 8 else 0) +
            (if (0 : ℝ) + 0 = y then 1 / 8 else 0) +
            (if (0 : ℝ) + 1 = y then 1 / 8 else 0)) *
          singlePeriodStrategy nonMonotoneGame ξ i 0 +
        ((if (1 : ℝ) + (-1) = y then 6 / 8 else 0) +
            (if (1 : ℝ) + 0 = y then 1 / 8 else 0) +
            (if (1 : ℝ) + 1 = y then 1 / 8 else 0)) *
          singlePeriodStrategy nonMonotoneGame ξ i 1) := by
  rw [singlePeriod_jointProb_eq nonMonotoneGame_isSinglePeriod ξ i hy]
  have hnu : nonMonotoneGame.nu i = 1 / 3 := by
    rcases nonMonotone_fin3_cases i with rfl | rfl | rfl <;> rfl
  rw [hnu]
  congr 1
  have hx_eq : ∀ x : ↥nonMonotoneGame.EX,
      (∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = y,
        ξ (nodeOfState nonMonotoneGame i) x * nonMonotoneGame.zeta z) =
      ((if x.1 + (-1) = y then (6 / 8 : ℝ) else 0) +
        (if x.1 + 0 = y then 1 / 8 else 0) +
        (if x.1 + 1 = y then 1 / 8 else 0)) *
        singlePeriodStrategy nonMonotoneGame ξ i x.1 := fun x ↦ by
    have hstep : ∀ z : ↥nonMonotoneGame.EZ,
        ξ (nodeOfState nonMonotoneGame i) x * nonMonotoneGame.zeta z =
        singlePeriodStrategy nonMonotoneGame ξ i x.1 *
          (if z.1 = -1 then 6 / 8 else 1 / 8) := fun z ↦ by
      rw [singlePeriodStrategy_apply ξ i x.2, nonMonotone_zeta_apply]
    simp_rw [hstep]
    rw [Finset.sum_filter,
      sum_coe_triple_real (rfl : nonMonotoneGame.EZ = {-1, 0, 1})
        (fun z ↦ if x.1 + z = y then
          singlePeriodStrategy nonMonotoneGame ξ i x.1 *
            (if z = -1 then (6 / 8 : ℝ) else 1 / 8) else 0)]
    norm_num; split_ifs <;> ring
  simp_rw [hx_eq]
  rw [sum_coe_triple_real (rfl : nonMonotoneGame.EX = {-1, 0, 1}) (fun x ↦
    ((if x + (-1) = y then (6 / 8 : ℝ) else 0) +
      (if x + 0 = y then 1 / 8 else 0) +
      (if x + 1 = y then 1 / 8 else 0)) * singlePeriodStrategy nonMonotoneGame ξ i x)]

private lemma nonMonotoneXi_joint_eq {i : Fin nonMonotoneGame.N} {x₀ : ↥nonMonotoneGame.EX}
    (hdir : nonMonotoneXi (nodeOfState nonMonotoneGame i) = diracSimplex x₀)
    {y : ℝ} (hy : y ∈ nonMonotoneGame.EY) :
    nonMonotoneGame.orderFlowJointProb nonMonotoneXi ⟨0, nonMonotoneGame.T_pos⟩ i
        (fun _ ↦ ⟨y, hy⟩) =
      (1 / 3 : ℝ) *
        ((if x₀.1 + (-1) = y then (6 / 8 : ℝ) else 0) +
          (if x₀.1 + 0 = y then 1 / 8 else 0) +
          (if x₀.1 + 1 = y then 1 / 8 else 0)) := by
  rw [singlePeriod_jointProb_dirac nonMonotoneGame_isSinglePeriod hdir hy]
  have hnu : nonMonotoneGame.nu i = 1 / 3 := by
    rcases nonMonotone_fin3_cases i with rfl | rfl | rfl <;> rfl
  simp_rw [nonMonotone_zeta_apply]
  rw [hnu, Finset.sum_filter,
    sum_coe_triple_real (rfl : nonMonotoneGame.EZ = {-1, 0, 1})
      (fun z ↦ if x₀.1 + z = y then (if z = -1 then (6 / 8 : ℝ) else 1 / 8) else 0)]
  norm_num

/-- **Example (`example:S_not_monotone`), existence**: `(nonMonotoneXi, nonMonotoneS)` is a
Kyle equilibrium of `nonMonotoneGame`. -/
theorem example_S_not_monotone_exists :
    nonMonotoneGame.IsKyleEquilibrium nonMonotoneXi nonMonotoneS := by
  have hsp := nonMonotoneGame_isSinglePeriod
  have hξ := nonMonotoneXi_mem_Xi
  have hS := nonMonotoneS_mem_PricingSet
  have hopt : ∀ ξ' ∈ Xi nonMonotoneGame,
      nonMonotoneGame.expectedUtility ξ' nonMonotoneS ≤
        nonMonotoneGame.expectedUtility nonMonotoneXi nonMonotoneS := by
    refine (singlePeriod_optimal_iff hsp hξ nonMonotoneS).2 fun i x hx hpos x' hx' ↦ ?_
    change x' ∈ ({-1, 0, 1} : Finset ℝ) at hx'
    rw [singlePeriodStrategy_apply _ i hx] at hpos
    rcases nonMonotone_fin3_cases i with rfl | rfl | rfl
    · have hx1 : x = 1 := by
        rw [nonMonotoneXi_node_0, diracSimplex_apply] at hpos
        by_contra hne; simp [Subtype.ext_iff, hne] at hpos
      subst hx1
      rcases split_mem_triple hx' with rfl | rfl | rfl <;>
        simp only [expectedNoisePrice_nonMonotoneS_neg_one, expectedNoisePrice_nonMonotoneS_zero,
          expectedNoisePrice_nonMonotoneS_one, nonMonotone_v_zero] <;> norm_num
    · have hx0 : x = 0 := by
        rw [nonMonotoneXi_node_1, diracSimplex_apply] at hpos
        by_contra hne; simp [Subtype.ext_iff, hne] at hpos
      subst hx0
      rcases split_mem_triple hx' with rfl | rfl | rfl <;>
        simp only [expectedNoisePrice_nonMonotoneS_neg_one, expectedNoisePrice_nonMonotoneS_zero,
          expectedNoisePrice_nonMonotoneS_one, nonMonotone_v_one] <;> norm_num
    · have hxm1 : x = -1 := by
        rw [nonMonotoneXi_node_2, diracSimplex_apply] at hpos
        by_contra hne; simp [Subtype.ext_iff, hne] at hpos
      subst hxm1
      rcases split_mem_triple hx' with rfl | rfl | rfl <;>
        simp only [expectedNoisePrice_nonMonotoneS_neg_one, expectedNoisePrice_nonMonotoneS_zero,
          expectedNoisePrice_nonMonotoneS_one, nonMonotone_v_two] <;> norm_num
  have hrat : nonMonotoneGame.IsRationalPricing nonMonotoneXi nonMonotoneS := by
    refine (singlePeriod_isRationalPricing_iff hsp _ _).2 ⟨hS, fun y hy _ ↦ ?_⟩
    have hm_eq : singlePeriodMarginalProb nonMonotoneGame nonMonotoneXi y =
        nonMonotoneGame.orderFlowJointProb nonMonotoneXi ⟨0, nonMonotoneGame.T_pos⟩ 0
          (fun _ ↦ ⟨y, hy⟩) +
        nonMonotoneGame.orderFlowJointProb nonMonotoneXi ⟨0, nonMonotoneGame.T_pos⟩ 1
          (fun _ ↦ ⟨y, hy⟩) +
        nonMonotoneGame.orderFlowJointProb nonMonotoneXi ⟨0, nonMonotoneGame.T_pos⟩ 2
          (fun _ ↦ ⟨y, hy⟩) := by
      rw [singlePeriodMarginalProb_apply _ hy, orderFlowMarginalProb_def, nonMonotone_sum_fin3]
    rw [nonMonotone_sum_fin3, hm_eq, nonMonotoneXi_joint_eq nonMonotoneXi_node_0 hy,
      nonMonotoneXi_joint_eq nonMonotoneXi_node_1 hy,
      nonMonotoneXi_joint_eq nonMonotoneXi_node_2 hy,
      nonMonotoneS_apply hy, nonMonotone_v_zero, nonMonotone_v_one, nonMonotone_v_two]
    rw [EY_def] at hy
    change y ∈ Finset.image₂ (· + ·) ({-1, 0, 1} : Finset ℝ) ({-1, 0, 1} : Finset ℝ) at hy
    rcases Finset.mem_image₂.1 hy with ⟨x₀, hx₀, z₀, hz₀, rfl⟩
    rcases split_mem_triple hx₀ with rfl | rfl | rfl <;>
      rcases split_mem_triple hz₀ with rfl | rfl | rfl <;>
      norm_num
  rw [isKyleEquilibrium_iff]
  exact ⟨hξ, hS, hopt, hrat⟩

/-- The equilibrium price function `nonMonotoneS` is strictly decreasing between `y = 0` and
`y = 1` (`3/4 < 13/16`). -/
theorem nonMonotoneS_decreasing :
    singlePeriodPrice nonMonotoneGame nonMonotoneS 1 <
      singlePeriodPrice nonMonotoneGame nonMonotoneS 0 := by
  rw [nonMonotoneS_apply nonMonotone_EY_1, nonMonotoneS_apply nonMonotone_EY_0]
  norm_num

private lemma nonMonotone_exists_pos_strategy {ξ : BehaviourStrategySpace nonMonotoneGame}
    (hξ : ξ ∈ Xi nonMonotoneGame) (i : Fin nonMonotoneGame.N) :
    ∃ x ∈ nonMonotoneGame.EX, 0 < singlePeriodStrategy nonMonotoneGame ξ i x := by
  by_contra hno; push Not at hno
  have hsum := sum_singlePeriodStrategy_eq_one hξ i
  have h0 : ∑ x ∈ nonMonotoneGame.EX, singlePeriodStrategy nonMonotoneGame ξ i x = 0 :=
    Finset.sum_eq_zero fun x hx ↦
      le_antisymm (hno x hx) (singlePeriodStrategy_nonneg hξ i x)
  linarith

private lemma nonMonotone_price_zero_bounds {ξ : BehaviourStrategySpace nonMonotoneGame}
    {S : PricingSpace nonMonotoneGame} (heq : nonMonotoneGame.IsKyleEquilibrium ξ S) :
    0 < singlePeriodPrice nonMonotoneGame S 0 ∧ singlePeriodPrice nonMonotoneGame S 0 < 1 := by
  have heq' := isKyleEquilibrium_iff.1 heq
  have hsp := nonMonotoneGame_isSinglePeriod
  have hy0 : (0 : ℝ) ∈ nonMonotoneGame.EY := nonMonotone_EY_0
  obtain ⟨x₁, hx₁, hpos₁⟩ := nonMonotone_exists_pos_strategy heq'.1 1
  have hnx₁ : -x₁ ∈ nonMonotoneGame.EZ := by
    change x₁ ∈ ({-1, 0, 1} : Finset ℝ) at hx₁
    rcases split_mem_triple hx₁ with rfl | rfl | rfl <;> simp [nonMonotoneGame]
  have hm0 : 0 < singlePeriodMarginalProb nonMonotoneGame ξ 0 :=
    (singlePeriodMarginalProb_pos_iff hsp heq'.1 0).2
      ⟨x₁, mem_activeOrders_iff.2 ⟨hx₁, 1, hpos₁⟩, -x₁, hnx₁, by ring⟩
  have hp : 0 < ξ (nodeOfState nonMonotoneGame 1) ⟨x₁, hx₁⟩ := by
    rwa [← singlePeriodStrategy_apply ξ 1 hx₁]
  constructor
  · have hid := singlePeriod_rationalPrice_sub_mul hsp heq'.2.2.2 hy0 hm0 0
    let f : Fin nonMonotoneGame.N → ↥nonMonotoneGame.EX → ↥nonMonotoneGame.EZ → ℝ :=
      fun i x z ↦ ξ (nodeOfState nonMonotoneGame i) x * nonMonotoneGame.zeta z *
        (nonMonotoneGame.v i - 0)
    have hnn : ∀ i x z, 0 ≤ f i x z := fun i x z ↦ mul_nonneg
      (mul_nonneg ((mem_Xi_iff_forall.1 heq'.1 _).1 x) (le_of_lt (nonMonotoneGame.zeta_pos z)))
      (sub_nonneg.2 (by
        rcases nonMonotone_fin3_cases i with rfl | rfl | rfl
        · rw [nonMonotone_v_zero]; norm_num
        · rw [nonMonotone_v_one]; norm_num
        · rw [nonMonotone_v_two]))
    have hterm : 0 < nonMonotoneGame.nu 1 * f 1 ⟨x₁, hx₁⟩ ⟨-x₁, hnx₁⟩ :=
      mul_pos (nonMonotoneGame.nu_pos 1) (mul_pos (mul_pos hp
        (nonMonotoneGame.zeta_pos ⟨-x₁, hnx₁⟩)) (by rw [nonMonotone_v_one]; norm_num))
    have h1 : f 1 ⟨x₁, hx₁⟩ ⟨-x₁, hnx₁⟩ ≤
        ∑ z : ↥nonMonotoneGame.EZ with x₁ + z.1 = 0, f 1 ⟨x₁, hx₁⟩ z :=
      Finset.single_le_sum (fun z _ ↦ hnn 1 ⟨x₁, hx₁⟩ z)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by ring⟩)
    have h2 : (∑ z : ↥nonMonotoneGame.EZ with x₁ + z.1 = 0, f 1 ⟨x₁, hx₁⟩ z) ≤
        ∑ x : ↥nonMonotoneGame.EX, ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, f 1 x z :=
      Finset.single_le_sum
        (f := fun x : ↥nonMonotoneGame.EX ↦ ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, f 1 x z)
        (fun x _ ↦ Finset.sum_nonneg fun z _ ↦ hnn 1 x z)
        (Finset.mem_univ (⟨x₁, hx₁⟩ : ↥nonMonotoneGame.EX))
    have h3 : nonMonotoneGame.nu 1 *
          (∑ x : ↥nonMonotoneGame.EX,
            ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, f 1 x z) ≤
        (singlePeriodPrice nonMonotoneGame S 0 - 0) *
          singlePeriodMarginalProb nonMonotoneGame ξ 0 := by
      rw [hid]
      exact Finset.single_le_sum
        (f := fun i ↦ nonMonotoneGame.nu i *
          ∑ x : ↥nonMonotoneGame.EX, ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, f i x z)
        (fun i _ ↦ mul_nonneg (le_of_lt (nonMonotoneGame.nu_pos i))
          (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z _ ↦ hnn i x z))
        (Finset.mem_univ 1)
    have hle := le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h2)
      (le_of_lt (nonMonotoneGame.nu_pos 1))) h3
    exact sub_pos.1 (pos_of_mul_pos_left (lt_of_lt_of_le hterm hle) (le_of_lt hm0))
  · have hid := singlePeriod_rationalPrice_sub_mul hsp heq'.2.2.2 hy0 hm0 1
    let f : Fin nonMonotoneGame.N → ↥nonMonotoneGame.EX → ↥nonMonotoneGame.EZ → ℝ :=
      fun i x z ↦ ξ (nodeOfState nonMonotoneGame i) x * nonMonotoneGame.zeta z *
        (nonMonotoneGame.v i - 1)
    have hnp : ∀ i x z, f i x z ≤ 0 := fun i x z ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ((mem_Xi_iff_forall.1 heq'.1 _).1 x) (le_of_lt (nonMonotoneGame.zeta_pos z)))
      (sub_nonpos.2 (by
        rcases nonMonotone_fin3_cases i with rfl | rfl | rfl
        · rw [nonMonotone_v_zero]
        · rw [nonMonotone_v_one]; norm_num
        · rw [nonMonotone_v_two]; norm_num))
    have hterm : 0 < nonMonotoneGame.nu 1 * (-f 1 ⟨x₁, hx₁⟩ ⟨-x₁, hnx₁⟩) :=
      mul_pos (nonMonotoneGame.nu_pos 1) (neg_pos.2 (mul_neg_of_pos_of_neg
        (mul_pos hp (nonMonotoneGame.zeta_pos ⟨-x₁, hnx₁⟩))
        (by rw [nonMonotone_v_one]; norm_num)))
    have h1 : -f 1 ⟨x₁, hx₁⟩ ⟨-x₁, hnx₁⟩ ≤
        ∑ z : ↥nonMonotoneGame.EZ with x₁ + z.1 = 0, -f 1 ⟨x₁, hx₁⟩ z :=
      Finset.single_le_sum (fun z _ ↦ neg_nonneg.2 (hnp 1 ⟨x₁, hx₁⟩ z))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by ring⟩)
    have h2 : (∑ z : ↥nonMonotoneGame.EZ with x₁ + z.1 = 0, -f 1 ⟨x₁, hx₁⟩ z) ≤
        ∑ x : ↥nonMonotoneGame.EX, ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, -f 1 x z :=
      Finset.single_le_sum
        (f := fun x : ↥nonMonotoneGame.EX ↦
          ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, -f 1 x z)
        (fun x _ ↦ Finset.sum_nonneg fun z _ ↦ neg_nonneg.2 (hnp 1 x z))
        (Finset.mem_univ (⟨x₁, hx₁⟩ : ↥nonMonotoneGame.EX))
    have h3 : nonMonotoneGame.nu 1 *
          (∑ x : ↥nonMonotoneGame.EX,
            ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, -f 1 x z) ≤
        ∑ i, nonMonotoneGame.nu i *
          ∑ x : ↥nonMonotoneGame.EX, ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, -f i x z :=
      Finset.single_le_sum
        (f := fun i ↦ nonMonotoneGame.nu i *
          ∑ x : ↥nonMonotoneGame.EX, ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, -f i x z)
        (fun i _ ↦ mul_nonneg (le_of_lt (nonMonotoneGame.nu_pos i))
          (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z _ ↦ neg_nonneg.2 (hnp i x z)))
        (Finset.mem_univ 1)
    have hneg_sum : (∑ i, nonMonotoneGame.nu i *
          ∑ x : ↥nonMonotoneGame.EX, ∑ z : ↥nonMonotoneGame.EZ with x.1 + z.1 = 0, -f i x z) =
        -((singlePeriodPrice nonMonotoneGame S 0 - 1) *
          singlePeriodMarginalProb nonMonotoneGame ξ 0) := by
      rw [hid]; simp only [Finset.sum_neg_distrib, mul_neg, f]
    have hmul_neg : (singlePeriodPrice nonMonotoneGame S 0 - 1) *
        singlePeriodMarginalProb nonMonotoneGame ξ 0 < 0 := by
      linarith [mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt (nonMonotoneGame.nu_pos 1))]
    exact sub_neg.1 (neg_of_mul_neg_left hmul_neg (le_of_lt hm0))

private lemma nonMonotone_unique_extremes {ξ : BehaviourStrategySpace nonMonotoneGame}
    {S : PricingSpace nonMonotoneGame} (heq : nonMonotoneGame.IsKyleEquilibrium ξ S) :
    singlePeriodStrategy nonMonotoneGame ξ 0 1 = 1 ∧
      singlePeriodStrategy nonMonotoneGame ξ 0 0 = 0 ∧
      singlePeriodStrategy nonMonotoneGame ξ 0 (-1) = 0 ∧
      singlePeriodStrategy nonMonotoneGame ξ 2 (-1) = 1 ∧
      singlePeriodStrategy nonMonotoneGame ξ 2 0 = 0 ∧
      singlePeriodStrategy nonMonotoneGame ξ 2 1 = 0 := by
  have heq' := isKyleEquilibrium_iff.1 heq
  have hopt := (singlePeriod_optimal_iff nonMonotoneGame_isSinglePeriod heq'.1 S).1 heq'.2.2.1
  have hvmin : nonMonotoneGame.vMin = 0 := by rw [vMin_def]; rfl
  have hvmax : nonMonotoneGame.vMax = 1 := by rw [vMax_def]; rfl
  have hS_range : ∀ y ∈ nonMonotoneGame.EY,
      0 ≤ singlePeriodPrice nonMonotoneGame S y ∧
        singlePeriodPrice nonMonotoneGame S y ≤ 1 := fun y hy ↦ by
    have h := singlePeriodPrice_mem_Icc heq'.2.1 hy; rwa [hvmin, hvmax] at h
  obtain ⟨hS0_gt, hS0_lt⟩ := nonMonotone_price_zero_bounds heq
  have hE1_lt : expectedNoisePrice nonMonotoneGame S 1 < 1 := by
    rw [expectedNoisePrice_nonMonotone_expand, show (1 : ℝ) - 1 = 0 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num]
    linarith [(hS_range 1 nonMonotone_EY_1).2, (hS_range 2 nonMonotone_EY_2).2]
  have hEm1_gt : 0 < expectedNoisePrice nonMonotoneGame S (-1) := by
    rw [expectedNoisePrice_nonMonotone_expand, show (-1 : ℝ) - 1 = -2 by norm_num,
      show (-1 : ℝ) + 1 = 0 by norm_num]
    linarith [(hS_range (-2) nonMonotone_EY_m2).1, (hS_range (-1) nonMonotone_EY_m1).1]
  have hE_ge0 : 0 ≤ expectedNoisePrice nonMonotoneGame S 1 := by
    have h := expectedNoisePrice_mem_Icc heq'.2.1 (by simp [nonMonotoneGame] : (1 : ℝ) ∈ _)
    linarith [h.1, hvmin]
  have hE_le1 : expectedNoisePrice nonMonotoneGame S (-1) ≤ 1 := by
    have h := expectedNoisePrice_mem_Icc heq'.2.1 (by simp [nonMonotoneGame] : (-1 : ℝ) ∈ _)
    linarith [h.2, hvmax]
  have hp0_0 : singlePeriodStrategy nonMonotoneGame ξ 0 0 = 0 := by
    by_contra hne
    have ho := hopt 0 0 (by simp [nonMonotoneGame])
      (lt_of_le_of_ne (singlePeriodStrategy_nonneg heq'.1 0 0) (Ne.symm hne)) 1
      (by simp [nonMonotoneGame])
    rw [nonMonotone_v_zero] at ho; linarith
  have hp0_m1 : singlePeriodStrategy nonMonotoneGame ξ 0 (-1) = 0 := by
    by_contra hne
    have ho := hopt 0 (-1) (by simp [nonMonotoneGame])
      (lt_of_le_of_ne (singlePeriodStrategy_nonneg heq'.1 0 (-1)) (Ne.symm hne)) 1
      (by simp [nonMonotoneGame])
    rw [nonMonotone_v_zero] at ho; linarith
  have hp0_1 : singlePeriodStrategy nonMonotoneGame ξ 0 1 = 1 := by
    have hsum := sum_singlePeriodStrategy_eq_one heq'.1 0
    rw [sum_triple_real (rfl : nonMonotoneGame.EX = {-1, 0, 1})] at hsum; linarith
  have hp2_0 : singlePeriodStrategy nonMonotoneGame ξ 2 0 = 0 := by
    by_contra hne
    have ho := hopt 2 0 (by simp [nonMonotoneGame])
      (lt_of_le_of_ne (singlePeriodStrategy_nonneg heq'.1 2 0) (Ne.symm hne)) (-1)
      (by simp [nonMonotoneGame])
    rw [nonMonotone_v_two] at ho; linarith
  have hp2_1 : singlePeriodStrategy nonMonotoneGame ξ 2 1 = 0 := by
    by_contra hne
    have ho := hopt 2 1 (by simp [nonMonotoneGame])
      (lt_of_le_of_ne (singlePeriodStrategy_nonneg heq'.1 2 1) (Ne.symm hne)) (-1)
      (by simp [nonMonotoneGame])
    rw [nonMonotone_v_two] at ho; linarith
  have hp2_m1 : singlePeriodStrategy nonMonotoneGame ξ 2 (-1) = 1 := by
    have hsum := sum_singlePeriodStrategy_eq_one heq'.1 2
    rw [sum_triple_real (rfl : nonMonotoneGame.EX = {-1, 0, 1})] at hsum; linarith
  exact ⟨hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1⟩

private lemma nonMonotone_ratPrice_eq {ξ : BehaviourStrategySpace nonMonotoneGame}
    {S : PricingSpace nonMonotoneGame} (heq : nonMonotoneGame.IsKyleEquilibrium ξ S)
    {y : ℝ} (hy : y ∈ nonMonotoneGame.EY) {num den : ℝ} (hden : 0 < den)
    (hm : singlePeriodMarginalProb nonMonotoneGame ξ y = den / 24)
    (hnum : nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 0
        (fun _ ↦ ⟨y, hy⟩) * 1 +
      nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 1
        (fun _ ↦ ⟨y, hy⟩) * (1 / 2) +
      nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 2
        (fun _ ↦ ⟨y, hy⟩) * 0 = num / 24) :
    singlePeriodPrice nonMonotoneGame S y = num / den := by
  have heq' := isKyleEquilibrium_iff.1 heq
  have hrat := ((singlePeriod_isRationalPricing_iff nonMonotoneGame_isSinglePeriod ξ S).1
    heq'.2.2.2).2 y hy (by rw [hm]; positivity)
  rw [hrat, nonMonotone_sum_fin3, nonMonotone_v_zero, nonMonotone_v_one, nonMonotone_v_two]
  have hsum_div :
      (nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 0 (fun _ ↦ ⟨y, hy⟩) /
          singlePeriodMarginalProb nonMonotoneGame ξ y) * 1 +
        (nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 1 (fun _ ↦ ⟨y, hy⟩) /
          singlePeriodMarginalProb nonMonotoneGame ξ y) * (1 / 2) +
        (nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 2 (fun _ ↦ ⟨y, hy⟩) /
          singlePeriodMarginalProb nonMonotoneGame ξ y) * 0 =
      (nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 0 (fun _ ↦ ⟨y, hy⟩) * 1 +
        nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 1 (fun _ ↦ ⟨y, hy⟩) *
          (1 / 2) +
        nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 2 (fun _ ↦ ⟨y, hy⟩) * 0) /
        singlePeriodMarginalProb nonMonotoneGame ξ y := by
    ring
  rw [hsum_div, hnum, hm]
  have hden0 : den ≠ 0 := ne_of_gt hden
  field_simp

private lemma nonMonotone_prices_formula {ξ : BehaviourStrategySpace nonMonotoneGame}
    {S : PricingSpace nonMonotoneGame} (heq : nonMonotoneGame.IsKyleEquilibrium ξ S) :
    let a1 := singlePeriodStrategy nonMonotoneGame ξ 1 1
    let a0 := singlePeriodStrategy nonMonotoneGame ξ 1 0
    let am1 := singlePeriodStrategy nonMonotoneGame ξ 1 (-1)
    singlePeriodPrice nonMonotoneGame S 2 = (1 + (1 / 2) * a1) / (1 + a1) ∧
      singlePeriodPrice nonMonotoneGame S 1 = (1 + (1 / 2) * (a1 + a0)) / (1 + a1 + a0) ∧
      singlePeriodPrice nonMonotoneGame S 0 =
        (6 + (1 / 2) * (6 * a1 + a0 + am1)) / (7 + 6 * a1 + a0 + am1) ∧
      singlePeriodPrice nonMonotoneGame S (-1) =
        ((1 / 2) * (6 * a0 + am1)) / (1 + 6 * a0 + am1) ∧
      singlePeriodPrice nonMonotoneGame S (-2) = am1 / (2 + 2 * am1) := by
  have heq' := isKyleEquilibrium_iff.1 heq
  obtain ⟨hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1⟩ := nonMonotone_unique_extremes heq
  have ha1_nn : 0 ≤ singlePeriodStrategy nonMonotoneGame ξ 1 1 :=
    singlePeriodStrategy_nonneg heq'.1 1 1
  have ha0_nn : 0 ≤ singlePeriodStrategy nonMonotoneGame ξ 1 0 :=
    singlePeriodStrategy_nonneg heq'.1 1 0
  have ham1_nn : 0 ≤ singlePeriodStrategy nonMonotoneGame ξ 1 (-1) :=
    singlePeriodStrategy_nonneg heq'.1 1 (-1)
  have hmarg : ∀ (y : ℝ) (hy : y ∈ nonMonotoneGame.EY),
      singlePeriodMarginalProb nonMonotoneGame ξ y =
        nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 0 (fun _ ↦ ⟨y, hy⟩) +
        nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 1 (fun _ ↦ ⟨y, hy⟩) +
        nonMonotoneGame.orderFlowJointProb ξ ⟨0, nonMonotoneGame.T_pos⟩ 2 (fun _ ↦ ⟨y, hy⟩) :=
    fun y hy ↦ by
      rw [singlePeriodMarginalProb_apply _ hy, orderFlowMarginalProb_def, nonMonotone_sum_fin3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine nonMonotone_ratPrice_eq heq nonMonotone_EY_2 (by linarith) ?_ ?_
    · rw [hmarg 2 nonMonotone_EY_2]
      simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
    · simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
  · refine nonMonotone_ratPrice_eq heq nonMonotone_EY_1 (by linarith) ?_ ?_
    · rw [hmarg 1 nonMonotone_EY_1]
      simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
    · simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
  · refine nonMonotone_ratPrice_eq heq nonMonotone_EY_0 (by linarith) ?_ ?_
    · rw [hmarg 0 nonMonotone_EY_0]
      simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
    · simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
  · refine nonMonotone_ratPrice_eq heq nonMonotone_EY_m1 (by linarith) ?_ ?_
    · rw [hmarg (-1) nonMonotone_EY_m1]
      simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
    · simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
  · have hS2m := nonMonotone_ratPrice_eq heq nonMonotone_EY_m2 (by linarith :
        0 < 6 + 6 * singlePeriodStrategy nonMonotoneGame ξ 1 (-1))
      (num := 3 * singlePeriodStrategy nonMonotoneGame ξ 1 (-1)) ?_ ?_
    · rw [hS2m]; field_simp; ring
    · rw [hmarg (-2) nonMonotone_EY_m2]
      simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring
    · simp only [nonMonotone_jointProb_expand, hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1]
      norm_num; ring

/-- **Example (`example:S_not_monotone`), uniqueness**: every Kyle equilibrium `(ξ, S)` of
`nonMonotoneGame` has `ξ(1) = δ₁`, `ξ(1/2) = δ₀`, `ξ(0) = δ_{-1}`, and `S(-2) = 0`,
`S(-1) = 3/7`, `S(0) = 13/16`, `S(1) = 3/4`, `S(2) = 1`, hence `S(1) < S(0)`. -/
theorem example_S_not_monotone_unique {ξ : BehaviourStrategySpace nonMonotoneGame}
    {S : PricingSpace nonMonotoneGame} (heq : nonMonotoneGame.IsKyleEquilibrium ξ S) :
    singlePeriodStrategy nonMonotoneGame ξ 0 1 = 1 ∧
      singlePeriodStrategy nonMonotoneGame ξ 0 0 = 0 ∧
      singlePeriodStrategy nonMonotoneGame ξ 0 (-1) = 0 ∧
      singlePeriodStrategy nonMonotoneGame ξ 1 0 = 1 ∧
      singlePeriodStrategy nonMonotoneGame ξ 1 1 = 0 ∧
      singlePeriodStrategy nonMonotoneGame ξ 1 (-1) = 0 ∧
      singlePeriodStrategy nonMonotoneGame ξ 2 (-1) = 1 ∧
      singlePeriodStrategy nonMonotoneGame ξ 2 0 = 0 ∧
      singlePeriodStrategy nonMonotoneGame ξ 2 1 = 0 ∧
      singlePeriodPrice nonMonotoneGame S (-2) = 0 ∧
      singlePeriodPrice nonMonotoneGame S (-1) = 3 / 7 ∧
      singlePeriodPrice nonMonotoneGame S 0 = 13 / 16 ∧
      singlePeriodPrice nonMonotoneGame S 1 = 3 / 4 ∧
      singlePeriodPrice nonMonotoneGame S 2 = 1 ∧
      singlePeriodPrice nonMonotoneGame S 1 < singlePeriodPrice nonMonotoneGame S 0 := by
  have heq' := isKyleEquilibrium_iff.1 heq
  have hopt := (singlePeriod_optimal_iff nonMonotoneGame_isSinglePeriod heq'.1 S).1 heq'.2.2.1
  obtain ⟨hp0_1, hp0_0, hp0_m1, hp2_m1, hp2_0, hp2_1⟩ := nonMonotone_unique_extremes heq
  obtain ⟨hS2, hS1, hS0, hSm1, hSm2⟩ := nonMonotone_prices_formula heq
  set a1 := singlePeriodStrategy nonMonotoneGame ξ 1 1
  set a0 := singlePeriodStrategy nonMonotoneGame ξ 1 0
  set am1 := singlePeriodStrategy nonMonotoneGame ξ 1 (-1)
  have ha1_nn : 0 ≤ a1 := singlePeriodStrategy_nonneg heq'.1 1 1
  have ha0_nn : 0 ≤ a0 := singlePeriodStrategy_nonneg heq'.1 1 0
  have ham1_nn : 0 ≤ am1 := singlePeriodStrategy_nonneg heq'.1 1 (-1)
  have hsum_a : am1 + a0 + a1 = 1 := by
    have hsum := sum_singlePeriodStrategy_eq_one heq'.1 1
    rw [sum_triple_real (rfl : nonMonotoneGame.EX = {-1, 0, 1})] at hsum; exact hsum
  have hS2_gt : (1 / 2 : ℝ) < singlePeriodPrice nonMonotoneGame S 2 := by
    rw [hS2, lt_div_iff₀ (by linarith : 0 < 1 + a1)]; linarith
  have hS1_gt : (1 / 2 : ℝ) < singlePeriodPrice nonMonotoneGame S 1 := by
    rw [hS1, lt_div_iff₀ (by linarith : 0 < 1 + a1 + a0)]; linarith
  have hS0_gt : (1 / 2 : ℝ) < singlePeriodPrice nonMonotoneGame S 0 := by
    rw [hS0, lt_div_iff₀ (by linarith : 0 < 7 + 6 * a1 + a0 + am1)]; linarith
  have hE1_gt : (1 / 2 : ℝ) < expectedNoisePrice nonMonotoneGame S 1 := by
    rw [expectedNoisePrice_nonMonotone_expand, show (1 : ℝ) - 1 = 0 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num]; linarith
  have ha1 : a1 = 0 := by
    by_contra hne
    have ho := hopt 1 1 (by simp [nonMonotoneGame]) (lt_of_le_of_ne ha1_nn (Ne.symm hne)) 0
      (by simp [nonMonotoneGame])
    rw [nonMonotone_v_one] at ho; linarith
  have hS0_lt : singlePeriodPrice nonMonotoneGame S 0 < 1 := by
    rw [hS0, div_lt_one (by linarith : 0 < 7 + 6 * a1 + a0 + am1)]; linarith
  have hSm1_lt : singlePeriodPrice nonMonotoneGame S (-1) < 1 / 2 := by
    rw [hSm1, div_lt_iff₀ (by linarith : 0 < 1 + 6 * a0 + am1)]; linarith
  have hSm2_le : singlePeriodPrice nonMonotoneGame S (-2) ≤ 1 / 4 := by
    rw [hSm2, div_le_iff₀ (by linarith : 0 < 2 + 2 * am1)]; linarith
  have hEm1_lt : expectedNoisePrice nonMonotoneGame S (-1) < 1 / 2 := by
    rw [expectedNoisePrice_nonMonotone_expand, show (-1 : ℝ) - 1 = -2 by norm_num,
      show (-1 : ℝ) + 1 = 0 by norm_num]; linarith
  have ham1 : am1 = 0 := by
    by_contra hne
    have ho := hopt 1 (-1) (by simp [nonMonotoneGame]) (lt_of_le_of_ne ham1_nn (Ne.symm hne)) 0
      (by simp [nonMonotoneGame])
    rw [nonMonotone_v_one] at ho; linarith
  have ha0 : a0 = 1 := by linarith
  rw [ha1] at hS2 hS1 hS0
  rw [ha0] at hS1 hS0 hSm1
  rw [ham1] at hS0 hSm1 hSm2
  norm_num at hS2 hS1 hS0 hSm1 hSm2
  exact ⟨hp0_1, hp0_0, hp0_m1, ha0, ha1, ham1, hp2_m1, hp2_0, hp2_1,
    hSm2, hSm1, hS0, hS1, hS2, by linarith⟩

end ExampleSNotMonotone

end Papers.arxiv_2312_00904
