module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Zaborniak, Ulrike Stege, "Discrete
   quadratic model QUBO solution landscapes", arXiv:2305.00568,
   https://arxiv.org/abs/2305.00568. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00568.Defs
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Properties of One-Hot and Domain-Wall Encodings

This module formalizes the structural encoding properties established in Section 2 and Table 1
of *Discrete quadratic model QUBO solution landscapes* (`arXiv:2305.00568`):

- **One-hot encoding** (Section 2.1): faithful encoding bijection
  `(Fin k → Fin l) ≃ {x // IsOHValid x}`, valid/invalid solution counts (`l ^ k` and
  `2 ^ (k * l) - l ^ k`), maximum penalty `k * (l - 1)^2` (for `l ≥ 2`), and separation of valid
  solutions (`hammingDist x y ≥ 2` for distinct valid `x, y`).
- **Domain-wall encoding** (Section 2.2): faithful encoding bijection
  `(Fin k → Fin l) ≃ {x // IsDWValid x}` (for `l ≥ 1`), valid/invalid solution counts (`l ^ k` and
  `2 ^ (k * (l - 1)) - l ^ k`), identity `dwDomainWalls x i = dwRegPenaltyNat x i + 1` (Eq. 23),
  maximum penalty `k * ⌊(l - 1) / 2⌋`, valid-neighbor degree bounds `k ≤ deg_S(x) ≤ 2k`
  (for `l ≥ 2`), connectedness of the valid solution graph, and existence of invalid 1-local
  neighbors for every valid solution when `l ≥ 4`.
-/

public section

namespace Papers.arxiv_2305_00568

open Finset Function
open scoped BigOperators

/-! ### One-hot encoding properties (Section 2.1, Table 1) -/

/-- Every one-hot encoded discrete assignment is valid. -/
theorem ohEncode_isOHValid {k l : ℕ} (d : Fin k → Fin l) : IsOHValid (ohEncode d) := by
  rw [isOHValid_iff]
  intro i
  rw [ohRegSum_eq_card]
  have hfilt : (Finset.univ.filter fun α : Fin l ↦ ohEncode d (i, α) = true) = {d i} := by
    ext α
    simp [ohEncode_apply, eq_comm]
  rw [hfilt, Finset.card_singleton]

theorem ohPenalty_ohEncode {k l : ℕ} (d : Fin k → Fin l) : ohPenalty (ohEncode d) = 0 :=
  ohPenalty_eq_zero_iff.mpr (ohEncode_isOHValid d)

/-- On valid one-hot solutions, the QUBO energy equals the DQM objective and is independent of
the penalty parameter `γ` (Section 2.1 & Section 3). -/
theorem ohEnergy_ohEncode {k l : ℕ} (M : DQM k l) (γ : ℝ) (d : Fin k → Fin l) :
    ohEnergy M γ (ohEncode d) = dqmEval M d := by
  rw [ohEnergy_of_valid M γ (ohEncode_isOHValid d), ohCost_ohEncode]

/-- Decode a valid one-hot vector back to a discrete assignment `Fin k → Fin l`. -/
noncomputable def ohDecode {k l : ℕ} (x : OHVec k l) (hx : IsOHValid x) : Fin k → Fin l :=
  fun i ↦
    have hcard : #{α : Fin l | x (i, α) = true} = 1 := by
      rw [← ohRegSum_eq_card, isOHValid_iff.mp hx i]
    (Finset.card_eq_one.mp hcard).choose

private theorem ohDecode_spec {k l : ℕ} {x : OHVec k l} (hx : IsOHValid x) (i : Fin k) :
    (Finset.univ.filter fun α : Fin l ↦ x (i, α) = true) = {ohDecode x hx i} := by
  unfold ohDecode
  have hcard : #{α : Fin l | x (i, α) = true} = 1 := by
    rw [← ohRegSum_eq_card, isOHValid_iff.mp hx i]
  exact (Finset.card_eq_one.mp hcard).choose_spec

theorem ohEncode_ohDecode {k l : ℕ} {x : OHVec k l} (hx : IsOHValid x) :
    ohEncode (ohDecode x hx) = x := by
  funext ⟨i, α⟩
  have hspec := Finset.ext_iff.mp (ohDecode_spec hx i) α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hspec
  rw [ohEncode_apply]
  cases h : x (i, α)
  · rw [h] at hspec
    simp only [Bool.false_eq_true, false_iff] at hspec
    rw [decide_eq_false_iff_not]
    exact Ne.symm hspec
  · rw [h] at hspec
    simp only [true_iff] at hspec
    rw [decide_eq_true_eq]
    exact hspec.symm

theorem ohDecode_ohEncode {k l : ℕ} (d : Fin k → Fin l) :
    ohDecode (ohEncode d) (ohEncode_isOHValid d) = d := by
  funext i
  have hspec := ohDecode_spec (ohEncode_isOHValid d) i
  have hfilt : (Finset.univ.filter fun α : Fin l ↦ ohEncode d (i, α) = true) = {d i} := by
    ext α
    simp [ohEncode_apply, eq_comm]
  rw [hfilt] at hspec
  exact Finset.singleton_injective hspec.symm

/-- Bijection between discrete assignments `Fin k → Fin l` and valid one-hot vectors
(Section 2.1). -/
noncomputable def ohValidEquiv (k l : ℕ) :
    (Fin k → Fin l) ≃ {x : OHVec k l // IsOHValid x} where
  toFun d := ⟨ohEncode d, ohEncode_isOHValid d⟩
  invFun x := ohDecode x.1 x.2
  left_inv := ohDecode_ohEncode
  right_inv x := Subtype.ext (ohEncode_ohDecode x.2)

/-- Total number of one-hot binary solution vectors is `2 ^ (k * l)` (Table 1). -/
theorem card_ohVec (k l : ℕ) : Fintype.card (OHVec k l) = 2 ^ (k * l) := by
  change Fintype.card (Fin k × Fin l → Bool) = 2 ^ (k * l)
  simp

/-- Number of valid one-hot solutions is `l ^ k` (Section 2.1, Table 1). -/
theorem card_ohValid (k l : ℕ) : #{x : OHVec k l | IsOHValid x} = l ^ k := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (ohValidEquiv k l)]
  simp

/-- Number of invalid one-hot solutions is `2 ^ (k * l) - l ^ k` (Section 2.1, Table 1). -/
theorem card_ohInvalid (k l : ℕ) : #{x : OHVec k l | ¬IsOHValid x} = 2 ^ (k * l) - l ^ k := by
  have hadd : #{x : OHVec k l | IsOHValid x} + #{x : OHVec k l | ¬IsOHValid x} =
      Fintype.card (OHVec k l) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [card_ohValid, card_ohVec] at hadd
  omega

/-- Valid one-hot solutions exist whenever `l ≥ 1`. -/
theorem ohValidFinset_nonempty {k l : ℕ} (hl : 1 ≤ l) :
    (validFinset (@ohPenalty k l)).Nonempty := by
  refine ⟨ohEncode fun _ ↦ ⟨0, hl⟩, mem_validFinset.mpr (ohPenalty_ohEncode _)⟩

/-- Invalid one-hot solutions exist whenever `k ≥ 1` (e.g., the all-zeros vector). -/
theorem ohInvalidFinset_nonempty {k l : ℕ} (hk : 1 ≤ k) :
    (invalidFinset (@ohPenalty k l)).Nonempty := by
  refine ⟨fun _ ↦ false, mem_invalidFinset.mpr ?_⟩
  rw [ne_eq, ohPenalty_eq_zero_iff, isOHValid_iff]
  push Not
  refine ⟨⟨0, hk⟩, ?_⟩
  have h0 : ohRegSum (fun _ : Fin k × Fin l ↦ false) ⟨0, hk⟩ = 0 := by
    rw [ohRegSum_eq_zero_iff]
    intro α; rfl
  omega

/-- Maximum one-hot penalty bound `H_{OH}^P(x) ≤ k (l - 1)^2` for `l ≥ 2` (Section 2.1, Table 1). -/
theorem ohPenalty_le_max {k l : ℕ} (hl : 2 ≤ l) (x : OHVec k l) :
    ohPenalty x ≤ (k : ℝ) * ((l : ℝ) - 1) ^ 2 := by
  rw [ohPenalty_eq_sum_ohRegSum]
  calc
    ∑ i : Fin k, ((ohRegSum x i : ℝ) - 1) ^ 2
      ≤ ∑ _i : Fin k, ((l : ℝ) - 1) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : (ohRegSum x i : ℝ) ≤ l := Nat.cast_le.mpr (ohRegSum_le x i)
        have hnonneg : (0 : ℝ) ≤ ohRegSum x i := Nat.cast_nonneg _
        have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
        nlinarith
    _ = (k : ℝ) * ((l : ℝ) - 1) ^ 2 := by simp

/-- The all-ones vector attains the maximum one-hot penalty `k (l - 1)^2` (Section 2.1). -/
theorem ohPenalty_allTrue {k l : ℕ} :
    ohPenalty (fun _ : Fin k × Fin l ↦ true) = (k : ℝ) * ((l : ℝ) - 1) ^ 2 := by
  rw [ohPenalty_eq_sum_ohRegSum]
  have hreg : ∀ i : Fin k, ohRegSum (fun _ : Fin k × Fin l ↦ true) i = l := by
    intro i
    rw [ohRegSum_eq_card]
    simp
  simp [hreg]

/-- Distinct valid one-hot solutions have Hamming distance at least 2; in particular, no two
valid one-hot solutions are adjacent (`hammingDist x y ≠ 1`; Section 2.1, Table 1). -/
theorem ohValid_hammingDist_ne_one {k l : ℕ} {x y : OHVec k l}
    (hx : IsOHValid x) (hy : IsOHValid y) : hammingDist x y ≠ 1 := by
  intro hdist
  obtain ⟨⟨i, α⟩, hne, _⟩ := hammingDist_eq_one_iff.mp hdist
  have hy_eq : update x (i, α) (!x (i, α)) = y :=
    update_not_eq_of_hammingDist_le_one (le_of_eq hdist) hne
  have hx1 : ohRegSum x i = 1 := isOHValid_iff.mp hx i
  have hy1 : ohRegSum y i = 1 := isOHValid_iff.mp hy i
  rw [← hy_eq] at hy1
  cases hxa : x (i, α)
  · simp only [hxa, Bool.not_false] at hy1
    rw [ohRegSum_update_false x i α hxa, hx1] at hy1
    omega
  · simp only [hxa, Bool.not_true] at hy1
    have hsum := ohRegSum_update_true x i α hxa
    rw [hx1, hy1] at hsum
    omega

theorem ohValid_two_le_hammingDist {k l : ℕ} {x y : OHVec k l}
    (hx : IsOHValid x) (hy : IsOHValid y) (hxy : x ≠ y) : 2 ≤ hammingDist x y := by
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
  have hne1 : hammingDist x y ≠ 1 := ohValid_hammingDist_ne_one hx hy
  omega

/-! ### Domain-wall encoding properties (Section 2.2, Table 1) -/

/-- Every domain-wall encoded discrete assignment is valid. -/
theorem dwEncode_isDWValid {k l : ℕ} (d : Fin k → Fin l) : IsDWValid (dwEncode d) := by
  rw [isDWValid_iff]
  intro i α β hαβ hβ
  rw [dwEncode_apply, decide_eq_true_eq] at hβ ⊢
  exact lt_of_le_of_lt hαβ hβ

theorem dwPenalty_dwEncode {k l : ℕ} (d : Fin k → Fin l) : dwPenalty (dwEncode d) = 0 :=
  dwPenalty_eq_zero_iff.mpr (dwEncode_isDWValid d)

/-- On valid domain-wall solutions, the QUBO energy equals the DQM objective and is independent
of the penalty parameter `γ` (Section 2.2 & Section 3). -/
theorem dwEnergy_dwEncode {k l : ℕ} (M : DQM k l) (γ : ℝ) (d : Fin k → Fin l) :
    dwEnergy M γ (dwEncode d) = dqmEval M d := by
  rw [dwEnergy_of_valid M γ (dwEncode_isDWValid d), dwCost_dwEncode]

/-- Decode a valid domain-wall vector (for `l ≥ 1`) by counting `1`-bits in each register. -/
def dwDecode {k l : ℕ} (hl : 1 ≤ l) (x : DWVec k l) : Fin k → Fin l :=
  fun i ↦ ⟨#{α : Fin (l - 1) | x (i, α) = true}, by
    have hle : #{α : Fin (l - 1) | x (i, α) = true} ≤ l - 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega⟩

theorem dwEncode_dwDecode {k l : ℕ} (hl : 1 ≤ l) {x : DWVec k l} (hx : IsDWValid x) :
    dwEncode (dwDecode hl x) = x := by
  funext ⟨i, α⟩
  rw [dwEncode_apply]
  have hvalid := isDWValid_iff.mp hx i
  cases hxa : x (i, α)
  · rw [decide_eq_false_iff_not]
    dsimp only [dwDecode]
    intro hlt
    have hsub : (Finset.univ.filter fun β : Fin (l - 1) ↦ x (i, β) = true) ⊆
        Finset.univ.filter fun β : Fin (l - 1) ↦ β.val < α.val := by
      intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      by_contra hge
      have hαβ : α ≤ β := Nat.le_of_not_lt hge
      have htrue := hvalid α β hαβ hβ
      rw [hxa] at htrue
      exact Bool.false_ne_true htrue
    have hcard_le := Finset.card_le_card hsub
    have hlt_card : #{β : Fin (l - 1) | β.val < α.val} ≤ α.val := by
      calc
        #{β : Fin (l - 1) | β.val < α.val}
          = #((Finset.univ.filter fun β : Fin (l - 1) ↦ β.val < α.val).image Fin.val) :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ #(Finset.range α.val) := by
            refine Finset.card_le_card fun n hn ↦ ?_
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
            rcases hn with ⟨β, hβ, rfl⟩
            exact Finset.mem_range.mpr hβ
        _ = α.val := Finset.card_range α.val
    omega
  · rw [decide_eq_true_eq]
    dsimp only [dwDecode]
    have hsub : (Finset.univ.filter fun β : Fin (l - 1) ↦ β.val ≤ α.val) ⊆
        Finset.univ.filter fun β : Fin (l - 1) ↦ x (i, β) = true := by
      intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      exact hvalid β α hβ hxa
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : #{β : Fin (l - 1) | β.val ≤ α.val} = α.val + 1 := by
      have himg : (Finset.univ.filter fun β : Fin (l - 1) ↦ β.val ≤ α.val).image Fin.val =
          Finset.range (α.val + 1) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨β, hβ, rfl⟩; omega
        · intro hn
          exact ⟨⟨n, by omega⟩, by dsimp; omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    omega

theorem dwDecode_dwEncode {k l : ℕ} (hl : 1 ≤ l) (d : Fin k → Fin l) :
    dwDecode hl (dwEncode d) = d := by
  funext i
  apply Fin.ext
  dsimp only [dwDecode]
  have himg : (Finset.univ.filter fun α : Fin (l - 1) ↦ dwEncode d (i, α) = true).image Fin.val =
      Finset.range (d i).val := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      dwEncode_apply, decide_eq_true_eq, Finset.mem_range]
    constructor
    · rintro ⟨α, hα, rfl⟩; exact hα
    · intro hn
      exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Bijection between discrete assignments `Fin k → Fin l` and valid domain-wall vectors
(for `l ≥ 1`; Section 2.2). -/
def dwValidEquiv {k l : ℕ} (hl : 1 ≤ l) :
    (Fin k → Fin l) ≃ {x : DWVec k l // IsDWValid x} where
  toFun d := ⟨dwEncode d, dwEncode_isDWValid d⟩
  invFun x := dwDecode hl x.1
  left_inv := dwDecode_dwEncode hl
  right_inv x := Subtype.ext (dwEncode_dwDecode hl x.2)

/-- Total number of domain-wall binary solution vectors is `2 ^ (k * (l - 1))` (Table 1). -/
theorem card_dwVec (k l : ℕ) : Fintype.card (DWVec k l) = 2 ^ (k * (l - 1)) := by
  change Fintype.card (Fin k × Fin (l - 1) → Bool) = 2 ^ (k * (l - 1))
  simp

/-- Number of valid domain-wall solutions is `l ^ k` for `l ≥ 1` (Section 2.2, Table 1). -/
theorem card_dwValid {k l : ℕ} (hl : 1 ≤ l) : #{x : DWVec k l | IsDWValid x} = l ^ k := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (dwValidEquiv hl)]
  simp

/-- Number of invalid domain-wall solutions is `2 ^ (k * (l - 1)) - l ^ k` for `l ≥ 1`
(Section 2.2, Table 1). -/
theorem card_dwInvalid {k l : ℕ} (hl : 1 ≤ l) :
    #{x : DWVec k l | ¬IsDWValid x} = 2 ^ (k * (l - 1)) - l ^ k := by
  have hadd : #{x : DWVec k l | IsDWValid x} + #{x : DWVec k l | ¬IsDWValid x} =
      Fintype.card (DWVec k l) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [card_dwValid hl, card_dwVec] at hadd
  omega

/-- Savings in invalid solutions of domain-wall vs one-hot encoding (Discussion, line 616). -/
theorem card_ohInvalid_sub_dwInvalid {k l : ℕ} (hl : 1 ≤ l) :
    #{x : OHVec k l | ¬IsOHValid x} - #{x : DWVec k l | ¬IsDWValid x} =
      2 ^ (k * l) - 2 ^ (k * (l - 1)) := by
  rw [card_ohInvalid, card_dwInvalid hl]
  have hle1 : l ^ k ≤ 2 ^ (k * (l - 1)) := by
    rw [← card_dwValid hl, ← card_dwVec]
    exact Finset.card_filter_le _ _
  have hle2 : 2 ^ (k * (l - 1)) ≤ 2 ^ (k * l) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left k (Nat.sub_le l 1))
  omega

/-- Valid domain-wall solutions exist whenever `l ≥ 1`. -/
theorem dwValidFinset_nonempty {k l : ℕ} (hl : 1 ≤ l) :
    (validFinset (@dwPenalty k l)).Nonempty := by
  refine ⟨dwEncode fun _ ↦ ⟨0, hl⟩, mem_validFinset.mpr (dwPenalty_dwEncode _)⟩

/-- Invalid domain-wall solutions exist whenever `k ≥ 1` and `l ≥ 3`. -/
theorem dwInvalidFinset_nonempty {k l : ℕ} (hk : 1 ≤ k) (hl : 3 ≤ l) :
    (invalidFinset (@dwPenalty k l)).Nonempty := by
  refine ⟨fun p ↦ decide (p.2.val = 1), mem_invalidFinset.mpr ?_⟩
  rw [ne_eq, dwPenalty_eq_zero_iff, isDWValid_iff]
  push Not
  refine ⟨⟨0, hk⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp, ?_, ?_⟩ <;> simp

/-- For `l ≤ 2`, every domain-wall vector is valid (`S' = ∅`). -/
theorem isDWValid_of_le_two {k l : ℕ} (hl : l ≤ 2) (x : DWVec k l) : IsDWValid x := by
  rw [isDWValid_iff]
  intro i α β hαβ hβ
  have heq : α = β := Fin.ext (by omega)
  rwa [heq]

/-! ### Domain-wall count identity and maximum penalty (Section 2.2, Table 1, Eq. 23) -/

/-- Telescoping sum `∑_{α=0}^{l-1} (b_{i,α-1} - b_{i,α}) = 1` for `l ≥ 1`. -/
private theorem sum_dwSubvar_eq_one {k l : ℕ} (hl : 1 ≤ l) (x : DWVec k l) (i : Fin k) :
    ∑ α : Fin l, dwSubvar x i α = 1 := by
  let g : ℕ → ℝ := fun j ↦ if h : j < l then dwSubvar x i ⟨j, h⟩ else 0
  have haux : ∀ m : ℕ, (hm : m < l) →
      (∑ j ∈ Finset.range (m + 1), g j) = 1 - bitVal (dwCurrBit x i ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [Finset.sum_range_one]
      simp only [g, hm, ↓reduceDIte, dwSubvar_eq]
      rw [dwPrevBit_of_zero x i (α := ⟨0, hm⟩) rfl, bitVal_true]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [g, hm, ↓reduceDIte, dwSubvar_eq]
      have hpos : 0 < (⟨m + 1, hm⟩ : Fin l).val := Nat.succ_pos m
      have hlt : (⟨m, by omega⟩ : Fin l).val < l - 1 := by dsimp; omega
      have hprev : dwPrevBit x i ⟨m + 1, hm⟩ = dwCurrBit x i ⟨m, by omega⟩ := by
        rw [dwPrevBit_of_pos _ _ hpos, dwCurrBit_of_lt _ _ hlt]
        rfl
      rw [hprev]
      ring
  have hl_eq : (l - 1) + 1 = l := by omega
  have h1 := haux (l - 1) (by omega)
  rw [dwCurrBit_of_last _ _ rfl, bitVal_false, sub_zero] at h1
  calc
    ∑ α : Fin l, dwSubvar x i α
      = ∑ α : Fin l, g α.val := Finset.sum_congr rfl fun α _ ↦ by simp [g, α.isLt]
    _ = ∑ j ∈ Finset.range l, g j := Fin.sum_univ_eq_sum_range g l
    _ = ∑ j ∈ Finset.range ((l - 1) + 1), g j := by rw [hl_eq]
    _ = 1 := h1

/-- Exact identity relating domain-wall count `N_i` and register penalty `N_i - 1`
(Section 2.2, line 197 & Eq. 23, line 459). -/
theorem dwDomainWalls_eq_penalty_add_one {k l : ℕ} (hl : 1 ≤ l) (x : DWVec k l) (i : Fin k) :
    dwDomainWalls x i = dwRegPenaltyNat x i + 1 := by
  have htele := sum_dwSubvar_eq_one hl x i
  have hsplit : ∑ α : Fin l, dwSubvar x i α =
      (dwDomainWalls x i : ℝ) -
        (#{α : Fin l | dwPrevBit x i α = false ∧ dwCurrBit x i α = true} : ℝ) := by
    rw [dwDomainWalls_eq_card, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [dwSubvar_eq]
    cases dwPrevBit x i α <;> cases dwCurrBit x i α <;> norm_num
  have hcard_eq : #{α : Fin l | dwPrevBit x i α = false ∧ dwCurrBit x i α = true} =
      dwRegPenaltyNat x i := by
    rw [dwRegPenaltyNat_eq_card]
    refine Finset.card_bij (fun α hα ↦ ⟨α.val, by
      have hcurr := (Finset.mem_filter.mp hα).2.2
      by_contra hge
      have hlast : α.val = l - 1 := by omega
      rw [dwCurrBit_of_last _ _ hlast] at hcurr
      exact Bool.false_ne_true hcurr⟩) ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      have hlt : α.val < l - 1 := by
        by_contra hge
        have hlast : α.val = l - 1 := by omega
        rw [dwCurrBit_of_last _ _ hlast] at hα
        exact Bool.false_ne_true hα.2
      have hcurr : x (i, ⟨α.val, hlt⟩) = true := by
        simpa [dwCurrBit_of_lt _ _ hlt] using hα.2
      have hprev : dwRegPrevBit x i ⟨α.val, hlt⟩ = false := by
        by_cases h0 : 0 < α.val
        · rw [dwRegPrevBit_of_pos _ _ h0]
          simpa [dwPrevBit_of_pos _ _ h0] using hα.1
        · rw [dwPrevBit_of_zero _ _ (by omega)] at hα
          exact absurd hα.1.symm Bool.false_ne_true
      exact ⟨hprev, hcurr⟩
    · intro α₁ _ α₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      refine ⟨⟨β.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcurr : dwCurrBit x i ⟨β.val, by omega⟩ = true := by
        rw [dwCurrBit_of_lt _ _ β.isLt]
        exact hβ.2
      have hprev : dwPrevBit x i ⟨β.val, by omega⟩ = false := by
        by_cases h0 : 0 < β.val
        · have h0' : 0 < (⟨β.val, by omega⟩ : Fin l).val := h0
          rw [dwPrevBit_of_pos _ _ h0']
          simpa [dwRegPrevBit_of_pos _ _ h0] using hβ.1
        · rw [dwRegPrevBit_of_zero _ _ (by omega)] at hβ
          exact absurd hβ.1.symm Bool.false_ne_true
      exact ⟨hprev, hcurr⟩
  rw [hcard_eq] at hsplit
  have hreal : (dwDomainWalls x i : ℝ) = ((dwRegPenaltyNat x i + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_injective hreal

theorem dwRegPenalty_eq_domainWalls_sub_one {k l : ℕ} (hl : 1 ≤ l) (x : DWVec k l) (i : Fin k) :
    dwRegPenalty x i = (dwDomainWalls x i : ℝ) - 1 := by
  rw [dwRegPenalty_eq_nat, dwDomainWalls_eq_penalty_add_one hl x i]
  push_cast
  ring

/-- Register-level maximum domain-wall penalty: at most `⌊(l - 1) / 2⌋` upward transitions
(Section 2.2, Table 1). -/
theorem dwRegPenaltyNat_le_div_two {k l : ℕ} (x : DWVec k l) (i : Fin k) :
    dwRegPenaltyNat x i ≤ (l - 1) / 2 := by
  rw [dwRegPenaltyNat_eq_card]
  set S : Finset (Fin (l - 1)) :=
    Finset.univ.filter fun α ↦ dwRegPrevBit x i α = false ∧ x (i, α) = true
  have hpos : ∀ α ∈ S, 0 < α.val := by
    intro α hα
    have hprev := (Finset.mem_filter.mp hα).2.1
    by_contra h0
    rw [dwRegPrevBit_of_zero _ _ (by omega)] at hprev
    exact Bool.false_ne_true hprev.symm
  let f : Fin (l - 1) → Fin (l - 1) := fun α ↦ ⟨α.val - 1, by omega⟩
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro α hα himg
    rcases Finset.mem_image.mp himg with ⟨β, hβ, rfl⟩
    have hβpos : 0 < β.val := hpos β hβ
    have hβprev := (Finset.mem_filter.mp hβ).2.1
    rw [dwRegPrevBit_of_pos _ _ hβpos] at hβprev
    have hαtrue := (Finset.mem_filter.mp hα).2.2
    exact Bool.false_ne_true (hβprev.symm.trans hαtrue)
  have hinj : Set.InjOn f S := by
    intro α₁ hα₁ α₂ hα₂ heq
    have h1 := hpos α₁ hα₁
    have h2 := hpos α₂ hα₂
    have hval : α₁.val - 1 = α₂.val - 1 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  have hcard_img : #(S.image f) = #S := Finset.card_image_of_injOn hinj
  have hcard_union : #(S ∪ S.image f) = #S + #S := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_img]
  have hle_univ : #(S ∪ S.image f) ≤ l - 1 := by
    calc
      #(S ∪ S.image f) ≤ #(Finset.univ : Finset (Fin (l - 1))) :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = l - 1 := by simp
  omega

/-- Global maximum domain-wall penalty `H_{DW}^P(x) ≤ k ⌊(l - 1) / 2⌋` (Section 2.2, Table 1). -/
theorem dwPenalty_le_max {k l : ℕ} (x : DWVec k l) :
    dwPenalty x ≤ (k : ℝ) * (((l - 1) / 2 : ℕ) : ℝ) := by
  rw [dwPenalty_eq_sum_reg]
  calc
    ∑ i : Fin k, dwRegPenalty x i
      ≤ ∑ _i : Fin k, (((l - 1) / 2 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [dwRegPenalty_eq_nat]
        exact Nat.cast_le.mpr (dwRegPenaltyNat_le_div_two x i)
    _ = (k : ℝ) * (((l - 1) / 2 : ℕ) : ℝ) := by simp

/-- The alternating vector `0, 1, 0, 1, ...` attains the maximum domain-wall penalty
`k ⌊(l - 1) / 2⌋` (Section 2.2, Table 1). -/
theorem dwPenalty_alternating {k l : ℕ} :
    dwPenalty (fun p : Fin k × Fin (l - 1) ↦ decide (p.2.val % 2 = 1)) =
      (k : ℝ) * (((l - 1) / 2 : ℕ) : ℝ) := by
  rw [dwPenalty_eq_sum_reg]
  have hreg : ∀ i : Fin k,
      dwRegPenaltyNat (fun p : Fin k × Fin (l - 1) ↦ decide (p.2.val % 2 = 1)) i =
        (l - 1) / 2 := by
    intro i
    rw [dwRegPenaltyNat_eq_card, ← Finset.card_range ((l - 1) / 2)]
    refine Finset.card_bij (fun (α : Fin (l - 1)) _ ↦ (α.val - 1) / 2) ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hα
      rw [Finset.mem_range]
      have hαlt : α.val < l - 1 := α.isLt
      omega
    · intro α₁ hα₁ α₂ hα₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hα₁ hα₂
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨2 * m + 1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos : 0 < 2 * m + 1 := by omega
      rw [dwRegPrevBit_of_pos _ _ hpos]
      constructor
      · simp only [decide_eq_false_iff_not]
        omega
      · simp only [decide_eq_true_eq]
        omega
  simp [dwRegPenalty_eq_nat, hreg]

/-! ### Domain-wall valid-solution connectivity (Section 2.2, Table 1) -/

/-- Flipping bit `(i, α)` of `dwEncode d` stays valid iff `α` is immediately to the left or right
of the domain wall `d i` (i.e., `α = d i` or `α + 1 = d i`). -/
theorem isDWValid_update_dwEncode_iff {k l : ℕ} (d : Fin k → Fin l)
    (i : Fin k) (α : Fin (l - 1)) :
    IsDWValid (update (dwEncode d) (i, α) (!(dwEncode d (i, α)))) ↔
      α.val = (d i).val ∨ α.val + 1 = (d i).val := by
  rw [isDWValid_iff]
  constructor
  · intro h
    by_cases hlt : α.val < (d i).val
    · right
      by_contra hne
      have hlt2 : α.val + 1 < (d i).val := by omega
      have hbd : α.val + 1 < l - 1 := by omega
      let β : Fin (l - 1) := ⟨α.val + 1, hbd⟩
      have hβne : (i, β) ≠ (i, α) := fun heq ↦ by
        have := congrArg (fun p : Fin k × Fin (l - 1) ↦ p.2.val) heq
        dsimp [β] at this
        omega
      have hβtrue : update (dwEncode d) (i, α) (!(dwEncode d (i, α))) (i, β) = true := by
        rw [update_of_ne hβne, dwEncode_apply, decide_eq_true_eq]
        exact hlt2
      have hαtrue := h i α β (Fin.mk_le_mk.mpr (by omega)) hβtrue
      rw [update_self, dwEncode_apply] at hαtrue
      simp [hlt] at hαtrue
    · left
      by_contra hne
      have hgt : (d i).val < α.val := by omega
      have hpos : 0 < α.val := by omega
      let γ : Fin (l - 1) := ⟨α.val - 1, by omega⟩
      have hγne : (i, γ) ≠ (i, α) := fun heq ↦ by
        have := congrArg (fun p : Fin k × Fin (l - 1) ↦ p.2.val) heq
        dsimp [γ] at this
        omega
      have hαtrue : update (dwEncode d) (i, α) (!(dwEncode d (i, α))) (i, α) = true := by
        rw [update_self, dwEncode_apply]
        simp [hlt]
      have hγtrue := h i γ α (Fin.mk_le_mk.mpr (by omega)) hαtrue
      rw [update_of_ne hγne, dwEncode_apply, decide_eq_true_eq] at hγtrue
      dsimp [γ] at hγtrue
      omega
  · intro hor j β γ hβγ hγ
    by_cases hji : j = i
    · subst hji
      rcases hor with heq | heq
      · have hflip : (!dwEncode d (j, α)) = true := by
          rw [dwEncode_apply]; simp [heq]
        by_cases hβα : β = α
        · subst hβα; rw [update_self, hflip]
        · rw [update_of_ne (by simp [hβα]), dwEncode_apply, decide_eq_true_eq]
          by_cases hγα : γ = α
          · subst hγα
            have hlt : β.val < γ.val := lt_of_le_of_ne hβγ (fun h ↦ hβα (Fin.ext h))
            omega
          · rw [update_of_ne (by simp [hγα]), dwEncode_apply, decide_eq_true_eq] at hγ
            exact lt_of_le_of_lt hβγ hγ
      · have hflip : (!dwEncode d (j, α)) = false := by
          rw [dwEncode_apply]; simp [show α.val < (d j).val by omega]
        have hγα : γ ≠ α := by
          intro h; subst h; rw [update_self, hflip] at hγ; exact Bool.false_ne_true hγ
        rw [update_of_ne (by simp [hγα]), dwEncode_apply, decide_eq_true_eq] at hγ
        have hβα : β ≠ α := by
          intro h; subst h; omega
        rw [update_of_ne (by simp [hβα]), dwEncode_apply, decide_eq_true_eq]
        exact lt_of_le_of_lt hβγ hγ
    · have hne1 : (j, β) ≠ (i, α) := fun h ↦ hji (congrArg Prod.fst h)
      have hne2 : (j, γ) ≠ (i, α) := fun h ↦ hji (congrArg Prod.fst h)
      rw [update_of_ne hne1]
      rw [update_of_ne hne2] at hγ
      exact isDWValid_iff.mp (dwEncode_isDWValid d) j β γ hβγ hγ

/-- Every valid domain-wall solution (for `l ≥ 2`) has between `k` and `2k` valid 1-local
neighbors (Section 2.2, line 205). -/
theorem card_dwValid_neighbors_bounds {k l : ℕ} (hl : 2 ≤ l) {x : DWVec k l} (hx : IsDWValid x) :
    k ≤ #{y : DWVec k l | IsDWValid y ∧ hammingDist x y = 1} ∧
      #{y : DWVec k l | IsDWValid y ∧ hammingDist x y = 1} ≤ 2 * k := by
  have hl1 : 1 ≤ l := by omega
  let d := dwDecode hl1 x
  have hxeq : x = dwEncode d := (dwEncode_dwDecode hl1 hx).symm
  rw [hxeq]
  let S_idx : Finset (Fin k × Fin (l - 1)) :=
    Finset.univ.filter fun p ↦ p.2.val = (d p.1).val ∨ p.2.val + 1 = (d p.1).val
  have hbij : #{y : DWVec k l | IsDWValid y ∧ hammingDist (dwEncode d) y = 1} = #S_idx := by
    refine Finset.card_bij
      (fun y hy ↦ (hammingDist_eq_one_iff.mp (Finset.mem_filter.mp hy).2.2).choose) ?_ ?_ ?_
    · intro y hy
      have hmem := (Finset.mem_filter.mp hy).2
      have hspec := (hammingDist_eq_one_iff.mp hmem.2).choose_spec
      set p := (hammingDist_eq_one_iff.mp hmem.2).choose
      have hy_eq : update (dwEncode d) p (!(dwEncode d p)) = y :=
        update_not_eq_of_hammingDist_le_one (le_of_eq hmem.2) hspec.1
      have hval : IsDWValid (update (dwEncode d) (p.1, p.2) (!(dwEncode d (p.1, p.2)))) := by
        simpa [hy_eq] using hmem.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ p, (isDWValid_update_dwEncode_iff d p.1 p.2).mp hval⟩
    · intro y₁ hy₁ y₂ hy₂ hchoose
      have h1 := (Finset.mem_filter.mp hy₁).2.2
      have h2 := (Finset.mem_filter.mp hy₂).2.2
      have hs1 := (hammingDist_eq_one_iff.mp h1).choose_spec
      have hs2 := (hammingDist_eq_one_iff.mp h2).choose_spec
      have eq1 : update (dwEncode d) _ (!(dwEncode d _)) = y₁ :=
        update_not_eq_of_hammingDist_le_one (le_of_eq h1) hs1.1
      have eq2 : update (dwEncode d) _ (!(dwEncode d _)) = y₂ :=
        update_not_eq_of_hammingDist_le_one (le_of_eq h2) hs2.1
      rw [← eq1, ← eq2, hchoose]
    · intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      let y := update (dwEncode d) p (!(dwEncode d p))
      have hdist : hammingDist (dwEncode d) y = 1 :=
        hammingDist_update_of_ne (by simp)
      have hval : IsDWValid y :=
        (isDWValid_update_dwEncode_iff d p.1 p.2).mpr hcond
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hval, hdist⟩, ?_⟩
      have hspec := (hammingDist_eq_one_iff.mp hdist).choose_spec
      set q := (hammingDist_eq_one_iff.mp hdist).choose
      by_contra hqp
      have heq : dwEncode d q = y q := by
        simp [y, update_of_ne hqp]
      exact hspec.1 heq
  rw [hbij]
  have hsum : #S_idx =
      ∑ i : Fin k, #{α : Fin (l - 1) | α.val = (d i).val ∨ α.val + 1 = (d i).val} := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsum]
  constructor
  · calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, #{α : Fin (l - 1) | α.val = (d i).val ∨ α.val + 1 = (d i).val} := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr ?_
        by_cases h0 : (d i).val = 0
        · refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0.symm⟩⟩
        · refine ⟨⟨(d i).val - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp; omega)⟩⟩
  · calc
      ∑ i : Fin k, #{α : Fin (l - 1) | α.val = (d i).val ∨ α.val + 1 = (d i).val}
        ≤ ∑ _i : Fin k, 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsub :
              (Finset.univ.filter fun α : Fin (l - 1) ↦
                α.val = (d i).val ∨ α.val + 1 = (d i).val).image Fin.val ⊆
              {(d i).val, (d i).val - 1} := by
            intro n hn
            rcases Finset.mem_image.mp hn with ⟨α, hα, rfl⟩
            rcases (Finset.mem_filter.mp hα).2 with h | h
            · simp [h]
            · simp [show α.val = (d i).val - 1 by omega]
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      _ = 2 * k := by simp [Nat.mul_comm]

/-- For `k ≥ 1` and `l ≥ 2`, every valid domain-wall solution has at least one valid 1-local
neighbor. -/
theorem exists_dwValid_neighbor {k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l)
    {x : DWVec k l} (hx : IsDWValid x) :
    ∃ y : DWVec k l, IsDWValid y ∧ hammingDist x y = 1 := by
  have hpos : 0 < #{y : DWVec k l | IsDWValid y ∧ hammingDist x y = 1} :=
    lt_of_lt_of_le (by omega) (card_dwValid_neighbors_bounds hl hx).1
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

/-- For `k ≥ 1` and `l ≥ 4`, every valid domain-wall solution has at least one invalid 1-local
neighbor. (This fails for `l = 2` and `l = 3`.) -/
theorem exists_dwInvalid_neighbor {k l : ℕ} (hk : 1 ≤ k) (hl : 4 ≤ l)
    {x : DWVec k l} (hx : IsDWValid x) :
    ∃ y : DWVec k l, ¬IsDWValid y ∧ hammingDist x y = 1 := by
  have hl1 : 1 ≤ l := by omega
  let d := dwDecode hl1 x
  have hxeq : x = dwEncode d := (dwEncode_dwDecode hl1 hx).symm
  rw [hxeq]
  let i0 : Fin k := ⟨0, hk⟩
  by_cases hle : (d i0).val ≤ 1
  · let α : Fin (l - 1) := ⟨2, by omega⟩
    refine ⟨update (dwEncode d) (i0, α) (!(dwEncode d (i0, α))), ?_,
      hammingDist_update_of_ne (by simp)⟩
    rw [isDWValid_update_dwEncode_iff]
    dsimp [α]
    omega
  · let α : Fin (l - 1) := ⟨0, by omega⟩
    refine ⟨update (dwEncode d) (i0, α) (!(dwEncode d (i0, α))), ?_,
      hammingDist_update_of_ne (by simp)⟩
    rw [isDWValid_update_dwEncode_iff]
    dsimp [α]
    omega

/-- Any function on valid domain-wall vectors that is locally constant across valid Hamming-1
edges is globally constant on all valid domain-wall vectors (connectedness of the valid
domain-wall graph; Discussion & Theorem 6 proof). -/
theorem dwValid_const_of_adj_eq {k l : ℕ} (hl : 1 ≤ l) {f : DWVec k l → ℝ}
    (hadj : ∀ x y : DWVec k l, IsDWValid x → IsDWValid y → hammingDist x y = 1 → f x = f y)
    {x y : DWVec k l} (hx : IsDWValid x) (hy : IsDWValid y) :
    f x = f y := by
  have hstep : ∀ (d : Fin k → Fin l) (i : Fin k) (v : Fin l),
      f (dwEncode d) = f (dwEncode (update d i v)) := by
    intro d i v
    have hinc : ∀ (n : ℕ) (d' : Fin k → Fin l),
        (hbd : (d' i).val + n < l) →
        f (dwEncode d') = f (dwEncode (update d' i ⟨(d' i).val + n, hbd⟩)) := by
      intro n
      induction n with
      | zero =>
        intro d' hbd
        have heq : update d' i ⟨(d' i).val + 0, hbd⟩ = d' := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [update_of_ne hj]
        rw [heq]
      | succ n ih =>
        intro d' hbd
        let d1 := update d' i ⟨(d' i).val + 1, by omega⟩
        have hstep1 : dwEncode d1 =
            update (dwEncode d') (i, ⟨(d' i).val, by omega⟩)
              (!(dwEncode d' (i, ⟨(d' i).val, by omega⟩))) := by
          funext ⟨j, α⟩
          by_cases hji : j = i
          · subst hji
            by_cases hα : α = ⟨(d' j).val, by omega⟩
            · subst hα
              rw [update_self, dwEncode_apply, dwEncode_apply]
              simp [d1]
            · have hne : (j, α) ≠ (j, ⟨(d' j).val, by omega⟩) := fun h ↦
                hα (congrArg Prod.snd h)
              rw [update_of_ne hne, dwEncode_apply, dwEncode_apply]
              have hvalne : α.val ≠ (d' j).val := fun h ↦ hα (Fin.ext h)
              simp only [d1, update_self]
              congr 1
              exact propext ⟨by omega, by omega⟩
          · have hne : (j, α) ≠ (i, ⟨(d' i).val, by omega⟩) := fun h ↦
              hji (congrArg Prod.fst h)
            rw [update_of_ne hne, dwEncode_apply, dwEncode_apply]
            simp [d1, update_of_ne hji]
        have hdist1 : hammingDist (dwEncode d') (dwEncode d1) = 1 := by
          rw [hstep1]
          exact hammingDist_update_of_ne (by simp)
        have hf1 : f (dwEncode d') = f (dwEncode d1) :=
          hadj _ _ (dwEncode_isDWValid d') (dwEncode_isDWValid d1) hdist1
        have hbd1 : (d1 i).val + n < l := by
          dsimp [d1]; simp; omega
        have hf2 := ih d1 hbd1
        have heq : update d1 i ⟨(d1 i).val + n, hbd1⟩ =
            update d' i ⟨(d' i).val + (n + 1), hbd⟩ := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [d1, update_self]
            exact Fin.ext (by dsimp; omega)
          · simp [d1, update_of_ne hj]
        rw [heq] at hf2
        exact hf1.trans hf2
    by_cases hle : (d i).val ≤ v.val
    · have hbd : (d i).val + (v.val - (d i).val) < l := by omega
      have h := hinc (v.val - (d i).val) d hbd
      have hv : (⟨(d i).val + (v.val - (d i).val), hbd⟩ : Fin l) = v := Fin.ext (by dsimp; omega)
      rwa [hv] at h
    · let d2 := update d i v
      have hle2 : (d2 i).val ≤ (d i).val := by simp [d2]; omega
      have hbd : (d2 i).val + ((d i).val - (d2 i).val) < l := by omega
      have h := hinc ((d i).val - (d2 i).val) d2 hbd
      have hv : update d2 i ⟨(d2 i).val + ((d i).val - (d2 i).val), hbd⟩ = d := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [d2, update_self]
          exact Fin.ext (by dsimp; omega)
        · simp [d2, update_of_ne hj]
      rw [hv] at h
      exact h.symm
  -- Move register by register from `dwDecode hl x` to `dwDecode hl y`.
  let dx := dwDecode hl x
  let dy := dwDecode hl y
  have haux : ∀ m : ℕ, (hm : m ≤ k) →
      f (dwEncode dx) =
        f (dwEncode fun i : Fin k ↦ if i.val < m then dy i else dx i) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [ih (by omega)]
      let dm : Fin k → Fin l := fun i ↦ if i.val < m then dy i else dx i
      let idx : Fin k := ⟨m, by omega⟩
      have h1 := hstep dm idx (dy idx)
      have heq : update dm idx (dy idx) =
          fun i : Fin k ↦ if i.val < m + 1 then dy i else dx i := by
        funext i
        by_cases hi : i = idx
        · subst hi
          simp [idx]
        · rw [update_of_ne hi]
          have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
          dsimp [dm]
          by_cases hlt : i.val < m
          · have hlt' : i.val < m + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬(i.val < m + 1) := by omega
            simp [hlt, hlt']
      rwa [heq] at h1
  have hfinal := haux k le_rfl
  have hdy : (fun i : Fin k ↦ if i.val < k then dy i else dx i) = dy := by
    funext i; simp [i.isLt]
  rw [hdy, dwEncode_dwDecode hl hx, dwEncode_dwDecode hl hy] at hfinal
  exact hfinal

end Papers.arxiv_2305_00568
