module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Inverse Optimization under the Weighted Span Objective

Core types, extended-real interval bounds, cost and reciprocal-weight sums, weighted span,
feasibility/optimality predicates (for single and multiple cost functions), canonical parametric
deviation vectors `canonDev` ($p_{[\delta,\Delta \mid \ell, u \mid w]}$), and min-cost oracles for
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for inverse
optimization II: weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.scaleBot`, `Papers.arxiv_2302_13414.scaleTop`,
  `Papers.arxiv_2302_13414.botLe`, `Papers.arxiv_2302_13414.leTop`,
  `Papers.arxiv_2302_13414.botLeTop`, `Papers.arxiv_2302_13414.inBound`,
  `Papers.arxiv_2302_13414.clampBound`: extended-real bound comparisons (`WithBot ℝ` and
  `WithTop ℝ`) and box clamping.
- `Papers.arxiv_2302_13414.setCost`, `Papers.arxiv_2302_13414.invWeightSum`,
  `Papers.arxiv_2302_13414.wNormInv`, `Papers.arxiv_2302_13414.HasIntReciprocalWeights`,
  `Papers.arxiv_2302_13414.wNormInvNat`: set costs and reciprocal weight measures.
- `Papers.arxiv_2302_13414.weightedSpan`: weighted span
  $\max_{s \in S} w(s)p(s) - \min_{s \in S} w(s)p(s)$ on nonempty finite ground sets.
- `Papers.arxiv_2302_13414.IsOptimalMember`, `Papers.arxiv_2302_13414.IsFeasibleDeviation`,
  `Papers.arxiv_2302_13414.IsMultiFeasibleDeviation`,
  `Papers.arxiv_2302_13414.IsOptimalDeviation`,
  `Papers.arxiv_2302_13414.IsMultiOptimalDeviation`, `Papers.arxiv_2302_13414.canonDev`,
  `Papers.arxiv_2302_13414.IsMinOracle`: inverse optimization problem predicates, canonical
  two-parameter deviation vector, and underlying optimization oracle.

## Source correspondence

- `main_part_2.tex`, Section 1 (`sec:intro`, *Problem formulation*,
  lines 195–211): `setCost`, `invWeightSum`, `wNormInv`, `weightedSpan`, `IsOptimalMember`,
  `IsFeasibleDeviation`, `IsMultiFeasibleDeviation`, `IsOptimalDeviation`,
  `IsMultiOptimalDeviation`, `IsMinOracle`.
- `main_part_2.tex`, Section 2 (`sec:specdev`, lines 233–245):
  `canonDev`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Extended-real bounds and clamping -/

section Bounds

/-- Scale a `WithBot ℝ` lower bound by a real scalar `r` (preserving `⊥`). -/
def scaleBot (r : ℝ) : WithBot ℝ → WithBot ℝ := WithBot.map (r * ·)

/-- Scale a `WithTop ℝ` upper bound by a real scalar `r` (preserving `⊤`). -/
def scaleTop (r : ℝ) : WithTop ℝ → WithTop ℝ := WithTop.map (r * ·)

lemma scaleBot_def (r : ℝ) (l : WithBot ℝ) : scaleBot r l = WithBot.map (r * ·) l := rfl

lemma scaleTop_def (r : ℝ) (u : WithTop ℝ) : scaleTop r u = WithTop.map (r * ·) u := rfl

@[simp, grind =] lemma scaleBot_bot (r : ℝ) : scaleBot r ⊥ = ⊥ := rfl
@[simp, grind =] lemma scaleBot_coe (r a : ℝ) :
    scaleBot r (a : WithBot ℝ) = ((r * a : ℝ) : WithBot ℝ) := rfl
@[simp, grind =] lemma scaleTop_top (r : ℝ) : scaleTop r ⊤ = ⊤ := rfl
@[simp, grind =] lemma scaleTop_coe (r b : ℝ) :
    scaleTop r (b : WithTop ℝ) = ((r * b : ℝ) : WithTop ℝ) := rfl

/-- Predicate `l ≤ x` between a `WithBot ℝ` lower bound and a real number `x`. -/
def botLe (l : WithBot ℝ) (x : ℝ) : Prop := l ≤ (x : WithBot ℝ)

/-- Predicate `x ≤ u` between a real number `x` and a `WithTop ℝ` upper bound. -/
def leTop (x : ℝ) (u : WithTop ℝ) : Prop := (x : WithTop ℝ) ≤ u

/-- Predicate `l ≤ u` between a `WithBot ℝ` lower bound and a `WithTop ℝ` upper bound. -/
def botLeTop (l : WithBot ℝ) (u : WithTop ℝ) : Prop :=
  match l, u with
  | ⊥, _ => True
  | _, ⊤ => True
  | (a : ℝ), (b : ℝ) => a ≤ b

/-- Predicate `l ≤ x ≤ u` for a real value `x`. -/
def inBound (l : WithBot ℝ) (u : WithTop ℝ) (x : ℝ) : Prop := botLe l x ∧ leTop x u

/-- Clamp a real value `x` to the interval `[l, u]` (`WithBot ℝ` to `WithTop ℝ`). -/
def clampBound (l : WithBot ℝ) (u : WithTop ℝ) (x : ℝ) : ℝ :=
  match l, u with
  | ⊥, ⊤ => x
  | (a : ℝ), ⊤ => max a x
  | ⊥, (b : ℝ) => min x b
  | (a : ℝ), (b : ℝ) => max a (min x b)

lemma botLe_def (l : WithBot ℝ) (x : ℝ) : botLe l x = (l ≤ (x : WithBot ℝ)) := rfl
lemma leTop_def (x : ℝ) (u : WithTop ℝ) : leTop x u = ((x : WithTop ℝ) ≤ u) := rfl
lemma inBound_def (l : WithBot ℝ) (u : WithTop ℝ) (x : ℝ) :
    inBound l u x = (botLe l x ∧ leTop x u) := rfl

@[simp] lemma botLe_bot (x : ℝ) : botLe ⊥ x := bot_le
@[simp, grind =] lemma botLe_coe (a x : ℝ) : botLe (a : WithBot ℝ) x ↔ a ≤ x := WithBot.coe_le_coe
@[simp] lemma leTop_top (x : ℝ) : leTop x ⊤ := le_top
@[simp, grind =] lemma leTop_coe (x b : ℝ) : leTop x (b : WithTop ℝ) ↔ x ≤ b := WithTop.coe_le_coe

@[simp] lemma botLeTop_bot (u : WithTop ℝ) : botLeTop ⊥ u := by cases u <;> trivial
@[simp] lemma botLeTop_top (l : WithBot ℝ) : botLeTop l ⊤ := by cases l <;> trivial
@[simp, grind =] lemma botLeTop_coe_coe (a b : ℝ) :
    botLeTop (a : WithBot ℝ) (b : WithTop ℝ) ↔ a ≤ b := Iff.rfl

@[simp, grind =] lemma inBound_iff {l : WithBot ℝ} {u : WithTop ℝ} {x : ℝ} :
    inBound l u x ↔ botLe l x ∧ leTop x u := Iff.rfl

@[simp, grind =] lemma clampBound_bot_top (x : ℝ) : clampBound ⊥ ⊤ x = x := rfl
@[simp, grind =] lemma clampBound_coe_top (a x : ℝ) :
    clampBound (a : WithBot ℝ) ⊤ x = max a x := rfl
@[simp, grind =] lemma clampBound_bot_coe (b x : ℝ) :
    clampBound ⊥ (b : WithTop ℝ) x = min x b := rfl
@[simp, grind =] lemma clampBound_coe_coe (a b x : ℝ) :
    clampBound (a : WithBot ℝ) (b : WithTop ℝ) x = max a (min x b) := rfl

/-- When `l ≤ u`, `clampBound l u x` lies in `[l, u]`. -/
theorem inBound_clampBound {l : WithBot ℝ} {u : WithTop ℝ} (hlu : botLeTop l u) (x : ℝ) :
    inBound l u (clampBound l u x) := by
  induction l with
  | bot =>
    induction u with
    | top => simp
    | coe b => simp
  | coe a =>
    induction u with
    | top => simp
    | coe b =>
      simp only [botLeTop_coe_coe] at hlu
      simp [max_le hlu (min_le_right x b)]

/-- If `y ∈ [l, u]`, then `l ≤ u`. -/
theorem botLeTop_of_inBound {l : WithBot ℝ} {u : WithTop ℝ} {y : ℝ}
    (hy : inBound l u y) : botLeTop l u := by
  induction l with
  | bot => simp
  | coe a =>
    induction u with
    | top => simp
    | coe b =>
      simp only [inBound_iff, botLe_coe, leTop_coe] at hy
      exact hy.1.trans hy.2

/-- If `x ∈ [l, u]`, clamping leaves `x` unchanged. -/
theorem clampBound_eq_self_of_inBound {l : WithBot ℝ} {u : WithTop ℝ} {x : ℝ}
    (hx : inBound l u x) : clampBound l u x = x := by
  induction l with
  | bot =>
    induction u with
    | top => rfl
    | coe b => simp_all
  | coe a =>
    induction u with
    | top => simp_all
    | coe b =>
      simp only [inBound_iff, botLe_coe, leTop_coe] at hx
      simp [min_eq_left hx.2, max_eq_right hx.1]

/-- If `y ≤ x` and `y ∈ [l, u]`, then `y ≤ clampBound l u x`. -/
theorem le_clampBound_of_inBound_of_le {l : WithBot ℝ} {u : WithTop ℝ} {x y : ℝ}
    (hy : inBound l u y) (hyx : y ≤ x) : y ≤ clampBound l u x := by
  induction l with
  | bot =>
    induction u with
    | top => exact hyx
    | coe b =>
      simp only [inBound_iff, botLe_bot, true_and, leTop_coe] at hy
      simp [le_min hyx hy]
  | coe a =>
    induction u with
    | top =>
      simp only [inBound_iff, botLe_coe, leTop_top, and_true] at hy
      exact le_max_of_le_right hyx
    | coe b =>
      simp only [inBound_iff, botLe_coe, leTop_coe] at hy
      exact le_max_of_le_right (le_min hyx hy.2)

/-- If `x ≤ y` and `y ∈ [l, u]`, then `clampBound l u x ≤ y`. -/
theorem clampBound_le_of_inBound_of_le {l : WithBot ℝ} {u : WithTop ℝ} {x y : ℝ}
    (hy : inBound l u y) (hxy : x ≤ y) : clampBound l u x ≤ y := by
  induction l with
  | bot =>
    induction u with
    | top => exact hxy
    | coe b => exact min_le_of_left_le hxy
  | coe a =>
    induction u with
    | top =>
      simp only [inBound_iff, botLe_coe, leTop_top, and_true] at hy
      exact max_le hy hxy
    | coe b =>
      simp only [inBound_iff, botLe_coe, leTop_coe] at hy
      exact max_le hy.1 (min_le_of_left_le hxy)

/-- If `botLe l x`, then `clampBound l u x ≤ x`. -/
theorem clampBound_le_of_botLe {l : WithBot ℝ} {u : WithTop ℝ} {x : ℝ}
    (hlx : botLe l x) : clampBound l u x ≤ x := by
  induction l with
  | bot =>
    induction u with
    | top => exact le_rfl
    | coe b => exact min_le_left x b
  | coe a =>
    simp only [botLe_coe] at hlx
    induction u with
    | top => exact max_le hlx le_rfl
    | coe b => exact max_le hlx (min_le_left x b)

/-- If `leTop x u`, then `x ≤ clampBound l u x`. -/
theorem le_clampBound_of_leTop {l : WithBot ℝ} {u : WithTop ℝ} {x : ℝ}
    (hxu : leTop x u) : x ≤ clampBound l u x := by
  induction u with
  | top =>
    induction l with
    | bot => exact le_rfl
    | coe a => exact le_max_right a x
  | coe b =>
    simp only [leTop_coe] at hxu
    induction l with
    | bot => exact le_min le_rfl hxu
    | coe a => exact le_max_of_le_right (le_min le_rfl hxu)

/-- When `botLe l x` and `u = (b : ℝ)`, `clampBound l u x = min x b`. -/
theorem clampBound_eq_min_of_botLe {l : WithBot ℝ} {b x : ℝ} (hlu : botLeTop l (b : WithTop ℝ))
    (hlx : botLe l x) : clampBound l (b : WithTop ℝ) x = min x b := by
  induction l with
  | bot => rfl
  | coe a =>
    simp only [botLeTop_coe_coe] at hlu
    simp only [botLe_coe] at hlx
    simp [max_eq_right (le_min hlx hlu)]

/-- When `leTop x u` and `l = (a : ℝ)`, `clampBound l u x = max a x`. -/
theorem clampBound_eq_max_of_leTop {a x : ℝ} {u : WithTop ℝ} (hlu : botLeTop (a : WithBot ℝ) u)
    (hxu : leTop x u) : clampBound (a : WithBot ℝ) u x = max a x := by
  induction u with
  | top => rfl
  | coe b =>
    simp only [botLeTop_coe_coe] at hlu
    simp only [leTop_coe] at hxu
    simp [min_eq_left hxu]

/-- Scaling monotonicity for `botLe`: for `0 < r`, `botLe (scaleBot r l) x ↔ botLe l (x / r)`. -/
theorem botLe_scaleBot_iff {r : ℝ} (hr : 0 < r) {l : WithBot ℝ} {x : ℝ} :
    botLe (scaleBot r l) x ↔ botLe l (x / r) := by
  induction l with
  | bot => simp
  | coe a => simp [le_div_iff₀ hr, mul_comm a r]

/-- Scaling monotonicity for `leTop`: for `0 < r`, `leTop x (scaleTop r u) ↔ leTop (x / r) u`. -/
theorem leTop_scaleTop_iff {r : ℝ} (hr : 0 < r) {u : WithTop ℝ} {x : ℝ} :
    leTop x (scaleTop r u) ↔ leTop (x / r) u := by
  induction u with
  | top => simp
  | coe b => simp [div_le_iff₀ hr, mul_comm b r]

/-- `botLe` is monotone in the real argument. -/
theorem botLe.trans_le {l : WithBot ℝ} {x y : ℝ} (hx : botLe l x) (hxy : x ≤ y) :
    botLe l y :=
  le_trans hx (WithBot.coe_le_coe.mpr hxy)

/-- `leTop` is antitone in the real argument. -/
theorem leTop.le_trans {u : WithTop ℝ} {x y : ℝ} (hy : leTop y u) (hxy : x ≤ y) :
    leTop x u :=
  _root_.le_trans (WithTop.coe_le_coe.mpr hxy) hy

/-- `botLeTop` transfers across `l₁ ≤ l₂` and `u₁ ≤ u₂` when `botLeTop l₂ u₁`. -/
theorem botLeTop_of_le_of_le {l₁ l₂ : WithBot ℝ} {u₁ u₂ : WithTop ℝ}
    (hl : l₁ ≤ l₂) (hu : u₁ ≤ u₂) (h : botLeTop l₂ u₁) : botLeTop l₁ u₂ := by
  induction l₁ with
  | bot => simp
  | coe a₁ =>
    induction l₂ with
    | bot => exact absurd hl (by simp)
    | coe a₂ =>
      induction u₂ with
      | top => simp
      | coe b₂ =>
        induction u₁ with
        | top => exact absurd hu (by simp)
        | coe b₁ =>
          simp only [WithBot.coe_le_coe] at hl
          simp only [WithTop.coe_le_coe] at hu
          exact hl.trans (h.trans hu)

/-- `clampBound` is monotone in its real argument. -/
theorem clampBound_mono (l : WithBot ℝ) (u : WithTop ℝ) {x y : ℝ} (hxy : x ≤ y) :
    clampBound l u x ≤ clampBound l u y := by
  induction l with
  | bot => induction u with | top => exact hxy | coe b => exact min_le_min_right b hxy
  | coe a =>
    induction u with
    | top => exact max_le_max_left a hxy
    | coe b => exact max_le_max_left a (min_le_min_right b hxy)

/-- Clamping any `x` to `[0, 0]` gives `0`. -/
@[simp, grind =] theorem clampBound_zero_zero (x : ℝ) :
    clampBound (0 : WithBot ℝ) (0 : WithTop ℝ) x = 0 := by
  change max (0 : ℝ) (min x 0) = 0
  simp

/-- When `x ≤ a` and `(a : WithBot ℝ) ≤ u`, clamping `x` to `[a, u]` yields `a`. -/
theorem clampBound_eq_coe_of_le_bot {a x : ℝ} {u : WithTop ℝ}
    (hlu : botLeTop (a : WithBot ℝ) u) (hxa : x ≤ a) :
    clampBound (a : WithBot ℝ) u x = a := by
  induction u with
  | top => simp [hxa]
  | coe b =>
    simp only [botLeTop_coe_coe] at hlu
    simp [clampBound_coe_coe, hxa]

/-- When `b ≤ x` and `l ≤ (b : WithTop ℝ)`, clamping `x` to `[l, b]` yields `b`. -/
theorem clampBound_eq_coe_of_top_le {l : WithBot ℝ} {b x : ℝ}
    (hlu : botLeTop l (b : WithTop ℝ)) (hbx : b ≤ x) :
    clampBound l (b : WithTop ℝ) x = b := by
  induction l with
  | bot => simp [hbx]
  | coe a =>
    simp only [botLeTop_coe_coe] at hlu
    simp [min_eq_right hbx, max_eq_right hlu]

end Bounds

/-! ### Set costs, reciprocal weights, and weighted span -/

section CostAndWeight

variable {S : Type*}

/-- Total cost `c(F) = ∑ s ∈ F, c s` of a subset `F : Finset S`. -/
def setCost (c : S → ℝ) (F : Finset S) : ℝ := ∑ s ∈ F, c s

/-- Reciprocal weight sum `(1/w)(X) = ∑ s ∈ X, (w s)⁻¹`. -/
noncomputable def invWeightSum (w : S → ℝ) (X : Finset S) : ℝ := ∑ s ∈ X, (w s)⁻¹

/-- Total reciprocal weight norm `‖w‖₋₁ = (1/w)(S)` over a finite ground set `S`. -/
noncomputable def wNormInv [Fintype S] (w : S → ℝ) : ℝ := invWeightSum w Finset.univ

/-- Standing assumption in complexity bounds: each `1 / w(s)` is a positive integer. -/
def HasIntReciprocalWeights (w : S → ℝ) : Prop :=
  ∀ s, ∃ m : ℕ, 0 < m ∧ (w s)⁻¹ = (m : ℝ)

/-- Integer value of `‖w‖₋₁` when `HasIntReciprocalWeights w` holds. -/
noncomputable def wNormInvNat [Fintype S] (w : S → ℝ) (hw : HasIntReciprocalWeights w) : ℕ :=
  ∑ s, Classical.choose (hw s)

lemma setCost_def (c : S → ℝ) (F : Finset S) : setCost c F = ∑ s ∈ F, c s := rfl
lemma invWeightSum_def (w : S → ℝ) (X : Finset S) :
    invWeightSum w X = ∑ s ∈ X, (w s)⁻¹ := rfl
lemma wNormInv_def [Fintype S] (w : S → ℝ) :
    wNormInv w = invWeightSum w Finset.univ := rfl
lemma hasIntReciprocalWeights_def (w : S → ℝ) :
    HasIntReciprocalWeights w = ∀ s, ∃ m : ℕ, 0 < m ∧ (w s)⁻¹ = (m : ℝ) := rfl
lemma wNormInvNat_def [Fintype S] (w : S → ℝ) (hw : HasIntReciprocalWeights w) :
    wNormInvNat w hw = ∑ s, Classical.choose (hw s) := rfl

@[simp, grind =] lemma setCost_empty (c : S → ℝ) : setCost c ∅ = 0 := Finset.sum_empty
@[simp, grind =] lemma invWeightSum_empty (w : S → ℝ) : invWeightSum w ∅ = 0 := Finset.sum_empty

@[simp] lemma setCost_sub (c p : S → ℝ) (F : Finset S) :
    setCost (fun s ↦ c s - p s) F = setCost c F - setCost p F := by
  simp [setCost_def, Finset.sum_sub_distrib]

@[simp] lemma setCost_add (c₁ c₂ : S → ℝ) (F : Finset S) :
    setCost (fun s ↦ c₁ s + c₂ s) F = setCost c₁ F + setCost c₂ F := by
  simp [setCost_def, Finset.sum_add_distrib]

private lemma finset_inter_union_sdiff [DecidableEq S] (A B : Finset S) :
    (A ∩ B) ∪ (A \ B) = A := by
  ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private lemma finset_disjoint_inter_sdiff [DecidableEq S] (A B : Finset S) :
    Disjoint (A ∩ B) (A \ B) := by
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  exact (Finset.mem_sdiff.mp hs2).2 (Finset.mem_inter.mp hs1).2

private lemma sum_inter_add_sum_sdiff [DecidableEq S] (A B : Finset S) (f : S → ℝ) :
    ∑ s ∈ A ∩ B, f s + ∑ s ∈ A \ B, f s = ∑ s ∈ A, f s := by
  rw [← Finset.sum_union (finset_disjoint_inter_sdiff A B), finset_inter_union_sdiff]

/-- Symmetric difference identity: `c(A) - c(B) = c(A \ B) - c(B \ A)`. -/
theorem setCost_sub_setCost [DecidableEq S] (c : S → ℝ) (A B : Finset S) :
    setCost c A - setCost c B = setCost c (A \ B) - setCost c (B \ A) := by
  have hA : setCost c A = setCost c (A ∩ B) + setCost c (A \ B) :=
    (sum_inter_add_sum_sdiff A B c).symm
  have hB : setCost c B = setCost c (B ∩ A) + setCost c (B \ A) :=
    (sum_inter_add_sum_sdiff B A c).symm
  rw [hA, hB, Finset.inter_comm B A]
  ring

/-- `invWeightSum w` is additive over disjoint sets. -/
theorem invWeightSum_union_of_disjoint [DecidableEq S] (w : S → ℝ) {A B : Finset S}
    (h : Disjoint A B) :
    invWeightSum w (A ∪ B) = invWeightSum w A + invWeightSum w B :=
  Finset.sum_union h

/-- `invWeightSum w` splits as `(A ∩ B)` plus `(A \ B)`. -/
theorem invWeightSum_inter_add_sdiff [DecidableEq S] (w : S → ℝ) (A B : Finset S) :
    invWeightSum w (A ∩ B) + invWeightSum w (A \ B) = invWeightSum w A :=
  sum_inter_add_sum_sdiff A B (fun s ↦ (w s)⁻¹)

/-- `invWeightSum w X` is nonnegative when `∀ s, 0 < w s`. -/
theorem invWeightSum_nonneg {w : S → ℝ} (hw : ∀ s, 0 < w s) (X : Finset S) :
    0 ≤ invWeightSum w X :=
  Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hw s).le

/-- `invWeightSum w X` is strictly positive when `X` is nonempty and `∀ s, 0 < w s`. -/
theorem invWeightSum_pos {w : S → ℝ} (hw : ∀ s, 0 < w s) {X : Finset S} (hX : X.Nonempty) :
    0 < invWeightSum w X :=
  Finset.sum_pos (fun s _ ↦ inv_pos.mpr (hw s)) hX

/-- `invWeightSum w X = 0` iff `X = ∅` when `∀ s, 0 < w s`. -/
theorem invWeightSum_eq_zero_iff {w : S → ℝ} (hw : ∀ s, 0 < w s) {X : Finset S} :
    invWeightSum w X = 0 ↔ X = ∅ := by
  constructor
  · intro h
    by_contra hne
    exact absurd h (ne_of_gt (invWeightSum_pos hw (Finset.nonempty_iff_ne_empty.mpr hne)))
  · rintro rfl; simp

/-- Monotonicity of `invWeightSum w` under subset inclusion. -/
theorem invWeightSum_le_of_subset {w : S → ℝ} (hw : ∀ s, 0 < w s) {A B : Finset S} (h : A ⊆ B) :
    invWeightSum w A ≤ invWeightSum w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun s _ _ ↦ inv_nonneg.mpr (hw s).le

/-- Strict monotonicity of `invWeightSum w` under proper subset inclusion. -/
theorem invWeightSum_lt_of_ssubset {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {A B : Finset S} (h : A ⊂ B) : invWeightSum w A < invWeightSum w B := by
  classical
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
    (Finset.mem_sdiff.mp hs₂).2 hs₁
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset h.subset
  have hne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr h.not_subset
  rw [← hunion, invWeightSum_union_of_disjoint w hdisj]
  exact lt_add_of_pos_right _ (invWeightSum_pos hw hne)

/-- Reciprocal-weight difference identity. -/
theorem invWeightSum_sub_invWeightSum [DecidableEq S] (w : S → ℝ) (A B : Finset S) :
    invWeightSum w A - invWeightSum w B = invWeightSum w (A \ B) - invWeightSum w (B \ A) :=
  setCost_sub_setCost (fun s ↦ (w s)⁻¹) A B

/-- Under `HasIntReciprocalWeights w`, `wNormInv w = (wNormInvNat w hw : ℝ)`. -/
theorem coe_wNormInvNat [Fintype S] (w : S → ℝ) (hw : HasIntReciprocalWeights w) :
    (wNormInvNat w hw : ℝ) = wNormInv w := by
  simp only [wNormInvNat, wNormInv, invWeightSum]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact (Classical.choose_spec (hw s)).2.symm

/-- Every `HasIntReciprocalWeights w` function satisfies `∀ s, 0 < w s`. -/
theorem pos_of_hasIntReciprocalWeights {w : S → ℝ} (hw : HasIntReciprocalWeights w) (s : S) :
    0 < w s := by
  obtain ⟨m, hm, hinv⟩ := hw s
  have hpos : 0 < (w s)⁻¹ := by rw [hinv]; exact Nat.cast_pos.mpr hm
  exact inv_pos.mp hpos

/-- Under `HasIntReciprocalWeights w`, every subset `X` has integer reciprocal weight sum at most
`wNormInvNat w hw`. -/
theorem exists_nat_invWeightSum_eq [Fintype S] (w : S → ℝ) (hw : HasIntReciprocalWeights w)
    (X : Finset S) :
    ∃ m : ℕ, invWeightSum w X = (m : ℝ) ∧ m ≤ wNormInvNat w hw := by
  refine ⟨∑ s ∈ X, Classical.choose (hw s), ?_, ?_⟩
  · simp only [invWeightSum_def]
    push_cast
    exact Finset.sum_congr rfl fun s _ ↦ (Classical.choose_spec (hw s)).2
  · rw [wNormInvNat_def]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

end CostAndWeight

/-! ### Weighted span and inverse optimization predicates -/

section InverseOpt

variable {S : Type*}

/-- The weighted span `span_w(p) = max_{s ∈ S} w(s)p(s) - min_{s ∈ S} w(s)p(s)` on a nonempty
finite ground set `S`. -/
noncomputable def weightedSpan [Fintype S] [Nonempty S] (w p : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) -
    Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s)

lemma weightedSpan_def [Fintype S] [Nonempty S] (w p : S → ℝ) :
    weightedSpan w p =
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) -
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s) := rfl

/-- `weightedSpan w p ≥ 0`. -/
theorem weightedSpan_nonneg [Fintype S] [Nonempty S] (w p : S → ℝ) :
    0 ≤ weightedSpan w p := by
  rw [weightedSpan_def, sub_nonneg]
  obtain ⟨s, hs⟩ := Finset.univ_nonempty (α := S)
  exact (Finset.inf'_le (fun x ↦ w x * p x) hs).trans (Finset.le_sup' (fun x ↦ w x * p x) hs)

/-- Upper bound `weightedSpan w p ≤ hi - lo` from uniform bounds `lo ≤ w(s)p(s) ≤ hi`. -/
theorem weightedSpan_le_of_bounds [Fintype S] [Nonempty S] {w p : S → ℝ} {lo hi : ℝ}
    (hlo : ∀ s, lo ≤ w s * p s) (hhi : ∀ s, w s * p s ≤ hi) :
    weightedSpan w p ≤ hi - lo := by
  rw [weightedSpan_def]
  have h1 : Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) ≤ hi :=
    Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ hhi s
  have h2 : lo ≤ Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s) :=
    Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ hlo s
  linarith

/-- Lower bound `w s₁ * p s₁ - w s₂ * p s₂ ≤ weightedSpan w p` for any `s₁ s₂ : S`. -/
theorem sub_le_weightedSpan [Fintype S] [Nonempty S] (w p : S → ℝ) (s₁ s₂ : S) :
    w s₁ * p s₁ - w s₂ * p s₂ ≤ weightedSpan w p := by
  rw [weightedSpan_def]
  have h1 : w s₁ * p s₁ ≤ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) :=
    Finset.le_sup' (fun s ↦ w s * p s) (Finset.mem_univ s₁)
  have h2 : Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s) ≤ w s₂ * p s₂ :=
    Finset.inf'_le (fun s ↦ w s * p s) (Finset.mem_univ s₂)
  linarith

/-- `F*` is a minimum-cost member of `ℱ` with respect to cost `c`. -/
def IsOptimalMember (ℱ : Set (Finset S)) (FStar : Finset S) (c : S → ℝ) : Prop :=
  FStar ∈ ℱ ∧ ∀ F ∈ ℱ, setCost c FStar ≤ setCost c F

/-- A deviation vector `p : S → ℝ` is feasible for `(S, ℱ, F*, c, ℓ, u)`. -/
def IsFeasibleDeviation (ℱ : Set (Finset S)) (FStar : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  IsOptimalMember ℱ FStar (fun s ↦ c s - p s) ∧ ∀ s, inBound (ℓ s) (u s) (p s)

/-- A deviation vector `p : S → ℝ` is feasible for multiple cost functions `{c^j}_{j ∈ J}`. -/
def IsMultiFeasibleDeviation {J : Type*} (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  (∀ j, IsOptimalMember ℱ FStar (fun s ↦ c j s - p s)) ∧ ∀ s, inBound (ℓ s) (u s) (p s)

/-- A deviation vector `p` is optimal for the weighted span objective. -/
def IsOptimalDeviation [Fintype S] [Nonempty S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c : S → ℝ) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) : Prop :=
  IsFeasibleDeviation ℱ FStar c ℓ u p ∧
    ∀ q, IsFeasibleDeviation ℱ FStar c ℓ u q → weightedSpan w p ≤ weightedSpan w q

/-- A deviation vector `p` is optimal for multiple cost functions under weighted span. -/
def IsMultiOptimalDeviation [Fintype S] [Nonempty S] {J : Type*} (ℱ : Set (Finset S))
    (FStar : Finset S) (c : J → S → ℝ) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (p : S → ℝ) : Prop :=
  IsMultiFeasibleDeviation ℱ FStar c ℓ u p ∧
    ∀ q, IsMultiFeasibleDeviation ℱ FStar c ℓ u q → weightedSpan w p ≤ weightedSpan w q

/-- Feasibility of the single-cost inverse optimization problem. -/
def IsFeasibleProblem (ℱ : Set (Finset S)) (FStar : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : Prop :=
  ∃ p, IsFeasibleDeviation ℱ FStar c ℓ u p

/-- Feasibility of the multi-cost inverse optimization problem. -/
def IsMultiFeasibleProblem {J : Type*} (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : Prop :=
  ∃ p, IsMultiFeasibleDeviation ℱ FStar c ℓ u p

/-- An optimization oracle `𝒪` returns a minimum-cost member of `ℱ` for every cost function. -/
def IsMinOracle (ℱ : Set (Finset S)) (oracle : (S → ℝ) → Finset S) : Prop :=
  ∀ c, IsOptimalMember ℱ (oracle c) c

/-- The canonical two-parameter clamped deviation vector `p_{[δ, Δ | ℓ, u | w]}` assigning
`clampBound (ℓ s) (u s) ((δ + Δ) / w s)` on `FStar` and `clampBound (ℓ s) (u s) (Δ / w s)` outside
`FStar`. -/
noncomputable def canonDev [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (δ Δ : ℝ) (s : S) : ℝ :=
  clampBound (ℓ s) (u s) (if s ∈ FStar then (δ + Δ) / w s else Δ / w s)

lemma isOptimalMember_def (ℱ : Set (Finset S)) (FStar : Finset S) (c : S → ℝ) :
    IsOptimalMember ℱ FStar c = (FStar ∈ ℱ ∧ ∀ F ∈ ℱ, setCost c FStar ≤ setCost c F) := rfl

lemma isFeasibleDeviation_def (ℱ : Set (Finset S)) (FStar : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) :
    IsFeasibleDeviation ℱ FStar c ℓ u p =
      (IsOptimalMember ℱ FStar (fun s ↦ c s - p s) ∧ ∀ s, inBound (ℓ s) (u s) (p s)) := rfl

lemma isMultiFeasibleDeviation_def {J : Type*} (ℱ : Set (Finset S)) (FStar : Finset S)
    (c : J → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) :
    IsMultiFeasibleDeviation ℱ FStar c ℓ u p =
      ((∀ j, IsOptimalMember ℱ FStar (fun s ↦ c j s - p s)) ∧ ∀ s, inBound (ℓ s) (u s) (p s)) :=
  rfl

lemma isOptimalDeviation_def [Fintype S] [Nonempty S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (p : S → ℝ) :
    IsOptimalDeviation ℱ FStar c w ℓ u p =
      (IsFeasibleDeviation ℱ FStar c ℓ u p ∧
        ∀ q, IsFeasibleDeviation ℱ FStar c ℓ u q → weightedSpan w p ≤ weightedSpan w q) := rfl

lemma isMultiOptimalDeviation_def [Fintype S] [Nonempty S] {J : Type*} (ℱ : Set (Finset S))
    (FStar : Finset S) (c : J → S → ℝ) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (p : S → ℝ) :
    IsMultiOptimalDeviation ℱ FStar c w ℓ u p =
      (IsMultiFeasibleDeviation ℱ FStar c ℓ u p ∧
        ∀ q, IsMultiFeasibleDeviation ℱ FStar c ℓ u q → weightedSpan w p ≤ weightedSpan w q) := rfl

lemma isFeasibleProblem_def (ℱ : Set (Finset S)) (FStar : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    IsFeasibleProblem ℱ FStar c ℓ u = (∃ p, IsFeasibleDeviation ℱ FStar c ℓ u p) := rfl

lemma isMultiFeasibleProblem_def {J : Type*} (ℱ : Set (Finset S)) (FStar : Finset S)
    (c : J → S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    IsMultiFeasibleProblem ℱ FStar c ℓ u = (∃ p, IsMultiFeasibleDeviation ℱ FStar c ℓ u p) := rfl

lemma isMinOracle_def (ℱ : Set (Finset S)) (oracle : (S → ℝ) → Finset S) :
    IsMinOracle ℱ oracle = (∀ c, IsOptimalMember ℱ (oracle c) c) := rfl

lemma canonDev_def [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (δ Δ : ℝ) (s : S) :
    canonDev FStar w ℓ u δ Δ s =
      clampBound (ℓ s) (u s) (if s ∈ FStar then (δ + Δ) / w s else Δ / w s) := rfl

@[simp, grind =] lemma isOptimalMember_iff {ℱ : Set (Finset S)} {FStar : Finset S} {c : S → ℝ} :
    IsOptimalMember ℱ FStar c ↔ FStar ∈ ℱ ∧ ∀ F ∈ ℱ, setCost c FStar ≤ setCost c F := Iff.rfl

@[simp, grind =] lemma isFeasibleDeviation_iff {ℱ : Set (Finset S)} {FStar : Finset S} {c : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsFeasibleDeviation ℱ FStar c ℓ u p ↔
      IsOptimalMember ℱ FStar (fun s ↦ c s - p s) ∧ ∀ s, inBound (ℓ s) (u s) (p s) := Iff.rfl

@[simp, grind =] lemma isMultiFeasibleDeviation_iff {J : Type*} {ℱ : Set (Finset S)}
    {FStar : Finset S} {c : J → S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsMultiFeasibleDeviation ℱ FStar c ℓ u p ↔
      (∀ j, IsOptimalMember ℱ FStar (fun s ↦ c j s - p s)) ∧ ∀ s, inBound (ℓ s) (u s) (p s) :=
  Iff.rfl

@[simp, grind =] lemma isOptimalDeviation_iff [Fintype S] [Nonempty S] {ℱ : Set (Finset S)}
    {FStar : Finset S} {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsOptimalDeviation ℱ FStar c w ℓ u p ↔
      IsFeasibleDeviation ℱ FStar c ℓ u p ∧
        ∀ q, IsFeasibleDeviation ℱ FStar c ℓ u q → weightedSpan w p ≤ weightedSpan w q := Iff.rfl

@[simp, grind =] lemma isMultiOptimalDeviation_iff [Fintype S] [Nonempty S] {J : Type*}
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsMultiOptimalDeviation ℱ FStar c w ℓ u p ↔
      IsMultiFeasibleDeviation ℱ FStar c ℓ u p ∧
        ∀ q, IsMultiFeasibleDeviation ℱ FStar c ℓ u q → weightedSpan w p ≤ weightedSpan w q :=
  Iff.rfl

@[simp, grind =] lemma isFeasibleProblem_iff {ℱ : Set (Finset S)} {FStar : Finset S} {c : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} :
    IsFeasibleProblem ℱ FStar c ℓ u ↔ ∃ p, IsFeasibleDeviation ℱ FStar c ℓ u p := Iff.rfl

@[simp, grind =] lemma isMultiFeasibleProblem_iff {J : Type*} {ℱ : Set (Finset S)}
    {FStar : Finset S} {c : J → S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} :
    IsMultiFeasibleProblem ℱ FStar c ℓ u ↔
      ∃ p, IsMultiFeasibleDeviation ℱ FStar c ℓ u p := Iff.rfl

@[simp, grind =] lemma isMinOracle_iff {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S} :
    IsMinOracle ℱ oracle ↔ ∀ c, IsOptimalMember ℱ (oracle c) c := Iff.rfl

/-- Every nonempty family `ℱ` on a finite ground set admits a minimum-cost optimization
oracle. -/
theorem exists_isMinOracle [Finite S] {ℱ : Set (Finset S)} (hℱ : ℱ.Nonempty) :
    ∃ oracle : (S → ℝ) → Finset S, IsMinOracle ℱ oracle := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let ℱfin : Finset (Finset S) := Finset.univ.filter (· ∈ ℱ)
  have hℱfin : ℱfin.Nonempty := by
    obtain ⟨F₀, hF₀⟩ := hℱ
    exact ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀⟩⟩
  refine ⟨fun c ↦ Classical.choose (Finset.exists_min_image ℱfin (setCost c) hℱfin), fun c ↦ ?_⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image ℱfin (setCost c) hℱfin)
  exact ⟨(Finset.mem_filter.mp hspec.1).2, fun F hF ↦
    hspec.2 F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)⟩

/-- `canonDev` satisfies the box bounds `ℓ ≤ p ≤ u` whenever `ℓ ≤ u`. -/
theorem inBound_canonDev [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hlu : ∀ s, botLeTop (ℓ s) (u s))
    (δ Δ : ℝ) (s : S) : inBound (ℓ s) (u s) (canonDev FStar w ℓ u δ Δ s) :=
  inBound_clampBound (hlu s) _

/-- In the unconstrained case `ℓ ≡ ⊥`, `u ≡ ⊤`, `canonDev` reduces to piecewise `(δ + Δ)/w`
and `Δ/w`. -/
@[simp, grind =] theorem canonDev_unconstrained [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (δ Δ : ℝ) (s : S) :
    canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s =
      if s ∈ FStar then (δ + Δ) / w s else Δ / w s := rfl

/-- When `s ∈ F*`, `canonDev` is `clampBound (ℓ s) (u s) ((δ + Δ) / w s)`. -/
theorem canonDev_of_mem [DecidableEq S] {FStar : Finset S} (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (δ Δ : ℝ) {s : S} (hs : s ∈ FStar) :
    canonDev FStar w ℓ u δ Δ s = clampBound (ℓ s) (u s) ((δ + Δ) / w s) := by
  simp [canonDev_def, hs]

/-- When `s ∉ F*`, `canonDev` is `clampBound (ℓ s) (u s) (Δ / w s)`. -/
theorem canonDev_of_notMem [DecidableEq S] {FStar : Finset S} (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (δ Δ : ℝ) {s : S} (hs : s ∉ FStar) :
    canonDev FStar w ℓ u δ Δ s = clampBound (ℓ s) (u s) (Δ / w s) := by
  simp [canonDev_def, hs]

/-- Weighted span of the unconstrained canonical vector `canonDev` when `δ ≥ 0` and both `F*`
and `S \ F*` are nonempty. -/
theorem weightedSpan_canonDev_unconstrained_eq [DecidableEq S] [Fintype S] [Nonempty S]
    {FStar : Finset S} (h1 : FStar.Nonempty) (h2 : (Finset.univ \ FStar).Nonempty)
    {w : S → ℝ} (hw : ∀ s, 0 < w s) {δ Δ : ℝ} (hδ : 0 ≤ δ) :
    weightedSpan w (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ) = δ := by
  have hlo : ∀ s, Δ ≤ w s * canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s := by
    intro s
    by_cases hs : s ∈ FStar
    · simp only [canonDev_unconstrained, hs, ↓reduceIte, mul_div_cancel₀ _ (hw s).ne']
      linarith
    · simp only [canonDev_unconstrained, hs, ↓reduceIte, mul_div_cancel₀ _ (hw s).ne', le_rfl]
  have hhi : ∀ s, w s * canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s ≤ δ + Δ := by
    intro s
    by_cases hs : s ∈ FStar
    · simp only [canonDev_unconstrained, hs, ↓reduceIte, mul_div_cancel₀ _ (hw s).ne', le_rfl]
    · simp only [canonDev_unconstrained, hs, ↓reduceIte, mul_div_cancel₀ _ (hw s).ne']
      linarith
  have hub : weightedSpan w (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ) ≤ δ :=
    (weightedSpan_le_of_bounds hlo hhi).trans (by ring_nf; exact le_rfl)
  obtain ⟨s₁, hs₁⟩ := h1
  obtain ⟨s₂, hs₂⟩ := h2
  have hs₂' : s₂ ∉ FStar := (Finset.mem_sdiff.mp hs₂).2
  have hlb := sub_le_weightedSpan w (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ) s₁ s₂
  simp only [canonDev_unconstrained, hs₁, hs₂', ↓reduceIte,
    mul_div_cancel₀ _ (hw s₁).ne', mul_div_cancel₀ _ (hw s₂).ne'] at hlb
  linarith

/-- Single-cost vs `Unit`-indexed multi-cost feasibility equivalence. -/
theorem isFeasibleDeviation_iff_isMultiFeasibleDeviation {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsFeasibleDeviation ℱ FStar c ℓ u p ↔
      IsMultiFeasibleDeviation ℱ FStar (fun (_ : Unit) ↦ c) ℓ u p := by
  simp [IsFeasibleDeviation, IsMultiFeasibleDeviation]

/-- Single-cost vs `Unit`-indexed multi-cost optimality equivalence. -/
theorem isOptimalDeviation_iff_isMultiOptimalDeviation [Fintype S] [Nonempty S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : S → ℝ} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ} :
    IsOptimalDeviation ℱ FStar c w ℓ u p ↔
      IsMultiOptimalDeviation ℱ FStar (fun (_ : Unit) ↦ c) w ℓ u p := by
  simp [IsOptimalDeviation, IsMultiOptimalDeviation]

/-- Unconstrained cost difference for `canonDev`:
`(c - p_{[δ, Δ || w]})(F*) - (c - p_{[δ, Δ || w]})(F) =
  c(F*) - c(F) - δ * (1/w)(F* \ F) - Δ * ((1/w)(F*) - (1/w)(F))`. -/
theorem setCost_sub_canonDev_unconstrained [DecidableEq S] (FStar F : Finset S) (c w : S → ℝ)
    (δ Δ : ℝ) :
    setCost (fun s ↦ c s - canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s) FStar -
        setCost (fun s ↦ c s - canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s) F =
      setCost c FStar - setCost c F - δ * invWeightSum w (FStar \ F) -
        Δ * (invWeightSum w FStar - invWeightSum w F) := by
  simp only [setCost_sub]
  have h1 : setCost (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ) FStar =
      (δ + Δ) * invWeightSum w FStar := by
    simp only [setCost_def, invWeightSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp [canonDev_unconstrained, hs, div_eq_mul_inv]
  have h2 : setCost (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ) F =
      δ * invWeightSum w (F ∩ FStar) + Δ * invWeightSum w F := by
    have hsplit : F = (F ∩ FStar) ∪ (F \ FStar) := (finset_inter_union_sdiff F FStar).symm
    have hdisj : Disjoint (F ∩ FStar) (F \ FStar) := finset_disjoint_inter_sdiff F FStar
    conv_lhs => rw [hsplit, setCost_def, Finset.sum_union hdisj]
    have ha : ∑ s ∈ F ∩ FStar, canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s =
        δ * invWeightSum w (F ∩ FStar) + Δ * invWeightSum w (F ∩ FStar) := by
      simp only [invWeightSum_def, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsf : s ∈ FStar := (Finset.mem_inter.mp hs).2
      simp only [canonDev_unconstrained, hsf, ↓reduceIte, div_eq_mul_inv]
      ring
    have hb : ∑ s ∈ F \ FStar, canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s =
        Δ * invWeightSum w (F \ FStar) := by
      simp only [invWeightSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsf : s ∉ FStar := (Finset.mem_sdiff.mp hs).2
      simp only [canonDev_unconstrained, hsf, ↓reduceIte, div_eq_mul_inv]
    rw [ha, hb, add_assoc, ← mul_add, invWeightSum_inter_add_sdiff]
  have h3 : invWeightSum w FStar - invWeightSum w (F ∩ FStar) = invWeightSum w (FStar \ F) := by
    rw [← invWeightSum_inter_add_sdiff w FStar F, Finset.inter_comm FStar F]
    ring
  rw [h1, h2]
  have h4 : δ * invWeightSum w FStar - δ * invWeightSum w (F ∩ FStar) =
      δ * invWeightSum w (FStar \ F) := by
    rw [← mul_sub, h3]
  linarith

end InverseOpt

end Papers.arxiv_2302_13414
