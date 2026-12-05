module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Nikki Levering, "Minimizing
   the externalities variance in a LCFS-PR $M/G/1$ queue under various constraints",
   arXiv:2308.08189v1, https://arxiv.org/abs/2308.08189. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08189.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Lattice.Nat

/-!
# Combinatorial Preliminaries and Implementation Bounds

Discrete middle points, parity discrepancy counterexamples and repair, admissibility and
nonemptiness of `Γ_δ(x, w)`, equipartition cost identities, gap objective `g`, forward differences
of `A(δ; r)`, strict monotonicity of `ϕ(δ)`, bisection bounds, and the `n = 9` demonstration under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_08189.isMiddlePoint_iff_div`,
  `Papers.arxiv_2308_08189.filter_isMiddlePoint_of_even_sub`,
  `Papers.arxiv_2308_08189.filter_isMiddlePoint_of_odd_sub`,
  `Papers.arxiv_2308_08189.middlePoint_counterexample_odd_diff`,
  `Papers.arxiv_2308_08189.middlePoint_counterexample_even_diff`.
* `Papers.arxiv_2308_08189.gammaSet_subset_upsilonSet`,
  `Papers.arxiv_2308_08189.gammaSet_nonempty_iff`,
  `Papers.arxiv_2308_08189.exists_gammaVec_of_mem_upsilonSet`.
* `Papers.arxiv_2308_08189.objF_gammaVec`,
  `Papers.arxiv_2308_08189.objF_eq_of_mem_gammaSet_of_quotientM_eq_zero`,
  `Papers.arxiv_2308_08189.objF_eq_objA_of_mem_gammaSet`.
* `Papers.arxiv_2308_08189.objA_succ_sub`, `Papers.arxiv_2308_08189.objA_add_two_sub`,
  `Papers.arxiv_2308_08189.strictMono_phiFunc`, `Papers.arxiv_2308_08189.isLeast_deltaOdd`,
  `Papers.arxiv_2308_08189.isLeast_deltaEven`.
* `Papers.arxiv_2308_08189.bisection_counterexample_unit_scale`,
  `Papers.arxiv_2308_08189.bisection_counterexample_large_scale`,
  `Papers.arxiv_2308_08189.repairedDelta_bounds`,
  `Papers.arxiv_2308_08189.demonstration_nine_params`.

## Source correspondence

* `main.tex` (`arXiv:2308.08189v1`):
  - Definition 1 and Remark 1 parity discrepancy (L472–L481).
  - Definition `\label{def: Gamma}` (`Γ_δ`), Remark 2 (`m = 0`), and `n = 1` case (L483–L522).
  - Definition `\label{def: h-function}` and `\label{eq: h-dif}` (L523–L531, L670–L681).
  - Parity identity and `\label{eq: eta-value}` (L682–L695).
  - Gap objective `\label{eq: objective}` and `d₁ A`, `d₂ A = ϕ` (L699–L743).
  - Section 2.1 bisection bounds and Section 2.2 `n = 9` demonstration (L580–L668).
-/

public section

namespace Papers.arxiv_2308_08189

open Finset Optimization

/-! ### Discrete Middle Points and Parity Discrepancy -/

private lemma floor_nat_div_two (n : ℕ) : ⌊(n : ℝ) / 2⌋ = ((n / 2 : ℕ) : ℤ) := by
  have h1 : (2 : ℝ) * (((n / 2 : ℕ) : ℤ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have h2 : (n : ℝ) < (2 : ℝ) * (((n / 2 : ℕ) : ℤ) : ℝ) + 2 := by
    exact_mod_cast (by omega : n < 2 * (n / 2) + 2)
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma ceil_nat_div_two (n : ℕ) : ⌈(n : ℝ) / 2⌉ = (((n + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (2 : ℝ) * ((((n + 1) / 2 : ℕ) : ℤ) : ℝ) - 2 < n := by
    exact_mod_cast (by omega : (2 : ℤ) * (((n + 1) / 2 : ℕ) : ℤ) - 2 < (n : ℤ))
  have h2 : (n : ℝ) ≤ (2 : ℝ) * ((((n + 1) / 2 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
  exact Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Arithmetic characterization of middle points of `I_{a, b}` via integer division by `2`. -/
theorem isMiddlePoint_iff_div {a b : ℕ} (hab : a ≤ b) (j : ℕ) :
    IsMiddlePoint a b j ↔ (a + b) / 2 ≤ j ∧ j ≤ (a + b + 1) / 2 := by
  rw [isMiddlePoint_iff, mem_intInterval_iff,
    show ((a : ℝ) + b) / 2 = ((a + b : ℕ) : ℝ) / 2 by push_cast; ring,
    floor_nat_div_two, ceil_nat_div_two]; norm_cast; omega

/-- Every nonempty discrete interval `I_{a, b}` (`a ≤ b`) admits a middle point `(a + b) / 2`. -/
theorem exists_isMiddlePoint {a b : ℕ} (hab : a ≤ b) : ∃ j, IsMiddlePoint a b j :=
  ⟨(a + b) / 2, (isMiddlePoint_iff_div hab _).mpr ⟨le_rfl, by omega⟩⟩

/-- Upper bound `(j - i_t)(i_{next} - j) ≤ ⌊Δ/2⌋ ⌈Δ/2⌉` for `i_t < j < i_{next}`. -/
theorem middlePoint_mul_le {i_t i_next j : ℕ} (hij : i_t + 1 ≤ j) (hjn : j ≤ i_next - 1) :
    (j - i_t) * (i_next - j) ≤ ((i_next - i_t) / 2) * ((i_next - i_t + 1) / 2) := by
  set u : ℤ := (j : ℤ) - i_t; set Δ : ℤ := (i_next : ℤ) - i_t
  suffices h : 4 * (u * (Δ - u)) ≤ 4 * ((Δ / 2) * ((Δ + 1) / 2)) by
    zify [show i_t ≤ j by omega, show j ≤ i_next by omega, show i_t ≤ i_next by omega]; linarith
  rcases Int.even_or_odd Δ with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [hq, show (q + q) / 2 = q by omega, show (q + q + 1) / 2 = q by omega]
    nlinarith [sq_nonneg (u - q)]
  · rw [hq, show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
    by_contra hlt; have : q * (q + 1) < u * (2 * q + 1 - u) := by omega
    nlinarith [sq_nonneg (2 * u - (2 * q + 1))]

/-- Equality `(j - i_t)(i_{next} - j) = ⌊Δ/2⌋ ⌈Δ/2⌉` holds iff `j` is a middle point. -/
theorem middlePoint_mul_eq_iff {i_t i_next j : ℕ} (hij : i_t + 1 ≤ j) (hjn : j ≤ i_next - 1) :
    (j - i_t) * (i_next - j) = ((i_next - i_t) / 2) * ((i_next - i_t + 1) / 2) ↔
      IsMiddlePoint (i_t + 1) (i_next - 1) j := by
  rw [isMiddlePoint_iff_div (by omega)]
  set u : ℤ := (j : ℤ) - i_t; set Δ : ℤ := (i_next : ℤ) - i_t
  have hcast : (j - i_t) * (i_next - j) = ((i_next - i_t) / 2) * ((i_next - i_t + 1) / 2) ↔
      4 * (u * (Δ - u)) = 4 * ((Δ / 2) * ((Δ + 1) / 2)) := by
    zify [show i_t ≤ j by omega, show j ≤ i_next by omega, show i_t ≤ i_next by omega]
    dsimp [u, Δ]; constructor <;> intro h <;> linarith
  rw [hcast]
  rcases Int.even_or_odd Δ with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [hq, show (q + q) / 2 = q by omega, show (q + q + 1) / 2 = q by omega]
    refine ⟨fun h ↦ ?_, fun _ ↦ by rw [show u = q by dsimp [u, Δ] at *; omega]; ring⟩
    have : u = q := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (u - q) ^ 2 = 0))
    dsimp [u, Δ] at *; omega
  · rw [hq, show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
    refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
    · rcases mul_eq_zero.mp (by linarith : (u - q) * (u - (q + 1)) = 0) with h0 | h0 <;>
        (have := sub_eq_zero.mp h0; dsimp [u, Δ] at *; omega)
    · rcases (by dsimp [u, Δ] at *; omega : u = q ∨ u = q + 1) with hu | hu <;> rw [hu] <;> ring

private lemma nat_div_two_mul_eq_floor_mul_ceil (Δ : ℕ) :
    ((Δ / 2 : ℕ) : ℝ) * (((Δ + 1) / 2 : ℕ) : ℝ) =
      (⌊(Δ : ℝ) / 2⌋ : ℝ) * (⌈(Δ : ℝ) / 2⌉ : ℝ) := by
  rw [floor_nat_div_two, ceil_nat_div_two]; push_cast; rfl

/-- When `b - a` is even, `I_{a, b}` has unique middle point `(a + b) / 2`. -/
theorem filter_isMiddlePoint_of_even_sub {a b : ℕ} (hab : a ≤ b) (heven : Even (b - a)) :
    (by classical exact (intInterval a b).filter (IsMiddlePoint a b) = {(a + b) / 2}) ∧
      (by classical exact ((intInterval a b).filter (IsMiddlePoint a b)).card = 1) := by
  classical
  have hs : (intInterval a b).filter (IsMiddlePoint a b) = {(a + b) / 2} := by
    ext j; simp only [mem_filter, mem_intInterval_iff, isMiddlePoint_iff_div hab, mem_singleton]
    rcases heven with ⟨k, hk⟩; omega
  exact ⟨hs, by rw [hs, card_singleton]⟩

/-- When `b - a` is odd, `I_{a, b}` has the two middle points `(a + b) / 2` and `(a + b)/2 + 1`. -/
theorem filter_isMiddlePoint_of_odd_sub {a b : ℕ} (hab : a ≤ b) (hodd : Odd (b - a)) :
    (by classical exact
        (intInterval a b).filter (IsMiddlePoint a b) = {(a + b) / 2, (a + b) / 2 + 1}) ∧
      (by classical exact ((intInterval a b).filter (IsMiddlePoint a b)).card = 2) := by
  classical
  have hs : (intInterval a b).filter (IsMiddlePoint a b) = {(a + b) / 2, (a + b) / 2 + 1} := by
    ext j; simp only [mem_filter, mem_intInterval_iff, isMiddlePoint_iff_div hab, mem_insert,
      mem_singleton]; rcases hodd with ⟨k, hk⟩; omega
  exact ⟨hs, by rw [hs, card_pair (by omega)]⟩

/-- Counterexample: when `b - a` is odd (`a = 1, b = 2`), `I_{a, b}` has two middle points. -/
theorem middlePoint_counterexample_odd_diff :
    (0 < 1 ∧ 1 < 2) ∧ Odd (2 - 1) ∧
      (by classical exact (intInterval 1 2).filter (IsMiddlePoint 1 2) = {1, 2}) ∧
      (by classical exact ((intInterval 1 2).filter (IsMiddlePoint 1 2)).card = 2) :=
  let ⟨h1, h2⟩ := filter_isMiddlePoint_of_odd_sub (a := 1) (b := 2) (by omega) ⟨0, by omega⟩
  ⟨by omega, ⟨0, by omega⟩, h1, h2⟩

/-- Counterexample: when `b - a` is even (`a = 1, b = 3`), `I_{a, b}` has one middle point. -/
theorem middlePoint_counterexample_even_diff :
    (0 < 1 ∧ 1 < 3) ∧ Even (3 - 1) ∧
      (by classical exact (intInterval 1 3).filter (IsMiddlePoint 1 3) = {2}) ∧
      (by classical exact ((intInterval 1 3).filter (IsMiddlePoint 1 3)).card = 1) :=
  let ⟨h1, h2⟩ := filter_isMiddlePoint_of_even_sub (a := 1) (b := 3) (by omega) ⟨1, by omega⟩
  ⟨by omega, ⟨1, by omega⟩, h1, h2⟩

/-! ### Quotient-Remainder Arithmetic and Properties of `Γ_δ(x, w)` -/

/-- Upper bound `m x ≤ w` for `m = ⌊w / x⌋₊`. -/
theorem quotientM_mul_le {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) : (quotientM x w : ℝ) * x ≤ w := by
  rw [quotientM_apply]; exact (le_div_iff₀ hx).mp (Nat.floor_le (div_nonneg hw hx.le))

/-- Nonnegativity `0 ≤ r` of the residual mass `r = w - ⌊w / x⌋₊ x`. -/
theorem zero_le_remainderR {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) : 0 ≤ remainderR x w := by
  rw [remainderR_apply, ← quotientM_apply]; linarith [quotientM_mul_le hx hw]

/-- Strict upper bound `r < x` on the residual mass `r = w - ⌊w / x⌋₊ x`. -/
theorem remainderR_lt_x {x w : ℝ} (hx : 0 < x) : remainderR x w < x := by
  rw [remainderR_apply]; linarith [(div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (w / x))]

/-- Strict bound `m < n` whenever `0 ≤ w < n x` and `x > 0`. -/
theorem quotientM_lt_n {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw : w < (n : ℝ) * x) :
    quotientM x w < n := by
  rw [quotientM_apply]; exact (Nat.floor_lt (div_nonneg hw0 hx.le)).mpr ((div_lt_iff₀ hx).mpr hw)

/-- When `w < x`, `quotientM x w = 0`. -/
theorem quotientM_eq_zero_of_lt {x w : ℝ} (hx : 0 < x) (hwx : w < x) : quotientM x w = 0 := by
  rw [quotientM_apply, Nat.floor_eq_zero]; exact (div_lt_one hx).mpr hwx

/-- When `w < x`, `remainderR x w = w`. -/
theorem remainderR_eq_self_of_lt {x w : ℝ} (hx : 0 < x) (hwx : w < x) : remainderR x w = w := by
  rw [remainderR_apply, Nat.floor_eq_zero.mpr ((div_lt_one hx).mpr hwx)]; simp

/-- When `0 < w < x` (`m = 0`), `Γ_δ(x, w)` is empty for every `δ ≠ n + 1`. -/
theorem gammaSet_eq_empty_of_lt_of_ne {n : ℕ} {x w : ℝ} {δ : ℕ}
    (hx : 0 < x) (hwx : w < x) (hδ : δ ≠ n + 1) : gammaSet n x w δ = ∅ := by
  ext v; rw [mem_gammaSet_iff, quotientM_eq_zero_of_lt hx hwx]
  simp only [Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ _ Δ t _ hcfg _ _; rcases isGammaGapConfig_iff.mp hcfg with ⟨_, hsum, _, hΔt, _⟩
  rw [Fin.sum_univ_one] at hsum; rw [Fin.eq_zero t] at hΔt; exact hδ (hΔt.symm.trans hsum)

/-- Explicit characterization of `Γ_{n + 1}(x, w)` when `1 ≤ n` and `0 < w < x` (`m = 0`). -/
theorem mem_gammaSet_succ_of_lt {n : ℕ} {x w : ℝ} {v : Fin n → ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (hwx : w < x) :
    v ∈ gammaSet n x w (n + 1) ↔
      ∃ j, IsMiddlePoint 1 n j ∧ v = fun i : Fin n ↦ if i.1 + 1 = j then w else 0 := by
  rw [mem_gammaSet_iff, quotientM_eq_zero_of_lt hx hwx, remainderR_eq_self_of_lt hx hwx]
  simp only [le_add_iff_nonneg_left, zero_le, le_refl, true_and]
  have hps0 : ∀ Δ : Fin 1 → ℕ, gammaPartialSum Δ 0 = 0 := fun _ ↦ by
    rw [gammaPartialSum_apply]; simp
  constructor
  · rintro ⟨Δ, t, j, _, hmid, rfl⟩; rw [Fin.eq_zero t] at hmid
    simp only [Fin.val_zero, hps0, zero_add, Nat.add_sub_cancel] at hmid
    exact ⟨j, hmid, funext fun i ↦ by rw [gammaVec_apply]; simp⟩
  · rintro ⟨j, hmid, rfl⟩
    exact ⟨fun _ ↦ n + 1, 0, j, isGammaGapConfig_iff.mpr ⟨fun _ ↦ by omega, by simp,
      fun _ ↦ le_rfl, rfl, by simp [isBalancedOn_iff]⟩,
      by simpa only [Fin.val_zero, hps0, zero_add, Nat.add_sub_cancel] using hmid,
      funext fun i ↦ by rw [gammaVec_apply]; simp⟩

/-- When `n = 1` and `0 < w < x`, the discrete domain `Υ` is `{fun _ ↦ w}`. -/
theorem upsilonSet_one_eq_singleton {x w : ℝ} (hx : 0 < x) (hw0 : 0 < w) (hwx : w < x) :
    upsilonSet 1 x w = {fun _ ↦ w} := by
  classical
  ext v; simp only [mem_upsilonSet_iff, quotientM_eq_zero_of_lt hx hwx,
    remainderR_eq_self_of_lt hx hwx, Fin.sum_univ_one, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, _, hc⟩; rcases card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc) with ⟨i, hi⟩
    rw [mem_filter, Fin.eq_zero i] at hi; exact funext fun k ↦ by rw [Fin.eq_zero k]; exact hi.2
  · rintro rfl; refine ⟨fun _ ↦ hw0.le, le_rfl, ?_, by simp⟩
    rw [card_eq_zero, filter_eq_empty_iff]; exact fun _ _ h ↦ hwx.ne h

/-- When `n = 1` and `0 < w < x`, `Γ_2(x, w)` coincides with `{fun _ ↦ w}`. -/
theorem gammaSet_one_two_eq_singleton {x w : ℝ} (hx : 0 < x) (hwx : w < x) :
    gammaSet 1 x w 2 = {fun _ ↦ w} := by
  ext v; rw [mem_gammaSet_succ_of_lt le_rfl hx hwx, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hmid, rfl⟩; rw [isMiddlePoint_iff_div le_rfl] at hmid
    exact funext fun i ↦ by rw [Fin.eq_zero i, show j = 1 by omega]; simp
  · rintro rfl; exact ⟨1, (isMiddlePoint_iff_div le_rfl 1).mpr ⟨by omega, by omega⟩,
      funext fun i ↦ by rw [Fin.eq_zero i]; simp⟩

/-- Zero prefix sum `gammaPartialSum Δ 0 = 0`. -/
theorem gammaPartialSum_zero {m : ℕ} (Δ : Fin (m + 1) → ℕ) : gammaPartialSum Δ 0 = 0 := by
  rw [gammaPartialSum_apply]; simp

/-- Inductive step `gammaPartialSum Δ (k + 1) = gammaPartialSum Δ k + Δ ⟨k, hk⟩`. -/
theorem gammaPartialSum_succ {m : ℕ} (Δ : Fin (m + 1) → ℕ) {k : ℕ} (hk : k < m + 1) :
    gammaPartialSum Δ (k + 1) = gammaPartialSum Δ k + Δ ⟨k, hk⟩ := by
  rw [gammaPartialSum_apply, gammaPartialSum_apply,
    show univ.filter (fun s : Fin (m + 1) ↦ s.1 < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun s : Fin (m + 1) ↦ s.1 < k) by
        ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
    sum_insert (by simp), add_comm]

/-- Full prefix sum `gammaPartialSum Δ (m + 1) = ∑ k, Δ k`. -/
theorem gammaPartialSum_top {m : ℕ} (Δ : Fin (m + 1) → ℕ) :
    gammaPartialSum Δ (m + 1) = ∑ k : Fin (m + 1), Δ k := by
  rw [gammaPartialSum_apply]; congr 1; ext s; simp

/-- Positive gap entries imply `gammaPartialSum Δ a + (b - a) ≤ gammaPartialSum Δ b`. -/
theorem gammaPartialSum_add_sub_le {m : ℕ} {Δ : Fin (m + 1) → ℕ} (hpos : ∀ k, 1 ≤ Δ k)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m + 1) :
    gammaPartialSum Δ a + (b - a) ≤ gammaPartialSum Δ b := by
  induction b with
  | zero => have := Nat.eq_zero_of_le_zero hab; subst this; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have := ih (Nat.lt_succ_iff.mp hlt) (by omega); have := hpos ⟨b, by omega⟩
      rw [gammaPartialSum_succ Δ (by omega)]; omega

/-- Prefix sums of positive gap tuples are strictly increasing on `Set.Iic (m + 1)`. -/
theorem gammaPartialSum_strictMonoOn {m : ℕ} {Δ : Fin (m + 1) → ℕ} (hpos : ∀ k, 1 ≤ Δ k) :
    StrictMonoOn (gammaPartialSum Δ) (Set.Iic (m + 1)) := fun _ _ _ hb hab ↦ by
  have := gammaPartialSum_add_sub_le hpos hab.le hb; omega

private lemma gammaPartialSum_le_of_sum {n m : ℕ} {Δ : Fin (m + 1) → ℕ} (hpos : ∀ k, 1 ≤ Δ k)
    (hsum : ∑ k, Δ k = n + 1) {k : ℕ} (hk : k ≤ m + 1) :
    k ≤ gammaPartialSum Δ k ∧ gammaPartialSum Δ k + (m + 1 - k) ≤ n + 1 := by
  have h1 := gammaPartialSum_add_sub_le hpos (Nat.zero_le k) hk
  have h2 := gammaPartialSum_add_sub_le hpos hk le_rfl
  rw [gammaPartialSum_zero] at h1; rw [gammaPartialSum_top, hsum] at h2; omega

/-- Lower bound `2 ≤ τ_u(n, m)` whenever `m < n`. -/
theorem two_le_tauU_of_lt {n m : ℕ} (hmn : m < n) : 2 ≤ tauU n m := by
  rw [tauU_apply, Nat.succ_le_iff, Nat.lt_ceil, lt_div_iff₀ (by positivity)]
  have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  push_cast; linarith

/-- Upper bound `τ_u(n, m) ≤ n + 1 - m` whenever `m < n`. -/
theorem tauU_le_sub_add_one {n m : ℕ} (hmn : m < n) : tauU n m ≤ n + 1 - m := by
  rw [tauU_apply, Nat.ceil_le, div_le_iff₀ (by positivity),
    show ((n + 1 - m : ℕ) : ℝ) = n + 1 - m by rw [Nat.cast_sub (by omega), Nat.cast_add]; simp]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  nlinarith

/-- Every structured gap vector `gammaVec x r Δ j` with `j` inside gap `t` lies in `Υ`. -/
theorem gammaVec_mem_upsilonSet {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw0 : 0 < w)
    {Δ : Fin (quotientM x w + 1) → ℕ} (hpos : ∀ k, 1 ≤ Δ k) (hsum : ∑ k, Δ k = n + 1)
    (t : Fin (quotientM x w + 1)) {j : ℕ}
    (hj1 : gammaPartialSum Δ t.1 + 1 ≤ j) (hj2 : j ≤ gammaPartialSum Δ t.1 + Δ t - 1) :
    gammaVec (n := n) x (remainderR x w) Δ j ∈ upsilonSet n x w := by
  classical
  have hr0 := zero_le_remainderR hx hw0.le; have hrx := remainderR_lt_x (w := w) hx
  have hps_next : gammaPartialSum Δ (t.1 + 1) = gammaPartialSum Δ t.1 + Δ t :=
    gammaPartialSum_succ Δ t.2
  have hj_le_n : j ≤ n := by
    have := (gammaPartialSum_le_of_sum hpos hsum (show t.1 + 1 ≤ quotientM x w + 1 by omega)).2
    omega
  let Sx : Finset (Fin n) := univ.filter fun i : Fin n ↦
    i.1 + 1 ∈ (Icc 1 (quotientM x w)).image (gammaPartialSum Δ)
  have hSx_card : Sx.card = quotientM x w := by
    have hbij : Sx.card = ((Icc 1 (quotientM x w)).image (gammaPartialSum Δ)).card :=
      card_bij (fun i _ ↦ i.1 + 1) (fun _ hi ↦ (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ by ext; omega) fun y hy ↦ by
          rcases mem_image.mp hy with ⟨k, hk, rfl⟩; have ⟨hk1, hkm⟩ := mem_Icc.mp hk
          have ⟨hlo, hhi⟩ := gammaPartialSum_le_of_sum hpos hsum (show k ≤ _ by omega)
          exact ⟨⟨gammaPartialSum Δ k - 1, by omega⟩,
            mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨k, hk, by dsimp only; omega⟩⟩,
            by dsimp only; omega⟩
    rw [hbij, card_image_of_injOn fun a ha b hb hab ↦ (gammaPartialSum_strictMonoOn hpos).injOn
      (by simp only [coe_Icc, Set.mem_Icc] at ha; simp only [Set.mem_Iic]; omega)
      (by simp only [coe_Icc, Set.mem_Icc] at hb; simp only [Set.mem_Iic]; omega) hab,
      Nat.card_Icc]; omega
  let j₀ : Fin n := ⟨j - 1, by omega⟩
  have hj₀_not : j₀ ∉ Sx := by
    simp only [Sx, j₀, mem_filter, mem_univ, true_and, mem_image, mem_Icc, not_exists, not_and]
    intro k ⟨_, hkm⟩ hkj
    by_cases hkt : k ≤ t.1
    · have := (gammaPartialSum_strictMonoOn hpos).monotoneOn
        (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) hkt; omega
    · have := (gammaPartialSum_strictMonoOn hpos).monotoneOn
        (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega)
        (show t.1 + 1 ≤ k by omega); omega
  have h1 : ∀ i : Fin n, (i.1 + 1 ∈ (Icc 1 (quotientM x w)).image (gammaPartialSum Δ)) ↔ i ∈ Sx :=
    fun _ ↦ by simp [Sx]
  have h2 : ∀ i : Fin n, i.1 + 1 = j ↔ i = j₀ := fun _ ↦ by simp [j₀, Fin.ext_iff]; omega
  rw [mem_upsilonSet_iff]
  refine ⟨fun i ↦ by rw [gammaVec_apply]; split_ifs <;> linarith, ?_, ?_, ?_⟩
  · have hdec : ∀ i : Fin n, gammaVec x (remainderR x w) Δ j i =
        (if i ∈ Sx then x else 0) + (if i = j₀ then remainderR x w else 0) := fun i ↦ by
      rw [gammaVec_apply]; simp only [h1, h2]
      split_ifs with ha hb
      · exact absurd (hb ▸ ha) hj₀_not
      all_goals ring
    change ∑ i : Fin n, gammaVec x (remainderR x w) Δ j i ≤ w
    simp_rw [hdec, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, hSx_card,
      sum_ite_eq', mem_univ, ite_true]
    rw [remainderR_apply, quotientM_apply]; ring_nf; exact le_rfl
  · convert hSx_card using 2; ext i
    simp only [mem_filter, mem_univ, true_and, gammaVec_apply, h1]
    split_ifs with ha hb
    · exact ⟨fun _ ↦ ha, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h hrx.ne, fun h ↦ absurd h ha⟩
    · exact ⟨fun h ↦ absurd h hx.ne, fun h ↦ absurd h ha⟩
  · refine card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [gammaVec_apply]; simp only [h1, h2, hj₀_not, ↓reduceIte]

/-- Every vector in `Γ_δ(x, w)` belongs to the discrete feasible domain `Υ`. -/
theorem gammaSet_subset_upsilonSet {n : ℕ} {x w : ℝ} {δ : ℕ} (hx : 0 < x) (hw0 : 0 < w) :
    gammaSet n x w δ ⊆ upsilonSet n x w := fun _ hv ↦ by
  rcases mem_gammaSet_iff.mp hv with ⟨_, _, Δ, t, j, hcfg, hmid, rfl⟩
  rcases isGammaGapConfig_iff.mp hcfg with ⟨hpos, hsum, _, hΔt, _⟩
  have h0 := mem_intInterval_iff.mp (isMiddlePoint_iff.mp hmid).1
  exact gammaVec_mem_upsilonSet hx hw0 hpos hsum t h0.1 (hΔt ▸ h0.2)

/-- Nonemptiness characterization of `Γ_δ(x, w)` for `0 < w < n x`. -/
theorem gammaSet_nonempty_iff {n : ℕ} {x w : ℝ} {δ : ℕ}
    (hx : 0 < x) (hw0 : 0 < w) (hwn : w < (n : ℝ) * x) :
    (gammaSet n x w δ).Nonempty ↔ tauU n (quotientM x w) ≤ δ ∧ δ ≤ n + 1 - quotientM x w := by
  let m := quotientM x w; have hmn : m < n := quotientM_lt_n hx hw0.le hwn
  constructor
  · rintro ⟨_, hv⟩
    rcases mem_gammaSet_iff.mp hv with ⟨_, _, Δ, t, _, hcfg, _, _⟩
    rcases isGammaGapConfig_iff.mp hcfg with ⟨hpos, hsum, hle, hΔt, _⟩
    refine ⟨?_, ?_⟩
    · rw [tauU_apply, Nat.ceil_le, div_le_iff₀ (by positivity)]
      have hc : ((n + 1 : ℕ) : ℝ) ≤ (((m + 1) * δ : ℕ) : ℝ) := by
        exact_mod_cast (hsum ▸ (sum_le_sum fun k _ ↦ hle k).trans (by simp [m]))
      push_cast at hc; linarith
    · have h1 := add_sum_erase univ Δ (mem_univ t)
      have h2 : m ≤ ∑ k ∈ univ.erase t, Δ k :=
        (by simp [m] : m = ∑ _ ∈ univ.erase t, 1).trans_le (sum_le_sum fun k _ ↦ hpos k)
      omega
  · rintro ⟨hlow, hhigh⟩; change tauU n m ≤ δ at hlow; change δ ≤ n + 1 - m at hhigh
    have h2 : 2 ≤ δ := (two_le_tauU_of_lt hmn).trans hlow
    by_cases hm0 : m = 0
    · have hwx : w < x := by
        have hfl : ⌊w / x⌋₊ = 0 := quotientM_apply x w ▸ hm0
        exact (div_lt_one hx).mp (Nat.floor_eq_zero.mp hfl)
      have htau0 : tauU n m = n + 1 := by
        rw [hm0, tauU_apply]; norm_num; exact_mod_cast Nat.ceil_natCast (n + 1)
      rcases exists_isMiddlePoint (by omega : 1 ≤ n) with ⟨j, hmid⟩
      refine ⟨fun i : Fin n ↦ if i.1 + 1 = j then w else 0, ?_⟩
      rw [show δ = n + 1 by omega, mem_gammaSet_succ_of_lt (by omega) hx hwx]
      exact ⟨j, hmid, rfl⟩
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      let b := n + 1 - δ
      have hb_le : b ≤ m * δ := by
        rw [tauU_apply, Nat.ceil_le, div_le_iff₀ (by positivity)] at hlow
        have hnat : n + 1 ≤ δ * (m + 1) := by exact_mod_cast hlow
        have : δ * (m + 1) = m * δ + δ := by ring
        dsimp [b]; omega
      let d : Fin m → ℕ := canonicalEquipartition m b
      let Δ : Fin (m + 1) → ℕ := Fin.cases δ d
      have hd_le : ∀ i : Fin m, d i ≤ δ := fun i ↦ by
        rcases eq_or_lt_of_le hb_le with hbeq | hblt
        · dsimp [d]; rw [canonicalEquipartition_def, hbeq, Nat.mul_mod_right,
            Nat.mul_div_cancel_left _ hm_pos]; simp
        · have := Nat.div_lt_of_lt_mul (by linarith : b < m * δ)
          rcases canonicalEquipartition_eq_div_or_succ m b i with hq | hq <;> dsimp [d] <;> omega
      have hcfg : IsGammaGapConfig n m δ Δ 0 := isGammaGapConfig_iff.mpr
        ⟨Fin.cases (by simp [Δ]; omega) (fun i ↦ one_le_canonicalEquipartition (by omega) i),
         by rw [Fin.sum_univ_succ]; simp only [Δ, Fin.cases_zero, Fin.cases_succ]
            rw [sum_canonicalEquipartition hm_pos b]; omega,
         Fin.cases le_rfl hd_le, rfl,
         isBalancedOn_iff.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
           simp only [mem_erase, mem_univ, and_true] at hk₁ hk₂
           rcases Fin.exists_succ_eq_of_ne_zero hk₁ with ⟨i₁, rfl⟩
           rcases Fin.exists_succ_eq_of_ne_zero hk₂ with ⟨i₂, rfl⟩
           simpa [Δ] using isBalancedOn_iff.mp (isBalancedOn_canonicalEquipartition m b)
             i₁ (mem_univ _) i₂ (mem_univ _)⟩
      rcases exists_isMiddlePoint
        (by omega : gammaPartialSum Δ 0 + 1 ≤ gammaPartialSum Δ 0 + δ - 1) with ⟨j, hmid⟩
      exact ⟨gammaVec x (remainderR x w) Δ j,
        mem_gammaSet_iff.mpr ⟨by omega, by omega, Δ, 0, j, hcfg, hmid, rfl⟩⟩

/-! ### Equipartition Cost, Parity Step `η`, Gap Objective `g`, and Forward Differences -/

/-- Balanced sum of `d_k (d_k - 1) / 2` over `a` parts summing to `b` equals `h(a, b)`. -/
theorem sum_binomTwoReal_eq_hFunc {ι : Type*} {s : Finset ι} {d : ι → ℕ} {a b : ℕ}
    (ha0 : 0 < a) (ha : s.card = a) (hb : ∑ k ∈ s, d k = b) (hbal : IsBalancedOn s d) :
    ∑ k ∈ s, ((d k : ℝ) * ((d k : ℝ) - 1) / 2) = hFunc a b := by
  rw [hFunc_apply]
  simpa only [binomTwoReal_def] using hbal.sum_eq_equipartitionCost ha ha0 hb binomTwoReal

/-- Forward difference `h(a, b + 1) - h(a, b) = ⌊b / a⌋₊`. -/
theorem hFunc_succ_sub {a : ℕ} (ha : 0 < a) (b : ℕ) :
    hFunc a (b + 1) - hFunc a b = ((b / a : ℕ) : ℝ) := by
  rw [hFunc_apply, hFunc_apply]; exact equipartitionCost_binomTwoReal_succ_sub ha b

/-- Parity step `η(δ) = ⌊(δ + 1)/2⌋ ⌈(δ + 1)/2⌉ - ⌊δ/2⌋ ⌈δ/2⌉`. -/
noncomputable def etaFunc (δ : ℕ) : ℝ :=
  (⌊((δ : ℝ) + 1) / 2⌋ : ℝ) * (⌈((δ : ℝ) + 1) / 2⌉ : ℝ) -
    (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ)

@[simp]
theorem etaFunc_apply (δ : ℕ) :
    etaFunc δ = (⌊((δ : ℝ) + 1) / 2⌋ : ℝ) * (⌈((δ : ℝ) + 1) / 2⌉ : ℝ) -
      (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ) := by rfl

/-- Unapplied definitional formula for `etaFunc`. -/
theorem etaFunc_def :
    etaFunc = fun δ : ℕ ↦ (⌊((δ : ℝ) + 1) / 2⌋ : ℝ) * (⌈((δ : ℝ) + 1) / 2⌉ : ℝ) -
      (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ) := by rfl

/-- Quadratic parity identity `4 ⌊δ/2⌋ ⌈δ/2⌉ = if Even δ then δ² else δ² - 1`. -/
theorem four_mul_floor_div_two_mul_ceil_div_two (δ : ℕ) :
    4 * (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ) =
      if Even δ then (δ : ℝ) ^ 2 else (δ : ℝ) ^ 2 - 1 := by
  rw [floor_nat_div_two, ceil_nat_div_two]
  rcases Nat.even_or_odd δ with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp only [show Even δ from ⟨k, hk⟩, ↓reduceIte]; subst hk
    rw [show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega]; push_cast; ring
  · simp only [Nat.not_even_iff_odd.mpr ⟨k, hk⟩, ↓reduceIte]; subst hk
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    push_cast; ring

/-- Explicit piecewise parity formula `η(δ) = (if Even δ then δ else δ + 1) / 2`. -/
theorem etaFunc_eq_ite (δ : ℕ) :
    etaFunc δ = (if Even δ then (δ : ℝ) else (δ : ℝ) + 1) / 2 := by
  have h1 := four_mul_floor_div_two_mul_ceil_div_two δ
  have h2 := four_mul_floor_div_two_mul_ceil_div_two (δ + 1)
  rw [show ((δ + 1 : ℕ) : ℝ) = (δ : ℝ) + 1 by push_cast; ring] at h2; rw [etaFunc_apply]
  rcases Nat.even_or_odd δ with hev | hodd
  · simp only [hev, Nat.not_even_iff_odd.mpr hev.add_one, ↓reduceIte] at h1 h2 ⊢; linarith
  · simp only [Nat.not_even_iff_odd.mpr hodd, hodd.add_one, ↓reduceIte] at h1 h2 ⊢; linarith

private lemma card_fin_pairs_eq {n : ℕ} (P : Fin n × Fin n → Prop) [DecidablePred P]
    (Q : Finset (ℕ × ℕ)) (hQ : ∀ q ∈ Q, 1 ≤ q.1 ∧ q.1 ≤ n ∧ 1 ≤ q.2 ∧ q.2 ≤ n)
    (hiff : ∀ p : Fin n × Fin n, P p ↔ (p.1.1 + 1, p.2.1 + 1) ∈ Q) :
    (univ.filter P).card = Q.card :=
  card_bij (fun p _ ↦ (p.1.1 + 1, p.2.1 + 1)) (fun _ hp ↦ (hiff _).mp (mem_filter.mp hp).2)
    (fun _ _ _ _ h ↦ by ext <;> simp only [Prod.mk.injEq] at h <;> omega)
    (fun q hq ↦ have := hQ q hq; ⟨(⟨q.1 - 1, by omega⟩, ⟨q.2 - 1, by omega⟩),
      mem_filter.mpr ⟨mem_univ _, (hiff _).mpr (by convert hq <;> dsimp <;> omega)⟩,
      by ext <;> dsimp <;> omega⟩)

private lemma card_upper_tri_range (d : ℕ) :
    (((range d ×ˢ range d).filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2).card : ℝ) = binomTwoReal (d + 1) := by
  induction d with
  | zero => simp [binomTwoReal_def]
  | succ d ih =>
    have hsp : (range (d + 1) ×ˢ range (d + 1)).filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2) =
        ((range d ×ˢ range d).filter fun p ↦ p.1 ≤ p.2) ∪
          (range (d + 1)).image (fun i ↦ (i, d)) := by
      ext ⟨i, j⟩; simp only [mem_filter, mem_product, mem_range, mem_union, mem_image,
        Prod.mk.injEq]
      refine ⟨fun h ↦ if hj : j = d then Or.inr ⟨i, by omega, rfl, hj.symm⟩ else Or.inl (by omega),
        fun h ↦ by rcases h with h | ⟨_, _, rfl, rfl⟩ <;> omega⟩
    rw [hsp, card_union_of_disjoint (disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [mem_filter, mem_product, mem_range, mem_image] at h1 h2
        rcases h2 with ⟨_, _, rfl⟩; omega),
      card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_range, Nat.cast_add,
      ih, binomTwoReal_def, binomTwoReal_def]; push_cast; ring

/-- Closed-form gap objective formula `f(v(Δ, j)) = x ∑ ψ(Δ_k) - r (j - i_t)(i_{t+1} - j)`. -/
theorem objF_gammaVec {n m : ℕ} {x r : ℝ}
    (hx : 0 < x) (hr0 : 0 ≤ r) (hrx : r < x)
    {Δ : Fin (m + 1) → ℕ} (hpos : ∀ k, 1 ≤ Δ k) (hsum : ∑ k, Δ k = n + 1)
    (t : Fin (m + 1)) {j : ℕ}
    (hj1 : gammaPartialSum Δ t.1 + 1 ≤ j) (hj2 : j ≤ gammaPartialSum Δ t.1 + Δ t - 1) :
    objF (n := n) x (gammaVec (n := n) x r Δ j) =
      x * ∑ k : Fin (m + 1), binomTwoReal (Δ k) -
        r * ((j : ℝ) - gammaPartialSum Δ t.1) * (gammaPartialSum Δ (t.1 + 1) - j) := by
  classical
  have hps_next : gammaPartialSum Δ (t.1 + 1) = gammaPartialSum Δ t.1 + Δ t :=
    gammaPartialSum_succ Δ t.2
  have hj_le_n : j ≤ n := by
    have := (gammaPartialSum_le_of_sum hpos hsum (show t.1 + 1 ≤ m + 1 by omega)).2; omega
  have hps_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ m + 1 → gammaPartialSum Δ a ≤ gammaPartialSum Δ b :=
    fun hab hb ↦ (gammaPartialSum_strictMonoOn hpos).monotoneOn
      (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) hab
  let j₀ : Fin n := ⟨j - 1, by omega⟩
  let Sx : Finset (Fin n) :=
    univ.filter fun i : Fin n ↦ i.1 + 1 ∈ (Icc 1 m).image (gammaPartialSum Δ)
  let P : Finset (Fin n × Fin n) := univ.filter fun p ↦ p.1 ≤ p.2
  let Ps : Fin (m + 1) → Finset (Fin n × Fin n) := fun s ↦ univ.filter fun p ↦ p.1 ≤ p.2 ∧
    gammaPartialSum Δ s.1 + 1 ≤ p.1.1 + 1 ∧ p.2.1 + 1 ≤ gammaPartialSum Δ (s.1 + 1) - 1
  have hobj_P : objF (n := n) x (gammaVec (n := n) x r Δ j) =
      ∑ p ∈ P, max (x - ∑ i ∈ Icc p.1 p.2, gammaVec (n := n) x r Δ j i) 0 := by
    rw [objF_apply, sum_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun k _ ↦ ?_; rw [← sum_filter]; congr 1; ext l; simp
  have hdisj_iff : ∀ p ∈ P, (Icc p.1 p.2 ∩ Sx = ∅) ↔ ∃ s : Fin (m + 1), p ∈ Ps s := by
    intro p hp; simp only [P, mem_filter, mem_univ, true_and] at hp
    constructor
    · intro hdisj
      let K := univ.filter fun s : Fin (m + 1) ↦ gammaPartialSum Δ s.1 < p.1.1 + 1
      have hK0 : (0 : Fin (m + 1)) ∈ K := by simp [K]
      let s : Fin (m + 1) := K.max' ⟨0, hK0⟩
      have hs_lt : gammaPartialSum Δ s.1 < p.1.1 + 1 := (mem_filter.mp (max'_mem K ⟨0, hK0⟩)).2
      have hnext_ge : p.2.1 + 1 ≤ gammaPartialSum Δ (s.1 + 1) - 1 := by
        by_contra hlt
        have hs1_le : s.1 + 1 ≤ m := by
          by_contra hgt
          have : gammaPartialSum Δ (s.1 + 1) = n + 1 := by
            rw [show s.1 + 1 = m + 1 by omega, gammaPartialSum_top, hsum]
          omega
        have hq_pos := (gammaPartialSum_le_of_sum hpos hsum (by omega : s.1 + 1 ≤ m + 1)).1
        have hq_ge : p.1.1 + 1 ≤ gammaPartialSum Δ (s.1 + 1) := by
          by_contra hq_lt
          have hle' := le_max' K ⟨s.1 + 1, by omega⟩
            (mem_filter.mpr ⟨mem_univ _, Nat.lt_of_not_ge hq_lt⟩)
          simp only [Fin.le_iff_val_le_val] at hle'; omega
        let q : Fin n := ⟨gammaPartialSum Δ (s.1 + 1) - 1, by omega⟩
        exact notMem_empty q (hdisj ▸ mem_inter.mpr
          ⟨by rw [mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; dsimp [q]; omega,
           by simp only [Sx, q, mem_filter, mem_univ, true_and, mem_image, mem_Icc]
              exact ⟨s.1 + 1, ⟨by omega, hs1_le⟩, by omega⟩⟩)
      exact ⟨s, by simp only [Ps, mem_filter, mem_univ, true_and]; omega⟩
    · rintro ⟨s, hs⟩; simp only [Ps, mem_filter, mem_univ, true_and] at hs
      rw [eq_empty_iff_forall_notMem]; intro i hi
      simp only [mem_inter, mem_Icc, Fin.le_iff_val_le_val, Sx, mem_filter, mem_univ, true_and,
        mem_image] at hi
      rcases hi.2 with ⟨k, ⟨_, hkm⟩, hki⟩
      by_cases hks : k ≤ s.1
      · have := hps_mono hks (by omega); omega
      · have := hps_mono (show s.1 + 1 ≤ k by omega) (by omega); omega
  have hPs_disj : Pairwise fun s₁ s₂ ↦ Disjoint (Ps s₁) (Ps s₂) := fun s₁ s₂ hne ↦ by
    dsimp only; rw [disjoint_left]; intro p hp₁ hp₂
    simp only [Ps, mem_filter, mem_univ, true_and] at hp₁ hp₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hps_mono (show s₁.1 + 1 ≤ s₂.1 by omega) (by omega); omega
    · have := hps_mono (show s₂.1 + 1 ≤ s₁.1 by omega) (by omega); omega
  have hPs_sub : ∀ s, Ps s ⊆ P := fun _ _ hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
  have hsplit_P : ∑ p ∈ P, max (x - ∑ i ∈ Icc p.1 p.2, gammaVec x r Δ j i) 0 =
      ∑ s : Fin (m + 1), ∑ p ∈ Ps s, max (x - ∑ i ∈ Icc p.1 p.2, gammaVec x r Δ j i) 0 := by
    rw [← sum_biUnion (fun _ _ _ _ hne ↦ hPs_disj hne)]
    refine (sum_subset (biUnion_subset.mpr fun s _ ↦ hPs_sub s) fun p hp hnot ↦ ?_).symm
    have hne : ¬ (Icc p.1 p.2 ∩ Sx = ∅) := fun hd ↦ hnot (by
      rcases (hdisj_iff p hp).mp hd with ⟨s, hs⟩; exact mem_biUnion.mpr ⟨s, mem_univ s, hs⟩)
    rcases nonempty_iff_ne_empty.mpr hne with ⟨i₀, hi₀⟩; rw [mem_inter] at hi₀
    have hi₀v : gammaVec x r Δ j i₀ = x := by rw [gammaVec_apply]; simp [(mem_filter.mp hi₀.2).2]
    exact max_eq_right (sub_nonpos.mpr (le_trans (le_of_eq hi₀v.symm)
      (single_le_sum (f := gammaVec x r Δ j)
        (fun i _ ↦ by rw [gammaVec_apply]; split_ifs <;> linarith) hi₀.1)))
  have hPs_sum : ∀ s : Fin (m + 1),
      ∑ p ∈ Ps s, max (x - ∑ i ∈ Icc p.1 p.2, gammaVec x r Δ j i) 0 =
        x * binomTwoReal (Δ s) - r * ((Ps s).filter fun p ↦ j₀ ∈ Icc p.1 p.2).card := fun s ↦ by
    have hterm : ∀ p ∈ Ps s, max (x - ∑ i ∈ Icc p.1 p.2, gammaVec x r Δ j i) 0 =
        x - if j₀ ∈ Icc p.1 p.2 then r else 0 := fun p hp ↦ by
      have hdisj := (hdisj_iff p (hPs_sub s hp)).mpr ⟨s, hp⟩
      have hv : ∀ i ∈ Icc p.1 p.2, gammaVec x r Δ j i = if i = j₀ then r else 0 := fun i hi ↦ by
        have hni : i ∉ Sx := fun h ↦ notMem_empty i (hdisj ▸ mem_inter.mpr ⟨hi, h⟩)
        rw [gammaVec_apply]
        have h1 : ¬ (i.1 + 1 ∈ (Icc 1 m).image (gammaPartialSum Δ)) :=
          fun h ↦ hni (mem_filter.mpr ⟨mem_univ _, h⟩)
        have h2 : i.1 + 1 = j ↔ i = j₀ := by simp [j₀, Fin.ext_iff]; omega
        simp only [h1, h2, ↓reduceIte]
      rw [sum_congr rfl hv, sum_ite_eq']; split_ifs <;> exact max_eq_left (by linarith)
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_comm _ x, mul_comm _ r]; congr 2
    have htop_s := (gammaPartialSum_le_of_sum hpos hsum (show s.1 + 1 ≤ m + 1 by omega)).2
    have hps_s : gammaPartialSum Δ (s.1 + 1) = gammaPartialSum Δ s.1 + Δ s :=
      gammaPartialSum_succ Δ s.2
    have hbij : (Ps s).card = ((range (Δ s - 1) ×ˢ range (Δ s - 1)).filter
        fun q : ℕ × ℕ ↦ q.1 ≤ q.2).card :=
      card_bij (fun p _ ↦ (p.1.1 - gammaPartialSum Δ s.1, p.2.1 - gammaPartialSum Δ s.1))
        (fun p hp ↦ by
          simp only [Ps, mem_filter, mem_univ, true_and, mem_product, mem_range,
            Fin.le_iff_val_le_val] at hp ⊢; omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Ps, mem_filter, mem_univ, true_and] at hp₁ hp₂
          simp only [Prod.mk.injEq] at h; ext <;> omega)
        (fun q hq ↦ by
          simp only [mem_filter, mem_product, mem_range] at hq
          refine ⟨(⟨q.1 + gammaPartialSum Δ s.1, by omega⟩,
            ⟨q.2 + gammaPartialSum Δ s.1, by omega⟩), ?_, by ext <;> dsimp <;> omega⟩
          simp only [Ps, mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val]; omega)
    rw [hbij, card_upper_tri_range, show Δ s - 1 + 1 = Δ s by have := hpos s; omega]
  have hfilt_ne : ∀ s : Fin (m + 1), s ≠ t →
      ((Ps s).filter fun p ↦ j₀ ∈ Icc p.1 p.2).card = 0 := fun s hne ↦ by
    rw [card_eq_zero, filter_eq_empty_iff]; intro p hp hj
    simp only [Ps, mem_filter, mem_univ, true_and, mem_Icc, Fin.le_iff_val_le_val, j₀] at hp hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hps_mono (show s.1 + 1 ≤ t.1 by omega) (by omega); omega
    · have := hps_mono (show t.1 + 1 ≤ s.1 by omega) (by omega); omega
  have hfilt_t : (((Ps t).filter fun p ↦ j₀ ∈ Icc p.1 p.2).card : ℝ) =
      ((j : ℝ) - gammaPartialSum Δ t.1) * (gammaPartialSum Δ (t.1 + 1) - j) := by
    let L₁ := Icc (gammaPartialSum Δ t.1 + 1) j; let L₂ := Icc j (gammaPartialSum Δ (t.1 + 1) - 1)
    have htop_t := (gammaPartialSum_le_of_sum hpos hsum (show t.1 + 1 ≤ m + 1 by omega)).2
    have hbij : ((Ps t).filter fun p ↦ j₀ ∈ Icc p.1 p.2).card = (L₁ ×ˢ L₂).card := by
      rw [filter_filter]
      exact card_fin_pairs_eq _ _
        (fun q hq ↦ by simp only [L₁, L₂, mem_product, mem_Icc] at hq; omega)
        (fun p ↦ by simp only [L₁, L₂, j₀, mem_product, mem_Icc, Fin.le_iff_val_le_val]; omega)
    rw [hbij, card_product, Nat.card_Icc, Nat.card_Icc,
      show j + 1 - (gammaPartialSum Δ t.1 + 1) = j - gammaPartialSum Δ t.1 by omega,
      show gammaPartialSum Δ (t.1 + 1) - 1 + 1 - j = gammaPartialSum Δ (t.1 + 1) - j by omega,
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hsum_f : ∑ s : Fin (m + 1), (((Ps s).filter fun p ↦ j₀ ∈ Icc p.1 p.2).card : ℝ) =
      (((Ps t).filter fun p ↦ j₀ ∈ Icc p.1 p.2).card : ℝ) :=
    sum_eq_single t (fun s _ hne ↦ by rw [hfilt_ne s hne, Nat.cast_zero])
      (fun h ↦ (h (mem_univ t)).elim)
  rw [hobj_P, hsplit_P]; simp_rw [hPs_sum, sum_sub_distrib, ← mul_sum]; rw [hsum_f, hfilt_t]; ring

private lemma middlePoint_real_prod_eq {a b j : ℕ} (hab : a + 2 ≤ b)
    (hmid : IsMiddlePoint (a + 1) (b - 1) j) :
    ((j : ℝ) - a) * ((b : ℝ) - j) =
      (⌊((b - a : ℕ) : ℝ) / 2⌋ : ℝ) * (⌈((b - a : ℕ) : ℝ) / 2⌉ : ℝ) := by
  have h0 := mem_intInterval_iff.mp (isMiddlePoint_iff.mp hmid).1
  have hc : (((j - a) * (b - j) : ℕ) : ℝ) = (((b - a) / 2 * ((b - a + 1) / 2) : ℕ) : ℝ) :=
    congrArg Nat.cast ((middlePoint_mul_eq_iff (i_t := a) (i_next := b) h0.1 h0.2).mpr hmid)
  push_cast [Nat.cast_sub (by omega : a ≤ j), Nat.cast_sub (by omega : j ≤ b)] at hc
  rw [hc]; exact nat_div_two_mul_eq_floor_mul_ceil (b - a)

/-- Constant objective value of `f` on `Γ_{n + 1}(x, w)` when `0 < w < x` (`m = 0`). -/
theorem objF_eq_of_mem_gammaSet_of_quotientM_eq_zero {n : ℕ} {x w : ℝ} {δ : ℕ} {v : Fin n → ℝ}
    (hx : 0 < x) (hw0 : 0 < w) (hwx : w < x) (hv : v ∈ gammaSet n x w δ) :
    objF x v = x * binomTwoReal (n + 1) -
      w * (⌊((n : ℝ) + 1) / 2⌋ : ℝ) * (⌈((n : ℝ) + 1) / 2⌉ : ℝ) := by
  have hm := quotientM_eq_zero_of_lt hx hwx; have hr := remainderR_eq_self_of_lt hx hwx
  rcases mem_gammaSet_iff.mp hv with ⟨_, _, Δ, t, j, hcfg, hmid, rfl⟩
  rcases isGammaGapConfig_iff.mp hcfg with ⟨hpos, hsum, _, hΔt, _⟩
  have h0 := mem_intInterval_iff.mp (isMiddlePoint_iff.mp hmid).1
  rw [objF_gammaVec hx (zero_le_remainderR hx hw0.le) (remainderR_lt_x hx) hpos hsum t
    h0.1 (hΔt ▸ h0.2)]
  have hps0 : gammaPartialSum Δ t.1 = 0 := by rw [show t.1 = 0 by omega, gammaPartialSum_zero]
  have hps1 : gammaPartialSum Δ (t.1 + 1) = n + 1 := by
    rw [show t.1 + 1 = quotientM x w + 1 by omega, gammaPartialSum_top, hsum]
  have hΔeq : Δ t = n + 1 := by
    have := sum_eq_single (f := Δ) t (fun k _ hne ↦ by exfalso; apply hne; ext; omega)
      (fun h ↦ (h (mem_univ t)).elim); omega
  have hsum_eq : ∑ k : Fin (quotientM x w + 1), binomTwoReal (Δ k) = binomTwoReal (n + 1) := by
    rw [sum_eq_single t (fun k _ hne ↦ by exfalso; apply hne; ext; omega)
      (fun h ↦ (h (mem_univ t)).elim), hΔeq]
  have hprod := middlePoint_real_prod_eq (a := gammaPartialSum Δ t.1)
    (b := gammaPartialSum Δ (t.1 + 1)) (by omega)
    (by rw [hps0, hps1]; simpa only [hps0, zero_add, ← hΔt, hΔeq] using hmid)
  rw [hps0, hps1, Nat.sub_zero] at hprod
  rw [hsum_eq, hr, mul_assoc w, hps0, hps1, hprod, Nat.cast_add, Nat.cast_one, ← mul_assoc]

/-- Constant objective value `f(v) = A(δ; r)` on `Γ_δ(x, w)` when `m ≥ 1`. -/
theorem objF_eq_objA_of_mem_gammaSet {n : ℕ} {x w : ℝ} {δ : ℕ} {v : Fin n → ℝ}
    (hx : 0 < x) (hw0 : 0 < w) (hm : 1 ≤ quotientM x w) (hv : v ∈ gammaSet n x w δ) :
    objF x v = objA n (quotientM x w) x (remainderR x w) δ := by
  rcases mem_gammaSet_iff.mp hv with ⟨_, _, Δ, t, j, hcfg, hmid, rfl⟩
  rcases isGammaGapConfig_iff.mp hcfg with ⟨hpos, hsum, _, hΔt, hbal⟩
  have h0 := mem_intInterval_iff.mp (isMiddlePoint_iff.mp hmid).1
  have hps_next : gammaPartialSum Δ (t.1 + 1) = gammaPartialSum Δ t.1 + Δ t :=
    gammaPartialSum_succ Δ t.2
  rw [objF_gammaVec hx (zero_le_remainderR hx hw0.le) (remainderR_lt_x hx) hpos hsum t
    h0.1 (hΔt ▸ h0.2), objA_apply]
  have hprod := middlePoint_real_prod_eq (a := gammaPartialSum Δ t.1)
    (b := gammaPartialSum Δ (t.1 + 1)) (by omega) (by rw [hps_next, hΔt]; exact hmid)
  rw [hps_next, hΔt, Nat.add_sub_cancel_left] at hprod
  have hsum_split : ∑ k : Fin (quotientM x w + 1), binomTwoReal (Δ k) =
      hFunc (quotientM x w) (n + 1 - δ) + (δ : ℝ) * ((δ : ℝ) - 1) / 2 := by
    rw [← add_sum_erase univ _ (mem_univ t), hΔt, binomTwoReal_def, add_comm]; congr 1
    simpa only [binomTwoReal_def] using sum_binomTwoReal_eq_hFunc hm
      (by simp [card_erase_of_mem (mem_univ t)])
      (by have := add_sum_erase univ Δ (mem_univ t); omega) hbal
  rw [hsum_split, mul_assoc (remainderR x w), hps_next, hΔt, hprod, ← mul_assoc]

/-- Converse gap decomposition: every `v ∈ Υ` equals `gammaVec x r Δ j` for a positive
`(m + 1)`-tuple `Δ` summing to `n + 1` and `j` strictly inside some gap `t`. -/
theorem exists_gammaVec_of_mem_upsilonSet {n : ℕ} {x w : ℝ} {v : Fin n → ℝ}
    (hx : 0 < x) (hv : v ∈ upsilonSet n x w) :
    ∃ (Δ : Fin (quotientM x w + 1) → ℕ) (t : Fin (quotientM x w + 1)) (j : ℕ),
      (∀ k, 1 ≤ Δ k) ∧ (∑ k, Δ k = n + 1) ∧
      gammaPartialSum Δ t.1 + 1 ≤ j ∧ j ≤ gammaPartialSum Δ t.1 + Δ t - 1 ∧
      v = gammaVec (n := n) x (remainderR x w) Δ j := by
  classical
  let m := quotientM x w; let r := remainderR x w; have hrx := remainderR_lt_x (w := w) hx
  rcases mem_upsilonSet_iff.mp hv with ⟨hv0, hvw, hcardx, hcardr⟩
  let Sx : Finset (Fin n) := univ.filter fun i : Fin n ↦ v i = x
  have hSx_card : Sx.card = m := hcardx
  rcases card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcardr) with ⟨j₀, hj₀⟩
  have hj₀_val : v j₀ = r := (mem_filter.mp hj₀).2
  have hj₀_not_Sx : j₀ ∉ Sx := fun h ↦ hrx.ne' ((mem_filter.mp h).2.symm.trans hj₀_val)
  let emb : Fin m ↪o Fin n := Sx.orderEmbOfFin hSx_card
  let pos : ℕ → ℕ := fun k ↦
    if hk : k = 0 then 0 else if hkm : k ≤ m then (emb ⟨k - 1, by omega⟩).1 + 1 else n + 1
  have hpos0 : pos 0 = 0 := by simp [pos]
  have hpos_mid : ∀ {k : ℕ} (_ : 1 ≤ k) (hkm : k ≤ m), pos k = (emb ⟨k - 1, by omega⟩).1 + 1 :=
    fun {k} _ hkm ↦ by simp only [pos, show k ≠ 0 by omega, ↓reduceDIte, hkm]
  have hpos_top : pos (m + 1) = n + 1 := by
    simp only [pos, Nat.succ_ne_zero, ↓reduceDIte, Nat.not_succ_le_self]
  have hpos_mono : ∀ {a b : ℕ}, a < b → b ≤ m + 1 → pos a < pos b := fun {a b} hab hb ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha0
    · rcases eq_or_lt_of_le hb with rfl | hbm
      · rw [hpos0, hpos_top]; omega
      · rw [hpos0, hpos_mid (by omega) (by omega)]; omega
    · rcases eq_or_lt_of_le hb with rfl | hbm
      · rw [hpos_mid ha0 (by omega), hpos_top]; have := (emb ⟨a - 1, by omega⟩).2; omega
      · rw [hpos_mid ha0 (by omega), hpos_mid (by omega) (by omega)]
        have := emb.strictMono
          (show (⟨a - 1, by omega⟩ : Fin m) < ⟨b - 1, by omega⟩ by rw [Fin.lt_def]; dsimp; omega)
        omega
  let Δ : Fin (m + 1) → ℕ := fun k ↦ pos (k.1 + 1) - pos k.1
  have hΔ_pos : ∀ k, 1 ≤ Δ k := fun k ↦ by
    have := hpos_mono (show k.1 < k.1 + 1 by omega) (show k.1 + 1 ≤ m + 1 by omega)
    dsimp [Δ]; omega
  have hps_eq : ∀ k ≤ m + 1, gammaPartialSum Δ k = pos k := fun k ↦ by
    induction k with
    | zero => intro _; rw [gammaPartialSum_zero, hpos0]
    | succ k ih =>
      intro hk; rw [gammaPartialSum_succ Δ (by omega), ih (by omega)]
      have := hpos_mono (show k < k + 1 by omega) hk; dsimp [Δ]; omega
  let K := univ.filter fun s : Fin (m + 1) ↦ pos s.1 < j₀.1 + 1
  have hK0 : (0 : Fin (m + 1)) ∈ K := by simp [K, hpos0]
  let t : Fin (m + 1) := K.max' ⟨0, hK0⟩
  have ht_lt : pos t.1 < j₀.1 + 1 := (mem_filter.mp (max'_mem K ⟨0, hK0⟩)).2
  have ht_next : j₀.1 + 1 < pos (t.1 + 1) := by
    by_contra hle
    have ht1_le : t.1 + 1 ≤ m := by
      by_contra hgt; rw [show t.1 + 1 = m + 1 by omega, hpos_top] at hle; have := j₀.2; omega
    rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with heq | hlt
    · rw [hpos_mid (by omega) ht1_le] at heq
      exact hj₀_not_Sx ((show j₀ = emb ⟨t.1 + 1 - 1, by omega⟩ by ext; omega) ▸
        orderEmbOfFin_mem Sx hSx_card _)
    · have hle' := le_max' K ⟨t.1 + 1, by omega⟩ (mem_filter.mpr ⟨mem_univ _, hlt⟩)
      simp only [Fin.le_iff_val_le_val] at hle'; omega
  have hrest_zero : ∀ i : Fin n, i ∉ Sx → i ≠ j₀ → v i = 0 := fun i hiSx hij₀ ↦ by
    by_contra hne0; have hvi_pos : 0 < v i := lt_of_le_of_ne (hv0 i) (Ne.symm hne0)
    have hsum_ge : ∑ k ∈ insert i (insert j₀ Sx), v k ≤ ∑ k : Fin n, v k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ hv0 k
    rw [sum_insert (by simp [hij₀, hiSx]), sum_insert hj₀_not_Sx,
      sum_congr rfl (fun k hk ↦ (mem_filter.mp hk).2), sum_const, nsmul_eq_mul, hSx_card,
      hj₀_val] at hsum_ge
    have : w = (m : ℝ) * x + r := by dsimp [r, m]; rw [remainderR_apply, quotientM_apply]; ring
    linarith
  refine ⟨Δ, t, j₀.1 + 1, hΔ_pos, by rw [← gammaPartialSum_top, hps_eq (m + 1) le_rfl, hpos_top],
    by rw [hps_eq t.1 (by omega)]; omega, by rw [hps_eq t.1 (by omega)]; dsimp [Δ]; omega, ?_⟩
  funext i; rw [gammaVec_apply]
  have hmem : i.1 + 1 ∈ (Icc 1 (quotientM x w)).image (gammaPartialSum Δ) ↔ i ∈ Sx := by
    simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨k, ⟨hk1, hkm⟩, hki⟩ ↦ ?_, fun hi ↦ ?_⟩
    · rw [hps_eq k (by omega), hpos_mid hk1 hkm] at hki
      exact (show i = emb ⟨k - 1, by omega⟩ by ext; omega) ▸ orderEmbOfFin_mem Sx hSx_card _
    · have hrg : i ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact mem_coe.mpr hi
      rcases hrg with ⟨idx, rfl⟩
      exact ⟨idx.1 + 1, ⟨by omega, by omega⟩,
        by rw [hps_eq (idx.1 + 1) (by omega), hpos_mid (by omega) (by omega)]; rfl⟩
  simp only [hmem]; split_ifs with h1 h2
  · exact (mem_filter.mp h1).2
  · rw [show i = j₀ by ext; omega, hj₀_val]
  · exact hrest_zero i h1 (fun h ↦ h2 (congrArg (fun u : Fin n ↦ u.1 + 1) h))

private lemma floor_nat_sub_div_eq {n m δ : ℕ} (hm : 1 ≤ m) (hδn : δ ≤ n) :
    ⌊((n : ℝ) - δ) / m⌋ = (((n - δ) / m : ℕ) : ℤ) := by
  have h1 := Nat.mul_div_le (n - δ) m; have h2 := Nat.lt_mul_div_succ (n - δ) hm
  zify [hδn] at h1 h2; have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr1 : (m : ℝ) * ((((n - δ) / m : ℕ) : ℤ) : ℝ) ≤ (n : ℝ) - δ := by exact_mod_cast h1
  have hr2 : (n : ℝ) - δ < (m : ℝ) * ((((n - δ) / m : ℕ) : ℤ) : ℝ) + m := by exact_mod_cast h2
  exact Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hm0).mpr (by linarith), (div_lt_iff₀ hm0).mpr (by linarith)⟩

/-- One-step forward difference `A(δ + 1; r) - A(δ; r)` for `δ ≤ n`. -/
theorem objA_succ_sub {n m : ℕ} {x r : ℝ} (hm : 1 ≤ m) {δ : ℕ} (hδn : δ ≤ n) :
    objA n m x r (δ + 1) - objA n m x r δ =
      (δ : ℝ) * (x - r / 2) - x * (⌊((n : ℝ) - δ) / m⌋ : ℝ) - if Odd δ then r / 2 else 0 := by
  rw [objA_apply, objA_apply]
  have hh : hFunc m (n + 1 - (δ + 1)) - hFunc m (n + 1 - δ) = -(((n - δ) / m : ℕ) : ℝ) := by
    rw [show n + 1 - δ = (n - δ) + 1 by omega, show n + 1 - (δ + 1) = n - δ by omega]
    linarith [hFunc_succ_sub hm (n - δ)]
  have hfl : (⌊((n : ℝ) - δ) / m⌋ : ℝ) = (((n - δ) / m : ℕ) : ℝ) := by
    rw [floor_nat_sub_div_eq hm hδn]; push_cast; rfl
  have heta := etaFunc_eq_ite δ; rw [etaFunc_apply] at heta
  rw [show ((δ + 1 : ℕ) : ℝ) = (δ : ℝ) + 1 by push_cast; ring]
  have halg : x * (hFunc m (n + 1 - (δ + 1)) + ((δ : ℝ) + 1) * (((δ : ℝ) + 1) - 1) / 2) -
      r * (⌊((δ : ℝ) + 1) / 2⌋ : ℝ) * (⌈((δ : ℝ) + 1) / 2⌉ : ℝ) -
      (x * (hFunc m (n + 1 - δ) + (δ : ℝ) * ((δ : ℝ) - 1) / 2) -
        r * (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ)) =
      (δ : ℝ) * x - x * (⌊((n : ℝ) - δ) / m⌋ : ℝ) -
        r * ((if Even δ then (δ : ℝ) else (δ : ℝ) + 1) / 2) := by
    calc _ = x * (hFunc m (n + 1 - (δ + 1)) - hFunc m (n + 1 - δ) + (δ : ℝ)) -
          r * ((⌊((δ : ℝ) + 1) / 2⌋ : ℝ) * (⌈((δ : ℝ) + 1) / 2⌉ : ℝ) -
            (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ)) := by ring
      _ = _ := by rw [hh, heta, hfl]; ring
  rw [halg]; rcases Nat.even_or_odd δ with hev | hodd
  · simp only [hev, Nat.not_odd_iff_even.mpr hev, ↓reduceIte]; ring
  · simp only [Nat.not_even_iff_odd.mpr hodd, hodd, ↓reduceIte]; ring

/-- Two-step forward difference `A(δ + 2; r) - A(δ; r) = ϕ(δ)` for `δ + 1 ≤ n`. -/
theorem objA_add_two_sub {n m : ℕ} {x r : ℝ} (hm : 1 ≤ m) {δ : ℕ} (hδn : δ + 1 ≤ n) :
    objA n m x r (δ + 2) - objA n m x r δ = phiFunc n m x r δ := by
  have hd1 := objA_succ_sub (x := x) (r := r) hm (by omega : δ ≤ n)
  have hd2 := objA_succ_sub (x := x) (r := r) hm hδn
  rw [phiFunc_apply]
  rw [show ((δ + 1 : ℕ) : ℝ) = (δ : ℝ) + 1 by push_cast; ring,
    show ((n : ℝ) - ((δ : ℝ) + 1)) / m = ((n : ℝ) - δ - 1) / m by ring] at hd2
  rcases Nat.even_or_odd δ with hev | hodd
  · simp only [Nat.not_odd_iff_even.mpr hev, hev.add_one, ↓reduceIte] at hd1 hd2; linarith
  · simp only [hodd, Nat.not_odd_iff_even.mpr hodd.add_one, ↓reduceIte] at hd1 hd2; linarith

/-- Strict monotonicity of `ϕ(δ)` in `δ : ℕ` whenever `1 ≤ m`, `0 < x`, and `r < x`. -/
theorem strictMono_phiFunc {n m : ℕ} {x r : ℝ} (hm : 1 ≤ m) (hx : 0 < x) (hrx : r < x) :
    StrictMono (phiFunc n m x r) := fun a b hab ↦ by
  rw [phiFunc_apply, phiFunc_apply]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have habR : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have h1 : (⌊((n : ℝ) - b - 1) / m⌋ : ℝ) ≤ (⌊((n : ℝ) - a - 1) / m⌋ : ℝ) :=
    Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hm0.le))
  have h2 : (⌊((n : ℝ) - b) / m⌋ : ℝ) ≤ (⌊((n : ℝ) - a) / m⌋ : ℝ) :=
    Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hm0.le))
  nlinarith

/-! ### Bisection Implementation Bounds and Numerical Demonstration -/

private lemma deltaOdd_eq_of {n m d : ℕ} {x r : ℝ} (hodd : Odd d) (hpos : 0 < phiFunc n m x r d)
    (hmin : ∀ k < d, Odd k → phiFunc n m x r k ≤ 0) : deltaOdd n m x r = d := by
  rw [deltaOdd_apply]; refine le_antisymm (Nat.sInf_le ⟨hodd, hpos⟩) (le_csInf ⟨d, hodd, hpos⟩ ?_)
  rintro k ⟨hk_odd, hk_pos⟩; by_contra hlt; linarith [hmin k (by omega) hk_odd]

private lemma deltaEven_eq_of {n m d : ℕ} {x r : ℝ} (hd0 : 0 < d) (hev : Even d)
    (hpos : 0 < phiFunc n m x r d) (hmin : ∀ k < d, 0 < k → Even k → phiFunc n m x r k ≤ 0) :
    deltaEven n m x r = d := by
  rw [deltaEven_apply]
  refine le_antisymm (Nat.sInf_le ⟨hd0, hev, hpos⟩) (le_csInf ⟨d, hd0, hev, hpos⟩ ?_)
  rintro k ⟨hk0, hk_ev, hk_pos⟩; by_contra hlt; linarith [hmin k (by omega) hk0 hk_ev]

private lemma phiFunc_five_two_one_half :
    phiFunc 5 2 1 (1 / 2) 1 = -1 ∧ phiFunc 5 2 1 (1 / 2) 2 = 3 / 2 ∧
      phiFunc 5 2 1 (1 / 2) 3 = 4 := by
  simp only [phiFunc_apply, Nat.cast_ofNat, Nat.cast_one]
  rw [Int.floor_eq_iff.mpr (by norm_num : (1 : ℤ) ≤ ((5 : ℝ) - 1 - 1) / 2 ∧ _),
    Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((5 : ℝ) - 1) / 2 ∧ _),
    Int.floor_eq_iff.mpr (by norm_num : (1 : ℤ) ≤ ((5 : ℝ) - 2 - 1) / 2 ∧ _),
    Int.floor_eq_iff.mpr (by norm_num : (0 : ℤ) ≤ ((5 : ℝ) - 3 - 1) / 2 ∧ _),
    Int.floor_eq_iff.mpr (by norm_num : (1 : ℤ) ≤ ((5 : ℝ) - 3) / 2 ∧ _)]; norm_num

/-- Counterexample: the printed upper bisection bound `δ_+` fails at `x = 1` (`n = 5, w = 5/2`). -/
theorem bisection_counterexample_unit_scale :
    quotientM 1 (5 / 2) = 2 ∧ remainderR 1 (5 / 2) = 1 / 2 ∧
      deltaOdd 5 2 1 (1 / 2) = 3 ∧ printedDeltaPlus 5 2 1 (1 / 2) = 12 / 5 ∧
      ¬ ((deltaOdd 5 2 1 (1 / 2) : ℝ) ≤ printedDeltaPlus 5 2 1 (1 / 2)) := by
  have hm : quotientM 1 (5 / 2) = 2 := by
    rw [quotientM_apply, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hr : remainderR 1 (5 / 2) = 1 / 2 := by
    rw [remainderR_apply, ← quotientM_apply, hm]; norm_num
  obtain ⟨hp1, _, hp3⟩ := phiFunc_five_two_one_half
  have hodd3 : deltaOdd 5 2 1 (1 / 2) = 3 := deltaOdd_eq_of ⟨1, by omega⟩ (by linarith)
    fun k hlt ⟨_, _⟩ ↦ by rw [show k = 1 by omega]; linarith
  have hplus : printedDeltaPlus 5 2 1 (1 / 2) = 12 / 5 := by rw [printedDeltaPlus_apply]; norm_num
  exact ⟨hm, hr, hodd3, hplus, by rw [hodd3, hplus]; norm_num⟩

/-- Counterexample: scale failure of `[δ_-, δ_+]` at `x = 100` (`n = 5, w = 250`). -/
theorem bisection_counterexample_large_scale :
    quotientM 100 250 = 2 ∧ remainderR 100 250 = 50 ∧
      printedDeltaMinus 5 2 100 50 = 199 / 125 ∧ printedDeltaPlus 5 2 100 50 = 201 / 125 ∧
      deltaOdd 5 2 100 50 = 3 ∧ deltaEven 5 2 100 50 = 2 ∧
      ¬ ((deltaOdd 5 2 100 50 : ℝ) ≤ printedDeltaPlus 5 2 100 50) ∧
      ¬ ((deltaEven 5 2 100 50 : ℝ) ≤ printedDeltaPlus 5 2 100 50) := by
  have hm : quotientM 100 250 = 2 := by
    rw [quotientM_apply, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hr : remainderR 100 250 = 50 := by rw [remainderR_apply, ← quotientM_apply, hm]; norm_num
  obtain ⟨hp1, hp2, hp3⟩ := phiFunc_five_two_one_half
  have hsc : ∀ d, phiFunc 5 2 100 50 d = 100 * phiFunc 5 2 1 (1 / 2) d := fun d ↦ by
    rw [phiFunc_apply, phiFunc_apply]; ring
  have hodd3 : deltaOdd 5 2 100 50 = 3 := deltaOdd_eq_of ⟨1, by omega⟩ (by rw [hsc]; linarith)
    fun k hlt ⟨_, _⟩ ↦ by rw [show k = 1 by omega, hsc]; linarith
  have heven2 : deltaEven 5 2 100 50 = 2 :=
    deltaEven_eq_of (by omega) ⟨1, by omega⟩ (by rw [hsc]; linarith) fun _ _ _ ⟨_, _⟩ ↦ by omega
  have hmin : printedDeltaMinus 5 2 100 50 = 199 / 125 := by
    rw [printedDeltaMinus_apply]; norm_num
  have hplus : printedDeltaPlus 5 2 100 50 = 201 / 125 := by rw [printedDeltaPlus_apply]; norm_num
  exact ⟨hm, hr, hmin, hplus, hodd3, heven2,
    by rw [hodd3, hplus]; norm_num, by rw [heven2, hplus]; norm_num⟩

/-- Positivity of `ϕ(n - m)` when `1 ≤ m < n`, `0 < x`, and `r < x`. -/
theorem phiFunc_sub_pos {n m : ℕ} {x r : ℝ} (hm : 1 ≤ m) (hmn : m < n)
    (hx : 0 < x) (hrx : r < x) : 0 < phiFunc n m x r (n - m) := by
  rw [phiFunc_apply, show ((n - m : ℕ) : ℝ) = n - m by rw [Nat.cast_sub hmn.le]]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hf1 : ⌊((n : ℝ) - (n - m) - 1) / m⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simp only [Int.cast_zero, sub_sub_cancel]; exact div_nonneg (by linarith) hm0.le,
     by simp only [sub_sub_cancel, Int.cast_zero, zero_add]
        exact (div_lt_one hm0).mpr (by linarith)⟩
  have hf2 : ⌊((n : ℝ) - (n - m)) / m⌋ = 1 := Int.floor_eq_iff.mpr
    ⟨by simp only [Int.cast_one, sub_sub_cancel]; exact (le_div_iff₀ hm0).mpr (by linarith),
     by simp only [sub_sub_cancel, Int.cast_one]; exact (div_lt_iff₀ hm0).mpr (by linarith)⟩
  have : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
  rw [hf1, hf2]; nlinarith

/-- `deltaOdd` is the least odd positive integer with `ϕ(δ) > 0`, and `deltaOdd ≤ n + 1 - m`. -/
theorem isLeast_deltaOdd {n m : ℕ} {x r : ℝ} (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x)
    (hrx : r < x) :
    IsLeast {δ : ℕ | Odd δ ∧ 0 < phiFunc n m x r δ} (deltaOdd n m x r) ∧
      deltaOdd n m x r ≤ n + 1 - m := by
  obtain ⟨w, hwo, hw1, hw2⟩ : ∃ w, Odd w ∧ n - m ≤ w ∧ w ≤ n + 1 - m := by
    rcases Nat.even_or_odd (n - m) with hev | hodd
    · exact ⟨n + 1 - m, by rw [show n + 1 - m = (n - m) + 1 by omega]; exact hev.add_one,
        by omega, le_rfl⟩
    · exact ⟨n - m, hodd, le_rfl, by omega⟩
  have hwm : w ∈ {δ : ℕ | Odd δ ∧ 0 < phiFunc n m x r δ} :=
    ⟨hwo, (phiFunc_sub_pos hm hmn hx hrx).trans_le ((strictMono_phiFunc hm hx hrx).monotone hw1)⟩
  rw [deltaOdd_apply]
  exact ⟨⟨Nat.sInf_mem ⟨w, hwm⟩, fun _ hd ↦ Nat.sInf_le hd⟩, (Nat.sInf_le hwm).trans hw2⟩

/-- `deltaEven` is the least positive even integer with `ϕ(δ) > 0` and `≤ n + 1 - m`. -/
theorem isLeast_deltaEven {n m : ℕ} {x r : ℝ} (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x)
    (hrx : r < x) :
    IsLeast {δ : ℕ | 0 < δ ∧ Even δ ∧ 0 < phiFunc n m x r δ} (deltaEven n m x r) ∧
      deltaEven n m x r ≤ n + 1 - m := by
  obtain ⟨w, hwe, hw1, hw2⟩ : ∃ w, Even w ∧ n - m ≤ w ∧ w ≤ n + 1 - m := by
    rcases Nat.even_or_odd (n - m) with hev | hodd
    · exact ⟨n - m, hev, le_rfl, by omega⟩
    · exact ⟨n + 1 - m, by rw [show n + 1 - m = (n - m) + 1 by omega]; exact hodd.add_one,
        by omega, le_rfl⟩
  have hwm : w ∈ {δ : ℕ | 0 < δ ∧ Even δ ∧ 0 < phiFunc n m x r δ} :=
    ⟨by omega, hwe,
      (phiFunc_sub_pos hm hmn hx hrx).trans_le ((strictMono_phiFunc hm hx hrx).monotone hw1)⟩
  rw [deltaEven_apply]
  exact ⟨⟨Nat.sInf_mem ⟨w, hwm⟩, fun _ hd ↦ Nat.sInf_le hd⟩, (Nat.sInf_le hwm).trans hw2⟩

private lemma repairedDelta_bounds_of_isLeast {n m δ : ℕ} {x r : ℝ}
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) (hr0 : 0 ≤ r) (hrx : r < x)
    (hpos : 0 < phiFunc n m x r δ) (hprev : 3 ≤ δ → phiFunc n m x r (δ - 2) ≤ 0) :
    repairedDeltaMinus n m x r < (δ : ℝ) ∧ (δ : ℝ) ≤ repairedDeltaPlus n m x r := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  set D : ℝ := x * (1 + 1 / (m : ℝ)) - r / 2
  have hD : 0 < D := by have := mul_pos hx (one_div_pos.mpr hm0); dsimp [D]; linarith
  refine ⟨?_, ?_⟩
  · rw [repairedDeltaMinus_apply, div_lt_iff₀ hD]; rw [phiFunc_apply] at hpos
    have h1 := Int.sub_one_lt_floor (((n : ℝ) - δ - 1) / m)
    have h2 := Int.sub_one_lt_floor (((n : ℝ) - δ) / m)
    have hid : 2 * ((δ : ℝ) * D - (r / 2 + x * ((2 * (n : ℝ) - 1 - m) / (2 * m)) - x)) =
        (2 * (δ : ℝ) + 1) * (x - r / 2) - x * ((((n : ℝ) - δ - 1) / m - 1) +
          (((n : ℝ) - δ) / m - 1)) - r / 2 := by dsimp [D]; field_simp; ring
    nlinarith
  · by_cases hδ3 : 3 ≤ δ
    · have hp := hprev hδ3
      rw [phiFunc_apply, show ((δ - 2 : ℕ) : ℝ) = (δ : ℝ) - 2 by
        rw [Nat.cast_sub (by omega), Nat.cast_two]] at hp
      have h1 := Int.floor_le (((n : ℝ) - ((δ : ℝ) - 2) - 1) / m)
      have h2 := Int.floor_le (((n : ℝ) - ((δ : ℝ) - 2)) / m)
      rw [repairedDeltaPlus_apply]
      have hsub : (δ : ℝ) - 2 ≤ (r / 2 + x * ((2 * (n : ℝ) - 1 - m) / (2 * m))) / D := by
        rw [le_div_iff₀ hD]
        have hid : 2 * (((δ : ℝ) - 2) * D - (r / 2 + x * ((2 * (n : ℝ) - 1 - m) / (2 * m)))) =
            (2 * ((δ : ℝ) - 2) + 1) * (x - r / 2) - x * (((n : ℝ) - ((δ : ℝ) - 2) - 1) / m +
              ((n : ℝ) - ((δ : ℝ) - 2)) / m) - r / 2 := by dsimp [D]; field_simp; ring
        nlinarith
      linarith
    · rw [repairedDeltaPlus_apply]
      have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      have h2 : 0 ≤ 2 * (n : ℝ) - 1 - m := by linarith
      have : 0 ≤ (r / 2 + x * ((2 * (n : ℝ) - 1 - m) / (2 * m))) / D :=
        div_nonneg (by positivity) hD.le
      have : (δ : ℝ) ≤ 2 := by exact_mod_cast (show δ ≤ 2 by omega)
      linarith

private lemma card_parity_Icc_le_two {L U : ℕ} (hLU : U ≤ L + 3) {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ a b, p a → p b → (a - L) / 2 = (b - L) / 2 → L ≤ a → L ≤ b → a = b) :
    ((Icc L U).filter p).card ≤ 2 := by
  have h := card_le_card_of_injOn (s := (Icc L U).filter p) (t := range 2) (fun d ↦ (d - L) / 2)
    (fun d hd ↦ by
      rw [mem_coe, mem_filter, mem_Icc] at hd; rw [mem_coe, mem_range]; dsimp only; omega)
    (fun a ha b hb hab ↦ by
      rw [mem_coe, mem_filter, mem_Icc] at ha hb
      exact hp a b ha.2 hb.2 hab ha.1.1 hb.1.1)
  simpa only [card_range] using h

/-- Repaired bisection interval width is `< 4` and bounds `δ₁` and `δ₂` (`≤ 2` per parity). -/
theorem repairedDelta_bounds {n m : ℕ} {x r : ℝ}
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) (hr0 : 0 ≤ r) (hrx : r < x) :
    repairedDeltaPlus n m x r - repairedDeltaMinus n m x r < 4 ∧
      (repairedDeltaMinus n m x r < (deltaOdd n m x r : ℝ) ∧
        (deltaOdd n m x r : ℝ) ≤ repairedDeltaPlus n m x r) ∧
      (repairedDeltaMinus n m x r < (deltaEven n m x r : ℝ) ∧
        (deltaEven n m x r : ℝ) ≤ repairedDeltaPlus n m x r) ∧
      ((Icc ⌈repairedDeltaMinus n m x r⌉₊ ⌊repairedDeltaPlus n m x r⌋₊).filter Odd).card ≤ 2 ∧
      ((Icc ⌈repairedDeltaMinus n m x r⌉₊ ⌊repairedDeltaPlus n m x r⌋₊).filter
        fun δ ↦ 0 < δ ∧ Even δ).card ≤ 2 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set D : ℝ := x * (1 + 1 / (m : ℝ)) - r / 2
  have hD : 0 < D := by have := mul_pos hx (one_div_pos.mpr hm0); dsimp [D]; linarith
  have hwidth : repairedDeltaPlus n m x r - repairedDeltaMinus n m x r < 4 := by
    rw [repairedDeltaPlus_apply, repairedDeltaMinus_apply,
      show (r / 2 + x * ((2 * (n : ℝ) - 1 - m) / (2 * m))) / D + 2 -
        (r / 2 + x * ((2 * (n : ℝ) - 1 - m) / (2 * m)) - x) / D = x / D + 2 by ring]
    have := mul_pos hx (one_div_pos.mpr hm0)
    have : x / D < 2 := (div_lt_iff₀ hD).mpr (by dsimp [D]; linarith)
    linarith
  obtain ⟨⟨⟨hodd1, hpos1⟩, hmin1⟩, _⟩ := isLeast_deltaOdd (n := n) hm hmn hx hrx
  obtain ⟨⟨⟨_, heven2, hpos2⟩, hmin2⟩, _⟩ := isLeast_deltaEven (n := n) hm hmn hx hrx
  have hb1 := repairedDelta_bounds_of_isLeast hm hmn hx hr0 hrx hpos1 fun h3 ↦ by
    by_contra hgt; push Not at hgt
    have := hmin1 ⟨by rcases hodd1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩, hgt⟩; omega
  have hb2 := repairedDelta_bounds_of_isLeast hm hmn hx hr0 hrx hpos2 fun h3 ↦ by
    by_contra hgt; push Not at hgt
    have := hmin2 ⟨by omega, by rcases heven2 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩, hgt⟩; omega
  have hLU : ⌊repairedDeltaPlus n m x r⌋₊ ≤ ⌈repairedDeltaMinus n m x r⌉₊ + 3 := by
    have hL : repairedDeltaMinus n m x r ≤ (⌈repairedDeltaMinus n m x r⌉₊ : ℝ) := Nat.le_ceil _
    have hU : (⌊repairedDeltaPlus n m x r⌋₊ : ℝ) ≤ repairedDeltaPlus n m x r :=
      Nat.floor_le (by have : (0 : ℝ) ≤ deltaOdd n m x r := Nat.cast_nonneg _; linarith)
    have : ⌊repairedDeltaPlus n m x r⌋₊ < ⌈repairedDeltaMinus n m x r⌉₊ + 4 :=
      (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)
    omega
  exact ⟨hwidth, hb1, hb2, card_parity_Icc_le_two hLU fun _ _ ⟨_, _⟩ ⟨_, _⟩ _ _ _ ↦ by omega,
    card_parity_Icc_le_two hLU fun _ _ ⟨_, _, _⟩ ⟨_, _, _⟩ _ _ _ ↦ by omega⟩

/-- Numerical demonstration for `n = 9, x = 11/10, w = 12/5` (`m = 2, r = 1/5`): `δ* = 4`, `Γ_4`
is nonempty, and `f(v) = 62/5` for every `v ∈ Γ_4`. -/
theorem demonstration_nine_params :
    quotientM (11 / 10) (12 / 5) = 2 ∧ remainderR (11 / 10) (12 / 5) = 1 / 5 ∧
      deltaOdd 9 2 (11 / 10) (1 / 5) = 3 ∧ deltaEven 9 2 (11 / 10) (1 / 5) = 4 ∧
      deltaStar 9 2 (11 / 10) (1 / 5) = 4 ∧ printedDeltaStar 9 2 (11 / 10) (1 / 5) = 4 ∧
      (gammaSet 9 (11 / 10) (12 / 5) 4).Nonempty ∧
      ∀ v ∈ gammaSet 9 (11 / 10) (12 / 5) 4, objF (11 / 10) v = 62 / 5 := by
  have hm : quotientM (11 / 10) (12 / 5) = 2 := by
    rw [quotientM_apply, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hr : remainderR (11 / 10) (12 / 5) = 1 / 5 := by
    rw [remainderR_apply, ← quotientM_apply, hm]; norm_num
  have hphi : phiFunc 9 2 (11 / 10) (1 / 5) 1 = -24 / 5 ∧
      phiFunc 9 2 (11 / 10) (1 / 5) 2 = -17 / 10 ∧
      phiFunc 9 2 (11 / 10) (1 / 5) 3 = 7 / 5 ∧
      phiFunc 9 2 (11 / 10) (1 / 5) 4 = 9 / 2 := by
    simp only [phiFunc_apply, Nat.cast_ofNat, Nat.cast_one]
    rw [Int.floor_eq_iff.mpr (by norm_num : (3 : ℤ) ≤ ((9 : ℝ) - 1 - 1) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (4 : ℤ) ≤ ((9 : ℝ) - 1) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (3 : ℤ) ≤ ((9 : ℝ) - 2 - 1) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((9 : ℝ) - 3 - 1) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (3 : ℤ) ≤ ((9 : ℝ) - 3) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((9 : ℝ) - 4 - 1) / 2 ∧ _)]; norm_num
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hphi
  have hodd3 : deltaOdd 9 2 (11 / 10) (1 / 5) = 3 := deltaOdd_eq_of ⟨1, by omega⟩ (by linarith)
    fun k hlt ⟨_, _⟩ ↦ by rw [show k = 1 by omega]; linarith
  have heven4 : deltaEven 9 2 (11 / 10) (1 / 5) = 4 :=
    deltaEven_eq_of (by omega) ⟨2, by omega⟩ (by linarith)
      fun k hlt hk0 ⟨_, _⟩ ↦ by rw [show k = 2 by omega]; linarith
  have hA3 : objA 9 2 (11 / 10) (1 / 5) 3 = 64 / 5 := by
    rw [objA_apply, hFunc_closed_form, floor_nat_div_two, ceil_nat_div_two]; norm_num
  have hA4 : objA 9 2 (11 / 10) (1 / 5) 4 = 62 / 5 := by
    rw [objA_apply, hFunc_closed_form, floor_nat_div_two, ceil_nat_div_two]; norm_num
  have hds : deltaStar 9 2 (11 / 10) (1 / 5) = 4 := by
    rw [deltaStar_def, hodd3, heven4, hA3, hA4]; norm_num
  have hpds : printedDeltaStar 9 2 (11 / 10) (1 / 5) = 4 := by
    rw [printedDeltaStar_def, hodd3, heven4, hA3, hA4]; norm_num
  have htau : tauU 9 2 = 4 := by rw [tauU_apply, Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hne : (gammaSet 9 (11 / 10) (12 / 5) 4).Nonempty :=
    (gammaSet_nonempty_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      (by rw [hm, htau]; omega)
  refine ⟨hm, hr, hodd3, heven4, hds, hpds, hne, fun v hv ↦ ?_⟩
  rw [objF_eq_objA_of_mem_gammaSet (by norm_num) (by norm_num) (by omega) hv, hm, hr, hA4]

end Papers.arxiv_2308_08189
