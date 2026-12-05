module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Liam Pavlovic, Emanuele
   Viola, "On correlation bounds against polynomials", arXiv:2311.09370,
   https://arxiv.org/abs/2311.09370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09370.SymmetricQuadratic
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Handshaking Parity and Directional Restriction Lemmas (`arXiv:2311.09370`, §5.1)

Formalizes Claim 28, directional restriction splitting, and
Lemmas 24–27.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Trigonometric helper inequalities on `[0, π/4]` and `(π/4, π/2]` -/

theorem sin_cos_bounds_high {φ : ℝ} (hφ1 : Real.pi / 4 < φ) (hφ2 : φ ≤ Real.pi / 2) :
    0 ≤ Real.cos φ ∧ Real.cos φ < Real.sin φ ∧ Real.sqrt 2 / 2 < Real.sin φ ∧
      Real.cos φ < Real.sqrt 2 / 2 ∧ Real.sin φ ≤ 1 := by
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ2⟩
  have hsin_gt : Real.sqrt 2 / 2 < Real.sin φ := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ2 hφ1
  have hcos_lt : Real.cos φ < Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (hφ2.trans (by linarith [Real.pi_pos])) hφ1
  exact ⟨hcos_nn, hcos_lt.trans hsin_gt, hsin_gt, hcos_lt, Real.sin_le_one φ⟩

theorem one_sub_sin_le_half_one_add_sin {φ : ℝ} (hφ1 : Real.pi / 4 ≤ φ)
    (hφ2 : φ ≤ Real.pi / 2) :
    1 - Real.sin φ ≤ (1 + Real.sin φ) / 2 := by
  have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin φ := by
    rw [← Real.sin_pi_div_four]
    rcases eq_or_lt_of_le hφ1 with rfl | hlt
    · exact le_rfl
    · exact (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ2 hlt).le
  have hrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem one_sub_cos_le_half_one_add_cos {φ : ℝ} (hφ1 : 0 ≤ φ) (hφ2 : φ ≤ Real.pi / 4) :
    1 - Real.cos φ ≤ (1 + Real.cos φ) / 2 := by
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos φ := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ1 (by linarith [Real.pi_pos]) hφ2
  have hrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### Claim 28 (`\label{claim:contribution-is-even}`, `corr_may17.tex:1366-1383`) -/

/-- **Claim 28** (`corr_may17.tex:1366-1370`):
for any quadratic polynomial `p` and direction `y`, `‖c_y(p)‖` is either `0` or
`|sin φ| ^ e * |cos φ| ^ (weight y - e)` for some even integer `0 ≤ e ≤ weight y`. -/
theorem norm_contrib_eq_zero_or_even_sin_pow {n : ℕ} (φ : ℝ) {p : BoolPoly n}
    (hp : IsQuadraticPoly n p) (y : Cslib.BitString n) :
    ‖contrib n φ p y‖ = 0 ∨
      ∃ e : ℕ, Even e ∧ e ≤ weight y ∧
        ‖contrib n φ p y‖ = |Real.sin φ| ^ e * |Real.cos φ| ^ (weight y - e) := by
  classical
  by_cases hzero : ∃ i : Fin n, y i = false ∧ derivLinCoeff p y i = 1
  · obtain ⟨i, hyi, hci⟩ := hzero
    left
    rw [contrib_eq_zero_of_false_of_derivLinCoeff_eq_one φ hp hyi hci, norm_zero]
  · right
    push Not at hzero
    let S₁ : Finset (Fin n) := univ.filter fun i ↦ y i = true
    have hS₁_card : #S₁ = weight y := rfl
    let G' : SimpleGraph S₁ := (quadGraph p).induce (S₁ : Set (Fin n))
    -- Degree of `v : S₁` in `G'` mod 2 equals `derivLinCoeff p y v.1`.
    have hdeg_mod : ∀ v : S₁, (G'.degree v : ZMod 2) = derivLinCoeff p y v.1 := by
      intro v
      rw [derivLinCoeff_eq_sum, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hsum1 : (∑ j ∈ (quadGraph p).neighborFinset v.1, bitVal (ZMod 2) (y j)) =
          (#(((quadGraph p).neighborFinset v.1).filter (fun j ↦ y j = true)) : ZMod 2) := by
        have hbit : ∀ j : Fin n,
            bitVal (ZMod 2) (y j) = if y j = true then (1 : ZMod 2) else 0 := fun j ↦ by
          cases y j <;> rfl
        simp_rw [hbit, ← sum_filter]
        simp
      rw [hsum1]
      congr 1
      -- Bijection between `G'.neighborFinset v` and `(quadGraph p).neighborFinset v.1 ∩ S₁`.
      refine card_bij (fun (u : S₁) _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · have hadj : (quadGraph p).Adj v.1 u.1 := by
          simpa [G', SimpleGraph.mem_neighborFinset] using hu
        exact mem_filter.mpr
          ⟨((quadGraph p).mem_neighborFinset _ _).mpr hadj, (mem_filter.mp u.2).2⟩
      · intro j hj
        obtain ⟨hnbr, hj_true⟩ := mem_filter.mp hj
        refine ⟨⟨j, mem_filter.mpr ⟨mem_univ j, hj_true⟩⟩, ?_, rfl⟩
        simpa [G', SimpleGraph.mem_neighborFinset] using
          ((quadGraph p).mem_neighborFinset _ _).mp hnbr
    have hodd_iff : ∀ v : S₁, Odd (G'.degree v) ↔ derivLinCoeff p y v.1 = 1 := by
      intro v
      rw [← hdeg_mod v]
      rcases Nat.even_or_odd (G'.degree v) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hnot : ¬ Odd (G'.degree v) := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
        have hz0 : (G'.degree v : ZMod 2) = 0 := by
          rw [hk]; push_cast; exact CharTwo.add_self_eq_zero _
        rw [hz0]
        simp [hnot]
      · constructor
        · intro _
          rw [hk, two_mul]
          push_cast
          rw [CharTwo.add_self_eq_zero, zero_add]
        · intro _; exact ⟨k, hk⟩
    have heven_sub : Even #(univ.filter fun v : S₁ ↦ Odd (G'.degree v)) :=
      G'.even_card_odd_degree_vertices
    let E₁ : Finset (Fin n) := S₁.filter fun i ↦ derivLinCoeff p y i = 1
    let E₀ : Finset (Fin n) := S₁.filter fun i ↦ derivLinCoeff p y i = 0
    have hE₁_card_eq : #E₁ = #(univ.filter fun v : S₁ ↦ Odd (G'.degree v)) := by
      refine card_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).1⟩)
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (hodd_iff ⟨i, (mem_filter.mp hi).1⟩).mpr
          (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
      rintro ⟨i, hiS⟩ hv
      exact ⟨i, mem_filter.mpr ⟨hiS, (hodd_iff ⟨i, hiS⟩).mp (mem_filter.mp hv).2⟩, rfl⟩
    have hE₁_even : Even #E₁ := hE₁_card_eq ▸ heven_sub
    have hE₁_le : #E₁ ≤ weight y := hS₁_card ▸ card_filter_le _ _
    have hpart_S₁ : S₁ = E₁ ∪ E₀ := by
      ext i
      simp only [E₁, E₀, mem_union, mem_filter]
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (derivLinCoeff p y i) with h0 | h1 <;>
        tauto
    have hdisj_E : Disjoint E₁ E₀ := by
      rw [disjoint_left]
      intro i h1 h0
      have hc1 := (mem_filter.mp h1).2
      have hc0 := (mem_filter.mp h0).2
      rw [hc1] at hc0
      exact one_ne_zero hc0
    have hE₀_card : #E₀ = weight y - #E₁ := by
      have hcard := card_union_of_disjoint hdisj_E
      rw [← hpart_S₁, hS₁_card] at hcard
      omega
    refine ⟨#E₁, hE₁_even, hE₁_le, ?_⟩
    rw [contrib_eq_prod_coordFactor φ hp y, norm_mul, norm_polySignC, one_mul, norm_prod]
    -- Split `univ` into `S₁` (`y i = true`) and `univ \ S₁` (`y i = false`).
    rw [← prod_sdiff (subset_univ S₁)]
    have hfalse_prod : (∏ i ∈ univ \ S₁, ‖coordFactor φ (derivLinCoeff p y i) (y i)‖) = 1 := by
      refine prod_eq_one fun i hi ↦ ?_
      have hyi : y i = false := by
        have hnot : ¬ y i = true := fun ht ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, ht⟩)
        exact Bool.eq_false_iff.mpr hnot
      have hci : derivLinCoeff p y i = 0 := by
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (derivLinCoeff p y i) with hc0 | hc1
        · exact hc0
        · exact absurd hc1 (hzero i hyi)
      rw [hyi, hci, norm_coordFactor]
      rfl
    rw [hfalse_prod, one_mul, hpart_S₁, prod_union hdisj_E]
    have hprod_E₁ : (∏ i ∈ E₁, ‖coordFactor φ (derivLinCoeff p y i) (y i)‖) =
        |Real.sin φ| ^ #E₁ := by
      have hpt : ∀ i ∈ E₁, ‖coordFactor φ (derivLinCoeff p y i) (y i)‖ = |Real.sin φ| := by
        intro i hi
        obtain ⟨hiS, hci⟩ := mem_filter.mp hi
        have hyi : y i = true := (mem_filter.mp hiS).2
        rw [hci, hyi, norm_coordFactor]
        rfl
      rw [prod_congr rfl hpt, prod_const]
    have hprod_E₀ : (∏ i ∈ E₀, ‖coordFactor φ (derivLinCoeff p y i) (y i)‖) =
        |Real.cos φ| ^ (weight y - #E₁) := by
      have hpt : ∀ i ∈ E₀, ‖coordFactor φ (derivLinCoeff p y i) (y i)‖ = |Real.cos φ| := by
        intro i hi
        obtain ⟨hiS, hci⟩ := mem_filter.mp hi
        have hyi : y i = true := (mem_filter.mp hiS).2
        rw [hci, hyi, norm_coordFactor]
        rfl
      rw [prod_congr rfl hpt, prod_const, hE₀_card]
    rw [hprod_E₁, hprod_E₀]

/-- Odd-weight corollary of Claim 28 (`corr_may17.tex:1384-1400`): if `φ ∈ [π/4, π/2]` and
`Odd (weight y)`, then `‖c_y(p)‖ ≤ (sin φ) ^ (weight y - 1) * cos φ`. -/
theorem norm_contrib_le_of_odd_weight {n : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 ≤ φ)
    (hφ2 : φ ≤ Real.pi / 2) {p : BoolPoly n} (hp : IsQuadraticPoly n p) {y : Cslib.BitString n}
    (hy : Odd (weight y)) :
    ‖contrib n φ p y‖ ≤ Real.sin φ ^ (weight y - 1) * Real.cos φ := by
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ2⟩
  have hcos_le_sin : Real.cos φ ≤ Real.sin φ := by
    rcases eq_or_lt_of_le hφ1 with rfl | hlt
    · rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    · exact (sin_cos_bounds_high hlt hφ2).2.1.le
  have hsin_nn : 0 ≤ Real.sin φ := hcos_nn.trans hcos_le_sin
  have hwy_pos : 1 ≤ weight y := by
    rcases hy with ⟨k, hk⟩
    omega
  rcases norm_contrib_eq_zero_or_even_sin_pow φ hp y with h0 | ⟨e, he_even, he_le, hval⟩
  · rw [h0]
    positivity
  · rw [hval, abs_of_nonneg hsin_nn, abs_of_nonneg hcos_nn]
    have he_ne : e ≠ weight y := fun heq ↦ (Nat.not_even_iff_odd.mpr hy) (heq ▸ he_even)
    have he_le1 : e ≤ weight y - 1 := by omega
    have hsplit : weight y - e = (weight y - 1 - e) + 1 := by omega
    rw [hsplit, pow_add, pow_one, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hcos_nn
    calc
      Real.sin φ ^ e * Real.cos φ ^ (weight y - 1 - e)
          ≤ Real.sin φ ^ e * Real.sin φ ^ (weight y - 1 - e) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcos_nn hcos_le_sin _)
              (pow_nonneg hsin_nn _)
      _ = Real.sin φ ^ (weight y - 1) := by
            rw [← pow_add, Nat.add_sub_of_le he_le1]

/-! ### Restriction splitting & subset partitioning utilities -/

/-- Partition of `starSet r → Bool` across `T ⊆ starSet r` and `U = starSet r \ T`. -/
def splitStarEquiv {n : ℕ} {r : Restriction n} {T : Finset (Fin n)} (hT : T ⊆ starSet r) :
    (starSet r → Bool) ≃ (T → Bool) × (↑(starSet r \ T) → Bool) where
  toFun y := (fun a ↦ y ⟨a.1, hT a.2⟩, fun b ↦ y ⟨b.1, (mem_sdiff.mp b.2).1⟩)
  invFun p s :=
    if hs : s.1 ∈ T then p.1 ⟨s.1, hs⟩
    else p.2 ⟨s.1, mem_sdiff.mpr ⟨s.2, hs⟩⟩
  left_inv y := funext fun s ↦ by
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    ext a
    · simp
    · dsimp only
      rw [dite_eq_right (mem_sdiff.mp a.2).2]

@[simp]
theorem splitStarEquiv_fst {n : ℕ} {r : Restriction n} {T : Finset (Fin n)}
    (hT : T ⊆ starSet r) (y : starSet r → Bool) (a : T) :
    (splitStarEquiv hT y).1 a = y ⟨a.1, hT a.2⟩ := by
  rfl

@[simp]
theorem splitStarEquiv_snd {n : ℕ} {r : Restriction n} {T : Finset (Fin n)}
    (hT : T ⊆ starSet r) (y : starSet r → Bool) (b : ↑(starSet r \ T)) :
    (splitStarEquiv hT y).2 b = y ⟨b.1, (mem_sdiff.mp b.2).1⟩ := by
  rfl

theorem splitStarEquiv_symm_of_mem {n : ℕ} {r : Restriction n} {T : Finset (Fin n)}
    (hT : T ⊆ starSet r) (p : (T → Bool) × (↑(starSet r \ T) → Bool)) {s : starSet r}
    (hs : s.1 ∈ T) :
    (splitStarEquiv hT).symm p s = p.1 ⟨s.1, hs⟩ := by
  dsimp only [splitStarEquiv]
  exact dite_eq_left hs

theorem splitStarEquiv_symm_of_notMem {n : ℕ} {r : Restriction n} {T : Finset (Fin n)}
    (hT : T ⊆ starSet r) (p : (T → Bool) × (↑(starSet r \ T) → Bool)) {s : starSet r}
    (hs : s.1 ∉ T) :
    (splitStarEquiv hT).symm p s = p.2 ⟨s.1, mem_sdiff.mpr ⟨s.2, hs⟩⟩ := by
  dsimp only [splitStarEquiv]
  exact dite_eq_right hs

theorem weight_splitStarEquiv {n : ℕ} {r : Restriction n} {T : Finset (Fin n)}
    (hT : T ⊆ starSet r) (y : starSet r → Bool) :
    weight y = weight (splitStarEquiv hT y).1 + weight (splitStarEquiv hT y).2 := by
  classical
  rw [weight_eq_sum_toNat, weight_eq_sum_toNat, weight_eq_sum_toNat]
  let g : Fin n → ℕ := fun j ↦ if hj : j ∈ starSet r then (y ⟨j, hj⟩).toNat else 0
  have h1 : (∑ a : T, ((splitStarEquiv hT y).1 a).toNat) = ∑ j ∈ T, g j := by
    rw [← attach_eq_univ]
    have hpt : ∀ a ∈ T.attach, ((splitStarEquiv hT y).1 a).toNat = g a.1 := fun a _ ↦ by
      dsimp only [g]
      rw [splitStarEquiv_fst, dite_eq_left (hT a.2)]
    rw [sum_congr rfl hpt, sum_attach]
  have h2 : (∑ b : ↑(starSet r \ T), ((splitStarEquiv hT y).2 b).toNat) =
      ∑ j ∈ starSet r \ T, g j := by
    rw [← attach_eq_univ]
    have hpt : ∀ b ∈ (starSet r \ T).attach, ((splitStarEquiv hT y).2 b).toNat = g b.1 :=
      fun b _ ↦ by
        dsimp only [g]
        rw [splitStarEquiv_snd, dite_eq_left (mem_sdiff.mp b.2).1]
    rw [sum_congr rfl hpt, sum_attach]
  have h3 : (∑ s : starSet r, (y s).toNat) = ∑ j ∈ starSet r, g j := by
    rw [← attach_eq_univ]
    have hpt : ∀ s ∈ (starSet r).attach, (y s).toNat = g s.1 := fun s _ ↦ by
      dsimp only [g]
      rw [dite_eq_left s.2]
    rw [sum_congr rfl hpt, sum_attach]
  rw [h1, h2, h3, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hT]

theorem sum_splitStar_pow {n : ℕ} {r : Restriction n} {T : Finset (Fin n)}
    (hT : T ⊆ starSet r) (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] (d : ℝ) :
    (∑ y : starSet r → Bool with
        P₁ (weight (splitStarEquiv hT y).1) ∧ P₂ (weight (splitStarEquiv hT y).2),
        d ^ weight y) =
      (∑ yT : T → Bool with P₁ (weight yT), d ^ weight yT) *
        (∑ yU : ↑(starSet r \ T) → Bool with P₂ (weight yU), d ^ weight yU) := by
  rw [sum_filter, sum_filter, sum_filter, sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitStarEquiv hT) _ _ fun y ↦ ?_
  rw [weight_splitStarEquiv hT y, pow_add]
  by_cases h1 : P₁ (weight (splitStarEquiv hT y).1) <;>
    by_cases h2 : P₂ (weight (splitStarEquiv hT y).2) <;> simp [h1, h2]

/-- Linear coefficient `derivLinCoeff p (applyRestriction r y) i` at any variable `i` splits into
its `1`-neighbors plus the weight on its `*`-neighbors `T`. -/
theorem derivLinCoeff_applyRestriction {n : ℕ} (p : BoolPoly n) (r : Restriction n)
    (i : Fin n) (y : starSet r → Bool) :
    let T := (quadGraph p).neighborFinset i ∩ starSet r
    have hT : T ⊆ starSet r := inter_subset_right
    derivLinCoeff p (applyRestriction r y) i =
      (#((quadGraph p).neighborFinset i ∩ oneSet r) : ZMod 2) +
        (weight (splitStarEquiv hT y).1 : ZMod 2) := by
  classical
  intro T hT
  rw [derivLinCoeff_eq_sum]
  -- Partition `(quadGraph p).neighborFinset i` by `r j` (`oneSet r`, `starSet r`, `zeroSet r`).
  have hpart : (quadGraph p).neighborFinset i =
      ((quadGraph p).neighborFinset i ∩ oneSet r) ∪
        (((quadGraph p).neighborFinset i ∩ starSet r) ∪
          ((quadGraph p).neighborFinset i ∩ zeroSet r)) := by
    ext j
    simp only [mem_union, mem_inter, mem_oneSet, mem_starSet, mem_zeroSet]
    cases r j <;> tauto
  have hd1 : Disjoint ((quadGraph p).neighborFinset i ∩ oneSet r)
      (((quadGraph p).neighborFinset i ∩ starSet r) ∪
        ((quadGraph p).neighborFinset i ∩ zeroSet r)) := by
    rw [disjoint_left]
    intro j hj1 hj2
    have h1 : r j = .one := mem_oneSet.mp (mem_inter.mp hj1).2
    rcases mem_union.mp hj2 with hjs | hjz
    · have hs : r j = .star := mem_starSet.mp (mem_inter.mp hjs).2
      rw [h1] at hs; cases hs
    · have hz : r j = .zero := mem_zeroSet.mp (mem_inter.mp hjz).2
      rw [h1] at hz; cases hz
  have hd2 : Disjoint ((quadGraph p).neighborFinset i ∩ starSet r)
      ((quadGraph p).neighborFinset i ∩ zeroSet r) := by
    rw [disjoint_left]
    intro j hjs hjz
    have hs : r j = .star := mem_starSet.mp (mem_inter.mp hjs).2
    have hz : r j = .zero := mem_zeroSet.mp (mem_inter.mp hjz).2
    rw [hs] at hz; cases hz
  conv_lhs => rw [hpart, sum_union hd1, sum_union hd2]
  have hsum_one : (∑ j ∈ (quadGraph p).neighborFinset i ∩ oneSet r,
      bitVal (ZMod 2) (applyRestriction r y j)) =
      (#((quadGraph p).neighborFinset i ∩ oneSet r) : ZMod 2) := by
    have hpt : ∀ j ∈ (quadGraph p).neighborFinset i ∩ oneSet r,
        bitVal (ZMod 2) (applyRestriction r y j) = 1 := by
      intro j hj
      have hrj : r j = .one := mem_oneSet.mp (mem_inter.mp hj).2
      rw [applyRestriction_of_ne_star (by rw [hrj]; decide), hrj]
      rfl
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, mul_one]
  have hsum_zero : (∑ j ∈ (quadGraph p).neighborFinset i ∩ zeroSet r,
      bitVal (ZMod 2) (applyRestriction r y j)) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hrj : r j = .zero := mem_zeroSet.mp (mem_inter.mp hj).2
    rw [applyRestriction_of_ne_star (by rw [hrj]; decide), hrj]
    rfl
  have hsum_star : (∑ j ∈ T, bitVal (ZMod 2) (applyRestriction r y j)) =
      (weight (splitStarEquiv hT y).1 : ZMod 2) := by
    rw [weight_eq_sum_toNat, Nat.cast_sum]
    rw [← sum_attach T]
    refine sum_congr rfl fun a _ ↦ ?_
    have hra : r a.1 = .star := mem_starSet.mp (hT a.2)
    rw [applyRestriction_of_eq_star hra, splitStarEquiv_fst]
    cases y ⟨a.1, hT a.2⟩ <;> rfl
  rw [hsum_one, hsum_zero, add_zero, hsum_star]

/-- Opening a single `*` coordinate `i ∈ starSet r` splits `restrictedContrib` into the average of
setting `r i := 0` and `r i := 1` (`corr_may17.tex:1260`). -/
theorem restrictedContrib_eq_avg_update {n : ℕ} (φ : ℝ) (p : BoolPoly n) (r : Restriction n)
    {i : Fin n} (hi : i ∈ starSet r) :
    restrictedContrib n φ p r =
      (restrictedContrib n φ p (Function.update r i .zero) +
        restrictedContrib n φ p (Function.update r i .one)) / 2 := by
  classical
  let r₀ := Function.update r i .zero
  let r₁ := Function.update r i .one
  have hstar₀ : starSet r₀ = (starSet r).erase i := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [r₀]
    · simp [r₀, hji]
  have hstar₁ : starSet r₁ = (starSet r).erase i := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [r₁]
    · simp [r₁, hji]
  have hsc₀ : Fintype.card (starSet r₀) = starCount r - 1 := by
    rw [Fintype.card_coe, hstar₀, card_erase_of_mem hi, starCount_eq_card]
  have hsc₁ : Fintype.card (starSet r₁) = starCount r - 1 := by
    rw [Fintype.card_coe, hstar₁, card_erase_of_mem hi, starCount_eq_card]
  have hsc_pos : 1 ≤ starCount r := by rw [starCount_eq_card]; exact card_pos.mpr ⟨i, hi⟩
  -- Equivalence `(starSet r → Bool) ≃ Bool × ((starSet r).erase i → Bool)`.
  let e : (starSet r → Bool) ≃ Bool × ((starSet r).erase i → Bool) :=
    { toFun := fun y ↦ (y ⟨i, hi⟩, fun s ↦ y ⟨s.1, mem_of_mem_erase s.2⟩)
      invFun := fun q s ↦
        if hsi : s.1 = i then q.1 else q.2 ⟨s.1, mem_erase.mpr ⟨hsi, s.2⟩⟩
      left_inv := fun y ↦ funext fun s ↦ by
        dsimp only
        by_cases hsi : s.1 = i
        · have hsub : s = ⟨i, hi⟩ := Subtype.ext hsi
          subst hsub; simp
        · simp [hsi]
      right_inv := fun q ↦ by
        ext
        · simp
        · rename_i s
          dsimp only
          rw [dite_eq_right (ne_of_mem_erase s.2)] }
  let e₀ : (starSet r₀ → Bool) ≃ ((starSet r).erase i → Bool) :=
    { toFun := fun y s ↦ y ⟨s.1, hstar₀.symm ▸ s.2⟩
      invFun := fun z s ↦ z ⟨s.1, hstar₀ ▸ s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₁ : (starSet r₁ → Bool) ≃ ((starSet r).erase i → Bool) :=
    { toFun := fun y s ↦ y ⟨s.1, hstar₁.symm ▸ s.2⟩
      invFun := fun z s ↦ z ⟨s.1, hstar₁ ▸ s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have happ₀ : ∀ z : (starSet r).erase i → Bool,
      applyRestriction r (e.symm (false, z)) = applyRestriction r₀ (e₀.symm z) := by
    intro z
    funext j
    by_cases hji : j = i
    · subst hji
      have hri : r j = .star := mem_starSet.mp hi
      simp [applyRestriction_eq_dite, r₀, hri, e]
    · by_cases hs : r j = .star
      · have hs₀ : r₀ j = .star := by simp [r₀, hji, hs]
        rw [applyRestriction_of_eq_star hs, applyRestriction_of_eq_star hs₀]
        change (if hsi : j = i then false else z ⟨j, mem_erase.mpr ⟨hsi, mem_starSet.mpr hs⟩⟩) =
          z ⟨j, hstar₀ ▸ mem_starSet.mpr hs₀⟩
        exact dite_eq_right hji
      · simp [applyRestriction_eq_dite, hs, r₀, hji]
  have happ₁ : ∀ z : (starSet r).erase i → Bool,
      applyRestriction r (e.symm (true, z)) = applyRestriction r₁ (e₁.symm z) := by
    intro z
    funext j
    by_cases hji : j = i
    · subst hji
      have hri : r j = .star := mem_starSet.mp hi
      simp [applyRestriction_eq_dite, r₁, hri, e]
    · by_cases hs : r j = .star
      · have hs₁ : r₁ j = .star := by simp [r₁, hji, hs]
        rw [applyRestriction_of_eq_star hs, applyRestriction_of_eq_star hs₁]
        change (if hsi : j = i then true else z ⟨j, mem_erase.mpr ⟨hsi, mem_starSet.mpr hs⟩⟩) =
          z ⟨j, hstar₁ ▸ mem_starSet.mpr hs₁⟩
        exact dite_eq_right hji
      · simp [applyRestriction_eq_dite, hs, r₁, hji]
  rw [restrictedContrib_eq_expect, restrictedContrib_eq_expect, restrictedContrib_eq_expect]
  rw [Fintype.expect_equiv e _ (fun q ↦ ‖contrib n φ p (applyRestriction r (e.symm q))‖)
    (fun y ↦ by simp)]
  rw [expect_eq_sum_div_card, card_univ, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [happ₀, happ₁]
  rw [Fintype.sum_equiv e₀.symm
      (fun x ↦ ‖contrib n φ p (applyRestriction r₀ (e₀.symm x))‖)
      (fun y₀ ↦ ‖contrib n φ p (applyRestriction r₀ y₀)‖) (fun _ ↦ rfl),
    Fintype.sum_equiv e₁.symm
      (fun x ↦ ‖contrib n φ p (applyRestriction r₁ (e₁.symm x))‖)
      (fun y₁ ↦ ‖contrib n φ p (applyRestriction r₁ y₁)‖) (fun _ ↦ rfl)]
  rw [expect_eq_sum_div_card, card_univ, expect_eq_sum_div_card, card_univ]
  have hcard_prod : (Fintype.card (Bool × ((starSet r).erase i → Bool)) : ℝ) =
      2 * (2 : ℝ) ^ (starCount r - 1) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, card_erase_of_mem hi, ← starCount_eq_card]
    push_cast
    rfl
  have hcard₀ : (Fintype.card (starSet r₀ → Bool) : ℝ) = (2 : ℝ) ^ (starCount r - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, hsc₀]
    push_cast; rfl
  have hcard₁ : (Fintype.card (starSet r₁ → Bool) : ℝ) = (2 : ℝ) ^ (starCount r - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, hsc₁]
    push_cast; rfl
  rw [hcard_prod, hcard₀, hcard₁]
  -- Note `false` came second in `Fintype.sum_bool` (`true` + `false`).
  ring

/-- Opening a single `*` coordinate `i ∈ starSet r` splits `restrictedVPhi` into the average of
setting `r i := 0` and `r i := 1` (`corr_may17.tex:1264`). -/
theorem restrictedVPhi_eq_avg_update {n : ℕ} (φ : ℝ) (r : Restriction n) {i : Fin n}
    (hi : i ∈ starSet r) :
    restrictedVPhi n φ r =
      (restrictedVPhi n φ (Function.update r i .zero) +
        restrictedVPhi n φ (Function.update r i .one)) / 2 := by
  classical
  let r₀ := Function.update r i .zero
  let r₁ := Function.update r i .one
  have hstar₀ : starSet r₀ = (starSet r).erase i := by
    ext j; by_cases hji : j = i <;> simp [r₀, hji]
  have hstar₁ : starSet r₁ = (starSet r).erase i := by
    ext j; by_cases hji : j = i <;> simp [r₁, hji]
  have hsc_pos : 1 ≤ starCount r := by rw [starCount_eq_card]; exact card_pos.mpr ⟨i, hi⟩
  have hsc₀ : starCount r₀ = starCount r - 1 := by
    rw [starCount_eq_card, hstar₀, card_erase_of_mem hi, starCount_eq_card]
  have hsc₁ : starCount r₁ = starCount r - 1 := by
    rw [starCount_eq_card, hstar₁, card_erase_of_mem hi, starCount_eq_card]
  let e : (starSet r → Bool) ≃ Bool × ((starSet r).erase i → Bool) :=
    { toFun := fun y ↦ (y ⟨i, hi⟩, fun s ↦ y ⟨s.1, mem_of_mem_erase s.2⟩)
      invFun := fun q s ↦
        if hsi : s.1 = i then q.1 else q.2 ⟨s.1, mem_erase.mpr ⟨hsi, s.2⟩⟩
      left_inv := fun y ↦ funext fun s ↦ by
        dsimp only
        by_cases hsi : s.1 = i
        · have hsub : s = ⟨i, hi⟩ := Subtype.ext hsi
          subst hsub; simp
        · simp [hsi]
      right_inv := fun q ↦ by
        ext
        · simp
        · rename_i s; dsimp only; rw [dite_eq_right (ne_of_mem_erase s.2)] }
  let e₀ : (starSet r₀ → Bool) ≃ ((starSet r).erase i → Bool) :=
    { toFun := fun y s ↦ y ⟨s.1, hstar₀.symm ▸ s.2⟩
      invFun := fun z s ↦ z ⟨s.1, hstar₀ ▸ s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₁ : (starSet r₁ → Bool) ≃ ((starSet r).erase i → Bool) :=
    { toFun := fun y s ↦ y ⟨s.1, hstar₁.symm ▸ s.2⟩
      invFun := fun z s ↦ z ⟨s.1, hstar₁ ▸ s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have happ₀ : ∀ z : (starSet r).erase i → Bool,
      applyRestriction r (e.symm (false, z)) = applyRestriction r₀ (e₀.symm z) := by
    intro z; funext j
    by_cases hji : j = i
    · subst hji; simp [applyRestriction_eq_dite, r₀, mem_starSet.mp hi, e]
    · by_cases hs : r j = .star
      · have hs₀ : r₀ j = .star := by simp [r₀, hji, hs]
        rw [applyRestriction_of_eq_star hs, applyRestriction_of_eq_star hs₀]
        change (if hsi : j = i then false else z ⟨j, mem_erase.mpr ⟨hsi, mem_starSet.mpr hs⟩⟩) =
          z ⟨j, hstar₀ ▸ mem_starSet.mpr hs₀⟩
        exact dite_eq_right hji
      · simp [applyRestriction_eq_dite, hs, r₀, hji]
  have happ₁ : ∀ z : (starSet r).erase i → Bool,
      applyRestriction r (e.symm (true, z)) = applyRestriction r₁ (e₁.symm z) := by
    intro z; funext j
    by_cases hji : j = i
    · subst hji; simp [applyRestriction_eq_dite, r₁, mem_starSet.mp hi, e]
    · by_cases hs : r j = .star
      · have hs₁ : r₁ j = .star := by simp [r₁, hji, hs]
        rw [applyRestriction_of_eq_star hs, applyRestriction_of_eq_star hs₁]
        change (if hsi : j = i then true else z ⟨j, mem_erase.mpr ⟨hsi, mem_starSet.mpr hs⟩⟩) =
          z ⟨j, hstar₁ ▸ mem_starSet.mpr hs₁⟩
        exact dite_eq_right hji
      · simp [applyRestriction_eq_dite, hs, r₁, hji]
  rw [restrictedVPhi_eq_div, restrictedVPhi_eq_div, restrictedVPhi_eq_div]
  simp_rw [sum_filter]
  rw [Fintype.sum_equiv e _
    (fun q ↦ if Even (weight (applyRestriction r (e.symm q))) then
      Real.sin φ ^ weight (applyRestriction r (e.symm q)) else 0) (fun y ↦ by simp)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [happ₀, happ₁]
  rw [← Fintype.sum_equiv e₀.symm _
      (fun y₀ ↦ if Even (weight (applyRestriction r₀ y₀)) then
        Real.sin φ ^ weight (applyRestriction r₀ y₀) else 0) (fun _ ↦ rfl),
    ← Fintype.sum_equiv e₁.symm _
      (fun y₁ ↦ if Even (weight (applyRestriction r₁ y₁)) then
        Real.sin φ ^ weight (applyRestriction r₁ y₁) else 0) (fun _ ↦ rfl)]
  have hpow : (2 : ℝ) ^ starCount r = 2 * (2 : ℝ) ^ (starCount r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hsc_pos, pow_succ]
    ring
  rw [hpow, hsc₀, hsc₁]
  ring

/-! ### Lemma 24 and Lemma 25 -/

/-- **Lemma 24** (`corr_may17.tex:1195-1199`):
if a restriction `r` has a `0` variable `i ∈ zeroSet r` connected in `quadGraph p` to an odd number
of `1` variables, then `c(p, r) ≤ v_φ(r)` for every `φ ∈ [π/4, π/2]`. -/
theorem restrictedContrib_le_of_zero_odd_ones {n : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 ≤ φ)
    (hφ2 : φ ≤ Real.pi / 2) {p : BoolPoly n} (hp : IsQuadraticPoly n p) (r : Restriction n)
    {i : Fin n} (hi0 : i ∈ zeroSet r) (hodd : Odd #((quadGraph p).neighborFinset i ∩ oneSet r)) :
    restrictedContrib n φ p r ≤ restrictedVPhi n φ r := by
  classical
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ2⟩
  have hcos_le_sin : Real.cos φ ≤ Real.sin φ := by
    rcases eq_or_lt_of_le hφ1 with rfl | hlt
    · rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    · exact (sin_cos_bounds_high hlt hφ2).2.1.le
  have hsin_nn : 0 ≤ Real.sin φ := hcos_nn.trans hcos_le_sin
  have hmax : max (Real.sin φ) (Real.cos φ) = Real.sin φ := max_eq_left hcos_le_sin
  let T : Finset (Fin n) := (quadGraph p).neighborFinset i ∩ starSet r
  have hT : T ⊆ starSet r := inter_subset_right
  have hyi_false : ∀ y : starSet r → Bool, applyRestriction r y i = false := by
    intro y
    have hri : r i = .zero := mem_zeroSet.mp hi0
    simp [applyRestriction_eq_dite, hri]
  have hn1_zmod : (#((quadGraph p).neighborFinset i ∩ oneSet r) : ZMod 2) = 1 := by
    rcases hodd with ⟨k, hk⟩
    rw [hk, two_mul]
    push_cast
    rw [CharTwo.add_self_eq_zero, zero_add]
  have hvanish : ∀ y : starSet r → Bool, Even (weight (splitStarEquiv hT y).1) →
      contrib n φ p (applyRestriction r y) = 0 := by
    intro y hev
    refine contrib_eq_zero_of_false_of_derivLinCoeff_eq_one φ hp (hyi_false y) ?_
    have hcoeff := derivLinCoeff_applyRestriction p r i y
    dsimp only at hcoeff
    have hw0 : (weight (splitStarEquiv hT y).1 : ZMod 2) = 0 := by
      rcases hev with ⟨k, hk⟩
      rw [hk]; push_cast; ring_nf; rfl
    rw [hcoeff, hn1_zmod, hw0, add_zero]
  rw [restrictedContrib_eq_expect, restrictedVPhi_eq_div, expect_eq_sum_div_card, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, ← starCount_eq_card,
    Nat.cast_pow, Nat.cast_ofNat]
  change (∑ y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖) / 2 ^ starCount r ≤ _
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  -- Bound LHS sum by `sin φ ^ rWeight r * ∑_{Odd yT, yU} sin φ ^ w(y)`.
  have hlhs : (∑ y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖) ≤
      Real.sin φ ^ rWeight r *
        ((∑ y : starSet r → Bool with
            Odd (weight (splitStarEquiv hT y).1) ∧ Even (weight (splitStarEquiv hT y).2),
            Real.sin φ ^ weight y) +
          (∑ y : starSet r → Bool with
            Odd (weight (splitStarEquiv hT y).1) ∧ Odd (weight (splitStarEquiv hT y).2),
            Real.sin φ ^ weight y)) := by
    rw [← sum_filter_add_sum_filter_not univ
      (fun y : starSet r → Bool ↦ Even (weight (splitStarEquiv hT y).1))]
    have h0 : (∑ y : starSet r → Bool with Even (weight (splitStarEquiv hT y).1),
        ‖contrib n φ p (applyRestriction r y)‖) = 0 :=
      sum_eq_zero fun y hy ↦ by rw [hvanish y (mem_filter.mp hy).2, norm_zero]
    rw [h0, zero_add]
    have hpt : (∑ y : starSet r → Bool with ¬Even (weight (splitStarEquiv hT y).1),
        ‖contrib n φ p (applyRestriction r y)‖) ≤
        ∑ y : starSet r → Bool with Odd (weight (splitStarEquiv hT y).1),
          Real.sin φ ^ rWeight r * Real.sin φ ^ weight y := by
      rw [filter_congr (fun y _ ↦ Nat.not_even_iff_odd)]
      refine sum_le_sum fun y _ ↦ ?_
      have hb := norm_contrib_le_max_pow_weight (by linarith [Real.pi_pos]) hφ2 hp
        (applyRestriction r y)
      rwa [hmax, weight_applyRestriction, pow_add] at hb
    refine hpt.trans_eq ?_
    rw [← mul_sum]
    congr 1
    rw [← sum_filter_add_sum_filter_not
      (univ.filter fun y : starSet r → Bool ↦ Odd (weight (splitStarEquiv hT y).1))
      (fun y ↦ Even (weight (splitStarEquiv hT y).2))]
    simp only [filter_filter, Nat.not_even_iff_odd]
  refine hlhs.trans ?_
  -- Key inequality `∑_{Odd yT} σ^{w(yT)} ≤ ∑_{Even yT} σ^{w(yT)}`.
  have hodd_le_even :
      (∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) ≤
        (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) := by
    rw [sum_filter_odd_weight_pow, sum_filter_even_weight_pow]
    have h1 : 0 ≤ (1 - Real.sin φ) ^ Fintype.card T :=
      pow_nonneg (by linarith [Real.sin_le_one φ]) _
    linarith
  simp_rw [weight_applyRestriction, pow_add, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hsin_nn _)
  rw [sum_splitStar_pow hT Odd Even, sum_splitStar_pow hT Odd Odd]
  rcases Nat.even_or_odd (rWeight r) with hr_ev | hr_odd
  · -- `rWeight r` even: `Even (rWeight r + weight y) ↔ (Even yT ∧ Even yU) ∨ (Odd yT ∧ Odd yU)`.
    have hrhs : (∑ y : starSet r → Bool with Even (rWeight r + weight y),
        Real.sin φ ^ weight y) =
        (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) *
          (∑ yU : ↑(starSet r \ T) → Bool with Even (weight yU), Real.sin φ ^ weight yU) +
        (∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) *
          (∑ yU : ↑(starSet r \ T) → Bool with Odd (weight yU), Real.sin φ ^ weight yU) := by
      rw [← sum_splitStar_pow hT Even Even, ← sum_splitStar_pow hT Odd Odd, ← sum_union]
      · refine sum_congr ?_ fun _ _ ↦ rfl
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_union, weight_splitStarEquiv hT y]
        rcases hr_ev with ⟨k₀, hk₀⟩
        rcases Nat.even_or_odd (weight (splitStarEquiv hT y).1) with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩ <;>
          rcases Nat.even_or_odd (weight (splitStarEquiv hT y).2) with ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
        · constructor
          · intro _; left; exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          · intro _; exact ⟨k₀ + k₁ + k₂, by omega⟩
        · constructor
          · rintro ⟨m, hm⟩; omega
          · rintro (⟨_, ⟨m, hm⟩⟩ | ⟨⟨m, hm⟩, _⟩) <;> omega
        · constructor
          · rintro ⟨m, hm⟩; omega
          · rintro (⟨⟨m, hm⟩, _⟩ | ⟨_, ⟨m, hm⟩⟩) <;> omega
        · constructor
          · intro _; right; exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          · intro _; exact ⟨k₀ + k₁ + k₂ + 1, by omega⟩
      · rw [disjoint_left]
        intro y hy1 hy2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp hy2).2.1) (mem_filter.mp hy1).2.1
    rw [hrhs]
    have hnn : 0 ≤ ∑ yU : ↑(starSet r \ T) → Bool with Even (weight yU), Real.sin φ ^ weight yU :=
      sum_nonneg fun _ _ ↦ pow_nonneg hsin_nn _
    linarith [mul_le_mul_of_nonneg_right hodd_le_even hnn]
  · -- `rWeight r` odd: `Even (rWeight r + weight y) ↔ (Even yT ∧ Odd yU) ∨ (Odd yT ∧ Even yU)`.
    have hrhs : (∑ y : starSet r → Bool with Even (rWeight r + weight y),
        Real.sin φ ^ weight y) =
        (∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) *
          (∑ yU : ↑(starSet r \ T) → Bool with Even (weight yU), Real.sin φ ^ weight yU) +
        (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) *
          (∑ yU : ↑(starSet r \ T) → Bool with Odd (weight yU), Real.sin φ ^ weight yU) := by
      rw [← sum_splitStar_pow hT Odd Even, ← sum_splitStar_pow hT Even Odd, ← sum_union]
      · refine sum_congr ?_ fun _ _ ↦ rfl
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_union, weight_splitStarEquiv hT y]
        rcases hr_odd with ⟨k₀, hk₀⟩
        rcases Nat.even_or_odd (weight (splitStarEquiv hT y).1) with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩ <;>
          rcases Nat.even_or_odd (weight (splitStarEquiv hT y).2) with ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
        · constructor
          · rintro ⟨m, hm⟩; omega
          · rintro (⟨⟨m, hm⟩, _⟩ | ⟨_, ⟨m, hm⟩⟩) <;> omega
        · constructor
          · intro _; right; exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          · intro _; exact ⟨k₀ + k₁ + k₂ + 1, by omega⟩
        · constructor
          · intro _; left; exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          · intro _; exact ⟨k₀ + k₁ + k₂ + 1, by omega⟩
        · constructor
          · rintro ⟨m, hm⟩; omega
          · rintro (⟨_, ⟨m, hm⟩⟩ | ⟨⟨m, hm⟩, _⟩) <;> omega
      · rw [disjoint_left]
        intro y hy1 hy2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp hy1).2.1) (mem_filter.mp hy2).2.1
    rw [hrhs]
    have hnn : 0 ≤ ∑ yU : ↑(starSet r \ T) → Bool with Odd (weight yU), Real.sin φ ^ weight yU :=
      sum_nonneg fun _ _ ↦ pow_nonneg hsin_nn _
    linarith [mul_le_mul_of_nonneg_right hodd_le_even hnn]

/-- Threshold condition on `t ≥ 1` ensuring both Lemma 25 (`gap-general`) and Lemma 26
(`buffer-general`) hold uniformly on `φ ∈ (π/4, π/2]`. -/
def GapThreshold (φ : ℝ) (t : ℕ) : Prop :=
  1 ≤ t ∧
    2 * (Real.sin φ + Real.cos φ) * (1 - Real.sin φ) ^ t ≤
      (Real.sin φ - Real.cos φ) * (1 + Real.sin φ) ^ t

theorem exists_gapThreshold {φ : ℝ} (hφ1 : Real.pi / 4 < φ) (hφ2 : φ ≤ Real.pi / 2) :
    ∃ t : ℕ, GapThreshold φ t := by
  obtain ⟨hcos_nn, hcos_lt_sin, hsin_gt, _, hsin_le1⟩ := sin_cos_bounds_high hφ1 hφ2
  let q : ℝ := (1 - Real.sin φ) / (1 + Real.sin φ)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let eps : ℝ := (Real.sin φ - Real.cos φ) / (2 * (Real.sin φ + Real.cos φ))
  have heps_pos : 0 < eps := div_pos (by linarith) (by linarith)
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one heps_pos hq_lt1
  refine ⟨max t₀ 1, le_max_right _ _, ?_⟩
  have hq_pow : q ^ max t₀ 1 ≤ eps :=
    (pow_le_pow_of_le_one hq_nn hq_lt1.le (le_max_left _ _)).trans ht₀.le
  dsimp only [q, eps] at hq_pow
  have h1sin_pos : 0 < 1 + Real.sin φ := by linarith
  rw [div_pow, div_le_div_iff₀ (pow_pos h1sin_pos _) (by linarith)] at hq_pow
  linarith

private lemma gapThreshold_mono {φ : ℝ} (hφ1 : Real.pi / 4 < φ) (hφ2 : φ ≤ Real.pi / 2)
    {t m : ℕ} (ht : GapThreshold φ t) (htm : t ≤ m) :
    GapThreshold φ m := by
  obtain ⟨_, _, hsin_gt, _, hsin_le1⟩ := sin_cos_bounds_high hφ1 hφ2
  obtain ⟨ht1, hbound⟩ := ht
  refine ⟨ht1.trans htm, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htm
  calc
    2 * (Real.sin φ + Real.cos φ) * (1 - Real.sin φ) ^ (t + d)
        = (2 * (Real.sin φ + Real.cos φ) * (1 - Real.sin φ) ^ t) * (1 - Real.sin φ) ^ d := by ring
    _ ≤ ((Real.sin φ - Real.cos φ) * (1 + Real.sin φ) ^ t) * (1 - Real.sin φ) ^ d :=
          mul_le_mul_of_nonneg_right hbound (pow_nonneg (by linarith) d)
    _ ≤ ((Real.sin φ - Real.cos φ) * (1 + Real.sin φ) ^ t) * (1 + Real.sin φ) ^ d := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) ?_
          have hcos_lt := (sin_cos_bounds_high hφ1 hφ2).2.1
          exact mul_nonneg (by linarith) (pow_nonneg (by linarith) t)
    _ = (Real.sin φ - Real.cos φ) * (1 + Real.sin φ) ^ (t + d) := by ring

/-- Core bound for a restriction `r` with `i ∈ zeroSet r` connected to an even number of `1`
variables: bounds `2 ^ starCount r * (v_φ(r) - c(p, r))` from below. Powers both Lemma 25 and
Lemma 26! -/
private lemma zero_even_ones_diff_ge {n : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) {p : BoolPoly n} (hp : IsQuadraticPoly n p) (r : Restriction n)
    {i : Fin n} (hi0 : i ∈ zeroSet r)
    (heven : Even #((quadGraph p).neighborFinset i ∩ oneSet r)) :
    let T := (quadGraph p).neighborFinset i ∩ starSet r
    let U := starSet r \ T
    (2 : ℝ) ^ starCount r * (restrictedVPhi n φ r - restrictedContrib n φ p r) ≥
      Real.sin φ ^ rWeight r *
        ((∑ yU : U → Bool with (if Even (rWeight r) then Odd (weight yU) else Even (weight yU)),
            Real.sin φ ^ weight yU) *
          ((∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) -
            (Real.cos φ / Real.sin φ) *
              (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT))) := by
  classical
  intro T U
  obtain ⟨hcos_nn, hcos_lt_sin, hsin_gt, _, _⟩ := sin_cos_bounds_high hφ1 hφ2
  have hsin_pos : 0 < Real.sin φ := lt_trans (by positivity) hsin_gt
  have hmax : max (Real.sin φ) (Real.cos φ) = Real.sin φ := max_eq_left hcos_lt_sin.le
  have hT : T ⊆ starSet r := inter_subset_right
  have hyi_false : ∀ y : starSet r → Bool, applyRestriction r y i = false := fun y ↦ by
    simp [applyRestriction_eq_dite, mem_zeroSet.mp hi0]
  have hn1_zmod : (#((quadGraph p).neighborFinset i ∩ oneSet r) : ZMod 2) = 0 := by
    rcases heven with ⟨k, hk⟩; rw [hk]; push_cast; ring_nf; rfl
  have hvanish : ∀ y : starSet r → Bool, Odd (weight (splitStarEquiv hT y).1) →
      contrib n φ p (applyRestriction r y) = 0 := by
    intro y hodd_T
    refine contrib_eq_zero_of_false_of_derivLinCoeff_eq_one φ hp (hyi_false y) ?_
    have hcoeff := derivLinCoeff_applyRestriction p r i y
    dsimp only at hcoeff
    have hw1 : (weight (splitStarEquiv hT y).1 : ZMod 2) = 1 := by
      rcases hodd_T with ⟨k, hk⟩
      rw [hk, two_mul]
      push_cast
      rw [CharTwo.add_self_eq_zero, zero_add]
    rw [hcoeff, hn1_zmod, zero_add, hw1]
  have h2c : (2 : ℝ) ^ starCount r * restrictedContrib n φ p r =
      ∑ y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖ := by
    rw [restrictedContrib_eq_expect, expect_eq_sum_div_card, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, ← starCount_eq_card, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (by positivity)
  have h2v : (2 : ℝ) ^ starCount r * restrictedVPhi n φ r =
      ∑ y : starSet r → Bool with Even (weight (applyRestriction r y)),
        Real.sin φ ^ weight (applyRestriction r y) := by
    rw [restrictedVPhi_eq_div]
    exact mul_div_cancel₀ _ (by positivity)
  rw [mul_sub, h2v, h2c]
  -- Bound `∑ ‖contrib‖` over `Even yT` split by whether `weight (applyRestriction r y)` is even or
  -- odd.
  have hodd_bound : ∀ y : starSet r → Bool, Odd (weight (applyRestriction r y)) →
      ‖contrib n φ p (applyRestriction r y)‖ ≤
        (Real.cos φ / Real.sin φ) * Real.sin φ ^ (rWeight r + weight y) := by
    intro y hodd_ry
    have hb := norm_contrib_le_of_odd_weight hφ1.le hφ2 hp hodd_ry
    have hpos_w : 1 ≤ weight (applyRestriction r y) := by
      rcases hodd_ry with ⟨k, hk⟩; omega
    calc
      ‖contrib n φ p (applyRestriction r y)‖
          ≤ Real.sin φ ^ (weight (applyRestriction r y) - 1) * Real.cos φ := hb
      _ = (Real.cos φ / Real.sin φ) * (Real.sin φ *
            Real.sin φ ^ (weight (applyRestriction r y) - 1)) := by
            field_simp [hsin_pos.ne']
      _ = (Real.cos φ / Real.sin φ) * Real.sin φ ^ (rWeight r + weight y) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos_w, weight_applyRestriction]
  by_cases hr_ev : Even (rWeight r)
  · have hflt_U : (univ.filter fun yU : U → Bool ↦
        if Even (rWeight r) then Odd (weight yU) else Even (weight yU)) =
        univ.filter (fun yU : U → Bool ↦ Odd (weight yU)) :=
      filter_congr fun _ _ ↦ by simp [hr_ev]
    rw [hflt_U]
    -- `rWeight r` even: `Even (w(ry)) ↔ (Even yT ∧ Even yU) ∨ (Odd yT ∧ Odd yU)`.
    have hsum_c : (∑ y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖) ≤
        Real.sin φ ^ rWeight r *
          ((∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) *
              (∑ yU : U → Bool with Even (weight yU), Real.sin φ ^ weight yU) +
            (Real.cos φ / Real.sin φ) *
              ((∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) *
                (∑ yU : U → Bool with Odd (weight yU), Real.sin φ ^ weight yU))) := by
      rw [← sum_filter_add_sum_filter_not univ
        (fun y : starSet r → Bool ↦ Even (weight (splitStarEquiv hT y).1))]
      have h0 : (∑ y : starSet r → Bool with ¬Even (weight (splitStarEquiv hT y).1),
          ‖contrib n φ p (applyRestriction r y)‖) = 0 :=
        sum_eq_zero fun y hy ↦ by
          rw [hvanish y (Nat.not_even_iff_odd.mp (mem_filter.mp hy).2), norm_zero]
      rw [h0, add_zero,
        ← sum_filter_add_sum_filter_not
          (univ.filter fun y : starSet r → Bool ↦ Even (weight (splitStarEquiv hT y).1))
          (fun y ↦ Even (weight (splitStarEquiv hT y).2))]
      simp only [filter_filter, Nat.not_even_iff_odd]
      rw [← sum_splitStar_pow hT Even Even, ← sum_splitStar_pow hT Even Odd, mul_add, mul_sum,
        ← mul_assoc, mul_sum]
      refine add_le_add (sum_le_sum fun y _ ↦ ?_) (sum_le_sum fun y hy ↦ ?_)
      · have hb := norm_contrib_le_max_pow_weight (by linarith [Real.pi_pos]) hφ2 hp
          (applyRestriction r y)
        rwa [hmax, weight_applyRestriction, pow_add] at hb
      · obtain ⟨hevT, hoddU⟩ := (mem_filter.mp hy).2
        have hodd_ry : Odd (weight (applyRestriction r y)) := by
          rw [weight_applyRestriction, weight_splitStarEquiv hT y]
          rcases hr_ev with ⟨k₀, hk₀⟩
          rcases hevT with ⟨k₁, hk₁⟩
          rcases hoddU with ⟨k₂, hk₂⟩
          exact ⟨k₀ + k₁ + k₂, by omega⟩
        have hb := hodd_bound y hodd_ry
        rw [pow_add] at hb
        linarith
    have hsum_v : (∑ y : starSet r → Bool with Even (weight (applyRestriction r y)),
        Real.sin φ ^ weight (applyRestriction r y)) =
        Real.sin φ ^ rWeight r *
          ((∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) *
              (∑ yU : U → Bool with Even (weight yU), Real.sin φ ^ weight yU) +
            (∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) *
              (∑ yU : U → Bool with Odd (weight yU), Real.sin φ ^ weight yU)) := by
      simp_rw [weight_applyRestriction, pow_add, ← mul_sum]
      congr 1
      rw [← sum_splitStar_pow hT Even Even, ← sum_splitStar_pow hT Odd Odd, ← sum_union]
      · refine sum_congr ?_ fun _ _ ↦ rfl
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_union, weight_splitStarEquiv hT y]
        rcases hr_ev with ⟨k₀, hk₀⟩
        rcases Nat.even_or_odd (weight (splitStarEquiv hT y).1) with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩ <;>
          rcases Nat.even_or_odd (weight (splitStarEquiv hT y).2) with ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
        · constructor
          · intro _; left; exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          · intro _; exact ⟨k₀ + k₁ + k₂, by omega⟩
        · constructor
          · rintro ⟨m, hm⟩; omega
          · rintro (⟨_, ⟨m, hm⟩⟩ | ⟨⟨m, hm⟩, _⟩) <;> omega
        · constructor
          · rintro ⟨m, hm⟩; omega
          · rintro (⟨⟨m, hm⟩, _⟩ | ⟨_, ⟨m, hm⟩⟩) <;> omega
        · constructor
          · intro _; right; exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          · intro _; exact ⟨k₀ + k₁ + k₂ + 1, by omega⟩
      · rw [disjoint_left]
        intro y hy1 hy2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp hy2).2.1) (mem_filter.mp hy1).2.1
    rw [hsum_v]
    linarith
  · have hflt_U : (univ.filter fun yU : U → Bool ↦
        if Even (rWeight r) then Odd (weight yU) else Even (weight yU)) =
        univ.filter (fun yU : U → Bool ↦ Even (weight yU)) :=
      filter_congr fun _ _ ↦ by simp [hr_ev]
    rw [hflt_U]
    have hr_odd : Odd (rWeight r) := Nat.not_even_iff_odd.mp hr_ev
    have hsum_c : (∑ y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖) ≤
        Real.sin φ ^ rWeight r *
          ((Real.cos φ / Real.sin φ) *
              ((∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) *
                (∑ yU : U → Bool with Even (weight yU), Real.sin φ ^ weight yU)) +
            (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) *
              (∑ yU : U → Bool with Odd (weight yU), Real.sin φ ^ weight yU)) := by
      rw [← sum_filter_add_sum_filter_not univ
        (fun y : starSet r → Bool ↦ Even (weight (splitStarEquiv hT y).1))]
      have h0 : (∑ y : starSet r → Bool with ¬Even (weight (splitStarEquiv hT y).1),
          ‖contrib n φ p (applyRestriction r y)‖) = 0 :=
        sum_eq_zero fun y hy ↦ by
          rw [hvanish y (Nat.not_even_iff_odd.mp (mem_filter.mp hy).2), norm_zero]
      rw [h0, add_zero,
        ← sum_filter_add_sum_filter_not
          (univ.filter fun y : starSet r → Bool ↦ Even (weight (splitStarEquiv hT y).1))
          (fun y ↦ Even (weight (splitStarEquiv hT y).2))]
      simp only [filter_filter, Nat.not_even_iff_odd]
      rw [← sum_splitStar_pow hT Even Even, ← sum_splitStar_pow hT Even Odd, mul_add, ← mul_assoc,
        mul_sum, mul_sum]
      refine add_le_add (sum_le_sum fun y hy ↦ ?_) (sum_le_sum fun y _ ↦ ?_)
      · obtain ⟨hevT, hevU⟩ := (mem_filter.mp hy).2
        have hodd_ry : Odd (weight (applyRestriction r y)) := by
          rw [weight_applyRestriction, weight_splitStarEquiv hT y]
          rcases hr_odd with ⟨k₀, hk₀⟩
          rcases hevT with ⟨k₁, hk₁⟩
          rcases hevU with ⟨k₂, hk₂⟩
          exact ⟨k₀ + k₁ + k₂, by omega⟩
        have hb := hodd_bound y hodd_ry
        rw [pow_add] at hb
        linarith
      · have hb := norm_contrib_le_max_pow_weight (by linarith [Real.pi_pos]) hφ2 hp
          (applyRestriction r y)
        rwa [hmax, weight_applyRestriction, pow_add] at hb
    have hsum_v : (∑ y : starSet r → Bool with Even (weight (applyRestriction r y)),
        Real.sin φ ^ weight (applyRestriction r y)) =
        Real.sin φ ^ rWeight r *
          ((∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) *
              (∑ yU : U → Bool with Even (weight yU), Real.sin φ ^ weight yU) +
            (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) *
              (∑ yU : U → Bool with Odd (weight yU), Real.sin φ ^ weight yU)) := by
      simp_rw [weight_applyRestriction, pow_add, ← mul_sum]
      congr 1
      rw [← sum_splitStar_pow hT Odd Even, ← sum_splitStar_pow hT Even Odd, ← sum_union]
      · refine sum_congr ?_ fun _ _ ↦ rfl
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_union, weight_splitStarEquiv hT y]
        rcases hr_odd with ⟨k₀, hk₀⟩
        rcases Nat.even_or_odd (weight (splitStarEquiv hT y).1) with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩ <;>
          rcases Nat.even_or_odd (weight (splitStarEquiv hT y).2) with ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
        · constructor
          · rintro ⟨m, hm⟩; omega
          · rintro (⟨⟨m, hm⟩, _⟩ | ⟨_, ⟨m, hm⟩⟩) <;> omega
        · constructor
          · intro _; right; exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          · intro _; exact ⟨k₀ + k₁ + k₂ + 1, by omega⟩
        · constructor
          · intro _; left; exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
          · intro _; exact ⟨k₀ + k₁ + k₂ + 1, by omega⟩
        · constructor
          · rintro ⟨m, hm⟩; omega
          · rintro (⟨_, ⟨m, hm⟩⟩ | ⟨⟨m, hm⟩, _⟩) <;> omega
      · rw [disjoint_left]
        intro y hy1 hy2
        exact (Nat.not_even_iff_odd.mpr (mem_filter.mp hy1).2.1) (mem_filter.mp hy2).2.1
    rw [hsum_v]
    linarith

/-- **Lemma 25** (`corr_may17.tex:1201-1205`):
for `φ ∈ (π/4, π/2]` and `GapThreshold φ t`, if `i ∈ zeroSet r` is connected in `quadGraph p` to
an even number of `1` variables and at least `t` `*` variables, then `c(p, r) ≤ v_φ(r)`. -/
theorem restrictedContrib_le_of_zero_even_ones_many_stars {n t : ℕ} {φ : ℝ}
    (hφ1 : Real.pi / 4 < φ) (hφ2 : φ ≤ Real.pi / 2) (ht : GapThreshold φ t) {p : BoolPoly n}
    (hp : IsQuadraticPoly n p) (r : Restriction n) {i : Fin n} (hi0 : i ∈ zeroSet r)
    (heven : Even #((quadGraph p).neighborFinset i ∩ oneSet r))
    (hstars : t ≤ #((quadGraph p).neighborFinset i ∩ starSet r)) :
    restrictedContrib n φ p r ≤ restrictedVPhi n φ r := by
  obtain ⟨hcos_nn, hcos_lt_sin, hsin_gt, _, _⟩ := sin_cos_bounds_high hφ1 hφ2
  have hsin_pos : 0 < Real.sin φ := lt_trans (by positivity) hsin_gt
  have hdiff := zero_even_ones_diff_ge hφ1 hφ2 hp r hi0 heven
  dsimp only at hdiff
  let T := (quadGraph p).neighborFinset i ∩ starSet r
  have htT : GapThreshold φ #T := gapThreshold_mono hφ1 hφ2 ht hstars
  have hT_gap : 0 ≤ (∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) -
      (Real.cos φ / Real.sin φ) *
        (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) := by
    rw [sum_filter_odd_weight_pow, sum_filter_even_weight_pow, Fintype.card_coe]
    have h2 := htT.2
    -- Note `2 * (σ + γ) * b^|T| ≤ (σ - γ) * a^|T|` implies `(σ + γ) * b^|T| ≤ (σ - γ) * a^|T|`.
    have h1 : (Real.sin φ + Real.cos φ) * (1 - Real.sin φ) ^ #T ≤
        (Real.sin φ - Real.cos φ) * (1 + Real.sin φ) ^ #T := by
      have hnn : 0 ≤ (Real.sin φ + Real.cos φ) * (1 - Real.sin φ) ^ #T :=
        mul_nonneg (by linarith) (pow_nonneg (by linarith [Real.sin_le_one φ]) _)
      linarith
    have hdiv : ((Real.sin φ + Real.cos φ) * (1 - Real.sin φ) ^ #T) / (2 * Real.sin φ) ≤
        ((Real.sin φ - Real.cos φ) * (1 + Real.sin φ) ^ #T) / (2 * Real.sin φ) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hrew : (1 + Real.sin φ) ^ #T / 2 - (1 - Real.sin φ) ^ #T / 2 -
        (Real.cos φ / Real.sin φ) *
          (((1 + Real.sin φ) ^ #T + (1 - Real.sin φ) ^ #T) / 2) =
        ((Real.sin φ - Real.cos φ) * (1 + Real.sin φ) ^ #T) / (2 * Real.sin φ) -
          ((Real.sin φ + Real.cos φ) * (1 - Real.sin φ) ^ #T) / (2 * Real.sin φ) := by
      field_simp [hsin_pos.ne']
      ring
    linarith
  have hU_nn : 0 ≤ ∑ yU : ↑(starSet r \ T) → Bool with
      (if Even (rWeight r) then Odd (weight yU) else Even (weight yU)),
      Real.sin φ ^ weight yU :=
    sum_nonneg fun _ _ ↦ pow_nonneg hsin_pos.le _
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ starCount r * (restrictedVPhi n φ r - restrictedContrib n φ p r) :=
    (mul_nonneg (pow_nonneg hsin_pos.le _) (mul_nonneg hU_nn hT_gap)).trans hdiff
  have hsub_nn : 0 ≤ restrictedVPhi n φ r - restrictedContrib n φ p r :=
    nonneg_of_mul_nonneg_right hrhs_nn (by positivity)
  linarith

/-! ### Lemma 26 (`\label{lem:buffer-general}`, `corr_may17.tex:1211-1215, 1440-1490`) -/

/-- General-position **Lemma 26**: if `oneSet r = ∅` and
`zeroSet r = {i}` where `i` has degree in `[t, n - 2]` in `quadGraph p`, then
`c(p, r) ≤ v_φ(r) - ((sin φ - cos φ) / 16) * v_φ`. -/
theorem buffer_general_of_singleton_zero {n t : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) (ht : GapThreshold φ t) {p : BoolPoly n} (hp : IsQuadraticPoly n p)
    (r : Restriction n) {i : Fin n} (hone : oneSet r = ∅) (hzero : zeroSet r = {i})
    (hdeg_lo : t ≤ #((quadGraph p).neighborFinset i ∩ starSet r))
    (hdeg_hi : #((quadGraph p).neighborFinset i ∩ starSet r) ≤ n - 2) :
    restrictedContrib n φ p r ≤
      restrictedVPhi n φ r - ((Real.sin φ - Real.cos φ) / 16) * vPhi n φ := by
  classical
  obtain ⟨hcos_nn, hcos_lt_sin, hsin_gt, _, hsin_le1⟩ := sin_cos_bounds_high hφ1 hφ2
  have hsin_pos : 0 < Real.sin φ := lt_trans (by positivity) hsin_gt
  have hi0 : i ∈ zeroSet r := by rw [hzero]; exact mem_singleton_self i
  have hstar_eq : starSet r = univ.erase i := by
    ext j
    simp only [mem_starSet, mem_erase, mem_univ, and_true]
    constructor
    · intro hrj hji
      subst hji
      have : r j = .zero := mem_zeroSet.mp hi0
      rw [hrj] at this; cases this
    · intro hji
      cases hrj : r j
      · have hj0 : j ∈ zeroSet r := mem_zeroSet.mpr hrj
        rw [hzero, mem_singleton] at hj0
        exact absurd hj0 hji
      · have hj1 : j ∈ oneSet r := mem_oneSet.mpr hrj
        rw [hone] at hj1; exact absurd hj1 (notMem_empty j)
      · rfl
  have hsc : starCount r = n - 1 := by
    rw [starCount_eq_card, hstar_eq, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hrw : rWeight r = 0 := by rw [rWeight_eq_card, hone, card_empty]
  have heven_ones : Even #((quadGraph p).neighborFinset i ∩ oneSet r) := by
    rw [hone, inter_empty, card_empty]; exact Even.zero
  let T := (quadGraph p).neighborFinset i ∩ starSet r
  let U := starSet r \ T
  have hT_sub : T ⊆ starSet r := inter_subset_right
  have hn_ge2 : 2 ≤ n := by
    have ht1 : 1 ≤ t := ht.1
    have hT_lo : t ≤ #T := hdeg_lo
    have hT_le_sc : #T ≤ n - 1 := by
      rw [← hsc, starCount_eq_card]
      exact card_le_card hT_sub
    omega
  have hTU_card : #U + #T = n - 1 := by
    rw [← hsc, starCount_eq_card]
    exact card_sdiff_add_card_eq_card hT_sub
  have hT_hi : #T ≤ n - 2 := hdeg_hi
  have hU_pos : 1 ≤ #U := by omega
  have hdiff := zero_even_ones_diff_ge hφ1 hφ2 hp r hi0 heven_ones
  dsimp only at hdiff
  have hflt_U0 : (univ.filter fun yU : U → Bool ↦
      if Even 0 then Odd (weight yU) else Even (weight yU)) =
      univ.filter (fun yU : U → Bool ↦ Odd (weight yU)) :=
    filter_congr fun _ _ ↦ by simp
  rw [hrw, pow_zero, one_mul, hflt_U0] at hdiff
  set a := 1 + Real.sin φ
  set b := 1 - Real.sin φ
  set δ := Real.cos φ / Real.sin φ
  have hb_le_half_a : b ≤ a / 2 := one_sub_sin_le_half_one_add_sin hφ1.le hφ2
  have ha_pos : 0 < a := by positivity
  have hb_nn : 0 ≤ b := by linarith
  -- Bound U factor: `(a^|U| - b^|U|) / 2 ≥ a^|U| / 4`.
  have hU_lb : a ^ #U / 4 ≤ (∑ yU : U → Bool with Odd (weight yU), Real.sin φ ^ weight yU) := by
    rw [sum_filter_odd_weight_pow, Fintype.card_coe]
    have hb_pow : b ^ #U ≤ a ^ #U / 2 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #U ≠ 0)
      rw [hk, pow_succ', pow_succ']
      calc
        b * b ^ k ≤ (a / 2) * a ^ k :=
          mul_le_mul hb_le_half_a (pow_le_pow_left₀ hb_nn (by linarith) k) (pow_nonneg hb_nn k)
            (by positivity)
        _ = a * a ^ k / 2 := by ring
    linarith
  -- Bound T factor: `((1 - δ) a^|T| - (1 + δ) b^|T|) / 2 ≥ (1 - δ) a^|T| / 4`.
  have htT : GapThreshold φ #T := gapThreshold_mono hφ1 hφ2 ht hdeg_lo
  have hT_lb : (1 - δ) * a ^ #T / 4 ≤
      (∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) -
        δ * (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT) := by
    rw [sum_filter_odd_weight_pow, sum_filter_even_weight_pow, Fintype.card_coe]
    have h2 := htT.2
    have hdiv := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ Real.sin φ)
    have h1d : (2 * (Real.sin φ + Real.cos φ) * b ^ #T) / Real.sin φ =
        2 * (1 + δ) * b ^ #T := by
      dsimp only [δ]; field_simp [hsin_pos.ne']
    have h2d : ((Real.sin φ - Real.cos φ) * a ^ #T) / Real.sin φ =
        (1 - δ) * a ^ #T := by
      dsimp only [δ]; field_simp [hsin_pos.ne']
    rw [h1d, h2d] at hdiv
    linarith
  have h1_sub_δ_nn : 0 ≤ 1 - δ := by
    dsimp only [δ]
    rw [sub_nonneg, div_le_one hsin_pos]
    exact hcos_lt_sin.le
  have hprod_lb : (1 - δ) * a ^ (n - 1) / 16 ≤
      (2 : ℝ) ^ (n - 1) * (restrictedVPhi n φ r - restrictedContrib n φ p r) := by
    conv_rhs => rw [← hsc]
    refine le_trans ?_ hdiff
    calc
      (1 - δ) * a ^ (n - 1) / 16
          = (a ^ #U / 4) * ((1 - δ) * a ^ #T / 4) := by
            rw [← hTU_card, pow_add]; ring
      _ ≤ (∑ yU : U → Bool with Odd (weight yU), Real.sin φ ^ weight yU) *
            ((∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) -
              δ * (∑ yT : T → Bool with Even (weight yT), Real.sin φ ^ weight yT)) :=
            mul_le_mul hU_lb hT_lb (by positivity)
              ((by positivity : 0 ≤ a ^ #U / 4).trans hU_lb)
  -- Compare `(1 - δ) * a ^ (n - 1) / 16` with `2 ^ (n - 1) * ((σ - γ) / 16) * vPhi n φ`.
  have hv_ub : (2 : ℝ) ^ (n - 1) * vPhi n φ ≤ a ^ (n - 1) := by
    rw [vPhi_eq_div]
    change (2 : ℝ) ^ (n - 1) * ((a ^ n + b ^ n) / (2 : ℝ) ^ (n + 1)) ≤ a ^ (n - 1)
    have hpow2 : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
      have hn1 : n + 1 = (n - 1) + 2 := by omega
      rw [hn1, pow_add]; ring
    rw [hpow2]
    have hcancel : (2 : ℝ) ^ (n - 1) * ((a ^ n + b ^ n) / (4 * (2 : ℝ) ^ (n - 1))) =
        (a ^ n + b ^ n) / 4 := by
      field_simp
    rw [hcancel]
    have ha_le2 : a ≤ 2 := by dsimp only [a]; linarith
    have han : a ^ n ≤ 2 * a ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      exact mul_le_mul_of_nonneg_right ha_le2 (by positivity)
    have hbn : b ^ n ≤ a ^ n := pow_le_pow_left₀ hb_nn (by linarith) n
    linarith
  have h1_sub_δ_ge : Real.sin φ - Real.cos φ ≤ 1 - δ := by
    dsimp only [δ]
    have : 1 - Real.cos φ / Real.sin φ = (Real.sin φ - Real.cos φ) / Real.sin φ := by
      field_simp [hsin_pos.ne']
    rw [this]
    exact (le_div_iff₀ hsin_pos).mpr
      (mul_le_of_le_one_right (by linarith) hsin_le1)
  have hfinal_mul : (2 : ℝ) ^ (n - 1) * (((Real.sin φ - Real.cos φ) / 16) * vPhi n φ) ≤
      (2 : ℝ) ^ (n - 1) * (restrictedVPhi n φ r - restrictedContrib n φ p r) := by
    refine le_trans ?_ hprod_lb
    calc
      (2 : ℝ) ^ (n - 1) * (((Real.sin φ - Real.cos φ) / 16) * vPhi n φ)
          = (Real.sin φ - Real.cos φ) * ((2 : ℝ) ^ (n - 1) * vPhi n φ) / 16 := by ring
      _ ≤ (1 - δ) * a ^ (n - 1) / 16 :=
            div_le_div_of_nonneg_right
              (mul_le_mul h1_sub_δ_ge hv_ub (mul_nonneg (by positivity) (vPhi_pos n φ).le)
                h1_sub_δ_nn)
              (by norm_num)
  have hfinal := le_of_mul_le_mul_left hfinal_mul (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - 1))
  linarith

/-- **Lemma 26 (`\label{lem:buffer-general}`, canonical prefix `0 *^{n-1}`)**
(`corr_may17.tex:1211-1215`): if `1 ≤ n` and variable `0` has degree in `[t, n - 2]` in
`quadGraph p`, then `c(p, 0 *^{n-1}) ≤ v_φ(0 *^{n-1}) - ((sin φ - cos φ) / 16) * v_φ`. -/
theorem buffer_general {n t : ℕ} {φ : ℝ} (hn : 1 ≤ n) (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) (ht : GapThreshold φ t) {p : BoolPoly n} (hp : IsQuadraticPoly n p)
    (hdeg_lo : t ≤ (quadGraph p).degree ⟨0, hn⟩)
    (hdeg_hi : (quadGraph p).degree ⟨0, hn⟩ ≤ n - 2) :
    restrictedContrib n φ p (zeroThenStars n) ≤
      restrictedVPhi n φ (zeroThenStars n) - ((Real.sin φ - Real.cos φ) / 16) * vPhi n φ := by
  let i0 : Fin n := ⟨0, hn⟩
  have hone : oneSet (zeroThenStars n) = ∅ := by
    ext j; simp only [mem_oneSet, zeroThenStars_apply, notMem_empty, iff_false]; split_ifs <;> simp
  have hzero : zeroSet (zeroThenStars n) = {i0} := by
    ext j; simp [mem_zeroSet, zeroThenStars_apply, i0, Fin.ext_iff]
  have hnbr : (quadGraph p).neighborFinset i0 ∩ starSet (zeroThenStars n) =
      (quadGraph p).neighborFinset i0 := by
    ext j
    simp only [mem_inter, mem_starSet, zeroThenStars_apply, and_iff_left_iff_imp]
    intro hj
    have hne : j ≠ i0 := (quadGraph p).ne_of_adj (((quadGraph p).mem_neighborFinset _ _).mp hj).symm
    have hval : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    simp [hval]
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_lo hdeg_hi
  exact buffer_general_of_singleton_zero hφ1 hφ2 ht hp (zeroThenStars n) hone hzero
    (hnbr.symm ▸ hdeg_lo) (hnbr.symm ▸ hdeg_hi)

/-! ### Lemma 27 (`\label{lemma:done-if-most-open}`, `corr_may17.tex:1227-1230, 1491-1509`) -/

/-- General-position **Lemma 27**: for any restriction `r`
with `zeroSet r = ∅`, `n ≤ 2 * rWeight r`, and
`(sin φ / (1 + sin φ)) ^ rWeight r < (sin φ - cos φ) / 2000`,
`c(p, r) < 2 ^ rWeight r * ((sin φ - cos φ) / 1000) * v_φ`. -/
theorem done_if_most_open_of_no_zeros {n : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) {p : BoolPoly n} (hp : IsQuadraticPoly n p) (r : Restriction n)
    (hno_zero : zeroSet r = ∅)
    (hsmall : (Real.sin φ / (1 + Real.sin φ)) ^ rWeight r < (Real.sin φ - Real.cos φ) / 2000) :
    restrictedContrib n φ p r <
      (2 : ℝ) ^ rWeight r * ((Real.sin φ - Real.cos φ) / 1000) * vPhi n φ := by
  classical
  obtain ⟨_, hcos_lt_sin, hsin_gt, _, _⟩ := sin_cos_bounds_high hφ1 hφ2
  have hmax : max (Real.sin φ) (Real.cos φ) = Real.sin φ := max_eq_left hcos_lt_sin.le
  -- Since `zeroSet r = ∅`, `rWeight r + starCount r = n`.
  have hsum_card : rWeight r + starCount r = n := by
    have hpart : (univ : Finset (Fin n)) = oneSet r ∪ starSet r := by
      ext j
      simp only [mem_univ, mem_union, mem_oneSet, mem_starSet, true_iff]
      cases hrj : r j
      · have hj0 : j ∈ zeroSet r := mem_zeroSet.mpr hrj
        rw [hno_zero] at hj0; exact absurd hj0 (notMem_empty j)
      · left; rfl
      · right; rfl
    have hdisj : Disjoint (oneSet r) (starSet r) := by
      rw [disjoint_left]
      intro j hj1 hjs
      have h1 : r j = .one := mem_oneSet.mp hj1
      have hs : r j = .star := mem_starSet.mp hjs
      rw [h1] at hs; cases hs
    have hc := card_union_of_disjoint hdisj
    rw [← hpart, card_univ, Fintype.card_fin, ← rWeight_eq_card, ← starCount_eq_card] at hc
    exact hc.symm
  -- Upper bound `c(p, r) ≤ 2 ^ (-starCount r) * sin φ ^ j * (1 + sin φ) ^ (n - j)`.
  have hc_ub : restrictedContrib n φ p r ≤
      Real.sin φ ^ rWeight r * (1 + Real.sin φ) ^ starCount r / (2 : ℝ) ^ starCount r := by
    rw [restrictedContrib_eq_expect, expect_eq_sum_div_card, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, ← starCount_eq_card, Nat.cast_pow, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      (∑ y : starSet r → Bool, ‖contrib n φ p (applyRestriction r y)‖)
          ≤ ∑ y : starSet r → Bool, Real.sin φ ^ rWeight r * Real.sin φ ^ weight y := by
            refine sum_le_sum fun y _ ↦ ?_
            have hb := norm_contrib_le_max_pow_weight (by linarith [Real.pi_pos]) hφ2 hp
              (applyRestriction r y)
            rwa [hmax, weight_applyRestriction, pow_add] at hb
      _ = Real.sin φ ^ rWeight r * (1 + Real.sin φ) ^ starCount r := by
            rw [← mul_sum, sum_pow_weight, Fintype.card_coe, ← starCount_eq_card]
  -- Lower bound `vPhi n φ ≥ (1 + sin φ) ^ n / 2 ^ (n + 1)`.
  have hv_lb : (1 + Real.sin φ) ^ n / (2 : ℝ) ^ (n + 1) ≤ vPhi n φ := by
    rw [vPhi_eq_div]
    have hnn : 0 ≤ (1 - Real.sin φ) ^ n := pow_nonneg (by linarith [Real.sin_le_one φ]) n
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine hc_ub.trans_lt (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left hv_lb (by positivity)))
  -- Show `σ^j (1+σ)^k / 2^k < 2^j ((σ-γ)/1000) * (1+σ)^(j+k) / 2^(j+k+1)`.
  have hsin_pos : 0 < Real.sin φ := lt_trans (by positivity) hsin_gt
  have h1sin_pos : 0 < (1 + Real.sin φ) ^ rWeight r := pow_pos (by linarith) _
  rw [div_pow] at hsmall
  have hlt_mul := (div_lt_iff₀ h1sin_pos).mp hsmall
  calc
    Real.sin φ ^ rWeight r * (1 + Real.sin φ) ^ starCount r / (2 : ℝ) ^ starCount r
        < ((Real.sin φ - Real.cos φ) / 2000 * (1 + Real.sin φ) ^ rWeight r) *
            (1 + Real.sin φ) ^ starCount r / (2 : ℝ) ^ starCount r := by
          gcongr
    _ = (2 : ℝ) ^ rWeight r * ((Real.sin φ - Real.cos φ) / 1000) *
          ((1 + Real.sin φ) ^ (rWeight r + starCount r) /
            (2 : ℝ) ^ (rWeight r + starCount r + 1)) := by
          rw [pow_add, pow_add, pow_add, pow_one]
          field_simp
          ring
    _ = (2 : ℝ) ^ rWeight r * ((Real.sin φ - Real.cos φ) / 1000) *
          ((1 + Real.sin φ) ^ n / (2 : ℝ) ^ (n + 1)) := by
          rw [hsum_card]

/-- **Lemma 27 (`\label{lemma:done-if-most-open}`, canonical prefix `1^j *^{n-j}`)**
(`corr_may17.tex:1227-1230`): for `φ ∈ (π/4, π/2]`, all large enough `n`, and any `j` with
`n ≤ 2 * j` (`j ≤ n`), `c(p, 1^j *^{n-j}) < 2^j * ((sin φ - cos φ) / 1000) * v_φ`. -/
theorem done_if_most_open {φ : ℝ} (hφ1 : Real.pi / 4 < φ) (hφ2 : φ ≤ Real.pi / 2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, j ≤ n → n ≤ 2 * j →
      ∀ p : BoolPoly n, IsQuadraticPoly n p →
        restrictedContrib n φ p (onesThenStars n j) <
          (2 : ℝ) ^ j * ((Real.sin φ - Real.cos φ) / 1000) * vPhi n φ := by
  obtain ⟨_, hcos_lt_sin, hsin_gt, _, _⟩ := sin_cos_bounds_high hφ1 hφ2
  have hsin_pos : 0 < Real.sin φ := lt_trans (by positivity) hsin_gt
  let q : ℝ := Real.sin φ / (1 + Real.sin φ)
  have hq_nn : 0 ≤ q := div_nonneg hsin_pos.le (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one
    (by linarith : 0 < (Real.sin φ - Real.cos φ) / 2000) hq_lt1
  refine ⟨2 * J, fun n hn j hjn hj2 p hp ↦ ?_⟩
  have hjJ : J ≤ j := by omega
  have hrw : rWeight (onesThenStars n j) = j := by
    rw [rWeight_eq_card, ← card_range j]
    refine card_bij (fun m _ ↦ m.1)
      (fun m hm ↦ mem_range.mpr (by simpa [onesThenStars_apply] using hm))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (mem_range.mp hk).trans_le hjn⟩,
        by simp [onesThenStars_apply, mem_range.mp hk], rfl⟩)
  have hno_zero : zeroSet (onesThenStars n j) = ∅ := by
    ext m; simp only [mem_zeroSet, onesThenStars_apply, notMem_empty, iff_false]; split_ifs <;> simp
  have hsmall : q ^ rWeight (onesThenStars n j) < (Real.sin φ - Real.cos φ) / 2000 := by
    rw [hrw]
    exact (pow_le_pow_of_le_one hq_nn hq_lt1.le hjJ).trans_lt hJ
  simpa [hrw] using done_if_most_open_of_no_zeros hφ1 hφ2 hp (onesThenStars n j) hno_zero hsmall

end Papers.arxiv_2311_09370
