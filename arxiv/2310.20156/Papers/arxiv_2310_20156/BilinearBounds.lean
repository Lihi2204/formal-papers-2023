module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Strongly Convex-Strongly Concave Saddle-Point Problems", arXiv:2310.20156 (v1),
   https://arxiv.org/abs/2310.20156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2310_20156.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations

/-!
# General Convex-Concave Ergodic Bounds and Alternative Bilinear Lower Bounds

Formalizes the general extended-real and real-valued convex–concave ergodic saddle-point gap
inequalities and the full family of twenty-one alternative Cauchy–Schwarz / Young bilinear lower
bounds (seven for each of the three cross terms) used to produce alternative parameter regimes for
the alternating proximity mapping method (APMM).

## Main declarations

- `Papers.arxiv_2310_20156.ergodic_ereal_convexConcave_sub_le`,
  `Papers.arxiv_2310_20156.ergodic_convexConcave_sub_le`: general extended-real and real-valued
  convex–concave weighted ergodic saddle-point gap inequalities.
- `Papers.arxiv_2310_20156.neg_mul_inner_map_ge_norm_mul`,
  `Papers.arxiv_2310_20156.neg_mul_inner_map_ge_norm_sq_left`,
  `Papers.arxiv_2310_20156.neg_mul_inner_map_ge_norm_sq_right`,
  `Papers.arxiv_2310_20156.neg_mul_inner_map_ge_normSq_left`,
  `Papers.arxiv_2310_20156.neg_mul_inner_map_ge_normSq_right`,
  `Papers.arxiv_2310_20156.neg_mul_inner_map_ge_split_normSq_left`,
  `Papers.arxiv_2310_20156.neg_mul_inner_map_ge_split_normSq_right`: the seven lower bounds on
  $-\xi \langle K(x^k - x^{k-1}), y^{k+1} - y^k \rangle$.
- `Papers.arxiv_2310_20156.sub_mul_inner_map_ge_abs_norm`,
  `Papers.arxiv_2310_20156.sub_mul_inner_map_ge_norm_sq_right`,
  `Papers.arxiv_2310_20156.sub_mul_inner_map_ge_norm_sq_left`,
  `Papers.arxiv_2310_20156.sub_mul_inner_map_ge_normSq_right`,
  `Papers.arxiv_2310_20156.sub_mul_inner_map_ge_normSq_left`,
  `Papers.arxiv_2310_20156.sub_mul_inner_map_ge_split_normSq_right`,
  `Papers.arxiv_2310_20156.sub_mul_inner_map_ge_split_normSq_left`: the seven lower bounds on
  $(\xi - \alpha_{k-1}) \langle K(x^k - x^{k-1}), y^{k+1} - y \rangle$.
- `Papers.arxiv_2310_20156.pos_mul_inner_map_ge_norm_mul`,
  `Papers.arxiv_2310_20156.pos_mul_inner_map_ge_norm_sq_left`,
  `Papers.arxiv_2310_20156.pos_mul_inner_map_ge_norm_sq_right`,
  `Papers.arxiv_2310_20156.pos_mul_inner_map_ge_normSq_left`,
  `Papers.arxiv_2310_20156.pos_mul_inner_map_ge_normSq_right`,
  `Papers.arxiv_2310_20156.pos_mul_inner_map_ge_split_normSq_left`,
  `Papers.arxiv_2310_20156.pos_mul_inner_map_ge_split_normSq_right`: the seven lower bounds on
  $\beta_k \langle K(x^{k+1} - x), y^{k+1} - y^k \rangle$.

## Source correspondence

Formalizes two Section 2 items of
`ccspp_proximity_stronglyconvex.tex` (`arXiv:2310.20156v1`):

- `Fact 2.1` (`ccspp_proximity_stronglyconvex.tex:833-861`): `ergodic_ereal_convexConcave_sub_le`
  (general extended-real convex–concave objective) and `ergodic_convexConcave_sub_le`
  (real-valued specialization), complementing the structured `saddleFun` version
  `ergodic_saddleFun_sub_le` in `Preliminaries.lean`.
- `Remark 2.1` (`ccspp_proximity_stronglyconvex.tex:1587-1674`): all 21 Cauchy–Schwarz / Young
  bilinear lower bounds (7 for each of the three cross terms, yielding the $7^3$ combined lower
  bounds noted in the remark).

## Formalization Notes

- **Extended-real non-indeterminacy guards (`Fact 2.1`,
  `ccspp_proximity_stronglyconvex.tex:833-861`)**: `ergodic_ereal_convexConcave_sub_le` adds
  explicit `EReal` finiteness/non-indeterminacy guards (`hsp_bot`, `hsp_top`, `hyHat_bot`,
  `hxHat_top`) to avoid `(+∞) - (+∞)` and `(-∞) - (-∞)` in `EReal`; the real-valued
  specialization `ergodic_convexConcave_sub_le` requires no such guards.
-/

public section

namespace Papers.arxiv_2310_20156

open scoped InnerProductSpace

section GeneralErgodicSaddlePoint

private lemma ereal_coe_sum_range (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range k, ((f i : ℝ) : EReal) = ((∑ i ∈ Finset.range k, f i : ℝ) : EReal) := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← EReal.coe_add]

private lemma sum_range_ereal_ne_bot : ∀ (n : ℕ) (f : ℕ → EReal),
    (∀ i < n, f i ≠ ⊥) → ∑ i ∈ Finset.range n, f i ≠ ⊥
  | 0, _, _ => by simp
  | n + 1, f, hbot => by
    rw [Finset.sum_range_succ]
    have hs := sum_range_ereal_ne_bot n f fun i hi ↦ hbot i (Nat.lt_succ_of_lt hi)
    have hn := hbot n (Nat.lt_succ_self n)
    induction h1 : ∑ i ∈ Finset.range n, f i <;> induction h2 : f n <;> simp_all

private lemma sum_range_ereal_eq_top : ∀ (n : ℕ) (f : ℕ → EReal),
    (∀ i < n, f i ≠ ⊥) → (∃ i < n, f i = ⊤) → ∑ i ∈ Finset.range n, f i = ⊤
  | 0, _, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | n + 1, f, hbot, ⟨i, hi, hit⟩ => by
    rw [Finset.sum_range_succ]
    have hs := sum_range_ereal_ne_bot n f fun j hj ↦ hbot j (Nat.lt_succ_of_lt hj)
    have hn := hbot n (Nat.lt_succ_self n)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [sum_range_ereal_eq_top n f (fun j hj ↦ hbot j (Nat.lt_succ_of_lt hj)) ⟨i, hlt, hit⟩]
      exact EReal.top_add_of_ne_bot hn
    · rw [hit]
      exact EReal.add_top_of_ne_bot hs

private lemma ereal_sub_ne_bot' {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊤) : u - v ≠ ⊥ := by
  induction u <;> induction v <;> simp_all [← EReal.coe_sub]

private lemma ereal_sub_eq_top' {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊤)
    (huv : u = ⊤ ∨ v = ⊥) : u - v = ⊤ := by
  induction u <;> induction v <;> simp_all

private lemma ereal_neg_ne_bot' {u : EReal} (hu : u ≠ ⊤) : -u ≠ ⊥ := by
  induction u <;> simp_all

private lemma ereal_neg_ne_top' {u : EReal} (hu : u ≠ ⊥) : -u ≠ ⊤ := by
  induction u <;> simp_all

private lemma epigraph_weightedErgodicAvg_le_coe {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} (hφ : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    {z : ℤ → E} {t : ℕ → ℝ} (ht_nonneg : ∀ j, 0 ≤ t j) (ht_zero : 0 < t 0) {k : ℕ}
    (hbot : ∀ j ≤ k, 0 < t j → φ (z (j + 1)) ≠ ⊥)
    (htop : ∀ j ≤ k, 0 < t j → φ (z (j + 1)) ≠ ⊤) :
    φ (weightedErgodicAvg t z k) ≤
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), t j * (φ (z (j + 1))).toReal : ℝ) : EReal) := by
  classical
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), t i
  have hS : 0 < S :=
    Finset.sum_pos' (fun i _ ↦ ht_nonneg i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), ht_zero⟩
  let p : ℕ → E × ℝ := fun j ↦
    if 0 < t j then (z (j + 1), (φ (z (j + 1))).toReal)
    else (z ((0 : ℕ) + 1), (φ (z ((0 : ℕ) + 1))).toReal)
  have hp_mem : ∀ j ∈ Finset.range (k + 1), p j ∈ {q : E × ℝ | φ q.1 ≤ q.2} := fun j hj ↦ by
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [p]
    split_ifs with htj
    · rw [Set.mem_ofPred_eq]
      exact (EReal.coe_toReal (htop j hj' htj) (hbot j hj' htj)).symm.le
    · rw [Set.mem_ofPred_eq]
      exact (EReal.coe_toReal (htop 0 (Nat.zero_le k) ht_zero)
        (hbot 0 (Nat.zero_le k) ht_zero)).symm.le
  have hcm := hφ.centerMass_mem (fun j _ ↦ ht_nonneg j) hS hp_mem
  have hsum_eq : ∑ j ∈ Finset.range (k + 1), t j • p j =
      (∑ j ∈ Finset.range (k + 1), t j • z (j + 1),
        ∑ j ∈ Finset.range (k + 1), t j * (φ (z (j + 1))).toReal) := by
    ext : 1
    · rw [Prod.fst_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change t j • (p j).1 = t j • z (j + 1)
      dsimp only [p]; split_ifs with htj
      · rfl
      · simp [le_antisymm (not_lt.mp htj) (ht_nonneg j)]
    · rw [Prod.snd_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change t j * (p j).2 = t j * (φ (z (j + 1))).toReal
      dsimp only [p]; split_ifs with htj
      · rfl
      · simp [le_antisymm (not_lt.mp htj) (ht_nonneg j)]
  rw [Finset.centerMass, Set.mem_ofPred_eq, hsum_eq] at hcm
  exact hcm

private lemma ereal_weighted_diff_le {k : ℕ} {t : ℕ → ℝ}
    (ht_nonneg : ∀ j, 0 ≤ t j) (ht_sum : 0 < ∑ i ∈ Finset.range (k + 1), t i)
    {L R : EReal} {a b : ℕ → EReal}
    (hguard : L - R = ⊥ ∨
      ((∀ j ≤ k, 0 < t j → a j ≠ ⊥) ∧ (∀ j ≤ k, 0 < t j → b j ≠ ⊤)))
    (hfin : (∀ j ≤ k, 0 < t j → a j ≠ ⊥) → (∀ j ≤ k, 0 < t j → b j ≠ ⊤) →
      (∀ j ≤ k, 0 < t j → a j ≠ ⊤) → (∀ j ≤ k, 0 < t j → b j ≠ ⊥) →
      L ≤ (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
          ∑ j ∈ Finset.range (k + 1), t j * (a j).toReal : ℝ) : EReal) ∧
      -R ≤ ((-((∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
          ∑ j ∈ Finset.range (k + 1), t j * (b j).toReal) : ℝ) : EReal)) :
    L - R ≤ (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
      ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) * (a j - b j) := by
  classical
  rcases hguard with hbot | ⟨ha_bot, hb_top⟩
  · rw [hbot]; exact bot_le
  by_cases hinf : ∃ j ≤ k, 0 < t j ∧ (a j = ⊤ ∨ b j = ⊥)
  · obtain ⟨j₀, hj₀, htj₀, hij₀⟩ := hinf
    have hterm_ne_bot : ∀ j < k + 1, ((t j : ℝ) : EReal) * (a j - b j) ≠ ⊥ := fun j hj ↦ by
      have hj' := Nat.lt_succ_iff.mp hj
      by_cases htj : 0 < t j
      · exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _),
          .inr (ereal_sub_ne_bot' (ha_bot j hj' htj) (hb_top j hj' htj)),
          .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (ht_nonneg j))⟩
      · rw [le_antisymm (not_lt.mp htj) (ht_nonneg j), EReal.coe_zero, zero_mul]
        exact EReal.coe_ne_bot 0
    have hj₀_top : ((t j₀ : ℝ) : EReal) * (a j₀ - b j₀) = ⊤ := by
      rw [ereal_sub_eq_top' (ha_bot j₀ hj₀ htj₀) (hb_top j₀ hj₀ htj₀) hij₀,
        EReal.coe_mul_top_of_pos htj₀]
    rw [sum_range_ereal_eq_top (k + 1) _ hterm_ne_bot ⟨j₀, Nat.lt_succ_of_le hj₀, hj₀_top⟩,
      EReal.coe_mul_top_of_pos (inv_pos.mpr ht_sum)]
    exact le_top
  · have ha_top : ∀ j ≤ k, 0 < t j → a j ≠ ⊤ := fun j hj htj htop ↦
      hinf ⟨j, hj, htj, .inl htop⟩
    have hb_bot : ∀ j ≤ k, 0 < t j → b j ≠ ⊥ := fun j hj htj hbot ↦
      hinf ⟨j, hj, htj, .inr hbot⟩
    obtain ⟨hL, hR⟩ := hfin ha_bot hb_top ha_top hb_bot
    have hterm_eq : ∀ j ∈ Finset.range (k + 1),
        ((t j : ℝ) : EReal) * (a j - b j) =
          ((t j * ((a j).toReal - (b j).toReal) : ℝ) : EReal) := fun j hj ↦ by
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases htj : 0 < t j
      · conv_lhs => rw [← EReal.coe_toReal (ha_top j hj' htj) (ha_bot j hj' htj),
          ← EReal.coe_toReal (hb_top j hj' htj) (hb_bot j hj' htj)]
        rw [← EReal.coe_sub, ← EReal.coe_mul]
      · simp [le_antisymm (not_lt.mp htj) (ht_nonneg j)]
    rw [Finset.sum_congr rfl hterm_eq, ereal_coe_sum_range, ← EReal.coe_mul]
    calc L - R = L + -R := sub_eq_add_neg L R
      _ ≤ (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
            ∑ j ∈ Finset.range (k + 1), t j * (a j).toReal : ℝ) : EReal) +
          ((-((∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
            ∑ j ∈ Finset.range (k + 1), t j * (b j).toReal) : ℝ) : EReal) := add_le_add hL hR
      _ = (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
            ∑ j ∈ Finset.range (k + 1), t j * ((a j).toReal - (b j).toReal) : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
          simp only [mul_sub, Finset.sum_sub_distrib]; ring

/-- General weighted ergodic saddle-point gap inequalities for an extended-real convex–concave
function $F : E_1 \times E_2 \to \mathbb{R} \cup \{-\infty, +\infty\}$ on real vector spaces. -/
theorem ergodic_ereal_convexConcave_sub_le {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {F : E₁ → E₂ → EReal}
    (hconv : ∀ y : E₂, Convex ℝ {p : E₁ × ℝ | F p.1 y ≤ p.2})
    (hconc : ∀ x : E₁, Convex ℝ {p : E₂ × ℝ | -F x p.1 ≤ p.2})
    {xStar : E₁} {yStar : E₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ F xStar yStar)
    (hsp_bot : F xStar yStar ≠ ⊥) (hsp_top : F xStar yStar ≠ ⊤)
    (x : ℤ → E₁) (y : ℤ → E₂) (t : ℕ → ℝ) (ht_nonneg : ∀ j, 0 ≤ t j) (ht_zero : 0 < t 0)
    (k : ℕ)
    (hyHat_bot : F (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) = ⊥ ∨
      ∀ j ≤ k, 0 < t j → F (x (j + 1)) (weightedErgodicAvg t y k) ≠ ⊥)
    (hxHat_top : F (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) = ⊤ ∨
      ∀ j ≤ k, 0 < t j → F (weightedErgodicAvg t x k) (y (j + 1)) ≠ ⊤) :
    (F (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) - F xStar yStar ≤
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
          (F (x (j + 1)) (weightedErgodicAvg t y k) - F xStar (y (j + 1)))) ∧
    (F xStar yStar - F (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) ≤
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
          (F (x (j + 1)) yStar - F (weightedErgodicAvg t x k) (y (j + 1)))) := by
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), t i
  set xHat : E₁ := weightedErgodicAvg t x k
  set yHat : E₂ := weightedErgodicAvg t y k
  have ht_sum : 0 < S :=
    Finset.sum_pos' (fun i _ ↦ ht_nonneg i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), ht_zero⟩
  have hsp_right_ne_top : ∀ v : E₂, F xStar v ≠ ⊤ := fun v htop ↦
    hsp_top (top_le_iff.mp (htop ▸ hsp xStar (Set.mem_univ _) v (Set.mem_univ _)))
  have hsp_left_ne_bot : ∀ u : E₁, F u yStar ≠ ⊥ := fun u hbot ↦
    hsp_bot (le_bot_iff.mp (hbot ▸ hsp u (Set.mem_univ _) yStar (Set.mem_univ _)))
  refine ⟨?_, ?_⟩
  · refine ereal_weighted_diff_le ht_nonneg ht_sum ?_ fun ha_bot hb_top ha_top hb_bot ↦ ?_
    · rcases hyHat_bot with hbot | hnbot
      · left; rw [hbot]; simp
      · exact .inr ⟨hnbot, fun j _ _ ↦ hsp_right_ne_top (y (j + 1))⟩
    · refine ⟨epigraph_weightedErgodicAvg_le_coe (φ := fun u ↦ F u yHat) (hconv yHat)
        ht_nonneg ht_zero ha_bot ha_top, ?_⟩
      have hccv := epigraph_weightedErgodicAvg_le_coe (φ := fun v ↦ -F xStar v)
        (hconc xStar) ht_nonneg ht_zero
        (fun j hj htj ↦ ereal_neg_ne_bot' (hb_top j hj htj))
        (fun j hj htj ↦ ereal_neg_ne_top' (hb_bot j hj htj))
      have hneg_sum : ∑ j ∈ Finset.range (k + 1), t j * (-F xStar (y (j + 1))).toReal =
          -∑ j ∈ Finset.range (k + 1), t j * (F xStar (y (j + 1))).toReal := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have htr : (-F xStar (y (j + 1))).toReal = -(F xStar (y (j + 1))).toReal := by
          induction F xStar (y (j + 1)) <;> simp
        rw [htr]; ring
      rw [hneg_sum, mul_neg] at hccv
      exact (EReal.neg_le_neg_iff.2 (hsp xStar (Set.mem_univ _) yHat (Set.mem_univ _))).trans hccv
  · refine ereal_weighted_diff_le ht_nonneg ht_sum ?_ fun ha_bot hb_top ha_top hb_bot ↦ ?_
    · rcases hxHat_top with htop | hntop
      · left; rw [htop]
        induction h : F xStar yStar with
        | bot => exact absurd h hsp_bot
        | coe _ => simp
        | top => exact absurd h hsp_top
      · exact .inr ⟨fun j _ _ ↦ hsp_left_ne_bot (x (j + 1)), hntop⟩
    · refine ⟨(hsp xHat (Set.mem_univ _) yStar (Set.mem_univ _)).trans
        (epigraph_weightedErgodicAvg_le_coe (φ := fun u ↦ F u yStar) (hconv yStar)
          ht_nonneg ht_zero ha_bot ha_top), ?_⟩
      have hccv := epigraph_weightedErgodicAvg_le_coe (φ := fun v ↦ -F xHat v)
        (hconc xHat) ht_nonneg ht_zero
        (fun j hj htj ↦ ereal_neg_ne_bot' (hb_top j hj htj))
        (fun j hj htj ↦ ereal_neg_ne_top' (hb_bot j hj htj))
      have hneg_sum : ∑ j ∈ Finset.range (k + 1), t j * (-F xHat (y (j + 1))).toReal =
          -∑ j ∈ Finset.range (k + 1), t j * (F xHat (y (j + 1))).toReal := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have htr : (-F xHat (y (j + 1))).toReal = -(F xHat (y (j + 1))).toReal := by
          induction F xHat (y (j + 1)) <;> simp
        rw [htr]; ring
      rwa [hneg_sum, mul_neg] at hccv

/-- General weighted ergodic saddle-point gap inequalities for a real-valued convex–concave
function on real vector spaces. -/
theorem ergodic_convexConcave_sub_le {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {F : E₁ → E₂ → ℝ}
    (hconv : ∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ F x y))
    (hconc : ∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ F x y))
    {xStar : E₁} {yStar : E₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ F xStar yStar)
    (x : ℤ → E₁) (y : ℤ → E₂) (t : ℕ → ℝ) (ht_nonneg : ∀ j, 0 ≤ t j) (ht_zero : 0 < t 0)
    (k : ℕ) :
    F (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) - F xStar yStar ≤
        (∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
          ∑ j ∈ Finset.range (k + 1),
            t j * (F (x (j + 1)) (weightedErgodicAvg t y k) - F xStar (y (j + 1))) ∧
      F xStar yStar - F (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) ≤
        (∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
          ∑ j ∈ Finset.range (k + 1),
            t j * (F (x (j + 1)) yStar - F (weightedErgodicAvg t x k) (y (j + 1))) := by
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), t i
  set w : ℕ → ℝ := fun j ↦ S⁻¹ * t j
  set xHat : E₁ := weightedErgodicAvg t x k
  set yHat : E₂ := weightedErgodicAvg t y k
  have hS : 0 < S :=
    Finset.sum_pos' (fun i _ ↦ ht_nonneg i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), ht_zero⟩
  have hw_nonneg : ∀ j ∈ Finset.range (k + 1), 0 ≤ w j := fun j _ ↦
    mul_nonneg (inv_nonneg.2 hS.le) (ht_nonneg j)
  have hw_sum : ∑ j ∈ Finset.range (k + 1), w j = 1 := by
    dsimp only [w]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
  have hxHat_eq : xHat = ∑ j ∈ Finset.range (k + 1), w j • x (j + 1) := by
    dsimp only [xHat, w]
    rw [weightedErgodicAvg_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  have hyHat_eq : yHat = ∑ j ∈ Finset.range (k + 1), w j • y (j + 1) := by
    dsimp only [yHat, w]
    rw [weightedErgodicAvg_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  have hx_cvx : ∀ y' : E₂, F xHat y' ≤ ∑ j ∈ Finset.range (k + 1), w j * F (x (j + 1)) y' := by
    intro y'
    rw [hxHat_eq]
    simpa only [smul_eq_mul] using (hconv y').map_sum_le hw_nonneg hw_sum
      (fun j _ ↦ Set.mem_univ (x (j + 1)))
  have hy_ccv : ∀ x' : E₁, ∑ j ∈ Finset.range (k + 1), w j * F x' (y (j + 1)) ≤ F x' yHat := by
    intro x'
    rw [hyHat_eq]
    simpa only [smul_eq_mul] using (hconc x').le_map_sum hw_nonneg hw_sum
      (fun j _ ↦ Set.mem_univ (y (j + 1)))
  have hsp1 : F xStar yHat ≤ F xStar yStar :=
    hsp xStar (Set.mem_univ xStar) yHat (Set.mem_univ yHat)
  have hsp2 : F xStar yStar ≤ F xHat yStar :=
    hsp xHat (Set.mem_univ xHat) yStar (Set.mem_univ yStar)
  refine ⟨?_, ?_⟩
  · have hsum_eq :
        (∑ j ∈ Finset.range (k + 1), w j * F (x (j + 1)) yHat) -
          (∑ j ∈ Finset.range (k + 1), w j * F xStar (y (j + 1))) =
        S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * (F (x (j + 1)) yHat - F xStar (y (j + 1))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
    linarith [hx_cvx yHat, hy_ccv xStar, hsp1, hsum_eq]
  · have hsum_eq :
        (∑ j ∈ Finset.range (k + 1), w j * F (x (j + 1)) yStar) -
          (∑ j ∈ Finset.range (k + 1), w j * F xHat (y (j + 1))) =
        S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * (F (x (j + 1)) yStar - F xHat (y (j + 1))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
    linarith [hx_cvx yStar, hy_ccv xHat, hsp2, hsum_eq]

end GeneralErgodicSaddlePoint

section AlternativeBilinearBounds

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma scalar_inner_map_ge_young_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {c a b η : ℝ} (hη : 0 < η) (hcab : |c| * ‖K‖ ≤ a * b) :
    -(1 / 2 : ℝ) * (η * a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * (‖v‖ ^ 2 / η)) ≤ c * ⟪K u, v⟫_ℝ := by
  have hcs : |c * ⟪K u, v⟫_ℝ| ≤ (a * ‖u‖) * (b * ‖v‖) := calc
    |c * ⟪K u, v⟫_ℝ| = |c| * |⟪K u, v⟫_ℝ| := abs_mul c _
    _ ≤ |c| * (‖K u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)
    _ ≤ |c| * (‖K‖ * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg v))
          (abs_nonneg c)
    _ = (|c| * ‖K‖) * (‖u‖ * ‖v‖) := by ring
    _ ≤ (a * b) * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hcab (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    _ = (a * ‖u‖) * (b * ‖v‖) := by ring
  have hyoung : 2 * ((a * ‖u‖) * (b * ‖v‖)) ≤ η * a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * (‖v‖ ^ 2 / η) := by
    have hsq : 0 ≤ (η * (a * ‖u‖) - b * ‖v‖) ^ 2 := sq_nonneg _
    have hrew : η * a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * (‖v‖ ^ 2 / η) =
        (η ^ 2 * (a * ‖u‖) ^ 2 + (b * ‖v‖) ^ 2) / η := by field_simp
    rw [hrew, le_div_iff₀ hη]
    nlinarith
  have hneg : -|c * ⟪K u, v⟫_ℝ| ≤ c * ⟪K u, v⟫_ℝ := neg_abs_le _
  linarith

private lemma scalar_inner_map_ge_young_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {c a b η : ℝ} (hη : 0 < η) (hcab : |c| * ‖K‖ ≤ a * b) :
    -(1 / 2 : ℝ) * (η * b ^ 2 * ‖v‖ ^ 2 + a ^ 2 * (‖u‖ ^ 2 / η)) ≤ c * ⟪K u, v⟫_ℝ := by
  have hcs : |c * ⟪K u, v⟫_ℝ| ≤ (b * ‖v‖) * (a * ‖u‖) := calc
    |c * ⟪K u, v⟫_ℝ| = |c| * |⟪K u, v⟫_ℝ| := abs_mul c _
    _ ≤ |c| * (‖K u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)
    _ ≤ |c| * (‖K‖ * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg v))
          (abs_nonneg c)
    _ = (|c| * ‖K‖) * (‖u‖ * ‖v‖) := by ring
    _ ≤ (a * b) * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hcab (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    _ = (b * ‖v‖) * (a * ‖u‖) := by ring
  have hyoung : 2 * ((b * ‖v‖) * (a * ‖u‖)) ≤ η * b ^ 2 * ‖v‖ ^ 2 + a ^ 2 * (‖u‖ ^ 2 / η) := by
    have hsq : 0 ≤ (η * (b * ‖v‖) - a * ‖u‖) ^ 2 := sq_nonneg _
    have hrew : η * b ^ 2 * ‖v‖ ^ 2 + a ^ 2 * (‖u‖ ^ 2 / η) =
        (η ^ 2 * (b * ‖v‖) ^ 2 + (a * ‖u‖) ^ 2) / η := by field_simp
    rw [hrew, le_div_iff₀ hη]
    nlinarith
  have hneg : -|c * ⟪K u, v⟫_ℝ| ≤ c * ⟪K u, v⟫_ℝ := neg_abs_le _
  linarith

private lemma scalar_inner_map_ge_abs_norm_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {c η : ℝ} (hη : 0 < η) :
    -(|c| * ‖K‖ / 2) * (η * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η) ≤ c * ⟪K u, v⟫_ℝ := by
  have hcs : |c * ⟪K u, v⟫_ℝ| ≤ |c| * ‖K‖ * (‖u‖ * ‖v‖) := calc
    |c * ⟪K u, v⟫_ℝ| = |c| * |⟪K u, v⟫_ℝ| := abs_mul c _
    _ ≤ |c| * (‖K u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)
    _ ≤ |c| * (‖K‖ * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg v))
          (abs_nonneg c)
    _ = |c| * ‖K‖ * (‖u‖ * ‖v‖) := by ring
  have hyoung : 2 * (‖u‖ * ‖v‖) ≤ η * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η := by
    have hsq : 0 ≤ (η * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    have hrew : η * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η = (η ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) / η := by field_simp
    rw [hrew, le_div_iff₀ hη]
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hmul := mul_le_mul_of_nonneg_left hyoung (mul_nonneg (abs_nonneg c) (norm_nonneg K))
  have hneg : -|c * ⟪K u, v⟫_ℝ| ≤ c * ⟪K u, v⟫_ℝ := neg_abs_le _
  linarith

private lemma scalar_inner_map_ge_abs_norm_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {c η : ℝ} (hη : 0 < η) :
    -(‖K‖ / 2) * |c| * (η * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η) ≤ c * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_abs_norm_left K u v (c := c) (inv_pos.mpr hη)
  rw [div_inv_eq_mul] at h
  have hrew : -(|c| * ‖K‖ / 2) * (η⁻¹ * ‖u‖ ^ 2 + ‖v‖ ^ 2 * η) =
      -(‖K‖ / 2) * |c| * (η * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η) := by
    rw [div_eq_mul_inv]; ring
  linarith

private lemma scalar_inner_map_ge_norm_sq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {c η : ℝ} (hη : 0 < η) :
    -(‖K‖ / 2) * (η * c ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η) ≤ c * ⟪K u, v⟫_ℝ := by
  have hcs : |c * ⟪K u, v⟫_ℝ| ≤ ‖K‖ * ((|c| * ‖u‖) * ‖v‖) := calc
    |c * ⟪K u, v⟫_ℝ| = |c| * |⟪K u, v⟫_ℝ| := abs_mul c _
    _ ≤ |c| * (‖K u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)
    _ ≤ |c| * (‖K‖ * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg v))
          (abs_nonneg c)
    _ = ‖K‖ * ((|c| * ‖u‖) * ‖v‖) := by ring
  have hyoung : 2 * ((|c| * ‖u‖) * ‖v‖) ≤ η * c ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η := by
    have hsq : 0 ≤ (η * (|c| * ‖u‖) - ‖v‖) ^ 2 := sq_nonneg _
    have hrew : η * c ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η =
        (η ^ 2 * (|c| * ‖u‖) ^ 2 + ‖v‖ ^ 2) / η := by
      rw [mul_pow, sq_abs]; field_simp
    rw [hrew, le_div_iff₀ hη]
    nlinarith [mul_nonneg (abs_nonneg c) (norm_nonneg u), norm_nonneg v]
  have hmul := mul_le_mul_of_nonneg_left hyoung (norm_nonneg K)
  have hneg : -|c * ⟪K u, v⟫_ℝ| ≤ c * ⟪K u, v⟫_ℝ := neg_abs_le _
  linarith

private lemma scalar_inner_map_ge_norm_sq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {c η : ℝ} (hη : 0 < η) :
    -(‖K‖ / 2) * (η * ‖u‖ ^ 2 + c ^ 2 * (‖v‖ ^ 2 / η)) ≤ c * ⟪K u, v⟫_ℝ := by
  have hcs : |c * ⟪K u, v⟫_ℝ| ≤ ‖K‖ * (‖u‖ * (|c| * ‖v‖)) := calc
    |c * ⟪K u, v⟫_ℝ| = |c| * |⟪K u, v⟫_ℝ| := abs_mul c _
    _ ≤ |c| * (‖K u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)
    _ ≤ |c| * (‖K‖ * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg v))
          (abs_nonneg c)
    _ = ‖K‖ * (‖u‖ * (|c| * ‖v‖)) := by ring
  have hyoung : 2 * (‖u‖ * (|c| * ‖v‖)) ≤ η * ‖u‖ ^ 2 + c ^ 2 * (‖v‖ ^ 2 / η) := by
    have hsq : 0 ≤ (η * ‖u‖ - |c| * ‖v‖) ^ 2 := sq_nonneg _
    have hrew : η * ‖u‖ ^ 2 + c ^ 2 * (‖v‖ ^ 2 / η) =
        (η ^ 2 * ‖u‖ ^ 2 + (|c| * ‖v‖) ^ 2) / η := by
      rw [mul_pow, sq_abs]; field_simp
    rw [hrew, le_div_iff₀ hη]
    nlinarith [norm_nonneg u, mul_nonneg (abs_nonneg c) (norm_nonneg v)]
  have hmul := mul_le_mul_of_nonneg_left hyoung (norm_nonneg K)
  have hneg : -|c * ⟪K u, v⟫_ℝ| ≤ c * ⟪K u, v⟫_ℝ := neg_abs_le _
  linarith

/-! ### Group 1: Seven lower bounds on `-ξ * ⟪K u, v⟫_ℝ` -/

/-- Bilinear lower bound factoring `ξ * ‖K‖ / 2` outside `η₁ * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η₁`. -/
theorem neg_mul_inner_map_ge_norm_mul (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ η₁ : ℝ} (hξ : 0 ≤ ξ) (hη₁ : 0 < η₁) :
    -(ξ * ‖K‖ / 2) * (η₁ * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η₁) ≤ -ξ * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_abs_norm_left K u v (c := -ξ) hη₁
  rwa [abs_neg, abs_of_nonneg hξ] at h

/-- Bilinear lower bound placing `ξ ^ 2` on `‖u‖ ^ 2` with linear operator-norm factor `‖K‖`. -/
theorem neg_mul_inner_map_ge_norm_sq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ η₁ : ℝ} (hη₁ : 0 < η₁) :
    -(‖K‖ / 2) * (η₁ * ξ ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η₁) ≤ -ξ * ⟪K u, v⟫_ℝ := by
  simpa only [neg_sq] using scalar_inner_map_ge_norm_sq_left K u v (c := -ξ) hη₁

/-- Bilinear lower bound placing `ξ ^ 2` on `‖v‖ ^ 2` with linear operator-norm factor `‖K‖`. -/
theorem neg_mul_inner_map_ge_norm_sq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ η₁ : ℝ} (hη₁ : 0 < η₁) :
    -(‖K‖ / 2) * (η₁ * ‖u‖ ^ 2 + ξ ^ 2 * (‖v‖ ^ 2 / η₁)) ≤ -ξ * ⟪K u, v⟫_ℝ := by
  simpa only [neg_sq] using scalar_inner_map_ge_norm_sq_right K u v (c := -ξ) hη₁

/-- Bilinear lower bound placing `‖K‖ ^ 2 * ξ ^ 2` on `‖u‖ ^ 2`. -/
theorem neg_mul_inner_map_ge_normSq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ η₁ : ℝ} (hη₁ : 0 < η₁) :
    -(1 / 2 : ℝ) * (η₁ * ‖K‖ ^ 2 * ξ ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η₁) ≤ -ξ * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_left K u v (c := -ξ) (a := ‖K‖ * |ξ|) (b := 1)
    hη₁ (by rw [abs_neg, mul_one, mul_comm])
  simpa only [mul_pow, sq_abs, one_pow, one_mul, mul_assoc] using h

/-- Bilinear lower bound placing `‖K‖ ^ 2 * ξ ^ 2` on `‖v‖ ^ 2`. -/
theorem neg_mul_inner_map_ge_normSq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ η₁ : ℝ} (hη₁ : 0 < η₁) :
    -(1 / 2 : ℝ) * (η₁ * ‖u‖ ^ 2 + ‖K‖ ^ 2 * ξ ^ 2 * (‖v‖ ^ 2 / η₁)) ≤ -ξ * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_left K u v (c := -ξ) (a := 1) (b := ‖K‖ * |ξ|)
    hη₁ (by rw [abs_neg, one_mul, mul_comm])
  simpa only [mul_pow, sq_abs, one_pow, mul_one] using h

/-- Bilinear lower bound splitting `‖K‖ ^ 2` onto `‖u‖ ^ 2` and `ξ ^ 2` onto `‖v‖ ^ 2`. -/
theorem neg_mul_inner_map_ge_split_normSq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ η₁ : ℝ} (hη₁ : 0 < η₁) :
    -(1 / 2 : ℝ) * (η₁ * ‖K‖ ^ 2 * ‖u‖ ^ 2 + ξ ^ 2 * (‖v‖ ^ 2 / η₁)) ≤ -ξ * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_left K u v (c := -ξ) (a := ‖K‖) (b := |ξ|)
    hη₁ (by rw [abs_neg, mul_comm])
  simpa only [sq_abs] using h

/-- Bilinear lower bound splitting `ξ ^ 2` onto `‖u‖ ^ 2` and `‖K‖ ^ 2` onto `‖v‖ ^ 2`. -/
theorem neg_mul_inner_map_ge_split_normSq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ η₁ : ℝ} (hη₁ : 0 < η₁) :
    -(1 / 2 : ℝ) * (η₁ * ξ ^ 2 * ‖u‖ ^ 2 + ‖K‖ ^ 2 * (‖v‖ ^ 2 / η₁)) ≤ -ξ * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_left K u v (c := -ξ) (a := |ξ|) (b := ‖K‖)
    hη₁ (by rw [abs_neg])
  simpa only [sq_abs] using h

/-! ### Group 2: Seven lower bounds on `(ξ - α) * ⟪K u, v⟫_ℝ` -/

/-- Bilinear lower bound factoring `‖K‖ / 2 * |ξ - α|` outside `η₂ * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η₂`. -/
theorem sub_mul_inner_map_ge_abs_norm (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ α η₂ : ℝ} (hη₂ : 0 < η₂) :
    -(‖K‖ / 2) * |ξ - α| * (η₂ * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η₂) ≤ (ξ - α) * ⟪K u, v⟫_ℝ :=
  scalar_inner_map_ge_abs_norm_right K u v hη₂

/-- Bilinear lower bound placing `(ξ - α) ^ 2` on `‖v‖ ^ 2` with factor `‖K‖`. -/
theorem sub_mul_inner_map_ge_norm_sq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ α η₂ : ℝ} (hη₂ : 0 < η₂) :
    -(‖K‖ / 2) * (η₂ * (ξ - α) ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η₂) ≤ (ξ - α) * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_norm_sq_right K u v (c := ξ - α) (inv_pos.mpr hη₂)
  rw [div_inv_eq_mul] at h
  have hrew : -(‖K‖ / 2) * (η₂⁻¹ * ‖u‖ ^ 2 + (ξ - α) ^ 2 * (‖v‖ ^ 2 * η₂)) =
      -(‖K‖ / 2) * (η₂ * (ξ - α) ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η₂) := by
    rw [div_eq_mul_inv]; ring
  linarith

/-- Bilinear lower bound placing `(ξ - α) ^ 2` on `‖u‖ ^ 2` with factor `‖K‖`. -/
theorem sub_mul_inner_map_ge_norm_sq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ α η₂ : ℝ} (hη₂ : 0 < η₂) :
    -(‖K‖ / 2) * (η₂ * ‖v‖ ^ 2 + (ξ - α) ^ 2 * (‖u‖ ^ 2 / η₂)) ≤ (ξ - α) * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_norm_sq_left K u v (c := ξ - α) (inv_pos.mpr hη₂)
  rw [div_inv_eq_mul] at h
  have hrew : -(‖K‖ / 2) * (η₂⁻¹ * (ξ - α) ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 * η₂) =
      -(‖K‖ / 2) * (η₂ * ‖v‖ ^ 2 + (ξ - α) ^ 2 * (‖u‖ ^ 2 / η₂)) := by
    rw [div_eq_mul_inv]; ring
  linarith

/-- Bilinear lower bound placing `‖K‖ ^ 2 * (ξ - α) ^ 2` on `‖v‖ ^ 2`. -/
theorem sub_mul_inner_map_ge_normSq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ α η₂ : ℝ} (hη₂ : 0 < η₂) :
    -(1 / 2 : ℝ) * (η₂ * ‖K‖ ^ 2 * (ξ - α) ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η₂) ≤
      (ξ - α) * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_right K u v (c := ξ - α) (a := 1) (b := ‖K‖ * |ξ - α|)
    hη₂ (by rw [one_mul, mul_comm])
  simpa only [mul_pow, sq_abs, one_pow, one_mul, mul_assoc] using h

/-- Bilinear lower bound placing `‖K‖ ^ 2 * (ξ - α) ^ 2` on `‖u‖ ^ 2`. -/
theorem sub_mul_inner_map_ge_normSq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ α η₂ : ℝ} (hη₂ : 0 < η₂) :
    -(1 / 2 : ℝ) * (η₂ * ‖v‖ ^ 2 + ‖K‖ ^ 2 * (ξ - α) ^ 2 * (‖u‖ ^ 2 / η₂)) ≤
      (ξ - α) * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_right K u v (c := ξ - α) (a := ‖K‖ * |ξ - α|) (b := 1)
    hη₂ (by rw [mul_one, mul_comm])
  simpa only [mul_pow, sq_abs, one_pow, mul_one] using h

/-- Bilinear lower bound splitting `‖K‖ ^ 2` onto `‖v‖ ^ 2` and `(ξ - α) ^ 2` onto `‖u‖ ^ 2`. -/
theorem sub_mul_inner_map_ge_split_normSq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ α η₂ : ℝ} (hη₂ : 0 < η₂) :
    -(1 / 2 : ℝ) * (η₂ * ‖K‖ ^ 2 * ‖v‖ ^ 2 + (ξ - α) ^ 2 * (‖u‖ ^ 2 / η₂)) ≤
      (ξ - α) * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_right K u v (c := ξ - α) (a := |ξ - α|) (b := ‖K‖)
    hη₂ le_rfl
  simpa only [sq_abs] using h

/-- Bilinear lower bound splitting `(ξ - α) ^ 2` onto `‖v‖ ^ 2` and `‖K‖ ^ 2` onto `‖u‖ ^ 2`. -/
theorem sub_mul_inner_map_ge_split_normSq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {ξ α η₂ : ℝ} (hη₂ : 0 < η₂) :
    -(1 / 2 : ℝ) * (η₂ * (ξ - α) ^ 2 * ‖v‖ ^ 2 + ‖K‖ ^ 2 * (‖u‖ ^ 2 / η₂)) ≤
      (ξ - α) * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_right K u v (c := ξ - α) (a := ‖K‖) (b := |ξ - α|)
    hη₂ (by rw [mul_comm])
  simpa only [sq_abs] using h

/-! ### Group 3: Seven lower bounds on `β * ⟪K u, v⟫_ℝ` -/

/-- Bilinear lower bound factoring `‖K‖ / 2 * β` outside `η₃ * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η₃`. -/
theorem pos_mul_inner_map_ge_norm_mul (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {β η₃ : ℝ} (hβ : 0 ≤ β) (hη₃ : 0 < η₃) :
    -(‖K‖ / 2) * β * (η₃ * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η₃) ≤ β * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_abs_norm_left K u v (c := β) hη₃
  rw [abs_of_nonneg hβ] at h
  linarith

/-- Bilinear lower bound placing `β ^ 2` on `‖u‖ ^ 2` with linear operator-norm factor `‖K‖`. -/
theorem pos_mul_inner_map_ge_norm_sq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {β η₃ : ℝ} (hη₃ : 0 < η₃) :
    -(‖K‖ / 2) * (η₃ * β ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η₃) ≤ β * ⟪K u, v⟫_ℝ :=
  scalar_inner_map_ge_norm_sq_left K u v hη₃

/-- Bilinear lower bound placing `β ^ 2` on `‖v‖ ^ 2` with linear operator-norm factor `‖K‖`. -/
theorem pos_mul_inner_map_ge_norm_sq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {β η₃ : ℝ} (hη₃ : 0 < η₃) :
    -(‖K‖ / 2) * (η₃ * ‖u‖ ^ 2 + β ^ 2 * (‖v‖ ^ 2 / η₃)) ≤ β * ⟪K u, v⟫_ℝ :=
  scalar_inner_map_ge_norm_sq_right K u v hη₃

/-- Bilinear lower bound placing `‖K‖ ^ 2 * β ^ 2` on `‖u‖ ^ 2`. -/
theorem pos_mul_inner_map_ge_normSq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {β η₃ : ℝ} (hη₃ : 0 < η₃) :
    -(1 / 2 : ℝ) * (η₃ * ‖K‖ ^ 2 * β ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η₃) ≤ β * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_left K u v (c := β) (a := ‖K‖ * |β|) (b := 1)
    hη₃ (by rw [mul_one, mul_comm])
  simpa only [mul_pow, sq_abs, one_pow, one_mul, mul_assoc] using h

/-- Bilinear lower bound placing `‖K‖ ^ 2 * β ^ 2` on `‖v‖ ^ 2`. -/
theorem pos_mul_inner_map_ge_normSq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {β η₃ : ℝ} (hη₃ : 0 < η₃) :
    -(1 / 2 : ℝ) * (η₃ * ‖u‖ ^ 2 + ‖K‖ ^ 2 * β ^ 2 * (‖v‖ ^ 2 / η₃)) ≤ β * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_left K u v (c := β) (a := 1) (b := ‖K‖ * |β|)
    hη₃ (by rw [one_mul, mul_comm])
  simpa only [mul_pow, sq_abs, one_pow, mul_one] using h

/-- Bilinear lower bound splitting `‖K‖ ^ 2` onto `‖u‖ ^ 2` and `β ^ 2` onto `‖v‖ ^ 2`. -/
theorem pos_mul_inner_map_ge_split_normSq_left (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {β η₃ : ℝ} (hη₃ : 0 < η₃) :
    -(1 / 2 : ℝ) * (η₃ * ‖K‖ ^ 2 * ‖u‖ ^ 2 + β ^ 2 * (‖v‖ ^ 2 / η₃)) ≤ β * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_left K u v (c := β) (a := ‖K‖) (b := |β|)
    hη₃ (by rw [mul_comm])
  simpa only [sq_abs] using h

/-- Bilinear lower bound splitting `β ^ 2` onto `‖u‖ ^ 2` and `‖K‖ ^ 2` onto `‖v‖ ^ 2`. -/
theorem pos_mul_inner_map_ge_split_normSq_right (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂)
    {β η₃ : ℝ} (hη₃ : 0 < η₃) :
    -(1 / 2 : ℝ) * (η₃ * β ^ 2 * ‖u‖ ^ 2 + ‖K‖ ^ 2 * (‖v‖ ^ 2 / η₃)) ≤ β * ⟪K u, v⟫_ℝ := by
  have h := scalar_inner_map_ge_young_left K u v (c := β) (a := |β|) (b := ‖K‖)
    hη₃ le_rfl
  simpa only [sq_abs] using h

end AlternativeBilinearBounds

end Papers.arxiv_2310_20156
