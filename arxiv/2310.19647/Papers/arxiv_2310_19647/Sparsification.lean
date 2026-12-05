module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.EventBind
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2310_19647.SamplingProtocol
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsification of Approximate Correlated Equilibria and Dyadic Quantization

This module formalizes Lemma `lem:sparsification` (Section 4.2 & Appendix B.1, Eq. `eq:sparse1`–
`eq:sparse2`) of Binghui Peng and Aviad Rubinstein, *Fast swap regret minimization and applications
to approximate correlated equilibria* (`arXiv:2310.19647`), together with dyadic `BitString`
quantization and `Cslib.Communication.Protocol` message-sending helpers used in Corollary 3.

## Main definitions

* `Papers.arxiv_2310_19647.twoPlayerGame`, `Papers.arxiv_2310_19647.twoPlayerSimplex`:
  two-player `n × n` normal-form games and joint `PMF (Fin n × Fin n)` distributions viewed as
  `Convexity.StdSimplex ℝ (Fin 2 → Fin n)`.
* `Papers.arxiv_2310_19647.rowSupport`, `Papers.arxiv_2310_19647.colSupport`,
  `Papers.arxiv_2310_19647.sparsifyCE`:
  the utility-oblivious row-sampling sparsification procedure of Eq. `eq:sparse1`.
* `Papers.arxiv_2310_19647.quantizeDecode`, `Papers.arxiv_2310_19647.quantizePMF`:
  dyadic `BitString b` quantization of finite probability distributions with `L¹` error at most
  `2 n / 2^b` and support preservation.

## Main results

* `Papers.arxiv_2310_19647.sparsifyCE_isApproxCE_prob_ge`,
  `Papers.arxiv_2310_19647.sparsifyCE_failure_le_eta`:
  Lemma `lem:sparsification` — utility-oblivious sparsification preserves column support, bounds
  row support by `D`, and preserves `(ε + δ)`-CE with failure probability at most
  `(S * n + 1) * exp (-D * δ^2 / (2 * S^2))`.
* `Papers.arxiv_2310_19647.sparsifyCE_literal_counterexample`:
  sharp lower bound `(1 / 2)^D` on the failure probability of Eq. `eq:sparse1`, witnessing that
  `D = O(S^2 log n / δ^2)` yields polynomial `n^{-O(1)}` rather than superpolynomial
  `1 / n^{ω(1)}` failure probability (`D = O(S^2 (log n)^2 / δ^2)` achieves `1 / n^{ω(1)}`).
-/

public section

namespace Papers.arxiv_2310_19647

open Finset Function Real
open Cslib Cslib.GameTheory Cslib.Communication Cslib.Probability.PMF
open scoped ENNReal

/-! ### Two-Player Games and `StdSimplex` / `PMF` Bridges -/

section TwoPlayerGames

/-- Construct a 2-player `n`-action `NormalFormGame` from Alice's and Bob's payoff matrices. -/
def twoPlayerGame {n : ℕ} (uA uB : Fin n → Fin n → ℝ) : NormalFormGame (Fin 2) (fun _ ↦ Fin n) where
  utility i s := if i = 0 then uA (s 0) (s 1) else uB (s 0) (s 1)

theorem twoPlayerGame_isUnitBounded {n : ℕ} {uA uB : Fin n → Fin n → ℝ}
    (hA : ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1) :
    (twoPlayerGame uA uB).IsUnitBounded := by
  rw [NormalFormGame.isUnitBounded_iff]
  intro p s
  fin_cases p
  · simpa [twoPlayerGame] using hA (s 0) (s 1)
  · simpa [twoPlayerGame] using hB (s 0) (s 1)

/-- Convert a finite probability vector into a `Convexity.StdSimplex`. -/
noncomputable def simplexOfProb {α : Type*} [Fintype α] (p : α → ℝ) (h0 : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) : Convexity.StdSimplex ℝ α where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg a := by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
    exact h0 a
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact h1

theorem simplexOfProb_sum {α : Type*} [Fintype α] (p : α → ℝ) (h0 : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (f : α → ℝ) :
    (simplexOfProb p h0 h1).weights.sum (fun a w ↦ w * f a) = ∑ a, p a * f a := by
  rw [Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  simp only [simplexOfProb, Finsupp.coe_equivFunOnFinite_symm]

/-- Convert a finite `PMF α` into a `Convexity.StdSimplex ℝ α`. -/
noncomputable def simplexOfPMF {α : Type*} [Fintype α] (p : PMF α) :
    Convexity.StdSimplex ℝ α :=
  simplexOfProb (fun a ↦ (p a).toReal) (fun _ ↦ ENNReal.toReal_nonneg) (sum_toReal p)

theorem simplexOfPMF_sum {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    (simplexOfPMF p).weights.sum (fun a w ↦ w * f a) = ∑ a, (p a).toReal * f a :=
  simplexOfProb_sum _ _ _ f

/-- Embed a joint `PMF (Fin n × Fin n)` into `Convexity.StdSimplex ℝ (Fin 2 → Fin n)`. -/
noncomputable def twoPlayerSimplex {n : ℕ} (p : PMF (Fin n × Fin n)) :
    Convexity.StdSimplex ℝ (Fin 2 → Fin n) :=
  simplexOfPMF (p.map fun x ↦ ![x.1, x.2])

/-- Explicit bilinear characterization of `ε`-approximate CE for a two-player `PMF`. -/
theorem isApproxCE_twoPlayerSimplex_iff {n : ℕ} {uA uB : Fin n → Fin n → ℝ}
    {ε : ℝ} {p : PMF (Fin n × Fin n)} :
    (twoPlayerGame uA uB).IsApproxCE ε (twoPlayerSimplex p) ↔
      (∀ φA : Fin n → Fin n,
        ∑ x : Fin n × Fin n, (p x).toReal * (uA (φA x.1) x.2 - uA x.1 x.2) ≤ ε) ∧
      (∀ φB : Fin n → Fin n,
        ∑ x : Fin n × Fin n, (p x).toReal * (uB x.1 (φB x.2) - uB x.1 x.2) ≤ ε) := by
  rw [NormalFormGame.isApproxCE_iff]
  have hmap : ∀ f : (Fin 2 → Fin n) → ℝ,
      (twoPlayerSimplex p).weights.sum (fun s w ↦ w * f s) =
        ∑ x : Fin n × Fin n, (p x).toReal * f ![x.1, x.2] := fun f ↦ by
    rw [twoPlayerSimplex, simplexOfPMF_sum]
    exact sum_map_mul p (fun x ↦ ![x.1, x.2]) f
  constructor
  · intro h
    refine ⟨fun φA ↦ ?_, fun φB ↦ ?_⟩
    · have h0 := h 0 φA
      rw [hmap, hmap] at h0
      have hrew : ∀ x : Fin n × Fin n,
          (twoPlayerGame uA uB).utility 0 (update ![x.1, x.2] 0 (φA (![x.1, x.2] 0))) =
            uA (φA x.1) x.2 := fun x ↦ by
        simp [twoPlayerGame]
      have hrew2 : ∀ x : Fin n × Fin n,
          (twoPlayerGame uA uB).utility 0 ![x.1, x.2] = uA x.1 x.2 := fun x ↦ by
        simp [twoPlayerGame]
      simp only [hrew, hrew2] at h0
      rw [sum_congr rfl fun x _ ↦ mul_sub (p x).toReal _ _, sum_sub_distrib]
      linarith
    · have h1 := h 1 φB
      rw [hmap, hmap] at h1
      have hrew : ∀ x : Fin n × Fin n,
          (twoPlayerGame uA uB).utility 1 (update ![x.1, x.2] 1 (φB (![x.1, x.2] 1))) =
            uB x.1 (φB x.2) := fun x ↦ by
        simp [twoPlayerGame]
      have hrew2 : ∀ x : Fin n × Fin n,
          (twoPlayerGame uA uB).utility 1 ![x.1, x.2] = uB x.1 x.2 := fun x ↦ by
        simp [twoPlayerGame]
      simp only [hrew, hrew2] at h1
      rw [sum_congr rfl fun x _ ↦ mul_sub (p x).toReal _ _, sum_sub_distrib]
      linarith
  · rintro ⟨hA, hB⟩ i φ
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [hmap, hmap]
      have h0 := hA φ
      have hrew : ∀ x : Fin n × Fin n,
          (twoPlayerGame uA uB).utility 0 (update ![x.1, x.2] 0 (φ (![x.1, x.2] 0))) =
            uA (φ x.1) x.2 := fun x ↦ by simp [twoPlayerGame]
      have hrew2 : ∀ x : Fin n × Fin n,
          (twoPlayerGame uA uB).utility 0 ![x.1, x.2] = uA x.1 x.2 := fun x ↦ by
        simp [twoPlayerGame]
      simp only [hrew, hrew2]
      rw [sum_congr rfl fun x _ ↦ mul_sub (p x).toReal _ _, sum_sub_distrib] at h0
      linarith
    · rw [hmap, hmap]
      have h1 := hB φ
      have hrew : ∀ x : Fin n × Fin n,
          (twoPlayerGame uA uB).utility 1 (update ![x.1, x.2] 1 (φ (![x.1, x.2] 1))) =
            uB x.1 (φ x.2) := fun x ↦ by simp [twoPlayerGame]
      have hrew2 : ∀ x : Fin n × Fin n,
          (twoPlayerGame uA uB).utility 1 ![x.1, x.2] = uB x.1 x.2 := fun x ↦ by
        simp [twoPlayerGame]
      simp only [hrew, hrew2]
      rw [sum_congr rfl fun x _ ↦ mul_sub (p x).toReal _ _, sum_sub_distrib] at h1
      linarith

/-- Stability of two-player approximate CE under `L¹` perturbations: if `p` is an `ε`-CE of a
`[0, 1]`-bounded game and `∑ x, |(q x).toReal - (p x).toReal| ≤ α`, then `q` is an `(ε + α)`-CE.
(In fact `|u(φ) - u| ≤ 1` so the perturbation adds at most `α`.) -/
theorem isApproxCE_twoPlayerSimplex_of_l1_le {n : ℕ} {uA uB : Fin n → Fin n → ℝ}
    (hA : ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1)
    {ε α : ℝ} {p q : PMF (Fin n × Fin n)}
    (hp : (twoPlayerGame uA uB).IsApproxCE ε (twoPlayerSimplex p))
    (hl1 : ∑ x : Fin n × Fin n, |(q x).toReal - (p x).toReal| ≤ α) :
    (twoPlayerGame uA uB).IsApproxCE (ε + α) (twoPlayerSimplex q) := by
  rw [isApproxCE_twoPlayerSimplex_iff] at hp ⊢
  refine ⟨fun φA ↦ ?_, fun φB ↦ ?_⟩
  · have hdiff : (∑ x : Fin n × Fin n, (q x).toReal * (uA (φA x.1) x.2 - uA x.1 x.2)) -
        (∑ x : Fin n × Fin n, (p x).toReal * (uA (φA x.1) x.2 - uA x.1 x.2)) ≤ α := by
      rw [← sum_sub_distrib]
      calc ∑ x : Fin n × Fin n,
              ((q x).toReal * (uA (φA x.1) x.2 - uA x.1 x.2) -
                (p x).toReal * (uA (φA x.1) x.2 - uA x.1 x.2))
          = ∑ x : Fin n × Fin n, ((q x).toReal - (p x).toReal) *
              (uA (φA x.1) x.2 - uA x.1 x.2) := sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ x : Fin n × Fin n, |(q x).toReal - (p x).toReal| := by
            refine sum_le_sum fun x _ ↦ ?_
            have hbd : |uA (φA x.1) x.2 - uA x.1 x.2| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [(hA (φA x.1) x.2).1, (hA (φA x.1) x.2).2,
                (hA x.1 x.2).1, (hA x.1 x.2).2]
            calc ((q x).toReal - (p x).toReal) * (uA (φA x.1) x.2 - uA x.1 x.2)
                ≤ |((q x).toReal - (p x).toReal) * (uA (φA x.1) x.2 - uA x.1 x.2)| :=
                  le_abs_self _
              _ = |(q x).toReal - (p x).toReal| * |uA (φA x.1) x.2 - uA x.1 x.2| := abs_mul _ _
              _ ≤ |(q x).toReal - (p x).toReal| * 1 :=
                  mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
              _ = |(q x).toReal - (p x).toReal| := mul_one _
        _ ≤ α := hl1
    linarith [hp.1 φA]
  · have hdiff : (∑ x : Fin n × Fin n, (q x).toReal * (uB x.1 (φB x.2) - uB x.1 x.2)) -
        (∑ x : Fin n × Fin n, (p x).toReal * (uB x.1 (φB x.2) - uB x.1 x.2)) ≤ α := by
      rw [← sum_sub_distrib]
      calc ∑ x : Fin n × Fin n,
              ((q x).toReal * (uB x.1 (φB x.2) - uB x.1 x.2) -
                (p x).toReal * (uB x.1 (φB x.2) - uB x.1 x.2))
          = ∑ x : Fin n × Fin n, ((q x).toReal - (p x).toReal) *
              (uB x.1 (φB x.2) - uB x.1 x.2) := sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ x : Fin n × Fin n, |(q x).toReal - (p x).toReal| := by
            refine sum_le_sum fun x _ ↦ ?_
            have hbd : |uB x.1 (φB x.2) - uB x.1 x.2| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [(hB x.1 (φB x.2)).1, (hB x.1 (φB x.2)).2,
                (hB x.1 x.2).1, (hB x.1 x.2).2]
            calc ((q x).toReal - (p x).toReal) * (uB x.1 (φB x.2) - uB x.1 x.2)
                ≤ |((q x).toReal - (p x).toReal) * (uB x.1 (φB x.2) - uB x.1 x.2)| :=
                  le_abs_self _
              _ = |(q x).toReal - (p x).toReal| * |uB x.1 (φB x.2) - uB x.1 x.2| := abs_mul _ _
              _ ≤ |(q x).toReal - (p x).toReal| * 1 :=
                  mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
              _ = |(q x).toReal - (p x).toReal| := mul_one _
        _ ≤ α := hl1
    linarith [hp.2 φB]

end TwoPlayerGames

/-! ### Lemma `lem:sparsification`: Utility-Oblivious Sparsification of Correlated Equilibria -/

section Sparsification

/-- Row support `{i : Fin n | ∃ j, p (i, j) ≠ 0}` of a joint `PMF`. -/
noncomputable def rowSupport {n : ℕ} (p : PMF (Fin n × Fin n)) : Finset (Fin n) := by
  classical
  exact univ.filter fun i ↦ ∃ j, p (i, j) ≠ 0

/-- Column support `C(p) = {j : Fin n | ∃ i, p (i, j) ≠ 0}` of a joint `PMF`. -/
noncomputable def colSupport {n : ℕ} (p : PMF (Fin n × Fin n)) : Finset (Fin n) := by
  classical
  exact univ.filter fun j ↦ ∃ i, p (i, j) ≠ 0

/-- Row marginal `R_i = ∑_j p_{i, j}` of a joint `PMF`. -/
noncomputable def rowMarginal {n : ℕ} (p : PMF (Fin n × Fin n)) : PMF (Fin n) :=
  p.map Prod.fst

theorem rowMarginal_toReal {n : ℕ} (p : PMF (Fin n × Fin n)) (i : Fin n) :
    (rowMarginal p i).toReal = ∑ j : Fin n, (p (i, j)).toReal := by
  rw [rowMarginal, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
    Fintype.sum_prod_type]
  trans (∑ i' : Fin n, if i = i' then ∑ j : Fin n, (p (i', j)).toReal else 0)
  · refine sum_congr rfl fun i' _ ↦ ?_
    by_cases h : i = i' <;> simp [h]
  · simp

theorem mem_support_rowMarginal_iff {n : ℕ} (p : PMF (Fin n × Fin n)) (i : Fin n) :
    i ∈ (rowMarginal p).support ↔ ∃ j, p (i, j) ≠ 0 := by
  rw [rowMarginal, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨i', j⟩, hne, rfl⟩
    exact ⟨j, hne⟩
  · rintro ⟨j, hne⟩
    exact ⟨(i, j), hne, rfl⟩

theorem colSupport_nonempty {n : ℕ} (p : PMF (Fin n × Fin n)) : (colSupport p).Nonempty := by
  classical
  obtain ⟨⟨i, j⟩, hne⟩ := p.support_nonempty
  exact ⟨j, mem_filter.mpr ⟨mem_univ j, i, hne⟩⟩

theorem one_le_card_colSupport {n : ℕ} (p : PMF (Fin n × Fin n)) : 1 ≤ (colSupport p).card :=
  Finset.one_le_card.mpr (colSupport_nonempty p)

theorem mem_colSupport_iff {n : ℕ} (p : PMF (Fin n × Fin n)) (j : Fin n) :
    j ∈ colSupport p ↔ ∃ i, p (i, j) ≠ 0 := by
  classical
  simp [colSupport]

theorem mem_rowSupport_iff {n : ℕ} (p : PMF (Fin n × Fin n)) (i : Fin n) :
    i ∈ rowSupport p ↔ ∃ j, p (i, j) ≠ 0 := by
  classical
  simp [rowSupport]

/-- Probability weight of the sparsified distribution
`p' = (1 / D) ∑_d (1 / R_{i_d}) e_{i_d} ⊗ r_{i_d}` (Eq. `eq:sparse1`), with safe fallback to `p`
if a row index lies outside `(rowMarginal p).support`. -/
noncomputable def sparsifySampleProb {n D : ℕ} (p : PMF (Fin n × Fin n))
    (rows : Fin D → Fin n) (x : Fin n × Fin n) : ℝ := by
  classical
  exact (∑ d : Fin D,
    if rows d ∈ (rowMarginal p).support then
      if rows d = x.1 then (p x).toReal / (rowMarginal p x.1).toReal else 0
    else (p x).toReal) / D

theorem sparsifySampleProb_nonneg {n D : ℕ} (p : PMF (Fin n × Fin n))
    (rows : Fin D → Fin n) (x : Fin n × Fin n) :
    0 ≤ sparsifySampleProb p rows x := by
  classical
  unfold sparsifySampleProb
  refine div_nonneg (sum_nonneg fun d _ ↦ ?_) (Nat.cast_nonneg D)
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

theorem sum_sparsifySampleProb {n D : ℕ} (p : PMF (Fin n × Fin n)) (hD : 0 < D)
    (rows : Fin D → Fin n) :
    ∑ x : Fin n × Fin n, sparsifySampleProb p rows x = 1 := by
  classical
  unfold sparsifySampleProb
  rw [← sum_div, sum_comm]
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hterm : ∀ d : Fin D,
      (∑ x : Fin n × Fin n,
        if rows d ∈ (rowMarginal p).support then
          if rows d = x.1 then (p x).toReal / (rowMarginal p x.1).toReal else 0
        else (p x).toReal) = 1 := fun d ↦ by
    by_cases hmem : rows d ∈ (rowMarginal p).support
    · simp only [hmem, ↓reduceIte, Fintype.sum_prod_type]
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, if rows d = i then (p (i, j)).toReal / (rowMarginal p i).toReal else 0) =
            if rows d = i then
              (∑ j : Fin n, (p (i, j)).toReal) / (rowMarginal p i).toReal else 0 := fun i ↦ by
        by_cases h : rows d = i <;> simp [h, sum_div]
      simp_rw [hinner]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← rowMarginal_toReal]
      have hpos : (rowMarginal p (rows d)).toReal ≠ 0 := by
        rw [ENNReal.toReal_ne_zero]
        exact ⟨hmem, PMF.apply_ne_top _ _⟩
      exact div_self hpos
    · simp only [hmem, ↓reduceIte, sum_toReal]
  simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self hDne

/-- The sparsified `PMF` produced from sampled rows `rows : Fin D → Fin n` (Eq. `eq:sparse1`). -/
noncomputable def sparsifySamplePMF {n D : ℕ} (p : PMF (Fin n × Fin n)) (hD : 0 < D)
    (rows : Fin D → Fin n) : PMF (Fin n × Fin n) :=
  pmfOfProb (sparsifySampleProb p rows) (sparsifySampleProb_nonneg p rows)
    (sum_sparsifySampleProb p hD rows)

theorem sparsifySamplePMF_toReal_of_support {n D : ℕ} (p : PMF (Fin n × Fin n)) (hD : 0 < D)
    {rows : Fin D → Fin n} (hrows : ∀ d, rows d ∈ (rowMarginal p).support)
    (x : Fin n × Fin n) :
    (sparsifySamplePMF p hD rows x).toReal =
      (∑ d : Fin D, if rows d = x.1 then (p x).toReal / (rowMarginal p x.1).toReal else 0) / D := by
  classical
  rw [sparsifySamplePMF, pmfOfProb_toReal, sparsifySampleProb]
  congr 1
  exact sum_congr rfl fun d _ ↦ by simp [hrows d]

theorem rowSupport_sparsifySamplePMF_subset {n D : ℕ} (p : PMF (Fin n × Fin n)) (hD : 0 < D)
    {rows : Fin D → Fin n} (hrows : ∀ d, rows d ∈ (rowMarginal p).support) :
    rowSupport (sparsifySamplePMF p hD rows) ⊆ univ.image rows := by
  classical
  intro i hi
  rw [mem_rowSupport_iff] at hi
  obtain ⟨j, hne⟩ := hi
  have hpos : (sparsifySamplePMF p hD rows (i, j)).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨hne, PMF.apply_ne_top _ _⟩
  rw [sparsifySamplePMF_toReal_of_support p hD hrows] at hpos
  have hsum_ne : (∑ d : Fin D,
      if rows d = i then (p (i, j)).toReal / (rowMarginal p i).toReal else 0) ≠ 0 := fun hz ↦ by
    rw [hz, zero_div] at hpos
    exact hpos rfl
  obtain ⟨d, _, hd⟩ := exists_ne_zero_of_sum_ne_zero hsum_ne
  have heq : rows d = i := by
    by_contra hneq
    exact hd (by simp [hneq])
  exact mem_image.mpr ⟨d, mem_univ d, heq⟩

theorem card_rowSupport_sparsifySamplePMF_le {n D : ℕ} (p : PMF (Fin n × Fin n)) (hD : 0 < D)
    {rows : Fin D → Fin n} (hrows : ∀ d, rows d ∈ (rowMarginal p).support) :
    (rowSupport (sparsifySamplePMF p hD rows)).card ≤ D := by
  calc (rowSupport (sparsifySamplePMF p hD rows)).card
      ≤ (univ.image rows).card := card_le_card (rowSupport_sparsifySamplePMF_subset p hD hrows)
    _ ≤ (univ : Finset (Fin D)).card := card_image_le
    _ = D := by simp

theorem colSupport_sparsifySamplePMF_subset {n D : ℕ} (p : PMF (Fin n × Fin n)) (hD : 0 < D)
    {rows : Fin D → Fin n} (hrows : ∀ d, rows d ∈ (rowMarginal p).support) :
    colSupport (sparsifySamplePMF p hD rows) ⊆ colSupport p := by
  classical
  intro j hj
  rw [mem_colSupport_iff] at hj ⊢
  obtain ⟨i, hne⟩ := hj
  have hpos : (sparsifySamplePMF p hD rows (i, j)).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨hne, PMF.apply_ne_top _ _⟩
  rw [sparsifySamplePMF_toReal_of_support p hD hrows] at hpos
  refine ⟨i, fun hp0 ↦ hpos ?_⟩
  simp [hp0]

/-- Utility-oblivious sparsification with an arbitrary row-sampling distribution `R'` (used for
both exact `R' = rowMarginal p` in Lemma `lem:sparsification` and dyadically quantized `R'` in
Corollary 3). -/
noncomputable def sparsifyCEWith {n : ℕ} (p : PMF (Fin n × Fin n)) (R' : PMF (Fin n))
    (D : ℕ) (hD : 0 < D) : PMF (PMF (Fin n × Fin n)) :=
  (Cslib.Probability.PMF.pi fun _ : Fin D ↦ R').map (sparsifySamplePMF p hD)

theorem sparsifyCEWith_eq_map {n : ℕ} (p : PMF (Fin n × Fin n)) (R' : PMF (Fin n))
    (D : ℕ) (hD : 0 < D) :
    sparsifyCEWith p R' D hD =
      (Cslib.Probability.PMF.pi fun _ : Fin D ↦ R').map (sparsifySamplePMF p hD) := by
  rfl

/-- **Utility-oblivious sparsification algorithm (`lem:sparsification`, Eq. `eq:sparse1`)**:
samples `D` i.i.d. rows from the row marginal `rowMarginal p` and returns `sparsifySamplePMF`,
never accessing the game's utility matrices `uA`, `uB`. -/
noncomputable def sparsifyCE {n : ℕ} (p : PMF (Fin n × Fin n)) (D : ℕ) (hD : 0 < D) :
    PMF (PMF (Fin n × Fin n)) :=
  sparsifyCEWith p (rowMarginal p) D hD

/-- Generalized concentration guarantee for `sparsifyCEWith`: if `p` is an `ε`-CE of a
`[0, 1]`-bounded 2-player game with column support size `S`, and `R'` has support inside
`(rowMarginal p).support` and `L¹` distance at most `α` from `rowMarginal p`, then `sparsifyCEWith`
outputs an `(ε + δ + S * α)`-CE with row support `≤ D` and column support `⊆ colSupport p`, with
failure probability at most `(S * n + 1) * exp (-D * δ^2 / (2 * S^2))`. -/
theorem sparsifyCEWith_isApproxCE_prob_ge {n D : ℕ} {uA uB : Fin n → Fin n → ℝ}
    (hA : ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1)
    {p : PMF (Fin n × Fin n)} {R' : PMF (Fin n)} (hD : 0 < D)
    {ε δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α)
    (hp : (twoPlayerGame uA uB).IsApproxCE ε (twoPlayerSimplex p))
    (hsupp : R'.support ⊆ (rowMarginal p).support)
    (hl1 : ∑ i : Fin n, |(R' i).toReal - (rowMarginal p i).toReal| ≤ α) :
    (∀ p' ∈ (sparsifyCEWith p R' D hD).support,
      (rowSupport p').card ≤ D ∧ colSupport p' ⊆ colSupport p) ∧
    1 - (((colSupport p).card : ℝ) * (n : ℝ) + 1) *
        exp (-(D : ℝ) * δ ^ 2 / (2 * ((colSupport p).card : ℝ) ^ 2)) ≤
      ((sparsifyCEWith p R' D hD).toOuterMeasure
        {p' | (twoPlayerGame uA uB).IsApproxCE (ε + δ + ((colSupport p).card : ℝ) * α)
          (twoPlayerSimplex p')}).toReal := by
  classical
  have hS1 : 1 ≤ (colSupport p).card := one_le_card_colSupport p
  set S : ℕ := (colSupport p).card
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  refine ⟨?_, ?_⟩
  · intro p' hp'
    simp only [sparsifyCEWith, PMF.mem_support_map_iff, mem_support_pi_iff] at hp'
    obtain ⟨rows, hrows, rfl⟩ := hp'
    have hrows' : ∀ d, rows d ∈ (rowMarginal p).support := fun d ↦ hsupp (hrows d)
    exact ⟨card_rowSupport_sparsifySamplePMF_le p hD hrows',
      colSupport_sparsifySamplePMF_subset p hD hrows'⟩
  · -- Construct optimal row-player swap `φA*` maximizing each row's conditional utility.
    have : Nonempty (Fin n) := by
      obtain ⟨⟨i, _⟩, _⟩ := p.support_nonempty
      exact ⟨i⟩
    have hopt_exists : ∀ i : Fin n, ∃ i' : Fin n, ∀ k : Fin n,
        (∑ j : Fin n, (p (i, j)).toReal / (rowMarginal p i).toReal * (uA k j - uA i j)) ≤
          ∑ j : Fin n, (p (i, j)).toReal / (rowMarginal p i).toReal * (uA i' j - uA i j) := by
      intro i
      obtain ⟨i', _, hi'⟩ := exists_max_image univ
        (fun k : Fin n ↦ ∑ j : Fin n,
          (p (i, j)).toReal / (rowMarginal p i).toReal * (uA k j - uA i j)) univ_nonempty
      exact ⟨i', fun k ↦ hi' k (mem_univ k)⟩
    choose φAStar hφAStar using hopt_exists
    -- Row-player score `scoreA i ∈ [0, 1]` on supported rows.
    let scoreA : Fin n → ℝ := fun i ↦
      ∑ j : Fin n, (p (i, j)).toReal / (rowMarginal p i).toReal * (uA (φAStar i) j - uA i j)
    have hscoreA_mem : ∀ i ∈ R'.support, scoreA i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
      have hiR : i ∈ (rowMarginal p).support := hsupp hi
      have hRpos : 0 < (rowMarginal p i).toReal :=
        ENNReal.toReal_pos hiR (PMF.apply_ne_top _ _)
      refine ⟨?_, ?_⟩
      · have h0 := hφAStar i i
        simp only [sub_self, mul_zero, sum_const_zero] at h0
        exact h0
      · calc scoreA i
            ≤ ∑ j : Fin n, (p (i, j)).toReal / (rowMarginal p i).toReal * 1 := by
              refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
                (div_nonneg ENNReal.toReal_nonneg hRpos.le)
              linarith [(hA (φAStar i) j).2, (hA i j).1]
          _ = (∑ j : Fin n, (p (i, j)).toReal) / (rowMarginal p i).toReal := by
              simp only [mul_one, sum_div]
          _ = 1 := by rw [← rowMarginal_toReal, div_self hRpos.ne']
    -- Column-player shifted scores `scoreB j j' i ∈ [0, 2]`.
    let scoreB : Fin n → Fin n → Fin n → ℝ := fun j j' i ↦
      1 + (p (i, j)).toReal / (rowMarginal p i).toReal * (uB i j' - uB i j)
    have hscoreB_mem : ∀ j j' i, i ∈ R'.support → scoreB j j' i ∈ Set.Icc (0 : ℝ) 2 :=
      fun j j' i hi ↦ by
        have hiR : i ∈ (rowMarginal p).support := hsupp hi
        have hRpos : 0 < (rowMarginal p i).toReal :=
          ENNReal.toReal_pos hiR (PMF.apply_ne_top _ _)
        have hratio_le : (p (i, j)).toReal / (rowMarginal p i).toReal ≤ 1 := by
          rw [div_le_one hRpos, rowMarginal_toReal]
          exact single_le_sum (f := fun j' ↦ (p (i, j')).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ j)
        have hratio_nn : 0 ≤ (p (i, j)).toReal / (rowMarginal p i).toReal :=
          div_nonneg ENNReal.toReal_nonneg hRpos.le
        have hu_lo : -1 ≤ uB i j' - uB i j := by linarith [(hB i j').1, (hB i j).2]
        have hu_hi : uB i j' - uB i j ≤ 1 := by linarith [(hB i j').2, (hB i j).1]
        dsimp only [scoreB]
        constructor <;> nlinarith
    -- Define the `1 + S * n` bad events on `rows : Fin D → Fin n`.
    set q := Cslib.Probability.PMF.pi fun _ : Fin D ↦ R'
    let badA : Set (Fin D → Fin n) :=
      {rows | (∑ _d : Fin D, ∑ i : Fin n, (R' i).toReal * scoreA i) + (D : ℝ) * δ ≤
        ∑ d : Fin D, scoreA (rows d)}
    let badB : (Fin n × Fin n) → Set (Fin D → Fin n) := fun jj ↦
      {rows | (∑ _d : Fin D, ∑ i : Fin n, (R' i).toReal * scoreB jj.1 jj.2 i) +
          (D : ℝ) * (δ / S) ≤ ∑ d : Fin D, scoreB jj.1 jj.2 (rows d)}
    have hbadA_prob : (q.toOuterMeasure badA).toReal ≤
        exp (-(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) := by
      have hhoeff := pi_sum_ge_mean_add_card_mul (fun _ : Fin D ↦ R')
        (fun _ i ↦ scoreA i) (fun _ i hi ↦ hscoreA_mem i hi) hδ.le
      simp only [Fintype.card_fin] at hhoeff
      refine hhoeff.trans (exp_le_exp.mpr ?_)
      have hS1R : (1 : ℝ) ≤ S := by exact_mod_cast hS1
      have h2S : (1 : ℝ) ≤ 2 * (S : ℝ) ^ 2 := by nlinarith
      have hdiv_le : (D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2) ≤ (D : ℝ) * δ ^ 2 :=
        div_le_self (by positivity) h2S
      have hneg : -(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2) =
          -((D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) := by ring
      linarith [show (0 : ℝ) ≤ (D : ℝ) * δ ^ 2 by positivity]
    have hbadB_prob : ∀ jj : Fin n × Fin n,
        (q.toOuterMeasure (badB jj)).toReal ≤
          exp (-(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) := fun jj ↦ by
      have hhoeff := pi_sum_ge_mean_add (fun _ : Fin D ↦ R')
        (fun _ i ↦ scoreB jj.1 jj.2 i) (bound := 2) (ε := (D : ℝ) * (δ / S))
        (by norm_num) (fun _ i hi ↦ hscoreB_mem jj.1 jj.2 i hi) (by positivity)
      simp only [Fintype.card_fin] at hhoeff
      refine hhoeff.trans_eq ?_
      congr 1
      field_simp
    -- Outside `badA ∪ ⋃_{j ∈ colSupport p, j'} badB (j, j')`, `sparsifySamplePMF` is `(ε+δ+Sα)`-CE.
    rw [isApproxCE_twoPlayerSimplex_iff] at hp
    refine one_sub_le_toOuterMeasure_of_compl_le _ _ ?_
    unfold sparsifyCEWith
    rw [PMF.toOuterMeasure_map_apply]
    have hcompl_eq : q.toOuterMeasure
          (sparsifySamplePMF p hD ⁻¹'
            {p' | (twoPlayerGame uA uB).IsApproxCE (ε + δ + (S : ℝ) * α)
              (twoPlayerSimplex p')}ᶜ) =
        q.toOuterMeasure
          ((sparsifySamplePMF p hD ⁻¹'
            {p' | (twoPlayerGame uA uB).IsApproxCE (ε + δ + (S : ℝ) * α)
              (twoPlayerSimplex p')}ᶜ) ∩ q.support) :=
      q.toOuterMeasure_apply_eq_of_inter_support_eq (by rw [Set.inter_assoc, Set.inter_self])
    rw [hcompl_eq]
    let badAll : Set (Fin D → Fin n) :=
      badA ∪ ⋃ jj ∈ (colSupport p ×ˢ (univ : Finset (Fin n))), badB jj
    have hsub : (sparsifySamplePMF p hD ⁻¹'
          {p' | (twoPlayerGame uA uB).IsApproxCE (ε + δ + (S : ℝ) * α)
            (twoPlayerSimplex p')}ᶜ) ∩ q.support ⊆ badAll := by
      rintro rows ⟨hnotCE, hsupp_rows⟩
      by_contra hnotBad
      have hnotA : rows ∉ badA := fun h ↦ hnotBad (Or.inl h)
      have hnotB : ∀ j ∈ colSupport p, ∀ j' : Fin n, rows ∉ badB (j, j') :=
        fun j hj j' h ↦ hnotBad (Or.inr (Set.mem_biUnion (mem_product.mpr ⟨hj, mem_univ j'⟩) h))
      have hrows_R' : ∀ d, rows d ∈ R'.support := (mem_support_pi_iff _ rows).mp hsupp_rows
      have hrows_R : ∀ d, rows d ∈ (rowMarginal p).support := fun d ↦ hsupp (hrows_R' d)
      apply hnotCE
      change (twoPlayerGame uA uB).IsApproxCE (ε + δ + (S : ℝ) * α)
        (twoPlayerSimplex (sparsifySamplePMF p hD rows))
      rw [isApproxCE_twoPlayerSimplex_iff]
      refine ⟨fun φA ↦ ?_, fun φB ↦ ?_⟩
      · -- Row player check.
        have hexpA : ∑ x : Fin n × Fin n,
              (sparsifySamplePMF p hD rows x).toReal * (uA (φA x.1) x.2 - uA x.1 x.2) ≤
            (∑ d : Fin D, scoreA (rows d)) / D := by
          have hrew : ∀ x : Fin n × Fin n,
              (sparsifySamplePMF p hD rows x).toReal * (uA (φA x.1) x.2 - uA x.1 x.2) =
                (∑ d : Fin D,
                  if rows d = x.1 then
                    (p x).toReal / (rowMarginal p x.1).toReal * (uA (φA x.1) x.2 - uA x.1 x.2)
                  else 0) / D := fun x ↦ by
            rw [sparsifySamplePMF_toReal_of_support p hD hrows_R, div_mul_eq_mul_div, sum_mul]
            congr 1
            refine sum_congr rfl fun d _ ↦ ?_
            split_ifs <;> ring
          simp_rw [hrew]
          rw [← sum_div, sum_comm]
          refine div_le_div_of_nonneg_right (sum_le_sum fun d _ ↦ ?_) hDpos.le
          rw [Fintype.sum_prod_type]
          have hinner : ∀ i : Fin n,
              (∑ j : Fin n, if rows d = i then
                  (p (i, j)).toReal / (rowMarginal p i).toReal * (uA (φA i) j - uA i j) else 0) =
                if rows d = i then
                  ∑ j : Fin n,
                    (p (i, j)).toReal / (rowMarginal p i).toReal * (uA (φA i) j - uA i j)
                else 0 := fun i ↦ by by_cases h : rows d = i <;> simp [h]
          simp_rw [hinner]
          simp only [sum_ite_eq, mem_univ, ↓reduceIte]
          exact hφAStar (rows d) (φA (rows d))
        have hltA : ∑ d : Fin D, scoreA (rows d) <
            (∑ _d : Fin D, ∑ i : Fin n, (R' i).toReal * scoreA i) + (D : ℝ) * δ :=
          lt_of_not_ge hnotA
        have hdivA : (∑ d : Fin D, scoreA (rows d)) / D ≤
            (∑ i : Fin n, (R' i).toReal * scoreA i) + δ := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hltA
          rw [div_le_iff₀ hDpos]
          linarith
        -- Compare `E_{R'}[scoreA]` with `E_{R}[scoreA] ≤ ε`.
        have hmeanA : ∑ i : Fin n, (rowMarginal p i).toReal * scoreA i =
            ∑ x : Fin n × Fin n, (p x).toReal * (uA (φAStar x.1) x.2 - uA x.1 x.2) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ ↦ ?_
          dsimp only [scoreA]
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          by_cases hRi : (rowMarginal p i).toReal = 0
          · have hpij : (p (i, j)).toReal = 0 := by
              rw [rowMarginal_toReal] at hRi
              have hle : (p (i, j)).toReal ≤ ∑ j' : Fin n, (p (i, j')).toReal :=
                single_le_sum (f := fun j' ↦ (p (i, j')).toReal)
                  (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ j)
              linarith [ENNReal.toReal_nonneg (a := p (i, j))]
            simp [hRi, hpij]
          · field_simp [hRi]
        have hbiasA : (∑ i : Fin n, (R' i).toReal * scoreA i) -
            (∑ i : Fin n, (rowMarginal p i).toReal * scoreA i) ≤ α := by
          rw [← sum_sub_distrib]
          calc ∑ i : Fin n, ((R' i).toReal * scoreA i - (rowMarginal p i).toReal * scoreA i)
              = ∑ i : Fin n, ((R' i).toReal - (rowMarginal p i).toReal) * scoreA i :=
                sum_congr rfl fun _ _ ↦ by ring
            _ ≤ ∑ i : Fin n, |(R' i).toReal - (rowMarginal p i).toReal| := by
                refine sum_le_sum fun i _ ↦ ?_
                by_cases hRi : i ∈ (rowMarginal p).support
                · have hRpos : 0 < (rowMarginal p i).toReal :=
                    ENNReal.toReal_pos hRi (PMF.apply_ne_top _ _)
                  have hsc_nn : 0 ≤ scoreA i := by
                    have h0 := hφAStar i i
                    simp only [sub_self, mul_zero, sum_const_zero] at h0
                    exact h0
                  have hsc_le : scoreA i ≤ 1 := by
                    calc scoreA i
                        ≤ ∑ j : Fin n, (p (i, j)).toReal / (rowMarginal p i).toReal * 1 := by
                          refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
                            (div_nonneg ENNReal.toReal_nonneg hRpos.le)
                          linarith [(hA (φAStar i) j).2, (hA i j).1]
                      _ = (∑ j : Fin n, (p (i, j)).toReal) / (rowMarginal p i).toReal := by
                          simp only [mul_one, sum_div]
                      _ = 1 := by rw [← rowMarginal_toReal, div_self hRpos.ne']
                  calc ((R' i).toReal - (rowMarginal p i).toReal) * scoreA i
                      ≤ |((R' i).toReal - (rowMarginal p i).toReal) * scoreA i| := le_abs_self _
                    _ = |(R' i).toReal - (rowMarginal p i).toReal| * |scoreA i| := abs_mul _ _
                    _ = |(R' i).toReal - (rowMarginal p i).toReal| * scoreA i := by
                        rw [abs_of_nonneg hsc_nn]
                    _ ≤ |(R' i).toReal - (rowMarginal p i).toReal| * 1 :=
                        mul_le_mul_of_nonneg_left hsc_le (abs_nonneg _)
                    _ = |(R' i).toReal - (rowMarginal p i).toReal| := mul_one _
                · have hR0 : (rowMarginal p i).toReal = 0 := by
                    rw [show rowMarginal p i = 0 from by
                      simpa only [PMF.mem_support_iff, not_not] using hRi, ENNReal.toReal_zero]
                  have hR'0 : (R' i).toReal = 0 := by
                    have hn : i ∉ R'.support := fun h ↦ hRi (hsupp h)
                    rw [show R' i = 0 from by
                      simpa only [PMF.mem_support_iff, not_not] using hn, ENNReal.toReal_zero]
                  simp [hR0, hR'0]
            _ ≤ α := hl1
        have hSα : α ≤ (S : ℝ) * α := by
          have h1 : (1 : ℝ) ≤ S := by exact_mod_cast hS1
          nlinarith
        linarith [hp.1 φAStar]
      · -- Column player check (`eq:sparse2`).
        have hexpB : ∑ x : Fin n × Fin n,
              (sparsifySamplePMF p hD rows x).toReal * (uB x.1 (φB x.2) - uB x.1 x.2) =
            ∑ j ∈ colSupport p,
              ((∑ d : Fin D, scoreB j (φB j) (rows d)) / D - 1) := by
          rw [Fintype.sum_prod_type, sum_comm]
          have hzero : ∀ j ∉ colSupport p,
              ∑ i : Fin n, (sparsifySamplePMF p hD rows (i, j)).toReal *
                (uB i (φB j) - uB i j) = 0 := fun j hj ↦ by
            refine sum_eq_zero fun i _ ↦ ?_
            have hp0 : p (i, j) = 0 := by
              by_contra hne
              exact hj ((mem_colSupport_iff p j).mpr ⟨i, hne⟩)
            rw [sparsifySamplePMF_toReal_of_support p hD hrows_R]
            simp [hp0]
          rw [← sum_subset (subset_univ (colSupport p)) (fun j _ hj ↦ hzero j hj)]
          refine sum_congr rfl fun j _ ↦ ?_
          have hterm : ∑ i : Fin n,
                (sparsifySamplePMF p hD rows (i, j)).toReal * (uB i (φB j) - uB i j) =
              (∑ d : Fin D, (p (rows d, j)).toReal / (rowMarginal p (rows d)).toReal *
                (uB (rows d) (φB j) - uB (rows d) j)) / D := by
            simp_rw [sparsifySamplePMF_toReal_of_support p hD hrows_R, div_mul_eq_mul_div,
              sum_mul, ← sum_div]
            congr 1
            rw [sum_comm]
            refine sum_congr rfl fun d _ ↦ ?_
            have hite : ∀ i : Fin n,
                (if rows d = i then (p (i, j)).toReal / (rowMarginal p i).toReal else 0) *
                  (uB i (φB j) - uB i j) =
                if rows d = i then
                  (p (i, j)).toReal / (rowMarginal p i).toReal * (uB i (φB j) - uB i j) else 0 :=
              fun i ↦ by split_ifs <;> ring
            simp_rw [hite]
            simp
            ring
          rw [hterm]
          dsimp only [scoreB]
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            add_div, div_self hDpos.ne']
          ring
        rw [hexpB]
        have hcol_le : ∀ j ∈ colSupport p,
            (∑ d : Fin D, scoreB j (φB j) (rows d)) / D - 1 ≤
              (∑ i : Fin n, (p (i, j)).toReal * (uB i (φB j) - uB i j)) + δ / S + α := by
          intro j hj
          have hltB : ∑ d : Fin D, scoreB j (φB j) (rows d) <
              (∑ _d : Fin D, ∑ i : Fin n, (R' i).toReal * scoreB j (φB j) i) + (D : ℝ) * (δ / S) :=
            lt_of_not_ge (hnotB j hj (φB j))
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hltB
          have hdivB : (∑ d : Fin D, scoreB j (φB j) (rows d)) / D ≤
              (∑ i : Fin n, (R' i).toReal * scoreB j (φB j) i) + δ / S := by
            rw [div_le_iff₀ hDpos]
            linarith
          have hmeanB_R' : (∑ i : Fin n, (R' i).toReal * scoreB j (φB j) i) - 1 =
              ∑ i : Fin n, (R' i).toReal *
                ((p (i, j)).toReal / (rowMarginal p i).toReal * (uB i (φB j) - uB i j)) := by
            dsimp only [scoreB]
            simp only [mul_add, mul_one, sum_add_distrib, sum_toReal]
            ring
          have hmeanB_R : ∑ i : Fin n, (rowMarginal p i).toReal *
                ((p (i, j)).toReal / (rowMarginal p i).toReal * (uB i (φB j) - uB i j)) =
              ∑ i : Fin n, (p (i, j)).toReal * (uB i (φB j) - uB i j) := by
            refine sum_congr rfl fun i _ ↦ ?_
            by_cases hRi : (rowMarginal p i).toReal = 0
            · have hpij : (p (i, j)).toReal = 0 := by
                rw [rowMarginal_toReal] at hRi
                have hle : (p (i, j)).toReal ≤ ∑ j' : Fin n, (p (i, j')).toReal :=
                  single_le_sum (f := fun j' ↦ (p (i, j')).toReal)
                    (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ j)
                linarith [ENNReal.toReal_nonneg (a := p (i, j))]
              simp [hRi, hpij]
            · field_simp [hRi]
          have hbiasB : (∑ i : Fin n, (R' i).toReal *
                ((p (i, j)).toReal / (rowMarginal p i).toReal * (uB i (φB j) - uB i j))) -
              (∑ i : Fin n, (rowMarginal p i).toReal *
                ((p (i, j)).toReal / (rowMarginal p i).toReal * (uB i (φB j) - uB i j))) ≤ α := by
            rw [← sum_sub_distrib]
            calc ∑ i : Fin n, _
                = ∑ i : Fin n, ((R' i).toReal - (rowMarginal p i).toReal) *
                    ((p (i, j)).toReal / (rowMarginal p i).toReal * (uB i (φB j) - uB i j)) :=
                  sum_congr rfl fun _ _ ↦ by ring
              _ ≤ ∑ i : Fin n, |(R' i).toReal - (rowMarginal p i).toReal| := by
                  refine sum_le_sum fun i _ ↦ ?_
                  by_cases hRi : i ∈ (rowMarginal p).support
                  · have hRpos : 0 < (rowMarginal p i).toReal :=
                      ENNReal.toReal_pos hRi (PMF.apply_ne_top _ _)
                    have hratio : (p (i, j)).toReal / (rowMarginal p i).toReal ≤ 1 := by
                      rw [div_le_one hRpos, rowMarginal_toReal]
                      exact single_le_sum (f := fun j' ↦ (p (i, j')).toReal)
                        (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ j)
                    have habs : |(p (i, j)).toReal / (rowMarginal p i).toReal *
                        (uB i (φB j) - uB i j)| ≤ 1 := by
                      rw [abs_mul, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hRpos.le)]
                      have hu : |uB i (φB j) - uB i j| ≤ 1 := by
                        rw [abs_le]
                        constructor <;> linarith [(hB i (φB j)).1, (hB i (φB j)).2,
                          (hB i j).1, (hB i j).2]
                      nlinarith [abs_nonneg (uB i (φB j) - uB i j)]
                    calc ((R' i).toReal - (rowMarginal p i).toReal) *
                            ((p (i, j)).toReal / (rowMarginal p i).toReal *
                              (uB i (φB j) - uB i j))
                        ≤ |((R' i).toReal - (rowMarginal p i).toReal) *
                            ((p (i, j)).toReal / (rowMarginal p i).toReal *
                              (uB i (φB j) - uB i j))| := le_abs_self _
                      _ = |(R' i).toReal - (rowMarginal p i).toReal| *
                            |(p (i, j)).toReal / (rowMarginal p i).toReal *
                              (uB i (φB j) - uB i j)| := abs_mul _ _
                      _ ≤ |(R' i).toReal - (rowMarginal p i).toReal| * 1 :=
                          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
                      _ = |(R' i).toReal - (rowMarginal p i).toReal| := mul_one _
                  · have hR0 : (rowMarginal p i).toReal = 0 := by
                      rw [show rowMarginal p i = 0 from by
                        simpa only [PMF.mem_support_iff, not_not] using hRi, ENNReal.toReal_zero]
                    have hR'0 : (R' i).toReal = 0 := by
                      have hn : i ∉ R'.support := fun h ↦ hRi (hsupp h)
                      rw [show R' i = 0 from by
                        simpa only [PMF.mem_support_iff, not_not] using hn, ENNReal.toReal_zero]
                    simp [hR0, hR'0]
              _ ≤ α := hl1
          linarith
        calc ∑ j ∈ colSupport p, ((∑ d : Fin D, scoreB j (φB j) (rows d)) / D - 1)
            ≤ ∑ j ∈ colSupport p,
                ((∑ i : Fin n, (p (i, j)).toReal * (uB i (φB j) - uB i j)) + δ / S + α) :=
              sum_le_sum hcol_le
          _ = (∑ j ∈ colSupport p, ∑ i : Fin n, (p (i, j)).toReal * (uB i (φB j) - uB i j)) +
                (S : ℝ) * (δ / S) + (S : ℝ) * α := by
              simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
              rfl
          _ = (∑ x : Fin n × Fin n, (p x).toReal * (uB x.1 (φB x.2) - uB x.1 x.2)) +
                δ + (S : ℝ) * α := by
              rw [mul_div_cancel₀ _ hSpos.ne']
              congr 2
              conv_rhs => rw [Fintype.sum_prod_type, sum_comm]
              refine sum_subset (subset_univ (colSupport p)) fun j _ hj ↦ ?_
              refine sum_eq_zero fun i _ ↦ ?_
              have hp0 : p (i, j) = 0 := by
                by_contra hne
                exact hj ((mem_colSupport_iff p j).mpr ⟨i, hne⟩)
              simp [hp0]
          _ ≤ ε + δ + (S : ℝ) * α := by linarith [hp.2 φB]
    refine (toOuterMeasure_mono_toReal q hsub).trans ?_
    have hunion : (q.toOuterMeasure badAll).toReal ≤
        (q.toOuterMeasure badA).toReal +
          (q.toOuterMeasure (⋃ jj ∈ (colSupport p ×ˢ (univ : Finset (Fin n))), badB jj)).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (toOuterMeasure_ne_top q _) (toOuterMeasure_ne_top q _)
    have hbi := toOuterMeasure_biUnion_toReal_le q (colSupport p ×ˢ (univ : Finset (Fin n))) badB
    have hsumB : ∑ jj ∈ (colSupport p ×ˢ (univ : Finset (Fin n))),
          (q.toOuterMeasure (badB jj)).toReal ≤
        ((S : ℝ) * (n : ℝ)) * exp (-(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) := by
      calc ∑ jj ∈ (colSupport p ×ˢ (univ : Finset (Fin n))), (q.toOuterMeasure (badB jj)).toReal
          ≤ ∑ _jj ∈ (colSupport p ×ˢ (univ : Finset (Fin n))),
              exp (-(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) := sum_le_sum fun jj _ ↦ hbadB_prob jj
        _ = ((colSupport p ×ˢ (univ : Finset (Fin n))).card : ℝ) *
              exp (-(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) := by
            rw [sum_const, nsmul_eq_mul]
        _ = ((S : ℝ) * (n : ℝ)) * exp (-(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) := by
            rw [card_product, card_univ, Fintype.card_fin, Nat.cast_mul]
    linarith

/-- **Lemma `lem:sparsification` (general exact-sampling form)** (`arXiv:2310.19647`, Section 4.2
& Appendix B.1): sampling `D > 0` rows from `rowMarginal p` via `sparsifyCE` (without accessing
`uA, uB`) produces a distribution with row support `≤ D` and column support `⊆ colSupport p` that
is an `(ε + δ)`-CE with probability at least `1 - (S * n + 1) * exp (-D * δ^2 / (2 * S^2))`. -/
theorem sparsifyCE_isApproxCE_prob_ge {n D : ℕ} {uA uB : Fin n → Fin n → ℝ}
    (hA : ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1)
    {p : PMF (Fin n × Fin n)} (hD : 0 < D) {ε δ : ℝ} (hδ : 0 < δ)
    (hp : (twoPlayerGame uA uB).IsApproxCE ε (twoPlayerSimplex p)) :
    (∀ p' ∈ (sparsifyCE p D hD).support,
      (rowSupport p').card ≤ D ∧ colSupport p' ⊆ colSupport p) ∧
    1 - (((colSupport p).card : ℝ) * (n : ℝ) + 1) *
        exp (-(D : ℝ) * δ ^ 2 / (2 * ((colSupport p).card : ℝ) ^ 2)) ≤
      ((sparsifyCE p D hD).toOuterMeasure
        {p' | (twoPlayerGame uA uB).IsApproxCE (ε + δ) (twoPlayerSimplex p')}).toReal := by
  have h := sparsifyCEWith_isApproxCE_prob_ge hA hB hD hδ le_rfl hp subset_rfl
    (by simp)
  simpa only [sparsifyCE, mul_zero, add_zero] using h

/-- **Lemma `lem:sparsification` (parameterized failure probability `η`)**: for any `η ∈ (0, 1)`,
taking `D = max 1 ⌈2 * S^2 * log ((S * n + 1) / η) / δ^2⌉` gives failure probability at most `η`.
Instantiating `η = n^{-c}` yields `D = O_c(S^2 log n / δ^2)`; instantiating `η = n^{-log n}` yields
`1 - 1 / n^{ω(1)}` with `D = O(S^2 (log n)^2 / δ^2)`. -/
theorem sparsifyCE_failure_le_eta {n : ℕ} {uA uB : Fin n → Fin n → ℝ}
    (hA : ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1)
    {p : PMF (Fin n × Fin n)} {ε δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hp : (twoPlayerGame uA uB).IsApproxCE ε (twoPlayerSimplex p)) :
    let S := (colSupport p).card
    let D := max 1 (Nat.ceil (2 * (S : ℝ) ^ 2 * log (((S : ℝ) * n + 1) / η) / δ ^ 2))
    have hD : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    (∀ p' ∈ (sparsifyCE p D hD).support,
      (rowSupport p').card ≤ D ∧ colSupport p' ⊆ colSupport p) ∧
    1 - η ≤ ((sparsifyCE p D hD).toOuterMeasure
      {p' | (twoPlayerGame uA uB).IsApproxCE (ε + δ) (twoPlayerSimplex p')}).toReal := by
  intro S D hD
  obtain ⟨hsupp, hprob⟩ := sparsifyCE_isApproxCE_prob_ge hA hB hD hδ hp
  refine ⟨hsupp, ?_⟩
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (one_le_card_colSupport p)
  have hDge : 2 * (S : ℝ) ^ 2 * log (((S : ℝ) * n + 1) / η) / δ ^ 2 ≤ D :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hexp_ge : log (((S : ℝ) * n + 1) / η) ≤ (D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hDge
      (show (0 : ℝ) ≤ δ ^ 2 / (2 * (S : ℝ) ^ 2) by positivity)
    have hsimp : 2 * (S : ℝ) ^ 2 * log (((S : ℝ) * n + 1) / η) / δ ^ 2 *
        (δ ^ 2 / (2 * (S : ℝ) ^ 2)) = log (((S : ℝ) * n + 1) / η) := by
      field_simp
    have hsimp2 : (D : ℝ) * (δ ^ 2 / (2 * (S : ℝ) ^ 2)) =
        (D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2) := by ring
    linarith
  have hSn_pos : (0 : ℝ) < (S : ℝ) * n + 1 := by positivity
  have htail : ((S : ℝ) * n + 1) * exp (-(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) ≤ η := by
    have hneg : -(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2) ≤ -log (((S : ℝ) * n + 1) / η) := by
      have : -(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2) = -((D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2)) := by
        ring
      linarith
    calc ((S : ℝ) * n + 1) * exp (-(D : ℝ) * δ ^ 2 / (2 * (S : ℝ) ^ 2))
        ≤ ((S : ℝ) * n + 1) * exp (-log (((S : ℝ) * n + 1) / η)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hneg) hSn_pos.le
      _ = ((S : ℝ) * n + 1) * (((S : ℝ) * n + 1) / η)⁻¹ := by
          rw [exp_neg, exp_log (div_pos hSn_pos hη)]
      _ = η := by field_simp [hSn_pos.ne', hη.ne']
  linarith

/-- **Case-1 Counterexample for literal `lem:sparsification` (`main.tex:800, 1280`)**:
For any `n ≥ 2`, `0 < δ < ε ≤ 1 / 2`, and any sample count `D ≥ 1`, there exist `[0, 1]`-bounded
payoffs `uA, uB` and an `ε`-CE `p` with column support size `S = 1` such that `sparsifyCE p D hD`
(Eq. `eq:sparse1`) fails to output an `(ε + δ)`-CE with probability at least `(1 / 2)^D`.
Consequently, `D = O(S^2 log n / δ^2)` yields failure probability `≥ n^{-O(1)}`, not
`1 / n^{ω(1)}`. -/
theorem sparsifyCE_literal_counterexample {n D : ℕ} (hn : 2 ≤ n) (hD : 0 < D)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 2) :
    ∃ (uA uB : Fin n → Fin n → ℝ) (p : PMF (Fin n × Fin n)),
      (∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (colSupport p).card = 1 ∧
      (twoPlayerGame uA uB).IsApproxCE ε (twoPlayerSimplex p) ∧
      ((1 / 2 : ℝ) ^ D) ≤
        ((sparsifyCE p D hD).toOuterMeasure
          {p' | ¬ (twoPlayerGame uA uB).IsApproxCE (ε + δ) (twoPlayerSimplex p')}).toReal := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let uA : Fin n → Fin n → ℝ := fun i j ↦ if i = i0 ∧ j = i0 then 2 * ε else 0
  let uB : Fin n → Fin n → ℝ := fun _ _ ↦ 0
  let pVec : Fin n × Fin n → ℝ := fun x ↦
    if x = (i0, i0) then 1 / 2 else if x = (i1, i0) then 1 / 2 else 0
  have hp0 : ∀ x, 0 ≤ pVec x := fun x ↦ by dsimp only [pVec]; split_ifs <;> norm_num
  have hp1 : ∑ x : Fin n × Fin n, pVec x = 1 := by
    have hpair_ne : (i0, i0) ≠ (i1, i0) := fun h ↦ hne (Prod.mk.inj h).1
    rw [sum_eq_add (i0, i0) (i1, i0) hpair_ne]
    · simp [pVec, hpair_ne.symm]
      norm_num
    · rintro x _ ⟨hx1, hx2⟩
      simp [pVec, hx1, hx2]
    · exact fun h ↦ absurd (mem_univ _) h
    · exact fun h ↦ absurd (mem_univ _) h
  let p : PMF (Fin n × Fin n) := pmfOfProb pVec hp0 hp1
  have huA : ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ by
    dsimp only [uA]; split_ifs <;> constructor <;> linarith
  have huB : ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hcol : colSupport p = {i0} := by
    ext j
    rw [mem_colSupport_iff, mem_singleton]
    constructor
    · rintro ⟨i, hne0⟩
      by_contra hj
      apply hne0
      rw [show p (i, j) = ENNReal.ofReal (pVec (i, j)) from pmfOfProb_apply _ _ _ _]
      have h1 : (i, j) ≠ (i0, i0) := fun h ↦ hj (Prod.mk.inj h).2
      have h2 : (i, j) ≠ (i1, i0) := fun h ↦ hj (Prod.mk.inj h).2
      simp [pVec, h1, h2]
    · rintro rfl
      refine ⟨i0, ?_⟩
      rw [show p (i0, i0) = ENNReal.ofReal (pVec (i0, i0)) from pmfOfProb_apply _ _ _ _]
      simp [pVec]
  have hpCE : (twoPlayerGame uA uB).IsApproxCE ε (twoPlayerSimplex p) := by
    rw [isApproxCE_twoPlayerSimplex_iff]
    refine ⟨fun φA ↦ ?_, fun φB ↦ by simp [uB]; linarith⟩
    have hpair_ne : (i0, i0) ≠ (i1, i0) := fun h ↦ hne (Prod.mk.inj h).1
    rw [sum_eq_add (i0, i0) (i1, i0) hpair_ne]
    · simp only [p, pmfOfProb_toReal, pVec, ↓reduceIte, hpair_ne.symm]
      have h1 : uA (φA i0) i0 - uA i0 i0 ≤ 0 := by
        dsimp only [uA]
        simp only [and_self, ↓reduceIte]
        split_ifs <;> linarith
      have h2 : uA (φA i1) i0 - uA i1 i0 ≤ 2 * ε := by
        dsimp only [uA]
        simp only [hne.symm, false_and, ↓reduceIte, sub_zero]
        split_ifs <;> linarith
      linarith
    · rintro x _ ⟨hx1, hx2⟩
      simp [p, pmfOfProb_toReal, pVec, hx1, hx2]
    · exact fun h ↦ absurd (mem_univ _) h
    · exact fun h ↦ absurd (mem_univ _) h
  refine ⟨uA, uB, p, huA, huB, by rw [hcol, card_singleton], hpCE, ?_⟩
  -- The all-`i1` draw occurs with probability `(1 / 2)^D` and yields swap gain `2 ε > ε + δ`.
  let allOne : Fin D → Fin n := fun _ ↦ i1
  have hRi1 : (rowMarginal p i1).toReal = 1 / 2 := by
    rw [rowMarginal_toReal, sum_eq_single i0]
    · simp [p, pmfOfProb_toReal, pVec, hne.symm]
    · intro j _ hj
      have h1 : (i1, j) ≠ (i0, i0) := fun h ↦ hj (Prod.mk.inj h).2
      have h2 : (i1, j) ≠ (i1, i0) := fun h ↦ hj (Prod.mk.inj h).2
      simp [p, pmfOfProb_toReal, pVec, h1, h2]
    · exact fun h ↦ absurd (mem_univ _) h
  have hi1_supp : i1 ∈ (rowMarginal p).support := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hRi1
    norm_num at hRi1
  have hnotCE : ¬ (twoPlayerGame uA uB).IsApproxCE (ε + δ)
      (twoPlayerSimplex (sparsifySamplePMF p hD allOne)) := by
    rw [isApproxCE_twoPlayerSimplex_iff]
    rintro ⟨hA_ce, _⟩
    have hconst := hA_ce (fun _ ↦ i0)
    have hval : ∑ x : Fin n × Fin n,
          (sparsifySamplePMF p hD allOne x).toReal * (uA i0 x.2 - uA x.1 x.2) = 2 * ε := by
      rw [sum_eq_single (i1, i0)]
      · rw [sparsifySamplePMF_toReal_of_support p hD (fun _ ↦ hi1_supp)]
        have hp_val : (p (i1, i0)).toReal = 1 / 2 := by
          simp [p, pmfOfProb_toReal, pVec, hne.symm]
        have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
        simp only [↓reduceIte, hp_val, hRi1, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0),
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hDne, one_mul,
          uA, and_self, hne.symm, false_and, sub_zero]
      · intro x _ hx
        rw [sparsifySamplePMF_toReal_of_support p hD (fun _ ↦ hi1_supp)]
        by_cases hx1 : x.1 = i1
        · have hx2 : x.2 ≠ i0 := fun h2 ↦ hx (Prod.ext hx1 h2)
          have h1 : x ≠ (i0, i0) := fun h ↦ hx2 (congrArg Prod.snd h)
          have h2 : x ≠ (i1, i0) := hx
          have hp0' : (p x).toReal = 0 := by simp [p, pmfOfProb_toReal, pVec, h1, h2]
          simp [hp0']
        · simp [Ne.symm hx1]
      · exact fun h ↦ absurd (mem_univ _) h
    linarith
  have hmem : allOne ∈ sparsifySamplePMF p hD ⁻¹'
      {p' | ¬ (twoPlayerGame uA uB).IsApproxCE (ε + δ) (twoPlayerSimplex p')} := hnotCE
  unfold sparsifyCE sparsifyCEWith
  rw [PMF.toOuterMeasure_map_apply]
  have hsing : ({allOne} : Set (Fin D → Fin n)) ⊆
      sparsifySamplePMF p hD ⁻¹'
        {p' | ¬ (twoPlayerGame uA uB).IsApproxCE (ε + δ) (twoPlayerSimplex p')} :=
    Set.singleton_subset_iff.mpr hmem
  have hle := toOuterMeasure_mono_toReal (Cslib.Probability.PMF.pi fun _ : Fin D ↦ rowMarginal p)
    hsing
  rw [PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.pi_apply,
    ENNReal.toReal_prod] at hle
  simpa only [allOne, hRi1, prod_const, card_univ, Fintype.card_fin] using hle

end Sparsification

/-! ### `BitString` Encoding, Dyadic Quantization, and `Protocol` Helpers -/

section BitStringAndQuantize

/-- Canonical bijection `BitString b ≃ Fin (2 ^ b)` (little-endian bit encoding). -/
def bitStringToFin : ∀ {b : ℕ}, BitString b ≃ Fin (2 ^ b)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by norm_num⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun s ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun x ↦ Fin.ext (by omega) }
  | b + 1 =>
    { toFun := fun s ↦
        ⟨(if s 0 then 2 ^ b else 0) + (bitStringToFin (Fin.tail s)).1, by
          have h := (bitStringToFin (Fin.tail s)).2
          rw [pow_succ']
          split_ifs <;> omega⟩
      invFun := fun x ↦
        Fin.cons (decide (2 ^ b ≤ x.1))
          (bitStringToFin.symm ⟨x.1 % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
      left_inv := fun s ↦ by
        have hlt := (bitStringToFin (Fin.tail s)).2
        have hpos : 0 < 2 ^ b := by positivity
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero]
          rcases Bool.eq_false_or_eq_true (s 0) with h | h <;> simp [h]
        · simp only [Fin.cons_succ]
          have hmod : ((if s 0 then 2 ^ b else 0) + (bitStringToFin (Fin.tail s)).1) % 2 ^ b =
              (bitStringToFin (Fin.tail s)).1 := by
            cases s 0
            · simp [Nat.mod_eq_of_lt hlt]
            · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
          have hfin : (⟨((if s 0 then 2 ^ b else 0) + (bitStringToFin (Fin.tail s)).1) % 2 ^ b,
              Nat.mod_lt _ hpos⟩ : Fin (2 ^ b)) = bitStringToFin (Fin.tail s) := Fin.ext hmod
          rw [hfin, Equiv.symm_apply_apply]
          rfl
      right_inv := fun x ↦ by
        ext
        simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply]
        have hx : x.1 < 2 * 2 ^ b := by simpa [pow_succ'] using x.2
        by_cases hge : 2 ^ b ≤ x.1
        · simp only [decide_eq_true_eq.mpr hge, ↓reduceIte]
          have hsub : x.1 % 2 ^ b = x.1 - 2 ^ b := by
            have := Nat.mod_eq_sub_mod hge
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
        · simp only [decide_eq_false_iff_not.mpr hge, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact Nat.mod_eq_of_lt (by omega) }

/-- Encode `x : Fin k` as a `BitString (Nat.clog 2 k)`. -/
def finToBitString (k : ℕ) (x : Fin k) : BitString (Nat.clog 2 k) :=
  bitStringToFin.symm ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_pow_clog (by decide : 1 < 2) k)⟩

/-- Decode a `BitString (Nat.clog 2 k)` back to `Fin k` (defaulting to `0` if out of range). -/
def bitStringToFinMod (k : ℕ) (hk : 0 < k) (s : BitString (Nat.clog 2 k)) : Fin k :=
  let v := (bitStringToFin s).1
  if hv : v < k then ⟨v, hv⟩ else ⟨0, hk⟩

theorem bitStringToFinMod_finToBitString (k : ℕ) (hk : 0 < k) (x : Fin k) :
    bitStringToFinMod k hk (finToBitString k x) = x := by
  unfold bitStringToFinMod finToBitString
  simp only [Equiv.apply_symm_apply, x.2, ↓reduceDIte]

/-- Alice sends a `Fin k` value using `Nat.clog 2 k` bits. -/
def aliceSendFin {X Y Z : Type*} (k : ℕ) (hk : 0 < k) (msg : X → Fin k)
    (cont : Fin k → Protocol X Y Z) : Protocol X Y Z :=
  Protocol.aliceSend (Nat.clog 2 k) (fun x ↦ finToBitString k (msg x))
    fun s ↦ cont (bitStringToFinMod k hk s)

theorem run_aliceSendFin {X Y Z : Type*} (k : ℕ) (hk : 0 < k) (msg : X → Fin k)
    (cont : Fin k → Protocol X Y Z) (x : X) (y : Y) :
    (aliceSendFin k hk msg cont).run x y = (cont (msg x)).run x y := by
  unfold aliceSendFin
  rw [Protocol.run_aliceSend, bitStringToFinMod_finToBitString]

theorem depth_aliceSendFin_le {X Y Z : Type*} {k d : ℕ} (hk : 0 < k) {msg : X → Fin k}
    {cont : Fin k → Protocol X Y Z} (h : ∀ v, (cont v).depth ≤ d) :
    (aliceSendFin k hk msg cont).depth ≤ Nat.clog 2 k + d :=
  Protocol.depth_aliceSend_le fun _ ↦ h _

/-- Bob sends a `Fin k` value using `Nat.clog 2 k` bits. -/
def bobSendFin {X Y Z : Type*} (k : ℕ) (hk : 0 < k) (msg : Y → Fin k)
    (cont : Fin k → Protocol X Y Z) : Protocol X Y Z :=
  Protocol.bobSend (Nat.clog 2 k) (fun y ↦ finToBitString k (msg y))
    fun s ↦ cont (bitStringToFinMod k hk s)

theorem run_bobSendFin {X Y Z : Type*} (k : ℕ) (hk : 0 < k) (msg : Y → Fin k)
    (cont : Fin k → Protocol X Y Z) (x : X) (y : Y) :
    (bobSendFin k hk msg cont).run x y = (cont (msg y)).run x y := by
  unfold bobSendFin
  rw [Protocol.run_bobSend, bitStringToFinMod_finToBitString]

theorem depth_bobSendFin_le {X Y Z : Type*} {k d : ℕ} (hk : 0 < k) {msg : Y → Fin k}
    {cont : Fin k → Protocol X Y Z} (h : ∀ v, (cont v).depth ≤ d) :
    (bobSendFin k hk msg cont).depth ≤ Nat.clog 2 k + d :=
  Protocol.depth_bobSend_le fun _ ↦ h _

/-- Alice sends a vector `Fin m → Fin k` using `m * Nat.clog 2 k` bits. -/
def aliceSendVec {X Y Z : Type*} : (m : ℕ) → (k : ℕ) → (0 < k) → (X → Fin m → Fin k) →
    ((Fin m → Fin k) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, _, _, cont => cont Fin.elim0
  | m + 1, k, hk, msg, cont =>
      aliceSendFin k hk (fun x ↦ msg x 0) fun head ↦
        aliceSendVec m k hk (fun x j ↦ msg x j.succ) fun tail ↦
          cont (Fin.cons head tail)

theorem run_aliceSendVec {X Y Z : Type*} :
    ∀ (m k : ℕ) (hk : 0 < k) (msg : X → Fin m → Fin k)
      (cont : (Fin m → Fin k) → Protocol X Y Z) (x : X) (y : Y),
      (aliceSendVec m k hk msg cont).run x y = (cont (msg x)).run x y
  | 0, _, _, msg, cont, x, y => by
    simp only [aliceSendVec]
    rw [Subsingleton.elim (msg x) Fin.elim0]
  | m + 1, k, hk, msg, cont, x, y => by
    simp only [aliceSendVec, run_aliceSendFin]
    rw [run_aliceSendVec]
    have heq : Fin.cons (msg x 0) (fun j : Fin m ↦ msg x j.succ) = msg x := by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [heq]

theorem depth_aliceSendVec_le {X Y Z : Type*} :
    ∀ {m k d : ℕ} (hk : 0 < k) {msg : X → Fin m → Fin k}
      {cont : (Fin m → Fin k) → Protocol X Y Z},
      (∀ v, (cont v).depth ≤ d) →
      (aliceSendVec m k hk msg cont).depth ≤ m * Nat.clog 2 k + d
  | 0, _, _, _, _, _, h => by simpa [aliceSendVec] using h _
  | m + 1, k, d, hk, msg, cont, h => by
    simp only [aliceSendVec]
    refine (depth_aliceSendFin_le hk fun head ↦
      depth_aliceSendVec_le hk (cont := fun tail ↦ cont (Fin.cons head tail)) fun tail ↦
        h _).trans ?_
    have : Nat.clog 2 k + (m * Nat.clog 2 k + d) = (m + 1) * Nat.clog 2 k + d := by ring
    omega

/-- Anchor index with strictly positive probability in a finite probability vector. -/
noncomputable def quantizeAnchor {n : ℕ} (p : Fin n → ℝ) (h1 : ∑ i, p i = 1) : Fin n :=
  Classical.choose (show ∃ i, 0 < p i by
    by_contra h
    push Not at h
    have hle : ∑ i, p i ≤ 0 := sum_nonpos fun i _ ↦ h i
    linarith)

theorem quantizeAnchor_pos {n : ℕ} (p : Fin n → ℝ) (h1 : ∑ i, p i = 1) :
    0 < p (quantizeAnchor p h1) :=
  Classical.choose_spec (show ∃ i, 0 < p i by
    by_contra h
    push Not at h
    have hle : ∑ i, p i ≤ 0 := sum_nonpos fun i _ ↦ h i
    linarith)

/-- Bucket count for index `i : Fin n` when quantizing `p` to `2 ^ b` uniform slots, putting all
rounding remainder onto the strictly positive anchor `quantizeAnchor p h1`. -/
noncomputable def quantizeCount {n : ℕ} (p : Fin n → ℝ) (h1 : ∑ i, p i = 1) (b : ℕ)
    (i : Fin n) : ℕ :=
  Nat.floor ((2 ^ b : ℝ) * p i) +
    if i = quantizeAnchor p h1 then 2 ^ b - ∑ j, Nat.floor ((2 ^ b : ℝ) * p j) else 0

theorem sum_floor_le_two_pow {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (b : ℕ) :
    ∑ j : Fin n, Nat.floor ((2 ^ b : ℝ) * p j) ≤ 2 ^ b := by
  have hreal : ((∑ j : Fin n, Nat.floor ((2 ^ b : ℝ) * p j) : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ j : Fin n, (Nat.floor ((2 ^ b : ℝ) * p j) : ℝ)
        ≤ ∑ j : Fin n, (2 ^ b : ℝ) * p j :=
          sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (by positivity) (h0 j))
      _ = (2 ^ b : ℝ) * ∑ j : Fin n, p j := (mul_sum _ _ _).symm
      _ = ((2 ^ b : ℕ) : ℝ) := by rw [h1, mul_one]; norm_cast
  exact_mod_cast hreal

theorem sum_quantizeCount {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (b : ℕ) :
    ∑ i : Fin n, quantizeCount p h1 b i = 2 ^ b := by
  unfold quantizeCount
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  exact Nat.add_sub_of_le (sum_floor_le_two_pow h0 h1 b)

theorem quantizeCount_pos_imp_pos {n : ℕ} {p : Fin n → ℝ} (h1 : ∑ i, p i = 1) (b : ℕ)
    {i : Fin n} (hc : 0 < quantizeCount p h1 b i) : 0 < p i := by
  unfold quantizeCount at hc
  by_cases hi : i = quantizeAnchor p h1
  · rw [hi]
    exact quantizeAnchor_pos p h1
  · simp only [hi, ↓reduceIte, add_zero] at hc
    have h1le : (1 : ℝ) ≤ (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) := by exact_mod_cast hc
    by_contra hle
    push Not at hle
    have hfl : Nat.floor ((2 ^ b : ℝ) * p i) = 0 :=
      Nat.floor_eq_zero.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
        zero_lt_one)
    rw [hfl, Nat.cast_zero] at h1le
    linarith

/-- Explicit list of `2 ^ b` slots realizing `quantizeCount`. -/
noncomputable def quantizeList {n : ℕ} (p : Fin n → ℝ) (h1 : ∑ i, p i = 1) (b : ℕ) :
    List (Fin n) :=
  (List.finRange n).flatMap fun i ↦ List.replicate (quantizeCount p h1 b i) i

theorem length_quantizeList {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (b : ℕ) :
    (quantizeList p h1 b).length = 2 ^ b := by
  unfold quantizeList
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun i ↦ (List.replicate (quantizeCount p h1 b i) i).length) =
      (List.finRange n).map (quantizeCount p h1 b) := by
    refine List.map_congr_left fun i _ ↦ ?_
    simp
  rw [hmap, ← Fin.sum_univ_def, sum_quantizeCount h0 h1 b]

theorem count_quantizeList {n : ℕ} (p : Fin n → ℝ) (h1 : ∑ i, p i = 1) (b : ℕ) (i : Fin n) :
    (quantizeList p h1 b).count i = quantizeCount p h1 b i := by
  unfold quantizeList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  have hmap : ((List.finRange n).map fun j ↦ (List.replicate (quantizeCount p h1 b j) j).count i) =
      (List.finRange n).map fun j ↦ if j = i then quantizeCount p h1 b j else 0 := by
    refine List.map_congr_left fun j _ ↦ ?_
    rw [List.count_replicate]
    by_cases h : j = i <;> simp [h]
  rw [hmap, ← Fin.sum_univ_def]
  simp

/-- Deterministic decoder `BitString b → Fin n` whose pushforward of the uniform distribution
has probability mass `quantizeCount p h1 b i / 2^b` at each `i : Fin n`. -/
noncomputable def quantizeDecode {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (b : ℕ) (w : BitString b) : Fin n :=
  (quantizeList p h1 b)[(bitStringToFin w).1]'(by
    rw [length_quantizeList h0 h1 b]
    exact (bitStringToFin w).2)

/-- Dyadically quantized `PMF (Fin n)` obtained by decoding a uniform `BitString b`. -/
noncomputable def quantizePMF {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (b : ℕ) : PMF (Fin n) :=
  (uniformOfFintype (BitString b)).map (quantizeDecode p h0 h1 b)

theorem quantizePMF_eq_map {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (b : ℕ) :
    quantizePMF p h0 h1 b = (uniformOfFintype (BitString b)).map (quantizeDecode p h0 h1 b) := by
  rfl

theorem quantizePMF_toReal {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (b : ℕ) (i : Fin n) :
    (quantizePMF p h0 h1 b i).toReal = (quantizeCount p h1 b i : ℝ) / (2 : ℝ) ^ b := by
  classical
  unfold quantizePMF
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun w _ ↦ by split_ifs <;> simp)]
  have hcard : Fintype.card (BitString b) = 2 ^ b := by simp [BitString]
  trans (∑ w : BitString b, if quantizeDecode p h0 h1 b w = i then ((2 : ℝ) ^ b)⁻¹ else 0)
  · refine sum_congr rfl fun w _ ↦ ?_
    by_cases h : quantizeDecode p h0 h1 b w = i
    · simp [h, uniformOfFintype_apply, hcard]
    · simp [h, Ne.symm h]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  congr 1
  -- Count `{w : BitString b | quantizeDecode p h0 h1 b w = i}` via `bitStringToFin`.
  have hcount : (univ.filter fun w : BitString b ↦ quantizeDecode p h0 h1 b w = i).card =
      quantizeCount p h1 b i := by
    rw [← count_quantizeList p h1 b i]
    have hbij : (univ.filter fun w : BitString b ↦ quantizeDecode p h0 h1 b w = i).card =
        (univ.filter fun k : Fin (2 ^ b) ↦
          (quantizeList p h1 b)[k.1]'(by
            rw [length_quantizeList h0 h1 b]; exact k.2) = i).card := by
      refine Finset.card_bij (fun w _ ↦ bitStringToFin w) ?_ ?_ ?_
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact hw
      · intro w₁ _ w₂ _ h
        exact bitStringToFin.injective h
      · intro k hk
        refine ⟨bitStringToFin.symm k, ?_, Equiv.apply_symm_apply _ k⟩
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        simpa [quantizeDecode] using hk
    rw [hbij]
    -- Relate `Fin (2^b)` filter card to `List.count` on `quantizeList`.
    have hlist : ∀ (l : List (Fin n)) (m : ℕ) (hm : l.length = m),
        (univ.filter fun k : Fin m ↦ l[k.1]'(hm.symm ▸ k.2) = i).card = l.count i := by
      intro l m hm
      subst hm
      induction l with
      | nil => simp
      | cons a tl ih =>
        change (univ.filter fun k : Fin (tl.length + 1) ↦ (a :: tl)[k.1] = i).card = _
        rw [List.count_cons, Fin.card_filter_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
        by_cases h : a = i <;> simp [h, beq_iff_eq]
    exact hlist (quantizeList p h1 b) (2 ^ b) (length_quantizeList h0 h1 b)
  exact_mod_cast hcount

theorem quantizePMF_support_subset {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (b : ℕ) {i : Fin n} (hi : i ∈ (quantizePMF p h0 h1 b).support) :
    0 < p i := by
  have hpos : 0 < (quantizePMF p h0 h1 b i).toReal := ENNReal.toReal_pos hi (PMF.apply_ne_top _ _)
  rw [quantizePMF_toReal] at hpos
  have hc : 0 < quantizeCount p h1 b i := by
    by_contra hle
    have hz : quantizeCount p h1 b i = 0 := by omega
    rw [hz, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  exact quantizeCount_pos_imp_pos h1 b hc

/-- `L¹` error bound for dyadic quantization: `∑ i, |(quantizePMF p h0 h1 b i).toReal - p i| ≤
2 * n / 2^b`. -/
theorem quantizePMF_l1_le {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (b : ℕ) :
    ∑ i : Fin n, |(quantizePMF p h0 h1 b i).toReal - p i| ≤ 2 * (n : ℝ) / (2 : ℝ) ^ b := by
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  set i₀ := quantizeAnchor p h1
  have hdiff_ne : ∀ i : Fin n, i ≠ i₀ →
      |(quantizePMF p h0 h1 b i).toReal - p i| =
        p i - (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b := by
    intro i hi
    rw [quantizePMF_toReal, quantizeCount, ite_eq_right hi, add_zero]
    have hle : (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b ≤ p i := by
      rw [div_le_iff₀ h2b_pos, mul_comm]
      exact Nat.floor_le (mul_nonneg (h0 i) h2b_pos.le)
    rw [abs_of_nonpos (by linarith)]
    ring
  have hdiff_eq : (quantizePMF p h0 h1 b i₀).toReal - p i₀ =
      ∑ i ∈ univ.erase i₀, (p i - (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b) := by
    have hsum1 : ∑ i : Fin n, ((quantizePMF p h0 h1 b i).toReal - p i) = 0 := by
      rw [sum_sub_distrib, sum_toReal, h1, sub_self]
    rw [← add_sum_erase _ _ (mem_univ i₀)] at hsum1
    have hrew : ∑ i ∈ univ.erase i₀, ((quantizePMF p h0 h1 b i).toReal - p i) =
        -(∑ i ∈ univ.erase i₀, (p i - (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [quantizePMF_toReal, quantizeCount, ite_eq_right (ne_of_mem_erase hi), add_zero]
      ring
    linarith
  have hnn_term : ∀ i : Fin n, 0 ≤ p i - (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b := by
    intro i
    have hle : (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b ≤ p i := by
      rw [div_le_iff₀ h2b_pos, mul_comm]
      exact Nat.floor_le (mul_nonneg (h0 i) h2b_pos.le)
    linarith
  have hlt_term : ∀ i : Fin n,
      p i - (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ b := by
    intro i
    have hlt := Nat.lt_floor_add_one ((2 ^ b : ℝ) * p i)
    have hdiv : p i < ((Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) + 1) / (2 : ℝ) ^ b := by
      rw [lt_div_iff₀ h2b_pos, mul_comm]
      exact hlt
    rw [add_div] at hdiv
    linarith
  rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hsum_er : ∑ i ∈ univ.erase i₀, |(quantizePMF p h0 h1 b i).toReal - p i| =
      ∑ i ∈ univ.erase i₀, (p i - (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b) :=
    sum_congr rfl fun i hi ↦ hdiff_ne i (ne_of_mem_erase hi)
  rw [hsum_er, hdiff_eq, abs_of_nonneg (sum_nonneg fun i _ ↦ hnn_term i)]
  have hbound : ∑ i ∈ univ.erase i₀,
        (p i - (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b) ≤ (n : ℝ) / (2 : ℝ) ^ b := by
    calc ∑ i ∈ univ.erase i₀, (p i - (Nat.floor ((2 ^ b : ℝ) * p i) : ℝ) / (2 : ℝ) ^ b)
        ≤ ∑ _i ∈ univ.erase i₀, (1 / (2 : ℝ) ^ b) := sum_le_sum fun i _ ↦ hlt_term i
      _ = ((univ.erase i₀).card : ℝ) * (1 / (2 : ℝ) ^ b) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / (2 : ℝ) ^ b) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (univ.erase i₀).card ≤ n :=
            (card_le_card (erase_subset i₀ (univ : Finset (Fin n)))).trans (by simp)
          exact_mod_cast hcard
      _ = (n : ℝ) / (2 : ℝ) ^ b := by ring
  have h2n : 2 * (n : ℝ) / (2 : ℝ) ^ b = (n : ℝ) / (2 : ℝ) ^ b + (n : ℝ) / (2 : ℝ) ^ b := by ring
  linarith


/-- Alice sends a `D × T` matrix of `Fin k` bucket counts using `D * T * Nat.clog 2 k` bits. -/
def aliceSendMatrix {X Y Z : Type*} :
    (D T k : ℕ) → (0 < k) → (X → Fin D → Fin T → Fin k) →
      ((Fin D → Fin T → Fin k) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, _, _, _, cont => cont Fin.elim0
  | D + 1, T, k, hk, msg, cont =>
      aliceSendVec T k hk (fun x ↦ msg x 0) fun row0 ↦
        aliceSendMatrix D T k hk (fun x d ↦ msg x d.succ) fun rest ↦
          cont (Fin.cons row0 rest)

theorem run_aliceSendMatrix {X Y Z : Type*} :
    ∀ (D T k : ℕ) (hk : 0 < k) (msg : X → Fin D → Fin T → Fin k)
      (cont : (Fin D → Fin T → Fin k) → Protocol X Y Z) (x : X) (y : Y),
      (aliceSendMatrix D T k hk msg cont).run x y = (cont (msg x)).run x y
  | 0, _, _, _, msg, cont, x, y => by
    simp only [aliceSendMatrix]
    rw [Subsingleton.elim (msg x) Fin.elim0]
  | D + 1, T, k, hk, msg, cont, x, y => by
    simp only [aliceSendMatrix, run_aliceSendVec]
    rw [run_aliceSendMatrix]
    have heq : Fin.cons (msg x 0) (fun d : Fin D ↦ msg x d.succ) = msg x := by
      ext d
      exact Fin.cases rfl (fun _ ↦ rfl) d
    rw [heq]

theorem depth_aliceSendMatrix_le {X Y Z : Type*} :
    ∀ {D T k d : ℕ} (hk : 0 < k) {msg : X → Fin D → Fin T → Fin k}
      {cont : (Fin D → Fin T → Fin k) → Protocol X Y Z},
      (∀ M, (cont M).depth ≤ d) →
      (aliceSendMatrix D T k hk msg cont).depth ≤ D * (T * Nat.clog 2 k) + d
  | 0, _, _, _, _, _, _, h => by simpa [aliceSendMatrix] using h _
  | D + 1, T, k, d, hk, msg, cont, h => by
    simp only [aliceSendMatrix]
    refine (depth_aliceSendVec_le hk fun row0 ↦
      depth_aliceSendMatrix_le hk (cont := fun rest ↦ cont (Fin.cons row0 rest)) fun rest ↦
        h _).trans ?_
    have : T * Nat.clog 2 k + (D * (T * Nat.clog 2 k) + d) =
        (D + 1) * (T * Nat.clog 2 k) + d := by ring
    omega

end BitStringAndQuantize

end Papers.arxiv_2310_19647
