module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_01547.CounterexampleGrid
public import Papers.arxiv_2309_01547.LevEquivalence

import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Counterexample for Source Erratum 3 (Lev's Equivalence Constant `(5/2)^d`)

Using the signed $4 \times 4$ Dirac $L^1$ bound from `DiracKernelBound.lean` and the perturbed
$M \times M$ grid distribution `counter3Dist` from `CounterexampleGrid.lean`, this module bounds
the $L_1$ discrepancy of every shift `(counter3Dist hM20).shift Z` and proves:
$$\mathrm{levPaperConst}\ 2\ 1 \cdot L_1^*[\mathscr{D}] < L_\infty[\mathscr{D}],$$
i.e., $(5/2)^2 L_1^*[\mathscr{D}] < L_\infty[\mathscr{D}]$ for $Q = 10^5$, $M_{20} = 8{,}500{,}000$
($M = 1.7 \times 10^8$), refuting the literal constant $C_{d,q} = (5/2)^d$ in
`\label{eq:23}`–`\label{eq:24}` (`main.tex` lines 470–482) for $d = 2, q = 1$.

## Main declarations

* `Papers.arxiv_2309_01547.lpDiscrepancy_one_counter3Dist_shift_le`: uniform shifted $L_1$ upper
  bound on `counter3Dist hM20`.
* `Papers.arxiv_2309_01547.erratum3_levPaperConst_counterexample`: refutation of the source
  paper's literal constant `(5/2)^d` at $d = 2, q = 1$ on a nonempty 2D periodic distribution.

## Source correspondence

Tests and refutes the literal constant $C_{d,q}$ on lines 470–482 (`\label{eq:23}`–`\label{eq:24}`)
of M. M. Skriganov, *Discrepancies and their means*, `arXiv:2309.01547v1`.

## Formalization Notes

See `Papers/arxiv_2309_01547/README.md` (`## Formalization Notes`) for full documentation of all
three statement discrepancies.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 1. Grid Discrepancy and Wrap-Around Estimates -/

private lemma abs_sum_fractBoxInd_grid_sub_le (M : ℕ) (hM : 0 < M) (z y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ i : Fin M, fractBoxInd ((i.val : ℝ) / (M : ℝ) + z) y) - (M : ℝ) * y| ≤ 1 := by
  set z' : ℝ := Int.fract z
  have hz'0 : 0 ≤ z' := Int.fract_nonneg z
  have hz'1 : z' < 1 := Int.fract_lt_one z
  have hshift (i : Fin M) :
      fractBoxInd ((i.val : ℝ) / (M : ℝ) + z) y = fractBoxInd ((i.val : ℝ) / (M : ℝ) + z') y := by
    rw [show (i.val : ℝ) / (M : ℝ) + z = ((i.val : ℝ) / (M : ℝ) + z') + (⌊z⌋ : ℤ) by
      simp only [z', Int.fract]; ring, fractBoxInd_add_intCast]
  simp_rw [hshift]
  have hsum_card : ∑ i : Fin M, fractBoxInd ((i.val : ℝ) / (M : ℝ) + z') y =
      ((Finset.univ.filter fun i : Fin M ↦ Int.fract ((i.val : ℝ) / (M : ℝ) + z') < y).card :
        ℝ) := by
    have hite : ∀ i : Fin M, fractBoxInd ((i.val : ℝ) / (M : ℝ) + z') y =
        if Int.fract ((i.val : ℝ) / (M : ℝ) + z') < y then 1 else 0 := fun i ↦
      fractBoxInd_def _ _
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_card]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  by_cases hyz : y ≤ z'
  · set A : ℤ := ⌈(M : ℝ) * (1 - z')⌉
    set B : ℤ := ⌈(M : ℝ) * (1 + y - z')⌉
    have hAB : A ≤ B := Int.ceil_mono (by nlinarith [hy.1])
    have hA0 : 0 ≤ A := Int.ceil_nonneg (by nlinarith)
    have hBM : B ≤ (M : ℤ) := Int.ceil_le.mpr (by norm_cast; nlinarith)
    have hcard : (Finset.univ.filter fun i : Fin M ↦
        Int.fract ((i.val : ℝ) / (M : ℝ) + z') < y).card = (Finset.Ico A B).card := by
      refine Finset.card_bij (fun i _ ↦ (i.val : ℤ)) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext (by exact_mod_cast h)) (fun n hn ↦ ?_)
      · have hfr := (Finset.mem_filter.mp hi).2
        have hi0 : 0 ≤ (i.val : ℝ) / (M : ℝ) := by positivity
        have hi1 : (i.val : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr i.isLt)
        have hge : 1 ≤ (i.val : ℝ) / (M : ℝ) + z' := by
          by_contra hlt
          push Not at hlt
          rw [Int.fract_eq_self.mpr ⟨by linarith, hlt⟩] at hfr
          linarith
        have hlt2 : (i.val : ℝ) / (M : ℝ) + z' < 2 := by linarith
        have hfr_eq : Int.fract ((i.val : ℝ) / (M : ℝ) + z') = (i.val : ℝ) / (M : ℝ) + z' - 1 := by
          have hsub : (i.val : ℝ) / (M : ℝ) + z' =
              ((i.val : ℝ) / (M : ℝ) + z' - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
          calc Int.fract ((i.val : ℝ) / (M : ℝ) + z')
              = Int.fract (((i.val : ℝ) / (M : ℝ) + z' - 1) + ((1 : ℤ) : ℝ)) := by rw [← hsub]
            _ = Int.fract ((i.val : ℝ) / (M : ℝ) + z' - 1) := Int.fract_add_intCast _ 1
            _ = (i.val : ℝ) / (M : ℝ) + z' - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hfr_eq] at hfr
        have hAn : A ≤ (i.val : ℤ) := Int.ceil_le.mpr (by
          rw [Int.cast_natCast]; exact (le_div_iff₀' hM_pos).mp (by linarith))
        have hnB : (i.val : ℤ) < B := Int.lt_ceil.mpr (by
          rw [Int.cast_natCast]; exact (div_lt_iff₀' hM_pos).mp (by linarith))
        exact Finset.mem_Ico.mpr ⟨hAn, hnB⟩
      · rcases Finset.mem_Ico.mp hn with ⟨hAn, hnB⟩
        have hn0 : 0 ≤ n := hA0.trans hAn
        have hnM : n < (M : ℤ) := hnB.trans_le hBM
        refine ⟨⟨n.toNat, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by simp [Int.toNat_of_nonneg hn0]⟩
        have h1 : (M : ℝ) * (1 - z') ≤ (n : ℝ) := Int.ceil_le.mp hAn
        have h2 : (n : ℝ) < (M : ℝ) * (1 + y - z') := Int.lt_ceil.mp hnB
        have h1' : 1 ≤ (n : ℝ) / (M : ℝ) + z' := by
          have := (le_div_iff₀' hM_pos).mpr h1; linarith
        have h2' : (n : ℝ) / (M : ℝ) + z' - 1 < y := by
          have := (div_lt_iff₀' hM_pos).mpr h2; linarith
        have hn_lt : (n : ℝ) / (M : ℝ) + z' < 2 := by linarith [hy.2]
        have hfr_eq : Int.fract (((n.toNat : ℕ) : ℝ) / (M : ℝ) + z') =
            (n : ℝ) / (M : ℝ) + z' - 1 := by
          have hn_eq : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
          have hsub : (n : ℝ) / (M : ℝ) + z' =
              ((n : ℝ) / (M : ℝ) + z' - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
          calc Int.fract (((n.toNat : ℕ) : ℝ) / (M : ℝ) + z')
              = Int.fract ((n : ℝ) / (M : ℝ) + z') := by rw [hn_eq]
            _ = Int.fract (((n : ℝ) / (M : ℝ) + z' - 1) + ((1 : ℤ) : ℝ)) := by rw [← hsub]
            _ = Int.fract ((n : ℝ) / (M : ℝ) + z' - 1) := Int.fract_add_intCast _ 1
            _ = (n : ℝ) / (M : ℝ) + z' - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rwa [hfr_eq]
    rw [hcard, Int.card_Ico]
    have hcast : ((B - A).toNat : ℝ) = (B : ℝ) - (A : ℝ) := by
      have : ((B - A).toNat : ℤ) = B - A := Int.toNat_of_nonneg (sub_nonneg.mpr hAB)
      exact_mod_cast this
    rw [hcast]
    have hA1 := Int.le_ceil ((M : ℝ) * (1 - z'))
    have hA2 := Int.ceil_lt_add_one ((M : ℝ) * (1 - z'))
    have hB1 := Int.le_ceil ((M : ℝ) * (1 + y - z'))
    have hB2 := Int.ceil_lt_add_one ((M : ℝ) * (1 + y - z'))
    rw [abs_le]
    constructor <;> linarith
  · have hzy : z' < y := not_le.mp hyz
    set C : ℤ := ⌈(M : ℝ) * (y - z')⌉
    set A : ℤ := ⌈(M : ℝ) * (1 - z')⌉
    have h0C : 0 ≤ C := Int.ceil_nonneg (by nlinarith)
    have hCA : C ≤ A := Int.ceil_mono (by nlinarith [hy.2])
    have hAM : A ≤ (M : ℤ) := Int.ceil_le.mpr (by norm_cast; nlinarith)
    have hdisj : Disjoint (Finset.Ico 0 C) (Finset.Ico A (M : ℤ)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Ico] at hx1 hx2
        omega
    have hcard : (Finset.univ.filter fun i : Fin M ↦
        Int.fract ((i.val : ℝ) / (M : ℝ) + z') < y).card =
        (Finset.Ico 0 C ∪ Finset.Ico A (M : ℤ)).card := by
      refine Finset.card_bij (fun i _ ↦ (i.val : ℤ)) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext (by exact_mod_cast h)) (fun n hn ↦ ?_)
      · have hfr := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
        by_cases hlt : (i.val : ℝ) / (M : ℝ) + z' < 1
        · left
          rw [Int.fract_eq_self.mpr ⟨by positivity, hlt⟩] at hfr
          exact ⟨Nat.cast_nonneg _, Int.lt_ceil.mpr (by
            rw [Int.cast_natCast]; exact (div_lt_iff₀' hM_pos).mp (by linarith))⟩
        · right
          push Not at hlt
          exact ⟨Int.ceil_le.mpr (by
            rw [Int.cast_natCast]; exact (le_div_iff₀' hM_pos).mp (by linarith)),
            Nat.cast_lt.mpr i.isLt⟩
      · rcases Finset.mem_union.mp hn with h1 | h2
        · rcases Finset.mem_Ico.mp h1 with ⟨hn0, hnC⟩
          have hnM : n < (M : ℤ) := hnC.trans_le (hCA.trans hAM)
          refine ⟨⟨n.toNat, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp [Int.toNat_of_nonneg hn0]⟩
          have h2 : (n : ℝ) < (M : ℝ) * (y - z') := Int.lt_ceil.mp hnC
          have hlt1 : (n : ℝ) / (M : ℝ) + z' < 1 := by
            have := (div_lt_iff₀' hM_pos).mpr h2; linarith [hy.2]
          have hn_eq : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
          rw [hn_eq, Int.fract_eq_self.mpr ⟨by
            have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
            positivity, hlt1⟩]
          have := (div_lt_iff₀' hM_pos).mpr h2; linarith
        · rcases Finset.mem_Ico.mp h2 with ⟨hAn, hnM⟩
          have hn0 : 0 ≤ n := (h0C.trans hCA).trans hAn
          refine ⟨⟨n.toNat, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp [Int.toNat_of_nonneg hn0]⟩
          have h1 : (M : ℝ) * (1 - z') ≤ (n : ℝ) := Int.ceil_le.mp hAn
          have h1' : 1 ≤ (n : ℝ) / (M : ℝ) + z' := by
            have := (le_div_iff₀' hM_pos).mpr h1; linarith
          have hn_lt : (n : ℝ) / (M : ℝ) < 1 :=
            (div_lt_one hM_pos).mpr (by exact_mod_cast hnM)
          have hn_eq : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
          rw [hn_eq, show (n : ℝ) / (M : ℝ) + z' =
              ((n : ℝ) / (M : ℝ) + z' - 1) + ((1 : ℤ) : ℝ) by push_cast; ring,
            Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
          linarith
    rw [hcard, Finset.card_union_of_disjoint hdisj, Int.card_Ico, Int.card_Ico, sub_zero,
      Nat.cast_add]
    have hc1 : ((C.toNat : ℤ) : ℝ) = (C : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0C
    have hc2 : ((((M : ℤ) - A).toNat : ℤ) : ℝ) = ((M : ℤ) : ℝ) - (A : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hAM)
    push_cast at hc1 hc2 ⊢
    rw [hc1, hc2]
    have hC1 := Int.le_ceil ((M : ℝ) * (y - z'))
    have hC2 := Int.ceil_lt_add_one ((M : ℝ) * (y - z'))
    have hA1 := Int.le_ceil ((M : ℝ) * (1 - z'))
    have hA2 := Int.ceil_lt_add_one ((M : ℝ) * (1 - z'))
    rw [abs_le]
    constructor <;> linarith

private lemma abs_gridDisc_le (M : ℕ) (hM : 0 < M) (Z Y : Fin 2 → ℝ)
    (hY : Y ∈ Set.Icc (0 : Fin 2 → ℝ) 1) :
    |(∑ i : Fin M, fractBoxInd ((i.val : ℝ) / (M : ℝ) + Z 0) (Y 0)) *
        (∑ j : Fin M, fractBoxInd ((j.val : ℝ) / (M : ℝ) + Z 1) (Y 1)) -
        (M : ℝ) ^ 2 * (Y 0 * Y 1)| ≤ 2 * (M : ℝ) := by
  set S₀ := ∑ i : Fin M, fractBoxInd ((i.val : ℝ) / (M : ℝ) + Z 0) (Y 0)
  set S₁ := ∑ j : Fin M, fractBoxInd ((j.val : ℝ) / (M : ℝ) + Z 1) (Y 1)
  have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ fractBoxInd_nonneg _ _
  have hS₀_le : S₀ ≤ (M : ℝ) := by
    calc S₀ ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ fractBoxInd_le_one _ _
      _ = (M : ℝ) := by simp
  have hd₀ := abs_sum_fractBoxInd_grid_sub_le M hM (Z 0) (Y 0) ⟨hY.1 0, hY.2 0⟩
  have hd₁ := abs_sum_fractBoxInd_grid_sub_le M hM (Z 1) (Y 1) ⟨hY.1 1, hY.2 1⟩
  have hid : S₀ * S₁ - (M : ℝ) ^ 2 * (Y 0 * Y 1) =
      S₀ * (S₁ - (M : ℝ) * Y 1) + ((M : ℝ) * Y 1) * (S₀ - (M : ℝ) * Y 0) := by ring
  rw [hid]
  calc |S₀ * (S₁ - (M : ℝ) * Y 1) + ((M : ℝ) * Y 1) * (S₀ - (M : ℝ) * Y 0)|
      ≤ |S₀ * (S₁ - (M : ℝ) * Y 1)| + |((M : ℝ) * Y 1) * (S₀ - (M : ℝ) * Y 0)| := abs_add_le _ _
    _ = S₀ * |S₁ - (M : ℝ) * Y 1| + ((M : ℝ) * Y 1) * |S₀ - (M : ℝ) * Y 0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hS₀_nonneg,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hY.1 1))]
    _ ≤ (M : ℝ) * 1 + (M : ℝ) * 1 :=
        add_le_add (mul_le_mul hS₀_le hd₁ (abs_nonneg _) (Nat.cast_nonneg _))
          (mul_le_mul (by
            have hY1 : Y 1 ≤ 1 := hY.2 1
            nlinarith) hd₀ (abs_nonneg _) (Nat.cast_nonneg _))
    _ = 2 * (M : ℝ) := by ring

private lemma integral_Icc_abs_fractBoxInd_sub (a b : ℝ) :
    ∫ y in Set.Icc (0 : ℝ) 1, |fractBoxInd a y - fractBoxInd b y| =
      |Int.fract a - Int.fract b| := by
  wlog hab : Int.fract a ≤ Int.fract b generalizing a b
  · rw [abs_sub_comm (Int.fract a),
      show (fun y ↦ |fractBoxInd a y - fractBoxInd b y|) =
        fun y ↦ |fractBoxInd b y - fractBoxInd a y| from funext fun y ↦ abs_sub_comm _ _]
    exact this b a (le_of_not_ge hab)
  have hind : (fun y : ℝ ↦ |fractBoxInd a y - fractBoxInd b y|) =
      (Set.Ioc (Int.fract a) (Int.fract b)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    by_cases ha : Int.fract a < y
    · by_cases hb : Int.fract b < y
      · simp [fractBoxInd_of_lt ha, fractBoxInd_of_lt hb, Set.mem_Ioc, not_le.mpr hb]
      · have hyb : y ≤ Int.fract b := not_lt.mp hb
        simp [Set.mem_Ioc, ha, hyb]
    · have hya : y ≤ Int.fract a := not_lt.mp ha
      have hyb : y ≤ Int.fract b := hya.trans hab
      simp [fractBoxInd_of_le hya, fractBoxInd_of_le hyb, Set.mem_Ioc, ha]
  have hinter : Set.Ioc (Int.fract a) (Int.fract b) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Ioc (Int.fract a) (Int.fract b) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    exact ⟨fun h ↦ h.1, fun h ↦
      ⟨h, (Int.fract_nonneg a).trans h.1.le, h.2.trans (Int.fract_lt_one b).le⟩⟩
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, hinter, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ← abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm]

private lemma integral_Icc_abs_fractBoxInd_sub_finTwo (a b : ℝ) (coord : Fin 2) :
    ∫ Y in Set.Icc (0 : Fin 2 → ℝ) 1, |fractBoxInd a (Y coord) - fractBoxInd b (Y coord)| =
      |Int.fract a - Int.fract b| := by
  have hm_one : Measurable fun y : ℝ ↦ |fractBoxInd a y - fractBoxInd b y| :=
    continuous_abs.measurable.comp
      ((measurable_fractBoxInd.comp (measurable_const.prodMk measurable_id)).sub
        (measurable_fractBoxInd.comp (measurable_const.prodMk measurable_id)))
  have hcoord : coord = 0 ∨ coord = 1 := by fin_cases coord <;> [left; right] <;> rfl
  rcases hcoord with rfl | rfl
  · rw [setIntegral_Icc_finTwo (fun y₀ _ ↦ |fractBoxInd a y₀ - fractBoxInd b y₀|)
      (hm_one.comp measurable_fst) 2 (fun _ _ _ _ ↦ by
        rw [abs_abs]
        calc |fractBoxInd a _ - fractBoxInd b _| ≤ |fractBoxInd a _| + |fractBoxInd b _| :=
              abs_sub _ _
          _ ≤ 1 + 1 := add_le_add
              (by rw [abs_of_nonneg (fractBoxInd_nonneg _ _)]; exact fractBoxInd_le_one _ _)
              (by rw [abs_of_nonneg (fractBoxInd_nonneg _ _)]; exact fractBoxInd_le_one _ _)
          _ = 2 := by norm_num)]
    simp_rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    exact integral_Icc_abs_fractBoxInd_sub a b
  · rw [setIntegral_Icc_finTwo (fun _ y₁ ↦ |fractBoxInd a y₁ - fractBoxInd b y₁|)
      (hm_one.comp measurable_snd) 2 (fun _ _ _ _ ↦ by
        rw [abs_abs]
        calc |fractBoxInd a _ - fractBoxInd b _| ≤ |fractBoxInd a _| + |fractBoxInd b _| :=
              abs_sub _ _
          _ ≤ 1 + 1 := add_le_add
              (by rw [abs_of_nonneg (fractBoxInd_nonneg _ _)]; exact fractBoxInd_le_one _ _)
              (by rw [abs_of_nonneg (fractBoxInd_nonneg _ _)]; exact fractBoxInd_le_one _ _)
          _ = 2 := by norm_num)]
    simp_rw [integral_Icc_abs_fractBoxInd_sub a b, setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

private lemma sum_abs_fract_add_sub_le {Q M20 : ℕ} (hQ : 0 < Q) (hM20 : 17 * Q < M20)
    (x₀ η : ℝ) (hη0 : 0 ≤ η) (hη : η < 17 / (gridM M20 : ℝ)) :
    ∑ u : Fin Q, |Int.fract (x₀ + 17 * (u.val : ℝ) / (gridM M20 : ℝ) + η) -
        Int.fract (x₀ + 17 * (u.val : ℝ) / (gridM M20 : ℝ))| ≤
      1 + (Q : ℝ) * (17 / (gridM M20 : ℝ)) := by
  have hMpos : 0 < gridM M20 := by rw [gridM_def]; omega
  have hMR : (0 : ℝ) < (gridM M20 : ℝ) := by exact_mod_cast hMpos
  have hQ_small : 17 * (Q : ℝ) / (gridM M20 : ℝ) < 1 / 10 := by
    have hlt : 17 * (Q : ℝ) < (M20 : ℝ) := by exact_mod_cast hM20
    have hM20p : (0 : ℝ) < (M20 : ℝ) := by exact_mod_cast (by omega : 0 < M20)
    rw [gridM_def]; push_cast
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hη_small : η < 1 / 10 := by
    have h17 : (17 : ℝ) ≤ 17 * (Q : ℝ) := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      linarith
    have h17_div : 17 / (gridM M20 : ℝ) ≤ 17 * (Q : ℝ) / (gridM M20 : ℝ) :=
      div_le_div_of_nonneg_right h17 hMR.le
    linarith
  set f₀ : ℝ := Int.fract x₀
  have hf₀0 : 0 ≤ f₀ := Int.fract_nonneg x₀
  have hf₀1 : f₀ < 1 := Int.fract_lt_one x₀
  let α : Fin Q → ℝ := fun u ↦ f₀ + 17 * (u.val : ℝ) / (gridM M20 : ℝ)
  have hα_bd (u : Fin Q) : 0 ≤ α u ∧ α u < 1 + 17 * (Q : ℝ) / (gridM M20 : ℝ) := by
    have hu : (u.val : ℝ) < (Q : ℝ) := by exact_mod_cast u.isLt
    refine ⟨by dsimp [α]; positivity, by
      dsimp [α]; nlinarith [div_lt_div_of_pos_right (by linarith :
        17 * (u.val : ℝ) < 17 * (Q : ℝ)) hMR]⟩
  have hshift1 (u : Fin Q) :
      Int.fract (x₀ + 17 * (u.val : ℝ) / (gridM M20 : ℝ) + η) = Int.fract (α u + η) := by
    rw [show x₀ + 17 * (u.val : ℝ) / (gridM M20 : ℝ) + η = (α u + η) + (⌊x₀⌋ : ℤ) by
      simp only [α, f₀, Int.fract]; ring, Int.fract_add_intCast]
  have hshift0 (u : Fin Q) :
      Int.fract (x₀ + 17 * (u.val : ℝ) / (gridM M20 : ℝ)) = Int.fract (α u) := by
    rw [show x₀ + 17 * (u.val : ℝ) / (gridM M20 : ℝ) = α u + (⌊x₀⌋ : ℤ) by
      simp only [α, f₀, Int.fract]; ring, Int.fract_add_intCast]
  simp_rw [hshift1, hshift0]
  let bad : Fin Q → Prop := fun u ↦ 1 - η ≤ Int.fract (α u)
  have huniq : ∀ u₁ u₂ : Fin Q, bad u₁ → bad u₂ → u₁ = u₂ := by
    intro u₁ u₂ hb₁ hb₂
    by_contra hne
    wlog hlt : u₁.val < u₂.val generalizing u₁ u₂
    · exact this u₂ u₁ hb₂ hb₁ (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt)
        (fun h ↦ hne (Fin.ext h).symm))
    have hα₁_lt : α u₁ < 1 := by
      by_contra hge
      push Not at hge
      have hα₁_lt2 : α u₁ < 2 := (hα_bd u₁).2.trans (by linarith)
      have hfr₁ : Int.fract (α u₁) = α u₁ - 1 := by
        have hsub : α u₁ = (α u₁ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        calc Int.fract (α u₁)
            = Int.fract ((α u₁ - 1) + ((1 : ℤ) : ℝ)) := by rw [← hsub]
          _ = Int.fract (α u₁ - 1) := Int.fract_add_intCast _ 1
          _ = α u₁ - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      have : Int.fract (α u₁) < 1 / 10 := by linarith [(hα_bd u₁).2]
      have h1_sub : (1 - η : ℝ) > 9 / 10 := by linarith
      dsimp [bad] at hb₁; linarith
    have hfr₁ : Int.fract (α u₁) = α u₁ := Int.fract_eq_self.mpr ⟨(hα_bd u₁).1, hα₁_lt⟩
    have hα₂_ge1 : 1 < α u₂ := by
      have hu12 : (u₁.val : ℝ) + 1 ≤ (u₂.val : ℝ) := by exact_mod_cast hlt
      have hstep : α u₁ + 17 / (gridM M20 : ℝ) ≤ α u₂ := by
        dsimp [α]
        have : (17 * (u₁.val : ℝ) + 17) / (gridM M20 : ℝ) ≤
            17 * (u₂.val : ℝ) / (gridM M20 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hMR.le
        linarith [show 17 * (u₁.val : ℝ) / (gridM M20 : ℝ) + 17 / (gridM M20 : ℝ) =
          (17 * (u₁.val : ℝ) + 17) / (gridM M20 : ℝ) by ring]
      dsimp [bad] at hb₁
      linarith
    have hα₂_lt2 : α u₂ < 2 := (hα_bd u₂).2.trans (by linarith)
    have hfr₂ : Int.fract (α u₂) = α u₂ - 1 := by
      have hsub : α u₂ = (α u₂ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
      calc Int.fract (α u₂)
          = Int.fract ((α u₂ - 1) + ((1 : ℤ) : ℝ)) := by rw [← hsub]
        _ = Int.fract (α u₂ - 1) := Int.fract_add_intCast _ 1
        _ = α u₂ - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have : Int.fract (α u₂) < 1 / 10 := by linarith [(hα_bd u₂).2]
    have h1_sub : (1 - η : ℝ) > 9 / 10 := by linarith
    dsimp [bad] at hb₂; linarith
  have hgood (u : Fin Q) (hg : ¬ bad u) :
      |Int.fract (α u + η) - Int.fract (α u)| ≤ 17 / (gridM M20 : ℝ) := by
    have hlt : Int.fract (α u) + η < 1 := by dsimp [bad] at hg; linarith
    have hfr : Int.fract (α u + η) = Int.fract (α u) + η := by
      rw [show α u + η = (Int.fract (α u) + η) + (⌊α u⌋ : ℤ) by
        simp only [Int.fract]; ring, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) hη0, hlt⟩]
    rw [hfr, add_sub_cancel_left, abs_of_nonneg hη0]
    exact hη.le
  have hbad_bd (u : Fin Q) : |Int.fract (α u + η) - Int.fract (α u)| ≤
      1 + 17 / (gridM M20 : ℝ) := by
    have h1 : |Int.fract (α u + η) - Int.fract (α u)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (α u + η),
        Int.fract_lt_one (α u + η), Int.fract_nonneg (α u), Int.fract_lt_one (α u)]
    linarith [show (0 : ℝ) ≤ 17 / (gridM M20 : ℝ) by positivity]
  by_cases hex : ∃ u₀ : Fin Q, bad u₀
  · obtain ⟨u₀, hu₀⟩ := hex
    calc ∑ u : Fin Q, |Int.fract (α u + η) - Int.fract (α u)|
        ≤ ∑ u : Fin Q, ((if u = u₀ then (1 : ℝ) else 0) + 17 / (gridM M20 : ℝ)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases heq : u = u₀
          · subst heq; rw [ite_eq_left rfl]; exact hbad_bd u
          · rw [ite_eq_right heq, zero_add]
            exact hgood u fun hb ↦ heq (huniq u u₀ hb hu₀)
      _ = 1 + (Q : ℝ) * (17 / (gridM M20 : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ u₀),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · push Not at hex
    calc ∑ u : Fin Q, |Int.fract (α u + η) - Int.fract (α u)|
        ≤ ∑ _ : Fin Q, (17 / (gridM M20 : ℝ)) := Finset.sum_le_sum fun u _ ↦ hgood u (hex u)
      _ = (Q : ℝ) * (17 / (gridM M20 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 + (Q : ℝ) * (17 / (gridM M20 : ℝ)) := le_add_of_nonneg_left zero_le_one

/-! ### 2. Shifted $L^1$ Bound and Refutation of `(5/2)^d` at `d = 2, q = 1` -/

/-- Uniform $L_1$ upper bound on `(counter3Dist hM20).shift Z` for any shift $Z \in \mathbb{R}^2$
when $0 < Q$ and $17 Q < M_{20}$. -/
theorem lpDiscrepancy_one_counter3Dist_shift_le {Q M20 : ℕ} (hQ : 0 < Q)
    (hM20 : 17 * Q < M20) (Z : Fin 2 → ℝ) :
    lpDiscrepancy 1 ((counter3Dist hM20).shift Z) ≤
      2 * (gridM M20 : ℝ) + (541 / 100 : ℝ) * (Q : ℝ) ^ 2 +
        150 * (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
  have hMpos : 0 < gridM M20 := by rw [gridM_def]; omega
  have hMR : (0 : ℝ) < (gridM M20 : ℝ) := by exact_mod_cast hMpos
  have hM10_pos : (0 : ℝ) < (gridM10 M20 : ℝ) := by
    rw [gridM10_def]; exact_mod_cast (by omega : 0 < 2 * M20)
  have hM_eq : (gridM M20 : ℝ) = 10 * (gridM10 M20 : ℝ) := by
    exact_mod_cast gridM_eq_ten_mul_gridM10 M20
  rw [lpDiscrepancy_one_eq_integral]
  let Zuv : Fin Q → Fin Q → Fin 2 → ℝ := fun u v ↦
    ![Z 0 + 17 * (u.val : ℝ) / (gridM M20 : ℝ), Z 1 + 17 * (v.val : ℝ) / (gridM M20 : ℝ)]
  have hpt (Y : Fin 2 → ℝ) (hY : Y ∈ Set.Icc (0 : Fin 2 → ℝ) 1) :
      |distLocalDiscrepancy ((counter3Dist hM20).shift Z) Y| ≤
        2 * (gridM M20 : ℝ) + (∑ u : Fin Q, ∑ v : Fin Q, |diracDisc (Zuv u v) Y|) +
        ((∑ t : AddIdx Q, (|fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
              fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)| +
            |fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
              fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)) +
          ∑ t : DelIdx Q, |fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1) -
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|) := by
    rw [distLocalDiscrepancy_counter3Dist_shift]
    have hgrid := abs_gridDisc_le (gridM M20) hMpos Z Y hY
    have hdirac : ∑ u : Fin Q, ∑ v : Fin Q, diracDisc (Zuv u v) Y =
        (∑ t : AddIdx Q, fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)) -
          ∑ t : DelIdx Q, fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1) := by
      have ha : ∑ t : AddIdx Q, fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1) =
          ∑ u : Fin Q, ∑ v : Fin Q, ∑ p : Fin 4 × Fin 4,
            ((diracWt p.1 p.2).toNat : ℝ) *
              fractBoxInd (diracPts p.1 + Zuv u v 0) (Y 0) *
              fractBoxInd (diracPts p.2 + Zuv u v 1) (Y 1) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Fintype.sum_sigma, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      have hd : ∑ t : DelIdx Q, fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1) =
          ∑ u : Fin Q, ∑ v : Fin Q, ∑ p : Fin 4 × Fin 4,
            ((-diracWt p.1 p.2).toNat : ℝ) *
              fractBoxInd (diracPts p.1 + Zuv u v 0) (Y 0) *
              fractBoxInd (diracPts p.2 + Zuv u v 1) (Y 1) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Fintype.sum_sigma, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      rw [ha, hd, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_sub_distrib, diracDisc_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only
      have hwt : ((diracWt a b).toNat : ℝ) - ((-diracWt a b).toNat : ℝ) = (diracWt a b : ℝ) := by
        have hz : ((diracWt a b).toNat : ℤ) - ((-diracWt a b).toNat : ℤ) = diracWt a b := by omega
        exact_mod_cast hz
      rw [← hwt]
      ring
    have hsplit_cl :
        ((∑ t : AddIdx Q, fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) *
              fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1)) -
            ∑ t : DelIdx Q, fractBoxInd (delPt hM20 t 0 + Z 0) (Y 0) *
              fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1)) =
          (∑ u : Fin Q, ∑ v : Fin Q, diracDisc (Zuv u v) Y) +
          ((∑ t : AddIdx Q, (fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) *
                fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
              fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
                fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1))) -
            ∑ t : DelIdx Q, (fractBoxInd (delPt hM20 t 0 + Z 0) (Y 0) *
                fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1) -
              fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
                fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1))) := by
      rw [hdirac]
      simp only [Finset.sum_sub_distrib]
      ring
    have hadd_err : |∑ t : AddIdx Q, (fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) *
          fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
        fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
          fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1))| ≤
        ∑ t : AddIdx Q, (|fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
              fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)| +
            |fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
              fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      have hid : fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) *
            fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
          fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1) =
          (fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
            fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)) *
            fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) +
          fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
            (fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
              fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)) := by ring
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (fractBoxInd_nonneg _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (fractBoxInd_le_one _ _)
      · rw [abs_mul, abs_of_nonneg (fractBoxInd_nonneg _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (fractBoxInd_le_one _ _)
    have hdel_err : |∑ t : DelIdx Q, (fractBoxInd (delPt hM20 t 0 + Z 0) (Y 0) *
          fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1) -
        fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0) *
          fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1))| ≤
        ∑ t : DelIdx Q, |fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1) -
          fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      have hx_eq : delPt hM20 t 0 + Z 0 = diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0 := by
        rw [delPt_zero, ← baseMul_div_ten t.1.1.1]
        dsimp [Zuv]; push_cast; rw [hM_eq]; field_simp [hM10_pos.ne']; ring
      rw [hx_eq, ← mul_sub, abs_mul, abs_of_nonneg (fractBoxInd_nonneg _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (fractBoxInd_le_one _ _)
    have hdirac_abs : |∑ u : Fin Q, ∑ v : Fin Q, diracDisc (Zuv u v) Y| ≤
        ∑ u : Fin Q, ∑ v : Fin Q, |diracDisc (Zuv u v) Y| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    rw [hsplit_cl, ← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hgrid hdirac_abs)) ((abs_sub _ _).trans (add_le_add hadd_err hdel_err)))
  have hvol : volume (Set.Icc (0 : Fin 2 → ℝ) 1) < ⊤ := by
    rw [show Set.Icc (0 : Fin 2 → ℝ) 1 = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 from by
      ext y; simp [Set.mem_Icc, Pi.le_def], volume_pi_pi]
    simp [Real.volume_Icc]
  have hvol_eq : volume (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
    rw [show Set.Icc (0 : Fin 2 → ℝ) 1 = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 from by
      ext y; simp [Set.mem_Icc, Pi.le_def], volume_pi_pi]
    simp [Real.volume_Icc]
  have hm_Icc : MeasurableSet (Set.Icc (0 : Fin 2 → ℝ) 1) := by
    rw [show Set.Icc (0 : Fin 2 → ℝ) 1 = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 from by
      ext y; simp [Set.mem_Icc, Pi.le_def]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hint_const : IntegrableOn (fun _ : Fin 2 → ℝ ↦ 2 * (gridM M20 : ℝ))
      (Set.Icc (0 : Fin 2 → ℝ) 1) := integrableOn_const (hs := hvol.ne)
  have hint_dirac (u v : Fin Q) :
      IntegrableOn (fun Y ↦ |diracDisc (Zuv u v) Y|) (Set.Icc (0 : Fin 2 → ℝ) 1) := by
    have hm : Measurable (fun Y : Fin 2 → ℝ ↦ |diracDisc (Zuv u v) Y|) := by
      simp_rw [diracDisc_def]
      refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun a _ ↦
        Finset.measurable_sum Finset.univ fun b _ ↦ ?_)
      exact (measurable_const.mul (measurable_fractBoxInd.comp
        (measurable_const.prodMk (measurable_pi_apply 0)))).mul
        (measurable_fractBoxInd.comp (measurable_const.prodMk (measurable_pi_apply 1)))
    refine IntegrableOn.of_bound hvol hm.aestronglyMeasurable 100
      (ae_restrict_mem hm_Icc |>.mono fun Y _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, diracDisc_def]
    calc |∑ a : Fin 4, ∑ b : Fin 4, (diracWt a b : ℝ) *
          fractBoxInd (diracPts a + Zuv u v 0) (Y 0) *
          fractBoxInd (diracPts b + Zuv u v 1) (Y 1)|
        ≤ ∑ a : Fin 4, ∑ b : Fin 4, ((diracWt a b).natAbs : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
          rw [abs_mul, abs_mul, abs_of_nonneg (fractBoxInd_nonneg _ _),
            abs_of_nonneg (fractBoxInd_nonneg _ _)]
          have hwt : |(diracWt a b : ℝ)| = ((diracWt a b).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [hwt]
          calc ((diracWt a b).natAbs : ℝ) * fractBoxInd _ _ * fractBoxInd _ _
              ≤ ((diracWt a b).natAbs : ℝ) * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (fractBoxInd_le_one _ _)
                  (Nat.cast_nonneg _)) (fractBoxInd_le_one _ _) (fractBoxInd_nonneg _ _)
                  (by positivity)
            _ = _ := by ring
      _ = 100 := by
          have := diracWt_abs_sum; rw [Fintype.sum_prod_type] at this; exact_mod_cast this
  have hint_diff (a b : ℝ) (coord : Fin 2) :
      IntegrableOn (fun Y : Fin 2 → ℝ ↦ |fractBoxInd a (Y coord) - fractBoxInd b (Y coord)|)
        (Set.Icc (0 : Fin 2 → ℝ) 1) := by
    have hm :
        Measurable (fun Y : Fin 2 → ℝ ↦ |fractBoxInd a (Y coord) - fractBoxInd b (Y coord)|) :=
      continuous_abs.measurable.comp
        ((measurable_fractBoxInd.comp (measurable_const.prodMk (measurable_pi_apply coord))).sub
          (measurable_fractBoxInd.comp (measurable_const.prodMk (measurable_pi_apply coord))))
    refine IntegrableOn.of_bound hvol hm.aestronglyMeasurable 2
      (ae_restrict_mem hm_Icc |>.mono fun Y _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |fractBoxInd a (Y coord) - fractBoxInd b (Y coord)|
        ≤ |fractBoxInd a (Y coord)| + |fractBoxInd b (Y coord)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
          (by rw [abs_of_nonneg (fractBoxInd_nonneg _ _)]; exact fractBoxInd_le_one _ _)
          (by rw [abs_of_nonneg (fractBoxInd_nonneg _ _)]; exact fractBoxInd_le_one _ _)
      _ = 2 := by norm_num
  have hint_dirac_sum : IntegrableOn (fun Y : Fin 2 → ℝ ↦
      ∑ u : Fin Q, ∑ v : Fin Q, |diracDisc (Zuv u v) Y|) (Set.Icc (0 : Fin 2 → ℝ) 1) :=
    integrable_finsetSum Finset.univ fun u _ ↦
      integrable_finsetSum Finset.univ fun v _ ↦ hint_dirac u v
  have hint_add_term (t : AddIdx Q) : IntegrableOn (fun Y : Fin 2 → ℝ ↦
      |fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
          fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)| +
        |fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
          fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)
      (Set.Icc (0 : Fin 2 → ℝ) 1) :=
    (hint_diff _ _ 0).add (hint_diff _ _ 1)
  have hint_add_sum : IntegrableOn (fun Y : Fin 2 → ℝ ↦
      ∑ t : AddIdx Q, (|fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
            fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)| +
          |fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|))
      (Set.Icc (0 : Fin 2 → ℝ) 1) :=
    integrable_finsetSum Finset.univ fun t _ ↦ hint_add_term t
  have hint_del_sum : IntegrableOn (fun Y : Fin 2 → ℝ ↦
      ∑ t : DelIdx Q, |fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1) -
        fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)
      (Set.Icc (0 : Fin 2 → ℝ) 1) :=
    integrable_finsetSum Finset.univ fun t _ ↦ hint_diff _ _ 1
  have hint_left : IntegrableOn (fun Y : Fin 2 → ℝ ↦
      2 * (gridM M20 : ℝ) + ∑ u : Fin Q, ∑ v : Fin Q, |diracDisc (Zuv u v) Y|)
      (Set.Icc (0 : Fin 2 → ℝ) 1) := hint_const.add hint_dirac_sum
  have hint_right : IntegrableOn (fun Y : Fin 2 → ℝ ↦
      (∑ t : AddIdx Q, (|fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
            fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)| +
          |fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)) +
        ∑ t : DelIdx Q, |fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1) -
          fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)
      (Set.Icc (0 : Fin 2 → ℝ) 1) := hint_add_sum.add hint_del_sum
  have hint_rhs : IntegrableOn (fun Y : Fin 2 → ℝ ↦
      2 * (gridM M20 : ℝ) + (∑ u : Fin Q, ∑ v : Fin Q, |diracDisc (Zuv u v) Y|) +
        ((∑ t : AddIdx Q, (|fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
              fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)| +
            |fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
              fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)) +
          ∑ t : DelIdx Q, |fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1) -
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|))
      (Set.Icc (0 : Fin 2 → ℝ) 1) := hint_left.add hint_right
  have hmono := setIntegral_mono_on
    (integrableOn_distLocalDiscrepancy ((counter3Dist hM20).shift Z)).abs hint_rhs hm_Icc hpt
  have hrhs_eval : ∫ Y in Set.Icc (0 : Fin 2 → ℝ) 1,
      (2 * (gridM M20 : ℝ) + (∑ u : Fin Q, ∑ v : Fin Q, |diracDisc (Zuv u v) Y|) +
        ((∑ t : AddIdx Q, (|fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
              fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)| +
            |fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
              fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)) +
          ∑ t : DelIdx Q, |fractBoxInd (delPt hM20 t 1 + Z 1) (Y 1) -
            fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)) =
      2 * (gridM M20 : ℝ) +
        (∑ u : Fin Q, ∑ v : Fin Q, ∫ Y in Set.Icc (0 : Fin 2 → ℝ) 1, |diracDisc (Zuv u v) Y|) +
        ((∑ t : AddIdx Q, (|Int.fract (addPt Q M20 t 0 + Z 0) -
              Int.fract (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0)| +
            |Int.fract (addPt Q M20 t 1 + Z 1) -
              Int.fract (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1)|)) +
          ∑ t : DelIdx Q, |Int.fract (delPt hM20 t 1 + Z 1) -
            Int.fract (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1)|) := by
    rw [integral_add hint_left hint_right, integral_add hint_const hint_dirac_sum,
      integral_add hint_add_sum hint_del_sum,
      setIntegral_const, smul_eq_mul, measureReal_def, hvol_eq, ENNReal.toReal_one, one_mul,
      integral_finsetSum Finset.univ fun u _ ↦
        integrable_finsetSum Finset.univ fun v _ ↦ hint_dirac u v,
      integral_finsetSum Finset.univ fun t _ ↦ hint_add_term t,
      integral_finsetSum Finset.univ fun t _ ↦ hint_diff _ _ 1]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun u _ ↦
        integral_finsetSum Finset.univ fun v _ ↦ hint_dirac u v
    · congr 1
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        have h0' : IntegrableOn (fun Y : Fin 2 → ℝ ↦
            |fractBoxInd (addPt Q M20 t 0 + Z 0) (Y 0) -
              fractBoxInd (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0) (Y 0)|)
            (Set.Icc (0 : Fin 2 → ℝ) 1) := hint_diff _ _ 0
        have h1' : IntegrableOn (fun Y : Fin 2 → ℝ ↦
            |fractBoxInd (addPt Q M20 t 1 + Z 1) (Y 1) -
              fractBoxInd (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1) (Y 1)|)
            (Set.Icc (0 : Fin 2 → ℝ) 1) := hint_diff _ _ 1
        rw [integral_add h0' h1',
          integral_Icc_abs_fractBoxInd_sub_finTwo _ _ 0,
          integral_Icc_abs_fractBoxInd_sub_finTwo _ _ 1]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        exact integral_Icc_abs_fractBoxInd_sub_finTwo _ _ 1
  have hdirac_sum :
      (∑ u : Fin Q, ∑ v : Fin Q, ∫ Y in Set.Icc (0 : Fin 2 → ℝ) 1, |diracDisc (Zuv u v) Y|) ≤
        (541 / 100 : ℝ) * (Q : ℝ) ^ 2 := by
    calc (∑ u : Fin Q, ∑ v : Fin Q, ∫ Y in Set.Icc (0 : Fin 2 → ℝ) 1, |diracDisc (Zuv u v) Y|)
        ≤ ∑ _ : Fin Q, ∑ _ : Fin Q, (541 / 100 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            integral_Icc_abs_diracDisc_le (Zuv u v)
      _ = (541 / 100 : ℝ) * (Q : ℝ) ^ 2 := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hadd0_sum :
      (∑ t : AddIdx Q, |Int.fract (addPt Q M20 t 0 + Z 0) -
          Int.fract (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0)|) ≤
        50 * (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
    rw [Fintype.sum_prod_type]
    have hcell (c : AddCell) :
        (∑ p : Fin Q × Fin Q, |Int.fract (addPt Q M20 (c, p) 0 + Z 0) -
            Int.fract (diracPts c.1.1 + Zuv p.1 p.2 0)|) ≤
          (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine (Finset.sum_le_sum fun v _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hrewrite (u : Fin Q) :
          addPt Q M20 (c, (u, v)) 0 + Z 0 =
            (diracPts c.1.1 + Z 0) + 17 * (u.val : ℝ) / (gridM M20 : ℝ) +
              (1 / (2 * (gridM M20 : ℝ))) ∧
          diracPts c.1.1 + Zuv u v 0 =
            (diracPts c.1.1 + Z 0) + 17 * (u.val : ℝ) / (gridM M20 : ℝ) := by
        refine ⟨?_, by dsimp [Zuv]; ring⟩
        rw [addPt_zero, ← baseMul_div_ten c.1.1]
        push_cast; rw [hM_eq]; field_simp [hM10_pos.ne']; ring
      simp_rw [fun u ↦ (hrewrite u).1, fun u ↦ (hrewrite u).2]
      have hη' : 1 / (2 * (gridM M20 : ℝ)) < 17 / (gridM M20 : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hMR]; linarith
      exact sum_abs_fract_add_sub_le hQ hM20 _ _ (by positivity) hη'
    calc ∑ c : AddCell, ∑ p : Fin Q × Fin Q,
          |Int.fract (addPt Q M20 (c, p) 0 + Z 0) - Int.fract (diracPts c.1.1 + Zuv p.1 p.2 0)|
        ≤ ∑ _ : AddCell, (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) :=
          Finset.sum_le_sum fun c _ ↦ hcell c
      _ = 50 * (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, card_addCell, nsmul_eq_mul]; push_cast; ring
  have hadd1_sum :
      (∑ t : AddIdx Q, |Int.fract (addPt Q M20 t 1 + Z 1) -
          Int.fract (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1)|) ≤
        50 * (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
    rw [Fintype.sum_prod_type]
    have hcell (c : AddCell) :
        (∑ p : Fin Q × Fin Q, |Int.fract (addPt Q M20 (c, p) 1 + Z 1) -
            Int.fract (diracPts c.1.2 + Zuv p.1 p.2 1)|) ≤
          (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun u _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hrewrite (v : Fin Q) :
          addPt Q M20 (c, (u, v)) 1 + Z 1 =
            (diracPts c.1.2 + Z 1) + 17 * (v.val : ℝ) / (gridM M20 : ℝ) +
              (((c.2.val : ℝ) + 1 / 2) / (gridM M20 : ℝ)) ∧
          diracPts c.1.2 + Zuv u v 1 =
            (diracPts c.1.2 + Z 1) + 17 * (v.val : ℝ) / (gridM M20 : ℝ) := by
        refine ⟨?_, by dsimp [Zuv]; ring⟩
        rw [addPt_one, ← baseMul_div_ten c.1.2]
        push_cast; rw [hM_eq]; field_simp [hM10_pos.ne']; ring
      simp_rw [fun v ↦ (hrewrite v).1, fun v ↦ (hrewrite v).2]
      have hc2 : ((c.2.val : ℝ) + 1 / 2) / (gridM M20 : ℝ) < 17 / (gridM M20 : ℝ) := by
        have hcr : (c.2.val : ℝ) ≤ 16 := by
          have : c.2.val < 17 := c.2.isLt.trans_le (by have := diracWt_natAbs_le c.1.1 c.1.2; omega)
          exact_mod_cast Nat.le_of_lt_succ this
        exact div_lt_div_of_pos_right (by linarith) hMR
      exact sum_abs_fract_add_sub_le hQ hM20 _ _ (by positivity) hc2
    calc ∑ c : AddCell, ∑ p : Fin Q × Fin Q,
          |Int.fract (addPt Q M20 (c, p) 1 + Z 1) - Int.fract (diracPts c.1.2 + Zuv p.1 p.2 1)|
        ≤ ∑ _ : AddCell, (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) :=
          Finset.sum_le_sum fun c _ ↦ hcell c
      _ = 50 * (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, card_addCell, nsmul_eq_mul]; push_cast; ring
  have hdel1_sum :
      (∑ t : DelIdx Q, |Int.fract (delPt hM20 t 1 + Z 1) -
          Int.fract (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1)|) ≤
        50 * (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
    rw [Fintype.sum_prod_type]
    have hcell (c : DelCell) :
        (∑ p : Fin Q × Fin Q, |Int.fract (delPt hM20 (c, p) 1 + Z 1) -
            Int.fract (diracPts c.1.2 + Zuv p.1 p.2 1)|) ≤
          (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun u _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hrewrite (v : Fin Q) :
          delPt hM20 (c, (u, v)) 1 + Z 1 =
            (diracPts c.1.2 + Z 1) + 17 * (v.val : ℝ) / (gridM M20 : ℝ) +
              ((c.2.val : ℝ) / (gridM M20 : ℝ)) ∧
          diracPts c.1.2 + Zuv u v 1 =
            (diracPts c.1.2 + Z 1) + 17 * (v.val : ℝ) / (gridM M20 : ℝ) := by
        refine ⟨?_, by dsimp [Zuv]; ring⟩
        rw [delPt_one, ← baseMul_div_ten c.1.2]
        push_cast; rw [hM_eq]; field_simp [hM10_pos.ne']; ring
      simp_rw [fun v ↦ (hrewrite v).1, fun v ↦ (hrewrite v).2]
      have hc2 : (c.2.val : ℝ) / (gridM M20 : ℝ) < 17 / (gridM M20 : ℝ) := by
        have hcr : c.2.val < 17 := c.2.isLt.trans_le (by
          have := diracWt_natAbs_le c.1.1 c.1.2; omega)
        exact div_lt_div_of_pos_right (by exact_mod_cast hcr) hMR
      exact sum_abs_fract_add_sub_le hQ hM20 _ _ (by positivity) hc2
    calc ∑ c : DelCell, ∑ p : Fin Q × Fin Q,
          |Int.fract (delPt hM20 (c, p) 1 + Z 1) - Int.fract (diracPts c.1.2 + Zuv p.1 p.2 1)|
        ≤ ∑ _ : DelCell, (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) :=
          Finset.sum_le_sum fun c _ ↦ hcell c
      _ = 50 * (Q : ℝ) * (1 + (Q : ℝ) * (17 / (gridM M20 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, card_delCell, nsmul_eq_mul]; push_cast; ring
  rw [hrhs_eval] at hmono
  have hadd_sum_both :
      ∑ t : AddIdx Q, (|Int.fract (addPt Q M20 t 0 + Z 0) -
            Int.fract (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0)| +
          |Int.fract (addPt Q M20 t 1 + Z 1) -
            Int.fract (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1)|) =
        (∑ t : AddIdx Q, |Int.fract (addPt Q M20 t 0 + Z 0) -
            Int.fract (diracPts t.1.1.1 + Zuv t.2.1 t.2.2 0)|) +
          ∑ t : AddIdx Q, |Int.fract (addPt Q M20 t 1 + Z 1) -
            Int.fract (diracPts t.1.1.2 + Zuv t.2.1 t.2.2 1)| :=
    Finset.sum_add_distrib
  rw [hadd_sum_both] at hmono
  linarith

/-- Counterexample for Erratum 3 (`main.tex` lines 470–482, `\label{eq:23}`–`\label{eq:24}`):
in dimension $d = 2$ and at $q = 1$, the nonempty periodic distribution `counter3Dist` (with
$Q = 10^5$ and $M_{20} = 8{,}500{,}000$, i.e. $M = 1.7 \times 10^8$) satisfies
$\mathrm{levPaperConst}\ 2\ 1 \cdot L_1^*[\mathscr{D}] < L_\infty[\mathscr{D}]$, refuting the
source paper's literal upper-bound constant $(5/2)^d$. -/
theorem erratum3_levPaperConst_counterexample :
    ∃ D : PeriodicPointSet 2,
      D.residues.Nonempty ∧
      levPaperConst 2 1 * shiftedLpDiscrepancy 1 D < linfDiscrepancy D := by
  have hQ : 0 < (100000 : ℕ) := by decide
  have hM20 : 17 * 100000 < 8500000 := by decide
  refine ⟨counter3Dist hM20, counter3Dist_residues_nonempty hM20, ?_⟩
  have hLq : shiftedLpDiscrepancy 1 (counter3Dist hM20) ≤ (545 / 100 : ℝ) * (100000 : ℝ) ^ 2 := by
    rw [shiftedLpDiscrepancy_eq_sSup_Icc]
    refine csSup_le ⟨lpDiscrepancy 1 ((counter3Dist hM20).shift 0), 0,
      ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨Z, _, rfl⟩
    refine (lpDiscrepancy_one_counter3Dist_shift_le hQ hM20 Z).trans ?_
    rw [gridM_def]
    norm_num
  have hLinf : 37 * (100000 : ℝ) ^ 2 ≤ linfDiscrepancy (counter3Dist hM20) := by
    simpa using linfDiscrepancy_counter3Dist_ge hM20
  rw [levPaperConst_of_one_le 2 le_rfl]
  have hmul : (5 / 2 : ℝ) ^ 2 * shiftedLpDiscrepancy 1 (counter3Dist hM20) ≤
      (5 / 2 : ℝ) ^ 2 * ((545 / 100 : ℝ) * (100000 : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hLq (by positivity)
  have hgap : (5 / 2 : ℝ) ^ 2 * ((545 / 100 : ℝ) * (100000 : ℝ) ^ 2) < 37 * (100000 : ℝ) ^ 2 := by
    norm_num
  linarith

end Papers.arxiv_2309_01547
