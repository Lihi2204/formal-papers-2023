module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v2),
   https://arxiv.org/abs/2304.03234v2, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2304_03234.MainTheorem

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Interval Threshold Theorem (`thm:integers`)

Formalizes Theorem `thm:integers` of Briët–Castro-Silva (`arXiv:2304.03234v2`, Section 1, pp. 3,
lines 256–261 and 279–280) under standard Lean axioms by embedding `[N] = {1, ..., N}` into
`ZMod p` for a Bertrand prime `p ∈ ((t + 1) * N, 2 * (t + 1) * N]`:

1. **Outlaw discrepancy below `3 / 4`** (`outlaw_of_nontrivial_subsetProb_lt_three_fourths`):
   extends `outlaw_of_nontrivial_subsetProb_lt_half` to threshold `subsetProb < 3 / 4`, yielding
   discrepancy `c / 8` when `8 / c ≤ |G|`.
2. **Modular embedding without wraparound** (`embedIntDiff`, `isIntIntersective_embedIntDiff`):
   maps `T ⊆ ZMod p` to `{d ∈ [1, N] | d ∈ T ∨ -d ∈ T}` and lifts `(t + 1)`-APs in `ZMod p`
   inside `[1, N]` back to `[1, N]` without modular wraparound since `p > (t + 1) * N`.
3. **Markov and permutation averaging**: bounds the fraction of subsets `T` of size `M = m / 10`
   with `|embedIntDiff N p T| > m` by `1 / 15` and bounds the good part via
   `prob_le_subsetProbOn_of_perm_action` under the lifted `[1, N]`-permutation action on `ZMod p`,
   showing `subsetProb (IsNontrivialIntersective (ZMod p) t ε') M < 17 / 30 < 3 / 4`.
4. **Integer threshold specification and bounds** (`criticalSizeInt_spec_of_large`,
   `int_critical_size_bound`, `int_critical_size_isLittleO`,
   `eventually_int_critical_size_le_rpow_add`, `int_critical_size_pow_add`): proves nonemptiness
   and `≥ 1 / 2` probability attainment of `criticalSizeInt N t ε` for `N ≥ N₀(t, ε)` alongside
   `m^*_{t, ε}(N) ≤ C * (log N) ^ (2 * t + 3) * N ^ (1 - 2 / (t + 1))` and
   `m^*_{t, ε}(N) ≪ N ^ (1 - 2 / (t + 1) + o(1))`.

## Main declarations

* `outlaw_of_nontrivial_subsetProb_lt_three_fourths`: outlaw discrepancy from `subsetProb < 3 / 4`.
* `embedIntDiff`, `embedIntDiff_def`, `isIntIntersective_embedIntDiff`: embedding `[N] ↪ ZMod p`.
* `criticalSizeInt_spec_of_large`: nonemptiness of `IsIntIntersective N t ε` and `≥ 1 / 2`
  probability attainment of `criticalSizeInt N t ε ≤ N` for `N ≥ N₀(t, ε)`.
* `int_critical_size_bound`: polylogarithmic integer interval threshold bound for `N ≥ N₀(t, ε)`.
* `int_critical_size_isLittleO`: `m^*_{t, ε}(N) = o(N ^ (1 - 2 / (t + 1) + δ))` for `δ > 0`.
* `eventually_int_critical_size_le_rpow_add`, `int_critical_size_pow_add`: explicit `o(1)` forms
  of `thm:integers`.

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v2` (`random_szemeredi.tex`): Section 1 (`thm:integers`, pp. 3,
  lines 256–261 and lines 279–280).

## Formalization Notes

None in this module; the prime-order group reduction passes through `ZMod p` with `p > (t + 1) N`
so modular wraparound and small-group exceptions are automatically avoided for `N ≥ N₀(t, ε)`,
where `IsIntIntersective N t ε (Finset.Icc 1 N)` is nonempty (`random_szemeredi.tex:210, 218`).
-/

public section

open Finset Filter
open scoped BigOperators

namespace Papers.arxiv_2304_03234

/-! ### Outlaw Discrepancy Below Probability `3 / 4` -/

private lemma avg_zero_diff_frac_int {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 1 ≤ m) :
    ((Fintype.card G : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G,
        ((#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ)) =
      (Fintype.card G : ℝ)⁻¹ := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hg_pos : 0 < Fintype.card G := Fintype.card_pos
  have hg_ne : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hcoord : ∀ i : Fin m,
      (∑ D : Fin m → G, if D i = 0 then (1 : ℝ) else 0) = (Fintype.card G : ℝ) ^ (m - 1) := by
    intro i
    let e : (Fin m → G) ≃ G × ({j : Fin m // j ≠ i} → G) :=
      { toFun := fun D ↦ (D i, fun j ↦ D j.1)
        invFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
        left_inv := fun D ↦ by
          ext j; dsimp only; split_ifs with hj <;> [rw [hj]; rfl]
        right_inv := fun p ↦ by
          refine Prod.ext (by simp) ?_; ext j; simp [j.2] }
    have hcomp :
        (∑ D : Fin m → G, if D i = 0 then (1 : ℝ) else 0) =
          ∑ p : G × ({j : Fin m // j ≠ i} → G), if p.1 = 0 then (1 : ℝ) else 0 :=
      Fintype.sum_equiv e _ (fun p ↦ if p.1 = 0 then (1 : ℝ) else 0) fun _ ↦ rfl
    rw [hcomp, Fintype.sum_prod_type_right]
    have hcard_ne : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hcard_eq : Fintype.card {j : Fin m // j = i} = 1 := by simp
      rw [hcard_eq]
    simp [hcard_ne]
  have hsum_num :
      (∑ D : Fin m → G, (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ)) =
        (m : ℝ) * (Fintype.card G : ℝ) ^ (m - 1) := by
    have hrew :
        (∑ D : Fin m → G, (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ)) =
          ∑ D : Fin m → G, ∑ i : Fin m, if D i = 0 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hrew, Finset.sum_comm]
    have hconst :
        (∑ i : Fin m, ∑ D : Fin m → G, if D i = 0 then (1 : ℝ) else 0) =
          ∑ _i : Fin m, (Fintype.card G : ℝ) ^ (m - 1) :=
      Finset.sum_congr rfl fun i _ ↦ hcoord i
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (Fintype.card G : ℝ) ^ m = (Fintype.card G : ℝ) ^ (m - 1) * (Fintype.card G : ℝ) := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hm1, pow_succ]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum_num, hpow]
  field_simp [hm_ne, hg_ne]

/-- **Outlaw discrepancy from `subsetProb < 3 / 4`**: if every `ε`-dense subset `A ⊆ G` satisfies
`c ≤ LambdaG k A`, `subsetProb (IsNontrivialIntersective G (k - 1) ε) m < 3 / 4`, and `8 / c ≤ |G|`,
then the average discrepancy over `D : Fin m → G` is at least `c / 8`. -/
theorem outlaw_of_nontrivial_subsetProb_lt_three_fourths
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ Fintype.card G) (hk : 1 ≤ k)
    {ε c : ℝ} (hc : 0 < c) (hG : 8 / c ≤ (Fintype.card G : ℝ))
    (hSz : ∀ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) → c ≤ LambdaG k A)
    (hprob : subsetProb (IsNontrivialIntersective G (k - 1) ε) m < 3 / 4) :
    c / 8 ≤ ((Fintype.card G : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G,
        (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
          (fun A ↦
            |LambdaD k D A -
              ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|) := by
  let P : (Fin m → G) → Prop :=
    fun D ↦ IsNontrivialIntersective G (k - 1) ε (Finset.image D Finset.univ)
  let good : Finset (Fin m → G) :=
    @Finset.filter (Fin m → G) P (Classical.decPred _) Finset.univ
  let bad : Finset (Fin m → G) :=
    @Finset.filter (Fin m → G) (fun D ↦ ¬ P D) (Classical.decPred _) Finset.univ
  have hseq := seqProb_le_subsetProb (IsNontrivialIntersective G (k - 1) ε)
    (fun _ _ hST hS ↦ hS.mono hST) hm_le
  have hgood_lt : ((Fintype.card G : ℝ) ^ m)⁻¹ * (#good : ℝ) < 3 / 4 := by
    have hcard : (Fintype.card (Fin m → G) : ℝ) = (Fintype.card G : ℝ) ^ m := by simp
    rw [hcard] at hseq
    exact lt_of_le_of_lt hseq hprob
  have hsplit : (#good : ℝ) + (#bad : ℝ) = (Fintype.card G : ℝ) ^ m := by
    have h := @Finset.card_filter_add_card_filter_not (Fin m → G) Finset.univ P
      (Classical.decPred _) (Classical.decPred _)
    have hnat : #good + #bad = Fintype.card G ^ m := by
      simpa [good, bad, Fintype.card_fun] using h
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ m := by
    have hg : 0 < Fintype.card G := Fintype.card_pos
    positivity
  have hsum1 :
      ((Fintype.card G : ℝ) ^ m)⁻¹ * (#good : ℝ) +
        ((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ) = 1 := by
    rw [← mul_add, hsplit, inv_mul_cancel₀ hpow_pos.ne']
  have hbad_gt : (1 / 4 : ℝ) < ((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ) := by linarith
  let z : (Fin m → G) → ℝ :=
    fun D ↦ (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ)
  let f : (Fin m → G) → ℝ := fun D ↦
    (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
      (fun A ↦
        |LambdaD k D A - ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|)
  have hf_nonneg : ∀ D : Fin m → G, 0 ≤ f D := fun D ↦
    Finset.le_sup'_of_le _ (Finset.mem_univ ∅) (abs_nonneg _)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hg_pos_r : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hf_bad : ∀ D ∈ bad, c - z D ≤ f D := by
    intro D hD
    have hnotP : ¬ P D := ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ D).mp hD).2
    dsimp only [P] at hnotP
    rw [isNontrivialIntersective_def] at hnotP
    push Not at hnotP
    rcases hnotP with ⟨A, hA, hnoAP⟩
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    rw [hk1] at hnoAP
    have hLD_le : LambdaD k D A ≤ z D := by
      rw [LambdaD_def]
      have hterm_le : ∀ i : Fin m,
          (∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) ≤
            if D i = 0 then (Fintype.card G : ℝ) else 0 := by
        intro i
        by_cases hi0 : D i = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi0)]
          calc
            (∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0)
              ≤ ∑ _x : G, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦
                Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
                  (fun _ _ ↦ by split_ifs <;> norm_num)
            _ = (Fintype.card G : ℝ) := by simp
        · simp only [hi0, ↓reduceIte]
          have hno : ¬ HasArithProgOfDiff k A (D i) := fun hAP ↦
            hnoAP (D i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              ((hasNontrivialArithProgOfDiff_def k A (D i)).mpr ⟨hi0, hAP⟩)
          have hzero : ∀ x : G,
              (∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) = 0 := by
            intro x
            by_contra hnz
            have hall : ∀ ℓ : Fin k, x + (ℓ : ℕ) • D i ∈ A := by
              intro ℓ
              by_contra hnot
              exact hnz (Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hnot]))
            exact hno ((hasArithProgOfDiff_def k A (D i)).mpr ⟨x, hall⟩)
          simp [hzero]
      have hsum_le :
          (∑ i : Fin m, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) ≤
            (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) * (Fintype.card G : ℝ) := by
        calc
          (∑ i : Fin m, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0)
            ≤ ∑ i : Fin m, if D i = 0 then (Fintype.card G : ℝ) else 0 :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) * (Fintype.card G : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp
      calc
        ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
            (∑ i : Fin m, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0)
          ≤ ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
              ((#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) * (Fintype.card G : ℝ)) := by
            gcongr
        _ = z D := by dsimp only [z]; field_simp [hm_pos_r.ne', hg_pos_r.ne']
    have hcA : c ≤ LambdaG k A := hSz A hA
    have hexp : ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A = LambdaG k A :=
      expectation_LambdaD_eq_LambdaG hm_pos k A
    have hval :
        c - z D ≤
          |LambdaD k D A - ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A| := by
      rw [hexp]
      calc
        c - z D ≤ LambdaG k A - LambdaD k D A := sub_le_sub hcA hLD_le
        _ ≤ |LambdaG k A - LambdaD k D A| := le_abs_self _
        _ = |LambdaD k D A - LambdaG k A| := abs_sub_comm _ _
    dsimp only [f]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ A) hval
  have hsum_ge : (#bad : ℝ) * c - ∑ D : Fin m → G, z D ≤ ∑ D : Fin m → G, f D := by
    have hz_le : ∑ D ∈ bad, z D ≤ ∑ D : Fin m → G, z D :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) fun D _ _ ↦ by
        dsimp only [z]; positivity
    have hbad_sum : (#bad : ℝ) * c - ∑ D ∈ bad, z D ≤ ∑ D ∈ bad, f D := by
      calc
        (#bad : ℝ) * c - ∑ D ∈ bad, z D
          = (∑ _D ∈ bad, c) - ∑ D ∈ bad, z D := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ D ∈ bad, (c - z D) := (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ D ∈ bad, f D := Finset.sum_le_sum fun D hD ↦ hf_bad D hD
    have hf_sub : ∑ D ∈ bad, f D ≤ ∑ D : Fin m → G, f D :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) fun D _ _ ↦ hf_nonneg D
    linarith
  have havg_z : ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, z D = (Fintype.card G : ℝ)⁻¹ :=
    avg_zero_diff_frac_int hm_pos
  have hinv_G : (Fintype.card G : ℝ)⁻¹ ≤ c / 8 := by
    have hmul : 8 ≤ c * (Fintype.card G : ℝ) := (div_le_iff₀' hc).mp hG
    rw [inv_eq_one_div, div_le_div_iff₀ hg_pos_r (by norm_num)]
    linarith
  have hterm1 : c / 4 ≤ (((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ)) * c := by
    calc
      c / 4 = (1 / 4 : ℝ) * c := by ring
      _ ≤ (((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ)) * c :=
        mul_le_mul_of_nonneg_right hbad_gt.le hc.le
  calc
    c / 8 = c / 4 - c / 8 := by ring
    _ ≤ (((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ)) * c - (Fintype.card G : ℝ)⁻¹ :=
        sub_le_sub hterm1 hinv_G
    _ = ((Fintype.card G : ℝ) ^ m)⁻¹ * ((#bad : ℝ) * c - ∑ D : Fin m → G, z D) := by
        rw [← havg_z]; ring
    _ ≤ ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, f D := by gcongr

/-! ### Embedding `[N]` into `ZMod p` Without Wraparound -/

/-- Pullback of a subset `T ⊆ ZMod p` to positive differences `d ∈ {1, ..., N}` such that either
`(d : ZMod p) ∈ T` or `-(d : ZMod p) ∈ T`. -/
def embedIntDiff (N p : ℕ) (T : Finset (ZMod p)) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun d : ℕ ↦ ((d : ℕ) : ZMod p) ∈ T ∨ -((d : ℕ) : ZMod p) ∈ T)

/-- Definitional unfolding of `embedIntDiff`. -/
theorem embedIntDiff_def (N p : ℕ) (T : Finset (ZMod p)) :
    embedIntDiff N p T =
      (Finset.Icc 1 N).filter (fun d : ℕ ↦ ((d : ℕ) : ZMod p) ∈ T ∨ -((d : ℕ) : ZMod p) ∈ T) := by
  unfold embedIntDiff
  rfl

/-- Membership characterization for `embedIntDiff`. -/
@[simp]
theorem mem_embedIntDiff_iff {N p : ℕ} {T : Finset (ZMod p)} {d : ℕ} :
    d ∈ embedIntDiff N p T ↔ d ∈ Finset.Icc 1 N ∧ ((d : ZMod p) ∈ T ∨ -(d : ZMod p) ∈ T) := by
  simp only [embedIntDiff_def, Finset.mem_filter]

/-- **Modular-to-integer intersectivity transfer**: when `t ≥ 2`, `ε > 0`, `1 ≤ N`, and
`(t + 1) * N < p ≤ 2 * (t + 1) * N`, if `T ⊆ ZMod p` is nontrivially
`(t, ε / (2 * (t + 1)))`-intersective in `ZMod p`, then `embedIntDiff N p T` is
`(t, ε)`-intersective in `{1, ..., N}`. -/
theorem isIntIntersective_embedIntDiff {N p t : ℕ} [NeZero p] {ε : ℝ} {T : Finset (ZMod p)}
    (ht : 2 ≤ t) (hε : 0 < ε) (hN1 : 1 ≤ N) (hp_low : (t + 1) * N < p)
    (hp_high : p ≤ 2 * (t + 1) * N)
    (hT : IsNontrivialIntersective (ZMod p) t (ε / (2 * ((t : ℝ) + 1))) T) :
    IsIntIntersective N t ε (embedIntDiff N p T) := by
  refine ⟨Finset.filter_subset _ _, fun A hAN hA ↦ ?_⟩
  have hNp : N < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left N (by omega)) hp_low
  let A' : Finset (ZMod p) := A.image (fun a : ℕ ↦ (a : ZMod p))
  have hinj : Set.InjOn (fun a : ℕ ↦ (a : ZMod p)) (A : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    have ha₁_le : a₁ ≤ N := (Finset.mem_Icc.mp (hAN ha₁)).2
    have ha₂_le : a₂ ≤ N := (Finset.mem_Icc.mp (hAN ha₂)).2
    have hv := congrArg ZMod.val hEq
    rwa [ZMod.val_cast_of_lt (lt_of_le_of_lt ha₁_le hNp),
      ZMod.val_cast_of_lt (lt_of_le_of_lt ha₂_le hNp)] at hv
  have hcardA' : #A' = #A := Finset.card_image_of_injOn hinj
  have hden : (ε / (2 * ((t : ℝ) + 1))) * (Fintype.card (ZMod p) : ℝ) ≤ (#A' : ℝ) := by
    rw [ZMod.card, hcardA']
    have hp_real : (p : ℝ) ≤ 2 * ((t : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hp_high
    have ht_pos : (0 : ℝ) < 2 * ((t : ℝ) + 1) := by positivity
    calc
      (ε / (2 * ((t : ℝ) + 1))) * (p : ℝ)
        ≤ (ε / (2 * ((t : ℝ) + 1))) * (2 * ((t : ℝ) + 1) * (N : ℝ)) := by gcongr
      _ = ε * (N : ℝ) := by field_simp [ht_pos.ne']
      _ ≤ (#A : ℝ) := hA
  rcases hT A' hden with ⟨δ, hδT, hδ0, x, hx⟩
  have hx0 := hx ⟨0, Nat.succ_pos t⟩
  have hx1 := hx ⟨1, by omega⟩
  simp only [zero_smul, add_zero, one_smul] at hx0 hx1
  rcases Finset.mem_image.mp hx0 with ⟨a₀, ha₀A, ha₀_eq⟩
  rcases Finset.mem_image.mp hx1 with ⟨a₁, ha₁A, ha₁_eq⟩
  have ha₀_icc := Finset.mem_Icc.mp (hAN ha₀A)
  have ha₁_icc := Finset.mem_Icc.mp (hAN ha₁A)
  have ha₀_ne_a₁ : a₀ ≠ a₁ := by
    intro hEq
    apply hδ0
    have h1 : x + δ = x := by rw [← ha₁_eq, ← ha₀_eq, hEq]
    exact add_left_cancel (h1.trans (add_zero x).symm)
  rcases lt_or_gt_of_ne ha₀_ne_a₁ with hlt | hgt
  · let d : ℕ := a₁ - a₀
    have hd_icc : d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hd_cast : (d : ZMod p) = δ := by
      rw [Nat.cast_sub hlt.le, ha₁_eq, ha₀_eq]
      ring
    have hd_mem : d ∈ embedIntDiff N p T :=
      mem_embedIntDiff_iff.mpr ⟨hd_icc, Or.inl (hd_cast ▸ hδT)⟩
    refine ⟨d, hd_mem, a₀, fun ℓ ↦ ?_⟩
    have hxℓ := hx ℓ
    rcases Finset.mem_image.mp hxℓ with ⟨b, hbA, hb_eq⟩
    have hb_icc := Finset.mem_Icc.mp (hAN hbA)
    have hmod : ((a₀ + (ℓ : ℕ) * d : ℕ) : ZMod p) = (b : ZMod p) := by
      push_cast
      rw [ha₀_eq, hd_cast, hb_eq, nsmul_eq_mul]
    have hbound1 : a₀ + (ℓ : ℕ) * d < p := by
      have hℓ_le : (ℓ : ℕ) ≤ t := Nat.le_of_lt_succ ℓ.2
      have hm1 : (ℓ : ℕ) * d ≤ t * N := Nat.mul_le_mul hℓ_le (by omega)
      have hsum : a₀ + (ℓ : ℕ) * d ≤ (t + 1) * N := by
        calc a₀ + (ℓ : ℕ) * d ≤ N + t * N := Nat.add_le_add ha₀_icc.2 hm1
          _ = (t + 1) * N := by ring
      exact lt_of_le_of_lt hsum hp_low
    have hbound2 : b < p := lt_of_le_of_lt hb_icc.2 hNp
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_cast_of_lt hbound1, ZMod.val_cast_of_lt hbound2] at hval
    rwa [hval]
  · let d : ℕ := a₀ - a₁
    have hd_icc : d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hd_cast : -(d : ZMod p) = δ := by
      rw [Nat.cast_sub hgt.le, ha₀_eq, ha₁_eq]
      ring
    have hd_mem : d ∈ embedIntDiff N p T :=
      mem_embedIntDiff_iff.mpr ⟨hd_icc, Or.inr (hd_cast ▸ hδT)⟩
    have hstep : ∀ ℓ : Fin (t + 1), ∃ b ∈ A, b + (ℓ : ℕ) * d = a₀ := by
      intro ℓ
      rcases Finset.mem_image.mp (hx ℓ) with ⟨b, hbA, hb_eq⟩
      have hb_icc := Finset.mem_Icc.mp (hAN hbA)
      have hmod : ((b + (ℓ : ℕ) * d : ℕ) : ZMod p) = (a₀ : ZMod p) := by
        push_cast
        have hneg : ((ℓ : ℕ) : ZMod p) * (d : ZMod p) = -(((ℓ : ℕ) : ZMod p) * δ) := by
          rw [← hd_cast]; ring
        rw [hb_eq, hneg, ha₀_eq, nsmul_eq_mul]
        ring
      have hbound1 : b + (ℓ : ℕ) * d < p := by
        have hℓ_le : (ℓ : ℕ) ≤ t := Nat.le_of_lt_succ ℓ.2
        have hm1 : (ℓ : ℕ) * d ≤ t * N := Nat.mul_le_mul hℓ_le (by omega)
        have hsum : b + (ℓ : ℕ) * d ≤ (t + 1) * N := by
          calc b + (ℓ : ℕ) * d ≤ N + t * N := Nat.add_le_add hb_icc.2 hm1
            _ = (t + 1) * N := by ring
        exact lt_of_le_of_lt hsum hp_low
      have hbound2 : a₀ < p := lt_of_le_of_lt ha₀_icc.2 hNp
      have hval := congrArg ZMod.val hmod
      rw [ZMod.val_cast_of_lt hbound1, ZMod.val_cast_of_lt hbound2] at hval
      exact ⟨b, hbA, hval⟩
    obtain ⟨b_top, hb_topA, hb_top_eq⟩ := hstep ⟨t, Nat.lt_succ_self t⟩
    refine ⟨d, hd_mem, b_top, fun j ↦ ?_⟩
    obtain ⟨b_opp, hb_oppA, hb_opp_eq⟩ := hstep ⟨t - (j : ℕ), by omega⟩
    have hj_le : (j : ℕ) ≤ t := Nat.le_of_lt_succ j.2
    have heq_sum : (b_top + (j : ℕ) * d) + (t - (j : ℕ)) * d = b_opp + (t - (j : ℕ)) * d := by
      calc
        (b_top + (j : ℕ) * d) + (t - (j : ℕ)) * d
          = b_top + ((j : ℕ) + (t - (j : ℕ))) * d := by ring
        _ = b_top + t * d := by rw [Nat.add_sub_of_le hj_le]
        _ = a₀ := hb_top_eq
        _ = b_opp + (t - (j : ℕ)) * d := hb_opp_eq.symm
    have heq : b_top + (j : ℕ) * d = b_opp := Nat.add_right_cancel heq_sum
    rwa [heq]

/-! ### Double-Counting, Permutation Action, and `subsetProb < 3 / 4` -/

private lemma card_powersetCard_filter_mem_le {α : Type*} [DecidableEq α] [Fintype α]
    (M : ℕ) (z : α) :
    #(((Finset.univ : Finset α).powersetCard M).filter (fun T ↦ z ∈ T)) ≤
      (Fintype.card α - 1).choose (M - 1) := by
  let S := ((Finset.univ : Finset α).powersetCard M).filter (fun T ↦ z ∈ T)
  let tgt := ((Finset.univ : Finset α).erase z).powersetCard (M - 1)
  have hmaps : Set.MapsTo (fun T ↦ T.erase z) (S : Set (Finset α)) (tgt : Set (Finset α)) := by
    intro T hT
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hT) with ⟨hTM, hzT⟩
    have hTc : #T = M := (Finset.mem_powersetCard.mp hTM).2
    refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩)
    · exact Finset.erase_subset_erase z (Finset.subset_univ T)
    · rw [Finset.card_erase_of_mem hzT, hTc]
  have hinj : Set.InjOn (fun T ↦ T.erase z) (S : Set (Finset α)) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have hz₁ : z ∈ T₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₁)).2
    have hz₂ : z ∈ T₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)).2
    dsimp only at hEq
    rw [← Finset.insert_erase hz₁, ← Finset.insert_erase hz₂, hEq]
  refine (Finset.card_le_card_of_injOn (fun T ↦ T.erase z) hmaps hinj).trans ?_
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]

private lemma card_bad_embedIntDiff_le {N p M m t : ℕ} [NeZero p]
    (ht : 2 ≤ t) (hN1 : 1 ≤ N) (hp_low : (t + 1) * N < p) (hM1 : 1 ≤ M)
    (hMm : 10 * M ≤ m) :
    15 * #(((Finset.univ : Finset (ZMod p)).powersetCard M).filter
        (fun T ↦ m < #(embedIntDiff N p T))) ≤ p.choose M := by
  let U : Finset (Finset (ZMod p)) := (Finset.univ : Finset (ZMod p)).powersetCard M
  let Bad : Finset (Finset (ZMod p)) := U.filter (fun T ↦ m < #(embedIntDiff N p T))
  have hp3N : 3 * N ≤ p := le_trans (Nat.mul_le_mul_right N (by omega : 3 ≤ t + 1)) hp_low.le
  have hsum_bad : #Bad * (m + 1) ≤ ∑ T ∈ U, #(embedIntDiff N p T) := by
    calc
      #Bad * (m + 1)
        = ∑ _T ∈ Bad, (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ T ∈ Bad, #(embedIntDiff N p T) := Finset.sum_le_sum fun T hT ↦
          (Finset.mem_filter.mp hT).2
      _ ≤ ∑ T ∈ U, #(embedIntDiff N p T) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_double : ∑ T ∈ U, #(embedIntDiff N p T) =
      ∑ d ∈ Finset.Icc 1 N, #(U.filter (fun T ↦ d ∈ embedIntDiff N p T)) := by
    have hL : ∑ T ∈ U, #(embedIntDiff N p T) =
        ∑ T ∈ U, ∑ d ∈ Finset.Icc 1 N, if d ∈ embedIntDiff N p T then 1 else 0 := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [embedIntDiff_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp [hd]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_filter]
  have hfilt_d : ∀ d ∈ Finset.Icc 1 N,
      #(U.filter (fun T ↦ d ∈ embedIntDiff N p T)) ≤ 2 * (p - 1).choose (M - 1) := by
    intro d hd
    have hsub : U.filter (fun T ↦ d ∈ embedIntDiff N p T) ⊆
        U.filter (fun T ↦ (d : ZMod p) ∈ T) ∪ U.filter (fun T ↦ -(d : ZMod p) ∈ T) := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTU, hdT⟩
      rcases (mem_embedIntDiff_iff.mp hdT).2 with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTU, hpos⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTU, hneg⟩)
    have h1 : #(U.filter (fun T ↦ (d : ZMod p) ∈ T)) ≤ (p - 1).choose (M - 1) := by
      simpa [U, ZMod.card] using card_powersetCard_filter_mem_le (α := ZMod p) M (d : ZMod p)
    have h2 : #(U.filter (fun T ↦ -(d : ZMod p) ∈ T)) ≤ (p - 1).choose (M - 1) := by
      simpa [U, ZMod.card] using card_powersetCard_filter_mem_le (α := ZMod p) M (-(d : ZMod p))
    calc
      #(U.filter (fun T ↦ d ∈ embedIntDiff N p T))
        ≤ #(U.filter (fun T ↦ (d : ZMod p) ∈ T) ∪ U.filter (fun T ↦ -(d : ZMod p) ∈ T)) :=
          Finset.card_le_card hsub
      _ ≤ #(U.filter (fun T ↦ (d : ZMod p) ∈ T)) +
            #(U.filter (fun T ↦ -(d : ZMod p) ∈ T)) := Finset.card_union_le _ _
      _ ≤ (p - 1).choose (M - 1) + (p - 1).choose (M - 1) := Nat.add_le_add h1 h2
      _ = 2 * (p - 1).choose (M - 1) := (two_mul _).symm
  have hsum_le : ∑ T ∈ U, #(embedIntDiff N p T) ≤ 2 * N * (p - 1).choose (M - 1) := by
    calc
      ∑ T ∈ U, #(embedIntDiff N p T)
        = ∑ d ∈ Finset.Icc 1 N, #(U.filter (fun T ↦ d ∈ embedIntDiff N p T)) := hsum_double
      _ ≤ ∑ _d ∈ Finset.Icc 1 N, (2 * (p - 1).choose (M - 1)) := Finset.sum_le_sum hfilt_d
      _ = N * (2 * (p - 1).choose (M - 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, smul_eq_mul]
      _ = 2 * N * (p - 1).choose (M - 1) := by ring
  have hchoose_id : p * (p - 1).choose (M - 1) = M * p.choose M := by
    obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rw [hp', hM']
    simpa [Nat.succ_eq_add_one, mul_comm] using Nat.add_one_mul_choose_eq p' M'
  have hmul_p : (30 * N * M) * #Bad ≤ (2 * N * M) * p.choose M := by
    calc
      (30 * N * M) * #Bad = (3 * N) * (10 * M) * #Bad := by ring
      _ ≤ p * (m + 1) * #Bad := Nat.mul_le_mul_right #Bad (Nat.mul_le_mul hp3N (by omega))
      _ = p * (#Bad * (m + 1)) := by ring
      _ ≤ p * (2 * N * (p - 1).choose (M - 1)) :=
          Nat.mul_le_mul_left p (hsum_bad.trans hsum_le)
      _ = 2 * N * (p * (p - 1).choose (M - 1)) := by ring
      _ = (2 * N * M) * p.choose M := by rw [hchoose_id]; ring
  have h2NM : 0 < 2 * N * M := by positivity
  have hmul_p' : (2 * N * M) * (15 * #Bad) ≤ (2 * N * M) * p.choose M := by
    calc
      (2 * N * M) * (15 * #Bad) = (30 * N * M) * #Bad := by ring
      _ ≤ (2 * N * M) * p.choose M := hmul_p
  exact Nat.le_of_mul_le_mul_left hmul_p' h2NM

private def liftIntPermFun (N p : ℕ)
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) (z : ZMod p) : ZMod p :=
  if h1 : z.val ∈ Finset.Icc 1 N then ((π ⟨z.val, h1⟩ : ℕ) : ZMod p)
  else if h2 : p - z.val ∈ Finset.Icc 1 N then -((π ⟨p - z.val, h2⟩ : ℕ) : ZMod p)
  else z

private lemma liftIntPermFun_of_mem {N p : ℕ}
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) {z : ZMod p}
    (h1 : z.val ∈ Finset.Icc 1 N) :
    liftIntPermFun N p π z = ((π ⟨z.val, h1⟩ : ℕ) : ZMod p) := by
  unfold liftIntPermFun
  exact dite_eq_left h1

private lemma liftIntPermFun_of_sub_mem {N p : ℕ}
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) {z : ZMod p}
    (h1 : z.val ∉ Finset.Icc 1 N) (h2 : p - z.val ∈ Finset.Icc 1 N) :
    liftIntPermFun N p π z = -((π ⟨p - z.val, h2⟩ : ℕ) : ZMod p) := by
  unfold liftIntPermFun
  rw [dite_eq_right h1, dite_eq_left h2]

private lemma liftIntPermFun_of_else {N p : ℕ}
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) {z : ZMod p}
    (h1 : z.val ∉ Finset.Icc 1 N) (h2 : p - z.val ∉ Finset.Icc 1 N) :
    liftIntPermFun N p π z = z := by
  unfold liftIntPermFun
  rw [dite_eq_right h1, dite_eq_right h2]

private lemma liftIntPermFun_cancel {N p : ℕ} [NeZero p] (hp2 : 2 * N < p)
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) (z : ZMod p) :
    liftIntPermFun N p π (liftIntPermFun N p π⁻¹ z) = z := by
  have hNp : N < p := by omega
  by_cases h1 : z.val ∈ Finset.Icc 1 N
  · rw [liftIntPermFun_of_mem π⁻¹ h1]
    let a : {a : ℕ // a ∈ Finset.Icc 1 N} := π⁻¹ ⟨z.val, h1⟩
    have ha_lt : (a : ℕ) < p := lt_of_le_of_lt (Finset.mem_Icc.mp a.2).2 hNp
    have hval : ((a : ℕ) : ZMod p).val = (a : ℕ) := ZMod.val_cast_of_lt ha_lt
    have ha_mem : ((a : ℕ) : ZMod p).val ∈ Finset.Icc 1 N := by rw [hval]; exact a.2
    rw [liftIntPermFun_of_mem π ha_mem]
    have hsub : (⟨((a : ℕ) : ZMod p).val, ha_mem⟩ : {x : ℕ // x ∈ Finset.Icc 1 N}) = a :=
      Subtype.ext hval
    have ha_eq : π a = ⟨z.val, h1⟩ := by
      dsimp only [a]
      exact Equiv.apply_symm_apply π ⟨z.val, h1⟩
    rw [hsub, ha_eq, ZMod.natCast_zmod_val]
  · by_cases h2 : p - z.val ∈ Finset.Icc 1 N
    · rw [liftIntPermFun_of_sub_mem π⁻¹ h1 h2]
      let a : {a : ℕ // a ∈ Finset.Icc 1 N} := π⁻¹ ⟨p - z.val, h2⟩
      have ha_icc := Finset.mem_Icc.mp a.2
      have ha_lt : (a : ℕ) < p := lt_of_le_of_lt ha_icc.2 hNp
      have ha_ne0 : ((a : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_cast_of_lt ha_lt, ZMod.val_zero] at hv
        omega
      have : NeZero ((a : ℕ) : ZMod p) := ⟨ha_ne0⟩
      have hw_val : (-((a : ℕ) : ZMod p)).val = p - (a : ℕ) := by
        rw [ZMod.val_neg_of_ne_zero, ZMod.val_cast_of_lt ha_lt]
      have hw_not1 : (-((a : ℕ) : ZMod p)).val ∉ Finset.Icc 1 N := by
        rw [hw_val, Finset.mem_Icc]
        omega
      have hw_sub : p - (-((a : ℕ) : ZMod p)).val = (a : ℕ) := by rw [hw_val]; omega
      have hw_mem2 : p - (-((a : ℕ) : ZMod p)).val ∈ Finset.Icc 1 N := by
        rw [hw_sub]; exact a.2
      rw [liftIntPermFun_of_sub_mem π hw_not1 hw_mem2]
      have hsub :
          (⟨p - (-((a : ℕ) : ZMod p)).val, hw_mem2⟩ : {x : ℕ // x ∈ Finset.Icc 1 N}) = a :=
        Subtype.ext hw_sub
      have ha_eq : π a = ⟨p - z.val, h2⟩ := by
        dsimp only [a]
        exact Equiv.apply_symm_apply π ⟨p - z.val, h2⟩
      rw [hsub, ha_eq]
      have hz_le : z.val ≤ p := (ZMod.val_lt z).le
      rw [Nat.cast_sub hz_le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]
    · rw [liftIntPermFun_of_else π⁻¹ h1 h2, liftIntPermFun_of_else π h1 h2]

private def liftIntPerm (N p : ℕ) [NeZero p] (hp2 : 2 * N < p)
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) : Equiv.Perm (ZMod p) where
  toFun := liftIntPermFun N p π
  invFun := liftIntPermFun N p π⁻¹
  left_inv z := by simpa using liftIntPermFun_cancel hp2 π⁻¹ z
  right_inv z := liftIntPermFun_cancel hp2 π z

private lemma liftIntPerm_natCast {N p : ℕ} [NeZero p] (hp2 : 2 * N < p)
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) {d : ℕ} (hd : d ∈ Finset.Icc 1 N) :
    liftIntPerm N p hp2 π (d : ZMod p) = ((π ⟨d, hd⟩ : ℕ) : ZMod p) := by
  have hd_lt : d < p := lt_of_le_of_lt (Finset.mem_Icc.mp hd).2 (by omega)
  have hval : (d : ZMod p).val = d := ZMod.val_cast_of_lt hd_lt
  have hmem : (d : ZMod p).val ∈ Finset.Icc 1 N := by rw [hval]; exact hd
  change liftIntPermFun N p π (d : ZMod p) = _
  rw [liftIntPermFun_of_mem π hmem]
  have hsub : (⟨(d : ZMod p).val, hmem⟩ : {a : ℕ // a ∈ Finset.Icc 1 N}) = ⟨d, hd⟩ :=
    Subtype.ext hval
  rw [hsub]

private lemma liftIntPerm_neg_natCast {N p : ℕ} [NeZero p] (hp2 : 2 * N < p)
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) {d : ℕ} (hd : d ∈ Finset.Icc 1 N) :
    liftIntPerm N p hp2 π (-(d : ZMod p)) = -((π ⟨d, hd⟩ : ℕ) : ZMod p) := by
  have hd_icc := Finset.mem_Icc.mp hd
  have hd_lt : d < p := lt_of_le_of_lt hd_icc.2 (by omega)
  have hd_ne0 : (d : ZMod p) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_cast_of_lt hd_lt, ZMod.val_zero] at hv
    omega
  have : NeZero (d : ZMod p) := ⟨hd_ne0⟩
  have hval : (-(d : ZMod p)).val = p - d := by
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_cast_of_lt hd_lt]
  have hnot1 : (-(d : ZMod p)).val ∉ Finset.Icc 1 N := by
    rw [hval, Finset.mem_Icc]
    omega
  have hsub_val : p - (-(d : ZMod p)).val = d := by rw [hval]; omega
  have hmem2 : p - (-(d : ZMod p)).val ∈ Finset.Icc 1 N := by rw [hsub_val]; exact hd
  change liftIntPermFun N p π (-(d : ZMod p)) = _
  rw [liftIntPermFun_of_sub_mem π hnot1 hmem2]
  have hsub : (⟨p - (-(d : ZMod p)).val, hmem2⟩ : {a : ℕ // a ∈ Finset.Icc 1 N}) = ⟨d, hd⟩ :=
    Subtype.ext hsub_val
  rw [hsub]

private lemma mem_embedIntDiff_map_liftIntPerm {N p : ℕ} [NeZero p] (hp2 : 2 * N < p)
    (π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}) (T : Finset (ZMod p)) (x : ℕ) :
    x ∈ embedIntDiff N p (T.map (liftIntPerm N p hp2 π).toEmbedding) ↔
      ∃ y ∈ embedIntDiff N p T, ∃ hy : y ∈ Finset.Icc 1 N, (π ⟨y, hy⟩ : ℕ) = x := by
  constructor
  · intro hx
    rcases mem_embedIntDiff_iff.mp hx with ⟨hx_icc, hxT⟩
    let y : ℕ := (π⁻¹ ⟨x, hx_icc⟩ : ℕ)
    have hy_icc : y ∈ Finset.Icc 1 N := (π⁻¹ ⟨x, hx_icc⟩).2
    have hπy : (π ⟨y, hy_icc⟩ : ℕ) = x := by
      have h1 : (⟨y, hy_icc⟩ : {a : ℕ // a ∈ Finset.Icc 1 N}) = π.symm ⟨x, hx_icc⟩ :=
        Subtype.ext rfl
      rw [h1, Equiv.apply_symm_apply]
    refine ⟨y, mem_embedIntDiff_iff.mpr ⟨hy_icc, ?_⟩, hy_icc, hπy⟩
    rcases hxT with hx_pos | hx_neg
    · rcases Finset.mem_map.mp hx_pos with ⟨z, hzT, hz_eq⟩
      have hsymm := congrArg (liftIntPerm N p hp2 π).symm hz_eq
      change (liftIntPerm N p hp2 π).symm ((liftIntPerm N p hp2 π) z) =
        liftIntPerm N p hp2 π⁻¹ (x : ZMod p) at hsymm
      rw [Equiv.symm_apply_apply, liftIntPerm_natCast hp2 π⁻¹ hx_icc] at hsymm
      exact Or.inl (hsymm ▸ hzT)
    · rcases Finset.mem_map.mp hx_neg with ⟨z, hzT, hz_eq⟩
      have hsymm := congrArg (liftIntPerm N p hp2 π).symm hz_eq
      change (liftIntPerm N p hp2 π).symm ((liftIntPerm N p hp2 π) z) =
        liftIntPerm N p hp2 π⁻¹ (-(x : ZMod p)) at hsymm
      rw [Equiv.symm_apply_apply, liftIntPerm_neg_natCast hp2 π⁻¹ hx_icc] at hsymm
      exact Or.inr (hsymm ▸ hzT)
  · rintro ⟨y, hyT, hy_icc, rfl⟩
    have hπy_icc : (π ⟨y, hy_icc⟩ : ℕ) ∈ Finset.Icc 1 N := (π ⟨y, hy_icc⟩).2
    refine mem_embedIntDiff_iff.mpr ⟨hπy_icc, ?_⟩
    rcases (mem_embedIntDiff_iff.mp hyT).2 with hy_pos | hy_neg
    · left
      rw [← liftIntPerm_natCast hp2 π hy_icc]
      exact Finset.mem_map.mpr ⟨(y : ZMod p), hy_pos, rfl⟩
    · right
      rw [← liftIntPerm_neg_natCast hp2 π hy_icc]
      exact Finset.mem_map.mpr ⟨-(y : ZMod p), hy_neg, rfl⟩

private lemma nontrivial_subsetProb_zmod_lt_three_fourths
    {N p t M : ℕ} [NeZero p] {ε : ℝ}
    (ht : 2 ≤ t) (hε : 0 < ε) (hN1 : 1 ≤ N) (hp_low : (t + 1) * N < p)
    (hp_high : p ≤ 2 * (t + 1) * N) (hM1 : 1 ≤ M) (hm : 10 * M < criticalSizeInt N t ε) :
    subsetProb (IsNontrivialIntersective (ZMod p) t (ε / (2 * ((t : ℝ) + 1)))) M < 3 / 4 := by
  classical
  let m : ℕ := criticalSizeInt N t ε - 1
  have hm_lt_crit : m < criticalSizeInt N t ε := by omega
  have hMm : 10 * M ≤ m := by omega
  have hmN : m ≤ N :=
    le_trans (Nat.sub_le _ _) (criticalSizeInt_le_of_pos (by omega : 0 < criticalSizeInt N t ε))
  have hNp : N < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left N (by omega)) hp_low
  have hMp : M ≤ p := by omega
  have hp2 : 2 * N < p := lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega : 2 ≤ t + 1)) hp_low
  let U : Finset (Finset (ZMod p)) := (Finset.univ : Finset (ZMod p)).powersetCard M
  let Bad : Finset (Finset (ZMod p)) := U.filter (fun T ↦ m < #(embedIntDiff N p T))
  let Good : Finset (Finset (ZMod p)) := U.filter (fun T ↦ #(embedIntDiff N p T) ≤ m)
  have hBad_le : 15 * #Bad ≤ p.choose M :=
    card_bad_embedIntDiff_le ht hN1 hp_low hM1 hMm
  have hsplit : #Bad + #Good = p.choose M := by
    have hnot : Good = U.filter (fun T ↦ ¬ m < #(embedIntDiff N p T)) := by
      ext T; simp [Good, not_lt]
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard, Finset.card_univ,
      ZMod.card]
  have hchoose_pos : 0 < p.choose M := Nat.choose_pos hMp
  have hGood_pos : 0 < #Good := by omega
  have hGood_le_ch : (#Good : ℝ) ≤ (p.choose M : ℝ) := by
    exact_mod_cast (by omega : #Good ≤ p.choose M)
  have hGood_prob :
      ((#Good : ℝ)⁻¹ *
        (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ)) ≤
          subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m := by
    have hact : ∀ π : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N}, ∃ ψ : Equiv.Perm ↥Good,
        ∀ i : ↥Good, ∀ x : ℕ, x ∈ embedIntDiff N p (ψ i).1 ↔
          ∃ y ∈ embedIntDiff N p i.1, ∃ hy : y ∈ Finset.Icc 1 N, (π ⟨y, hy⟩ : ℕ) = x := by
      intro π
      have hpres : ∀ π' : Equiv.Perm {a : ℕ // a ∈ Finset.Icc 1 N},
          ∀ T ∈ Good, T.map (liftIntPerm N p hp2 π').toEmbedding ∈ Good := by
        intro π' T hT
        rcases Finset.mem_filter.mp hT with ⟨hTU, hTm⟩
        rcases Finset.mem_powersetCard.mp hTU with ⟨_, hTM⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rwa [Finset.card_map]
        · have hbij : #(embedIntDiff N p (T.map (liftIntPerm N p hp2 π').toEmbedding)) =
              #(embedIntDiff N p T) := by
            refine Finset.card_bij (fun x hx ↦ ((π'⁻¹ ⟨x, (mem_embedIntDiff_iff.mp hx).1⟩ : ℕ)))
              ?_ ?_ ?_
            · intro x hx
              rcases (mem_embedIntDiff_map_liftIntPerm hp2 π' T x).mp hx with ⟨y, hyT, hy_icc, hEq⟩
              have hsub : π'⁻¹ ⟨x, (mem_embedIntDiff_iff.mp hx).1⟩ = ⟨y, hy_icc⟩ := by
                change π'.symm ⟨x, (mem_embedIntDiff_iff.mp hx).1⟩ = ⟨y, hy_icc⟩
                exact (Equiv.symm_apply_eq π').mpr (Subtype.ext hEq.symm)
              simpa [hsub] using hyT
            · intro x₁ hx₁ x₂ hx₂ hEq
              have h1 : (π'⁻¹ ⟨x₁, (mem_embedIntDiff_iff.mp hx₁).1⟩ :
                  {a : ℕ // a ∈ Finset.Icc 1 N}) =
                  π'⁻¹ ⟨x₂, (mem_embedIntDiff_iff.mp hx₂).1⟩ := Subtype.ext hEq
              have h2 := π'.symm.injective h1
              exact congrArg Subtype.val h2
            · intro y hy
              have hy_icc : y ∈ Finset.Icc 1 N := (mem_embedIntDiff_iff.mp hy).1
              let x : ℕ := (π' ⟨y, hy_icc⟩ : ℕ)
              refine ⟨x, (mem_embedIntDiff_map_liftIntPerm hp2 π' T x).mpr
                ⟨y, hy, hy_icc, rfl⟩, ?_⟩
              have hsub : (⟨x, (π' ⟨y, hy_icc⟩).2⟩ : {a : ℕ // a ∈ Finset.Icc 1 N}) =
                  π' ⟨y, hy_icc⟩ := Subtype.ext rfl
              rw [hsub]
              change ((π'.symm (π' ⟨y, hy_icc⟩) : {a : ℕ // a ∈ Finset.Icc 1 N}) : ℕ) = y
              rw [Equiv.symm_apply_apply]
          omega
      let ψ : Equiv.Perm ↥Good :=
        { toFun := fun i ↦ ⟨i.1.map (liftIntPerm N p hp2 π).toEmbedding, hpres π i.1 i.2⟩
          invFun := fun i ↦ ⟨i.1.map (liftIntPerm N p hp2 π⁻¹).toEmbedding, hpres π⁻¹ i.1 i.2⟩
          left_inv := fun i ↦ by
            apply Subtype.ext
            ext z
            simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨w, ⟨u, hu, huw⟩, hwz⟩
              have hcancel : liftIntPerm N p hp2 π⁻¹ (liftIntPerm N p hp2 π u) = u := by
                change liftIntPermFun N p π⁻¹ (liftIntPermFun N p (π⁻¹)⁻¹ u) = u
                exact liftIntPermFun_cancel hp2 π⁻¹ u
              rw [← huw, hcancel] at hwz
              rwa [← hwz]
            · intro hz
              exact ⟨liftIntPerm N p hp2 π z, ⟨z, hz, rfl⟩, by
                change liftIntPermFun N p π⁻¹ (liftIntPermFun N p (π⁻¹)⁻¹ z) = z
                exact liftIntPermFun_cancel hp2 π⁻¹ z⟩
          right_inv := fun i ↦ by
            apply Subtype.ext
            ext z
            simp only [Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨w, ⟨u, hu, huw⟩, hwz⟩
              have hcancel : liftIntPerm N p hp2 π (liftIntPerm N p hp2 π⁻¹ u) = u :=
                liftIntPermFun_cancel hp2 π u
              rw [← huw, hcancel] at hwz
              rwa [← hwz]
            · intro hz
              exact ⟨liftIntPerm N p hp2 π⁻¹ z, ⟨z, hz, rfl⟩,
                liftIntPermFun_cancel hp2 π z⟩ }
      exact ⟨ψ, fun i x ↦ mem_embedIntDiff_map_liftIntPerm hp2 π i.1 x⟩
    have hprob_le := prob_le_subsetProbOn_of_perm_action (Finset.Icc 1 N) (IsIntIntersective N t ε)
      (fun _ _ hST hSU hS ↦ hS.mono hST hSU)
      (by simpa [Nat.card_Icc] using hmN)
      (fun i : ↥Good ↦ embedIntDiff N p i.1)
      (fun i ↦ ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp i.2).2⟩)
      hact
    have hcard_eq1 : Fintype.card ↥Good = #Good := Fintype.card_coe Good
    have hcard_eq2 :
        #(@Finset.filter ↥Good (fun i ↦ IsIntIntersective N t ε (embedIntDiff N p i.1))
            (Classical.decPred _) Finset.univ) =
          #(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) := by
      rw [Finset.filter_congr_decidable]
      refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ hEq
        exact Subtype.ext hEq
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTG, hTP⟩
        exact ⟨⟨T, hTG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTP⟩, rfl⟩
    rwa [hcard_eq1, hcard_eq2] at hprob_le
  have hsub_tot :
      @Finset.filter (Finset (ZMod p))
          (IsNontrivialIntersective (ZMod p) t (ε / (2 * ((t : ℝ) + 1))))
          (Classical.decPred _) U ⊆
        Bad ∪ Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T)) := by
    intro T hT
    rw [Finset.filter_congr_decidable] at hT
    rcases Finset.mem_filter.mp hT with ⟨hTU, hTP⟩
    by_cases hbad : m < #(embedIntDiff N p T)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTU, hbad⟩)
    · have hGoodT : T ∈ Good := Finset.mem_filter.mpr ⟨hTU, not_lt.mp hbad⟩
      have hIntT := isIntIntersective_embedIntDiff ht hε hN1 hp_low hp_high hTP
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hGoodT, hIntT⟩)
  have hcard_tot :
      (#(@Finset.filter (Finset (ZMod p))
          (IsNontrivialIntersective (ZMod p) t (ε / (2 * ((t : ℝ) + 1))))
          (Classical.decPred _) U) : ℝ) ≤
        (#Bad : ℝ) +
          (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_tot).trans (Finset.card_union_le _ _)
  have hch_pos_r : (0 : ℝ) < (p.choose M : ℝ) := Nat.cast_pos.mpr hchoose_pos
  have hGood_pos_r : (0 : ℝ) < (#Good : ℝ) := Nat.cast_pos.mpr hGood_pos
  have hBad_frac : (p.choose M : ℝ)⁻¹ * (#Bad : ℝ) ≤ 1 / 15 := by
    have h1 : (15 : ℝ) * (#Bad : ℝ) ≤ (p.choose M : ℝ) := by exact_mod_cast hBad_le
    rw [inv_mul_eq_div, div_le_iff₀ hch_pos_r]
    linarith
  have hGood_frac :
      (p.choose M : ℝ)⁻¹ *
          (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ) < 1 / 2 := by
    have hlt_half : subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m < 1 / 2 :=
      subsetProbOn_lt_half_of_lt_criticalSizeInt hm_lt_crit
    have hrew :
        (p.choose M : ℝ)⁻¹ *
            (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ) =
          ((#Good : ℝ) / (p.choose M : ℝ)) *
            ((#Good : ℝ)⁻¹ *
              (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ)) := by
      field_simp [hch_pos_r.ne', hGood_pos_r.ne']
    rw [hrew]
    have hratio : (#Good : ℝ) / (p.choose M : ℝ) ≤ 1 := (div_le_one hch_pos_r).mpr hGood_le_ch
    have hprob_nn : 0 ≤ (#Good : ℝ)⁻¹ *
        (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ) := by
      positivity
    calc
      ((#Good : ℝ) / (p.choose M : ℝ)) *
          ((#Good : ℝ)⁻¹ *
            (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ))
        ≤ 1 * ((#Good : ℝ)⁻¹ *
            (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio hprob_nn
      _ = (#Good : ℝ)⁻¹ *
            (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ) :=
          one_mul _
      _ ≤ subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m := hGood_prob
      _ < 1 / 2 := hlt_half
  rw [subsetProb_def, subsetProbOn_def, Finset.card_univ, ZMod.card]
  calc
    (p.choose M : ℝ)⁻¹ *
        (#(@Finset.filter (Finset (ZMod p))
            (IsNontrivialIntersective (ZMod p) t (ε / (2 * ((t : ℝ) + 1))))
            (Classical.decPred _) U) : ℝ)
      ≤ (p.choose M : ℝ)⁻¹ *
          ((#Bad : ℝ) +
            (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ)) := by
          gcongr
    _ = (p.choose M : ℝ)⁻¹ * (#Bad : ℝ) +
          (p.choose M : ℝ)⁻¹ *
            (#(Good.filter (fun T ↦ IsIntIntersective N t ε (embedIntDiff N p T))) : ℝ) := by
          ring
    _ < 1 / 15 + 1 / 2 := add_lt_add_of_le_of_lt hBad_frac hGood_frac
    _ < 3 / 4 := by norm_num

/-! ### Integer Interval Threshold Bounds (`thm:integers`) -/

private lemma coprime_factorial_of_gt {p t : ℕ} (hp : Nat.Prime p) (hgt : t < p) :
    Nat.Coprime p t.factorial := by
  refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have haux : ∀ n : ℕ, n < p → ¬ p ∣ n.factorial := by
    intro n hn
    induction n with
    | zero => simpa [Nat.factorial_zero] using hp.not_dvd_one
    | succ n ih =>
      rw [Nat.factorial_succ]
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · have hle : p ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) h1
        omega
      · exact ih (by omega) h2
  exact haux t hgt hdvd

/-- **Non-vacuity and threshold specification of `criticalSizeInt` for large `N`**: for every
`t ≥ 2` and `ε > 0`, there exists `N₀ ≥ 2` such that for all `N ≥ N₀`, `{1, ..., N}` is
`(t, ε)`-intersective, `criticalSizeInt N t ε ≤ N`, and a uniformly random subset of
`{1, ..., N}` of size `criticalSizeInt N t ε` is `(t, ε)`-intersective with probability at least
`1 / 2`. -/
theorem criticalSizeInt_spec_of_large {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        IsIntIntersective N t ε (Finset.Icc 1 N) ∧
          criticalSizeInt N t ε ≤ N ∧
          (1 / 2 : ℝ) ≤
            subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) (criticalSizeInt N t ε) := by
  classical
  let ε' : ℝ := ε / (2 * ((t : ℝ) + 1))
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨N_spec, hN_spec2, hspec⟩ := criticalSizeNontrivial_spec_of_large.{0} ht hε'
  refine ⟨N_spec, hN_spec2, fun {N} hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  obtain ⟨p, hp_prime, hp_low, hp_high⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ((t + 1) * N) (by positivity)
  have hp_high' : p ≤ 2 * (t + 1) * N := by linarith
  have : NeZero p := ⟨hp_prime.pos.ne'⟩
  have hNp : N < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left N (by omega)) hp_low
  have hp_spec : N_spec ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  obtain ⟨hcrit_le, hcrit_prob⟩ := hspec (G := ZMod p) hp_spec
  have hprob1 :
      (1 / 2 : ℝ) ≤
        subsetProb (IsNontrivialIntersective (ZMod p) t ε') (Fintype.card (ZMod p)) :=
    hcrit_prob.trans (subsetProb_mono_of_monotone
      (fun _ _ hST hS ↦ hS.mono hST) hcrit_le le_rfl)
  have huniv_zmod : IsNontrivialIntersective (ZMod p) t ε' Finset.univ := by
    by_contra hnot
    rw [subsetProb_def, subsetProbOn_def] at hprob1
    have hfilt :
        @Finset.filter (Finset (ZMod p)) (IsNontrivialIntersective (ZMod p) t ε')
          (Classical.decPred _)
          ((Finset.univ : Finset (ZMod p)).powersetCard (Fintype.card (ZMod p))) = ∅ := by
      rw [Finset.filter_congr_decidable, Finset.filter_eq_empty_iff]
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
      have hSeq : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le hSU (by rw [Finset.card_univ, hSc])
      rwa [hSeq]
    rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero] at hprob1
    linarith
  have hemb : IsIntIntersective N t ε (embedIntDiff N p Finset.univ) :=
    isIntIntersective_embedIntDiff ht hε hN1 hp_low hp_high' huniv_zmod
  have hfull : IsIntIntersective N t ε (Finset.Icc 1 N) :=
    hemb.mono (Finset.filter_subset _ _) Subset.rfl
  exact ⟨hfull, criticalSizeInt_le hfull, criticalSizeInt_spec hfull⟩

/-- **Integer interval polylogarithmic threshold bound (`thm:integers`)**: for every `t ≥ 2` and
`ε > 0`, there exist `C > 0` and `N₀ ≥ 2` such that for all `N ≥ N₀`, a uniformly random subset
of `{1, ..., N}` of size `m^*_{t, ε}(N)` is `(t, ε)`-intersective with probability at least `1 / 2`
and `m^*_{t, ε}(N) ≤ C * (log N) ^ (2 * t + 3) * N ^ (1 - 2 / (t + 1))`. -/
theorem int_critical_size_bound {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        (1 / 2 : ℝ) ≤
            subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) (criticalSizeInt N t ε) ∧
          (criticalSizeInt N t ε : ℝ) ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) *
            (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
  let ε' : ℝ := ε / (2 * ((t : ℝ) + 1))
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨N_spec, hN_spec2, hspec⟩ := criticalSizeInt_spec_of_large ht hε
  obtain ⟨c, hc, hSz⟩ := szemeredi_lower_bound.{0} (by omega : 3 ≤ t + 1) hε'
  obtain ⟨C₁, hC₁, N₁, _hN₁8, hsymm_bound⟩ :=
    bound_of_symm_large.{0} ht (c / 16) (by positivity)
  let N₀ : ℕ := max (max N_spec (2 * (t + 1))) (max N₁ (Nat.ceil (8 / c)))
  let mulConst : ℝ := 20 * C₁ * (2 : ℝ) ^ (2 * t + 3) * (2 * ((t : ℝ) + 1))
  let smallConst : ℝ := (10 : ℝ) / (Real.log 2) ^ (2 * t + 3)
  let C : ℝ := max mulConst smallConst
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul_pos : 0 < mulConst := by dsimp only [mulConst]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hmul_pos (le_max_left _ _)
  have hN₀2 : 2 ≤ N₀ :=
    hN_spec2.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, N₀, hN₀2, fun {N} hN_large ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₀2.trans hN_large
  have hN_spec : N_spec ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hN_large)
  obtain ⟨_hfull, hcrit_le, hcrit_prob⟩ := hspec hN_spec
  refine ⟨hcrit_prob, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_ge_log2 : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hlog_pow_pos : 0 < (Real.log (N : ℝ)) ^ (2 * t + 3) :=
    pow_pos (lt_of_lt_of_le hlog2_pos hlog_ge_log2) _
  have hrpow_ge1 : 1 ≤ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have ht3 : (3 : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ t + 1)
    have hdiv : 2 / ((t : ℝ) + 1) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht3
    exact Real.one_le_rpow hN1 (by linarith)
  by_cases hm11 : 11 ≤ criticalSizeInt N t ε
  · have hN_2t : 2 * (t + 1) ≤ N :=
      (le_max_right N_spec _).trans ((le_max_left _ _).trans hN_large)
    have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN_large)
    have hN_ceil : Nat.ceil (8 / c) ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hN_large)
    obtain ⟨p, hp_prime, hp_low, hp_high⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((t + 1) * N) (by positivity)
    have hp_high' : p ≤ 2 * (t + 1) * N := by linarith
    have hp_pos : 0 < p := hp_prime.pos
    have : NeZero p := ⟨hp_pos.ne'⟩
    have hp_cop : Nat.Coprime (Fintype.card (ZMod p)) t.factorial := by
      rw [ZMod.card]
      exact coprime_factorial_of_gt hp_prime (by nlinarith)
    have hNp : N < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left N (by omega)) hp_low
    have hp_N₁ : N₁ ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
    have hG8 : 8 / c ≤ (Fintype.card (ZMod p) : ℝ) := by
      rw [ZMod.card]
      have h1 : 8 / c ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_ceil)
      exact h1.trans (by exact_mod_cast hNp.le)
    let M : ℕ := (criticalSizeInt N t ε - 1) / 10
    have hM1 : 1 ≤ M := by omega
    have h10M : 10 * M < criticalSizeInt N t ε := by omega
    have hMp : M ≤ Fintype.card (ZMod p) := by
      rw [ZMod.card]
      omega
    have hprob := nontrivial_subsetProb_zmod_lt_three_fourths (p := p)
      ht hε (by omega : 1 ≤ N) hp_low hp_high' hM1 h10M
    have hprob' :
        subsetProb (IsNontrivialIntersective (ZMod p) ((t + 1) - 1) ε') M < 3 / 4 := by
      simpa only [Nat.add_sub_cancel] using hprob
    have houtlaw := outlaw_of_nontrivial_subsetProb_lt_three_fourths hM1 hMp
      (by omega : 1 ≤ t + 1) hc hG8 hSz hprob'
    have hsymm := symmetrization_ineq hM1 (by positivity : 0 < c / 8) houtlaw
    have hsymm' :
        c / 16 ≤ ((Fintype.card (ZMod p) : ℝ) ^ M * (2 : ℝ) ^ M)⁻¹ *
          ∑ D : Fin M → ZMod p, ∑ σ : Fin M → Bool,
            (Finset.univ : Finset (Finset (ZMod p))).sup' ⟨∅, Finset.mem_univ _⟩
              (fun A ↦ |((M : ℝ) * (Fintype.card (ZMod p) : ℝ))⁻¹ *
                ∑ i : Fin M, ∑ x : ZMod p, (if σ i then (1 : ℝ) else -1) *
                  ∏ ℓ : Fin (t + 1), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|) := by
      simpa only [show (c / 8) / 2 = c / 16 by ring] using hsymm
    have hM_bound := hsymm_bound hp_N₁ hp_cop hM1 hMp hsymm'
    rw [ZMod.card] at hM_bound
    have hcrit_M : (criticalSizeInt N t ε : ℝ) ≤ 20 * (M : ℝ) := by
      have hnat : criticalSizeInt N t ε ≤ 20 * M := by omega
      exact_mod_cast hnat
    have hlog_p : Real.log (p : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h2tN : (2 * ((t : ℝ) + 1)) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
        have h2t_r : 2 * ((t : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN_2t
        exact mul_le_mul_of_nonneg_right h2t_r hN_pos.le
      have hp_sq : (p : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hp_r : (p : ℝ) ≤ 2 * ((t : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hp_high'
        linarith [show (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) by ring]
      calc
        Real.log (p : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
          Real.log_le_log (by exact_mod_cast hp_pos) hp_sq
        _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_p_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog_pow_p :
        (Real.log (p : ℝ)) ^ (2 * t + 3) ≤
          (2 : ℝ) ^ (2 * t + 3) * (Real.log (N : ℝ)) ^ (2 * t + 3) := by
      calc
        (Real.log (p : ℝ)) ^ (2 * t + 3)
          ≤ (2 * Real.log (N : ℝ)) ^ (2 * t + 3) := pow_le_pow_left₀ hlog_p_nn hlog_p _
        _ = (2 : ℝ) ^ (2 * t + 3) * (Real.log (N : ℝ)) ^ (2 * t + 3) := mul_pow _ _ _
    have hexp_nn : 0 ≤ 1 - 2 / ((t : ℝ) + 1) := by
      have ht3 : (3 : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ t + 1)
      have hdiv : 2 / ((t : ℝ) + 1) ≤ 2 / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht3
      linarith
    have hexp_le1 : 1 - 2 / ((t : ℝ) + 1) ≤ 1 := sub_le_self 1 (by positivity)
    have h2t_ge1 : (1 : ℝ) ≤ 2 * ((t : ℝ) + 1) := by
      have ht3 : (3 : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ t + 1)
      linarith
    have hrpow_p :
        (p : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) ≤
          (2 * ((t : ℝ) + 1)) * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
      have hp_r : (p : ℝ) ≤ 2 * ((t : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hp_high'
      calc
        (p : ℝ) ^ (1 - 2 / ((t : ℝ) + 1))
          ≤ (2 * ((t : ℝ) + 1) * (N : ℝ)) ^ (1 - 2 / ((t : ℝ) + 1)) :=
            Real.rpow_le_rpow (by exact_mod_cast hp_pos.le) hp_r hexp_nn
        _ = (2 * ((t : ℝ) + 1)) ^ (1 - 2 / ((t : ℝ) + 1)) *
              (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) :=
            Real.mul_rpow (by positivity) hN_pos.le
        _ ≤ (2 * ((t : ℝ) + 1)) ^ (1 : ℝ) * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by gcongr
        _ = (2 * ((t : ℝ) + 1)) * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by rw [Real.rpow_one]
    have hmul_le_C : mulConst ≤ C := le_max_left _ _
    calc
      (criticalSizeInt N t ε : ℝ) ≤ 20 * (M : ℝ) := hcrit_M
      _ ≤ 20 * (C₁ * (Real.log (p : ℝ)) ^ (2 * t + 3) *
            (p : ℝ) ^ (1 - 2 / ((t : ℝ) + 1))) := by gcongr
      _ ≤ 20 * (C₁ * ((2 : ℝ) ^ (2 * t + 3) * (Real.log (N : ℝ)) ^ (2 * t + 3)) *
            ((2 * ((t : ℝ) + 1)) * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)))) := by gcongr
      _ = mulConst * (Real.log (N : ℝ)) ^ (2 * t + 3) *
            (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by dsimp only [mulConst]; ring
      _ ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) *
            (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by gcongr
  · have hlog_pow_ge2 : (Real.log 2) ^ (2 * t + 3) ≤ (Real.log (N : ℝ)) ^ (2 * t + 3) :=
      pow_le_pow_left₀ hlog2_pos.le hlog_ge_log2 _
    have hm10_r : (criticalSizeInt N t ε : ℝ) ≤ 10 := by
      exact_mod_cast (by omega : criticalSizeInt N t ε ≤ 10)
    have hsmall_le : smallConst ≤ C := le_max_right _ _
    calc
      (criticalSizeInt N t ε : ℝ) ≤ 10 := hm10_r
      _ = smallConst * (Real.log 2) ^ (2 * t + 3) * 1 := by
          dsimp only [smallConst]; field_simp [(pow_pos hlog2_pos (2 * t + 3)).ne']
      _ ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
          gcongr

/-- **Little-o asymptotic form (`thm:integers`)**: for every `t ≥ 2`, `ε > 0`, and `δ > 0`,
`m^*_{t, ε}(N) = o(N ^ (1 - 2 / (t + 1) + δ))` as `N → ∞`. -/
theorem int_critical_size_isLittleO {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun N : ℕ ↦ (criticalSizeInt N t ε : ℝ)) =o[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1) + δ) := by
  obtain ⟨C, hC, N₀, hN₀2, hbound⟩ := int_critical_size_bound ht hε
  refine Asymptotics.isLittleO_iff.mpr fun {c} hc ↦ ?_
  have hc' : 0 < c / C := div_pos hc hC
  have ho := (isLittleO_log_rpow_rpow_atTop ((2 * t + 3 : ℕ) : ℝ) hδ).bound hc'
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp ho
  refine Filter.eventually_atTop.mpr ⟨max N₀ (Nat.ceil R), fun N hN ↦ ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := hN₀2.trans hNN₀
  have hNR : R ≤ (N : ℝ) :=
    (Nat.le_ceil R).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hR_N := hR (N : ℝ) hNR
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _), Real.rpow_natCast,
    Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hR_N
  have hC_log : C * (Real.log (N : ℝ)) ^ (2 * t + 3) ≤ c * (N : ℝ) ^ δ := by
    have h1 := mul_le_mul_of_nonneg_left hR_N hC.le
    rwa [← mul_assoc, mul_div_cancel₀ c hC.ne'] at h1
  have hrpow_nn : 0 ≤ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) :=
    Real.rpow_nonneg hN_pos.le _
  have hrpow_sum : (N : ℝ) ^ δ * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) =
      (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1) + δ) := by
    rw [← Real.rpow_add hN_pos, add_comm]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  calc
    (criticalSizeInt N t ε : ℝ)
      ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) :=
        (hbound hNN₀).2
    _ ≤ (c * (N : ℝ) ^ δ) * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_right hC_log hrpow_nn
    _ = c * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1) + δ) := by rw [mul_assoc, hrpow_sum]

/-- **Eventually `1`-constant bound (`thm:integers`)**: for every `t ≥ 2`, `ε > 0`, and `δ > 0`,
for all sufficiently large `N`, `criticalSizeInt N t ε` achieves subset probability at least
`1 / 2` and `m^*_{t, ε}(N) ≤ N ^ (1 - 2 / (t + 1) + δ)`. -/
theorem eventually_int_critical_size_le_rpow_add {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ≤
          subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) (criticalSizeInt N t ε) ∧
        (criticalSizeInt N t ε : ℝ) ≤ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1) + δ) := by
  obtain ⟨N_spec, _, hspec⟩ := criticalSizeInt_spec_of_large ht hε
  have hprob_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ≤
        subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) (criticalSizeInt N t ε) :=
    Filter.eventually_atTop.mpr ⟨N_spec, fun _ hN ↦ (hspec hN).2.2⟩
  have hb := (int_critical_size_isLittleO ht hε hδ).bound zero_lt_one
  refine (hprob_ev.and hb).mono fun N ⟨hprob, hN⟩ ↦ ⟨hprob, ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), one_mul] at hN
  exact hN

/-- **Shifted-exponent integer threshold bound (`thm:integers`)**: for every `t ≥ 2`, `ε > 0`, and
`δ > 0`, there exist `C > 0` and `N₀ ≥ 2` such that for all `N ≥ N₀`, a uniformly random subset
of `{1, ..., N}` of size `m^*_{t, ε}(N)` is `(t, ε)`-intersective with probability at least `1 / 2`
and `m^*_{t, ε}(N) ≤ C * N ^ (1 - 2 / (t + 1) + δ)`. -/
theorem int_critical_size_pow_add {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N →
        (1 / 2 : ℝ) ≤
            subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) (criticalSizeInt N t ε) ∧
          (criticalSizeInt N t ε : ℝ) ≤ C * (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1) + δ) := by
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp (eventually_int_critical_size_le_rpow_add ht hε hδ)
  refine ⟨1, zero_lt_one, max 2 N₁, le_max_left _ _, fun {N} hN ↦ ?_⟩
  obtain ⟨hprob, hle⟩ := hN₁ N ((le_max_right _ _).trans hN)
  exact ⟨hprob, by simpa only [one_mul] using hle⟩

end Papers.arxiv_2304_03234
