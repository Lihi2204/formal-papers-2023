module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v3),
   https://arxiv.org/abs/2304.03234v3, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2304_03234.Defs

import PaperLib.Combinatorics.Additive.CoprimeProgressionRemoval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to Sign Averages and the Cauchy–Schwarz Trick

Formalizes Sections 3.1 and 3.2 of Briët–Castro-Silva (`arXiv:2304.03234v3`), reducing the failure
of random `m`-element difference sequences to be `(k - 1, ε)`-intersective to sign-average
correlation bounds over `{-1, 1} ^ G`, and applying the Cauchy–Schwarz trick for odd `k`:

1. **Szemerédi lower bound and outlaw discrepancy**: uniform density
   lower bound `szemeredi_lower_bound` on `LambdaG k A` via coprime-minor progression removal, and
   discrepancy lower bounds `outlaw_of_seq_failure`, `outlaw_of_nontrivial_subsetProb_lt_half`, and
   `outlaw_of_subsetProb_lt_half`.
2. **Symmetrization**: Rademacher symmetrization `symmetrization_ineq`
   replacing `LambdaD k D A - LambdaG k A` with signed `k`-AP counts.
3. **Multilinearity to `{-1, 1}^G`**: sign indicator `signZ`, linear-correlation
   forms `xorForm` and `xorFormNonzero`, coprime progression injectivity
   `inj_arithProg_of_coprime`, multilinearity averaging `prod_ind_eq_avg_signZ`, and the sign-form
   reductions `xorFormNonzero_ge_of_symm` and `xorForm_ge_of_symm`.
4. **Cauchy–Schwarz trick**: `cauchy_schwarz_trick`, producing a bipartition
   `Fin m = L ∪ R` with a bilinear sign-correlation lower bound.

## Main declarations

* `szemeredi_lower_bound`: uniform Varnavides-type lower bound `c ≤ LambdaG k A` for `|A| ≥ ε |G|`.
* `outlaw_of_seq_failure`, `outlaw_of_nontrivial_subsetProb_lt_half`,
  `outlaw_of_subsetProb_lt_half`: discrepancy lower bounds when random difference sets fail to be
  intersective with probability `> 1 / 2`.
* `symmetrization_ineq`: Rademacher symmetrization of the discrepancy average.
* `signZ`, `signZ_def`, `signZ_sq`, `signZ_abs`: `{-1, 1}`-valued sign encoding of `G → Bool`.
* `xorForm`, `xorForm_def`, `xorFormNonzero`, `xorFormNonzero_def`: multilinear sign-correlation
  forms over all differences and over nonzero differences.
* `inj_arithProg_of_coprime`, `prod_ind_eq_avg_signZ`: injectivity of nonzero `k`-APs under
  coprime `|G|` and exact multilinearity representation over `G → Bool`.
* `xorFormNonzero_ge_of_symm`, `xorForm_ge_of_symm`: reduction from `A ⊆ G` to `Z : G → Bool`.
* `cauchy_schwarz_trick`: bipartition `L ∪ R` and bilinear correlation bound for `m ≥ 2 / c ^ 2`.

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v3` (`random_szemeredi.tex`): Section 3.1–3.2 (pp. 8–11,
  lines 514–645).

## Formalization Notes

None in this reduction module.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2304_03234

/-! ### Helper Identities for Indicators and Zero-Difference Frequency -/

private lemma prod_ind_eq_ite {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (A : Finset G) (x d : G) :
    (∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0) =
      if ∀ ℓ : Fin k, x + (ℓ : ℕ) • d ∈ A then 1 else 0 := by
  by_cases h : ∀ ℓ : Fin k, x + (ℓ : ℕ) • d ∈ A
  · simp [h]
  · push Not at h
    rcases h with ⟨ℓ₀, hℓ₀⟩
    have hnot : ¬ ∀ ℓ : Fin k, x + (ℓ : ℕ) • d ∈ A := fun hall ↦ hℓ₀ (hall ℓ₀)
    rw [Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [hℓ₀])]
    simp [hnot]

private lemma avg_zero_diff_frac {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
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
          ext j
          dsimp only
          split_ifs with hj
          · rw [hj]
          · rfl
        right_inv := fun p ↦ by
          refine Prod.ext (by simp) ?_
          ext j
          simp [j.2] }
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

private lemma avg_zero_diff_frac_sign {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 1 ≤ m) :
    ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G, ∑ _σ : Fin m → Bool,
        ((#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ)) =
      (Fintype.card G : ℝ)⁻¹ := by
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hg_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hrew :
      ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
          ((2 : ℝ) ^ m *
            ∑ D : Fin m → G, (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ)) =
        ((Fintype.card G : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ) := by
    field_simp [hg_pos.ne', h2m_pos.ne']
  rw [hrew]
  exact avg_zero_diff_frac hm

private lemma abs_sum_zero_coord_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm : 1 ≤ m) (D : Fin m → G) (σ : Fin m → Bool)
    (f : Fin m → G → Fin k → ℝ) (hf : ∀ i x ℓ, |f i x ℓ| ≤ 1) :
    ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
        |∑ i : Fin m, if D i = 0 then
            ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, f i x ℓ
          else 0| ≤
      (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hg_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hsum_abs :
      |∑ i : Fin m, if D i = 0 then
          ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, f i x ℓ
        else 0| ≤
        (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) * (Fintype.card G : ℝ) := by
    calc
      |∑ i : Fin m, if D i = 0 then
          ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, f i x ℓ
        else 0|
        ≤ ∑ i : Fin m, |if D i = 0 then
            ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, f i x ℓ
          else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, if D i = 0 then (Fintype.card G : ℝ) else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : D i = 0
          · simp only [hi, ↓reduceIte]
            calc
              |∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, f i x ℓ|
                ≤ ∑ x : G, |(if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, f i x ℓ| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _x : G, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  rw [abs_mul, Finset.abs_prod]
                  have hs1 : |if σ i then (1 : ℝ) else -1| = 1 := by cases σ i <;> simp
                  have hp1 : (∏ ℓ : Fin k, |f i x ℓ|) ≤ 1 :=
                    Finset.prod_le_one₀ (fun ℓ _ ↦ abs_nonneg _) (fun ℓ _ ↦ hf i x ℓ)
                  rw [hs1, one_mul]
                  exact hp1
              _ = (Fintype.card G : ℝ) := by simp
          · simp [hi]
      _ = (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) * (Fintype.card G : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
  calc
    ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
        |∑ i : Fin m, if D i = 0 then
            ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, f i x ℓ
          else 0|
      ≤ ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
          ((#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) * (Fintype.card G : ℝ)) := by
        gcongr
    _ = (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ) := by
        field_simp [hm_pos.ne', hg_pos.ne']

/-! ### Szemerédi Lower Bound and Outlaw Discrepancy -/

/-- **Uniform Szemerédi lower bound**: for every `k ≥ 3` and `ε > 0`, there exists
`c > 0` such that in every finite additive abelian group `G`, any subset `A ⊆ G` of density at
least `ε` satisfies `c ≤ LambdaG k A`. -/
theorem szemeredi_lower_bound.{u} {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
        ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) → c ≤ LambdaG k A := by
  obtain ⟨c, hc, hbound⟩ := AddCommGroup.exists_card_arithProg_ge.{u} hk hε
  refine ⟨c, hc, fun {G} _ _ _ A hA ↦ ?_⟩
  have hcard_eq :
      (#{p : G × G | ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A} : ℝ) =
        ∑ d : G, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [prod_ind_eq_ite]
    split_ifs <;> simp
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by
    have hg : 0 < Fintype.card G := Fintype.card_pos
    positivity
  have hcount : c * (Fintype.card G : ℝ) ^ 2 ≤
      ∑ d : G, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0 := by
    rw [← hcard_eq]
    exact hbound A hA
  rw [LambdaG_def]
  calc
    c = ((Fintype.card G : ℝ) ^ 2)⁻¹ * (c * (Fintype.card G : ℝ) ^ 2) := by
          field_simp [hG_pos.ne']
    _ ≤ ((Fintype.card G : ℝ) ^ 2)⁻¹ *
          ∑ d : G, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0 := by
          gcongr

/-- **Outlaw discrepancy from sequence failure**: if every `ε`-dense subset `A ⊆ G`
satisfies `c ≤ LambdaG k A` and strictly more than half of sequences `D : Fin m → G` admit an
`ε`-dense subset avoiding `k`-APs with differences in `D`, then the average discrepancy is at
least `c / 2`. -/
theorem outlaw_of_seq_failure {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm : 1 ≤ m) {ε c : ℝ} (hc : 0 < c)
    (hSz : ∀ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) → c ≤ LambdaG k A)
    (hfail : (1 / 2 : ℝ) <
      ((Fintype.card G : ℝ) ^ m)⁻¹ *
        (#(@Finset.filter (Fin m → G)
          (fun D ↦ ∃ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) ∧ LambdaD k D A = 0)
          (Classical.decPred _) Finset.univ) : ℝ)) :
    c / 2 ≤ ((Fintype.card G : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G,
        (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
          (fun A ↦
            |LambdaD k D A -
              ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|) := by
  let P : (Fin m → G) → Prop :=
    fun D ↦ ∃ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) ∧ LambdaD k D A = 0
  let bad : Finset (Fin m → G) :=
    @Finset.filter (Fin m → G) P (Classical.decPred _) Finset.univ
  let f : (Fin m → G) → ℝ := fun D ↦
    (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
      (fun A ↦
        |LambdaD k D A - ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|)
  have hf_nonneg : ∀ D : Fin m → G, 0 ≤ f D := fun D ↦
    Finset.le_sup'_of_le _ (Finset.mem_univ ∅) (abs_nonneg _)
  have hf_bad : ∀ D ∈ bad, c ≤ f D := by
    intro D hD
    have hPD : P D := ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ D).mp hD).2
    rcases hPD with ⟨A, hA, hD0⟩
    have hcA : c ≤ LambdaG k A := hSz A hA
    have hexp : ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A = LambdaG k A :=
      expectation_LambdaD_eq_LambdaG hm k A
    have hval :
        c ≤ |LambdaD k D A - ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A| := by
      rw [hD0, hexp, zero_sub, abs_neg, abs_of_nonneg (le_trans hc.le hcA)]
      exact hcA
    dsimp only [f]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ A) hval
  have hsum_ge : (#bad : ℝ) * c ≤ ∑ D : Fin m → G, f D := by
    calc
      (#bad : ℝ) * c = ∑ _D ∈ bad, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ D ∈ bad, f D := Finset.sum_le_sum fun D hD ↦ hf_bad D hD
      _ ≤ ∑ D : Fin m → G, f D :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) fun D _ _ ↦ hf_nonneg D
  calc
    c / 2 = (1 / 2 : ℝ) * c := by ring
    _ ≤ (((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ)) * c :=
        mul_le_mul_of_nonneg_right hfail.le hc.le
    _ = ((Fintype.card G : ℝ) ^ m)⁻¹ * ((#bad : ℝ) * c) := by ring
    _ ≤ ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, f D := by gcongr

private lemma seq_not_prob_gt_half {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (P : Finset G → Prop) (hP : Monotone P) {m : ℕ} (hm : m ≤ Fintype.card G)
    (hprob : subsetProb P m < 1 / 2) :
    (1 / 2 : ℝ) <
      ((Fintype.card G : ℝ) ^ m)⁻¹ *
        (#(@Finset.filter (Fin m → G) (fun D ↦ ¬ P (Finset.image D Finset.univ))
          (Classical.decPred _) Finset.univ) : ℝ) := by
  have hseq := seqProb_le_subsetProb P hP hm
  have hgood_lt :
      ((Fintype.card G : ℝ) ^ m)⁻¹ *
        (#(@Finset.filter (Fin m → G) (fun D ↦ P (Finset.image D Finset.univ))
          (Classical.decPred _) Finset.univ) : ℝ) < 1 / 2 := by
    have hcard : (Fintype.card (Fin m → G) : ℝ) = (Fintype.card G : ℝ) ^ m := by simp
    rw [hcard] at hseq
    exact lt_of_le_of_lt hseq hprob
  let Q : (Fin m → G) → Prop := fun D ↦ P (Finset.image D Finset.univ)
  let good : Finset (Fin m → G) := @Finset.filter (Fin m → G) Q (Classical.decPred _) Finset.univ
  let bad : Finset (Fin m → G) :=
    @Finset.filter (Fin m → G) (fun D ↦ ¬ Q D) (Classical.decPred _) Finset.univ
  have hsplit : (#good : ℝ) + (#bad : ℝ) = (Fintype.card G : ℝ) ^ m := by
    have h := @Finset.card_filter_add_card_filter_not (Fin m → G) Finset.univ Q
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
  change (1 / 2 : ℝ) < ((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ)
  linarith

/-- **Outlaw discrepancy from nontrivial intersectivity threshold**: when
`subsetProb (IsNontrivialIntersective G (k - 1) ε) m < 1 / 2` and `4 / c ≤ |G|`, the average
discrepancy over `D : Fin m → G` is at least `c / 4`. -/
theorem outlaw_of_nontrivial_subsetProb_lt_half
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ Fintype.card G) (hk : 1 ≤ k)
    {ε c : ℝ} (hc : 0 < c) (hG : 4 / c ≤ (Fintype.card G : ℝ))
    (hSz : ∀ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) → c ≤ LambdaG k A)
    (hprob : subsetProb (IsNontrivialIntersective G (k - 1) ε) m < 1 / 2) :
    c / 4 ≤ ((Fintype.card G : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G,
        (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
          (fun A ↦
            |LambdaD k D A -
              ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|) := by
  let P : (Fin m → G) → Prop :=
    fun D ↦ IsNontrivialIntersective G (k - 1) ε (Finset.image D Finset.univ)
  let bad : Finset (Fin m → G) :=
    @Finset.filter (Fin m → G) (fun D ↦ ¬ P D) (Classical.decPred _) Finset.univ
  have hbad_gt : (1 / 2 : ℝ) < ((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ) :=
    seq_not_prob_gt_half (IsNontrivialIntersective G (k - 1) ε)
      (fun _ _ hST hS ↦ hS.mono hST) hm_le hprob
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
        · have hite : (if D i = 0 then (Fintype.card G : ℝ) else 0) = (Fintype.card G : ℝ) := by
            simp [hi0]
          rw [hite]
          calc
            (∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0)
              ≤ ∑ _x : G, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦
                Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
                  (fun _ _ ↦ by split_ifs <;> norm_num)
            _ = (Fintype.card G : ℝ) := by simp
        · simp only [hi0, ↓reduceIte]
          have hno : ¬ HasArithProgOfDiff k A (D i) := by
            intro hAP
            have hnt : HasNontrivialArithProgOfDiff k A (D i) :=
              (hasNontrivialArithProgOfDiff_def k A (D i)).mpr ⟨hi0, hAP⟩
            exact hnoAP (D i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hnt
          have hzero : ∀ x : G,
              (∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) = 0 := by
            intro x; rw [prod_ind_eq_ite]
            have hnot : ¬ ∀ ℓ : Fin k, x + (ℓ : ℕ) • D i ∈ A :=
              fun h ↦ hno ((hasArithProgOfDiff_def k A (D i)).mpr ⟨x, h⟩)
            simp [hnot]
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
    avg_zero_diff_frac hm_pos
  have hinv_G : (Fintype.card G : ℝ)⁻¹ ≤ c / 4 := by
    have hmul : 4 ≤ c * (Fintype.card G : ℝ) := (div_le_iff₀' hc).mp hG
    rw [inv_eq_one_div, div_le_div_iff₀ hg_pos_r (by norm_num)]
    linarith
  have hterm1 : c / 2 ≤ (((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ)) * c := by
    calc
      c / 2 = (1 / 2 : ℝ) * c := by ring
      _ ≤ (((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ)) * c :=
        mul_le_mul_of_nonneg_right hbad_gt.le hc.le
  calc
    c / 4 = c / 2 - c / 4 := by ring
    _ ≤ (((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ)) * c - (Fintype.card G : ℝ)⁻¹ :=
        sub_le_sub hterm1 hinv_G
    _ = ((Fintype.card G : ℝ) ^ m)⁻¹ * ((#bad : ℝ) * c - ∑ D : Fin m → G, z D) := by
        rw [← havg_z]; ring
    _ ≤ ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, f D := by gcongr

/-- **Outlaw discrepancy from intersectivity threshold**: when
`subsetProb (IsIntersective G (k - 1) ε) m < 1 / 2`, the average discrepancy over
`D : Fin m → G` is at least `c / 2`. -/
theorem outlaw_of_subsetProb_lt_half
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ Fintype.card G) (hk : 1 ≤ k)
    {ε c : ℝ} (hc : 0 < c)
    (hSz : ∀ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) → c ≤ LambdaG k A)
    (hprob : subsetProb (IsIntersective G (k - 1) ε) m < 1 / 2) :
    c / 2 ≤ ((Fintype.card G : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G,
        (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
          (fun A ↦
            |LambdaD k D A -
              ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|) := by
  let P : (Fin m → G) → Prop :=
    fun D ↦ IsIntersective G (k - 1) ε (Finset.image D Finset.univ)
  let Q : (Fin m → G) → Prop :=
    fun D ↦ ∃ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) ∧ LambdaD k D A = 0
  let bad : Finset (Fin m → G) :=
    @Finset.filter (Fin m → G) (fun D ↦ ¬ P D) (Classical.decPred _) Finset.univ
  let fail : Finset (Fin m → G) :=
    @Finset.filter (Fin m → G) Q (Classical.decPred _) Finset.univ
  have hbad_gt : (1 / 2 : ℝ) < ((Fintype.card G : ℝ) ^ m)⁻¹ * (#bad : ℝ) :=
    seq_not_prob_gt_half (IsIntersective G (k - 1) ε)
      (fun _ _ hST hS ↦ hS.mono hST) hm_le hprob
  have hsub : bad ⊆ fail := by
    intro D hD
    have hnotP : ¬ P D := ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ D).mp hD).2
    dsimp only [P] at hnotP
    rw [isIntersective_def] at hnotP
    push Not at hnotP
    rcases hnotP with ⟨A, hA, hnoAP⟩
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    rw [hk1] at hnoAP
    have hLD : LambdaD k D A = 0 := by
      rw [LambdaD_eq_zero_iff]
      intro i
      exact hnoAP (D i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ D).mpr
      ⟨Finset.mem_univ _, ⟨A, hA, hLD⟩⟩
  have hpow_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ m := by
    have hg : 0 < Fintype.card G := Fintype.card_pos
    positivity
  have hfail : (1 / 2 : ℝ) < ((Fintype.card G : ℝ) ^ m)⁻¹ * (#fail : ℝ) := by
    have hcard_le : (#bad : ℝ) ≤ (#fail : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact lt_of_lt_of_le hbad_gt (by gcongr)
  exact outlaw_of_seq_failure hm_pos hc hSz hfail

/-! ### Symmetrization -/

/-- **Rademacher symmetrization**: replaces the centered discrepancy average
over `D : Fin m → G` by the signed average over `D : Fin m → G` and `σ : Fin m → Bool`. -/
theorem symmetrization_ineq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (h : c ≤ ((Fintype.card G : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G,
        (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
          (fun A ↦
            |LambdaD k D A -
              ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|)) :
    c / 2 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
          (fun A ↦ |((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
            ∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
              ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|) := by
  let N : ℝ := (Fintype.card G : ℝ)
  let M : ℝ := N ^ m
  have hN_pos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := G)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let U : Finset (Finset G) := Finset.univ
  let hU : U.Nonempty := ⟨∅, Finset.mem_univ _⟩
  let Λ : G → Finset G → ℝ := fun d A ↦
    ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0
  let S : (Fin m → G) → (Fin m → Bool) → Finset G → ℝ := fun D σ A ↦
    ((m : ℝ) * N)⁻¹ * ∑ i : Fin m, ∑ x : G,
      (if σ i then (1 : ℝ) else -1) *
        ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0
  have hLambdaD_sub : ∀ D D' : Fin m → G, ∀ σ : Fin m → Bool, ∀ A : Finset G,
      ((m : ℝ) * N)⁻¹ * ∑ i : Fin m,
        (if σ i then (1 : ℝ) else -1) * (Λ (D i) A - Λ (D' i) A) = S D σ A - S D' σ A := by
    intro D D' σ A
    dsimp only [S, Λ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  have hstep1 : ∀ D : Fin m → G,
      U.sup' hU (fun A ↦ |LambdaD k D A - M⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|) ≤
        M⁻¹ * ∑ D' : Fin m → G, U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|) := by
    intro D
    refine Finset.sup'_le hU _ fun A _ ↦ ?_
    have hrew :
        LambdaD k D A - M⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A =
          M⁻¹ * ∑ D' : Fin m → G, (LambdaD k D A - LambdaD k D' A) := by
      have hconst : ∑ _D' : Fin m → G, LambdaD k D A = M * LambdaD k D A := by
        simp [M, N]
      rw [Finset.sum_sub_distrib, hconst, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne',
        one_mul]
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    calc
      M⁻¹ * |∑ D' : Fin m → G, (LambdaD k D A - LambdaD k D' A)|
        ≤ M⁻¹ * ∑ D' : Fin m → G, |LambdaD k D A - LambdaD k D' A| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ M⁻¹ * ∑ D' : Fin m → G, U.sup' hU (fun B ↦ |LambdaD k D B - LambdaD k D' B|) := by
          gcongr with D'
          exact Finset.le_sup' (fun B ↦ |LambdaD k D B - LambdaD k D' B|) (Finset.mem_univ A)
  have hswap_eq : ∀ σ : Fin m → Bool,
      ∑ D : Fin m → G, ∑ D' : Fin m → G,
          U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|) =
        ∑ D : Fin m → G, ∑ D' : Fin m → G,
          U.sup' hU (fun A ↦ |S D σ A - S D' σ A|) := by
    intro σ
    let swap : Equiv.Perm ((Fin m → G) × (Fin m → G)) :=
      { toFun := fun p ↦ (fun i ↦ if σ i then p.1 i else p.2 i,
                          fun i ↦ if σ i then p.2 i else p.1 i)
        invFun := fun p ↦ (fun i ↦ if σ i then p.1 i else p.2 i,
                           fun i ↦ if σ i then p.2 i else p.1 i)
        left_inv := fun ⟨D, D'⟩ ↦ by ext i <;> by_cases hσ : σ i <;> simp [hσ]
        right_inv := fun ⟨D, D'⟩ ↦ by ext i <;> by_cases hσ : σ i <;> simp [hσ] }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv swap _ _ fun ⟨D, D'⟩ ↦ ?_
    congr 1
    ext A
    congr 1
    have hterm :
        LambdaD k D A - LambdaD k D' A =
          ((m : ℝ) * N)⁻¹ * ∑ i : Fin m,
            (if σ i then (1 : ℝ) else -1) *
              (Λ ((swap (D, D')).1 i) A - Λ ((swap (D, D')).2 i) A) := by
      rw [LambdaD_def, LambdaD_def, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Λ (D i) A - Λ (D' i) A =
        (if σ i then (1 : ℝ) else -1) *
          (Λ (if σ i then D i else D' i) A - Λ (if σ i then D' i else D i) A)
      by_cases hσ : σ i <;> simp [hσ]
    rw [hterm, hLambdaD_sub]
  have htri_avg : ∀ σ : Fin m → Bool,
      ∑ D : Fin m → G, ∑ D' : Fin m → G, U.sup' hU (fun A ↦ |S D σ A - S D' σ A|) ≤
        2 * M * ∑ D : Fin m → G, U.sup' hU (fun A ↦ |S D σ A|) := by
    intro σ
    have hpt : ∀ D D' : Fin m → G,
        U.sup' hU (fun A ↦ |S D σ A - S D' σ A|) ≤
          U.sup' hU (fun A ↦ |S D σ A|) + U.sup' hU (fun A ↦ |S D' σ A|) := fun D D' ↦
      Finset.sup'_le hU _ fun A _ ↦ le_trans (abs_sub _ _) (add_le_add
        (Finset.le_sup' (fun B ↦ |S D σ B|) (Finset.mem_univ A))
        (Finset.le_sup' (fun B ↦ |S D' σ B|) (Finset.mem_univ A)))
    calc
      ∑ D : Fin m → G, ∑ D' : Fin m → G, U.sup' hU (fun A ↦ |S D σ A - S D' σ A|)
        ≤ ∑ D : Fin m → G, ∑ D' : Fin m → G,
            (U.sup' hU (fun A ↦ |S D σ A|) + U.sup' hU (fun A ↦ |S D' σ A|)) :=
          Finset.sum_le_sum fun D _ ↦ Finset.sum_le_sum fun D' _ ↦ hpt D D'
      _ = 2 * M * ∑ D : Fin m → G, U.sup' hU (fun A ↦ |S D σ A|) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin]
          have hcard : ((Fintype.card G ^ m : ℕ) : ℝ) = M := by dsimp only [M, N]; push_cast; rfl
          simp_rw [nsmul_eq_mul, hcard, ← Finset.mul_sum]; ring
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have havg_σ :
      ∑ D : Fin m → G, ∑ D' : Fin m → G, U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|) ≤
        ((2 : ℝ) ^ m)⁻¹ * (2 * M *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool, U.sup' hU (fun A ↦ |S D σ A|)) := by
    have hsum_σ :
        (2 : ℝ) ^ m * (∑ D : Fin m → G, ∑ D' : Fin m → G,
            U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|)) ≤
          2 * M * ∑ D : Fin m → G, ∑ σ : Fin m → Bool, U.sup' hU (fun A ↦ |S D σ A|) := by
      calc
        (2 : ℝ) ^ m * (∑ D : Fin m → G, ∑ D' : Fin m → G,
            U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|))
          = ∑ _σ : Fin m → Bool, ∑ D : Fin m → G, ∑ D' : Fin m → G,
              U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ σ : Fin m → Bool, ∑ D : Fin m → G, ∑ D' : Fin m → G,
              U.sup' hU (fun A ↦ |S D σ A - S D' σ A|) := Finset.sum_congr rfl fun σ _ ↦ hswap_eq σ
        _ ≤ ∑ σ : Fin m → Bool, (2 * M * ∑ D : Fin m → G, U.sup' hU (fun A ↦ |S D σ A|)) :=
            Finset.sum_le_sum fun σ _ ↦ htri_avg σ
        _ = 2 * M * ∑ D : Fin m → G, ∑ σ : Fin m → Bool, U.sup' hU (fun A ↦ |S D σ A|) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    calc
      ∑ D : Fin m → G, ∑ D' : Fin m → G, U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|)
        = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (∑ D : Fin m → G, ∑ D' : Fin m → G,
            U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|))) := by field_simp [h2m_pos.ne']
      _ ≤ ((2 : ℝ) ^ m)⁻¹ * (2 * M *
            ∑ D : Fin m → G, ∑ σ : Fin m → Bool, U.sup' hU (fun A ↦ |S D σ A|)) := by gcongr
  have hcomb :
      c ≤ 2 * (M * (2 : ℝ) ^ m)⁻¹ *
        ∑ D : Fin m → G, ∑ σ : Fin m → Bool, U.sup' hU (fun A ↦ |S D σ A|) := by
    calc
      c ≤ M⁻¹ * ∑ D : Fin m → G,
            U.sup' hU (fun A ↦ |LambdaD k D A - M⁻¹ * ∑ D' : Fin m → G, LambdaD k D' A|) := h
      _ ≤ M⁻¹ * ∑ D : Fin m → G,
            (M⁻¹ * ∑ D' : Fin m → G, U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|)) := by
          gcongr with D
          exact hstep1 D
      _ = M⁻¹ * M⁻¹ * ∑ D : Fin m → G, ∑ D' : Fin m → G,
            U.sup' hU (fun A ↦ |LambdaD k D A - LambdaD k D' A|) := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ M⁻¹ * M⁻¹ * (((2 : ℝ) ^ m)⁻¹ * (2 * M *
            ∑ D : Fin m → G, ∑ σ : Fin m → Bool, U.sup' hU (fun A ↦ |S D σ A|))) := by
          gcongr
      _ = 2 * (M * (2 : ℝ) ^ m)⁻¹ *
            ∑ D : Fin m → G, ∑ σ : Fin m → Bool, U.sup' hU (fun A ↦ |S D σ A|) := by
          field_simp [hM_pos.ne', h2m_pos.ne']
  have hcm_pos : 0 < c * (m : ℝ) := mul_pos hc (by exact_mod_cast hm)
  have hscaled :
      (c * (m : ℝ)) * (c / 2) ≤ (c * (m : ℝ)) * ((M * (2 : ℝ) ^ m)⁻¹ *
        ∑ D : Fin m → G, ∑ σ : Fin m → Bool, U.sup' hU (fun A ↦ |S D σ A|)) := by
    have hstep := mul_le_mul_of_nonneg_left hcomb hcm_pos.le
    linarith
  exact (mul_le_mul_iff_of_pos_left hcm_pos).mp hscaled

/-! ### Multilinearity to `{-1, 1} ^ G` -/

/-- The `{-1, 1}`-valued sign representation of a Boolean vector `Z : α → Bool`. -/
def signZ {α : Type*} (Z : α → Bool) (y : α) : ℝ :=
  if Z y then 1 else -1

/-- Definitional unfolding of `signZ`. -/
theorem signZ_def {α : Type*} (Z : α → Bool) (y : α) :
    signZ Z y = if Z y then 1 else -1 :=
  rfl

/-- Every entry `signZ Z y` squares to `1`. -/
@[simp]
theorem signZ_sq {α : Type*} (Z : α → Bool) (y : α) : signZ Z y ^ 2 = 1 := by
  by_cases h : Z y <;> simp [signZ, h]

/-- Every entry `signZ Z y` has absolute value `1`. -/
@[simp]
theorem signZ_abs {α : Type*} (Z : α → Bool) (y : α) : |signZ Z y| = 1 := by
  by_cases h : Z y <;> simp [signZ, h]

/-- The multilinear sign-correlation form over all `m` difference coordinates in `D`. -/
noncomputable def xorForm {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) {m : ℕ} (D : Fin m → G) (σ : Fin m → Bool) (Z : G → Bool) : ℝ :=
  ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
    ∑ i : Fin m, ∑ x : G,
      (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, signZ Z (x + (ℓ : ℕ) • D i)

/-- Definitional unfolding of `xorForm`. -/
theorem xorForm_def {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) {m : ℕ} (D : Fin m → G) (σ : Fin m → Bool) (Z : G → Bool) :
    xorForm k D σ Z =
      ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
        ∑ i : Fin m, ∑ x : G,
          (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, signZ Z (x + (ℓ : ℕ) • D i) :=
  rfl

/-- The multilinear sign-correlation form restricted to nonzero difference coordinates `D i ≠ 0`. -/
noncomputable def xorFormNonzero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) {m : ℕ} (D : Fin m → G) (σ : Fin m → Bool) (Z : G → Bool) : ℝ :=
  ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
    ∑ i : Fin m, if D i ≠ 0 then
      ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, signZ Z (x + (ℓ : ℕ) • D i)
    else 0

/-- Definitional unfolding of `xorFormNonzero`. -/
theorem xorFormNonzero_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) {m : ℕ} (D : Fin m → G) (σ : Fin m → Bool) (Z : G → Bool) :
    xorFormNonzero k D σ Z =
      ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
        ∑ i : Fin m, if D i ≠ 0 then
          ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, signZ Z (x + (ℓ : ℕ) • D i)
        else 0 :=
  rfl

private lemma inj_arithProg_step_aux {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} (hk : 1 ≤ k)
    (hcop : Nat.Coprime (Fintype.card G) (k - 1).factorial) {d : G} (hd : d ≠ 0)
    {a b : Fin k} (hlt : (a : ℕ) < (b : ℕ)) (heq : (a : ℕ) • d = (b : ℕ) • d) : False := by
  let t : ℕ := (b : ℕ) - (a : ℕ)
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have htt : (t : ℤ).natAbs ≤ k - 1 := by
    have hb : (b : ℕ) < (k - 1) + 1 := (Nat.sub_add_cancel hk).symm ▸ b.2
    dsimp only [t]
    omega
  have htd : (t : ℤ) • d = 0 := by
    rw [natCast_zsmul]
    have hadd : (a : ℕ) + t = (b : ℕ) := by omega
    have h1 : (a : ℕ) • d + t • d = (b : ℕ) • d := by rw [← add_nsmul, hadd]
    rw [heq] at h1
    exact add_left_cancel (h1.trans (add_zero ((b : ℕ) • d)).symm)
  have hinj := (mul_bijective_of_coprime hcop ht0 htt).1
  exact hd (hinj (by simpa using htd))

/-- When `|G|` is coprime to `(k - 1)!` and `d ≠ 0`, every `k`-term progression `ℓ ↦ x + ℓ • d`
consists of `k` pairwise distinct elements of `G`. -/
theorem inj_arithProg_of_coprime {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} (hk : 1 ≤ k)
    (hcop : Nat.Coprime (Fintype.card G) (k - 1).factorial) {d : G} (hd : d ≠ 0) (x : G) :
    Function.Injective (fun ℓ : Fin k ↦ x + (ℓ : ℕ) • d) := by
  intro ℓ₁ ℓ₂ hEq
  have hsmul : (ℓ₁ : ℕ) • d = (ℓ₂ : ℕ) • d := add_left_cancel hEq
  by_contra hne
  have hval_ne : (ℓ₁ : ℕ) ≠ (ℓ₂ : ℕ) := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hlt
  · exact inj_arithProg_step_aux hk hcop hd hlt hsmul
  · exact inj_arithProg_step_aux hk hcop hd hlt hsmul.symm

/-- Multilinear indicator averaging: for any injective `k`-tuple `ℓ ↦ x + ℓ • d`, the
indicator `∏ ℓ, 1_A(x + ℓ • d)` equals the average over `W : G → Bool` of
`∏ ℓ, signZ (fun y ↦ if y ∈ A then true else W y) (x + ℓ • d)`. -/
theorem prod_ind_eq_avg_signZ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (A : Finset G) {x d : G}
    (hinj : Function.Injective (fun ℓ : Fin k ↦ x + (ℓ : ℕ) • d)) :
    (∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ Fintype.card G)⁻¹ *
        ∑ W : G → Bool,
          ∏ ℓ : Fin k, signZ (fun y ↦ if y ∈ A then true else W y) (x + (ℓ : ℕ) • d) := by
  by_cases hall : ∀ ℓ : Fin k, x + (ℓ : ℕ) • d ∈ A
  · have hL : (∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0) = 1 := by simp [hall]
    have hR_term : ∀ W : G → Bool,
        (∏ ℓ : Fin k, signZ (fun y ↦ if y ∈ A then true else W y) (x + (ℓ : ℕ) • d)) = 1 := by
      intro W
      refine Finset.prod_eq_one fun ℓ _ ↦ ?_
      simp [signZ, hall ℓ]
    rw [hL]
    simp_rw [hR_term]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card G := by positivity
    exact (inv_mul_cancel₀ h2pos.ne').symm
  · push Not at hall
    rcases hall with ⟨ℓ₀, hℓ₀⟩
    have hL : (∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [hℓ₀])
    rw [hL]
    let y₀ : G := x + (ℓ₀ : ℕ) • d
    let flip : Equiv.Perm (G → Bool) :=
      { toFun := fun W y ↦ if y = y₀ then !W y₀ else W y
        invFun := fun W y ↦ if y = y₀ then !W y₀ else W y
        left_inv := fun W ↦ by ext y; by_cases hy : y = y₀ <;> simp [hy]
        right_inv := fun W ↦ by ext y; by_cases hy : y = y₀ <;> simp [hy] }
    let f : (G → Bool) → ℝ := fun W ↦
      ∏ ℓ : Fin k, signZ (fun y ↦ if y ∈ A then true else W y) (x + (ℓ : ℕ) • d)
    have hflip : ∀ W : G → Bool, f (flip W) = -f W := by
      intro W
      dsimp only [f]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
      have h0 :
          signZ (fun y ↦ if y ∈ A then true else flip W y) (x + (ℓ₀ : ℕ) • d) =
            -signZ (fun y ↦ if y ∈ A then true else W y) (x + (ℓ₀ : ℕ) • d) := by
        have hy₀A : y₀ ∉ A := hℓ₀
        change signZ (fun y ↦ if y ∈ A then true else flip W y) y₀ =
          -signZ (fun y ↦ if y ∈ A then true else W y) y₀
        simp only [signZ, hy₀A, ↓reduceIte, flip, Equiv.coe_fn_mk]
        by_cases hW : W y₀ <;> simp [hW]
      have hrest :
          (∏ ℓ ∈ Finset.univ.erase ℓ₀,
              signZ (fun y ↦ if y ∈ A then true else flip W y) (x + (ℓ : ℕ) • d)) =
            ∏ ℓ ∈ Finset.univ.erase ℓ₀,
              signZ (fun y ↦ if y ∈ A then true else W y) (x + (ℓ : ℕ) • d) := by
        refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
        have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
        have hy_ne : x + (ℓ : ℕ) • d ≠ y₀ := fun h ↦ hne (hinj h)
        simp [signZ, flip, hy_ne]
      rw [h0, hrest, neg_mul]
    have hsum_eq : ∑ W : G → Bool, f (flip W) = ∑ W : G → Bool, f W := Equiv.sum_comp flip f
    have hsum_neg : ∑ W : G → Bool, f W = -∑ W : G → Bool, f W := by
      calc
        ∑ W : G → Bool, f W = ∑ W : G → Bool, f (flip W) := hsum_eq.symm
        _ = ∑ W : G → Bool, (-f W) := Finset.sum_congr rfl fun W _ ↦ hflip W
        _ = -∑ W : G → Bool, f W := Finset.sum_neg_distrib (f := f)
    have hsum0 : ∑ W : G → Bool, f W = 0 := by linarith
    change (0 : ℝ) = ((2 : ℝ) ^ Fintype.card G)⁻¹ * ∑ W : G → Bool, f W
    rw [hsum0, mul_zero]

/-- **Reduction to `xorFormNonzero`**: under coprime `|G|` and `4 / c ≤ |G|`, a symmetrized
discrepancy lower bound over `A ⊆ G` yields a lower bound `c / 4` over `Z : G → Bool` for
`xorFormNonzero`. -/
theorem xorFormNonzero_ge_of_symm {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hcop : Nat.Coprime (Fintype.card G) (k - 1).factorial)
    {c : ℝ} (hc : 0 < c) (hG : 4 / c ≤ (Fintype.card G : ℝ))
    (hsymm : c / 2 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
          (fun A ↦ |((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
            ∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
              ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|)) :
    c / 4 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
          (fun Z ↦ |xorFormNonzero k D σ Z|) := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := G)
  let UA : Finset (Finset G) := Finset.univ
  let hUA : UA.Nonempty := ⟨∅, Finset.mem_univ _⟩
  let UZ : Finset (G → Bool) := Finset.univ
  let hUZ : UZ.Nonempty := ⟨fun _ ↦ true, Finset.mem_univ _⟩
  let T : (Fin m → G) → (Fin m → Bool) → Finset G → ℝ := fun D σ A ↦
    ((m : ℝ) * N)⁻¹ * ∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
      ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0
  let Tnz : (Fin m → G) → (Fin m → Bool) → Finset G → ℝ := fun D σ A ↦
    ((m : ℝ) * N)⁻¹ * ∑ i : Fin m, if D i ≠ 0 then
      ∑ x : G, (if σ i then (1 : ℝ) else -1) *
        ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0
    else 0
  let Tz : (Fin m → G) → (Fin m → Bool) → Finset G → ℝ := fun D σ A ↦
    ((m : ℝ) * N)⁻¹ * ∑ i : Fin m, if D i = 0 then
      ∑ x : G, (if σ i then (1 : ℝ) else -1) *
        ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0
    else 0
  let z : (Fin m → G) → ℝ :=
    fun D ↦ (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ)
  have hsplit_T : ∀ D σ A, T D σ A = Tnz D σ A + Tz D σ A := by
    intro D σ A
    dsimp only [T, Tnz, Tz]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : D i = 0 <;> simp [hi]
  have hTz_le : ∀ D σ A, |Tz D σ A| ≤ z D := by
    intro D σ A
    dsimp only [Tz, N, z]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos (by exact_mod_cast (by omega : 0 < m)) hN_pos))]
    refine abs_sum_zero_coord_le hm D σ
      (fun i x ℓ ↦ if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) (fun _ _ _ ↦ by split_ifs <;> simp)
  have hTnz_eq_avg : ∀ D σ A,
      Tnz D σ A =
        ((2 : ℝ) ^ Fintype.card G)⁻¹ *
          ∑ W : G → Bool, xorFormNonzero k D σ (fun y ↦ if y ∈ A then true else W y) := by
    intro D σ A
    dsimp only [Tnz, xorFormNonzero, N]
    have hin_eq : ∀ i : Fin m,
        (if D i ≠ 0 then
            ∑ x : G, (if σ i then (1 : ℝ) else -1) *
              ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0
          else 0) =
          ((2 : ℝ) ^ Fintype.card G)⁻¹ * ∑ W : G → Bool,
            if D i ≠ 0 then
              ∑ x : G, (if σ i then (1 : ℝ) else -1) *
                ∏ ℓ : Fin k, signZ (fun y ↦ if y ∈ A then true else W y) (x + (ℓ : ℕ) • D i)
            else 0 := by
      intro i
      by_cases hi : D i ≠ 0
      · have hite : ∀ r : ℝ, (if D i ≠ 0 then r else 0) = r := fun r ↦ by simp [hi]
        simp_rw [hite]
        have hprog : ∀ x : G,
            (if σ i then (1 : ℝ) else -1) *
                (∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) =
              ((2 : ℝ) ^ Fintype.card G)⁻¹ * ∑ W : G → Bool,
                (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k,
                  signZ (fun y ↦ if y ∈ A then true else W y) (x + (ℓ : ℕ) • D i) := by
          intro x
          rw [prod_ind_eq_avg_signZ A (inj_arithProg_of_coprime (by omega) hcop hi x),
            mul_left_comm, Finset.mul_sum]
        simp_rw [hprog]
        rw [← Finset.mul_sum, Finset.sum_comm]
      · simp [hi]
    simp_rw [hin_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm, mul_left_comm]
  have hTnz_le_sup : ∀ D σ,
      UA.sup' hUA (fun A ↦ |Tnz D σ A|) ≤ UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|) := by
    intro D σ
    refine Finset.sup'_le hUA _ fun A _ ↦ ?_
    rw [hTnz_eq_avg D σ A, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    calc
      ((2 : ℝ) ^ Fintype.card G)⁻¹ *
          |∑ W : G → Bool, xorFormNonzero k D σ (fun y ↦ if y ∈ A then true else W y)|
        ≤ ((2 : ℝ) ^ Fintype.card G)⁻¹ *
            ∑ W : G → Bool, |xorFormNonzero k D σ (fun y ↦ if y ∈ A then true else W y)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((2 : ℝ) ^ Fintype.card G)⁻¹ *
            ∑ _W : G → Bool, UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|) := by
          gcongr with W
          exact Finset.le_sup' (fun Z ↦ |xorFormNonzero k D σ Z|) (Finset.mem_univ _)
      _ = UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card G := by positivity
          rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
  have hT_le : ∀ D σ,
      UA.sup' hUA (fun A ↦ |T D σ A|) ≤ UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|) + z D := by
    intro D σ
    have h1 : UA.sup' hUA (fun A ↦ |T D σ A|) ≤ UA.sup' hUA (fun A ↦ |Tnz D σ A|) + z D := by
      refine Finset.sup'_le hUA _ fun A _ ↦ ?_
      calc
        |T D σ A| = |Tnz D σ A + Tz D σ A| := by rw [hsplit_T]
        _ ≤ |Tnz D σ A| + |Tz D σ A| := abs_add_le _ _
        _ ≤ UA.sup' hUA (fun B ↦ |Tnz D σ B|) + z D :=
          add_le_add (Finset.le_sup' (fun B ↦ |Tnz D σ B|) (Finset.mem_univ A)) (hTz_le D σ A)
    linarith [hTnz_le_sup D σ]
  have havg_z : (N ^ m * (2 : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, ∑ _σ : Fin m → Bool, z D = N⁻¹ :=
    avg_zero_diff_frac_sign hm
  have hinv_N : N⁻¹ ≤ c / 4 := by
    have hmul : 4 ≤ c * N := (div_le_iff₀' hc).mp hG
    rw [inv_eq_one_div, div_le_div_iff₀ hN_pos (by norm_num)]
    linarith
  have hsum_bound :
      (N ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UA.sup' hUA (fun A ↦ |T D σ A|) ≤
        (N ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|) +
          N⁻¹ := by
    rw [← havg_z, ← mul_add, ← Finset.sum_add_distrib]
    have hinv_nn : 0 ≤ (N ^ m * (2 : ℝ) ^ m)⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ ↦ ?_) hinv_nn
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ ↦ hT_le D σ
  change c / 2 ≤ (N ^ m * (2 : ℝ) ^ m)⁻¹ *
    ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UA.sup' hUA (fun A ↦ |T D σ A|) at hsymm
  change c / 4 ≤ (N ^ m * (2 : ℝ) ^ m)⁻¹ *
    ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|)
  linarith

/-- **Reduction to `xorForm`**: under coprime `|G|` and `8 / c ≤ |G|`, a
symmetrized discrepancy lower bound over `A ⊆ G` yields a lower bound `c / 8` over `Z : G → Bool`
for `xorForm`. -/
theorem xorForm_ge_of_symm {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hcop : Nat.Coprime (Fintype.card G) (k - 1).factorial)
    {c : ℝ} (hc : 0 < c) (hG : 8 / c ≤ (Fintype.card G : ℝ))
    (hsymm : c / 2 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
          (fun A ↦ |((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
            ∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
              ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|)) :
    c / 8 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
          (fun Z ↦ |xorForm k D σ Z|) := by
  have hG4 : 4 / c ≤ (Fintype.card G : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) hc.le) hG
  have hnz := xorFormNonzero_ge_of_symm hk hm hcop hc hG4 hsymm
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := G)
  let UZ : Finset (G → Bool) := Finset.univ
  let hUZ : UZ.Nonempty := ⟨fun _ ↦ true, Finset.mem_univ _⟩
  let z : (Fin m → G) → ℝ :=
    fun D ↦ (#(Finset.univ.filter (fun i : Fin m ↦ D i = 0)) : ℝ) / (m : ℝ)
  have hdiff_le : ∀ D : Fin m → G, ∀ σ : Fin m → Bool, ∀ Z : G → Bool,
      |xorFormNonzero k D σ Z - xorForm k D σ Z| ≤ z D := by
    intro D σ Z
    have hrew :
        xorFormNonzero k D σ Z - xorForm k D σ Z =
          -(((m : ℝ) * N)⁻¹ * ∑ i : Fin m, if D i = 0 then
            ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin k, signZ Z (x + (ℓ : ℕ) • D i)
          else 0) := by
      rw [xorFormNonzero_def, xorForm_def, ← mul_sub, ← Finset.sum_sub_distrib, neg_mul_eq_mul_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : D i = 0 <;> simp [hi]
    rw [hrew, abs_neg, abs_mul,
      abs_of_pos (inv_pos.mpr (mul_pos (by exact_mod_cast (by omega : 0 < m)) hN_pos))]
    exact abs_sum_zero_coord_le hm D σ (fun i x ℓ ↦ signZ Z (x + (ℓ : ℕ) • D i))
      (fun _ _ _ ↦ by simp)
  have hpt_le : ∀ D : Fin m → G, ∀ σ : Fin m → Bool,
      UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|) ≤
        UZ.sup' hUZ (fun Z ↦ |xorForm k D σ Z|) + z D := by
    intro D σ
    refine Finset.sup'_le hUZ _ fun Z _ ↦ ?_
    calc
      |xorFormNonzero k D σ Z|
        = |xorForm k D σ Z + (xorFormNonzero k D σ Z - xorForm k D σ Z)| := by ring_nf
      _ ≤ |xorForm k D σ Z| + |xorFormNonzero k D σ Z - xorForm k D σ Z| := abs_add_le _ _
      _ ≤ UZ.sup' hUZ (fun W ↦ |xorForm k D σ W|) + z D :=
        add_le_add (Finset.le_sup' (fun W ↦ |xorForm k D σ W|) (Finset.mem_univ Z))
          (hdiff_le D σ Z)
  have havg_z : (N ^ m * (2 : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, ∑ _σ : Fin m → Bool, z D = N⁻¹ :=
    avg_zero_diff_frac_sign hm
  have hinv_N : N⁻¹ ≤ c / 8 := by
    have hmul : 8 ≤ c * N := (div_le_iff₀' hc).mp hG
    rw [inv_eq_one_div, div_le_div_iff₀ hN_pos (by norm_num)]
    linarith
  have hsum_bound :
      (N ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|) ≤
        (N ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ |xorForm k D σ Z|) +
          N⁻¹ := by
    rw [← havg_z, ← mul_add, ← Finset.sum_add_distrib]
    have hinv_nn : 0 ≤ (N ^ m * (2 : ℝ) ^ m)⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ ↦ ?_) hinv_nn
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ ↦ hpt_le D σ
  change c / 4 ≤ (N ^ m * (2 : ℝ) ^ m)⁻¹ *
    ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ |xorFormNonzero k D σ Z|) at hnz
  change c / 8 ≤ (N ^ m * (2 : ℝ) ^ m)⁻¹ *
    ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ |xorForm k D σ Z|)
  linarith

/-! ### The Cauchy–Schwarz Trick -/

private lemma prod_fin_split_zero {α : Type*} [CommMonoid α] {k : ℕ} (hk : 1 ≤ k)
    (f : ℕ → α) :
    (∏ ℓ : Fin k, f (ℓ : ℕ)) = f 0 * ∏ ℓ ∈ Finset.Icc 1 (k - 1), f ℓ := by
  rw [Fin.prod_univ_eq_prod_range]
  have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
  rw [← Finset.mul_prod_erase (Finset.range k) f h0]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
  omega

private lemma card_bip_partition_filter {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (∑ π : Fin m → Bool,
      if π i = true ∧ π j = false then (1 : ℝ) else 0) = (2 : ℝ) ^ (m - 2) := by
  let e : (Fin m → Bool) ≃ Bool × Bool × ({r : Fin m // r ≠ i ∧ r ≠ j} → Bool) :=
    { toFun := fun π ↦ (π i, π j, fun r ↦ π r.1)
      invFun := fun p r ↦
        if hr1 : r = i then p.1
        else if hr2 : r = j then p.2.1
        else p.2.2 ⟨r, hr1, hr2⟩
      left_inv := fun π ↦ by
        ext r
        dsimp only
        split_ifs with hr1 hr2
        · rw [hr1]
        · rw [hr2]
        · rfl
      right_inv := fun ⟨b1, b2, f⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · simp [hij.symm]
        · ext ⟨r, hr1, hr2⟩
          simp [hr1, hr2] }
  have hrew :
      (∑ π : Fin m → Bool, if π i = true ∧ π j = false then (1 : ℝ) else 0) =
        ∑ p : Bool × Bool × ({r : Fin m // r ≠ i ∧ r ≠ j} → Bool),
          if p.1 = true ∧ p.2.1 = false then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ (fun p ↦ if p.1 = true ∧ p.2.1 = false then (1 : ℝ) else 0) fun _ ↦ rfl
  rw [hrew, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hcard_rest : Fintype.card {r : Fin m // r ≠ i ∧ r ≠ j} = m - 2 := by
    have hset :
        (Finset.univ.filter (fun r : Fin m ↦ r ≠ i ∧ r ≠ j)) =
          (Finset.univ : Finset (Fin m)) \ {i, j} := by
      ext r
      simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [Fintype.card_subtype, hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
  simp [hcard_rest]

/-- **Cauchy–Schwarz trick**: for `k ≥ 1`, `c > 0`, and `m ≥ 2 / c ^ 2`, a lower bound
`c` on the average supremum of `|xorForm k D σ Z|` produces a partition `Fin m = L ∪ R` satisfying
the bilinear sign-correlation lower bound `c ^ 2 * m ^ 2 * |G| / 8`. -/
theorem cauchy_schwarz_trick {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) (hm : (2 : ℝ) / c ^ 2 ≤ (m : ℝ))
    (h : c ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
          (fun Z ↦ |xorForm k D σ Z|)) :
    ∃ L R : Finset (Fin m), Disjoint L R ∧ L ∪ R = Finset.univ ∧
      c ^ 2 * (m : ℝ) ^ 2 * (Fintype.card G : ℝ) / 8 ≤
        ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : L → Bool, ∑ τ : R → Bool,
            (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
              (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
                (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
                  ∏ ℓ ∈ Finset.Icc 1 (k - 1),
                    signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)) := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := G)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) (sq_pos_of_pos hc)) hm
  let M2 : ℝ := N ^ m * (2 : ℝ) ^ m
  have hM2_pos : 0 < M2 := by dsimp only [M2]; positivity
  let UZ : Finset (G → Bool) := Finset.univ
  let hUZ : UZ.Nonempty := ⟨fun _ ↦ true, Finset.mem_univ _⟩
  let term : (Fin m → G) → (Fin m → Bool) → (G → Bool) → Fin m → Fin m → G → ℝ :=
    fun D σ Z i j x ↦
      (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1) *
        ∏ ℓ ∈ Finset.Icc 1 (k - 1), signZ Z (x + ℓ • D i) * signZ Z (x + ℓ • D j)
  let offDiag : (Fin m → G) → (Fin m → Bool) → (G → Bool) → ℝ :=
    fun D σ Z ↦ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ x : G, term D σ Z i j x
  have hsq_bound : ∀ D : Fin m → G, ∀ σ : Fin m → Bool, ∀ Z : G → Bool,
      |xorForm k D σ Z| ^ 2 ≤ (m : ℝ)⁻¹ + ((m : ℝ) ^ 2 * N)⁻¹ * offDiag D σ Z := by
    intro D σ Z
    let b : G → ℝ := fun x ↦ ∑ i : Fin m,
      (if σ i then (1 : ℝ) else -1) * ∏ ℓ ∈ Finset.Icc 1 (k - 1), signZ Z (x + ℓ • D i)
    have hxor_eq : xorForm k D σ Z = ((m : ℝ) * N)⁻¹ * ∑ x : G, signZ Z x * b x := by
      rw [xorForm_def]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [b]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod := prod_fin_split_zero hk (fun ℓ ↦ signZ Z (x + ℓ • D i))
      simp only [zero_smul, add_zero] at hprod
      rw [hprod]; ring
    have hCS_x : (∑ x : G, signZ Z x * b x) ^ 2 ≤ N * ∑ x : G, b x ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun x ↦ signZ Z x) b
      have hN1 : (∑ x : G, signZ Z x ^ 2) = N := by simp [N]
      rwa [hN1] at h
    have hb_expand : ∀ x : G,
        b x ^ 2 = (m : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, term D σ Z i j x := by
      intro x
      dsimp only [b]
      rw [sq, Finset.sum_mul_sum]
      have hterm_eq : ∀ i j : Fin m,
          ((if σ i then (1 : ℝ) else -1) * ∏ ℓ ∈ Finset.Icc 1 (k - 1), signZ Z (x + ℓ • D i)) *
            ((if σ j then (1 : ℝ) else -1) * ∏ ℓ ∈ Finset.Icc 1 (k - 1), signZ Z (x + ℓ • D j)) =
            term D σ Z i j x := fun i j ↦ by
        dsimp only [term]; rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      have hsplit_i : ∀ i : Fin m,
          (∑ j : Fin m, term D σ Z i j x) =
            term D σ Z i i x + ∑ j ∈ Finset.univ.erase i, term D σ Z i j x :=
        fun i ↦ (Finset.add_sum_erase Finset.univ (term D σ Z i · x) (Finset.mem_univ i)).symm
      have hdiag : ∀ i : Fin m, term D σ Z i i x = 1 := fun i ↦ by
        dsimp only [term]
        have hs : (if σ i then (1 : ℝ) else -1) * (if σ i then (1 : ℝ) else -1) = 1 := by
          cases σ i <;> norm_num
        have hp :
            (∏ ℓ ∈ Finset.Icc 1 (k - 1), signZ Z (x + ℓ • D i) * signZ Z (x + ℓ • D i)) = 1 :=
          Finset.prod_eq_one fun ℓ _ ↦ by rw [← sq, signZ_sq]
        rw [hs, hp, mul_one]
      simp_rw [hterm_eq, hsplit_i, hdiag, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum_b : ∑ x : G, b x ^ 2 = N * (m : ℝ) + offDiag D σ Z := by
      simp_rw [hb_expand, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1; dsimp only [offDiag]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [sq_abs, hxor_eq, mul_pow]
    calc
      (((m : ℝ) * N)⁻¹) ^ 2 * (∑ x : G, signZ Z x * b x) ^ 2
        ≤ (((m : ℝ) * N)⁻¹) ^ 2 * (N * ∑ x : G, b x ^ 2) := by gcongr
      _ = (((m : ℝ) * N)⁻¹) ^ 2 * (N * (N * (m : ℝ) + offDiag D σ Z)) := by rw [hsum_b]
      _ = (m : ℝ)⁻¹ + ((m : ℝ) ^ 2 * N)⁻¹ * offDiag D σ Z := by
          field_simp [hm_pos_r.ne', hN_pos.ne']
  have hsup_bound : ∀ D : Fin m → G, ∀ σ : Fin m → Bool,
      (UZ.sup' hUZ (fun Z ↦ |xorForm k D σ Z|)) ^ 2 ≤
        (m : ℝ)⁻¹ + ((m : ℝ) ^ 2 * N)⁻¹ * UZ.sup' hUZ (fun Z ↦ offDiag D σ Z) := by
    intro D σ
    obtain ⟨Z₀, _, hZ₀⟩ := Finset.exists_mem_eq_sup' hUZ (fun Z ↦ |xorForm k D σ Z|)
    rw [hZ₀]
    exact le_trans (hsq_bound D σ Z₀) (add_le_add_right (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun Z ↦ offDiag D σ Z) (Finset.mem_univ Z₀)) (by positivity)) _)
  have hCS_outer :
      c ^ 2 ≤ M2⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        (UZ.sup' hUZ (fun Z ↦ |xorForm k D σ Z|)) ^ 2 := by
    let v : (Fin m → G) × (Fin m → Bool) → ℝ :=
      fun p ↦ UZ.sup' hUZ (fun Z ↦ |xorForm k p.1 p.2 Z|)
    have hv_sum : c ≤ M2⁻¹ * ∑ p : (Fin m → G) × (Fin m → Bool), v p := by
      rw [Fintype.sum_prod_type]; exact h
    have hcM : c * M2 ≤ ∑ p : (Fin m → G) × (Fin m → Bool), v p := by
      rw [mul_comm]; exact (le_inv_mul_iff₀ hM2_pos).mp hv_sum
    have hsq_M2 : (c * M2) ^ 2 ≤ (∑ p : (Fin m → G) × (Fin m → Bool), v p) ^ 2 := by
      have hcM_nn : 0 ≤ c * M2 := mul_nonneg hc.le hM2_pos.le
      nlinarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ((Fin m → G) × (Fin m → Bool))) (fun _ ↦ (1 : ℝ)) v
    have hcard_p : (∑ _p : (Fin m → G) × (Fin m → Bool), (1 : ℝ) ^ 2) = M2 := by simp [M2, N]
    simp only [one_mul, hcard_p] at hcs
    have hcomb : (c * M2) ^ 2 ≤ M2 * ∑ p : (Fin m → G) × (Fin m → Bool), v p ^ 2 :=
      le_trans hsq_M2 hcs
    have hdiv : c ^ 2 ≤ M2⁻¹ * ∑ p : (Fin m → G) × (Fin m → Bool), v p ^ 2 := by
      rw [le_inv_mul_iff₀ hM2_pos]; nlinarith
    rwa [Fintype.sum_prod_type] at hdiv
  let LOf : (Fin m → Bool) → Finset (Fin m) := fun π ↦ Finset.univ.filter (fun i ↦ π i = true)
  let ROf : (Fin m → Bool) → Finset (Fin m) := fun π ↦ Finset.univ.filter (fun i ↦ π i = false)
  let bipTerm : (Fin m → Bool) → (Fin m → G) → (Fin m → Bool) → (G → Bool) → ℝ :=
    fun π D σ Z ↦ ∑ i : LOf π, ∑ j : ROf π, ∑ x : G, term D σ Z i.1 j.1 x
  have hoff_eq_avg_bip : ∀ D : Fin m → G, ∀ σ : Fin m → Bool, ∀ Z : G → Bool,
      offDiag D σ Z = 4 * ((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, bipTerm π D σ Z := by
    intro D σ Z
    have hterm_π : ∀ π : Fin m → Bool,
        bipTerm π D σ Z =
          ∑ i : Fin m, ∑ j : Fin m,
            if π i = true ∧ π j = false then ∑ x : G, term D σ Z i j x else 0 := by
      intro π
      dsimp only [bipTerm]
      have hL : ∀ i : LOf π,
          (∑ j : ROf π, ∑ x : G, term D σ Z i.1 j.1 x) =
            ∑ j ∈ ROf π, ∑ x : G, term D σ Z i.1 j x :=
        fun i ↦ Finset.sum_coe_sort (ROf π) (fun j ↦ ∑ x : G, term D σ Z i.1 j x)
      simp_rw [hL]
      rw [Finset.sum_coe_sort (LOf π) (fun i ↦ ∑ j ∈ ROf π, ∑ x : G, term D σ Z i j x)]
      simp_rw [LOf, ROf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : π i = true <;> simp [hi]
    simp_rw [hterm_π]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ i : Fin m, ∑ π : Fin m → Bool, ∑ j : Fin m,
            if π i = true ∧ π j = false then ∑ x : G, term D σ Z i j x else 0) =
          ∑ i : Fin m, ∑ j : Fin m, ∑ π : Fin m → Bool,
            if π i = true ∧ π j = false then ∑ x : G, term D σ Z i j x else 0 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hswap2]
    dsimp only [offDiag]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit_j :
        (∑ j : Fin m, ∑ π : Fin m → Bool,
            if π i = true ∧ π j = false then ∑ x : G, term D σ Z i j x else 0) =
          ∑ j ∈ Finset.univ.erase i, ∑ π : Fin m → Bool,
            if π i = true ∧ π j = false then ∑ x : G, term D σ Z i j x else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hii : (∑ π : Fin m → Bool,
          if π i = true ∧ π i = false then ∑ x : G, term D σ Z i i x else 0) = 0 := by
        refine Finset.sum_eq_zero fun π _ ↦ ?_
        have hfalse : ¬ (π i = true ∧ π i = false) := by intro h; cases h.1.symm.trans h.2
        simp [hfalse]
      rw [hii, zero_add]
    rw [hsplit_j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have h2m_ge : 2 ≤ m := by
      have hcard := Finset.card_le_card (Finset.subset_univ ({i, j} : Finset (Fin m)))
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hcard; exact hcard
    have hrew_sum :
        (∑ π : Fin m → Bool,
            if π i = true ∧ π j = false then ∑ x : G, term D σ Z i j x else 0) =
          (∑ π : Fin m → Bool, if π i = true ∧ π j = false then (1 : ℝ) else 0) *
            ∑ x : G, term D σ Z i j x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      split_ifs <;> simp
    rw [hrew_sum, card_bip_partition_filter hij]
    have hpow2 : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
      have hm2 : m = (m - 2) + 2 := (Nat.sub_add_cancel h2m_ge).symm
      conv_lhs => rw [hm2, pow_add]
      norm_num
      ring
    rw [hpow2]
    field_simp
  have hsup_off_le : ∀ D : Fin m → G, ∀ σ : Fin m → Bool,
      UZ.sup' hUZ (fun Z ↦ offDiag D σ Z) ≤
        4 * ((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z) := by
    intro D σ
    refine Finset.sup'_le hUZ _ fun Z _ ↦ ?_
    rw [hoff_eq_avg_bip D σ Z]
    have h4_nn : 0 ≤ 4 * ((2 : ℝ) ^ m)⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h4_nn
    exact Finset.sum_le_sum fun π _ ↦
      Finset.le_sup' (fun W ↦ bipTerm π D σ W) (Finset.mem_univ Z)
  let Φ : (Fin m → Bool) → ℝ := fun π ↦
    M2⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z)
  have havg_Phi : c ^ 2 * (m : ℝ) ^ 2 * N / 8 ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, Φ π := by
    have hstepA :
        c ^ 2 ≤ (m : ℝ)⁻¹ + ((m : ℝ) ^ 2 * N)⁻¹ * (M2⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
          UZ.sup' hUZ (fun Z ↦ offDiag D σ Z)) := by
      calc
        c ^ 2 ≤ M2⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            (UZ.sup' hUZ (fun Z ↦ |xorForm k D σ Z|)) ^ 2 := hCS_outer
        _ ≤ M2⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            ((m : ℝ)⁻¹ + ((m : ℝ) ^ 2 * N)⁻¹ * UZ.sup' hUZ (fun Z ↦ offDiag D σ Z)) := by
          gcongr with D _ σ
          exact hsup_bound D σ
        _ = (m : ℝ)⁻¹ + ((m : ℝ) ^ 2 * N)⁻¹ * (M2⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            UZ.sup' hUZ (fun Z ↦ offDiag D σ Z)) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          have hcard_G : ((Fintype.card G ^ m : ℕ) : ℝ) = N ^ m := by
            dsimp only [N]; push_cast; rfl
          have hcard_B : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
          rw [hcard_B, hcard_G]
          have hM2_eq : N ^ m * ((2 : ℝ) ^ m * (m : ℝ)⁻¹) = M2 * (m : ℝ)⁻¹ := by
            dsimp only [M2]; ring
          rw [hM2_eq, mul_add, ← mul_assoc, inv_mul_cancel₀ hM2_pos.ne', one_mul]
          ring
    have hstepB :
        M2⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ offDiag D σ Z) ≤
          4 * (((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, Φ π) := by
      have hinner :
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ offDiag D σ Z) ≤
            4 * ((2 : ℝ) ^ m)⁻¹ *
              ∑ π : Fin m → Bool, ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
                UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z) := by
        calc
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ offDiag D σ Z)
            ≤ ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
                (4 * ((2 : ℝ) ^ m)⁻¹ *
                  ∑ π : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z)) :=
              Finset.sum_le_sum fun D _ ↦ Finset.sum_le_sum fun σ _ ↦ hsup_off_le D σ
          _ = 4 * ((2 : ℝ) ^ m)⁻¹ *
                ∑ D : Fin m → G, ∑ σ : Fin m → Bool, ∑ π : Fin m → Bool,
                  UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z) := by
              simp_rw [← Finset.mul_sum]
          _ = 4 * ((2 : ℝ) ^ m)⁻¹ *
                ∑ π : Fin m → Bool, ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
                  UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z) := by
              congr 1
              calc
                (∑ D : Fin m → G, ∑ σ : Fin m → Bool, ∑ π : Fin m → Bool,
                    UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z))
                  = ∑ D : Fin m → G, ∑ π : Fin m → Bool, ∑ σ : Fin m → Bool,
                      UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z) :=
                    Finset.sum_congr rfl fun D _ ↦ Finset.sum_comm
                _ = ∑ π : Fin m → Bool, ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
                      UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z) := Finset.sum_comm
      have hM2_nn : 0 ≤ M2⁻¹ := inv_nonneg.mpr hM2_pos.le
      calc
        M2⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ offDiag D σ Z)
          ≤ M2⁻¹ * (4 * ((2 : ℝ) ^ m)⁻¹ *
              ∑ π : Fin m → Bool, ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
                UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z)) :=
            mul_le_mul_of_nonneg_left hinner hM2_nn
        _ = 4 * (((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, Φ π) := by
            dsimp only [Φ]; simp_rw [← Finset.mul_sum]; ring
    have hm_inv : (m : ℝ)⁻¹ ≤ c ^ 2 / 2 := by
      have h2m : 2 ≤ (m : ℝ) * c ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc)).mp hm
      rw [inv_eq_one_div, div_le_div_iff₀ hm_pos_r (by norm_num)]
      linarith
    have hcoeff_pos : 0 < ((m : ℝ) ^ 2 * N)⁻¹ := by positivity
    have hc2_le :
        c ^ 2 / 2 ≤ 4 * ((m : ℝ) ^ 2 * N)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, Φ π) := by
      have h1 : c ^ 2 ≤ (m : ℝ)⁻¹ +
          ((m : ℝ) ^ 2 * N)⁻¹ * (4 * (((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, Φ π)) :=
        le_trans hstepA (add_le_add_right (mul_le_mul_of_nonneg_left hstepB hcoeff_pos.le) _)
      linarith
    have hmul_pos : 0 < (m : ℝ) ^ 2 * N / 4 := by positivity
    have hfin := mul_le_mul_of_nonneg_right hc2_le hmul_pos.le
    have hL : c ^ 2 / 2 * ((m : ℝ) ^ 2 * N / 4) = c ^ 2 * (m : ℝ) ^ 2 * N / 8 := by ring
    have hR : (4 * ((m : ℝ) ^ 2 * N)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, Φ π)) *
          ((m : ℝ) ^ 2 * N / 4) = ((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, Φ π := by
      field_simp [hm_pos_r.ne', hN_pos.ne']
    rwa [hL, hR] at hfin
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hexists_π : ∃ π : Fin m → Bool, c ^ 2 * (m : ℝ) ^ 2 * N / 8 ≤ Φ π := by
    by_contra hno
    push Not at hno
    have hsum_lt :
        ∑ π : Fin m → Bool, Φ π < ∑ _π : Fin m → Bool, (c ^ 2 * (m : ℝ) ^ 2 * N / 8) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun π _ ↦ hno π
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_lt
    have havg_lt : ((2 : ℝ) ^ m)⁻¹ * ∑ π : Fin m → Bool, Φ π < c ^ 2 * (m : ℝ) ^ 2 * N / 8 := by
      have h1 := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr h2m_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ h2m_pos.ne', one_mul] at h1
    linarith
  rcases hexists_π with ⟨π, hπ⟩
  let L := LOf π
  let R := ROf π
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun i hiL hiR ↦ by
    have ht : π i = true := (Finset.mem_filter.mp hiL).2
    have hf : π i = false := (Finset.mem_filter.mp hiR).2
    cases ht.symm.trans hf
  have huniv : L ∪ R = Finset.univ := by
    ext i; dsimp only [L, R, LOf, ROf]; cases hpi : π i <;> simp [hpi]
  have hcardLR : #L + #R = m := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
  have hM2_split : M2 = N ^ m * (2 : ℝ) ^ #L * (2 : ℝ) ^ #R := by
    dsimp only [M2]; nth_rw 2 [← hcardLR]; rw [pow_add, mul_assoc]
  let eSplit : (Fin m → Bool) ≃ (L → Bool) × (R → Bool) :=
    { toFun := fun σ ↦ (fun i ↦ σ i.1, fun j ↦ σ j.1)
      invFun := fun p i ↦
        if hi : i ∈ L then p.1 ⟨i, hi⟩
        else p.2 ⟨i, (Finset.mem_union.mp (huniv ▸ Finset.mem_univ i)).resolve_left hi⟩
      left_inv := fun σ ↦ by ext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨σL, τR⟩ ↦ Prod.ext (by ext ⟨i, hi⟩; simp [hi])
        (by ext ⟨j, hj⟩; have hnj : j ∉ L := Finset.disjoint_right.mp hdisj hj; simp [hnj]) }
  refine ⟨L, R, hdisj, huniv, ?_⟩
  have hΦ_eq :
      Φ π = (N ^ m * (2 : ℝ) ^ #L * (2 : ℝ) ^ #R)⁻¹ *
        ∑ D : Fin m → G, ∑ σ : L → Bool, ∑ τ : R → Bool,
          UZ.sup' hUZ (fun Z ↦ ∑ i : L, ∑ j : R, ∑ x : G,
            (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) *
              ∏ ℓ ∈ Finset.Icc 1 (k - 1), signZ Z (x + ℓ • D i.1) * signZ Z (x + ℓ • D j.1)) := by
    dsimp only [Φ]; rw [hM2_split]; congr 1
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have he :
        (∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ bipTerm π D σ Z)) =
          ∑ p : (L → Bool) × (R → Bool),
            UZ.sup' hUZ (fun Z ↦ bipTerm π D (eSplit.symm p) Z) :=
      (Fintype.sum_equiv eSplit.symm _ _ fun _ ↦ rfl).symm
    rw [he, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σL _ ↦ Finset.sum_congr rfl fun τR _ ↦ ?_
    congr 1; ext Z; dsimp only [bipTerm, term]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
      fun x _ ↦ ?_
    have hnj : j.1 ∉ L := Finset.disjoint_right.mp hdisj j.2
    simp [eSplit, hnj]
  rwa [← hΦ_eq]

end Papers.arxiv_2304_03234
