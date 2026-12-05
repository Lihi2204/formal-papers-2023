module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Artur Riazanov, Anastasia
   Sofronova, Dmitry Sokolov, "Top-Down Lower Bounds for Depth-Four Circuits", arXiv:2304.02555,
   https://arxiv.org/abs/2304.02555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2304_02555.Defs
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Shearer
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Lemmas, Bit Unpredictability, and Depth-3 Parity Lower Bound

Formalizes Section 4.1 (`lem:deficiency-reduction`, `lem:conditional-entropy`) and Section 2.1
(`lem:bit-unpred`, `clm:local`, and the depth-3 bounded-bottom-fan-in parity lower bound) of
*Top-Down Lower Bounds for Depth-Four Circuits* (`arXiv:2304.02555`, `depth-4.tex`).

## Main definitions

* `Papers.arxiv_2304_02555.condLawOn`: conditional distribution of `X_T` given `X_{Tᶜ} = x_{Tᶜ}`.
* `Papers.arxiv_2304_02555.fiberOn`: support fiber `{y_T : y ∈ X, y_{Tᶜ} = x_{Tᶜ}}`.

## Main results

* `Papers.arxiv_2304_02555.entropy_deficiency_reduction`: Lemma `lem:deficiency-reduction`
  (`depth-4.tex:458-466`) via Shearer's lemma.
* `Papers.arxiv_2304_02555.conditional_entropy_high_prob`: Lemma `lem:conditional-entropy`
  (`depth-4.tex:471-478`) via the chain rule and Markov's inequality.
* `Papers.arxiv_2304_02555.bit_unpredictability`: Lemma `lem:bit-unpred` (`depth-4.tex:174-182`,
  Meir–Wigderson / Smal–Talebanfard) proved unconditionally under standard Lean axioms.
* `Papers.arxiv_2304_02555.local_limit_of_not_hasBitCertificate`: Claim `clm:local`
  (`depth-4.tex:192-197`).
* `Papers.arxiv_2304_02555.depth_three_parity_lower_bound`: Section 2.1 depth-3 parity lower
  bound (`depth-4.tex:184-199`).
-/

public section

namespace Papers.arxiv_2304_02555

open Finset Cslib Cslib.Probability.PMF Cslib.Circuits.Boolean Cslib.Logic.PL

section EntropyHelpers

variable {n : ℕ}

private theorem entropy_map_restrict_le_card (P : PMF (BitString n)) (T : Finset (Fin n)) :
    entropy (P.map T.restrict) ≤ (#T : ℝ) := by
  have hle := entropy_le_log_card (P.map T.restrict)
  have hcard : Fintype.card (↥T → Bool) = 2 ^ #T := by
    simp [Fintype.card_pi]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at hle
  exact hle

private theorem entropy_bitstring_le (P : PMF (BitString n)) :
    entropy P ≤ (n : ℝ) := by
  have hle := entropy_le_log_card P
  have hcard : Fintype.card (BitString n) = 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at hle
  exact hle

/-- **Lemma (`lem:deficiency-reduction`, `depth-4.tex:458-466`)**: if `X ∈ {0, 1}^n` has
`H(X) ≥ n - k`, then for every `t ≤ n` and `δ > 0`, a uniform random `t`-subset `T` satisfies
`H(X_T) ≥ t - k * t / (δ * n)` with probability at least `1 - δ`. -/
theorem entropy_deficiency_reduction {t : ℕ} (ht : t ≤ n) (P : PMF (BitString n))
    {k δ : ℝ} (hH : (n : ℝ) - k ≤ entropy P) (hδ : 0 < δ) :
    1 - δ ≤ (#{T ∈ (univ : Finset (Fin n)).powersetCard t |
      (t : ℝ) - k * (t : ℝ) / (δ * (n : ℝ)) ≤ entropy (P.map T.restrict)} : ℝ) /
      (n.choose t : ℝ) := by
  classical
  set S : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard t
  have hScard : #S = n.choose t := by simp [S]
  have hchoose_pos : (0 : ℝ) < (n.choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos ht
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hfilt : S.filter (fun T => ((0 : ℕ) : ℝ) - k * ((0 : ℕ) : ℝ) / (δ * (n : ℝ)) ≤
        entropy (P.map T.restrict)) = S := by
      refine filter_true_of_mem fun T _ => ?_
      simp [entropy_nonneg]
    rw [hfilt, hScard, Nat.choose_zero_right, Nat.cast_one, div_one]
    linarith
  have hn_pos : 0 < n := lt_of_lt_of_le ht_pos ht
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have ht_real : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  -- Apply Shearer's lemma to all t-subsets S = powersetCard t univ.
  have hcov : ∀ i : Fin n, (n - 1).choose (t - 1) ≤ #{T : S | i ∈ T.1} := by
    intro i
    have hbij : #{T : S | i ∈ T.1} = #((univ.erase i).powersetCard (t - 1)) := by
      refine Finset.card_bij (fun T _ => T.1.erase i) ?_ ?_ ?_
      · intro T hT
        simp only [mem_filter, mem_univ, true_and] at hT
        have hTmem := mem_powersetCard.mp T.2
        rw [mem_powersetCard]
        refine ⟨fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩, ?_⟩
        rw [card_erase_of_mem hT, hTmem.2]
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [mem_filter, mem_univ, true_and] at hT₁ hT₂
        apply Subtype.ext
        rw [← insert_erase hT₁, ← insert_erase hT₂, heq]
      · intro U hU
        rw [mem_powersetCard] at hU
        have hiU : i ∉ U := fun hi => (mem_erase.mp (hU.1 hi)).1 rfl
        have hmemS : insert i U ∈ S := by
          rw [mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          rw [card_insert_of_notMem hiU, hU.2]
          omega
        refine ⟨⟨insert i U, hmemS⟩, ?_, erase_insert hiU⟩
        simp
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hshearer := mul_entropy_le_sum_entropy_map_restrict P (fun T : S => T.1) hcov
  rw [Finset.sum_coe_sort S (fun T => entropy (P.map T.restrict))] at hshearer
  have hchoose_id : (n : ℝ) * ((n - 1).choose (t - 1) : ℝ) = (n.choose t : ℝ) * (t : ℝ) := by
    have hnat : n * (n - 1).choose (t - 1) = n.choose t * t := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) (t - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have ht1 : t - 1 + 1 = t := by omega
      rw [hn1, ht1] at h1
      exact h1
    exact_mod_cast hnat
  have hsum_ge : (n.choose t : ℝ) * ((t : ℝ) - k * (t : ℝ) / (n : ℝ)) ≤
      ∑ T ∈ S, entropy (P.map T.restrict) := by
    have h1 : (n.choose t : ℝ) * (t : ℝ) / (n : ℝ) * ((n : ℝ) - k) ≤
        ((n - 1).choose (t - 1) : ℝ) * entropy P := by
      have hratio : (n.choose t : ℝ) * (t : ℝ) / (n : ℝ) = ((n - 1).choose (t - 1) : ℝ) := by
        rw [← hchoose_id, mul_div_cancel_left₀ _ hn_real.ne']
      rw [hratio]
      exact mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h2 : (n.choose t : ℝ) * ((t : ℝ) - k * (t : ℝ) / (n : ℝ)) =
        (n.choose t : ℝ) * (t : ℝ) / (n : ℝ) * ((n : ℝ) - k) := by
      field_simp [hn_real.ne']
    linarith
  have hdef_sum : ∑ T ∈ S, ((t : ℝ) - entropy (P.map T.restrict)) ≤
      (n.choose t : ℝ) * (k * (t : ℝ) / (n : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul]
    linarith
  have hgood_add_bad :
      (#{T ∈ S | (t : ℝ) - k * (t : ℝ) / (δ * (n : ℝ)) ≤ entropy (P.map T.restrict)} : ℝ) +
      (#{T ∈ S | entropy (P.map T.restrict) < (t : ℝ) - k * (t : ℝ) / (δ * (n : ℝ))} : ℝ) =
      (n.choose t : ℝ) := by
    have hnat := Finset.card_filter_add_card_filter_not
      (s := S) (p := fun T => (t : ℝ) - k * (t : ℝ) / (δ * (n : ℝ)) ≤ entropy (P.map T.restrict))
    have hnot : S.filter (fun T => ¬((t : ℝ) - k * (t : ℝ) / (δ * (n : ℝ)) ≤
        entropy (P.map T.restrict))) =
      S.filter (fun T => entropy (P.map T.restrict) < (t : ℝ) - k * (t : ℝ) / (δ * (n : ℝ))) := by
      ext T
      simp only [mem_filter, not_le]
    rw [hnot, hScard] at hnat
    exact_mod_cast hnat
  have hbad_le : (#{T ∈ S | entropy (P.map T.restrict) <
      (t : ℝ) - k * (t : ℝ) / (δ * (n : ℝ))} : ℝ) ≤ δ * (n.choose t : ℝ) := by
    by_cases hk : 0 < k
    · set c : ℝ := k * (t : ℝ) / (δ * (n : ℝ))
      have hc : 0 < c := by positivity
      have hmarkov := Finset.card_filter_mul_le_sum S
        (fun T => entropy (P.map T.restrict) < (t : ℝ) - c)
        (fun T => (t : ℝ) - entropy (P.map T.restrict)) (m := c)
        (fun T hT => by
          have hcardT : (#T : ℝ) = (t : ℝ) := by exact_mod_cast (mem_powersetCard.mp hT).2
          linarith [entropy_map_restrict_le_card P T])
        (fun T _ hT => by linarith)
      have hmul : (#{T ∈ S | entropy (P.map T.restrict) < (t : ℝ) - c} : ℝ) * c ≤
          (δ * (n.choose t : ℝ)) * c := by
        calc (#{T ∈ S | entropy (P.map T.restrict) < (t : ℝ) - c} : ℝ) * c
            ≤ ∑ T ∈ S, ((t : ℝ) - entropy (P.map T.restrict)) := hmarkov
          _ ≤ (n.choose t : ℝ) * (k * (t : ℝ) / (n : ℝ)) := hdef_sum
          _ = (δ * (n.choose t : ℝ)) * c := by
            simp only [c]
            field_simp [hδ.ne', hn_real.ne']
      exact le_of_mul_le_mul_right hmul hc
    · have hk0 : k ≤ 0 := not_lt.mp hk
      have hzero : ∑ T ∈ S, ((t : ℝ) - entropy (P.map T.restrict)) ≤ 0 := by
        have hkn : k * (t : ℝ) / (n : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk0 ht_real.le)
            hn_real.le
        exact hdef_sum.trans (mul_nonpos_of_nonneg_of_nonpos hchoose_pos.le hkn)
      have hnonneg : ∀ T ∈ S, 0 ≤ (t : ℝ) - entropy (P.map T.restrict) := fun T hT => by
        have hcardT : (#T : ℝ) = (t : ℝ) := by exact_mod_cast (mem_powersetCard.mp hT).2
        linarith [entropy_map_restrict_le_card P T]
      have hk_eq0 : k = 0 := by
        have hsum_nn : 0 ≤ ∑ T ∈ S, ((t : ℝ) - entropy (P.map T.restrict)) :=
          Finset.sum_nonneg hnonneg
        have hkn_nn : 0 ≤ k * (t : ℝ) / (n : ℝ) := by nlinarith
        have hk_nn : 0 ≤ k := by
          have := (div_nonneg_iff.mp hkn_nn)
          rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact nonneg_of_mul_nonneg_left h1 ht_real
          · linarith
        exact le_antisymm hk0 hk_nn
      have hall : ∀ T ∈ S, entropy (P.map T.restrict) = (t : ℝ) := by
        have heq := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
          (le_antisymm hzero (Finset.sum_nonneg hnonneg))
        intro T hT
        linarith [heq T hT]
      have hempty : S.filter (fun T => entropy (P.map T.restrict) <
          (t : ℝ) - k * (t : ℝ) / (δ * (n : ℝ))) = ∅ := by
        refine filter_eq_empty_iff.mpr fun T hT => ?_
        rw [hall T hT, hk_eq0]
        norm_num
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  rw [le_div_iff₀ hchoose_pos]
  nlinarith

/-- Conditional law of `X_T` given `X_{Tᶜ} = x_{Tᶜ}` (`depth-4.tex:475`). -/
noncomputable def condLawOn (P : PMF (BitString n)) (T : Finset (Fin n)) (x : BitString n) :
    PMF (↥T → Bool) :=
  conditionalSnd (P.map fun y => (Tᶜ.restrict y, T.restrict y)) (Tᶜ.restrict x)

/-- The fiber `{y_T : y ∈ X, y_{Tᶜ} = x_{Tᶜ}}` of a set of bitstrings `X` over `x_{Tᶜ}`. -/
def fiberOn (X : Finset (BitString n)) (T : Finset (Fin n)) (x : BitString n) :
    Finset (↥T → Bool) :=
  (X.filter fun y => Tᶜ.restrict y = Tᶜ.restrict x).image T.restrict

/-- Membership characterization for `fiberOn`. -/
theorem mem_fiberOn_iff {X : Finset (BitString n)} {T : Finset (Fin n)} {x : BitString n}
    {f : ↥T → Bool} :
    f ∈ fiberOn X T x ↔ ∃ y ∈ X, Tᶜ.restrict y = Tᶜ.restrict x ∧ T.restrict y = f := by
  simp only [fiberOn, mem_image, mem_filter]
  tauto

/-- The support of `condLawOn (uniformOfFinset X hX) T x` is contained in `fiberOn X T x`
whenever `x ∈ X`. -/
theorem support_condLawOn_subset_fiberOn {X : Finset (BitString n)} (hX : X.Nonempty)
    (T : Finset (Fin n)) {x : BitString n} (hx : x ∈ X) :
    (condLawOn (uniformOfFinset X hX) T x).support ⊆ (fiberOn X T x : Set (↥T → Bool)) := by
  intro b hb
  set P := uniformOfFinset X hX
  set joint := P.map fun y => (Tᶜ.restrict y, T.restrict y)
  have hfst : Tᶜ.restrict x ∈ (joint.map Prod.fst).support := by
    rw [PMF.mem_support_map_iff]
    refine ⟨(Tᶜ.restrict x, T.restrict x), ?_, rfl⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨x, (mem_support_uniformOfFinset_iff hX x).mpr hx, rfl⟩
  have hpair := (mem_support_conditionalSnd_iff joint (Tᶜ.restrict x) hfst b).mp hb
  rw [PMF.mem_support_map_iff] at hpair
  obtain ⟨y, hyP, hyeq⟩ := hpair
  have hyX : y ∈ X := (mem_support_uniformOfFinset_iff hX y).mp hyP
  have h1 : Tᶜ.restrict y = Tᶜ.restrict x := (Prod.mk.inj hyeq).1
  have h2 : T.restrict y = b := (Prod.mk.inj hyeq).2
  exact mem_coe.mpr (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyX, h1⟩, h2⟩)

/-- Entropy of `condLawOn (uniformOfFinset X hX) T x` is at most `log₂ |fiberOn X T x|`. -/
theorem entropy_condLawOn_le_logb_card_fiberOn {X : Finset (BitString n)} (hX : X.Nonempty)
    (T : Finset (Fin n)) {x : BitString n} (hx : x ∈ X) :
    entropy (condLawOn (uniformOfFinset X hX) T x) ≤ Real.logb 2 #(fiberOn X T x) :=
  entropy_le_logb_card_of_support_subset _ (support_condLawOn_subset_fiberOn hX T hx)

/-- **Lemma (`lem:conditional-entropy`, `depth-4.tex:471-478`)**: if `X ∈ {0, 1}^n` has
`H(X) ≥ n - k`, then for every `T` of size `t` and `δ > 0`,
`Pr_{x ~ X}[H(X_T | X_{Tᶜ} = x_{Tᶜ}) ≥ t - k / δ] ≥ 1 - δ`. -/
theorem conditional_entropy_high_prob {t : ℕ} (P : PMF (BitString n))
    (T : Finset (Fin n)) (hT : #T = t) {k δ : ℝ}
    (hH : (n : ℝ) - k ≤ entropy P) (hδ : 0 < δ) :
    1 - δ ≤ (P.toOuterMeasure {x | (t : ℝ) - k / δ ≤ entropy (condLawOn P T x)}).toReal := by
  classical
  set joint := P.map fun y => (Tᶜ.restrict y, T.restrict y)
  have hinj : Function.Injective (fun y : BitString n => (Tᶜ.restrict y, T.restrict y)) := by
    intro y₁ y₂ h
    funext i
    by_cases hi : i ∈ T
    · exact congrFun (Prod.mk.inj h).2 ⟨i, hi⟩
    · exact congrFun (Prod.mk.inj h).1 ⟨i, mem_compl.mpr hi⟩
  have hjoint : entropy joint = entropy P := entropy_map_of_injective P hinj
  have hfst_map : joint.map Prod.fst = P.map Tᶜ.restrict := by
    simp [joint, PMF.map_comp, Function.comp_def]
  have hfst_le : entropy (joint.map Prod.fst) ≤ (n : ℝ) - (t : ℝ) := by
    rw [hfst_map]
    have hcardTc : #Tᶜ = n - t := by
      rw [card_compl, Fintype.card_fin, hT]
    have ht_le : t ≤ n := by
      have := card_le_univ T
      simp only [Fintype.card_fin, hT] at this
      exact this
    have hle := entropy_map_restrict_le_card P Tᶜ
    rw [hcardTc, Nat.cast_sub ht_le] at hle
    exact hle
  have hcond_ge : (t : ℝ) - k ≤ conditionalEntropy joint := by
    rw [conditionalEntropy, hjoint]
    linarith
  have hcond_sum : conditionalEntropy joint =
      ∑ x : BitString n, (P x).toReal * entropy (condLawOn P T x) := by
    rw [conditionalEntropy_eq_sum, hfst_map, sum_map_mul]
    rfl
  have hpoint_le : ∀ x : BitString n, entropy (condLawOn P T x) ≤ (t : ℝ) := fun x => by
    have hle := entropy_le_log_card (condLawOn P T x)
    have hcard : Fintype.card (↥T → Bool) = 2 ^ t := by
      simp [Fintype.card_pi, hT]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one] at hle
    exact hle
  have hdef_sum : ∑ x : BitString n, (P x).toReal * ((t : ℝ) - entropy (condLawOn P T x)) ≤ k := by
    have h1 : ∑ x : BitString n, (P x).toReal * ((t : ℝ) - entropy (condLawOn P T x)) =
        (t : ℝ) - ∑ x : BitString n, (P x).toReal * entropy (condLawOn P T x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
    linarith
  have hgood_add_bad :
      (P.toOuterMeasure {x | (t : ℝ) - k / δ ≤ entropy (condLawOn P T x)}).toReal +
      (P.toOuterMeasure {x | entropy (condLawOn P T x) < (t : ℝ) - k / δ}).toReal = 1 := by
    have hcompl : ({x | (t : ℝ) - k / δ ≤ entropy (condLawOn P T x)} : Set (BitString n))ᶜ =
        {x | entropy (condLawOn P T x) < (t : ℝ) - k / δ} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [← hcompl]
    exact toOuterMeasure_toReal_add_compl P _
  have hbad_le :
      (P.toOuterMeasure {x | entropy (condLawOn P T x) < (t : ℝ) - k / δ}).toReal ≤ δ := by
    rw [toOuterMeasure_apply_toReal]
    by_cases hk : 0 < k
    · have hc : 0 < k / δ := div_pos hk hδ
      have hmul : (∑ x : BitString n, if entropy (condLawOn P T x) < (t : ℝ) - k / δ
          then (P x).toReal else 0) * (k / δ) ≤ k := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum fun x _ => ?_).trans hdef_sum
        split_ifs with hx
        · exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
        · rw [zero_mul]
          exact mul_nonneg ENNReal.toReal_nonneg (by linarith [hpoint_le x])
      have hmul' : (∑ x : BitString n, if entropy (condLawOn P T x) < (t : ℝ) - k / δ
          then (P x).toReal else 0) * (k / δ) ≤ δ * (k / δ) := by
        simpa [mul_div_cancel₀ _ hδ.ne'] using hmul
      exact le_of_mul_le_mul_right hmul' hc
    · have hk0 : k ≤ 0 := not_lt.mp hk
      have hnonneg : ∀ x ∈ (univ : Finset (BitString n)),
          0 ≤ (P x).toReal * ((t : ℝ) - entropy (condLawOn P T x)) := fun x _ =>
        mul_nonneg ENNReal.toReal_nonneg (by linarith [hpoint_le x])
      have hk_eq0 : k = 0 := le_antisymm hk0 ((Finset.sum_nonneg hnonneg).trans hdef_sum)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
        (le_antisymm (hdef_sum.trans hk0) (Finset.sum_nonneg hnonneg))
      have hsum0 : (∑ x : BitString n, if entropy (condLawOn P T x) < (t : ℝ) - k / δ
          then (P x).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · have hx0 := mul_eq_zero.mp (hall x (mem_univ x))
          rcases hx0 with hp0 | hteq
          · exact hp0
          · rw [hk_eq0, zero_div] at hx
            linarith
        · rfl
      simp only [Set.mem_ofPred_eq]
      rw [hsum0]
      exact hδ.le
  linarith

/-- Uniform-set specialization of `conditional_entropy_high_prob`: for `X ⊆ {0, 1}^n` with
`log₂ |X| ≥ n - k`, at least a `1 - δ` fraction of `x ∈ X` satisfy
`H(X_T | X_{Tᶜ} = x_{Tᶜ}) ≥ t - k / δ`. -/
theorem conditional_entropy_high_prob_finset {t : ℕ} (X : Finset (BitString n)) (hX : X.Nonempty)
    (T : Finset (Fin n)) (hT : #T = t) {k δ : ℝ}
    (hH : (n : ℝ) - k ≤ Real.logb 2 #X) (hδ : 0 < δ) :
    1 - δ ≤ (#{x ∈ X | (t : ℝ) - k / δ ≤
      entropy (condLawOn (uniformOfFinset X hX) T x)} : ℝ) / (#X : ℝ) := by
  classical
  have h1 := conditional_entropy_high_prob (uniformOfFinset X hX) T hT
    (by rwa [entropy_uniformOfFinset X hX]) hδ
  rwa [toOuterMeasure_uniformOfFinset_toReal] at h1

end EntropyHelpers

section BitUnpredictability

variable {n : ℕ}

private theorem card_perm_max_eq {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) :
    #A * #{π : Equiv.Perm (Fin n) | ∀ u ∈ A, π.symm u ≤ π.symm i} =
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  let S (a : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun π => ∀ u ∈ A, π.symm u ≤ π.symm a
  have hcard_eq : ∀ a ∈ A, #(S a) = #(S i) := by
    intro a ha
    refine Finset.card_bij (fun π _ => Equiv.swap i a * π) ?_ ?_ ?_
    · intro π hπ
      simp only [S, mem_filter, mem_univ, true_and] at hπ ⊢
      intro u hu
      have hsymm : (Equiv.swap i a * π).symm = π.symm * Equiv.swap i a := by
        simp [Equiv.Perm.mul_def]
      rw [hsymm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have hswap_mem : Equiv.swap i a u ∈ A := by
        by_cases hui : u = i
        · subst hui; simpa using ha
        · by_cases hua : u = a
          · subst hua; simpa using hi
          · rw [Equiv.swap_apply_of_ne_of_ne hui hua]; exact hu
      exact hπ _ hswap_mem
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      refine ⟨Equiv.swap i a * π, ?_, by simp [← mul_assoc]⟩
      simp only [S, mem_filter, mem_univ, true_and] at hπ ⊢
      intro u hu
      have hsymm : (Equiv.swap i a * π).symm = π.symm * Equiv.swap i a := by
        simp [Equiv.Perm.mul_def]
      rw [hsymm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hswap_mem : Equiv.swap i a u ∈ A := by
        by_cases hui : u = i
        · subst hui; simpa using ha
        · by_cases hua : u = a
          · subst hua; simpa using hi
          · rw [Equiv.swap_apply_of_ne_of_ne hui hua]; exact hu
      exact hπ _ hswap_mem
  have hdisj : (A : Set (Fin n)).PairwiseDisjoint S := by
    intro a ha b hb hab
    change Disjoint (S a) (S b)
    rw [Finset.disjoint_left]
    intro π hπa hπb
    simp only [S, mem_filter, mem_univ, true_and] at hπa hπb
    have hle1 : π.symm b ≤ π.symm a := hπa b hb
    have hle2 : π.symm a ≤ π.symm b := hπb a ha
    exact hab (π.symm.injective (le_antisymm hle2 hle1))
  have hunion : A.biUnion S = univ := by
    ext π
    simp only [mem_biUnion, mem_univ, iff_true]
    have hAne : A.Nonempty := ⟨i, hi⟩
    obtain ⟨a, haA, hmax⟩ := Finset.exists_max_image A (fun u => π.symm u) hAne
    exact ⟨a, haA, mem_filter.mpr ⟨mem_univ _, hmax⟩⟩
  have hsum : ∑ a ∈ A, #(S a) = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← card_biUnion hdisj, hunion, card_univ]
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-- Exact Smal–Talebanfard form of **Lemma (`lem:bit-unpred`, `depth-4.tex:174-182`)**:
for any nonempty `X ⊆ {0, 1}^n` with `|X| / 2^n ≥ 2^(-k)` and any `q : ℕ`,
`Pr_{(x, i) ~ X × [n]}[x contains a size-q certificate for i wrt X] ≤ k * (q + 1) / n`. -/
theorem bit_unpredictability_sharp (hn : 1 ≤ n) (X : Finset (BitString n)) (hX : X.Nonempty)
    {k : ℝ} (hden : (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n) (q : ℕ) :
    (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) /
      ((#X : ℝ) * (n : ℝ)) ≤ k * ((q : ℝ) + 1) / (n : ℝ) := by
  classical
  have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast hX.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Lower bound on entropy of uniform distribution on X.
  have hH_ge : (n : ℝ) - k ≤ entropy (uniformOfFinset X hX) := by
    rw [entropy_uniformOfFinset X hX]
    have hmul : (2 : ℝ) ^ ((n : ℝ) - k) ≤ (#X : ℝ) := by
      have h1 : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ n ≤ (#X : ℝ) := (le_div_iff₀ h2n_pos).mp hden
      have h2 : (2 : ℝ) ^ ((n : ℝ) - k) = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ n := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_comm]
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hmul
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  -- For each permutation π and coordinate i, define the prefix set before i in π.
  let before (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
    univ.filter fun u => π.symm u < π.symm i
  let detByBefore (π : Equiv.Perm (Fin n)) (i : Fin n) (x : BitString n) : Prop :=
    ∃ Q ⊆ before π i, #Q ≤ q ∧ IsBitCertificate X i Q (Q.restrict x)
  -- For every fixed permutation π, chain rule + determined conditional entropy bound.
  have hperm_bound : ∀ π : Equiv.Perm (Fin n),
      (n : ℝ) - k ≤ (n : ℝ) - (∑ i : Fin n, ∑ x ∈ X,
        if detByBefore π i x then (1 : ℝ) else 0) / (#X : ℝ) := by
    intro π
    let P := uniformOfFinset X hX
    let Pπ := P.map fun (x : BitString n) (j : Fin n) => x (π j)
    have hPπ : entropy Pπ = entropy P := by
      refine entropy_map_of_injective P fun x₁ x₂ h => funext fun i => ?_
      have := congrFun h (π.symm i)
      simpa using this
    have hchain : entropy Pπ =
        ∑ j : Fin n, conditionalEntropy
          (Pπ.map fun y => ((univ.filter (· < j)).restrict y, y j)) := by
      rw [← entropy_map_restrict_univ Pπ, entropy_map_restrict_eq_sum Pπ univ]
    have hstep : ∀ j : Fin n,
        conditionalEntropy (Pπ.map fun y => ((univ.filter (· < j)).restrict y, y j)) ≤
          1 - (∑ x ∈ X, if detByBefore π (π j) x then (1 : ℝ) else 0) / (#X : ℝ) := by
      intro j
      let i := π j
      let S := before π i
      have hS_eq : ∀ u : Fin n, u ∈ S ↔ π.symm u < j := fun u => by
        simp [S, before, i]
      -- Re-index the observation from `univ.filter (· < j)` to `S = before π i`.
      let reidx : (↥(univ.filter (· < j)) → Bool) → (↥S → Bool) :=
        fun f u => f ⟨π.symm u.1, mem_filter.mpr ⟨mem_univ _, (hS_eq u.1).mp u.2⟩⟩
      have hcond_le : conditionalEntropy
          (Pπ.map fun y => ((univ.filter (· < j)).restrict y, y j)) ≤
          conditionalEntropy (P.map fun x => (S.restrict x, x i)) := by
        have h1 := conditionalEntropy_map_fst_ge
          (Pπ.map fun y => ((univ.filter (· < j)).restrict y, y j)) reidx
        have hmap_eq : (Pπ.map fun y => ((univ.filter (· < j)).restrict y, y j)).map
            (fun pair => (reidx pair.1, pair.2)) = P.map (fun x => (S.restrict x, x i)) := by
          rw [PMF.map_comp, PMF.map_comp]
          congr 1
          funext x
          ext u
          · simp [reidx, Finset.restrict]
          · simp [i]
        rwa [hmap_eq] at h1
      -- Apply `conditionalEntropy_map_le_of_determined` on `uniformOfFintype X`.
      let : Nonempty {x // x ∈ X} := ⟨⟨hX.choose, hX.choose_spec⟩⟩
      let U : PMF {x // x ∈ X} := uniformOfFintype {x // x ∈ X}
      have hUmap : U.map (fun x : {x // x ∈ X} => (S.restrict x.1, x.1 i)) =
          P.map (fun x => (S.restrict x, x i)) := by
        have hval : U.map Subtype.val = P := uniformOfFintype_finset_map_val X
        rw [← hval, PMF.map_comp]
        rfl
      let bad (a : ↥S → Bool) : Prop :=
        ¬(∀ x ∈ X, ∀ y ∈ X, S.restrict x = a → S.restrict y = a → x i = y i)
      have hdet := conditionalEntropy_map_le_of_determined U
        (fun x : {x // x ∈ X} => S.restrict x.1) (fun x : {x // x ∈ X} => x.1 i) bad
        (fun x y hgood hxy => by
          have hg : ∀ x' ∈ X, ∀ y' ∈ X, S.restrict x' = S.restrict x.1 →
              S.restrict y' = S.restrict x.1 → x' i = y' i := not_not.mp hgood
          exact hg x.1 x.2 y.1 y.2 rfl hxy.symm)
      rw [hUmap] at hdet
      have hcard_bool : Real.logb 2 (Fintype.card Bool) = 1 := by
        simp [Fintype.card_bool, Real.logb_self_eq_one]
      simp only [hcard_bool] at hdet
      have hsum_le : (∑ x : {x // x ∈ X}, (U x).toReal *
          if bad (S.restrict x.1) then (1 : ℝ) else 0) ≤
          1 - (∑ x ∈ X, if detByBefore π i x then (1 : ℝ) else 0) / (#X : ℝ) := by
        have hUx : ∀ x : {x // x ∈ X}, (U x).toReal = (#X : ℝ)⁻¹ := fun x => by
          simp [U, uniformOfFintype_apply, Fintype.card_coe]
        simp_rw [hUx, ← Finset.mul_sum, Finset.sum_coe_sort X (fun x =>
          if bad (S.restrict x) then (1 : ℝ) else 0)]
        rw [inv_mul_eq_div, le_sub_iff_add_le, ← add_div, div_le_one hXpos,
          ← Finset.sum_add_distrib]
        calc ∑ x ∈ X, ((if bad (S.restrict x) then (1 : ℝ) else 0) +
              (if detByBefore π i x then (1 : ℝ) else 0))
            ≤ ∑ _x ∈ X, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x hx => ?_
              by_cases hdetx : detByBefore π i x
              · have hnotbad : ¬bad (S.restrict x) := by
                  simp only [bad, not_not]
                  rcases hdetx with ⟨Q, hQS, _, hQcert⟩
                  rcases (isBitCertificate_iff.mp hQcert) with ⟨_, b, hb⟩
                  intro x₁ hx₁ x₂ hx₂ h1 h2
                  have hQ1 : Q.restrict x₁ = Q.restrict x :=
                    funext fun u => congrFun h1 ⟨u.1, hQS u.2⟩
                  have hQ2 : Q.restrict x₂ = Q.restrict x :=
                    funext fun u => congrFun h2 ⟨u.1, hQS u.2⟩
                  rw [hb x₁ hx₁ hQ1, hb x₂ hx₂ hQ2]
                simp [hnotbad, hdetx]
              · split_ifs <;> linarith
          _ = (#X : ℝ) := by simp
      exact hcond_le.trans (hdet.trans hsum_le)
    calc (n : ℝ) - k
        ≤ entropy P := hH_ge
      _ = entropy Pπ := hPπ.symm
      _ = ∑ j : Fin n, conditionalEntropy
            (Pπ.map fun y => ((univ.filter (· < j)).restrict y, y j)) := hchain
      _ ≤ ∑ j : Fin n, (1 - (∑ x ∈ X, if detByBefore π (π j) x then (1 : ℝ) else 0) / (#X : ℝ)) :=
            Finset.sum_le_sum fun j _ => hstep j
      _ = (n : ℝ) - (∑ j : Fin n, ∑ x ∈ X, if detByBefore π (π j) x then (1 : ℝ) else 0) /
            (#X : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, ← Finset.sum_div]
      _ = (n : ℝ) - (∑ i : Fin n, ∑ x ∈ X, if detByBefore π i x then (1 : ℝ) else 0) /
            (#X : ℝ) := by
            congr 2
            exact Fintype.sum_equiv π _ _ (fun _ => rfl)
  -- Sum `hperm_bound` over all permutations π ∈ S_n.
  have htotal : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((n : ℝ) - k) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (n : ℝ) -
      (∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ x ∈ X,
        if detByBefore π i x then (1 : ℝ) else 0) / (#X : ℝ) := by
    have hsum := Finset.sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n))))
      fun π _ => hperm_bound π
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.sum_div] at hsum
    exact hsum
  -- Lower bound the triple sum via `card_perm_max_eq`.
  have htriple_ge : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((q : ℝ) + 1) *
      (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) ≤
      ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ x ∈ X,
        if detByBefore π i x then (1 : ℝ) else 0 := by
    have hswap : (∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ x ∈ X,
        if detByBefore π i x then (1 : ℝ) else 0) =
        ∑ p ∈ X ×ˢ (univ : Finset (Fin n)), ∑ π : Equiv.Perm (Fin n),
          if detByBefore π p.2 p.1 then (1 : ℝ) else 0 := by
      calc (∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ x ∈ X,
            if detByBefore π i x then (1 : ℝ) else 0)
          = ∑ π : Equiv.Perm (Fin n), ∑ x ∈ X, ∑ i : Fin n,
              if detByBefore π i x then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x ∈ X, ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n,
              if detByBefore π i x then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ x ∈ X, ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n),
              if detByBefore π i x then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p ∈ X ×ˢ (univ : Finset (Fin n)), ∑ π : Equiv.Perm (Fin n),
              if detByBefore π p.2 p.1 then (1 : ℝ) else 0 :=
            (Finset.sum_product (s := X) (t := (univ : Finset (Fin n)))
              (f := fun p => ∑ π : Equiv.Perm (Fin n),
                if detByBefore π p.2 p.1 then (1 : ℝ) else 0)).symm
    rw [hswap]
    have hcard_eq_sum :
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((q : ℝ) + 1) *
          (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) =
        ∑ p ∈ X ×ˢ (univ : Finset (Fin n)),
          if HasBitCertificate X p.2 q p.1
          then (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((q : ℝ) + 1) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : HasBitCertificate X p.2 q p.1 <;> simp [h]
    rw [hcard_eq_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with hcert
    · rcases (hasBitCertificate_iff.mp hcert) with ⟨Q₀, hQ₀card, hQ₀cert⟩
      have hiQ₀ : p.2 ∉ Q₀ := (isBitCertificate_iff.mp hQ₀cert).1
      let A : Finset (Fin n) := insert p.2 Q₀
      have hAcard : #A ≤ q + 1 := by
        rw [card_insert_of_notMem hiQ₀]; omega
      have hApos : (0 : ℝ) < (#A : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨p.2, mem_insert_self _ _⟩
      have hperm := card_perm_max_eq A p.2 (mem_insert_self _ _)
      have hperm_real : (#A : ℝ) *
          (#{π : Equiv.Perm (Fin n) | ∀ u ∈ A, π.symm u ≤ π.symm p.2} : ℝ) =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hperm
      have hsub : (univ.filter fun π : Equiv.Perm (Fin n) => ∀ u ∈ A, π.symm u ≤ π.symm p.2) ⊆
          (univ.filter fun π : Equiv.Perm (Fin n) => detByBefore π p.2 p.1) := by
        intro π hπ
        simp only [mem_filter, mem_univ, true_and] at hπ ⊢
        refine ⟨Q₀, ?_, hQ₀card, hQ₀cert⟩
        intro u hu
        simp only [before, mem_filter, mem_univ, true_and]
        have hle := hπ u (mem_insert_of_mem hu)
        have hne : u ≠ p.2 := fun h => hiQ₀ (h ▸ hu)
        exact lt_of_le_of_ne hle (fun heq => hne (π.symm.injective heq))
      have hcnt : (#{π : Equiv.Perm (Fin n) | ∀ u ∈ A, π.symm u ≤ π.symm p.2} : ℝ) ≤
          ∑ π : Equiv.Perm (Fin n), if detByBefore π p.2 p.1 then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
        exact_mod_cast card_le_card hsub
      have hdiv : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((q : ℝ) + 1) ≤
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (#A : ℝ) := by
        gcongr
        exact_mod_cast hAcard
      have heq : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (#A : ℝ) =
          (#{π : Equiv.Perm (Fin n) | ∀ u ∈ A, π.symm u ≤ π.symm p.2} : ℝ) := by
        rw [← hperm_real, mul_div_cancel_left₀ _ hApos.ne']
      linarith
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hbound : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((q : ℝ) + 1) *
      (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) / (#X : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * k := by
    have h1 := div_le_div_of_nonneg_right htriple_ge hXpos.le
    linarith
  have hbound2 : (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) /
      (#X : ℝ) ≤ k * ((q : ℝ) + 1) := by
    have h1 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        ((#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) / (#X : ℝ)) ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (k * ((q : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_right hbound hq1_pos.le
      have hlhs : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((q : ℝ) + 1) *
          (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) /
          (#X : ℝ) * ((q : ℝ) + 1) =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ((#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) /
            (#X : ℝ)) := by
        field_simp [hq1_pos.ne', hXpos.ne']
      linarith
    exact le_of_mul_le_mul_left h1 hperm_pos
  rw [← div_div]
  exact div_le_div_of_nonneg_right hbound2 hn_pos.le

/-- **Lemma (`lem:bit-unpred`, `depth-4.tex:174-182`, Meir–Wigderson 2019)**:
for `X ⊆ {0, 1}^n` with `|X| / 2^n ≥ 2^(-k)` and `q ≥ 1`,
`Pr_{(x, i) ~ X × [n]}[x contains a size-q certificate for i wrt X] ≤ 2 * k * q / n`. -/
theorem bit_unpredictability (hn : 1 ≤ n) (X : Finset (BitString n)) (hX : X.Nonempty)
    {k : ℝ} (hden : (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n) {q : ℕ} (hq : 1 ≤ q) :
    (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) /
      ((#X : ℝ) * (n : ℝ)) ≤ 2 * k * (q : ℝ) / (n : ℝ) := by
  have hk_nonneg : 0 ≤ k := by
    have hXle : (#X : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : #X ≤ Fintype.card (BitString n) := card_le_univ X
      have h2 : Fintype.card (BitString n) = 2 ^ n := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact_mod_cast h2 ▸ h1
    have hle1 : (2 : ℝ) ^ (-k) ≤ 1 := hden.trans ((div_le_one (by positivity)).mpr hXle)
    by_contra hklt
    push Not at hklt
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (-k) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  have h1 := bit_unpredictability_sharp hn X hX hden q
  have hq1 : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 q p.1} : ℝ) /
        ((#X : ℝ) * (n : ℝ))
      ≤ k * ((q : ℝ) + 1) / (n : ℝ) := h1
    _ ≤ k * (2 * (q : ℝ)) / (n : ℝ) := by gcongr
    _ = 2 * k * (q : ℝ) / (n : ℝ) := by ring

/-- **Claim (`clm:local`, `depth-4.tex:192-197`)**: if `x* ∈ X` has no size-`q` bit certificate
for `i` wrt `X`, then `y := update x* i (!x* i)` is a `q`-local limit of `X`: for every `Q ⊆ [n]`
with `|Q| ≤ q`, there exists `x ∈ X` agreeing with `y` on `Q`. -/
theorem local_limit_of_not_hasBitCertificate {X : Finset (BitString n)} {i : Fin n} {q : ℕ}
    {x : BitString n} (hno : ¬HasBitCertificate X i q x) (Q : Finset (Fin n)) (hQ : #Q ≤ q) :
    ∃ x' ∈ X, ∀ j ∈ Q, x' j = Function.update x i (!x i) j := by
  have hnoB : ¬HasBlockCertificate X {i} q x :=
    (hasBitCertificate_iff_hasBlockCertificate_singleton X i q x).not.mp hno
  refine exists_eq_on_of_not_hasBlockCertificate hnoB hQ fun j hj => ?_
  have hji : j ≠ i := by simpa using hj
  simp [Function.update, hji]

/-- **Section 2.1 Depth-3 Parity Lower Bound (`depth-4.tex:184-199`)**:
every `Σ₃` (`∨ ∘ ∧ ∘ ∨`) circuit of bottom fan-in at most `b ≥ 1` computing `n`-bit parity
(`n ≥ 1`) has top fan-in at least `2 ^ (n / (2 * b) - 1) / 2` (in particular, `2 ^ (Ω(√n))` when
`b ≤ √n`). -/
theorem depth_three_parity_lower_bound (hn : 1 ≤ n) {s b : ℕ} (hb : 1 ≤ b)
    (sigmaF : AltFormula n 3) (hS : Sigma3BoundedBottom s b sigmaF)
    (hcomp : ∀ x, AltFormula.eval .or sigmaF x = parity n x) :
    (2 : ℝ) ^ ((n : ℝ) / (2 * (b : ℝ)) - 1) ≤ (s : ℝ) := by
  classical
  by_contra! hs_lt
  have hones_card : #{x : BitString n | parity n x = true} = 2 ^ (n - 1) :=
    card_filter_parity_eq_true hn
  -- Every 1-input of parity is accepted by some CNF Γ ∈ sigmaF.
  have hcover : (univ.filter fun x : BitString n => parity n x = true) ⊆
      sigmaF.toFinset.biUnion fun Γ => univ.filter fun x => CNF.eval x Γ = true := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have hev : AltFormula.eval .or sigmaF x = true := by rw [hcomp x, hx]
    simp only [AltFormula.eval, List.any_eq_true] at hev
    obtain ⟨Γ, hΓmem, hΓeval⟩ := hev
    exact mem_biUnion.mpr ⟨Γ, List.mem_toFinset.mpr hΓmem,
      mem_filter.mpr ⟨mem_univ _, hΓeval⟩⟩
  have hsum_ge : 2 ^ (n - 1) ≤ ∑ Γ ∈ sigmaF.toFinset, #{x : BitString n | CNF.eval x Γ = true} := by
    calc 2 ^ (n - 1)
        = #{x : BitString n | parity n x = true} := hones_card.symm
      _ ≤ #(sigmaF.toFinset.biUnion fun Γ => univ.filter fun x => CNF.eval x Γ = true) :=
          card_le_card hcover
      _ ≤ ∑ Γ ∈ sigmaF.toFinset, #{x : BitString n | CNF.eval x Γ = true} := card_biUnion_le
  have hSne : sigmaF.toFinset.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_ge
    have : 0 < 2 ^ (n - 1) := by positivity
    omega
  obtain ⟨Γ, hΓmem, hΓmax⟩ := Finset.exists_max_image sigmaF.toFinset
    (fun Γ => #{x : BitString n | CNF.eval x Γ = true}) hSne
  have hΓin : Γ ∈ sigmaF := List.mem_toFinset.mp hΓmem
  set X : Finset (BitString n) := univ.filter fun x => CNF.eval x Γ = true
  have hSlen : #sigmaF.toFinset ≤ s :=
    (List.toFinset_card_le sigmaF).trans (sigma3BoundedBottom_iff.mp hS).1
  have hXmul : 2 ^ (n - 1) ≤ s * #X := by
    calc 2 ^ (n - 1)
        ≤ ∑ Γ' ∈ sigmaF.toFinset, #{x : BitString n | CNF.eval x Γ' = true} := hsum_ge
      _ ≤ ∑ _Γ' ∈ sigmaF.toFinset, #X := Finset.sum_le_sum fun Γ' hΓ' => hΓmax Γ' hΓ'
      _ = #sigmaF.toFinset * #X := by simp [X]
      _ ≤ s * #X := Nat.mul_le_mul_right _ hSlen
  have hs_pos : 0 < s := by
    by_contra hs0
    have : s = 0 := by omega
    rw [this, zero_mul] at hXmul
    have : 0 < 2 ^ (n - 1) := by positivity
    omega
  have hXne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hX0
    rw [hX0, card_empty, mul_zero] at hXmul
    have : 0 < 2 ^ (n - 1) := by positivity
    omega
  -- X ⊆ parity⁻¹(1) because sigmaF accepts X and computes parity.
  have hXpar : ∀ x ∈ X, parity n x = true := by
    intro x hx
    have hΓx : CNF.eval x Γ = true := (mem_filter.mp hx).2
    have hSx : AltFormula.eval .or sigmaF x = true := by
      simp only [AltFormula.eval, List.any_eq_true]
      exact ⟨Γ, hΓin, hΓx⟩
    rw [← hcomp x, hSx]
  -- Apply bit unpredictability with k = log₂(2 s) < n / (2 b).
  set k : ℝ := Real.logb 2 (2 * (s : ℝ))
  have hs_real : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have h2s_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hden : (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n := by
    have hpow : (2 : ℝ) ^ (-k) = (2 * (s : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h2s_pos]
    rw [hpow, le_div_iff₀ (by positivity)]
    have hXmul_r : (2 : ℝ) ^ (n - 1) ≤ (s : ℝ) * (#X : ℝ) := by exact_mod_cast hXmul
    have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ, mul_comm]
    rw [h2n, inv_mul_eq_div, div_le_iff₀ h2s_pos]
    nlinarith
  have hk_lt : k < (n : ℝ) / (2 * (b : ℝ)) := by
    have hlt2 : 2 * (s : ℝ) < (2 : ℝ) ^ ((n : ℝ) / (2 * (b : ℝ))) := by
      have h1 : (2 : ℝ) ^ ((n : ℝ) / (2 * (b : ℝ))) =
          2 * (2 : ℝ) ^ ((n : ℝ) / (2 * (b : ℝ)) - 1) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg_one]
        ring
      linarith
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) h2s_pos hlt2
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hunpred := bit_unpredictability hn X hXne hden hb
  have hlt1 : 2 * k * (b : ℝ) / (n : ℝ) < 1 := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_one hn_pos]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (b : ℝ))).mp hk_lt
    linarith
  have hprob_lt : (#{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 b p.1} : ℝ) <
      (#X : ℝ) * (n : ℝ) := by
    have hdenom : (0 : ℝ) < (#X : ℝ) * (n : ℝ) := by
      have h1 : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast hXne.card_pos
      have h2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    exact (div_lt_one hdenom).mp (hunpred.trans_lt hlt1)
  have hcard_lt : #{p ∈ X ×ˢ (univ : Finset (Fin n)) | HasBitCertificate X p.2 b p.1} <
      #(X ×ˢ (univ : Finset (Fin n))) := by
    rw [card_product, card_univ, Fintype.card_fin]
    exact_mod_cast hprob_lt
  obtain ⟨⟨x, i⟩, hxi_mem, hno⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hxX : x ∈ X := (mem_product.mp hxi_mem).1
  have hno_cert : ¬HasBitCertificate X i b x := fun hc => hno (mem_filter.mpr ⟨hxi_mem, hc⟩)
  -- Flipping bit i gives y with parity(y) = false, yet every clause of Γ accepts y.
  let y : BitString n := Function.update x i (!x i)
  have hy_par : parity n y = false := by
    rw [parity_update_not, hXpar x hxX]
    rfl
  have hΓy : CNF.eval y Γ = true := by
    rw [CNF.eval_eq_true_iff]
    intro Λ hΛ
    let Q : Finset (Fin n) := (Λ.map Prod.fst).toFinset
    have hQcard : #Q ≤ b :=
      (List.toFinset_card_le _).trans
        (by rw [List.length_map]; exact (sigma3BoundedBottom_iff.mp hS).2 Γ hΓin Λ hΛ)
    obtain ⟨x', hx'X, hx'eq⟩ := local_limit_of_not_hasBitCertificate hno_cert Q hQcard
    have hΛx' : Clause.eval x' Λ = true :=
      (CNF.eval_eq_true_iff x' Γ).mp (mem_filter.mp hx'X).2 Λ hΛ
    rw [Clause.eval_eq_true_iff] at hΛx' ⊢
    obtain ⟨l, hlmem, hlval⟩ := hΛx'
    refine ⟨l, hlmem, ?_⟩
    have hlQ : l.1 ∈ Q := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hlmem, rfl⟩)
    change Function.update x i (!x i) l.1 = l.2
    rw [← hx'eq l.1 hlQ, hlval]
  have hSy : AltFormula.eval .or sigmaF y = true := by
    simp only [AltFormula.eval, List.any_eq_true]
    exact ⟨Γ, hΓin, hΓy⟩
  rw [hcomp y, hy_par] at hSy
  exact Bool.false_ne_true hSy

end BitUnpredictability

end Papers.arxiv_2304_02555
