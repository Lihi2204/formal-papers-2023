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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_02555.Defs
import Cslib.Probability.PMF
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02555.Entropy
import Papers.arxiv_2304_02555.Shatter

/-!
# Block Unpredictability Lemma

Formalizes Section 4.3 (`cl:certificate-separation` and `thm:unpred`, `depth-4.tex:242-250,
561-601`) of *Top-Down Lower Bounds for Depth-Four Circuits* (`arXiv:2304.02555`, `depth-4.tex`).

## Main definitions

* `Papers.arxiv_2304_02555.HasDisjointBlockCertificate`: event `E'` that `x` contains a
  size-`q` block certificate for `R` disjoint from `T` (`depth-4.tex:566`).

## Main results

* `Papers.arxiv_2304_02555.certificate_separation_prob`: Claim `cl:certificate-separation`
  (`depth-4.tex:568-576`), `Pr[E' | E] ≥ 1 - q * t / n`.
* `Papers.arxiv_2304_02555.block_unpredictability`: Lemma `thm:unpred` (`depth-4.tex:242-250`)
  for `k = 0 ∨ 1 ≤ k` (and `block_unpredictability_nat` for all `k : ℕ`).
* `Papers.arxiv_2304_02555.block_unpredictability_counterexample_small_k`: witness showing that
  allowing real `k ∈ (0, 1)` refutes the literal `O(k q r / n)^(1/6)` bound.
-/

public section

namespace Papers.arxiv_2304_02555

open Finset Cslib Cslib.BitString Cslib.Probability.PMF

section CertificateSeparation

variable {n : ℕ}

/-- Event `E'` from `depth-4.tex:566`: `x` contains a size-at-most-`q` certificate `(Q, x_Q)` for
`R` wrt `X` such that `Q ∩ T = ∅`. -/
def HasDisjointBlockCertificate (X : Finset (BitString n)) (T R : Finset (Fin n)) (q : ℕ)
    (x : BitString n) : Prop :=
  ∃ Q : Finset (Fin n), #Q ≤ q ∧ Disjoint Q T ∧ IsBlockCertificate X R Q (Q.restrict x)

theorem hasDisjointBlockCertificate_iff (X : Finset (BitString n)) (T R : Finset (Fin n))
    (q : ℕ) (x : BitString n) :
    HasDisjointBlockCertificate X T R q x ↔
      ∃ Q : Finset (Fin n), #Q ≤ q ∧ Disjoint Q T ∧
        IsBlockCertificate X R Q (Q.restrict x) := Iff.rfl

instance instDecidableHasDisjointBlockCertificate (X : Finset (BitString n))
    (T R : Finset (Fin n)) (q : ℕ) (x : BitString n) :
    Decidable (HasDisjointBlockCertificate X T R q x) :=
  decidable_of_iff _ (hasDisjointBlockCertificate_iff X T R q x).symm

/-- Whenever `R ⊆ T`, `HasDisjointBlockCertificate X T R q x` implies
`HasBlockCertificate X R q x`. -/
theorem HasDisjointBlockCertificate.toHasBlockCertificate {X : Finset (BitString n)}
    {T R : Finset (Fin n)} {q : ℕ} {x : BitString n}
    (h : HasDisjointBlockCertificate X T R q x) : HasBlockCertificate X R q x := by
  rcases h with ⟨Q, hQ, _, hcert⟩
  exact hasBlockCertificate_iff.mpr ⟨Q, hQ, hcert⟩

/-- For fixed `R ∈ ([n] choose r)` and `i ∉ R`, the fraction of `T ∈ ([n] choose t)` containing
`R` that also contain `i` is at most `t / n`. -/
private theorem card_superset_contains_elem_le {r t : ℕ} (hrt : r ≤ t) (htn : t ≤ n)
    (hn : 1 ≤ n) {R : Finset (Fin n)} (hR : #R = r) {i : Fin n} (hi : i ∉ R) :
    (#((univ.powersetCard t).filter fun T => R ⊆ T ∧ i ∈ T) : ℝ) ≤
      ((t : ℝ) / (n : ℝ)) * ((n - r).choose (t - r) : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases Nat.eq_or_lt_of_le hrt with rfl | hrt_lt
  · have hemp : (univ.powersetCard r).filter (fun T => R ⊆ T ∧ i ∈ T) = ∅ := by
      refine filter_eq_empty_iff.mpr fun T hT => ?_
      rintro ⟨hRT, hiT⟩
      have hTc : #T = r := (mem_powersetCard.mp hT).2
      have heq : R = T := Finset.eq_of_subset_of_card_le hRT (by omega)
      exact hi (heq ▸ hiT)
    rw [hemp, card_empty, Nat.cast_zero]
    positivity
  have hbij : #((univ.powersetCard t).filter fun T => R ⊆ T ∧ i ∈ T) =
      (n - r - 1).choose (t - r - 1) := by
    have h1 : #((univ.powersetCard t).filter fun T => R ⊆ T ∧ i ∈ T) =
        #((insert i R)ᶜ.powersetCard (t - r - 1)) := by
      refine Finset.card_bij (fun T _ => T \ insert i R) ?_ ?_ ?_
      · intro T hT
        simp only [mem_filter, mem_powersetCard] at hT ⊢
        have hsub : insert i R ⊆ T := insert_subset_iff.mpr ⟨hT.2.2, hT.2.1⟩
        refine ⟨fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2, ?_⟩
        rw [card_sdiff_of_subset hsub, hT.1.2, card_insert_of_notMem hi, hR]; omega
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : insert i R ⊆ T₁ :=
          insert_subset_iff.mpr ⟨(mem_filter.mp hT₁).2.2, (mem_filter.mp hT₁).2.1⟩
        have h2 : insert i R ⊆ T₂ :=
          insert_subset_iff.mpr ⟨(mem_filter.mp hT₂).2.2, (mem_filter.mp hT₂).2.1⟩
        rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
      · intro V hV
        rw [mem_powersetCard] at hV
        have hdisj : Disjoint (insert i R) V := Finset.disjoint_left.mpr fun j hj1 hj2 =>
          (mem_compl.mp (hV.1 hj2)) hj1
        refine ⟨insert i R ∪ V, ?_, union_sdiff_cancel_left hdisj⟩
        rw [mem_filter, mem_powersetCard]
        refine ⟨⟨subset_univ _, ?_⟩, subset_trans (subset_insert i R) subset_union_left,
          mem_union_left V (mem_insert_self i R)⟩
        rw [card_union_of_disjoint hdisj, card_insert_of_notMem hi, hR, hV.2]; omega
    rw [h1, card_powersetCard, card_compl, Fintype.card_fin, card_insert_of_notMem hi, hR]
    rw [show n - (r + 1) = n - r - 1 by omega]
  rw [hbij]
  have hchoose_id : (n - r) * (n - r - 1).choose (t - r - 1) =
      (n - r).choose (t - r) * (t - r) := by
    have h1 := Nat.add_one_mul_choose_eq (n - r - 1) (t - r - 1)
    have hn1 : n - r - 1 + 1 = n - r := by omega
    have ht1 : t - r - 1 + 1 = t - r := by omega
    rw [hn1, ht1] at h1
    exact h1
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by
    have : 0 < n - r := by omega
    exact_mod_cast this
  have hchoose_r : ((n - r : ℕ) : ℝ) * ((n - r - 1).choose (t - r - 1) : ℝ) =
      ((n - r).choose (t - r) : ℝ) * ((t - r : ℕ) : ℝ) := by exact_mod_cast hchoose_id
  have htr_le : ((t - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ≤ (t : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hnr_pos hn_pos]
    have hnat : (t - r) * n ≤ t * (n - r) := by
      have h1 : (t - r) * n + r * n = t * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hrt]
      have h2 : t * (n - r) + r * t = t * n := by
        rw [mul_comm r t, ← Nat.mul_add, Nat.sub_add_cancel (hrt.trans htn)]
      have h3 : r * t ≤ r * n := Nat.mul_le_mul_left r htn
      omega
    exact_mod_cast hnat
  calc ((n - r - 1).choose (t - r - 1) : ℝ)
      = ((t - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) * ((n - r).choose (t - r) : ℝ) := by
        field_simp [hnr_pos.ne']; linarith
    _ ≤ ((t : ℝ) / (n : ℝ)) * ((n - r).choose (t - r) : ℝ) :=
        mul_le_mul_of_nonneg_right htr_le (Nat.cast_nonneg _)

/-- **Claim (`cl:certificate-separation`, `depth-4.tex:568-576`)**:
for any fixed `(x, R)` satisfying event `E` (`HasBlockCertificate X R q x`), at least a
`1 - q * t / n` fraction of `T ∈ ([n] choose t)` containing `R` satisfy event `E'`
(`HasDisjointBlockCertificate X T R q x`). -/
theorem certificate_separation_pointwise {r t q : ℕ} (hrt : r ≤ t) (htn : t ≤ n) (hn : 1 ≤ n)
    (X : Finset (BitString n)) {R : Finset (Fin n)} (hR : #R = r) {x : BitString n}
    (hE : HasBlockCertificate X R q x) :
    (#((univ.powersetCard t).filter fun T => R ⊆ T ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ) ≤
      ((q : ℝ) * (t : ℝ) / (n : ℝ)) * ((n - r).choose (t - r) : ℝ) := by
  classical
  rcases hasBlockCertificate_iff.mp hE with ⟨Q₀, hQ₀card, hQ₀cert⟩
  have hsub : ((univ.powersetCard t).filter fun T =>
      R ⊆ T ∧ ¬HasDisjointBlockCertificate X T R q x) ⊆
      Q₀.biUnion fun i => (univ.powersetCard t).filter fun T => R ⊆ T ∧ i ∈ T := by
    intro T hT
    simp only [mem_filter] at hT
    have hnotdisj : ¬Disjoint Q₀ T := fun hdisj => hT.2.2 ⟨Q₀, hQ₀card, hdisj, hQ₀cert⟩
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨i, hiQ₀, hiT⟩ := hnotdisj
    exact mem_biUnion.mpr ⟨i, hiQ₀, mem_filter.mpr ⟨hT.1, hT.2.1, hiT⟩⟩
  have hcard_le : #((univ.powersetCard t).filter fun T =>
      R ⊆ T ∧ ¬HasDisjointBlockCertificate X T R q x) ≤
      ∑ i ∈ Q₀, #((univ.powersetCard t).filter fun T => R ⊆ T ∧ i ∈ T) :=
    (card_le_card hsub).trans card_biUnion_le
  have hcard_r : (#((univ.powersetCard t).filter fun T =>
      R ⊆ T ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ) ≤
      ∑ i ∈ Q₀, (#((univ.powersetCard t).filter fun T => R ⊆ T ∧ i ∈ T) : ℝ) := by
    exact_mod_cast hcard_le
  have hterm : ∀ i ∈ Q₀,
      (#((univ.powersetCard t).filter fun T => R ⊆ T ∧ i ∈ T) : ℝ) ≤
        ((t : ℝ) / (n : ℝ)) * ((n - r).choose (t - r) : ℝ) := fun i hi =>
    card_superset_contains_elem_le hrt htn hn hR
      (Finset.disjoint_left.mp (isBlockCertificate_iff.mp hQ₀cert).1 hi)
  calc (#((univ.powersetCard t).filter fun T =>
        R ⊆ T ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ)
      ≤ ∑ i ∈ Q₀, (#((univ.powersetCard t).filter fun T => R ⊆ T ∧ i ∈ T) : ℝ) := hcard_r
    _ ≤ ∑ _i ∈ Q₀, ((t : ℝ) / (n : ℝ)) * ((n - r).choose (t - r) : ℝ) := Finset.sum_le_sum hterm
    _ = (#Q₀ : ℝ) * (((t : ℝ) / (n : ℝ)) * ((n - r).choose (t - r) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (((t : ℝ) / (n : ℝ)) * ((n - r).choose (t - r) : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hQ₀card) (by positivity)
    _ = ((q : ℝ) * (t : ℝ) / (n : ℝ)) * ((n - r).choose (t - r) : ℝ) := by ring

/-- **Claim (`cl:certificate-separation`, `depth-4.tex:568-576`)**, averaged over `(x, T, R)`:
`Pr[E' | E] ≥ 1 - q * t / n` (stated as `Pr[E ∧ ¬E'] ≤ (q * t / n) * Pr[E]`). -/
theorem certificate_separation_prob {r t q : ℕ} (hrt : r ≤ t) (htn : t ≤ n) (hn : 1 ≤ n)
    (X : Finset (BitString n)) :
    (∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
      (#((T.powersetCard r).filter fun R =>
        HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ)) ≤
      ((q : ℝ) * (t : ℝ) / (n : ℝ)) *
      (∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
        (#((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ)) := by
  classical
  -- For each x ∈ X, swap sums over T and R.
  suffices hpt : ∀ x ∈ X,
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
        (#((T.powersetCard r).filter fun R =>
          HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ)) ≤
      ((q : ℝ) * (t : ℝ) / (n : ℝ)) *
        (∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
          (#((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ)) by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  intro x _
  have hswap1 : ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
      #((T.powersetCard r).filter fun R =>
        HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x) =
      ∑ R ∈ (univ.powersetCard r).filter (fun R => HasBlockCertificate X R q x),
        #((univ.powersetCard t).filter fun T => R ⊆ T ∧
          ¬HasDisjointBlockCertificate X T R q x) := by
    have hlhs : ∀ T ∈ (univ : Finset (Fin n)).powersetCard t,
        #((T.powersetCard r).filter fun R =>
          HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x) =
        ∑ R ∈ (univ.powersetCard r).filter (fun R => HasBlockCertificate X R q x),
          if R ⊆ T ∧ ¬HasDisjointBlockCertificate X T R q x then 1 else 0 := by
      intro T _
      rw [← Finset.card_filter]
      congr 1
      ext R
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.card_filter]
  have hswap2 : ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
      #((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) =
      ∑ R ∈ (univ.powersetCard r).filter (fun R => HasBlockCertificate X R q x),
        (n - r).choose (t - r) := by
    have hlhs : ∀ T ∈ (univ : Finset (Fin n)).powersetCard t,
        #((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) =
        ∑ R ∈ (univ.powersetCard r).filter (fun R => HasBlockCertificate X R q x),
          if R ⊆ T then 1 else 0 := by
      intro T _
      rw [← Finset.card_filter]
      congr 1
      ext R
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [← Finset.card_filter]
    have hRc : #R = r := (mem_powersetCard.mp (mem_filter.mp hR).1).2
    have hbij : #((univ.powersetCard t).filter (R ⊆ ·)) = #(Rᶜ.powersetCard (t - r)) := by
      refine Finset.card_bij (fun T _ => T \ R) ?_ ?_ ?_
      · intro T hT
        simp only [mem_filter, mem_powersetCard] at hT ⊢
        refine ⟨fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2, ?_⟩
        rw [card_sdiff_of_subset hT.2, hT.1.2, hRc]
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [← sdiff_union_of_subset (mem_filter.mp hT₁).2,
          ← sdiff_union_of_subset (mem_filter.mp hT₂).2, heq]
      · intro V hV
        rw [mem_powersetCard] at hV
        have hdisj : Disjoint R V := Finset.disjoint_left.mpr fun j hjR hjV =>
          (mem_compl.mp (hV.1 hjV)) hjR
        refine ⟨R ∪ V, ?_, union_sdiff_cancel_left hdisj⟩
        rw [mem_filter, mem_powersetCard]
        refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
        rw [card_union_of_disjoint hdisj, hRc, hV.2]; omega
    rw [hbij, card_powersetCard, card_compl, Fintype.card_fin, hRc]
  have h1r : (∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
      (#((T.powersetCard r).filter fun R =>
        HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ)) =
      ∑ R ∈ (univ.powersetCard r).filter (fun R => HasBlockCertificate X R q x),
        (#((univ.powersetCard t).filter fun T =>
          R ⊆ T ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ) := by exact_mod_cast hswap1
  have h2r : (∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
      (#((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ)) =
      ∑ R ∈ (univ.powersetCard r).filter (fun R => HasBlockCertificate X R q x),
        ((n - r).choose (t - r) : ℝ) := by exact_mod_cast hswap2
  rw [h1r, h2r, Finset.mul_sum]
  refine Finset.sum_le_sum fun R hR => ?_
  have hRc : #R = r := (mem_powersetCard.mp (mem_filter.mp hR).1).2
  have hRE : HasBlockCertificate X R q x := (mem_filter.mp hR).2
  exact certificate_separation_pointwise hrt htn hn X hRc hRE

end CertificateSeparation

section BlockUnpredictability

variable {n : ℕ}

/-- Key bridge: if `HasDisjointBlockCertificate X T R q x` holds with `R ⊆ T` and `e : Fin t ≃ T`,
then the transported fiber `X_T ⊆ BitString t` does not shatter `R.preimage e`. -/
private theorem not_shatters_fiber_of_hasDisjointBlockCertificate {t : ℕ}
    {X : Finset (BitString n)} {T R : Finset (Fin n)} {q : ℕ} {x : BitString n}
    (hRT : R ⊆ T) (e : Fin t ≃ ↥T) (hE' : HasDisjointBlockCertificate X T R q x) :
    ¬BitStringShatters ((fiberOn X T x).image fun f (j : Fin t) => f (e j))
      (univ.filter fun j : Fin t => (e j).1 ∈ R) := by
  classical
  rcases hE' with ⟨Q, _, hQdisjT, hcert⟩
  rcases isBlockCertificate_iff.mp hcert with ⟨_, b, hb⟩
  set X_T : Finset (BitString t) := (fiberOn X T x).image fun f (j : Fin t) => f (e j)
  set R' : Finset (Fin t) := univ.filter fun j : Fin t => (e j).1 ∈ R
  rw [bitStringShatters_iff_surj]
  push Not
  let b' : ↥R' → Bool := fun j => b ⟨(e j.1).1, (mem_filter.mp j.2).2⟩
  refine ⟨b', fun z hz heq => ?_⟩
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hz
  obtain ⟨y, hyX, hyTc, rfl⟩ := mem_fiberOn_iff.mp hf
  have hQeq : Q.restrict y = Q.restrict x := by
    funext ⟨i, hiQ⟩
    have hiTc : i ∈ Tᶜ := mem_compl.mpr (Finset.disjoint_left.mp hQdisjT hiQ)
    exact congrFun hyTc ⟨i, hiTc⟩
  have hRne := hb y hyX hQeq
  apply hRne
  funext ⟨i, hiR⟩
  have hiT : i ∈ T := hRT hiR
  let j : Fin t := e.symm ⟨i, hiT⟩
  have hjR' : j ∈ R' := by
    simp only [R', mem_filter, mem_univ, true_and, j, Equiv.apply_symm_apply]
    exact hiR
  have hval := congrFun heq ⟨j, hjR'⟩
  simp only [Finset.restrict, b', j, Equiv.apply_symm_apply] at hval
  exact hval

/-- Two-stage double counting for `(T, R)` with `T ∈ ([n] choose t)` and `R ∈ (T choose r)`. -/
private theorem sum_powersetCard_pair_eq {r t : ℕ} (hrt : r ≤ t)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard t, #((T.powersetCard r).filter P)) =
      #((univ.powersetCard r).filter P) * (n - r).choose (t - r) := by
  classical
  have hlhs : ∀ T ∈ (univ : Finset (Fin n)).powersetCard t,
      #((T.powersetCard r).filter P) =
      ∑ R ∈ (univ.powersetCard r).filter P, if R ⊆ T then 1 else 0 := by
    intro T _
    rw [← Finset.card_filter]
    congr 1
    ext R
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
  have hinner : ∀ R ∈ (univ.powersetCard r).filter P,
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard t, if R ⊆ T then 1 else 0) =
        (n - r).choose (t - r) := by
    intro R hR
    rw [← Finset.card_filter]
    have hRc : #R = r := (mem_powersetCard.mp (mem_filter.mp hR).1).2
    have hbij : #((univ.powersetCard t).filter (R ⊆ ·)) = #(Rᶜ.powersetCard (t - r)) := by
      refine Finset.card_bij (fun T _ => T \ R) ?_ ?_ ?_
      · intro T hT
        simp only [mem_filter, mem_powersetCard] at hT ⊢
        refine ⟨fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2, ?_⟩
        rw [card_sdiff_of_subset hT.2, hT.1.2, hRc]
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [← sdiff_union_of_subset (mem_filter.mp hT₁).2,
          ← sdiff_union_of_subset (mem_filter.mp hT₂).2, heq]
      · intro V hV
        rw [mem_powersetCard] at hV
        have hdisj : Disjoint R V := Finset.disjoint_left.mpr fun j hjR hjV =>
          (mem_compl.mp (hV.1 hjV)) hjR
        refine ⟨R ∪ V, ?_, union_sdiff_cancel_left hdisj⟩
        rw [mem_filter, mem_powersetCard]
        refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
        rw [card_union_of_disjoint hdisj, hRc, hV.2]; omega
    rw [hbij, card_powersetCard, card_compl, Fintype.card_fin, hRc]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- **Lemma (`thm:unpred`, `depth-4.tex:242-250, 561-601`, Block Unpredictability)**:
let `X ⊆ {0, 1}^n` have density `|X| / 2^n ≥ 2^(-k)` with `k = 0 ∨ 1 ≤ k`. Then for any
`1 ≤ r ≤ n` and `q ≥ 1`,
`Pr_{(x, R) ~ X × ([n] choose r)}[x contains a size-q certificate for R wrt X] ≤
  14 * (k q r / n)^(1/6)`. -/
theorem block_unpredictability {r q : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hq : 1 ≤ q)
    (X : Finset (BitString n)) (hX : X.Nonempty) {k : ℝ} (hk : k = 0 ∨ 1 ≤ k)
    (hden : (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n) :
    (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) | HasBlockCertificate X p.2 q p.1} : ℝ) /
      ((#X : ℝ) * (n.choose r : ℝ)) ≤
      14 * (k * (q : ℝ) * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le hr hrn
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hX_pos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast hX.card_pos
  have hnr_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  -- Case k = 0: X = univ, so no block R has any certificate.
  rcases hk with rfl | hk1
  · have hXuniv : X = univ := by
      have hcard : #X = 2 ^ n := by
        have h1 : (2 : ℝ) ^ n ≤ (#X : ℝ) := by
          simpa using (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hden
        have h2 : #X ≤ 2 ^ n := by
          simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using card_le_univ X
        exact le_antisymm h2 (by exact_mod_cast h1)
      exact Finset.eq_univ_of_card X
        (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard)
    have hemp : (X ×ˢ ((univ : Finset (Fin n)).powersetCard r)).filter
        (fun p => HasBlockCertificate X p.2 q p.1) = ∅ := by
      refine filter_eq_empty_iff.mpr fun ⟨x, R⟩ _ h => ?_
      rcases hasBlockCertificate_iff.mp h with ⟨Q, _, hcert⟩
      rcases isBlockCertificate_iff.mp hcert with ⟨hdisj, b, hb⟩
      let y : BitString n := fun i =>
        if hiR : i ∈ R then b ⟨i, hiR⟩ else x i
      have hyX : y ∈ X := hXuniv ▸ mem_univ y
      have hQeq : Q.restrict y = Q.restrict x := by
        funext ⟨i, hiQ⟩
        have hiR : i ∉ R := Finset.disjoint_left.mp hdisj hiQ
        simp [Finset.restrict, y, hiR]
      have hReq : R.restrict y = b := by
        funext ⟨i, hiR⟩
        simp [Finset.restrict, y, hiR]
      exact hb y hyX hQeq hReq
    simp [hemp]
  -- Now 1 ≤ k. If k * q * r / n ≥ 1 / 1000, the RHS ≥ 14 * (1/1000)^(1/6) > 4 ≥ 1 ≥ LHS.
  have hprob_le_one :
      (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
        HasBlockCertificate X p.2 q p.1} : ℝ) / ((#X : ℝ) * (n.choose r : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 := card_filter_le (X ×ˢ ((univ : Finset (Fin n)).powersetCard r))
      (fun p => HasBlockCertificate X p.2 q p.1)
    rw [card_product, card_powersetCard, card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  set α : ℝ := k * (q : ℝ) * (r : ℝ) / (n : ℝ)
  have hα_pos : 0 < α := by positivity
  by_cases hbig : (1 : ℝ) / 1000 ≤ α
  · have h6 : (1 : ℝ) / 14 ≤ α ^ ((1 : ℝ) / 6) := by
      have h1 : ((1 : ℝ) / 1000) ^ ((1 : ℝ) / 6) ≤ α ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow (by norm_num) hbig (by norm_num)
      have h2 : (1 : ℝ) / 14 ≤ ((1 : ℝ) / 1000) ^ ((1 : ℝ) / 6) := by
        rw [show (1 : ℝ) / 14 = (((1 : ℝ) / 14) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
      linarith
    linarith
  push Not at hbig
  -- Choose t = ⌊(k * r)^(1/6) * (n / q)^(5/6)⌋₊ and verify r ≤ t ≤ n.
  set t₀ : ℝ := (k * (r : ℝ)) ^ ((1 : ℝ) / 6) * ((n : ℝ) / (q : ℝ)) ^ ((5 : ℝ) / 6)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_div_r : t₀ / (r : ℝ) = k * (α⁻¹) ^ ((5 : ℝ) / 6) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp ?_
    have h1 : ((k * (r : ℝ)) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = k * (r : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : (((n : ℝ) / (q : ℝ)) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = ((n : ℝ) / (q : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : ((α⁻¹) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = (α⁻¹) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    simp only [t₀, div_pow, mul_pow, h1, h2, h3, α]
    field_simp [hn_real.ne', hq_real.ne', hr_real.ne', (by linarith : k ≠ 0)]
  have h2r_le_t₀ : 2 * (r : ℝ) ≤ t₀ := by
    have hinv : (1000 : ℝ) ≤ α⁻¹ := (le_inv_comm₀ (by norm_num) hα_pos).mpr (by linarith)
    have hpow : (2 : ℝ) ≤ (α⁻¹) ^ ((5 : ℝ) / 6) := by
      have h1 : (1000 : ℝ) ^ ((5 : ℝ) / 6) ≤ (α⁻¹) ^ ((5 : ℝ) / 6) :=
        Real.rpow_le_rpow (by norm_num) hinv (by norm_num)
      have h2 : (2 : ℝ) ≤ (1000 : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [show (2 : ℝ) = (2 ^ (6 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
        rw [show (1000 : ℝ) ^ ((5 : ℝ) / 6) = (1000 ^ (5 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hge : 2 ≤ t₀ / (r : ℝ) := by
      rw [ht₀_div_r]
      nlinarith
    exact (le_div_iff₀ hr_real).mp hge
  have ht₀_ratio : t₀ / (n : ℝ) = α ^ ((1 : ℝ) / 6) / (q : ℝ) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp ?_
    have h1 : ((k * (r : ℝ)) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = k * (r : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : (((n : ℝ) / (q : ℝ)) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = ((n : ℝ) / (q : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h3 : (α ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]; norm_num
    simp only [t₀, div_pow, mul_pow, h1, h2, h3, α]
    field_simp [hn_real.ne', hq_real.ne']
  have ht₀_lt_n : t₀ < (n : ℝ) := by
    have hαlt1 : α ^ ((1 : ℝ) / 6) < 1 := Real.rpow_lt_one hα_pos.le (by linarith) (by norm_num)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hdivlt : α ^ ((1 : ℝ) / 6) / (q : ℝ) < 1 :=
      (div_lt_one hq_real).mpr (lt_of_lt_of_le hαlt1 hq1)
    exact (div_lt_one hn_real).mp (ht₀_ratio.symm ▸ hdivlt)
  set t : ℕ := ⌊t₀⌋₊
  have ht_le_t₀ : (t : ℝ) ≤ t₀ := Nat.floor_le ht₀_pos.le
  have ht₀_le_2t : t₀ ≤ 2 * (t : ℝ) := by
    have h1 : t₀ < (t : ℝ) + 1 := Nat.lt_floor_add_one t₀
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h2 : (1 : ℝ) ≤ (t : ℝ) := by
      have : (2 : ℝ) ≤ t₀ := by linarith
      have : 2 ≤ t := Nat.le_floor this
      exact_mod_cast (show 1 ≤ t by omega)
    linarith
  have hrt : r ≤ t := Nat.le_floor (by linarith)
  have htn : t ≤ n := by
    have : (t : ℝ) ≤ (n : ℝ) := ht_le_t₀.trans ht₀_lt_n.le
    exact_mod_cast this
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 1 ≤ t := hr.trans hrt
    exact_mod_cast this
  -- Choose δ = (k * r / t)^(1/5), verify 0 < δ < 1, so k / δ ≥ 1.
  set δ : ℝ := (k * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 5)
  have hδ_pos : 0 < δ := by positivity
  have hkr_div_t₀ : k * (r : ℝ) / t₀ = α ^ ((5 : ℝ) / 6) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp ?_
    have h1 : ((k * (r : ℝ)) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = k * (r : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : (((n : ℝ) / (q : ℝ)) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = ((n : ℝ) / (q : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h3 : (α ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = α ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]; norm_num
    simp only [t₀, div_pow, mul_pow, h1, h2, h3, α]
    field_simp [hn_real.ne', hq_real.ne', hr_real.ne', (by linarith : k ≠ 0)]
  have hkr_t_le : k * (r : ℝ) / (t : ℝ) ≤ 2 * α ^ ((5 : ℝ) / 6) := by
    calc k * (r : ℝ) / (t : ℝ)
        ≤ k * (r : ℝ) / (t₀ / 2) := by
          gcongr
          linarith
      _ = 2 * (k * (r : ℝ) / t₀) := by ring
      _ = 2 * α ^ ((5 : ℝ) / 6) := by rw [hkr_div_t₀]
  have hδ_lt_one : δ < 1 := by
    have hlt : k * (r : ℝ) / (t : ℝ) < 1 := by
      have hα56 : α ^ ((5 : ℝ) / 6) < 1 / 2 := by
        have h1 : α ^ ((5 : ℝ) / 6) < ((1 : ℝ) / 1000) ^ ((5 : ℝ) / 6) :=
          Real.rpow_lt_rpow hα_pos.le hbig (by norm_num)
        have h2 : ((1 : ℝ) / 1000 : ℝ) ^ ((5 : ℝ) / 6) < 1 / 2 := by
          rw [show (1 : ℝ) / 2 = (((1 : ℝ) / 2) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
          rw [show ((1 : ℝ) / 1000) ^ ((5 : ℝ) / 6) =
            (((1 : ℝ) / 1000) ^ (5 : ℕ)) ^ ((1 : ℝ) / 6) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
          exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
        linarith
      linarith
    exact Real.rpow_lt_one (by positivity) hlt (by norm_num)
  have hkδ_ge : 1 ≤ k / δ := by
    rw [le_div_iff₀ hδ_pos]; linarith
  -- Entropy lower bound on X.
  have hlogX : (n : ℝ) - k ≤ Real.logb 2 #X := by
    have hmul : (2 : ℝ) ^ ((n : ℝ) - k) ≤ (#X : ℝ) := by
      have h1 : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ n ≤ (#X : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hden
      have h2 : (2 : ℝ) ^ ((n : ℝ) - k) = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ n := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_comm]
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hmul
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  -- Bound the joint count of E' over (x, T, R).
  have hE'_bound :
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard t, ∑ x ∈ X,
        (#((T.powersetCard r).filter fun R => HasDisjointBlockCertificate X T R q x) : ℝ)) ≤
      (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) *
        (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by
    have htr_pos : (0 : ℝ) < (t.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrt
    have hperT : ∀ T ∈ (univ : Finset (Fin n)).powersetCard t,
        (∑ x ∈ X, (#((T.powersetCard r).filter fun R =>
          HasDisjointBlockCertificate X T R q x) : ℝ)) ≤
        (#X : ℝ) * (t.choose r : ℝ) *
          (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by
      intro T hT
      have hTc : #T = t := (mem_powersetCard.mp hT).2
      let L (x : BitString n) : Prop :=
        (t : ℝ) - k / δ ≤ entropy (condLawOn (uniformOfFinset X hX) T x)
      have hLprob := conditional_entropy_high_prob_finset X hX T hTc hlogX hδ_pos
      have hbadL : (#{x ∈ X | ¬L x} : ℝ) ≤ δ * (#X : ℝ) := by
        have hadd : (#{x ∈ X | L x} : ℝ) + (#{x ∈ X | ¬L x} : ℝ) = (#X : ℝ) := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := X) (p := L)
        have hgood := (le_div_iff₀ hX_pos).mp hLprob
        linarith
      -- For every x ∈ X satisfying L x, apply `random_subset_not_shattered_le` to fiberOn X T x.
      have eT : Fin t ≃ ↥T := (Fintype.equivFinOfCardEq (by simp [hTc])).symm
      have hgood_x : ∀ x ∈ X, L x →
          (#((T.powersetCard r).filter fun R => HasDisjointBlockCertificate X T R q x) : ℝ) ≤
          (t.choose r : ℝ) * (10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by
        intro x hxX hLx
        let X_T : Finset (BitString t) := (fiberOn X T x).image fun f (j : Fin t) => f (eT j)
        have hXT_card : #X_T = #(fiberOn X T x) := by
          refine Finset.card_image_of_injective _ fun f₁ f₂ h => funext fun u => ?_
          have := congrFun h (eT.symm u)
          simpa using this
        have hXT_den : (2 : ℝ) ^ (-(k / δ)) ≤ (#X_T : ℝ) / (2 : ℝ) ^ t := by
          have hent_le := entropy_condLawOn_le_logb_card_fiberOn hX T hxX
          have hlog_ge : (t : ℝ) - k / δ ≤ Real.logb 2 (#X_T : ℝ) := by
            rw [hXT_card]; exact hLx.trans hent_le
          have hXT_pos : (0 : ℝ) < (#X_T : ℝ) := by
            rw [hXT_card]
            have hne : (fiberOn X T x).Nonempty :=
              ⟨T.restrict x, mem_fiberOn_iff.mpr ⟨x, hxX, rfl, rfl⟩⟩
            exact_mod_cast hne.card_pos
          have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_ge
          rw [Real.rpow_logb (by norm_num) (by norm_num) hXT_pos, sub_eq_add_neg,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at hrpow
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hshat := random_subset_not_shattered_le hr hrt X_T (Or.inr hkδ_ge) hXT_den
        -- Inject `(T.powersetCard r).filter (HasDisjointBlockCertificate X T · q x)` into
        -- `(univ.powersetCard r).filter (¬BitStringShatters X_T ·)` via `eT`.
        have hinj_card : #((T.powersetCard r).filter fun R =>
            HasDisjointBlockCertificate X T R q x) ≤
            #((univ.powersetCard r).filter fun R' : Finset (Fin t) =>
              ¬BitStringShatters X_T R') := by
          refine Finset.card_le_card_of_injOn
            (fun R => univ.filter fun j : Fin t => (eT j).1 ∈ R) ?_ ?_
          · intro R hR
            simp only [mem_coe, mem_filter, mem_powersetCard] at hR ⊢
            refine ⟨⟨subset_univ _, ?_⟩,
              not_shatters_fiber_of_hasDisjointBlockCertificate hR.1.1 eT hR.2⟩
            have hbij : #(univ.filter fun j : Fin t => (eT j).1 ∈ R) = #R := by
              refine Finset.card_bij (fun j _ => (eT j).1) ?_ ?_ ?_
              · intro j hj; exact (mem_filter.mp hj).2
              · intro j₁ _ j₂ _ h; exact eT.injective (Subtype.ext h)
              · intro i hi
                refine ⟨eT.symm ⟨i, hR.1.1 hi⟩, ?_, by simp⟩
                simp [hi]
            rw [hbij, hR.1.2]
          · intro R₁ hR₁ R₂ hR₂ heq
            dsimp only at heq
            simp only [mem_coe, mem_filter, mem_powersetCard] at hR₁ hR₂
            ext i
            by_cases hiT : i ∈ T
            · have hmem : eT.symm ⟨i, hiT⟩ ∈ (univ.filter fun j : Fin t => (eT j).1 ∈ R₁) ↔
                  eT.symm ⟨i, hiT⟩ ∈ (univ.filter fun j : Fin t => (eT j).1 ∈ R₂) := by
                rw [heq]
              simpa using hmem
            · exact ⟨fun h => (hiT (hR₁.1.1 h)).elim, fun h => (hiT (hR₂.1.1 h)).elim⟩
        have h1 : (#((T.powersetCard r).filter fun R =>
            HasDisjointBlockCertificate X T R q x) : ℝ) ≤
            (#((univ.powersetCard r).filter fun R' : Finset (Fin t) =>
              ¬BitStringShatters X_T R') : ℝ) := by exact_mod_cast hinj_card
        have h2 := (div_le_iff₀ htr_pos).mp hshat
        linarith
      -- Sum over x ∈ X splitting into L x and ¬L x.
      calc ∑ x ∈ X, (#((T.powersetCard r).filter fun R =>
            HasDisjointBlockCertificate X T R q x) : ℝ)
          ≤ ∑ x ∈ X, ((if ¬L x then (t.choose r : ℝ) else 0) +
              (t.choose r : ℝ) * (10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            by_cases hLx : L x
            · simp only [hLx, not_true_eq_false, ↓reduceIte, zero_add]
              exact hgood_x x hx hLx
            · simp only [hLx, not_false_eq_true, ↓reduceIte]
              have hle : (#((T.powersetCard r).filter fun R =>
                  HasDisjointBlockCertificate X T R q x) : ℝ) ≤ (t.choose r : ℝ) := by
                have h1 := card_filter_le (T.powersetCard r)
                  (fun R => HasDisjointBlockCertificate X T R q x)
                rw [card_powersetCard, hTc] at h1
                exact_mod_cast h1
              have hnn : 0 ≤ (t.choose r : ℝ) *
                  (10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by positivity
              linarith
        _ = (#{x ∈ X | ¬L x} : ℝ) * (t.choose r : ℝ) +
            (#X : ℝ) * ((t.choose r : ℝ) *
              (10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (δ * (#X : ℝ)) * (t.choose r : ℝ) +
            (#X : ℝ) * ((t.choose r : ℝ) *
              (10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) := by
            nlinarith
        _ = (#X : ℝ) * (t.choose r : ℝ) *
            (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by ring
    calc ∑ T ∈ (univ : Finset (Fin n)).powersetCard t, ∑ x ∈ X,
          (#((T.powersetCard r).filter fun R => HasDisjointBlockCertificate X T R q x) : ℝ)
        ≤ ∑ _T ∈ (univ : Finset (Fin n)).powersetCard t,
            (#X : ℝ) * (t.choose r : ℝ) *
              (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) :=
          Finset.sum_le_sum hperT
      _ = (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) *
            (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by
          rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- Combine E = (E ∧ E') ∪ (E ∧ ¬E') over (x, T, R).
  have htotal_E :
      (∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
        (#((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ)) =
      (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
        HasBlockCertificate X p.2 q p.1} : ℝ) * ((n - r).choose (t - r) : ℝ) := by
    have hnat : (∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
        #((T.powersetCard r).filter fun R => HasBlockCertificate X R q x)) =
        #{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
          HasBlockCertificate X p.2 q p.1} * (n - r).choose (t - r) := by
      have h1 : ∀ x ∈ X,
          (∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
            #((T.powersetCard r).filter fun R => HasBlockCertificate X R q x)) =
          #((univ.powersetCard r).filter fun R => HasBlockCertificate X R q x) *
            (n - r).choose (t - r) := fun x _ =>
        sum_powersetCard_pair_eq hrt (fun R => HasBlockCertificate X R q x)
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      congr 1
      simp only [Finset.card_filter, Finset.sum_product]
    exact_mod_cast hnat
  have hsplit_E :
      (∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
        (#((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ)) ≤
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard t, ∑ x ∈ X,
        (#((T.powersetCard r).filter fun R => HasDisjointBlockCertificate X T R q x) : ℝ)) +
      (∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
        (#((T.powersetCard r).filter fun R =>
          HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ)) := by
    rw [Finset.sum_comm (s := (univ : Finset (Fin n)).powersetCard t) (t := X),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T _ => ?_
    have hnat : #((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) ≤
        #((T.powersetCard r).filter fun R => HasDisjointBlockCertificate X T R q x) +
        #((T.powersetCard r).filter fun R =>
          HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x) := by
      calc #((T.powersetCard r).filter fun R => HasBlockCertificate X R q x)
          ≤ #(((T.powersetCard r).filter fun R => HasDisjointBlockCertificate X T R q x) ∪
              ((T.powersetCard r).filter fun R =>
                HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x)) := by
            refine card_le_card fun R hR => ?_
            simp only [mem_filter, mem_union] at hR ⊢
            by_cases hE' : HasDisjointBlockCertificate X T R q x
            · exact Or.inl ⟨hR.1, hE'⟩
            · exact Or.inr ⟨hR.1, hR.2, hE'⟩
        _ ≤ _ := card_union_le _ _
    exact_mod_cast hnat
  have hsep := certificate_separation_prob (q := q) hrt htn hn_pos X
  have hchoose_mul : (n.choose r : ℝ) * ((n - r).choose (t - r) : ℝ) =
      (n.choose t : ℝ) * (t.choose r : ℝ) := by
    have h1 := Nat.choose_mul (n := n) (k := t) (s := r) hrt
    exact_mod_cast h1.symm
  have hE_le_denom :
      (∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
        (#((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ)) ≤
      (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) := by
    rw [htotal_E]
    have h1 : (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
        HasBlockCertificate X p.2 q p.1} : ℝ) ≤ (#X : ℝ) * (n.choose r : ℝ) := by
      have := (div_le_one (by positivity : (0 : ℝ) < (#X : ℝ) * (n.choose r : ℝ))).mp hprob_le_one
      exact this
    calc (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
          HasBlockCertificate X p.2 q p.1} : ℝ) * ((n - r).choose (t - r) : ℝ)
        ≤ ((#X : ℝ) * (n.choose r : ℝ)) * ((n - r).choose (t - r) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (#X : ℝ) * ((n.choose r : ℝ) * ((n - r).choose (t - r) : ℝ)) := by ring
      _ = (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) := by rw [hchoose_mul]; ring
  have hdenom_pos : (0 : ℝ) < (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) := by
    have h1 : (0 : ℝ) < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htn
    have h2 : (0 : ℝ) < (t.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrt
    positivity
  have hprob_sum :
      (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
        HasBlockCertificate X p.2 q p.1} : ℝ) / ((#X : ℝ) * (n.choose r : ℝ)) ≤
      (q : ℝ) * (t : ℝ) / (n : ℝ) +
      (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) := by
    have hcomb :
        (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
          HasBlockCertificate X p.2 q p.1} : ℝ) * ((n - r).choose (t - r) : ℝ) ≤
        (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) *
          ((q : ℝ) * (t : ℝ) / (n : ℝ) +
            (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) := by
      have hsep2 : (∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
          (#((T.powersetCard r).filter fun R =>
            HasBlockCertificate X R q x ∧ ¬HasDisjointBlockCertificate X T R q x) : ℝ)) ≤
          ((q : ℝ) * (t : ℝ) / (n : ℝ)) * ((n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ)) :=
        hsep.trans (mul_le_mul_of_nonneg_left hE_le_denom (by positivity))
      calc (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
              HasBlockCertificate X p.2 q p.1} : ℝ) * ((n - r).choose (t - r) : ℝ)
          = ∑ x ∈ X, ∑ T ∈ (univ : Finset (Fin n)).powersetCard t,
              (#((T.powersetCard r).filter fun R => HasBlockCertificate X R q x) : ℝ) :=
            htotal_E.symm
        _ ≤ (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) *
              (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4)) +
            ((q : ℝ) * (t : ℝ) / (n : ℝ)) * ((n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ)) :=
            hsplit_E.trans (add_le_add hE'_bound hsep2)
        _ = (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) *
              ((q : ℝ) * (t : ℝ) / (n : ℝ) +
                (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) := by ring
    have hnr_tr_pos : (0 : ℝ) < ((n - r).choose (t - r) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t - r ≤ n - r)
    rw [div_le_iff₀ (by positivity)]
    have heq : (#X : ℝ) * (n.choose r : ℝ) * ((n - r).choose (t - r) : ℝ) =
        (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) := by
      rw [mul_assoc, hchoose_mul]; ring
    have hcomb2 : (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
        HasBlockCertificate X p.2 q p.1} : ℝ) * ((n - r).choose (t - r) : ℝ) ≤
        ((q : ℝ) * (t : ℝ) / (n : ℝ) +
          (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) *
        ((#X : ℝ) * (n.choose r : ℝ)) * ((n - r).choose (t - r) : ℝ) := by
      calc (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
              HasBlockCertificate X p.2 q p.1} : ℝ) * ((n - r).choose (t - r) : ℝ)
          ≤ (n.choose t : ℝ) * (#X : ℝ) * (t.choose r : ℝ) *
              ((q : ℝ) * (t : ℝ) / (n : ℝ) +
                (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) := hcomb
        _ = ((#X : ℝ) * (n.choose r : ℝ) * ((n - r).choose (t - r) : ℝ)) *
              ((q : ℝ) * (t : ℝ) / (n : ℝ) +
                (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) := by rw [heq]
        _ = ((q : ℝ) * (t : ℝ) / (n : ℝ) +
              (δ + 10 * ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4))) *
            ((#X : ℝ) * (n.choose r : ℝ)) * ((n - r).choose (t - r) : ℝ) := by ring
    exact le_of_mul_le_mul_right hcomb2 hnr_tr_pos
  -- Simplify δ + 10 * (k * r / (δ * t))^(1/4) = 11 * δ and bound both terms by α^(1/6).
  have hδ_simpl : ((k / δ) * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 4) = δ := by
    have hrew : (k / δ) * (r : ℝ) / (t : ℝ) = (k * (r : ℝ) / (t : ℝ)) * δ⁻¹ := by
      field_simp [hδ_pos.ne', ht_pos.ne']
    have hpow : k * (r : ℝ) / (t : ℝ) = δ ^ (5 : ℕ) := by
      simp only [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrew, hpow]
    have h4 : δ ^ (5 : ℕ) * δ⁻¹ = δ ^ (4 : ℕ) := by
      rw [pow_succ, mul_inv_cancel_right₀ hδ_pos.ne']
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
    norm_num
  have hterm1 : (q : ℝ) * (t : ℝ) / (n : ℝ) ≤ α ^ ((1 : ℝ) / 6) := by
    calc (q : ℝ) * (t : ℝ) / (n : ℝ)
        ≤ (q : ℝ) * t₀ / (n : ℝ) := by gcongr
      _ = α ^ ((1 : ℝ) / 6) := by
          rw [mul_div_assoc, ht₀_ratio, mul_div_cancel₀ _ hq_real.ne']
  have hterm2 : 11 * δ ≤ 13 * α ^ ((1 : ℝ) / 6) := by
    have hδ_le : δ ≤ (2 : ℝ) ^ ((1 : ℝ) / 5) * α ^ ((1 : ℝ) / 6) := by
      calc δ = (k * (r : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / 5) := rfl
        _ ≤ (2 * α ^ ((5 : ℝ) / 6)) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow (by positivity) hkr_t_le (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 5) * (α ^ ((5 : ℝ) / 6)) ^ ((1 : ℝ) / 5) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 5) * α ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_mul hα_pos.le]; norm_num
    have h2fifth : (2 : ℝ) ^ ((1 : ℝ) / 5) ≤ 13 / 11 := by
      rw [show (13 : ℝ) / 11 = (((13 : ℝ) / 11) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hα6_nn : 0 ≤ α ^ ((1 : ℝ) / 6) := by positivity
    calc 11 * δ
        ≤ 11 * ((2 : ℝ) ^ ((1 : ℝ) / 5) * α ^ ((1 : ℝ) / 6)) := by linarith
      _ = (11 * (2 : ℝ) ^ ((1 : ℝ) / 5)) * α ^ ((1 : ℝ) / 6) := by ring
      _ ≤ 13 * α ^ ((1 : ℝ) / 6) := by
          refine mul_le_mul_of_nonneg_right ?_ hα6_nn
          linarith
  rw [hδ_simpl] at hprob_sum
  linarith

/-- Integer-`k` specialization of **Lemma (`thm:unpred`, `depth-4.tex:242-250`)**: holds for all
`k : ℕ` without any side condition on `k`. -/
theorem block_unpredictability_nat {r q : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hq : 1 ≤ q)
    (X : Finset (BitString n)) (hX : X.Nonempty) (k : ℕ)
    (hden : (2 : ℝ) ^ (-(k : ℝ)) ≤ (#X : ℝ) / (2 : ℝ) ^ n) :
    (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) | HasBlockCertificate X p.2 q p.1} : ℝ) /
      ((#X : ℝ) * (n.choose r : ℝ)) ≤
      14 * ((k : ℝ) * (q : ℝ) * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6) := by
  refine block_unpredictability hr hrn hq X hX ?_ hden
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · left; simp
  · right; exact_mod_cast hk

/-- Counterexample witness (`## Formalization Notes`): if `k` in `thm:unpred`
(`depth-4.tex:242-250`) is allowed to take arbitrary positive real values `k ∈ (0, 1)`, then
taking `X = {0, 1}^n \ {0^n}`, `r = n - 1`, `q = 1`, and `k = -log₂(1 - 2^(-n))` yields
certificate probability `≥ 1 / 3` while `(k * q * r / n)^(1/6) → 0` as `n → ∞`, violating
`O(k q r / n)^(1/6)` for every constant `C`. -/
theorem block_unpredictability_counterexample_small_k (C : ℝ) :
    ∃ (n r q : ℕ) (X : Finset (BitString n)) (_ : X.Nonempty) (k : ℝ),
      1 ≤ r ∧ r ≤ n ∧ 1 ≤ q ∧ 0 < k ∧ k < 1 ∧
      (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n ∧
      C * (k * (q : ℝ) * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6) <
        (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard r) |
          HasBlockCertificate X p.2 q p.1} : ℝ) / ((#X : ℝ) * (n.choose r : ℝ)) := by
  classical
  let M : ℕ := max 3 (Nat.ceil ((3 * max C 1) ^ 6 * 4))
  let n : ℕ := M + 2
  let zeroStr : BitString n := fun _ => false
  let X : Finset (BitString n) := univ.erase zeroStr
  have hXcard_nat : #X = 2 ^ n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2n_ge : 8 ≤ 2 ^ n := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact this
  have hXne : X.Nonempty := card_pos.mp (by omega)
  have hfrac_pos : 0 < (1 : ℝ) - (2 : ℝ) ^ (-(n : ℝ)) := by
    have h1 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have : (8 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2n_ge
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  let k : ℝ := -Real.logb 2 (1 - (2 : ℝ) ^ (-(n : ℝ)))
  have hXden_eq : (#X : ℝ) / (2 : ℝ) ^ n = 1 - (2 : ℝ) ^ (-(n : ℝ)) := by
    have h2 : 1 ≤ 2 ^ n := by omega
    rw [hXcard_nat, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
      div_self (by positivity), one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  have hden : (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n := by
    rw [hXden_eq]
    simp only [k, neg_neg]
    rw [Real.rpow_logb (by norm_num) (by norm_num) hfrac_pos]
  have hk_pos : 0 < k := by
    have hlt1 : 1 - (2 : ℝ) ^ (-(n : ℝ)) < 1 := by
      have : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
      linarith
    have hlog_neg : Real.logb 2 (1 - (2 : ℝ) ^ (-(n : ℝ))) < 0 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hfrac_pos, Real.rpow_zero]
      exact hlt1
    linarith
  have hk_le : k ≤ 4 * (2 : ℝ) ^ (-(n : ℝ)) := by
    have hu0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by positivity
    have hu : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        have : 2 ≤ 2 ^ n := by omega
        exact_mod_cast this
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hln : -Real.log (1 - (2 : ℝ) ^ (-(n : ℝ))) ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
      have h1 : Real.log ((1 - (2 : ℝ) ^ (-(n : ℝ)))⁻¹) ≤
          (1 - (2 : ℝ) ^ (-(n : ℝ)))⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hfrac_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - (2 : ℝ) ^ (-(n : ℝ)))⁻¹ - 1 ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hfrac_pos]
        nlinarith
      linarith
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [one_div, Real.log_inv] at h1
      linarith
    simp only [k, Real.logb, ← neg_div]
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hk_lt1 : k < 1 := by
    have hu : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have : (8 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2n_ge
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  -- For r = n - 1, q = 1: whenever x i = false, Q = {i} certifies R = univ.erase i.
  have hcert_of_false : ∀ (x : BitString n) (i : Fin n), x i = false →
      HasBlockCertificate X (univ.erase i) 1 x := by
    intro x i hxi
    refine hasBlockCertificate_iff.mpr ⟨{i}, by simp, isBlockCertificate_iff.mpr
      ⟨Finset.disjoint_singleton_left.mpr (notMem_erase i univ),
        fun _ => false, fun y hyX hQeq hReq => ?_⟩⟩
    have hyi : y i = false := by
      have := congrFun hQeq ⟨i, mem_singleton_self i⟩
      simpa [Finset.restrict, hxi] using this
    have hyz : y = zeroStr := by
      funext j
      by_cases hji : j = i
      · subst hji; exact hyi
      · have := congrFun hReq ⟨j, mem_erase.mpr ⟨hji, mem_univ j⟩⟩
        simpa [Finset.restrict, zeroStr] using this
    subst hyz
    exact (mem_erase.mp hyX).1 rfl
  -- Count pairs (x, univ.erase i) with x ∈ X and x i = false: n * (2^(n-1) - 1).
  have hcount_ge : n * (2 ^ (n - 1) - 1) ≤
      #{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard (n - 1)) |
        HasBlockCertificate X p.2 1 p.1} := by
    have hinj : #{p ∈ X ×ˢ (univ : Finset (Fin n)) | p.1 p.2 = false} ≤
        #{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard (n - 1)) |
          HasBlockCertificate X p.2 1 p.1} := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, univ.erase p.2)) ?_ ?_
      · intro p hp
        simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true,
          mem_powersetCard, subset_univ, true_and] at hp ⊢
        refine ⟨⟨hp.1, ?_⟩, hcert_of_false p.1 p.2 hp.2⟩
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
        have h2 : univ.erase p₁.2 = univ.erase p₂.2 := (Prod.mk.inj heq).2
        have hp2 : p₁.2 = p₂.2 := by
          by_contra hne
          have hmem : p₁.2 ∈ univ.erase p₂.2 := mem_erase.mpr ⟨hne, mem_univ _⟩
          rw [← h2] at hmem
          exact (mem_erase.mp hmem).1 rfl
        exact Prod.ext h1 hp2
    -- For each i : Fin n, #{x ∈ X | x i = false} = 2^(n-1) - 1.
    have hcard_false : #{p ∈ X ×ˢ (univ : Finset (Fin n)) | p.1 p.2 = false} =
        n * (2 ^ (n - 1) - 1) := by
      rw [Finset.card_filter, Finset.sum_product_right]
      have hper_i : ∀ i : Fin n, (∑ x ∈ X, if x i = false then 1 else 0) = 2 ^ (n - 1) - 1 := by
        intro i
        rw [← Finset.card_filter]
        have h1 : #{x : BitString n | x i = false} = 2 ^ (n - 1) := by
          have hbij : #{x : BitString n | x i = false} =
              Fintype.card (↥(univ.erase i) → Bool) := by
            rw [← card_univ]
            refine Finset.card_bij (fun x _ => (univ.erase i).restrict x) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
              funext j
              by_cases hji : j = i
              · subst hji; rw [hx₁, hx₂]
              · exact congrFun heq ⟨j, mem_erase.mpr ⟨hji, mem_univ j⟩⟩
            · intro f _
              refine ⟨fun j => if hj : j = i then false else f ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩,
                ?_, ?_⟩
              · simp
              · funext ⟨j, hj⟩
                have hji : j ≠ i := (mem_erase.mp hj).1
                simp [Finset.restrict, hji]
          rw [hbij, Fintype.card_pi]
          simp [card_erase_of_mem (mem_univ i), Fintype.card_fin]
        have h2 : X.filter (fun x => x i = false) =
            (univ.filter fun x : BitString n => x i = false).erase zeroStr := by
          ext x
          simp only [X, mem_filter, mem_erase, mem_univ, and_true]
          tauto
        rw [h2, card_erase_of_mem (by simp [zeroStr]), h1]
      rw [Finset.sum_congr rfl (fun i _ => hper_i i), Finset.sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    omega
  -- Show probability ≥ 1/3.
  have hprob_ge : (1 : ℝ) / 3 ≤
      (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard (n - 1)) |
        HasBlockCertificate X p.2 1 p.1} : ℝ) / ((#X : ℝ) * (n.choose (n - 1) : ℝ)) := by
    have hchoose : n.choose (n - 1) = n := by
      rw [Nat.choose_symm (by omega), Nat.choose_one_right]
    rw [hchoose]
    have hdenom_pos : (0 : ℝ) < (#X : ℝ) * (n : ℝ) := by
      have : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast hXne.card_pos
      have : (0 : ℝ) < (n : ℝ) := by positivity
      positivity
    rw [le_div_iff₀ hdenom_pos]
    have hcnt_r : (n : ℝ) * ((2 ^ (n - 1) - 1 : ℕ) : ℝ) ≤
        (#{p ∈ X ×ˢ ((univ : Finset (Fin n)).powersetCard (n - 1)) |
          HasBlockCertificate X p.2 1 p.1} : ℝ) := by exact_mod_cast hcount_ge
    have h3 : (1 : ℝ) / 3 * ((#X : ℝ) * (n : ℝ)) ≤ (n : ℝ) * ((2 ^ (n - 1) - 1 : ℕ) : ℝ) := by
      have hXle : #X ≤ 2 ^ n := by omega
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ, mul_comm]
      have hge4 : 4 ≤ 2 ^ (n - 1) := by omega
      have hnat : #X ≤ 3 * (2 ^ (n - 1) - 1) := by omega
      have hnat_r : (#X : ℝ) ≤ 3 * ((2 ^ (n - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith
    linarith
  refine ⟨n, n - 1, 1, X, hXne, k, by omega, by omega, le_rfl, hk_pos, hk_lt1, hden, ?_⟩
  -- Show C * (k * 1 * (n - 1) / n)^(1/6) < 1 / 3.
  have hk_small : k < ((3 * max C 1) ^ 6)⁻¹ := by
    have h2n_gt : (3 * max C 1) ^ 6 * 4 < (2 : ℝ) ^ n := by
      have hM_ge : (3 * max C 1) ^ 6 * 4 ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
      have hpow : (M + 2 : ℝ) < (2 : ℝ) ^ (M + 2) := by
        have hnat : M + 2 < 2 ^ (M + 2) := Nat.lt_two_pow_self
        exact_mod_cast hnat
      linarith
    have h1 : 4 * (2 : ℝ) ^ (-(n : ℝ)) < ((3 * max C 1) ^ 6)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_lt_iff₀ (by positivity)]
      have hpos : (0 : ℝ) < (3 * max C 1) ^ 6 := by positivity
      rw [inv_mul_eq_div, lt_div_iff₀ hpos] at *
      linarith
    linarith
  have harg_le : k * (1 : ℕ) * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ k := by
    rw [Nat.cast_one, mul_one, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith
  have hrpow_lt : (k * (1 : ℕ) * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6) <
      (3 * max C 1)⁻¹ := by
    have h1 : (k * (1 : ℕ) * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6) ≤
        k ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow (by positivity) harg_le (by norm_num)
    have h2 : k ^ ((1 : ℝ) / 6) < (((3 * max C 1) ^ 6)⁻¹) ^ ((1 : ℝ) / 6) :=
      Real.rpow_lt_rpow hk_pos.le hk_small (by norm_num)
    have h3 : (((3 * max C 1) ^ 6)⁻¹) ^ ((1 : ℝ) / 6) = (3 * max C 1)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (3 * max C 1) 6,
        ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlhs_lt : C * (k * (1 : ℕ) * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6) < 1 / 3 := by
    calc C * (k * (1 : ℕ) * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6)
        ≤ max C 1 * (k * (1 : ℕ) * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ < max C 1 * (3 * max C 1)⁻¹ := mul_lt_mul_of_pos_left hrpow_lt hmax_pos
      _ = 1 / 3 := by field_simp [hmax_pos.ne']
  linarith

end BlockUnpredictability

end Papers.arxiv_2304_02555
