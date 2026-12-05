module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19338.Entropies

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product-Coordinate Conditional Entropy `HFmin` and Entropy Difference `differenceprop`

This module formalizes the second half of Section 2 (`arXiv:2305.19338v1`):

* `Papers.arxiv_2305_19338.HFmin`: product-coordinate conditional entropy formula
  `H(Xᵢ Yᵢ | X_{<i}, Y_{<i}) = 𝔼_{(x,y) ∼ μ_{k,m}(i) × μ_{k,m}(i)}[g_{kᵢ,mᵢ}(x/kᵢ, y/kᵢ)]`.
* `Papers.arxiv_2305_19338.differenceprop`: exact representation
  `H(Xᵢ Yᵢ | X_{<i}, Y_{<i}) - H(Xᵢ | X_{<i}) = F_{kᵢ, mᵢ}(μ_{k,m}(i))`.

## Source correspondence

* Section 2 (`arXiv:2305.19338v1`, lines 307–311, 347–424): `HFmin`, `differenceprop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

section EntropyDifferenceSection

variable {n : ℕ} (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))

private lemma pairPrefix_fst_snd_prob (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n)
    (a b : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)
    (c₁ c₂ : Alphabet k m i) :
    ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)).real
        {ω | pairPrefix k m ℱ i ω = (a, b) ∧ ω.1.1 i = c₁ ∧ ω.2.1 i = c₂} =
      (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c₁} *
        (unifEnlarged k m ℱ hk hm hne).real {y | prefixTuple k m ℱ i y = b ∧ y.1 i = c₂} := by
  let S₁ : Set (EnlargedFamily k m ℱ) := {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c₁}
  let S₂ : Set (EnlargedFamily k m ℱ) := {y | prefixTuple k m ℱ i y = b ∧ y.1 i = c₂}
  have hset : {ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ |
      pairPrefix k m ℱ i ω = (a, b) ∧ ω.1.1 i = c₁ ∧ ω.2.1 i = c₂} = S₁ ×ˢ S₂ := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, S₁, S₂]
    rw [pairPrefix_apply, Prod.ext_iff]
    tauto
  rw [hset, measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul]

private lemma pairPrefix_prob (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n)
    (a b : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) :
    ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)).real
        {ω | pairPrefix k m ℱ i ω = (a, b)} =
      (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a} *
        (unifEnlarged k m ℱ hk hm hne).real {y | prefixTuple k m ℱ i y = b} := by
  let S₁ : Set (EnlargedFamily k m ℱ) := {x | prefixTuple k m ℱ i x = a}
  let S₂ : Set (EnlargedFamily k m ℱ) := {y | prefixTuple k m ℱ i y = b}
  have hset : {ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ | pairPrefix k m ℱ i ω = (a, b)} =
      S₁ ×ˢ S₂ := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, S₁, S₂]
    rw [pairPrefix_apply, Prod.ext_iff]
  rw [hset, measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul]

private lemma alphabetMul_zeta_iff (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (r r₁ r₂ : Fin (m i)) :
    alphabetMul k m i (hk i) (hm i) (alphabetZeta k m i (hk i) (hm i) r₁)
        (alphabetZeta k m i (hk i) (hm i) r₂) = alphabetZeta k m i (hk i) (hm i) r ↔
      (r₁.val + r₂.val) % m i = r.val := by
  rw [Subtype.ext_iff, alphabetMul_val, alphabetZeta_val, alphabetZeta_val, alphabetZeta_val,
    ← pow_add]
  have hmod : zeta k m i ^ (r₁.val + r₂.val) = zeta k m i ^ ((r₁.val + r₂.val) % m i) := by
    have hdiv := Nat.div_add_mod (r₁.val + r₂.val) (m i)
    conv_lhs => rw [← hdiv, pow_add, pow_mul, zeta_pow_m, one_pow, one_mul]
  rw [hmod]
  constructor
  · intro h
    exact (zeta_pow_injOn k m i hk hm (Finset.mem_range.mpr (Nat.mod_lt _ (hm i)))
      (Finset.mem_range.mpr r.isLt) h)
  · intro h; rw [h]

private lemma alphabetMul_eps_zeta_left (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (j : Fin (k i)) (r : Fin (m i)) :
    alphabetMul k m i (hk i) (hm i) (alphabetEps k m i (hk i) (hm i) j)
        (alphabetZeta k m i (hk i) (hm i) r) = alphabetEps k m i (hk i) (hm i) j := by
  apply Subtype.ext
  rw [alphabetMul_val, alphabetEps_val, alphabetZeta_val]
  exact eps_pow_mul_zeta_pow k m i (Nat.succ_pos _)

private lemma alphabetMul_zeta_eps_right (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (r : Fin (m i)) (j : Fin (k i)) :
    alphabetMul k m i (hk i) (hm i) (alphabetZeta k m i (hk i) (hm i) r)
        (alphabetEps k m i (hk i) (hm i) j) = alphabetEps k m i (hk i) (hm i) j := by
  apply Subtype.ext
  rw [alphabetMul_val, alphabetEps_val, alphabetZeta_val, mul_comm]
  exact eps_pow_mul_zeta_pow k m i (Nat.succ_pos _)

private lemma alphabetMul_eps_eps_eq (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (u v : Fin (k i)) :
    alphabetMul k m i (hk i) (hm i) (alphabetEps k m i (hk i) (hm i) u)
        (alphabetEps k m i (hk i) (hm i) v) =
      if h : u.val + 1 + (v.val + 1) < k i then
        alphabetEps k m i (hk i) (hm i) ⟨u.val + 1 + v.val, by omega⟩
      else alphabetZero k m i := by
  apply Subtype.ext
  rw [alphabetMul_val, alphabetEps_val, alphabetEps_val, ← pow_add]
  split_ifs with h
  · rw [alphabetEps_val]; congr 1
  · rw [alphabetZero_val]
    have hge : k i ≤ u.val + 1 + (v.val + 1) := not_lt.mp h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd, pow_add, eps_pow_k, zero_mul]

private lemma alphabetEps_ne_alphabetZeta (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (j : Fin (k i)) (r : Fin (m i)) :
    alphabetEps k m i (hk i) (hm i) j ≠ alphabetZeta k m i (hk i) (hm i) r := by
  intro h
  exact (alphabetEquiv k m i hk hm).injective.ne Sum.inl_ne_inr h

private lemma alphabetZero_eq_alphabetEps_last (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (i : Fin n) :
    alphabetZero k m i = alphabetEps k m i (hk i) (hm i) ⟨k i - 1, Nat.sub_lt (hk i) zero_lt_one⟩ :=
  (alphabetEps_last k m i (hk i) (hm i)).symm

private lemma pair_eq_zeta_iff_exists (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (r : Fin (m i)) {c₁ c₂ : Alphabet k m i}
    (hc : alphabetMul k m i (hk i) (hm i) c₁ c₂ = alphabetZeta k m i (hk i) (hm i) r) :
    ∃ r₁ r₂ : Fin (m i),
      c₁ = alphabetZeta k m i (hk i) (hm i) r₁ ∧
      c₂ = alphabetZeta k m i (hk i) (hm i) r₂ ∧
      (r₁.val + r₂.val) % m i = r.val := by
  rcases (alphabetEquiv k m i hk hm).surjective c₁ with ⟨j₁ | r₁, hj₁⟩
  · exfalso
    rw [← hj₁, alphabetEquiv_inl] at hc
    rcases (alphabetEquiv k m i hk hm).surjective c₂ with ⟨j₂ | r₂, hj₂⟩
    · rw [← hj₂, alphabetEquiv_inl, alphabetMul_eps_eps_eq] at hc
      split_ifs at hc
      · exact alphabetEps_ne_alphabetZeta k m hk hm i _ r hc
      · rw [alphabetZero_eq_alphabetEps_last k m hk hm i] at hc
        exact alphabetEps_ne_alphabetZeta k m hk hm i _ r hc
    · rw [← hj₂, alphabetEquiv_inr, alphabetMul_eps_zeta_left] at hc
      exact alphabetEps_ne_alphabetZeta k m hk hm i _ r hc
  · rcases (alphabetEquiv k m i hk hm).surjective c₂ with ⟨j₂ | r₂, hj₂⟩
    · exfalso
      rw [← hj₁, ← hj₂, alphabetEquiv_inr, alphabetEquiv_inl, alphabetMul_zeta_eps_right] at hc
      exact alphabetEps_ne_alphabetZeta k m hk hm i _ r hc
    · refine ⟨r₁, r₂, ?_, ?_, ?_⟩
      · simpa [alphabetEquiv_inr] using hj₁.symm
      · simpa [alphabetEquiv_inr] using hj₂.symm
      · rw [← hj₁, ← hj₂] at hc
        simp only [alphabetEquiv_inr] at hc
        exact (alphabetMul_zeta_iff k m hk hm i r r₁ r₂).mp hc

private lemma fin_add_mod_cancel {m : ℕ} (r r₁ r₂ : Fin m)
    (h : (r₁.val + r₂.val) % m = r.val) :
    r₂ = ⟨(m + r.val - r₁.val) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩ := by
  ext
  dsimp only
  have hr1 : r₁.val < m := r₁.isLt
  have hr2 : r₂.val < m := r₂.isLt
  have hrr : r.val < m := r.isLt
  by_cases hsum : r₁.val + r₂.val < m
  · rw [Nat.mod_eq_of_lt hsum] at h
    have hlt : m + r.val - r₁.val = m + r₂.val := by omega
    rw [hlt, Nat.add_mod_left, Nat.mod_eq_of_lt hr2]
  · have hge : m ≤ r₁.val + r₂.val := not_lt.mp hsum
    have hsub : r₁.val + r₂.val - m < m := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at h
    have hlt : m + r.val - r₁.val = r₂.val := by omega
    rw [hlt, Nat.mod_eq_of_lt hr2]

private lemma count_pairs_add_eq (K j : ℕ) (hj : j + 1 < K) :
    ((Finset.univ : Finset (Fin K × Fin K)).filter
      (fun uv ↦ uv.1.val + 1 + (uv.2.val + 1) = j + 1)).card = j := by
  have hbij : ((Finset.univ : Finset (Fin K × Fin K)).filter
      (fun uv ↦ uv.1.val + 1 + (uv.2.val + 1) = j + 1)).card = (Finset.range j).card := by
    refine Finset.card_bij (fun uv _ ↦ uv.1.val) ?_ ?_ ?_
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at huv ⊢
      omega
    · intro uv₁ h₁ uv₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
    · intro u hu
      simp only [Finset.mem_range] at hu
      refine ⟨(⟨u, by omega⟩, ⟨j - 1 - u, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  simpa using hbij

private lemma count_pairs_ge_k (K : ℕ) (hK : 1 ≤ K) :
    ((Finset.univ : Finset (Fin K × Fin K)).filter
      (fun uv ↦ K ≤ uv.1.val + 1 + (uv.2.val + 1))).card =
      (2 * K - 1) + K * (K - 1) / 2 := by
  have hcomp : ((Finset.univ : Finset (Fin K × Fin K)).filter
      (fun uv ↦ K ≤ uv.1.val + 1 + (uv.2.val + 1))).card +
      ((Finset.univ : Finset (Fin K × Fin K)).filter
        (fun uv ↦ uv.1.val + 1 + (uv.2.val + 1) < K)).card = K * K := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin K × Fin K)))
      (p := fun uv ↦ K ≤ uv.1.val + 1 + (uv.2.val + 1))
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, not_le] using this
  have hlt_eq : ((Finset.univ : Finset (Fin K × Fin K)).filter
      (fun uv ↦ uv.1.val + 1 + (uv.2.val + 1) < K)).card = (K - 1) * (K - 2) / 2 := by
    have hbi : (Finset.univ : Finset (Fin K × Fin K)).filter
        (fun uv ↦ uv.1.val + 1 + (uv.2.val + 1) < K) =
        (Finset.range (K - 1)).biUnion (fun j ↦
          (Finset.univ : Finset (Fin K × Fin K)).filter
            (fun uv ↦ uv.1.val + 1 + (uv.2.val + 1) = j + 1)) := by
      ext uv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro h
        exact ⟨uv.1.val + uv.2.val + 1, by omega, by omega⟩
      · rintro ⟨j, hj, heq⟩
        omega
    rw [hbi, Finset.card_biUnion]
    · have hsum : ∑ j ∈ Finset.range (K - 1),
          ((Finset.univ : Finset (Fin K × Fin K)).filter
            (fun uv ↦ uv.1.val + 1 + (uv.2.val + 1) = j + 1)).card =
          ∑ j ∈ Finset.range (K - 1), j :=
        Finset.sum_congr rfl fun j hj ↦
          count_pairs_add_eq K j (by rw [Finset.mem_range] at hj; omega)
      rw [hsum, Finset.sum_range_id]
      rcases eq_or_lt_of_le hK with rfl | hK2
      · simp
      · have : K - 1 - 1 = K - 2 := by omega
        rw [this]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro uv h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hab (by omega)
  rw [hlt_eq] at hcomp
  have hdvd : 2 ∣ K * (K - 1) := Nat.even_mul_pred_self K |>.two_dvd
  have hdvd2 : 2 ∣ (K - 1) * (K - 2) := Nat.even_mul_pred_self (K - 1) |>.two_dvd
  have hmul2 : 2 * ((K - 1) * (K - 2) / 2) = (K - 1) * (K - 2) := Nat.mul_div_cancel' hdvd2
  have hmul1 : 2 * (K * (K - 1) / 2) = K * (K - 1) := Nat.mul_div_cancel' hdvd
  have h2K : K * K = K * (K - 1) + K := by
    calc K * K = K * ((K - 1) + 1) := by rw [Nat.sub_add_cancel hK]
      _ = K * (K - 1) + K := by ring
  have h2K' : (K - 1) * (K - 2) + 2 * (2 * K - 1) + K * (K - 1) = 2 * (K * K) := by
    rcases eq_or_lt_of_le hK with rfl | hK2
    · simp
    · have h2le : 2 ≤ K := hK2
      have h12k : 1 ≤ 2 * K := by omega
      zify [hK, h2le, h12k]
      ring
  omega

private lemma pair_fiber_prob_zeta (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) (a b : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)
    (r : Fin (m i)) :
    ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)).real
        {ω | pairPrefix k m ℱ i ω = (a, b) ∧
          mulCoord k m ℱ hk hm i ω = alphabetZeta k m i (hk i) (hm i) r} =
      (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a} *
        (unifEnlarged k m ℱ hk hm hne).real {y | prefixTuple k m ℱ i y = b} *
        (((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i a) *
          (1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i b)) / (m i : ℝ)) := by
  classical
  let P := unifEnlarged k m ℱ hk hm hne
  let P₂ := P.prod P
  change P₂.real _ = P.real _ * P.real _ * _
  have hunion : {ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ |
      pairPrefix k m ℱ i ω = (a, b) ∧
        mulCoord k m ℱ hk hm i ω = alphabetZeta k m i (hk i) (hm i) r} =
      ⋃ p : {p : Alphabet k m i × Alphabet k m i //
        alphabetMul k m i (hk i) (hm i) p.1 p.2 = alphabetZeta k m i (hk i) (hm i) r},
        {ω | pairPrefix k m ℱ i ω = (a, b) ∧ ω.1.1 i = p.1.1 ∧ ω.2.1 i = p.1.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨hp, hm'⟩
      exact ⟨(ω.1.1 i, ω.2.1 i), hm', hp, rfl, rfl⟩
    · rintro ⟨⟨c₁, c₂⟩, hc, hp, h1, h2⟩
      exact ⟨hp, by rw [mulCoord_apply, h1, h2]; exact hc⟩
  rw [hunion, measureReal_def, measure_iUnion]
  · rw [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P₂ _]
    have hsum_filt : (∑ p : {p : Alphabet k m i × Alphabet k m i //
          alphabetMul k m i (hk i) (hm i) p.1 p.2 = alphabetZeta k m i (hk i) (hm i) r},
          (P₂ {ω | pairPrefix k m ℱ i ω = (a, b) ∧ ω.1.1 i = p.1.1 ∧ ω.2.1 i = p.1.2}).toReal) =
        ∑ r₁ : Fin (m i),
          let r₂ : Fin (m i) := ⟨(m i + r.val - r₁.val) % m i, Nat.mod_lt _ (hm i)⟩
          P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧
            ω.1.1 i = alphabetZeta k m i (hk i) (hm i) r₁ ∧
            ω.2.1 i = alphabetZeta k m i (hk i) (hm i) r₂} := by
      refine Finset.sum_bij (fun p _ ↦
          ((alphabetEquiv k m i hk hm).symm p.1.1).elim
            (fun _ ↦ ⟨0, hm i⟩) id) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨⟨c₁, c₂⟩, hc⟩ _ ⟨⟨c₁', c₂'⟩, hc'⟩ _ h
        obtain ⟨r₁, r₂, rfl, rfl, hmod⟩ := pair_eq_zeta_iff_exists k m hk hm i r hc
        obtain ⟨r₁', r₂', rfl, rfl, hmod'⟩ := pair_eq_zeta_iff_exists k m hk hm i r hc'
        have hr1 : r₁ = r₁' := by
          simpa [← alphabetEquiv_inr] using h
        subst hr1
        have hr2 : r₂ = r₂' := (fin_add_mod_cancel r r₁ r₂ hmod).trans
          (fin_add_mod_cancel r r₁ r₂' hmod').symm
        subst hr2
        rfl
      · intro r₁ _
        let r₂ : Fin (m i) := ⟨(m i + r.val - r₁.val) % m i, Nat.mod_lt _ (hm i)⟩
        have hmod : (r₁.val + r₂.val) % m i = r.val := by
          have hmpos : 0 < m i := hm i
          have hr1 : r₁.val < m i := r₁.isLt
          have hrr : r.val < m i := r.isLt
          dsimp only [r₂]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [show r₁.val + (m i + r.val - r₁.val) = m i + r.val by omega]
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrr]
        have hmul : alphabetMul k m i (hk i) (hm i)
            (alphabetZeta k m i (hk i) (hm i) r₁) (alphabetZeta k m i (hk i) (hm i) r₂) =
            alphabetZeta k m i (hk i) (hm i) r :=
          (alphabetMul_zeta_iff k m hk hm i r r₁ r₂).2 hmod
        refine ⟨⟨(alphabetZeta k m i (hk i) (hm i) r₁,
            alphabetZeta k m i (hk i) (hm i) r₂), hmul⟩, Finset.mem_univ _, ?_⟩
        simp [← alphabetEquiv_inr]
      · intro p _
        obtain ⟨⟨c₁, c₂⟩, hc⟩ := p
        obtain ⟨r₁, r₂, rfl, rfl, hmod⟩ := pair_eq_zeta_iff_exists k m hk hm i r hc
        have hr2_eq := fin_add_mod_cancel r r₁ r₂ hmod
        dsimp only
        have heq1 : (((alphabetEquiv k m i hk hm).symm
            (alphabetZeta k m i (hk i) (hm i) r₁)).elim (fun _ ↦ ⟨0, hm i⟩) id) = r₁ := by
          simp [← alphabetEquiv_inr]
        rw [heq1, hr2_eq]
        rfl
    rw [hsum_filt]
    have hterm : ∀ r₁ : Fin (m i),
        P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧
          ω.1.1 i = alphabetZeta k m i (hk i) (hm i) r₁ ∧
          ω.2.1 i = alphabetZeta k m i (hk i) (hm i)
            ⟨(m i + r.val - r₁.val) % m i, Nat.mod_lt _ (hm i)⟩} =
        P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
          (((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i a) / (m i : ℝ)) *
            ((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i b) / (m i : ℝ))) := fun r₁ ↦ by
      rw [pairPrefix_fst_snd_prob, fiber_zeta_eq_one, fiber_zeta_eq_one]
      have hsub : ∀ d,
          P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i} =
          P.real {x | prefixTuple k m ℱ i x = d} *
            ((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i d) / (m i : ℝ)) := fun d ↦ by
        by_cases hpd : P.real {x | prefixTuple k m ℱ i x = d} = 0
        · have hle : P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i} ≤
              P.real {x | prefixTuple k m ℱ i x = d} :=
            measureReal_mono (fun _ h ↦ h.1)
          have h0 : P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i} = 0 :=
            le_antisymm (hle.trans_eq hpd) measureReal_nonneg
          rw [hpd, h0, zero_mul]
        · have hdecomp := fiber_prefix_decompose k m ℱ hk hm hne i d
          have hq : (k i : ℝ) * P.real {x | prefixTuple k m ℱ i x = d ∧ (x.1 i).1 = 0} =
              P.real {x | prefixTuple k m ℱ i x = d} *
                ((k i : ℝ) * condZeroProb k m ℱ hk hm hne i d) := by
            dsimp only [P] at hpd
            rw [condZeroProb_apply, ite_eq_right hpd, mul_left_comm, mul_div_cancel₀ _ hpd]
          have hm_ne : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm i; omega)
          have heq : (m i : ℝ) *
              P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i} =
              P.real {x | prefixTuple k m ℱ i x = d} *
                (1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i d) := by linarith
          calc P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i}
              = ((m i : ℝ) * P.real {x | prefixTuple k m ℱ i x = d ∧
                  x.1 i = alphabetOne k m i}) / (m i : ℝ) := by rw [mul_div_cancel_left₀ _ hm_ne]
            _ = P.real {x | prefixTuple k m ℱ i x = d} *
                  ((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i d) / (m i : ℝ)) := by
                rw [heq, mul_div_assoc]
      rw [hsub a, hsub b]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_ne : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm i; omega)
    field_simp
  · intro p q hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1, h2⟩ ⟨_, h1', h2'⟩
    exact hpq (Subtype.ext (Prod.ext (h1.symm.trans h1') (h2.symm.trans h2')))
  · exact fun _ ↦ MeasurableSet.of_discrete

private lemma pair_fiber_prob_eps (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) (a b : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)
    (j : Fin (k i)) :
    ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)).real
        {ω | pairPrefix k m ℱ i ω = (a, b) ∧
          mulCoord k m ℱ hk hm i ω = alphabetEps k m i (hk i) (hm i) j} =
      (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a} *
        (unifEnlarged k m ℱ hk hm hne).real {y | prefixTuple k m ℱ i y = b} *
        (if j.val + 1 < k i then
          condZeroProb k m ℱ hk hm hne i a + condZeroProb k m ℱ hk hm hne i b -
            (2 * (k i : ℝ) - ((j.val + 1 : ℕ) : ℝ) + 1) *
              condZeroProb k m ℱ hk hm hne i a * condZeroProb k m ℱ hk hm hne i b
        else
          condZeroProb k m ℱ hk hm hne i a + condZeroProb k m ℱ hk hm hne i b +
            (((k i : ℝ) * ((k i : ℝ) - 1) / 2 - 1) *
              condZeroProb k m ℱ hk hm hne i a * condZeroProb k m ℱ hk hm hne i b)) := by
  classical
  let P := unifEnlarged k m ℱ hk hm hne
  let P₂ := P.prod P
  change P₂.real _ = P.real _ * P.real _ * _
  have hunion : {ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ |
      pairPrefix k m ℱ i ω = (a, b) ∧
        mulCoord k m ℱ hk hm i ω = alphabetEps k m i (hk i) (hm i) j} =
      ⋃ p : {p : Alphabet k m i × Alphabet k m i //
        alphabetMul k m i (hk i) (hm i) p.1 p.2 = alphabetEps k m i (hk i) (hm i) j},
        {ω | pairPrefix k m ℱ i ω = (a, b) ∧ ω.1.1 i = p.1.1 ∧ ω.2.1 i = p.1.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨hp, hm'⟩
      exact ⟨(ω.1.1 i, ω.2.1 i), hm', hp, rfl, rfl⟩
    · rintro ⟨⟨c₁, c₂⟩, hc, hp, h1, h2⟩
      exact ⟨hp, by rw [mulCoord_apply, h1, h2]; exact hc⟩
  rw [hunion, measureReal_def, measure_iUnion]
  · rw [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P₂ _]
    let pred (p : Alphabet k m i × Alphabet k m i) : ℝ :=
      P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧ ω.1.1 i = p.1 ∧ ω.2.1 i = p.2}
    have hsum_eq : (∑ p : {p : Alphabet k m i × Alphabet k m i //
          alphabetMul k m i (hk i) (hm i) p.1 p.2 = alphabetEps k m i (hk i) (hm i) j},
          (P₂ {ω | pairPrefix k m ℱ i ω = (a, b) ∧ ω.1.1 i = p.1.1 ∧ ω.2.1 i = p.1.2}).toReal) =
        ∑ p ∈ (Finset.univ : Finset (Alphabet k m i × Alphabet k m i)).filter
          (fun p ↦ alphabetMul k m i (hk i) (hm i) p.1 p.2 =
            alphabetEps k m i (hk i) (hm i) j), pred p := by
      rw [Finset.sum_subtype
        (p := fun p ↦ alphabetMul k m i (hk i) (hm i) p.1 p.2 =
          alphabetEps k m i (hk i) (hm i) j)
        _ (fun _ ↦ by simp) pred]
      rfl
    rw [hsum_eq]
    let e₂ := (alphabetEquiv k m i hk hm).prodCongr (alphabetEquiv k m i hk hm)
    have hsum_e : (∑ p ∈ (Finset.univ : Finset (Alphabet k m i × Alphabet k m i)).filter
          (fun p ↦ alphabetMul k m i (hk i) (hm i) p.1 p.2 =
            alphabetEps k m i (hk i) (hm i) j), pred p) =
        ∑ q ∈ (Finset.univ : Finset ((Fin (k i) ⊕ Fin (m i)) × (Fin (k i) ⊕ Fin (m i)))).filter
          (fun q ↦ alphabetMul k m i (hk i) (hm i)
              (alphabetEquiv k m i hk hm q.1) (alphabetEquiv k m i hk hm q.2) =
            alphabetEps k m i (hk i) (hm i) j), pred (e₂ q) := by
      refine Finset.sum_bij (fun p _ ↦ e₂.symm p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e₂] at hp ⊢
        simpa using hp
      · intro p₁ _ p₂ _ h; exact e₂.symm.injective h
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨e₂ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, e₂.symm_apply_apply q⟩
      · intro p _
        exact congrArg pred (e₂.apply_symm_apply p).symm
    rw [hsum_e]
    have h0_rel : ∀ d,
        P.real {x | prefixTuple k m ℱ i x = d ∧ (x.1 i).1 = 0} =
        P.real {x | prefixTuple k m ℱ i x = d} * condZeroProb k m ℱ hk hm hne i d := fun d ↦ by
      by_cases hpd : P.real {x | prefixTuple k m ℱ i x = d} = 0
      · have hle : P.real {x | prefixTuple k m ℱ i x = d ∧ (x.1 i).1 = 0} ≤
            P.real {x | prefixTuple k m ℱ i x = d} :=
          measureReal_mono (fun _ h ↦ h.1)
        have h0 : P.real {x | prefixTuple k m ℱ i x = d ∧ (x.1 i).1 = 0} = 0 :=
          le_antisymm (hle.trans_eq hpd) measureReal_nonneg
        rw [hpd, h0, zero_mul]
      · dsimp only [P] at hpd
        rw [condZeroProb_apply, ite_eq_right hpd]
        exact (mul_div_cancel₀ _ hpd).symm
    have h1_rel : ∀ d,
        P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i} =
        P.real {x | prefixTuple k m ℱ i x = d} *
          ((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i d) / (m i : ℝ)) := fun d ↦ by
      by_cases hpd : P.real {x | prefixTuple k m ℱ i x = d} = 0
      · have hle : P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i} ≤
            P.real {x | prefixTuple k m ℱ i x = d} :=
          measureReal_mono (fun _ h ↦ h.1)
        have h0 : P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i} = 0 :=
          le_antisymm (hle.trans_eq hpd) measureReal_nonneg
        rw [hpd, h0, zero_mul]
      · have hdecomp := fiber_prefix_decompose k m ℱ hk hm hne i d
        rw [h0_rel] at hdecomp
        have hm_ne : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm i; omega)
        have heq : (m i : ℝ) *
            P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i} =
            P.real {x | prefixTuple k m ℱ i x = d} *
              (1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i d) := by linarith
        calc P.real {x | prefixTuple k m ℱ i x = d ∧ x.1 i = alphabetOne k m i}
            = ((m i : ℝ) * P.real {x | prefixTuple k m ℱ i x = d ∧
                x.1 i = alphabetOne k m i}) / (m i : ℝ) := by rw [mul_div_cancel_left₀ _ hm_ne]
          _ = P.real {x | prefixTuple k m ℱ i x = d} *
                ((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i d) / (m i : ℝ)) := by
              rw [heq, mul_div_assoc]
    have hpred_ee : ∀ u v : Fin (k i),
        pred (e₂ (Sum.inl u, Sum.inl v)) =
          P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
            (condZeroProb k m ℱ hk hm hne i a * condZeroProb k m ℱ hk hm hne i b) := fun u v ↦ by
      simp only [pred, e₂, Equiv.prodCongr_apply, Prod.map_apply, alphabetEquiv_inl]
      rw [pairPrefix_fst_snd_prob, fiber_eps_eq_zero, fiber_eps_eq_zero, h0_rel, h0_rel]
      ring
    have hpred_ez : ∀ u : Fin (k i), ∀ r : Fin (m i),
        pred (e₂ (Sum.inl u, Sum.inr r)) =
          P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
            (condZeroProb k m ℱ hk hm hne i a *
              ((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i b) / (m i : ℝ))) := fun u r ↦ by
      simp only [pred, e₂, Equiv.prodCongr_apply, Prod.map_apply, alphabetEquiv_inl,
        alphabetEquiv_inr]
      rw [pairPrefix_fst_snd_prob, fiber_eps_eq_zero, fiber_zeta_eq_one, h0_rel, h1_rel]
      ring
    have hpred_ze : ∀ r : Fin (m i), ∀ v : Fin (k i),
        pred (e₂ (Sum.inr r, Sum.inl v)) =
          P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
            (((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i a) / (m i : ℝ)) *
              condZeroProb k m ℱ hk hm hne i b) := fun r v ↦ by
      simp only [pred, e₂, Equiv.prodCongr_apply, Prod.map_apply, alphabetEquiv_inl,
        alphabetEquiv_inr]
      rw [pairPrefix_fst_snd_prob, fiber_zeta_eq_one, fiber_eps_eq_zero, h1_rel, h0_rel]
      ring
    rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
    have h_ez_term : ∀ u : Fin (k i),
        (∑ r : Fin (m i), if alphabetMul k m i (hk i) (hm i)
            ((alphabetEquiv k m i hk hm) (Sum.inl u))
            ((alphabetEquiv k m i hk hm) (Sum.inr r)) =
            alphabetEps k m i (hk i) (hm i) j then pred (e₂ (Sum.inl u, Sum.inr r)) else 0) =
        if u = j then
          P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
            (condZeroProb k m ℱ hk hm hne i a *
              (1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i b))
        else 0 := fun u ↦ by
      have hinj := alphabetEps_injective k m i hk hm
      by_cases huj : u = j
      · subst huj
        have hite : ∀ r : Fin (m i),
            (if alphabetMul k m i (hk i) (hm i)
                ((alphabetEquiv k m i hk hm) (Sum.inl u))
                ((alphabetEquiv k m i hk hm) (Sum.inr r)) =
                alphabetEps k m i (hk i) (hm i) u then pred (e₂ (Sum.inl u, Sum.inr r)) else 0) =
              pred (e₂ (Sum.inl u, Sum.inr r)) := fun r ↦ by
          rw [alphabetEquiv_inl, alphabetEquiv_inr, alphabetMul_eps_zeta_left, ite_eq_left rfl]
        rw [ite_eq_left rfl, Finset.sum_congr rfl fun r _ ↦ hite r]
        simp_rw [hpred_ez]
        have hm_ne : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm i; omega)
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp
      · have hne_eps : ∀ r : Fin (m i), alphabetMul k m i (hk i) (hm i)
            ((alphabetEquiv k m i hk hm) (Sum.inl u))
            ((alphabetEquiv k m i hk hm) (Sum.inr r)) ≠
            alphabetEps k m i (hk i) (hm i) j := fun r h ↦ by
          rw [alphabetEquiv_inl, alphabetEquiv_inr, alphabetMul_eps_zeta_left] at h
          exact huj (hinj h)
        rw [ite_eq_right huj]
        exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (hne_eps r)
    have h_ze_term : ∀ r : Fin (m i),
        (∑ v : Fin (k i), if alphabetMul k m i (hk i) (hm i)
            ((alphabetEquiv k m i hk hm) (Sum.inr r))
            ((alphabetEquiv k m i hk hm) (Sum.inl v)) =
            alphabetEps k m i (hk i) (hm i) j then pred (e₂ (Sum.inr r, Sum.inl v)) else 0) =
        P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
          (((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i a) / (m i : ℝ)) *
            condZeroProb k m ℱ hk hm hne i b) := fun r ↦ by
      have hinj := alphabetEps_injective k m i hk hm
      have hite : ∀ v : Fin (k i),
          (if alphabetMul k m i (hk i) (hm i)
              ((alphabetEquiv k m i hk hm) (Sum.inr r))
              ((alphabetEquiv k m i hk hm) (Sum.inl v)) =
              alphabetEps k m i (hk i) (hm i) j then pred (e₂ (Sum.inr r, Sum.inl v)) else 0) =
            if v = j then pred (e₂ (Sum.inr r, Sum.inl v)) else 0 := fun v ↦ by
        by_cases hvj : v = j
        · subst hvj
          rw [alphabetEquiv_inr, alphabetEquiv_inl, alphabetMul_zeta_eps_right,
            ite_eq_left rfl, ite_eq_left rfl]
        · have hne' : alphabetMul k m i (hk i) (hm i)
              ((alphabetEquiv k m i hk hm) (Sum.inr r))
              ((alphabetEquiv k m i hk hm) (Sum.inl v)) ≠
              alphabetEps k m i (hk i) (hm i) j := fun h ↦ by
            rw [alphabetEquiv_inr, alphabetEquiv_inl, alphabetMul_zeta_eps_right] at h
            exact hvj (hinj h)
          rw [ite_eq_right hne', ite_eq_right hvj]
      rw [Finset.sum_congr rfl fun v _ ↦ hite v]
      simp [hpred_ze]
    have h_zz_zero : ∀ r₁ : Fin (m i),
        (∑ r₂ : Fin (m i), if alphabetMul k m i (hk i) (hm i)
            ((alphabetEquiv k m i hk hm) (Sum.inr r₁))
            ((alphabetEquiv k m i hk hm) (Sum.inr r₂)) =
            alphabetEps k m i (hk i) (hm i) j then pred (e₂ (Sum.inr r₁, Sum.inr r₂)) else 0) =
        0 := fun r₁ ↦ by
      refine Finset.sum_eq_zero fun r₂ _ ↦ ite_eq_right fun h ↦ ?_
      rw [alphabetEquiv_inr, alphabetEquiv_inr] at h
      rw [(alphabetMul_zeta_iff k m hk hm i
        ⟨(r₁.val + r₂.val) % m i, Nat.mod_lt _ (hm i)⟩ r₁ r₂).2 rfl] at h
      exact alphabetEps_ne_alphabetZeta k m hk hm i j _ h.symm
    have hsum1 : (∑ x : Fin (k i),
          ∑ y : Fin (k i) ⊕ Fin (m i),
            if alphabetMul k m i (hk i) (hm i)
                ((alphabetEquiv k m i hk hm) (Sum.inl x))
                ((alphabetEquiv k m i hk hm) y) =
                alphabetEps k m i (hk i) (hm i) j then
              pred (e₂ (Sum.inl x, y)) else 0) =
        ∑ x : Fin (k i), ((∑ x_1 : Fin (k i),
          if alphabetMul k m i (hk i) (hm i)
              ((alphabetEquiv k m i hk hm) (Sum.inl x))
              ((alphabetEquiv k m i hk hm) (Sum.inl x_1)) =
              alphabetEps k m i (hk i) (hm i) j then
            pred (e₂ (Sum.inl x, Sum.inl x_1)) else 0) +
          if x = j then
            P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
              (condZeroProb k m ℱ hk hm hne i a *
                (1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i b))
          else 0) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) rfl (h_ez_term u)
    have hsum2 : (∑ x : Fin (m i),
          ∑ y : Fin (k i) ⊕ Fin (m i),
            if alphabetMul k m i (hk i) (hm i)
                ((alphabetEquiv k m i hk hm) (Sum.inr x))
                ((alphabetEquiv k m i hk hm) y) =
                alphabetEps k m i (hk i) (hm i) j then
              pred (e₂ (Sum.inr x, y)) else 0) =
        ∑ r : Fin (m i),
          (P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
            (((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i a) / (m i : ℝ)) *
              condZeroProb k m ℱ hk hm hne i b) + 0) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) (h_ze_term r) (h_zz_zero r)
    rw [hsum1, hsum2]
    simp_rw [add_zero, Finset.sum_add_distrib]
    have h_ze_sum : (∑ _ : Fin (m i),
        P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
          (((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i a) / (m i : ℝ)) *
            condZeroProb k m ℱ hk hm hne i b)) =
        P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
          ((1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i a) *
            condZeroProb k m ℱ hk hm hne i b) := by
      have hm_ne : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm i; omega)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    have h_ee_sum :
        (∑ u : Fin (k i), ∑ v : Fin (k i),
          if alphabetMul k m i (hk i) (hm i)
              ((alphabetEquiv k m i hk hm) (Sum.inl u))
              ((alphabetEquiv k m i hk hm) (Sum.inl v)) =
              alphabetEps k m i (hk i) (hm i) j then
            pred (e₂ (Sum.inl u, Sum.inl v)) else 0) =
        P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
          ((if j.val + 1 < k i then (j.val : ℝ)
            else ((2 * (k i : ℝ) - 1) + (k i : ℝ) * ((k i : ℝ) - 1) / 2)) *
            (condZeroProb k m ℱ hk hm hne i a * condZeroProb k m ℱ hk hm hne i b)) := by
      have hterm_ee : ∀ u v : Fin (k i),
          (if alphabetMul k m i (hk i) (hm i)
              ((alphabetEquiv k m i hk hm) (Sum.inl u))
              ((alphabetEquiv k m i hk hm) (Sum.inl v)) =
              alphabetEps k m i (hk i) (hm i) j then
            pred (e₂ (Sum.inl u, Sum.inl v)) else 0) =
          if alphabetMul k m i (hk i) (hm i)
              (alphabetEps k m i (hk i) (hm i) u)
              (alphabetEps k m i (hk i) (hm i) v) =
              alphabetEps k m i (hk i) (hm i) j then
            pred (e₂ (Sum.inl u, Sum.inl v)) else 0 := fun u v ↦ by
        rw [alphabetEquiv_inl, alphabetEquiv_inl]
      rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hterm_ee u v]
      simp_rw [hpred_ee, ← Fintype.sum_prod_type', ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hinj := alphabetEps_injective k m i hk hm
      split_ifs with hj
      · have hfilt : (Finset.univ.filter fun x : Fin (k i) × Fin (k i) ↦
            alphabetMul k m i (hk i) (hm i) (alphabetEps k m i (hk i) (hm i) x.1)
                (alphabetEps k m i (hk i) (hm i) x.2) =
              alphabetEps k m i (hk i) (hm i) j) =
            Finset.univ.filter (fun uv : Fin (k i) × Fin (k i) ↦
              uv.1.val + 1 + (uv.2.val + 1) = j.val + 1) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [alphabetMul_eps_eps_eq]
          split_ifs with huv
          · rw [hinj.eq_iff, Fin.ext_iff]
            dsimp only
            omega
          · constructor
            · intro hzero
              exfalso
              rw [alphabetZero_eq_alphabetEps_last k m hk hm i, hinj.eq_iff, Fin.ext_iff] at hzero
              dsimp only at hzero
              omega
            · intro hsum; omega
        rw [hfilt, count_pairs_add_eq (k i) j.val hj]
        ring
      · have hj_last : j.val = k i - 1 := by omega
        have hfilt : (Finset.univ.filter fun x : Fin (k i) × Fin (k i) ↦
            alphabetMul k m i (hk i) (hm i) (alphabetEps k m i (hk i) (hm i) x.1)
                (alphabetEps k m i (hk i) (hm i) x.2) =
              alphabetEps k m i (hk i) (hm i) j) =
            Finset.univ.filter (fun uv : Fin (k i) × Fin (k i) ↦
              k i ≤ uv.1.val + 1 + (uv.2.val + 1)) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [alphabetMul_eps_eps_eq]
          split_ifs with huv
          · constructor
            · intro h
              exfalso
              rw [hinj.eq_iff, Fin.ext_iff] at h
              dsimp only at h
              omega
            · intro h; omega
          · rw [alphabetZero_eq_alphabetEps_last k m hk hm i, hinj.eq_iff, Fin.ext_iff]
            dsimp only
            exact ⟨fun _ ↦ not_lt.mp huv, fun _ ↦ hj_last.symm⟩
        rw [hfilt, count_pairs_ge_k (k i) (hk i)]
        have hdvd : 2 ∣ k i * (k i - 1) := Nat.even_mul_pred_self (k i) |>.two_dvd
        have hcast : (((2 * k i - 1 + k i * (k i - 1) / 2 : ℕ) : ℝ)) =
            (2 * (k i : ℝ) - 1) + (k i : ℝ) * ((k i : ℝ) - 1) / 2 := by
          push_cast [Nat.cast_sub (by have := hk i; omega : 1 ≤ 2 * k i),
            Nat.cast_div hdvd (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_sub (hk i)]
          ring
        rw [hcast]
        ring
    rw [h_ee_sum, h_ze_sum]
    have h_ez_const : (∑ x : Fin (k i),
        if x = j then P.real {x | prefixTuple k m ℱ i x = a} *
            P.real {y | prefixTuple k m ℱ i y = b} *
              (condZeroProb k m ℱ hk hm hne i a *
                (1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i b))
          else 0) =
        P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
          (condZeroProb k m ℱ hk hm hne i a *
            (1 - (k i : ℝ) * condZeroProb k m ℱ hk hm hne i b)) := by
      simp
    rw [h_ez_const]
    split_ifs with hj
    · push_cast
      ring
    · ring
  · intro p q hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1, h2⟩ ⟨_, h1', h2'⟩
    exact hpq (Subtype.ext (Prod.ext (h1.symm.trans h1') (h2.symm.trans h2')))
  · exact fun _ ↦ MeasurableSet.of_discrete

private lemma snd_prod_pairPrefix (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n)
    (ab : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) ×
      (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)) :
    (((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)).map
        (fun ω ↦ (mulCoord k m ℱ hk hm i ω, pairPrefix k m ℱ i ω))).snd.real {ab} =
      (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = ab.1} *
        (unifEnlarged k m ℱ hk hm hne).real {y | prefixTuple k m ℱ i y = ab.2} := by
  rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton ab), ← measureReal_def]
  exact pairPrefix_prob k m ℱ hk hm hne i ab.1 ab.2

private lemma joint_prod_pairPrefix (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) (c : Alphabet k m i)
    (ab : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) ×
      (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)) :
    (((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)).map
        (fun ω ↦ (mulCoord k m ℱ hk hm i ω, pairPrefix k m ℱ i ω))).real {(c, ab)} =
      ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)).real
        {ω | pairPrefix k m ℱ i ω = ab ∧ mulCoord k m ℱ hk hm i ω = c} := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (c, ab)),
    measureReal_def]
  congr 2
  ext ω
  simp [and_comm]

/-- Conditional entropy of the product coordinate:
`H(Xᵢ Yᵢ | X_{<i}, Y_{<i}) = 𝔼_{(x,y) ∼ μ_{k,m}(i) × μ_{k,m}(i)}[g_{kᵢ, mᵢ}(x / kᵢ, y / kᵢ)]`. -/
theorem HFmin (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty) (i : Fin n) :
    condEntropyRVReal (mulCoord k m ℱ hk hm i) (pairPrefix k m ℱ i)
        ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)) =
      ∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        g_km (k i) (m i) ((p.1 : ℝ) / k i) ((p.2 : ℝ) / k i)
          ∂((mu_km k m ℱ hk hm hne i).prod (mu_km k m ℱ hk hm hne i)) := by
  classical
  let P := unifEnlarged k m ℱ hk hm hne
  let P₂ := P.prod P
  let μ := mu_km k m ℱ hk hm hne i
  have hcont_g : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      g_km (k i) (m i) ((p.1 : ℝ) / k i) ((p.2 : ℝ) / k i)) := by
    change Continuous ((fun p : ℝ × ℝ ↦ g_km (k i) (m i) p.1 p.2) ∘
      fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ ((p.1 : ℝ) / k i, (p.2 : ℝ) / k i))
    refine (continuous_g_km (k i) (m i)).comp ?_
    exact ((continuous_subtype_val.comp continuous_fst).div_const _).prodMk
      ((continuous_subtype_val.comp continuous_snd).div_const _)
  have hint_g : Integrable (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      g_km (k i) (m i) ((p.1 : ℝ) / k i) ((p.2 : ℝ) / k i))
      ((μ : Measure _).prod (μ : Measure _)) :=
    hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRHS : (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      g_km (k i) (m i) ((p.1 : ℝ) / k i) ((p.2 : ℝ) / k i) ∂(μ.prod μ)) =
      ∑ a : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
        ∑ b : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
          P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b} *
            g_km (k i) (m i) (condZeroProb k m ℱ hk hm hne i a)
              (condZeroProb k m ℱ hk hm hne i b) := by
    rw [ProbabilityMeasure.toMeasure_prod, integral_prod _ hint_g]
    have hinner : ∀ x : Set.Icc (0 : ℝ) 1,
        (∫ y : Set.Icc (0 : ℝ) 1, g_km (k i) (m i) ((x : ℝ) / k i) ((y : ℝ) / k i) ∂μ) =
          ∑ b : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
            P.real {y | prefixTuple k m ℱ i y = b} *
              g_km (k i) (m i) ((x : ℝ) / k i) (condZeroProb k m ℱ hk hm hne i b) := fun x ↦ by
      have hcy : Continuous (fun y : Set.Icc (0 : ℝ) 1 ↦
          g_km (k i) (m i) ((x : ℝ) / k i) ((y : ℝ) / k i)) := by
        change Continuous ((fun p : ℝ × ℝ ↦ g_km (k i) (m i) p.1 p.2) ∘
          fun y : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) / k i, (y : ℝ) / k i))
        exact (continuous_g_km (k i) (m i)).comp
          (continuous_const.prodMk (continuous_subtype_val.div_const _))
      rw [integral_mu_km k m ℱ hk hm hne i
        (g := fun y : Set.Icc (0 : ℝ) 1 ↦ g_km (k i) (m i) ((x : ℝ) / k i) ((y : ℝ) / k i)) hcy]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hk_ne : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk i; omega)
      simp only [mul_div_cancel_left₀ _ hk_ne]
      dsimp only [P]
    simp_rw [hinner]
    have hcont_out : Continuous fun x : Set.Icc (0 : ℝ) 1 ↦
        ∑ b : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
          P.real {y | prefixTuple k m ℱ i y = b} *
            g_km (k i) (m i) ((x : ℝ) / k i) (condZeroProb k m ℱ hk hm hne i b) := by
      induction (Finset.univ : Finset (∀ j : Fin i.val,
          Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert b s hb ih =>
        simp_rw [Finset.sum_insert hb]
        refine Continuous.add (continuous_const.mul ?_) ih
        change Continuous ((fun p : ℝ × ℝ ↦ g_km (k i) (m i) p.1 p.2) ∘
          fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) / k i, condZeroProb k m ℱ hk hm hne i b))
        exact (continuous_g_km (k i) (m i)).comp
          ((continuous_subtype_val.div_const _).prodMk continuous_const)
    rw [integral_mu_km k m ℱ hk hm hne i hcont_out]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hk_ne : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk i; omega)
    simp only [mul_div_cancel_left₀ _ hk_ne]
    dsimp only [P]
    ring
  rw [hRHS, condEntropyRVReal_def, condEntropyReal_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [snd_prod_pairPrefix k m ℱ hk hm hne i (a, b)]
  simp_rw [joint_prod_pairPrefix k m ℱ hk hm hne i]
  by_cases hpab : P.real {x | prefixTuple k m ℱ i x = a} *
      P.real {y | prefixTuple k m ℱ i y = b} = 0
  · rw [hpab, zero_mul]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hle : P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧ mulCoord k m ℱ hk hm i ω = c} ≤
        P₂.real {ω | pairPrefix k m ℱ i ω = (a, b)} := measureReal_mono (fun _ h ↦ h.1)
    rw [pairPrefix_prob k m ℱ hk hm hne i a b] at hle
    have hc0 : P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧ mulCoord k m ℱ hk hm i ω = c} = 0 :=
      le_antisymm (hle.trans_eq hpab) measureReal_nonneg
    rw [hc0, zero_mul]
  · set p_ab := P.real {x | prefixTuple k m ℱ i x = a} * P.real {y | prefixTuple k m ℱ i y = b}
    set q_a := condZeroProb k m ℱ hk hm hne i a
    set q_b := condZeroProb k m ℱ hk hm hne i b
    rw [← (alphabetEquiv k m i hk hm).sum_comp, Fintype.sum_sum_type]
    simp only [alphabetEquiv_inl, alphabetEquiv_inr]
    have h_zeta_prob : ∀ r : Fin (m i),
        P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧
            mulCoord k m ℱ hk hm i ω = alphabetZeta k m i (hk i) (hm i) r} =
          p_ab * (((1 - (k i : ℝ) * q_a) * (1 - (k i : ℝ) * q_b)) / (m i : ℝ)) :=
      fun r ↦ pair_fiber_prob_zeta k m ℱ hk hm hne i a b r
    have h_zeta : (∑ r : Fin (m i),
        P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧
            mulCoord k m ℱ hk hm i ω = alphabetZeta k m i (hk i) (hm i) r} *
          Real.log (p_ab / P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧
            mulCoord k m ℱ hk hm i ω = alphabetZeta k m i (hk i) (hm i) r})) =
        p_ab * (Real.negMulLog ((1 - (k i : ℝ) * q_a) * (1 - (k i : ℝ) * q_b)) +
          (1 - (k i : ℝ) * q_a) * (1 - (k i : ℝ) * q_b) * Real.log (m i)) := by
      simp_rw [h_zeta_prob]
      set u := (1 - (k i : ℝ) * q_a) * (1 - (k i : ℝ) * q_b)
      have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
      have h_single : (p_ab * (u / (m i : ℝ))) * Real.log (p_ab / (p_ab * (u / (m i : ℝ)))) =
          p_ab * ((Real.negMulLog u + u * Real.log (m i)) / (m i : ℝ)) := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · rw [div_mul_cancel_left₀ hpab _, Real.log_inv, Real.log_div hu0 hm_pos.ne',
            Real.negMulLog_def]
          field_simp
          ring
      simp only [h_single, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [mul_left_comm, mul_div_cancel₀ _ hm_pos.ne']
    have h_eps_prob : ∀ j : Fin (k i),
        P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧
            mulCoord k m ℱ hk hm i ω = alphabetEps k m i (hk i) (hm i) j} =
          p_ab * (if j.val + 1 < k i then
            q_a + q_b - (2 * (k i : ℝ) - ((j.val + 1 : ℕ) : ℝ) + 1) * q_a * q_b
          else q_a + q_b + ((k i : ℝ) * ((k i : ℝ) - 1) / 2 - 1) * q_a * q_b) :=
      fun j ↦ pair_fiber_prob_eps k m ℱ hk hm hne i a b j
    have h_eps : (∑ j : Fin (k i),
        P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧
            mulCoord k m ℱ hk hm i ω = alphabetEps k m i (hk i) (hm i) j} *
          Real.log (p_ab / P₂.real {ω | pairPrefix k m ℱ i ω = (a, b) ∧
            mulCoord k m ℱ hk hm i ω = alphabetEps k m i (hk i) (hm i) j})) =
        p_ab * (Real.negMulLog (q_a + q_b + ((k i : ℝ) * ((k i : ℝ) - 1) / 2 - 1) * q_a * q_b) +
          ∑ e ∈ Finset.Ico 1 (k i),
            Real.negMulLog (q_a + q_b - (2 * (k i : ℝ) - (e : ℝ) + 1) * q_a * q_b)) := by
      simp_rw [h_eps_prob]
      have h_term : ∀ w : ℝ, (p_ab * w) * Real.log (p_ab / (p_ab * w)) =
          p_ab * Real.negMulLog w := fun w ↦ by
        by_cases hw0 : w = 0
        · simp [hw0]
        · rw [div_mul_cancel_left₀ hpab _, Real.log_inv, Real.negMulLog_def]
          ring
      simp_rw [h_term, ← Finset.mul_sum]
      congr 1
      have hlast_mem : (⟨k i - 1, Nat.sub_lt (hk i) zero_lt_one⟩ : Fin (k i)) ∈
          (Finset.univ : Finset (Fin (k i))) := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ hlast_mem]
      have hlast_neg : ¬ ((k i - 1) + 1 < k i) := by omega
      dsimp only
      rw [ite_eq_right hlast_neg]
      have heq_sum : (∑ x ∈ (Finset.univ : Finset (Fin (k i))).erase
            ⟨k i - 1, Nat.sub_lt (hk i) zero_lt_one⟩,
          Real.negMulLog (if x.val + 1 < k i then
            q_a + q_b - (2 * (k i : ℝ) - ((x.val + 1 : ℕ) : ℝ) + 1) * q_a * q_b
          else q_a + q_b + ((k i : ℝ) * ((k i : ℝ) - 1) / 2 - 1) * q_a * q_b)) =
          ∑ e ∈ Finset.Ico 1 (k i),
            Real.negMulLog
              (q_a + q_b - (2 * (k i : ℝ) - (e : ℝ) + 1) * q_a * q_b) := by
        refine Finset.sum_bij (fun j _ ↦ j.val + 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hne' := Finset.ne_of_mem_erase hj
          simp only [Finset.mem_Ico]
          refine ⟨Nat.succ_pos _, ?_⟩
          have : j.val ≠ k i - 1 := fun h ↦ hne' (Fin.ext h)
          omega
        · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
        · intro e he
          simp only [Finset.mem_Ico] at he
          refine ⟨⟨e - 1, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h ↦ by have hval := congrArg Fin.val h; dsimp only at hval; omega,
              Finset.mem_univ _⟩, by dsimp only; omega⟩
        · intro j hj
          have hne' := Finset.ne_of_mem_erase hj
          have hj_lt : j.val + 1 < k i := by
            have : j.val ≠ k i - 1 := fun h ↦ hne' (Fin.ext h)
            omega
          rw [ite_eq_left hj_lt]
      rw [heq_sum]
    rw [h_eps, h_zeta, g_km_apply]
    ring

/-- For every coordinate `i : Fin n`, the conditional entropy difference satisfies
`H(Xᵢ Yᵢ | X_{<i}, Y_{<i}) - H(Xᵢ | X_{<i}) = F_{kᵢ, mᵢ}(μ_{k,m}(i))`. -/
theorem differenceprop (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty) (i : Fin n) :
    condEntropyRVReal (mulCoord k m ℱ hk hm i) (pairPrefix k m ℱ i)
        ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)) -
      condEntropyRVReal (fun x ↦ x.1 i) (prefixTuple k m ℱ i)
        (unifEnlarged k m ℱ hk hm hne) =
      F_km (k i) (m i) (mu_km k m ℱ hk hm hne i) := by
  rw [HFmin k m ℱ hk hm hne i, HF k m ℱ hk hm hne i, F_km_apply]

end EntropyDifferenceSection

end Papers.arxiv_2305_19338
