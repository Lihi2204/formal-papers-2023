module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Unconditionally secure
   ciphers with a short key for a source with unknown statistics", arXiv:2303.15258 (v1),
   https://arxiv.org/abs/2303.15258v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15258.FieldHash

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropically Secure Ciphers for Bounded Min-Entropy ($cipher_{rw-ds}$, Theorem 1)

Formalization of Section 2.2 (Theorem 1, Equation (3)) from Boris Ryabko,
*"Unconditionally secure ciphers with a short key for a source with unknown statistics"*
(`arXiv:2303.15258v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_15258.rwdsCipher`: explicit construction of the symmetric cipher
  $cipher_{rw-ds}$ with $k$-bit secret key for sources of bounded min-entropy.
- `Papers.arxiv_2303_15258.rwdsCipher_isIndistinguishable_of_le`,
  `Papers.arxiv_2303_15258.rwdsCipher_isEntropicallySecure_of_le`,
  `Papers.arxiv_2303_15258.rwdsCipher_isIndistinguishable`,
  `Papers.arxiv_2303_15258.rwdsCipher_isEntropicallySecure`: $\epsilon$-indistinguishability
  and $\epsilon$-entropic security of `rwdsCipher` for all distributions with min-entropy at
  least $h$ (both tight thresholds $n - h + 2 \log_2(1/\epsilon) - 2 \le k$ /
  $n - h + 2 \log_2(1/\epsilon) \le k$ and the Equation (3) threshold $+ 2 \le k$).
- `Papers.arxiv_2303_15258.theorem_1_dodis_smith`: **Theorem 1**.

## Source correspondence

In `main.tex` (`arXiv:2303.15258v1`):
- Theorem 1 and Equation (3) (`\label{maineqv}`, lines 167–175): `rwdsCipher`,
  `rwdsCipher_isEntropicallySecure_of_le`, `rwdsCipher_isIndistinguishable_of_le`,
  `rwdsCipher_isEntropicallySecure`, `rwdsCipher_isIndistinguishable`, `theorem_1_dodis_smith`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15258

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Computability

/-! ### Construction of $cipher_{rw-ds}$ and Proof of Theorem 1 -/

section RwdsCipher

/-- Truncation of a $k$-bit key to its first $n$ bits when $n \le k$. -/
def truncKey {n k : ℕ} (hnk : n ≤ k) (K : Fin k → Bool) (i : Fin n) : Bool :=
  K ⟨i.1, i.2.trans_le hnk⟩

/-- Splitting equivalence `(Fin k → Bool) ≃ (Fin n → Bool) × (Fin (k - n) → Bool)`
when $n \le k$. -/
def splitKeyEquiv {n k : ℕ} (hnk : n ≤ k) :
    (Fin k → Bool) ≃ (Fin n → Bool) × (Fin (k - n) → Bool) where
  toFun K :=
    (truncKey hnk K, fun j ↦ K ⟨n + j.1, by omega⟩)
  invFun ab i :=
    if h : i.1 < n then ab.1 ⟨i.1, h⟩
    else ab.2 ⟨i.1 - n, by omega⟩
  left_inv K := by
    ext i
    dsimp only [truncKey]
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      omega
  right_inv ab := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only [truncKey]
      have hi : i.1 < n := i.2
      simp [hi]
    · dsimp only [truncKey]
      have hnot : ¬ (n + i.1 < n) := by omega
      simp [hnot]

private lemma map_uniformFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have hab : b ≠ e a := fun h ↦ ha (e.injective (by simpa using h.symm))
    simp [hab]

private lemma uniformFintype_prod {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype α).prod (PMF.uniformFintype β) = PMF.uniformFintype (α × β) := by
  ext ⟨a, b⟩
  simp only [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]

private lemma map_fst_prod {α β : Type*} (P : PMF α) (Q : PMF β) :
    (P.prod Q).map Prod.fst = P := by
  classical
  ext a
  rw [PMF.map_apply, tsum_prod']
  simp_rw [PMF.prod_apply]
  have h1 : ∀ x : α, (∑' y : β, if a = x then P x * Q y else 0) = if a = x then P x else 0 := by
    intro x
    by_cases h : a = x
    · simp only [h, ↓reduceIte]
      rw [ENNReal.tsum_mul_left, Q.tsum_coe, mul_one]
    · simp only [h, ↓reduceIte, tsum_zero]
  simp_rw [h1]
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [hx.symm]

private lemma map_truncKey_uniformFintype {n k : ℕ} (hnk : n ≤ k) :
    (PMF.uniformFintype (Fin k → Bool)).map (truncKey hnk) =
      PMF.uniformFintype (Fin n → Bool) := by
  have hcomp : truncKey hnk = Prod.fst ∘ (splitKeyEquiv hnk) := rfl
  rw [hcomp, ← PMF.map_comp, map_uniformFintype_equiv (splitKeyEquiv hnk),
    ← uniformFintype_prod, map_fst_prod]

private lemma bind_map_prod_eq_prod {α β γ : Type*} (P : PMF α) (Q : PMF β) (f : α → γ) :
    (P.bind fun a ↦ Q.map fun b ↦ (f a, b)) = (P.map f).prod Q := by
  ext ⟨c, b⟩
  rw [PMF.bind_apply, PMF.prod_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ ?_
  rw [PMF.map_apply, tsum_eq_single b]
  · by_cases h : c = f a <;> simp [h]
  · intro b' hb'
    have hne : (c, b) ≠ (f a, b') := fun h ↦ hb' (Prod.ext_iff.mp h).2.symm
    simp [hne]

private lemma map_prod_eq_bind_map {α β γ : Type*} (P : PMF α) (Q : PMF β) (g : α × β → γ) :
    (P.prod Q).map g = P.bind (fun a ↦ Q.map (fun b ↦ g (a, b))) := by
  ext c
  rw [PMF.map_apply, PMF.bind_apply, tsum_prod']
  refine tsum_congr fun a ↦ ?_
  rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rw [PMF.prod_apply]
  split_ifs <;> simp

private lemma bind_prod_eq_bind_bind {α β γ : Type*} (P : PMF α) (Q : PMF β)
    (f : α × β → PMF γ) :
    (P.prod Q).bind f = P.bind (fun a ↦ Q.bind (fun b ↦ f (a, b))) := by
  ext c
  rw [PMF.bind_apply, PMF.bind_apply, tsum_prod']
  refine tsum_congr fun a ↦ ?_
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rw [PMF.prod_apply, mul_assoc]

/-- The Russell–Wang / Dodis–Smith symmetric cipher $cipher_{rw-ds}$ (`main.tex`, Section 2.2,
Theorem 1, lines 167–175) for $n$-bit messages ($n > 0$) and a $k$-bit secret key:
- For $k \le n$, it encrypts $m \in \{0,1\}^n$ with key $K \in \{0,1\}^k$ and uniform random seed
  $r \in \{0,1\}^n$ via the finite-field 2-universal hash
  $(m + r \cdot \iota(K), r) \in \{0,1\}^{2n}$.
- For $n < k$, it encrypts $m \in \{0,1\}^n$ via the one-time pad
  $(m \oplus K|_{1..n}, r) \in \{0,1\}^{2n}$. -/
def rwdsCipher (n k : ℕ) (hn : 0 < n) : SymmetricCipher n k (2 * n) :=
  if hkn : k ≤ n then
    { enc := fun m K ↦
        (PMF.uniformFintype (Fin n → Bool)).map fun r ↦
          pairWordEquiv n (rwdsFieldHash n k hn r (m, K), r)
      dec := fun w K ↦
        let cr := (pairWordEquiv n).symm w
        rwdsFieldUnhash n k hn cr.2 cr.1 K
      dec_enc := by
        intro m K w hw
        rw [PMF.mem_support_map_iff] at hw
        obtain ⟨r, _, rfl⟩ := hw
        simp }
  else
    have hnk : n ≤ k := Nat.le_of_not_le hkn
    { enc := fun m K ↦
        (PMF.uniformFintype (Fin n → Bool)).map fun r ↦
          pairWordEquiv n (xorWord m (truncKey hnk K), r)
      dec := fun w K ↦
        let cr := (pairWordEquiv n).symm w
        xorWord cr.1 (truncKey hnk K)
      dec_enc := by
        intro m K w hw
        rw [PMF.mem_support_map_iff] at hw
        obtain ⟨r, _, rfl⟩ := hw
        simp }

/-- When $n < k$, the induced randomized ciphertext map of `rwdsCipher n k hn` is identically
the uniform distribution on `Fin (2 * n) → Bool` for every message $m$. -/
theorem rwdsCipher_toRandomMap_of_gt {n k : ℕ} (hn : 0 < n) (hkn : ¬ k ≤ n)
    (m : Fin n → Bool) :
    (rwdsCipher n k hn).toRandomMap m = PMF.uniformFintype (Fin (2 * n) → Bool) := by
  have hnk : n ≤ k := Nat.le_of_not_le hkn
  rw [SymmetricCipher.toRandomMap_apply]
  have henc : (rwdsCipher n k hn).enc m =
      fun K ↦ (PMF.uniformFintype (Fin n → Bool)).map fun r ↦
        pairWordEquiv n (xorWord m (truncKey hnk K), r) := by
    simp [rwdsCipher, hkn]
  rw [henc]
  have hxor : ((PMF.uniformFintype (Fin k → Bool)).map fun K ↦ xorWord m (truncKey hnk K)) =
      PMF.uniformFintype (Fin n → Bool) := by
    have hcomp : (fun K : Fin k → Bool ↦ xorWord m (truncKey hnk K)) =
        ⇑(xorWordLeftEquiv m) ∘ truncKey hnk := by
      ext K
      simp
    rw [hcomp, ← PMF.map_comp, map_truncKey_uniformFintype hnk,
      map_uniformFintype_equiv (xorWordLeftEquiv m)]
  have hbind :
      ((PMF.uniformFintype (Fin k → Bool)).bind fun K ↦
        (PMF.uniformFintype (Fin n → Bool)).map fun r ↦
          pairWordEquiv n (xorWord m (truncKey hnk K), r)) =
      (((PMF.uniformFintype (Fin k → Bool)).map fun K ↦ xorWord m (truncKey hnk K)).prod
        (PMF.uniformFintype (Fin n → Bool))).map (pairWordEquiv n) := by
    rw [← bind_map_prod_eq_prod, PMF.map_bind]
    refine congrArg _ (funext fun K ↦ ?_)
    rw [PMF.map_comp]
    rfl
  rw [hbind, hxor, uniformFintype_prod, map_uniformFintype_equiv (pairWordEquiv n)]

/-- When $k \le n$, for any source $p : \mathrm{PMF}(\mathrm{Fin}\ n \to \mathrm{Bool})$,
the ciphertext distribution `p.bind (rwdsCipher n k hn).toRandomMap` equals the pushforward of
the joint hash extractor distribution under `pairWordEquiv n`. -/
theorem bind_rwdsCipher_toRandomMap_of_le {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (p : PMF (Fin n → Bool)) :
    p.bind (rwdsCipher n k hn).toRandomMap =
      (extractorJointPMF (hashExtractor (rwdsFieldHash n k hn))
        (p.prod (PMF.uniformFintype (Fin k → Bool)))).map (pairWordEquiv n) := by
  rw [extractorJointPMF_def, PMF.map_comp, map_prod_eq_bind_map, bind_prod_eq_bind_bind]
  refine congrArg (p.bind ·) (funext fun m ↦ ?_)
  rw [SymmetricCipher.toRandomMap_apply]
  refine congrArg ((PMF.uniformFintype (Fin k → Bool)).bind ·) (funext fun K ↦ ?_)
  simp [rwdsCipher, hkn, hashExtractor_apply]

/-- Collision probability of
$p.\mathrm{prod}\ (\mathrm{PMF.uniformFintype}(\mathrm{Fin}\ k \to \mathrm{Bool}))$
equals $\mathrm{pmfCollisionProb}\ p \cdot 2^{-k}$. -/
theorem pmfCollisionProb_prod_uniform (n k : ℕ) (p : PMF (Fin n → Bool)) :
    pmfCollisionProb (p.prod (PMF.uniformFintype (Fin k → Bool))) =
      pmfCollisionProb p * (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [pmfCollisionProb_def, Fintype.sum_prod_type]
  have hterm : ∀ (m : Fin n → Bool) (K : Fin k → Bool),
      ((p.prod (PMF.uniformFintype (Fin k → Bool))) (m, K)).toReal ^ 2 =
        (p m).toReal ^ 2 * ((PMF.uniformFintype (Fin k → Bool) K).toReal ^ 2) := by
    intro m K
    rw [PMF.prod_apply, ENNReal.toReal_mul, mul_pow]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← pmfCollisionProb_def,
    pmfCollisionProb_uniformFintype]
  congr 1
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.rpow_neg zero_le_two, Real.rpow_natCast]

private lemma two_rpow_sub_le_sq_of_le {n k : ℕ} {h ε c : ℝ} (hε : 0 < ε)
    (hk : (n : ℝ) - h + 2 * Real.logb 2 (1 / ε) + c ≤ (k : ℝ)) :
    (2 : ℝ) ^ ((n : ℝ) - h - (k : ℝ)) ≤ (2 : ℝ) ^ (-c) * ε ^ 2 := by
  have hexp : (n : ℝ) - h - (k : ℝ) ≤ -2 * Real.logb 2 (1 / ε) - c := by linarith
  have h1 : (2 : ℝ) ^ ((n : ℝ) - h - (k : ℝ)) ≤ (2 : ℝ) ^ (-2 * Real.logb 2 (1 / ε) - c) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have h2 : (2 : ℝ) ^ (-2 * Real.logb 2 (1 / ε) - c) = (2 : ℝ) ^ (-c) * ε ^ 2 := by
    have hlog : (2 : ℝ) ^ (Real.logb 2 (1 / ε)) = 1 / ε :=
      Real.rpow_logb (b := 2) zero_lt_two (by norm_num) (one_div_pos.mpr hε)
    have hmul : -2 * Real.logb 2 (1 / ε) - c = (-c) + Real.logb 2 (1 / ε) * (-2) := by ring
    rw [hmul, Real.rpow_add zero_lt_two, Real.rpow_mul zero_le_two, hlog]
    have hpow : (1 / ε) ^ (-2 : ℝ) = ε ^ 2 := by
      rw [one_div, Real.inv_rpow hε.le, Real.rpow_neg (by positivity), inv_inv]
      norm_cast
    rw [hpow]
  exact h1.trans_eq h2

/-- Tight $\epsilon$-indistinguishability bound for `rwdsCipher n k hn`: holds whenever
$(n : \mathbb{R}) - h + 2 \log_2(1/\epsilon) - 2 \le k$. -/
theorem rwdsCipher_isIndistinguishable_of_le {n k : ℕ} (hn : 0 < n) {h ε : ℝ} (hε : 0 < ε)
    (hk : (n : ℝ) - h + 2 * Real.logb 2 (1 / ε) - 2 ≤ (k : ℝ)) :
    IsIndistinguishable ε {p : PMF (Fin n → Bool) | h ≤ pmfMinEntropyBits p}
      (rwdsCipher n k hn).toRandomMap := by
  by_cases hkn : k ≤ n
  · rw [isIndistinguishable_iff]
    refine ⟨PMF.uniformFintype (Fin (2 * n) → Bool), fun p hp ↦ ?_⟩
    have hp_src : IsMinEntropySource h p := (isMinEntropySource_iff h p).mpr hp
    rw [bind_rwdsCipher_toRandomMap_of_le hn hkn p,
      ← map_uniformFintype_equiv (pairWordEquiv n), statisticalDistance_map_equiv]
    refine (statisticalDistance_uniformFintype_le_half_sqrt _).trans ?_
    have hH := isUniversalHashFamily_rwdsFieldHash hn hkn
    have hcoll := pmfCollisionProb_extractorJointPMF_hashExtractor_le hH
      (p.prod (PMF.uniformFintype (Fin k → Bool)))
    have hcardV : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Real.rpow_natCast]
    have hcardP : (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) =
        (Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    have hV_ne : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hpow2 : (2 : ℝ) ^ (-(-2 : ℝ)) = 4 := by norm_num
    have hinside :
        (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) *
          pmfCollisionProb (extractorJointPMF (hashExtractor (rwdsFieldHash n k hn))
            (p.prod (PMF.uniformFintype (Fin k → Bool)))) - 1 ≤ (2 * ε) ^ 2 := by
      calc
        (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) *
            pmfCollisionProb (extractorJointPMF (hashExtractor (rwdsFieldHash n k hn))
              (p.prod (PMF.uniformFintype (Fin k → Bool)))) - 1
            ≤ (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) *
                ((1 + ((Fintype.card (Fin n → Bool) : ℝ) - 1) *
                  pmfCollisionProb (p.prod (PMF.uniformFintype (Fin k → Bool)))) /
                ((Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ))) - 1 := by
              have hpos : (0 : ℝ) ≤ Fintype.card ((Fin n → Bool) × (Fin n → Bool)) :=
                Nat.cast_nonneg _
              linarith [mul_le_mul_of_nonneg_left hcoll hpos]
        _ = ((Fintype.card (Fin n → Bool) : ℝ) - 1) *
              pmfCollisionProb (p.prod (PMF.uniformFintype (Fin k → Bool))) := by
              rw [hcardP]
              field_simp
              ring
        _ ≤ (Fintype.card (Fin n → Bool) : ℝ) *
              pmfCollisionProb (p.prod (PMF.uniformFintype (Fin k → Bool))) := by
              nlinarith [pmfCollisionProb_nonneg (p.prod (PMF.uniformFintype (Fin k → Bool)))]
        _ = (2 : ℝ) ^ (n : ℝ) * (pmfCollisionProb p * (2 : ℝ) ^ (-(k : ℝ))) := by
              rw [hcardV, pmfCollisionProb_prod_uniform]
        _ ≤ (2 : ℝ) ^ (n : ℝ) * ((2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-(k : ℝ))) := by
              have hp_le : pmfCollisionProb p ≤ (2 : ℝ) ^ (-h) :=
                hp_src.pmfCollisionProb_le
              gcongr
        _ = (2 : ℝ) ^ ((n : ℝ) - h - (k : ℝ)) := by
              rw [← mul_assoc, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
              congr 1
        _ ≤ (2 : ℝ) ^ (-(-2 : ℝ)) * ε ^ 2 := two_rpow_sub_le_sq_of_le hε hk
        _ = (2 * ε) ^ 2 := by
              rw [hpow2]
              ring
    calc
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) *
          pmfCollisionProb (extractorJointPMF (hashExtractor (rwdsFieldHash n k hn))
            (p.prod (PMF.uniformFintype (Fin k → Bool)))) - 1)
          ≤ (1 / 2 : ℝ) * Real.sqrt ((2 * ε) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside) (by norm_num)
      _ = ε := by
            rw [Real.sqrt_sq (by linarith)]
            ring
  · have hconst : (rwdsCipher n k hn).toRandomMap =
        fun _ ↦ PMF.uniformFintype (Fin (2 * n) → Bool) := by
      ext m w
      rw [rwdsCipher_toRandomMap_of_gt hn hkn m]
    rw [hconst]
    exact (isIndistinguishable_zero_of_const _ _).mono Set.Subset.rfl hε.le

/-- **Theorem 1 ($\epsilon$-indistinguishability of $cipher_{rw-ds}$)**: for any $n > 0$,
$h \in \mathbb{R}$, $\epsilon > 0$, and $k \in \mathbb{N}$ satisfying
$(n : \mathbb{R}) - h + 2 \log_2(1/\epsilon) + 2 \le k$, `rwdsCipher n k hn` is
$\epsilon$-indistinguishable on the family of all probability distributions on $\{0,1\}^n$
with min-entropy at least $h$. -/
theorem rwdsCipher_isIndistinguishable {n k : ℕ} (hn : 0 < n) {h ε : ℝ} (hε : 0 < ε)
    (hk : (n : ℝ) - h + 2 * Real.logb 2 (1 / ε) + 2 ≤ (k : ℝ)) :
    IsIndistinguishable ε {p : PMF (Fin n → Bool) | h ≤ pmfMinEntropyBits p}
      (rwdsCipher n k hn).toRandomMap :=
  rwdsCipher_isIndistinguishable_of_le hn hε (by linarith)

private lemma sq_sum_mul_le_sum_sq_of_sum_le_one {ι : Type*} (s : Finset ι)
    (a x : ι → ℝ) (ha_nonneg : ∀ i ∈ s, 0 ≤ a i) (ha_le_one : ∀ i ∈ s, a i ≤ 1)
    (hsum : ∑ i ∈ s, a i ≤ 1) :
    (∑ i ∈ s, a i * x i) ^ 2 ≤ ∑ i ∈ s, x i ^ 2 := by
  have h1 : ∀ i ∈ s, a i * x i = Real.sqrt (a i) * (Real.sqrt (a i) * x i) := by
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (ha_nonneg i hi)]
  calc
    (∑ i ∈ s, a i * x i) ^ 2
        = (∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * x i)) ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl h1
    _ ≤ (∑ i ∈ s, Real.sqrt (a i) ^ 2) * ∑ i ∈ s, (Real.sqrt (a i) * x i) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (a i))
            (fun i ↦ Real.sqrt (a i) * x i)
    _ = (∑ i ∈ s, a i) * ∑ i ∈ s, a i * x i ^ 2 := by
          congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha_nonneg i hi)
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [mul_pow, Real.sq_sqrt (ha_nonneg i hi)]
    _ ≤ 1 * ∑ i ∈ s, 1 * x i ^ 2 := by
          refine mul_le_mul hsum (Finset.sum_le_sum fun i hi ↦ ?_)
            (Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha_nonneg i hi) (sq_nonneg _)) zero_le_one
          exact mul_le_mul_of_nonneg_right (ha_le_one i hi) (sq_nonneg _)
    _ = ∑ i ∈ s, x i ^ 2 := by simp

private lemma sum_toReal_finset_le_one {α : Type*} (q : PMF α) (s : Finset α) :
    ∑ w ∈ s, (q w).toReal ≤ 1 := by
  have hne : ∀ w ∈ s, q w ≠ ⊤ := fun w _ ↦ q.apply_ne_top w
  rw [← ENNReal.toReal_sum hne]
  have hle : (∑ w ∈ s, q w) ≤ 1 := by
    rw [← q.tsum_coe]
    exact sum_le_tsum s
  exact ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Tight $\epsilon$-entropic security bound for `rwdsCipher n k hn`: holds whenever
$(n : \mathbb{R}) - h + 2 \log_2(1/\epsilon) \le k$. -/
theorem rwdsCipher_isEntropicallySecure_of_le {n k : ℕ} (hn : 0 < n) {h ε : ℝ} (hε : 0 < ε)
    (hk : (n : ℝ) - h + 2 * Real.logb 2 (1 / ε) ≤ (k : ℝ)) :
    IsEntropicallySecure ε {p : PMF (Fin n → Bool) | h ≤ pmfMinEntropyBits p}
      (rwdsCipher n k hn).toRandomMap := by
  classical
  by_cases hkn : k ≤ n
  · rw [isEntropicallySecure_iff]
    intro p hp
    have hp_src : IsMinEntropySource h p := (isMinEntropySource_iff h p).mpr hp
    rw [hidesAllFunctions_iff]
    intro A
    let G := PMF.uniformFintype (Fin (2 * n) → Bool)
    refine ⟨G.bind A, fun f ↦ ?_⟩
    let W₀ : Finset (List Bool) := Finset.univ.image f
    let H := rwdsFieldHash n k hn
    have hH : IsUniversalHashFamily H := isUniversalHashFamily_rwdsFieldHash hn hkn
    let U := (Fin n → Bool) × (Fin k → Bool)
    let g : List Bool → U → ℝ := fun w mk ↦
      if f mk.1 = w then (p mk.1).toReal * ((Fintype.card (Fin k → Bool) : ℝ)⁻¹) else 0
    have hY_apply : ∀ (m : Fin n → Bool) (r c : Fin n → Bool),
        ((rwdsCipher n k hn).toRandomMap m (pairWordEquiv n (c, r))).toReal =
          (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
            ((Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
              ∑ K : Fin k → Bool, if H r (m, K) = c then (1 : ℝ) else 0) := by
      intro m r c
      have hbm := bind_rwdsCipher_toRandomMap_of_le hn hkn (PMF.pure m)
      have hpure : (PMF.pure m).bind (rwdsCipher n k hn).toRandomMap =
          (rwdsCipher n k hn).toRandomMap m := PMF.pure_bind m _
      rw [hpure] at hbm
      rw [hbm]
      have hmap : ((extractorJointPMF (hashExtractor H)
          ((PMF.pure m).prod (PMF.uniformFintype (Fin k → Bool)))).map (pairWordEquiv n)
            (pairWordEquiv n (c, r))) =
          extractorJointPMF (hashExtractor H)
            ((PMF.pure m).prod (PMF.uniformFintype (Fin k → Bool))) (c, r) := by
        rw [PMF.map_apply, tsum_eq_single (c, r)]
        · simp
        · intro x hx
          have hne : pairWordEquiv n (c, r) ≠ pairWordEquiv n x :=
            (pairWordEquiv n).injective.ne hx.symm
          simp [hne]
      rw [hmap, extractorJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, mul_comm]
      congr 1
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun u _ ↦ by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top)]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
      · simp only [PMF.prod_apply, PMF.pure_apply, ↓reduceIte, one_mul,
          PMF.uniformFintype_apply, hashExtractor_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        by_cases hHrc : H r (m, K) = c
        · simp [hHrc]
        · have hne : c ≠ H r (m, K) := Ne.symm hHrc
          simp [hHrc, hne]
      · intro m' _ hm'
        simp [PMF.prod_apply, PMF.pure_apply, hm']
      · simp
    let X : (Fin n → Bool) × (Fin n → Bool) → List Bool → ℝ := fun cr w ↦
      (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
        (∑ u : U, if H cr.2 u = cr.1 then g w u else 0) -
      ((Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ))⁻¹ *
        ∑ u : U, g w u
    have hdiff_eq :
        advGuessProb p (rwdsCipher n k hn).toRandomMap A f - simGuessProb p (G.bind A) f =
          ∑ cr : (Fin n → Bool) × (Fin n → Bool),
            ∑ w ∈ W₀, (A (pairWordEquiv n cr) w).toReal * X cr w := by
      rw [advGuessProb_eq_sum_sum, simGuessProb_bind_eq, ← Finset.sum_sub_distrib]
      trans ∑ m : Fin n → Bool, ∑ cr : (Fin n → Bool) × (Fin n → Bool),
          (p m).toReal *
            (((rwdsCipher n k hn).toRandomMap m (pairWordEquiv n cr)).toReal -
              (G (pairWordEquiv n cr)).toReal) *
            (A (pairWordEquiv n cr) (f m)).toReal
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← (pairWordEquiv n).sum_comp, ← (pairWordEquiv n).sum_comp,
          ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun cr _ ↦ ?_
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ⟨c, r⟩ _ ↦ ?_
        have hG : (G (pairWordEquiv n (c, r))).toReal =
            ((Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ))⁻¹ := by
          have hcard2n : Fintype.card (Fin (2 * n) → Bool) =
              Fintype.card (Fin n → Bool) * Fintype.card (Fin n → Bool) := by
            rw [← Fintype.card_prod, Fintype.card_congr (pairWordEquiv n)]
          simp [G, PMF.uniformFintype_apply, hcard2n, Nat.cast_mul]
        have hsum_w :
            (∑ m : Fin n → Bool,
              (p m).toReal *
                (((rwdsCipher n k hn).toRandomMap m (pairWordEquiv n (c, r))).toReal -
                  (G (pairWordEquiv n (c, r))).toReal) *
                (A (pairWordEquiv n (c, r)) (f m)).toReal) =
            ∑ w ∈ W₀, (A (pairWordEquiv n (c, r)) w).toReal *
              ∑ m : Fin n → Bool,
                if f m = w then
                  (p m).toReal *
                    (((rwdsCipher n k hn).toRandomMap m (pairWordEquiv n (c, r))).toReal -
                      (G (pairWordEquiv n (c, r))).toReal)
                else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_eq_single (f m)]
          · simp [mul_comm]
          · intro w _ hwm
            simp [hwm.symm]
          · intro hnot
            exact False.elim (hnot (Finset.mem_image_of_mem f (Finset.mem_univ m)))
        rw [hsum_w]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        congr 1
        simp only [X, g, hG, hY_apply]
        have h1 :
            (∑ u : U, if H r u = c then
              (if f u.1 = w then (p u.1).toReal * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ else 0)
            else 0) =
            ∑ m : Fin n → Bool,
              if f m = w then
                (p m).toReal *
                  ((Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
                    ∑ K : Fin k → Bool, if H r (m, K) = c then (1 : ℝ) else 0)
              else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hfm : f m = w
          · simp only [hfm, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            split_ifs <;> ring
          · simp [hfm]
        have h2 :
            (∑ u : U,
              if f u.1 = w then (p u.1).toReal * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ else 0) =
            ∑ m : Fin n → Bool, if f m = w then (p m).toReal else 0 := by
          have hK_ne : (Fintype.card (Fin k → Bool) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hfm : f m = w
          · simp only [hfm, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp
          · simp [hfm]
        rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> ring
    rw [hdiff_eq]
    have hsq_bound :
        (∑ cr : (Fin n → Bool) × (Fin n → Bool),
          ∑ w ∈ W₀, (A (pairWordEquiv n cr) w).toReal * X cr w) ^ 2 ≤ ε ^ 2 := by
      calc
        (∑ cr : (Fin n → Bool) × (Fin n → Bool),
            ∑ w ∈ W₀, (A (pairWordEquiv n cr) w).toReal * X cr w) ^ 2
            = (∑ cr : (Fin n → Bool) × (Fin n → Bool),
                (1 : ℝ) * (∑ w ∈ W₀, (A (pairWordEquiv n cr) w).toReal * X cr w)) ^ 2 := by
              simp
        _ ≤ (∑ _cr : (Fin n → Bool) × (Fin n → Bool), (1 : ℝ) ^ 2) *
              ∑ cr : (Fin n → Bool) × (Fin n → Bool),
                (∑ w ∈ W₀, (A (pairWordEquiv n cr) w).toReal * X cr w) ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ ((Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ)) *
              ∑ cr : (Fin n → Bool) × (Fin n → Bool), ∑ w ∈ W₀, (X cr w) ^ 2 := by
              have hcardP : (∑ _cr : (Fin n → Bool) × (Fin n → Bool), (1 : ℝ) ^ 2) =
                  (Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ) := by
                simp [Fintype.card_prod]
              rw [hcardP]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun cr _ ↦ ?_) (by positivity)
              refine sq_sum_mul_le_sum_sq_of_sum_le_one W₀
                (fun w ↦ (A (pairWordEquiv n cr) w).toReal) (fun w ↦ X cr w)
                (fun w _ ↦ ENNReal.toReal_nonneg)
                (fun w _ ↦ ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ w))
                (sum_toReal_finset_le_one (A (pairWordEquiv n cr)) W₀)
        _ = ((Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ)) *
              ∑ w ∈ W₀, ∑ r : Fin n → Bool, ∑ c : Fin n → Bool, (X (c, r) w) ^ 2 := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ ≤ ((Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card (Fin n → Bool) : ℝ)) *
              ∑ w ∈ W₀, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * ∑ u : U, (g w u) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (by positivity)
              exact weighted_variance_le_of_isUniversalHashFamily hH (fun u ↦ by
                dsimp only [g]
                split_ifs <;> positivity)
        _ = (Fintype.card (Fin n → Bool) : ℝ) * ∑ u : U, ∑ w ∈ W₀, (g w u) ^ 2 := by
              have hV_ne : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              rw [← Finset.mul_sum, ← mul_assoc]
              have hmulV : (Fintype.card (Fin n → Bool) : ℝ) *
                  (Fintype.card (Fin n → Bool) : ℝ) *
                  (Fintype.card (Fin n → Bool) : ℝ)⁻¹ =
                  (Fintype.card (Fin n → Bool) : ℝ) := by field_simp
              rw [hmulV, Finset.sum_comm]
        _ = (2 : ℝ) ^ (n : ℝ) * (pmfCollisionProb p * (2 : ℝ) ^ (-(k : ℝ))) := by
              have hcardV : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
                rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
                  Nat.cast_ofNat, Real.rpow_natCast]
              rw [hcardV]
              congr 1
              have hgw : ∀ u : U,
                  (∑ w ∈ W₀, (g w u) ^ 2) =
                    (p u.1).toReal ^ 2 * ((Fintype.card (Fin k → Bool) : ℝ)⁻¹) ^ 2 := by
                intro u
                rw [Finset.sum_eq_single (f u.1)]
                · simp [g, mul_pow]
                · intro w _ hwu
                  simp [g, hwu.symm]
                · intro hnot
                  exact False.elim (hnot (Finset.mem_image_of_mem f (Finset.mem_univ u.1)))
              simp_rw [hgw]
              rw [Fintype.sum_prod_type]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← pmfCollisionProb_def,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              congr 1
              have hK_ne : (Fintype.card (Fin k → Bool) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              have hK_eq : (Fintype.card (Fin k → Bool) : ℝ) *
                  ((Fintype.card (Fin k → Bool) : ℝ)⁻¹) ^ 2 =
                  (Fintype.card (Fin k → Bool) : ℝ)⁻¹ := by field_simp
              rw [hK_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
                Nat.cast_ofNat, Real.rpow_neg zero_le_two, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) - h - (k : ℝ)) := by
              have hp_le : pmfCollisionProb p ≤ (2 : ℝ) ^ (-h) :=
                hp_src.pmfCollisionProb_le
              calc
                (2 : ℝ) ^ (n : ℝ) * (pmfCollisionProb p * (2 : ℝ) ^ (-(k : ℝ)))
                    ≤ (2 : ℝ) ^ (n : ℝ) * ((2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-(k : ℝ))) := by
                      gcongr
                _ = (2 : ℝ) ^ ((n : ℝ) - h - (k : ℝ)) := by
                      rw [← mul_assoc, ← Real.rpow_add zero_lt_two,
                        ← Real.rpow_add zero_lt_two]
                      congr 1
        _ ≤ (2 : ℝ) ^ (-(0 : ℝ)) * ε ^ 2 :=
              two_rpow_sub_le_sq_of_le hε (c := 0) (by linarith)
        _ = ε ^ 2 := by simp
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_bound hε.le)
  · rw [isEntropicallySecure_iff]
    intro p _
    have hconst : (rwdsCipher n k hn).toRandomMap =
        fun _ ↦ PMF.uniformFintype (Fin (2 * n) → Bool) := by
      ext m w
      rw [rwdsCipher_toRandomMap_of_gt hn hkn m]
    rw [hconst]
    exact (hidesAllFunctions_zero_of_const p _).mono hε.le

/-- **Theorem 1 ($\epsilon$-entropic security of $cipher_{rw-ds}$)**: for any $n > 0$,
$h \in \mathbb{R}$, $\epsilon > 0$, and $k \in \mathbb{N}$ satisfying
$(n : \mathbb{R}) - h + 2 \log_2(1/\epsilon) + 2 \le k$, `rwdsCipher n k hn` is
$\epsilon$-entropically secure on the family of all probability distributions on $\{0,1\}^n$
with min-entropy at least $h$. -/
theorem rwdsCipher_isEntropicallySecure {n k : ℕ} (hn : 0 < n) {h ε : ℝ} (hε : 0 < ε)
    (hk : (n : ℝ) - h + 2 * Real.logb 2 (1 / ε) + 2 ≤ (k : ℝ)) :
    IsEntropicallySecure ε {p : PMF (Fin n → Bool) | h ≤ pmfMinEntropyBits p}
      (rwdsCipher n k hn).toRandomMap :=
  rwdsCipher_isEntropicallySecure_of_le hn hε (by linarith)

/-- **Theorem 1** (`main.tex`, Section 2.2, Equation (3), lines 167–175):
let $p$ be a probability distribution on $\{0,1\}^n$ ($n > 0$) whose min-entropy is at least
$h$, and let $\epsilon > 0$. Then `rwdsCipher n k hn` with key length
$k = \lceil n - h + 2 \log_2(1/\epsilon) + 2 \rceil_+$ is an $\epsilon$-entropically secure
(and $\epsilon$-indistinguishable) cipher with a $k$-bit secret key. -/
theorem theorem_1_dodis_smith {n : ℕ} (hn : 0 < n) {h ε : ℝ}
    (hε : 0 < ε) (p : PMF (Fin n → Bool)) (hp : h ≤ pmfMinEntropyBits p) :
    let k : ℕ := ⌈(n : ℝ) - h + 2 * Real.logb 2 (1 / ε) + 2⌉₊
    IsEntropicallySecure ε {p} (rwdsCipher n k hn).toRandomMap ∧
      IsIndistinguishable ε {p} (rwdsCipher n k hn).toRandomMap := by
  dsimp only
  set k : ℕ := ⌈(n : ℝ) - h + 2 * Real.logb 2 (1 / ε) + 2⌉₊
  have hk : (n : ℝ) - h + 2 * Real.logb 2 (1 / ε) + 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hsub : ({p} : Set (PMF (Fin n → Bool))) ⊆
      {q : PMF (Fin n → Bool) | h ≤ pmfMinEntropyBits q} := by
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact hp
  exact ⟨(rwdsCipher_isEntropicallySecure hn hε hk).mono hsub le_rfl,
    (rwdsCipher_isIndistinguishable hn hε hk).mono hsub le_rfl⟩

end RwdsCipher

end Papers.arxiv_2303_15258
