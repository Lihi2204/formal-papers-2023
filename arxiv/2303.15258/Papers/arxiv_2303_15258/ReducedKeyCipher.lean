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

public import Papers.arxiv_2303_15258.MinEntropyCipher

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropically Secure Cipher with Reduced Secret Key ($cipher_{c\&r}$, Theorem 2)

Formalization of Section 2.3 (Theorem 2, Equation (4), and the worked $n = 2$
compression-and-randomization example) from Boris Ryabko, *"Unconditionally secure ciphers with a
short key for a source with unknown statistics"* (`arXiv:2303.15258v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_15258.advGuessProb_compressAndRandomizeCipher`,
  `Papers.arxiv_2303_15258.simGuessProb_transformedPMF`: reduction of adversary and simulator
  guessing probabilities under `compressAndRandomizeCipher B E` to the transformed distribution
  $\pi_p = B.\mathrm{transformedPMF}\ p$ and lifted function $f \circ \phi^{-1}$.
- `Papers.arxiv_2303_15258.compressAndRandomizeCipher_isEntropicallySecure`,
  `Papers.arxiv_2303_15258.compressAndRandomizeCipher_isIndistinguishable`: general security
  transfer across `RandomizedBloatMap`.
- `Papers.arxiv_2303_15258.theorem_2_compress_and_randomize`,
  `Papers.arxiv_2303_15258.compressAndRandomizeCipher_rwds_isEntropicallySecure_of_le`,
  `Papers.arxiv_2303_15258.compressAndRandomizeCipher_rwds_isIndistinguishable_of_le`:
  **Theorem 2**, parts (i) and (ii), together with the tight key-length versions.
- `Papers.arxiv_2303_15258.example2Dist`, `Papers.arxiv_2303_15258.example2BloatMap`,
  `Papers.arxiv_2303_15258.pmfMinEntropyBits_example2Dist`,
  `Papers.arxiv_2303_15258.transformedPMF_example2Dist`,
  `Papers.arxiv_2303_15258.pmfMinEntropyBits_transformedPMF_example2Dist`,
  `Papers.arxiv_2303_15258.example2_deficit_eq_zero`,
  `Papers.arxiv_2303_15258.theorem_2_example2_witness`: worked $n = 2$ example in Section 2.3
  and non-vacuity witness for Theorem 2.

## Source correspondence

In `main.tex` (`arXiv:2303.15258v1`):
- Theorem 2 and Equation (4) (`\label{th2}`, lines 197–207):
  `compressAndRandomizeCipher_isEntropicallySecure`,
  `compressAndRandomizeCipher_isIndistinguishable`, `theorem_2_compress_and_randomize`,
  `compressAndRandomizeCipher_rwds_isEntropicallySecure_of_le`,
  `compressAndRandomizeCipher_rwds_isIndistinguishable_of_le`.
- Section 2.3 worked $n = 2$ example (lines 211–213): `example2Dist`, `example2BloatMap`,
  `pmfMinEntropyBits_example2Dist`, `transformedPMF_example2Dist`,
  `pmfMinEntropyBits_transformedPMF_example2Dist`, `example2_deficit_eq_zero`,
  `theorem_2_example2_witness`.

## Formalization Notes

None (note `main.tex:211` has a typographical slip writing `10 -> {100, 101}` for
`01 -> {100, 101}`; see `example2BloatWeight`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15258

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Computability

/-! ### Section 2.3: Proof of Theorem 2 ($cipher_{c\&r}$) -/

section Theorem2

variable {n nStar k m : ℕ}

/-- Key identity connecting `advGuessProb` on `compressAndRandomizeCipher B E` for a function
$f : \{0,1\}^n \to \{0,1\}^*$ and source $p$ to `advGuessProb` on `E` for the lifted function
$f \circ \phi^{-1} : \{0,1\}^{n^*} \to \{0,1\}^*$ and transformed distribution $\pi_p$. -/
theorem advGuessProb_compressAndRandomizeCipher (B : RandomizedBloatMap n nStar)
    (E : SymmetricCipher nStar k m) (p : PMF (Fin n → Bool))
    (A : (Fin m → Bool) → PMF (List Bool)) (f : (Fin n → Bool) → List Bool) :
    advGuessProb p (compressAndRandomizeCipher B E).toRandomMap A f =
      advGuessProb (B.transformedPMF p) E.toRandomMap A (f ∘ B.φInv) := by
  rw [advGuessProb_def, advGuessProb_def, compressAndRandomizeCipher_toRandomMap]
  have hpi : ∀ v : Fin nStar → Bool,
      (B.transformedPMF p v).toReal =
        ∑ u : Fin n → Bool, (p u).toReal * (B.φ u v).toReal := by
    intro v
    rw [RandomizedBloatMap.transformedPMF_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun u _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun u _ ↦ ENNReal.toReal_mul
  simp_rw [hpi, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hbind : (((B.φ u).bind E.toRandomMap).bind A (f u)).toReal =
      ∑ v : Fin nStar → Bool,
        (B.φ u v).toReal * ((E.toRandomMap v).bind A (f (B.φInv v))).toReal := by
    rw [PMF.bind_bind, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun v _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ENNReal.toReal_mul]
    by_cases hv : v ∈ (B.φ u).support
    · rw [B.φInv_mem_support u v hv]
    · rw [PMF.mem_support_iff, not_not] at hv
      simp [hv]
  rw [hbind, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Function.comp_apply]
  ring

/-- Key identity connecting `simGuessProb` for $f$ on source $p$ to `simGuessProb` for
$f \circ \phi^{-1}$ on the transformed distribution $\pi_p = B.\mathrm{transformedPMF}\ p$. -/
theorem simGuessProb_transformedPMF (B : RandomizedBloatMap n nStar)
    (p : PMF (Fin n → Bool)) (A_hat : PMF (List Bool)) (f : (Fin n → Bool) → List Bool) :
    simGuessProb p A_hat f =
      simGuessProb (B.transformedPMF p) A_hat (f ∘ B.φInv) := by
  rw [simGuessProb_def, simGuessProb_def]
  have hpi : ∀ v : Fin nStar → Bool,
      (B.transformedPMF p v).toReal =
        ∑ u : Fin n → Bool, (p u).toReal * (B.φ u v).toReal := by
    intro v
    rw [RandomizedBloatMap.transformedPMF_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun u _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun u _ ↦ ENNReal.toReal_mul
  simp_rw [hpi, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsum :
      (∑ v : Fin nStar → Bool,
        (p u).toReal * (B.φ u v).toReal * (A_hat ((f ∘ B.φInv) v)).toReal) =
      (p u).toReal * (A_hat (f u)).toReal * ∑ v : Fin nStar → Bool, (B.φ u v).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ (B.φ u).support
    · dsimp only [Function.comp_apply]
      rw [B.φInv_mem_support u v hv]
      ring
    · rw [PMF.mem_support_iff, not_not] at hv
      simp [hv]
  rw [hsum, (B.φ u).sum_toReal_eq_one, mul_one]

/-- Security transfer for `compressAndRandomizeCipher B E`: if `E` is $\epsilon$-entropically
secure on `{π | nStar - Δ ≤ pmfMinEntropyBits π}` and every $p \in P$ satisfies
$(n^* : \mathbb{R}) - h_{\min}(\pi_p) \le \Delta$, then `compressAndRandomizeCipher B E` is
$\epsilon$-entropically secure on `P`. -/
theorem compressAndRandomizeCipher_isEntropicallySecure
    (B : RandomizedBloatMap n nStar) (E : SymmetricCipher nStar k m)
    {P : Set (PMF (Fin n → Bool))} {Δ ε : ℝ}
    (hΔ : ∀ p ∈ P, (nStar : ℝ) - pmfMinEntropyBits (B.transformedPMF p) ≤ Δ)
    (hE : IsEntropicallySecure ε
      {π : PMF (Fin nStar → Bool) | (nStar : ℝ) - Δ ≤ pmfMinEntropyBits π} E.toRandomMap) :
    IsEntropicallySecure ε P (compressAndRandomizeCipher B E).toRandomMap := by
  rw [isEntropicallySecure_iff] at hE ⊢
  intro p hp
  rw [hidesAllFunctions_iff]
  intro A
  have hπ : (nStar : ℝ) - Δ ≤ pmfMinEntropyBits (B.transformedPMF p) := by
    linarith [hΔ p hp]
  have hEπ := hE (B.transformedPMF p) hπ
  rw [hidesAllFunctions_iff] at hEπ
  obtain ⟨A_hat, hA⟩ := hEπ A
  refine ⟨A_hat, fun f ↦ ?_⟩
  rw [advGuessProb_compressAndRandomizeCipher, simGuessProb_transformedPMF]
  exact hA (f ∘ B.φInv)

/-- Indistinguishability transfer for `compressAndRandomizeCipher B E`: if `E` is
$\epsilon$-indistinguishable on `{π | nStar - Δ ≤ pmfMinEntropyBits π}` and every $p \in P$
satisfies $(n^* : \mathbb{R}) - h_{\min}(\pi_p) \le \Delta$, then
`compressAndRandomizeCipher B E` is $\epsilon$-indistinguishable on `P`. -/
theorem compressAndRandomizeCipher_isIndistinguishable
    (B : RandomizedBloatMap n nStar) (E : SymmetricCipher nStar k m)
    {P : Set (PMF (Fin n → Bool))} {Δ ε : ℝ}
    (hΔ : ∀ p ∈ P, (nStar : ℝ) - pmfMinEntropyBits (B.transformedPMF p) ≤ Δ)
    (hE : IsIndistinguishable ε
      {π : PMF (Fin nStar → Bool) | (nStar : ℝ) - Δ ≤ pmfMinEntropyBits π} E.toRandomMap) :
    IsIndistinguishable ε P (compressAndRandomizeCipher B E).toRandomMap := by
  rw [isIndistinguishable_iff] at hE ⊢
  obtain ⟨G, hG⟩ := hE
  refine ⟨G, fun p hp ↦ ?_⟩
  rw [bind_compressAndRandomizeCipher_toRandomMap]
  have hπ : (nStar : ℝ) - Δ ≤ pmfMinEntropyBits (B.transformedPMF p) := by
    linarith [hΔ p hp]
  exact hG (B.transformedPMF p) hπ

/-- **Theorem 2** (`main.tex`, Section 2.3, Equation (4), lines 197–207):
suppose `P` is a family of probability distributions on $\{0,1\}^n$ ($n > 0$),
`B : RandomizedBloatMap n nStar` is a randomized bloat mapping with left-inverse $\phi^{-1}$
satisfying $\forall p \in P, n^* - h_{\min}(\pi_p) \le \Delta$, and $\epsilon > 0$. Then:
i) for any key length $k$ with $\Delta + 2 \log_2(1/\epsilon) + 2 \le k$ (in particular
   $k = \lceil \Delta + 2 \log_2(1/\epsilon) + 2 \rceil_+$), $cipher_{c\&r}$ is
   $\epsilon$-entropically secure for `P`; and
ii) for any key length $k$ with $\Delta + 2 \log_2(1/\epsilon) + 6 \le k$ (in particular
   $k = \lceil \Delta + 2 \log_2(1/\epsilon) + 6 \rceil_+$), $cipher_{c\&r}$ is
   $\epsilon$-indistinguishable for `P`. -/
theorem theorem_2_compress_and_randomize {n nStar : ℕ} (hn : 0 < n)
    (B : RandomizedBloatMap n nStar) {P : Set (PMF (Fin n → Bool))} {Δ ε : ℝ} (hε : 0 < ε)
    (hΔ : ∀ p ∈ P, (nStar : ℝ) - pmfMinEntropyBits (B.transformedPMF p) ≤ Δ) :
    have hnStar : 0 < nStar := hn.trans_le B.le_nStar
    (∀ k : ℕ, Δ + 2 * Real.logb 2 (1 / ε) + 2 ≤ (k : ℝ) →
      IsEntropicallySecure ε P
        (compressAndRandomizeCipher B (rwdsCipher nStar k hnStar)).toRandomMap) ∧
    (∀ k : ℕ, Δ + 2 * Real.logb 2 (1 / ε) + 6 ≤ (k : ℝ) →
      IsIndistinguishable ε P
        (compressAndRandomizeCipher B (rwdsCipher nStar k hnStar)).toRandomMap) := by
  have hnStar : 0 < nStar := hn.trans_le B.le_nStar
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · refine compressAndRandomizeCipher_isEntropicallySecure B (rwdsCipher nStar k hnStar) hΔ ?_
    refine rwdsCipher_isEntropicallySecure hnStar hε ?_
    linarith
  · refine compressAndRandomizeCipher_isIndistinguishable B (rwdsCipher nStar k hnStar) hΔ ?_
    refine rwdsCipher_isIndistinguishable hnStar hε ?_
    linarith

/-- Tight $\epsilon$-entropic security for
`compressAndRandomizeCipher B (rwdsCipher nStar k ...)`, holding whenever
$\Delta + 2 \log_2(1/\epsilon) \le k$. -/
theorem compressAndRandomizeCipher_rwds_isEntropicallySecure_of_le
    {n nStar k : ℕ} (hn : 0 < n) (B : RandomizedBloatMap n nStar)
    {P : Set (PMF (Fin n → Bool))} {Δ ε : ℝ} (hε : 0 < ε)
    (hΔ : ∀ p ∈ P, (nStar : ℝ) - pmfMinEntropyBits (B.transformedPMF p) ≤ Δ)
    (hk : Δ + 2 * Real.logb 2 (1 / ε) ≤ (k : ℝ)) :
    have hnStar : 0 < nStar := hn.trans_le B.le_nStar
    IsEntropicallySecure ε P
      (compressAndRandomizeCipher B (rwdsCipher nStar k hnStar)).toRandomMap := by
  have hnStar : 0 < nStar := hn.trans_le B.le_nStar
  refine compressAndRandomizeCipher_isEntropicallySecure B (rwdsCipher nStar k hnStar) hΔ ?_
  refine rwdsCipher_isEntropicallySecure_of_le hnStar hε ?_
  linarith

/-- Tight $\epsilon$-indistinguishability for
`compressAndRandomizeCipher B (rwdsCipher nStar k ...)`, holding whenever
$\Delta + 2 \log_2(1/\epsilon) - 2 \le k$. -/
theorem compressAndRandomizeCipher_rwds_isIndistinguishable_of_le
    {n nStar k : ℕ} (hn : 0 < n) (B : RandomizedBloatMap n nStar)
    {P : Set (PMF (Fin n → Bool))} {Δ ε : ℝ} (hε : 0 < ε)
    (hΔ : ∀ p ∈ P, (nStar : ℝ) - pmfMinEntropyBits (B.transformedPMF p) ≤ Δ)
    (hk : Δ + 2 * Real.logb 2 (1 / ε) - 2 ≤ (k : ℝ)) :
    have hnStar : 0 < nStar := hn.trans_le B.le_nStar
    IsIndistinguishable ε P
      (compressAndRandomizeCipher B (rwdsCipher nStar k hnStar)).toRandomMap := by
  have hnStar : 0 < nStar := hn.trans_le B.le_nStar
  refine compressAndRandomizeCipher_isIndistinguishable B (rwdsCipher nStar k hnStar) hΔ ?_
  refine rwdsCipher_isIndistinguishable_of_le hnStar hε ?_
  linarith

end Theorem2

/-! ### Section 2.3: Worked $n = 2$ Compression-and-Randomization Example -/

section WorkedExample

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun u := (u 0, u 1)
  invFun ab i := if i.1 = 0 then ab.1 else ab.2
  left_inv u := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | i <;> first | rfl | omega
  right_inv := by
    rintro ⟨a, b⟩
    rfl

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ (Bool × Bool) × Bool where
  toFun v := ((v 0, v 1), v 2)
  invFun x i := if i.1 = 0 then x.1.fst else if i.1 = 1 then x.1.snd else x.2
  left_inv v := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | _ | i <;> first | rfl | omega
  right_inv := by
    rintro ⟨⟨a, b⟩, c⟩
    rfl

private lemma sum_fin2_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ u : Fin 2 → Bool, f u) =
      ∑ ab : Bool × Bool, f (fin2BoolEquiv.symm ab) := by
  simpa using (Equiv.sum_comp fin2BoolEquiv.symm f).symm

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    (∑ v : Fin 3 → Bool, f v) =
      ∑ x : (Bool × Bool) × Bool, f (fin3BoolEquiv.symm x) := by
  simpa using (Equiv.sum_comp fin3BoolEquiv.symm f).symm

/-- Point masses of the worked $n = 2$ example distribution (`main.tex`, lines 211–213):
$p(00) = 1/2$, $p(01) = 1/4$, $p(10) = 1/8$, $p(11) = 1/8$. -/
def example2Weight (u : Fin 2 → Bool) : ℝ≥0∞ :=
  ENNReal.ofReal <|
    match u 0, u 1 with
    | false, false => 1 / 2
    | false, true  => 1 / 4
    | true,  false => 1 / 8
    | true,  true  => 1 / 8

/-- The source probability distribution $p$ on $\{0,1\}^2$ from the worked example in Section 2.3
(`main.tex`, lines 211–213) with $p(00) = 1/2$, $p(01) = 1/4$, $p(10) = p(11) = 1/8$. -/
def example2Dist : PMF (Fin 2 → Bool) :=
  ⟨example2Weight, by
    have hsum : (∑ u : Fin 2 → Bool, example2Weight u) = 1 := by
      rw [sum_fin2_bool, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, fin2BoolEquiv, Equiv.coe_fn_symm_mk, example2Weight]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact hsum ▸ hasSum_fintype example2Weight⟩

/-- Pointwise evaluation of `example2Dist`. -/
@[simp, grind =]
lemma example2Dist_apply (u : Fin 2 → Bool) :
    example2Dist u = example2Weight u := by rfl

/-- The maximum point mass of `example2Dist` is $1/2$ (attained at $00$). -/
theorem pmfMaxProb_example2Dist : pmfMaxProb example2Dist = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [pmfMaxProb_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
    rw [example2Dist_apply]
    dsimp only [example2Weight]
    cases u 0 <;> cases u 1 <;> rw [ENNReal.toReal_ofReal (by norm_num)] <;> norm_num
  · have h00 : (example2Dist (fin2BoolEquiv.symm (false, false))).toReal = 1 / 2 := by
      simp [fin2BoolEquiv, example2Weight]
    exact h00 ▸ le_pmfMaxProb example2Dist (fin2BoolEquiv.symm (false, false))

/-- As stated in `main.tex` line 211, the base-2 min-entropy of `example2Dist` is
$h_{\min}(p) = 1$ (and its initial deficit is $2 - h_{\min}(p) = 1$). -/
theorem pmfMinEntropyBits_example2Dist : pmfMinEntropyBits example2Dist = 1 := by
  rw [pmfMinEntropyBits_def, pmfMaxProb_example2Dist, one_div, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num), neg_neg]

/-- Transition weights of the two-step compression-and-randomization map $\phi$ from `main.tex`
lines 211–212 (note `main.tex:211` has a typographical slip writing `10 -> {100, 101}` for
`01 -> {100, 101}`, as confirmed by `01 -> 10` on the preceding line and "two last letters" for
`10 -> {110}`, `11 -> {111}`):
- $00 \mapsto \mathrm{Uniform}\{000, 001, 010, 011\}$ (weight $1/4$ each),
- $01 \mapsto \mathrm{Uniform}\{100, 101\}$ (weight $1/2$ each),
- $10 \mapsto \{110\}$ (weight $1$),
- $11 \mapsto \{111\}$ (weight $1$). -/
def example2BloatWeight (u : Fin 2 → Bool) (v : Fin 3 → Bool) : ℝ≥0∞ :=
  ENNReal.ofReal <|
    match u 0, u 1, v 0, v 1, v 2 with
    | false, false, false, _,     _     => 1 / 4
    | false, true,  true,  false, _     => 1 / 2
    | true,  false, true,  true,  false => 1
    | true,  true,  true,  true,  true  => 1
    | _,     _,     _,     _,     _     => 0

/-- Randomized expansion map $\phi : \{0,1\}^2 \to \mathrm{PMF}(\{0,1\}^3)$ for the worked
example in Section 2.3. -/
def example2Phi (u : Fin 2 → Bool) : PMF (Fin 3 → Bool) :=
  ⟨example2BloatWeight u, by
    have hsum : (∑ v : Fin 3 → Bool, example2BloatWeight u v) = 1 := by
      rw [sum_fin3_bool, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin3BoolEquiv, Equiv.coe_fn_symm_mk,
        example2BloatWeight, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
        ↓reduceIte]
      cases u 0 <;> cases u 1
      · simp only [ENNReal.ofReal_zero, zero_add]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      · simp only [ENNReal.ofReal_zero, add_zero, zero_add]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      · simp
      · simp
    exact hsum ▸ hasSum_fintype (example2BloatWeight u)⟩

/-- Pointwise evaluation of `example2Phi`. -/
@[simp, grind =]
lemma example2Phi_apply (u : Fin 2 → Bool) (v : Fin 3 → Bool) :
    example2Phi u v = example2BloatWeight u v := by rfl

/-- Prefix-free decoder $\phi^{-1} : \{0,1\}^3 \to \{0,1\}^2$ for the worked example in
Section 2.3 (`main.tex`, lines 211–212), decoding prefixes $0 \mapsto 00$, $10 \mapsto 01$,
$110 \mapsto 10$, and $111 \mapsto 11$. -/
def example2PhiInv (v : Fin 3 → Bool) : Fin 2 → Bool :=
  match v 0, v 1, v 2 with
  | false, _,     _     => fin2BoolEquiv.symm (false, false)
  | true,  false, _     => fin2BoolEquiv.symm (false, true)
  | true,  true,  false => fin2BoolEquiv.symm (true, false)
  | true,  true,  true  => fin2BoolEquiv.symm (true, true)

/-- Bundled `RandomizedBloatMap 2 3` for the worked example in Section 2.3 (`main.tex`,
lines 211–213). -/
def example2BloatMap : RandomizedBloatMap 2 3 where
  le_nStar := by decide
  φ := example2Phi
  φInv := example2PhiInv
  φInv_mem_support u v hv := by
    rw [PMF.mem_support_iff, example2Phi_apply] at hv
    have hu : fin2BoolEquiv.symm (u 0, u 1) = u := fin2BoolEquiv.symm_apply_apply u
    rw [← hu]
    dsimp only [example2BloatWeight, example2PhiInv] at hv ⊢
    revert hv
    cases u 0 <;> cases u 1 <;> cases v 0 <;> cases v 1 <;> cases v 2 <;> intro hv <;>
      first | rfl | exact False.elim (hv ENNReal.ofReal_zero)

/-- As stated in `main.tex` line 212, applying `example2BloatMap` to `example2Dist` yields the
uniform distribution on $\{0,1\}^3$. -/
theorem transformedPMF_example2Dist :
    example2BloatMap.transformedPMF example2Dist = PMF.uniformFintype (Fin 3 → Bool) := by
  ext v
  rw [RandomizedBloatMap.transformedPMF_apply, PMF.uniformFintype_apply, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  have h8 : ((2 ^ 3 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h8]
  dsimp only [example2BloatMap]
  rw [example2Dist_apply, example2Phi_apply]
  dsimp only [example2Weight, example2BloatWeight, example2PhiInv, fin2BoolEquiv,
    Equiv.coe_fn_symm_mk]
  cases v 0 <;> cases v 1 <;> cases v 2 <;>
    · rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num

/-- As stated in `main.tex` line 212, the transformed distribution $\pi_p$ on $\{0,1\}^3$ has
min-entropy equal to $3$. -/
theorem pmfMinEntropyBits_transformedPMF_example2Dist :
    pmfMinEntropyBits (example2BloatMap.transformedPMF example2Dist) = 3 := by
  rw [transformedPMF_example2Dist, pmfMinEntropyBits_uniformFintype, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hlog : Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) = 3 := by
    rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]
    norm_num
  exact hlog

/-- As stated in `main.tex` line 212, the min-entropy deficit $\Delta = 3 - h_{\min}(\pi_p)$ of
the worked example after compression and randomization is $3 - 3 = 0$. -/
theorem example2_deficit_eq_zero :
    (3 : ℝ) - pmfMinEntropyBits (example2BloatMap.transformedPMF example2Dist) = 0 := by
  rw [pmfMinEntropyBits_transformedPMF_example2Dist, sub_self]

/-- Non-vacuity witness for **Theorem 2**: instantiating `theorem_2_compress_and_randomize` on the
worked `n = 2` example `example2Dist`, `example2BloatMap`, `Δ = 0`, and `ε = 1 / 4` yields an
`(1 / 4)`-entropically secure cipher with `k = 6` bits and `(1 / 4)`-indistinguishable cipher with
`k = 10` bits. -/
theorem theorem_2_example2_witness :
    IsEntropicallySecure (1 / 4 : ℝ) {example2Dist}
      (compressAndRandomizeCipher example2BloatMap (rwdsCipher 3 6 (by decide))).toRandomMap ∧
    IsIndistinguishable (1 / 4 : ℝ) {example2Dist}
      (compressAndRandomizeCipher example2BloatMap (rwdsCipher 3 10 (by decide))).toRandomMap := by
  have hΔ : ∀ p ∈ ({example2Dist} : Set (PMF (Fin 2 → Bool))),
      (3 : ℝ) - pmfMinEntropyBits (example2BloatMap.transformedPMF p) ≤ 0 := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact example2_deficit_eq_zero.le
  obtain ⟨h1, h2⟩ := theorem_2_compress_and_randomize (by decide) example2BloatMap
    (ε := (1 / 4 : ℝ)) (by norm_num) hΔ
  have hlog : Real.logb 2 (1 / (1 / 4 : ℝ)) = 2 := by
    have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow zero_lt_two (by norm_num)]
  refine ⟨h1 6 ?_, h2 10 ?_⟩ <;> linarith

end WorkedExample

end Papers.arxiv_2303_15258
