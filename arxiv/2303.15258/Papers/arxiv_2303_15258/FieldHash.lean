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

public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.LeftoverHash
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.UniversalHash
public import Papers.arxiv_2303_15258.Defs

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Field 2-Universal Hashing and Weighted $L^2$ Variance Bounds

Finite-field 2-universal hash construction over $\mathbb{F}_{2^n} \simeq \{0,1\}^n$ and weighted
$L^2$ variance bounds underlying the Russell–Wang / Dodis–Smith entropically secure cipher
$cipher_{rw-ds}$ in Section 2.2 of Boris Ryabko, *"Unconditionally secure ciphers with a short key
for a source with unknown statistics"* (`arXiv:2303.15258v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_15258.pairWordEquiv`: canonical bijection between pairs of $n$-bit words
  and $2n$-bit words.
- `Papers.arxiv_2303_15258.padKey`, `Papers.arxiv_2303_15258.padKey_injective`: zero-padded
  embedding of $k$-bit keys into $n$-bit words.
- `Papers.arxiv_2303_15258.xorWord`, `Papers.arxiv_2303_15258.xorWordLeftEquiv`: bitwise XOR on
  $n$-bit words.
- `Papers.arxiv_2303_15258.rwdsFieldHash`, `Papers.arxiv_2303_15258.rwdsFieldUnhash`,
  `Papers.arxiv_2303_15258.rwdsFieldUnhash_rwdsFieldHash`,
  `Papers.arxiv_2303_15258.isUniversalHashFamily_rwdsFieldHash`: finite-field 2-universal hash
  family $H(r, (m, K)) = m + r \cdot \iota(K)$ over $\mathbb{F}_{2^n} \simeq \{0,1\}^n$.
- `Papers.arxiv_2303_15258.weighted_variance_le_of_isUniversalHashFamily`: weighted $L^2$
  variance bound for 2-universal hash families.
- `Papers.arxiv_2303_15258.statisticalDistance_map_equiv`: invariance of statistical distance
  under pushforward along an equivalence.

## Source correspondence

In `main.tex` (`arXiv:2303.15258v1`):
- Section 2.2 (Theorem 1 construction prerequisites, lines 165–182): `rwdsFieldHash`,
  `isUniversalHashFamily_rwdsFieldHash`, `weighted_variance_le_of_isUniversalHashFamily`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15258

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Computability

/-! ### Word-pair equivalence and finite-field universal hash family -/

section FieldHash

/-- Canonical equivalence between a pair of $n$-bit binary words and a $2n$-bit binary word. -/
def pairWordEquiv (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin (2 * n) → Bool) where
  toFun ab i :=
    if h : i.1 < n then ab.1 ⟨i.1, h⟩
    else ab.2 ⟨i.1 - n, by omega⟩
  invFun w :=
    (fun i ↦ w ⟨i.1, by omega⟩, fun i ↦ w ⟨n + i.1, by omega⟩)
  left_inv ab := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only
      have hi : i.1 < n := i.2
      simp [hi]
    · dsimp only
      have hnot : ¬ (n + i.1 < n) := by omega
      simp [hnot]
  right_inv w := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      omega

/-- Zero-padded embedding of a $k$-bit key into an $n$-bit word. -/
def padKey (n k : ℕ) (K : Fin k → Bool) (i : Fin n) : Bool :=
  if h : i.1 < k then K ⟨i.1, h⟩ else false

/-- When $k \le n$, zero-padding `padKey n k` is injective. -/
theorem padKey_injective {n k : ℕ} (hkn : k ≤ n) :
    Function.Injective (padKey n k) := by
  intro K₁ K₂ h
  ext j
  have hj : j.1 < n := j.2.trans_le hkn
  have hij := congrFun h ⟨j.1, hj⟩
  simpa [padKey, j.2] using hij

/-- Bitwise XOR of two $n$-bit binary words. -/
def xorWord {n : ℕ} (a b : Fin n → Bool) (i : Fin n) : Bool :=
  xor (a i) (b i)

@[simp, grind =]
lemma xorWord_self_left {n : ℕ} (a b : Fin n → Bool) :
    xorWord (xorWord a b) b = a := by
  ext i
  simp [xorWord]

@[simp, grind =]
lemma xorWord_self_right {n : ℕ} (b a : Fin n → Bool) :
    xorWord b (xorWord b a) = a := by
  ext i
  simp [xorWord]

/-- Equivalence of `Fin n → Bool` given by left-XOR with a fixed word `m`. -/
def xorWordLeftEquiv {n : ℕ} (m : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun y := xorWord m y
  invFun c := xorWord m c
  left_inv y := xorWord_self_right m y
  right_inv c := xorWord_self_right m c

@[simp, grind =]
lemma xorWordLeftEquiv_apply {n : ℕ} (m y : Fin n → Bool) :
    xorWordLeftEquiv m y = xorWord m y := by rfl

/-- Finite-field universal hash family $H(r, (m, K)) = m + r \cdot \iota(K)$ over
$\mathbb{F}_{2^n} \simeq \{0,1\}^n$ for $n > 0$. -/
def rwdsFieldHash (n k : ℕ) (hn : 0 < n) (r : Fin n → Bool)
    (mK : (Fin n → Bool) × (Fin k → Bool)) : Fin n → Bool :=
  let e := galoisFieldTwoEquivFunBool n (Nat.ne_of_gt hn)
  e (e.symm mK.1 + e.symm r * e.symm (padKey n k mK.2))

/-- Inverse recovery of the message $m$ from $c = H(r, (m, K))$, seed $r$, and key $K$. -/
def rwdsFieldUnhash (n k : ℕ) (hn : 0 < n) (r c : Fin n → Bool)
    (K : Fin k → Bool) : Fin n → Bool :=
  let e := galoisFieldTwoEquivFunBool n (Nat.ne_of_gt hn)
  e (e.symm c - e.symm r * e.symm (padKey n k K))

@[simp, grind =]
theorem rwdsFieldUnhash_rwdsFieldHash (n k : ℕ) (hn : 0 < n)
    (r m : Fin n → Bool) (K : Fin k → Bool) :
    rwdsFieldUnhash n k hn r (rwdsFieldHash n k hn r (m, K)) K = m := by
  simp [rwdsFieldHash, rwdsFieldUnhash]

/-- When $k \le n$ and $n > 0$, `rwdsFieldHash n k hn` is a 2-universal hash family from
$(\mathrm{Fin}\ n \to \mathrm{Bool}) \times (\mathrm{Fin}\ k \to \mathrm{Bool})$ to
$\mathrm{Fin}\ n \to \mathrm{Bool}$ with seed $r \in \mathrm{Fin}\ n \to \mathrm{Bool}$. -/
theorem isUniversalHashFamily_rwdsFieldHash {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    IsUniversalHashFamily (rwdsFieldHash n k hn) := by
  classical
  rw [isUniversalHashFamily_iff]
  intro x y hxy
  have hle1 : (Finset.univ.filter fun r : Fin n → Bool ↦
      rwdsFieldHash n k hn r x = rwdsFieldHash n k hn r y).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro r₁ r₂ hr₁ hr₂
    rw [Finset.mem_filter] at hr₁ hr₂
    let e := galoisFieldTwoEquivFunBool n (Nat.ne_of_gt hn)
    have h₁ : e.symm x.1 + e.symm r₁ * e.symm (padKey n k x.2) =
        e.symm y.1 + e.symm r₁ * e.symm (padKey n k y.2) := by
      simpa [rwdsFieldHash, e] using congrArg e.symm hr₁.2
    have h₂ : e.symm x.1 + e.symm r₂ * e.symm (padKey n k x.2) =
        e.symm y.1 + e.symm r₂ * e.symm (padKey n k y.2) := by
      simpa [rwdsFieldHash, e] using congrArg e.symm hr₂.2
    by_cases hK : x.2 = y.2
    · rw [hK] at h₁
      have hx1 : x.1 = y.1 := e.symm.injective (add_right_cancel h₁)
      exact False.elim (hxy (Prod.ext hx1 hK))
    · have hpad : e.symm (padKey n k x.2) - e.symm (padKey n k y.2) ≠ 0 := by
        intro hsub
        apply hK
        exact padKey_injective hkn (e.symm.injective (sub_eq_zero.mp hsub))
      have hmul : (e.symm r₁ - e.symm r₂) *
          (e.symm (padKey n k x.2) - e.symm (padKey n k y.2)) = 0 := by
        calc
          (e.symm r₁ - e.symm r₂) * (e.symm (padKey n k x.2) - e.symm (padKey n k y.2))
              = (e.symm x.1 + e.symm r₁ * e.symm (padKey n k x.2) -
                  (e.symm y.1 + e.symm r₁ * e.symm (padKey n k y.2))) -
                (e.symm x.1 + e.symm r₂ * e.symm (padKey n k x.2) -
                  (e.symm y.1 + e.symm r₂ * e.symm (padKey n k y.2))) := by ring
          _ = 0 := by
                rw [h₁, h₂]
                ring
      rcases mul_eq_zero.mp hmul with hr | hK0
      · exact e.symm.injective (sub_eq_zero.mp hr)
      · exact False.elim (hpad hK0)
  simpa using Nat.mul_le_mul_right (Fintype.card (Fin n → Bool)) hle1

end FieldHash

/-! ### Weighted $L^2$ Variance Bound for 2-Universal Hash Families -/

section WeightedHashVariance

private lemma sum_sq_sub_card_inv {V : Type*} [Fintype V] [Nonempty V] (a : V → ℝ) :
    ∑ v : V, (a v - (Fintype.card V : ℝ)⁻¹ * ∑ u : V, a u) ^ 2 =
      (∑ v : V, a v ^ 2) - (Fintype.card V : ℝ)⁻¹ * (∑ u : V, a u) ^ 2 := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set S := ∑ u : V, a u
  have hexp : ∀ v : V,
      (a v - (Fintype.card V : ℝ)⁻¹ * S) ^ 2 =
        a v ^ 2 - 2 * (Fintype.card V : ℝ)⁻¹ * S * a v +
          ((Fintype.card V : ℝ)⁻¹ * S) ^ 2 := fun v ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (∑ x : V, a x ^ 2) - 2 * (Fintype.card V : ℝ)⁻¹ * S * S +
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹ * S) ^ 2 =
    (∑ v : V, a v ^ 2) - (Fintype.card V : ℝ)⁻¹ * S ^ 2
  field_simp
  ring

private lemma sum_fiber_eq_total {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (h : U → V) (g : U → ℝ) :
    (∑ v : V, ∑ x : U, if h x = v then g x else 0) = ∑ x : U, g x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

private lemma sum_fiber_sq_eq {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (h : U → V) (g : U → ℝ) :
    (∑ v : V, (∑ x : U, if h x = v then g x else 0) ^ 2) =
      ∑ x₁ : U, ∑ x₂ : U, if h x₁ = h x₂ then g x₁ * g x₂ else 0 := by
  have hsq : ∀ v : V,
      (∑ x : U, if h x = v then g x else 0) ^ 2 =
        ∑ x₁ : U, ∑ x₂ : U, if h x₁ = v ∧ h x₂ = v then g x₁ * g x₂ else 0 := by
    intro v
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    by_cases h1 : h x₁ = v <;> by_cases h2 : h x₂ = v <;> simp [h1, h2]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  by_cases h12 : h x₁ = h x₂
  · simp [h12]
  · simp only [h12, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · exact False.elim (h12 (hv.1.trans hv.2.symm))
    · rfl

/-- Weighted $L^2$ variance bound for any 2-universal hash family `H : S → U → V` and non-negative
weight function `g : U → ℝ`: the sum of squared deviations of the hash pushforward of `g` from
the uniform average is at most $|S|^{-1} \sum_{x \in U} g(x)^2$. -/
theorem weighted_variance_le_of_isUniversalHashFamily {U S V : Type*}
    [Fintype U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] [DecidableEq V]
    {H : S → U → V} (hH : IsUniversalHashFamily H) {g : U → ℝ} (hg : ∀ x : U, 0 ≤ g x) :
    ∑ s : S, ∑ v : V,
      ((Fintype.card S : ℝ)⁻¹ * (∑ x : U, if H s x = v then g x else 0) -
        ((Fintype.card V : ℝ) * (Fintype.card S : ℝ))⁻¹ * ∑ x : U, g x) ^ 2 ≤
      (Fintype.card S : ℝ)⁻¹ * ∑ x : U, g x ^ 2 := by
  classical
  have hS_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ (s : S) (v : V),
      ((Fintype.card S : ℝ)⁻¹ * (∑ x : U, if H s x = v then g x else 0) -
          ((Fintype.card V : ℝ) * (Fintype.card S : ℝ))⁻¹ * ∑ x : U, g x) ^ 2 =
        ((Fintype.card S : ℝ)⁻¹) ^ 2 *
          ((∑ x : U, if H s x = v then g x else 0) -
            (Fintype.card V : ℝ)⁻¹ *
              ∑ u : V, ∑ x : U, if H s x = u then g x else 0) ^ 2 := by
    intro s v
    rw [sum_fiber_eq_total (H s) g]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_sq_sub_card_inv, sum_fiber_sq_eq, sum_fiber_eq_total]
  have hswap :
      (∑ s : S, ((∑ x₁ : U, ∑ x₂ : U, if H s x₁ = H s x₂ then g x₁ * g x₂ else 0) -
        (Fintype.card V : ℝ)⁻¹ * (∑ x : U, g x) ^ 2)) =
      (∑ x₁ : U, ∑ x₂ : U,
        ((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) * (g x₁ * g x₂)) -
        (Fintype.card S : ℝ) * (Fintype.card V : ℝ)⁻¹ * (∑ x : U, g x) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hpoint : ∀ x₁ x₂ : U,
      ((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) * (g x₁ * g x₂) ≤
        (Fintype.card S : ℝ) * (Fintype.card V : ℝ)⁻¹ * (g x₁ * g x₂) +
          if x₁ = x₂ then (Fintype.card S : ℝ) * g x₁ ^ 2 else 0 := by
    intro x₁ x₂
    by_cases h12 : x₁ = x₂
    · subst h12
      simp only [Finset.filter_true, Finset.card_univ, ↓reduceIte, ← sq]
      have hnonneg : 0 ≤ (Fintype.card S : ℝ) * (Fintype.card V : ℝ)⁻¹ * g x₁ ^ 2 := by
        positivity
      linarith
    · simp only [h12, ↓reduceIte, add_zero]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hg x₁) (hg x₂))
      have hcard := (isUniversalHashFamily_iff.mp hH) x₁ x₂ h12
      have hcardR : ((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) *
          (Fintype.card V : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard
      exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hcardR |>.trans_eq
        (div_eq_mul_inv _ _)
  have hsum_le :
      (∑ x₁ : U, ∑ x₂ : U,
        ((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) * (g x₁ * g x₂)) ≤
      (Fintype.card S : ℝ) * (Fintype.card V : ℝ)⁻¹ * (∑ x : U, g x) ^ 2 +
        (Fintype.card S : ℝ) * ∑ x : U, g x ^ 2 := by
    calc
      (∑ x₁ : U, ∑ x₂ : U,
          ((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) * (g x₁ * g x₂))
          ≤ ∑ x₁ : U, ∑ x₂ : U,
              ((Fintype.card S : ℝ) * (Fintype.card V : ℝ)⁻¹ * (g x₁ * g x₂) +
                if x₁ = x₂ then (Fintype.card S : ℝ) * g x₁ ^ 2 else 0) :=
            Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ hpoint x₁ x₂
      _ = (Fintype.card S : ℝ) * (Fintype.card V : ℝ)⁻¹ * (∑ x : U, g x) ^ 2 +
            (Fintype.card S : ℝ) * ∑ x : U, g x ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [sq, Finset.sum_mul]
            simp_rw [← Finset.mul_sum]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_eq_single x₁]
            · simp
            · intro x₂ _ hx₂
              simp [hx₂.symm]
            · simp
  calc
    ((Fintype.card S : ℝ)⁻¹) ^ 2 *
        ((∑ x₁ : U, ∑ x₂ : U,
            ((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) * (g x₁ * g x₂)) -
          (Fintype.card S : ℝ) * (Fintype.card V : ℝ)⁻¹ * (∑ x : U, g x) ^ 2)
        ≤ ((Fintype.card S : ℝ)⁻¹) ^ 2 * ((Fintype.card S : ℝ) * ∑ x : U, g x ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          linarith
    _ = (Fintype.card S : ℝ)⁻¹ * ∑ x : U, g x ^ 2 := by
          field_simp

/-- Statistical distance is invariant under pushforward along an equivalence `e : α ≃ β`. -/
theorem statisticalDistance_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (P Q : PMF α) (e : α ≃ β) :
    statisticalDistance (P.map e) (Q.map e) = statisticalDistance P Q := by
  rw [statisticalDistance_def, statisticalDistance_def]
  congr 1
  rw [← e.sum_comp (fun b ↦ |((P.map e) b).toReal - ((Q.map e) b).toReal|)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hP : (P.map e) (e a) = P a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'
      have hne : e a ≠ e a' := e.injective.ne ha'.symm
      simp [hne]
  have hQ : (Q.map e) (e a) = Q a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'
      have hne : e a ≠ e a' := e.injective.ne ha'.symm
      simp [hne]
  rw [hP, hQ]

end WeightedHashVariance

end Papers.arxiv_2303_15258
