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
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Top-Down Depth-Four Circuit Lower Bounds

Core definitions and semantic API lemmas for the Lean 4 formalization of *Top-Down Lower Bounds for
Depth-Four Circuits* (`arXiv:2304.02555`, `depth-4.tex`).

## Main definitions

* `Papers.arxiv_2304_02555.hammingSphere`: the Hamming sphere `S_m(x)` of radius `m` around `x`.
* `Papers.arxiv_2304_02555.translateFamily`: the set family `Y - x` of coordinate supports of
  `y + x` for `y ∈ Y`.
* `Papers.arxiv_2304_02555.IsBitCertificate`, `Papers.arxiv_2304_02555.HasBitCertificate`:
  single-coordinate certificates and size-`q` bit certificates (`depth-4.tex:173`).
* `Papers.arxiv_2304_02555.IsBlockCertificate`, `Papers.arxiv_2304_02555.HasBlockCertificate`:
  block certificates for an `r`-subset `R` (`depth-4.tex:240`).
* `Papers.arxiv_2304_02555.BitStringShatters`: shattering of a coordinate subset by a set of
  Boolean strings (`depth-4.tex:486`).
* `Papers.arxiv_2304_02555.IsSpread`, `Papers.arxiv_2304_02555.IsSatisfyingCount`,
  `Papers.arxiv_2304_02555.IsSatisfying`, `Papers.arxiv_2304_02555.IsRobustSunflower`:
  `κ`-spread, `(p, ε)`-satisfying, and `(p, ε)`-robust sunflower families (`depth-4.tex:260-269`).
* `Papers.arxiv_2304_02555.Pi4FanInAtMost`: fan-in bound on top three layers of an alternating
  depth-4 formula `AltFormula n 4`.
-/

public section

namespace Papers.arxiv_2304_02555

open Finset Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL

section HammingAndTranslation

variable {n : ℕ}

/-- The Hamming sphere `S_m(x) = {y ∈ {0, 1}^n : dist(x, y) = m}` around `x` (`depth-4.tex:292`).
-/
def hammingSphere (x : BitString n) (m : ℕ) : Finset (BitString n) :=
  univ.filter fun y => hammingDist x y = m

/-- Membership in the Hamming sphere `hammingSphere x m`. -/
@[simp]
theorem mem_hammingSphere {x y : BitString n} {m : ℕ} :
    y ∈ hammingSphere x m ↔ hammingDist x y = m := by
  simp [hammingSphere]

/-- `x + x = 0` in the Boolean ring `BitString n`. -/
private theorem bitString_add_self (x : BitString n) : x + x = 0 := by
  funext i
  change xor (x i) (x i) = false
  cases x i <;> rfl

/-- The cardinality of the Hamming sphere `S_m(x)` is `n.choose m`. -/
theorem card_hammingSphere (x : BitString n) (m : ℕ) :
    #(hammingSphere x m) = n.choose m := by
  have hbij : #(hammingSphere x m) = #{e : BitString n | weight e = m} := by
    refine Finset.card_bij (fun y _ => y + x) ?_ ?_ ?_
    · intro y hy
      simp only [mem_hammingSphere] at hy
      simp only [mem_filter, mem_univ, true_and]
      rw [← hammingDist_eq_weight_add, hammingDist_comm, hy]
    · intro y₁ _ y₂ _ h
      have h' := congrArg (· + x) h
      simpa [add_assoc, bitString_add_self] using h'
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      refine ⟨e + x, ?_, by simp [add_assoc, bitString_add_self]⟩
      simp only [mem_hammingSphere, hammingDist_eq_weight_add]
      have hxx : x + (e + x) = e := by
        rw [add_comm e x, ← add_assoc, bitString_add_self, zero_add]
      rw [hxx, he]
  rw [hbij, card_filter_weight_eq, Fintype.card_fin]

/-- The set family `Y - x = {supp(y + x) : y ∈ Y} ⊆ 2^[n]` obtained by translating `Y` by `x` in
`ℤ₂^n` (`depth-4.tex:259`). -/
def translateFamily (Y : Finset (BitString n)) (x : BitString n) : Finset (Finset (Fin n)) :=
  Y.image fun y => supportEquiv (y + x)

/-- Membership in `translateFamily Y x`. -/
theorem mem_translateFamily {Y : Finset (BitString n)} {x : BitString n} {A : Finset (Fin n)} :
    A ∈ translateFamily Y x ↔ ∃ y ∈ Y, supportEquiv (y + x) = A := by
  simp [translateFamily]

/-- `translateFamily Y x` has the same cardinality as `Y`. -/
theorem card_translateFamily (Y : Finset (BitString n)) (x : BitString n) :
    #(translateFamily Y x) = #Y := by
  refine Finset.card_image_of_injective Y fun y₁ y₂ h => ?_
  have h' : y₁ + x = y₂ + x := supportEquiv.injective h
  have h'' := congrArg (· + x) h'
  simpa [add_assoc, bitString_add_self] using h''

/-- `y` and `x` differ only on coordinates in `R` iff `supp(y + x) ⊆ R`. -/
theorem supportEquiv_add_subset_iff {x y : BitString n} {R : Finset (Fin n)} :
    supportEquiv (y + x) ⊆ R ↔ ∀ i, i ∉ R → y i = x i := by
  constructor
  · intro h i hi
    by_contra hne
    have hmem : i ∈ supportEquiv (y + x) := by
      rw [mem_supportEquiv]
      change xor (y i) (x i) = true
      cases hy : y i <;> cases hx : x i <;> simp_all
    exact hi (h hmem)
  · intro h i hi
    rw [mem_supportEquiv] at hi
    by_contra hiR
    have heq := h i hiR
    change xor (y i) (x i) = true at hi
    rw [heq] at hi
    simp at hi

/-- Cardinality of `supportEquiv x` equals `weight x`. -/
theorem card_supportEquiv (x : BitString n) :
    #(supportEquiv x) = weight x := by
  rw [supportEquiv_apply, weight_eq_sum_toNat]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> rfl

/-- `y ∈ hammingSphere x m` iff `#(supportEquiv (y + x)) = m`. -/
theorem mem_hammingSphere_iff_card_supportEquiv {x y : BitString n} {m : ℕ} :
    y ∈ hammingSphere x m ↔ #(supportEquiv (y + x)) = m := by
  rw [mem_hammingSphere, hammingDist_comm, hammingDist_eq_weight_add, card_supportEquiv]

end HammingAndTranslation

section Certificates

variable {n : ℕ}

/-- A single-coordinate certificate `(Q, a)` for coordinate `i` with respect to `X ⊆ {0, 1}^n`:
`Q ⊆ [n] \ {i}` and there exists `b ∈ {0, 1}` such that every `x ∈ X` agreeing with `a` on `Q`
has `x i = b` (`depth-4.tex:173`). -/
def IsBitCertificate (X : Finset (BitString n)) (i : Fin n) (Q : Finset (Fin n))
    (a : Q → Bool) : Prop :=
  i ∉ Q ∧ ∃ b : Bool, ∀ x ∈ X, Q.restrict x = a → x i = b

/-- Characterization of `IsBitCertificate`. -/
theorem isBitCertificate_iff {X : Finset (BitString n)} {i : Fin n} {Q : Finset (Fin n)}
    {a : Q → Bool} :
    IsBitCertificate X i Q a ↔ i ∉ Q ∧ ∃ b : Bool, ∀ x ∈ X, Q.restrict x = a → x i = b :=
  Iff.rfl

instance instDecidableIsBitCertificate (X : Finset (BitString n)) (i : Fin n)
    (Q : Finset (Fin n)) (a : Q → Bool) : Decidable (IsBitCertificate X i Q a) :=
  decidable_of_iff _ isBitCertificate_iff.symm

/-- `x` contains a size-at-most-`q` bit certificate for `i` with respect to `X`
(`depth-4.tex:173`). -/
def HasBitCertificate (X : Finset (BitString n)) (i : Fin n) (q : ℕ) (x : BitString n) : Prop :=
  ∃ Q : Finset (Fin n), #Q ≤ q ∧ IsBitCertificate X i Q (Q.restrict x)

/-- Characterization of `HasBitCertificate`. -/
theorem hasBitCertificate_iff {X : Finset (BitString n)} {i : Fin n} {q : ℕ} {x : BitString n} :
    HasBitCertificate X i q x ↔
      ∃ Q : Finset (Fin n), #Q ≤ q ∧ IsBitCertificate X i Q (Q.restrict x) :=
  Iff.rfl

instance instDecidableHasBitCertificate (X : Finset (BitString n)) (i : Fin n) (q : ℕ)
    (x : BitString n) : Decidable (HasBitCertificate X i q x) :=
  decidable_of_iff _ hasBitCertificate_iff.symm

/-- A block certificate `(Q, a)` for a block `R ⊆ [n]` with respect to `X ⊆ {0, 1}^n`:
`Q ⊆ [n] \ R` and there exists `b ∈ {0, 1}^R` such that every `x ∈ X` agreeing with `a` on `Q`
satisfies `x_R ≠ b` (`depth-4.tex:240`). -/
def IsBlockCertificate (X : Finset (BitString n)) (R Q : Finset (Fin n)) (a : Q → Bool) : Prop :=
  Disjoint Q R ∧ ∃ b : R → Bool, ∀ x ∈ X, Q.restrict x = a → R.restrict x ≠ b

/-- Characterization of `IsBlockCertificate`. -/
theorem isBlockCertificate_iff {X : Finset (BitString n)} {R Q : Finset (Fin n)} {a : Q → Bool} :
    IsBlockCertificate X R Q a ↔
      Disjoint Q R ∧ ∃ b : R → Bool, ∀ x ∈ X, Q.restrict x = a → R.restrict x ≠ b :=
  Iff.rfl

instance instDecidableIsBlockCertificate (X : Finset (BitString n)) (R Q : Finset (Fin n))
    (a : Q → Bool) : Decidable (IsBlockCertificate X R Q a) :=
  decidable_of_iff _ isBlockCertificate_iff.symm

/-- `x` contains a size-at-most-`q` block certificate for `R` with respect to `X`
(`depth-4.tex:240`). -/
def HasBlockCertificate (X : Finset (BitString n)) (R : Finset (Fin n)) (q : ℕ)
    (x : BitString n) : Prop :=
  ∃ Q : Finset (Fin n), #Q ≤ q ∧ IsBlockCertificate X R Q (Q.restrict x)

/-- Characterization of `HasBlockCertificate`. -/
theorem hasBlockCertificate_iff {X : Finset (BitString n)} {R : Finset (Fin n)} {q : ℕ}
    {x : BitString n} :
    HasBlockCertificate X R q x ↔
      ∃ Q : Finset (Fin n), #Q ≤ q ∧ IsBlockCertificate X R Q (Q.restrict x) :=
  Iff.rfl

instance instDecidableHasBlockCertificate (X : Finset (BitString n)) (R : Finset (Fin n)) (q : ℕ)
    (x : BitString n) : Decidable (HasBlockCertificate X R q x) :=
  decidable_of_iff _ hasBlockCertificate_iff.symm

/-- A bit certificate for `i` is equivalent to a block certificate for `{i}`. -/
theorem isBitCertificate_iff_isBlockCertificate_singleton (X : Finset (BitString n)) (i : Fin n)
    (Q : Finset (Fin n)) (a : Q → Bool) :
    IsBitCertificate X i Q a ↔ IsBlockCertificate X {i} Q a := by
  constructor
  · rintro ⟨hi, b, hb⟩
    refine ⟨Finset.disjoint_singleton_right.mpr hi, fun _ => !b, fun x hx hQ hR => ?_⟩
    have hxi : x i = b := hb x hx hQ
    have hRi : x i = !b := by
      have := congrFun hR ⟨i, mem_singleton_self i⟩
      simpa [Finset.restrict] using this
    rw [hxi] at hRi
    cases b <;> simp at hRi
  · rintro ⟨hdisj, b, hb⟩
    refine ⟨Finset.disjoint_singleton_right.mp hdisj, !b ⟨i, mem_singleton_self i⟩,
      fun x hx hQ => ?_⟩
    have hne := hb x hx hQ
    have hxi : x i ≠ b ⟨i, mem_singleton_self i⟩ := by
      intro heq
      apply hne
      funext ⟨j, hj⟩
      obtain rfl := mem_singleton.mp hj
      simpa [Finset.restrict] using heq
    cases h1 : x i <;> cases h2 : b ⟨i, mem_singleton_self i⟩ <;> simp_all

/-- `HasBitCertificate` for `i` is equivalent to `HasBlockCertificate` for `{i}`. -/
theorem hasBitCertificate_iff_hasBlockCertificate_singleton (X : Finset (BitString n)) (i : Fin n)
    (q : ℕ) (x : BitString n) :
    HasBitCertificate X i q x ↔ HasBlockCertificate X {i} q x := by
  simp only [HasBitCertificate, HasBlockCertificate,
    isBitCertificate_iff_isBlockCertificate_singleton]

/-- Monotonicity of `HasBlockCertificate` in the certificate size `q`. -/
theorem HasBlockCertificate.mono_q {X : Finset (BitString n)} {R : Finset (Fin n)} {q₁ q₂ : ℕ}
    {x : BitString n} (h : HasBlockCertificate X R q₁ x) (hq : q₁ ≤ q₂) :
    HasBlockCertificate X R q₂ x := by
  rcases h with ⟨Q, hQ, hcert⟩
  exact ⟨Q, hQ.trans hq, hcert⟩

/-- If `x` has no size-`q` block certificate for `R` wrt `X`, then for any `y` differing from `x`
only inside `R` and any `Q` of size `≤ q`, there exists `x' ∈ X` agreeing with `y` on `Q`
(used in the Final Step, `depth-4.tex:360`). -/
theorem exists_eq_on_of_not_hasBlockCertificate {X : Finset (BitString n)} {R Q : Finset (Fin n)}
    {q : ℕ} {x y : BitString n} (hno : ¬HasBlockCertificate X R q x) (hQ : #Q ≤ q)
    (hagree : ∀ i, i ∉ R → y i = x i) :
    ∃ x' ∈ X, ∀ i ∈ Q, x' i = y i := by
  let Q' : Finset (Fin n) := Q \ R
  have hQ'card : #Q' ≤ q := (card_le_card sdiff_subset).trans hQ
  have hdisj : Disjoint Q' R := disjoint_sdiff_self_left
  have hnotcert : ¬IsBlockCertificate X R Q' (Q'.restrict x) := fun hc =>
    hno ⟨Q', hQ'card, hc⟩
  have hnotex : ¬∃ b : R → Bool, ∀ x' ∈ X, Q'.restrict x' = Q'.restrict x → R.restrict x' ≠ b :=
    fun hex => hnotcert ⟨hdisj, hex⟩
  push Not at hnotex
  obtain ⟨x', hx'X, hQ'eq, hReq⟩ := hnotex (R.restrict y)
  refine ⟨x', hx'X, fun i hi => ?_⟩
  by_cases hiR : i ∈ R
  · exact congrFun hReq ⟨i, hiR⟩
  · have hiQ' : i ∈ Q' := mem_sdiff.mpr ⟨hi, hiR⟩
    have h1 : x' i = x i := congrFun hQ'eq ⟨i, hiQ'⟩
    rw [h1, hagree i hiR]

end Certificates

section Shattering

variable {n : ℕ}

/-- A set of Boolean strings `X ⊆ {0, 1}^n` shatters a coordinate subset `B ⊆ [n]` if the family of
supports `{supp(x) : x ∈ X}` shatters `B` (`depth-4.tex:486`). -/
def BitStringShatters (X : Finset (BitString n)) (B : Finset (Fin n)) : Prop :=
  (X.image supportEquiv).Shatters B

/-- Characterization of `BitStringShatters` in terms of `Finset.Shatters`. -/
theorem bitStringShatters_iff_finsetShatters (X : Finset (BitString n)) (B : Finset (Fin n)) :
    BitStringShatters X B ↔ (X.image supportEquiv).Shatters B :=
  Iff.rfl

/-- Downward-closure of `BitStringShatters`. -/
theorem BitStringShatters.subset {X : Finset (BitString n)} {B₁ B₂ : Finset (Fin n)}
    (h : BitStringShatters X B₂) (hsub : B₁ ⊆ B₂) : BitStringShatters X B₁ := by
  intro t ht
  obtain ⟨s, hs, hsB⟩ := h (ht.trans hsub)
  refine ⟨s, hs, ?_⟩
  have h1 : B₁ ∩ (B₂ ∩ s) = B₁ ∩ s := by
    rw [← inter_assoc, inter_eq_left.mpr hsub]
  rw [← h1, hsB, inter_eq_right.mpr ht]

/-- `X` shatters `B` iff every pattern `b : B → Bool` is realized by some `x ∈ X`. -/
theorem bitStringShatters_iff_surj (X : Finset (BitString n)) (B : Finset (Fin n)) :
    BitStringShatters X B ↔ ∀ b : B → Bool, ∃ x ∈ X, B.restrict x = b := by
  constructor
  · intro hS b
    let t : Finset (Fin n) := B.filter fun i => if hi : i ∈ B then b ⟨i, hi⟩ = true else False
    have htB : t ⊆ B := filter_subset _ B
    obtain ⟨s, hs, hsB⟩ := hS htB
    obtain ⟨x, hxX, rfl⟩ := mem_image.mp hs
    refine ⟨x, hxX, funext fun ⟨i, hi⟩ => ?_⟩
    have himem : i ∈ B ∩ supportEquiv x ↔ i ∈ t := by rw [hsB]
    simp only [mem_inter, mem_supportEquiv, hi, true_and, t, mem_filter] at himem
    have himem' : x i = true ↔ b ⟨i, hi⟩ = true := by
      simpa [dite_eq_left, hi] using himem
    change x i = b ⟨i, hi⟩
    cases h1 : x i <;> cases h2 : b ⟨i, hi⟩ <;> simp_all
  · intro hsurj t htB
    let b : B → Bool := fun i => decide (i.1 ∈ t)
    obtain ⟨x, hxX, hxB⟩ := hsurj b
    refine ⟨supportEquiv x, mem_image_of_mem _ hxX, ?_⟩
    ext i
    simp only [mem_inter, mem_supportEquiv]
    constructor
    · rintro ⟨hiB, hxi⟩
      have hbi : x i = b ⟨i, hiB⟩ := congrFun hxB ⟨i, hiB⟩
      rw [hxi] at hbi
      simpa [b] using hbi.symm
    · intro hit
      have hiB : i ∈ B := htB hit
      refine ⟨hiB, ?_⟩
      have hbi : x i = b ⟨i, hiB⟩ := congrFun hxB ⟨i, hiB⟩
      simpa [b, hit] using hbi

instance instDecidableBitStringShatters (X : Finset (BitString n)) (B : Finset (Fin n)) :
    Decidable (BitStringShatters X B) :=
  decidable_of_iff _ (bitStringShatters_iff_surj X B).symm

end Shattering

section SpreadAndSatisfying

variable {n : ℕ}

/-- A set family `𝒜 ⊆ 2^[n]` is `κ`-spread if for every `I ⊆ [n]`,
`Pr_{A ~ 𝒜}[I ⊆ A] ≤ κ^(-|I|)` (`depth-4.tex:268`). -/
def IsSpread (κ : ℝ) (𝒜 : Finset (Finset (Fin n))) : Prop :=
  ∀ I : Finset (Fin n), (#{A ∈ 𝒜 | I ⊆ A} : ℝ) / (#𝒜 : ℝ) ≤ (κ ^ #I)⁻¹

/-- Characterization of `IsSpread`. -/
theorem isSpread_iff {κ : ℝ} {𝒜 : Finset (Finset (Fin n))} :
    IsSpread κ 𝒜 ↔ ∀ I : Finset (Fin n), (#{A ∈ 𝒜 | I ⊆ A} : ℝ) / (#𝒜 : ℝ) ≤ (κ ^ #I)⁻¹ :=
  Iff.rfl

/-- A set family `𝒜 ⊆ 2^[n]` is `(s, ε)`-satisfying (fixed subset size `s`) if a uniform random
`s`-subset `R` of `[n]` contains some `A ∈ 𝒜` with probability at least `1 - ε`. -/
def IsSatisfyingCount (s : ℕ) (ε : ℝ) (𝒜 : Finset (Finset (Fin n))) : Prop :=
  1 - ε ≤ (#{R ∈ (univ : Finset (Fin n)).powersetCard s | ∃ A ∈ 𝒜, A ⊆ R} : ℝ) /
    (n.choose s : ℝ)

/-- Characterization of `IsSatisfyingCount`. -/
theorem isSatisfyingCount_iff {s : ℕ} {ε : ℝ} {𝒜 : Finset (Finset (Fin n))} :
    IsSatisfyingCount s ε 𝒜 ↔
      1 - ε ≤ (#{R ∈ (univ : Finset (Fin n)).powersetCard s | ∃ A ∈ 𝒜, A ⊆ R} : ℝ) /
        (n.choose s : ℝ) :=
  Iff.rfl

/-- A set family `𝒜 ⊆ 2^[n]` is `(p, ε)`-satisfying if a uniform random `⌊p n⌋`-subset `R` of `[n]`
contains some `A ∈ 𝒜` with probability at least `1 - ε` (`depth-4.tex:261`). -/
def IsSatisfying (p ε : ℝ) (𝒜 : Finset (Finset (Fin n))) : Prop :=
  IsSatisfyingCount ⌊p * (n : ℝ)⌋₊ ε 𝒜

/-- Characterization of `IsSatisfying`. -/
theorem isSatisfying_iff {p ε : ℝ} {𝒜 : Finset (Finset (Fin n))} :
    IsSatisfying p ε 𝒜 ↔ IsSatisfyingCount ⌊p * (n : ℝ)⌋₊ ε 𝒜 :=
  Iff.rfl

/-- A nonempty set family `𝒜 ⊆ 2^[n]` is a `(p, ε)`-robust sunflower with kernel `K` if
`K = ⋂_{A ∈ 𝒜} A` and `{A \ K : A ∈ 𝒜}` is `(p, ε)`-satisfying (`depth-4.tex:264`). -/
def IsRobustSunflower (p ε : ℝ) (𝒜 : Finset (Finset (Fin n))) : Prop :=
  ∃ K : Finset (Fin n), (∀ i, i ∈ K ↔ ∀ A ∈ 𝒜, i ∈ A) ∧ IsSatisfying p ε (𝒜.image (· \ K))

/-- Monotonicity of `IsSatisfyingCount` in the set family `𝒜`. -/
theorem IsSatisfyingCount.mono_family {s : ℕ} {ε : ℝ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : IsSatisfyingCount s ε 𝒜) (hsub : 𝒜 ⊆ ℬ) :
    IsSatisfyingCount s ε ℬ := by
  refine h.trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hcard : #{R ∈ (univ : Finset (Fin n)).powersetCard s | ∃ A ∈ 𝒜, A ⊆ R} ≤
      #{R ∈ (univ : Finset (Fin n)).powersetCard s | ∃ A ∈ ℬ, A ⊆ R} := by
    refine Finset.card_le_card fun R hR => ?_
    simp only [mem_filter] at hR ⊢
    rcases hR.2 with ⟨A, hA, hAR⟩
    exact ⟨hR.1, A, hsub hA, hAR⟩
  exact_mod_cast hcard

/-- Monotonicity of `IsSatisfyingCount` in `ε`. -/
theorem IsSatisfyingCount.mono_eps {s : ℕ} {ε₁ ε₂ : ℝ} {𝒜 : Finset (Finset (Fin n))}
    (h : IsSatisfyingCount s ε₁ 𝒜) (hε : ε₁ ≤ ε₂) :
    IsSatisfyingCount s ε₂ 𝒜 := by
  exact (by linarith : 1 - ε₂ ≤ 1 - ε₁).trans h

/-- Monotonicity of `IsSatisfying` in the set family `𝒜`. -/
theorem IsSatisfying.mono_family {p ε : ℝ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : IsSatisfying p ε 𝒜) (hsub : 𝒜 ⊆ ℬ) :
    IsSatisfying p ε ℬ :=
  IsSatisfyingCount.mono_family h hsub

end SpreadAndSatisfying

section Circuits

variable {n : ℕ}

/-- A `Π₄` alternating formula `piF : AltFormula n 4` (`∧ ∘ ∨ ∘ ∧ ∘ ∨`) has layer fan-in at most
`k` if its top gate has at most `k` `Σ₃` children, each `Σ₃` child has at most `k` CNF children,
and each CNF child has at most `k` clauses. -/
def Pi4FanInAtMost (k : ℕ) (piF : AltFormula n 4) : Prop :=
  piF.length ≤ k ∧ ∀ sigmaF ∈ piF, sigmaF.length ≤ k ∧ ∀ cnfF ∈ sigmaF, cnfF.length ≤ k

/-- Characterization of `Pi4FanInAtMost`. -/
theorem pi4FanInAtMost_iff {k : ℕ} {piF : AltFormula n 4} :
    Pi4FanInAtMost k piF ↔
      piF.length ≤ k ∧ ∀ sigmaF ∈ piF, sigmaF.length ≤ k ∧ ∀ cnfF ∈ sigmaF, cnfF.length ≤ k :=
  Iff.rfl

/-- A `Σ₃` alternating formula `sigmaF : AltFormula n 3` (`∨ ∘ ∧ ∘ ∨`) has top fan-in at most `s`
and bottom clause width at most `b` (`depth-4.tex:184`). -/
def Sigma3BoundedBottom (s b : ℕ) (sigmaF : AltFormula n 3) : Prop :=
  sigmaF.length ≤ s ∧ ∀ cnfF ∈ sigmaF, ∀ clauseF ∈ cnfF, clauseF.length ≤ b

/-- Characterization of `Sigma3BoundedBottom`. -/
theorem sigma3BoundedBottom_iff {s b : ℕ} {sigmaF : AltFormula n 3} :
    Sigma3BoundedBottom s b sigmaF ↔
      sigmaF.length ≤ s ∧ ∀ cnfF ∈ sigmaF, ∀ clauseF ∈ cnfF, clauseF.length ≤ b :=
  Iff.rfl

/-- Every `AltFormula n 4` of total gate size `≤ k` has layer fan-in at most `k`. -/
theorem pi4FanInAtMost_of_size_le {k : ℕ} {piF : AltFormula n 4}
    (h : AltFormula.size piF ≤ k) :
    Pi4FanInAtMost k piF := by
  have hlen_le_size : ∀ {d : ℕ} (fs : AltFormula n (d + 2)),
      fs.length ≤ AltFormula.size fs := by
    intro d fs
    have hpos : ∀ g : AltFormula n (d + 1), 1 ≤ AltFormula.size g := fun g => by
      simp [AltFormula.size]
    have hsum : fs.length ≤ (fs.map AltFormula.size).sum := by
      induction fs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := hpos g
        omega
    change fs.length ≤ 1 + (fs.map AltFormula.size).sum
    omega
  have hmem_le : ∀ {d : ℕ} {fs : AltFormula n (d + 1)} {g : AltFormula n d},
      g ∈ fs → AltFormula.size g ≤ AltFormula.size fs := by
    intro d fs g hg
    have hle := List.single_le_sum (fun x _ => Nat.zero_le x) (AltFormula.size g)
      (List.mem_map_of_mem hg)
    change AltFormula.size g ≤ 1 + (fs.map AltFormula.size).sum
    omega
  refine ⟨(hlen_le_size piF).trans h, fun sigmaF hS => ?_⟩
  have hSsize : AltFormula.size sigmaF ≤ k := (hmem_le hS).trans h
  refine ⟨(hlen_le_size sigmaF).trans hSsize, fun cnfF hG => ?_⟩
  have hGsize : AltFormula.size cnfF ≤ k := (hmem_le hG).trans hSsize
  exact (hlen_le_size cnfF).trans hGsize

end Circuits

end Papers.arxiv_2304_02555
