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

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropic Security, Indistinguishability, and Compression-Randomization Ciphers

Core definitions and foundational properties for Boris Ryabko, *"Unconditionally secure ciphers
with a short key for a source with unknown statistics"* (`arXiv:2303.15258v1`), Section 2.1–2.3,
formalized under standard Lean axioms:

- Adversarial guessing probability `advGuessProb`, prior simulator guessing probability
  `simGuessProb`, function-hiding predicate `HidesAllFunctions` (Equation (1)),
  and **Definition 1** (`IsEntropicallySecure`), together with the $\epsilon = 0$ perfect-secrecy
  specialization.
- **Definition 2** (`IsIndistinguishable`) in terms of the total variation statistical distance
  `Computability.statisticalDistance`.
- Symmetric key ciphers `SymmetricCipher` with $k$-bit keys in `Fin k → Bool`, encryption
  `enc`, decryption `dec`, perfect decryption recovery `dec_enc`, and induced ciphertext
  randomized map `SymmetricCipher.toRandomMap`.
- Randomized bloat encodings `RandomizedBloatMap` ($\phi : \{0,1\}^n \to \{0,1\}^{n^*}$ with
  left-inverse $\phi^{-1}$), transformed message distributions `RandomizedBloatMap.transformedPMF`
  ($\pi_p$), the marginal inversion formula $p(u) = \sum_{v : \phi^{-1}(v) = u} \pi_p(v)$, and
  the composed compression-and-randomization cipher `compressAndRandomizeCipher` ($cipher_{c\&r}$).

## Main declarations

- `Papers.arxiv_2303_15258.advGuessProb`, `Papers.arxiv_2303_15258.simGuessProb`
- `Papers.arxiv_2303_15258.HidesAllFunctions`, `Papers.arxiv_2303_15258.IsEntropicallySecure`
- `Papers.arxiv_2303_15258.hidesAllFunctions_zero_id_eq`,
  `Papers.arxiv_2303_15258.hidesAllFunctions_zero_of_const`
- `Papers.arxiv_2303_15258.IsIndistinguishable`
- `Papers.arxiv_2303_15258.SymmetricCipher`,
  `Papers.arxiv_2303_15258.SymmetricCipher.toRandomMap`
- `Papers.arxiv_2303_15258.RandomizedBloatMap`,
  `Papers.arxiv_2303_15258.RandomizedBloatMap.transformedPMF`,
  `Papers.arxiv_2303_15258.RandomizedBloatMap.map_φInv_transformedPMF`,
  `Papers.arxiv_2303_15258.RandomizedBloatMap.toReal_apply_eq_sum_fiber`
- `Papers.arxiv_2303_15258.compressAndRandomizeCipher`

## Source correspondence

In `main.tex` (`arXiv:2303.15258v1`):
- Equation (1) (`\label{entrsec}`, lines 118–128): `advGuessProb`, `simGuessProb`,
  `HidesAllFunctions`.
- Definition 1 (lines 130–131): `IsEntropicallySecure`.
- Perfect-secrecy specialization remark (lines 133–139): `hidesAllFunctions_zero_id_eq`,
  `hidesAllFunctions_zero_of_const`.
- Definition 2 (lines 143–152): `IsIndistinguishable`.
- Equation (2) (`\label{entr}`, lines 161–164): canonical carrier
  `InformationTheory.pmfMinEntropyBits`.
- Section 2.3 compression-and-randomization setup (lines 191–196): `RandomizedBloatMap`,
  `RandomizedBloatMap.transformedPMF`, `RandomizedBloatMap.toReal_apply_eq_sum_fiber`,
  `compressAndRandomizeCipher`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15258

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory Computability

/-! ### Section 2.1: Entropic security (Equation (1) and Definition 1) -/

section EntropicSecurity

variable {n : ℕ} {C : Type*}

/-- Probability $\Pr\{A(Y(M)) = f(M)\}$ that a randomized adversary `A : C → PMF (List Bool)`
observing the output of a randomized map `Y : (Fin n → Bool) → PMF C` on a message
$M \sim p$ correctly predicts $f(M) \in \{0,1\}^*$. -/
def advGuessProb (p : PMF (Fin n → Bool)) (Y : (Fin n → Bool) → PMF C)
    (A : C → PMF (List Bool)) (f : (Fin n → Bool) → List Bool) : ℝ :=
  ∑ m : Fin n → Bool, (p m).toReal * (((Y m).bind A) (f m)).toReal

/-- Definitional unfolding of `advGuessProb`. -/
lemma advGuessProb_def (p : PMF (Fin n → Bool)) (Y : (Fin n → Bool) → PMF C)
    (A : C → PMF (List Bool)) (f : (Fin n → Bool) → List Bool) :
    advGuessProb p Y A f =
      ∑ m : Fin n → Bool, (p m).toReal * (((Y m).bind A) (f m)).toReal := by rfl

/-- Expanded double-sum form of `advGuessProb p Y A f` over messages `m : Fin n → Bool` and
ciphertexts `c : C`. -/
theorem advGuessProb_eq_sum_sum [Fintype C] (p : PMF (Fin n → Bool))
    (Y : (Fin n → Bool) → PMF C) (A : C → PMF (List Bool))
    (f : (Fin n → Bool) → List Bool) :
    advGuessProb p Y A f =
      ∑ m : Fin n → Bool, (p m).toReal *
        ∑ c : C, (Y m c).toReal * (A c (f m)).toReal := by
  rw [advGuessProb_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun c _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ENNReal.toReal_mul]

/-- Prior guessing probability $\Pr\{\hat{A}() = f(M)\}$ that a simulator
`A_hat : PMF (List Bool)` (without access to $Y(M)$) predicts $f(M)$ for $M \sim p$. -/
def simGuessProb (p : PMF (Fin n → Bool)) (A_hat : PMF (List Bool))
    (f : (Fin n → Bool) → List Bool) : ℝ :=
  ∑ m : Fin n → Bool, (p m).toReal * (A_hat (f m)).toReal

/-- Definitional unfolding of `simGuessProb`. -/
lemma simGuessProb_def (p : PMF (Fin n → Bool)) (A_hat : PMF (List Bool))
    (f : (Fin n → Bool) → List Bool) :
    simGuessProb p A_hat f =
      ∑ m : Fin n → Bool, (p m).toReal * (A_hat (f m)).toReal := by rfl

/-- When the simulator is `G.bind A` for a reference distribution `G : PMF C`, its guessing
probability equals `advGuessProb p (fun _ ↦ G) A f`. -/
theorem simGuessProb_bind_eq [Fintype C] (p : PMF (Fin n → Bool)) (G : PMF C)
    (A : C → PMF (List Bool)) (f : (Fin n → Bool) → List Bool) :
    simGuessProb p (G.bind A) f =
      ∑ m : Fin n → Bool, (p m).toReal *
        ∑ c : C, (G c).toReal * (A c (f m)).toReal := by
  simpa only [advGuessProb_def, simGuessProb_def] using
    advGuessProb_eq_sum_sum p (fun _ ↦ G) A f

/-- Equation (1): a randomized map `Y : (Fin n → Bool) → PMF C` hides all
functions $f : \{0,1\}^n \to \{0,1\}^*$ on a source distribution `p : PMF (Fin n → Bool)` with
leakage `ε` if for every adversary `A : C → PMF (List Bool)` there exists a simulator
`A_hat : PMF (List Bool)` (independent of $Y(M)$ and $f$) such that
$|\Pr\{A(Y(M)) = f(M)\} - \Pr\{\hat{A}() = f(M)\}| \le \epsilon$ for all $f$. -/
def HidesAllFunctions (ε : ℝ) (p : PMF (Fin n → Bool))
    (Y : (Fin n → Bool) → PMF C) : Prop :=
  ∀ A : C → PMF (List Bool), ∃ A_hat : PMF (List Bool),
    ∀ f : (Fin n → Bool) → List Bool,
      |advGuessProb p Y A f - simGuessProb p A_hat f| ≤ ε

/-- Definitional unfolding of `HidesAllFunctions`. -/
lemma hidesAllFunctions_def (ε : ℝ) (p : PMF (Fin n → Bool))
    (Y : (Fin n → Bool) → PMF C) :
    HidesAllFunctions ε p Y =
      (∀ A : C → PMF (List Bool), ∃ A_hat : PMF (List Bool),
        ∀ f : (Fin n → Bool) → List Bool,
          |advGuessProb p Y A f - simGuessProb p A_hat f| ≤ ε) := by rfl

/-- Equivalence characterization of `HidesAllFunctions`. -/
@[simp, grind =]
lemma hidesAllFunctions_iff (ε : ℝ) (p : PMF (Fin n → Bool))
    (Y : (Fin n → Bool) → PMF C) :
    HidesAllFunctions ε p Y ↔
      ∀ A : C → PMF (List Bool), ∃ A_hat : PMF (List Bool),
        ∀ f : (Fin n → Bool) → List Bool,
          |advGuessProb p Y A f - simGuessProb p A_hat f| ≤ ε := by rfl

/-- Monotonicity of `HidesAllFunctions` in the leakage parameter `ε`. -/
theorem HidesAllFunctions.mono {ε₁ ε₂ : ℝ} {p : PMF (Fin n → Bool)}
    {Y : (Fin n → Bool) → PMF C} (h : HidesAllFunctions ε₁ p Y) (hε : ε₁ ≤ ε₂) :
    HidesAllFunctions ε₂ p Y := by
  intro A
  obtain ⟨A_hat, hA⟩ := h A
  exact ⟨A_hat, fun f ↦ (hA f).trans hε⟩

/-- **Definition 1** (`main.tex`, lines 130–131): a randomized map `Y : (Fin n → Bool) → PMF C`
is $\epsilon$-entropically secure for a family `P` of probability distributions on $\{0,1\}^n$
if `Y` hides all functions on $\{0,1\}^n$ with leakage `ε` for every $p \in P$. -/
def IsEntropicallySecure (ε : ℝ) (P : Set (PMF (Fin n → Bool)))
    (Y : (Fin n → Bool) → PMF C) : Prop :=
  ∀ p ∈ P, HidesAllFunctions ε p Y

/-- Definitional unfolding of `IsEntropicallySecure`. -/
lemma isEntropicallySecure_def (ε : ℝ) (P : Set (PMF (Fin n → Bool)))
    (Y : (Fin n → Bool) → PMF C) :
    IsEntropicallySecure ε P Y = (∀ p ∈ P, HidesAllFunctions ε p Y) := by rfl

/-- Equivalence characterization of `IsEntropicallySecure`. -/
@[simp, grind =]
lemma isEntropicallySecure_iff (ε : ℝ) (P : Set (PMF (Fin n → Bool)))
    (Y : (Fin n → Bool) → PMF C) :
    IsEntropicallySecure ε P Y ↔ ∀ p ∈ P, HidesAllFunctions ε p Y := by rfl

/-- Monotonicity of `IsEntropicallySecure` in the leakage parameter `ε` and family `P`. -/
theorem IsEntropicallySecure.mono {ε₁ ε₂ : ℝ} {P₁ P₂ : Set (PMF (Fin n → Bool))}
    {Y : (Fin n → Bool) → PMF C} (h : IsEntropicallySecure ε₁ P₂ Y)
    (hP : P₁ ⊆ P₂) (hε : ε₁ ≤ ε₂) :
    IsEntropicallySecure ε₂ P₁ Y :=
  fun p hp ↦ (h p (hP hp)).mono hε

/-- Remark after Definition 1 (`main.tex`, lines 133–139): when $\epsilon = 0$ and $f(x) = x$
(represented in $\{0,1\}^*$ via `List.ofFn`), a `0`-entropically secure map satisfies
$|\Pr\{A(Y(M)) = M\} - \Pr\{\hat{A}() = M\}| = 0$, so `advGuessProb` and `simGuessProb` coincide
on message recovery. -/
theorem hidesAllFunctions_zero_id_eq {p : PMF (Fin n → Bool)}
    {Y : (Fin n → Bool) → PMF C} (hY : HidesAllFunctions 0 p Y)
    (A : C → PMF (List Bool)) :
    ∃ A_hat : PMF (List Bool),
      |advGuessProb p Y A List.ofFn - simGuessProb p A_hat List.ofFn| = 0 ∧
      advGuessProb p Y A List.ofFn = simGuessProb p A_hat List.ofFn := by
  obtain ⟨A_hat, hA⟩ := hY A
  have h0 : |advGuessProb p Y A List.ofFn - simGuessProb p A_hat List.ofFn| = 0 :=
    le_antisymm (hA List.ofFn) (abs_nonneg _)
  exact ⟨A_hat, h0, sub_eq_zero.mp (abs_eq_zero.mp h0)⟩

/-- Perfect-secrecy sufficient condition: if the ciphertext distribution `Y m = G` is independent
of the message `m`, then `Y` hides all functions with leakage `0` for every source `p`. -/
theorem hidesAllFunctions_zero_of_const (p : PMF (Fin n → Bool)) (G : PMF C) :
    HidesAllFunctions 0 p (fun _ ↦ G) := by
  intro A
  refine ⟨G.bind A, fun f ↦ ?_⟩
  simp [advGuessProb_def, simGuessProb_def]

end EntropicSecurity

/-! ### Section 2.1: Indistinguishability (Definition 2) -/

section Indistinguishability

variable {n : ℕ} {C : Type*} [Fintype C]

/-- **Definition 2** (`main.tex`, lines 143–152): a randomized map `Y : (Fin n → Bool) → PMF C`
is $\epsilon$-indistinguishable for a family `P` of probability distributions on $\{0,1\}^n$ if
there exists a reference distribution `G : PMF C` (independent of $p$ and $Y(M)$) such that
$SD(Y(M), G) = \frac{1}{2} \sum_{u} |\Pr\{Y(M) = u\} - \Pr\{G = u\}| \le \epsilon$ for every
$p \in P$. -/
def IsIndistinguishable (ε : ℝ) (P : Set (PMF (Fin n → Bool)))
    (Y : (Fin n → Bool) → PMF C) : Prop :=
  ∃ G : PMF C, ∀ p ∈ P, statisticalDistance (p.bind Y) G ≤ ε

/-- Definitional unfolding of `IsIndistinguishable`. -/
lemma isIndistinguishable_def (ε : ℝ) (P : Set (PMF (Fin n → Bool)))
    (Y : (Fin n → Bool) → PMF C) :
    IsIndistinguishable ε P Y =
      (∃ G : PMF C, ∀ p ∈ P, statisticalDistance (p.bind Y) G ≤ ε) := by rfl

/-- Equivalence characterization of `IsIndistinguishable`. -/
@[simp, grind =]
lemma isIndistinguishable_iff (ε : ℝ) (P : Set (PMF (Fin n → Bool)))
    (Y : (Fin n → Bool) → PMF C) :
    IsIndistinguishable ε P Y ↔
      ∃ G : PMF C, ∀ p ∈ P, statisticalDistance (p.bind Y) G ≤ ε := by rfl

/-- Monotonicity of `IsIndistinguishable` in the leakage parameter `ε` and family `P`. -/
theorem IsIndistinguishable.mono {ε₁ ε₂ : ℝ} {P₁ P₂ : Set (PMF (Fin n → Bool))}
    {Y : (Fin n → Bool) → PMF C} (h : IsIndistinguishable ε₁ P₂ Y)
    (hP : P₁ ⊆ P₂) (hε : ε₁ ≤ ε₂) :
    IsIndistinguishable ε₂ P₁ Y := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun p hp ↦ (hG p (hP hp)).trans hε⟩

/-- A constant randomized map `fun _ ↦ G` is `0`-indistinguishable for any family `P`. -/
theorem isIndistinguishable_zero_of_const (P : Set (PMF (Fin n → Bool))) (G : PMF C) :
    IsIndistinguishable 0 P (fun _ ↦ G) := by
  refine ⟨G, fun p _ ↦ ?_⟩
  have hbind : p.bind (fun _ ↦ G) = G := by
    ext c
    simp
  rw [hbind, statisticalDistance_self]

end Indistinguishability

/-! ### Section 2.1–2.2: Symmetric Ciphers with $k$-Bit Secret Key -/

section SymmetricCipher

/-- A symmetric encryption scheme (cipher) for $n$-bit messages in `Fin n → Bool` with a
$k$-bit shared secret key in `Fin k → Bool` and $m$-bit ciphertexts in `Fin m → Bool`
(`main.tex`, lines 113–115):
- `enc x K` encrypts message `x` using key `K` and possible local random bits;
- `dec c K` deterministically decrypts ciphertext `c` using key `K`;
- `dec_enc` guarantees that Bob recovers `x` with probability $1$ from any ciphertext
  $c \in \mathrm{supp}(\mathrm{enc}(x, K))$. -/
@[ext]
structure SymmetricCipher (n k m : ℕ) where
  /-- Randomized encryption algorithm taking an $n$-bit message and $k$-bit key to a distribution
  over $m$-bit ciphertexts. -/
  enc : (Fin n → Bool) → (Fin k → Bool) → PMF (Fin m → Bool)
  /-- Deterministic decryption algorithm recovering an $n$-bit message from an $m$-bit ciphertext
  and $k$-bit key. -/
  dec : (Fin m → Bool) → (Fin k → Bool) → (Fin n → Bool)
  /-- Perfect decryption correctness: every ciphertext in the support of `enc x K` decrypts to
  `x` under key `K`. -/
  dec_enc : ∀ (x : Fin n → Bool) (K : Fin k → Bool) (c : Fin m → Bool),
    c ∈ (enc x K).support → dec c K = x

variable {n k m : ℕ}

/-- Pushing forward the encryption distribution `E.enc x K` along decryption `fun c ↦ E.dec c K`
recovers the point mass `PMF.pure x` for every message `x` and key `K`. -/
@[simp, grind =]
theorem SymmetricCipher.map_dec_enc (E : SymmetricCipher n k m)
    (x : Fin n → Bool) (K : Fin k → Bool) :
    (E.enc x K).map (fun c ↦ E.dec c K) = PMF.pure x := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hy : y = x
  · subst hy
    simp only [↓reduceIte, ← (E.enc y K).tsum_coe]
    refine tsum_congr fun c ↦ ?_
    by_cases hc : c ∈ (E.enc y K).support
    · have hdec := E.dec_enc y K c hc
      simp [hdec]
    · rw [PMF.mem_support_iff, not_not] at hc
      simp [hc]
  · simp only [hy, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun c ↦ ?_
    split_ifs with hdec
    · by_contra hc
      exact hy (hdec.trans (E.dec_enc x K c ((E.enc x K).mem_support_iff c |>.mpr hc)))
    · rfl

/-- The randomized ciphertext map $Y : \{0,1\}^n \to \mathrm{PMF}(\{0,1\}^m)$ induced by a
symmetric cipher `E` when the $k$-bit secret key $K$ is chosen uniformly at random from
`Fin k → Bool`. -/
def SymmetricCipher.toRandomMap (E : SymmetricCipher n k m) :
    (Fin n → Bool) → PMF (Fin m → Bool) :=
  fun x ↦ (PMF.uniformFintype (Fin k → Bool)).bind (fun K ↦ E.enc x K)

/-- Definitional unfolding of `SymmetricCipher.toRandomMap`. -/
lemma SymmetricCipher.toRandomMap_def (E : SymmetricCipher n k m) :
    E.toRandomMap =
      fun x ↦ (PMF.uniformFintype (Fin k → Bool)).bind (fun K ↦ E.enc x K) := by rfl

/-- Evaluation of `SymmetricCipher.toRandomMap` on a message `x`. -/
@[simp, grind =]
lemma SymmetricCipher.toRandomMap_apply (E : SymmetricCipher n k m) (x : Fin n → Bool) :
    E.toRandomMap x =
      (PMF.uniformFintype (Fin k → Bool)).bind (fun K ↦ E.enc x K) := by rfl

end SymmetricCipher

/-! ### Section 2.3: Randomized Bloat Maps and $cipher_{c\&r}$ -/

section RandomizedBloatMap

/-- A randomized bloat mapping $\phi : \{0,1\}^n \to \mathrm{PMF}(\{0,1\}^{n^*})$ ($n^* \ge n$)
equipped with a deterministic left-inverse $\phi^{-1} : \{0,1\}^{n^*} \to \{0,1\}^n$
(`main.tex`, Section 2.3, lines 191–195). -/
@[ext]
structure RandomizedBloatMap (n nStar : ℕ) where
  /-- The target block length $n^*$ is at least the source block length $n$. -/
  le_nStar : n ≤ nStar
  /-- Randomized expansion map $\phi : \{0,1\}^n \to \mathrm{PMF}(\{0,1\}^{n^*})$. -/
  φ : (Fin n → Bool) → PMF (Fin nStar → Bool)
  /-- Deterministic left-inverse $\phi^{-1} : \{0,1\}^{n^*} \to \{0,1\}^n$. -/
  φInv : (Fin nStar → Bool) → (Fin n → Bool)
  /-- Left-invertibility on the support of $\phi(u)$: every $v \in \mathrm{supp}(\phi(u))$
  satisfies $\phi^{-1}(v) = u$. -/
  φInv_mem_support : ∀ (u : Fin n → Bool) (v : Fin nStar → Bool),
    v ∈ (φ u).support → φInv v = u

variable {n nStar k m : ℕ}

/-- For every $u \in \{0,1\}^n$, pushing forward $\phi(u)$ along $\phi^{-1}$ recovers the
point mass `PMF.pure u`. -/
@[simp, grind =]
theorem RandomizedBloatMap.map_φInv_φ (B : RandomizedBloatMap n nStar) (u : Fin n → Bool) :
    (B.φ u).map B.φInv = PMF.pure u := by
  ext w
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hw : w = u
  · subst hw
    simp only [↓reduceIte, ← (B.φ w).tsum_coe]
    refine tsum_congr fun v ↦ ?_
    by_cases hv : v ∈ (B.φ w).support
    · have hinv := B.φInv_mem_support w v hv
      simp [hinv]
    · rw [PMF.mem_support_iff, not_not] at hv
      simp [hv]
  · simp only [hw, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun v ↦ ?_
    split_ifs with hinv
    · by_contra hv
      exact hw (hinv.trans (B.φInv_mem_support u v ((B.φ u).mem_support_iff v |>.mpr hv)))
    · rfl

/-- If $v \in \mathrm{supp}(\phi(u_1))$ and $v \in \mathrm{supp}(\phi(u_2))$, then $u_1 = u_2$:
the supports of $\phi(u)$ for distinct source words $u$ are pairwise disjoint. -/
theorem RandomizedBloatMap.eq_of_mem_support (B : RandomizedBloatMap n nStar)
    {u₁ u₂ : Fin n → Bool} {v : Fin nStar → Bool}
    (h₁ : v ∈ (B.φ u₁).support) (h₂ : v ∈ (B.φ u₂).support) :
    u₁ = u₂ :=
  (B.φInv_mem_support u₁ v h₁).symm.trans (B.φInv_mem_support u₂ v h₂)

/-- For any $v \in \mathrm{supp}(\phi(u))$, evaluating `B.φ u' v` vanishes for all $u' \neq u$. -/
theorem RandomizedBloatMap.φ_apply_eq_zero_of_ne (B : RandomizedBloatMap n nStar)
    {u u' : Fin n → Bool} {v : Fin nStar → Bool}
    (hv : B.φInv v = u) (hne : u' ≠ u) :
    B.φ u' v = 0 := by
  by_contra h0
  exact hne ((B.φInv_mem_support u' v ((B.φ u').mem_support_iff v |>.mpr h0)).symm.trans hv)

/-- Transformed probability distribution $\pi_p = p.\mathrm{bind}\ \phi$ on $\{0,1\}^{n^*}$
induced by a source distribution $p$ on $\{0,1\}^n$ and a randomized bloat map `B`
(`main.tex`, line 193 and lines 323–328). -/
def RandomizedBloatMap.transformedPMF (B : RandomizedBloatMap n nStar)
    (p : PMF (Fin n → Bool)) : PMF (Fin nStar → Bool) :=
  p.bind B.φ

/-- Definitional unfolding of `RandomizedBloatMap.transformedPMF`. -/
lemma RandomizedBloatMap.transformedPMF_def (B : RandomizedBloatMap n nStar)
    (p : PMF (Fin n → Bool)) :
    B.transformedPMF p = p.bind B.φ := by rfl

/-- Pointwise evaluation of `B.transformedPMF p` at $v \in \{0,1\}^{n^*}$: since $\phi^{-1}(v)$
is the unique possible preimage of $v$, $\pi_p(v) = p(\phi^{-1}(v)) \cdot \phi(\phi^{-1}(v))(v)$. -/
theorem RandomizedBloatMap.transformedPMF_apply (B : RandomizedBloatMap n nStar)
    (p : PMF (Fin n → Bool)) (v : Fin nStar → Bool) :
    B.transformedPMF p v = p (B.φInv v) * B.φ (B.φInv v) v := by
  rw [transformedPMF_def, PMF.bind_apply, tsum_eq_single (B.φInv v)]
  intro u' hu'
  rw [B.φ_apply_eq_zero_of_ne rfl hu', mul_zero]

/-- Real-valued pointwise evaluation of `B.transformedPMF p` at $v \in \mathrm{supp}(\phi(u))$:
$(\pi_p(v)).\mathrm{toReal} = (p(u)).\mathrm{toReal} \cdot (\phi(u)(v)).\mathrm{toReal}$. -/
theorem RandomizedBloatMap.toReal_transformedPMF_apply_of_mem_support
    (B : RandomizedBloatMap n nStar) (p : PMF (Fin n → Bool))
    {u : Fin n → Bool} {v : Fin nStar → Bool} (hv : v ∈ (B.φ u).support) :
    (B.transformedPMF p v).toReal = (p u).toReal * (B.φ u v).toReal := by
  rw [B.transformedPMF_apply, B.φInv_mem_support u v hv, ENNReal.toReal_mul]

/-- Pushing forward the transformed distribution $\pi_p = B.\mathrm{transformedPMF}\ p$ along
$\phi^{-1}$ recovers the original distribution $p$. -/
@[simp, grind =]
theorem RandomizedBloatMap.map_φInv_transformedPMF (B : RandomizedBloatMap n nStar)
    (p : PMF (Fin n → Bool)) :
    (B.transformedPMF p).map B.φInv = p := by
  rw [transformedPMF_def, PMF.map_bind]
  simp only [B.map_φInv_φ, PMF.bind_pure]

/-- Fiber summation identity from `main.tex` line 193:
$p(u) = \sum_{v : \phi^{-1}(v) = u} \pi_p(v)$ for every $u \in \{0,1\}^n$. -/
theorem RandomizedBloatMap.toReal_apply_eq_sum_fiber [DecidableEq (Fin n → Bool)]
    (B : RandomizedBloatMap n nStar) (p : PMF (Fin n → Bool)) (u : Fin n → Bool) :
    (p u).toReal =
      ∑ v ∈ Finset.univ.filter (fun v : Fin nStar → Bool ↦ B.φInv v = u),
        (B.transformedPMF p v).toReal := by
  have hmap : ((B.transformedPMF p).map B.φInv u).toReal = (p u).toReal := by
    rw [B.map_φInv_transformedPMF]
  rw [← hmap, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun v _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvu : B.φInv v = u
  · simp [hvu]
  · simp [hvu, Ne.symm hvu]

/-- The compression-and-randomization cipher $cipher_{c\&r}$ (`main.tex`, Section 2.3,
lines 191–196) obtained by composing a randomized bloat map `B : RandomizedBloatMap n nStar`
with a symmetric cipher `E : SymmetricCipher nStar k m` on $\{0,1\}^{n^*}$. -/
def compressAndRandomizeCipher (B : RandomizedBloatMap n nStar)
    (E : SymmetricCipher nStar k m) : SymmetricCipher n k m where
  enc u K := (B.φ u).bind (fun v ↦ E.enc v K)
  dec c K := B.φInv (E.dec c K)
  dec_enc u K c hc := by
    rw [PMF.mem_support_bind_iff] at hc
    obtain ⟨v, hv, hcv⟩ := hc
    rw [E.dec_enc v K c hcv, B.φInv_mem_support u v hv]

/-- The induced randomized ciphertext map of `compressAndRandomizeCipher B E` equals
`fun u ↦ (B.φ u).bind E.toRandomMap`. -/
theorem compressAndRandomizeCipher_toRandomMap (B : RandomizedBloatMap n nStar)
    (E : SymmetricCipher nStar k m) :
    (compressAndRandomizeCipher B E).toRandomMap =
      fun u ↦ (B.φ u).bind E.toRandomMap := by
  ext u c
  simp only [SymmetricCipher.toRandomMap_apply, compressAndRandomizeCipher]
  rw [PMF.bind_comm]
  rfl

/-- For any source distribution $p$ on $\{0,1\}^n$, the ciphertext distribution of
`compressAndRandomizeCipher B E` on $M \sim p$ equals the ciphertext distribution of `E`
on $V \sim \pi_p = B.\mathrm{transformedPMF}\ p$. -/
theorem bind_compressAndRandomizeCipher_toRandomMap (B : RandomizedBloatMap n nStar)
    (E : SymmetricCipher nStar k m) (p : PMF (Fin n → Bool)) :
    p.bind (compressAndRandomizeCipher B E).toRandomMap =
      (B.transformedPMF p).bind E.toRandomMap := by
  rw [compressAndRandomizeCipher_toRandomMap, RandomizedBloatMap.transformedPMF_def,
    PMF.bind_bind]

end RandomizedBloatMap

end Papers.arxiv_2303_15258
