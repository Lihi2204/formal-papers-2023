module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Chaoping Xing, Yaqian Zhang,
   "Codes with Biochemical Constraints and Single Error Correction for DNA-Based Data Storage",
   arXiv:2307.00221 (v1), https://arxiv.org/abs/2307.00221v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00221.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Bit-Pair Encoding, Interleaving, and Constraint Preservation

This module formalizes the nucleotide-to-bit-pair correspondence and its constraint-preservation
properties in Section III (`\label{sec-3}`, lines 158–196) of
`main.tex` using standard Lean axioms:

1. **Bit-pair encoding $\tau : \Sigma_{\mathrm{DNA}} \leftrightarrow \mathbb{Z}_2 \times
   \mathbb{Z}_2$**:
   `dnaToBitPair`, `bitPairToDNA`, `dnaToBitPairEquiv`, and indicator characterizations
   (`dnaToBitPair_fst_eq_zero_iff`, `dnaToBitPair_snd_eq_one_iff`, `isTCBase_bitPairToDNA_iff`,
   `isGCBase_bitPairToDNA_iff`).
2. **Sequence interleaving and coordinate projections**:
   `interleaveToDNA`, `interleaveToDNA_inj`, `extractFirstBit`, `extractSecondBit`, and
   round-trip identities (`extractFirstBit_interleaveToDNA`, `extractSecondBit_interleaveToDNA`,
   `interleaveToDNA_extractBits`).
3. **Constraint preservation under $\tau$**:
   weight and window identities (`subword_interleaveToDNA`, `partitionSegment_interleaveToDNA`,
   `tcWeight_interleaveToDNA`, `gcWeight_interleaveToDNA`), TC-dominance preservation
   (`isTCDominant_interleaveToDNA_iff`, `isZeroDominant_extractFirstBit_iff`), GC-balance
   preservation (`isGCGloballyBalanced_interleaveToDNA_iff`,
   `isGCPartitionBalanced_interleaveToDNA_iff`, `isGCLocallyBalanced_interleaveToDNA_iff`), and
   run-length preservation (`IsRunLengthLimited.interleaveToDNA_left`,
   `IsRunLengthLimited.interleaveToDNA_right`).
4. **Cardinality relation $|S_{\mathrm{TC}}(m, n)| = |S_0(m, n)| \cdot 2^n$ and non-emptiness**:
   `tcDominantEquivZeroDominantProd`, `card_tcDominantSet_eq`, `zeroDominantSet_nonempty`,
   `card_zeroDominantSet_pos`, `tcDominantSet_nonempty`, `card_tcDominantSet_pos`,
   `zeroDominantSet_nonempty_of_odd`, and `tcDominantSet_nonempty_of_odd`.
5. **Interleaving of $0$-$m$-dominant and $\ell$-run-length limited sequences**:
   `interleaveToDNA_isSSA_and_isRunLengthLimited` and
   `interleaveToDNA_isSSA_and_isRunLengthLimited_of_odd`.

## Main declarations

* `Papers.arxiv_2307_00221.dnaToBitPair`, `Papers.arxiv_2307_00221.bitPairToDNA`,
  `Papers.arxiv_2307_00221.dnaToBitPairEquiv`
* `Papers.arxiv_2307_00221.interleaveToDNA`,
  `Papers.arxiv_2307_00221.extractFirstBit`, `Papers.arxiv_2307_00221.extractSecondBit`
* `Papers.arxiv_2307_00221.isTCDominant_interleaveToDNA_iff`,
  `Papers.arxiv_2307_00221.isGCGloballyBalanced_interleaveToDNA_iff`,
  `Papers.arxiv_2307_00221.isGCPartitionBalanced_interleaveToDNA_iff`,
  `Papers.arxiv_2307_00221.isGCLocallyBalanced_interleaveToDNA_iff`,
  `Papers.arxiv_2307_00221.IsRunLengthLimited.interleaveToDNA_left`,
  `Papers.arxiv_2307_00221.IsRunLengthLimited.interleaveToDNA_right`
* `Papers.arxiv_2307_00221.tcDominantEquivZeroDominantProd`,
  `Papers.arxiv_2307_00221.card_tcDominantSet_eq`,
  `Papers.arxiv_2307_00221.zeroDominantSet_nonempty_of_odd`,
  `Papers.arxiv_2307_00221.tcDominantSet_nonempty_of_odd`
* `Papers.arxiv_2307_00221.interleaveToDNA_isSSA_and_isRunLengthLimited`,
  `Papers.arxiv_2307_00221.interleaveToDNA_isSSA_and_isRunLengthLimited_of_odd`

## Source correspondence

* Section III (`\label{TC-3}`, first sentence, line 161):
  `tcDominantEquivZeroDominantProd`, `card_tcDominantSet_eq`,
  `zeroDominantSet_nonempty`, `card_zeroDominantSet_pos`, `tcDominantSet_nonempty`,
  `card_tcDominantSet_pos`, `zeroDominantSet_nonempty_of_odd`,
  `tcDominantSet_nonempty_of_odd`.
* Section III, Equation (1) (`\label{correspondence}`, lines 184–190): `dnaToBitPair`,
  `bitPairToDNA`, `dnaToBitPairEquiv`, `interleaveToDNA`, `extractFirstBit`,
  `extractSecondBit`.
* Section III, Lemma 3 (`\label{lemB}`, lines 192–195):
  `interleaveToDNA_isSSA_and_isRunLengthLimited`,
  `interleaveToDNA_isSSA_and_isRunLengthLimited_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00221

/-! ### Bit-Pair Encoding $\tau : \Sigma_{\mathrm{DNA}} \leftrightarrow \mathbb{Z}_2 \times
\mathbb{Z}_2$ -/

/-- The nucleotide-to-bit-pair encoding $\tau : \Sigma_{\mathrm{DNA}} \to \mathbb{Z}_2 \times
\mathbb{Z}_2$ defined by $\tau(\mathrm{T}) = (0, 0)$, $\tau(\mathrm{C}) = (0, 1)$,
$\tau(\mathrm{A}) = (1, 0)$, $\tau(\mathrm{G}) = (1, 1)$. -/
def dnaToBitPair : DNABase → ZMod 2 × ZMod 2
  | .T => (0, 0) | .C => (0, 1) | .A => (1, 0) | .G => (1, 1)

@[simp, grind =] theorem dnaToBitPair_T : dnaToBitPair .T = (0, 0) := by rfl
@[simp, grind =] theorem dnaToBitPair_C : dnaToBitPair .C = (0, 1) := by rfl
@[simp, grind =] theorem dnaToBitPair_A : dnaToBitPair .A = (1, 0) := by rfl
@[simp, grind =] theorem dnaToBitPair_G : dnaToBitPair .G = (1, 1) := by rfl

/-- The inverse bit-pair-to-nucleotide decoding $\tau^{-1} : \mathbb{Z}_2 \times \mathbb{Z}_2 \to
\Sigma_{\mathrm{DNA}}$. -/
def bitPairToDNA (p : ZMod 2 × ZMod 2) : DNABase :=
  if p.1 = 0 then (if p.2 = 0 then .T else .C) else (if p.2 = 0 then .A else .G)

theorem bitPairToDNA_def (p : ZMod 2 × ZMod 2) :
    bitPairToDNA p =
      if p.1 = 0 then (if p.2 = 0 then .T else .C) else (if p.2 = 0 then .A else .G) := by rfl

@[simp, grind =] theorem bitPairToDNA_zero_zero : bitPairToDNA (0, 0) = .T := by rfl
@[simp, grind =] theorem bitPairToDNA_zero_one : bitPairToDNA (0, 1) = .C := by rfl
@[simp, grind =] theorem bitPairToDNA_one_zero : bitPairToDNA (1, 0) = .A := by rfl
@[simp, grind =] theorem bitPairToDNA_one_one : bitPairToDNA (1, 1) = .G := by rfl

@[simp, grind =] theorem bitPairToDNA_dnaToBitPair (b : DNABase) :
    bitPairToDNA (dnaToBitPair b) = b := by cases b <;> rfl

@[simp, grind =] theorem dnaToBitPair_bitPairToDNA (p : ZMod 2 × ZMod 2) :
    dnaToBitPair (bitPairToDNA p) = p := by
  rcases p with ⟨b₁, b₂⟩; fin_cases b₁ <;> fin_cases b₂ <;> rfl

/-- The nucleotide-to-bit-pair bijection $\tau : \Sigma_{\mathrm{DNA}} \simeq \mathbb{Z}_2 \times
\mathbb{Z}_2$. -/
def dnaToBitPairEquiv : DNABase ≃ ZMod 2 × ZMod 2 where
  toFun := dnaToBitPair
  invFun := bitPairToDNA
  left_inv := bitPairToDNA_dnaToBitPair
  right_inv := dnaToBitPair_bitPairToDNA

@[simp, grind =] theorem dnaToBitPairEquiv_apply (b : DNABase) :
    dnaToBitPairEquiv b = dnaToBitPair b := by rfl

@[simp, grind =] theorem dnaToBitPairEquiv_symm_apply (p : ZMod 2 × ZMod 2) :
    dnaToBitPairEquiv.symm p = bitPairToDNA p := by rfl

/-- The first bit of $\tau(b)$ is $0$ if and only if $b \in \{\mathrm{T}, \mathrm{C}\}$. -/
@[simp, grind =] theorem dnaToBitPair_fst_eq_zero_iff (b : DNABase) :
    (dnaToBitPair b).1 = 0 ↔ isTCBase b = true := by cases b <;> simp

/-- The second bit of $\tau(b)$ is $1$ if and only if $b \in \{\mathrm{G}, \mathrm{C}\}$. -/
@[simp, grind =] theorem dnaToBitPair_snd_eq_one_iff (b : DNABase) :
    (dnaToBitPair b).2 = 1 ↔ isGCBase b = true := by cases b <;> simp

@[simp, grind =] theorem isTCBase_bitPairToDNA_iff (b₁ b₂ : ZMod 2) :
    isTCBase (bitPairToDNA (b₁, b₂)) = true ↔ b₁ = 0 := by
  rw [← dnaToBitPair_fst_eq_zero_iff, dnaToBitPair_bitPairToDNA]

@[simp, grind =] theorem isGCBase_bitPairToDNA_iff (b₁ b₂ : ZMod 2) :
    isGCBase (bitPairToDNA (b₁, b₂)) = true ↔ b₂ = 1 := by
  rw [← dnaToBitPair_snd_eq_one_iff, dnaToBitPair_bitPairToDNA]

/-! ### Sequence Interleaving and Coordinate Projections -/

/-- Sequence interleaving $\tau^{-1}(\bm{c} \parallel \bm{d}) \in \Sigma_{\mathrm{DNA}}^n$ of two
binary sequences $\bm{c}, \bm{d} \in \mathbb{Z}_2^n$. -/
def interleaveToDNA {n : ℕ} (c d : Fin n → ZMod 2) : Fin n → DNABase :=
  fun i ↦ bitPairToDNA (c i, d i)

theorem interleaveToDNA_def {n : ℕ} (c d : Fin n → ZMod 2) :
    interleaveToDNA c d = fun i ↦ bitPairToDNA (c i, d i) := by rfl

@[simp, grind =] theorem interleaveToDNA_apply {n : ℕ} (c d : Fin n → ZMod 2) (i : Fin n) :
    interleaveToDNA c d i = bitPairToDNA (c i, d i) := by rfl

@[grind =] theorem dnaToBitPair_interleaveToDNA {n : ℕ} (c d : Fin n → ZMod 2) (i : Fin n) :
    dnaToBitPair (interleaveToDNA c d i) = (c i, d i) := by simp [interleaveToDNA_apply]

/-- Sequence interleaving $\tau^{-1}(\bm{c} \parallel \bm{d})$ is jointly injective in $(\bm{c},
\bm{d})$. -/
theorem interleaveToDNA_inj {n : ℕ} {c₁ d₁ c₂ d₂ : Fin n → ZMod 2} :
    interleaveToDNA c₁ d₁ = interleaveToDNA c₂ d₂ ↔ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨hc, hd⟩ ↦ by rw [hc, hd]⟩
  · simpa using congrArg (fun b ↦ (dnaToBitPair b).1) (congrFun h i)
  · simpa using congrArg (fun b ↦ (dnaToBitPair b).2) (congrFun h i)

/-- Extract the first binary stream $\bm{c} \in \mathbb{Z}_2^n$ from a DNA sequence
$\bm{x} = \tau^{-1}(\bm{c} \parallel \bm{d}) \in \Sigma_{\mathrm{DNA}}^n$. -/
def extractFirstBit {n : ℕ} (x : Fin n → DNABase) : Fin n → ZMod 2 :=
  fun i ↦ (dnaToBitPair (x i)).1

theorem extractFirstBit_def {n : ℕ} (x : Fin n → DNABase) :
    extractFirstBit x = fun i ↦ (dnaToBitPair (x i)).1 := by rfl

@[simp, grind =] theorem extractFirstBit_apply {n : ℕ} (x : Fin n → DNABase) (i : Fin n) :
    extractFirstBit x i = (dnaToBitPair (x i)).1 := by rfl

/-- Extract the second binary stream $\bm{d} \in \mathbb{Z}_2^n$ from a DNA sequence
$\bm{x} = \tau^{-1}(\bm{c} \parallel \bm{d}) \in \Sigma_{\mathrm{DNA}}^n$. -/
def extractSecondBit {n : ℕ} (x : Fin n → DNABase) : Fin n → ZMod 2 :=
  fun i ↦ (dnaToBitPair (x i)).2

theorem extractSecondBit_def {n : ℕ} (x : Fin n → DNABase) :
    extractSecondBit x = fun i ↦ (dnaToBitPair (x i)).2 := by rfl

@[simp, grind =] theorem extractSecondBit_apply {n : ℕ} (x : Fin n → DNABase) (i : Fin n) :
    extractSecondBit x i = (dnaToBitPair (x i)).2 := by rfl

@[simp, grind =] theorem extractFirstBit_interleaveToDNA {n : ℕ} (c d : Fin n → ZMod 2) :
    extractFirstBit (interleaveToDNA c d) = c := by funext i; simp

@[simp, grind =] theorem extractSecondBit_interleaveToDNA {n : ℕ} (c d : Fin n → ZMod 2) :
    extractSecondBit (interleaveToDNA c d) = d := by funext i; simp

@[simp, grind =] theorem interleaveToDNA_extractBits {n : ℕ} (x : Fin n → DNABase) :
    interleaveToDNA (extractFirstBit x) (extractSecondBit x) = x := by
  funext i; simp

/-! ### Constraint Preservation under $\tau$ -/

@[simp, grind =] theorem subword_interleaveToDNA {n : ℕ} (c d : Fin n → ZMod 2) (i k : ℕ)
    (h : i + k ≤ n) :
    subword (interleaveToDNA c d) i k h =
      interleaveToDNA (subword c i k h) (subword d i k h) := by
  funext j
  simp only [subword_apply, interleaveToDNA_apply]

@[simp, grind =] theorem partitionSegment_interleaveToDNA {n s : ℕ} (c d : Fin n → ZMod 2)
    (i : Fin (n / s)) (hs : s ∣ n) :
    partitionSegment (interleaveToDNA c d) i hs =
      interleaveToDNA (partitionSegment c i hs) (partitionSegment d i hs) := by
  funext j
  simp only [partitionSegment_apply, interleaveToDNA_apply]

/-- The TC weight of $\tau^{-1}(\bm{c} \parallel \bm{d})$ equals the zero weight of $\bm{c}$. -/
@[simp, grind =] theorem tcWeight_interleaveToDNA {n : ℕ} (c d : Fin n → ZMod 2) :
    tcWeight (interleaveToDNA c d) = zeroWeight c := by
  rw [tcWeight_def, zeroWeight_def]
  simp

/-- The GC weight of $\tau^{-1}(\bm{c} \parallel \bm{d})$ equals the Hamming weight of
$\bm{d}$. -/
@[simp, grind =] theorem gcWeight_interleaveToDNA {n : ℕ} (c d : Fin n → ZMod 2) :
    gcWeight (interleaveToDNA c d) = binWeight d := by
  rw [gcWeight_def, binWeight_def]
  simp

/-- The interleaved DNA sequence $\tau^{-1}(\bm{c} \parallel \bm{d})$ is TC-$m$-dominant if and
only if $\bm{c}$ is $0$-$m$-dominant. -/
@[grind =] theorem isTCDominant_interleaveToDNA_iff {n : ℕ} (m : ℕ) (c d : Fin n → ZMod 2) :
    IsTCDominant m (interleaveToDNA c d) ↔ IsZeroDominant m c := by
  rw [isTCDominant_def, isZeroDominant_def]
  simp

/-- A DNA sequence $\bm{x}$ is TC-$m$-dominant if and only if its first bit stream
`extractFirstBit x` is $0$-$m$-dominant. -/
@[grind =] theorem isZeroDominant_extractFirstBit_iff {n : ℕ} (m : ℕ) (x : Fin n → DNABase) :
    IsZeroDominant m (extractFirstBit x) ↔ IsTCDominant m x := by
  conv_rhs => rw [← interleaveToDNA_extractBits x]
  rw [isTCDominant_interleaveToDNA_iff]

/-- The interleaved DNA sequence $\tau^{-1}(\bm{c} \parallel \bm{d})$ is GC-$\varepsilon$-globally
balanced if and only if $\bm{d}$ is $\varepsilon$-globally balanced. -/
@[simp, grind =] theorem isGCGloballyBalanced_interleaveToDNA_iff {n : ℕ} (ε : ℝ)
    (c d : Fin n → ZMod 2) :
    IsGCGloballyBalanced ε (interleaveToDNA c d) ↔ IsBinGloballyBalanced ε d := by
  simp [isGCGloballyBalanced_def, isBinGloballyBalanced_def]

/-- The interleaved DNA sequence $\tau^{-1}(\bm{c} \parallel \bm{d})$ is
GC-$(s, \varepsilon)$-partition balanced if and only if $\bm{d}$ is $(s, \varepsilon)$-partition
balanced. -/
@[simp, grind =] theorem isGCPartitionBalanced_interleaveToDNA_iff {n : ℕ} (s : ℕ) (ε : ℝ)
    (c d : Fin n → ZMod 2) :
    IsGCPartitionBalanced s ε (interleaveToDNA c d) ↔ IsBinPartitionBalanced s ε d := by
  simp [isGCPartitionBalanced_def, isBinPartitionBalanced_def]

/-- The interleaved DNA sequence $\tau^{-1}(\bm{c} \parallel \bm{d})$ is
GC-$(s, \varepsilon)$-locally balanced if and only if $\bm{d}$ is $(s, \varepsilon)$-locally
balanced. -/
@[simp, grind =] theorem isGCLocallyBalanced_interleaveToDNA_iff {n : ℕ} (s : ℕ) (ε : ℝ)
    (c d : Fin n → ZMod 2) :
    IsGCLocallyBalanced s ε (interleaveToDNA c d) ↔ IsBinLocallyBalanced s ε d := by
  simp [isGCLocallyBalanced_def, isBinLocallyBalanced_def]

/-- If $\bm{c}$ is $\ell$-run-length limited, then $\tau^{-1}(\bm{c} \parallel \bm{d})$ is
$\ell$-run-length limited for any $\bm{d}$. -/
theorem IsRunLengthLimited.interleaveToDNA_left {n ℓ : ℕ} {c : Fin n → ZMod 2}
    (hc : IsRunLengthLimited ℓ c) (d : Fin n → ZMod 2) :
    IsRunLengthLimited ℓ (interleaveToDNA c d) := by
  rw [isRunLengthLimited_def] at hc ⊢
  intro i k hi hconst
  refine hc i k hi fun a b ↦ ?_
  simpa using congrArg (fun x ↦ (dnaToBitPair x).1) (hconst a b)

/-- If $\bm{d}$ is $\ell$-run-length limited, then $\tau^{-1}(\bm{c} \parallel \bm{d})$ is
$\ell$-run-length limited for any $\bm{c}$. -/
theorem IsRunLengthLimited.interleaveToDNA_right {n ℓ : ℕ} (c : Fin n → ZMod 2)
    {d : Fin n → ZMod 2} (hd : IsRunLengthLimited ℓ d) :
    IsRunLengthLimited ℓ (interleaveToDNA c d) := by
  rw [isRunLengthLimited_def] at hd ⊢
  intro i k hi hconst
  refine hd i k hi fun a b ↦ ?_
  simpa using congrArg (fun x ↦ (dnaToBitPair x).2) (hconst a b)

/-! ### Bijection and Cardinality of $S_{\mathrm{TC}}(m, n)$ -/

/-- Canonical bijection $S_{\mathrm{TC}}(m, n) \simeq S_0(m, n) \times \mathbb{Z}_2^n$ induced by
the bit-pair encoding $\tau$. -/
noncomputable def tcDominantEquivZeroDominantProd (m n : ℕ) :
    tcDominantSet m n ≃ zeroDominantSet m n × (Fin n → ZMod 2) where
  toFun x :=
    ⟨⟨extractFirstBit x.1,
      mem_zeroDominantSet.mpr ((isZeroDominant_extractFirstBit_iff m x.1).mpr
        (mem_tcDominantSet.mp x.2))⟩,
     extractSecondBit x.1⟩
  invFun p :=
    ⟨interleaveToDNA p.1.1 p.2,
     mem_tcDominantSet.mpr ((isTCDominant_interleaveToDNA_iff m p.1.1 p.2).mpr
       (mem_zeroDominantSet.mp p.1.2))⟩
  left_inv x := by ext i; exact congrFun (interleaveToDNA_extractBits x.1) i
  right_inv p := by rcases p with ⟨⟨c, hc⟩, d⟩; ext i <;> simp

/-- Exact cardinality relation $|S_{\mathrm{TC}}(m, n)| = |S_0(m, n)| \cdot 2^n$. -/
theorem card_tcDominantSet_eq (m n : ℕ) :
    (tcDominantSet m n).card = (zeroDominantSet m n).card * 2 ^ n := by
  have h := Fintype.card_congr (tcDominantEquivZeroDominantProd m n)
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    ZMod.card, Finset.prod_const, Finset.card_univ] at h
  exact h

/-- The all-zero word of length $n$ has zero weight $n$. -/
@[simp, grind =] theorem zeroWeight_const_zero (n : ℕ) :
    zeroWeight (fun _ : Fin n ↦ (0 : ZMod 2)) = n := by
  rw [zeroWeight_def]
  simp

/-- The all-$\mathrm{T}$ DNA sequence of length $n$ has TC weight $n$. -/
@[simp, grind =] theorem tcWeight_const_T (n : ℕ) :
    tcWeight (fun _ : Fin n ↦ (.T : DNABase)) = n := by
  rw [tcWeight_def]
  simp

/-- For every $m > 0$, the all-zero sequence of length $n$ is $0$-$m$-dominant. -/
theorem isZeroDominant_const_zero {m n : ℕ} (hm : 0 < m) :
    IsZeroDominant m (fun _ : Fin n ↦ (0 : ZMod 2)) := by
  rw [isZeroDominant_iff_mul]
  intro i hi
  have hsub : subword (fun _ : Fin n ↦ (0 : ZMod 2)) i m hi = fun _ : Fin m ↦ 0 := by
    funext j; simp [subword_apply]
  rw [hsub, zeroWeight_const_zero]
  omega

/-- For every $m > 0$, the all-$\mathrm{T}$ DNA sequence of length $n$ is TC-$m$-dominant. -/
theorem isTCDominant_const_T {m n : ℕ} (hm : 0 < m) :
    IsTCDominant m (fun _ : Fin n ↦ (.T : DNABase)) := by
  rw [isTCDominant_iff_mul]
  intro i hi
  have hsub :
      subword (fun _ : Fin n ↦ (.T : DNABase)) i m hi = fun _ : Fin m ↦ (.T : DNABase) := by
    funext j; simp [subword_apply]
  rw [hsub, tcWeight_const_T]
  omega

/-- For every $m > 0$ and $n$, the set $S_0(m, n)$ is non-empty. -/
theorem zeroDominantSet_nonempty {m n : ℕ} (hm : 0 < m) :
    (zeroDominantSet m n).Nonempty :=
  ⟨fun _ ↦ 0, mem_zeroDominantSet.mpr (isZeroDominant_const_zero hm)⟩

/-- For every $m > 0$ and $n$, $|S_0(m, n)| > 0$. -/
theorem card_zeroDominantSet_pos {m n : ℕ} (hm : 0 < m) :
    0 < (zeroDominantSet m n).card :=
  Finset.card_pos.mpr (zeroDominantSet_nonempty hm)

/-- For every $m > 0$ and $n$, the set $S_{\mathrm{TC}}(m, n)$ is non-empty. -/
theorem tcDominantSet_nonempty {m n : ℕ} (hm : 0 < m) :
    (tcDominantSet m n).Nonempty :=
  ⟨fun _ ↦ .T, mem_tcDominantSet.mpr (isTCDominant_const_T hm)⟩

/-- For every $m > 0$ and $n$, $|S_{\mathrm{TC}}(m, n)| > 0$. -/
theorem card_tcDominantSet_pos {m n : ℕ} (hm : 0 < m) :
    0 < (tcDominantSet m n).card :=
  Finset.card_pos.mpr (tcDominantSet_nonempty hm)

/-- For every odd $m$ and $n$, the set $S_0(m, n)$ is non-empty. -/
theorem zeroDominantSet_nonempty_of_odd {m n : ℕ} (hm : Odd m) :
    (zeroDominantSet m n).Nonempty :=
  zeroDominantSet_nonempty hm.pos

/-- For every odd $m$ and $n$, the set $S_{\mathrm{TC}}(m, n)$ is non-empty. -/
theorem tcDominantSet_nonempty_of_odd {m n : ℕ} (hm : Odd m) :
    (tcDominantSet m n).Nonempty :=
  tcDominantSet_nonempty hm.pos

/-! ### Interleaving $0$-$m$-Dominant and $\ell$-Run-Length Limited Sequences -/

/-- If $\bm{c} \in \mathbb{Z}_2^n$ is $0$-$m$-dominant and $\bm{d} \in \mathbb{Z}_2^n$ is
$\ell$-run-length limited, then $\tau^{-1}(\bm{c} \parallel \bm{d}) \in \Sigma_{\mathrm{DNA}}^n$
is both $m$-SSA and $\ell$-run-length limited. -/
theorem interleaveToDNA_isSSA_and_isRunLengthLimited {n m ℓ : ℕ} {c d : Fin n → ZMod 2}
    (hc : IsZeroDominant m c) (hd : IsRunLengthLimited ℓ d) :
    IsSSA m (interleaveToDNA c d) ∧ IsRunLengthLimited ℓ (interleaveToDNA c d) :=
  ⟨((isTCDominant_interleaveToDNA_iff m c d).mpr hc).isSSA, hd.interleaveToDNA_right c⟩

/-- Specialization of interleaving to odd stem lengths $m$: when $m$ is odd,
$\bm{c} \in \mathbb{Z}_2^n$ is $0$-$m$-dominant, and $\bm{d} \in \mathbb{Z}_2^n$ is
$\ell$-run-length limited, $\tau^{-1}(\bm{c} \parallel \bm{d})$ is $m$-SSA and $\ell$-run-length
limited, and $S_{\mathrm{TC}}(m, n)$ is non-empty. -/
theorem interleaveToDNA_isSSA_and_isRunLengthLimited_of_odd {n m ℓ : ℕ} (hm : Odd m)
    {c d : Fin n → ZMod 2} (hc : IsZeroDominant m c) (hd : IsRunLengthLimited ℓ d) :
    IsSSA m (interleaveToDNA c d) ∧ IsRunLengthLimited ℓ (interleaveToDNA c d) ∧
      (tcDominantSet m n).Nonempty :=
  ⟨((isTCDominant_interleaveToDNA_iff m c d).mpr hc).isSSA, hd.interleaveToDNA_right c,
    tcDominantSet_nonempty_of_odd hm⟩

end Papers.arxiv_2307_00221
