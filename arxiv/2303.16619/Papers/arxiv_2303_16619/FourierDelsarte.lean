module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Elyassaf Loyfer, "An
   Elementary Proof of the First LP Bound on the Rate of Binary Codes", arXiv:2303.16619 (v1),
   https://arxiv.org/abs/2303.16619. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup

/-!
# Sections 1–3: Binary Codes, Fourier Analysis on $\mathbb{F}_2^n$, and Delsarte's LP

This module formalizes Sections 1, 2, and 3 of Linial and Loyfer, *An Elementary Proof of the
First LP Bound on the Rate of Binary Codes* (`arXiv:2303.16619v1`):

1. **Section 1 (Introduction)**: the binary Hamming cube $\mathbb{F}_2^n = \mathrm{Fin}\,n \to
   \mathrm{ZMod}\,2$, minimum distance $\mathrm{dist}(C)$ via `Set.hammingMinDist`, extremal code
   size $A(n, d) = \mathrm{TauCeti.maxHammingCodeCard}\,2\,n\,d$, code rate
   $R(C) = n^{-1}\log_2(|C|)$, asymptotic rate
   $\mathcal{R}(\delta) = \limsup_{n \to \infty} n^{-1}\log_2 A(n, \lfloor \delta n \rfloor)$,
   base-$2$ binary entropy $H(p) = \mathrm{Real.binEntropy}(p) / \ln 2$, and the MRRW first LP
   bound function $H(1/2 - \sqrt{\delta(1 - \delta)})$.
2. **Section 2 (Preliminaries)**: uniform inner product $\langle f, g \rangle$, Fourier characters
   $\chi_x(y) = (-1)^{\langle x, y \rangle}$, character orthonormality, Fourier transform
   $\widehat{f}(x) = \langle \chi_x, f \rangle$, Fourier inversion, Parseval's theorem
   $\langle f, g \rangle = \langle \widehat{f}, \widehat{g} \rangle$, physical convolution
   $(f * g)(x) = 2^{-n}\sum_y f(y)g(x + y)$, spectral convolution
   $(\widehat{f} * \widehat{g})(x) = \sum_y \widehat{f}(y)\widehat{g}(x + y)$, and the convolution
   theorems $\widehat{f * g} = \widehat{f} \cdot \widehat{g}$ and
   $\widehat{f \cdot g} = \widehat{f} *_{\mathrm{Fourier}} \widehat{g}$.
3. **Section 3 (Upper Bound on $A(n, d)$ through Delsarte's LP)**: code indicator $\mathbbm{1}_C$,
   autocorrelation $f_C = \frac{2^n}{|C|}(\mathbbm{1}_C * \mathbbm{1}_C)$, Delsarte's primal LP
   and dual LP feasibility, the dual bound $A(n, d) \le g(0)/\widehat{g}(0)$, and the
   Navon–Samorodnitsky product construction $g = \phi \cdot \Gamma^2$ yielding
   $A(n, d) \le g(0)/\widehat{g}(0) \le \phi(0)\cdot |\mathrm{supp}(\widehat{\Gamma})|$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2303_16619

open Finset Filter Topology

/-! ### 1. Binary Hamming Cube, Extremal Code Size, Entropy, and Asymptotic Rate -/

/-- The binary Hamming cube $\mathbb{F}_2^n$, modeled on the canonical carrier
`Fin n → ZMod 2`. -/
abbrev BinaryCube (n : ℕ) : Type := Fin n → ZMod 2

/-- Cardinality of the binary Hamming cube $\mathbb{F}_2^n$ is $2^n$. -/
theorem card_binaryCube (n : ℕ) : Fintype.card (BinaryCube n) = 2 ^ n := by
  simp [BinaryCube]

/-- On $\mathbb{F}_2^n$, every vector satisfies $x + x = 0$. -/
theorem binaryCube_add_self {n : ℕ} (x : BinaryCube n) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

/-- On $\mathbb{F}_2^n$, negation is the identity ($-x = x$). -/
theorem binaryCube_neg {n : ℕ} (x : BinaryCube n) : -x = x := by
  ext i; exact CharTwo.neg_eq (x i)

/-- On $\mathbb{F}_2^n$, subtraction coincides with addition ($x - y = x + y$). -/
theorem binaryCube_sub_eq_add {n : ℕ} (x y : BinaryCube n) : x - y = x + y := by
  rw [sub_eq_add_neg, binaryCube_neg]

/-- On $\mathbb{F}_2^n$, Hamming distance $\mathrm{hammingDist}\,x\,y$ equals the Hamming weight
$|x + y| = \mathrm{hammingNorm}(x + y)$ (Section 1, line 73). -/
theorem hammingDist_eq_hammingNorm_add {n : ℕ} (x y : BinaryCube n) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm, binaryCube_neg]

/-- Extremal binary code size $A(n, d) := \max \{ |C| : C \subseteq \mathbb{F}_2^n,\
\mathrm{dist}(C) \ge d \}$, defined directly via `TauCeti.maxHammingCodeCard 2 n d`. -/
def maxBinaryCodeSize (n d : ℕ) : ℕ := TauCeti.maxHammingCodeCard 2 n d

theorem maxBinaryCodeSize_def (n d : ℕ) :
    maxBinaryCodeSize n d = TauCeti.maxHammingCodeCard 2 n d := rfl

/-- $A(n, d)$ is strictly positive for all $n, d \in \mathbb{N}$. -/
theorem maxBinaryCodeSize_pos (n d : ℕ) : 0 < maxBinaryCodeSize n d :=
  TauCeti.maxHammingCodeCard_pos (by decide : 1 ≤ 2) n d

/-- Every binary code $C \subseteq \mathbb{F}_2^n$ whose distinct codewords have pairwise Hamming
distance at least $d$ satisfies $|C| \le A(n, d)$. -/
theorem card_le_maxBinaryCodeSize {n d : ℕ} {C : Finset (BinaryCube n)}
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card ≤ maxBinaryCodeSize n d :=
  TauCeti.card_le_maxHammingCodeCard hC (Fintype.card_fin n) (ZMod.card 2)

/-- Every binary code $C \subseteq \mathbb{F}_2^n$ with minimum distance
`Set.hammingMinDist (C : Set (BinaryCube n)) ≥ d` satisfies $|C| \le A(n, d)$. -/
theorem card_le_maxBinaryCodeSize_of_hammingMinDist {n d : ℕ} {C : Finset (BinaryCube n)}
    (hd : d ≤ Set.hammingMinDist (C : Set (BinaryCube n))) :
    C.card ≤ maxBinaryCodeSize n d :=
  card_le_maxBinaryCodeSize fun _ hx _ hy hxy ↦ hd.trans (Set.hammingMinDist_le hx hy hxy)

/-- Attainment of $A(n, d)$ by a binary code $C \subseteq \mathbb{F}_2^n$ of pairwise distance at
least $d$. -/
theorem exists_binaryCode_card_eq_maxBinaryCodeSize (n d : ℕ) :
    ∃ C : Finset (BinaryCube n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ C.card = maxBinaryCodeSize n d :=
  TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 n d

/-- Universal upper bound $A(n, d) \le 2^n$. -/
theorem maxBinaryCodeSize_le_two_pow (n d : ℕ) : maxBinaryCodeSize n d ≤ 2 ^ n := by
  obtain ⟨C, _, hcard⟩ := exists_binaryCode_card_eq_maxBinaryCodeSize n d
  exact hcard ▸ (C.card_le_univ).trans_eq (by simp)

/-- At $d = 0$, $A(n, 0) = 2^n$. -/
@[simp] theorem maxBinaryCodeSize_zero (n : ℕ) : maxBinaryCodeSize n 0 = 2 ^ n := by
  refine le_antisymm (maxBinaryCodeSize_le_two_pow n 0) ?_
  simpa using card_le_maxBinaryCodeSize (n := n) (d := 0) (C := Finset.univ)
    (fun _ _ _ _ _ ↦ Nat.zero_le _)

/-- Rate $R(C) := n^{-1} \log_2(|C|)$ of a binary code $C \subseteq \mathbb{F}_2^n$ (Section 1,
line 80, where the source text contains a typographical slip $\log_n$ for $\log_2$; cf.\ the
asymptotic rate definition on line 85). -/
def codeRate {n : ℕ} (C : Finset (BinaryCube n)) : ℝ := (n : ℝ)⁻¹ * Real.logb 2 (C.card : ℝ)

theorem codeRate_def {n : ℕ} (C : Finset (BinaryCube n)) :
    codeRate C = (n : ℝ)⁻¹ * Real.logb 2 (C.card : ℝ) := rfl

/-- Extremal finite-length rate $n^{-1} \log_2 A(n, \lfloor \delta n \rfloor)$ appearing in the
definition of $\mathcal{R}(\delta)$ (Section 1, line 85). -/
def extremalRateSeq (δ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * Real.logb 2 (maxBinaryCodeSize n ⌊δ * (n : ℝ)⌋₊ : ℝ)

theorem extremalRateSeq_def (δ : ℝ) (n : ℕ) :
    extremalRateSeq δ n =
      (n : ℝ)⁻¹ * Real.logb 2 (maxBinaryCodeSize n ⌊δ * (n : ℝ)⌋₊ : ℝ) := rfl

/-- For every $\delta \in \mathbb{R}$ and $n \in \mathbb{N}$,
$0 \le \mathrm{extremalRateSeq}\,\delta\,n \le 1$. -/
theorem extremalRateSeq_mem_Icc (δ : ℝ) (n : ℕ) :
    extremalRateSeq δ n ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [extremalRateSeq]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hA_pos : (1 : ℝ) ≤ (maxBinaryCodeSize n ⌊δ * (n : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast maxBinaryCodeSize_pos n ⌊δ * (n : ℝ)⌋₊
  have hA_le : (maxBinaryCodeSize n ⌊δ * (n : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast maxBinaryCodeSize_le_two_pow n ⌊δ * (n : ℝ)⌋₊
  refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (Real.logb_nonneg (by norm_num) hA_pos), ?_⟩
  rw [extremalRateSeq_def, inv_mul_le_iff₀ hn_pos, mul_one]
  calc Real.logb 2 (maxBinaryCodeSize n ⌊δ * (n : ℝ)⌋₊ : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hA_le
    _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- The sequence `extremalRateSeq δ` is bounded and cobounded under `atTop`. -/
theorem isBoundedUnder_le_extremalRateSeq (δ : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (extremalRateSeq δ) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ (extremalRateSeq_mem_Icc δ n).2)⟩

theorem isCoboundedUnder_le_extremalRateSeq (δ : ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop (extremalRateSeq δ) :=
  isCoboundedUnder_le_of_eventually_le atTop (x := 0)
    (Eventually.of_forall fun n ↦ (extremalRateSeq_mem_Icc δ n).1)

/-- The asymptotic rate function
$\mathcal{R}(\delta) := \limsup_{n \to \infty} n^{-1} \log_2 A(n, \lfloor \delta n \rfloor)$
(Section 1, display line 85). -/
def asymptoticRate (δ : ℝ) : ℝ := limsup (extremalRateSeq δ) atTop

theorem asymptoticRate_def (δ : ℝ) : asymptoticRate δ = limsup (extremalRateSeq δ) atTop := rfl

/-- $\mathcal{R}(0) = 1$ (Section 1, line 87). -/
theorem asymptoticRate_zero : asymptoticRate 0 = 1 := by
  rw [asymptoticRate_def]
  have hev : extremalRateSeq 0 =ᶠ[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [extremalRateSeq_def, Real.logb_pow, hn_ne]
  rw [limsup_congr hev, limsup_const]

/-- Base-$2$ binary entropy function
$H(p) := \mathrm{Real.binEntropy}(p) / \ln 2 = -p\log_2 p - (1 - p)\log_2(1 - p)$
(Section 1, line 95). -/
def binaryEntropyBase2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

theorem binaryEntropyBase2_def (p : ℝ) :
    binaryEntropyBase2 p = Real.binEntropy p / Real.log 2 := rfl

@[simp] theorem binaryEntropyBase2_zero : binaryEntropyBase2 0 = 0 := by simp [binaryEntropyBase2]
@[simp] theorem binaryEntropyBase2_one : binaryEntropyBase2 1 = 0 := by simp [binaryEntropyBase2]

@[simp] theorem binaryEntropyBase2_two_inv : binaryEntropyBase2 2⁻¹ = 1 := by
  rw [binaryEntropyBase2_def, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

theorem binaryEntropyBase2_one_half : binaryEntropyBase2 (1 / 2) = 1 := by
  rw [one_div, binaryEntropyBase2_two_inv]

theorem binaryEntropyBase2_symm (p : ℝ) : binaryEntropyBase2 (1 - p) = binaryEntropyBase2 p := by
  simp [binaryEntropyBase2_def, Real.binEntropy_one_sub]

theorem binaryEntropyBase2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropyBase2 p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_nonneg (by norm_num))

theorem continuous_binaryEntropyBase2 : Continuous binaryEntropyBase2 :=
  Real.binEntropy_continuous.div_const (Real.log 2)

/-- Non-asymptotic base-$2$ binary entropy bound for binomial coefficients: for $0 < n$ and
$k \le n$, $\log_2 \binom{n}{k} \le n H(k / n)$. -/
theorem logb_two_choose_le_mul_binaryEntropyBase2 {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    Real.logb 2 (n.choose k : ℝ) ≤ (n : ℝ) * binaryEntropyBase2 ((k : ℝ) / n) :=
  Real.logb_two_choose_le_mul_binEntropy hn hkn

/-- The MRRW first linear programming bound function
$\delta \mapsto H(1/2 - \sqrt{\delta(1 - \delta)})$ (Section 1, Equation (1)). -/
def firstLPBound (δ : ℝ) : ℝ := binaryEntropyBase2 (1 / 2 - Real.sqrt (δ * (1 - δ)))

theorem firstLPBound_def (δ : ℝ) :
    firstLPBound δ = binaryEntropyBase2 (1 / 2 - Real.sqrt (δ * (1 - δ))) := rfl

@[simp] theorem firstLPBound_zero : firstLPBound 0 = 1 := by simp [firstLPBound]

theorem firstLPBound_one_half : firstLPBound (1 / 2) = 0 := by
  rw [firstLPBound_def, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num), sub_self, binaryEntropyBase2_zero]

/-! ### 2. Section 2: Fourier Analysis on the Binary Hamming Cube -/

/-- Uniform inner product $\langle f, g \rangle := 2^{-n} \sum_{x \in \mathbb{F}_2^n} f(x) g(x)$
on real functions on $\mathbb{F}_2^n$ (Section 2, line 127). -/
def cubeInner {n : ℕ} (f g : BinaryCube n → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : BinaryCube n, f x * g x

theorem cubeInner_def {n : ℕ} (f g : BinaryCube n → ℝ) :
    cubeInner f g = ((2 : ℝ) ^ n)⁻¹ * ∑ x : BinaryCube n, f x * g x := rfl

theorem cubeInner_comm {n : ℕ} (f g : BinaryCube n → ℝ) : cubeInner f g = cubeInner g f := by
  simp only [cubeInner_def, mul_comm (f _)]

/-- The Fourier character $\chi_x : \mathbb{F}_2^n \to \mathbb{R}$ defined by
$\chi_x(y) = (-1)^{\langle x, y \rangle}$ (Section 2, line 130). -/
def fourierChar {n : ℕ} (x y : BinaryCube n) : ℝ := (-1 : ℝ) ^ (x ⬝ᵥ y).val

theorem fourierChar_def {n : ℕ} (x y : BinaryCube n) :
    fourierChar x y = (-1 : ℝ) ^ (x ⬝ᵥ y).val := rfl

private lemma neg_one_pow_zmod_two_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have hint : (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
    fin_cases a <;> fin_cases b <;> decide
  exact_mod_cast hint

@[simp] theorem fourierChar_zero_left {n : ℕ} (y : BinaryCube n) : fourierChar 0 y = 1 := by
  simp [fourierChar]

@[simp] theorem fourierChar_zero_right {n : ℕ} (x : BinaryCube n) : fourierChar x 0 = 1 := by
  simp [fourierChar]

theorem fourierChar_comm {n : ℕ} (x y : BinaryCube n) : fourierChar x y = fourierChar y x := by
  simp only [fourierChar_def, dotProduct_comm]

theorem fourierChar_add_left {n : ℕ} (x z y : BinaryCube n) :
    fourierChar (x + z) y = fourierChar x y * fourierChar z y := by
  simp only [fourierChar_def, add_dotProduct, neg_one_pow_zmod_two_add]

theorem fourierChar_add_right {n : ℕ} (x y z : BinaryCube n) :
    fourierChar x (y + z) = fourierChar x y * fourierChar x z := by
  simp only [fourierChar_def, dotProduct_add, neg_one_pow_zmod_two_add]

@[simp] theorem fourierChar_mul_self {n : ℕ} (x y : BinaryCube n) :
    fourierChar x y * fourierChar x y = 1 := by
  rw [← fourierChar_add_right, binaryCube_add_self, fourierChar_zero_right]

@[simp] theorem fourierChar_sq {n : ℕ} (x y : BinaryCube n) : (fourierChar x y) ^ 2 = 1 := by
  rw [sq, fourierChar_mul_self]

/-- Product representation $\chi_x(y) = \prod_{i=1}^n (-1)^{x_i y_i}$. -/
theorem fourierChar_eq_prod {n : ℕ} (x y : BinaryCube n) :
    fourierChar x y = ∏ i : Fin n, (-1 : ℝ) ^ (x i * y i).val := by
  rw [fourierChar_def, dotProduct]
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → ZMod 2),
      (-1 : ℝ) ^ (∑ i ∈ s, g i).val = ∏ i ∈ s, (-1 : ℝ) ^ (g i).val := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, neg_one_pow_zmod_two_add, ih]
  exact hsum Finset.univ (fun i ↦ x i * y i)

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- Character sum over $\mathbb{F}_2^n$: $\sum_{y \in \mathbb{F}_2^n} \chi_x(y)$ equals $2^n$ if
$x = 0$ and $0$ otherwise. -/
theorem sum_fourierChar {n : ℕ} (x : BinaryCube n) :
    ∑ y : BinaryCube n, fourierChar x y = if x = 0 then (2 : ℝ) ^ n else 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hx, ite_false]
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h; exact hx (funext fun i ↦ not_ne_iff.mp fun hne ↦ h ⟨i, hne⟩)
    obtain ⟨i, hi⟩ := hex
    let e : BinaryCube n := Pi.single i 1
    have hxe : fourierChar x e = -1 := by
      rw [fourierChar_def, dotProduct_single, mul_one, zmod_two_eq_one_of_ne_zero hi]
      exact_mod_cast (by decide : (-1 : ℤ) ^ (1 : ZMod 2).val = -1)
    have hshift : ∑ y : BinaryCube n, fourierChar x y =
        -(∑ y : BinaryCube n, fourierChar x y) := by
      calc ∑ y : BinaryCube n, fourierChar x y
          = ∑ y : BinaryCube n, fourierChar x (y + e) :=
            (Equiv.sum_comp (Equiv.addRight e) (fun y ↦ fourierChar x y)).symm
        _ = ∑ y : BinaryCube n, fourierChar x y * fourierChar x e := by
            simp_rw [fourierChar_add_right]
        _ = -(∑ y : BinaryCube n, fourierChar x y) := by
            simp_rw [hxe, mul_neg_one, Finset.sum_neg_distrib]
    linarith

/-- Orthonormality of the Fourier characters $\{\chi_x\}_{x \in \mathbb{F}_2^n}$ with respect to
`cubeInner` (Section 2, lines 131–133). -/
theorem cubeInner_fourierChar {n : ℕ} (x z : BinaryCube n) :
    cubeInner (fourierChar x) (fourierChar z) = if x = z then 1 else 0 := by
  rw [cubeInner_def]
  simp_rw [← fourierChar_add_left x z, sum_fourierChar]
  have heq : x + z = 0 ↔ x = z := by rw [← binaryCube_sub_eq_add, sub_eq_zero]
  by_cases h : x = z <;> [simp [h, binaryCube_add_self]; simp [h, mt heq.mp h]]

/-- The Fourier transform $\widehat{f}(x) := \langle \chi_x, f \rangle =
2^{-n} \sum_{y \in \mathbb{F}_2^n} (-1)^{\langle x, y \rangle} f(y)$ (Section 2, display
line 136). -/
def fourierTransform {n : ℕ} (f : BinaryCube n → ℝ) (x : BinaryCube n) : ℝ :=
  cubeInner (fourierChar x) f

theorem fourierTransform_def {n : ℕ} (f : BinaryCube n → ℝ) (x : BinaryCube n) :
    fourierTransform f x = ((2 : ℝ) ^ n)⁻¹ * ∑ y : BinaryCube n, fourierChar x y * f y := rfl

/-- At $x = 0$, $2^n \widehat{f}(0) = \sum_{y \in \mathbb{F}_2^n} f(y)$. -/
theorem two_pow_mul_fourierTransform_zero {n : ℕ} (f : BinaryCube n → ℝ) :
    (2 : ℝ) ^ n * fourierTransform f 0 = ∑ y : BinaryCube n, f y := by
  rw [fourierTransform_def, mul_inv_cancel_left₀ (by positivity)]; simp

/-- Unnormalized inner product in Fourier space:
$\langle u, v \rangle_{\mathrm{Fourier}} := \sum_{x \in \mathbb{F}_2^n} u(x) v(x)$
(Section 2, lines 139–141). -/
def fourierInner {n : ℕ} (u v : BinaryCube n → ℝ) : ℝ := ∑ x : BinaryCube n, u x * v x

theorem fourierInner_def {n : ℕ} (u v : BinaryCube n → ℝ) :
    fourierInner u v = ∑ x : BinaryCube n, u x * v x := rfl

theorem fourierInner_comm {n : ℕ} (u v : BinaryCube n → ℝ) :
    fourierInner u v = fourierInner v u := by simp only [fourierInner_def, mul_comm (u _)]

/-- Fourier inversion formula: $f(x) = \sum_{y \in \mathbb{F}_2^n} \widehat{f}(y) \chi_y(x)$. -/
theorem fourier_inversion {n : ℕ} (f : BinaryCube n → ℝ) (x : BinaryCube n) :
    ∑ y : BinaryCube n, fourierTransform f y * fourierChar y x = f x := by
  have hpull :
      ∑ y : BinaryCube n, fourierTransform f y * fourierChar y x =
        ((2 : ℝ) ^ n)⁻¹ * ∑ y : BinaryCube n, ∑ z : BinaryCube n,
          fourierChar y z * f z * fourierChar y x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [fourierTransform_def, mul_assoc, ← Finset.sum_mul]
  rw [hpull, Finset.sum_comm]
  have hinner : ∀ z : BinaryCube n,
      ∑ y : BinaryCube n, fourierChar y z * f z * fourierChar y x =
        f z * ∑ y : BinaryCube n, fourierChar (z + x) y := fun z ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [fourierChar_comm y z, fourierChar_comm y x, fourierChar_add_left z x y]; ring
  simp_rw [hinner, sum_fourierChar]
  have hterm : ∀ z : BinaryCube n,
      f z * (if z + x = 0 then (2 : ℝ) ^ n else 0) =
        if z = x then f x * (2 : ℝ) ^ n else 0 := fun z ↦ by
    have heq : z + x = 0 ↔ z = x := by rw [← binaryCube_sub_eq_add, sub_eq_zero]
    by_cases hz : z = x
    · subst hz; simp [binaryCube_add_self]
    · simp [hz, mt heq.mp hz]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

/-- Iterated Fourier transform identity: $\widehat{\widehat{f}}(x) = 2^{-n} f(x)$. -/
theorem fourierTransform_fourierTransform {n : ℕ} (f : BinaryCube n → ℝ) (x : BinaryCube n) :
    fourierTransform (fourierTransform f) x = ((2 : ℝ) ^ n)⁻¹ * f x := by
  rw [fourierTransform_def]; congr 1
  rw [show (∑ y : BinaryCube n, fourierChar x y * fourierTransform f y) =
    ∑ y : BinaryCube n, fourierTransform f y * fourierChar y x from
    Finset.sum_congr rfl fun y _ ↦ by rw [fourierChar_comm x y, mul_comm], fourier_inversion]

/-- **Parseval's theorem** (Section 2, line 143):
$\langle f, g \rangle = \langle \widehat{f}, \widehat{g} \rangle_{\mathrm{Fourier}}$. -/
theorem parseval {n : ℕ} (f g : BinaryCube n → ℝ) :
    cubeInner f g = fourierInner (fourierTransform f) (fourierTransform g) := by
  rw [fourierInner_def]
  have hpull :
      ∑ x : BinaryCube n, fourierTransform f x * fourierTransform g x =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : BinaryCube n, ∑ y : BinaryCube n,
          fourierTransform f x * (fourierChar x y * g y) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [fourierTransform_def (f := g), mul_left_comm (fourierTransform f x), Finset.mul_sum]
  rw [hpull, Finset.sum_comm]
  have hsum : ∀ y : BinaryCube n,
      ∑ x : BinaryCube n, fourierTransform f x * (fourierChar x y * g y) = f y * g y := fun y ↦ by
    rw [show (∑ x : BinaryCube n, fourierTransform f x * (fourierChar x y * g y)) =
      (∑ x : BinaryCube n, fourierTransform f x * fourierChar x y) * g y by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring, fourier_inversion]
  simp_rw [hsum, ← cubeInner_def]

/-- Physical-space normalized convolution
$(f * g)(x) := 2^{-n} \sum_{y \in \mathbb{F}_2^n} f(y) g(x + y)$ (Section 2, display line 146). -/
def cubeConv {n : ℕ} (f g : BinaryCube n → ℝ) (x : BinaryCube n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ y : BinaryCube n, f y * g (x + y)

theorem cubeConv_def {n : ℕ} (f g : BinaryCube n → ℝ) (x : BinaryCube n) :
    cubeConv f g x = ((2 : ℝ) ^ n)⁻¹ * ∑ y : BinaryCube n, f y * g (x + y) := rfl

/-- Fourier-space unnormalized convolution
$(u *_{\mathrm{Fourier}} v)(x) := \sum_{y \in \mathbb{F}_2^n} u(y) v(x + y)$ (Section 3, line 235
and Section 4, display line 314). -/
def fourierConv {n : ℕ} (u v : BinaryCube n → ℝ) (x : BinaryCube n) : ℝ :=
  ∑ y : BinaryCube n, u y * v (x + y)

theorem fourierConv_def {n : ℕ} (u v : BinaryCube n → ℝ) (x : BinaryCube n) :
    fourierConv u v x = ∑ y : BinaryCube n, u y * v (x + y) := rfl

/-- At $x = 0$, $(\widehat{\Gamma} *_{\mathrm{Fourier}} \widehat{\Gamma})(0) =
\langle \widehat{\Gamma}, \widehat{\Gamma} \rangle_{\mathrm{Fourier}}$ (Section 3, line 242). -/
theorem fourierConv_self_zero {n : ℕ} (u : BinaryCube n → ℝ) :
    fourierConv u u 0 = fourierInner u u := by
  simp [fourierConv_def, fourierInner_def, zero_add]

/-- **Convolution theorem** (Section 2, line 150):
$\widehat{f * g} = \widehat{f} \cdot \widehat{g}$. -/
theorem fourierTransform_cubeConv {n : ℕ} (f g : BinaryCube n → ℝ) (x : BinaryCube n) :
    fourierTransform (cubeConv f g) x = fourierTransform f x * fourierTransform g x := by
  simp only [fourierTransform_def, cubeConv_def]; rw [mul_mul_mul_comm]
  have hpull :
      ∑ y : BinaryCube n,
          fourierChar x y * (((2 : ℝ) ^ n)⁻¹ * ∑ z : BinaryCube n, f z * g (y + z)) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ y : BinaryCube n, ∑ z : BinaryCube n,
          fourierChar x y * (f z * g (y + z)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_left_comm, Finset.mul_sum]
  rw [hpull, ← mul_assoc]; congr 1
  rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum]
  calc ∑ y : BinaryCube n, fourierChar x y * (f z * g (y + z))
      = ∑ w : BinaryCube n, fourierChar x (w + z) * (f z * g (w + z + z)) :=
        (Equiv.sum_comp (Equiv.addRight z) (fun y ↦ fourierChar x y * (f z * g (y + z)))).symm
    _ = ∑ w : BinaryCube n, fourierChar x z * f z * (fourierChar x w * g w) :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [add_assoc w z z, binaryCube_add_self, add_zero, fourierChar_add_right]; ring

/-- **Dual product-convolution theorem** (Section 3, line 235):
$\widehat{f \cdot g} = \widehat{f} *_{\mathrm{Fourier}} \widehat{g}$. -/
theorem fourierTransform_mul {n : ℕ} (f g : BinaryCube n → ℝ) (x : BinaryCube n) :
    fourierTransform (fun y ↦ f y * g y) x =
      fourierConv (fourierTransform f) (fourierTransform g) x := by
  have h1 : fourierTransform (fun y ↦ f y * g y) x =
      cubeInner f (fun y ↦ fourierChar x y * g y) := by
    simp only [fourierTransform_def, cubeInner_def]; congr 1
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [h1, parseval, fourierInner_def, fourierConv_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
  simp only [fourierTransform_def]; congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [fourierChar_add_left]; ring

/-! ### 3. Section 3: Upper Bound on $A(n, d)$ through Delsarte's LP -/

/-- Indicator function $\mathbbm{1}_C : \mathbb{F}_2^n \to \mathbb{R}$ of a subset
$C \subseteq \mathbb{F}_2^n$ (Section 3, line 167). -/
def codeIndicator {n : ℕ} (C : Finset (BinaryCube n)) (x : BinaryCube n) : ℝ :=
  if x ∈ C then 1 else 0

theorem codeIndicator_def {n : ℕ} (C : Finset (BinaryCube n)) (x : BinaryCube n) :
    codeIndicator C x = if x ∈ C then 1 else 0 := rfl

/-- Autocorrelation function $f_C := \frac{2^n}{|C|} (\mathbbm{1}_C * \mathbbm{1}_C)$ of a binary
code $C \subseteq \mathbb{F}_2^n$ (Section 3, line 169). -/
def codeAutocorrelation {n : ℕ} (C : Finset (BinaryCube n)) (x : BinaryCube n) : ℝ :=
  ((2 : ℝ) ^ n / (C.card : ℝ)) * cubeConv (codeIndicator C) (codeIndicator C) x

theorem codeAutocorrelation_eq_sum {n : ℕ} (C : Finset (BinaryCube n)) (x : BinaryCube n) :
    codeAutocorrelation C x =
      (C.card : ℝ)⁻¹ * ∑ y : BinaryCube n, codeIndicator C y * codeIndicator C (x + y) := by
  rw [codeAutocorrelation, cubeConv_def, div_eq_mul_inv, mul_comm ((2 : ℝ) ^ n),
    mul_assoc, mul_inv_cancel_left₀ (by positivity)]

/-- Property 1 of $f_C$ (Section 3, line 173): $f_C(0) = 1$ for every nonempty code $C$. -/
theorem codeAutocorrelation_zero {n : ℕ} {C : Finset (BinaryCube n)} (hC : C.Nonempty) :
    codeAutocorrelation C 0 = 1 := by
  rw [codeAutocorrelation_eq_sum]
  have hsq : ∀ y : BinaryCube n,
      codeIndicator C y * codeIndicator C (0 + y) = codeIndicator C y := fun y ↦ by
    by_cases hy : y ∈ C <;> simp [codeIndicator_def, hy]
  simp_rw [hsq]
  rw [show (∑ y : BinaryCube n, codeIndicator C y) = (C.card : ℝ) by simp [codeIndicator_def],
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hC.card_ne_zero)]

/-- Property 2 of $f_C$ (Section 3, line 174): $f_C(x) \ge 0$ for all $x \in \mathbb{F}_2^n$. -/
theorem codeAutocorrelation_nonneg {n : ℕ} (C : Finset (BinaryCube n)) (x : BinaryCube n) :
    0 ≤ codeAutocorrelation C x := by
  rw [codeAutocorrelation_eq_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ ?_)
  by_cases hy : y ∈ C <;> by_cases hxy : x + y ∈ C <;> simp [codeIndicator_def, hy, hxy]

/-- Property 3 of $f_C$ (Section 3, line 175): $f_C(x) = 0$ whenever $1 \le |x| \le d - 1$ and $C$
has pairwise distance at least $d$. -/
theorem codeAutocorrelation_eq_zero_of_lt_dist {n d : ℕ} {C : Finset (BinaryCube n)}
    (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) {x : BinaryCube n}
    (hx1 : 1 ≤ hammingNorm x) (hxd : hammingNorm x < d) :
    codeAutocorrelation C x = 0 := by
  rw [codeAutocorrelation_eq_sum]
  suffices hsum : ∑ y : BinaryCube n, codeIndicator C y * codeIndicator C (x + y) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y ∈ C
  · by_cases hxy : x + y ∈ C
    · exfalso
      have hne : y ≠ x + y := fun heq ↦ by
        have hx0 : x = 0 := by
          have := congrArg (· + y) heq; simpa [add_assoc, binaryCube_add_self] using this.symm
        rw [hx0, hammingNorm_zero] at hx1; omega
      have hdist : hammingDist y (x + y) = hammingNorm x := by
        rw [hammingDist_eq_hammingNorm_add, add_left_comm, binaryCube_add_self, add_zero]
      have hle := hC y hy (x + y) hxy hne; omega
    · simp [codeIndicator_def, hxy]
  · simp [codeIndicator_def, hy]

private lemma fourierTransform_const_mul {n : ℕ} (c : ℝ) (f : BinaryCube n → ℝ)
    (x : BinaryCube n) :
    fourierTransform (fun y ↦ c * f y) x = c * fourierTransform f x := by
  simp only [fourierTransform_def]; rw [← mul_left_comm ((2 : ℝ) ^ n)⁻¹ c]; congr 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Property 4 of $f_C$ (Section 3, line 176): $\widehat{f_C}(x) \ge 0$ for all
$x \in \mathbb{F}_2^n$, following from the convolution theorem. -/
theorem fourierTransform_codeAutocorrelation_nonneg {n : ℕ} (C : Finset (BinaryCube n))
    (x : BinaryCube n) :
    0 ≤ fourierTransform (codeAutocorrelation C) x := by
  rw [show fourierTransform (codeAutocorrelation C) x =
    ((2 : ℝ) ^ n / (C.card : ℝ)) *
      fourierTransform (cubeConv (codeIndicator C) (codeIndicator C)) x from
    fourierTransform_const_mul _ _ x, fourierTransform_cubeConv]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)

/-- Sum of $f_C$ over $\mathbb{F}_2^n$ (Section 3, lines 179–180 and 205):
$2^n \widehat{f_C}(0) = \sum_{x \in \mathbb{F}_2^n} f_C(x) = |C|$ for nonempty $C$. -/
theorem sum_codeAutocorrelation {n : ℕ} {C : Finset (BinaryCube n)} (hC : C.Nonempty) :
    ∑ x : BinaryCube n, codeAutocorrelation C x = (C.card : ℝ) := by
  have hC_ne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_ne_zero
  rw [← two_pow_mul_fourierTransform_zero]
  have h0 : fourierTransform (codeAutocorrelation C) 0 =
      ((2 : ℝ) ^ n / (C.card : ℝ)) * (fourierTransform (codeIndicator C) 0) ^ 2 := by
    rw [show fourierTransform (codeAutocorrelation C) 0 =
      ((2 : ℝ) ^ n / (C.card : ℝ)) *
        fourierTransform (cubeConv (codeIndicator C) (codeIndicator C)) 0 from
      fourierTransform_const_mul _ _ 0, fourierTransform_cubeConv, sq]
  have hind0 : fourierTransform (codeIndicator C) 0 = ((2 : ℝ) ^ n)⁻¹ * (C.card : ℝ) := by
    simp [fourierTransform_def, codeIndicator_def]
  rw [h0, hind0]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- Feasibility predicate for Delsarte's primal LP on $\mathbb{F}_2^n$ (Section 3, Equation (2),
lines 183–185): $f(0) = 1$, $f \ge 0$, $\widehat{f} \ge 0$, and $f(x) = 0$ for
$1 \le |x| \le d - 1$. -/
def IsDelsartePrimalFeasible (n d : ℕ) (f : BinaryCube n → ℝ) : Prop :=
  f 0 = 1 ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ fourierTransform f x) ∧
    (∀ x, 1 ≤ hammingNorm x → hammingNorm x < d → f x = 0)

/-- For every nonempty code $C \subseteq \mathbb{F}_2^n$ of pairwise distance at least $d$, its
autocorrelation $f_C$ is feasible for Delsarte's primal LP. -/
theorem isDelsartePrimalFeasible_codeAutocorrelation {n d : ℕ} {C : Finset (BinaryCube n)}
    (hC_ne : C.Nonempty) (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) :
    IsDelsartePrimalFeasible n d (codeAutocorrelation C) :=
  ⟨codeAutocorrelation_zero hC_ne, codeAutocorrelation_nonneg C,
    fourierTransform_codeAutocorrelation_nonneg C,
    fun _ hx1 hxd ↦ codeAutocorrelation_eq_zero_of_lt_dist hC hx1 hxd⟩

/-- The primal LP objective $2^n \langle f, \mathbbm{1} \rangle$ equals
$\sum_{x \in \mathbb{F}_2^n} f(x)$ (Section 3, Equation (2), line 183). -/
theorem two_pow_mul_cubeInner_one {n : ℕ} (f : BinaryCube n → ℝ) :
    (2 : ℝ) ^ n * cubeInner f (fun _ ↦ 1) = ∑ x : BinaryCube n, f x := by
  rw [cubeInner_def, mul_inv_cancel_left₀ (by positivity)]
  simp

/-- **Section 3, Equation (2) (lines 181–187)**:
There exists a Delsarte primal-feasible function $f : \mathbb{F}_2^n \to \mathbb{R}$ whose primal
objective $2^n \langle f, \mathbbm{1} \rangle$ attains $A(n, d)$; hence the maximum of Delsarte's
primal LP is an upper bound on $A(n, d)$. -/
theorem exists_isDelsartePrimalFeasible_objective_eq_maxBinaryCodeSize (n d : ℕ) :
    ∃ f : BinaryCube n → ℝ,
      IsDelsartePrimalFeasible n d f ∧
        (2 : ℝ) ^ n * cubeInner f (fun _ ↦ 1) = (maxBinaryCodeSize n d : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := exists_binaryCode_card_eq_maxBinaryCodeSize n d
  have hne : C.Nonempty := Finset.card_pos.mp (hcard ▸ maxBinaryCodeSize_pos n d)
  refine ⟨codeAutocorrelation C, isDelsartePrimalFeasible_codeAutocorrelation hne hC, ?_⟩
  rw [two_pow_mul_cubeInner_one, sum_codeAutocorrelation hne, hcard]

/-- Feasibility predicate for Delsarte's dual LP on $\mathbb{F}_2^n$ (Section 3, Equation (3),
line 194):
$\widehat{g} \ge 0$, $\widehat{g}(0) > 0$, and $g(x) \le 0$ whenever $|x| \ge d$. -/
def IsDelsarteDualFeasible (n d : ℕ) (g : BinaryCube n → ℝ) : Prop :=
  (∀ x, 0 ≤ fourierTransform g x) ∧ 0 < fourierTransform g 0 ∧
    (∀ x, d ≤ hammingNorm x → g x ≤ 0)

theorem isDelsarteDualFeasible_def (n d : ℕ) (g : BinaryCube n → ℝ) :
    IsDelsarteDualFeasible n d g =
      ((∀ x, 0 ≤ fourierTransform g x) ∧ 0 < fourierTransform g 0 ∧
        (∀ x, d ≤ hammingNorm x → g x ≤ 0)) := rfl

/-- Weak duality between Delsarte's primal LP and dual LP (Section 3, lines 199–204): for any
primal-feasible $f$ and dual-feasible $g$,
$\widehat{g}(0) \cdot (2^n \widehat{f}(0)) \le 2^n \langle \widehat{g}, \widehat{f} \rangle =
2^n \langle f, g \rangle \le f(0) g(0) = g(0)$. -/
theorem delsarte_weak_duality_chain {n d : ℕ} {f g : BinaryCube n → ℝ}
    (hf : IsDelsartePrimalFeasible n d f) (hg : IsDelsarteDualFeasible n d g) :
    fourierTransform g 0 * ((2 : ℝ) ^ n * fourierTransform f 0) ≤
        (2 : ℝ) ^ n * fourierInner (fourierTransform g) (fourierTransform f) ∧
      (2 : ℝ) ^ n * fourierInner (fourierTransform g) (fourierTransform f) =
        (2 : ℝ) ^ n * cubeInner f g ∧
      (2 : ℝ) ^ n * cubeInner f g ≤ g 0 := by
  obtain ⟨hf0, hf_nn, hfh_nn, hf_van⟩ := hf
  obtain ⟨hgh_nn, _, hg_np⟩ := hg
  refine ⟨?_, by rw [parseval, fourierInner_comm], ?_⟩
  · rw [← mul_left_comm ((2 : ℝ) ^ n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [fourierInner_def]
    exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (hgh_nn x) (hfh_nn x)) (Finset.mem_univ 0)
  · rw [cubeInner_def, mul_inv_cancel_left₀ (by positivity)]
    calc ∑ x : BinaryCube n, f x * g x
        ≤ ∑ x : BinaryCube n, if x = 0 then f 0 * g 0 else 0 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx0 : x = 0
          · subst hx0; simp
          · simp only [hx0, ite_false]
            have hx_pos : 1 ≤ hammingNorm x :=
              Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0)
            rcases lt_or_ge (hammingNorm x) d with hlt | hge
            · rw [hf_van x hx_pos hlt, zero_mul]
            · exact mul_nonpos_of_nonneg_of_nonpos (hf_nn x) (hg_np x hge)
      _ = g 0 := by simp [hf0]

/-- Weak duality inequality between Delsarte's primal LP objective and dual LP value:
for every primal-feasible $f$ and dual-feasible $g$,
$2^n \langle f, \mathbbm{1} \rangle \le g(0) / \widehat{g}(0)$. -/
theorem delsarte_primal_le_dual {n d : ℕ} {f g : BinaryCube n → ℝ}
    (hf : IsDelsartePrimalFeasible n d f) (hg : IsDelsarteDualFeasible n d g) :
    (2 : ℝ) ^ n * cubeInner f (fun _ ↦ 1) ≤ g 0 / fourierTransform g 0 := by
  obtain ⟨h1, h2, h3⟩ := delsarte_weak_duality_chain hf hg
  rw [two_pow_mul_cubeInner_one, ← two_pow_mul_fourierTransform_zero, le_div_iff₀ hg.2.1, mul_comm]
  linarith

/-- Exact chain of inequalities (Section 3, display lines 199–204) bounding $|C|$ for any code $C$
of pairwise distance at least $d$ and any dual-feasible $g$:
$\widehat{g}(0) |C| \le g(0)$. -/
theorem fourierTransform_zero_mul_card_le {n d : ℕ} {C : Finset (BinaryCube n)}
    (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v)
    {g : BinaryCube n → ℝ} (hg : IsDelsarteDualFeasible n d g) :
    fourierTransform g 0 * (C.card : ℝ) ≤ g 0 := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    obtain ⟨h1, h2, h3⟩ := delsarte_weak_duality_chain
      (isDelsartePrimalFeasible_codeAutocorrelation (C := {0}) (d := d)
        (Finset.singleton_nonempty 0) (fun _ hu _ hv hne ↦ by simp_all)) hg
    have h0 : (0 : ℝ) ≤ fourierTransform g 0 *
        ((2 : ℝ) ^ n * fourierTransform (codeAutocorrelation ({0} : Finset (BinaryCube n))) 0) :=
      mul_nonneg hg.2.1.le (mul_nonneg (by positivity)
        (fourierTransform_codeAutocorrelation_nonneg {0} 0))
    linarith
  · obtain ⟨h1, h2, h3⟩ := delsarte_weak_duality_chain
      (isDelsartePrimalFeasible_codeAutocorrelation hC_ne hC) hg
    have hsum : (2 : ℝ) ^ n * fourierTransform (codeAutocorrelation C) 0 = (C.card : ℝ) := by
      rw [two_pow_mul_fourierTransform_zero, sum_codeAutocorrelation hC_ne]
    rw [hsum] at h1; linarith

/-- **Delsarte's Dual LP Bound** (Section 3, Equation (4), line 213):
$A(n, d) \le g(0) / \widehat{g}(0)$ for every feasible $g : \mathbb{F}_2^n \to \mathbb{R}$. -/
theorem maxBinaryCodeSize_le_of_isDelsarteDualFeasible {n d : ℕ} {g : BinaryCube n → ℝ}
    (hg : IsDelsarteDualFeasible n d g) :
    (maxBinaryCodeSize n d : ℝ) ≤ g 0 / fourierTransform g 0 := by
  obtain ⟨C, hC, hcard⟩ := exists_binaryCode_card_eq_maxBinaryCodeSize n d
  rw [← hcard, le_div_iff₀ hg.2.1, mul_comm]
  exact fourierTransform_zero_mul_card_le hC hg

/-- **Normalization remark (Section 3, lines 217–219)**:
Every dual-feasible $g$ can be normalized to $g'(x) := \widehat{g}(0)^{-1} g(x)$ so that
$\widehat{g'}(0) = 1$, $g'$ remains dual-feasible, and $g'(0) = g(0) / \widehat{g}(0)$. -/
theorem exists_isDelsarteDualFeasible_fourierTransform_zero_eq_one {n d : ℕ}
    {g : BinaryCube n → ℝ} (hg : IsDelsarteDualFeasible n d g) :
    ∃ g' : BinaryCube n → ℝ,
      IsDelsarteDualFeasible n d g' ∧
        fourierTransform g' 0 = 1 ∧ g' 0 = g 0 / fourierTransform g 0 := by
  let c : ℝ := (fourierTransform g 0)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hg.2.1
  refine ⟨fun x ↦ c * g x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x; rw [fourierTransform_const_mul]; exact mul_nonneg hc_pos.le (hg.1 x)
  · rw [fourierTransform_const_mul, inv_mul_cancel₀ hg.2.1.ne']; norm_num
  · intro x hx; exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (hg.2.2 x hx)
  · rw [fourierTransform_const_mul, inv_mul_cancel₀ hg.2.1.ne']
  · simp [c, div_eq_inv_mul]

/-! ### 4. Navon–Samorodnitsky Product Recipe $g = \phi \cdot \Gamma^2$ (Section 3, Equation (5)) -/

/-- Monotonicity of Fourier-space convolution under nonnegativity: if $u_1 \ge u_2$ and $v \ge 0$,
then $u_1 *_{\mathrm{Fourier}} v \ge u_2 *_{\mathrm{Fourier}} v$. -/
theorem fourierConv_le_fourierConv_left {n : ℕ} {u₁ u₂ v : BinaryCube n → ℝ}
    (hu : ∀ x, u₁ x ≤ u₂ x) (hv : ∀ x, 0 ≤ v x) (x : BinaryCube n) :
    fourierConv u₁ v x ≤ fourierConv u₂ v x :=
  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hu y) (hv (x + y))

/-- Associativity of Fourier-space convolution $u *_{\mathrm{Fourier}} v$. -/
theorem fourierConv_assoc {n : ℕ} (u v w : BinaryCube n → ℝ) (x : BinaryCube n) :
    fourierConv (fourierConv u v) w x = fourierConv u (fourierConv v w) x := by
  simp only [fourierConv_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  calc ∑ z : BinaryCube n, u y * v (z + y) * w (x + z)
      = ∑ a : BinaryCube n, u y * v (a + y + y) * w (x + (a + y)) :=
        (Equiv.sum_comp (Equiv.addRight y)
          (fun z ↦ u y * v (z + y) * w (x + z))).symm
    _ = ∑ a : BinaryCube n, u y * (v a * w (x + y + a)) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [add_assoc a y y, binaryCube_add_self, add_zero, ← add_assoc x a y,
            add_right_comm x a y]
          ring

/-- If $\Gamma \neq 0$, then $\langle \widehat{\Gamma}, \widehat{\Gamma} \rangle_{\mathrm{Fourier}}
= (\widehat{\Gamma} *_{\mathrm{Fourier}} \widehat{\Gamma})(0) > 0$ (Section 3, line 236). -/
theorem fourierInner_self_pos_of_ne_zero {n : ℕ} {Γ : BinaryCube n → ℝ} (hΓ : Γ ≠ 0) :
    0 < fourierInner (fourierTransform Γ) (fourierTransform Γ) := by
  rw [← parseval, cubeInner_def]
  refine mul_pos (by positivity) ?_
  have hex : ∃ x : BinaryCube n, Γ x ≠ 0 := by
    by_contra h
    exact hΓ (funext fun x ↦ not_ne_iff.mp fun hne ↦ h ⟨x, hne⟩)
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x _ ↦ mul_self_nonneg (Γ x))
    ⟨x₀, Finset.mem_univ x₀, mul_self_pos.mpr hx₀⟩

/-- **Navon–Samorodnitsky Feasibility Recipe** (Section 3, lines 224–236):
Let $g := \phi \cdot \Gamma^2$. If
(1) $\phi(x) \le 0$ whenever $|x| \ge d$ and $\phi(0) > 0$, and
(2) $\Gamma \neq 0$, $\widehat{\Gamma} \ge 0$, and
$\widehat{\phi} *_{\mathrm{Fourier}} \widehat{\Gamma} \ge \widehat{\Gamma}$,
then $\widehat{g} \ge \widehat{\Gamma} *_{\mathrm{Fourier}} \widehat{\Gamma} \ge 0$,
$\widehat{g}(0) \ge \langle \widehat{\Gamma}, \widehat{\Gamma} \rangle_{\mathrm{Fourier}} > 0$, and
$g$ is feasible for Delsarte's dual LP. -/
theorem isDelsarteDualFeasible_mul_sq {n d : ℕ} {φ Γ : BinaryCube n → ℝ}
    (hφ_np : ∀ x, d ≤ hammingNorm x → φ x ≤ 0) (hΓ_ne : Γ ≠ 0)
    (hΓ_nn : ∀ x, 0 ≤ fourierTransform Γ x)
    (hconv : ∀ x, fourierTransform Γ x ≤ fourierConv (fourierTransform φ) (fourierTransform Γ) x) :
    (∀ x, fourierConv (fourierTransform Γ) (fourierTransform Γ) x ≤
        fourierTransform (fun y ↦ φ y * Γ y ^ 2) x) ∧
      IsDelsarteDualFeasible n d (fun y ↦ φ y * Γ y ^ 2) := by
  have hfg : ∀ x, fourierTransform (fun y ↦ φ y * Γ y ^ 2) x =
      fourierConv (fourierConv (fourierTransform φ) (fourierTransform Γ))
        (fourierTransform Γ) x := fun x ↦ by
    have hsq : (fun y ↦ φ y * Γ y ^ 2) = fun y ↦ φ y * (Γ y * Γ y) := by ext y; ring
    rw [hsq, fourierTransform_mul,
      show fourierTransform (fun y ↦ Γ y * Γ y) =
        fourierConv (fourierTransform Γ) (fourierTransform Γ) from
        funext (fourierTransform_mul Γ Γ), ← fourierConv_assoc]
  have hle : ∀ x, fourierConv (fourierTransform Γ) (fourierTransform Γ) x ≤
      fourierTransform (fun y ↦ φ y * Γ y ^ 2) x := fun x ↦ by
    rw [hfg x]; exact fourierConv_le_fourierConv_left hconv hΓ_nn x
  have hconv_nn : ∀ x, 0 ≤ fourierConv (fourierTransform Γ) (fourierTransform Γ) x := fun x ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hΓ_nn y) (hΓ_nn (x + y))
  refine ⟨hle, fun x ↦ (hconv_nn x).trans (hle x), ?_, fun x hx ↦
    mul_nonpos_of_nonpos_of_nonneg (hφ_np x hx) (sq_nonneg (Γ x))⟩
  have hpos := fourierInner_self_pos_of_ne_zero hΓ_ne
  rw [← fourierConv_self_zero] at hpos
  exact hpos.trans_le (hle 0)

/-- Finite support `supp(u) := {x ∈ 𝔽₂ⁿ : u(x) ≠ 0}` of a function $u : \mathbb{F}_2^n \to
\mathbb{R}$. -/
def supportFinset {n : ℕ} (u : BinaryCube n → ℝ) : Finset (BinaryCube n) :=
  Finset.univ.filter fun x ↦ u x ≠ 0

@[simp]
theorem mem_supportFinset {n : ℕ} {u : BinaryCube n → ℝ} {x : BinaryCube n} :
    x ∈ supportFinset u ↔ u x ≠ 0 := by simp [supportFinset]

/-- Cauchy–Schwarz support bound (Section 3, Equation (5), lines
239–245): for any function $u : \mathbb{F}_2^n \to \mathbb{R}$,
$(\sum_x u(x))^2 / \sum_x u(x)^2 \le |\mathrm{supp}(u)|$. -/
theorem sum_sq_div_fourierInner_le_card_support {n : ℕ} (u : BinaryCube n → ℝ) :
    (∑ x : BinaryCube n, u x) ^ 2 / fourierInner u u ≤ (supportFinset u).card := by
  rcases eq_or_ne (fourierInner u u) 0 with h0 | hne
  · rw [h0, div_zero]; positivity
  have hpos : 0 < fourierInner u u :=
    lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (u x)) hne.symm
  rw [div_le_iff₀ hpos]
  have hsupp : ∑ x : BinaryCube n, u x = ∑ x ∈ supportFinset u, u x * 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (supportFinset u))]
    · exact Finset.sum_congr rfl fun x _ ↦ (mul_one (u x)).symm
    · intro x _ hx; rw [mem_supportFinset, not_not] at hx; simp [hx]
  have hsupp_sq : fourierInner u u = ∑ x ∈ supportFinset u, u x ^ 2 := by
    rw [fourierInner_def, ← Finset.sum_subset (Finset.subset_univ (supportFinset u))]
    · exact Finset.sum_congr rfl fun x _ ↦ (sq (u x)).symm
    · intro x _ hx; rw [mem_supportFinset, not_not] at hx; simp [hx]
  rw [hsupp, hsupp_sq]
  simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (supportFinset u) u (fun _ ↦ (1 : ℝ))

/-- **Equation (5) (`\label{eq:value_bound}`, lines 239–244)**:
Under the Navon–Samorodnitsky conditions on $\phi$ and $\Gamma$,
$A(n, d) \le g(0) / \widehat{g}(0) \le
\phi(0) \Gamma(0)^2 / (\widehat{\Gamma} * \widehat{\Gamma})(0)
\le \phi(0) \cdot |\mathrm{supp}(\widehat{\Gamma})|$. -/
theorem value_bound_chain {n d : ℕ} {φ Γ : BinaryCube n → ℝ}
    (hφ0 : 0 < φ 0) (hφ_np : ∀ x, d ≤ hammingNorm x → φ x ≤ 0)
    (hΓ_ne : Γ ≠ 0) (hΓ_nn : ∀ x, 0 ≤ fourierTransform Γ x)
    (hconv : ∀ x, fourierTransform Γ x ≤ fourierConv (fourierTransform φ) (fourierTransform Γ) x) :
    let g : BinaryCube n → ℝ := fun y ↦ φ y * Γ y ^ 2
    (maxBinaryCodeSize n d : ℝ) ≤ g 0 / fourierTransform g 0 ∧
      g 0 / fourierTransform g 0 ≤
        φ 0 * (Γ 0 ^ 2 / fourierConv (fourierTransform Γ) (fourierTransform Γ) 0) ∧
      φ 0 * (Γ 0 ^ 2 / fourierConv (fourierTransform Γ) (fourierTransform Γ) 0) ≤
        φ 0 * ((supportFinset (fourierTransform Γ)).card : ℝ) := by
  intro g
  obtain ⟨hle, hfeas⟩ := isDelsarteDualFeasible_mul_sq hφ_np hΓ_ne hΓ_nn hconv
  have hpos : 0 < fourierConv (fourierTransform Γ) (fourierTransform Γ) 0 := by
    rw [fourierConv_self_zero]; exact fourierInner_self_pos_of_ne_zero hΓ_ne
  refine ⟨maxBinaryCodeSize_le_of_isDelsarteDualFeasible hfeas, ?_, ?_⟩
  · dsimp [g]; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg (Γ 0)) hpos (hle 0))
      hφ0.le
  · refine mul_le_mul_of_nonneg_left ?_ hφ0.le
    have hΓ0 : Γ 0 = ∑ x : BinaryCube n, fourierTransform Γ x := by
      simpa using (fourier_inversion Γ 0).symm
    rw [hΓ0, fourierConv_self_zero]
    exact sum_sq_div_fourierInner_le_card_support (fourierTransform Γ)

/-- Direct corollary of Equation (5): under the Navon–Samorodnitsky conditions on $\phi$ and
$\Gamma$, $A(n, d) \le \phi(0) \cdot |\mathrm{supp}(\widehat{\Gamma})|$. -/
theorem maxBinaryCodeSize_le_mul_card_support {n d : ℕ} {φ Γ : BinaryCube n → ℝ}
    (hφ0 : 0 < φ 0) (hφ_np : ∀ x, d ≤ hammingNorm x → φ x ≤ 0)
    (hΓ_ne : Γ ≠ 0) (hΓ_nn : ∀ x, 0 ≤ fourierTransform Γ x)
    (hconv : ∀ x, fourierTransform Γ x ≤ fourierConv (fourierTransform φ) (fourierTransform Γ) x) :
    (maxBinaryCodeSize n d : ℝ) ≤ φ 0 * ((supportFinset (fourierTransform Γ)).card : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := value_bound_chain hφ0 hφ_np hΓ_ne hΓ_nn hconv
  exact h1.trans (h2.trans h3)

end Papers.arxiv_2303_16619
