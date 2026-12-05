module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Awais Ahmed Qarni, "An
   Innovative Design of Substitution Box Using Trigonometric Transformation", arXiv:2311.16107,
   https://arxiv.org/abs/2311.16107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2311_16107.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Cryptographic and Spectral Theory of Substitution Boxes (`arXiv:2311.16107`)

Unconditional theorems governing the seven S-box security criteria evaluated in
Kashif Ishaq and Awais Ahmed Qarni, *An Innovative Design of Substitution Box Using Trigonometric
Transformation* (`arXiv:2311.16107`):

* **Bijectivity, balancedness, and SPNs** (Introduction, Background, Section a):
  `bijective_iff_components_balanced` characterizes bijective `n × n` S-boxes by vanishing
  zero-mask Walsh sums on all nonzero component functions, and `spn_bijective_of_sbox` lifts
  any bijective S-box into `Cslib.Crypto.SPN.spnNetworkEquiv`.
* **Walsh–Hadamard transform, nonlinearity, and Parseval bounds** (Introduction, Section b):
  `boolNonlinearity_eq_min_affine` (via `boolNonlinearity_le_hammingDist_affine` and
  `exists_affine_hammingDist_eq_boolNonlinearity`), `parseval_walshSum` (via
  `Cslib.BitString.sum_fourierCoeff_sq_signVal`), the covering-radius bound
  `covering_radius_bound`, `four_dvd_walshSum_of_balanced`, and the sharp balanced 8-bit bound
  `balanced_boolNonlinearity_eight_le_118`.
* **Linear Approximation Probability (LAP)** (Section f):
  `linearBias_eq_abs_walshSum_div` and `linearApproxProb_eq_sub_vectorialNonlinearity`, proving
  the exact inverse linear relation `LAP(S) = 1 / 2 - NL_vec(S) / 2 ^ n` for bijective S-boxes.
* **Strict Avalanche Criterion (SAC) and Bit Independence Criterion (BIC-SAC)** (Sections d & e):
  `sacEntry_eq_sacCount_div`, `sacEntry_eq_fourier_weight`, `even_sacCount`,
  `four_dvd_sacCount_of_balanced`, `bicSacEntry_eq_count_div`, `bicSacEntry_symm`, and
  `bicSacEntry_eq_fourier_weight` (via `Cslib.BitString.influence` and `totalInfluence`).
* **Differential Distribution Table (DDT) and differential uniformity** (Introduction, Section g):
  `ddtEntry_zero_left`, `ddtEntry_zero_right_of_bijective`, `sum_ddtEntry_eq_two_pow`,
  `even_ddtEntry_of_ne_zero`, `even_differentialUniformity`,
  `two_le_differentialUniformity_of_bijective`, and inverse invariance
  `differentialUniformity_symm`.
* **Algebraic Normal Form (ANF) and algebraic degree** (Introduction):
  `anf_reconstruction` (via `Cslib.BitString.eq_sum_subsetMobius_smul_monomial`) and
  `algebraicDegree_le_sub_one_of_balanced`.
-/

public section

namespace Papers.arxiv_2311_16107

open Cslib Cslib.BitString Cslib.Crypto.SPN Finset

/-! ### 1. Walsh–Hadamard Transform, Fourier Bridge, and Hamming Distance -/

/-- Support set `{i | a i = true}` corresponding to a bitmask `a : BitString n`. -/
def maskSupport {n : ℕ} (a : BitString n) : Finset (Fin n) :=
  univ.filter fun i ↦ a i = true

/-- Membership in `maskSupport a`. -/
@[simp] theorem mem_maskSupport {n : ℕ} {a : BitString n} {i : Fin n} :
    i ∈ maskSupport a ↔ a i = true := by
  simp [maskSupport]

/-- Equivalence between `BitString n` and `Finset (Fin n)` via `maskSupport`. -/
def maskSupportEquiv (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun := maskSupport
  invFun S i := decide (i ∈ S)
  left_inv a := by
    funext i
    simp [maskSupport]
  right_inv S := by
    ext i
    simp [maskSupport]

/-- `maskSupportEquiv n` sends `a` to `maskSupport a`. -/
@[simp] theorem maskSupportEquiv_apply {n : ℕ} (a : BitString n) :
    maskSupportEquiv n a = maskSupport a := by
  rfl

/-- Inverse of `maskSupportEquiv n` sends `S` to its indicator bit string. -/
@[simp] theorem maskSupportEquiv_symm_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (maskSupportEquiv n).symm S i = decide (i ∈ S) := by
  rfl

/-- `a ⬝ᵥ x` equals `parityOn (maskSupport a) x`. -/
theorem dotProduct_eq_parityOn_maskSupport {n : ℕ} (a x : BitString n) :
    a ⬝ᵥ x = parityOn (maskSupport a) x := by
  rw [dotProduct_comm, dotProduct_eq_parityOn]
  rfl

/-- Bridge between the integer Walsh–Hadamard sum `walshSum f a` and the upstream real Fourier
coefficient `Cslib.BitString.fourierCoeff`. -/
theorem walshSum_cast_eq_fourierCoeff {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    (walshSum f a : ℝ) =
      (2 : ℝ) ^ n * fourierCoeff (fun x ↦ signVal (f x)) (maskSupport a) := by
  rw [walshSum_eq_sum, fourierCoeff_eq_sum, Fintype.card_fin]
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpow, Int.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [chi_eq_signVal_parityOn, ← dotProduct_eq_parityOn_maskSupport, ← signVal_xor]
  cases f x ^^ (a ⬝ᵥ x) <;> simp [signVal]

/-- Exact identity relating `walshSum f a` to the Hamming distance from `f` to `x ↦ a ⬝ᵥ x`. -/
theorem walshSum_eq_two_pow_sub_two_mul_hammingDist {n : ℕ} (f : BooleanFunction n)
    (a : BitString n) :
    walshSum f a = (2 ^ n : ℤ) - 2 * (hammingDist f (fun x ↦ a ⬝ᵥ x) : ℤ) := by
  have hR : (walshSum f a : ℝ) =
      ((2 ^ n : ℤ) - 2 * (hammingDist f (fun x ↦ a ⬝ᵥ x) : ℤ) : ℝ) := by
    rw [walshSum_cast_eq_fourierCoeff, fourierCoeff_signVal, Fintype.card_fin]
    have hdist : hammingDist f (parityOn (maskSupport a)) =
        hammingDist f (fun x ↦ a ⬝ᵥ x) := by
      congr 1
      funext x
      exact (dotProduct_eq_parityOn_maskSupport a x).symm
    rw [hdist]
    have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    push_cast
    field_simp [hpow]
  exact_mod_cast hR

/-- Negating the Walsh sum corresponds to complementing the linear function `x ↦ !(a ⬝ᵥ x)`. -/
theorem neg_walshSum_eq_two_pow_sub_two_mul_hammingDist {n : ℕ} (f : BooleanFunction n)
    (a : BitString n) :
    -walshSum f a = (2 ^ n : ℤ) - 2 * (hammingDist f (fun x ↦ !(a ⬝ᵥ x)) : ℤ) := by
  have hcomp : hammingDist f (fun x ↦ a ⬝ᵥ x) + hammingDist f (fun x ↦ !(a ⬝ᵥ x)) = 2 ^ n := by
    simp only [hammingDist]
    have hdisj : Disjoint
        (univ.filter fun x : BitString n ↦ f x ≠ a ⬝ᵥ x)
        (univ.filter fun x : BitString n ↦ f x ≠ !(a ⬝ᵥ x)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      cases hfx : f x <;> cases hax : a ⬝ᵥ x <;> simp_all
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (univ.filter fun x : BitString n ↦ f x ≠ a ⬝ᵥ x) ∪
        (univ.filter fun x : BitString n ↦ f x ≠ !(a ⬝ᵥ x)) = univ := by
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases f x <;> cases a ⬝ᵥ x <;> decide
    rw [hunion, card_univ, BitString.card]
  have hw := walshSum_eq_two_pow_sub_two_mul_hammingDist f a
  have hcompZ : (hammingDist f (fun x ↦ a ⬝ᵥ x) : ℤ) +
      (hammingDist f (fun x ↦ !(a ⬝ᵥ x)) : ℤ) = (2 ^ n : ℤ) := by
    exact_mod_cast hcomp
  omega

/-- Every Walsh–Hadamard coefficient of an `n`-bit Boolean function (`n ≥ 1`) is even. -/
theorem even_walshSum {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) (a : BitString n) :
    Even (walshSum f a) := by
  rw [walshSum_eq_two_pow_sub_two_mul_hammingDist]
  have h2 : (2 : ℤ) ∣ (2 ^ n : ℤ) := dvd_pow_self 2 (by omega)
  rcases h2 with ⟨k, hk⟩
  refine ⟨k - (hammingDist f (fun x ↦ a ⬝ᵥ x) : ℤ), ?_⟩
  omega

/-- `maxWalshAbs f` is even for every `n ≥ 1`. -/
theorem even_maxWalshAbs {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    Even (maxWalshAbs f) := by
  obtain ⟨a, ha⟩ := exists_natAbs_walshSum_eq_maxWalshAbs f
  rw [← ha]
  obtain ⟨k, hk⟩ := even_walshSum hn f a
  refine ⟨k.natAbs, ?_⟩
  have h2k : walshSum f a = 2 * k := by omega
  rw [h2k, Int.natAbs_mul]
  change 2 * k.natAbs = k.natAbs + k.natAbs
  omega

/-- Every Walsh–Hadamard magnitude is at most `2 ^ n`. -/
theorem natAbs_walshSum_le_two_pow {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    (walshSum f a).natAbs ≤ 2 ^ n := by
  have hw := walshSum_eq_two_pow_sub_two_mul_hammingDist f a
  have hd : hammingDist f (fun x ↦ a ⬝ᵥ x) ≤ 2 ^ n := by
    rw [hammingDist]
    simpa [BitString.card] using (Finset.card_filter_le (univ : Finset (BitString n))
      fun x ↦ f x ≠ a ⬝ᵥ x)
  have hdZ : (hammingDist f (fun x ↦ a ⬝ᵥ x) : ℤ) ≤ (2 ^ n : ℤ) := by
    exact_mod_cast hd
  have h0Z : (0 : ℤ) ≤ (2 ^ n : ℤ) := by positivity
  have habs : ((walshSum f a).natAbs : ℤ) ≤ (2 ^ n : ℤ) := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  exact_mod_cast habs

/-- `maxWalshAbs f ≤ 2 ^ n`. -/
theorem maxWalshAbs_le_two_pow {n : ℕ} (f : BooleanFunction n) :
    maxWalshAbs f ≤ 2 ^ n :=
  maxWalshAbs_le_iff.mpr fun a ↦ natAbs_walshSum_le_two_pow f a

/-- `boolNonlinearity f` is a lower bound on the Hamming distance from `f` to every affine
Boolean function `x ↦ (a ⬝ᵥ x) ^^ c` (`n ≥ 1`). -/
theorem boolNonlinearity_le_hammingDist_affine {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n)
    (a : BitString n) (c : Bool) :
    boolNonlinearity f ≤ hammingDist f (fun x ↦ (a ⬝ᵥ x) ^^ c) := by
  rw [boolNonlinearity_eq_sub]
  have hle : ((walshSum f a).natAbs : ℤ) ≤ (maxWalshAbs f : ℤ) :=
    Int.ofNat_le.mpr (natAbs_walshSum_le_maxWalshAbs f a)
  have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have h := Nat.two_pow_pred_mul_two hn
    omega
  have h2powZ : (2 : ℤ) * (2 ^ (n - 1) : ℕ) = (2 ^ n : ℤ) := by exact_mod_cast h2pow
  have hmax : maxWalshAbs f / 2 ≤ 2 ^ (n - 1) := by
    have := maxWalshAbs_le_two_pow f
    omega
  cases c
  · have hfn : (fun x : BitString n ↦ (a ⬝ᵥ x) ^^ false) = fun x ↦ a ⬝ᵥ x := by
      funext x; simp
    rw [hfn]
    have hw := walshSum_eq_two_pow_sub_two_mul_hammingDist f a
    have hle' : walshSum f a ≤ (maxWalshAbs f : ℤ) := (Int.le_natAbs).trans hle
    have hZ : ((2 ^ (n - 1) - maxWalshAbs f / 2 : ℕ) : ℤ) ≤
        (hammingDist f (fun x ↦ a ⬝ᵥ x) : ℤ) := by
      rw [Nat.cast_sub hmax]
      omega
    exact_mod_cast hZ
  · have hfn : (fun x : BitString n ↦ (a ⬝ᵥ x) ^^ true) = fun x ↦ !(a ⬝ᵥ x) := by
      funext x; simp
    rw [hfn]
    have hw := neg_walshSum_eq_two_pow_sub_two_mul_hammingDist f a
    have hle' : -walshSum f a ≤ (maxWalshAbs f : ℤ) := by
      have h1 : -walshSum f a ≤ |walshSum f a| := neg_le_abs _
      rw [← Int.natCast_natAbs] at h1
      exact h1.trans hle
    have hZ : ((2 ^ (n - 1) - maxWalshAbs f / 2 : ℕ) : ℤ) ≤
        (hammingDist f (fun x ↦ !(a ⬝ᵥ x)) : ℤ) := by
      rw [Nat.cast_sub hmax]
      omega
    exact_mod_cast hZ

/-- Some affine Boolean function `x ↦ (a ⬝ᵥ x) ^^ c` attains Hamming distance equal to
`boolNonlinearity f` (`n ≥ 1`). -/
theorem exists_affine_hammingDist_eq_boolNonlinearity {n : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) :
    ∃ (a : BitString n) (c : Bool),
      hammingDist f (fun x ↦ (a ⬝ᵥ x) ^^ c) = boolNonlinearity f := by
  obtain ⟨a, ha⟩ := exists_natAbs_walshSum_eq_maxWalshAbs f
  rw [boolNonlinearity_eq_sub, ← ha]
  have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have h := Nat.two_pow_pred_mul_two hn
    omega
  have h2powZ : (2 : ℤ) * (2 ^ (n - 1) : ℕ) = (2 ^ n : ℤ) := by exact_mod_cast h2pow
  obtain ⟨k, hk⟩ := even_walshSum hn f a
  by_cases hpos : 0 ≤ walshSum f a
  · refine ⟨a, false, ?_⟩
    have hfn : (fun x : BitString n ↦ (a ⬝ᵥ x) ^^ false) = fun x ↦ a ⬝ᵥ x := by
      funext x; simp
    rw [hfn]
    have hw := walshSum_eq_two_pow_sub_two_mul_hammingDist f a
    have hna : ((walshSum f a).natAbs : ℤ) = walshSum f a := Int.natAbs_of_nonneg hpos
    have hle : (walshSum f a).natAbs ≤ 2 ^ n := natAbs_walshSum_le_two_pow f a
    have hZ : (hammingDist f (fun x ↦ a ⬝ᵥ x) : ℤ) =
        ((2 ^ (n - 1) - (walshSum f a).natAbs / 2 : ℕ) : ℤ) := by omega
    exact_mod_cast hZ
  · refine ⟨a, true, ?_⟩
    have hfn : (fun x : BitString n ↦ (a ⬝ᵥ x) ^^ true) = fun x ↦ !(a ⬝ᵥ x) := by
      funext x; simp
    rw [hfn]
    have hw := neg_walshSum_eq_two_pow_sub_two_mul_hammingDist f a
    have hna : ((walshSum f a).natAbs : ℤ) = -walshSum f a :=
      Int.ofNat_natAbs_of_nonpos (by omega)
    have hle : (walshSum f a).natAbs ≤ 2 ^ n := natAbs_walshSum_le_two_pow f a
    have hZ : (hammingDist f (fun x ↦ !(a ⬝ᵥ x)) : ℤ) =
        ((2 ^ (n - 1) - (walshSum f a).natAbs / 2 : ℕ) : ℤ) := by omega
    exact_mod_cast hZ

/-- **Parseval's identity** for integer Walsh–Hadamard coefficients, derived directly from
`Cslib.BitString.sum_fourierCoeff_sq_signVal`. -/
theorem parseval_walshSum {n : ℕ} (f : BooleanFunction n) :
    ∑ a : BitString n, walshSum f a ^ 2 = (2 ^ (2 * n) : ℤ) := by
  have hR : ((∑ a : BitString n, walshSum f a ^ 2 : ℤ) : ℝ) = ((2 ^ (2 * n) : ℤ) : ℝ) := by
    push_cast
    have hterm : ∀ a : BitString n,
        (walshSum f a : ℝ) ^ 2 =
          (2 : ℝ) ^ (2 * n) * fourierCoeff (fun x ↦ signVal (f x)) (maskSupport a) ^ 2 := by
      intro a
      rw [walshSum_cast_eq_fourierCoeff, mul_pow, ← pow_mul, mul_comm n 2]
    simp_rw [hterm, ← mul_sum]
    have hsum : ∑ a : BitString n, fourierCoeff (fun x ↦ signVal (f x)) (maskSupport a) ^ 2 =
        ∑ S : Finset (Fin n), fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 :=
      Fintype.sum_equiv (maskSupportEquiv n) _ _ fun _ ↦ rfl
    rw [hsum, sum_fourierCoeff_sq_signVal, mul_one]
  exact_mod_cast hR

/-- Parseval lower bound: `2 ^ n ≤ maxWalshAbs f ^ 2` for every `n`-bit Boolean function. -/
theorem two_pow_le_maxWalshAbs_sq {n : ℕ} (f : BooleanFunction n) :
    2 ^ n ≤ maxWalshAbs f ^ 2 := by
  have hsum : ∑ a : BitString n, (walshSum f a).natAbs ^ 2 = 2 ^ (2 * n) := by
    have hZ := parseval_walshSum f
    have hcast : ∀ a : BitString n, (walshSum f a ^ 2 : ℤ) = ((walshSum f a).natAbs ^ 2 : ℕ) := by
      intro a
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    simp_rw [hcast] at hZ
    exact_mod_cast hZ
  have hle : ∑ a : BitString n, (walshSum f a).natAbs ^ 2 ≤ 2 ^ n * maxWalshAbs f ^ 2 := by
    calc ∑ a : BitString n, (walshSum f a).natAbs ^ 2
        ≤ ∑ _a : BitString n, maxWalshAbs f ^ 2 :=
          sum_le_sum fun a _ ↦ Nat.pow_le_pow_left (natAbs_walshSum_le_maxWalshAbs f a) 2
      _ = 2 ^ n * maxWalshAbs f ^ 2 := by
          rw [sum_const, card_univ, BitString.card, smul_eq_mul]
  rw [hsum, two_mul, pow_add] at hle
  exact Nat.le_of_mul_le_mul_left hle (by positivity)

/-- Covering-radius upper bound on Boolean nonlinearity: `2 ^ n ≤ (2 ^ n - 2 * NL(f)) ^ 2`. -/
theorem covering_radius_bound {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    2 ^ n ≤ (2 ^ n - 2 * boolNonlinearity f) ^ 2 := by
  have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have h := Nat.two_pow_pred_mul_two hn
    omega
  obtain ⟨k, hk⟩ := even_maxWalshAbs hn f
  have hmax_le := maxWalshAbs_le_two_pow f
  have hsub : 2 ^ n - 2 * boolNonlinearity f = maxWalshAbs f := by
    rw [boolNonlinearity_eq_sub]
    omega
  rw [hsub]
  exact two_pow_le_maxWalshAbs_sq f

/-- For every 8-bit Boolean function, `boolNonlinearity f ≤ 120` (bent-function ceiling). -/
theorem boolNonlinearity_eight_le_120 (f : BooleanFunction 8) :
    boolNonlinearity f ≤ 120 := by
  have h := covering_radius_bound (n := 8) (by decide) f
  have hle : boolNonlinearity f ≤ 128 := by
    rw [boolNonlinearity_eq_sub]
    omega
  by_contra hgt
  push Not at hgt
  have : 256 - 2 * boolNonlinearity f ≤ 14 := by omega
  have hsq : (256 - 2 * boolNonlinearity f) ^ 2 ≤ 196 := by nlinarith
  norm_num at h
  omega

/-- For any balanced Boolean function on `n ≥ 2` bits (`walshSum f 0 = 0`), every Walsh–Hadamard
coefficient is divisible by `4`. -/
theorem four_dvd_walshSum_of_balanced {n : ℕ} (hn : 2 ≤ n) {f : BooleanFunction n}
    (hbal : walshSum f 0 = 0) (a : BitString n) :
    (4 : ℤ) ∣ walshSum f a := by
  by_cases ha : a = 0
  · subst ha
    rw [hbal]
    exact dvd_zero 4
  · have hdiff : walshSum f 0 - walshSum f a =
        2 * ∑ x ∈ univ.filter fun x : BitString n ↦ a ⬝ᵥ x = true,
          if f x then (-1 : ℤ) else 1 := by
      rw [walshSum_eq_sum, walshSum_eq_sum, ← sum_sub_distrib, mul_sum, sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      have h0 : (0 : BitString n) ⬝ᵥ x = false := by simp [Bool.zero_eq_false]
      rw [h0, Bool.xor_false]
      cases hax : a ⬝ᵥ x <;> cases f x <;> decide
    have hcard : #{x : BitString n | a ⬝ᵥ x = true} = 2 ^ (n - 1) := by
      have hfalse := card_dotProduct_eq_false (w := a) ha
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
        fun x ↦ a ⬝ᵥ x = false
      have hswap : (univ.filter fun x : BitString n ↦ a ⬝ᵥ x = false) =
          (univ.filter fun x : BitString n ↦ x ⬝ᵥ a = false) := by
        congr 1; funext x; rw [dotProduct_comm]
      have hnot : (univ.filter fun x : BitString n ↦ ¬a ⬝ᵥ x = false) =
          (univ.filter fun x : BitString n ↦ a ⬝ᵥ x = true) := by
        ext x; simp
      rw [hswap, hfalse, hnot, card_univ, BitString.card] at htot
      have h2 := Nat.two_pow_pred_mul_two (by omega : 1 ≤ n)
      omega
    have heven_sum : Even (∑ x ∈ univ.filter fun x : BitString n ↦ a ⬝ᵥ x = true,
        if f x then (-1 : ℤ) else 1) := by
      have hrew : ∀ x, (if f x then (-1 : ℤ) else 1) = 1 - 2 * (if f x then (1 : ℤ) else 0) := by
        intro x; cases f x <;> decide
      simp_rw [hrew, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one, ← mul_sum]
      have h2pow : (2 : ℤ) ∣ ((2 ^ (n - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact dvd_pow_self 2 (by omega)
      rcases h2pow with ⟨m, hm⟩
      refine ⟨m - ∑ x ∈ univ.filter fun x : BitString n ↦ a ⬝ᵥ x = true,
          if f x then (1 : ℤ) else 0, ?_⟩
      omega
    rcases heven_sum with ⟨m, hm⟩
    rw [hbal, zero_sub] at hdiff
    refine ⟨-m, ?_⟩
    omega

/-- Every balanced 8-bit Boolean function (in particular every coordinate or component function
of a bijective `8 × 8` S-box) has nonlinearity at most `118`. -/
theorem balanced_boolNonlinearity_eight_le_118 {f : BooleanFunction 8}
    (hbal : walshSum f 0 = 0) :
    boolNonlinearity f ≤ 118 := by
  have hsum : ∑ a : BitString 8, (walshSum f a).natAbs ^ 2 = 65536 := by
    have hZ := parseval_walshSum f
    have hcast : ∀ a : BitString 8, (walshSum f a ^ 2 : ℤ) = ((walshSum f a).natAbs ^ 2 : ℕ) := by
      intro a
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    simp_rw [hcast] at hZ
    have hN : ∑ a : BitString 8, (walshSum f a).natAbs ^ 2 = 2 ^ 16 := by
      exact_mod_cast hZ
    simpa using hN
  have hsplit : ∑ a ∈ univ.erase (0 : BitString 8), (walshSum f a).natAbs ^ 2 = 65536 := by
    have h := Finset.add_sum_erase univ (fun a : BitString 8 ↦ (walshSum f a).natAbs ^ 2)
      (mem_univ 0)
    rw [hbal] at h
    simpa using h.trans hsum
  have hle : 65536 ≤ 255 * maxWalshAbs f ^ 2 := by
    calc 65536 = ∑ a ∈ univ.erase (0 : BitString 8), (walshSum f a).natAbs ^ 2 := hsplit.symm
      _ ≤ ∑ _a ∈ univ.erase (0 : BitString 8), maxWalshAbs f ^ 2 :=
          sum_le_sum fun a _ ↦ Nat.pow_le_pow_left (natAbs_walshSum_le_maxWalshAbs f a) 2
      _ = 255 * maxWalshAbs f ^ 2 := by
          rw [sum_const, card_erase_of_mem (mem_univ 0), card_univ, BitString.card, smul_eq_mul]
          norm_num
  obtain ⟨a, ha⟩ := exists_natAbs_walshSum_eq_maxWalshAbs f
  obtain ⟨k, hk⟩ := four_dvd_walshSum_of_balanced (by decide) hbal a
  have h4dvd : 4 ∣ maxWalshAbs f := by
    rw [← ha, hk, Int.natAbs_mul]
    exact ⟨k.natAbs, rfl⟩
  have hge17 : 17 ≤ maxWalshAbs f := by
    by_contra hlt
    push Not at hlt
    have hsq : maxWalshAbs f ^ 2 ≤ 256 := by nlinarith
    omega
  rcases h4dvd with ⟨q, hq⟩
  have hge20 : 20 ≤ maxWalshAbs f := by omega
  rw [boolNonlinearity_eq_sub]
  omega

/-! ### 2. Bijectivity, Balancedness, and SPN Encryption (Background, Section a) -/

/-- A Boolean function on `n ≥ 1` bits has zero zero-mask Walsh sum iff it is balanced
(takes `true` on exactly `2 ^ (n - 1)` inputs). -/
theorem walshSum_zero_eq_zero_iff_balanced {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    walshSum f 0 = 0 ↔ #{x : BitString n | f x = true} = 2 ^ (n - 1) := by
  have hw := walshSum_eq_two_pow_sub_two_mul_hammingDist f 0
  have hdist : hammingDist f (fun x ↦ (0 : BitString n) ⬝ᵥ x) =
      #{x : BitString n | f x = true} := by
    simp only [hammingDist, zero_dotProduct, Bool.zero_eq_false]
    congr 1
    ext x
    cases f x <;> simp
  rw [hdist] at hw
  have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have h := Nat.two_pow_pred_mul_two hn
    omega
  have h2powZ : (2 : ℤ) * (2 ^ (n - 1) : ℕ) = (2 ^ n : ℤ) := by exact_mod_cast h2pow
  omega

/-- Every nonzero linear component function of a bijective `n × n` S-box is balanced
(`walshSum (sboxComponent S b) 0 = 0`). -/
theorem walshSum_component_zero_of_bijective {n : ℕ} {S : SBox n n}
    (hS : Function.Bijective S) {b : BitString n} (hb : b ≠ 0) :
    walshSum (sboxComponent S b) 0 = 0 := by
  rw [walshSum_eq_sum]
  have hrew : ∑ x : BitString n, (if sboxComponent S b x ^^ ((0 : BitString n) ⬝ᵥ x)
        then (-1 : ℤ) else 1) =
      ∑ y : BitString n, (if b ⬝ᵥ y then (-1 : ℤ) else 1) := by
    refine Fintype.sum_bijective S hS _ _ fun x ↦ ?_
    simp only [sboxComponent_apply, zero_dotProduct, Bool.zero_eq_false, Bool.xor_false]
  rw [hrew, sum_ite_dotProduct, ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]

/-- **Walsh–Hadamard characterization of bijective S-boxes** (Section a): an `n × n` S-box `S` is
bijective if and only if every nonzero linear component `x ↦ b ⬝ᵥ S x` is balanced. -/
theorem bijective_iff_components_balanced {n : ℕ} (S : SBox n n) :
    Function.Bijective S ↔ ∀ b : BitString n, b ≠ 0 → walshSum (sboxComponent S b) 0 = 0 := by
  constructor
  · intro hS b hb
    exact walshSum_component_zero_of_bijective hS hb
  · intro hbal
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, rfl⟩
    intro y
    have hcount : ((2 ^ n : ℤ) * (#{x : BitString n | S x = y} : ℤ)) = (2 ^ n : ℤ) := by
      have h1 : ∑ x : BitString n, ∑ b : BitString n,
          (if b ⬝ᵥ (S x + y) then (-1 : ℤ) else 1) =
          (2 ^ n : ℤ) * (#{x : BitString n | S x = y} : ℤ) := by
        have hinner : ∀ x : BitString n,
            ∑ b : BitString n, (if b ⬝ᵥ (S x + y) then (-1 : ℤ) else 1) =
              if S x = y then (2 ^ n : ℤ) else 0 := by
          intro x
          have hcomm : ∀ b : BitString n, b ⬝ᵥ (S x + y) = (S x + y) ⬝ᵥ b :=
            fun b ↦ dotProduct_comm b (S x + y)
          simp_rw [hcomm]
          rw [sum_ite_dotProduct, Fintype.card_fin]
          have hiff : S x + y = 0 ↔ S x = y := by
            constructor
            · intro h
              have := congrArg (· + y) h
              simpa [add_assoc, BitString.add_self] using this
            · intro h
              rw [h, BitString.add_self]
          simp [hiff]
        simp_rw [hinner]
        rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
      have h2 : ∑ b : BitString n, ∑ x : BitString n,
          (if b ⬝ᵥ (S x + y) then (-1 : ℤ) else 1) = (2 ^ n : ℤ) := by
        have hsplit : ∀ b : BitString n,
            ∑ x : BitString n, (if b ⬝ᵥ (S x + y) then (-1 : ℤ) else 1) =
              (if b ⬝ᵥ y then (-1 : ℤ) else 1) * walshSum (sboxComponent S b) 0 := by
          intro b
          rw [walshSum_eq_sum, mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [dotProduct_add, sboxComponent_apply, zero_dotProduct, Bool.zero_eq_false,
            Bool.xor_false, Bool.add_eq_xor]
          cases b ⬝ᵥ S x <;> cases b ⬝ᵥ y <;> decide
        simp_rw [hsplit]
        rw [Finset.sum_eq_single (0 : BitString n)]
        · rw [zero_dotProduct, Bool.zero_eq_false, ite_eq_right_iff.mpr (by decide), one_mul,
            walshSum_eq_sum]
          simp [sboxComponent_apply]
        · intro b _ hb
          rw [hbal b hb, mul_zero]
        · intro h0
          exact absurd (mem_univ 0) h0
      rw [← h1, sum_comm, h2]
    have hpos : (0 : ℤ) < 2 ^ n := by positivity
    have hcard1 : #{x : BitString n | S x = y} = 1 := by
      have : (#{x : BitString n | S x = y} : ℤ) = 1 := by nlinarith
      exact_mod_cast this
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #{x : BitString n | S x = y})
    exact ⟨x, (mem_filter.mp hx).2⟩

/-- Lifting any family of bijective `n × n` S-boxes into a multi-round substitution–permutation
network `Cslib.Crypto.SPN.spnNetworkEquiv` yields a bijection on `SPNState boxes (BitString n)`
(Background, linking to `CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks`). -/
theorem spn_bijective_of_sbox {boxes n : ℕ}
    (sboxes : Fin boxes → SBox n n) (hbij : ∀ i, Function.Bijective (sboxes i))
    (mixLayer : Equiv.Perm (SPNState boxes (BitString n)))
    (roundKeys : List (SPNState boxes (BitString n)))
    (finalKey : SPNState boxes (BitString n)) :
    Function.Bijective
      (spnNetworkEquiv (fun i ↦ Equiv.ofBijective (sboxes i) (hbij i))
        mixLayer roundKeys finalKey) :=
  bijective_spnNetworkEquiv _ mixLayer roundKeys finalKey

/-! ### 3. Linear Approximation Probability and Inverse Relation with Nonlinearity (Section f) -/

/-- Exact identity relating `linearBias S a b` to the Walsh–Hadamard magnitude `|W_{b · S}(a)|`. -/
theorem linearBias_eq_abs_walshSum_div {m n : ℕ} (S : SBox m n) (a : BitString m)
    (b : BitString n) :
    linearBias S a b = ((walshSum (sboxComponent S b) a).natAbs : ℝ) / (2 : ℝ) ^ (m + 1) := by
  rw [linearBias_eq]
  have hcount : (2 : ℤ) * (#{x : BitString m | a ⬝ᵥ x = b ⬝ᵥ S x} : ℤ) - (2 ^ m : ℤ) =
      walshSum (sboxComponent S b) a := by
    have hw := walshSum_eq_two_pow_sub_two_mul_hammingDist (sboxComponent S b) a
    have hcomp : #{x : BitString m | a ⬝ᵥ x = b ⬝ᵥ S x} +
        hammingDist (sboxComponent S b) (fun x ↦ a ⬝ᵥ x) = 2 ^ m := by
      have hhd : hammingDist (sboxComponent S b) (fun x ↦ a ⬝ᵥ x) =
          #{x : BitString m | b ⬝ᵥ S x ≠ a ⬝ᵥ x} := by
        rw [hammingDist]
        rfl
      rw [hhd]
      have hdisj : Disjoint
          (univ.filter fun x : BitString m ↦ a ⬝ᵥ x = b ⬝ᵥ S x)
          (univ.filter fun x : BitString m ↦ b ⬝ᵥ S x ≠ a ⬝ᵥ x) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2
        exact h2 h1.symm
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (univ.filter fun x : BitString m ↦ a ⬝ᵥ x = b ⬝ᵥ S x) ∪
          (univ.filter fun x : BitString m ↦ b ⬝ᵥ S x ≠ a ⬝ᵥ x) = univ := by
        ext x
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        by_cases h : a ⬝ᵥ x = b ⬝ᵥ S x
        · exact Or.inl h
        · exact Or.inr (Ne.symm h)
      rw [hunion, card_univ, BitString.card]
    have hcompZ : (#{x : BitString m | a ⬝ᵥ x = b ⬝ᵥ S x} : ℤ) +
        (hammingDist (sboxComponent S b) (fun x ↦ a ⬝ᵥ x) : ℤ) = (2 ^ m : ℤ) := by
      exact_mod_cast hcomp
    omega
  have hR : ((#{x : BitString m | a ⬝ᵥ x = b ⬝ᵥ S x} : ℝ) / (2 : ℝ) ^ m) - (1 : ℝ) / 2 =
      (walshSum (sboxComponent S b) a : ℝ) / (2 : ℝ) ^ (m + 1) := by
    have hpow : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    have hZ : (walshSum (sboxComponent S b) a : ℝ) =
        2 * (#{x : BitString m | a ⬝ᵥ x = b ⬝ᵥ S x} : ℝ) - (2 : ℝ) ^ m := by
      exact_mod_cast hcount.symm
    rw [hZ, pow_succ]
    field_simp [hpow]
  rw [hR, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)),
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- Every nontrivial linear bias is bounded above by `linearApproxProb`. -/
theorem linearBias_le_linearApproxProb {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (S : SBox m n)
    {a : BitString m} {b : BitString n} (ha : a ≠ 0) (hb : b ≠ 0) :
    linearBias S a b ≤ linearApproxProb hm hn S := by
  rw [linearBias_eq_abs_walshSum_div, linearApproxProb_eq]
  gcongr
  exact natAbs_walshSum_le_maxNontrivialWalsh hm hn S ha hb

/-- Some nontrivial pair `(a, b)` attains `linearApproxProb`. -/
theorem exists_linearBias_eq_linearApproxProb {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (S : SBox m n) :
    ∃ a : BitString m, ∃ b : BitString n,
      a ≠ 0 ∧ b ≠ 0 ∧ linearBias S a b = linearApproxProb hm hn S := by
  obtain ⟨a, b, ha, hb, heq⟩ := exists_natAbs_walshSum_eq_maxNontrivialWalsh hm hn S
  refine ⟨a, b, ha, hb, ?_⟩
  rw [linearBias_eq_abs_walshSum_div, linearApproxProb_eq, heq]

/-- **Exact duality between Linear Approximation Probability and vectorial nonlinearity**
(Section f): for every bijective `n × n` S-box (`n ≥ 1`),
`LAP(S) = 1 / 2 - NL_vec(S) / 2 ^ n`, formally establishing the inverse relation between LAP
and S-box nonlinearity. -/
theorem linearApproxProb_eq_sub_vectorialNonlinearity {n : ℕ} (hn : 1 ≤ n) {S : SBox n n}
    (hS : Function.Bijective S) :
    linearApproxProb hn hn S =
      (1 : ℝ) / 2 - (vectorialNonlinearity hn S : ℝ) / (2 : ℝ) ^ n := by
  have hmax : maxNontrivialWalsh hn hn S = 2 ^ n - 2 * vectorialNonlinearity hn S := by
    have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
      have h := Nat.two_pow_pred_mul_two hn
      omega
    have hrel : ∀ b : BitString n, b ≠ 0 →
        maxWalshAbs (sboxComponent S b) = 2 ^ n - 2 * boolNonlinearity (sboxComponent S b) := by
      intro b _
      obtain ⟨k, hk⟩ := even_maxWalshAbs hn (sboxComponent S b)
      have hle := maxWalshAbs_le_two_pow (sboxComponent S b)
      rw [boolNonlinearity_eq_sub]
      omega
    apply le_antisymm
    · rw [maxNontrivialWalsh_le_iff]
      intro a _ b hb
      calc (walshSum (sboxComponent S b) a).natAbs
          ≤ maxWalshAbs (sboxComponent S b) := natAbs_walshSum_le_maxWalshAbs _ a
        _ = 2 ^ n - 2 * boolNonlinearity (sboxComponent S b) := hrel b hb
        _ ≤ 2 ^ n - 2 * vectorialNonlinearity hn S :=
            Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 (vectorialNonlinearity_le hn S hb)) _
    · obtain ⟨b, hb, hbeq⟩ := exists_vectorialNonlinearity_eq hn S
      obtain ⟨a, ha⟩ := exists_natAbs_walshSum_eq_maxWalshAbs (sboxComponent S b)
      rw [← hbeq, ← hrel b hb, ← ha]
      by_cases ha0 : a = 0
      · subst ha0
        rw [walshSum_component_zero_of_bijective hS hb]
        exact Nat.zero_le _
      · exact natAbs_walshSum_le_maxNontrivialWalsh hn hn S ha0 hb
  have hnl_le : vectorialNonlinearity hn S ≤ 2 ^ (n - 1) := by
    obtain ⟨b, _, hbeq⟩ := exists_vectorialNonlinearity_eq hn S
    rw [← hbeq, boolNonlinearity_eq_sub]
    exact Nat.sub_le _ _
  have h2nl_le : 2 * vectorialNonlinearity hn S ≤ 2 ^ n := by
    have h := Nat.two_pow_pred_mul_two hn
    omega
  rw [linearApproxProb_eq, hmax, Nat.cast_sub h2nl_le, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_succ]
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [hpow]

/-! ### 4. Strict Avalanche Criterion (SAC) and BIC-SAC (Sections d & e) -/

/-- Exact rational form of `sacEntry S i j` in terms of `sacCount S i j`, bridging
`Cslib.BitString.influence` to explicit avalanche counts. -/
theorem sacEntry_eq_sacCount_div {m n : ℕ} (S : SBox m n) (i : Fin m) (j : Fin n) :
    sacEntry S i j = (sacCount S i j : ℝ) / (2 : ℝ) ^ m := by
  rw [sacEntry_eq_influence, influence_signVal, expect_eq_sum_div_card, card_univ,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat, sacCount_eq]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [sboxCoord_apply]
  by_cases h : S (Function.update x i (!x i)) j = S x j
  · simp [h]
  · simp [h]

/-- **Spectral formula for SAC**: `sacEntry S i j` equals the Fourier weight of output bit `j`
on subsets containing input bit `i` (via `Cslib.BitString.influence_eq_sum_fourierCoeff_sq`). -/
theorem sacEntry_eq_fourier_weight {m n : ℕ} (S : SBox m n) (i : Fin m) (j : Fin n) :
    sacEntry S i j =
      ∑ T with i ∈ T, fourierCoeff (fun x ↦ signVal (sboxCoord S j x)) T ^ 2 := by
  rw [sacEntry_eq_influence]
  exact influence_eq_sum_fourierCoeff_sq i _

/-- Every SAC count is even, since `x ↦ update x i (!x i)` pairs solutions without fixed points. -/
theorem even_sacCount {m n : ℕ} (S : SBox m n) (i : Fin m) (j : Fin n) :
    Even (sacCount S i j) := by
  rw [sacCount_eq]
  have hpair :
      #{x : BitString m | sboxCoord S j (Function.update x i (!x i)) ≠ sboxCoord S j x} =
      #{x : BitString m | sboxCoord S j (Function.update x i (!x i)) ≠ sboxCoord S j x ∧
          x i = false} +
      #{x : BitString m | sboxCoord S j (Function.update x i (!x i)) ≠ sboxCoord S j x ∧
          x i = true} := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and]
      cases x i <;> simp
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      rw [h1.2] at h2
      exact Bool.false_ne_true h2.2
  have heq :
      #{x : BitString m | sboxCoord S j (Function.update x i (!x i)) ≠ sboxCoord S j x ∧
          x i = false} =
      #{x : BitString m | sboxCoord S j (Function.update x i (!x i)) ≠ sboxCoord S j x ∧
          x i = true} := by
    refine Finset.card_bij (fun x _ ↦ Function.update x i (!x i)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨?_, ?_⟩
      · simpa [Function.update_idem, Ne.symm] using hx.1.symm
      · simp [hx.2]
    · intro x₁ _ x₂ _ h
      have h' := congrArg (fun z ↦ Function.update z i (!z i)) h
      simpa [Function.update_idem] using h'
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨Function.update y i (!y i), ?_, by simp [Function.update_idem]⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · simpa [Function.update_idem] using hy.1.symm
      · simp [hy.2]
  rw [hpair, heq]
  exact ⟨_, rfl⟩

/-- For any balanced coordinate function on `m ≥ 2` bits, the SAC count is divisible by `4`. -/
theorem four_dvd_sacCount_of_balanced {m n : ℕ} (hm : 2 ≤ m) (S : SBox m n) (i : Fin m)
    (j : Fin n) (hbal : walshSum (sboxCoord S j) 0 = 0) :
    4 ∣ sacCount S i j := by
  have hcnt := (walshSum_zero_eq_zero_iff_balanced (by omega) (sboxCoord S j)).mp hbal
  let f := sboxCoord S j
  let s0 : Finset (BitString m) := univ.filter fun x ↦ x i = false
  let a := #{x ∈ s0 | f x = true ∧ f (Function.update x i true) = true}
  let b := #{x ∈ s0 | f x = true ∧ f (Function.update x i true) = false}
  let c := #{x ∈ s0 | f x = false ∧ f (Function.update x i true) = true}
  have htrue : #{x : BitString m | f x = true} = 2 * a + b + c := by
    have hsplit : #{x : BitString m | f x = true} =
        #{x ∈ s0 | f x = true} + #{x ∈ univ.filter (fun x : BitString m ↦ x i = true) |
          f x = true} := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [s0, mem_union, mem_filter, mem_univ, true_and]
        cases x i <;> simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [s0, mem_filter, mem_univ, true_and] at hx1 hx2
        rw [hx1.1] at hx2
        exact Bool.false_ne_true hx2.1
    have h1 : #{x ∈ s0 | f x = true} = a + b := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter]
        cases f (Function.update x i true) <;> simp
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2; rw [h1.2] at h2; exact Bool.false_ne_true.symm h2.2
    have h2 : #{x ∈ univ.filter (fun x : BitString m ↦ x i = true) | f x = true} = a + c := by
      have hbij : #{x ∈ univ.filter (fun x : BitString m ↦ x i = true) | f x = true} =
          #{x ∈ s0 | f (Function.update x i true) = true} := by
        refine Finset.card_bij (fun y _ ↦ Function.update y i false) ?_ ?_ ?_
        · intro y hy
          simp only [s0, mem_filter, mem_univ, true_and] at hy ⊢
          refine ⟨by simp, ?_⟩
          have : Function.update (Function.update y i false) i true = y := by
            funext k; by_cases hk : k = i
            · subst hk; simp [hy.1]
            · simp [hk]
          rw [this]; exact hy.2
        · intro y₁ hy₁ y₂ hy₂ h
          simp only [mem_filter, mem_univ, true_and] at hy₁ hy₂
          funext k
          by_cases hk : k = i
          · subst hk; rw [hy₁.1, hy₂.1]
          · have hk' := congrFun h k; simpa [hk] using hk'
        · intro x hx
          simp only [s0, mem_filter, mem_univ, true_and] at hx
          refine ⟨Function.update x i true, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            exact ⟨by simp, hx.2⟩
          · funext k; by_cases hk : k = i
            · subst hk; simp [hx.1]
            · simp [hk]
      rw [hbij, ← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter]
        cases f x <;> simp
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2; rw [h1.1] at h2; exact Bool.false_ne_true.symm h2.1
    omega
  have hsac : sacCount S i j = 2 * (b + c) := by
    rw [sacCount_eq]
    have hpair :
        #{x : BitString m | f (Function.update x i (!x i)) ≠ f x} =
        #{x ∈ s0 | f (Function.update x i true) ≠ f x} +
        #{x ∈ univ.filter (fun x : BitString m ↦ x i = true) |
          f (Function.update x i false) ≠ f x} := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [s0, mem_union, mem_filter, mem_univ, true_and]
        cases hx : x i <;> simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [s0, mem_filter, mem_univ, true_and] at hx1 hx2
        rw [hx1.1] at hx2; exact Bool.false_ne_true hx2.1
    have hhalf :
        #{x ∈ univ.filter (fun x : BitString m ↦ x i = true) |
          f (Function.update x i false) ≠ f x} =
        #{x ∈ s0 | f (Function.update x i true) ≠ f x} := by
      refine Finset.card_bij (fun y _ ↦ Function.update y i false) ?_ ?_ ?_
      · intro y hy
        simp only [s0, mem_filter, mem_univ, true_and] at hy ⊢
        refine ⟨by simp, ?_⟩
        have hup : Function.update (Function.update y i false) i true = y := by
          funext k; by_cases hk : k = i
          · subst hk; simp [hy.1]
          · simp [hk]
        rw [hup]
        exact hy.2.symm
      · intro y₁ hy₁ y₂ hy₂ h
        simp only [mem_filter, mem_univ, true_and] at hy₁ hy₂
        funext k; by_cases hk : k = i
        · subst hk; rw [hy₁.1, hy₂.1]
        · have hk' := congrFun h k; simpa [hk] using hk'
      · intro x hx
        simp only [s0, mem_filter, mem_univ, true_and] at hx
        refine ⟨Function.update x i true, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨by simp, ?_⟩
          have hup : Function.update (Function.update x i true) i false = x := by
            funext k; by_cases hk : k = i
            · subst hk; simp [hx.1]
            · simp [hk]
          rw [hup]
          exact hx.2.symm
        · funext k; by_cases hk : k = i
          · subst hk; simp [hx.1]
          · simp [hk]
    have hbc : #{x ∈ s0 | f (Function.update x i true) ≠ f x} = b + c := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter]
        cases f x <;> cases f (Function.update x i true) <;> simp
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2; rw [h1.1] at h2; exact Bool.false_ne_true.symm h2.1
    change #{x : BitString m | f (Function.update x i (!x i)) ≠ f x} = 2 * (b + c)
    omega
  have heven2 : 2 ∣ 2 ^ (m - 1) := dvd_pow_self 2 (by omega)
  rcases heven2 with ⟨t, ht⟩
  have hbc_even : 2 ∣ b + c := by
    have hcnt' : #{x : BitString m | f x = true} = 2 ^ (m - 1) := hcnt
    have : 2 * a + (b + c) = 2 * t := by omega
    exact ⟨t - a, by omega⟩
  rcases hbc_even with ⟨r, hr⟩
  exact ⟨r, by omega⟩

/-- Exact rational form of `bicSacEntry S j k` in terms of `bicSacCount S j k`. -/
theorem bicSacEntry_eq_count_div {m n : ℕ} (S : SBox m n) {j k : Fin n} (hjk : j ≠ k) :
    bicSacEntry S j k = (bicSacCount S j k : ℝ) / ((m : ℝ) * (2 : ℝ) ^ m) := by
  rw [bicSacEntry_of_ne S hjk, bicSacCount_of_ne S hjk, totalInfluence]
  have hterm : ∀ i : Fin m,
      influence i (fun x ↦ signVal (sboxCoord S j x ^^ sboxCoord S k x)) =
        (#{x : BitString m |
          (sboxCoord S j (Function.update x i (!x i)) ^^
            sboxCoord S k (Function.update x i (!x i))) ≠
            (sboxCoord S j x ^^ sboxCoord S k x)} : ℝ) / (2 : ℝ) ^ m := by
    intro i
    rw [influence_signVal, expect_eq_sum_div_card, card_univ, BitString.card,
      Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [sboxCoord_apply]
    by_cases h : (S (Function.update x i (!x i)) j ^^ S (Function.update x i (!x i)) k) =
        (S x j ^^ S x k)
    · simp [h]
    · simp [h]
  simp_rw [hterm, ← sum_div, div_div, mul_comm ((2 : ℝ) ^ m) (m : ℝ), Nat.cast_sum]

/-- The BIC-SAC matrix is symmetric: `bicSacEntry S j k = bicSacEntry S k j`. -/
theorem bicSacEntry_symm {m n : ℕ} (S : SBox m n) (j k : Fin n) :
    bicSacEntry S j k = bicSacEntry S k j := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · rw [bicSacEntry_of_ne S hjk, bicSacEntry_of_ne S (Ne.symm hjk)]
    congr 2
    funext x
    rw [Bool.xor_comm]

/-- **Spectral formula for BIC-SAC**: off-diagonal entries equal the average degree-weighted
Fourier energy of `S_j ⊕ S_k` (via `totalInfluence_eq_sum_card_mul_fourierCoeff_sq`). -/
theorem bicSacEntry_eq_fourier_weight {m n : ℕ} (S : SBox m n) {j k : Fin n} (hjk : j ≠ k) :
    bicSacEntry S j k =
      (∑ T : Finset (Fin m), (#T : ℝ) *
        fourierCoeff (fun x ↦ signVal (sboxCoord S j x ^^ sboxCoord S k x)) T ^ 2) / (m : ℝ) := by
  rw [bicSacEntry_of_ne S hjk, totalInfluence_eq_sum_card_mul_fourierCoeff_sq]

/-! ### 5. Differential Distribution Table (DDT) and Differential Uniformity (Section g) -/

/-- The zero input-difference row of the DDT is `(2^m, 0, ..., 0)`. -/
theorem ddtEntry_zero_left {m n : ℕ} (S : SBox m n) (dy : BitString n) :
    ddtEntry S 0 dy = if dy = 0 then 2 ^ m else 0 := by
  rw [ddtEntry_eq]
  simp only [add_zero, BitString.add_self]
  split_ifs with h
  · subst h
    simp
  · have hne : (0 : BitString n) ≠ dy := Ne.symm h
    simp [hne]

/-- For a bijective S-box, the zero output-difference column vanishes for all `dx ≠ 0`. -/
theorem ddtEntry_zero_right_of_bijective {n : ℕ} {S : SBox n n} (hS : Function.Bijective S)
    {dx : BitString n} (hdx : dx ≠ 0) :
    ddtEntry S dx 0 = 0 := by
  rw [ddtEntry_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have hEq : S x = S (x + dx) := by
    have := congrArg (· + S (x + dx)) h
    simpa [add_assoc, BitString.add_self] using this
  have hx : x = x + dx := hS.1 hEq
  have h0 : dx = 0 := by
    have := congrArg (x + ·) hx
    simpa [add_assoc, BitString.add_self] using this.symm
  exact hdx h0

/-- Every row of the DDT sums to `2 ^ m`. -/
theorem sum_ddtEntry_eq_two_pow {m n : ℕ} (S : SBox m n) (dx : BitString m) :
    ∑ dy : BitString n, ddtEntry S dx dy = 2 ^ m := by
  simp_rw [ddtEntry_eq]
  rw [← Finset.card_biUnion]
  · have hunion : univ.biUnion (fun dy : BitString n ↦
        univ.filter fun x : BitString m ↦ S x + S (x + dx) = dy) = univ := by
      ext x
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨S x + S (x + dx), rfl⟩
    rw [hunion, card_univ, BitString.card]
  · intro dy₁ _ dy₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hne (h1.symm.trans h2)

/-- Every nontrivial DDT entry `ddtEntry S dx dy` (`dx ≠ 0`) is even, because `x ↦ x + dx` is
a fixed-point-free involution preserving `S x + S (x + dx)`. -/
theorem even_ddtEntry_of_ne_zero {m n : ℕ} (S : SBox m n) {dx : BitString m} (hdx : dx ≠ 0)
    (dy : BitString n) :
    Even (ddtEntry S dx dy) := by
  rw [ddtEntry_eq]
  obtain ⟨i, hi⟩ : ∃ i : Fin m, dx i = true := by
    by_contra h
    push Not at h
    apply hdx
    funext i
    exact Bool.eq_false_iff.mpr (h i)
  have hsplit :
      #{x : BitString m | S x + S (x + dx) = dy} =
      #{x : BitString m | S x + S (x + dx) = dy ∧ x i = false} +
      #{x : BitString m | S x + S (x + dx) = dy ∧ x i = true} := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]
      cases x i <;> simp
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2; rw [h1.2] at h2; exact Bool.false_ne_true h2.2
  have hbij :
      #{x : BitString m | S x + S (x + dx) = dy ∧ x i = false} =
      #{x : BitString m | S x + S (x + dx) = dy ∧ x i = true} := by
    refine Finset.card_bij (fun x _ ↦ x + dx) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [add_assoc, BitString.add_self, add_zero, add_comm]
        exact hx.1
      · simp [Pi.add_apply, Bool.add_eq_xor, hx.2, hi]
    · intro x₁ _ x₂ _ h
      have := congrArg (· + dx) h
      simpa [add_assoc, BitString.add_self] using this
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨y + dx, ?_, by rw [add_assoc, BitString.add_self, add_zero]⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [add_assoc, BitString.add_self, add_zero, add_comm]
        exact hy.1
      · simp [Pi.add_apply, Bool.add_eq_xor, hy.2, hi]
  rw [hsplit, hbij]
  exact ⟨_, rfl⟩

/-- Differential uniformity is always even (`m ≥ 1`). -/
theorem even_differentialUniformity {m n : ℕ} (hm : 1 ≤ m) (S : SBox m n) :
    Even (differentialUniformity hm S) := by
  obtain ⟨dx, dy, hdx, heq⟩ := exists_ddtEntry_eq_differentialUniformity hm S
  rw [← heq]
  exact even_ddtEntry_of_ne_zero S hdx dy

/-- Every bijective `n × n` S-box (`n ≥ 1`) has differential uniformity at least `2`
(APN lower bound). -/
theorem two_le_differentialUniformity_of_bijective {n : ℕ} (hn : 1 ≤ n) {S : SBox n n}
    (hS : Function.Bijective S) :
    2 ≤ differentialUniformity hn S := by
  let dx : BitString n := Pi.single ⟨0, hn⟩ true
  have hdx : dx ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp [dx] at h0
  have hsum := sum_ddtEntry_eq_two_pow S dx
  have hzero := ddtEntry_zero_right_of_bijective hS hdx
  have hpos_sum : ∑ dy ∈ univ.erase (0 : BitString n), ddtEntry S dx dy = 2 ^ n := by
    have h := Finset.add_sum_erase univ (fun dy : BitString n ↦ ddtEntry S dx dy) (mem_univ 0)
    rw [hzero, zero_add] at h
    exact h.trans hsum
  have hle : 2 ^ n ≤ (2 ^ n - 1) * differentialUniformity hn S := by
    calc 2 ^ n = ∑ dy ∈ univ.erase (0 : BitString n), ddtEntry S dx dy := hpos_sum.symm
      _ ≤ ∑ _dy ∈ univ.erase (0 : BitString n), differentialUniformity hn S :=
          sum_le_sum fun dy _ ↦ ddtEntry_le_differentialUniformity hn S hdx dy
      _ = (2 ^ n - 1) * differentialUniformity hn S := by
          rw [sum_const, card_erase_of_mem (mem_univ 0), card_univ, BitString.card, smul_eq_mul]
  have h2pow : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  have hne0 : differentialUniformity hn S ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hle; omega
  obtain ⟨k, hk⟩ := even_differentialUniformity hn S
  omega

/-- **Inverse invariance of DDT**: the DDT of `e⁻¹` is the transpose of the DDT of `e`. -/
theorem ddtEntry_symm_eq {n : ℕ} (e : Equiv.Perm (BitString n)) (dx dy : BitString n) :
    ddtEntry e.symm dy dx = ddtEntry e dx dy := by
  rw [ddtEntry_eq, ddtEntry_eq]
  refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have h1 : e.symm (y + dy) = e.symm y + dx := by
      have := congrArg (e.symm y + ·) hy
      simpa [add_assoc, BitString.add_self] using this
    rw [← h1, e.apply_symm_apply, e.apply_symm_apply, ← add_assoc, BitString.add_self, zero_add]
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    simp only [mem_filter, mem_univ, true_and]
    have h1 : e (x + dx) = e x + dy := by
      have := congrArg (e x + ·) hx
      simpa [add_assoc, BitString.add_self] using this
    rw [← h1, e.symm_apply_apply, e.symm_apply_apply, ← add_assoc, BitString.add_self, zero_add]

/-- A bijective S-box and its inverse share the exact same differential uniformity. -/
theorem differentialUniformity_symm {n : ℕ} (hn : 1 ≤ n) (e : Equiv.Perm (BitString n)) :
    differentialUniformity hn e.symm = differentialUniformity hn e := by
  apply le_antisymm
  · rw [differentialUniformity_le_iff]
    intro dy hdy dx
    rw [ddtEntry_symm_eq]
    by_cases hdx : dx = 0
    · subst hdx
      rw [ddtEntry_zero_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hdy)]
      exact Nat.zero_le _
    · exact ddtEntry_le_differentialUniformity hn e hdx dy
  · rw [differentialUniformity_le_iff]
    intro dx hdx dy
    rw [← ddtEntry_symm_eq]
    by_cases hdy : dy = 0
    · subst hdy
      rw [ddtEntry_zero_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hdx)]
      exact Nat.zero_le _
    · exact ddtEntry_le_differentialUniformity hn e.symm hdy dx

/-! ### 6. Algebraic Normal Form (ANF) and Algebraic Degree (Introduction) -/

/-- **ANF reconstruction identity** over `ZMod 2`, directly via
`Cslib.BitString.eq_sum_subsetMobius_smul_monomial`. -/
theorem anf_reconstruction {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    bitVal (ZMod 2) (f x) = ∑ T : Finset (Fin n), anfCoeff f T * monomial (ZMod 2) T x := by
  have h := congrFun (eq_sum_subsetMobius_smul_monomial (R := ZMod 2)
    fun y : BitString n ↦ bitVal (ZMod 2) (f y)) x
  simpa [anfCoeff_eq, Finset.sum_apply, smul_eq_mul] using h

/-- The top-degree ANF coefficient `anfCoeff f univ` is the parity sum of all truth-table values
in `ZMod 2`. -/
theorem anfCoeff_univ_eq_sum {n : ℕ} (f : BooleanFunction n) :
    anfCoeff f univ = ∑ x : BitString n, bitVal (ZMod 2) (f x) := by
  rw [anfCoeff_eq, subsetMobius]
  have hneg : ∀ (k : ℕ) (z : ZMod 2), (-1 : ℤ) ^ k • z = z := fun k z ↦ by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have h1 : (-1 : ZMod 2) = 1 := by decide
    rw [h1, one_pow, one_mul]
  have hpow : (univ : Finset (Fin n)).powerset = univ := by
    ext S; simp
  rw [hpow]
  simp_rw [hneg]
  refine Fintype.sum_equiv (maskSupportEquiv n).symm _ _ fun S ↦ ?_
  rfl

/-- Every balanced Boolean function on `n ≥ 2` bits has algebraic degree at most `n - 1`. -/
theorem algebraicDegree_le_sub_one_of_balanced {n : ℕ} (hn : 2 ≤ n) {f : BooleanFunction n}
    (hbal : walshSum f 0 = 0) :
    algebraicDegree f ≤ n - 1 := by
  have htop : anfCoeff f univ = 0 := by
    rw [anfCoeff_univ_eq_sum]
    have hsum : ∑ x : BitString n, bitVal (ZMod 2) (f x) =
        (#{x : BitString n | f x = true} : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      cases f x <;> simp
    rw [hsum, (walshSum_zero_eq_zero_iff_balanced (by omega) f).mp hbal]
    have h2 : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨k, hk⟩
    rw [hk, Nat.cast_mul, Nat.cast_ofNat]
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul]
  refine algebraicDegree_le_of_forall fun T hT ↦ ?_
  have hne : T ≠ univ := fun h ↦ hT (h ▸ htop)
  have hlt : #T < n := by
    have hss : T ⊂ univ := ssubset_univ_iff.mpr hne
    simpa using Finset.card_lt_card hss
  omega

/-- Every coordinate function of a bijective `n × n` S-box (`n ≥ 2`) has algebraic degree
at most `n - 1` (at most `7` for an `8 × 8` S-box). -/
theorem coord_algebraicDegree_le_sub_one_of_bijective {n : ℕ} (hn : 2 ≤ n) {S : SBox n n}
    (hS : Function.Bijective S) (j : Fin n) :
    algebraicDegree (sboxCoord S j) ≤ n - 1 := by
  rw [← sboxComponent_single]
  refine algebraicDegree_le_sub_one_of_balanced hn (walshSum_component_zero_of_bijective hS ?_)
  intro h
  have hj := congrFun h j
  simp at hj

end Papers.arxiv_2311_16107
