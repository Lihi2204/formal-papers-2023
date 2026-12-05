module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Sundar Aditya, Bruno Clerckx,
   "Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power
   Transfer", arXiv:2311.00104 (v1), https://arxiv.org/abs/2311.00104. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2311_00104.SignalModel

import Mathlib.Tactic.FinCases

/-!
# Data- and CP-Duration Channel Vectors, Matrices, and Block-Trace Identities

This module formalizes the realification helpers (`cRealPart`, `cImagPart`, and
`posSemidef_vecMulVec_self`), data-duration and cyclic-prefix (CP) channel vectors and
quadratic-form matrices, their half-sample tilde counterparts, the block-trace identities of
Appendix B, and counterexamples documenting source indexing and DFT typos from
`RadComPow_double_column.tex` (§II-B and Appendix B).
-/

public section
noncomputable section

namespace Papers.arxiv_2311_00104

open Matrix Finset

/-! ### 1. Universal Realification and PSD Helpers -/

section Realification
variable {K : ℕ} (c : Fin K → ℂ)

/-- Stacked realification vector `[Re(c)ᵀ, -Im(c)ᵀ]ᵀ` extracting `Re(∑ k, c k * x k)`. -/
def cRealPart : Fin 2 × Fin K → ℝ := fun i ↦ if i.1 = 0 then (c i.2).re else -(c i.2).im
theorem cRealPart_def :
    cRealPart c = fun i ↦ if i.1 = 0 then (c i.2).re else -(c i.2).im := by rfl
@[simp] theorem cRealPart_apply (i : Fin 2 × Fin K) :
    cRealPart c i = if i.1 = 0 then (c i.2).re else -(c i.2).im := by rfl
theorem cRealPart_zero (k : Fin K) : cRealPart c (0, k) = (c k).re := by simp
theorem cRealPart_one (k : Fin K) : cRealPart c (1, k) = -(c k).im := by simp

/-- Stacked realification vector `[Im(c)ᵀ, Re(c)ᵀ]ᵀ` extracting `Im(∑ k, c k * x k)`. -/
def cImagPart : Fin 2 × Fin K → ℝ := fun i ↦ if i.1 = 0 then (c i.2).im else (c i.2).re
theorem cImagPart_def :
    cImagPart c = fun i ↦ if i.1 = 0 then (c i.2).im else (c i.2).re := by rfl
@[simp] theorem cImagPart_apply (i : Fin 2 × Fin K) :
    cImagPart c i = if i.1 = 0 then (c i.2).im else (c i.2).re := by rfl
theorem cImagPart_zero (k : Fin K) : cImagPart c (0, k) = (c k).im := by simp
theorem cImagPart_one (k : Fin K) : cImagPart c (1, k) = (c k).re := by simp

/-- Dot product of `cRealPart c` with `complexToRealVec x` equals `Re(∑ k, c k * x k)`. -/
theorem cRealPart_dotProduct_complexToRealVec (x : Fin K → ℂ) :
    cRealPart c ⬝ᵥ complexToRealVec x = (∑ k : Fin K, c k * x k).re := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.re_sum,
    cRealPart_zero, cRealPart_one, complexToRealVec_zero, complexToRealVec_one,
    Complex.mul_re, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dot product of `cImagPart c` with `complexToRealVec x` equals `Im(∑ k, c k * x k)`. -/
theorem cImagPart_dotProduct_complexToRealVec (x : Fin K → ℂ) :
    cImagPart c ⬝ᵥ complexToRealVec x = (∑ k : Fin K, c k * x k).im := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.im_sum,
    cImagPart_zero, cImagPart_one, complexToRealVec_zero, complexToRealVec_one,
    Complex.mul_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Complex inner sum expressed via realified dot products `cRealPart` and `cImagPart`. -/
theorem sum_mul_eq_cRealPart_add_I_cImagPart (x : Fin K → ℂ) :
    ∑ k : Fin K, c k * x k = ((cRealPart c ⬝ᵥ complexToRealVec x : ℝ) : ℂ) +
        Complex.I * ((cImagPart c ⬝ᵥ complexToRealVec x : ℝ) : ℂ) := by
  rw [cRealPart_dotProduct_complexToRealVec, cImagPart_dotProduct_complexToRealVec,
    mul_comm Complex.I]
  exact (Complex.re_add_im _).symm

end Realification

/-- Bilinear evaluation of an outer-product matrix `vecMulVec u w`. -/
theorem dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (u w x y : ι → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u w *ᵥ y) = (u ⬝ᵥ x) * (w ⬝ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Squared modulus of `∑ k, c k * x k` as a real quadratic form on `complexToRealVec x`. -/
theorem normSq_sum_mul_eq_quadratic {K : ℕ} (c x : Fin K → ℂ) :
    ‖∑ k : Fin K, c k * x k‖ ^ 2 = complexToRealVec x ⬝ᵥ
      ((Matrix.vecMulVec (cRealPart c) (cRealPart c) +
        Matrix.vecMulVec (cImagPart c) (cImagPart c)) *ᵥ complexToRealVec x) := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← cRealPart_dotProduct_complexToRealVec,
    ← cImagPart_dotProduct_complexToRealVec, Matrix.add_mulVec, dotProduct_add,
    dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec]

/-- Any rank-one outer product `vecMulVec v v` over `ℝ` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by simpa using Matrix.posSemidef_vecMulVec_self_star v

/-- Sum of two rank-one outer products `vecMulVec u u + vecMulVec v v` is PSD. -/
theorem posSemidef_vecMulVec_add_vecMulVec {ι : Type*} [Finite ι] (u v : ι → ℝ) :
    (Matrix.vecMulVec u u + Matrix.vecMulVec v v).PosSemidef :=
  (posSemidef_vecMulVec_self u).add (posSemidef_vecMulVec_self v)

/-- Any rank-one outer product `vecMulVec v v` over `ℝ` is symmetric. -/
theorem isSymm_vecMulVec_self {ι : Type*} (v : ι → ℝ) : (Matrix.vecMulVec v v).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Sum of two rank-one outer products `vecMulVec u u + vecMulVec v v` is symmetric. -/
theorem isSymm_vecMulVec_add_vecMulVec {ι : Type*} (u v : ι → ℝ) :
    (Matrix.vecMulVec u u + Matrix.vecMulVec v v).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-! ### 2. Data-Duration Channel Vectors and Matrices -/

private lemma sum_filter_of_zero {K : ℕ} (p : Fin K → Prop) [DecidablePred p]
    (f : Fin K → ℂ) (hf : ∀ k, ¬ p k → f k = 0) :
    ∑ k : Fin K, f k = ∑ k ∈ Finset.univ.filter p, f k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun k hk ↦ hf k (Finset.mem_filter.mp hk).2)

/-- Zero-padding of the `L`-tap channel vector `a : Fin L → ℂ` to length `K`. -/
def channelPad (K : ℕ) {L : ℕ} (a : Fin L → ℂ) : Fin K → ℂ :=
  fun l ↦ if h : (l : ℕ) < L then a ⟨l, h⟩ else 0
theorem channelPad_def (K : ℕ) {L : ℕ} (a : Fin L → ℂ) :
    channelPad K a = fun l : Fin K ↦ if h : (l : ℕ) < L then a ⟨l, h⟩ else 0 := by rfl
@[simp] theorem channelPad_apply (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (l : Fin K) :
    channelPad K a l = if h : (l : ℕ) < L then a ⟨l, h⟩ else 0 := by rfl

/-- Frequency-domain channel response `h_P = DFT(channelPad K a)` (sharp repair of `eq_y_[n,m]`). -/
def hFreq (K : ℕ) {L : ℕ} (a : Fin L → ℂ) : Fin K → ℂ := dftVec (channelPad K a)
theorem hFreq_def (K : ℕ) {L : ℕ} (a : Fin L → ℂ) : hFreq K a = dftVec (channelPad K a) := by rfl
@[simp] theorem hFreq_apply (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (k : Fin K) :
    hFreq K a k = dftVec (channelPad K a) k := by rfl

/-- Explicit exponential sum for `hFreq K a k` when `L ≤ K`. -/
theorem hFreq_eq_sum {K L : ℕ} (hLK : L ≤ K) (a : Fin L → ℂ) (k : Fin K) :
    hFreq K a k = ∑ l : Fin L,
      a l * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) := by
  rw [hFreq_def, dftVec_apply, sum_filter_of_zero (fun l : Fin K ↦ (l : ℕ) < L) _ fun l hl ↦ by
      simp [channelPad_apply, hl]]
  refine Finset.sum_bij (fun l hl ↦ ⟨(l : ℕ), (Finset.mem_filter.mp hl).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun l _ ↦ ⟨⟨(l : ℕ), Nat.lt_of_lt_of_le l.isLt hLK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, Fin.ext rfl⟩) fun l hl ↦ ?_
  simp only [channelPad_apply, (Finset.mem_filter.mp hl).2, ↓reduceDIte,
    Matrix.unnormalizedDftMatrix_conjTranspose_apply]; ring

/-- Effective `L`-tap half-sample channel vector `[aTilde a 0, ..., aTilde a (L - 1)]`. -/
def aTildeVec {L : ℕ} (a : Fin L → ℂ) : Fin L → ℂ := fun j ↦ aTilde a j
theorem aTildeVec_def {L : ℕ} (a : Fin L → ℂ) : aTildeVec a = fun j : Fin L ↦ aTilde a j := by rfl
@[simp] theorem aTildeVec_apply {L : ℕ} (a : Fin L → ℂ) (j : Fin L) :
    aTildeVec a j = aTilde a j := by rfl

section DataChannel
variable (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (r : ℕ)

/-- Real part vector `a^R_r` for data-duration index `r`. -/
def aDataR : Fin 2 × Fin K → ℝ := cRealPart (fun k ↦ fRow K (r : ℤ) k * hFreq K a k)
theorem aDataR_def : aDataR K a r = cRealPart (fun k ↦ fRow K (r : ℤ) k * hFreq K a k) := by rfl
@[simp] theorem aDataR_apply (i : Fin 2 × Fin K) :
    aDataR K a r i = cRealPart (fun k ↦ fRow K (r : ℤ) k * hFreq K a k) i := by rfl
/-- Imaginary part vector `a^I_r` for data-duration index `r`. -/
def aDataI : Fin 2 × Fin K → ℝ := cImagPart (fun k ↦ fRow K (r : ℤ) k * hFreq K a k)
theorem aDataI_def : aDataI K a r = cImagPart (fun k ↦ fRow K (r : ℤ) k * hFreq K a k) := by rfl
@[simp] theorem aDataI_apply (i : Fin 2 × Fin K) :
    aDataI K a r i = cImagPart (fun k ↦ fRow K (r : ℤ) k * hFreq K a k) i := by rfl
/-- Data-duration quadratic-form matrix `A_r = a^R_r (a^R_r)ᵀ + a^I_r (a^I_r)ᵀ`. -/
def AData : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.vecMulVec (aDataR K a r) (aDataR K a r) + Matrix.vecMulVec (aDataI K a r) (aDataI K a r)
theorem AData_def : AData K a r = Matrix.vecMulVec (aDataR K a r) (aDataR K a r) +
    Matrix.vecMulVec (aDataI K a r) (aDataI K a r) := by rfl
theorem AData_isSymm : (AData K a r).IsSymm := isSymm_vecMulVec_add_vecMulVec _ _
theorem AData_posSemidef : (AData K a r).PosSemidef := posSemidef_vecMulVec_add_vecMulVec _ _
/-- Half-sample realified channel vector `aTilde^R_r`. -/
def aDataRTilde : Fin 2 × Fin K → ℝ := aDataR K (aTildeVec a) r
theorem aDataRTilde_def : aDataRTilde K a r = aDataR K (aTildeVec a) r := by rfl
/-- Half-sample realified channel vector `aTilde^I_r`. -/
def aDataITilde : Fin 2 × Fin K → ℝ := aDataI K (aTildeVec a) r
theorem aDataITilde_def : aDataITilde K a r = aDataI K (aTildeVec a) r := by rfl
/-- Half-sample data-duration matrix `ADataTilde K a r`. -/
def ADataTilde : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := AData K (aTildeVec a) r
theorem ADataTilde_def : ADataTilde K a r = AData K (aTildeVec a) r := by rfl
theorem ADataTilde_isSymm : (ADataTilde K a r).IsSymm := AData_isSymm K (aTildeVec a) r
theorem ADataTilde_posSemidef : (ADataTilde K a r).PosSemidef := AData_posSemidef K _ r

end DataChannel

theorem aDataR_add_nat {K L : ℕ} (hK : 0 < K) (a : Fin L → ℂ) (r : ℕ) :
    aDataR K a (r + K) = aDataR K a r := by simp only [aDataR_def, Nat.cast_add, fRow_add_nat hK]
theorem aDataI_add_nat {K L : ℕ} (hK : 0 < K) (a : Fin L → ℂ) (r : ℕ) :
    aDataI K a (r + K) = aDataI K a r := by simp only [aDataI_def, Nat.cast_add, fRow_add_nat hK]
theorem AData_add_nat {K L : ℕ} (hK : 0 < K) (a : Fin L → ℂ) (r : ℕ) :
    AData K a (r + K) = AData K a r := by
  simp only [AData_def, aDataR_add_nat hK, aDataI_add_nat hK]
theorem ADataTilde_add_nat {K L : ℕ} (hK : 0 < K) (a : Fin L → ℂ) (r : ℕ) :
    ADataTilde K a (r + K) = ADataTilde K a r := AData_add_nat hK (aTildeVec a) r

private lemma periodic_mod {α : Type*} {K : ℕ} (g : ℕ → α)
    (hg : ∀ r, g (r + K) = g r) (r : ℕ) : g (r % K) = g r := by
  have hmul : ∀ q s, g (s + K * q) = g s := fun q ↦
    Nat.rec (fun _ ↦ rfl) (fun _ ih s ↦ by rw [Nat.mul_succ, ← add_assoc, hg, ih]) q
  calc g (r % K) = g (r % K + K * (r / K)) := (hmul (r / K) (r % K)).symm
    _ = g r := by rw [Nat.mod_add_div]

private lemma sum_Ico_periodic {α : Type*} [AddCommMonoid α] {K : ℕ} (hK : 0 < K)
    (K_G : ℕ) (g : ℕ → α) (hg : ∀ r, g (r + K) = g r) :
    ∑ n ∈ Finset.Ico K_G (K + K_G), g n = ∑ r : Fin K, g r := by
  have : NeZero K := ⟨hK.ne'⟩
  rw [Finset.sum_Ico_eq_sum_range, show K + K_G - K_G = K by omega, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (Equiv.addLeft ⟨K_G % K, Nat.mod_lt K_G hK⟩) _ _ fun j ↦ ?_
  dsimp only [Equiv.coe_addLeft]
  rw [← periodic_mod g hg (K_G + (j : ℕ)), ← periodic_mod g hg ((⟨K_G % K, _⟩ + j : Fin K) : ℕ)]
  congr 1; simp [Fin.val_add, Nat.mod_mod_of_dvd]

/-- Summing any function of `AData K a (n - K_G)` over the data window `Ico K_G (K + K_G)` equals
both `∑ r : Fin K, f (AData K a r)` and `∑ n ∈ Ico K_G (K + K_G), f (AData K a n)`. -/
theorem sum_Ico_AData_shift {K L : ℕ} {α : Type*} [AddCommMonoid α] (hK : 0 < K) (K_G : ℕ)
    (a : Fin L → ℂ) (f : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ → α) :
    (∑ n ∈ Finset.Ico K_G (K + K_G), f (AData K a (n - K_G)) = ∑ r : Fin K, f (AData K a r)) ∧
      (∑ n ∈ Finset.Ico K_G (K + K_G), f (AData K a n) = ∑ r : Fin K, f (AData K a r)) := by
  refine ⟨?_, sum_Ico_periodic hK K_G (fun n ↦ f (AData K a n)) fun r ↦ by rw [AData_add_nat hK]⟩
  rw [Finset.sum_Ico_eq_sum_range, show K + K_G - K_G = K by omega, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Direct shift equivalence between `AData K a (n - K_G)` and `AData K a n` over the data sum. -/
theorem sum_Ico_AData_sub_eq_sum_Ico {K L : ℕ} {α : Type*} [AddCommMonoid α] (hK : 0 < K)
    (K_G : ℕ) (a : Fin L → ℂ) (f : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ → α) :
    ∑ n ∈ Finset.Ico K_G (K + K_G), f (AData K a (n - K_G)) =
      ∑ n ∈ Finset.Ico K_G (K + K_G), f (AData K a n) :=
  (sum_Ico_AData_shift hK K_G a f).1.trans (sum_Ico_AData_shift hK K_G a f).2.symm

theorem sum_Ico_ADataTilde_shift {K L : ℕ} {α : Type*} [AddCommMonoid α] (hK : 0 < K) (K_G : ℕ)
    (a : Fin L → ℂ) (f : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ → α) :
    (∑ n ∈ Finset.Ico K_G (K + K_G), f (ADataTilde K a (n - K_G)) =
      ∑ r : Fin K, f (ADataTilde K a r)) ∧
    (∑ n ∈ Finset.Ico K_G (K + K_G), f (ADataTilde K a n) = ∑ r : Fin K, f (ADataTilde K a r)) :=
  sum_Ico_AData_shift hK K_G (aTildeVec a) f

/-- Equivalence between the `(n - K_G)`-th IDFT entry of `hFreq K a * x` and realification. -/
theorem idftVec_hFreq_mul_eq_realification {K L r : ℕ} (hr : r < K)
    (a : Fin L → ℂ) (x : Fin K → ℂ) :
    idftVec (fun k ↦ hFreq K a k * x k) ⟨r, hr⟩ =
      ((aDataR K a r ⬝ᵥ complexToRealVec x : ℝ) : ℂ) +
        Complex.I * ((aDataI K a r ⬝ᵥ complexToRealVec x : ℝ) : ℂ) := by
  rw [idftVec_apply, aDataR_def, aDataI_def, ← sum_mul_eq_cRealPart_add_I_cImagPart]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← fRow_nat_eq_unnormalizedDftMatrix hr]; ring

private lemma sum_tap_mul_xCP_data_eq_idft {K K_G L n : ℕ}
    (hn_lo : K_G ≤ n) (hn_hi : n < K + K_G) (hKG : K_G ≤ K) (hL : L ≤ K_G)
    (c : Fin L → ℂ) (xSym : Fin K → ℂ) :
    ∑ l : Fin L, c l * xCP K K_G xSym (n - l) =
      idftVec (fun k ↦ hFreq K c k * xSym k) ⟨n - K_G, by omega⟩ := by
  have hterm : ∀ l : Fin L, c l * xCP K K_G xSym (n - l) = ∑ k : Fin K,
      (c l * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ)))) *
        (fRow K ((n - K_G : ℕ) : ℤ) k * xSym k) := fun l ↦ by
    have hl : (l : ℕ) < K_G := lt_of_lt_of_le l.isLt hL
    rw [xCP_def, show ((n - (l : ℕ) : ℕ) : ℤ) - (K_G : ℤ) =
        ((n - K_G : ℕ) : ℤ) - (l : ℤ) by omega, xTime_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : fRow K (((n - K_G : ℕ) : ℤ) - (l : ℤ)) k = Complex.exp
        (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) *
        fRow K ((n - K_G : ℕ) : ℤ) k := by
      rw [fRow_def, fRow_def, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hterm]; rw [Finset.sum_comm, idftVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← hFreq_eq_sum (hL.trans hKG) c k,
    fRow_nat_eq_unnormalizedDftMatrix (by omega)]; ring

/-- Sharp IDFT data-duration representation `y[n, m] = IDFT{H_P x_m}_{(n - K_G)} + w[n, m]`. -/
theorem eq_y_data_idft {K K_G M L m n : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} (wVal : ℂ)
    (hB : 0 < B) (hm1 : 1 ≤ m) (hm : m < M) (hn_lo : K_G ≤ n) (hn_hi : n < K + K_G)
    (hL : L ≤ K_G) (hKG : K_G ≤ K) (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    yBaseband K K_G M X a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) wVal =
      idftVec (fun k ↦ hFreq K a k * X ⟨m, hm⟩ k) ⟨n - K_G, by omega⟩ + wVal := by
  rw [eq_samples01 X a τ wVal hB hm1 hm hn_hi hL hτ,
    show (∑ l : Fin L, a l * if _h : (l : ℕ) ≤ n then xCP K K_G (X ⟨m, hm⟩) (n - l)
      else xCP K K_G (X ⟨m - 1, by omega⟩) (K + K_G + n - l)) =
      ∑ l : Fin L, a l * xCP K K_G (X ⟨m, hm⟩) (n - l) from Finset.sum_congr rfl fun l _ ↦ by
      simp [le_trans (lt_of_lt_of_le l.isLt hL).le hn_lo],
    sum_tap_mul_xCP_data_eq_idft hn_lo hn_hi hKG hL a (X ⟨m, hm⟩)]

/-- Realified data-duration representation of `y[n, m]` (`eq_y_[n,m]` with `n - K_G`). -/
theorem eq_y_data {K K_G M L m n : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} (wVal : ℂ)
    (hB : 0 < B) (hm1 : 1 ≤ m) (hm : m < M) (hn_lo : K_G ≤ n) (hn_hi : n < K + K_G)
    (hL : L ≤ K_G) (hKG : K_G ≤ K) (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    yBaseband K K_G M X a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) wVal =
      ((aDataR K a (n - K_G) ⬝ᵥ complexToRealVec (X ⟨m, hm⟩) : ℝ) : ℂ) +
        Complex.I * ((aDataI K a (n - K_G) ⬝ᵥ complexToRealVec (X ⟨m, hm⟩) : ℝ) : ℂ) + wVal := by
  rw [eq_y_data_idft X a τ wVal hB hm1 hm hn_lo hn_hi hL hKG hτ,
    idftVec_hFreq_mul_eq_realification (by omega) a (X ⟨m, hm⟩)]

/-- Realified data-duration representation of the truncated tilde signal `eq_y_[n,m]_tilde`. -/
theorem eq_y_data_tilde {K K_G M L m n : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (wVal : ℂ) (hm : m < M) (hn_lo : K_G ≤ n) (hn_hi : n < K + K_G)
    (hL : L ≤ K_G) (hKG : K_G ≤ K) :
    (∑ j : Fin L, aTilde a j * xCP K K_G (X ⟨m, hm⟩) (n - j)) + wVal =
      ((aDataRTilde K a (n - K_G) ⬝ᵥ complexToRealVec (X ⟨m, hm⟩) : ℝ) : ℂ) +
        Complex.I * ((aDataITilde K a (n - K_G) ⬝ᵥ complexToRealVec (X ⟨m, hm⟩) : ℝ) : ℂ) +
        wVal := by
  simp_rw [← aTildeVec_apply]
  rw [sum_tap_mul_xCP_data_eq_idft hn_lo hn_hi hKG hL (aTildeVec a) (X ⟨m, hm⟩),
    idftVec_hFreq_mul_eq_realification (by omega) (aTildeVec a) (X ⟨m, hm⟩),
    aDataRTilde_def, aDataITilde_def]

/-! ### 3. CP-Duration Channel Vectors, Matrices, and Block-Trace Identities -/

section CPChannel
variable (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (n : ℕ)

/-- CP-duration channel support vector `a_{CP1, n}` for the current OFDM symbol `m`. -/
def aCP1 : Fin K → ℂ := fun k ↦
  if h : K - K_G ≤ (k : ℕ) ∧ (k : ℕ) ≤ K - K_G + n ∧ K - K_G + n - (k : ℕ) < L then
    a ⟨K - K_G + n - (k : ℕ), h.2.2⟩ else 0
theorem aCP1_def : aCP1 K K_G a n = fun k : Fin K ↦
    if h : K - K_G ≤ (k : ℕ) ∧ (k : ℕ) ≤ K - K_G + n ∧ K - K_G + n - (k : ℕ) < L then
      a ⟨K - K_G + n - (k : ℕ), h.2.2⟩ else 0 := by rfl
@[simp] theorem aCP1_apply (k : Fin K) : aCP1 K K_G a n k =
    if h : K - K_G ≤ (k : ℕ) ∧ (k : ℕ) ≤ K - K_G + n ∧ K - K_G + n - (k : ℕ) < L then
      a ⟨K - K_G + n - (k : ℕ), h.2.2⟩ else 0 := by rfl

/-- CP-duration channel support vector `a_{CP2, n}` for the previous symbol `m - 1` (sharp). -/
def aCP2 : Fin K → ℂ := fun k ↦
  if h : K - K_G + n + 1 ≤ (k : ℕ) ∧ K + n - (k : ℕ) < L then a ⟨K + n - (k : ℕ), h.2⟩ else 0
theorem aCP2_def : aCP2 K K_G a n = fun k : Fin K ↦
    if h : K - K_G + n + 1 ≤ (k : ℕ) ∧ K + n - (k : ℕ) < L then
      a ⟨K + n - (k : ℕ), h.2⟩ else 0 := by rfl
@[simp] theorem aCP2_apply (k : Fin K) : aCP2 K K_G a n k =
    if h : K - K_G + n + 1 ≤ (k : ℕ) ∧ K + n - (k : ℕ) < L then
      a ⟨K + n - (k : ℕ), h.2⟩ else 0 := by rfl

/-- Complex CP-duration channel vector `b_{1,n} = IDFT(a_{CP1, n})` (sharp repair of `eq_com_b`). -/
def bCP1 : Fin K → ℂ := idftVec (aCP1 K K_G a n)
theorem bCP1_def : bCP1 K K_G a n = idftVec (aCP1 K K_G a n) := by rfl
@[simp] theorem bCP1_apply (r : Fin K) : bCP1 K K_G a n r = idftVec (aCP1 K K_G a n) r := by rfl
/-- Complex CP-duration channel vector `b_{2,n} = IDFT(a_{CP2, n})` (sharp repair of `eq_com_b`). -/
def bCP2 : Fin K → ℂ := idftVec (aCP2 K K_G a n)
theorem bCP2_def : bCP2 K K_G a n = idftVec (aCP2 K K_G a n) := by rfl
@[simp] theorem bCP2_apply (r : Fin K) : bCP2 K K_G a n r = idftVec (aCP2 K K_G a n) r := by rfl
/-- Realified CP-duration vector `b^R_{1,n}`. -/
def bCP1R : Fin 2 × Fin K → ℝ := cRealPart (bCP1 K K_G a n)
theorem bCP1R_def : bCP1R K K_G a n = cRealPart (bCP1 K K_G a n) := by rfl
@[simp] theorem bCP1R_apply (i) : bCP1R K K_G a n i = cRealPart (bCP1 K K_G a n) i := by rfl
/-- Realified CP-duration vector `b^I_{1,n}`. -/
def bCP1I : Fin 2 × Fin K → ℝ := cImagPart (bCP1 K K_G a n)
theorem bCP1I_def : bCP1I K K_G a n = cImagPart (bCP1 K K_G a n) := by rfl
@[simp] theorem bCP1I_apply (i) : bCP1I K K_G a n i = cImagPart (bCP1 K K_G a n) i := by rfl
/-- Realified CP-duration vector `b^R_{2,n}`. -/
def bCP2R : Fin 2 × Fin K → ℝ := cRealPart (bCP2 K K_G a n)
theorem bCP2R_def : bCP2R K K_G a n = cRealPart (bCP2 K K_G a n) := by rfl
@[simp] theorem bCP2R_apply (i) : bCP2R K K_G a n i = cRealPart (bCP2 K K_G a n) i := by rfl
/-- Realified CP-duration vector `b^I_{2,n}`. -/
def bCP2I : Fin 2 × Fin K → ℝ := cImagPart (bCP2 K K_G a n)
theorem bCP2I_def : bCP2I K K_G a n = cImagPart (bCP2 K K_G a n) := by rfl
@[simp] theorem bCP2I_apply (i) : bCP2I K K_G a n i = cImagPart (bCP2 K K_G a n) i := by rfl

/-- CP-duration diagonal block `B_{1,n} = b^R_{1,n} (b^R_{1,n})ᵀ + b^I_{1,n} (b^I_{1,n})ᵀ`. -/
def BCP1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.vecMulVec (bCP1R K K_G a n) (bCP1R K K_G a n) +
    Matrix.vecMulVec (bCP1I K K_G a n) (bCP1I K K_G a n)
theorem BCP1_def : BCP1 K K_G a n = Matrix.vecMulVec (bCP1R K K_G a n) (bCP1R K K_G a n) +
    Matrix.vecMulVec (bCP1I K K_G a n) (bCP1I K K_G a n) := by rfl
/-- CP-duration diagonal block `B_{2,n} = b^R_{2,n} (b^R_{2,n})ᵀ + b^I_{2,n} (b^I_{2,n})ᵀ`. -/
def BCP2 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.vecMulVec (bCP2R K K_G a n) (bCP2R K K_G a n) +
    Matrix.vecMulVec (bCP2I K K_G a n) (bCP2I K K_G a n)
theorem BCP2_def : BCP2 K K_G a n = Matrix.vecMulVec (bCP2R K K_G a n) (bCP2R K K_G a n) +
    Matrix.vecMulVec (bCP2I K K_G a n) (bCP2I K K_G a n) := by rfl
/-- Sum matrix `B_n = B_{1,n} + B_{2,n}`. -/
def BCP : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := BCP1 K K_G a n + BCP2 K K_G a n
theorem BCP_def : BCP K K_G a n = BCP1 K K_G a n + BCP2 K K_G a n := by rfl
/-- Cross-symbol matrix `D_n = b^R_{1,n} (b^R_{2,n})ᵀ + b^I_{1,n} (b^I_{2,n})ᵀ`. -/
def DCP : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.vecMulVec (bCP1R K K_G a n) (bCP2R K K_G a n) +
    Matrix.vecMulVec (bCP1I K K_G a n) (bCP2I K K_G a n)
theorem DCP_def : DCP K K_G a n = Matrix.vecMulVec (bCP1R K K_G a n) (bCP2R K K_G a n) +
    Matrix.vecMulVec (bCP1I K K_G a n) (bCP2I K K_G a n) := by rfl
/-- Combined CP mean matrix `E_n = B_{1,n} + D_n + B_{2,n}ᵀ + D_nᵀ`. -/
def ECP : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  BCP1 K K_G a n + DCP K K_G a n + (BCP2 K K_G a n)ᵀ + (DCP K K_G a n)ᵀ
theorem ECP_def : ECP K K_G a n =
    BCP1 K K_G a n + DCP K K_G a n + (BCP2 K K_G a n)ᵀ + (DCP K K_G a n)ᵀ := by rfl
/-- Joint `4K × 4K` CP block matrix `B'_n = [B_{1,n}, D_n; D_nᵀ, B_{2,n}]`. -/
def BPrime : Matrix ((Fin 2 × Fin K) ⊕ (Fin 2 × Fin K)) ((Fin 2 × Fin K) ⊕ (Fin 2 × Fin K)) ℝ :=
  Matrix.fromBlocks (BCP1 K K_G a n) (DCP K K_G a n) (DCP K K_G a n)ᵀ (BCP2 K K_G a n)
theorem BPrime_def : BPrime K K_G a n = Matrix.fromBlocks (BCP1 K K_G a n) (DCP K K_G a n)
    (DCP K K_G a n)ᵀ (BCP2 K K_G a n) := by rfl

/-- Half-sample tilde CP-duration vector `bTilde_{1,n}`. -/
def bCP1Tilde : Fin K → ℂ := bCP1 K K_G (aTildeVec a) n
theorem bCP1Tilde_def : bCP1Tilde K K_G a n = bCP1 K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde CP-duration vector `bTilde_{2,n}`. -/
def bCP2Tilde : Fin K → ℂ := bCP2 K K_G (aTildeVec a) n
theorem bCP2Tilde_def : bCP2Tilde K K_G a n = bCP2 K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde realified CP vector `bTilde^R_{1,n}`. -/
def bCP1RTilde : Fin 2 × Fin K → ℝ := bCP1R K K_G (aTildeVec a) n
theorem bCP1RTilde_def : bCP1RTilde K K_G a n = bCP1R K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde realified CP vector `bTilde^I_{1,n}`. -/
def bCP1ITilde : Fin 2 × Fin K → ℝ := bCP1I K K_G (aTildeVec a) n
theorem bCP1ITilde_def : bCP1ITilde K K_G a n = bCP1I K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde realified CP vector `bTilde^R_{2,n}`. -/
def bCP2RTilde : Fin 2 × Fin K → ℝ := bCP2R K K_G (aTildeVec a) n
theorem bCP2RTilde_def : bCP2RTilde K K_G a n = bCP2R K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde realified CP vector `bTilde^I_{2,n}`. -/
def bCP2ITilde : Fin 2 × Fin K → ℝ := bCP2I K K_G (aTildeVec a) n
theorem bCP2ITilde_def : bCP2ITilde K K_G a n = bCP2I K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde matrix `BTilde_{1,n}`. -/
def BCP1Tilde : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := BCP1 K K_G (aTildeVec a) n
theorem BCP1Tilde_def : BCP1Tilde K K_G a n = BCP1 K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde matrix `BTilde_{2,n}`. -/
def BCP2Tilde : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := BCP2 K K_G (aTildeVec a) n
theorem BCP2Tilde_def : BCP2Tilde K K_G a n = BCP2 K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde matrix `BTilde_n`. -/
def BCPTilde : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := BCP K K_G (aTildeVec a) n
theorem BCPTilde_def : BCPTilde K K_G a n = BCP K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde cross-symbol matrix `DTilde_n`. -/
def DCPTilde : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := DCP K K_G (aTildeVec a) n
theorem DCPTilde_def : DCPTilde K K_G a n = DCP K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde combined CP mean matrix `ETilde_n`. -/
def ECPTilde : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := ECP K K_G (aTildeVec a) n
theorem ECPTilde_def : ECPTilde K K_G a n = ECP K K_G (aTildeVec a) n := by rfl
/-- Half-sample tilde `4K × 4K` CP block matrix `B'Tilde_n`. -/
def BPrimeTilde :
    Matrix ((Fin 2 × Fin K) ⊕ (Fin 2 × Fin K)) ((Fin 2 × Fin K) ⊕ (Fin 2 × Fin K)) ℝ :=
  BPrime K K_G (aTildeVec a) n
theorem BPrimeTilde_def : BPrimeTilde K K_G a n = BPrime K K_G (aTildeVec a) n := by rfl

theorem BCP1_isSymm : (BCP1 K K_G a n).IsSymm := isSymm_vecMulVec_add_vecMulVec _ _
theorem BCP1_posSemidef : (BCP1 K K_G a n).PosSemidef := posSemidef_vecMulVec_add_vecMulVec _ _
theorem BCP2_isSymm : (BCP2 K K_G a n).IsSymm := isSymm_vecMulVec_add_vecMulVec _ _
theorem BCP2_posSemidef : (BCP2 K K_G a n).PosSemidef := posSemidef_vecMulVec_add_vecMulVec _ _
theorem BCP_isSymm : (BCP K K_G a n).IsSymm := by
  simp [BCP_def, Matrix.IsSymm, (BCP1_isSymm K K_G a n).eq, (BCP2_isSymm K K_G a n).eq]
theorem BCP_posSemidef : (BCP K K_G a n).PosSemidef :=
  (BCP1_posSemidef K K_G a n).add (BCP2_posSemidef K K_G a n)

/-- Rank-two decomposition `B'_n = b^R_n (b^R_n)ᵀ + b^I_n (b^I_n)ᵀ` from Appendix B. -/
theorem BPrime_eq_vecMulVec : BPrime K K_G a n =
    Matrix.vecMulVec (Sum.elim (bCP1R K K_G a n) (bCP2R K K_G a n))
        (Sum.elim (bCP1R K K_G a n) (bCP2R K K_G a n)) +
      Matrix.vecMulVec (Sum.elim (bCP1I K K_G a n) (bCP2I K K_G a n))
        (Sum.elim (bCP1I K K_G a n) (bCP2I K K_G a n)) := by
  ext (i | i) (j | j)
  all_goals simp only [BPrime_def, BCP1_def, BCP2_def, DCP_def, Matrix.add_apply,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, Sum.elim_inl, Sum.elim_inr]
  ring

theorem BPrime_isSymm : (BPrime K K_G a n).IsSymm := by
  rw [BPrime_eq_vecMulVec]; exact isSymm_vecMulVec_add_vecMulVec _ _
theorem BPrime_posSemidef : (BPrime K K_G a n).PosSemidef := by
  rw [BPrime_eq_vecMulVec]; exact posSemidef_vecMulVec_add_vecMulVec _ _

/-- Appendix B rank-two factorization `E_n = (b^R_1 + b^R_2)(...)ᵀ + (b^I_1 + b^I_2)(...)ᵀ`. -/
theorem ECP_eq_vecMulVec : ECP K K_G a n =
    Matrix.vecMulVec (bCP1R K K_G a n + bCP2R K K_G a n) (bCP1R K K_G a n + bCP2R K K_G a n) +
      Matrix.vecMulVec (bCP1I K K_G a n + bCP2I K K_G a n) (bCP1I K K_G a n + bCP2I K K_G a n) := by
  ext i j; simp only [ECP_def, BCP1_def, BCP2_def, DCP_def, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.add_apply]; ring

theorem ECP_isSymm : (ECP K K_G a n).IsSymm := by
  rw [ECP_eq_vecMulVec]; exact isSymm_vecMulVec_add_vecMulVec _ _
theorem ECP_posSemidef : (ECP K K_G a n).PosSemidef := by
  rw [ECP_eq_vecMulVec]; exact posSemidef_vecMulVec_add_vecMulVec _ _

theorem BCP1Tilde_isSymm : (BCP1Tilde K K_G a n).IsSymm := BCP1_isSymm K K_G _ n
theorem BCP1Tilde_posSemidef : (BCP1Tilde K K_G a n).PosSemidef := BCP1_posSemidef K K_G _ n
theorem BCP2Tilde_isSymm : (BCP2Tilde K K_G a n).IsSymm := BCP2_isSymm K K_G _ n
theorem BCP2Tilde_posSemidef : (BCP2Tilde K K_G a n).PosSemidef := BCP2_posSemidef K K_G _ n
theorem BCPTilde_isSymm : (BCPTilde K K_G a n).IsSymm := BCP_isSymm K K_G _ n
theorem BCPTilde_posSemidef : (BCPTilde K K_G a n).PosSemidef := BCP_posSemidef K K_G _ n
theorem BPrimeTilde_eq_vecMulVec : BPrimeTilde K K_G a n =
    Matrix.vecMulVec (Sum.elim (bCP1RTilde K K_G a n) (bCP2RTilde K K_G a n))
        (Sum.elim (bCP1RTilde K K_G a n) (bCP2RTilde K K_G a n)) +
      Matrix.vecMulVec (Sum.elim (bCP1ITilde K K_G a n) (bCP2ITilde K K_G a n))
        (Sum.elim (bCP1ITilde K K_G a n) (bCP2ITilde K K_G a n)) :=
  BPrime_eq_vecMulVec K K_G (aTildeVec a) n
theorem BPrimeTilde_isSymm : (BPrimeTilde K K_G a n).IsSymm := BPrime_isSymm K K_G _ n
theorem BPrimeTilde_posSemidef : (BPrimeTilde K K_G a n).PosSemidef := BPrime_posSemidef _ _ _ _
theorem ECPTilde_eq_vecMulVec : ECPTilde K K_G a n =
    Matrix.vecMulVec (bCP1RTilde K K_G a n + bCP2RTilde K K_G a n)
        (bCP1RTilde K K_G a n + bCP2RTilde K K_G a n) +
      Matrix.vecMulVec (bCP1ITilde K K_G a n + bCP2ITilde K K_G a n)
        (bCP1ITilde K K_G a n + bCP2ITilde K K_G a n) :=
  ECP_eq_vecMulVec K K_G (aTildeVec a) n
theorem ECPTilde_isSymm : (ECPTilde K K_G a n).IsSymm := ECP_isSymm K K_G _ n
theorem ECPTilde_posSemidef : (ECPTilde K K_G a n).PosSemidef := ECP_posSemidef K K_G _ n

/-- Quadratic-form identity for the squared magnitude of the noise-free CP signal component. -/
theorem normSq_yCP_signal_eq_quadratic (xCurr xPrev : Fin 2 × Fin K → ℝ) :
    (bCP1R K K_G a n ⬝ᵥ xCurr + bCP2R K K_G a n ⬝ᵥ xPrev) ^ 2 +
      (bCP1I K K_G a n ⬝ᵥ xCurr + bCP2I K K_G a n ⬝ᵥ xPrev) ^ 2 =
      Sum.elim xCurr xPrev ⬝ᵥ (BPrime K K_G a n *ᵥ Sum.elim xCurr xPrev) := by
  rw [BPrime_eq_vecMulVec, add_mulVec, dotProduct_add, dotProduct_vecMulVec_mulVec,
    dotProduct_vecMulVec_mulVec]; simp [dotProduct, Fintype.sum_sum_type]; ring

end CPChannel

private lemma sum_mul_xTime_eq_idftVec {K : ℕ} (u xSym : Fin K → ℂ) :
    ∑ k : Fin K, u k * xTime xSym (k : ℤ) = ∑ r : Fin K, idftVec u r * xSym r := by
  have hterm (k : Fin K) : u k * xTime xSym (k : ℤ) =
      ∑ r : Fin K, (Matrix.unnormalizedDftMatrix K r k * u k) * xSym r := by
    rw [xTime_nat_eq_idftVec k.isLt, idftVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    (conv_lhs => rw [Fin.eta, ← unnormalizedDftMatrix_transpose K, transpose_apply]); ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_mul, idftVec_apply]

private lemma sum_filter_bij_xTime {K L : ℕ} (p : Fin L → Prop) [DecidablePred p]
    (q : Fin K → Prop) (u : Fin K → ℂ) (xSym : Fin K → ℂ)
    (hu : ∀ k, ¬ q k → u k = 0) (f : Fin L → ℂ)
    (φ : ∀ l, p l → Fin K) (ψ : ∀ k, q k → Fin L)
    (hφ : ∀ l hl, q (φ l hl)) (hψ : ∀ k hk, p (ψ k hk))
    (hleft : ∀ l hl, ψ (φ l hl) (hφ l hl) = l) (hright : ∀ k hk, φ (ψ k hk) (hψ k hk) = k)
    (heq : ∀ l hl, f l = u (φ l hl) * xTime xSym ((φ l hl : ℕ) : ℤ)) :
    ∑ l ∈ Finset.univ.filter p, f l = ∑ r : Fin K, idftVec u r * xSym r := by
  classical
  rw [← sum_mul_xTime_eq_idftVec, sum_filter_of_zero q _ fun k hk ↦ by rw [hu k hk, zero_mul]]
  exact Finset.sum_bij' (fun l hl ↦ φ l (Finset.mem_filter.mp hl).2)
    (fun k hk ↦ ψ k (Finset.mem_filter.mp hk).2)
    (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ l (Finset.mem_filter.mp hl).2⟩)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ k (Finset.mem_filter.mp hk).2⟩)
    (fun l hl ↦ hleft l (Finset.mem_filter.mp hl).2)
    (fun k hk ↦ hright k (Finset.mem_filter.mp hk).2) (fun l hl ↦ heq l (Finset.mem_filter.mp hl).2)

private lemma sum_tap_mul_xCP_CP_eq_idft {K K_G L n : ℕ}
    (hn : n < K_G) (hKG : K_G ≤ K) (hL : L ≤ K_G)
    (c : Fin L → ℂ) (xSymCurr xSymPrev : Fin K → ℂ) :
    ∑ l : Fin L, c l *
      (if _h : (l : ℕ) ≤ n then xCP K K_G xSymCurr (n - l)
      else xCP K K_G xSymPrev (K + K_G + n - l)) =
      (∑ r : Fin K, bCP1 K K_G c n r * xSymCurr r) +
        (∑ r : Fin K, bCP2 K K_G c n r * xSymPrev r) := by
  have hK : 0 < K := by omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin L ↦ (l : ℕ) ≤ n)]
  congr 1
  · rw [bCP1_def]; refine sum_filter_bij_xTime _
      (fun k : Fin K ↦ K - K_G ≤ (k : ℕ) ∧ (k : ℕ) ≤ K - K_G + n ∧ K - K_G + n - (k : ℕ) < L)
      _ _ (fun k hk ↦ by simp only [aCP1_apply, hk, ↓reduceDIte]) _
      (fun l _ ↦ ⟨K - K_G + n - (l : ℕ), by omega⟩) (fun k hk ↦ ⟨K - K_G + n - (k : ℕ), hk.2.2⟩)
      (fun l _ ↦ by have := l.isLt; dsimp only; omega) (fun k _ ↦ by dsimp only; omega)
      (fun l _ ↦ Fin.ext <| by dsimp only; omega) (fun k _ ↦ Fin.ext <| by dsimp only; omega)
      fun l hln ↦ ?_
    simp only [hln, ↓reduceDIte, aCP1_apply, show K - K_G ≤ K - K_G + n - (l : ℕ) ∧
      K - K_G + n - (l : ℕ) ≤ K - K_G + n ∧ K - K_G + n - (K - K_G + n - (l : ℕ)) < L by
      have := l.isLt; omega, xCP_def]
    rw [← xTime_add_nat hK]
    exact congrArg₂ (· * ·) (congrArg c (Fin.ext (by dsimp; omega))) (congrArg _ (by omega))
  · rw [bCP2_def]; refine sum_filter_bij_xTime _
      (fun k : Fin K ↦ K - K_G + n + 1 ≤ (k : ℕ) ∧ K + n - (k : ℕ) < L) _ _
      (fun k hk ↦ by simp only [aCP2_apply, hk, ↓reduceDIte]) _
      (fun l _ ↦ ⟨K + n - (l : ℕ), by have := l.isLt; omega⟩)
      (fun k hk ↦ ⟨K + n - (k : ℕ), hk.2⟩)
      (fun l _ ↦ by have := l.isLt; dsimp only; omega)
      (fun k _ ↦ by have := k.isLt; dsimp only; omega)
      (fun l _ ↦ Fin.ext <| by have := l.isLt; dsimp only; omega)
      (fun k _ ↦ Fin.ext <| by have := k.isLt; dsimp only; omega) fun l hnl ↦ ?_
    simp only [hnl, ↓reduceDIte, aCP2_apply, show K - K_G + n + 1 ≤ K + n - (l : ℕ) ∧
      K + n - (K + n - (l : ℕ)) < L by have := l.isLt; omega, xCP_def]
    exact congrArg₂ (· * ·) (congrArg c (Fin.ext (by dsimp; omega))) (congrArg _ (by omega))

/-- Complex CP-duration representation `y[n, m] = b_{1,n} · x_m + b_{2,n} · x_{m-1} + w[n, m]`. -/
theorem eq_y_CP_idft {K K_G M L m n : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} (wVal : ℂ)
    (hB : 0 < B) (hm1 : 1 ≤ m) (hm : m < M) (hn : n < K_G) (hKG : K_G ≤ K) (hL : L ≤ K_G)
    (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    yBaseband K K_G M X a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) wVal =
      (∑ r : Fin K, bCP1 K K_G a n r * X ⟨m, hm⟩ r) +
        (∑ r : Fin K, bCP2 K K_G a n r * X ⟨m - 1, by omega⟩ r) + wVal := by
  rw [eq_samples01 X a τ wVal hB hm1 hm (by omega) hL hτ,
    sum_tap_mul_xCP_CP_eq_idft hn hKG hL a (X ⟨m, hm⟩) (X ⟨m - 1, by omega⟩)]

/-- Realified CP-duration representation `eq_y_[n,m]_CP`. -/
theorem eq_y_CP {K K_G M L m n : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} (wVal : ℂ)
    (hB : 0 < B) (hm1 : 1 ≤ m) (hm : m < M) (hn : n < K_G) (hKG : K_G ≤ K) (hL : L ≤ K_G)
    (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    let xCurr := complexToRealVec (X ⟨m, hm⟩)
    let xPrev := complexToRealVec (X ⟨m - 1, by omega⟩)
    yBaseband K K_G M X a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) wVal =
      ((bCP1R K K_G a n ⬝ᵥ xCurr + bCP2R K K_G a n ⬝ᵥ xPrev : ℝ) : ℂ) +
        Complex.I * ((bCP1I K K_G a n ⬝ᵥ xCurr + bCP2I K K_G a n ⬝ᵥ xPrev : ℝ) : ℂ) + wVal := by
  intro xCurr xPrev; rw [eq_y_CP_idft X a τ wVal hB hm1 hm hn hKG hL hτ,
    sum_mul_eq_cRealPart_add_I_cImagPart (bCP1 K K_G a n) (X ⟨m, hm⟩),
    sum_mul_eq_cRealPart_add_I_cImagPart (bCP2 K K_G a n) (X ⟨m - 1, by omega⟩)]
  simp only [bCP1R_def, bCP1I_def, bCP2R_def, bCP2I_def, xCurr, xPrev]; push_cast; ring

/-- Realified CP-duration representation of the truncated tilde signal `eq_y_[n,m]_CP_tilde`. -/
theorem eq_y_CP_tilde {K K_G M L m n : ℕ} (X : Fin M → Fin K → ℂ)
    (a : Fin L → ℂ) (wVal : ℂ) (hm1 : 1 ≤ m) (hm : m < M) (hn : n < K_G)
    (hKG : K_G ≤ K) (hL : L ≤ K_G) :
    let xCurr := complexToRealVec (X ⟨m, hm⟩)
    let xPrev := complexToRealVec (X ⟨m - 1, by omega⟩)
    (∑ j : Fin L, aTilde a j *
      if _h : (j : ℕ) ≤ n then xCP K K_G (X ⟨m, hm⟩) (n - j)
      else xCP K K_G (X ⟨m - 1, by omega⟩) (K + K_G + n - j)) + wVal =
      ((bCP1RTilde K K_G a n ⬝ᵥ xCurr + bCP2RTilde K K_G a n ⬝ᵥ xPrev : ℝ) : ℂ) +
        Complex.I * ((bCP1ITilde K K_G a n ⬝ᵥ xCurr + bCP2ITilde K K_G a n ⬝ᵥ xPrev : ℝ) : ℂ) +
        wVal := by
  intro xCurr xPrev; simp_rw [← aTildeVec_apply]
  rw [sum_tap_mul_xCP_CP_eq_idft hn hKG hL (aTildeVec a) (X ⟨m, hm⟩) (X ⟨m - 1, by omega⟩),
    sum_mul_eq_cRealPart_add_I_cImagPart (bCP1 K K_G (aTildeVec a) n) (X ⟨m, hm⟩),
    sum_mul_eq_cRealPart_add_I_cImagPart (bCP2 K K_G (aTildeVec a) n) (X ⟨m - 1, by omega⟩)]
  simp only [bCP1RTilde_def, bCP1ITilde_def, bCP2RTilde_def, bCP2ITilde_def,
    bCP1R_def, bCP1I_def, bCP2R_def, bCP2I_def, xCurr, xPrev]; push_cast; ring

private lemma trace_fromBlocks {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [AddCommMonoid R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₁ ι₂ R) (C : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by simp [trace, Fintype.sum_sum_type]

private lemma trace_mul4_comm {ι : Type*} [Fintype ι] (A B C D : Matrix ι ι ℝ) :
    (A * B * C * D).trace = (C * D * A * B).trace := by
  rw [Matrix.mul_assoc (A * B) C D, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

section CPTraces
variable (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (n : ℕ)

/-- First-order CP block-trace identity `Tr(B'_n P̄) = Tr(B_n P) + 2 Tr(D_n U)`. -/
theorem trace_BPrime_mul_blockP {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hU : U.IsSymm) : (BPrime K K_G a n * Matrix.fromBlocks P U U P).trace =
      (BCP K K_G a n * P).trace + 2 * (DCP K K_G a n * U).trace := by
  rw [BPrime_def, fromBlocks_multiply, trace_fromBlocks, BCP_def, add_mul, trace_add,
    trace_add, trace_add, show ((DCP K K_G a n)ᵀ * U).trace = (DCP K K_G a n * U).trace by
      rw [← trace_transpose, transpose_mul, transpose_transpose, hU.eq, trace_mul_comm]]; ring

/-- Appendix B fourth-order block-trace expansion `eq_BPBP1_app` for `Tr(B'_n P̄ B'_n P̄)`. -/
theorem trace_BPrime_blockP (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (hU : U.IsSymm) :
    (BPrime K K_G a n * Matrix.fromBlocks P U U P *
        BPrime K K_G a n * Matrix.fromBlocks P U U P).trace =
      (BCP1 K K_G a n * P * BCP1 K K_G a n * P).trace +
        (BCP2 K K_G a n * P * BCP2 K K_G a n * P).trace +
        2 * (DCP K K_G a n * P * (DCP K K_G a n)ᵀ * P).trace +
        2 * (DCP K K_G a n * U * DCP K K_G a n * U).trace +
        2 * (BCP1 K K_G a n * U * BCP2 K K_G a n * U).trace +
        2 * (BCP1 K K_G a n * P * DCP K K_G a n * U).trace +
        2 * (BCP2 K K_G a n * P * (DCP K K_G a n)ᵀ * U).trace +
        2 * (BCP1 K K_G a n * U * (DCP K K_G a n)ᵀ * P).trace +
        2 * (BCP2 K K_G a n * U * DCP K K_G a n * P).trace := by
  set B₁ := BCP1 K K_G a n; set B₂ := BCP2 K K_G a n; set D := DCP K K_G a n
  rw [mul_assoc (BPrime K K_G a n * fromBlocks P U U P), BPrime_def,
    fromBlocks_multiply, fromBlocks_multiply, trace_fromBlocks]
  set M₁₁ := B₁ * P + D * U; set M₁₂ := B₁ * U + D * P
  set M₂₁ := Dᵀ * P + B₂ * U; set M₂₂ := Dᵀ * U + B₂ * P
  have hDU : (Dᵀ * U * Dᵀ * U).trace = (D * U * D * U).trace := by
    rw [← trace_transpose]; simp only [transpose_mul, transpose_transpose, hU.eq, mul_assoc]
    rw [trace_mul_comm]; simp only [mul_assoc]
  rw [trace_add, trace_add, show (M₁₁ * M₁₁).trace + (M₁₂ * M₂₁).trace +
      ((M₂₁ * M₁₂).trace + (M₂₂ * M₂₂).trace) = (M₁₁ * M₁₁).trace + 2 * (M₁₂ * M₂₁).trace +
      (M₂₂ * M₂₂).trace by rw [trace_mul_comm M₂₁ M₁₂]; ring]
  simp only [M₁₁, M₁₂, M₂₁, M₂₂, add_mul, mul_add, trace_add, ← mul_assoc]
  rw [trace_mul4_comm D U B₁ P, trace_mul4_comm D P B₂ U, hDU, trace_mul4_comm Dᵀ U B₂ P]; ring

/-- Appendix B fourth-order block-trace identity `Tr(B'_n Ū B'_n Ū) = Tr(E_n U E_nᵀ U)`. -/
theorem trace_BPrime_blockU (U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    (BPrime K K_G a n * Matrix.fromBlocks U U U U *
        BPrime K K_G a n * Matrix.fromBlocks U U U U).trace =
      (ECP K K_G a n * U * (ECP K K_G a n)ᵀ * U).trace := by
  set B₁ := BCP1 K K_G a n; set B₂ := BCP2 K K_G a n; set D := DCP K K_G a n
  have hE : B₁ + D + (Dᵀ + B₂) = ECP K K_G a n := by
    rw [ECP_def, ← (BCP2_isSymm K K_G a n).eq]; abel
  have h1 : BPrime K K_G a n * fromBlocks U U U U =
      fromBlocks ((B₁ + D) * U) ((B₁ + D) * U) ((Dᵀ + B₂) * U) ((Dᵀ + B₂) * U) := by
    rw [BPrime_def, fromBlocks_multiply]; simp only [← add_mul, B₁, B₂, D]
  have hrow (X : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
      X * U * ((B₁ + D) * U) + X * U * ((Dᵀ + B₂) * U) = X * U * ECP K K_G a n * U := by
    rw [← hE]; simp only [mul_add, add_mul, mul_assoc]
  rw [mul_assoc (BPrime K K_G a n * fromBlocks U U U U), h1, fromBlocks_multiply,
    trace_fromBlocks, hrow, hrow, ← trace_add, (ECP_isSymm K K_G a n).eq,
    ← add_mul, ← add_mul, ← add_mul, hE]

theorem trace_BPrimeTilde_mul_blockP {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hU : U.IsSymm) : (BPrimeTilde K K_G a n * Matrix.fromBlocks P U U P).trace =
      (BCPTilde K K_G a n * P).trace + 2 * (DCPTilde K K_G a n * U).trace :=
  trace_BPrime_mul_blockP K K_G (aTildeVec a) n hU

theorem trace_BPrimeTilde_blockP (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (hU : U.IsSymm) :
    (BPrimeTilde K K_G a n * Matrix.fromBlocks P U U P *
        BPrimeTilde K K_G a n * Matrix.fromBlocks P U U P).trace =
      (BCP1Tilde K K_G a n * P * BCP1Tilde K K_G a n * P).trace +
        (BCP2Tilde K K_G a n * P * BCP2Tilde K K_G a n * P).trace +
        2 * (DCPTilde K K_G a n * P * (DCPTilde K K_G a n)ᵀ * P).trace +
        2 * (DCPTilde K K_G a n * U * DCPTilde K K_G a n * U).trace +
        2 * (BCP1Tilde K K_G a n * U * BCP2Tilde K K_G a n * U).trace +
        2 * (BCP1Tilde K K_G a n * P * DCPTilde K K_G a n * U).trace +
        2 * (BCP2Tilde K K_G a n * P * (DCPTilde K K_G a n)ᵀ * U).trace +
        2 * (BCP1Tilde K K_G a n * U * (DCPTilde K K_G a n)ᵀ * P).trace +
        2 * (BCP2Tilde K K_G a n * U * DCPTilde K K_G a n * P).trace :=
  trace_BPrime_blockP K K_G (aTildeVec a) n P hU

theorem trace_BPrimeTilde_blockU (U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    (BPrimeTilde K K_G a n * Matrix.fromBlocks U U U U *
        BPrimeTilde K K_G a n * Matrix.fromBlocks U U U U).trace =
      (ECPTilde K K_G a n * U * (ECPTilde K K_G a n)ᵀ * U).trace :=
  trace_BPrime_blockU K K_G (aTildeVec a) n U

end CPTraces

/-! ### 4. Source Discrepancy Counterexamples -/

private lemma exp_pi_div_two_mul_I : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
  rw [mul_div_right_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.exp_mul_I]; simp

private lemma exp_neg_pi_div_two_mul_I : Complex.exp (-(Real.pi * Complex.I / 2)) = -Complex.I := by
  rw [Complex.exp_neg, exp_pi_div_two_mul_I, Complex.inv_I]

/-- Counterexample showing `h_P = idftVec (channelPad K a)` in `eq_y_[n,m]` fails at `n = K_G`. -/
theorem eq_y_data_typo_idft_counterexample :
    let K : ℕ := 4; let K_G : ℕ := 2; let M : ℕ := 2; let L : ℕ := 2
    let a : Fin L → ℂ := ![0, Complex.I]; let τ : Fin L → ℝ := fun l ↦ (l : ℝ)
    let X : Fin M → Fin K → ℂ := fun _ k ↦ if k = 1 then 1 else 0
    yBaseband K K_G M X a τ 1 (((((K + K_G) * 1 + K_G : ℕ) : ℝ)) / 1) 0 ≠
      idftVec (fun k ↦ idftVec (channelPad K a) k * X 1 k) 0 := by
  intro K K_G M L a τ X
  have hy := eq_y_data_idft (K := K) (K_G := K_G) (L := L) X a τ (0 : ℂ) one_pos le_rfl
    (by omega) le_rfl (by omega) le_rfl (by omega) fun l ↦ by simp [τ]
  rw [hy, add_zero, idftVec_apply, Finset.sum_eq_single 1 (fun _ _ hk ↦ by simp [X, hk]) (by simp),
    idftVec_apply, Finset.sum_eq_single 1 (fun _ _ hk ↦ by simp [X, hk]) (by simp),
    hFreq_eq_sum (K := K) (L := L) (by omega) a 1]
  simp only [K, K_G, L, a, X, Matrix.unnormalizedDftMatrix_apply, Fin.sum_univ_two,
    Fin.sum_univ_four, idftVec_apply, channelPad_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.isValue, Nat.sub_self, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
    mul_one, zero_add]
  norm_num; rw [show 2 * (Real.pi : ℂ) * Complex.I / 4 = Real.pi * Complex.I / 2 by ring,
    exp_neg_pi_div_two_mul_I, exp_pi_div_two_mul_I]; norm_num

/-- Counterexample showing `fRow K n` (without `- K_G`) in `eq_y_[n,m]` fails at `n = K_G`. -/
theorem eq_y_data_typo_index_counterexample :
    let K : ℕ := 2; let K_G : ℕ := 1; let M : ℕ := 2; let L : ℕ := 1
    let a : Fin L → ℂ := fun _ ↦ 1; let τ : Fin L → ℝ := fun l ↦ (l : ℝ)
    let X : Fin M → Fin K → ℂ := fun _ k ↦ if k = 1 then 1 else 0
    yBaseband K K_G M X a τ 1 (((((K + K_G) * 1 + K_G : ℕ) : ℝ)) / 1) 0 ≠
      ∑ k : Fin K, fRow K (K_G : ℤ) k * hFreq K a k * X 1 k := by
  intro K K_G M L a τ X
  have hy := eq_y_data_idft (K := K) (K_G := K_G) (L := L) X a τ (0 : ℂ) one_pos le_rfl
    (by omega) le_rfl (by omega) le_rfl (by omega) fun l ↦ by simp [τ]
  rw [hy, add_zero, idftVec_apply, Finset.sum_eq_single 1 (fun _ _ hk ↦ by simp [X, hk]) (by simp),
    Finset.sum_eq_single 1 (fun _ _ hk ↦ by simp [X, hk]) (by simp),
    hFreq_eq_sum (K := K) (L := L) (by omega) a 1]
  simp only [K, K_G, L, a, X, Matrix.unnormalizedDftMatrix_apply, fRow_def, Fin.sum_univ_one,
    Fin.val_zero, Fin.val_one, Nat.sub_self, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Int.cast_one, mul_zero, zero_div, Complex.exp_zero, one_mul, mul_one, ↓reduceIte]
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I]; norm_num

/-- Counterexample showing `b_{i,n} = dftVec (aCP i n)` in `eq_com_b` fails `eq_y_[n,m]_CP`. -/
theorem eq_y_CP_typo_dft_counterexample :
    let K : ℕ := 4; let K_G : ℕ := 3; let M : ℕ := 2; let L : ℕ := 1
    let a : Fin L → ℂ := fun _ ↦ 1; let τ : Fin L → ℝ := fun l ↦ (l : ℝ)
    let X : Fin M → Fin K → ℂ := fun m k ↦ if m = 1 ∧ k = 1 then 1 else 0
    yBaseband K K_G M X a τ 1 (((((K + K_G) * 1 + 0 : ℕ) : ℝ)) / 1) 0 ≠
      (∑ r : Fin K, dftVec (aCP1 K K_G a 0) r * X 1 r) +
        (∑ r : Fin K, dftVec (aCP2 K K_G a 0) r * X 0 r) := by
  intro K K_G M L a τ X
  have hy := eq_y_CP_idft (K := K) (K_G := K_G) (L := L) (n := 0) X a τ (0 : ℂ) one_pos le_rfl
    (by omega) (by omega) (by omega) (by omega) fun l ↦ by simp [τ]
  have ha1 (k : Fin 4) : aCP1 K K_G a 0 k = if k = 1 then 1 else 0 := by
    fin_cases k <;> simp [aCP1_apply, a, K, K_G, L]
  have hX0 (r : Fin 4) : X ⟨1 - 1, by omega⟩ r = 0 ∧ X 0 r = 0 := by simp [X]
  rw [hy, add_zero]; simp only [hX0, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single 1 (fun _ _ hr ↦ by simp [X, hr]) (by simp),
    Finset.sum_eq_single 1 (fun _ _ hr ↦ by simp [X, hr]) (by simp)]
  simp only [bCP1_apply, idftVec_apply, dftVec_apply, ha1, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, X, Fin.mk_one, and_self,
    Matrix.unnormalizedDftMatrix_apply, Matrix.unnormalizedDftMatrix_conjTranspose_apply, K,
    Fin.val_one, Nat.cast_one, Nat.cast_ofNat, mul_one]
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 4 = Real.pi * Complex.I / 2 by ring,
    exp_pi_div_two_mul_I, exp_neg_pi_div_two_mul_I]
  intro h; have him := congrArg Complex.im h; norm_num at him

/-- Counterexample showing the lower bound `K - K_G + n - 1` in `eq_com_b2` yields out-of-range
indices (`K + n - k ≥ L`) and mismatches `∑_{l = n + 1}^{K_G - 1} a_l x[K + n - l, m - 1]`. -/
theorem eq_com_b2_typo_counterexample :
    let K : ℕ := 4; let K_G : ℕ := 2; let L : ℕ := 2; let n : ℕ := 0
    let a : ℕ → ℂ := fun _ ↦ 1; let xPrev : Fin K → ℂ := fun k ↦ if k = 0 then 1 else 0
    (1 ∈ Finset.Icc (K - K_G + n - 1) (K - 1) ∧ ¬ (K + n - 1 < L)) ∧
      ∑ k ∈ Finset.Icc (K - K_G + n - 1) (K - 1), a (K + n - k) * xTime xPrev (k : ℤ) ≠
        ∑ l ∈ Finset.Ico (n + 1) K_G, a l * xTime xPrev ((K + n - l : ℕ) : ℤ) := by
  intro K K_G L n a xPrev
  have hx : ∀ r : ℤ, xTime xPrev r = 1 := fun r ↦ by
    rw [xTime_def, Finset.sum_eq_single 0 (fun _ _ hk ↦ by simp [xPrev, hk]) (by simp)]
    simp [xPrev, fRow_def]
  exact ⟨by decide, by simp_rw [hx, mul_one]; norm_num [a, K, K_G, n]⟩

end Papers.arxiv_2311_00104
