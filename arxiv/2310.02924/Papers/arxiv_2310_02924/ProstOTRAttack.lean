module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum forgery attacks against OTR structures based on Simon's algorithm",
   arXiv:2310.02924, https://arxiv.org/abs/2310.02924, DOI:
   https://doi.org/10.1142/s021773232350092x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02924.Defs
public import Papers.arxiv_2310_02924.SimonSubroutine
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Universal Forgery Attack on Prøst-OTR-Even-Mansour (Section 4)

This module formalizes Section 4 (Attack 2, Eqs. (17)–(24), lines 236–315) of Liu–Wang–Li
(`arXiv:2310.02924`), instantiating the block cipher directly with
`Cslib.Crypto.EvenMansour.evenMansourEncrypt`:

* **Tag-mask note for `d = 2`** (`counterexample_prostOTR_tagMask_two_ne_16`): in `𝔽₂[X] / (p(X))`
  with `deg p ≥ 5`, the GF(2ⁿ) OTR tag mask `3 L* ⊕ L` for `d = 2` is `14 L` (not `16 L`, which
  arises from evaluating `3(4 + 1) + 1` in `ℤ`), while `d = 4` gives `26 L` (Eq. (19)). We state
  Stage 1 (`prostFc`) for arbitrary distinct tag masks `(m₂, m₄)` and specialize to BOTH:
  1. the paper's literal Eq. (18)–(22) masks `(16 L, 26 L)` with period `c ⊕ 10 L`
     (`prostFc_eq20_periodic`, `prostRecoverL_correct`), and
  2. the GF(2ⁿ) OTR masks `(14 L, 26 L)` with period `c ⊕ 20 L`
     (`prostFc_otr_periodic`, `prostRecoverL_correct`).
* **Stage 1 — secret offset `L` recovery** (`prostFc`, `prostFc_eq`, `prostFc_from_prostOTRTag`,
  `prostFc_periodic`): XORing `Tag_OTR(d = 2)` and `Tag_OTR(d = 4)` cancels `k₂`, leaving a
  periodic function with period `s = c ⊕ (m₂ ⊕ m₄)` from which `L` is recovered by multiplying by
  `(c₂ ⊕ c₄)⁻¹`.
* **Stage 2 — pre-whitening key `k₁` recovery** (`prostFd`, `prostFd_from_prostOTRTag_two`,
  `prostFd_eq`, `prostFd_periodic`): using the recovered `L` to shift the checksum input yields
  `f_d(x) = k₂ ⊕ P(x ⊕ k₁) ⊕ P(x)` (Eq. (23)), which has exact period `s = k₁`.
* **Stage 3 — post-whitening key `k₂` recovery** (`prostRecoverK2`, `prostRecoverK2_correct`,
  `prostRecoverK2_from_prostOTRTag`, Eq. (24)): `k₂ = P(x ⊕ k₁) ⊕ Tag_OTR(x)`.
* **Stage 4 — universal forgery** (`prostOTR_universal_forgery`): with `(k₁, k₂)` recovered and
  public permutation `P`, the adversary computes exact ciphertexts and tags for ANY message `M` of
  ANY length `d` and ANY nonce mask `L'`.
* **End-to-end quantum attack & concrete `𝔽₃₂` non-vacuity witness**
  (`prostOTR_quantum_universal_forgery`, `cubic_xor_diff_eq_iff`,
  `prostOTR_quantum_universal_forgery_witness`): using `Cslib.Quantum.simonAlg` and the Gold APN
  permutation `P(x) = x³` on `𝔽₃₂` (where both `prostFc` and `prostFd` satisfy strict
  `SimonPromise` with `collisionRate = 0 ≤ 0.2908`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_02924

open Finset Cslib Cslib.BitString Cslib.Crypto.EvenMansour Cslib.QueryComplexity Cslib.Quantum

/-! ### Stage 1–4 Algebraic Definitions and Exact Identities (Eqs. (18)–(24)) -/

section ProstOTRAlgebraic

variable {K : Type*} [CommRing K]

/-- Stage 1 Simon function `f_c(x) = Tag_2(x) ⊕ Tag_4(x ‖ c)` (`main.tex` Eq. (20)), parameterized
by the `d = 2` and `d = 4` tag masks `m₂` and `m₄`. -/
def prostFc (P : K → K) (k₁ k₂ m₂ m₄ c x : K) : K :=
  evenMansourEncrypt P k₁ k₂ (x + m₂) + evenMansourEncrypt P k₁ k₂ (x + c + m₄)

/-- Stage 2 Simon function `f_d(x) = Tag_OTR(x) ⊕ P(x)` (`main.tex` Eq. (23)), where the plaintext
input is shifted using the recovered offset `L` so that `Σ ⊕ mask(d, L) = x`. -/
def prostFd (P : K → K) (k₁ k₂ x : K) : K :=
  evenMansourEncrypt P k₁ k₂ x + P x

/-- Stage 3 recovery formula for `k₂` (`main.tex` Eq. (24)): `k₂ = P(x ⊕ k₁) ⊕ Tag_OTR(x)`. -/
def prostRecoverK2 (P : K → K) (k₁ x tag : K) : K :=
  P (x + k₁) + tag

/-- Discrepancy witness for Eq. (17)–(18): in `AdjoinRoot p` with `Irreducible p` and
`5 ≤ p.natDegree`, the GF(2ⁿ) OTR tag mask `3 L* ⊕ L` for `d = 2` equals `14 L ≠ 16 L` whenever
`L ≠ 0`. -/
theorem counterexample_prostOTR_tagMask_two_ne_16 {p : Polynomial (ZMod 2)} (hp : Irreducible p)
    (hdeg : 5 ≤ p.natDegree) {L : AdjoinRoot p} (hL : L ≠ 0) :
    let α := AdjoinRoot.root p
    otrTagMask α L 2 = gfMask α 14 L ∧ otrTagMask α L 2 ≠ gfMask α 16 L := by
  have : Fact (Irreducible p) := ⟨hp⟩
  have : CharP (AdjoinRoot p) 2 := charP_adjoinRoot hp
  refine ⟨otrTagMask_two (AdjoinRoot.root p) L, ?_⟩
  rw [otrTagMask_two, gfMask_eq, gfMask_eq]
  intro heq
  have hlt14 : 14 < 2 ^ p.natDegree := by
    calc 14 < 2 ^ 5 := by norm_num
      _ ≤ 2 ^ p.natDegree := Nat.pow_le_pow_right (by norm_num) hdeg
  have hlt16 : 16 < 2 ^ p.natDegree := by
    calc 16 < 2 ^ 5 := by norm_num
      _ ≤ 2 ^ p.natDegree := Nat.pow_le_pow_right (by norm_num) hdeg
  have hcne := gfCoeff_adjoinRoot_ne hp (by omega : 14 ≠ 16) hlt14 hlt16
  exact hcne (mul_right_cancel₀ hL heq)

/-- Equation (20) cancellation of `k₂`:
`prostFc P k₁ k₂ m₂ m₄ c x = P(x ⊕ m₂ ⊕ k₁) ⊕ P(x ⊕ c ⊕ m₄ ⊕ k₁)`. -/
theorem prostFc_eq [CharP K 2] (P : K → K) (k₁ k₂ m₂ m₄ c x : K) :
    prostFc P k₁ k₂ m₂ m₄ c x = P (x + m₂ + k₁) + P (x + c + m₄ + k₁) := by
  unfold prostFc evenMansourEncrypt
  calc (P (x + m₂ + k₁) + k₂) + (P (x + c + m₄ + k₁) + k₂)
      = P (x + m₂ + k₁) + P (x + c + m₄ + k₁) + (k₂ + k₂) := by ring
    _ = P (x + m₂ + k₁) + P (x + c + m₄ + k₁) := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Exact link between `prostFc` and the actual `d = 2` and `d = 4` Prøst-OTR-Even-Mansour tags
(under the GF(2ⁿ) OTR tag masks `14 L` and `26 L`). -/
theorem prostFc_from_prostOTRTag [CharP K 2] (P : K → K) (k₁ k₂ α L m₁ m₃ c x : K) :
    prostOTRTag P k₁ k₂ α L ![m₁, x] + prostOTRTag P k₁ k₂ α L ![m₁, x, m₃, c] =
      prostFc P k₁ k₂ (gfMask α 14 L) (gfMask α 26 L) c x := by
  rw [prostOTRTag_two, prostOTRTag_four, prostFc_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (k₂ + P (x + gfMask α 14 L + k₁)) + (k₂ + P (x + c + gfMask α 26 L + k₁))
      = P (x + gfMask α 14 L + k₁) + P (x + c + gfMask α 26 L + k₁) + (k₂ + k₂) := by ring
    _ = P (x + gfMask α 14 L + k₁) + P (x + c + gfMask α 26 L + k₁) := by
        rw [CharTwo.add_self_eq_zero, add_zero]

/-- General Stage 1 periodicity (`main.tex` Eqs. (20)–(22)): for arbitrary tag masks `m₂, m₄`,
`prostFc` has exact period `s = c ⊕ m₂ ⊕ m₄`. -/
theorem prostFc_periodic [CharP K 2] (P : K → K) (k₁ k₂ m₂ m₄ c x : K) :
    prostFc P k₁ k₂ m₂ m₄ c (x + (c + m₂ + m₄)) = prostFc P k₁ k₂ m₂ m₄ c x := by
  rw [prostFc_eq, prostFc_eq]
  have h1 : x + (c + m₂ + m₄) + m₂ + k₁ = x + c + m₄ + k₁ := by
    calc x + (c + m₂ + m₄) + m₂ + k₁
        = x + c + m₄ + k₁ + (m₂ + m₂) := by ring
      _ = x + c + m₄ + k₁ := by rw [CharTwo.add_self_eq_zero, add_zero]
  have h2 : x + (c + m₂ + m₄) + c + m₄ + k₁ = x + m₂ + k₁ := by
    calc x + (c + m₂ + m₄) + c + m₄ + k₁
        = x + m₂ + k₁ + (c + c) + (m₄ + m₄) := by ring
      _ = x + m₂ + k₁ := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
  rw [h1, h2, add_comm]

/-- Equation (22) of `arXiv:2310.02924` (paper's literal masks `16 L` and `26 L`):
`prostFc` has period `s = c ⊕ 10 L` because `16 L ⊕ 26 L = 10 L` in characteristic 2. -/
theorem prostFc_eq20_periodic [CharP K 2] (P : K → K) (k₁ k₂ α L c x : K) :
    prostFc P k₁ k₂ (gfMask α 16 L) (gfMask α 26 L) c (x + (c + gfMask α 10 L)) =
      prostFc P k₁ k₂ (gfMask α 16 L) (gfMask α 26 L) c x := by
  have h10 : c + gfMask α 16 L + gfMask α 26 L = c + gfMask α 10 L := by
    rw [add_assoc, gfMask_add]
    rfl
  rw [← h10]
  exact prostFc_periodic P k₁ k₂ (gfMask α 16 L) (gfMask α 26 L) c x

/-- GF(2ⁿ) OTR specialization of Stage 1 (genuine OTR masks `14 L` and `26 L`):
`prostFc` has period `s = c ⊕ 20 L` because `14 L ⊕ 26 L = 20 L` in characteristic 2. -/
theorem prostFc_otr_periodic [CharP K 2] (P : K → K) (k₁ k₂ α L c x : K) :
    prostFc P k₁ k₂ (gfMask α 14 L) (gfMask α 26 L) c (x + (c + gfMask α 20 L)) =
      prostFc P k₁ k₂ (gfMask α 14 L) (gfMask α 26 L) c x := by
  have h20 : c + gfMask α 14 L + gfMask α 26 L = c + gfMask α 20 L := by
    rw [add_assoc, gfMask_add]
    rfl
  rw [← h20]
  exact prostFc_periodic P k₁ k₂ (gfMask α 14 L) (gfMask α 26 L) c x

/-- Algebraic recovery of `L` from `s = c ⊕ (a ⊕ b) L` over a characteristic-2 field whenever
`gfCoeff α (a ^^^ b) ≠ 0` (covers both `10 L = s ⊕ c` for Eq. (22) and `20 L = s ⊕ c` for OTR). -/
theorem prostRecoverL_correct {F : Type*} [Field F] [CharP F 2] (α L c : F) {dIdx : ℕ}
    (hcoeff : gfCoeff α dIdx ≠ 0) :
    (gfCoeff α dIdx)⁻¹ * ((c + gfMask α dIdx L) + c) = L := by
  have hcancel : (c + gfMask α dIdx L) + c = gfMask α dIdx L := by
    calc (c + gfMask α dIdx L) + c = gfMask α dIdx L + (c + c) := by ring
      _ = gfMask α dIdx L := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [hcancel, gfMask_eq, inv_mul_cancel_left₀ hcoeff]

/-- Equation (23) of `arXiv:2310.02924`: `prostFd P k₁ k₂ x = k₂ ⊕ P(x ⊕ k₁) ⊕ P(x)`. -/
theorem prostFd_eq (P : K → K) (k₁ k₂ x : K) :
    prostFd P k₁ k₂ x = k₂ + P (x + k₁) + P x := by
  unfold prostFd evenMansourEncrypt
  ring

/-- Realizing `prostFd` directly from a `d = 2` Prøst-OTR-Even-Mansour tag query once `L` is known
(setting `M[2] = x ⊕ mask(2, L)` so `Σ ⊕ mask(2, L) = x`). -/
theorem prostFd_from_prostOTRTag_two [CharP K 2] (P : K → K) (k₁ k₂ α L m₁ x : K) :
    prostOTRTag P k₁ k₂ α L ![m₁, x + otrTagMask α L 2] + P x = prostFd P k₁ k₂ x := by
  rw [prostOTRTag_eq, otrChecksum_two, prostFd_eq]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hcancel : x + otrTagMask α L 2 + otrTagMask α L 2 = x := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hcancel]

/-- Stage 2 periodicity (`main.tex` Eq. (23), line 304): `prostFd` has exact period `s = k₁`. -/
theorem prostFd_periodic [CharP K 2] (P : K → K) (k₁ k₂ x : K) :
    prostFd P k₁ k₂ (x + k₁) = prostFd P k₁ k₂ x := by
  rw [prostFd_eq, prostFd_eq]
  have hcancel : x + k₁ + k₁ = x := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hcancel]
  ring

/-- Stage 3 recovery of `k₂` (`main.tex` Eq. (24), line 309):
`P(x ⊕ k₁) ⊕ Tag_OTR(x) = k₂`. -/
theorem prostRecoverK2_correct [CharP K 2] (P : K → K) (k₁ k₂ x : K) :
    prostRecoverK2 P k₁ x (evenMansourEncrypt P k₁ k₂ x) = k₂ := by
  unfold prostRecoverK2 evenMansourEncrypt
  calc P (x + k₁) + (P (x + k₁) + k₂)
      = (P (x + k₁) + P (x + k₁)) + k₂ := by rw [add_assoc]
    _ = k₂ := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- Recovering `k₂` directly from a `d = 2` Prøst-OTR-Even-Mansour tag query once `L` and `k₁` are
known. -/
theorem prostRecoverK2_from_prostOTRTag [CharP K 2] (P : K → K) (k₁ k₂ α L m₁ x : K) :
    prostRecoverK2 P k₁ x (prostOTRTag P k₁ k₂ α L ![m₁, x + otrTagMask α L 2]) = k₂ := by
  rw [prostOTRTag_eq, otrChecksum_two]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hcancel : x + otrTagMask α L 2 + otrTagMask α L 2 = x := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hcancel]
  unfold prostRecoverK2
  calc P (x + k₁) + (k₂ + P (x + k₁))
      = k₂ + (P (x + k₁) + P (x + k₁)) := by ring
    _ = k₂ := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Stage 4 universal forgery (`main.tex` line 314): once `(k₁', k₂') = (k₁, k₂)` are recovered,
using only the public permutation `P` the adversary computes the exact valid ciphertext `C` and tag
`T` for EVERY message `M` of EVERY block length `d` and EVERY nonce offset `L'`. -/
theorem prostOTR_universal_forgery [CharP K 2] (P : K → K) (k₁ k₂ k₁' k₂' α L' : K)
    (hk₁ : k₁' = k₁) (hk₂ : k₂' = k₂) {d : ℕ} (M : Fin d → K) :
    let C := prostOTREncrypt P k₁' k₂' α L' M
    let T := prostOTRTag P k₁' k₂' α L' M
    C = prostOTREncrypt P k₁ k₂ α L' M ∧
    T = prostOTRTag P k₁ k₂ α L' M ∧
    otrTagFromCipher (evenMansourEncrypt P k₁ k₂) α L' C = T := by
  rw [hk₁, hk₂]
  exact ⟨rfl, rfl, otrTagFromCipher_prostOTREncrypt P k₁ k₂ α L' M⟩

end ProstOTRAlgebraic

/-! ### End-to-end Quantum Attack 2 & Strict-Simon `𝔽₃₂` Non-Vacuity Witness -/

section QuantumProstOTRAttack

/-- **End-to-end Quantum Universal Forgery Attack 2 on Prøst-OTR-Even-Mansour** (Section 4 +
Section 5 of `arXiv:2310.02924`): given an additive encoding `e : BitString n ≃+ F` of a
characteristic-2 field `F` with `2 ≤ n`, tag mask indices `idx₂, idx₄` with nonzero XOR coefficient
`gfCoeff α (idx₂ ^^^ idx₄) ≠ 0` (covering both the paper's `(16, 26)` with `16 ^^^ 26 = 10` and the
GF(2ⁿ) OTR masks `(14, 26)` with `14 ^^^ 26 = 20`), public permutation `P`, secret offset `L`, and
secret Even–Mansour keys `(k₁, k₂)`:

1. **Stage 1**: `c * n` rounds of `Cslib.Quantum.simonAlg` on `prostFc` recover
   `s₁ = e.symm (c₀ ⊕ (idx₂ ⊕ idx₄) L)` with probability `≥ shiSuccessProb n c ≥ 1 - 2^(-n)` (for
   `c ≥ 4`), and algebraic post-processing recovers `L` exactly.
2. **Stage 2**: `c * n` rounds of `Cslib.Quantum.simonAlg` on `prostFd` recover
   `s₂ = e.symm k₁` with probability `≥ shiSuccessProb n c ≥ 1 - 2^(-n)`.
3. **Joint success probability**: both independent Simon executions succeed with probability at
   least `(shiSuccessProb n c)^2 ≥ 1 - 2^(-n)` (for `c ≥ 4`, `2 ≤ n`).
4. **Stages 3–4**: one classical query recovers `k₂ = P(x₀ ⊕ k₁) ⊕ Tag_OTR(x₀)`, yielding universal
   forgery (exact ciphertext and tag) for every message `M` of arbitrary length `d` and every nonce
   mask `L'`. -/
theorem prostOTR_quantum_universal_forgery {N n c : ℕ} {F : Type*} [Field F] [CharP F 2]
    (e : BitString n ≃+ F) (E_idx : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    (P : F → F) (k₁ k₂ α L c₀ x₀ : F) (idx₂ idx₄ : ℕ)
    (hcoeff : gfCoeff α (idx₂ ^^^ idx₄) ≠ 0)
    (hs₁ : e.symm (c₀ + gfMask α (idx₂ ^^^ idx₄) L) ≠ 0)
    (hs₂ : e.symm k₁ ≠ 0)
    (hcoll₁ : ∀ t : BitString n, t ≠ 0 → t ≠ e.symm (c₀ + gfMask α (idx₂ ^^^ idx₄) L) →
      collisionRate (fun x => e.symm (prostFc P k₁ k₂ (gfMask α idx₂ L) (gfMask α idx₄ L) c₀
        (e x))) t ≤ (0.2908 : ℝ))
    (hcoll₂ : ∀ t : BitString n, t ≠ 0 → t ≠ e.symm k₁ →
      collisionRate (fun x => e.symm (prostFd P k₁ k₂ (e x))) t ≤ (0.2908 : ℝ))
    (hc : 4 ≤ c) (hn : 2 ≤ n) :
    let f₁ : BitString n → BitString n :=
      fun x => e.symm (prostFc P k₁ k₂ (gfMask α idx₂ L) (gfMask α idx₄ L) c₀ (e x))
    let f₂ : BitString n → BitString n :=
      fun x => e.symm (prostFd P k₁ k₂ (e x))
    let s₁ : BitString n := e.symm (c₀ + gfMask α (idx₂ ^^^ idx₄) L)
    let s₂ : BitString n := e.symm k₁
    let L_rec : F := (gfCoeff α (idx₂ ^^^ idx₄))⁻¹ * (e s₁ + c₀)
    let k₁_rec : F := e s₂
    let k₂_rec : F := prostRecoverK2 P k₁_rec x₀ (evenMansourEncrypt P k₁ k₂ x₀)
    let p₁ := measureProb (run (simonAlg (c * n) E_idx i₀) (simonInit i₀) (simonInput E_idx f₁)
      (c * n * n)) (simonFound (c * n) s₁)
    let p₂ := measureProb (run (simonAlg (c * n) E_idx i₀) (simonInit i₀) (simonInput E_idx f₂)
      (c * n * n)) (simonFound (c * n) s₂)
    shiSuccessProb n c ≤ p₁ ∧
    shiSuccessProb n c ≤ p₂ ∧
    1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ p₁ * p₂ ∧
    L_rec = L ∧
    k₁_rec = k₁ ∧
    k₂_rec = k₂ ∧
    ∀ (L' : F) {d : ℕ} (M : Fin d → F),
      prostOTREncrypt P k₁_rec k₂_rec α L' M = prostOTREncrypt P k₁ k₂ α L' M ∧
      prostOTRTag P k₁_rec k₂_rec α L' M = prostOTRTag P k₁ k₂ α L' M ∧
      otrTagFromCipher (evenMansourEncrypt P k₁ k₂) α L'
        (prostOTREncrypt P k₁_rec k₂_rec α L' M) = prostOTRTag P k₁_rec k₂_rec α L' M := by
  have hper₁ : IsPeriodic
      (fun x => e.symm (prostFc P k₁ k₂ (gfMask α idx₂ L) (gfMask α idx₄ L) c₀ (e x)))
      (e.symm (c₀ + gfMask α (idx₂ ^^^ idx₄) L)) := by
    intro x
    dsimp only
    rw [map_add, e.apply_symm_apply]
    have hmask : c₀ + gfMask α idx₂ L + gfMask α idx₄ L = c₀ + gfMask α (idx₂ ^^^ idx₄) L := by
      rw [add_assoc, gfMask_add]
    rw [← hmask, prostFc_periodic]
  have hper₂ : IsPeriodic (fun x => e.symm (prostFd P k₁ k₂ (e x))) (e.symm k₁) := by
    intro x
    dsimp only
    rw [map_add, e.apply_symm_apply, prostFd_periodic]
  have hp₁ := shiSuccessProb_le_measureProb_simonFound E_idx i₀ hs₁ hper₁ hcoll₁ c
  have hp₂ := shiSuccessProb_le_measureProb_simonFound E_idx i₀ hs₂ hper₂ hcoll₂ c
  have hshi_nn : 0 ≤ shiSuccessProb n c := by
    have hge := one_sub_two_pow_neg_le_shiSuccessProb hc n
    have hle1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have hprod_ge : 1 - (2 : ℝ) ^ (-(n : ℤ)) ≤
      measureProb (run (simonAlg (c * n) E_idx i₀) (simonInit i₀)
        (simonInput E_idx (fun x => e.symm (prostFc P k₁ k₂ (gfMask α idx₂ L) (gfMask α idx₄ L)
          c₀ (e x)))) (c * n * n)) (simonFound (c * n) (e.symm (c₀ + gfMask α (idx₂ ^^^ idx₄) L))) *
      measureProb (run (simonAlg (c * n) E_idx i₀) (simonInit i₀)
        (simonInput E_idx (fun x => e.symm (prostFd P k₁ k₂ (e x)))) (c * n * n))
        (simonFound (c * n) (e.symm k₁)) := by
    refine (one_sub_two_pow_neg_le_shiSuccessProb_sq hc hn).trans ?_
    rw [sq]
    exact mul_le_mul hp₁ hp₂ hshi_nn (hshi_nn.trans hp₁)
  have hL_rec : (gfCoeff α (idx₂ ^^^ idx₄))⁻¹ *
      (e (e.symm (c₀ + gfMask α (idx₂ ^^^ idx₄) L)) + c₀) = L := by
    rw [e.apply_symm_apply]
    exact prostRecoverL_correct α L c₀ hcoeff
  have hk₁_rec : e (e.symm k₁) = k₁ := e.apply_symm_apply k₁
  have hk₂_rec : prostRecoverK2 P (e (e.symm k₁)) x₀ (evenMansourEncrypt P k₁ k₂ x₀) = k₂ := by
    rw [hk₁_rec]
    exact prostRecoverK2_correct P k₁ k₂ x₀
  refine ⟨hp₁, hp₂, hprod_ge, hL_rec, hk₁_rec, hk₂_rec, fun L' d M => ?_⟩
  exact prostOTR_universal_forgery P k₁ k₂ (e (e.symm k₁))
    (prostRecoverK2 P (e (e.symm k₁)) x₀ (evenMansourEncrypt P k₁ k₂ x₀)) α L' hk₁_rec hk₂_rec M

/-- **Strict Simon promise for cubic XOR differences**: over ANY field `F` of characteristic 2,
for `P(x) = x³`, constant `b`, offset `a₀`, and nonzero shift `s`, the function
`g(x) = b + (x + a₀)^3 + (x + a₀ + s)^3` has ZERO unwanted collisions (`g(x + t) = g(x)` holds
only for `t ∈ {0, s}`). -/
theorem cubic_xor_diff_eq_iff {F : Type*} [Field F] [CharP F 2] (b a₀ s x t : F) (hs : s ≠ 0) :
    b + (x + t + a₀) ^ 3 + (x + t + a₀ + s) ^ 3 = b + (x + a₀) ^ 3 + (x + a₀ + s) ^ 3 ↔
      t = 0 ∨ t = s := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hdiff : ∀ z : F, (z + s) ^ 3 + z ^ 3 = s * z ^ 2 + s ^ 2 * z + s ^ 3 := by
    intro z
    linear_combination (z ^ 3 + s * z ^ 2 + s ^ 2 * z) * h2
  have hlhs : b + (x + t + a₀) ^ 3 + (x + t + a₀ + s) ^ 3 =
      b + (s * (x + t + a₀) ^ 2 + s ^ 2 * (x + t + a₀) + s ^ 3) := by
    have h := hdiff (x + t + a₀)
    linear_combination h
  have hrhs : b + (x + a₀) ^ 3 + (x + a₀ + s) ^ 3 =
      b + (s * (x + a₀) ^ 2 + s ^ 2 * (x + a₀) + s ^ 3) := by
    have h := hdiff (x + a₀)
    linear_combination h
  rw [hlhs, hrhs]
  have hsq : (x + t + a₀) ^ 2 = (x + a₀) ^ 2 + t ^ 2 := by
    linear_combination (t * (x + a₀)) * h2
  constructor
  · intro heq
    have hzero : s * t * (t + s) = 0 := by
      rw [hsq] at heq
      linear_combination heq
    rcases mul_eq_zero.mp hzero with hst | hts
    · rcases mul_eq_zero.mp hst with hs0 | ht0
      · exact absurd hs0 hs
      · exact Or.inl ht0
    · right
      calc t = (t + s) + s := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = s := by rw [hts, zero_add]
  · rintro (rfl | rfl)
    · simp
    · rw [hsq]
      linear_combination (t ^ 3) * h2

/-- **Joint intended-domain non-vacuity witness for Quantum Universal Forgery Attack 2**:
instantiates `prostOTR_quantum_universal_forgery` on `𝔽₃₂` (`n = 5`, `AdjoinRoot gf32Poly`) with
the bijective Gold APN permutation `P = cubicPermGF32` (`x ↦ x³`), `L = 1`, `k₁ = 1`, `k₂ = α`,
`c₀ = 0`, `c = 4`, and genuine OTR masks `(14, 26)` (`14 ^^^ 26 = 20`), proving all hypotheses
jointly (with strict `collisionRate = 0 ≤ 0.2908` on both stages!). -/
theorem prostOTR_quantum_universal_forgery_witness {N : ℕ}
    (E_idx : Fin N ≃ (Fin 5 → Bool) × Fin 5) (i₀ : Fin N) :
    let α := gf32Root
    let e := bitString5EquivGF32
    let f₁ : BitString 5 → BitString 5 :=
      fun x => e.symm (prostFc cubicPermGF32 1 α (gfMask α 14 1) (gfMask α 26 1) 0 (e x))
    let f₂ : BitString 5 → BitString 5 :=
      fun x => e.symm (prostFd cubicPermGF32 1 α (e x))
    let s₁ : BitString 5 := e.symm (0 + gfMask α (14 ^^^ 26) 1)
    let s₂ : BitString 5 := e.symm 1
    let p₁ := measureProb (run (simonAlg (4 * 5) E_idx i₀) (simonInit i₀) (simonInput E_idx f₁)
      (4 * 5 * 5)) (simonFound (4 * 5) s₁)
    let p₂ := measureProb (run (simonAlg (4 * 5) E_idx i₀) (simonInit i₀) (simonInput E_idx f₂)
      (4 * 5 * 5)) (simonFound (4 * 5) s₂)
    s₁ ≠ 0 ∧ s₂ ≠ 0 ∧
    (∀ t : BitString 5, t ≠ 0 → t ≠ s₁ → collisionRate f₁ t = 0) ∧
    (∀ t : BitString 5, t ≠ 0 → t ≠ s₂ → collisionRate f₂ t = 0) ∧
    1 - (2 : ℝ) ^ (-(5 : ℤ)) ≤ p₁ * p₂ := by
  have : Fact (Irreducible gf32Poly) := ⟨irreducible_gf32Poly⟩
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_adjoinRoot irreducible_gf32Poly
  set α := gf32Root
  have h20 : gfCoeff α (14 ^^^ 26) ≠ 0 :=
    gfCoeff_adjoinRoot_ne_zero irreducible_gf32Poly (by decide) (by simp)
  have hm20_ne : gfMask α (14 ^^^ 26) 1 ≠ 0 := by
    rw [gfMask_one_right]; exact h20
  have h1_ne : (1 : AdjoinRoot gf32Poly) ≠ 0 := one_ne_zero
  have hs₁ : bitString5EquivGF32.symm (0 + gfMask α (14 ^^^ 26) 1) ≠ 0 := by
    rw [zero_add]
    intro h
    exact hm20_ne (by simpa using congrArg bitString5EquivGF32 h)
  have hs₂ : bitString5EquivGF32.symm (1 : AdjoinRoot gf32Poly) ≠ 0 := by
    intro h
    exact h1_ne (by simpa using congrArg bitString5EquivGF32 h)
  have hcoll₁_zero : ∀ t : BitString 5, t ≠ 0 →
      t ≠ bitString5EquivGF32.symm (0 + gfMask α (14 ^^^ 26) 1) →
      collisionRate (fun x => bitString5EquivGF32.symm
        (prostFc cubicPermGF32 1 α (gfMask α 14 1) (gfMask α 26 1) 0
          (bitString5EquivGF32 x))) t = 0 := by
    intro t ht0 hts
    refine collisionRate_eq_zero_of_forall_ne fun x heq => ?_
    have heq' := bitString5EquivGF32.symm.injective heq
    rw [map_add, prostFc_eq, prostFc_eq] at heq'
    simp only [cubicPermGF32_apply, add_zero] at heq'
    have hmask26 : gfMask α 26 1 = gfMask α 14 1 + gfMask α (14 ^^^ 26) 1 := by
      rw [gfMask_add]; rfl
    have heq'' : (0 : AdjoinRoot gf32Poly) +
        (bitString5EquivGF32 x + bitString5EquivGF32 t + (gfMask α 14 1 + 1)) ^ 3 +
        (bitString5EquivGF32 x + bitString5EquivGF32 t + (gfMask α 14 1 + 1) +
          gfMask α (14 ^^^ 26) 1) ^ 3 =
        0 + (bitString5EquivGF32 x + (gfMask α 14 1 + 1)) ^ 3 +
        (bitString5EquivGF32 x + (gfMask α 14 1 + 1) + gfMask α (14 ^^^ 26) 1) ^ 3 := by
      rw [hmask26] at heq'
      convert heq' using 1 <;> ring
    rcases (cubic_xor_diff_eq_iff 0 (gfMask α 14 1 + 1) (gfMask α (14 ^^^ 26) 1)
        (bitString5EquivGF32 x) (bitString5EquivGF32 t) hm20_ne).mp heq'' with h0 | hs
    · exact ht0 (bitString5EquivGF32.injective (by simpa using h0))
    · exact hts (bitString5EquivGF32.injective (by simpa using hs))
  have hcoll₂_zero : ∀ t : BitString 5, t ≠ 0 →
      t ≠ bitString5EquivGF32.symm (1 : AdjoinRoot gf32Poly) →
      collisionRate (fun x => bitString5EquivGF32.symm
        (prostFd cubicPermGF32 1 α (bitString5EquivGF32 x))) t = 0 := by
    intro t ht0 hts
    refine collisionRate_eq_zero_of_forall_ne fun x heq => ?_
    have heq' := bitString5EquivGF32.symm.injective heq
    rw [map_add, prostFd_eq, prostFd_eq] at heq'
    simp only [cubicPermGF32_apply] at heq'
    have heq'' : α + (bitString5EquivGF32 x + bitString5EquivGF32 t + 0) ^ 3 +
        (bitString5EquivGF32 x + bitString5EquivGF32 t + 0 + 1) ^ 3 =
        α + (bitString5EquivGF32 x + 0) ^ 3 + (bitString5EquivGF32 x + 0 + 1) ^ 3 := by
      simp only [add_zero]
      have h1' : α + (bitString5EquivGF32 x + bitString5EquivGF32 t) ^ 3 +
          (bitString5EquivGF32 x + bitString5EquivGF32 t + 1) ^ 3 =
          α + (bitString5EquivGF32 x + bitString5EquivGF32 t + 1) ^ 3 +
          (bitString5EquivGF32 x + bitString5EquivGF32 t) ^ 3 := by ring
      have h2' : α + (bitString5EquivGF32 x) ^ 3 + (bitString5EquivGF32 x + 1) ^ 3 =
          α + (bitString5EquivGF32 x + 1) ^ 3 + (bitString5EquivGF32 x) ^ 3 := by ring
      rw [h1', h2']
      exact heq'
    rcases (cubic_xor_diff_eq_iff α 0 1 (bitString5EquivGF32 x) (bitString5EquivGF32 t)
        h1_ne).mp heq'' with h0 | hs
    · exact ht0 (bitString5EquivGF32.injective (by simpa using h0))
    · exact hts (bitString5EquivGF32.injective (by simpa using hs))
  have hmain := prostOTR_quantum_universal_forgery bitString5EquivGF32 E_idx i₀
    cubicPermGF32 1 α α 1 0 0 14 26 h20 hs₁ hs₂
    (fun t h1 h2 => by rw [hcoll₁_zero t h1 h2]; norm_num)
    (fun t h1 h2 => by rw [hcoll₂_zero t h1 h2]; norm_num)
    (by omega : 4 ≤ 4) (by omega : 2 ≤ 5)
  exact ⟨hs₁, hs₂, hcoll₁_zero, hcoll₂_zero, hmain.2.2.1⟩

end QuantumProstOTRAttack

end Papers.arxiv_2310_02924
