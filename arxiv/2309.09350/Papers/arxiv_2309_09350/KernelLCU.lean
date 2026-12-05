module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Bagherimehrab, Alan Aspuru-Guzik,
   "Efficient Quantum Algorithm for All Quantum Wavelet Transforms", arXiv:2309.09350,
   https://arxiv.org/abs/2309.09350, DOI: https://doi.org/10.1088/2058-9565/ad3d7f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09350.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wavelet Kernel Unitarity, Shift Identities, and LCU Decomposition (Section 2.1)

This module proves all matrix identities of Section 2.1 of Bagherimehrab and Aspuru-Guzik
(`arXiv:2309.09350`):

## Main results

* `downshiftMatrix_mul_upshiftMatrix`, `downshiftPowMatrix_mem_unitaryGroup`,
  `upshiftPowMatrix_mem_unitaryGroup`, `downshiftMatrix_mulVec_single`,
  `upshiftMatrix_mulVec_single`: circular shifts `S_n^↓`, `S_n^↑` are inverse unitaries acting
  by Eq. (5).
* `kernelMatrix_mem_unitaryGroup`: for any `WaveletFilter K` and `2 * K ≤ 2 ^ n` (`n ≥ 1`), the
  kernel matrix `W` (Eq. (2)) is unitary.
* `kernelMatrix_eq_ctrlOne_ushift_mul_modified`: `W = Λ_1(USHIFT_{n-1}) U` (Eq. (8)) with the
  repaired upshift `USHIFT_n = (S_n^↑)^{K-1}`, together with `literalUshift_eq8_counterexample`
  showing that the literal `+` sign in Eq. (7) fails on Daubechies D4 (`M = 4`, `n = 3`) and
  `modifiedHighPass_literal_formula_counterexample` documenting the off-by-1 index in line 310.
* `permMatrixEll_mem_unitaryGroup`, `lcuUnitary_mem_unitaryGroup`, `permMatrixEll_mulVec_single`:
  unitarity and explicit basis-state action of `P_ℓ` (Eq. (17)) and `U_ℓ` (Eq. (9)).
* `modifiedKernelMatrix_eq_lcu`: the exact LCU decomposition `U = ∑_{ℓ=0}^{M-1} h_ℓ U_ℓ` (Eq. (9)).
-/

public section

namespace Papers.arxiv_2309_09350

open Matrix Finset

/-! ### Modular arithmetic helpers -/

private theorem mod_add_left_mod (N a b : ℕ) : (a % N + b) % N = (a + b) % N := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_right_mod (N a b : ℕ) : (a + b % N) % N = (a + b) % N := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_sub_cancel {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a + b) % N + (N - b)) % N = a := by
  rw [mod_add_left_mod, show a + b + (N - b) = a + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt ha]

private theorem mod_sub_add_cancel {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a + (N - b)) % N + b) % N = a := by
  rw [mod_add_left_mod, show a + (N - b) + b = a + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt ha]

private theorem mod_add_cancel {N a b c : ℕ} (hN : 0 < N) (h : (a + c) % N = (b + c) % N) :
    a % N = b % N := by
  have hc : c % N < N := Nat.mod_lt c hN
  have h1 : ((a % N + c % N) % N + (N - c % N)) % N = a % N :=
    mod_add_sub_cancel (Nat.mod_lt a hN) hc
  have h2 : ((b % N + c % N) % N + (N - c % N)) % N = b % N :=
    mod_add_sub_cancel (Nat.mod_lt b hN) hc
  rw [← h1, ← h2]
  have h' : (a % N + c % N) % N = (b % N + c % N) % N := by
    rw [mod_add_left_mod, mod_add_right_mod, mod_add_left_mod, mod_add_right_mod]; exact h
  rw [h']

private theorem mod_two_of_mod_two_pow {n a : ℕ} (hn : 1 ≤ n) : (a % 2 ^ n) % 2 = a % 2 := by
  have hdvd : 2 ∣ 2 ^ n := ⟨2 ^ (n - 1), by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']⟩
  exact Nat.mod_mod_of_dvd a hdvd

/-! ### Circular shift permutations (Eqs. (4)–(5)) -/

/-- Circular shift bijection `j ↦ (j + r) mod N` on `Fin N`. -/
private def shiftEquiv (N r : ℕ) (hN : 0 < N) : Fin N ≃ Fin N where
  toFun j := ⟨(j.val + r) % N, Nat.mod_lt _ hN⟩
  invFun i := ⟨(i.val + (N - r % N)) % N, Nat.mod_lt _ hN⟩
  left_inv j := by
    apply Fin.ext; dsimp only
    rw [← mod_add_right_mod N j.val r]
    exact mod_add_sub_cancel j.isLt (Nat.mod_lt r hN)
  right_inv i := by
    apply Fin.ext; dsimp only
    rw [← mod_add_right_mod N ((i.val + (N - r % N)) % N) r]
    exact mod_sub_add_cancel i.isLt (Nat.mod_lt r hN)

private theorem shiftEquiv_eq_iff (N r : ℕ) (hN : 0 < N) (i j : Fin N) :
    i = shiftEquiv N r hN j ↔ i.val = (j.val + r) % N :=
  ⟨fun h => h ▸ rfl, fun h => Fin.ext h⟩

theorem downshiftPowMatrix_mul_upshiftPowMatrix (n r : ℕ) :
    downshiftPowMatrix n r * upshiftPowMatrix n r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  let e := shiftEquiv (2 ^ n) r hN
  rw [Finset.sum_eq_single (e.symm i)]
  · rw [downshiftPowMatrix_apply, upshiftPowMatrix_apply]
    have hi : i.val = ((e.symm i).val + r) % 2 ^ n :=
      (shiftEquiv_eq_iff (2 ^ n) r hN i (e.symm i)).mp (e.apply_symm_apply i).symm
    simp only [hi, ↓reduceIte, one_mul]
    have hj : j.val = ((e.symm i).val + r) % 2 ^ n ↔ i = j := by
      rw [← hi]; exact ⟨fun h => Fin.ext h.symm, fun h => h ▸ rfl⟩
    rw [if_congr hj rfl rfl]
  · intro k _ hk
    rw [downshiftPowMatrix_apply]
    have hne : i.val ≠ (k.val + r) % 2 ^ n := fun heq =>
      hk (e.symm_apply_eq.mpr ((shiftEquiv_eq_iff (2 ^ n) r hN i k).mpr heq)).symm
    simp [hne]
  · simp

theorem upshiftPowMatrix_mul_downshiftPowMatrix (n r : ℕ) :
    upshiftPowMatrix n r * downshiftPowMatrix n r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  let e := shiftEquiv (2 ^ n) r hN
  rw [Finset.sum_eq_single (e i)]
  · rw [upshiftPowMatrix_apply, downshiftPowMatrix_apply]
    have hi : (e i).val = (i.val + r) % 2 ^ n := rfl
    simp only [hi, ↓reduceIte, one_mul]
    have hj : (i.val + r) % 2 ^ n = (j.val + r) % 2 ^ n ↔ i = j :=
      ⟨fun h => e.injective (Fin.ext h), fun h => h ▸ rfl⟩
    rw [if_congr hj rfl rfl]
  · intro k _ hk
    rw [upshiftPowMatrix_apply]
    have hne : k.val ≠ (i.val + r) % 2 ^ n := fun heq => hk (Fin.ext heq)
    simp [hne]
  · simp

theorem downshiftPowMatrix_conjTranspose (n r : ℕ) :
    (downshiftPowMatrix n r)ᴴ = upshiftPowMatrix n r := by
  ext i j
  simp only [conjTranspose_apply, downshiftPowMatrix_apply, upshiftPowMatrix_apply]
  split_ifs <;> simp

theorem upshiftPowMatrix_conjTranspose (n r : ℕ) :
    (upshiftPowMatrix n r)ᴴ = downshiftPowMatrix n r := by
  ext i j
  simp only [conjTranspose_apply, downshiftPowMatrix_apply, upshiftPowMatrix_apply]
  split_ifs <;> simp

theorem downshiftPowMatrix_mem_unitaryGroup (n r : ℕ) :
    downshiftPowMatrix n r ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, downshiftPowMatrix_conjTranspose]
  exact downshiftPowMatrix_mul_upshiftPowMatrix n r

theorem upshiftPowMatrix_mem_unitaryGroup (n r : ℕ) :
    upshiftPowMatrix n r ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, upshiftPowMatrix_conjTranspose]
  exact upshiftPowMatrix_mul_downshiftPowMatrix n r

theorem ushiftMatrix_mem_unitaryGroup (K n : ℕ) :
    ushiftMatrix K n ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [ushiftMatrix_eq]
  exact upshiftPowMatrix_mem_unitaryGroup n (K - 1)

theorem downshiftMatrix_eq_pow_one (n : ℕ) : downshiftMatrix n = downshiftPowMatrix n 1 := by
  ext i j; simp [downshiftMatrix_apply, downshiftPowMatrix_apply]

theorem upshiftMatrix_eq_pow_one (n : ℕ) : upshiftMatrix n = upshiftPowMatrix n 1 := by
  ext i j; simp [upshiftMatrix_apply, upshiftPowMatrix_apply]

theorem downshiftMatrix_mul_upshiftMatrix (n : ℕ) :
    downshiftMatrix n * upshiftMatrix n = 1 := by
  rw [downshiftMatrix_eq_pow_one, upshiftMatrix_eq_pow_one]
  exact downshiftPowMatrix_mul_upshiftPowMatrix n 1

theorem upshiftMatrix_mul_downshiftMatrix (n : ℕ) :
    upshiftMatrix n * downshiftMatrix n = 1 := by
  rw [downshiftMatrix_eq_pow_one, upshiftMatrix_eq_pow_one]
  exact upshiftPowMatrix_mul_downshiftPowMatrix n 1

theorem downshiftPowMatrix_add (n r s : ℕ) :
    downshiftPowMatrix n (r + s) = downshiftPowMatrix n r * downshiftPowMatrix n s := by
  ext i j
  rw [Matrix.mul_apply, downshiftPowMatrix_apply]
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  let k₀ : Fin (2 ^ n) := ⟨(j.val + s) % 2 ^ n, Nat.mod_lt _ hN⟩
  rw [Finset.sum_eq_single k₀]
  · rw [downshiftPowMatrix_apply, downshiftPowMatrix_apply]
    simp only [k₀, ↓reduceIte, mul_one]
    rw [mod_add_left_mod, show j.val + s + r = j.val + (r + s) by omega]
  · intro k _ hk
    rw [downshiftPowMatrix_apply, downshiftPowMatrix_apply]
    have hne : k.val ≠ (j.val + s) % 2 ^ n := fun heq => hk (Fin.ext heq)
    simp [hne]
  · simp

theorem downshiftPowMatrix_eq_pow (n r : ℕ) :
    downshiftPowMatrix n r = downshiftMatrix n ^ r := by
  induction r with
  | zero =>
    ext i j
    rw [pow_zero, downshiftPowMatrix_apply, Matrix.one_apply]
    simp only [add_zero, Nat.mod_eq_of_lt j.isLt]
    rw [if_congr Fin.ext_iff.symm rfl rfl]
  | succ r ih =>
    rw [pow_succ, ← ih, downshiftMatrix_eq_pow_one, downshiftPowMatrix_add]

theorem upshiftPowMatrix_eq_pow (n r : ℕ) :
    upshiftPowMatrix n r = upshiftMatrix n ^ r := by
  rw [← downshiftPowMatrix_conjTranspose, downshiftPowMatrix_eq_pow,
    Matrix.conjTranspose_pow, downshiftMatrix_eq_pow_one, downshiftPowMatrix_conjTranspose,
    ← upshiftMatrix_eq_pow_one]

/-- Eq. (5) (left): circular downshift maps `|j⟩` to `|j + 1 mod 2^n⟩`. -/
theorem downshiftMatrix_mulVec_single (n : ℕ) (j : Fin (2 ^ n)) :
    downshiftMatrix n *ᵥ Pi.single j (1 : ℂ) =
      Pi.single ⟨(j.val + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ 1 := by
  ext i
  rw [mulVec, dotProduct, Finset.sum_eq_single j]
  · simp only [Pi.single_apply, ↓reduceIte, mul_one, downshiftMatrix_apply, Fin.ext_iff]
  · intro k _ hk; simp [hk]
  · simp

/-- Eq. (5) (right): circular upshift maps `|j⟩` to `|j - 1 mod 2^n⟩`. -/
theorem upshiftMatrix_mulVec_single (n : ℕ) (j : Fin (2 ^ n)) :
    upshiftMatrix n *ᵥ Pi.single j (1 : ℂ) =
      Pi.single ⟨(j.val + (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ 1 := by
  ext i
  rw [mulVec, dotProduct, Finset.sum_eq_single j]
  · simp only [Pi.single_apply, ↓reduceIte, mul_one, upshiftMatrix_apply, Fin.ext_iff]
    have hN : 0 < 2 ^ n := Nat.two_pow_pos n
    have hiff : j.val = (i.val + 1) % 2 ^ n ↔ i.val = (j.val + (2 ^ n - 1)) % 2 ^ n := by
      let e := shiftEquiv (2 ^ n) 1 hN
      have heq : j = e i ↔ i = e.symm j := eq_comm.trans (e.eq_symm_apply).symm
      rw [← shiftEquiv_eq_iff (2 ^ n) 1 hN j i, heq, Fin.ext_iff]
      simp only [e, shiftEquiv, Equiv.coe_fn_symm_mk]
      by_cases h1eq : 2 ^ n = 1
      · have hi0 : i.val = 0 := by have := i.isLt; omega
        have hj0 : j.val = 0 := by have := j.isLt; omega
        simp [h1eq, hi0, hj0]
      · have hmod1 : 1 % 2 ^ n = 1 := Nat.mod_eq_of_lt (by omega)
        simp [hmod1]
    rw [if_congr hiff rfl rfl]
  · intro k _ hk; simp [hk]
  · simp

/-! ### Unitarity of the single-level wavelet kernel matrix `W` (Eq. (2)) -/

/-- Helper: truncating a sum over `Fin N` to `Fin M` when terms vanish for `r ≥ M`. -/
private theorem sum_fin_eq_sum_fin_of_le {M N : ℕ} (hMN : M ≤ N) (f : ℕ → ℝ)
    (hf : ∀ r, M ≤ r → f r = 0) :
    (∑ r : Fin N, f r.val) = ∑ r : Fin M, f r.val := by
  have hfilter : (∑ r : Fin N, f r.val) = ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < M),
      f r.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : r.val < M
    · simp [h]
    · simp [h, hf r.val (by omega)]
  rw [hfilter]
  symm
  refine Finset.sum_nbij (fun r : Fin M => (⟨r.val, by omega⟩ : Fin N))
    (fun r _ => by simp [r.isLt])
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun r hr => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val, hr⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
    (fun _ _ => rfl)

/-- Shift-orthogonality helper for any zero-extended filter `c : ℕ → ℝ` supported on `[0, M)`. -/
private theorem circ_shift_ortho_of_filter {K n : ℕ} (hn : 1 ≤ n) (hM : 2 * K ≤ 2 ^ n)
    (c : ℕ → ℝ) (hsupp : ∀ l, 2 * K ≤ l → c l = 0)
    (hortho : ∀ s : ℕ, ∑ l : Fin (2 * K), c l.val * c (l.val + 2 * s) = if s = 0 then 1 else 0)
    (i₁ i₂ : Fin (2 ^ (n - 1))) :
    (∑ j : Fin (2 ^ n),
      c ((j.val + 2 ^ n - (2 * i₁.val) % 2 ^ n) % 2 ^ n) *
      c ((j.val + 2 ^ n - (2 * i₂.val) % 2 ^ n) % 2 ^ n)) = if i₁ = i₂ then 1 else 0 := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hN2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  let e := shiftEquiv (2 ^ n) (2 * i₁.val) hN
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  have harg1 (r : Fin (2 ^ n)) :
      ((e r).val + 2 ^ n - (2 * i₁.val) % 2 ^ n) % 2 ^ n = r.val := by
    have hlt1 : 2 * i₁.val < 2 ^ n := by have := i₁.isLt; omega
    have her : (e r).val = (r.val + 2 * i₁.val) % 2 ^ n := rfl
    rw [her, Nat.mod_eq_of_lt hlt1,
      show (r.val + 2 * i₁.val) % 2 ^ n + 2 ^ n - 2 * i₁.val =
        (r.val + 2 * i₁.val) % 2 ^ n + (2 ^ n - 2 * i₁.val) by omega]
    exact mod_add_sub_cancel r.isLt hlt1
  let d : ℕ := (i₁.val + 2 ^ (n - 1) - i₂.val) % 2 ^ (n - 1)
  have hd_lt : d < 2 ^ (n - 1) := Nat.mod_lt _ (Nat.two_pow_pos (n - 1))
  have harg2 (r : Fin (2 ^ n)) :
      ((e r).val + 2 ^ n - (2 * i₂.val) % 2 ^ n) % 2 ^ n = (r.val + 2 * d) % 2 ^ n := by
    have hlt1 : 2 * i₁.val < 2 ^ n := by have := i₁.isLt; omega
    have hlt2 : 2 * i₂.val < 2 ^ n := by have := i₂.isLt; omega
    have her : (e r).val = (r.val + 2 * i₁.val) % 2 ^ n := rfl
    rw [her, Nat.mod_eq_of_lt hlt2]
    have h2d : 2 * d = (2 * i₁.val + 2 ^ n - 2 * i₂.val) % 2 ^ n := by
      dsimp only [d]
      rw [hN2, show 2 * i₁.val + 2 * 2 ^ (n - 1) - 2 * i₂.val =
          2 * (i₁.val + 2 ^ (n - 1) - i₂.val) by omega, Nat.mul_mod_mul_left]
    rw [show (r.val + 2 * i₁.val) % 2 ^ n + 2 ^ n - 2 * i₂.val =
        (r.val + 2 * i₁.val) % 2 ^ n + (2 ^ n - 2 * i₂.val) by omega,
      mod_add_left_mod,
      show r.val + 2 * i₁.val + (2 ^ n - 2 * i₂.val) =
        r.val + (2 * i₁.val + 2 ^ n - 2 * i₂.val) by omega,
      ← mod_add_right_mod, ← h2d]
  simp_rw [harg1, harg2]
  rw [sum_fin_eq_sum_fin_of_le hM (fun r => c r * c ((r + 2 * d) % 2 ^ n))
    (fun r hr => by rw [hsupp r hr, zero_mul])]
  have hd_zero_iff : d = 0 ↔ i₁ = i₂ := by
    have hi1 := i₁.isLt
    have hi2 := i₂.isLt
    constructor
    · intro hd0
      have hdvd : 2 ^ (n - 1) ∣ i₁.val + 2 ^ (n - 1) - i₂.val :=
        Nat.dvd_of_mod_eq_zero hd0
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : q = 1 := by
        have hpos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
        rcases q with _ | _ | q'
        · simp at hq; omega
        · rfl
        · have : 2 * 2 ^ (n - 1) ≤ 2 ^ (n - 1) * (q' + 1 + 1) := by nlinarith
          omega
      rw [hq1, mul_one] at hq
      exact Fin.ext (by omega)
    · rintro rfl
      simp [d]
  by_cases hd0 : d = 0
  · have hi_eq : i₁ = i₂ := hd_zero_iff.mp hd0
    simp only [hd0, hi_eq, Nat.mul_zero, add_zero, ↓reduceIte]
    have hcongr : (∑ r : Fin (2 * K), c r.val * c (r.val % 2 ^ n)) =
        ∑ r : Fin (2 * K), c r.val * c (r.val + 2 * 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.mod_eq_of_lt (by omega), Nat.mul_zero, add_zero]
    rw [hcongr, hortho 0]
    simp
  · have hi_ne : i₁ ≠ i₂ := fun h => hd0 (hd_zero_iff.mpr h)
    simp only [hi_ne, ↓reduceIte]
    have hsplit (r : Fin (2 * K)) :
        c r.val * c ((r.val + 2 * d) % 2 ^ n) =
          c r.val * c (r.val + 2 * d) +
          (if 2 ^ n ≤ r.val + 2 * d then c r.val * c (r.val + 2 * d - 2 ^ n) else 0) := by
      by_cases hwrap : 2 ^ n ≤ r.val + 2 * d
      · have hmod : (r.val + 2 * d) % 2 ^ n = r.val + 2 * d - 2 ^ n := by
          have hlt : r.val + 2 * d - 2 ^ n < 2 ^ n := by omega
          conv_lhs => rw [show r.val + 2 * d = (r.val + 2 * d - 2 ^ n) + 2 ^ n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have hzero : c (r.val + 2 * d) = 0 := hsupp _ (by omega)
        simp [hwrap, hmod, hzero]
      · have hmod : (r.val + 2 * d) % 2 ^ n = r.val + 2 * d := Nat.mod_eq_of_lt (by omega)
        simp [hwrap, hmod]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ r : Fin (2 * K), c r.val * c (r.val + 2 * d)) = 0 := by
      rw [hortho d]; simp [hd0]
    have h2 : (∑ r : Fin (2 * K),
        if 2 ^ n ≤ r.val + 2 * d then c r.val * c (r.val + 2 * d - 2 ^ n) else 0) = 0 := by
      let d' : ℕ := 2 ^ (n - 1) - d
      have hd'_pos : d' ≠ 0 := by omega
      have h2d' : 2 * d' = 2 ^ n - 2 * d := by omega
      have hrew : (∑ r : Fin (2 * K),
          if 2 ^ n ≤ r.val + 2 * d then c r.val * c (r.val + 2 * d - 2 ^ n) else 0) =
          ∑ r' : Fin (2 * K), c r'.val * c (r'.val + 2 * d') := by
        rw [← Finset.sum_filter]
        have hR : (∑ r' : Fin (2 * K), c r'.val * c (r'.val + 2 * d')) =
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin (2 * K) => r'.val + 2 * d' < 2 * K),
              c r'.val * c (r'.val + 2 * d') := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r' _ => ?_
          by_cases h : r'.val + 2 * d' < 2 * K
          · simp [h]
          · have hz : c (r'.val + 2 * d') = 0 := hsupp _ (by omega)
            simp [h, hz]
        rw [hR]
        refine Finset.sum_nbij
          (fun r : Fin (2 * K) => (⟨r.val + 2 * d - 2 ^ n, by omega⟩ : Fin (2 * K)))
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            omega)
          (fun a ha b hb h => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have hv := congrArg Fin.val h
            dsimp at hv
            exact Fin.ext (by omega))
          (fun r' hr' => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
            refine ⟨⟨r'.val + 2 * d', hr'⟩, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            omega)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            dsimp only
            rw [show r.val + 2 * d - 2 ^ n + 2 * d' = r.val by omega, mul_comm])
      rw [hrew, hortho d']
      simp [hd'_pos]
    rw [h1, h2, add_zero]

private theorem highPass_shift_ortho_ext {K : ℕ} (w : WaveletFilter K) (s : ℕ) :
    ∑ l : Fin (2 * K), w.highPassExt l.val * w.highPassExt (l.val + 2 * s) =
      if s = 0 then 1 else 0 := by
  have hrev : (∑ l : Fin (2 * K), w.highPassExt l.val * w.highPassExt (l.val + 2 * s)) =
      ∑ l : Fin (2 * K), w.coeffExt l.val * w.coeffExt (l.val + 2 * s) := by
    let rev : Fin (2 * K) ≃ Fin (2 * K) :=
      { toFun := fun l => ⟨2 * K - 1 - l.val, by omega⟩
        invFun := fun l => ⟨2 * K - 1 - l.val, by omega⟩
        left_inv := fun l => Fin.ext (by dsimp; omega)
        right_inv := fun l => Fin.ext (by dsimp; omega) }
    rw [← Fintype.sum_equiv rev _ _ (fun _ => rfl)]
    have hterm (l : Fin (2 * K)) :
        w.highPassExt (rev l).val * w.highPassExt ((rev l).val + 2 * s) =
          if 2 * s ≤ l.val then w.coeffExt l.val * w.coeffExt (l.val - 2 * s) else 0 := by
      have hrv : (rev l).val = 2 * K - 1 - l.val := rfl
      rw [hrv, w.highPassExt_of_lt (by omega : 2 * K - 1 - l.val < 2 * K)]
      by_cases h : 2 * s ≤ l.val
      · have hlt : 2 * K - 1 - l.val + 2 * s < 2 * K := by omega
        rw [w.highPassExt_of_lt hlt, w.coeffExt_of_lt l.isLt,
          w.coeffExt_of_lt (by omega : l.val - 2 * s < 2 * K)]
        simp only [h, ↓reduceIte]
        have hsign : (-1 : ℝ) ^ (2 * K - 1 - l.val) *
            (-1 : ℝ) ^ (2 * K - 1 - l.val + 2 * s) = 1 := by
          rw [← pow_add, show (2 * K - 1 - l.val) + (2 * K - 1 - l.val + 2 * s) =
              2 * (2 * K - 1 - l.val + s) by omega, pow_mul]
          norm_num
        have hi1 : (⟨2 * K - 1 - (2 * K - 1 - l.val), by omega⟩ : Fin (2 * K)) = l :=
          Fin.ext (by dsimp; omega)
        have hi2 : (⟨2 * K - 1 - (2 * K - 1 - l.val + 2 * s), by omega⟩ : Fin (2 * K)) =
            ⟨l.val - 2 * s, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi1, hi2]
        calc (-1 : ℝ) ^ (2 * K - 1 - l.val) * w.coeffs l *
              ((-1 : ℝ) ^ (2 * K - 1 - l.val + 2 * s) * w.coeffs ⟨l.val - 2 * s, by omega⟩)
            = ((-1 : ℝ) ^ (2 * K - 1 - l.val) * (-1 : ℝ) ^ (2 * K - 1 - l.val + 2 * s)) *
              (w.coeffs l * w.coeffs ⟨l.val - 2 * s, by omega⟩) := by ring
          _ = w.coeffs l * w.coeffs ⟨l.val - 2 * s, by omega⟩ := by rw [hsign, one_mul]
      · have hge : 2 * K ≤ 2 * K - 1 - l.val + 2 * s := by omega
        rw [w.highPassExt_of_le hge, mul_zero]
        simp [h]
    simp_rw [hterm]
    have hR : (∑ l : Fin (2 * K), w.coeffExt l.val * w.coeffExt (l.val + 2 * s)) =
        ∑ l : Fin (2 * K),
          if l.val + 2 * s < 2 * K then w.coeffExt l.val * w.coeffExt (l.val + 2 * s) else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : l.val + 2 * s < 2 * K
      · simp [h]
      · have hz : w.coeffExt (l.val + 2 * s) = 0 := w.coeffExt_of_le (by omega)
        simp [h, hz]
    rw [hR, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij
      (fun l : Fin (2 * K) => (⟨l.val - 2 * s, by omega⟩ : Fin (2 * K)))
      (fun l hl => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        omega)
      (fun a ha b hb h => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun m hm => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨⟨m.val + 2 * s, hm⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega)
      (fun l hl => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        dsimp only
        rw [show l.val - 2 * s + 2 * s = l.val by omega, mul_comm])
  rw [hrev, w.shift_ortho_ext s]

private theorem lowPassMatrix_mul_conjTranspose {K : ℕ} (w : WaveletFilter K) {n : ℕ}
    (hn : 1 ≤ n) (hM : 2 * K ≤ 2 ^ n) :
    lowPassMatrix w n * (lowPassMatrix w n)ᴴ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_real :
      (∑ j : Fin (2 ^ n), lowPassMatrix w n i₁ j * (lowPassMatrix w n)ᴴ j i₂) =
        ((∑ j : Fin (2 ^ n),
          w.coeffExt ((j.val + 2 ^ n - (2 * i₁.val) % 2 ^ n) % 2 ^ n) *
          w.coeffExt ((j.val + 2 ^ n - (2 * i₂.val) % 2 ^ n) % 2 ^ n) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [conjTranspose_apply, lowPassMatrix_apply, Complex.conj_ofReal]
  rw [hsum_real, circ_shift_ortho_of_filter hn hM w.coeffExt
    (fun l hl => w.coeffExt_of_le hl) (fun s => w.shift_ortho_ext s) i₁ i₂]
  split_ifs <;> simp

private theorem highPassMatrix_mul_conjTranspose {K : ℕ} (w : WaveletFilter K) {n : ℕ}
    (hn : 1 ≤ n) (hM : 2 * K ≤ 2 ^ n) :
    highPassMatrix w n * (highPassMatrix w n)ᴴ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_real :
      (∑ j : Fin (2 ^ n), highPassMatrix w n i₁ j * (highPassMatrix w n)ᴴ j i₂) =
        ((∑ j : Fin (2 ^ n),
          w.highPassExt ((j.val + 2 ^ n - (2 * i₁.val) % 2 ^ n) % 2 ^ n) *
          w.highPassExt ((j.val + 2 ^ n - (2 * i₂.val) % 2 ^ n) % 2 ^ n) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [conjTranspose_apply, highPassMatrix_apply, Complex.conj_ofReal]
  rw [hsum_real, circ_shift_ortho_of_filter hn hM w.highPassExt
    (fun l hl => w.highPassExt_of_le hl) (fun s => highPass_shift_ortho_ext w s) i₁ i₂]
  split_ifs <;> simp

private theorem lowPassMatrix_mul_highPass_conjTranspose {K : ℕ} (w : WaveletFilter K) {n : ℕ}
    (hn : 1 ≤ n) (hM : 2 * K ≤ 2 ^ n) :
    lowPassMatrix w n * (highPassMatrix w n)ᴴ = 0 := by
  have hK := w.pos_index
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hN2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsum_real :
      (∑ j : Fin (2 ^ n), lowPassMatrix w n i₁ j * (highPassMatrix w n)ᴴ j i₂) =
        ((∑ j : Fin (2 ^ n),
          w.coeffExt ((j.val + 2 ^ n - (2 * i₁.val) % 2 ^ n) % 2 ^ n) *
          w.highPassExt ((j.val + 2 ^ n - (2 * i₂.val) % 2 ^ n) % 2 ^ n) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [conjTranspose_apply, lowPassMatrix_apply, highPassMatrix_apply, Complex.conj_ofReal]
  rw [hsum_real]
  suffices hzero : (∑ j : Fin (2 ^ n),
      w.coeffExt ((j.val + 2 ^ n - (2 * i₁.val) % 2 ^ n) % 2 ^ n) *
      w.highPassExt ((j.val + 2 ^ n - (2 * i₂.val) % 2 ^ n) % 2 ^ n)) = 0 by
    rw [hzero, Complex.ofReal_zero]
  let e := shiftEquiv (2 ^ n) (2 * i₁.val) hN
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  have harg1 (r : Fin (2 ^ n)) :
      ((e r).val + 2 ^ n - (2 * i₁.val) % 2 ^ n) % 2 ^ n = r.val := by
    have hlt1 : 2 * i₁.val < 2 ^ n := by have := i₁.isLt; omega
    have her : (e r).val = (r.val + 2 * i₁.val) % 2 ^ n := rfl
    rw [her, Nat.mod_eq_of_lt hlt1,
      show (r.val + 2 * i₁.val) % 2 ^ n + 2 ^ n - 2 * i₁.val =
        (r.val + 2 * i₁.val) % 2 ^ n + (2 ^ n - 2 * i₁.val) by omega]
    exact mod_add_sub_cancel r.isLt hlt1
  let d : ℕ := (i₁.val + 2 ^ (n - 1) - i₂.val) % 2 ^ (n - 1)
  have hd_lt : d < 2 ^ (n - 1) := Nat.mod_lt _ (Nat.two_pow_pos (n - 1))
  have harg2 (r : Fin (2 ^ n)) :
      ((e r).val + 2 ^ n - (2 * i₂.val) % 2 ^ n) % 2 ^ n = (r.val + 2 * d) % 2 ^ n := by
    have hlt1 : 2 * i₁.val < 2 ^ n := by have := i₁.isLt; omega
    have hlt2 : 2 * i₂.val < 2 ^ n := by have := i₂.isLt; omega
    have her : (e r).val = (r.val + 2 * i₁.val) % 2 ^ n := rfl
    rw [her, Nat.mod_eq_of_lt hlt2]
    have h2d : 2 * d = (2 * i₁.val + 2 ^ n - 2 * i₂.val) % 2 ^ n := by
      dsimp only [d]
      rw [hN2, show 2 * i₁.val + 2 * 2 ^ (n - 1) - 2 * i₂.val =
          2 * (i₁.val + 2 ^ (n - 1) - i₂.val) by omega, Nat.mul_mod_mul_left]
    rw [show (r.val + 2 * i₁.val) % 2 ^ n + 2 ^ n - 2 * i₂.val =
        (r.val + 2 * i₁.val) % 2 ^ n + (2 ^ n - 2 * i₂.val) by omega,
      mod_add_left_mod,
      show r.val + 2 * i₁.val + (2 ^ n - 2 * i₂.val) =
        r.val + (2 * i₁.val + 2 ^ n - 2 * i₂.val) by omega,
      ← mod_add_right_mod, ← h2d]
  simp_rw [harg1, harg2]
  -- Define sign-reversing involution `τ r = (2*K - 1 + (2^n - (r + 2*d) % 2^n)) % 2^n`
  let τFun : Fin (2 ^ n) → Fin (2 ^ n) := fun r =>
    ⟨(2 * K - 1 + (2 ^ n - (r.val + 2 * d) % 2 ^ n)) % 2 ^ n, Nat.mod_lt _ hN⟩
  have hτ_shift (r : Fin (2 ^ n)) :
      ((τFun r).val + 2 * d) % 2 ^ n = (2 * K - 1 + (2 ^ n - r.val)) % 2 ^ n := by
    set s := (r.val + 2 * d) % 2 ^ n with hs_def
    have hs_lt : s < 2 ^ n := Nat.mod_lt _ hN
    have hsr : (s + (2 ^ n - r.val)) % 2 ^ n = 2 * d := by
      rw [hs_def, mod_add_left_mod,
        show r.val + 2 * d + (2 ^ n - r.val) = 2 * d + 2 ^ n by have := r.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hstep : ((τFun r).val + 2 * d + s) % 2 ^ n =
        (2 * K - 1 + (2 ^ n - r.val) + s) % 2 ^ n := by
      have hτv : (τFun r).val = (2 * K - 1 + (2 ^ n - s)) % 2 ^ n := rfl
      rw [hτv, Nat.add_assoc, mod_add_left_mod, ← Nat.add_assoc,
        show 2 * K - 1 + (2 ^ n - s) + 2 * d + s = (2 * K - 1 + 2 * d) + 2 ^ n by omega,
        Nat.add_mod_right,
        show 2 * K - 1 + (2 ^ n - r.val) + s = (2 * K - 1) + (s + (2 ^ n - r.val)) by omega,
        ← hsr, mod_add_right_mod]
    exact mod_add_cancel hN hstep
  have hτ_inv : Function.Involutive τFun := by
    intro r
    apply Fin.ext
    dsimp only [τFun]
    have hsh := hτ_shift r
    dsimp only [τFun] at hsh
    rw [hsh]
    set t := (2 * K - 1 + (2 ^ n - r.val)) % 2 ^ n with ht_def
    have ht_lt : t < 2 ^ n := Nat.mod_lt _ hN
    have hstep : (2 * K - 1 + (2 ^ n - t) + t) % 2 ^ n = (r.val + t) % 2 ^ n := by
      rw [show 2 * K - 1 + (2 ^ n - t) + t = (2 * K - 1) + 2 ^ n by omega, Nat.add_mod_right,
        ht_def, mod_add_right_mod,
        show r.val + (2 * K - 1 + (2 ^ n - r.val)) = (2 * K - 1) + 2 ^ n by
          have := r.isLt; omega, Nat.add_mod_right]
    have hcan := mod_add_cancel hN hstep
    rwa [Nat.mod_eq_of_lt r.isLt] at hcan
  let f : Fin (2 ^ n) → ℝ := fun r => w.coeffExt r.val * w.highPassExt ((r.val + 2 * d) % 2 ^ n)
  have hneg (r : Fin (2 ^ n)) : f (τFun r) = -f r := by
    dsimp only [f]
    set s := (r.val + 2 * d) % 2 ^ n with hs_def
    have hs_lt : s < 2 ^ n := Nat.mod_lt _ hN
    by_cases hr : r.val < 2 * K
    · by_cases hs : s < 2 * K
      · have hτval : (τFun r).val = 2 * K - 1 - s := by
          dsimp only [τFun]
          rw [show 2 * K - 1 + (2 ^ n - s) = (2 * K - 1 - s) + 2 ^ n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hτs : ((τFun r).val + 2 * d) % 2 ^ n = 2 * K - 1 - r.val := by
          rw [hτ_shift r,
            show 2 * K - 1 + (2 ^ n - r.val) = (2 * K - 1 - r.val) + 2 ^ n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hτs, hτval, w.coeffExt_of_lt hr, w.highPassExt_of_lt hs,
          w.coeffExt_of_lt (by omega : 2 * K - 1 - s < 2 * K),
          w.highPassExt_of_lt (by omega : 2 * K - 1 - r.val < 2 * K)]
        have hidx : (⟨2 * K - 1 - (2 * K - 1 - r.val), by omega⟩ : Fin (2 * K)) = ⟨r.val, hr⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        have hpar : s % 2 = r.val % 2 := by
          rw [hs_def, mod_two_of_mod_two_pow hn, Nat.add_mod, Nat.mul_mod_right, add_zero,
            Nat.mod_mod]
        have hsign : (-1 : ℝ) ^ (2 * K - 1 - r.val) = -((-1 : ℝ) ^ s) := by
          have hsum_odd : (2 * K - 1 - r.val + s) % 2 = 1 := by omega
          have hpow_neg : (-1 : ℝ) ^ (2 * K - 1 - r.val) * (-1 : ℝ) ^ s = -1 := by
            rw [← pow_add, ← Nat.div_add_mod (2 * K - 1 - r.val + s) 2, hsum_odd, pow_add,
              pow_mul]
            norm_num
          have hsq : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : ℝ) ^ (2 * K - 1 - r.val)
              = (-1 : ℝ) ^ (2 * K - 1 - r.val) * ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) := by
                rw [hsq, mul_one]
            _ = ((-1 : ℝ) ^ (2 * K - 1 - r.val) * (-1 : ℝ) ^ s) * (-1 : ℝ) ^ s := by ring
            _ = -((-1 : ℝ) ^ s) := by rw [hpow_neg]; ring
        rw [hsign]
        ring
      · have hτge : 2 * K ≤ (τFun r).val := by
          dsimp only [τFun]
          have hlt_n : 2 * K - 1 + (2 ^ n - s) < 2 ^ n := by omega
          rw [Nat.mod_eq_of_lt hlt_n]
          omega
        rw [w.highPassExt_of_le (by omega : 2 * K ≤ s), w.coeffExt_of_le hτge, zero_mul, mul_zero,
          neg_zero]
    · have hτs_ge : 2 * K ≤ ((τFun r).val + 2 * d) % 2 ^ n := by
        rw [hτ_shift r]
        have hr_lt : r.val < 2 ^ n := r.isLt
        have hlt_n : 2 * K - 1 + (2 ^ n - r.val) < 2 ^ n := by omega
        rw [Nat.mod_eq_of_lt hlt_n]
        omega
      have hr0 : w.coeffExt r.val = 0 := w.coeffExt_of_le (by omega)
      rw [hr0, w.highPassExt_of_le hτs_ge, mul_zero, zero_mul, neg_zero]
  have hsum_eq : (∑ r : Fin (2 ^ n), f r) = ∑ r : Fin (2 ^ n), f (τFun r) :=
    (Fintype.sum_equiv (hτ_inv.toPerm τFun) _ _ (fun _ => rfl)).symm
  have hsum_neg : (∑ r : Fin (2 ^ n), f r) = -(∑ r : Fin (2 ^ n), f r) := by
    calc ∑ r, f r = ∑ r, f (τFun r) := hsum_eq
      _ = ∑ r, -f r := Finset.sum_congr rfl fun r _ => hneg r
      _ = -(∑ r, f r) := Finset.sum_neg_distrib (f := f)
  linarith

/-- **Unitarity of the single-level wavelet kernel matrix `W`** (Section 2.1, Eq. (2)):
for every orthogonal wavelet filter of order `M = 2K ≤ 2^n` (`n ≥ 1`), `W` is unitary. -/
theorem kernelMatrix_mem_unitaryGroup {K : ℕ} (w : WaveletFilter K) {n : ℕ}
    (hn : 1 ≤ n) (hM : 2 * K ≤ 2 ^ n) :
    kernelMatrix w n ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  have hN2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h1 : i₁.val < 2 ^ (n - 1) <;> by_cases h2 : i₂.val < 2 ^ (n - 1)
  · have hHH := congrFun (congrFun (lowPassMatrix_mul_conjTranspose w hn hM)
      ⟨i₁.val, h1⟩) ⟨i₂.val, h2⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at hHH
    have hsum : (∑ j : Fin (2 ^ n), kernelMatrix w n i₁ j * (kernelMatrix w n)ᴴ j i₂) =
        ∑ j : Fin (2 ^ n), lowPassMatrix w n ⟨i₁.val, h1⟩ j *
          (lowPassMatrix w n)ᴴ j ⟨i₂.val, h2⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, conjTranspose_apply, kernelMatrix_apply_lt w n i₁ j h1,
        kernelMatrix_apply_lt w n i₂ j h2]
    rw [hsum, hHH]
    have hiff : (⟨i₁.val, h1⟩ : Fin (2 ^ (n - 1))) = ⟨i₂.val, h2⟩ ↔ i₁ = i₂ := by
      simp [Fin.ext_iff]
    rw [if_congr hiff rfl rfl]
  · have hHG := congrFun (congrFun (lowPassMatrix_mul_highPass_conjTranspose w hn hM)
      ⟨i₁.val, h1⟩) ⟨i₂.val - 2 ^ (n - 1), by have := i₂.isLt; omega⟩
    rw [Matrix.mul_apply, Matrix.zero_apply] at hHG
    have hsum : (∑ j : Fin (2 ^ n), kernelMatrix w n i₁ j * (kernelMatrix w n)ᴴ j i₂) =
        ∑ j : Fin (2 ^ n), lowPassMatrix w n ⟨i₁.val, h1⟩ j *
          (highPassMatrix w n)ᴴ j ⟨i₂.val - 2 ^ (n - 1), by have := i₂.isLt; omega⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, conjTranspose_apply, kernelMatrix_apply_lt w n i₁ j h1,
        kernelMatrix_apply_ge w hn i₂ j (by omega)]
    have hne : i₁ ≠ i₂ := fun h => h2 (h ▸ h1)
    rw [hsum, hHG]; simp [hne]
  · have hGH := congrFun (congrFun (congrArg Matrix.conjTranspose
      (lowPassMatrix_mul_highPass_conjTranspose w hn hM))
      ⟨i₁.val - 2 ^ (n - 1), by have := i₁.isLt; omega⟩) ⟨i₂.val, h2⟩
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.mul_apply, Matrix.zero_apply] at hGH
    have hsum : (∑ j : Fin (2 ^ n), kernelMatrix w n i₁ j * (kernelMatrix w n)ᴴ j i₂) =
        ∑ j : Fin (2 ^ n), highPassMatrix w n ⟨i₁.val - 2 ^ (n - 1), by have := i₁.isLt; omega⟩ j *
          (lowPassMatrix w n)ᴴ j ⟨i₂.val, h2⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, conjTranspose_apply, kernelMatrix_apply_ge w hn i₁ j (by omega),
        kernelMatrix_apply_lt w n i₂ j h2]
    have hne : i₁ ≠ i₂ := fun h => h1 (h ▸ h2)
    rw [hsum, hGH]; simp [hne]
  · have hGG := congrFun (congrFun (highPassMatrix_mul_conjTranspose w hn hM)
      ⟨i₁.val - 2 ^ (n - 1), by have := i₁.isLt; omega⟩)
      ⟨i₂.val - 2 ^ (n - 1), by have := i₂.isLt; omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at hGG
    have hsum : (∑ j : Fin (2 ^ n), kernelMatrix w n i₁ j * (kernelMatrix w n)ᴴ j i₂) =
        ∑ j : Fin (2 ^ n), highPassMatrix w n ⟨i₁.val - 2 ^ (n - 1), by have := i₁.isLt; omega⟩ j *
          (highPassMatrix w n)ᴴ j ⟨i₂.val - 2 ^ (n - 1), by have := i₂.isLt; omega⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, conjTranspose_apply, kernelMatrix_apply_ge w hn i₁ j (by omega),
        kernelMatrix_apply_ge w hn i₂ j (by omega)]
    rw [hsum, hGG]
    have hiff : (⟨i₁.val - 2 ^ (n - 1), by have := i₁.isLt; omega⟩ : Fin (2 ^ (n - 1))) =
        ⟨i₂.val - 2 ^ (n - 1), by have := i₂.isLt; omega⟩ ↔ i₁ = i₂ := by
      simp only [Fin.ext_iff]; omega
    rw [if_congr hiff rfl rfl]

/-! ### Modified kernel matrix `U`, repaired Eq. (8), and Section 2.1 counterexamples -/

/-- Explicit entry formula for `G' = (S_{n-1}^↓)^{K-1} G` (repaired version of line 310):
`G'_{i, j} = g_{(j + 2K - 2 - 2i) mod 2^n} = (-1)^{ℓ + 1} h_ℓ` where `ℓ = (2i + 1 - j) mod 2^n`
when `ℓ < 2K` (and `0` otherwise). -/
theorem modifiedHighPass_apply {K : ℕ} (w : WaveletFilter K) {n : ℕ}
    (hn : 1 ≤ n) (hM : 2 * K ≤ 2 ^ n) (i : Fin (2 ^ (n - 1))) (j : Fin (2 ^ n)) :
    modifiedHighPass w n i j =
      let idx := (2 * i.val + 1 + 2 ^ n - j.val) % 2 ^ n
      if h : idx < 2 * K then
        (((-1 : ℝ) ^ (idx + 1) * w.coeffs ⟨idx, h⟩ : ℝ) : ℂ)
      else 0 := by
  have hK := w.pos_index
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hN2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hNhalf : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
  rw [modifiedHighPass_eq, Matrix.mul_apply]
  let e := shiftEquiv (2 ^ (n - 1)) (K - 1) hNhalf
  rw [Finset.sum_eq_single (e.symm i)]
  · rw [downshiftPowMatrix_apply, highPassMatrix_apply]
    have hi : i.val = ((e.symm i).val + (K - 1)) % 2 ^ (n - 1) :=
      (shiftEquiv_eq_iff (2 ^ (n - 1)) (K - 1) hNhalf i (e.symm i)).mp (e.apply_symm_apply i).symm
    rw [show (if i.val = ((e.symm i).val + (K - 1)) % 2 ^ (n - 1) then (1 : ℂ) else 0) = 1 by
      simp [hi], one_mul]
    set k := (e.symm i).val
    have hk_lt : k < 2 ^ (n - 1) := (e.symm i).isLt
    have h2k_lt : 2 * k < 2 ^ n := by omega
    set u := (j.val + 2 ^ n - (2 * k) % 2 ^ n) % 2 ^ n with hu_def
    set idx := (2 * i.val + 1 + 2 ^ n - j.val) % 2 ^ n with hidx_def
    have h2i_mod : (2 * k + (2 * K - 2)) % 2 ^ n = 2 * i.val := by
      have hhi : i.val = (k + (K - 1)) % 2 ^ (n - 1) := hi
      rw [hhi, hN2, show 2 * k + (2 * K - 2) = 2 * (k + (K - 1)) by omega, Nat.mul_mod_mul_left]
    have hu_plus_idx : (u + idx) % 2 ^ n = 2 * K - 1 := by
      have h1 : (u + 2 * k) % 2 ^ n = j.val := by
        rw [hu_def, Nat.mod_eq_of_lt h2k_lt,
          show j.val + 2 ^ n - 2 * k = j.val + (2 ^ n - 2 * k) by omega]
        exact mod_sub_add_cancel j.isLt h2k_lt
      have h2 : (idx + j.val) % 2 ^ n = (2 * i.val + 1) % 2 ^ n := by
        rw [hidx_def, mod_add_left_mod,
          show 2 * i.val + 1 + 2 ^ n - j.val + j.val = (2 * i.val + 1) + 2 ^ n by
            have := j.isLt; omega, Nat.add_mod_right]
      have hsum : (u + idx + (2 * k + j.val)) % 2 ^ n =
          ((2 * K - 1) + (2 * k + j.val)) % 2 ^ n := by
        calc (u + idx + (2 * k + j.val)) % 2 ^ n
            = ((u + 2 * k) + (idx + j.val)) % 2 ^ n := by congr 1; omega
          _ = ((u + 2 * k) % 2 ^ n + (idx + j.val) % 2 ^ n) % 2 ^ n := Nat.add_mod _ _ _
          _ = (j.val + (2 * i.val + 1) % 2 ^ n) % 2 ^ n := by rw [h1, h2]
          _ = (j.val + (2 * i.val + 1)) % 2 ^ n := mod_add_right_mod _ _ _
          _ = (j.val + ((2 * k + (2 * K - 2)) % 2 ^ n + 1)) % 2 ^ n := by rw [h2i_mod]
          _ = (j.val + ((2 * k + (2 * K - 2)) % 2 ^ n + 1) % 2 ^ n) % 2 ^ n :=
              (mod_add_right_mod _ _ _).symm
          _ = (j.val + (2 * k + (2 * K - 2) + 1) % 2 ^ n) % 2 ^ n := by rw [mod_add_left_mod]
          _ = (j.val + (2 * k + (2 * K - 2) + 1)) % 2 ^ n := mod_add_right_mod _ _ _
          _ = ((2 * K - 1) + (2 * k + j.val)) % 2 ^ n := by congr 1; omega
      have hcan := mod_add_cancel hN hsum
      rwa [Nat.mod_eq_of_lt (by omega : 2 * K - 1 < 2 ^ n)] at hcan
    have hu_lt_N : u < 2 ^ n := Nat.mod_lt _ hN
    have hidx_lt_N : idx < 2 ^ n := Nat.mod_lt _ hN
    by_cases hidx : idx < 2 * K
    · have hu_eq : u = 2 * K - 1 - idx := by
        have hlt : u + idx < 2 ^ n := by
          by_contra hge
          have hmod : (u + idx) % 2 ^ n = u + idx - 2 ^ n := by
            conv_lhs => rw [show u + idx = (u + idx - 2 ^ n) + 2 ^ n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [Nat.mod_eq_of_lt hlt] at hu_plus_idx
        omega
      have hu_lt : u < 2 * K := by omega
      rw [w.highPassExt_of_lt hu_lt]
      simp only [hidx, ↓reduceDIte]
      have harg : (⟨2 * K - 1 - u, by omega⟩ : Fin (2 * K)) = ⟨idx, hidx⟩ :=
        Fin.ext (by dsimp; omega)
      rw [harg]
      have hsign : (-1 : ℝ) ^ u = (-1 : ℝ) ^ (idx + 1) := by
        rw [hu_eq]
        have hpar : (2 * K - 1 - idx) % 2 = (idx + 1) % 2 := by omega
        rw [← Nat.div_add_mod (2 * K - 1 - idx) 2, ← Nat.div_add_mod (idx + 1) 2, hpar,
          pow_add, pow_add, pow_mul, pow_mul]
        norm_num
      rw [hsign]
    · have hu_ge : 2 * K ≤ u := by
        by_contra hlt
        have hge_n : 2 ^ n ≤ u + idx := by
          by_contra hlt_n
          have hlt' : u + idx < 2 ^ n := by omega
          rw [Nat.mod_eq_of_lt hlt'] at hu_plus_idx
          omega
        have hmod : (u + idx) % 2 ^ n = u + idx - 2 ^ n := by
          conv_lhs => rw [show u + idx = (u + idx - 2 ^ n) + 2 ^ n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [w.highPassExt_of_le hu_ge, Complex.ofReal_zero]
      simp [hidx]
  · intro r _ hr
    rw [downshiftPowMatrix_apply]
    have hne : i.val ≠ (r.val + (K - 1)) % 2 ^ (n - 1) := fun heq =>
      hr (e.symm_apply_eq.mpr ((shiftEquiv_eq_iff (2 ^ (n - 1)) (K - 1) hNhalf i r).mpr heq)).symm
    simp [hne]
  · simp

/-- **Counterexample to the off-by-1 index in line 310 of `main.tex`**
(`G'_{i, j} = (-1)^{2i+2-j} h_{2i+2-j}`):
for the Daubechies D4 wavelet (`M = 4, K = 2`) on `n = 3` qubits at `(i, j) = (0, 0)`,
the true entry of `G' = S_2^↓ G` is `+h_1 = (3+√3)/(4√2)` (matching Eq. (3)), whereas the
literal line-310 formula yields `+h_2 = (3-√3)/(4√2) ≠ +h_1`. -/
theorem modifiedHighPass_literal_formula_counterexample :
    modifiedHighPass daubechies4Filter 3 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
      (((-1 : ℝ) ^ (2 * 0 + 2 - 0) * daubechies4Filter.coeffs ⟨2, by decide⟩ : ℝ) : ℂ) := by
  rw [modifiedHighPass_apply daubechies4Filter (by decide) (by decide)]
  have hidx : (2 * 0 + 1 + 2 ^ 3 - 0) % 2 ^ 3 = 1 := by decide
  simp only [hidx, show (1 : ℕ) < 2 * 2 by decide, ↓reduceDIte]
  intro heq
  have hreal : (-1 : ℝ) ^ (1 + 1) * daubechies4Filter.coeffs ⟨1, by decide⟩ =
      (-1 : ℝ) ^ (2 * 0 + 2 - 0) * daubechies4Filter.coeffs ⟨2, by decide⟩ :=
    Complex.ofReal_injective heq
  have hc1 : daubechies4Filter.coeffs ⟨1, by decide⟩ = (3 + Real.sqrt 3) / (4 * Real.sqrt 2) :=
    daubechies4Filter_coeffs_1
  have hc2 : daubechies4Filter.coeffs ⟨2, by decide⟩ = (3 - Real.sqrt 3) / (4 * Real.sqrt 2) :=
    daubechies4Filter_coeffs_2
  rw [hc1, hc2] at hreal
  norm_num at hreal
  have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hpos2 : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
  have hmul : (3 + Real.sqrt 3) = (3 - Real.sqrt 3) := by
    have := congrArg (· * (4 * Real.sqrt 2)) hreal
    field_simp [ne_of_gt hpos2] at this
    linarith
  linarith

/-- **Repaired Eq. (8)**: `W = Λ_1(USHIFT_{n-1}) U`, where `USHIFT_{n-1} = (S_{n-1}^↑)^{K-1}`
inverts the `(K - 1)` downshifts applied to `G`. -/
theorem kernelMatrix_eq_ctrlOne_ushift_mul_modified {K : ℕ} (w : WaveletFilter K) (m : ℕ) :
    kernelMatrix w (m + 1) =
      ctrlOneBlock m (ushiftMatrix K m) * modifiedKernelMatrix w (m + 1) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < 2 ^ m
  · rw [kernelMatrix_apply_lt w (m + 1) i j (by simpa using hi)]
    rw [Finset.sum_eq_single i]
    · rw [ctrlOneBlock_apply]
      simp only [hi, ↓reduceDIte, ↓reduceIte, one_mul,
        modifiedKernelMatrix_apply_lt w (m + 1) i j (by simpa using hi)]
    · intro k _ hk
      rw [ctrlOneBlock_apply]
      simp [hi, Ne.symm hk]
    · simp
  · have hi_ge : 2 ^ m ≤ i.val := by omega
    rw [kernelMatrix_apply_ge w (by omega : 1 ≤ m + 1) i j (by simpa using hi_ge)]
    have hsplit : (∑ k : Fin (2 ^ (m + 1)),
        ctrlOneBlock m (ushiftMatrix K m) i k * modifiedKernelMatrix w (m + 1) k j) =
        ∑ r : Fin (2 ^ m),
          ushiftMatrix K m ⟨i.val - 2 ^ m, by have := i.isLt; omega⟩ r *
            modifiedHighPass w (m + 1) ⟨r.val, by simp [r.isLt]⟩ j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (2 ^ (m + 1)) => k.val < 2 ^ m)]
      have hfirst : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (m + 1)) => k.val < 2 ^ m),
          ctrlOneBlock m (ushiftMatrix K m) i k * modifiedKernelMatrix w (m + 1) k j) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [ctrlOneBlock_apply]
        simp [hi, hk]
      rw [hfirst, zero_add]
      refine Finset.sum_nbij
        (fun k : Fin (2 ^ (m + 1)) => (⟨k.val - 2 ^ m, by have := k.isLt; omega⟩ : Fin (2 ^ m)))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r _ => by
          refine ⟨⟨r.val + 2 ^ m, by have := r.isLt; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [ctrlOneBlock_apply]
          simp only [hi, hk, ↓reduceDIte,
            modifiedKernelMatrix_apply_ge w (by omega : 1 ≤ m + 1) k j (by simp; omega)]
          rfl)
    rw [hsplit]
    have hmul : ushiftMatrix K (m + 1 - 1) *
        (downshiftPowMatrix (m + 1 - 1) (K - 1) * highPassMatrix w (m + 1)) =
        highPassMatrix w (m + 1) := by
      rw [← Matrix.mul_assoc, ushiftMatrix_eq, upshiftPowMatrix_mul_downshiftPowMatrix,
        Matrix.one_mul]
    have hrow := congrFun (congrFun hmul ⟨i.val - 2 ^ (m + 1 - 1), by
      have := i.isLt; simp only [Nat.add_sub_cancel] at *; omega⟩) j
    rw [Matrix.mul_apply, ← modifiedHighPass_eq] at hrow
    rw [← hrow]
    refine Finset.sum_nbij
      (fun r : Fin (2 ^ m) => (⟨r.val, by simp [r.isLt]⟩ : Fin (2 ^ (m + 1 - 1))))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ => ⟨⟨r.val, by simp [r.isLt]⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
        Fin.ext rfl⟩)
      (fun r _ => by congr 1)

/-- **Counterexample to the literal `+` sign in Eq. (7) of `main.tex`**
(`USHIFT_n |j⟩ := |j + K - 1 mod 2^n⟩`): for Daubechies D4 (`M = 4, K = 2`) on `n = 3` qubits,
applying `Λ_1(literalUshiftMatrix 2 2)` to `U` shifts the lower half *down* again
(giving `(S_2^↓)^2 G ≠ G`) and does not recover `W`. -/
theorem literalUshift_eq8_counterexample :
    ctrlOneBlock 2 (literalUshiftMatrix 2 2) * modifiedKernelMatrix daubechies4Filter 3 ≠
      kernelMatrix daubechies4Filter 3 := by
  intro heq
  have h40 := congrFun (congrFun heq ⟨4, by decide⟩) ⟨0, by decide⟩
  have hRHS : kernelMatrix daubechies4Filter 3 ⟨4, by decide⟩ ⟨0, by decide⟩ =
      (daubechies4Filter.coeffs ⟨3, by decide⟩ : ℂ) := by
    rw [kernelMatrix_apply_ge daubechies4Filter (by decide) ⟨4, by decide⟩ ⟨0, by decide⟩
      (by decide), highPassMatrix_apply]
    have hmod : (0 + 2 ^ 3 - (2 * (4 - 2 ^ (3 - 1))) % 2 ^ 3) % 2 ^ 3 = 0 := by decide
    change (daubechies4Filter.highPassExt ((0 + 2 ^ 3 - (2 * (4 - 2 ^ (3 - 1))) % 2 ^ 3) % 2 ^ 3) :
      ℂ) = _
    rw [hmod, daubechies4Filter.highPassExt_of_lt (by decide : 0 < 2 * 2)]
    simp
  have hLHS : (ctrlOneBlock 2 (literalUshiftMatrix 2 2) *
      modifiedKernelMatrix daubechies4Filter 3) ⟨4, by decide⟩ ⟨0, by decide⟩ = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨7, by decide⟩ : Fin (2 ^ 3))]
    · rw [ctrlOneBlock_apply]
      have h4not : ¬ ((4 : ℕ) < 2 ^ 2) := by decide
      have h7not : ¬ ((7 : ℕ) < 2 ^ 2) := by decide
      simp only [h4not, h7not, ↓reduceDIte, literalUshiftMatrix_eq, downshiftPowMatrix_apply]
      rw [modifiedKernelMatrix_apply_ge daubechies4Filter (by decide) ⟨7, by decide⟩ ⟨0, by decide⟩
        (by decide), modifiedHighPass_apply daubechies4Filter (by decide) (by decide)]
      simp
    · intro k _ hk
      rw [ctrlOneBlock_apply]
      have h4not : ¬ ((4 : ℕ) < 2 ^ 2) := by decide
      simp only [h4not, ↓reduceDIte]
      by_cases hk4 : k.val < 2 ^ 2
      · simp only [hk4, ↓reduceDIte, zero_mul]
      · simp only [hk4, ↓reduceDIte, literalUshiftMatrix_eq, downshiftPowMatrix_apply]
        have hne : (4 - 2 ^ 2) ≠ ((k.val - 2 ^ 2) + (2 - 1)) % 2 ^ 2 := by
          have hklt := k.isLt
          have hkne : k.val ≠ 7 := fun h => hk (Fin.ext h)
          omega
        simp only [hne, ↓reduceIte, zero_mul]
    · simp
  rw [hLHS, hRHS] at h40
  have hc3 : (0 : ℝ) = daubechies4Filter.coeffs ⟨3, by decide⟩ :=
    Complex.ofReal_injective h40
  rw [show daubechies4Filter.coeffs ⟨3, by decide⟩ = (1 - Real.sqrt 3) / (4 * Real.sqrt 2) from
    daubechies4Filter_coeffs_3] at hc3
  have hpos : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
  have h1 : 1 - Real.sqrt 3 = 0 := by
    have := congrArg (· * (4 * Real.sqrt 2)) hc3
    field_simp [ne_of_gt hpos] at this
    linarith
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem ctrlOneBlock_mem_unitaryGroup {k : ℕ} {V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hV : V ∈ unitaryGroup (Fin (2 ^ k)) ℂ) :
    ctrlOneBlock k V ∈ unitaryGroup (Fin (2 ^ (k + 1))) ℂ := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hVV : V * Vᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at hV; exact hV
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val < 2 ^ k
  · rw [Finset.sum_eq_single i]
    · rw [ctrlOneBlock_apply, conjTranspose_apply, ctrlOneBlock_apply]
      simp only [hi, ↓reduceDIte, ↓reduceIte, one_mul]
      by_cases hj : j.val < 2 ^ k
      · simp only [hj, ↓reduceDIte]; by_cases hij : i = j <;> simp [hij, eq_comm]
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [hj, hne]
    · intro r _ hr
      rw [ctrlOneBlock_apply]
      simp [hi, Ne.symm hr]
    · simp
  · by_cases hj : j.val < 2 ^ k
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [ctrlOneBlock_apply, conjTranspose_apply, ctrlOneBlock_apply]
      simp only [hi, hj, ↓reduceDIte]
      by_cases hr : r.val < 2 ^ k
      · simp [hr]
      · have hne' : j ≠ r := fun h => hr (h ▸ hj)
        simp [hne']
    · have hsum : (∑ r : Fin (2 ^ (k + 1)),
          ctrlOneBlock k V i r * (ctrlOneBlock k V)ᴴ r j) =
          ∑ r : Fin (2 ^ k),
            V ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩ r *
              Vᴴ r ⟨j.val - 2 ^ k, by have := j.isLt; omega⟩ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun r : Fin (2 ^ (k + 1)) => r.val < 2 ^ k)]
        have h0 : (∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) => r.val < 2 ^ k),
            ctrlOneBlock k V i r * (ctrlOneBlock k V)ᴴ r j) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rw [ctrlOneBlock_apply]
          simp [hi, hr]
        rw [h0, zero_add]
        refine Finset.sum_nbij
          (fun r : Fin (2 ^ (k + 1)) => (⟨r.val - 2 ^ k, by have := r.isLt; omega⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r _ => ⟨⟨r.val + 2 ^ k, by have := r.isLt; omega⟩,
            by simp, Fin.ext (by dsimp; omega)⟩)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            rw [ctrlOneBlock_apply, conjTranspose_apply, ctrlOneBlock_apply, conjTranspose_apply]
            simp [hi, hr, hj])
      rw [hsum, ← Matrix.mul_apply, hVV, Matrix.one_apply]
      have hiff : (⟨i.val - 2 ^ k, by have := i.isLt; omega⟩ : Fin (2 ^ k)) =
          ⟨j.val - 2 ^ k, by have := j.isLt; omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      rw [if_congr hiff rfl rfl]

/-- Unitarity of the modified kernel matrix `U = [H; G']` (Section 2.1, Eq. (6)). -/
theorem modifiedKernelMatrix_mem_unitaryGroup {K : ℕ} (w : WaveletFilter K) {n : ℕ}
    (hn : 1 ≤ n) (hM : 2 * K ≤ 2 ^ n) :
    modifiedKernelMatrix w n ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hW := kernelMatrix_mem_unitaryGroup w hn hM
  have hC := ctrlOneBlock_mem_unitaryGroup (ushiftMatrix_mem_unitaryGroup K m)
  have hEq := kernelMatrix_eq_ctrlOne_ushift_mul_modified w m
  have hU : modifiedKernelMatrix w (m + 1) =
      (ctrlOneBlock m (ushiftMatrix K m))ᴴ * kernelMatrix w (m + 1) := by
    rw [hEq, ← Matrix.mul_assoc]
    have hmul : (ctrlOneBlock m (ushiftMatrix K m))ᴴ * ctrlOneBlock m (ushiftMatrix K m) = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').mp hC
      rwa [star_eq_conjTranspose] at this
    rw [hmul, one_mul]
  rw [hU]
  have hCh : (ctrlOneBlock m (ushiftMatrix K m))ᴴ ∈ unitaryGroup (Fin (2 ^ (m + 1))) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hC
  exact Submonoid.mul_mem _ hCh hW

/-! ### Permutation matrices `P_ℓ`, LCU unitaries `U_ℓ`, and Eq. (9) decomposition -/

/-- Explicit permutation equivalence on `Fin (2^n)` implementing `P_ℓ` (Eqs. (10) and (17)). -/
def permEllEquiv (n l : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin (2 ^ n)) where
  toFun j :=
    let N := 2 ^ n
    let half := 2 ^ (n - 1)
    if j.val % 2 = l % 2 then
      ⟨((j.val + (N - l % N)) % N) / 2, by
        have hN2 : N = 2 * half := by
          dsimp [N, half]; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        have hlt : (j.val + (N - l % N)) % N < N := Nat.mod_lt _ (Nat.two_pow_pos n)
        omega⟩
    else
      ⟨half + ((j.val + l + N - 1) % N) / 2, by
        have hN2 : N = 2 * half := by
          dsimp [N, half]; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        have hlt : (j.val + l + N - 1) % N < N := Nat.mod_lt _ (Nat.two_pow_pos n)
        omega⟩
  invFun i :=
    let N := 2 ^ n
    let half := 2 ^ (n - 1)
    if i.val < half then
      ⟨(2 * i.val + l) % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    else
      ⟨(2 * (i.val - half) + 1 + (N - l % N)) % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  left_inv j := by
    have hN : 0 < 2 ^ n := Nat.two_pow_pos n
    have hN2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hlm : l % 2 ^ n < 2 ^ n := Nat.mod_lt l hN
    have hlm2 : (l % 2 ^ n) % 2 = l % 2 := mod_two_of_mod_two_pow hn
    dsimp only
    by_cases hpar : j.val % 2 = l % 2
    · simp only [hpar, ↓reduceIte]
      have hlt_half : ((j.val + (2 ^ n - l % 2 ^ n)) % 2 ^ n) / 2 < 2 ^ (n - 1) := by
        have := Nat.mod_lt (j.val + (2 ^ n - l % 2 ^ n)) hN; omega
      simp only [hlt_half, ↓reduceIte]
      apply Fin.ext; dsimp only
      have hev : ((j.val + (2 ^ n - l % 2 ^ n)) % 2 ^ n) % 2 = 0 := by
        rw [mod_two_of_mod_two_pow hn]; omega
      have h2div : 2 * (((j.val + (2 ^ n - l % 2 ^ n)) % 2 ^ n) / 2) =
          (j.val + (2 ^ n - l % 2 ^ n)) % 2 ^ n := by omega
      rw [h2div, ← mod_add_right_mod _ _ l]
      exact mod_sub_add_cancel j.isLt hlm
    · simp only [hpar, ↓reduceIte]
      have hge_half : ¬ (2 ^ (n - 1) + ((j.val + l + 2 ^ n - 1) % 2 ^ n) / 2 < 2 ^ (n - 1)) := by
        omega
      simp only [hge_half, ↓reduceIte, Nat.add_sub_cancel_left]
      apply Fin.ext; dsimp only
      have hev : ((j.val + l + 2 ^ n - 1) % 2 ^ n) % 2 = 0 := by
        rw [mod_two_of_mod_two_pow hn]; omega
      have h2div : 2 * (((j.val + l + 2 ^ n - 1) % 2 ^ n) / 2) =
          (j.val + l + 2 ^ n - 1) % 2 ^ n := by omega
      rw [h2div]
      calc ((j.val + l + 2 ^ n - 1) % 2 ^ n + 1 + (2 ^ n - l % 2 ^ n)) % 2 ^ n
          = (((j.val + l + 2 ^ n - 1) % 2 ^ n + 1) % 2 ^ n + (2 ^ n - l % 2 ^ n)) % 2 ^ n :=
            (mod_add_left_mod _ _ _).symm
        _ = ((j.val + l + 2 ^ n - 1 + 1) % 2 ^ n + (2 ^ n - l % 2 ^ n)) % 2 ^ n := by
            conv_lhs => arg 1; arg 1; rw [mod_add_left_mod]
        _ = ((j.val + l + 2 ^ n) % 2 ^ n + (2 ^ n - l % 2 ^ n)) % 2 ^ n := by
            rw [show j.val + l + 2 ^ n - 1 + 1 = j.val + l + 2 ^ n by omega]
        _ = ((j.val + l) % 2 ^ n + (2 ^ n - l % 2 ^ n)) % 2 ^ n := by rw [Nat.add_mod_right]
        _ = ((j.val + l % 2 ^ n) % 2 ^ n + (2 ^ n - l % 2 ^ n)) % 2 ^ n := by
            rw [mod_add_right_mod]
        _ = j.val := mod_add_sub_cancel j.isLt hlm
  right_inv i := by
    have hN : 0 < 2 ^ n := Nat.two_pow_pos n
    have hN2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hlm : l % 2 ^ n < 2 ^ n := Nat.mod_lt l hN
    have hlm2 : (l % 2 ^ n) % 2 = l % 2 := mod_two_of_mod_two_pow hn
    dsimp only
    by_cases hi : i.val < 2 ^ (n - 1)
    · simp only [hi, ↓reduceIte]
      have hpar : ((2 * i.val + l) % 2 ^ n) % 2 = l % 2 := by
        rw [mod_two_of_mod_two_pow hn]; omega
      simp only [hpar, ↓reduceIte]
      apply Fin.ext; dsimp only
      have hback : ((2 * i.val + l) % 2 ^ n + (2 ^ n - l % 2 ^ n)) % 2 ^ n = 2 * i.val := by
        rw [← mod_add_right_mod (2 ^ n) (2 * i.val) l]
        exact mod_add_sub_cancel (by omega) hlm
      rw [hback]; omega
    · simp only [hi, ↓reduceIte]
      have hpar : ¬ (((2 * (i.val - 2 ^ (n - 1)) + 1 + (2 ^ n - l % 2 ^ n)) % 2 ^ n) % 2 =
          l % 2) := by
        rw [mod_two_of_mod_two_pow hn]; omega
      simp only [hpar, ↓reduceIte]
      apply Fin.ext; dsimp only
      set r := i.val - 2 ^ (n - 1)
      have hr : 2 * r < 2 ^ n := by have := i.isLt; omega
      have hr1 : 2 * r + 1 < 2 ^ n := by omega
      have hback : ((2 * r + 1 + (2 ^ n - l % 2 ^ n)) % 2 ^ n + l + 2 ^ n - 1) % 2 ^ n =
          2 * r := by
        have hstep : ((2 * r + 1 + (2 ^ n - l % 2 ^ n)) % 2 ^ n + l) % 2 ^ n = 2 * r + 1 := by
          rw [← mod_add_right_mod (2 ^ n) _ l]
          exact mod_sub_add_cancel hr1 hlm
        have hadd1 : (((2 * r + 1 + (2 ^ n - l % 2 ^ n)) % 2 ^ n + l + 2 ^ n - 1) + 1) % 2 ^ n =
            (2 * r + 1) % 2 ^ n := by
          rw [show (2 * r + 1 + (2 ^ n - l % 2 ^ n)) % 2 ^ n + l + 2 ^ n - 1 + 1 =
            ((2 * r + 1 + (2 ^ n - l % 2 ^ n)) % 2 ^ n + l) + 2 ^ n by omega,
            Nat.add_mod_right, hstep, Nat.mod_eq_of_lt hr1]
        have hcan := mod_add_cancel hN hadd1
        rwa [Nat.mod_eq_of_lt hr] at hcan
      rw [hback]; omega

private theorem permMatrixEll_eq_ite_equiv (n l : ℕ) (hn : 1 ≤ n) (i j : Fin (2 ^ n)) :
    permMatrixEll n l i j = if i = permEllEquiv n l hn j then 1 else 0 := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hiff : i = permEllEquiv n l hn j ↔ (permEllEquiv n l hn).symm i = j :=
    (Equiv.symm_apply_eq (permEllEquiv n l hn)).symm
  rw [if_congr hiff rfl rfl]
  by_cases hi : i.val < 2 ^ (n - 1)
  · rw [permMatrixEll_apply_lt n l i j hi]
    have heq : j.val = (2 * i.val + l) % 2 ^ n ↔ (permEllEquiv n l hn).symm i = j := by
      simp only [permEllEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceIte, Fin.ext_iff, eq_comm]
    rw [if_congr heq rfl rfl]
  · rw [permMatrixEll_apply_ge n l i j (by omega)]
    have heq : (j.val + l) % 2 ^ n = (2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n ↔
        (permEllEquiv n l hn).symm i = j := by
      simp only [permEllEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceIte]
      let e := shiftEquiv (2 ^ n) l hN
      have h1 : (⟨(2 * (i.val - 2 ^ (n - 1)) + 1 + (2 ^ n - l % 2 ^ n)) % 2 ^ n,
          Nat.mod_lt _ hN⟩ : Fin (2 ^ n)) =
          e.symm ⟨(2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n, Nat.mod_lt _ hN⟩ := by
        apply Fin.ext; dsimp [e, shiftEquiv]
        exact (mod_add_left_mod _ _ _).symm
      rw [h1, Equiv.symm_apply_eq, Fin.ext_iff, eq_comm]
      rfl
    rw [if_congr heq rfl rfl]

/-- Unitarity of the permutation matrix `P_ℓ` (Eq. (10)). -/
theorem permMatrixEll_mem_unitaryGroup (n l : ℕ) (hn : 1 ≤ n) :
    permMatrixEll n l ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let e := permEllEquiv n l hn
  rw [Finset.sum_eq_single (e.symm i)]
  · rw [permMatrixEll_eq_ite_equiv n l hn, conjTranspose_apply, permMatrixEll_eq_ite_equiv n l hn]
    have hi : permEllEquiv n l hn (e.symm i) = i := e.apply_symm_apply i
    rw [hi]
    simp only [↓reduceIte, one_mul]
    by_cases h : j = i
    · subst h; simp
    · have hne : i ≠ j := Ne.symm h
      simp [h, hne]
  · intro k _ hk
    rw [permMatrixEll_eq_ite_equiv n l hn]
    have hne : i ≠ permEllEquiv n l hn k := fun h => hk ((e.symm_apply_eq.mpr h).symm)
    simp [hne]
  · simp

/-- **Eq. (17)**: explicit basis-state action of `P_ℓ`:
`P_ℓ |j⟩ = |(j - ℓ mod N)/2⟩` when `j` and `ℓ` have the same parity, and
`P_ℓ |j⟩ = |N/2 + (j + ℓ - 1 mod N)/2⟩` when `j` and `ℓ` have opposite parity. -/
theorem permMatrixEll_mulVec_single (n l : ℕ) (hn : 1 ≤ n) (j : Fin (2 ^ n)) :
    permMatrixEll n l *ᵥ Pi.single j (1 : ℂ) = Pi.single (permEllEquiv n l hn j) 1 := by
  ext i
  rw [mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [permMatrixEll_eq_ite_equiv n l hn, Pi.single_apply, Pi.single_apply]
    simp
  · intro k _ hk; simp [hk]
  · simp

theorem pauliZTop_mem_unitaryGroup (n : ℕ) :
    pauliZTop n ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [pauliZTop_apply, conjTranspose_apply, pauliZTop_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · have hne : j ≠ i := Ne.symm h
      simp [h, hne]
  · intro k _ hk
    rw [pauliZTop_apply]
    simp [Ne.symm hk]
  · simp

/-- Unitarity of each LCU summand `U_ℓ` (Eq. (9)). -/
theorem lcuUnitary_mem_unitaryGroup (n l : ℕ) (hn : 1 ≤ n) :
    lcuUnitary n l ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  by_cases h : l % 2 = 1
  · rw [lcuUnitary_odd n l h]
    exact permMatrixEll_mem_unitaryGroup n l hn
  · rw [lcuUnitary_even n l (by omega)]
    exact Submonoid.mul_mem _ (pauliZTop_mem_unitaryGroup n) (permMatrixEll_mem_unitaryGroup n l hn)

/-- Entry formula for `U_ℓ`: equals `P_ℓ` on the upper half, and `(-1)^{ℓ+1} P_ℓ` on the lower
half. -/
theorem lcuUnitary_apply (n l : ℕ) (i j : Fin (2 ^ n)) :
    lcuUnitary n l i j =
      (if i.val < 2 ^ (n - 1) then (1 : ℂ) else if l % 2 = 1 then 1 else -1) *
        permMatrixEll n l i j := by
  by_cases hodd : l % 2 = 1
  · rw [lcuUnitary_odd n l hodd]; split_ifs <;> simp
  · rw [lcuUnitary_even n l (by omega), Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [pauliZTop_apply]
      by_cases hi : i.val < 2 ^ (n - 1) <;> simp [hi, hodd]
    · intro k _ hk
      rw [pauliZTop_apply]
      simp [Ne.symm hk]
    · simp

/-- **LCU decomposition of `U` (Eq. (9) of `main.tex`)**:
for any orthogonal wavelet filter of order `M = 2K ≤ 2^n` (`n ≥ 1`),
`U = ∑_{ℓ=0}^{M-1} h_ℓ U_ℓ`. -/
theorem modifiedKernelMatrix_eq_lcu {K : ℕ} (w : WaveletFilter K) {n : ℕ}
    (hn : 1 ≤ n) (hM : 2 * K ≤ 2 ^ n) :
    modifiedKernelMatrix w n = ∑ l : Fin (2 * K), (w.coeffs l : ℂ) • lcuUnitary n l.val := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hN2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, lcuUnitary_apply]
  by_cases hi : i.val < 2 ^ (n - 1)
  · rw [modifiedKernelMatrix_apply_lt w n i j hi, lowPassMatrix_apply]
    have h2i_lt : 2 * i.val < 2 ^ n := by omega
    set r := (j.val + 2 ^ n - (2 * i.val) % 2 ^ n) % 2 ^ n with hr_def
    have hr_iff (l : Fin (2 * K)) : j.val = (2 * i.val + l.val) % 2 ^ n ↔ l.val = r := by
      have hmod2i : (2 * i.val) % 2 ^ n = 2 * i.val := Nat.mod_eq_of_lt h2i_lt
      constructor
      · intro hj
        rw [hr_def, hmod2i, hj,
          show (2 * i.val + l.val) % 2 ^ n + 2 ^ n - 2 * i.val =
            (l.val + 2 * i.val) % 2 ^ n + (2 ^ n - 2 * i.val) by
            rw [Nat.add_comm (2 * i.val) l.val]; omega]
        exact (mod_add_sub_cancel (by omega) h2i_lt).symm
      · intro hl
        rw [hl, hr_def, hmod2i,
          show j.val + 2 ^ n - 2 * i.val = j.val + (2 ^ n - 2 * i.val) by omega,
          Nat.add_comm (2 * i.val)]
        exact (mod_sub_add_cancel j.isLt h2i_lt).symm
    by_cases hr : r < 2 * K
    · rw [w.coeffExt_of_lt hr, Finset.sum_eq_single ⟨r, hr⟩]
      · simp [hi, permMatrixEll_apply_lt n r i j hi, (hr_iff ⟨r, hr⟩).mpr rfl]
      · intro l _ hl
        have hne : j.val ≠ (2 * i.val + l.val) % 2 ^ n :=
          fun h => hl (Fin.ext ((hr_iff l).mp h))
        simp [hi, permMatrixEll_apply_lt n l.val i j hi, hne]
      · simp
    · rw [w.coeffExt_of_le (by omega), Complex.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : j.val ≠ (2 * i.val + l.val) % 2 ^ n := by
        intro h; have := (hr_iff l).mp h; omega
      simp [hi, permMatrixEll_apply_lt n l.val i j hi, hne]
  · have hi_ge : 2 ^ (n - 1) ≤ i.val := by omega
    rw [modifiedKernelMatrix_apply_ge w hn i j hi_ge,
      modifiedHighPass_apply w hn hM ⟨i.val - 2 ^ (n - 1), by have := i.isLt; omega⟩ j]
    dsimp only
    set idx := (2 * (i.val - 2 ^ (n - 1)) + 1 + 2 ^ n - j.val) % 2 ^ n with hidx_def
    have hidx_iff (l : Fin (2 * K)) :
        (j.val + l.val) % 2 ^ n = (2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n ↔ l.val = idx := by
      have hl_lt : l.val < 2 ^ n := by omega
      constructor
      · intro h
        have hstep : ((j.val + l.val) % 2 ^ n + (2 ^ n - j.val)) % 2 ^ n =
            ((2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n + (2 ^ n - j.val)) % 2 ^ n := by rw [h]
        rw [Nat.add_comm j.val l.val, mod_add_sub_cancel hl_lt j.isLt, mod_add_left_mod] at hstep
        rw [hstep, hidx_def]
        congr 2; have := j.isLt; omega
      · intro hl
        rw [hl, hidx_def, mod_add_right_mod,
          show j.val + (2 * (i.val - 2 ^ (n - 1)) + 1 + 2 ^ n - j.val) =
            (2 * (i.val - 2 ^ (n - 1)) + 1) + 2 ^ n by have := j.isLt; omega,
          Nat.add_mod_right]
    by_cases hidx : idx < 2 * K
    · simp only [hidx, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨idx, hidx⟩]
      · rw [permMatrixEll_apply_ge n idx i j hi_ge]
        have hmatch : (j.val + idx) % 2 ^ n = (2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n :=
          (hidx_iff ⟨idx, hidx⟩).mpr rfl
        simp only [hmatch, hi, ↓reduceIte, mul_one]
        have hsign : (if idx % 2 = 1 then (1 : ℂ) else -1) = (((-1 : ℝ) ^ (idx + 1) : ℝ) : ℂ) := by
          by_cases hodd : idx % 2 = 1
          · simp only [hodd, ↓reduceIte]
            have h2 : idx + 1 = 2 * (idx / 2 + 1) := by omega
            rw [h2, pow_mul]; norm_num
          · have hev : idx % 2 = 0 := by omega
            simp only [hodd, ↓reduceIte]
            have h2 : idx + 1 = 2 * (idx / 2) + 1 := by omega
            rw [h2, pow_succ, pow_mul]; norm_num
        rw [hsign]; push_cast; ring
      · intro l _ hl
        have hne : (j.val + l.val) % 2 ^ n ≠ (2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n :=
          fun h => hl (Fin.ext ((hidx_iff l).mp h))
        rw [permMatrixEll_apply_ge n l.val i j hi_ge]
        simp [hne]
      · simp
    · simp only [hidx, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (j.val + l.val) % 2 ^ n ≠ (2 * (i.val - 2 ^ (n - 1)) + 1) % 2 ^ n := by
        intro h; have := (hidx_iff l).mp h; omega
      rw [permMatrixEll_apply_ge n l.val i j hi_ge]
      simp [hne]

end Papers.arxiv_2309_09350
