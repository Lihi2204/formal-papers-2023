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

public import Papers.arxiv_2309_09350.KernelLCU
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Multi-Level and Packet QWT Decompositions (Section 3)

This module proves unitarity and the exact recursive product decompositions (Eqs. (22)–(25))
for the `d`-level multi-level QWT `W_n^(d)` and packet QWT `P_n^(d)` from Section 3 of
Bagherimehrab and Aspuru-Guzik (`arXiv:2309.09350`).

## Main results

* `blockDirectSum_mul`, `blockDirectSum_mem_unitaryGroup`: algebraic and unitarity laws for
  direct sums `A ⊕ B`.
* `multilevelQWT_mem_unitaryGroup`, `packetQWT_mem_unitaryGroup`: unitarity of `W_n^(d)` and
  `P_n^(d)`.
* `multilevelQWT_eq_prod` (Eq. (24)): `W_n^(d) = Λ_0^{d-1}(W_{n-d+1}) ⋯ Λ_0^1(W_{n-1}) W_n`.
* `packetQWT_eq_prod` (Eq. (25)): `P_n^(d) = (I_{d-1} ⊗ W_{n-d+1}) ⋯ (I_1 ⊗ W_{n-1}) W_n`.
-/

public section

namespace Papers.arxiv_2309_09350

open Matrix Finset

theorem blockDirectSum_mul {k : ℕ}
    (A₁ A₂ B₁ B₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    blockDirectSum A₁ B₁ * blockDirectSum A₂ B₂ =
      blockDirectSum (A₁ * A₂) (B₁ * B₂) := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  ext i j
  rw [Matrix.mul_apply, blockDirectSum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin (2 ^ (k + 1)) => r.val < 2 ^ k)]
  by_cases hi : i.val < 2 ^ k <;> by_cases hj : j.val < 2 ^ k
  · simp only [hi, hj, ↓reduceDIte]
    have hsecond : (∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) => ¬ r.val < 2 ^ k),
        blockDirectSum A₁ B₁ i r * blockDirectSum A₂ B₂ r j) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [blockDirectSum_apply]
      simp [hi, hr]
    rw [hsecond, add_zero, Matrix.mul_apply]
    refine Finset.sum_nbij'
      (fun r => ⟨r.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)
      (fun r => ⟨r.val, by have := r.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun r _ => by simp [r.isLt])
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Fin.ext (Nat.mod_eq_of_lt hr))
      (fun r _ => Fin.ext (Nat.mod_eq_of_lt r.isLt))
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [blockDirectSum_apply, blockDirectSum_apply]
        simp only [hi, hr, hj, ↓reduceDIte]
        have hm : (⟨r.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k)) =
            ⟨r.val, hr⟩ := Fin.ext (Nat.mod_eq_of_lt hr)
        rw [hm])
  · simp only [hi, hj, ↓reduceDIte]
    have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) => r.val < 2 ^ k),
        blockDirectSum A₁ B₁ i r * blockDirectSum A₂ B₂ r j) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [blockDirectSum_apply A₂]
      simp [hr, hj]
    have h2 : (∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) => ¬ r.val < 2 ^ k),
        blockDirectSum A₁ B₁ i r * blockDirectSum A₂ B₂ r j) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [blockDirectSum_apply A₁]
      simp [hi, hr]
    rw [h1, h2, add_zero]
  · simp only [hi, hj, ↓reduceDIte]
    have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) => r.val < 2 ^ k),
        blockDirectSum A₁ B₁ i r * blockDirectSum A₂ B₂ r j) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [blockDirectSum_apply A₁]
      simp [hi, hr]
    have h2 : (∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) => ¬ r.val < 2 ^ k),
        blockDirectSum A₁ B₁ i r * blockDirectSum A₂ B₂ r j) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [blockDirectSum_apply A₂]
      simp [hr, hj]
    rw [h1, h2, add_zero]
  · simp only [hi, hj, ↓reduceDIte]
    have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ (k + 1)) => r.val < 2 ^ k),
        blockDirectSum A₁ B₁ i r * blockDirectSum A₂ B₂ r j) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [blockDirectSum_apply A₁]
      simp [hi, hr]
    rw [h1, zero_add, Matrix.mul_apply]
    refine Finset.sum_nbij'
      (fun r => ⟨r.val - 2 ^ k, by have := r.isLt; omega⟩)
      (fun r => ⟨r.val + 2 ^ k, by have := r.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => by simp)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Fin.ext (by dsimp; omega))
      (fun r _ => Fin.ext (by dsimp; omega))
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [blockDirectSum_apply, blockDirectSum_apply]
        simp [hi, hr, hj])

theorem blockDirectSum_one (k : ℕ) :
    blockDirectSum (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) 1 = 1 := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  ext i j
  rw [blockDirectSum_apply, Matrix.one_apply]
  by_cases hi : i.val < 2 ^ k <;> by_cases hj : j.val < 2 ^ k
  · simp only [hi, hj, ↓reduceDIte, Matrix.one_apply]
    have hiff : (⟨i.val, hi⟩ : Fin (2 ^ k)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
    rw [if_congr hiff rfl rfl]
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hj, hne]
  · simp only [hi, hj, ↓reduceDIte, Matrix.one_apply]
    have hiff : (⟨i.val - 2 ^ k, by have := i.isLt; omega⟩ : Fin (2 ^ k)) =
        ⟨j.val - 2 ^ k, by have := j.isLt; omega⟩ ↔ i = j := by
      simp only [Fin.ext_iff]; omega
    rw [if_congr hiff rfl rfl]

theorem blockDirectSum_conjTranspose {k : ℕ}
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (blockDirectSum A B)ᴴ = blockDirectSum Aᴴ Bᴴ := by
  ext i j
  rw [conjTranspose_apply, blockDirectSum_apply, blockDirectSum_apply]
  by_cases hi : i.val < 2 ^ k <;> by_cases hj : j.val < 2 ^ k <;>
    simp [hi, hj, conjTranspose_apply]

theorem blockDirectSum_mem_unitaryGroup {k : ℕ}
    {A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hA : A ∈ unitaryGroup (Fin (2 ^ k)) ℂ) (hB : B ∈ unitaryGroup (Fin (2 ^ k)) ℂ) :
    blockDirectSum A B ∈ unitaryGroup (Fin (2 ^ (k + 1))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, blockDirectSum_conjTranspose,
    blockDirectSum_mul]
  have hA' : A * Aᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at hA; exact hA
  have hB' : B * Bᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at hB; exact hB
  rw [hA', hB', blockDirectSum_one]

/-- Casting a `2^m`-indexed matrix along an equality `m = n`. -/
def castPowMatrix {m n : ℕ} (h : m = n)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  A.submatrix (Fin.cast (congrArg (2 ^ ·) h.symm)) (Fin.cast (congrArg (2 ^ ·) h.symm))

theorem castPowMatrix_apply {m n : ℕ} (h : m = n)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (i j : Fin (2 ^ n)) :
    castPowMatrix h A i j =
      A (Fin.cast (congrArg (2 ^ ·) h.symm) i) (Fin.cast (congrArg (2 ^ ·) h.symm) j) := by
  rfl

theorem blockDirectSum_ctrlZeroBlock_one {s k : ℕ}
    (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    blockDirectSum (ctrlZeroBlock s k V) 1 =
      castPowMatrix (show s + 1 + k = s + k + 1 by omega) (ctrlZeroBlock (s + 1) k V) := by
  have hp : 2 ^ (s + k + 1) = 2 * 2 ^ (s + k) := pow_succ' 2 (s + k)
  have hle : 2 ^ k ≤ 2 ^ (s + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  ext i j
  rw [blockDirectSum_apply, castPowMatrix_apply, ctrlZeroBlock_apply]
  by_cases hi : i.val < 2 ^ k
  · have hi' : i.val < 2 ^ (s + k) := by omega
    by_cases hj : j.val < 2 ^ k
    · have hj' : j.val < 2 ^ (s + k) := by omega
      simp [hi, hj, hi', hj', ctrlZeroBlock_apply]
    · by_cases hj' : j.val < 2 ^ (s + k)
      · simp [hi, hj, hi', hj', ctrlZeroBlock_apply]
      · simp [hi, hj, hi', hj']
  · by_cases hi' : i.val < 2 ^ (s + k)
    · by_cases hj' : j.val < 2 ^ (s + k)
      · simp only [hi, hi', hj', ↓reduceDIte, ctrlZeroBlock_apply, Fin.val_cast]
        have hiff : (⟨i.val, hi'⟩ : Fin (2 ^ (s + k))) = ⟨j.val, hj'⟩ ↔ i = j := by
          simp [Fin.ext_iff]
        have hiff' : (Fin.cast (congrArg (2 ^ ·) (show s + 1 + k = s + k + 1 by omega).symm) i =
            Fin.cast (congrArg (2 ^ ·) (show s + 1 + k = s + k + 1 by omega).symm) j) ↔ i = j := by
          simp [Fin.ext_iff]
        rw [if_congr hiff rfl rfl, if_congr hiff' rfl rfl]
      · have hne : Fin.cast (congrArg (2 ^ ·) (show s + 1 + k = s + k + 1 by omega).symm) i ≠
            Fin.cast (congrArg (2 ^ ·) (show s + 1 + k = s + k + 1 by omega).symm) j := by
          intro h; exact hj' ((congrArg Fin.val h) ▸ hi')
        simp [hi, hi', hj', hne]
    · by_cases hj' : j.val < 2 ^ (s + k)
      · have hne : Fin.cast (congrArg (2 ^ ·) (show s + 1 + k = s + k + 1 by omega).symm) i ≠
            Fin.cast (congrArg (2 ^ ·) (show s + 1 + k = s + k + 1 by omega).symm) j := by
          intro h; exact hi' ((congrArg Fin.val h).symm ▸ hj')
        simp [hi, hi', hj', hne]
      · simp only [hi, hi', hj', ↓reduceDIte, Matrix.one_apply, Fin.val_cast]
        have hiff : (⟨i.val - 2 ^ (s + k), by have := i.isLt; omega⟩ : Fin (2 ^ (s + k))) =
            ⟨j.val - 2 ^ (s + k), by have := j.isLt; omega⟩ ↔ i = j := by
          simp only [Fin.ext_iff]; omega
        have hiff' : (Fin.cast (congrArg (2 ^ ·) (show s + 1 + k = s + k + 1 by omega).symm) i =
            Fin.cast (congrArg (2 ^ ·) (show s + 1 + k = s + k + 1 by omega).symm) j) ↔ i = j := by
          simp [Fin.ext_iff]
        rw [if_congr hiff rfl rfl, if_congr hiff' rfl rfl]

theorem blockDirectSum_idTensorBlock_dup {s k : ℕ}
    (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    blockDirectSum (idTensorBlock s k V) (idTensorBlock s k V) =
      castPowMatrix (show s + 1 + k = s + k + 1 by omega) (idTensorBlock (s + 1) k V) := by
  have hp : 2 ^ (s + k + 1) = 2 * 2 ^ (s + k) := pow_succ' 2 (s + k)
  have hsk : 2 ^ (s + k) = 2 ^ s * 2 ^ k := pow_add 2 s k
  have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
  ext i j
  rw [blockDirectSum_apply, castPowMatrix_apply, idTensorBlock_apply]
  simp only [Fin.val_cast]
  by_cases hi : i.val < 2 ^ (s + k) <;> by_cases hj : j.val < 2 ^ (s + k)
  · simp [hi, hj, idTensorBlock_apply]
  · have hne : i.val / 2 ^ k ≠ j.val / 2 ^ k := by
      have h1 : i.val / 2 ^ k < 2 ^ s := by
        rw [Nat.div_lt_iff_lt_mul hkpos]; omega
      have h2 : 2 ^ s ≤ j.val / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le hkpos]; omega
      omega
    simp [hi, hj, hne]
  · have hne : i.val / 2 ^ k ≠ j.val / 2 ^ k := by
      have h1 : 2 ^ s ≤ i.val / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le hkpos]; omega
      have h2 : j.val / 2 ^ k < 2 ^ s := by
        rw [Nat.div_lt_iff_lt_mul hkpos]; omega
      omega
    simp [hi, hj, hne]
  · simp only [hi, hj, ↓reduceDIte, idTensorBlock_apply]
    have hdiv_i : (i.val - 2 ^ (s + k)) / 2 ^ k + 2 ^ s = i.val / 2 ^ k := by
      have h := Nat.add_mul_div_right (i.val - 2 ^ (s + k)) (2 ^ s) hkpos
      rw [← hsk, show i.val - 2 ^ (s + k) + 2 ^ (s + k) = i.val by omega] at h
      exact h.symm
    have hdiv_j : (j.val - 2 ^ (s + k)) / 2 ^ k + 2 ^ s = j.val / 2 ^ k := by
      have h := Nat.add_mul_div_right (j.val - 2 ^ (s + k)) (2 ^ s) hkpos
      rw [← hsk, show j.val - 2 ^ (s + k) + 2 ^ (s + k) = j.val by omega] at h
      exact h.symm
    have hmod_i : (i.val - 2 ^ (s + k)) % 2 ^ k = i.val % 2 ^ k := by
      conv_rhs => rw [show i.val = (i.val - 2 ^ (s + k)) + 2 ^ s * 2 ^ k by omega]
      rw [Nat.add_mul_mod_self_right]
    have hmod_j : (j.val - 2 ^ (s + k)) % 2 ^ k = j.val % 2 ^ k := by
      conv_rhs => rw [show j.val = (j.val - 2 ^ (s + k)) + 2 ^ s * 2 ^ k by omega]
      rw [Nat.add_mul_mod_self_right]
    have hiff : (i.val - 2 ^ (s + k)) / 2 ^ k = (j.val - 2 ^ (s + k)) / 2 ^ k ↔
        i.val / 2 ^ k = j.val / 2 ^ k := by omega
    by_cases h : i.val / 2 ^ k = j.val / 2 ^ k
    · simp only [h, hiff.mpr h, ↓reduceIte]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    · simp [h, mt hiff.mp h]

/-- Unitarity of the `d`-level multi-level QWT `W_n^(d)` (Section 3, Eq. (22)). -/
theorem multilevelQWT_mem_unitaryGroup {K : ℕ} (w : WaveletFilter K) :
    ∀ (d n : ℕ), 1 ≤ d → d ≤ n → 2 * K ≤ 2 ^ (n - d + 1) →
      multilevelQWT w n d ∈ unitaryGroup (Fin (2 ^ n)) ℂ
  | 0, _, hd, _, _ => absurd hd (by omega)
  | 1, n, _, hdn, hM => by
    rw [multilevelQWT_one]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1] at hM
    exact kernelMatrix_mem_unitaryGroup w hdn hM
  | d + 2, 0, _, hdn, _ => absurd hdn (by omega)
  | d + 2, n + 1, _, hdn, hM => by
    rw [multilevelQWT_succ_succ]
    have hrec := multilevelQWT_mem_unitaryGroup w (d + 1) n (by omega) (by omega) (by
      have : n - (d + 1) + 1 = (n + 1) - (d + 2) + 1 := by omega
      rwa [this])
    have hW := kernelMatrix_mem_unitaryGroup w (n := n + 1) (by omega) (le_trans hM
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact Submonoid.mul_mem _ (blockDirectSum_mem_unitaryGroup hrec (one_mem _)) hW

/-- Unitarity of the `d`-level packet QWT `P_n^(d)` (Section 3, Eq. (23)). -/
theorem packetQWT_mem_unitaryGroup {K : ℕ} (w : WaveletFilter K) :
    ∀ (d n : ℕ), 1 ≤ d → d ≤ n → 2 * K ≤ 2 ^ (n - d + 1) →
      packetQWT w n d ∈ unitaryGroup (Fin (2 ^ n)) ℂ
  | 0, _, hd, _, _ => absurd hd (by omega)
  | 1, n, _, hdn, hM => by
    rw [packetQWT_one]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1] at hM
    exact kernelMatrix_mem_unitaryGroup w hdn hM
  | d + 2, 0, _, hdn, _ => absurd hdn (by omega)
  | d + 2, n + 1, _, hdn, hM => by
    rw [packetQWT_succ_succ]
    have hrec := packetQWT_mem_unitaryGroup w (d + 1) n (by omega) (by omega) (by
      have : n - (d + 1) + 1 = (n + 1) - (d + 2) + 1 := by omega
      rwa [this])
    have hW := kernelMatrix_mem_unitaryGroup w (n := n + 1) (by omega) (le_trans hM
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact Submonoid.mul_mem _ (blockDirectSum_mem_unitaryGroup hrec hrec) hW

/-- Product of `Λ_0^s(W_{n-s})` for `s = d - 1, …, 0` (Eq. (24) of `main.tex`). -/
def multilevelQWTProd {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    (d : ℕ) → d ≤ n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, _ => 1
  | d + 1, hdn =>
    castPowMatrix (show d + (n - d) = n by omega)
        (ctrlZeroBlock d (n - d) (kernelMatrix w (n - d))) *
      multilevelQWTProd w n d (by omega)

theorem multilevelQWTProd_zero {K : ℕ} (w : WaveletFilter K) (n : ℕ) (h : 0 ≤ n) :
    multilevelQWTProd w n 0 h = 1 := by
  rfl

theorem multilevelQWTProd_succ {K : ℕ} (w : WaveletFilter K) (n d : ℕ) (hdn : d + 1 ≤ n) :
    multilevelQWTProd w n (d + 1) hdn =
      castPowMatrix (show d + (n - d) = n by omega)
          (ctrlZeroBlock d (n - d) (kernelMatrix w (n - d))) *
        multilevelQWTProd w n d (by omega) := by
  rfl

/-- Product of `I_s ⊗ W_{n-s}` for `s = d - 1, …, 0` (Eq. (25) of `main.tex`). -/
def packetQWTProd {K : ℕ} (w : WaveletFilter K) (n : ℕ) :
    (d : ℕ) → d ≤ n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, _ => 1
  | d + 1, hdn =>
    castPowMatrix (show d + (n - d) = n by omega)
        (idTensorBlock d (n - d) (kernelMatrix w (n - d))) *
      packetQWTProd w n d (by omega)

theorem packetQWTProd_zero {K : ℕ} (w : WaveletFilter K) (n : ℕ) (h : 0 ≤ n) :
    packetQWTProd w n 0 h = 1 := by
  rfl

theorem packetQWTProd_succ {K : ℕ} (w : WaveletFilter K) (n d : ℕ) (hdn : d + 1 ≤ n) :
    packetQWTProd w n (d + 1) hdn =
      castPowMatrix (show d + (n - d) = n by omega)
          (idTensorBlock d (n - d) (kernelMatrix w (n - d))) *
        packetQWTProd w n d (by omega) := by
  rfl

private theorem ctrlZeroBlock_zero {n : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    castPowMatrix (Nat.zero_add n) (ctrlZeroBlock 0 n V) = V := by
  ext i j
  rw [castPowMatrix_apply, ctrlZeroBlock_apply]
  have hi : (Fin.cast (congrArg (2 ^ ·) (Nat.zero_add n).symm) i).val < 2 ^ n := i.isLt
  have hj : (Fin.cast (congrArg (2 ^ ·) (Nat.zero_add n).symm) j).val < 2 ^ n := j.isLt
  simp only [hi, hj, ↓reduceDIte]
  rfl

private theorem idTensorBlock_zero {n : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    castPowMatrix (Nat.zero_add n) (idTensorBlock 0 n V) = V := by
  ext i j
  rw [castPowMatrix_apply, idTensorBlock_apply]
  have hi : i.val / 2 ^ n = 0 := Nat.div_eq_of_lt i.isLt
  have hj : j.val / 2 ^ n = 0 := Nat.div_eq_of_lt j.isLt
  have hmi : i.val % 2 ^ n = i.val := Nat.mod_eq_of_lt i.isLt
  have hmj : j.val % 2 ^ n = j.val := Nat.mod_eq_of_lt j.isLt
  simp [hi, hj, hmi, hmj]

private theorem castPowMatrix_blockDirectSum_ctrlZero {s k n : ℕ} (hsk : s + k = n)
    (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    blockDirectSum (castPowMatrix hsk (ctrlZeroBlock s k V)) 1 =
      castPowMatrix (show (s + 1) + k = n + 1 by omega) (ctrlZeroBlock (s + 1) k V) := by
  subst hsk
  have h1 := blockDirectSum_ctrlZeroBlock_one (s := s) (k := k) V
  ext i j
  have hcast : castPowMatrix (rfl : s + k = s + k) (ctrlZeroBlock s k V) = ctrlZeroBlock s k V := by
    ext a b; rfl
  rw [hcast, h1]

private theorem castPowMatrix_blockDirectSum_idTensor {s k n : ℕ} (hsk : s + k = n)
    (V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    blockDirectSum (castPowMatrix hsk (idTensorBlock s k V))
        (castPowMatrix hsk (idTensorBlock s k V)) =
      castPowMatrix (show (s + 1) + k = n + 1 by omega) (idTensorBlock (s + 1) k V) := by
  subst hsk
  have h1 := blockDirectSum_idTensorBlock_dup (s := s) (k := k) V
  ext i j
  have hcast : castPowMatrix (rfl : s + k = s + k) (idTensorBlock s k V) = idTensorBlock s k V := by
    ext a b; rfl
  rw [hcast, h1]

private theorem castPowMatrix_ctrlZero_congr {s k₁ k₂ m : ℕ} (hk : k₁ = k₂)
    (h1 : s + k₁ = m) (h2 : s + k₂ = m) {K : ℕ} (w : WaveletFilter K) :
    castPowMatrix h1 (ctrlZeroBlock s k₁ (kernelMatrix w k₁)) =
      castPowMatrix h2 (ctrlZeroBlock s k₂ (kernelMatrix w k₂)) := by
  subst hk; rfl

private theorem castPowMatrix_idTensor_congr {s k₁ k₂ m : ℕ} (hk : k₁ = k₂)
    (h1 : s + k₁ = m) (h2 : s + k₂ = m) {K : ℕ} (w : WaveletFilter K) :
    castPowMatrix h1 (idTensorBlock s k₁ (kernelMatrix w k₁)) =
      castPowMatrix h2 (idTensorBlock s k₂ (kernelMatrix w k₂)) := by
  subst hk; rfl

private theorem blockDirectSum_multilevelQWTProd {K : ℕ} (w : WaveletFilter K) :
    ∀ (d n : ℕ) (hdn : d ≤ n),
      blockDirectSum (multilevelQWTProd w n d hdn) 1 * kernelMatrix w (n + 1) =
        multilevelQWTProd w (n + 1) (d + 1) (by omega)
  | 0, n, _ => by
    simp only [multilevelQWTProd, blockDirectSum_one, one_mul, mul_one, Nat.sub_zero]
    rw [ctrlZeroBlock_zero]
  | d + 1, n, hdn => by
    have hrec := blockDirectSum_multilevelQWTProd w d n (by omega)
    simp only [multilevelQWTProd] at hrec ⊢
    rw [show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 * 1 from (one_mul 1).symm,
      ← blockDirectSum_mul, Matrix.mul_assoc, hrec]
    congr 1
    rw [castPowMatrix_blockDirectSum_ctrlZero (show d + (n - d) = n by omega)]
    exact castPowMatrix_ctrlZero_congr (by omega) _ _ w

private theorem blockDirectSum_packetQWTProd {K : ℕ} (w : WaveletFilter K) :
    ∀ (d n : ℕ) (hdn : d ≤ n),
      blockDirectSum (packetQWTProd w n d hdn) (packetQWTProd w n d hdn) * kernelMatrix w (n + 1) =
        packetQWTProd w (n + 1) (d + 1) (by omega)
  | 0, n, _ => by
    simp only [packetQWTProd, blockDirectSum_one, one_mul, mul_one, Nat.sub_zero]
    rw [idTensorBlock_zero]
  | d + 1, n, hdn => by
    have hrec := blockDirectSum_packetQWTProd w d n (by omega)
    simp only [packetQWTProd] at hrec ⊢
    rw [← blockDirectSum_mul, Matrix.mul_assoc, hrec]
    congr 1
    rw [castPowMatrix_blockDirectSum_idTensor (show d + (n - d) = n by omega)]
    exact castPowMatrix_idTensor_congr (by omega) _ _ w

/-- **Eq. (24) of `main.tex`**: the `d`-level multi-level QWT factors as
`W_n^(d) = Λ_0^{d-1}(W_{n-d+1}) ⋯ Λ_0^1(W_{n-1}) W_n`. -/
theorem multilevelQWT_eq_prod {K : ℕ} (w : WaveletFilter K) :
    ∀ (d n : ℕ) (hdn : d ≤ n), multilevelQWT w n d = multilevelQWTProd w n d hdn
  | 0, n, _ => by
    rw [multilevelQWT_zero]; rfl
  | 1, n, _ => by
    rw [multilevelQWT_one]
    simp only [multilevelQWTProd, mul_one, Nat.sub_zero]
    exact (ctrlZeroBlock_zero (kernelMatrix w n)).symm
  | d + 2, 0, hdn => absurd hdn (by omega)
  | d + 2, n + 1, hdn => by
    rw [multilevelQWT_succ_succ, multilevelQWT_eq_prod w (d + 1) n (by omega),
      blockDirectSum_multilevelQWTProd]

/-- **Eq. (25) of `main.tex`**: the `d`-level packet QWT factors as
`P_n^(d) = (I_{d-1} ⊗ W_{n-d+1}) ⋯ (I_1 ⊗ W_{n-1}) W_n`. -/
theorem packetQWT_eq_prod {K : ℕ} (w : WaveletFilter K) :
    ∀ (d n : ℕ) (hdn : d ≤ n), packetQWT w n d = packetQWTProd w n d hdn
  | 0, n, _ => by
    rw [packetQWT_zero]; rfl
  | 1, n, _ => by
    rw [packetQWT_one]
    simp only [packetQWTProd, mul_one, Nat.sub_zero]
    exact (idTensorBlock_zero (kernelMatrix w n)).symm
  | d + 2, 0, hdn => absurd hdn (by omega)
  | d + 2, n + 1, hdn => by
    rw [packetQWT_succ_succ, packetQWT_eq_prod w (d + 1) n (by omega),
      blockDirectSum_packetQWTProd]

end Papers.arxiv_2309_09350
