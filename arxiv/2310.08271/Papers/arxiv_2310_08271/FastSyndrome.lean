module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v2), https://arxiv.org/abs/2310.08271v2, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_08271.Defs
public import Papers.arxiv_2310_08271.ReedMullerTransform

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import TauCeti.Data.Nat.BitIndices

/-!
# Fast Syndrome Computations and Asymptotic XOR Complexity for Constructions 2 and 3

This module formalizes Section V-B of
Yu, Han, Yuan, and Zhang (`arXiv:2310.08271v2`):

1. **Common erasure decoding framework (`main_arxiv.tex:1032-1046`)**: equivalence between the
   syndrome of an erasure-zeroed codeword and the erased-column submatrix product
   (`erasure_syndrome_eq_submatrix_mulVec`), unique erasure recovery from an invertible submatrix
   (`erasure_recovery_of_isUnit`), and asymptotic vanishing of Step-2 matrix-vector multiplication
   overhead when $p = O(\lg n)$ (`step_two_asymptotic_vanishing`).
2. **Partial Reed–Muller butterfly and addition counts**: explicit recursive computation
   `partialRM` of all Reed–Muller transform entries of Hamming weight $\le k$, exact agreement with
   `reedMullerMatrix` (`partialRM_eq_reedMullerTransform`), and exact convergence
   `partialRMAddCount n₀ k / 2^{n₀} \to k + 1` (`tendsto_partialRMAddCount_div_two_pow`).
3. **Fast syndrome computation for Construction 2 (`\label{sec:v.a}`, lines 1052–1197)**:
   `vetbrSyndrome`, auxiliary full-circulant syndrome `vetbrAuxSyndrome`, 3-step fast syndrome
   `vetbrFastSyndrome`, equivalence
   `vetbrFastSyndrome_eq_vetbrSyndrome`, two-term Step-2 sparsity when $r < 8$
   (`rmCoeffPoly_card_support_eq_two_of_lt_seven`), Step-2 binomial vanishing
   `step2_choose_sum_tendsto_zero`, and convergence to $\lfloor \lg r \rfloor + 1$ XORs per data
   bit (`vetbr_asymptotic_xor_tendsto`).
4. **Fast syndrome computation for Construction 3 (`\label{sec:v.b}`, lines 1198–1277)**:
   `vesip4Syndrome`, shifted syndrome polynomial `syndromePolyQ`, explicit
   expansion in terms of `syndromePolyP` for $i \in \{0, 1, 2, 3\}$, 3-step fast
   syndrome `vesip4FastSyndrome`, equivalence `vesip4FastSyndrome_eq_vesip4Syndrome`, and
   convergence to $3 = \lfloor \lg 4 \rfloor + 1$ XORs per data bit
   (`vesip4_asymptotic_xor_tendsto`).

## Main declarations

* `Papers.arxiv_2310_08271.erasure_syndrome_eq_submatrix_mulVec`,
  `Papers.arxiv_2310_08271.erasure_recovery_of_isUnit`,
  `Papers.arxiv_2310_08271.step_two_asymptotic_vanishing`.
* `Papers.arxiv_2310_08271.reedMullerTransform`, `Papers.arxiv_2310_08271.partialRM`,
  `Papers.arxiv_2310_08271.partialRM_eq_reedMullerTransform`,
  `Papers.arxiv_2310_08271.partialRMAddCount`,
  `Papers.arxiv_2310_08271.tendsto_partialRMAddCount_div_two_pow`.
* `Papers.arxiv_2310_08271.vetbrSyndrome`, `Papers.arxiv_2310_08271.vetbrAuxSyndrome`,
  `Papers.arxiv_2310_08271.vetbrAuxSyndrome_take_eq_vetbrSyndrome`,
  `Papers.arxiv_2310_08271.vetbrFastSyndrome`,
  `Papers.arxiv_2310_08271.vetbrFastSyndrome_eq_vetbrSyndrome`,
  `Papers.arxiv_2310_08271.rmCoeffPoly_card_support_eq_two_of_lt_seven`,
  `Papers.arxiv_2310_08271.step2_choose_sum_tendsto_zero`,
  `Papers.arxiv_2310_08271.vetbr_asymptotic_xor_tendsto`.
* `Papers.arxiv_2310_08271.vesip4Syndrome`, `Papers.arxiv_2310_08271.syndromePolyQ`,
  `Papers.arxiv_2310_08271.syndromePolyQ_eq_syndromePolyP`,
  `Papers.arxiv_2310_08271.vesip4FastSyndrome`,
  `Papers.arxiv_2310_08271.vesip4FastSyndrome_eq_vesip4Syndrome`,
  `Papers.arxiv_2310_08271.vesip4_asymptotic_xor_tendsto`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v2`):
  Section V-B, Equations `\label{eq:23-}`, and asymptotic complexity limits.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Filter Polynomial
open scoped Matrix Topology

/-! ### Common encoding and erasure decoding framework (`main_arxiv.tex:1032-1046`) -/

private theorem sub_tau_pos {τ p m : ℕ} (hτ : 1 ≤ τ) (hp : 1 < p) (hm : m = p * τ) :
    (0 : ℝ) < (m : ℝ) - τ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hm_cast : (m : ℝ) = (p : ℝ) * (τ : ℝ) := by exact_mod_cast hm
  nlinarith

private theorem tendsto_const_mul_nat_div_two_pow (K : ℝ) :
    Tendsto (fun n : ℕ ↦ K * ((n : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
  have hb := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
  simpa [pow_one, mul_zero] using tendsto_const_nhds.mul hb

private theorem tendsto_linear_m_div_two_pow {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {τ : ℕ}
    {p m : ℕ → ℕ} (hm : ∀ n, m n = p n * τ)
    (hp_ub : ∃ C : ℝ, ∀ᶠ n in atTop, (p n : ℝ) ≤ C * n) :
    Tendsto (fun n : ℕ ↦ (A * (m n : ℝ) + B) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hp_ub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_nat_div_two_pow (A * (τ : ℝ) * max C 0 + B))
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hnC hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle_max : (p n : ℝ) ≤ max C 0 * n :=
    hnC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hm_cast : (m n : ℝ) = (p n : ℝ) * (τ : ℝ) := by exact_mod_cast hm n
  have hnum : A * (m n : ℝ) + B ≤ (A * (τ : ℝ) * max C 0 + B) * n := by
    have hAt : 0 ≤ A * (τ : ℝ) := mul_nonneg hA (Nat.cast_nonneg τ)
    rw [hm_cast]; nlinarith [mul_le_mul_of_nonneg_left hle_max hAt]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    (A * (m n : ℝ) + B) / (2 : ℝ) ^ n
        ≤ ((A * (τ : ℝ) * max C 0 + B) * n) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hnum h2pos.le
    _ = (A * (τ : ℝ) * max C 0 + B) * ((n : ℝ) / (2 : ℝ) ^ n) := by ring

/-- For any binary array parity-check matrix $\widehat{H}$, codeword $\widehat{\mathbf{x}}$, and
erased column subset $E$, zeroing out columns in $E$ gives a vector $\mathbf{x}$ whose syndrome
equals $\widehat{H}_e \mathbf{e}^{\mathrm{T}}$ (`main_arxiv.tex:1033`). -/
theorem erasure_syndrome_eq_submatrix_mulVec {M N L : ℕ}
    (Hhat : Matrix (Fin M) (Fin N × Fin L) (ZMod 2))
    {xhat : Fin N → Fin L → ZMod 2} (hxhat : xhat ∈ TauCeti.arrayCheckedBy Hhat)
    (E : Finset (Fin N)) :
    let x : Fin N → Fin L → ZMod 2 := fun j ↦ if j ∈ E then 0 else xhat j
    let e : E → Fin L → ZMod 2 := fun j ↦ xhat j.1
    Hhat *ᵥ (Function.uncurry x) =
      (Hhat.submatrix id (fun p : E × Fin L ↦ (p.1.1, p.2))) *ᵥ (Function.uncurry e) := by
  intro x e
  have hflat : TauCeti.arrayFlattenLinearEquiv (ZMod 2) (Fin N) (Fin L) xhat =
      Function.uncurry xhat := by ext ⟨j, l⟩; simp
  have hx0 : Hhat *ᵥ (Function.uncurry xhat) = 0 := by
    rw [← hflat]; exact (TauCeti.mem_arrayCheckedBy_iff).mp hxhat
  have hxhat_eq : Function.uncurry xhat =
      Function.uncurry x + fun p : Fin N × Fin L ↦ if p.1 ∈ E then xhat p.1 p.2 else 0 := by
    ext ⟨j, l⟩; by_cases hj : j ∈ E <;> simp [x, hj]
  have hsum_zero : Hhat *ᵥ (Function.uncurry x) +
      Hhat *ᵥ (fun p : Fin N × Fin L ↦ if p.1 ∈ E then xhat p.1 p.2 else 0) = 0 := by
    rw [← Matrix.mulVec_add, ← hxhat_eq, hx0]
  have hneg : Hhat *ᵥ (Function.uncurry x) =
      Hhat *ᵥ (fun p : Fin N × Fin L ↦ if p.1 ∈ E then xhat p.1 p.2 else 0) := by
    rw [eq_neg_of_add_eq_zero_left hsum_zero]; ext r; simp [ZMod.neg_eq_self_mod_two]
  rw [hneg]; ext row
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N)) (· ∈ E)]
  have hzero : (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (· ∉ E), ∑ l : Fin L,
      Hhat row (j, l) * (if j ∈ E then xhat j l else 0)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : E))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
    fun j hj ↦ Finset.sum_congr rfl fun l _ ↦ by simp [(Finset.mem_filter.mp hj).2, e]

/-- When the erased-column submatrix $\widehat{H}_e$ is square (via `eM : Fin M ≃ E × Fin L`) and
invertible over $\mathbb{F}_2$, the erased symbols are explicitly recovered via
$\mathbf{e}^{\mathrm{T}} = \widehat{H}_e^{-1} \mathbf{s}^{\mathrm{T}}$ (`main_arxiv.tex:1042`). -/
theorem erasure_recovery_of_isUnit {M N L : ℕ}
    (Hhat : Matrix (Fin M) (Fin N × Fin L) (ZMod 2))
    {xhat : Fin N → Fin L → ZMod 2} (hxhat : xhat ∈ TauCeti.arrayCheckedBy Hhat)
    (E : Finset (Fin N)) (eM : Fin M ≃ E × Fin L)
    (hunit : IsUnit (Hhat.submatrix eM.symm (fun p : E × Fin L ↦ (p.1.1, p.2)))) :
    let x : Fin N → Fin L → ZMod 2 := fun j ↦ if j ∈ E then 0 else xhat j
    let e : E → Fin L → ZMod 2 := fun j ↦ xhat j.1
    let s : Fin M → ZMod 2 := Hhat *ᵥ (Function.uncurry x)
    let He : Matrix (E × Fin L) (E × Fin L) (ZMod 2) :=
      Hhat.submatrix eM.symm (fun p : E × Fin L ↦ (p.1.1, p.2))
    He⁻¹ *ᵥ (s ∘ eM.symm) = Function.uncurry e := by
  intro x e s He
  have hs := erasure_syndrome_eq_submatrix_mulVec Hhat hxhat E
  have hs_reidx : s ∘ eM.symm = He *ᵥ (Function.uncurry e) := by
    ext p; simpa [s, He, Matrix.mulVec, dotProduct] using congrFun hs (eM.symm p)
  rw [hs_reidx, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det He).mp hunit), Matrix.one_mulVec]

/-- Step-2 asymptotic vanishing (`main_arxiv.tex:1045`): for constants $c > 0$, $r$, $\tau \ge 1$,
and $m(n) = p(n) \tau$ with $p(n) > 1$ and $p(n) = O(\lg n)$, the Step-2 XOR cost ratio
$\frac{c r^2 (m - \tau)^2}{c (m - \tau) n}$ tends to $0$ as $n \to \infty$. -/
theorem step_two_asymptotic_vanishing {c : ℝ} (hc : 0 < c) (r : ℕ) {τ : ℕ} (hτ : 1 ≤ τ)
    {p m : ℕ → ℕ} (hp : ∀ n, 1 < p n) (hm : ∀ n, m n = p n * τ)
    (hp_log : ∃ C : ℝ, ∀ᶠ n in atTop, (p n : ℝ) ≤ C * Real.logb 2 n) :
    Tendsto
      (fun n : ℕ ↦
        (c * (r : ℝ) ^ 2 * ((m n : ℝ) - τ) ^ 2) / (c * ((m n : ℝ) - τ) * (n : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hp_log
  let K : ℝ := (r : ℝ) ^ 2 * (τ : ℝ) * max C 0
  have hm_sub_pos : ∀ n, (0 : ℝ) < (m n : ℝ) - τ := fun n ↦ sub_tau_pos hτ (hp n) (hm n)
  have hlog_div : Tendsto (fun n : ℕ ↦ K * (Real.logb 2 n / (n : ℝ))) atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    have hnat : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using hbase
    simpa [mul_zero] using tendsto_const_nhds.mul hnat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div
    (Eventually.of_forall fun n ↦
      div_nonneg (by positivity) (mul_nonneg (mul_nonneg hc.le (hm_sub_pos n).le) (by positivity)))
    ?_
  filter_upwards [hC, eventually_ge_atTop 2] with n hnC _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nonneg : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hcancel :
      (c * (r : ℝ) ^ 2 * ((m n : ℝ) - τ) ^ 2) / (c * ((m n : ℝ) - τ) * (n : ℝ)) =
        (r : ℝ) ^ 2 * ((m n : ℝ) - τ) / (n : ℝ) := by
    field_simp [hc.ne', (hm_sub_pos n).ne', hn_pos.ne']
  have hm_sub_le : (m n : ℝ) - τ ≤ (τ : ℝ) * max C 0 * Real.logb 2 n := by
    have hm_cast : (m n : ℝ) = (p n : ℝ) * (τ : ℝ) := by exact_mod_cast hm n
    have hle_max : (p n : ℝ) ≤ max C 0 * Real.logb 2 n :=
      hnC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_nonneg)
    have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
    nlinarith
  rw [hcancel]
  calc
    (r : ℝ) ^ 2 * ((m n : ℝ) - τ) / (n : ℝ)
        ≤ (r : ℝ) ^ 2 * ((τ : ℝ) * max C 0 * Real.logb 2 n) / (n : ℝ) := by gcongr
    _ = K * (Real.logb 2 n / (n : ℝ)) := by dsimp only [K]; ring

/-! ### Partial Reed–Muller butterfly transform and addition counts -/

private theorem two_pow_le_of_mem_equivBitIndices {j s : ℕ}
    (hs : s ∈ Finset.equivBitIndices j) : 2 ^ s ≤ j := by
  have hsum : (∑ t ∈ Finset.equivBitIndices j, 2 ^ t) = j := by
    change Finset.equivBitIndices.symm (Finset.equivBitIndices j) = j
    exact Finset.equivBitIndices.symm_apply_apply j
  rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs

/-- For every $i < r$, its binary Hamming weight satisfies $b(i) \le \lfloor \lg r \rfloor$. -/
theorem popcount_le_log_two_of_lt {i r : ℕ} (hi : i < r) : i.popcount ≤ Nat.log 2 r := by
  let k := Nat.log 2 r
  have hr_lt : r < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) r
  have hsub : Finset.equivBitIndices i ⊆ Finset.range (k + 1) := fun s hs ↦ Finset.mem_range.mpr
    ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (lt_of_le_of_lt (two_pow_le_of_mem_equivBitIndices hs) (lt_trans hi hr_lt)))
  have hcard_le : i.popcount ≤ k + 1 := by
    rw [Nat.popcount_def]; exact (Finset.card_le_card hsub).trans (by simp)
  have hne : i.popcount ≠ k + 1 := by
    intro heq; rw [Nat.popcount_def] at heq
    have hfull : Finset.equivBitIndices i = Finset.range (k + 1) :=
      Finset.eq_of_subset_of_card_le hsub (by simpa using heq.ge)
    have hi_eq : i = 2 ^ (k + 1) - 1 := by
      calc i = Finset.equivBitIndices.symm (Finset.equivBitIndices i) :=
              (Finset.equivBitIndices.symm_apply_apply i).symm
        _ = Finset.equivBitIndices.symm (Finset.range (k + 1)) := by rw [hfull]
        _ = 2 ^ (k + 1) - 1 := by
            rw [← Finset.equivBitIndices_two_pow_sub_one (k + 1),
              Finset.equivBitIndices.symm_apply_apply]
    omega
  omega

/-- Full Reed–Muller transform $R_{n_0} x$ over a `ZMod 2`-algebra `R`. -/
noncomputable def reedMullerTransform (n₀ : ℕ) {R : Type*} [Semiring R] [Algebra (ZMod 2) R]
    (x : Fin (2 ^ n₀) → R) : Fin (2 ^ n₀) → R :=
  (reedMullerMatrix n₀).map (algebraMap (ZMod 2) R) *ᵥ x

/-- Defining formula for `reedMullerTransform`. -/
theorem reedMullerTransform_def (n₀ : ℕ) {R : Type*} [Semiring R] [Algebra (ZMod 2) R]
    (x : Fin (2 ^ n₀) → R) :
    reedMullerTransform n₀ x = (reedMullerMatrix n₀).map (algebraMap (ZMod 2) R) *ᵥ x := by rfl

/-- Entrywise evaluation of `reedMullerTransform`. -/
@[simp, grind =]
theorem reedMullerTransform_apply (n₀ : ℕ) {R : Type*} [Semiring R] [Algebra (ZMod 2) R]
    (x : Fin (2 ^ n₀) → R) (j : Fin (2 ^ n₀)) :
    reedMullerTransform n₀ x j =
      ((reedMullerMatrix n₀).map (algebraMap (ZMod 2) R) *ᵥ x) j := by rfl

/-- Recursive partial Reed–Muller butterfly computing all entries $(R_{n_0} x)_j$ with Hamming
weight $b(j) \le k$ (returning $0$ for $b(j) > k$), using only `partialRMAddCount n₀ k`
additions in `R`. -/
def partialRM : (n₀ k : ℕ) → {R : Type*} → [AddCommMonoid R] →
    (Fin (2 ^ n₀) → R) → (Fin (2 ^ n₀) → R)
  | 0, _, _, _, x => x
  | n₀ + 1, 0, _, _, x =>
      let u : Fin (2 ^ n₀) → _ := fun t ↦
        x ⟨t.1, lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n₀))⟩ +
          x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩
      let y₀ := partialRM n₀ 0 u
      fun j ↦ if j.1 = 0 then y₀ 0 else 0
  | n₀ + 1, k + 1, _, _, x =>
      let u : Fin (2 ^ n₀) → _ := fun t ↦
        x ⟨t.1, lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n₀))⟩ +
          x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩
      let v : Fin (2 ^ n₀) → _ := fun t ↦
        x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩
      let y₀ := partialRM n₀ (k + 1) u
      let y₁ := partialRM n₀ k v
      fun j ↦
        if hj : j.1 < 2 ^ n₀ then y₀ ⟨j.1, hj⟩
        else y₁ ⟨j.1 - 2 ^ n₀, by rw [pow_succ', two_mul] at j; omega⟩

@[simp]
theorem partialRM_zero (k : ℕ) {R : Type*} [AddCommMonoid R] (x : Fin (2 ^ 0) → R) :
    partialRM 0 k x = x := by rfl

theorem partialRM_succ_zero (n₀ : ℕ) {R : Type*} [AddCommMonoid R] (x : Fin (2 ^ (n₀ + 1)) → R)
    (j : Fin (2 ^ (n₀ + 1))) :
    partialRM (n₀ + 1) 0 x j =
      if j.1 = 0 then
        partialRM n₀ 0 (fun t : Fin (2 ^ n₀) ↦
          x ⟨t.1, lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n₀))⟩ +
            x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩) 0
      else 0 := by rfl

theorem partialRM_succ_succ (n₀ k : ℕ) {R : Type*} [AddCommMonoid R]
    (x : Fin (2 ^ (n₀ + 1)) → R) (j : Fin (2 ^ (n₀ + 1))) :
    partialRM (n₀ + 1) (k + 1) x j =
      if hj : j.1 < 2 ^ n₀ then
        partialRM n₀ (k + 1) (fun t : Fin (2 ^ n₀) ↦
          x ⟨t.1, lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n₀))⟩ +
            x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩)
          ⟨j.1, hj⟩
      else
        partialRM n₀ k (fun t : Fin (2 ^ n₀) ↦
          x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩)
          ⟨j.1 - 2 ^ n₀, by rw [pow_succ', two_mul] at j; omega⟩ := by rfl

/-- `partialRM` commutes with any additive monoid homomorphism. -/
theorem partialRM_map {R S : Type*} [AddCommMonoid R] [AddCommMonoid S] (f : R →+ S)
    (n₀ k : ℕ) (x : Fin (2 ^ n₀) → R) (j : Fin (2 ^ n₀)) :
    partialRM n₀ k (fun t ↦ f (x t)) j = f (partialRM n₀ k x j) := by
  induction n₀ generalizing k with
  | zero => simp
  | succ n₀ ih =>
    have hcomp :
        (fun t : Fin (2 ^ n₀) ↦
          f (x ⟨t.1, lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n₀))⟩) +
            f (x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩)) =
          fun t : Fin (2 ^ n₀) ↦ f (
            x ⟨t.1, lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n₀))⟩ +
            x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩) := by
      ext t; simp [map_add]
    cases k with
    | zero =>
      rw [partialRM_succ_zero, partialRM_succ_zero]
      split_ifs with hj
      · rw [hcomp]; exact ih 0 _ 0
      · simp [map_zero]
    | succ k =>
      rw [partialRM_succ_succ, partialRM_succ_succ]
      split_ifs with hj
      · rw [hcomp]; exact ih (k + 1) _ ⟨j.1, hj⟩
      · exact ih k _ ⟨j.1 - 2 ^ n₀, by rw [pow_succ', two_mul] at j; omega⟩

private def rmSplitEquiv (n₀ : ℕ) : Fin (2 ^ n₀) ⊕ Fin (2 ^ n₀) ≃ Fin (2 ^ (n₀ + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ', two_mul]))

private theorem rmSplitEquiv_inl {n₀ : ℕ} (t : Fin (2 ^ n₀)) :
    rmSplitEquiv n₀ (Sum.inl t) =
      ⟨t.1, lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n₀))⟩ := rfl

private theorem rmSplitEquiv_inr {n₀ : ℕ} (t : Fin (2 ^ n₀)) :
    rmSplitEquiv n₀ (Sum.inr t) =
      ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩ :=
  Fin.ext (by simp [rmSplitEquiv])

private theorem rmSplitEquiv_symm_of_lt {n₀ : ℕ} {j : Fin (2 ^ (n₀ + 1))} (hj : j.1 < 2 ^ n₀) :
    (rmSplitEquiv n₀).symm j = Sum.inl ⟨j.1, hj⟩ :=
  (rmSplitEquiv n₀).symm_apply_eq.mpr (Fin.ext rfl)

private theorem rmSplitEquiv_symm_of_ge {n₀ : ℕ} {j : Fin (2 ^ (n₀ + 1))}
    (hj : ¬ j.1 < 2 ^ n₀) :
    (rmSplitEquiv n₀).symm j =
      Sum.inr ⟨j.1 - 2 ^ n₀, by rw [pow_succ', two_mul] at j; omega⟩ := by
  refine (rmSplitEquiv n₀).symm_apply_eq.mpr (Fin.ext ?_)
  simp [rmSplitEquiv]; omega

private theorem reedMullerMatrix_succ_lt_split {n₀ : ℕ} {j : Fin (2 ^ (n₀ + 1))}
    (hj : j.1 < 2 ^ n₀) (t : Fin (2 ^ n₀)) :
    reedMullerMatrix (n₀ + 1) j (rmSplitEquiv n₀ (Sum.inl t)) =
        reedMullerMatrix n₀ ⟨j.1, hj⟩ t ∧
      reedMullerMatrix (n₀ + 1) j (rmSplitEquiv n₀ (Sum.inr t)) =
        reedMullerMatrix n₀ ⟨j.1, hj⟩ t := by
  have hrec := reedMullerMatrix_succ_eq_fromBlocks n₀
  have h1 := congrFun (congrFun hrec j) (rmSplitEquiv n₀ (Sum.inl t))
  have h2 := congrFun (congrFun hrec j) (rmSplitEquiv n₀ (Sum.inr t))
  rw [Matrix.reindex_apply, Matrix.submatrix_apply] at h1 h2
  change _ = Matrix.fromBlocks _ _ _ _ ((rmSplitEquiv n₀).symm j)
    ((rmSplitEquiv n₀).symm (rmSplitEquiv n₀ (Sum.inl t))) at h1
  change _ = Matrix.fromBlocks _ _ _ _ ((rmSplitEquiv n₀).symm j)
    ((rmSplitEquiv n₀).symm (rmSplitEquiv n₀ (Sum.inr t))) at h2
  rw [Equiv.symm_apply_apply, rmSplitEquiv_symm_of_lt hj] at h1 h2
  exact ⟨h1, h2⟩

private theorem reedMullerMatrix_succ_ge_split {n₀ : ℕ} {j : Fin (2 ^ (n₀ + 1))}
    (hj : ¬ j.1 < 2 ^ n₀) (t : Fin (2 ^ n₀)) :
    reedMullerMatrix (n₀ + 1) j (rmSplitEquiv n₀ (Sum.inl t)) = 0 ∧
      reedMullerMatrix (n₀ + 1) j (rmSplitEquiv n₀ (Sum.inr t)) =
        reedMullerMatrix n₀ ⟨j.1 - 2 ^ n₀, by rw [pow_succ', two_mul] at j; omega⟩ t := by
  have hrec := reedMullerMatrix_succ_eq_fromBlocks n₀
  have h1 := congrFun (congrFun hrec j) (rmSplitEquiv n₀ (Sum.inl t))
  have h2 := congrFun (congrFun hrec j) (rmSplitEquiv n₀ (Sum.inr t))
  rw [Matrix.reindex_apply, Matrix.submatrix_apply] at h1 h2
  change _ = Matrix.fromBlocks _ _ _ _ ((rmSplitEquiv n₀).symm j)
    ((rmSplitEquiv n₀).symm (rmSplitEquiv n₀ (Sum.inl t))) at h1
  change _ = Matrix.fromBlocks _ _ _ _ ((rmSplitEquiv n₀).symm j)
    ((rmSplitEquiv n₀).symm (rmSplitEquiv n₀ (Sum.inr t))) at h2
  rw [Equiv.symm_apply_apply, rmSplitEquiv_symm_of_ge hj] at h1 h2
  exact ⟨h1, h2⟩

private theorem reedMullerTransform_succ_lt {n₀ : ℕ} {R : Type*} [Semiring R] [Algebra (ZMod 2) R]
    (x : Fin (2 ^ (n₀ + 1)) → R) {j : Fin (2 ^ (n₀ + 1))} (hj : j.1 < 2 ^ n₀) :
    reedMullerTransform (n₀ + 1) x j =
      reedMullerTransform n₀ (fun t : Fin (2 ^ n₀) ↦
        x ⟨t.1, lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ n₀))⟩ +
          x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩)
        ⟨j.1, hj⟩ := by
  simp only [reedMullerTransform_apply, reedMullerMatrix_map_mulVec_apply]
  rw [← Equiv.sum_comp (rmSplitEquiv n₀), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hs := reedMullerMatrix_succ_lt_split hj t
  rw [hs.1, hs.2, rmSplitEquiv_inl, rmSplitEquiv_inr, smul_add]

private theorem reedMullerTransform_succ_ge {n₀ : ℕ} {R : Type*} [Semiring R] [Algebra (ZMod 2) R]
    (x : Fin (2 ^ (n₀ + 1)) → R) {j : Fin (2 ^ (n₀ + 1))} (hj : ¬ j.1 < 2 ^ n₀) :
    reedMullerTransform (n₀ + 1) x j =
      reedMullerTransform n₀ (fun t : Fin (2 ^ n₀) ↦
        x ⟨t.1 + 2 ^ n₀, by rw [pow_succ', two_mul]; exact Nat.add_lt_add_right t.2 _⟩)
        ⟨j.1 - 2 ^ n₀, by rw [pow_succ', two_mul] at j; omega⟩ := by
  simp only [reedMullerTransform_apply, reedMullerMatrix_map_mulVec_apply]
  rw [← Equiv.sum_comp (rmSplitEquiv n₀), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hs := reedMullerMatrix_succ_ge_split hj t
  rw [hs.1, hs.2, rmSplitEquiv_inr, zero_smul, zero_add]

private theorem popcount_add_two_pow {a n₀ : ℕ} (ha : a < 2 ^ n₀) :
    (a + 2 ^ n₀).popcount = a.popcount + 1 := by
  have hland : a &&& 2 ^ n₀ = 0 := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases htn : n₀ = t
    · subst htn; simp [Nat.testBit_eq_false_of_lt ha]
    · simp [htn]
  rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr hland, Nat.popcount_two_pow]

/-- For every index $j$ with Hamming weight $b(j) \le k$, `partialRM n₀ k x j` computes the exact
entry `reedMullerTransform n₀ x j`. -/
theorem partialRM_eq_reedMullerTransform {n₀ k : ℕ} {R : Type*} [Semiring R] [Algebra (ZMod 2) R]
    (x : Fin (2 ^ n₀) → R) {j : Fin (2 ^ n₀)} (hj : j.1.popcount ≤ k) :
    partialRM n₀ k x j = reedMullerTransform n₀ x j := by
  induction n₀ generalizing k with
  | zero =>
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0; simp [reedMullerTransform_apply]
  | succ n₀ ih =>
    cases k with
    | zero =>
      have hj_fin : j = 0 := Fin.ext (Nat.popcount_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hj))
      subst hj_fin; rw [partialRM_succ_zero]; simp only [Fin.val_zero, ↓reduceIte]
      rw [reedMullerTransform_succ_lt x (Nat.two_pow_pos n₀)]; exact ih _ (by simp)
    | succ k =>
      rw [partialRM_succ_succ]
      split_ifs with hlt
      · rw [reedMullerTransform_succ_lt x hlt]; exact ih _ hj
      · have hj_sub_lt : j.1 - 2 ^ n₀ < 2 ^ n₀ := by rw [pow_succ', two_mul] at j; omega
        have h1 := popcount_add_two_pow hj_sub_lt
        rw [show (j.1 - 2 ^ n₀) + 2 ^ n₀ = j.1 by omega] at h1
        rw [reedMullerTransform_succ_ge x hlt]
        exact ih _ (j := ⟨j.1 - 2 ^ n₀, hj_sub_lt⟩) (by dsimp only; omega)

/-- Exact addition count executed by `partialRM n₀ k`. -/
def partialRMAddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n₀ + 1, 0 => 2 ^ n₀ + partialRMAddCount n₀ 0
  | n₀ + 1, k + 1 => 2 ^ n₀ + partialRMAddCount n₀ (k + 1) + partialRMAddCount n₀ k

@[simp]
theorem partialRMAddCount_zero_left (k : ℕ) : partialRMAddCount 0 k = 0 := by rfl

theorem partialRMAddCount_succ_zero (n₀ : ℕ) :
    partialRMAddCount (n₀ + 1) 0 = 2 ^ n₀ + partialRMAddCount n₀ 0 := by rfl

theorem partialRMAddCount_succ_succ (n₀ k : ℕ) :
    partialRMAddCount (n₀ + 1) (k + 1) =
      2 ^ n₀ + partialRMAddCount n₀ (k + 1) + partialRMAddCount n₀ k := by rfl

theorem partialRMAddCount_zero_right (n₀ : ℕ) : partialRMAddCount n₀ 0 = 2 ^ n₀ - 1 := by
  induction n₀ with
  | zero => simp
  | succ n₀ ih =>
    rw [partialRMAddCount_succ_zero, ih, pow_succ', two_mul]
    have : 1 ≤ 2 ^ n₀ := Nat.one_le_two_pow; omega

theorem partialRMAddCount_le (n₀ k : ℕ) : partialRMAddCount n₀ k ≤ (k + 1) * 2 ^ n₀ := by
  induction n₀ generalizing k with
  | zero => simp
  | succ n₀ ih =>
    cases k with
    | zero => rw [partialRMAddCount_zero_right, zero_add, one_mul]; exact Nat.sub_le _ 1
    | succ k =>
      rw [partialRMAddCount_succ_succ, pow_succ', two_mul]
      have := ih (k + 1); have := ih k; nlinarith

private theorem partialRMAddCount_deficit_le (n₀ k : ℕ) :
    (k + 1) * 2 ^ n₀ - partialRMAddCount n₀ k ≤ (k + 1) * (n₀ + 1) ^ k := by
  induction k generalizing n₀ with
  | zero => simp [partialRMAddCount_zero_right]; have : 1 ≤ 2 ^ n₀ := Nat.one_le_two_pow; omega
  | succ k ihk =>
    induction n₀ with
    | zero => simp [partialRMAddCount]
    | succ n₀ ihn =>
      have hle1 : partialRMAddCount n₀ (k + 1) ≤ (k + 2) * 2 ^ n₀ :=
        partialRMAddCount_le n₀ (k + 1)
      have hle2 : partialRMAddCount n₀ k ≤ (k + 1) * 2 ^ n₀ := partialRMAddCount_le n₀ k
      have hadd : (k + 2) * 2 ^ (n₀ + 1) =
          (k + 2) * 2 ^ n₀ + ((k + 1) * 2 ^ n₀ + 2 ^ n₀) := by rw [pow_succ', two_mul]; ring
      have hdef_eq : (k + 2) * 2 ^ (n₀ + 1) - partialRMAddCount (n₀ + 1) (k + 1) =
          ((k + 2) * 2 ^ n₀ - partialRMAddCount n₀ (k + 1)) +
            ((k + 1) * 2 ^ n₀ - partialRMAddCount n₀ k) := by
        rw [hadd, partialRMAddCount_succ_succ]; omega
      have hexp : (n₀ + 1) ^ (k + 1) + (n₀ + 1) ^ k ≤ (n₀ + 1 + 1) ^ (k + 1) := by
        calc (n₀ + 1) ^ (k + 1) + (n₀ + 1) ^ k = (n₀ + 1) ^ k * (n₀ + 2) := by ring
          _ ≤ (n₀ + 2) ^ k * (n₀ + 2) := by gcongr; exact Nat.le_succ _
          _ = (n₀ + 1 + 1) ^ (k + 1) := by ring
      have hstep1 := Nat.mul_le_mul_right ((n₀ + 1) ^ k) (Nat.le_succ (k + 1))
      have hstep2 := Nat.mul_le_mul_left (k + 2) hexp
      rw [Nat.mul_add] at hstep2
      rw [hdef_eq]
      exact (Nat.add_le_add ihn (ihk n₀)).trans ((Nat.add_le_add_left hstep1 _).trans hstep2)

/-- Normalized Step-1 addition count of `partialRM n₀ k` converges to $k + 1$ as $n_0 \to \infty$
(`main_arxiv.tex:1177`). -/
theorem tendsto_partialRMAddCount_div_two_pow (k : ℕ) :
    Tendsto (fun n₀ : ℕ ↦ (partialRMAddCount n₀ k : ℝ) / (2 ^ n₀ : ℝ)) atTop
      (𝓝 ((k : ℝ) + 1)) := by
  have hdef_zero :
      Tendsto (fun n₀ : ℕ ↦ (((k + 1) * 2 ^ n₀ - partialRMAddCount n₀ k : ℕ) : ℝ) /
        (2 ^ n₀ : ℝ)) atTop (𝓝 0) := by
    have hpow_tend : Tendsto
        (fun n₀ : ℕ ↦ 2 * ((k : ℝ) + 1) * (((n₀ + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (n₀ + 1)))
        atTop (𝓝 0) := by
      have hbase := (tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul hbase
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tend
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n₀ ↦ ?_)
    have hle : (((k + 1) * 2 ^ n₀ - partialRMAddCount n₀ k : ℕ) : ℝ) ≤
        ((k : ℝ) + 1) * (n₀ + 1 : ℝ) ^ k := by exact_mod_cast partialRMAddCount_deficit_le n₀ k
    calc
      (((k + 1) * 2 ^ n₀ - partialRMAddCount n₀ k : ℕ) : ℝ) / (2 ^ n₀ : ℝ)
          ≤ (((k : ℝ) + 1) * (n₀ + 1 : ℝ) ^ k) / (2 : ℝ) ^ n₀ :=
            div_le_div_of_nonneg_right hle (by positivity)
      _ = 2 * ((k : ℝ) + 1) * (((n₀ + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (n₀ + 1)) := by
            rw [pow_succ']; push_cast; ring
  have hrewrite :
      (fun n₀ : ℕ ↦ (partialRMAddCount n₀ k : ℝ) / (2 ^ n₀ : ℝ)) =
        fun n₀ : ℕ ↦ ((k : ℝ) + 1) -
          (((k + 1) * 2 ^ n₀ - partialRMAddCount n₀ k : ℕ) : ℝ) / (2 ^ n₀ : ℝ) := by
    ext n₀
    have hcast : (((k + 1) * 2 ^ n₀ - partialRMAddCount n₀ k : ℕ) : ℝ) =
        ((k : ℝ) + 1) * (2 ^ n₀ : ℝ) - (partialRMAddCount n₀ k : ℝ) := by
      rw [Nat.cast_sub (partialRMAddCount_le n₀ k)]; push_cast; ring
    have hpos : (2 ^ n₀ : ℝ) ≠ 0 := by positivity
    rw [hcast]; field_simp [hpos]; ring
  rw [hrewrite]; simpa using tendsto_const_nhds.sub hdef_zero

/-- Exact count of $j < 2^{n_0}$ with Hamming weight $b(j) = t$ equals $\binom{n_0}{t}$. -/
theorem card_filter_range_two_pow_popcount_eq_choose (n₀ t : ℕ) :
    ((Finset.range (2 ^ n₀)).filter (fun j ↦ j.popcount = t)).card = n₀.choose t := by
  have hcard : (Finset.powersetCard t (Finset.range n₀)).card = n₀.choose t := by simp
  rw [← hcard]
  refine Finset.card_bij (fun j _ ↦ Finset.equivBitIndices j) ?_ (fun _ _ _ _ h ↦
      Finset.equivBitIndices.injective h) ?_
  · intro j hj
    obtain ⟨hj_lt, hj_pop⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj_lt; rw [Finset.mem_powersetCard]
    refine ⟨fun s hs ↦ Finset.mem_range.mpr ?_, by rwa [← Nat.popcount_def]⟩
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (lt_of_le_of_lt (two_pow_le_of_mem_equivBitIndices hs) hj_lt)
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨Finset.equivBitIndices.symm S, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
      Finset.equivBitIndices.apply_symm_apply S⟩
    · have hsum : Finset.equivBitIndices.symm S ≤ ∑ u ∈ Finset.range n₀, 2 ^ u := by
        rw [Finset.equivBitIndices_symm_apply]; exact Finset.sum_le_sum_of_subset hS.1
      have hgeom : ∑ u ∈ Finset.range n₀, 2 ^ u = 2 ^ n₀ - 1 := by
        rw [← Finset.equivBitIndices_two_pow_sub_one n₀, ← Finset.equivBitIndices_symm_apply,
          Finset.equivBitIndices.symm_apply_apply]
      have hpos : 1 ≤ 2 ^ n₀ := Nat.one_le_two_pow; omega
    · rw [Nat.popcount_def, Finset.equivBitIndices.apply_symm_apply, hS.2]

/-- Exact count of $j < 2^{n_0}$ with $a \le b(j) \le b$ equals $\sum_{t=a}^b \binom{n_0}{t}$. -/
theorem card_filter_range_two_pow_popcount_Icc (n₀ a b : ℕ) :
    ((Finset.range (2 ^ n₀)).filter (fun j ↦ a ≤ j.popcount ∧ j.popcount ≤ b)).card =
      ∑ t ∈ Finset.Icc a b, n₀.choose t := by
  have hpart : (Finset.range (2 ^ n₀)).filter (fun j ↦ a ≤ j.popcount ∧ j.popcount ≤ b) =
      (Finset.Icc a b).biUnion (fun t ↦ (Finset.range (2 ^ n₀)).filter (·.popcount = t)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun ⟨hj, ha, hb⟩ ↦ ⟨j.popcount, ⟨ha, hb⟩, hj, rfl⟩,
      fun ⟨t, ⟨ha, hb⟩, hj, ht⟩ ↦ ⟨hj, ht ▸ ha, ht ▸ hb⟩⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun t _ ↦ card_filter_range_two_pow_popcount_eq_choose n₀ t
  · intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)

/-! ### Fast syndrome computation for Construction 2 (`\label{sec:v.a}`, lines 1052–1197) -/

/-- Syndrome vector $\mathbf{s} = (\mathbf{s}_0, \dots, \mathbf{s}_{r-1})$ of Construction 2:
$\mathbf{s}^{\mathrm{T}} =
\mathcal{T}_{r, 2^{n_0}, m}(H) \mathbf{x}^{\mathrm{T}}$ with each
$\mathbf{x}_j \in \mathbb{F}_2^{m-\tau}$. -/
noncomputable def vetbrSyndrome (m τ r n₀ : ℕ)
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) : Fin r → Fin (m - τ) → ZMod 2 :=
  fun i t ↦
    (blockTruncCirculant r (2 ^ n₀) m τ (vandermondeETBRMatrix m τ r n₀) *ᵥ
      Function.uncurry x) (i, t)

/-- Defining formula for `vetbrSyndrome`. -/
theorem vetbrSyndrome_def (m τ r n₀ : ℕ) (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) :
    vetbrSyndrome m τ r n₀ x = fun i t ↦
      (blockTruncCirculant r (2 ^ n₀) m τ (vandermondeETBRMatrix m τ r n₀) *ᵥ
        Function.uncurry x) (i, t) := by rfl

/-- Entrywise formula for `vetbrSyndrome`. -/
@[simp, grind =]
theorem vetbrSyndrome_apply (m τ r n₀ : ℕ) (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2)
    (i : Fin r) (t : Fin (m - τ)) :
    vetbrSyndrome m τ r n₀ x i t =
      (blockTruncCirculant r (2 ^ n₀) m τ (vandermondeETBRMatrix m τ r n₀) *ᵥ
        Function.uncurry x) (i, t) := by rfl

/-- Column-block sum expansion `\label{eq:23-}` of `vetbrSyndrome`:
$\mathbf{s}_i^{\mathrm{T}} = \sum_{j=0}^{2^{n_0}-1} \mathcal{A}_{\tau,\tau}(h_j^i)
\mathbf{x}_j^{\mathrm{T}}$. -/
theorem vetbrSyndrome_eq_sum_truncCirculant (m τ r n₀ : ℕ)
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) (i : Fin r) :
    vetbrSyndrome m τ r n₀ x i =
      ∑ j : Fin (2 ^ n₀), truncCirculant m τ τ (vandermondeETBRNode m τ j.1 ^ i.1) *ᵥ x j := by
  ext t
  simp only [vetbrSyndrome_apply, Matrix.mulVec, dotProduct, blockTruncCirculant_apply,
    vandermondeETBRMatrix_apply, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  rfl

/-- Auxiliary full-length syndrome $(\mathbf{s}_i^*)^{\mathrm{T}}$ in $\mathbb{F}_2^m$
(`\label{eq:24}`, `main_arxiv.tex:1074`):
$\mathcal{A}_{0,0}((1 + x^\tau)^i) \sum_{j=0}^{2^{n_0}-1} \mathcal{A}_{0,0}((h'_j)^i)
(\mathbf{x}_j^*)^{\mathrm{T}}$. -/
noncomputable def vetbrAuxSyndrome (m τ r n₀ : ℕ)
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) (i : Fin r) : Fin m → ZMod 2 :=
  TauCeti.circLift m (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
    ((1 + X ^ τ) ^ i.1)) *ᵥ
    ∑ j : Fin (2 ^ n₀),
      TauCeti.circLift m (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
        (binarySubsetPoly j.1 ^ i.1)) *ᵥ zeroPadTail m τ (x j)

/-- Defining formula for `vetbrAuxSyndrome`. -/
theorem vetbrAuxSyndrome_def (m τ r n₀ : ℕ) (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2)
    (i : Fin r) :
    vetbrAuxSyndrome m τ r n₀ x i =
      TauCeti.circLift m (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
        ((1 + X ^ τ) ^ i.1)) *ᵥ
        ∑ j : Fin (2 ^ n₀),
          TauCeti.circLift m (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
            (binarySubsetPoly j.1 ^ i.1)) *ᵥ zeroPadTail m τ (x j) := by rfl

/-- The first $m - \tau$ entries of `vetbrAuxSyndrome` equal `vetbrSyndrome`
(`main_arxiv.tex:1071-1076`). -/
theorem vetbrAuxSyndrome_take_eq_vetbrSyndrome (m τ r n₀ : ℕ)
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) (i : Fin r) (t : Fin (m - τ)) :
    vetbrAuxSyndrome m τ r n₀ x i ⟨t.1, lt_of_lt_of_le t.2 (Nat.sub_le m τ)⟩ =
      vetbrSyndrome m τ r n₀ x i t := by
  rw [vetbrAuxSyndrome_def, vetbrSyndrome_eq_sum_truncCirculant, Finset.sum_apply,
    Matrix.mulVec_sum, Finset.sum_apply]
  symm; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [truncCirculant_mulVec_eq_take_circLift, vandermondeETBRNode_def, map_mul, mul_pow,
    map_mul, ← Matrix.mulVec_mulVec, ← map_pow, ← map_pow]

/-- Step-2 polynomial $P(i, \{\mathbf{x}_j^*(x)\})$ computed from the partial Reed–Muller transform
`partialRM n₀ (Nat.log 2 r) x` via Lemma 5. -/
noncomputable def vetbrStep2Poly (m τ r n₀ : ℕ)
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) (i : Fin r) : TauCeti.BinaryCyclicRing m :=
  let u := partialRM n₀ (Nat.log 2 r) x
  let y : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m :=
    fun j ↦ revVecToPoly m (zeroPadTail m τ (u j))
  if i.1 = 0 then y 0
  else
    (∑ j : Fin n₀,
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (i.1 * j.1)) *
        y ⟨2 ^ j.1, Nat.pow_lt_pow_right (by omega) j.2⟩) +
    ∑ j ∈ ((Finset.range (2 ^ n₀)).filter
        (fun j ↦ 1 < j.popcount ∧ j.popcount ≤ i.1.popcount)).attach,
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (rmCoeffPoly i.1 j.1) *
        y ⟨j.1, Finset.mem_range.mp (Finset.mem_filter.mp j.2).1⟩

/-- Defining formula for `vetbrStep2Poly`. -/
theorem vetbrStep2Poly_def (m τ r n₀ : ℕ) (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) (i : Fin r) :
    vetbrStep2Poly m τ r n₀ x i =
      let u := partialRM n₀ (Nat.log 2 r) x
      let y : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m :=
        fun j ↦ revVecToPoly m (zeroPadTail m τ (u j))
      if i.1 = 0 then y 0
      else
        (∑ j : Fin n₀,
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (i.1 * j.1)) *
            y ⟨2 ^ j.1, Nat.pow_lt_pow_right (by omega) j.2⟩) +
        ∑ j ∈ ((Finset.range (2 ^ n₀)).filter
            (fun j ↦ 1 < j.popcount ∧ j.popcount ≤ i.1.popcount)).attach,
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (rmCoeffPoly i.1 j.1) *
            y ⟨j.1, Finset.mem_range.mp (Finset.mem_filter.mp j.2).1⟩ := by rfl

private noncomputable def liftZeroPadPoly (m τ : ℕ) :
    (Fin (m - τ) → ZMod 2) →+ TauCeti.BinaryCyclicRing m where
  toFun v := revVecToPoly m (zeroPadTail m τ v)
  map_zero' := by
    have hz : zeroPadTail m τ (0 : Fin (m - τ) → ZMod 2) = 0 := by
      ext i; by_cases hi : i.1 < m - τ
      · simp [hi]
      · simp [zeroPadTail_apply_ge _ (not_lt.mp hi)]
    rw [hz, map_zero]
  map_add' u v := by
    have hadd : zeroPadTail m τ (u + v) = zeroPadTail m τ u + zeroPadTail m τ v := by
      ext i; by_cases hi : i.1 < m - τ
      · simp [hi]
      · simp [zeroPadTail_apply_ge _ (not_lt.mp hi)]
    rw [hadd, map_add]

theorem vetbrStep2Poly_eq_syndromePolyP (m τ r n₀ : ℕ)
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) (i : Fin r) :
    vetbrStep2Poly m τ r n₀ x i =
      syndromePolyP m n₀ i.1 (fun j ↦ revVecToPoly m (zeroPadTail m τ (x j))) := by
  let xPoly : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m :=
    fun j ↦ revVecToPoly m (zeroPadTail m τ (x j))
  have hy_eq : ∀ j : Fin (2 ^ n₀), j.1.popcount ≤ Nat.log 2 r →
      revVecToPoly m (zeroPadTail m τ (partialRM n₀ (Nat.log 2 r) x j)) =
        reedMullerTransform n₀ xPoly j := by
    intro j hj
    have hmap := partialRM_map (liftZeroPadPoly m τ) n₀ (Nat.log 2 r) x j
    change liftZeroPadPoly m τ (partialRM n₀ (Nat.log 2 r) x j) = reedMullerTransform n₀ xPoly j
    rw [← hmap]; exact partialRM_eq_reedMullerTransform xPoly hj
  have hi_log : i.1.popcount ≤ Nat.log 2 r := popcount_le_log_two_of_lt i.2
  have hlemma5 := syndromePolyP_eq_reedMuller_transform_fin m n₀ r xPoly i
  dsimp only at hlemma5; rw [vetbrStep2Poly_def]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]
    have h0 := syndromePolyP_eq_reedMuller_transform_zero m n₀ xPoly
    dsimp only at h0; rw [h0]; exact hy_eq 0 (by simp)
  · have hpop_ne : i.1.popcount ≠ 0 := fun h ↦ hi0 (Nat.popcount_eq_zero_iff.mp h)
    simp only [hi0, ↓reduceIte]
    rw [hlemma5, ite_eq_right_iff.mpr (fun h ↦ absurd h hpop_ne)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      have hj_pop : (2 ^ j.1).popcount ≤ Nat.log 2 r := by
        rw [Nat.popcount_two_pow]
        have hpos : 1 ≤ i.1.popcount := Nat.one_le_iff_ne_zero.mpr hpop_ne
        omega
      exact hy_eq ⟨2 ^ j.1, Nat.pow_lt_pow_right (by omega) j.2⟩ hj_pop
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      exact hy_eq ⟨j.1, Finset.mem_range.mp (Finset.mem_filter.mp j.2).1⟩
        ((Finset.mem_filter.mp j.2).2.2.trans hi_log)

/-- Three-step fast syndrome computation (`main_arxiv.tex:1130-1134`) for Construction 2:
1) partial Reed–Muller transform `partialRM n₀ (Nat.log 2 r) x`,
2) sparse polynomial assembly `vetbrStep2Poly`,
3) multiplication by $(1 + x^\tau)^i$ and extraction of the first $m - \tau$ reversed
coefficients. -/
noncomputable def vetbrFastSyndrome (m τ r n₀ : ℕ) [NeZero m]
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) : Fin r → Fin (m - τ) → ZMod 2 :=
  fun i t ↦
    let sStarPoly :=
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) ((1 + X ^ τ) ^ i.1) *
        vetbrStep2Poly m τ r n₀ x i
    (revVecToPolyEquiv m).symm sStarPoly ⟨t.1, lt_of_lt_of_le t.2 (Nat.sub_le m τ)⟩

/-- Defining formula for `vetbrFastSyndrome`. -/
theorem vetbrFastSyndrome_def (m τ r n₀ : ℕ) [NeZero m]
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) :
    vetbrFastSyndrome m τ r n₀ x = fun i t ↦
      let sStarPoly :=
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) ((1 + X ^ τ) ^ i.1) *
          vetbrStep2Poly m τ r n₀ x i
      (revVecToPolyEquiv m).symm sStarPoly ⟨t.1, lt_of_lt_of_le t.2 (Nat.sub_le m τ)⟩ := by rfl

/-- Exact correctness of the 3-step fast syndrome algorithm for Construction 2:
`vetbrFastSyndrome m τ r n₀ x = vetbrSyndrome m τ r n₀ x`. -/
theorem vetbrFastSyndrome_eq_vetbrSyndrome (m τ r n₀ : ℕ) [NeZero m]
    (x : Fin (2 ^ n₀) → Fin (m - τ) → ZMod 2) :
    vetbrFastSyndrome m τ r n₀ x = vetbrSyndrome m τ r n₀ x := by
  ext i t
  rw [vetbrFastSyndrome_def, ← vetbrAuxSyndrome_take_eq_vetbrSyndrome m τ r n₀ x i t]
  dsimp only; rw [vetbrStep2Poly_eq_syndromePolyP, syndromePolyP_def]
  have hrev_sum :
      (∑ j : Fin (2 ^ n₀),
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
            (binarySubsetPoly j.1 ^ i.1) *
          revVecToPoly m (zeroPadTail m τ (x j))) =
        revVecToPoly m (∑ j : Fin (2 ^ n₀),
          TauCeti.circLift m (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
            (binarySubsetPoly j.1 ^ i.1)) *ᵥ zeroPadTail m τ (x j)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (revVecToPoly_circLift_mulVec m _ _).symm
  rw [hrev_sum, ← revVecToPoly_circLift_mulVec, ← vetbrAuxSyndrome_def, ← revVecToPolyEquiv_apply,
    LinearEquiv.symm_apply_apply]

/-- Every $i < 7$ (i.e. $i \in [0, r)$ with $r < 8$) has binary Hamming weight $b(i) \le 2$. -/
theorem popcount_le_two_of_lt_seven {i : ℕ} (hi : i < 7) : i.popcount ≤ 2 :=
  (popcount_le_log_two_of_lt hi).trans (by decide : Nat.log 2 7 ≤ 2)

/-- **Step-2 two-term sparsity for $r < 8$** (`main_arxiv.tex:1159`): whenever $i < 7$ (the index
range $i \in [0, r)$ for $r < 8$) and $1 < b(j) \le b(i)$, we have $b(i) = b(j) = 2$, so
`rmCoeffPoly i j` is a two-term polynomial. -/
theorem rmCoeffPoly_card_support_eq_two_of_lt_seven {i j : ℕ} (hi : i < 7)
    (hj1 : 1 < j.popcount) (hj2 : j.popcount ≤ i.popcount) :
    i.popcount = 2 ∧ j.popcount = 2 ∧ (rmCoeffPoly i j).support.card = 2 := by
  have hi2 : i.popcount ≤ 2 := popcount_le_two_of_lt_seven hi
  have hipop : i.popcount = 2 := by omega
  have hjpop : j.popcount = 2 := by omega
  exact ⟨hipop, hjpop, rmCoeffPoly_card_support_eq_two hipop hjpop⟩

/-- Corollary for any $r < 8$ and row index `i : Fin r`: every coefficient `rmCoeffPoly i.1 j`
in Step 2 with $1 < b(j) \le b(i)$ has support cardinality $2$. -/
theorem vetbr_step2_factor_card_support_le_two {r : ℕ} (hr : r < 8) (i : Fin r) {j : ℕ}
    (hj1 : 1 < j.popcount) (hj2 : j.popcount ≤ i.1.popcount) :
    (rmCoeffPoly i.1 j).support.card = 2 :=
  (rmCoeffPoly_card_support_eq_two_of_lt_seven (lt_of_lt_of_le i.2 (Nat.le_of_lt_succ hr))
    hj1 hj2).2.2

/-- When $r < 8$ and $1 < b(j) \le b(i)$, multiplying a vector $v \in \mathbb{F}_2^m$ by the
circulant lift of `rmCoeffPoly i.1 j` reduces to adding two cyclic shifts of $v$
(`main_arxiv.tex:1159`). -/
theorem circLift_rmCoeffPoly_mulVec_of_lt_eight {r m : ℕ} (hr : r < 8) (i : Fin r) {j : ℕ}
    (hj1 : 1 < j.popcount) (hj2 : j.popcount ≤ i.1.popcount) (v : Fin m → ZMod 2) :
    ∃ e₁ e₂ : ℕ, e₁ ≠ e₂ ∧
      TauCeti.circLift m (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
        (rmCoeffPoly i.1 j)) *ᵥ v =
        TauCeti.circPermMatrix m e₁ *ᵥ v + TauCeti.circPermMatrix m e₂ *ᵥ v := by
  have hpop := rmCoeffPoly_card_support_eq_two_of_lt_seven
    (lt_of_lt_of_le i.2 (Nat.le_of_lt_succ hr)) hj1 hj2
  obtain ⟨e₁, e₂, hne, hpoly⟩ :=
    rmCoeffPoly_eq_X_pow_add_X_pow_of_popcount_eq_two hpop.1 hpop.2.1
  refine ⟨e₁, e₂, hne, ?_⟩
  have hpow : ∀ e : ℕ,
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) ((X : (ZMod 2)[X]) ^ e) =
        TauCeti.binaryCyclicGen m ^ e := fun e ↦ by
    rw [map_pow]; rfl
  rw [hpoly, map_add, hpow e₁, hpow e₂, map_add, TauCeti.circLift_gen_pow,
    TauCeti.circLift_gen_pow, Matrix.add_mulVec]

/-- Step-1 binary XOR count for `vetbrFastSyndrome`: $(m - \tau)$ XORs per addition in
`partialRM n₀ (Nat.log 2 r)`. -/
def vetbrStep1Xors (m τ r n₀ : ℕ) : ℕ := (m - τ) * partialRMAddCount n₀ (Nat.log 2 r)

theorem vetbrStep1Xors_def (m τ r n₀ : ℕ) :
    vetbrStep1Xors m τ r n₀ = (m - τ) * partialRMAddCount n₀ (Nat.log 2 r) := by rfl

/-- Step-2 operation count $\sum_{i=1}^{r-1} \sum_{t=1}^{b(i)} \binom{n_0}{t} - (r - 1)$
(`main_arxiv.tex:1179`). -/
def vetbrStep2Ops (r n₀ : ℕ) : ℕ :=
  (∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, Nat.choose n₀ t) - (r - 1)

theorem vetbrStep2Ops_def (r n₀ : ℕ) :
    vetbrStep2Ops r n₀ =
      (∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, Nat.choose n₀ t) - (r - 1) := by rfl

/-- Exact term-count bridge for `vetbrStep2Ops`: for each $1 \le i < r$, the number of terms
summing `y_{2^j}` ($j < n_0$) and `y_j` ($1 < b(j) \le b(i)$) equals
$\sum_{t=1}^{b(i)} \binom{n_0}{t}$. -/
theorem vetbrStep2_row_term_count (n₀ i : ℕ) (hi : 1 ≤ i) :
    n₀ + ((Finset.range (2 ^ n₀)).filter
        (fun j ↦ 1 < j.popcount ∧ j.popcount ≤ i.popcount)).card =
      ∑ t ∈ Finset.Icc 1 i.popcount, Nat.choose n₀ t := by
  have hi_pop : 1 ≤ i.popcount := Nat.popcount_pos_iff.mpr hi
  have h1 : n₀ = Nat.choose n₀ 1 := (Nat.choose_one_right n₀).symm
  have h2 : ((Finset.range (2 ^ n₀)).filter
      (fun j ↦ 1 < j.popcount ∧ j.popcount ≤ i.popcount)).card =
      ∑ t ∈ Finset.Icc 2 i.popcount, Nat.choose n₀ t := by
    have hfilt : (Finset.range (2 ^ n₀)).filter
        (fun j ↦ 1 < j.popcount ∧ j.popcount ≤ i.popcount) =
        (Finset.range (2 ^ n₀)).filter (fun j ↦ 2 ≤ j.popcount ∧ j.popcount ≤ i.popcount) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, card_filter_range_two_pow_popcount_Icc]
  have hsplit : Finset.Icc 1 i.popcount = insert 1 (Finset.Icc 2 i.popcount) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), ← h1, h2]

/-- Step-2 binary XOR bound (`main_arxiv.tex:1179-1180`): at most $(m^2 + m)$ XORs per
multiplication-and-addition pair. -/
def vetbrStep2Xors (r n₀ m : ℕ) : ℕ := (m * m + m) * vetbrStep2Ops r n₀

theorem vetbrStep2Xors_def (r n₀ m : ℕ) :
    vetbrStep2Xors r n₀ m = (m * m + m) * vetbrStep2Ops r n₀ := by rfl

/-- Step-3 binary XOR bound (`main_arxiv.tex:1181, 1185`): $(r - 1)$ matrix-vector multiplications
of dimension $(m - \tau) \times m$. -/
def vetbrStep3Xors (m τ r : ℕ) : ℕ := m * (m - τ) * (r - 1)

theorem vetbrStep3Xors_def (m τ r : ℕ) :
    vetbrStep3Xors m τ r = m * (m - τ) * (r - 1) := by rfl

/-- Total binary XOR complexity bound for `vetbrFastSyndrome`. -/
def vetbrTotalXors (m τ r n₀ : ℕ) : ℕ :=
  vetbrStep1Xors m τ r n₀ + vetbrStep2Xors r n₀ m + vetbrStep3Xors m τ r

theorem vetbrTotalXors_def (m τ r n₀ : ℕ) :
    vetbrTotalXors m τ r n₀ =
      vetbrStep1Xors m τ r n₀ + vetbrStep2Xors r n₀ m + vetbrStep3Xors m τ r := by rfl

/-- Step-2 binomial vanishing (`main_arxiv.tex:1180`): for any fixed $r$, the sum
$\sum_{i=1}^{r-1} \sum_{t=1}^{b(i)} \binom{n_0}{t}$ is $o(2^{n_0} / n_0)$ as $n_0 \to \infty$. -/
theorem step2_choose_sum_tendsto_zero (r : ℕ) :
    Tendsto
      (fun n₀ : ℕ ↦
        (∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)) /
          ((2 ^ n₀ : ℝ) / n₀))
      atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n₀ ↦
    ∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)
  have hpow : Tendsto (fun n₀ : ℕ ↦
      ((r * (r + 1) : ℕ) : ℝ) * ((n₀ : ℝ) ^ (r + 1) / (2 : ℝ) ^ n₀)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_const_div_const_pow_of_one_lt (r + 1) (one_lt_two : (1 : ℝ) < 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
  have hinner_le : ∀ i ∈ Finset.Ico 1 r,
      (∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)) ≤
        ((r + 1 : ℕ) : ℝ) * (n₀ : ℝ) ^ r := by
    intro i hi
    have hcard : (Finset.Icc 1 i.popcount).card ≤ r + 1 := by
      rw [Nat.card_Icc]; have := (Finset.mem_Ico.mp hi).2; have := Nat.popcount_le_self i; omega
    calc
      ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)
          ≤ ∑ _t ∈ Finset.Icc 1 i.popcount, (n₀ : ℝ) ^ r := Finset.sum_le_sum fun t ht ↦ by
            have htr : t ≤ r := (Finset.mem_Icc.mp ht).2.trans
              ((Nat.popcount_le_self i).trans (Finset.mem_Ico.mp hi).2.le)
            exact (by exact_mod_cast Nat.choose_le_pow n₀ t :
              (Nat.choose n₀ t : ℝ) ≤ (n₀ : ℝ) ^ t).trans
                (pow_le_pow_right₀ (by exact_mod_cast hn₀) htr)
      _ = ((Finset.Icc 1 i.popcount).card : ℝ) * (n₀ : ℝ) ^ r := by simp
      _ ≤ ((r + 1 : ℕ) : ℝ) * (n₀ : ℝ) ^ r := by gcongr
  have houter_le : S n₀ ≤ ((r * (r + 1) : ℕ) : ℝ) * (n₀ : ℝ) ^ r := by
    have hcard : (Finset.Ico 1 r).card ≤ r := by rw [Nat.card_Ico]; exact Nat.sub_le r 1
    calc
      S n₀ ≤ ∑ _i ∈ Finset.Ico 1 r, ((r + 1 : ℕ) : ℝ) * (n₀ : ℝ) ^ r :=
            Finset.sum_le_sum hinner_le
      _ = ((Finset.Ico 1 r).card : ℝ) * (((r + 1 : ℕ) : ℝ) * (n₀ : ℝ) ^ r) := by simp
      _ ≤ (r : ℝ) * (((r + 1 : ℕ) : ℝ) * (n₀ : ℝ) ^ r) := by gcongr
      _ = ((r * (r + 1) : ℕ) : ℝ) * (n₀ : ℝ) ^ r := by push_cast; ring
  have hn₀_ne : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₀ ≠ 0)
  have hdiv_eq :
      (∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)) /
        ((2 ^ n₀ : ℝ) / n₀) = S n₀ * (n₀ : ℝ) / (2 : ℝ) ^ n₀ := by
    dsimp only [S]; field_simp [hn₀_ne, (by positivity : (2 : ℝ) ^ n₀ ≠ 0)]
  rw [hdiv_eq]
  calc
    S n₀ * (n₀ : ℝ) / (2 : ℝ) ^ n₀
        ≤ (((r * (r + 1) : ℕ) : ℝ) * (n₀ : ℝ) ^ r) * (n₀ : ℝ) / (2 : ℝ) ^ n₀ := by gcongr
    _ = ((r * (r + 1) : ℕ) : ℝ) * ((n₀ : ℝ) ^ (r + 1) / (2 : ℝ) ^ n₀) := by rw [pow_succ]; ring

private theorem vetbr_step2_ratio_tendsto_zero (r : ℕ) {τ : ℕ} (hτ : 1 ≤ τ)
    {p m : ℕ → ℕ} (hp : ∀ n₀, 2 ≤ p n₀) (hm : ∀ n₀, m n₀ = p n₀ * τ)
    (hp_ub : ∃ C : ℝ, ∀ᶠ n₀ in atTop, (p n₀ : ℝ) ≤ C * n₀) :
    Tendsto
      (fun n₀ : ℕ ↦ (vetbrStep2Xors r n₀ (m n₀) : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hp_ub
  let Mconst : ℝ := 4 * (τ : ℝ) * max C 0
  have hm_sub_pos : ∀ n₀, (0 : ℝ) < (m n₀ : ℝ) - τ :=
    fun n₀ ↦ sub_tau_pos hτ (by have := hp n₀; omega) (hm n₀)
  have hprod : Tendsto (fun n₀ : ℕ ↦ Mconst *
      ((∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)) /
        ((2 ^ n₀ : ℝ) / n₀))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (step2_choose_sum_tendsto_zero r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (Eventually.of_forall fun n₀ ↦
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hm_sub_pos n₀).le (by positivity))) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n₀ hnC hn₀
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hp2 : (2 : ℝ) ≤ p n₀ := by exact_mod_cast hp n₀
  have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hm_cast : (m n₀ : ℝ) = (p n₀ : ℝ) * (τ : ℝ) := by exact_mod_cast hm n₀
  have hm_ge2 : (2 : ℝ) ≤ m n₀ := by nlinarith
  have hm_sub_ge : (m n₀ : ℝ) / 2 ≤ (m n₀ : ℝ) - τ := by nlinarith
  have hm_nn : 0 ≤ (m n₀ : ℝ) - τ := (hm_sub_pos n₀).le
  have hS_le : (vetbrStep2Ops r n₀ : ℝ) ≤
      ∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ) := by
    exact_mod_cast Nat.sub_le _ (r - 1)
  have hm_sq_le : ((m n₀ * m n₀ + m n₀ : ℕ) : ℝ) ≤ 2 * (m n₀ : ℝ) ^ 2 := by push_cast; nlinarith
  have hC_pos : (p n₀ : ℝ) ≤ max C 0 * n₀ :=
    hnC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hn₀_pos.le)
  have hratio_m : (2 * (m n₀ : ℝ) ^ 2) / (((m n₀ : ℝ) - τ) * (n₀ : ℝ)) ≤ Mconst := by
    rw [div_le_iff₀ (mul_pos (hm_sub_pos n₀) hn₀_pos)]
    calc
      2 * (m n₀ : ℝ) ^ 2 = 4 * (m n₀ : ℝ) * ((m n₀ : ℝ) / 2) := by ring
      _ ≤ 4 * (m n₀ : ℝ) * ((m n₀ : ℝ) - τ) := by gcongr
      _ = 4 * (τ : ℝ) * (p n₀ : ℝ) * ((m n₀ : ℝ) - τ) := by rw [hm_cast]; ring
      _ ≤ 4 * (τ : ℝ) * (max C 0 * n₀) * ((m n₀ : ℝ) - τ) := by gcongr
      _ = Mconst * (((m n₀ : ℝ) - τ) * (n₀ : ℝ)) := by dsimp only [Mconst]; ring
  calc
    (vetbrStep2Xors r n₀ (m n₀) : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ))
        = ((m n₀ * m n₀ + m n₀ : ℕ) : ℝ) * (vetbrStep2Ops r n₀ : ℝ) /
            (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ)) := by rw [vetbrStep2Xors_def, Nat.cast_mul]
    _ ≤ (2 * (m n₀ : ℝ) ^ 2) *
          (∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)) /
          (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ)) := by gcongr
    _ = ((2 * (m n₀ : ℝ) ^ 2) / (((m n₀ : ℝ) - τ) * (n₀ : ℝ))) *
          ((∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)) /
            ((2 ^ n₀ : ℝ) / n₀)) := by
          field_simp [(hm_sub_pos n₀).ne', hn₀_pos.ne', (by positivity : (2 ^ n₀ : ℝ) ≠ 0)]
    _ ≤ Mconst *
          ((∑ i ∈ Finset.Ico 1 r, ∑ t ∈ Finset.Icc 1 i.popcount, (Nat.choose n₀ t : ℝ)) /
            ((2 ^ n₀ : ℝ) / n₀)) := by gcongr

/-- **Asymptotic complexity of Construction 2 syndrome computation** (`main_arxiv.tex:1182-1188`):
for fixed $r, \tau \ge 1$ and $m(n_0) = p(n_0) \tau$ with $2 \le p(n_0) = O(n_0)$, the total XOR
count per data bit converges to $\lfloor \lg r \rfloor + 1$ as $n_0 \to \infty$. -/
theorem vetbr_asymptotic_xor_tendsto (r : ℕ) {τ : ℕ} (hτ : 1 ≤ τ)
    {p m : ℕ → ℕ} (hp : ∀ n₀, 2 ≤ p n₀) (hm : ∀ n₀, m n₀ = p n₀ * τ)
    (hp_ub : ∃ C : ℝ, ∀ᶠ n₀ in atTop, (p n₀ : ℝ) ≤ C * n₀) :
    Tendsto
      (fun n₀ : ℕ ↦ (vetbrTotalXors (m n₀) τ r n₀ : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ)))
      atTop (𝓝 ((Nat.log 2 r : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := hp_ub
  have hm_sub_pos : ∀ n₀, (0 : ℝ) < (m n₀ : ℝ) - τ :=
    fun n₀ ↦ sub_tau_pos hτ (by have := hp n₀; omega) (hm n₀)
  have h1 : Tendsto
      (fun n₀ : ℕ ↦ (vetbrStep1Xors (m n₀) τ r n₀ : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ)))
      atTop (𝓝 ((Nat.log 2 r : ℝ) + 1)) := by
    have heq :
        (fun n₀ : ℕ ↦ (vetbrStep1Xors (m n₀) τ r n₀ : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ))) =
          fun n₀ : ℕ ↦ (partialRMAddCount n₀ (Nat.log 2 r) : ℝ) / (2 ^ n₀ : ℝ) := by
      ext n₀
      have hτ_le : τ ≤ m n₀ := by
        rw [hm n₀]; exact Nat.le_mul_of_pos_left τ (by have := hp n₀; omega)
      rw [vetbrStep1Xors_def, Nat.cast_mul, Nat.cast_sub hτ_le]
      field_simp [(hm_sub_pos n₀).ne']
    rw [heq]; exact tendsto_partialRMAddCount_div_two_pow (Nat.log 2 r)
  have h2 := vetbr_step2_ratio_tendsto_zero r hτ hp hm ⟨C, hC⟩
  have h3 : Tendsto
      (fun n₀ : ℕ ↦ (vetbrStep3Xors (m n₀) τ r : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ)))
      atTop (𝓝 0) := by
    have heq :
        (fun n₀ : ℕ ↦ (vetbrStep3Xors (m n₀) τ r : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ))) =
          fun n₀ : ℕ ↦ (((r - 1 : ℕ) : ℝ) * (m n₀ : ℝ) + 0) / (2 : ℝ) ^ n₀ := by
      ext n₀
      have hτ_le : τ ≤ m n₀ := by
        rw [hm n₀]; exact Nat.le_mul_of_pos_left τ (by have := hp n₀; omega)
      rw [vetbrStep3Xors_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hτ_le]
      field_simp [(hm_sub_pos n₀).ne']; ring
    rw [heq]
    exact tendsto_linear_m_div_two_pow (Nat.cast_nonneg _) le_rfl hm ⟨C, hC⟩
  have hsum :
      (fun n₀ : ℕ ↦ (vetbrTotalXors (m n₀) τ r n₀ : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ))) =
        fun n₀ : ℕ ↦
          ((vetbrStep1Xors (m n₀) τ r n₀ : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ)) +
            (vetbrStep2Xors r n₀ (m n₀) : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ))) +
            (vetbrStep3Xors (m n₀) τ r : ℝ) / (((m n₀ : ℝ) - τ) * (2 ^ n₀ : ℝ)) := by
    ext n₀; rw [vetbrTotalXors_def]; push_cast; ring
  rw [hsum]; simpa using (h1.add h2).add h3

/-! ### Fast syndrome computation for Construction 3 (`\label{sec:v.b}`, lines 1198–1277) -/

/-- Syndrome vector $\mathbf{s} = (\mathbf{s}_0, \mathbf{s}_1, \mathbf{s}_2, \mathbf{s}_3)$ of
Construction 3: $\mathbf{s}^{\mathrm{T}} =
\mathcal{T}_{4, 2^{n_1}+4, m}(H') \mathbf{x}^{\mathrm{T}}$ with
$H' = [H \mid \widehat{I}_4]$. -/
noncomputable def vesip4Syndrome (m τ n₁ w : ℕ)
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) : Fin 4 → Fin (m - τ) → ZMod 2 :=
  fun i t ↦
    (blockTruncCirculant 4 (2 ^ n₁ + 1 + 3) m τ
        (esipMatrix (vandermondeESIP4Matrix m τ n₁ w)) *ᵥ
      Function.uncurry x) (i, t)

/-- Defining formula for `vesip4Syndrome`. -/
theorem vesip4Syndrome_def (m τ n₁ w : ℕ)
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) :
    vesip4Syndrome m τ n₁ w x = fun i t ↦
      (blockTruncCirculant 4 (2 ^ n₁ + 1 + 3) m τ
          (esipMatrix (vandermondeESIP4Matrix m τ n₁ w)) *ᵥ
        Function.uncurry x) (i, t) := by rfl

/-- Entrywise evaluation of `vesip4Syndrome`. -/
@[simp, grind =]
theorem vesip4Syndrome_apply (m τ n₁ w : ℕ)
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) (i : Fin 4) (t : Fin (m - τ)) :
    vesip4Syndrome m τ n₁ w x i t =
      (blockTruncCirculant 4 (2 ^ n₁ + 1 + 3) m τ
          (esipMatrix (vandermondeESIP4Matrix m τ n₁ w)) *ᵥ
        Function.uncurry x) (i, t) := by rfl

/-- Systematic decomposition of `vesip4Syndrome`:
$\mathbf{s}_i^{\mathrm{T}} = \mathbf{x}_{2^{n_1}+i}^{\mathrm{T}} + \sum_{j=0}^{2^{n_1}-1}
\mathcal{A}_{\tau,\tau}(h_j^i) \mathbf{x}_j^{\mathrm{T}}$. -/
theorem vesip4Syndrome_eq_add_sum (m τ n₁ w : ℕ)
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) (i : Fin 4) :
    vesip4Syndrome m τ n₁ w x i =
      x ⟨2 ^ n₁ + i.1, by omega⟩ +
        ∑ j : Fin (2 ^ n₁),
          truncCirculant m τ τ (vandermondeESIP4Node m τ n₁ w ⟨j.1, by omega⟩ ^ i.1) *ᵥ
            x ⟨j.1, by omega⟩ := by
  ext t
  simp only [vesip4Syndrome_apply, Matrix.mulVec, dotProduct, blockTruncCirculant_apply,
    Pi.add_apply, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair]
  have hadd : (∑ p : Fin (2 ^ n₁ + 1 + 3), ∑ c : Fin (m - τ),
      truncCirculant m τ τ (esipMatrix (vandermondeESIP4Matrix m τ n₁ w) i p) t c * x p c) =
      (∑ j : Fin (2 ^ n₁), ∑ c : Fin (m - τ), truncCirculant m τ τ
        (esipMatrix (vandermondeESIP4Matrix m τ n₁ w) i ⟨j.1, by omega⟩) t c *
        x ⟨j.1, by omega⟩ c) +
      (∑ k : Fin 4, ∑ c : Fin (m - τ), truncCirculant m τ τ
        (esipMatrix (vandermondeESIP4Matrix m τ n₁ w) i ⟨2 ^ n₁ + k.1, by omega⟩) t c *
        x ⟨2 ^ n₁ + k.1, by omega⟩ c) := by
    let e : Fin (2 ^ n₁ + 4) ≃ Fin (2 ^ n₁ + 1 + 3) := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]; rfl
  rw [hadd, add_comm]
  have htail : (∑ k : Fin 4, ∑ c : Fin (m - τ),
      truncCirculant m τ τ
        (esipMatrix (vandermondeESIP4Matrix m τ n₁ w) i ⟨2 ^ n₁ + k.1, by omega⟩) t c *
        x ⟨2 ^ n₁ + k.1, by omega⟩ c) = x ⟨2 ^ n₁ + i.1, by omega⟩ t := by
    rw [Finset.sum_eq_single i]
    · have hentry :
          esipMatrix (vandermondeESIP4Matrix m τ n₁ w) i ⟨2 ^ n₁ + i.1, by omega⟩ = 1 := by
        rw [esipMatrix_def]
        by_cases hk : i.1 = 0
        · have hi0 : i = 0 := Fin.ext hk; subst hi0
          rw [appendTailIdentity_apply_left _ _ (by omega : 2 ^ n₁ + 0 < 2 ^ n₁ + 1),
            vandermondeESIP4Matrix_apply]
          exact pow_zero _
        · rw [appendTailIdentity_apply_right _ _ (by omega : ¬ 2 ^ n₁ + i.1 < 2 ^ n₁ + 1)]
          have heq : i.1 = (2 ^ n₁ + i.1 - (2 ^ n₁ + 1)) + 1 := by omega
          exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
      rw [hentry, truncCirculant_diag_one]; simp [Matrix.one_apply]
    · intro k _ hki
      have hentry :
          esipMatrix (vandermondeESIP4Matrix m τ n₁ w) i ⟨2 ^ n₁ + k.1, by omega⟩ = 0 := by
        rw [esipMatrix_def]
        by_cases hk0 : k.1 = 0
        · have hk_fin : k = 0 := Fin.ext hk0; subst hk_fin
          rw [appendTailIdentity_apply_left _ _ (by omega : 2 ^ n₁ + 0 < 2 ^ n₁ + 1),
            vandermondeESIP4Matrix_apply,
            vandermondeESIP4Node_of_ge _ _ _ _ (by dsimp only; omega)]
          exact zero_pow (fun h ↦ hki (Fin.ext h).symm)
        · rw [appendTailIdentity_apply_right _ _ (by omega : ¬ 2 ^ n₁ + k.1 < 2 ^ n₁ + 1)]
          have hne : i.1 ≠ (2 ^ n₁ + k.1 - (2 ^ n₁ + 1)) + 1 := fun h ↦ hki (Fin.ext (by omega))
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [hentry, map_zero]; simp
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [esipMatrix_def, appendTailIdentity_apply_left _ _ (by omega : j.1 < 2 ^ n₁ + 1),
    vandermondeESIP4Matrix_apply]

/-- Shifted syndrome polynomial (`\label{eq:211}`, `main_arxiv.tex:1211`):
$Q(i, \{\mathbf{x}_j^*(x)\}) = \sum_{j=0}^{2^{n_1}-1} (h'_j + x^w)^i \cdot \mathbf{x}_j^*(x)$. -/
noncomputable def syndromePolyQ (m n₁ w i : ℕ)
    (z : Fin (2 ^ n₁) → TauCeti.BinaryCyclicRing m) : TauCeti.BinaryCyclicRing m :=
  ∑ j : Fin (2 ^ n₁),
    Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
      ((binarySubsetPoly j.1 + X ^ w) ^ i) * z j

/-- Defining sum formula for `syndromePolyQ`. -/
theorem syndromePolyQ_def (m n₁ w i : ℕ) (z : Fin (2 ^ n₁) → TauCeti.BinaryCyclicRing m) :
    syndromePolyQ m n₁ w i z =
      ∑ j : Fin (2 ^ n₁),
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
          ((binarySubsetPoly j.1 + X ^ w) ^ i) * z j := by rfl

/-- `syndromePolyQ` at $i = 0$ equals `syndromePolyP` at $i = 0$. -/
theorem syndromePolyQ_zero (m n₁ w : ℕ) (z : Fin (2 ^ n₁) → TauCeti.BinaryCyclicRing m) :
    syndromePolyQ m n₁ w 0 z = syndromePolyP m n₁ 0 z := by
  simp [syndromePolyQ_def, syndromePolyP_def]

/-- `syndromePolyQ` at $i = 1$: $Q(1) = P(1) + x^w P(0)$. -/
theorem syndromePolyQ_one (m n₁ w : ℕ) (z : Fin (2 ^ n₁) → TauCeti.BinaryCyclicRing m) :
    syndromePolyQ m n₁ w 1 z =
      syndromePolyP m n₁ 1 z +
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ w) *
          syndromePolyP m n₁ 0 z := by
  simp only [syndromePolyQ_def, syndromePolyP_def, pow_one, pow_zero, map_one, one_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, add_mul]

/-- `syndromePolyQ` at $i = 2$: $Q(2) = P(2) + x^{2w} P(0)$ over $\mathbb{F}_2$. -/
theorem syndromePolyQ_two (m n₁ w : ℕ) (z : Fin (2 ^ n₁) → TauCeti.BinaryCyclicRing m) :
    syndromePolyQ m n₁ w 2 z =
      syndromePolyP m n₁ 2 z +
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (2 * w)) *
          syndromePolyP m n₁ 0 z := by
  simp only [syndromePolyQ_def, syndromePolyP_def, pow_zero, map_one, one_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : (binarySubsetPoly j.1 + (X : (ZMod 2)[X]) ^ w) ^ 2 =
      binarySubsetPoly j.1 ^ 2 + X ^ (2 * w) := by
    rw [add_pow_char _ _ 2, ← pow_mul, mul_comm w 2]
  rw [hsq, map_add, add_mul]

/-- `syndromePolyQ` at $i = 3$: $Q(3) = P(3) + x^w P(2) + x^{2w} P(1) + x^{3w} P(0)$ over
$\mathbb{F}_2$. -/
theorem syndromePolyQ_three (m n₁ w : ℕ) (z : Fin (2 ^ n₁) → TauCeti.BinaryCyclicRing m) :
    syndromePolyQ m n₁ w 3 z =
      syndromePolyP m n₁ 3 z +
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ w) *
          syndromePolyP m n₁ 2 z +
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (2 * w)) *
          syndromePolyP m n₁ 1 z +
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (3 * w)) *
          syndromePolyP m n₁ 0 z := by
  simp only [syndromePolyQ_def, syndromePolyP_def, pow_one, pow_zero, map_one, one_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : (binarySubsetPoly j.1 + (X : (ZMod 2)[X]) ^ w) ^ 2 =
      binarySubsetPoly j.1 ^ 2 + X ^ (2 * w) := by
    rw [add_pow_char _ _ 2, ← pow_mul, mul_comm w 2]
  have hcube : (binarySubsetPoly j.1 + (X : (ZMod 2)[X]) ^ w) ^ 3 =
      binarySubsetPoly j.1 ^ 3 + X ^ w * binarySubsetPoly j.1 ^ 2 +
        X ^ (2 * w) * binarySubsetPoly j.1 + X ^ (3 * w) := by
    have hx3 : (X : (ZMod 2)[X]) ^ (2 * w) * X ^ w = X ^ (3 * w) := by
      rw [← pow_add, show 2 * w + w = 3 * w by ring]
    rw [pow_succ, hsq]; linear_combination -hx3
  rw [hcube, map_add, map_add, map_add, map_mul, map_mul]; ring

/-- Unified expansion (`\label{eq:35}`, `main_arxiv.tex:1222-1238`) of `syndromePolyQ` in terms
of `syndromePolyP` for every $i \in [0, 4)$. -/
theorem syndromePolyQ_eq_syndromePolyP (m n₁ w : ℕ)
    (z : Fin (2 ^ n₁) → TauCeti.BinaryCyclicRing m) (i : Fin 4) :
    syndromePolyQ m n₁ w i.1 z =
      match i.1 with
      | 0 => syndromePolyP m n₁ 0 z
      | 1 => syndromePolyP m n₁ 1 z +
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ w) *
            syndromePolyP m n₁ 0 z
      | 2 => syndromePolyP m n₁ 2 z +
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (2 * w)) *
            syndromePolyP m n₁ 0 z
      | _ => syndromePolyP m n₁ 3 z +
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ w) *
            syndromePolyP m n₁ 2 z +
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (2 * w)) *
            syndromePolyP m n₁ 1 z +
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (3 * w)) *
            syndromePolyP m n₁ 0 z := by
  fin_cases i
  · exact syndromePolyQ_zero m n₁ w z
  · exact syndromePolyQ_one m n₁ w z
  · exact syndromePolyQ_two m n₁ w z
  · exact syndromePolyQ_three m n₁ w z

/-- Step-2 polynomial $Q(i, \{\mathbf{x}_j^*(x)\})$ for Construction 3 computed via Step 1
(`partialRM n₁ 2` through `vetbrStep2Poly`) and Equation `\label{eq:35}`. -/
noncomputable def vesip4Step2PolyQ (m τ n₁ w : ℕ)
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) (i : Fin 4) :
    TauCeti.BinaryCyclicRing m :=
  let P := vetbrStep2Poly m τ 4 n₁ (fun j ↦ x ⟨j.1, by omega⟩)
  match i.1 with
  | 0 => P 0
  | 1 => P 1 + Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ w) * P 0
  | 2 => P 2 + Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (2 * w)) * P 0
  | _ => P 3 + Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ w) * P 2 +
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (2 * w)) * P 1 +
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (3 * w)) * P 0

/-- Defining formula for `vesip4Step2PolyQ`. -/
theorem vesip4Step2PolyQ_def (m τ n₁ w : ℕ)
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) (i : Fin 4) :
    vesip4Step2PolyQ m τ n₁ w x i =
      let P := vetbrStep2Poly m τ 4 n₁ (fun j ↦ x ⟨j.1, by omega⟩)
      match i.1 with
      | 0 => P 0
      | 1 => P 1 + Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ w) * P 0
      | 2 =>
          P 2 + Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (2 * w)) * P 0
      | _ => P 3 + Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ w) * P 2 +
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (2 * w)) * P 1 +
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (3 * w)) * P 0 := by
  rfl

theorem vesip4Step2PolyQ_eq_syndromePolyQ (m τ n₁ w : ℕ)
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) (i : Fin 4) :
    vesip4Step2PolyQ m τ n₁ w x i =
      syndromePolyQ m n₁ w i.1
        (fun j ↦ revVecToPoly m (zeroPadTail m τ (x ⟨j.1, by omega⟩))) := by
  rw [vesip4Step2PolyQ_def, syndromePolyQ_eq_syndromePolyP]
  simp only [vetbrStep2Poly_eq_syndromePolyP]; rfl

/-- Three-step fast syndrome computation (`main_arxiv.tex:1216-1220`) for Construction 3
($r = 4$). -/
noncomputable def vesip4FastSyndrome (m τ n₁ w : ℕ) [NeZero m]
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) : Fin 4 → Fin (m - τ) → ZMod 2 :=
  fun i t ↦
    let sStarPoly :=
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) ((1 + X ^ τ) ^ i.1) *
        vesip4Step2PolyQ m τ n₁ w x i
    x ⟨2 ^ n₁ + i.1, by omega⟩ t +
      (revVecToPolyEquiv m).symm sStarPoly ⟨t.1, lt_of_lt_of_le t.2 (Nat.sub_le m τ)⟩

/-- Defining formula for `vesip4FastSyndrome`. -/
theorem vesip4FastSyndrome_def (m τ n₁ w : ℕ) [NeZero m]
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) :
    vesip4FastSyndrome m τ n₁ w x = fun i t ↦
      let sStarPoly :=
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) ((1 + X ^ τ) ^ i.1) *
          vesip4Step2PolyQ m τ n₁ w x i
      x ⟨2 ^ n₁ + i.1, by omega⟩ t +
        (revVecToPolyEquiv m).symm sStarPoly ⟨t.1, lt_of_lt_of_le t.2 (Nat.sub_le m τ)⟩ := by rfl

/-- Exact correctness of the 3-step fast syndrome algorithm for Construction 3:
`vesip4FastSyndrome m τ n₁ w x = vesip4Syndrome m τ n₁ w x`. -/
theorem vesip4FastSyndrome_eq_vesip4Syndrome (m τ n₁ w : ℕ) [NeZero m]
    (x : Fin (2 ^ n₁ + 1 + 3) → Fin (m - τ) → ZMod 2) :
    vesip4FastSyndrome m τ n₁ w x = vesip4Syndrome m τ n₁ w x := by
  ext i t
  rw [vesip4FastSyndrome_def, vesip4Syndrome_eq_add_sum]
  dsimp only; simp only [Pi.add_apply, Finset.sum_apply]; congr 1
  rw [vesip4Step2PolyQ_eq_syndromePolyQ, syndromePolyQ_def]
  have hrev_sum :
      (∑ j : Fin (2 ^ n₁),
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
            ((binarySubsetPoly j.1 + X ^ w) ^ i.1) *
          revVecToPoly m (zeroPadTail m τ (x ⟨j.1, by omega⟩))) =
        revVecToPoly m (∑ j : Fin (2 ^ n₁),
          TauCeti.circLift m (Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
            ((binarySubsetPoly j.1 + X ^ w) ^ i.1)) *ᵥ zeroPadTail m τ (x ⟨j.1, by omega⟩)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (revVecToPoly_circLift_mulVec m _ _).symm
  rw [hrev_sum, ← revVecToPoly_circLift_mulVec, ← revVecToPolyEquiv_apply,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_sum, Finset.sum_apply]
  symm; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [truncCirculant_mulVec_eq_take_circLift, vandermondeESIP4Node_of_lt _ _ _ _ j.2,
    mul_comm (binarySubsetPoly j.1 + X ^ w) (1 + X ^ τ), map_mul, mul_pow, map_mul,
    ← Matrix.mulVec_mulVec, ← map_pow, ← map_pow]

/-- Step-1 binary XOR count for `vesip4FastSyndrome` (`Nat.log 2 4 = 2`). -/
def vesip4Step1Xors (m τ n₁ : ℕ) : ℕ := (m - τ) * partialRMAddCount n₁ 2

theorem vesip4Step1Xors_def (m τ n₁ : ℕ) :
    vesip4Step1Xors m τ n₁ = (m - τ) * partialRMAddCount n₁ 2 := by rfl

/-- Step-2 binary XOR bound for `vesip4FastSyndrome` (computing $P(0..3)$ plus 5 shift-add terms
in `\label{eq:35}`). -/
def vesip4Step2Xors (n₁ m : ℕ) : ℕ := vetbrStep2Xors 4 n₁ m + 5 * (m * m + m)

theorem vesip4Step2Xors_def (n₁ m : ℕ) :
    vesip4Step2Xors n₁ m = vetbrStep2Xors 4 n₁ m + 5 * (m * m + m) := by rfl

/-- Step-3 binary XOR bound for `vesip4FastSyndrome` (`3` circulant multiplications for
$i \in \{1, 2, 3\}$ plus `4` vector additions with $\mathbf{x}_{2^{n_1}+i}$). -/
def vesip4Step3Xors (m τ : ℕ) : ℕ := 3 * m * (m - τ) + 4 * (m - τ)

theorem vesip4Step3Xors_def (m τ : ℕ) :
    vesip4Step3Xors m τ = 3 * m * (m - τ) + 4 * (m - τ) := by rfl

/-- Total binary XOR complexity bound for `vesip4FastSyndrome`. -/
def vesip4TotalXors (m τ n₁ : ℕ) : ℕ :=
  vesip4Step1Xors m τ n₁ + vesip4Step2Xors n₁ m + vesip4Step3Xors m τ

theorem vesip4TotalXors_def (m τ n₁ : ℕ) :
    vesip4TotalXors m τ n₁ =
      vesip4Step1Xors m τ n₁ + vesip4Step2Xors n₁ m + vesip4Step3Xors m τ := by rfl

/-- **Asymptotic complexity of Construction 3 syndrome computation** (`main_arxiv.tex:1272-1275`):
for fixed $\tau \ge 1$ and $m(n_1) = p(n_1) \tau$ with $2 \le p(n_1) = O(n_1)$, the total XOR
count per data bit (across $2^{n_1} + 4$ columns) converges to $3 = \lfloor \lg 4 \rfloor + 1$ as
$n_1 \to \infty$. -/
theorem vesip4_asymptotic_xor_tendsto {τ : ℕ} (hτ : 1 ≤ τ)
    {p m : ℕ → ℕ} (hp : ∀ n₁, 2 ≤ p n₁) (hm : ∀ n₁, m n₁ = p n₁ * τ)
    (hp_ub : ∃ C : ℝ, ∀ᶠ n₁ in atTop, (p n₁ : ℝ) ≤ C * n₁) :
    Tendsto
      (fun n₁ : ℕ ↦
        (vesip4TotalXors (m n₁) τ n₁ : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)))
      atTop (𝓝 3) := by
  obtain ⟨C, hC⟩ := hp_ub
  have hm_sub_pos : ∀ n₁, (0 : ℝ) < (m n₁ : ℝ) - τ :=
    fun n₁ ↦ sub_tau_pos hτ (by have := hp n₁; omega) (hm n₁)
  have hcol_ratio :
      Tendsto (fun n₁ : ℕ ↦ (2 ^ n₁ : ℝ) / ((2 ^ n₁ : ℝ) + 4)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n₁ : ℕ ↦ 4 / (2 : ℝ) ^ n₁) atTop (𝓝 0) := by
      have hb := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two : (1 : ℝ) < 2)
      simpa [div_eq_mul_inv, pow_zero, mul_zero] using tendsto_const_nhds.mul hb
    have hinv_lim := (tendsto_const_nhds.add hinv).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have heq : (fun n₁ : ℕ ↦ (2 ^ n₁ : ℝ) / ((2 ^ n₁ : ℝ) + 4)) =
        fun n₁ : ℕ ↦ (1 + 4 / (2 : ℝ) ^ n₁)⁻¹ := by
      ext n₁
      field_simp [(by positivity : (2 ^ n₁ : ℝ) ≠ 0), (by positivity : (2 ^ n₁ : ℝ) + 4 ≠ 0)]
    rw [heq]; simpa using hinv_lim
  have h1 : Tendsto
      (fun n₁ : ℕ ↦ (vesip4Step1Xors (m n₁) τ n₁ : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)))
      atTop (𝓝 3) := by
    have heq :
        (fun n₁ : ℕ ↦
            (vesip4Step1Xors (m n₁) τ n₁ : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4))) =
          fun n₁ : ℕ ↦
            ((partialRMAddCount n₁ 2 : ℝ) / (2 ^ n₁ : ℝ)) *
              ((2 ^ n₁ : ℝ) / ((2 ^ n₁ : ℝ) + 4)) := by
      ext n₁
      have hτ_le : τ ≤ m n₁ := by
        rw [hm n₁]; exact Nat.le_mul_of_pos_left τ (by have := hp n₁; omega)
      rw [vesip4Step1Xors_def, Nat.cast_mul, Nat.cast_sub hτ_le]
      field_simp [(hm_sub_pos n₁).ne', (by positivity : (2 ^ n₁ : ℝ) ≠ 0)]
    rw [heq]
    simpa [show ((2 : ℝ) + 1) * 1 = 3 by norm_num] using
      (tendsto_partialRMAddCount_div_two_pow 2).mul hcol_ratio
  have h2a : Tendsto
      (fun n₁ : ℕ ↦ (vetbrStep2Xors 4 n₁ (m n₁) : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (vetbr_step2_ratio_tendsto_zero 4 hτ hp hm ⟨C, hC⟩)
      (Eventually.of_forall fun n₁ ↦
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hm_sub_pos n₁).le (by positivity)))
      (Eventually.of_forall fun n₁ ↦ ?_)
    have hpos1 : (0 : ℝ) < ((m n₁ : ℝ) - τ) * (2 ^ n₁ : ℝ) :=
      mul_pos (hm_sub_pos n₁) (by positivity)
    have hle_den : ((m n₁ : ℝ) - τ) * (2 ^ n₁ : ℝ) ≤ ((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4) := by
      have hm_nn := (hm_sub_pos n₁).le; nlinarith
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 hle_den
  have h2b : Tendsto
      (fun n₁ : ℕ ↦
        ((5 * (m n₁ * m n₁ + m n₁) : ℕ) : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_linear_m_div_two_pow (by norm_num : (0 : ℝ) ≤ 20) le_rfl hm ⟨C, hC⟩)
      (Eventually.of_forall fun n₁ ↦
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hm_sub_pos n₁).le (by positivity)))
      (Eventually.of_forall fun n₁ ↦ ?_)
    have hp2 : (2 : ℝ) ≤ p n₁ := by exact_mod_cast hp n₁
    have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
    have hm_cast : (m n₁ : ℝ) = (p n₁ : ℝ) * (τ : ℝ) := by exact_mod_cast hm n₁
    have hm_ge2 : (2 : ℝ) ≤ m n₁ := by nlinarith
    have hm_sub_ge : (m n₁ : ℝ) / 2 ≤ (m n₁ : ℝ) - τ := by nlinarith
    have hnum : ((5 * (m n₁ * m n₁ + m n₁) : ℕ) : ℝ) ≤ 10 * (m n₁ : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hden : ((m n₁ : ℝ) / 2) * (2 : ℝ) ^ n₁ ≤ ((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4) := by
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ n₁ := by positivity
      have hm_nn := (hm_sub_pos n₁).le; nlinarith
    calc
      ((5 * (m n₁ * m n₁ + m n₁) : ℕ) : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4))
          ≤ (10 * (m n₁ : ℝ) ^ 2) / (((m n₁ : ℝ) / 2) * (2 : ℝ) ^ n₁) :=
            div_le_div₀ (by positivity) hnum (mul_pos (by linarith) (by positivity)) hden
      _ = (20 * (m n₁ : ℝ) + 0) / (2 : ℝ) ^ n₁ := by
            have hm_pos : (m n₁ : ℝ) ≠ 0 := by linarith
            field_simp [hm_pos]; ring
  have h3 : Tendsto
      (fun n₁ : ℕ ↦ (vesip4Step3Xors (m n₁) τ : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_linear_m_div_two_pow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 4) hm
        ⟨C, hC⟩)
      (Eventually.of_forall fun n₁ ↦
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hm_sub_pos n₁).le (by positivity)))
      (Eventually.of_forall fun n₁ ↦ ?_)
    have hτ_le : τ ≤ m n₁ := by
      rw [hm n₁]; exact Nat.le_mul_of_pos_left τ (by have := hp n₁; omega)
    have hcancel : (vesip4Step3Xors (m n₁) τ : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)) =
        (3 * (m n₁ : ℝ) + 4) / ((2 ^ n₁ : ℝ) + 4) := by
      rw [vesip4Step3Xors_def, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hτ_le]
      push_cast; field_simp [(hm_sub_pos n₁).ne']
    rw [hcancel]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith : (2 : ℝ) ^ n₁ ≤ _)
  have hsum :
      (fun n₁ : ℕ ↦
          (vesip4TotalXors (m n₁) τ n₁ : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4))) =
        fun n₁ : ℕ ↦
          ((vesip4Step1Xors (m n₁) τ n₁ : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)) +
            ((vetbrStep2Xors 4 n₁ (m n₁) : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)) +
              ((5 * (m n₁ * m n₁ + m n₁) : ℕ) : ℝ) /
                (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)))) +
            (vesip4Step3Xors (m n₁) τ : ℝ) / (((m n₁ : ℝ) - τ) * ((2 ^ n₁ : ℝ) + 4)) := by
    ext n₁; rw [vesip4TotalXors_def, vesip4Step2Xors_def]; push_cast; ring
  rw [hsum]; simpa using (h1.add (h2a.add h2b)).add h3

end Papers.arxiv_2310_08271
