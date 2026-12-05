module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Pressure
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.PSeries

/-!
# Core Definitions and Thermodynamic Potential for Geometric-Mean Partial-Quotient Sets

Core definitions, thermodynamic potential regularity, and partition-sum comparisons for the
linear-gap geometric-mean continued-fraction sets `E_f(ψ)` and `E_B` (`arXiv:2309.00353`), stated
on canonical `GenContFract` continued-fraction, cylinder, and Gauss-pressure foundations under
standard Lean axioms:

1. **Linear index gaps and growth rates (`linearGap`, `logB`, `logb`)**: affine index function
   `f(n) = d * n + t`, lower exponential growth limit `logB`, and double-logarithmic growth limit
   `logb` guarded against nonpositive arguments.
2. **Target limsup sets (`geomMeanSet`, `constBaseSet`)**: geometric-mean limsup set `E_f(ψ)` and
   constant-base specialization `E_B`, equivalence via `n`-th powers under `∀ᶠ n, 0 ≤ ψ n`,
   monotonicity, and eventual-comparison inclusions.
3. **Word continuants and thermodynamic potential (`wordSeq`, `cfPotential`)**: 1-indexed padded
   word sequences with Khintchine concatenation bounds, potential
   `φ_{B,s}(x) = 2 * s * log x - (2 * s - 1) * log B`, exact agreement with
   `-s * log |deriv gaussMap x| - (2 * s - 1) * log B` on `(0, 1) \ ℚ`, finite first variation,
   and vanishing `n`-th variation as `n → ∞`.
4. **Critical dimensions and partition sums (`critDim`, `levelCritSum`, `levelCritDim`)**:
   pressure threshold `s_B(A)`, `ℝ≥0∞`-valued level-`n` partition sum, finite-level critical
   exponent `s_B(A, n)`, and explicit `B^((2s-1) t)` / `2^(2s)` comparisons with
   `gaussPartitionSum`.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter GenContFract Set
open scoped ENNReal Topology

/-! ### Linear Index Gap and Growth Limits -/

/-- Linear index-gap function `f(n) = d * n + t`. -/
def linearGap (d t n : ℕ) : ℕ := d * n + t

theorem linearGap_def (d t n : ℕ) : linearGap d t n = d * n + t := by rfl

@[simp, grind =]
theorem linearGap_apply (d t n : ℕ) : linearGap d t n = d * n + t := by rfl

/-- Positivity `1 ≤ linearGap d t n` whenever `1 ≤ d` and `1 ≤ n`. -/
theorem one_le_linearGap {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ linearGap d t n := by
  rw [linearGap_apply]
  have := Nat.mul_le_mul hd hn
  omega

/-- Strict monotonicity of `linearGap d t` when `1 ≤ d`. -/
theorem strictMono_linearGap {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : StrictMono (linearGap d t) :=
  fun _ _ hmn ↦ by
    simp only [linearGap_apply]
    have := Nat.mul_lt_mul_of_pos_left hmn hd
    omega

/-- Lower exponential growth rate `log B = liminf_{n → ∞} log(ψ n) / (d * n)` in `EReal`. -/
noncomputable def logB (d : ℕ) (ψ : ℕ → ℝ) : EReal :=
  Filter.liminf (fun n : ℕ ↦ ((Real.log (ψ n) / ((d : ℝ) * (n : ℝ)) : ℝ) : EReal)) atTop

theorem logB_def (d : ℕ) (ψ : ℕ → ℝ) :
    logB d ψ =
      Filter.liminf (fun n : ℕ ↦ ((Real.log (ψ n) / ((d : ℝ) * (n : ℝ)) : ℝ) : EReal)) atTop := by
  rfl

/-- Lower double-logarithmic growth rate `log b = liminf_{n → ∞} log(log(ψ n)) / (d * n ^ 2)` in
`EReal`, guarded by `1 < ψ n` so `Real.log` is only applied to positive values. -/
noncomputable def logb (d : ℕ) (ψ : ℕ → ℝ) : EReal :=
  Filter.liminf
    (fun n : ℕ ↦
      if 1 < ψ n then ((Real.log (Real.log (ψ n)) / ((d : ℝ) * (n : ℝ) ^ 2) : ℝ) : EReal)
      else ⊥)
    atTop

theorem logb_def (d : ℕ) (ψ : ℕ → ℝ) :
    logb d ψ =
      Filter.liminf
        (fun n : ℕ ↦
          if 1 < ψ n then ((Real.log (Real.log (ψ n)) / ((d : ℝ) * (n : ℝ) ^ 2) : ℝ) : EReal)
          else ⊥)
        atTop := by
  rfl

/-! ### Geometric-Mean and Constant-Base Target Sets -/

/-- Geometric-mean partial-quotient limsup set `E_f(ψ)` with linear gap `f(n) = d * n + t`. -/
def geomMeanSet (d t : ℕ) (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 |
    ∃ᶠ n in atTop,
      ψ n ≤ (∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)) ^ ((n : ℝ)⁻¹)}

theorem geomMeanSet_def (d t : ℕ) (ψ : ℕ → ℝ) :
    geomMeanSet d t ψ =
      {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop,
          ψ n ≤ (∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)) ^ ((n : ℝ)⁻¹)} := by
  rfl

@[simp, grind =]
theorem mem_geomMeanSet_iff {d t : ℕ} {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ geomMeanSet d t ψ ↔
      x ∈ Ico (0 : ℝ) 1 ∧
        ∃ᶠ n in atTop,
          ψ n ≤ (∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)) ^ ((n : ℝ)⁻¹) := by
  rfl

/-- Every point of `geomMeanSet d t ψ` lies in `[0, 1)`. -/
theorem geomMeanSet_subset_Ico (d t : ℕ) (ψ : ℕ → ℝ) : geomMeanSet d t ψ ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Equivalence between the geometric-mean condition and the `n`-th power product inequality
when `ψ` is eventually nonnegative. -/
theorem mem_geomMeanSet_iff_pow {d t : ℕ} {ψ : ℕ → ℝ} (hψ : ∀ᶠ n in atTop, 0 ≤ ψ n) {x : ℝ} :
    x ∈ geomMeanSet d t ψ ↔
      x ∈ Ico (0 : ℝ) 1 ∧
        ∃ᶠ n in atTop,
          ψ n ^ n ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ) := by
  rw [mem_geomMeanSet_iff]
  refine and_congr_right fun _ ↦ Filter.frequently_congr ?_
  filter_upwards [eventually_ge_atTop 1, hψ] with n hn hψn
  set P : ℝ := ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro h
    calc
      ψ n ^ n ≤ (P ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ hψn h n
      _ = (P ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
      _ = P := by rw [← Real.rpow_mul hP, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  · intro h
    calc
      ψ n = (ψ n ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) := by
        rw [← Real.rpow_mul hψn, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      _ = (ψ n ^ n) ^ ((n : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ ≤ P ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hψn n) h (inv_nonneg.mpr hn_pos.le)

/-- Antitonicity of `geomMeanSet` under eventual pointwise comparison of threshold functions. -/
theorem geomMeanSet_anti_func {d t : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} (h : ∀ᶠ n in atTop, ψ₁ n ≤ ψ₂ n) :
    geomMeanSet d t ψ₂ ⊆ geomMeanSet d t ψ₁ := fun _ hx ↦ by
  rw [mem_geomMeanSet_iff] at hx ⊢
  refine ⟨hx.1, (hx.2.and_eventually h).mono fun _ h' ↦ h'.2.trans h'.1⟩

/-- Constant-base limsup set `E_B = {x ∈ [0, 1) | ∃ᶠ n, ∏_{i=1}^n a_{i f(n)}(x) ≥ B^{d n^2}}`. -/
def constBaseSet (d t : ℕ) (B : ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 |
    ∃ᶠ n in atTop,
      B ^ (d * n ^ 2) ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)}

theorem constBaseSet_def (d t : ℕ) (B : ℝ) :
    constBaseSet d t B =
      {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop,
          B ^ (d * n ^ 2) ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)} := by
  rfl

@[simp, grind =]
theorem mem_constBaseSet_iff {d t : ℕ} {B x : ℝ} :
    x ∈ constBaseSet d t B ↔
      x ∈ Ico (0 : ℝ) 1 ∧
        ∃ᶠ n in atTop,
          B ^ (d * n ^ 2) ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ) := by
  rfl

/-- Every point of `constBaseSet d t B` lies in `[0, 1)`. -/
theorem constBaseSet_subset_Ico (d t : ℕ) (B : ℝ) : constBaseSet d t B ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Antitonicity of `constBaseSet` in the base parameter `0 ≤ B₁ ≤ B₂`. -/
theorem constBaseSet_anti {d t : ℕ} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    constBaseSet d t B₂ ⊆ constBaseSet d t B₁ := fun _ hx ↦ by
  rw [mem_constBaseSet_iff] at hx ⊢
  exact ⟨hx.1, hx.2.mono fun n hn ↦ (pow_le_pow_left₀ hB₁ hB _).trans hn⟩

/-- For `0 ≤ B`, `geomMeanSet d t (fun n ↦ B ^ (d * n))` coincides with `constBaseSet d t B`. -/
theorem geomMeanSet_const_pow_eq (d t : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    geomMeanSet d t (fun n ↦ B ^ (d * n)) = constBaseSet d t B := by
  ext x
  rw [mem_geomMeanSet_iff_pow (Eventually.of_forall fun n ↦ pow_nonneg hB _), mem_constBaseSet_iff]
  simp only [← pow_mul]
  refine and_congr_right fun _ ↦ Filter.frequently_congr (Eventually.of_forall fun n ↦ ?_)
  rw [show d * n * n = d * n ^ 2 by ring]

/-- If `ψ n ≤ B ^ (d * n)` eventually (`0 ≤ B`), then `constBaseSet d t B ⊆ geomMeanSet d t ψ`. -/
theorem constBaseSet_subset_geomMeanSet_of_eventually_le {d t : ℕ} {B : ℝ} {ψ : ℕ → ℝ}
    (hB : 0 ≤ B) (hψ : ∀ᶠ n in atTop, ψ n ≤ B ^ (d * n)) :
    constBaseSet d t B ⊆ geomMeanSet d t ψ := by
  rw [← geomMeanSet_const_pow_eq d t hB]
  exact geomMeanSet_anti_func hψ

/-- If `B ^ (d * n) ≤ ψ n` eventually (`0 ≤ B`), then `geomMeanSet d t ψ ⊆ constBaseSet d t B`. -/
theorem geomMeanSet_subset_constBaseSet_of_eventually_le {d t : ℕ} {B : ℝ} {ψ : ℕ → ℝ}
    (hB : 0 ≤ B) (hψ : ∀ᶠ n in atTop, B ^ (d * n) ≤ ψ n) :
    geomMeanSet d t ψ ⊆ constBaseSet d t B := by
  rw [← geomMeanSet_const_pow_eq d t hB]
  exact geomMeanSet_anti_func hψ

/-- If `B ^ (d * n) < ψ n` eventually (`0 ≤ B`), then `geomMeanSet d t ψ ⊆ constBaseSet d t B`. -/
theorem geomMeanSet_subset_constBaseSet_of_eventually_gt {d t : ℕ} {B : ℝ} {ψ : ℕ → ℝ}
    (hB : 0 ≤ B) (hψ : ∀ᶠ n in atTop, B ^ (d * n) < ψ n) :
    geomMeanSet d t ψ ⊆ constBaseSet d t B :=
  geomMeanSet_subset_constBaseSet_of_eventually_le hB (hψ.mono fun _ h ↦ h.le)

/-! ### Word Continuants and Thermodynamic Potential -/

/-- `1`-indexed padded sequence representing a finite word `w : Fin n → ℕ`, returning `1` outside
`1 ≤ j ≤ n`. -/
def wordSeq {n : ℕ} (w : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ n then w ⟨j - 1, by omega⟩ else 1

theorem wordSeq_def {n : ℕ} (w : Fin n → ℕ) (j : ℕ) :
    wordSeq w j = if h : 1 ≤ j ∧ j ≤ n then w ⟨j - 1, by omega⟩ else 1 := by rfl

@[simp, grind =]
theorem wordSeq_apply {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : wordSeq w (i.1 + 1) = w i := by
  rw [wordSeq_def]
  split_ifs
  · exact congrArg w (Fin.ext (by simp))
  · omega

/-- Every entry of `wordSeq w` is at least `1` when all letters of `w` are at least `1`. -/
theorem one_le_wordSeq {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (j : ℕ) :
    1 ≤ wordSeq w j := by
  rw [wordSeq_def]
  split_ifs
  · exact hw _
  · exact le_rfl

private lemma cfDenSeq_wordSeq_append_left {m n : ℕ} (u : Fin m → ℕ) (v : Fin n → ℕ) :
    cfDenSeq (wordSeq (Fin.append u v)) m = cfDenSeq (wordSeq u) m := by
  refine cfDenSeq_congr fun j hj1 hjm ↦ ?_
  rw [wordSeq_def, wordSeq_def]
  split_ifs <;> try omega
  have hidx : (⟨j - 1, by omega⟩ : Fin (m + n)) = Fin.castAdd n ⟨j - 1, by omega⟩ := rfl
  rw [hidx, Fin.append_left]

private lemma cfDenSeq_wordSeq_append_right {m n : ℕ} (u : Fin m → ℕ) (v : Fin n → ℕ) :
    cfDenSeq (fun i ↦ wordSeq (Fin.append u v) (m + i)) n = cfDenSeq (wordSeq v) n := by
  refine cfDenSeq_congr fun j hj1 hjn ↦ ?_
  rw [wordSeq_def, wordSeq_def]
  split_ifs <;> try omega
  have hidx : (⟨m + j - 1, by omega⟩ : Fin (m + n)) = Fin.natAdd m ⟨j - 1, by omega⟩ := by
    ext; simp; omega
  rw [hidx, Fin.append_right]

/-- Khintchine concatenation lower bound for finite-word continuants. -/
theorem cfDenSeq_wordSeq_append {m n : ℕ} (u : Fin m → ℕ) (v : Fin n → ℕ) :
    cfDenSeq (wordSeq u) m * cfDenSeq (wordSeq v) n ≤
      cfDenSeq (wordSeq (Fin.append u v)) (m + n) := by
  rw [← cfDenSeq_wordSeq_append_left u v, ← cfDenSeq_wordSeq_append_right u v]
  exact cfDenSeq_mul_le (wordSeq (Fin.append u v)) m n

/-- Khintchine concatenation upper bound for finite-word continuants. -/
theorem cfDenSeq_wordSeq_append_le_two_mul {m n : ℕ} {u : Fin m → ℕ} {v : Fin n → ℕ}
    (hu : ∀ i, 1 ≤ u i) (hv : ∀ i, 1 ≤ v i) :
    cfDenSeq (wordSeq (Fin.append u v)) (m + n) ≤
      2 * (cfDenSeq (wordSeq u) m * cfDenSeq (wordSeq v) n) := by
  rw [← cfDenSeq_wordSeq_append_left u v, ← cfDenSeq_wordSeq_append_right u v]
  refine cfDenSeq_add_le_two_mul fun j _ _ ↦ one_le_wordSeq (fun i ↦ ?_) j
  exact Fin.addCases (fun k ↦ by simpa using hu k) (fun k ↦ by simpa using hv k) i

/-- Iterated block-product lower bound for `cfDenSeq` over `k` consecutive length-`m` words. -/
theorem cfDenSeq_wordSeq_Icc_le_mul (a : ℕ → ℕ) (k m : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, cfDenSeq (wordSeq fun r : Fin m ↦ a ((i - 1) * m + r.1 + 1)) m ≤
      cfDenSeq a (k * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Nat.add_sub_cancel,
      show (k + 1) * m = k * m + m by ring]
    have hblk :
        cfDenSeq (wordSeq fun r : Fin m ↦ a (k * m + r.1 + 1)) m =
          cfDenSeq (fun i ↦ a (k * m + i)) m := by
      refine cfDenSeq_congr fun j hj1 hjm ↦ ?_
      rw [wordSeq_def]
      split_ifs <;> try omega
      exact congrArg a (by dsimp; omega)
    rw [hblk]
    exact (Nat.mul_le_mul_right _ ih).trans (cfDenSeq_mul_le a (k * m) m)

/-- Thermodynamic potential `φ_{B,s}(x) = 2 * s * log x - (2 * s - 1) * log B`. -/
noncomputable def cfPotential (B s x : ℝ) : ℝ :=
  2 * s * Real.log x - (2 * s - 1) * Real.log B

theorem cfPotential_def (B s x : ℝ) :
    cfPotential B s x = 2 * s * Real.log x - (2 * s - 1) * Real.log B := by rfl

@[simp, grind =]
theorem cfPotential_apply (B s x : ℝ) :
    cfPotential B s x = 2 * s * Real.log x - (2 * s - 1) * Real.log B := by rfl

/-- On irrational numbers `x ∈ (0, 1)`, `cfPotential B s x` equals
`-s * log |deriv gaussMap x| - (2 * s - 1) * log B`. -/
theorem cfPotential_eq_neg_mul_log_abs_deriv_gaussMap (B s : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x) :
    cfPotential B s x = -s * Real.log |deriv gaussMap x| - (2 * s - 1) * Real.log B := by
  rw [cfPotential_apply, abs_deriv_gaussMap_of_irrational (Ioo_subset_Ico_self hx) hx_irr,
    Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- On `gaussFullSubshift`, `cfPotential B s` coincides with
`gaussGeomPotential s (-(2 * s - 1) * Real.log B)`. -/
theorem cfPotential_eq_gaussGeomPotential_of_mem_gaussFullSubshift (B s : ℝ) {x : ℝ}
    (hx : x ∈ gaussFullSubshift) :
    cfPotential B s x = gaussGeomPotential s (-(2 * s - 1) * Real.log B) x := by
  have hmem := mem_gaussFullSubshift_iff.mp hx
  rw [cfPotential_eq_neg_mul_log_abs_deriv_gaussMap B s (gaussFullSubshift_subset_Ioo hx) hmem.2,
    gaussGeomPotential_def]
  ring

private lemma gaussCylinderVar_cfPotential_eq (B s : ℝ) (n : ℕ) :
    gaussCylinderVar (cfPotential B s) n =
      gaussCylinderVar (gaussGeomPotential s (-(2 * s - 1) * Real.log B)) n := by
  rw [gaussCylinderVar_def, gaussCylinderVar_def]
  refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦
    iSup_congr fun _ ↦ ?_
  rw [cfPotential_eq_gaussGeomPotential_of_mem_gaussFullSubshift B s hx,
    cfPotential_eq_gaussGeomPotential_of_mem_gaussFullSubshift B s hy]

/-- The level-`1` cylinder variation of `cfPotential B s` is finite. -/
theorem gaussCylinderVar_cfPotential_one_lt_top (B s : ℝ) :
    gaussCylinderVar (cfPotential B s) 1 < ⊤ := by
  rw [gaussCylinderVar_cfPotential_eq]
  exact gaussCylinderVar_gaussGeomPotential_one_lt_top s (-(2 * s - 1) * Real.log B)

/-- The cylinder variations of `cfPotential B s` vanish as `n → ∞`. -/
theorem tendsto_gaussCylinderVar_cfPotential (B s : ℝ) :
    Tendsto (gaussCylinderVar (cfPotential B s)) atTop (𝓝 0) := by
  have heq : gaussCylinderVar (cfPotential B s) =
      gaussCylinderVar (gaussGeomPotential s (-(2 * s - 1) * Real.log B)) :=
    funext (gaussCylinderVar_cfPotential_eq B s)
  rw [heq]
  exact tendsto_gaussCylinderVar_gaussGeomPotential s (-(2 * s - 1) * Real.log B)

private lemma mem_gaussFullSubshift_of_mem_gaussSubshift {A : Set ℕ} (hA : A ⊆ Ici 1) {x : ℝ}
    (hx : x ∈ gaussSubshift A) : x ∈ gaussFullSubshift := by
  rw [gaussFullSubshift_def]
  exact gaussSubshift_mono hA hx

/-- For any `A ⊆ Ici 1`, `gaussSubsystemPressure A (cfPotential B s)` equals
`gaussSubsystemPressure A (gaussGeomPotential s (-(2 * s - 1) * Real.log B))`. -/
theorem gaussSubsystemPressure_cfPotential_eq_gaussGeomPotential {A : Set ℕ} (hA : A ⊆ Ici 1)
    (B s : ℝ) :
    gaussSubsystemPressure A (cfPotential B s) =
      gaussSubsystemPressure A (gaussGeomPotential s (-(2 * s - 1) * Real.log B)) := by
  rw [gaussSubsystemPressure_def, gaussSubsystemPressure_def]
  congr 1; ext n; congr 1
  rw [gaussPartitionSum_def, gaussPartitionSum_def]
  refine tsum_congr fun w ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
  congr 2
  rw [gaussBirkhoffSum_def, gaussBirkhoffSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmem : gaussMap^[k] (gaussWordParam n w.1 x) ∈ gaussFullSubshift :=
    mem_gaussFullSubshift_of_mem_gaussSubshift hA
      (iterate_gaussMap_mem_gaussSubshift (gaussWordParam_mem_gaussSubshift hA w.2 hx) k)
  exact cfPotential_eq_gaussGeomPotential_of_mem_gaussFullSubshift B s hmem

/-! ### Critical Dimensions and Level-`n` Partition Sums -/

/-- Thermodynamic critical dimension `s_B(A) = inf {s ≥ 0 | P_A(φ_{B,s}) ≤ 0}`. -/
noncomputable def critDim (A : Set ℕ) (B : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (cfPotential B s) ≤ 0}

theorem critDim_def (A : Set ℕ) (B : ℝ) :
    critDim A B = sInf {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (cfPotential B s) ≤ 0} := by rfl

/-- The defining set of `critDim A B` is bounded below by `0`. -/
theorem critDim_bddBelow (A : Set ℕ) (B : ℝ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (cfPotential B s) ≤ 0} :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- Nonnegativity `0 ≤ critDim A B`. -/
theorem critDim_nonneg (A : Set ℕ) (B : ℝ) : 0 ≤ critDim A B :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- `ℝ≥0∞`-valued level-`n` partition sum
`∑_{w ∈ A^{f(n)}} q_{f(n)}(w)^{-2s} B^{-(2s-1) d n}`. -/
noncomputable def levelCritSum (d t : ℕ) (A : Set ℕ) (B s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' w : Fin (linearGap d t n) → A,
    ENNReal.ofReal
      ((cfDenSeq (wordSeq fun i ↦ (w i).1) (linearGap d t n) : ℝ) ^ (-2 * s) *
        B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ)))

theorem levelCritSum_def (d t : ℕ) (A : Set ℕ) (B s : ℝ) (n : ℕ) :
    levelCritSum d t A B s n =
      ∑' w : Fin (linearGap d t n) → A,
        ENNReal.ofReal
          ((cfDenSeq (wordSeq fun i ↦ (w i).1) (linearGap d t n) : ℝ) ^ (-2 * s) *
            B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))) := by
  rfl

/-- Finite-level critical dimension `s_B(A, n) = inf {s ≥ 0 | levelCritSum d t A B s n ≤ 1}`. -/
noncomputable def levelCritDim (d t : ℕ) (A : Set ℕ) (B : ℝ) (n : ℕ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ levelCritSum d t A B s n ≤ 1}

theorem levelCritDim_def (d t : ℕ) (A : Set ℕ) (B : ℝ) (n : ℕ) :
    levelCritDim d t A B n = sInf {s : ℝ | 0 ≤ s ∧ levelCritSum d t A B s n ≤ 1} := by rfl

/-- The defining set of `levelCritDim d t A B n` is bounded below by `0`. -/
theorem levelCritDim_bddBelow (d t : ℕ) (A : Set ℕ) (B : ℝ) (n : ℕ) :
    BddBelow {s : ℝ | 0 ≤ s ∧ levelCritSum d t A B s n ≤ 1} :=
  ⟨0, fun _ hs ↦ hs.1⟩

/-- Nonnegativity `0 ≤ levelCritDim d t A B n`. -/
theorem levelCritDim_nonneg (d t : ℕ) (A : Set ℕ) (B : ℝ) (n : ℕ) :
    0 ≤ levelCritDim d t A B n :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- `wordSeq w` coincides with `gaussWordSeq w` pointwise. -/
theorem wordSeq_eq_gaussWordSeq {n : ℕ} (w : Fin n → ℕ) : wordSeq w = gaussWordSeq w := by
  ext j; rw [wordSeq_def, gaussWordSeq_def]

private def wordSubtypeEquiv (A : Set ℕ) (m : ℕ) :
    (Fin m → A) ≃ {u : Fin m → ℕ // ∀ i, u i ∈ A} where
  toFun w := ⟨fun i ↦ (w i).1, fun i ↦ (w i).2⟩
  invFun u := fun i ↦ ⟨u.1 i, u.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact Birkhoff-exponential evaluation for `cfPotential B s` along `gaussWordParam`. -/
theorem ofReal_exp_gaussBirkhoffSum_cfPotential_gaussWordParam {B : ℝ} (hB : 0 < B) (s : ℝ)
    {m : ℕ} {w : Fin m → ℕ} (hw : ∀ i, 1 ≤ w i) {x : ℝ} (hx : x ∈ gaussFullSubshift) :
    ENNReal.ofReal
        (Real.exp (gaussBirkhoffSum (cfPotential B s) m (gaussWordParam m w x))) =
      ENNReal.ofReal
        (((cfDenSeq (wordSeq w) m : ℝ) + x * (cfDenPrev (wordSeq w) m : ℝ)) ^ (-2 * s) *
          B ^ (-(2 * s - 1) * (m : ℝ))) := by
  have hx0 : 0 < x := (gaussFullSubshift_subset_Ioo hx).1
  set D : ℝ := (cfDenSeq (wordSeq w) m : ℝ) + x * (cfDenPrev (wordSeq w) m : ℝ)
  have hq : (0 : ℝ) < cfDenSeq (wordSeq w) m :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq hw j)
  have hD : 0 < D := add_pos_of_pos_of_nonneg hq (mul_nonneg hx0.le (Nat.cast_nonneg _))
  have hbir : gaussBirkhoffSum (cfPotential B s) m (gaussWordParam m w x) =
      -s * (∑ k ∈ Finset.range m,
        Real.log |deriv gaussMap (gaussMap^[k] (gaussWordParam m w x))|) -
        (m : ℝ) * ((2 * s - 1) * Real.log B) := by
    rw [gaussBirkhoffSum_def]
    have hcongr : ∑ k ∈ Finset.range m, cfPotential B s (gaussMap^[k] (gaussWordParam m w x)) =
        ∑ k ∈ Finset.range m,
          (-s * Real.log |deriv gaussMap (gaussMap^[k] (gaussWordParam m w x))| -
            (2 * s - 1) * Real.log B) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmem : gaussMap^[k] (gaussWordParam m w x) ∈ gaussFullSubshift := by
        rw [gaussFullSubshift_def]
        exact iterate_gaussMap_mem_gaussSubshift
          (gaussFullSubshift_def ▸ gaussWordParam_mem_gaussFullSubshift hw hx) k
      exact cfPotential_eq_neg_mul_log_abs_deriv_gaussMap B s
        (gaussFullSubshift_subset_Ioo hmem) (mem_gaussFullSubshift_iff.mp hmem).2
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hsum := sum_log_abs_deriv_gaussMap_gaussWordParam m hw hx
  rw [← wordSeq_eq_gaussWordSeq w] at hsum
  rw [hbir, hsum, Real.log_pow, Real.rpow_def_of_pos hD, Real.rpow_def_of_pos hB, ← Real.exp_add]
  congr 2; push_cast; ring

/-- Pointwise partition sum `gaussPointwisePartitionSum` for `cfPotential B s`. -/
theorem gaussPointwisePartitionSum_cfPotential_eq {A : Set ℕ} (hA : A ⊆ Ici 1) {B : ℝ}
    (hB : 0 < B) (s : ℝ) (m : ℕ) {x₀ : ℝ} (hx₀ : x₀ ∈ gaussFullSubshift) :
    gaussPointwisePartitionSum A (cfPotential B s) m x₀ =
      ∑' w : {u : Fin m → ℕ // ∀ i, u i ∈ A},
        ENNReal.ofReal
          (((cfDenSeq (wordSeq w.1) m : ℝ) + x₀ * (cfDenPrev (wordSeq w.1) m : ℝ)) ^ (-2 * s) *
            B ^ (-(2 * s - 1) * (m : ℝ))) := by
  rw [gaussPointwisePartitionSum_def]
  exact tsum_congr fun w ↦
    ofReal_exp_gaussBirkhoffSum_cfPotential_gaussWordParam hB s (fun i ↦ hA (w.2 i)) hx₀

/-- Upper comparison between `gaussPartitionSum` and `levelCritSum` up to `B ^ (-(2s - 1) * t)`. -/
theorem gaussPartitionSum_cfPotential_le_levelCritSum (d t : ℕ) {A : Set ℕ} (hA : A ⊆ Ici 1)
    {B : ℝ} (hB : 0 < B) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    gaussPartitionSum A (cfPotential B s) (linearGap d t n) ≤
      ENNReal.ofReal (B ^ (-(2 * s - 1) * (t : ℝ))) * levelCritSum d t A B s n := by
  let m : ℕ := linearGap d t n
  rw [gaussPartitionSum_def, levelCritSum_def, ← (wordSubtypeEquiv A m).tsum_eq,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ iSup₂_le fun x hx ↦ ?_
  have hx_full : x ∈ gaussFullSubshift := mem_gaussFullSubshift_of_mem_gaussSubshift hA hx
  have hx0 : 0 < x := (gaussFullSubshift_subset_Ioo hx_full).1
  have hu : ∀ i, 1 ≤ (w i).1 := fun i ↦ hA (w i).2
  change ENNReal.ofReal (Real.exp (gaussBirkhoffSum (cfPotential B s) m
      (gaussWordParam m (fun i ↦ (w i).1) x))) ≤ _
  rw [ofReal_exp_gaussBirkhoffSum_cfPotential_gaussWordParam hB s hu hx_full]
  have hq : (0 : ℝ) < cfDenSeq (wordSeq fun i ↦ (w i).1) m :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq hu j)
  have hle : (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ≤
      (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) +
        x * (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg hx0.le (Nat.cast_nonneg _))
  have hrpow :
      ((cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) +
          x * (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ)) ^ (-2 * s) ≤
        (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s) :=
    Real.rpow_le_rpow_of_nonpos hq hle (by linarith)
  have hexp :
      B ^ (-(2 * s - 1) * (m : ℝ)) =
        B ^ (-(2 * s - 1) * (t : ℝ)) * B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ)) := by
    have hm : (m : ℝ) = (d : ℝ) * (n : ℝ) + (t : ℝ) := by
      dsimp [m]; rw [linearGap_apply]; push_cast; rfl
    rw [hm, ← Real.rpow_add hB]
    congr 1; ring
  rw [hexp, ← mul_assoc, mul_comm _ (B ^ (-(2 * s - 1) * (t : ℝ))), mul_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hB.le _)))
    zero_le

/-- Lower comparison between `levelCritSum` and `gaussPartitionSum` up to
`2^(2s) * B^((2s - 1) * t)`. -/
theorem levelCritSum_le_gaussPartitionSum_cfPotential (d t : ℕ) {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {B : ℝ} (hB : 0 < B) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    levelCritSum d t A B s n ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * B ^ ((2 * s - 1) * (t : ℝ))) *
        gaussPartitionSum A (cfPotential B s) (linearGap d t n) := by
  let m : ℕ := linearGap d t n
  obtain ⟨x, hx_sub⟩ := gaussSubshift_nonempty hA hne
  have hx_full : x ∈ gaussFullSubshift := mem_gaussFullSubshift_of_mem_gaussSubshift hA hx_sub
  have hx : x ∈ Ioo (0 : ℝ) 1 := gaussFullSubshift_subset_Ioo hx_full
  rw [levelCritSum_def, gaussPartitionSum_def, ← (wordSubtypeEquiv A m).tsum_eq,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ ?_
  have hu : ∀ i, 1 ≤ (w i).1 := fun i ↦ hA (w i).2
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (le_iSup₂_of_le x hx_sub le_rfl) zero_le)
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * ENNReal.ofReal (Real.exp
    (gaussBirkhoffSum (cfPotential B s) m (gaussWordParam m (fun i ↦ (w i).1) x)))
  rw [ofReal_exp_gaussBirkhoffSum_cfPotential_gaussWordParam hB s hu hx_full,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hB.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : (0 : ℝ) < cfDenSeq (wordSeq fun i ↦ (w i).1) m :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq hu j)
  have hprev : (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ) ≤
      (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) := by
    exact_mod_cast cfDenPrev_le_cfDenSeq fun j _ _ ↦ one_le_wordSeq hu j
  have hD_pos : 0 < (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) +
      x * (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ) :=
    add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1.le (Nat.cast_nonneg _))
  have hD_le : (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) +
      x * (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ) ≤
      2 * (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) := by
    nlinarith [hx.2]
  have hrpow : (2 : ℝ) ^ (2 * s) *
      ((cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) +
          x * (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ)) ^ (-2 * s) ≥
      (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hD_pos hD_le (by linarith : -2 * s ≤ 0)
    rw [Real.mul_rpow two_pos.le hq.le] at h1
    calc
      (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s)
          = (2 : ℝ) ^ (2 * s) *
              ((2 : ℝ) ^ (-2 * s) * (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s)) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos,
              show (2 : ℝ) * s + -2 * s = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (2 * s) *
            ((cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) +
              x * (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ)) ^ (-2 * s) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg two_pos.le _)
  have hexp :
      B ^ ((2 * s - 1) * (t : ℝ)) * B ^ (-(2 * s - 1) * (m : ℝ)) =
        B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ)) := by
    have hm : (m : ℝ) = (d : ℝ) * (n : ℝ) + (t : ℝ) := by
      dsimp [m]; rw [linearGap_apply]; push_cast; rfl
    rw [hm, ← Real.rpow_add hB]
    congr 1; ring
  calc
    (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s) *
        B ^ (-(2 * s - 1) * (d : ℝ) * (n : ℝ))
        = (cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) ^ (-2 * s) *
            (B ^ ((2 * s - 1) * (t : ℝ)) * B ^ (-(2 * s - 1) * (m : ℝ))) := by rw [hexp]
    _ ≤ ((2 : ℝ) ^ (2 * s) *
            ((cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) +
              x * (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ)) ^ (-2 * s)) *
            (B ^ ((2 * s - 1) * (t : ℝ)) * B ^ (-(2 * s - 1) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hrpow
            (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hB.le _))
    _ = ((2 : ℝ) ^ (2 * s) * B ^ ((2 * s - 1) * (t : ℝ))) *
          (((cfDenSeq (wordSeq fun i ↦ (w i).1) m : ℝ) +
              x * (cfDenPrev (wordSeq fun i ↦ (w i).1) m : ℝ)) ^ (-2 * s) *
            B ^ (-(2 * s - 1) * (m : ℝ))) := by ring

/-! ### General Gauss-Pressure and Continuant-Sum Properties -/

private lemma ennreal_tsum_le_tsum_of_injective {α β : Type*} {e : α → β}
    (he : Function.Injective e) {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hfg : ∀ a, f a ≤ g (e a)) :
    (∑' a : α, f a) ≤ ∑' b : β, g b := by
  classical
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  calc
    ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum fun a _ ↦ hfg a
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image fun _ _ _ _ h ↦ he h).symm
    _ ≤ ⨆ t : Finset β, ∑ b ∈ t, g b := le_iSup (fun t : Finset β ↦ ∑ b ∈ t, g b) (s.image e)

private lemma ennreal_le_tsum {α : Type*} (f : α → ℝ≥0∞) (a : α) : f a ≤ ∑' x, f x := by
  classical
  simpa using sum_le_tsum (f := f) {a}

private lemma ennreal_tsum_mul_tsum {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  rw [← ENNReal.tsum_mul_right]; simp_rw [← ENNReal.tsum_mul_left]
  exact (tsum_prod (f := fun a b ↦ f a * g b)).symm

/-- Monotonicity of `gaussPressureRatio Z n` in `Z`. -/
theorem gaussPressureRatio_mono {Z₁ Z₂ : ℝ≥0∞} (hZ : Z₁ ≤ Z₂) (n : ℕ) :
    gaussPressureRatio Z₁ n ≤ gaussPressureRatio Z₂ n := by
  rw [gaussPressureRatio_def, gaussPressureRatio_def]
  by_cases h2top : Z₂ = ⊤
  · simp [h2top]
  · have h1top : Z₁ ≠ ⊤ := (hZ.trans_lt (lt_top_iff_ne_top.mpr h2top)).ne
    by_cases h10 : Z₁ = 0
    · simp [h10]
    · have h20 : Z₂ ≠ 0 := ((pos_iff_ne_zero.mpr h10).trans_le hZ).ne'
      simp only [h1top, h2top, h10, h20, ↓reduceIte, EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (ENNReal.toReal_pos h10 h1top) (ENNReal.toReal_mono h2top hZ))
        (Nat.cast_nonneg n)

/-- Positivity of `gaussPointwisePartitionSum A ψ n x₀` for nonempty `A`. -/
theorem gaussPointwisePartitionSum_pos {A : Set ℕ} (hne : A.Nonempty) (ψ : ℝ → ℝ) (n : ℕ)
    (x₀ : ℝ) : 0 < gaussPointwisePartitionSum A ψ n x₀ := by
  obtain ⟨a₀, ha₀⟩ := hne
  let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ A} := ⟨fun _ ↦ a₀, fun _ ↦ ha₀⟩
  rw [gaussPointwisePartitionSum_def]
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
    (ennreal_le_tsum (fun w : {u : Fin n → ℕ // ∀ i, u i ∈ A} ↦
      ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n (gaussWordParam n w.1 x₀)))) w₀)

/-- Positivity of `gaussPartitionSum A ψ n` for nonempty `A ⊆ Ici 1`. -/
theorem gaussPartitionSum_pos {A : Set ℕ} (hA : A ⊆ Ici 1) (hne : A.Nonempty) (ψ : ℝ → ℝ)
    (n : ℕ) : 0 < gaussPartitionSum A ψ n := by
  obtain ⟨x₀, hx₀⟩ := gaussSubshift_nonempty hA hne
  refine (gaussPointwisePartitionSum_pos hne ψ n x₀).trans_le ?_
  rw [gaussPointwisePartitionSum_def, gaussPartitionSum_def]
  exact tsum_le_tsum fun w ↦ le_iSup₂_of_le x₀ hx₀ le_rfl

private lemma gaussWordParam_const_infEvalInt {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (n : ℕ) :
    gaussWordParam n (fun _ ↦ a₀) (infEvalInt 0 (fun _ ↦ a₀)) =
      infEvalInt 0 (fun _ ↦ a₀) := by
  have h1 : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ a₀) i := fun _ _ ↦ ha₀
  induction n with
  | zero => simp
  | succ m ih =>
    have htail : Fin.tail (fun _ : Fin (m + 1) ↦ a₀) = fun _ : Fin m ↦ a₀ := rfl
    rw [gaussWordParam_succ m (fun _ ↦ ha₀) (infEvalInt_zero_pos h1).le, htail, ih]
    exact (infEvalInt_zero_eq_gaussBranch h1).symm

/-- For any nonempty `A ⊆ Ici 1` and any potential `ψ`, `gaussSubsystemPressure A ψ ≠ ⊥`. -/
theorem gaussSubsystemPressure_ne_bot {A : Set ℕ} (hA : A ⊆ Ici 1) (hne : A.Nonempty)
    (ψ : ℝ → ℝ) : gaussSubsystemPressure A ψ ≠ ⊥ := by
  obtain ⟨a₀, ha₀⟩ := hne
  let x₀ := infEvalInt 0 (fun _ ↦ a₀)
  have hx₀ : x₀ ∈ gaussSubshift A := infEvalInt_const_mem_gaussSubshift hA ha₀
  have h1 : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ a₀) i := fun _ _ ↦ hA ha₀
  have hlb : ∀ n : ℕ, 1 ≤ n →
      (ψ x₀ : EReal) ≤ gaussPressureRatio (gaussPartitionSum A ψ n) n := fun n hn ↦ by
    let w₀ : {u : Fin n → ℕ // ∀ i, u i ∈ A} := ⟨fun _ ↦ a₀, fun _ ↦ ha₀⟩
    have hbirk : gaussBirkhoffSum ψ n (gaussWordParam n w₀.1 x₀) = (n : ℝ) * ψ x₀ := by
      rw [gaussWordParam_const_infEvalInt (hA ha₀) n, gaussBirkhoffSum_def]
      calc ∑ k ∈ Finset.range n, ψ (gaussMap^[k] x₀)
          = ∑ _ ∈ Finset.range n, ψ x₀ := Finset.sum_congr rfl fun k _ ↦ by
              simpa [x₀] using congrArg ψ (iterate_gaussMap_infEvalInt_zero h1 k)
        _ = (n : ℝ) * ψ x₀ := by simp [nsmul_eq_mul]
    have hZ : ENNReal.ofReal (Real.exp ((n : ℝ) * ψ x₀)) ≤ gaussPartitionSum A ψ n := by
      rw [gaussPartitionSum_def]
      refine le_trans ?_ (ennreal_le_tsum (fun w : {u : Fin n → ℕ // ∀ i, u i ∈ A} ↦
        ⨆ x ∈ gaussSubshift A, ENNReal.ofReal (Real.exp (gaussBirkhoffSum ψ n
          (gaussWordParam n w.1 x)))) w₀)
      exact le_iSup₂_of_le x₀ hx₀ (le_of_eq (by rw [hbirk]))
    have hratio : gaussPressureRatio (ENNReal.ofReal (Real.exp ((n : ℝ) * ψ x₀))) n =
        (ψ x₀ : EReal) := by
      rw [gaussPressureRatio_def]
      have hne0 : ENNReal.ofReal (Real.exp ((n : ℝ) * ψ x₀)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      simp only [ENNReal.ofReal_ne_top, hne0, ↓reduceIte,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
      rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']
    exact hratio ▸ gaussPressureRatio_mono hZ n
  have hge : (ψ x₀ : EReal) ≤ gaussSubsystemPressure A ψ := by
    rw [gaussSubsystemPressure_def]
    exact le_limsup_of_frequently_le ((eventually_ge_atTop 1).mono hlb).frequently
      (by isBoundedDefault)
  exact (EReal.bot_lt_coe (ψ x₀) |>.trans_le hge).ne'

/-- On the empty alphabet, `gaussSubsystemPressure ∅ ψ = ⊥`. -/
theorem gaussSubsystemPressure_empty (ψ : ℝ → ℝ) :
    gaussSubsystemPressure ∅ ψ = ⊥ := by
  have hev : (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum ∅ ψ n) n) =ᶠ[atTop]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : IsEmpty {u : Fin n → ℕ // ∀ i, u i ∈ (∅ : Set ℕ)} :=
      ⟨fun w ↦ w.2 ⟨0, hn⟩⟩
    rw [gaussPartitionSum_def, tsum_empty, gaussPressureRatio_zero]
  rw [gaussSubsystemPressure_def]
  exact (tendsto_const_nhds.congr' hev.symm).limsup_eq

/-- Constant-potential pressure on a finite nonempty alphabet `F ⊆ Ici 1`. -/
theorem gaussSubsystemPressure_const_finset {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ Ici 1)
    (hne : F.Nonempty) (c : ℝ) :
    gaussSubsystemPressure (F : Set ℕ) (fun _ ↦ c) =
      ((Real.log (F.card : ℝ) + c : ℝ) : EReal) := by
  obtain ⟨x₀, hx₀⟩ := gaussSubshift_nonempty hF (Finset.coe_nonempty.mpr hne)
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hev : (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum (F : Set ℕ) (fun _ ↦ c) n) n) =ᶠ[
      atTop] fun _ ↦ ((Real.log (F.card : ℝ) + c : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let eqv : {u : Fin n → ℕ // ∀ i, u i ∈ (F : Set ℕ)} ≃ (Fin n → F) :=
      ⟨fun w i ↦ ⟨w.1 i, w.2 i⟩, fun w ↦ ⟨fun i ↦ (w i).1, fun i ↦ (w i).2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hZ : gaussPartitionSum (F : Set ℕ) (fun _ ↦ c) n =
        ENNReal.ofReal ((F.card : ℝ) ^ n * Real.exp ((n : ℝ) * c)) := by
      rw [gaussPartitionSum_def, ← eqv.symm.tsum_eq, tsum_fintype]
      have hterm (w : Fin n → F) :
          (⨆ x ∈ gaussSubshift (F : Set ℕ),
            ENNReal.ofReal (Real.exp (gaussBirkhoffSum (fun _ ↦ c) n
              (gaussWordParam n (eqv.symm w).1 x)))) =
          ENNReal.ofReal (Real.exp ((n : ℝ) * c)) := by
        refine le_antisymm (iSup₂_le fun _ _ ↦ by
            simp [gaussBirkhoffSum_def, nsmul_eq_mul]) ?_
        exact le_iSup₂_of_le x₀ hx₀ (by simp [gaussBirkhoffSum_def, nsmul_eq_mul])
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
    have hpos : 0 < (F.card : ℝ) ^ n * Real.exp ((n : ℝ) * c) :=
      mul_pos (pow_pos hcard_pos n) (Real.exp_pos _)
    rw [hZ, gaussPressureRatio_def]
    simp only [ENNReal.ofReal_ne_top, (ENNReal.ofReal_pos.mpr hpos).ne', ↓reduceIte,
      ENNReal.toReal_ofReal hpos.le, Real.log_mul (pow_pos hcard_pos n).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hn_ne]
  rw [gaussSubsystemPressure_def]
  exact (tendsto_const_nhds.congr' hev.symm).limsup_eq

/-- Monotonicity of `gaussSubsystemPressure A ψ` in the potential `ψ` on `gaussSubshift A`. -/
theorem gaussSubsystemPressure_mono_potential {A : Set ℕ} (hA : A ⊆ Ici 1)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ : ∀ x ∈ gaussSubshift A, ψ₁ x ≤ ψ₂ x) :
    gaussSubsystemPressure A ψ₁ ≤ gaussSubsystemPressure A ψ₂ := by
  rw [gaussSubsystemPressure_def, gaussSubsystemPressure_def]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ gaussPressureRatio_mono ?_ n)
  rw [gaussPartitionSum_def, gaussPartitionSum_def]
  refine tsum_le_tsum fun w ↦ iSup₂_mono fun x hx ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr ?_)
  rw [gaussBirkhoffSum_def, gaussBirkhoffSum_def]
  exact Finset.sum_le_sum fun k _ ↦ hψ _
    (iterate_gaussMap_mem_gaussSubshift (gaussWordParam_mem_gaussSubshift hA w.2 hx) k)

private noncomputable def erealAddOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := x + (c : EReal)
  invFun x := x + ((-c : ℝ) : EReal)
  left_inv x := by
    induction x using EReal.rec with
    | bot => dsimp only; rw [EReal.bot_add, EReal.bot_add]
    | top => dsimp only; rw [EReal.top_add_coe, EReal.top_add_coe]
    | coe r => change (r : EReal) + (c : EReal) + ((-c : ℝ) : EReal) = r
               rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  right_inv x := by
    induction x using EReal.rec with
    | bot => dsimp only; rw [EReal.bot_add, EReal.bot_add]
    | top => dsimp only; rw [EReal.top_add_coe, EReal.top_add_coe]
    | coe r => change (r : EReal) + ((-c : ℝ) : EReal) + (c : EReal) = r
               rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  map_rel_iff' := by
    intro a b
    change a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b
    induction a using EReal.rec <;> induction b using EReal.rec <;>
      simp [← EReal.coe_add]

/-- Additive constant shift for `gaussSubsystemPressure`. -/
theorem gaussSubsystemPressure_add_const {A : Set ℕ} (hA : A ⊆ Ici 1) (hne : A.Nonempty)
    {ψ : ℝ → ℝ} (hvar1 : gaussCylinderVar ψ 1 < ⊤) (c : ℝ) :
    gaussSubsystemPressure A (fun x ↦ ψ x + c) = gaussSubsystemPressure A ψ + (c : EReal) := by
  have hvar_c : gaussCylinderVar (fun x ↦ ψ x + c) 1 < ⊤ := by
    have heq : gaussCylinderVar (fun x ↦ ψ x + c) 1 = gaussCylinderVar ψ 1 := by
      simp only [gaussCylinderVar_def, add_sub_add_right_eq_sub]
    exact heq ▸ hvar1
  have hZ (n : ℕ) : gaussPartitionSum A (fun x ↦ ψ x + c) n =
      ENNReal.ofReal (Real.exp ((n : ℝ) * c)) * gaussPartitionSum A ψ n := by
    rw [gaussPartitionSum_def, gaussPartitionSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun x ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [gaussBirkhoffSum_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hratio : (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A (fun x ↦ ψ x + c) n) n) =ᶠ[
      atTop] fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A ψ n) n + (c : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hZ n, gaussPressureRatio_def, gaussPressureRatio_def]
    have hexp_pos : 0 < ENNReal.ofReal (Real.exp ((n : ℝ) * c)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hZ_pos : gaussPartitionSum A ψ n ≠ 0 := (gaussPartitionSum_pos hA hne ψ n).ne'
    by_cases htop : gaussPartitionSum A ψ n = ⊤
    · simp [htop, ENNReal.mul_top hexp_pos.ne']
    · have hmul_top : ENNReal.ofReal (Real.exp ((n : ℝ) * c)) * gaussPartitionSum A ψ n ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
      have hmul_zero : ENNReal.ofReal (Real.exp ((n : ℝ) * c)) * gaussPartitionSum A ψ n ≠ 0 :=
        (ENNReal.mul_pos hexp_pos.ne' hZ_pos).ne'
      simp only [htop, hZ_pos, hmul_top, hmul_zero, ↓reduceIte, ← EReal.coe_add,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos hZ_pos htop).ne', Real.log_exp]
      congr 1
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn_ne]; ring
  have ht₁ := tendsto_gaussSubsystemPressure hA hne hvar_c
  have ht₂ : Tendsto (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A ψ n) n + (c : EReal))
      atTop (𝓝 (gaussSubsystemPressure A ψ + (c : EReal))) :=
    (erealAddOrderIso c).toHomeomorph.continuous.continuousAt.tendsto.comp
      (tendsto_gaussSubsystemPressure hA hne hvar1)
  exact tendsto_nhds_unique ht₁ (ht₂.congr' hratio.symm)

/-- Initial-segment convergence `gaussSubsystemPressure (Icc 1 M) ψ →
gaussSubsystemPressure (Ici 1) ψ` as `M → ∞`. -/
theorem tendsto_gaussSubsystemPressure_Icc {ψ : ℝ → ℝ}
    (hvar1 : gaussCylinderVar ψ 1 < ⊤) (hvar0 : Tendsto (gaussCylinderVar ψ) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ gaussSubsystemPressure (Icc 1 M) ψ) atTop
      (𝓝 (gaussSubsystemPressure (Ici 1) ψ)) := by
  have hmono : Monotone (fun M : ℕ ↦ gaussSubsystemPressure (Icc 1 M) ψ) := fun _ _ h ↦
    gaussSubsystemPressure_mono (Icc_subset_Icc_right h) ψ
  have heq : (⨆ M : ℕ, gaussSubsystemPressure (Icc 1 M) ψ) =
      gaussSubsystemPressure (Ici 1) ψ := by
    have hP : gaussSubsystemPressure (Ici 1) ψ = gaussPressure ψ := by
      rw [gaussPressure_def]; rfl
    rw [hP, gaussPressure_eq_iSup_Icc hvar1 hvar0]
    refine le_antisymm (iSup_le fun M ↦ ?_)
      (iSup₂_le fun M _ ↦ le_iSup (fun K : ℕ ↦ gaussSubsystemPressure (Icc 1 K) ψ) M)
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact (hmono (Nat.zero_le 1)).trans (le_iSup₂_of_le 1 le_rfl le_rfl)
    · exact le_iSup₂_of_le M hM le_rfl
  exact heq ▸ tendsto_atTop_iSup hmono

private def wordAddEquiv (A : Set ℕ) (m k : ℕ) :
    {u : Fin m → ℕ // ∀ i, u i ∈ A} × {v : Fin k → ℕ // ∀ j, v j ∈ A} ≃
      {w : Fin (m + k) → ℕ // ∀ i, w i ∈ A} where
  toFun p := ⟨Fin.append p.1.1 p.2.1, fun i ↦ by
    rcases lt_or_ge i.1 m with hlt | hge
    · rw [show i = Fin.castAdd k ⟨i.1, hlt⟩ from Fin.ext rfl, Fin.append_left]; exact p.1.2 _
    · rw [show i = Fin.natAdd m ⟨i.1 - m, by omega⟩ by ext; simp; omega, Fin.append_right]
      exact p.2.2 _⟩
  invFun w := (⟨fun i ↦ w.1 (Fin.castAdd k i), fun _ ↦ w.2 _⟩,
    ⟨fun j ↦ w.1 (Fin.natAdd m j), fun _ ↦ w.2 _⟩)
  left_inv p := by ext i <;> [exact Fin.append_left p.1.1 p.2.1 i;
    exact Fin.append_right p.1.1 p.2.1 i]
  right_inv w := by
    ext i; dsimp only
    rcases lt_or_ge i.1 m with hlt | hge
    · rw [show i = Fin.castAdd k ⟨i.1, hlt⟩ from Fin.ext rfl, Fin.append_left]
    · rw [show i = Fin.natAdd m ⟨i.1 - m, by omega⟩ by ext; simp; omega, Fin.append_right]

/-- Divergence `gaussContinuantSum (Ici 1) (1 / 2) 0 n = ⊤` for all `1 ≤ n`. -/
theorem gaussContinuantSum_Ici_one_half_eq_top {n : ℕ} (hn : 1 ≤ n) :
    gaussContinuantSum (Ici 1) (1 / 2) 0 n = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let emb : ℕ → {u : Fin (m + 1) → ℕ // ∀ i, u i ∈ Ici 1} := fun k ↦
    ⟨fun i ↦ if i.1 = 0 then k + 1 else 1, fun i ↦ by dsimp only; split_ifs <;> simp⟩
  have hinj : Function.Injective emb := fun a b hab ↦ by
    have h0 := congrFun (congrArg Subtype.val hab) ⟨0, Nat.succ_pos m⟩
    simpa [emb] using h0
  let C : ℝ := 2 * (cfDenSeq (fun _ ↦ 1) m : ℝ)
  have hC_pos : 0 < C := by
    have hq : 0 < (cfDenSeq (fun _ ↦ 1) m : ℝ) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun _ _ _ ↦ le_rfl)
    positivity
  have hterm (k : ℕ) : ENNReal.ofReal (C⁻¹ * (1 / ((k : ℝ) + 1))) ≤
      ENNReal.ofReal (Real.exp (((m + 1 : ℕ) : ℝ) * 0) *
        (((cfDenSeq (gaussWordSeq (emb k).1) (m + 1) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [mul_zero, Real.exp_zero, one_mul]
    have hq_pos : (0 : ℝ) < cfDenSeq (gaussWordSeq (emb k).1) (m + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦
        one_le_gaussWordSeq (fun i ↦ (emb k).2 i) j)
    have hpow : ((cfDenSeq (gaussWordSeq (emb k).1) (m + 1) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) =
        1 / (cfDenSeq (gaussWordSeq (emb k).1) (m + 1) : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    rw [hpow]
    have hq_le : cfDenSeq (gaussWordSeq (emb k).1) (m + 1) ≤
        2 * (k + 1) * cfDenSeq (fun _ ↦ 1) m := by
      have hsplit := cfDenSeq_add_le_two_mul (a := gaussWordSeq (emb k).1) (m := 1) (n := m)
        (fun j _ _ ↦ one_le_gaussWordSeq (fun i ↦ (emb k).2 i) j)
      rw [show 1 + m = m + 1 by omega, cfDenSeq_one,
        gaussWordSeq_of_mem _ le_rfl (Nat.succ_pos m)] at hsplit
      have htail : cfDenSeq (fun i ↦ gaussWordSeq (emb k).1 (1 + i)) m =
          cfDenSeq (fun _ ↦ 1) m := by
        refine cfDenSeq_congr fun j hj1 hjm ↦ ?_
        rw [gaussWordSeq_of_mem _ (by omega) (by omega)]
        dsimp [emb]; split_ifs with h0 <;> [omega; rfl]
      rw [htail] at hsplit
      have h0 : (emb k).1 0 = k + 1 := by simp [emb]
      simpa [h0, mul_assoc] using hsplit
    have hq_rle : (cfDenSeq (gaussWordSeq (emb k).1) (m + 1) : ℝ) ≤ C * ((k : ℝ) + 1) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hq_le
      push_cast at h; dsimp [C]; linarith
    rw [← one_div, one_div_mul_one_div]
    exact one_div_le_one_div_of_le hq_pos hq_rle
  by_contra hne_top
  have hsum_lt : (∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1))) < ⊤ := by
    have hmul_lt : ENNReal.ofReal C⁻¹ * (∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1))) < ⊤ := by
      refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hne_top)
      rw [← ENNReal.tsum_mul_left, gaussContinuantSum_def]
      refine (tsum_le_tsum fun k ↦ ?_).trans
        (ennreal_tsum_le_tsum_of_injective hinj (fun _ ↦ le_rfl))
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le)]
      exact hterm k
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hC_pos)).ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  let g : ℕ → NNReal := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hcoe : (fun k : ℕ ↦ (g k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    funext fun k ↦ (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hsum_real : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) :=
    NNReal.summable_coe.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mp (by rw [hcoe]; exact hsum_lt.ne))
  have hnat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 : ℝ)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add] using hsum_real)
  rw [Real.summable_one_div_nat_rpow] at hnat
  exact lt_irrefl 1 hnat

/-- Finiteness `gaussContinuantSum (Ici 1) s 0 1 < ⊤` for `1 / 2 < s`. -/
theorem gaussContinuantSum_Ici_one_one_lt_top {s : ℝ} (hs : 1 / 2 < s) :
    gaussContinuantSum (Ici 1) s 0 1 < ⊤ := by
  let eqv : {u : Fin 1 → ℕ // ∀ i, u i ∈ Ici 1} ≃ Ici (1 : ℕ) :=
    ⟨fun w ↦ ⟨w.1 0, w.2 0⟩, fun a ↦ ⟨fun _ ↦ a.1, fun _ ↦ a.2⟩,
      fun w ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]), fun _ ↦ rfl⟩
  let g : Ici (1 : ℕ) → NNReal := fun a ↦ ⟨1 / (a.1 : ℝ) ^ (2 * s), by positivity⟩
  have hsum_real : Summable (fun a : Ici (1 : ℕ) ↦ 1 / (a.1 : ℝ) ^ (2 * s)) :=
    ((Real.summable_one_div_nat_rpow (p := 2 * s)).mpr (by linarith)).subtype (· ∈ Ici 1)
  have hcoe : (fun a : Ici (1 : ℕ) ↦ ENNReal.ofReal (1 / (a.1 : ℝ) ^ (2 * s))) =
      fun a ↦ (g a : ℝ≥0∞) := funext fun a ↦ ENNReal.ofReal_eq_coe_nnreal (by positivity)
  have hsum_enn : (∑' a : Ici (1 : ℕ), ENNReal.ofReal (1 / (a.1 : ℝ) ^ (2 * s))) < ⊤ := by
    rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
    exact NNReal.summable_coe.mp hsum_real
  rw [gaussContinuantSum_def, ← eqv.symm.tsum_eq]
  refine (tsum_le_tsum fun a ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt hsum_enn
  simp only [Nat.cast_one, mul_zero, Real.exp_zero, one_mul, eqv, Equiv.coe_fn_symm_mk]
  rw [cfDenSeq_one, gaussWordSeq_of_mem _ le_rfl le_rfl]
  have ha_pos : (0 : ℝ) < a.1 := Nat.cast_pos.mpr a.2
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le,
    show ((2 : ℕ) : ℝ) * (-s) = -(2 * s) by push_cast; ring, Real.rpow_neg ha_pos.le, one_div]

/-- Submultiplicativity of `gaussContinuantSum (Ici 1) s 0` for `0 ≤ s`. -/
theorem gaussContinuantSum_Ici_one_add_le {s : ℝ} (hs : 0 ≤ s) (m k : ℕ) :
    gaussContinuantSum (Ici 1) s 0 (m + k) ≤
      gaussContinuantSum (Ici 1) s 0 m * gaussContinuantSum (Ici 1) s 0 k := by
  rw [gaussContinuantSum_def, gaussContinuantSum_def, gaussContinuantSum_def,
    ← (wordAddEquiv (Ici 1) m k).tsum_eq, ennreal_tsum_mul_tsum]
  refine tsum_le_tsum fun ⟨u, v⟩ ↦ ?_
  simp only [mul_zero, Real.exp_zero, one_mul, wordAddEquiv, Equiv.coe_fn_mk]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu : (0 : ℝ) < cfDenSeq (gaussWordSeq u.1) m :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq (fun i ↦ u.2 i) j)
  have hv : (0 : ℝ) < cfDenSeq (gaussWordSeq v.1) k :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq (fun i ↦ v.2 i) j)
  have hq : (cfDenSeq (gaussWordSeq u.1) m : ℝ) * (cfDenSeq (gaussWordSeq v.1) k : ℝ) ≤
      (cfDenSeq (gaussWordSeq (Fin.append u.1 v.1)) (m + k) : ℝ) := by
    rw [← wordSeq_eq_gaussWordSeq, ← wordSeq_eq_gaussWordSeq, ← wordSeq_eq_gaussWordSeq]
    exact_mod_cast cfDenSeq_wordSeq_append u.1 v.1
  have hsq : (cfDenSeq (gaussWordSeq u.1) m : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq v.1) k : ℝ) ^ 2 ≤
      (cfDenSeq (gaussWordSeq (Fin.append u.1 v.1)) (m + k) : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hq 2
  rw [← Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hv)) hsq
    (neg_nonpos.mpr hs)

/-- Full Lebesgue measure of rank-`n` continued-fraction cylinders over `Ici 1`. -/
theorem tsum_volume_cylinder_Ici_one (n : ℕ) :
    ∑' w : {u : Fin n → ℕ // ∀ i, u i ∈ Ici 1},
      MeasureTheory.volume (cylinder (gaussWordSeq w.1) n) = 1 := by
  let C : {u : Fin n → ℕ // ∀ i, u i ∈ Ici 1} → Set ℝ := fun w ↦ cylinder (gaussWordSeq w.1) n
  have hdisj : Pairwise (Function.onFun Disjoint C) := fun u v huv ↦ by
    have hex : ∃ i : Fin n, u.1 i ≠ v.1 i := by
      by_contra h; push Not at h; exact huv (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := hex
    exact disjoint_cylinder_of_exists_ne
      (fun j _ _ ↦ one_le_gaussWordSeq (fun k ↦ u.2 k) j)
      (fun j _ _ ↦ one_le_gaussWordSeq (fun k ↦ v.2 k) j)
      ⟨i.1 + 1, Nat.succ_pos _, i.2, by simpa [gaussWordSeq_succ] using hi⟩
  have hunion_sub : (⋃ w, C w) ⊆ Icc (0 : ℝ) 1 :=
    iUnion_subset fun w ↦ cylinder_subset_Icc_zero_one fun j _ _ ↦
      one_le_gaussWordSeq (fun k ↦ w.2 k) j
  have hrat_sub : Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ) ⊆ ⋃ w, C w := by
    intro x ⟨hx01, hxrat⟩
    have hdig : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k :=
      (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx01)).mp fun h ↦ hxrat h
    let w : {u : Fin n → ℕ // ∀ i, u i ∈ Ici 1} :=
      ⟨fun i ↦ cfDigit x (i.1 + 1), fun i ↦ hdig _ (Nat.succ_pos _)⟩
    refine mem_iUnion.mpr ⟨w, mem_cylinder_of_cfDigit_eq (Ioo_subset_Ico_self hx01)
      (fun j _ _ ↦ one_le_gaussWordSeq (fun k ↦ w.2 k) j) fun k hk1 hkn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [show m + 1 = (⟨m, by omega⟩ : Fin n).1 + 1 from rfl, gaussWordSeq_succ]
  have hvol_le : MeasureTheory.volume (⋃ w, C w) ≤ 1 :=
    (MeasureTheory.measure_mono hunion_sub).trans_eq (by rw [Real.volume_Icc]; norm_num)
  have hvol_ge : 1 ≤ MeasureTheory.volume (⋃ w, C w) := by
    have hzero := (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero MeasureTheory.volume
    calc
      (1 : ℝ≥0∞) = MeasureTheory.volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
      _ = MeasureTheory.volume (Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) :=
          (MeasureTheory.measure_sdiff_null hzero).symm
      _ ≤ MeasureTheory.volume (⋃ w, C w) := MeasureTheory.measure_mono hrat_sub
  rw [← MeasureTheory.measure_iUnion hdisj fun w ↦ measurableSet_cylinder _ n]
  exact le_antisymm hvol_le hvol_ge

end Papers.arxiv_2309_00353
