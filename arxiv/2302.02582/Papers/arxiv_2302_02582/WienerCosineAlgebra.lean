module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wiener Cosine Algebra `ℓ¹(ℕ)` and Cosine Convolution

This module develops the Banach algebra structure on `CosSeq := lp (fun _ : ℕ ↦ ℝ) 1` equipped
with the cosine-series convolution product `(c ⋆ d)` corresponding to pointwise multiplication of
`∑ n, c_n cos(n θ)` on `[0, π]`. It also supplies finite-support norm/sum helpers and the
diagonal spectral operators `highPart` and `op4` used by the contraction proof in
`SteadyStateBoundsContraction`.
-/

public section

open Filter Metric NNReal Real Set Topology
open scoped ENNReal

noncomputable section

namespace Papers.arxiv_2302_02582

/-- `ℓ¹(ℕ)` cosine sequence space representing `∑' n, cosAt c n * Real.cos (n * θ)`. -/
abbrev CosSeq : Type := lp (fun _ : ℕ ↦ ℝ) 1

/-- `n`-th cosine coefficient of a sequence in `CosSeq`. -/
def cosAt (c : CosSeq) (n : ℕ) : ℝ := c.1 n

lemma cosSeq_ext {c d : CosSeq} (h : ∀ n : ℕ, cosAt c n = cosAt d n) : c = d :=
  lp.ext (funext h)

@[simp]
lemma cosAt_zero (n : ℕ) : cosAt 0 n = 0 := by rfl

@[simp]
lemma cosAt_add (c d : CosSeq) (n : ℕ) : cosAt (c + d) n = cosAt c n + cosAt d n := by rfl

@[simp]
lemma cosAt_sub (c d : CosSeq) (n : ℕ) : cosAt (c - d) n = cosAt c n - cosAt d n := by rfl

@[simp]
lemma cosAt_neg (c : CosSeq) (n : ℕ) : cosAt (-c) n = -cosAt c n := by rfl

@[simp]
lemma cosAt_smul (r : ℝ) (c : CosSeq) (n : ℕ) : cosAt (r • c) n = r * cosAt c n := by rfl

lemma cosAt_nsmul (k : ℕ) (c : CosSeq) (n : ℕ) :
    cosAt (k • c) n = (k : ℝ) * cosAt c n := by
  change k • cosAt c n = (k : ℝ) * cosAt c n
  rw [nsmul_eq_mul]

lemma cosAt_sum {ι : Type*} (s : Finset ι) (f : ι → CosSeq) (n : ℕ) :
    cosAt (∑ i ∈ s, f i) n = ∑ i ∈ s, cosAt (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cosAt_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, cosAt_add, ih]

lemma abs_cosAt_le_norm (c : CosSeq) (n : ℕ) : |cosAt c n| ≤ ‖c‖ := by
  simpa [cosAt, Real.norm_eq_abs] using
    lp.norm_apply_le_norm (p := (1 : ℝ≥0∞)) one_ne_zero c n

lemma cosSeq_norm_eq (c : CosSeq) : ‖c‖ = ∑' n : ℕ, |cosAt c n| := by
  simpa [cosAt, Real.norm_eq_abs, ENNReal.toReal_one] using
    lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by norm_num) c

lemma cosSeq_summable_abs (c : CosSeq) : Summable (fun n : ℕ ↦ |cosAt c n|) := by
  simpa [cosAt, Real.norm_eq_abs, ENNReal.toReal_one] using
    (lp.memℓp c).summable (p := (1 : ℝ≥0∞)) (by norm_num)

lemma cosSeq_memℓp_iff {f : ℕ → ℝ} : Memℓp f 1 ↔ Summable (fun n : ℕ ↦ |f n|) := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_one] using
    memℓp_gen_iff (p := (1 : ℝ≥0∞)) (E := fun _ : ℕ ↦ ℝ) (by norm_num)

/-- Constructor for `CosSeq` from a coefficient sequence with summable absolute values. -/
def mkCosSeq (f : ℕ → ℝ) (hf : Summable (fun n : ℕ ↦ |f n|)) : CosSeq :=
  ⟨f, cosSeq_memℓp_iff.mpr hf⟩

lemma cosAt_mkCosSeq (f : ℕ → ℝ) (hf : Summable (fun n : ℕ ↦ |f n|)) (n : ℕ) :
    cosAt (mkCosSeq f hf) n = f n := by rfl

lemma summable_abs_of_finite_support {f : ℕ → ℝ} {N : ℕ} (hf : ∀ n, N ≤ n → f n = 0) :
    Summable (fun n : ℕ ↦ |f n|) := by
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [hf n hn]

lemma cosSeq_norm_eq_sum {N : ℕ} (c : CosSeq) (hc : ∀ n, N ≤ n → cosAt c n = 0) :
    ‖c‖ = ∑ n ∈ Finset.range N, |cosAt c n| := by
  rw [cosSeq_norm_eq, tsum_eq_sum]
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  simp [hc n hn]

lemma cosSeq_norm_eq_Icc {N : ℕ} (c : CosSeq) (h0 : cosAt c 0 = 0)
    (hc : ∀ n, N + 1 ≤ n → cosAt c n = 0) :
    ‖c‖ = ∑ n ∈ Finset.Icc 1 N, |cosAt c n| := by
  rw [cosSeq_norm_eq_sum c hc, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), h0, abs_zero, zero_add]
  rfl

private lemma natAbs_cast_real (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma nat_ceil_div_bound (a : ℤ) (b : ℕ) (hb : 0 < b) :
    |(a : ℝ) / (b : ℝ)| ≤ (((a.natAbs * 1000000 + b - 1) / b : ℕ) : ℝ) / 1000000 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [abs_div, abs_of_pos hbR, div_le_div_iff₀ hbR (by positivity)]
  have h1 : a.natAbs * 1000000 ≤ ((a.natAbs * 1000000 + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a.natAbs * 1000000 + b - 1) b
    have hmod : (a.natAbs * 1000000 + b - 1) % b ≤ b - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hb)
    rw [Nat.mul_comm] at hdiv
    omega
  have h1R : ((a.natAbs : ℝ) * 1000000) ≤
      (((a.natAbs * 1000000 + b - 1) / b : ℕ) : ℝ) * (b : ℝ) := by
    exact_mod_cast h1
  rw [← natAbs_cast_real]
  linarith

lemma cosSeq_norm_le_of_ceil {c : CosSeq} {N M : ℕ} (q : ℕ → ℤ × ℕ) (h0 : cosAt c 0 = 0)
    (hsupp : ∀ n, N + 1 ≤ n → cosAt c n = 0) (hpos : ∀ n ∈ Finset.Icc 1 N, 0 < (q n).2)
    (heq : ∀ n ∈ Finset.Icc 1 N, cosAt c n = ((q n).1 : ℝ) / ((q n).2 : ℝ))
    (hbound : ∑ n ∈ Finset.Icc 1 N,
      ((q n).1.natAbs * 1000000 + (q n).2 - 1) / (q n).2 ≤ M) :
    ‖c‖ ≤ (M : ℝ) / 1000000 := by
  rw [cosSeq_norm_eq_Icc c h0 hsupp]
  calc ∑ n ∈ Finset.Icc 1 N, |cosAt c n|
      ≤ ∑ n ∈ Finset.Icc 1 N,
          ((((q n).1.natAbs * 1000000 + (q n).2 - 1) / (q n).2 : ℕ) : ℝ) / 1000000 := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [heq n hn]
        exact nat_ceil_div_bound _ _ (hpos n hn)
    _ = (∑ n ∈ Finset.Icc 1 N,
          (((q n).1.natAbs * 1000000 + (q n).2 - 1) / (q n).2 : ℕ) : ℝ) / 1000000 := by
        rw [Finset.sum_div]
    _ ≤ (M : ℝ) / 1000000 := by gcongr; exact_mod_cast hbound

/-- Basis cosine mode `cos(k θ)` in `CosSeq`. -/
def cosUnit (k : ℕ) : CosSeq := lp.single (1 : ℝ≥0∞) k 1

lemma cosUnit_apply (k n : ℕ) : cosAt (cosUnit k) n = if n = k then 1 else 0 := by
  change (lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) k 1 : CosSeq) n = if n = k then 1 else 0
  rw [lp.single_apply, Pi.single_apply]

lemma cosUnit_norm (k : ℕ) : ‖cosUnit k‖ = 1 := by
  rw [cosSeq_norm_eq_sum (cosUnit k) (N := k + 1)]
  · rw [Finset.sum_eq_single k]
    · simp [cosUnit_apply]
    · intro b _ hbk; simp [cosUnit_apply, hbk]
    · intro hk; simp at hk
  · intro n hn; simp [cosUnit_apply, show n ≠ k by omega]

/-- Symmetric natural distance `|m - l|`. -/
def natDist (m l : ℕ) : ℕ := if m ≤ l then l - m else m - l

lemma natDist_def (m l : ℕ) : natDist m l = if m ≤ l then l - m else m - l := by rfl

lemma natDist_comm (m l : ℕ) : natDist m l = natDist l m := by
  simp only [natDist]; split_ifs <;> omega

lemma natDist_self (m : ℕ) : natDist m m = 0 := by simp [natDist]

lemma natDist_zero_left (l : ℕ) : natDist 0 l = l := by simp [natDist]

lemma natDist_zero_right (m : ℕ) : natDist m 0 = m := by
  by_cases hm : m ≤ 0
  · have : m = 0 := by omega
    subst this; simp [natDist]
  · simp [natDist, hm]

lemma natDist_eq_zero {m l : ℕ} : natDist m l = 0 ↔ m = l := by
  simp only [natDist]; split_ifs <;> omega

lemma natDist_le_max (m l : ℕ) : natDist m l ≤ max m l := by
  simp only [natDist]; split_ifs <;> omega

private lemma cosPair_summable (c d : CosSeq) :
    Summable (fun p : ℕ × ℕ ↦ |cosAt c p.1| * |cosAt d p.2|) := by
  refine (summable_prod_of_nonneg fun p ↦ by positivity).2 ⟨?_, ?_⟩
  · intro m; exact (cosSeq_summable_abs d).mul_left |cosAt c m|
  · simpa only [_root_.tsum_mul_left] using
      (cosSeq_summable_abs c).mul_right (∑' l : ℕ, |cosAt d l|)

private lemma cosPair_norm_tsum (c d : CosSeq) :
    ∑' p : ℕ × ℕ, |cosAt c p.1| * |cosAt d p.2| = ‖c‖ * ‖d‖ := by
  rw [(cosPair_summable c d).tsum_prod, cosSeq_norm_eq, cosSeq_norm_eq]
  simp_rw [_root_.tsum_mul_left, _root_.tsum_mul_right]

private def cosTerm (c d : CosSeq) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (cosAt c p.1 * cosAt d p.2 / 2) *
    ((if p.1 + p.2 = n then (1 : ℝ) else 0) + (if natDist p.1 p.2 = n then (1 : ℝ) else 0))

private lemma abs_cosTerm_le (c d : CosSeq) (n : ℕ) (p : ℕ × ℕ) :
    |cosTerm c d n p| ≤ |cosAt c p.1| * |cosAt d p.2| := by
  have h01 : |(if p.1 + p.2 = n then (1 : ℝ) else 0) +
      (if natDist p.1 p.2 = n then (1 : ℝ) else 0)| ≤ 2 := by
    split_ifs <;> norm_num
  calc
    |cosTerm c d n p|
        = |cosAt c p.1| * |cosAt d p.2| / 2 *
            |(if p.1 + p.2 = n then (1 : ℝ) else 0) +
              (if natDist p.1 p.2 = n then (1 : ℝ) else 0)| := by
          simp [cosTerm, abs_mul, abs_div]
    _ ≤ |cosAt c p.1| * |cosAt d p.2| / 2 * 2 := by gcongr
    _ = |cosAt c p.1| * |cosAt d p.2| := by ring

private lemma cosTerm_summable (c d : CosSeq) (n : ℕ) : Summable (cosTerm c d n) :=
  Summable.of_norm_bounded (cosPair_summable c d) fun p ↦ by
    simpa [Real.norm_eq_abs] using abs_cosTerm_le c d n p

private def cosMulFn (c d : CosSeq) (n : ℕ) : ℝ := ∑' p : ℕ × ℕ, cosTerm c d n p

private lemma abs_cosMulFn_le (c d : CosSeq) (n : ℕ) :
    |cosMulFn c d n| ≤ ∑' p : ℕ × ℕ,
      (|cosAt c p.1| * |cosAt d p.2| / 2) *
        ((if p.1 + p.2 = n then (1 : ℝ) else 0) +
          (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) := by
  have hle : ∀ p : ℕ × ℕ, ‖cosTerm c d n p‖ ≤
      (|cosAt c p.1| * |cosAt d p.2| / 2) *
        ((if p.1 + p.2 = n then (1 : ℝ) else 0) +
          (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) := by
    intro p
    rw [Real.norm_eq_abs, cosTerm, abs_mul, abs_div, abs_mul]
    have hpos : (0 : ℝ) ≤ (if p.1 + p.2 = n then 1 else 0) +
        (if natDist p.1 p.2 = n then 1 else 0) := by split_ifs <;> norm_num
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hpos]
  have hs : Summable fun p : ℕ × ℕ ↦
      (|cosAt c p.1| * |cosAt d p.2| / 2) *
        ((if p.1 + p.2 = n then (1 : ℝ) else 0) +
          (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
      (cosPair_summable c d)
    have h01 : (if p.1 + p.2 = n then (1 : ℝ) else 0) +
        (if natDist p.1 p.2 = n then (1 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
    have h2 : (|cosAt c p.1| * |cosAt d p.2| / 2) *
        ((if p.1 + p.2 = n then (1 : ℝ) else 0) +
          (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) ≤
        (|cosAt c p.1| * |cosAt d p.2| / 2) * 2 :=
      mul_le_mul_of_nonneg_left h01 (by positivity)
    linarith
  have hnorm : Summable (fun p : ℕ × ℕ ↦ ‖cosTerm c d n p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_cosTerm_le c d n p) (cosPair_summable c d)
  simpa [Real.norm_eq_abs, cosMulFn] using (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum hle hs)

private lemma cosMul_abs_pair_summable (c d : CosSeq) :
    Summable (fun p : ℕ × ℕ ↦ |cosAt c p.1| * |cosAt d p.2| / 2) := by
  simpa [div_eq_mul_inv] using (cosPair_summable c d).mul_right (2 : ℝ)⁻¹

private lemma tsum_indicator_fiber {α : Type*} (f : ℕ × ℕ → ℝ) (g : ℕ × ℕ → α) (a : α)
    [DecidableEq α] (_hf : Summable f) :
    (∑' p : ℕ × ℕ, f p * (if g p = a then (1 : ℝ) else 0)) =
      ∑' p : g ⁻¹' {a}, f p := by
  have hind : (fun p : ℕ × ℕ ↦ f p * (if g p = a then (1 : ℝ) else 0)) =
      (g ⁻¹' {a}).indicator f := by
    ext p
    by_cases hp : g p = a
    · simp [hp]
    · simp [hp]
  rw [hind, tsum_subtype (g ⁻¹' {a}) f]

private lemma tsum_fiber_sum {α : Type*} (f : ℕ × ℕ → ℝ) (g : ℕ × ℕ → α) (hf : Summable f) :
    ∑' a : α, ∑' p : g ⁻¹' {a}, f p = ∑' p : ℕ × ℕ, f p := by
  have h1 : HasSum (fun a : α ↦ ∑' p : g ⁻¹' {a}, f p) (∑' p : ℕ × ℕ, f p) :=
    ((Equiv.sigmaFiberEquiv g).hasSum_iff.mpr hf.hasSum).sigma fun a ↦ (hf.subtype _).hasSum
  exact h1.tsum_eq

private lemma cosMul_summable_abs (c d : CosSeq) :
    Summable (fun n : ℕ ↦ |cosMulFn c d n|) := by
  let g₁ : ℕ × ℕ → ℝ := fun p ↦ |cosAt c p.1| * |cosAt d p.2| / 2
  have hg₁ : Summable g₁ := cosMul_abs_pair_summable c d
  have hf₁ : Summable fun n : ℕ ↦ ∑' p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}, g₁ p :=
    ((Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)).summable_iff.mpr hg₁).sigma
  have hf₂ : Summable fun n : ℕ ↦ ∑' p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n}, g₁ p :=
    ((Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ natDist p.1 p.2)).summable_iff.mpr hg₁).sigma
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hf₁.add hf₂)
  have ha : Summable fun p : ℕ × ℕ ↦ g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun p ↦ by split_ifs <;> linarith [show 0 ≤ g₁ p by positivity]) hg₁
  have hb : Summable fun p : ℕ × ℕ ↦ g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun p ↦ by split_ifs <;> linarith [show 0 ≤ g₁ p by positivity]) hg₁
  calc
    |cosMulFn c d n|
        ≤ ∑' p : ℕ × ℕ, (g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0) +
            g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) := by
          refine (abs_cosMulFn_le c d n).trans (le_of_eq (tsum_congr fun p ↦ ?_))
          dsimp only [g₁]; ring
    _ = (∑' p : ℕ × ℕ, g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0)) +
          (∑' p : ℕ × ℕ, g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) :=
        ha.tsum_add hb
    _ = (∑' p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}, g₁ p) +
          (∑' p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n}, g₁ p) := by
        rw [tsum_indicator_fiber g₁ (fun p ↦ p.1 + p.2) n hg₁,
          tsum_indicator_fiber g₁ (fun p ↦ natDist p.1 p.2) n hg₁]

/-- Cosine convolution product `(c ⋆ d)` in the Wiener algebra `CosSeq`. -/
def cosConv (c d : CosSeq) : CosSeq :=
  mkCosSeq (cosMulFn c d) (cosMul_summable_abs c d)

/-- Infix cosine-series convolution product `c ⋆ d` in `CosSeq`. -/
scoped infixl:70 " ⋆ " => cosConv

private lemma cosConv_apply (c d : CosSeq) (n : ℕ) : cosAt (c ⋆ d) n = cosMulFn c d n := rfl

lemma cosConv_norm_le (c d : CosSeq) : ‖c ⋆ d‖ ≤ ‖c‖ * ‖d‖ := by
  let g₁ : ℕ × ℕ → ℝ := fun p ↦ |cosAt c p.1| * |cosAt d p.2| / 2
  have hg₁ : Summable g₁ := cosMul_abs_pair_summable c d
  have hf₁ : Summable fun n : ℕ ↦ ∑' p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}, g₁ p :=
    ((Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)).summable_iff.mpr hg₁).sigma
  have hf₂ : Summable fun n : ℕ ↦ ∑' p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n}, g₁ p :=
    ((Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ natDist p.1 p.2)).summable_iff.mpr hg₁).sigma
  rw [cosSeq_norm_eq]
  calc
    ∑' n : ℕ, |cosAt (c ⋆ d) n|
        ≤ ∑' n : ℕ, ((∑' p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}, g₁ p) +
            (∑' p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n}, g₁ p)) := by
          refine (cosMul_summable_abs c d).tsum_le_tsum (fun n ↦ ?_) (hf₁.add hf₂)
          have ha : Summable fun p : ℕ × ℕ ↦ g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0) :=
            Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
              (fun p ↦ by split_ifs <;> linarith [show 0 ≤ g₁ p by positivity]) hg₁
          have hb : Summable fun p : ℕ × ℕ ↦
              g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0) :=
            Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
              (fun p ↦ by split_ifs <;> linarith [show 0 ≤ g₁ p by positivity]) hg₁
          calc
            |cosAt (c ⋆ d) n|
                ≤ ∑' p : ℕ × ℕ, (g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0) +
                    g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) := by
                  refine (abs_cosMulFn_le c d n).trans (le_of_eq (tsum_congr fun p ↦ ?_))
                  dsimp only [g₁]; ring
            _ = (∑' p : ℕ × ℕ, g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0)) +
                  (∑' p : ℕ × ℕ, g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) :=
                ha.tsum_add hb
            _ = _ := by
                rw [tsum_indicator_fiber g₁ (fun p ↦ p.1 + p.2) n hg₁,
                  tsum_indicator_fiber g₁ (fun p ↦ natDist p.1 p.2) n hg₁]
    _ = (∑' n : ℕ, ∑' p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}, g₁ p) +
          (∑' n : ℕ, ∑' p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n}, g₁ p) :=
        hf₁.tsum_add hf₂
    _ = (∑' p : ℕ × ℕ, g₁ p) + (∑' p : ℕ × ℕ, g₁ p) := by
        rw [tsum_fiber_sum g₁ (fun p ↦ p.1 + p.2) hg₁,
          tsum_fiber_sum g₁ (fun p ↦ natDist p.1 p.2) hg₁]
    _ = ∑' p : ℕ × ℕ, |cosAt c p.1| * |cosAt d p.2| := by
        rw [← hg₁.tsum_add hg₁]; exact tsum_congr fun p ↦ by dsimp only [g₁]; ring
    _ = ‖c‖ * ‖d‖ := cosPair_norm_tsum c d

lemma cosConv_comm (c d : CosSeq) : c ⋆ d = d ⋆ c := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosConv_apply, cosMulFn]
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (cosTerm c d n)]
  refine tsum_congr fun ⟨m, l⟩ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, cosTerm, add_comm l m, natDist_comm l m]
  ring

lemma cosConv_add_left (c₁ c₂ d : CosSeq) : (c₁ + c₂) ⋆ d = c₁ ⋆ d + c₂ ⋆ d := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_add, cosConv_apply, cosMulFn]
  rw [← (cosTerm_summable c₁ d n).tsum_add (cosTerm_summable c₂ d n)]
  refine tsum_congr fun p ↦ ?_
  simp only [cosTerm, cosAt_add]; ring

lemma cosConv_add_right (c d₁ d₂ : CosSeq) : c ⋆ (d₁ + d₂) = c ⋆ d₁ + c ⋆ d₂ := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_add, cosConv_apply, cosMulFn]
  rw [← (cosTerm_summable c d₁ n).tsum_add (cosTerm_summable c d₂ n)]
  refine tsum_congr fun p ↦ ?_
  simp only [cosTerm, cosAt_add]; ring

lemma cosConv_sub_left (c₁ c₂ d : CosSeq) : (c₁ - c₂) ⋆ d = c₁ ⋆ d - c₂ ⋆ d := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_sub, cosConv_apply, cosMulFn]
  rw [← (cosTerm_summable c₁ d n).tsum_sub (cosTerm_summable c₂ d n)]
  refine tsum_congr fun p ↦ ?_
  simp only [cosTerm, cosAt_sub]; ring

lemma cosConv_sub_right (c d₁ d₂ : CosSeq) : c ⋆ (d₁ - d₂) = c ⋆ d₁ - c ⋆ d₂ := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_sub, cosConv_apply, cosMulFn]
  rw [← (cosTerm_summable c d₁ n).tsum_sub (cosTerm_summable c d₂ n)]
  refine tsum_congr fun p ↦ ?_
  simp only [cosTerm, cosAt_sub]; ring

lemma cosConv_smul_left (r : ℝ) (c d : CosSeq) : (r • c) ⋆ d = r • (c ⋆ d) := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_smul, cosConv_apply, cosMulFn]
  rw [← (cosTerm_summable c d n).tsum_mul_left r]
  refine tsum_congr fun p ↦ ?_
  simp only [cosTerm, cosAt_smul]; ring

lemma cosConv_smul_right (r : ℝ) (c d : CosSeq) : c ⋆ (r • d) = r • (c ⋆ d) := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_smul, cosConv_apply, cosMulFn]
  rw [← (cosTerm_summable c d n).tsum_mul_left r]
  refine tsum_congr fun p ↦ ?_
  simp only [cosTerm, cosAt_smul]; ring

lemma cosConv_zero_right (c : CosSeq) : c ⋆ (0 : CosSeq) = 0 := by
  calc c ⋆ (0 : CosSeq) = c ⋆ ((0 : CosSeq) - 0) := by rw [sub_self]
    _ = c ⋆ 0 - c ⋆ 0 := cosConv_sub_right _ _ _
    _ = 0 := sub_self _

lemma cosConv_zero_left (d : CosSeq) : (0 : CosSeq) ⋆ d = 0 := by
  rw [cosConv_comm, cosConv_zero_right]

lemma cosConv_unit_left (d : CosSeq) : cosUnit 0 ⋆ d = d := by
  refine cosSeq_ext fun n ↦ ?_
  rw [cosConv_apply, cosMulFn]
  have hsingle : ∀ p : ℕ × ℕ, p ≠ (0, n) → cosTerm (cosUnit 0) d n p = 0 := by
    intro ⟨m, l⟩ hne
    by_cases hm : m = 0
    · subst hm
      have hln : l ≠ n := fun h ↦ hne (Prod.ext rfl h)
      simp [cosTerm, cosUnit_apply, natDist_zero_left, hln]
    · simp [cosTerm, cosUnit_apply, hm]
  rw [tsum_eq_single (0, n) hsingle]
  simp only [cosTerm, cosUnit_apply, ↓reduceIte, one_mul, zero_add, natDist_zero_left]
  ring

lemma cosConv_unit_right (c : CosSeq) : c ⋆ cosUnit 0 = c := by
  rw [cosConv_comm, cosConv_unit_left]

lemma cosConv_zero_apply (c d : CosSeq) :
    cosAt (c ⋆ d) 0 = cosAt c 0 * cosAt d 0 +
      (1 / 2 : ℝ) * ∑' n : ℕ, cosAt c (n + 1) * cosAt d (n + 1) := by
  rw [cosConv_apply, cosMulFn]
  have hdiag : ∀ p : ℕ × ℕ, p.2 ≠ p.1 → cosTerm c d 0 p = 0 := by
    intro ⟨m, l⟩ hne
    have h1 : m + l ≠ 0 := fun h ↦ hne (by omega)
    have h2 : natDist m l ≠ 0 := fun h ↦ hne (natDist_eq_zero.mp h).symm
    simp only [cosTerm, h1, ↓reduceIte, h2, add_zero, mul_zero]
  have hsum : Summable (fun m : ℕ ↦ cosTerm c d 0 (m, m)) :=
    (cosTerm_summable c d 0).comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have hts : ∑' p : ℕ × ℕ, cosTerm c d 0 p = ∑' m : ℕ, cosTerm c d 0 (m, m) := by
    rw [← Function.Injective.tsum_eq (g := fun m : ℕ ↦ (m, m))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
    intro ⟨m, l⟩ hmem
    by_contra hnot
    exact hmem (hdiag (m, l) fun h ↦ hnot ⟨m, Prod.ext rfl h.symm⟩)
  rw [hts, hsum.tsum_eq_zero_add]
  have h0 : cosTerm c d 0 (0, 0) = cosAt c 0 * cosAt d 0 := by
    simp only [cosTerm, natDist_self, ↓reduceIte]; ring
  have hsucc : (fun n : ℕ ↦ cosTerm c d 0 (n + 1, n + 1)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (cosAt c (n + 1) * cosAt d (n + 1)) := by
    ext n
    have hne : n + 1 + (n + 1) ≠ 0 := by omega
    simp only [cosTerm, hne, ↓reduceIte, natDist_self, zero_add]
    ring
  rw [h0, hsucc, _root_.tsum_mul_left]

lemma abs_cosConv_zero_le {c d : CosSeq} {M : ℝ} (h0 : |cosAt c 0| ≤ M)
    (h1 : ∀ n : ℕ, |cosAt c (n + 1)| ≤ 2 * M) : |cosAt (c ⋆ d) 0| ≤ M * ‖d‖ := by
  rw [cosConv_zero_apply]
  have hM0 : 0 ≤ M := (abs_nonneg (cosAt c 0)).trans h0
  have hs_abs : Summable (fun n : ℕ ↦ |cosAt c (n + 1) * cosAt d (n + 1)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (((cosSeq_summable_abs d).comp_injective Nat.succ_injective).mul_left (2 * M))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 n) (abs_nonneg _)
  have hnorm_succ : Summable (fun n : ℕ ↦ ‖cosAt c (n + 1) * cosAt d (n + 1)‖) := by
    simpa [Real.norm_eq_abs] using hs_abs
  have hsum_succ :
      |∑' n : ℕ, cosAt c (n + 1) * cosAt d (n + 1)| ≤ 2 * M * ∑' n : ℕ, |cosAt d (n + 1)| := by
    calc
      |∑' n : ℕ, cosAt c (n + 1) * cosAt d (n + 1)|
          ≤ ∑' n : ℕ, ‖cosAt c (n + 1) * cosAt d (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_succ
      _ = ∑' n : ℕ, |cosAt c (n + 1) * cosAt d (n + 1)| := by simp [Real.norm_eq_abs]
      _ ≤ ∑' n : ℕ, (2 * M) * |cosAt d (n + 1)| := by
            refine hs_abs.tsum_le_tsum (fun n ↦ ?_)
              (((cosSeq_summable_abs d).comp_injective Nat.succ_injective).mul_left (2 * M))
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (h1 n) (abs_nonneg _)
      _ = 2 * M * ∑' n : ℕ, |cosAt d (n + 1)| := by rw [_root_.tsum_mul_left]
  have hnorm_split : |cosAt d 0| + ∑' n : ℕ, |cosAt d (n + 1)| = ‖d‖ := by
    rw [cosSeq_norm_eq, (cosSeq_summable_abs d).tsum_eq_zero_add]
  calc
    |cosAt c 0 * cosAt d 0 + (1 / 2 : ℝ) * ∑' n : ℕ, cosAt c (n + 1) * cosAt d (n + 1)|
        ≤ |cosAt c 0 * cosAt d 0| +
            |(1 / 2 : ℝ) * ∑' n : ℕ, cosAt c (n + 1) * cosAt d (n + 1)| := abs_add_le _ _
    _ = |cosAt c 0| * |cosAt d 0| +
            (1 / 2 : ℝ) * |∑' n : ℕ, cosAt c (n + 1) * cosAt d (n + 1)| := by
          simp [abs_mul]
    _ ≤ M * |cosAt d 0| + (1 / 2 : ℝ) * (2 * M * ∑' n : ℕ, |cosAt d (n + 1)|) := by gcongr
    _ = M * (|cosAt d 0| + ∑' n : ℕ, |cosAt d (n + 1)|) := by ring
    _ = M * ‖d‖ := by rw [hnorm_split]

lemma cosConv_finite_support_eq {M₁ M₂ : ℕ} (c d : CosSeq)
    (hc : ∀ m, M₁ ≤ m → cosAt c m = 0) (hd : ∀ l, M₂ ≤ l → cosAt d l = 0) (n : ℕ) :
    cosAt (c ⋆ d) n = ∑ m ∈ Finset.range M₁, ∑ l ∈ Finset.range M₂,
      (cosAt c m * cosAt d l / 2) *
        ((if m + l = n then (1 : ℝ) else 0) + (if natDist m l = n then (1 : ℝ) else 0)) := by
  rw [cosConv_apply, cosMulFn]
  have hsupp : ∀ p : ℕ × ℕ, p ∉ Finset.range M₁ ×ˢ Finset.range M₂ → cosTerm c d n p = 0 := by
    intro ⟨m, l⟩ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
    rcases hp with hm | hl
    · simp [cosTerm, hc m hm]
    · simp [cosTerm, hd l hl]
  rw [tsum_eq_sum hsupp, Finset.sum_product]
  rfl

lemma cosConv_apply_eq_zero_of_disjoint {c d : CosSeq} {M N n : ℕ}
    (hc : ∀ m, M ≤ m → cosAt c m = 0) (hd : ∀ l, l ≤ N → cosAt d l = 0)
    (hmn : ∀ m < M, ∀ l, N < l → m + l ≠ n ∧ natDist m l ≠ n) :
    cosAt (c ⋆ d) n = 0 := by
  rw [cosConv_apply, cosMulFn,
    show (fun p : ℕ × ℕ ↦ cosTerm c d n p) = fun _ ↦ 0 from funext fun ⟨m, l⟩ ↦ by
      by_cases hm : m < M
      · by_cases hl : l ≤ N
        · simp [cosTerm, hd l hl]
        · obtain ⟨h1, h2⟩ := hmn m hm l (Nat.lt_of_not_le hl)
          simp [cosTerm, h1, h2]
      · simp [cosTerm, hc m (Nat.le_of_not_lt hm)],
    tsum_zero]

/-- Cosine series evaluation `∑' n, c_n cos(n z)`. -/
def cosEval (c : CosSeq) (z : ℝ) : ℝ := ∑' n : ℕ, cosAt c n * Real.cos (n * z)

lemma cosEval_def (c : CosSeq) (z : ℝ) :
    cosEval c z = ∑' n : ℕ, cosAt c n * Real.cos (n * z) := by rfl

lemma cosEval_summable (c : CosSeq) (z : ℝ) :
    Summable (fun n : ℕ ↦ cosAt c n * Real.cos (n * z)) :=
  Summable.of_norm_bounded (cosSeq_summable_abs c) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma abs_cosEval_le (c : CosSeq) (z : ℝ) : |cosEval c z| ≤ ‖c‖ := by
  have hnorm : Summable (fun n : ℕ ↦ ‖cosAt c n * Real.cos (n * z)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (cosSeq_summable_abs c)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  calc
    |cosEval c z| ≤ ∑' n : ℕ, ‖cosAt c n * Real.cos (n * z)‖ := by
      simpa [Real.norm_eq_abs, cosEval_def] using norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, |cosAt c n| := by
      refine hnorm.tsum_le_tsum (fun n ↦ ?_) (cosSeq_summable_abs c)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    _ = ‖c‖ := (cosSeq_norm_eq c).symm

lemma cosEval_zero (c : CosSeq) : cosEval c 0 = ∑' n : ℕ, cosAt c n := by
  simp [cosEval_def]

lemma cosEval_add (c d : CosSeq) (z : ℝ) :
    cosEval (c + d) z = cosEval c z + cosEval d z := by
  simp only [cosEval_def, cosAt_add, add_mul]
  exact (cosEval_summable c z).tsum_add (cosEval_summable d z)

lemma cosEval_sub (c d : CosSeq) (z : ℝ) :
    cosEval (c - d) z = cosEval c z - cosEval d z := by
  simp only [cosEval_def, cosAt_sub, sub_mul]
  exact (cosEval_summable c z).tsum_sub (cosEval_summable d z)

lemma cosEval_smul (r : ℝ) (c : CosSeq) (z : ℝ) :
    cosEval (r • c) z = r * cosEval c z := by
  simp only [cosEval_def, cosAt_smul, mul_assoc]
  exact (cosEval_summable c z).tsum_mul_left r

lemma cosEval_unit_zero (z : ℝ) : cosEval (cosUnit 0) z = 1 := by
  rw [cosEval_def, tsum_eq_single 0]
  · simp [cosUnit_apply]
  · intro n hn; simp [cosUnit_apply, hn]

lemma cosEval_cosConv (c d : CosSeq) (z : ℝ) :
    cosEval (c ⋆ d) z = cosEval c z * cosEval d z := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    (cosAt c p.1 * Real.cos (p.1 * z)) * (cosAt d p.2 * Real.cos (p.2 * z))
  have hF_abs : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (cosPair_summable c d)
    simp only [F, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (by positivity) (by positivity)
  have hF : Summable F := Summable.of_norm hF_abs
  have hprod : cosEval c z * cosEval d z = ∑' p : ℕ × ℕ, F p :=
    (cosEval_summable c z).tsum_mul_tsum (cosEval_summable d z) hF
  have hcos_eq : ∀ m l : ℕ, Real.cos (m * z) * Real.cos (l * z) =
      (Real.cos ((m + l : ℕ) * z) + Real.cos ((natDist m l : ℕ) * z)) / 2 := by
    intro m l
    have h2 := Real.two_mul_cos_mul_cos (m * z) (l * z)
    have hdist : Real.cos (m * z - l * z) = Real.cos ((natDist m l : ℕ) * z) := by
      by_cases hml : m ≤ l
      · simp only [natDist, hml, ↓reduceIte]
        rw [Nat.cast_sub hml, ← Real.cos_neg]; congr 1; ring
      · have hlm : l ≤ m := by omega
        simp only [natDist, hml, ↓reduceIte]
        rw [Nat.cast_sub hlm]; congr 1; ring
    have hadd : Real.cos (m * z + l * z) = Real.cos ((m + l : ℕ) * z) := by
      congr 1; push_cast; ring
    linarith
  let G : ℕ × ℕ → ℝ := fun p ↦ (cosAt c p.1 * cosAt d p.2 / 2) * Real.cos ((p.1 + p.2 : ℕ) * z)
  let H : ℕ × ℕ → ℝ :=
    fun p ↦ (cosAt c p.1 * cosAt d p.2 / 2) * Real.cos ((natDist p.1 p.2 : ℕ) * z)
  have hG : Summable G := Summable.of_norm_bounded (cosPair_summable c d) fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hc : |cosAt c p.1| * |cosAt d p.2| / 2 * |Real.cos ((p.1 + p.2 : ℕ) * z)| ≤
        |cosAt c p.1| * |cosAt d p.2| / 2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    linarith [show (0 : ℝ) ≤ |cosAt c p.1| * |cosAt d p.2| / 2 by positivity]
  have hH : Summable H := Summable.of_norm_bounded (cosPair_summable c d) fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hc : |cosAt c p.1| * |cosAt d p.2| / 2 * |Real.cos ((natDist p.1 p.2 : ℕ) * z)| ≤
        |cosAt c p.1| * |cosAt d p.2| / 2 * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    linarith [show (0 : ℝ) ≤ |cosAt c p.1| * |cosAt d p.2| / 2 by positivity]
  have hFG : F = fun p ↦ G p + H p := by
    ext p
    simp only [F, G, H]
    calc
      (cosAt c p.1 * Real.cos (p.1 * z)) * (cosAt d p.2 * Real.cos (p.2 * z))
          = (cosAt c p.1 * cosAt d p.2) * (Real.cos (p.1 * z) * Real.cos (p.2 * z)) := by ring
      _ = (cosAt c p.1 * cosAt d p.2) *
            ((Real.cos ((p.1 + p.2 : ℕ) * z) +
              Real.cos ((natDist p.1 p.2 : ℕ) * z)) / 2) := by
          rw [hcos_eq]
      _ = G p + H p := by ring
  have hhalf : Summable (fun p : ℕ × ℕ ↦ cosAt c p.1 * cosAt d p.2 / 2) :=
    Summable.of_norm_bounded (cosPair_summable c d) fun p ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_self (by positivity) (by norm_num)
  have hfibG : ∑' p : ℕ × ℕ, G p =
      ∑' n : ℕ, (∑' p : ℕ × ℕ, (cosAt c p.1 * cosAt d p.2 / 2) *
          (if p.1 + p.2 = n then (1 : ℝ) else 0)) * Real.cos (n * z) := by
    rw [← tsum_fiber_sum G (fun p ↦ p.1 + p.2) hG]
    refine tsum_congr fun n ↦ ?_
    have hsub : ∀ p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n},
        G p = (cosAt c p.1.1 * cosAt d p.1.2 / 2) * Real.cos (n * z) := by
      rintro ⟨⟨m, l⟩, hml⟩
      have hml' : m + l = n := by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hml
      dsimp only [G]; rw [hml']
    rw [tsum_congr hsub]
    have hs1 : Summable (fun p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n} ↦
        cosAt c p.1.1 * cosAt d p.1.2 / 2) :=
      hhalf.subtype _
    rw [hs1.tsum_mul_right (Real.cos (n * z)),
      tsum_indicator_fiber (fun p : ℕ × ℕ ↦ cosAt c p.1 * cosAt d p.2 / 2)
        (fun p ↦ p.1 + p.2) n hhalf]
  have hfibH : ∑' p : ℕ × ℕ, H p =
      ∑' n : ℕ, (∑' p : ℕ × ℕ,
        (cosAt c p.1 * cosAt d p.2 / 2) * (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) *
          Real.cos (n * z) := by
    rw [← tsum_fiber_sum H (fun p ↦ natDist p.1 p.2) hH]
    refine tsum_congr fun n ↦ ?_
    have hsub : ∀ p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n},
        H p = (cosAt c p.1.1 * cosAt d p.1.2 / 2) * Real.cos (n * z) := by
      rintro ⟨⟨m, l⟩, hml⟩
      have hml' : natDist m l = n := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using hml
      dsimp only [H]; rw [hml']
    rw [tsum_congr hsub]
    have hs1 : Summable (fun p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n} ↦
        cosAt c p.1.1 * cosAt d p.1.2 / 2) :=
      hhalf.subtype _
    rw [hs1.tsum_mul_right (Real.cos (n * z)),
      tsum_indicator_fiber (fun p : ℕ × ℕ ↦ cosAt c p.1 * cosAt d p.2 / 2)
        (fun p ↦ natDist p.1 p.2) n hhalf]
  have hsG : Summable fun n : ℕ ↦
      (∑' p : ℕ × ℕ, (cosAt c p.1 * cosAt d p.2 / 2) * (if p.1 + p.2 = n then (1 : ℝ) else 0)) *
        Real.cos (n * z) := by
    let g₁ : ℕ × ℕ → ℝ := fun p ↦ |cosAt c p.1| * |cosAt d p.2| / 2
    have hg₁ : Summable g₁ := cosMul_abs_pair_summable c d
    have hf₁ : Summable fun n : ℕ ↦ ∑' p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}, g₁ p :=
      ((Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)).summable_iff.mpr hg₁).sigma
    refine Summable.of_norm_bounded hf₁ fun n ↦ ?_
    have hp_abs : Summable fun p : ℕ × ℕ ↦ g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun p ↦ by split_ifs <;> linarith [show 0 ≤ g₁ p by positivity]) hg₁
    have hp_norm : ∀ p : ℕ × ℕ,
        ‖(cosAt c p.1 * cosAt d p.2 / 2) * (if p.1 + p.2 = n then (1 : ℝ) else 0)‖ ≤
          g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0) := fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      split_ifs <;> simp [g₁]
    have hsum_norm : Summable fun p : ℕ × ℕ ↦
        ‖(cosAt c p.1 * cosAt d p.2 / 2) * (if p.1 + p.2 = n then (1 : ℝ) else 0)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hp_norm hp_abs
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |∑' p : ℕ × ℕ, (cosAt c p.1 * cosAt d p.2 / 2) *
            (if p.1 + p.2 = n then (1 : ℝ) else 0)| * |Real.cos (n * z)|
          ≤ |∑' p : ℕ × ℕ, (cosAt c p.1 * cosAt d p.2 / 2) *
              (if p.1 + p.2 = n then (1 : ℝ) else 0)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ ∑' p : ℕ × ℕ, g₁ p * (if p.1 + p.2 = n then (1 : ℝ) else 0) := by
          rw [mul_one]
          exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hp_norm hp_abs)
      _ = ∑' p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}, g₁ p :=
          tsum_indicator_fiber g₁ (fun p ↦ p.1 + p.2) n hg₁
  have hsH : Summable fun n : ℕ ↦
      (∑' p : ℕ × ℕ, (cosAt c p.1 * cosAt d p.2 / 2) *
          (if natDist p.1 p.2 = n then (1 : ℝ) else 0)) * Real.cos (n * z) := by
    let g₁ : ℕ × ℕ → ℝ := fun p ↦ |cosAt c p.1| * |cosAt d p.2| / 2
    have hg₁ : Summable g₁ := cosMul_abs_pair_summable c d
    have hf₂ : Summable fun n : ℕ ↦ ∑' p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n}, g₁ p :=
      ((Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ natDist p.1 p.2)).summable_iff.mpr hg₁).sigma
    refine Summable.of_norm_bounded hf₂ fun n ↦ ?_
    have hp_abs : Summable fun p : ℕ × ℕ ↦
        g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun p ↦ by split_ifs <;> linarith [show 0 ≤ g₁ p by positivity]) hg₁
    have hp_norm : ∀ p : ℕ × ℕ,
        ‖(cosAt c p.1 * cosAt d p.2 / 2) * (if natDist p.1 p.2 = n then (1 : ℝ) else 0)‖ ≤
          g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0) := fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      split_ifs <;> simp [g₁]
    have hsum_norm : Summable fun p : ℕ × ℕ ↦
        ‖(cosAt c p.1 * cosAt d p.2 / 2) * (if natDist p.1 p.2 = n then (1 : ℝ) else 0)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hp_norm hp_abs
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |∑' p : ℕ × ℕ, (cosAt c p.1 * cosAt d p.2 / 2) *
            (if natDist p.1 p.2 = n then (1 : ℝ) else 0)| * |Real.cos (n * z)|
          ≤ |∑' p : ℕ × ℕ, (cosAt c p.1 * cosAt d p.2 / 2) *
              (if natDist p.1 p.2 = n then (1 : ℝ) else 0)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ ∑' p : ℕ × ℕ, g₁ p * (if natDist p.1 p.2 = n then (1 : ℝ) else 0) := by
          rw [mul_one]
          exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hp_norm hp_abs)
      _ = ∑' p : (fun p : ℕ × ℕ ↦ natDist p.1 p.2) ⁻¹' {n}, g₁ p :=
          tsum_indicator_fiber g₁ (fun p ↦ natDist p.1 p.2) n hg₁
  rw [hprod, hFG, hG.tsum_add hH, hfibG, hfibH, ← hsG.tsum_add hsH, cosEval_def]
  refine tsum_congr fun n ↦ ?_
  have hs_n1 : Summable fun p : ℕ × ℕ ↦
      (cosAt c p.1 * cosAt d p.2 / 2) * (if p.1 + p.2 = n then (1 : ℝ) else 0) :=
    Summable.of_norm_bounded (cosPair_summable c d) fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      split_ifs <;> linarith [show 0 ≤ |cosAt c p.1| * |cosAt d p.2| by positivity]
  have hs_n2 : Summable fun p : ℕ × ℕ ↦
      (cosAt c p.1 * cosAt d p.2 / 2) * (if natDist p.1 p.2 = n then (1 : ℝ) else 0) :=
    Summable.of_norm_bounded (cosPair_summable c d) fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      split_ifs <;> linarith [show 0 ≤ |cosAt c p.1| * |cosAt d p.2| by positivity]
  rw [cosConv_apply, cosMulFn, ← add_mul, ← hs_n1.tsum_add hs_n2]
  congr 1
  refine tsum_congr fun p ↦ ?_
  simp only [cosTerm]; ring

lemma norm_smul_pos {r : ℝ} (hr : 0 ≤ r) (c : CosSeq) : ‖r • c‖ = r * ‖c‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

lemma norm_neg_smul_pos {r : ℝ} (hr : 0 ≤ r) (c : CosSeq) : ‖-r • c‖ = r * ‖c‖ := by
  rw [neg_smul, norm_neg, norm_smul_pos hr]

lemma norm_smul_le_of_nonneg {r a : ℝ} {c : CosSeq} (hr : 0 ≤ r) (hc : ‖c‖ ≤ a) :
    ‖r • c‖ ≤ r * a := by
  rw [norm_smul_pos hr]
  exact mul_le_mul_of_nonneg_left hc hr

lemma norm_neg_smul_le_of_nonneg {r a : ℝ} {c : CosSeq} (hr : 0 ≤ r) (hc : ‖c‖ ≤ a) :
    ‖-r • c‖ ≤ r * a := by
  rw [norm_neg_smul_pos hr]
  exact mul_le_mul_of_nonneg_left hc hr

lemma norm_add3_le (a b c : CosSeq) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

lemma norm_add4_le (a b c d : CosSeq) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add3_le _ _ _) le_rfl)

lemma norm_add5_le (a b c d e : CosSeq) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add4_le _ _ _ _) le_rfl)

lemma cosConv_sub_norm_le {a₁ a₂ b₁ b₂ : CosSeq} {da db ma mb : ℝ}
    (hda : ‖a₁ - a₂‖ ≤ da) (hdb : ‖b₁ - b₂‖ ≤ db) (hma : ‖a₂‖ ≤ ma) (hmb : ‖b₁‖ ≤ mb) :
    ‖a₁ ⋆ b₁ - a₂ ⋆ b₂‖ ≤ da * mb + ma * db := by
  have heq : a₁ ⋆ b₁ - a₂ ⋆ b₂ = (a₁ - a₂) ⋆ b₁ + a₂ ⋆ (b₁ - b₂) := by
    rw [cosConv_sub_left, cosConv_sub_right]; abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (cosConv_norm_le _ _).trans
      (mul_le_mul hda hmb (norm_nonneg _) (le_trans (norm_nonneg _) hda))
  · exact (cosConv_norm_le _ _).trans
      (mul_le_mul hma hdb (norm_nonneg _) (le_trans (norm_nonneg _) hma))

/-- Projection onto cosine modes `n ≥ 1` (zeroing mode `0`). -/
def highPart (c : CosSeq) : CosSeq :=
  mkCosSeq (fun n ↦ if n = 0 then 0 else cosAt c n)
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun n ↦ by split_ifs <;> simp) (cosSeq_summable_abs c))

lemma highPart_apply (c : CosSeq) (n : ℕ) :
    cosAt (highPart c) n = if n = 0 then 0 else cosAt c n := by rfl

lemma highPart_norm_le (c : CosSeq) : ‖highPart c‖ ≤ ‖c‖ := by
  rw [cosSeq_norm_eq, cosSeq_norm_eq]
  refine (cosSeq_summable_abs (highPart c)).tsum_le_tsum (fun n ↦ ?_) (cosSeq_summable_abs c)
  rw [highPart_apply]; split_ifs <;> simp

lemma highPart_sub (c d : CosSeq) : highPart c - highPart d = highPart (c - d) := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_sub, highPart_apply]
  split_ifs <;> ring

lemma highPart_zero : highPart (0 : CosSeq) = 0 :=
  cosSeq_ext fun n ↦ by simp [highPart_apply]

lemma highPart_smul (r : ℝ) (c : CosSeq) : highPart (r • c) = r • highPart c := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [highPart_apply, cosAt_smul]
  split_ifs <;> ring

lemma highPart_idem (c : CosSeq) : highPart (highPart c) = highPart c := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [highPart_apply]
  split_ifs <;> rfl

/-- Inverse-Laplacian spectral multiplier `(4 / n²)` on cosine modes `n ≥ 1`. -/
def op4 (c : CosSeq) : CosSeq :=
  mkCosSeq (fun n ↦ if n = 0 then 0 else (4 / (n : ℝ) ^ 2) * cosAt c n)
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ by
      split_ifs with hn
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h4 : (4 / (n : ℝ) ^ 2) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
      ((cosSeq_summable_abs c).mul_left 4))

lemma op4_apply (c : CosSeq) (n : ℕ) :
    cosAt (op4 c) n = if n = 0 then 0 else (4 / (n : ℝ) ^ 2) * cosAt c n := by rfl

lemma op4_sub (c d : CosSeq) : op4 c - op4 d = op4 (c - d) := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_sub, op4_apply]
  split_ifs <;> ring

lemma op4_add (c d : CosSeq) : op4 c + op4 d = op4 (c + d) := by
  refine cosSeq_ext fun n ↦ ?_
  simp only [cosAt_add, op4_apply]
  split_ifs <;> ring

lemma op4_norm_le (c : CosSeq) : ‖op4 c‖ ≤ 4 * ‖c‖ := by
  rw [cosSeq_norm_eq, cosSeq_norm_eq, ← (cosSeq_summable_abs c).tsum_mul_left 4]
  refine (cosSeq_summable_abs (op4 c)).tsum_le_tsum (fun n ↦ ?_)
    ((cosSeq_summable_abs c).mul_left 4)
  rw [op4_apply]
  split_ifs with hn
  · simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h4 : 4 / (n : ℝ) ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)

lemma cosEval_zero_sub_pi_of_supp {c : CosSeq} {N : ℕ} (hc : ∀ n, N ≤ n → cosAt c n = 0) :
    cosEval c 0 - cosEval c π = ∑ n ∈ Finset.range N, (cosAt c n - cosAt c n * (-1 : ℝ) ^ n) := by
  have h0 : cosEval c 0 = ∑ n ∈ Finset.range N, cosAt c n := by
    rw [cosEval_zero, tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; exact hc n hn]
  have hpi : cosEval c π = ∑ n ∈ Finset.range N, cosAt c n * (-1 : ℝ) ^ n := by
    rw [cosEval_def, tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; simp [hc n hn]]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Real.cos_nat_mul_pi]
  rw [h0, hpi, ← Finset.sum_sub_distrib]

lemma cosEval_hasDerivAt {c : CosSeq} (hc : Summable (fun n : ℕ ↦ (n : ℝ) * |cosAt c n|))
    (θ : ℝ) :
    HasDerivAt (cosEval c) (∑' n : ℕ, -(n : ℝ) * cosAt c n * Real.sin (n * θ)) θ := by
  have hg : ∀ (n : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ cosAt c n * Real.cos (n * z))
        (-(n : ℝ) * cosAt c n * Real.sin (n * y)) y := by
    intro n y
    have h1 : HasDerivAt (fun z : ℝ ↦ (n : ℝ) * z) (n : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (n : ℝ)
    have h2 : HasDerivAt (fun z ↦ cosAt c n * Real.cos (n * z))
        (cosAt c n * (-Real.sin (n * y) * (n : ℝ))) y :=
      ((Real.hasDerivAt_cos (n * y)).comp y h1).const_mul (cosAt c n)
    convert h2 using 1
    ring
  refine hasDerivAt_tsum hc hg (fun n y ↦ ?_) (cosEval_summable c 0) θ
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  calc (n : ℝ) * |cosAt c n| * |Real.sin (n * y)|
      ≤ (n : ℝ) * |cosAt c n| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = (n : ℝ) * |cosAt c n| := mul_one _

lemma cosEval_contDiff_two {c : CosSeq}
    (hc : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * |cosAt c n|)) :
    ContDiff ℝ 2 (cosEval c) ∧
      (∀ θ : ℝ, deriv (cosEval c) θ = ∑' n : ℕ, -(n : ℝ) * cosAt c n * Real.sin (n * θ)) ∧
      (∀ θ : ℝ, deriv (deriv (cosEval c)) θ =
        -(∑' n : ℕ, (n : ℝ) ^ 2 * cosAt c n * Real.cos (n * θ))) := by
  have hc1 : Summable (fun n : ℕ ↦ (n : ℝ) * |cosAt c n|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hc
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  have hd1 : ∀ θ : ℝ,
      HasDerivAt (cosEval c) (∑' n : ℕ, -(n : ℝ) * cosAt c n * Real.sin (n * θ)) θ :=
    fun θ ↦ cosEval_hasDerivAt hc1 θ
  have hd1_eq : deriv (cosEval c) = fun θ ↦ ∑' n : ℕ, -(n : ℝ) * cosAt c n * Real.sin (n * θ) :=
    funext fun θ ↦ (hd1 θ).deriv
  have hderiv_sin : ∀ (n : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ -(n : ℝ) * cosAt c n * Real.sin (n * z))
        (-((n : ℝ) ^ 2 * cosAt c n * Real.cos (n * y))) y := by
    intro n y
    have h1 : HasDerivAt (fun z : ℝ ↦ (n : ℝ) * z) (n : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (n : ℝ)
    have h2 : HasDerivAt (fun z ↦ -(n : ℝ) * cosAt c n * Real.sin (n * z))
        ((-(n : ℝ) * cosAt c n) * (Real.cos (n * y) * (n : ℝ))) y :=
      ((Real.hasDerivAt_sin (n * y)).comp y h1).const_mul (-(n : ℝ) * cosAt c n)
    convert h2 using 1
    ring
  have h0_sum : Summable (fun n : ℕ ↦ -(n : ℝ) * cosAt c n * Real.sin ((n : ℝ) * (0 : ℝ))) := by
    simp [Real.sin_zero, summable_zero]
  have hd2 : ∀ θ : ℝ,
      HasDerivAt (deriv (cosEval c))
        (-(∑' n : ℕ, (n : ℝ) ^ 2 * cosAt c n * Real.cos (n * θ))) θ := by
    intro θ
    rw [hd1_eq, ← tsum_neg]
    refine hasDerivAt_tsum hc hderiv_sin (fun n y ↦ ?_) h0_sum θ
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (n : ℝ) ^ 2 * |cosAt c n| * |Real.cos (n * y)|
        ≤ (n : ℝ) ^ 2 * |cosAt c n| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = (n : ℝ) ^ 2 * |cosAt c n| := mul_one _
  have hdd_eq : deriv (deriv (cosEval c)) =
      fun θ ↦ -(∑' n : ℕ, (n : ℝ) ^ 2 * cosAt c n * Real.cos (n * θ)) :=
    funext fun θ ↦ (hd2 θ).deriv
  have hcont_dd : Continuous (deriv (deriv (cosEval c))) := by
    rw [hdd_eq]
    refine (continuous_tsum (fun n ↦ by fun_prop) hc fun n y ↦ ?_).neg
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (n : ℝ) ^ 2 * |cosAt c n| * |Real.cos (n * y)|
        ≤ (n : ℝ) ^ 2 * |cosAt c n| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = (n : ℝ) ^ 2 * |cosAt c n| := mul_one _
  have hc2 : ContDiff ℝ 2 (cosEval c) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun θ ↦ (hd1 θ).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [contDiff_one_iff_deriv]
    exact ⟨fun θ ↦ (hd2 θ).differentiableAt, hcont_dd⟩
  exact ⟨hc2, fun θ ↦ congrFun hd1_eq θ, fun θ ↦ congrFun hdd_eq θ⟩

end Papers.arxiv_2302_02582
