module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Order

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Sym.Card

/-!
# Multi-indices, Factorial Bounds, and Chain Combinatorics

Discrete and real-analytic foundations for factorial-weighted Hida spaces and Wick-analytic
nonlinear evolution equations: multi-indices `ℕ →₀ ℕ` (`miUnit`, `miLen`, `miFact`), the
1-based exponential weight `twoN` and summability of `(twoN α : ℝ) ^ (-p)` (`1 < p`),
superadditivity and monotonicity for `Real.Gamma` and factorials (`gamma_add_one_mul_le`,
`gamma_add_one_mono`, `one_le_gamma_add_one`, `gamma_nat_pow_add_one`), strict multi-index
decompositions (`orderedDecomp`, `nestedChains`, Lemma 2.2), and Wick multinomial expansion.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_07348

open Finset

/-! ### 1. Multi-indices -/

/-- The unit multi-index with `1` at coordinate `k` and `0` elsewhere. -/
noncomputable def miUnit (k : ℕ) : ℕ →₀ ℕ := Finsupp.single k 1

theorem miUnit_def : miUnit = fun k ↦ Finsupp.single k 1 := (rfl)
@[simp] theorem miUnit_apply (k n : ℕ) : miUnit k n = if k = n then 1 else 0 :=
  Finsupp.single_apply
theorem miUnit_ne_zero (k : ℕ) : miUnit k ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero

/-- The total length `|α| = ∑ k, α k` of a multi-index `α : ℕ →₀ ℕ`. -/
noncomputable def miLen (α : ℕ →₀ ℕ) : ℕ := α.sum fun _ c ↦ c

theorem miLen_def : miLen = fun α : ℕ →₀ ℕ ↦ α.sum fun _ c ↦ c := (rfl)
theorem miLen_apply (α : ℕ →₀ ℕ) : miLen α = α.sum fun _ c ↦ c := (rfl)
@[simp] theorem miLen_zero : miLen 0 = 0 := by simp [miLen_apply]
@[simp] theorem miLen_single (k n : ℕ) : miLen (Finsupp.single k n) = n := by simp [miLen_apply]
@[simp] theorem miLen_miUnit (k : ℕ) : miLen (miUnit k) = 1 := by rw [miUnit_def, miLen_single]
@[simp] theorem miLen_add (α β : ℕ →₀ ℕ) : miLen (α + β) = miLen α + miLen β := by
  simp [miLen_apply, Finsupp.sum_add_index']
theorem miLen_sum {ι : Type*} (s : Finset ι) (δ : ι → ℕ →₀ ℕ) :
    miLen (∑ i ∈ s, δ i) = ∑ i ∈ s, miLen (δ i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]
@[simp] theorem miLen_eq_zero_iff {α : ℕ →₀ ℕ} : miLen α = 0 ↔ α = 0 := by
  rw [miLen_apply, Finsupp.sum, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ Finsupp.ext fun k ↦ if hk : k ∈ α.support then h k hk else
    Finsupp.notMem_support_iff.mp hk, by rintro rfl; simp⟩
@[simp] theorem miLen_pos_iff {α : ℕ →₀ ℕ} : 0 < miLen α ↔ α ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, miLen_eq_zero_iff]
theorem miLen_eq_one_iff {α : ℕ →₀ ℕ} : miLen α = 1 ↔ ∃ k, α = miUnit k := by
  simpa [miLen_apply, miUnit_def] using Finsupp.sum_eq_one_iff α
theorem miLen_mono {α β : ℕ →₀ ℕ} (h : α ≤ β) : miLen α ≤ miLen β := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h; simp
theorem miLen_strictMono {α β : ℕ →₀ ℕ} (h : α < β) : miLen α < miLen β := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h.le
  rw [miLen_add]; exact Nat.lt_add_of_pos_right (miLen_pos_iff.mpr fun h0 ↦ h.ne (by simp [h0]))
theorem miLen_sub {α β : ℕ →₀ ℕ} (h : β ≤ α) : miLen (α - β) = miLen α - miLen β := by
  have h1 := congrArg miLen (tsub_add_cancel_of_le h); rw [miLen_add] at h1; omega
theorem miLen_sub_add_cancel {α β : ℕ →₀ ℕ} (h : β ≤ α) :
    miLen (α - β) + miLen β = miLen α := by rw [← miLen_add, tsub_add_cancel_of_le h]
theorem apply_le_miLen (α : ℕ →₀ ℕ) (k : ℕ) : α k ≤ miLen α := by
  simpa [miLen_apply] using Finsupp.single_eval_le_sum α (g := id) rfl (fun _ ↦ Nat.zero_le _) k
theorem card_support_le_miLen (α : ℕ →₀ ℕ) : α.support.card ≤ miLen α := by
  rw [miLen_apply, Finsupp.sum, card_eq_sum_ones]
  exact sum_le_sum fun k hk ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)

/-- The multi-index factorial `α! = ∏ k, (α k)!`. -/
noncomputable def miFact (α : ℕ →₀ ℕ) : ℕ := α.prod fun _ c ↦ c.factorial

theorem miFact_def : miFact = fun α : ℕ →₀ ℕ ↦ α.prod fun _ c ↦ c.factorial := (rfl)
theorem miFact_apply (α : ℕ →₀ ℕ) : miFact α = α.prod fun _ c ↦ c.factorial := (rfl)
theorem miFact_eq_prod_subset {α : ℕ →₀ ℕ} {s : Finset ℕ} (hs : α.support ⊆ s) :
    miFact α = ∏ k ∈ s, (α k).factorial :=
  Finsupp.prod_of_support_subset α hs _ fun _ _ ↦ Nat.factorial_zero
@[simp] theorem miFact_zero : miFact 0 = 1 := by simp [miFact_apply]
@[simp] theorem miFact_single (k n : ℕ) : miFact (Finsupp.single k n) = n.factorial :=
  Finsupp.prod_single_index Nat.factorial_zero
@[simp] theorem miFact_miUnit (k : ℕ) : miFact (miUnit k) = 1 := by simp [miUnit_def]
theorem miFact_pos (α : ℕ →₀ ℕ) : 0 < miFact α := by
  rw [miFact_apply, Finsupp.prod]; exact prod_pos fun _ _ ↦ Nat.factorial_pos _
theorem miFact_ne_zero (α : ℕ →₀ ℕ) : miFact α ≠ 0 := (miFact_pos α).ne'
theorem one_le_miFact (α : ℕ →₀ ℕ) : 1 ≤ miFact α := miFact_pos α
theorem miFact_mul_miFact_le_add (α β : ℕ →₀ ℕ) : miFact α * miFact β ≤ miFact (α + β) := by
  let s := α.support ∪ β.support
  rw [miFact_eq_prod_subset (s := s) subset_union_left,
    miFact_eq_prod_subset (s := s) subset_union_right,
    miFact_eq_prod_subset (s := s) Finsupp.support_add, ← prod_mul_distrib]
  exact prod_le_prod fun _ _ ↦
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
theorem miFact_prod_le_sum {ι : Type*} (s : Finset ι) (δ : ι → ℕ →₀ ℕ) :
    (∏ i ∈ s, miFact (δ i)) ≤ miFact (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (Nat.mul_le_mul_left _ ih).trans (miFact_mul_miFact_le_add _ _)
theorem miFact_sub_mul_miFact_le {α β : ℕ →₀ ℕ} (h : β ≤ α) :
    miFact (α - β) * miFact β ≤ miFact α := by
  simpa [tsub_add_cancel_of_le h] using miFact_mul_miFact_le_add (α - β) β
theorem miFact_mono {α β : ℕ →₀ ℕ} (h : α ≤ β) : miFact α ≤ miFact β := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h
  exact (Nat.le_mul_of_pos_right _ (miFact_pos γ)).trans (miFact_mul_miFact_le_add α γ)
theorem miFact_le_miLen_factorial (α : ℕ →₀ ℕ) : miFact α ≤ (miLen α).factorial := by
  rw [miFact_apply, Finsupp.prod, miLen_apply, Finsupp.sum]
  induction α.support using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, sum_insert hk]; exact (Nat.mul_le_mul_left _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))
theorem miFact_add_le (α β : ℕ →₀ ℕ) :
    miFact (α + β) ≤ miFact α * miFact β * 2 ^ (miLen α + miLen β) := by
  let s := α.support ∪ β.support
  rw [miFact_eq_prod_subset (s := s) Finsupp.support_add,
    miFact_eq_prod_subset (s := s) subset_union_left,
    miFact_eq_prod_subset (s := s) subset_union_right, ← miLen_add, miLen_apply,
    Finsupp.sum_of_support_subset (α + β) Finsupp.support_add _ (fun _ _ ↦ rfl),
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod fun k _ ↦ ?_
  rw [Finsupp.add_apply, ← Nat.add_choose_mul_factorial_mul_factorial (α k) (β k), mul_assoc,
    mul_comm ((α k + β k).choose (β k))]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

/-! ### 2. The 1-based weight `(2ℕ)^α` and summability -/

/-- The 1-based exponential multi-index weight `(2ℕ)^α = ∏ k, (2 * (k + 1)) ^ (α k)`. -/
noncomputable def twoN (α : ℕ →₀ ℕ) : ℕ := α.prod fun k c ↦ (2 * (k + 1)) ^ c

theorem twoN_def : twoN = fun α : ℕ →₀ ℕ ↦ α.prod fun k c ↦ (2 * (k + 1)) ^ c := (rfl)
theorem twoN_apply (α : ℕ →₀ ℕ) : twoN α = α.prod fun k c ↦ (2 * (k + 1)) ^ c := (rfl)
theorem twoN_eq_prod_subset {α : ℕ →₀ ℕ} {s : Finset ℕ} (hs : α.support ⊆ s) :
    twoN α = ∏ k ∈ s, (2 * (k + 1)) ^ (α k) :=
  Finsupp.prod_of_support_subset α hs _ fun _ _ ↦ pow_zero _
@[simp] theorem twoN_zero : twoN 0 = 1 := by simp [twoN_apply]
@[simp] theorem twoN_single (k c : ℕ) : twoN (Finsupp.single k c) = (2 * (k + 1)) ^ c :=
  Finsupp.prod_single_index (pow_zero _)
@[simp] theorem twoN_miUnit (k : ℕ) : twoN (miUnit k) = 2 * (k + 1) := by simp [miUnit_def]
@[simp] theorem twoN_add (α β : ℕ →₀ ℕ) : twoN (α + β) = twoN α * twoN β :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
theorem twoN_sum {ι : Type*} (s : Finset ι) (δ : ι → ℕ →₀ ℕ) :
    twoN (∑ i ∈ s, δ i) = ∏ i ∈ s, twoN (δ i) := by
  classical
  induction s using Finset.induction_on <;> simp [twoN_add, *]
theorem twoN_nsmul (n : ℕ) (α : ℕ →₀ ℕ) : twoN (n • α) = twoN α ^ n := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, twoN_add, ih, pow_succ]
theorem twoN_pos (α : ℕ →₀ ℕ) : 0 < twoN α := by
  rw [twoN_apply, Finsupp.prod]; exact prod_pos fun _ _ ↦ pow_pos (by omega) _
theorem one_le_twoN (α : ℕ →₀ ℕ) : 1 ≤ twoN α := twoN_pos α
theorem twoN_ne_zero (α : ℕ →₀ ℕ) : twoN α ≠ 0 := (twoN_pos α).ne'
theorem twoN_mono {α β : ℕ →₀ ℕ} (h : α ≤ β) : twoN α ≤ twoN β := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h; rw [twoN_add]
  exact Nat.le_mul_of_pos_right _ (twoN_pos γ)
theorem two_pow_miLen_le_twoN (α : ℕ →₀ ℕ) : 2 ^ miLen α ≤ twoN α := by
  rw [miLen_apply, Finsupp.sum, ← prod_pow_eq_pow_sum, twoN_apply, Finsupp.prod]
  exact prod_le_prod fun k _ ↦ Nat.pow_le_pow_left (by omega) (α k)
theorem miFact_add_le_twoN (α β : ℕ →₀ ℕ) :
    miFact (α + β) ≤ miFact α * miFact β * twoN (α + β) := by
  refine (miFact_add_le α β).trans ?_; rw [← miLen_add]
  exact Nat.mul_le_mul_left _ (two_pow_miLen_le_twoN (α + β))
theorem twoN_rpow_pos (α : ℕ →₀ ℕ) (q : ℝ) : 0 < (twoN α : ℝ) ^ q :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (twoN_pos α)) q
theorem one_le_twoN_rpow {α : ℕ →₀ ℕ} {q : ℝ} (hq : 0 ≤ q) : 1 ≤ (twoN α : ℝ) ^ q :=
  Real.one_le_rpow (mod_cast one_le_twoN α) hq
theorem twoN_rpow_le_one {α : ℕ →₀ ℕ} {q : ℝ} (hq : q ≤ 0) : (twoN α : ℝ) ^ q ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (mod_cast one_le_twoN α) hq
theorem twoN_rpow_add (α β : ℕ →₀ ℕ) (q : ℝ) :
    (twoN (α + β) : ℝ) ^ q = (twoN α : ℝ) ^ q * (twoN β : ℝ) ^ q := by
  rw [twoN_add, Nat.cast_mul]; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem twoN_rpow_sum {ι : Type*} (s : Finset ι) (δ : ι → ℕ →₀ ℕ) (q : ℝ) :
    (twoN (∑ i ∈ s, δ i) : ℝ) ^ q = ∏ i ∈ s, (twoN (δ i) : ℝ) ^ q := by
  rw [twoN_sum, Nat.cast_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ Nat.cast_nonneg _]
theorem twoN_rpow_add_exp (α : ℕ →₀ ℕ) (p q : ℝ) :
    (twoN α : ℝ) ^ (p + q) = (twoN α : ℝ) ^ p * (twoN α : ℝ) ^ q :=
  Real.rpow_add (Nat.cast_pos.mpr (twoN_pos α)) p q
theorem twoN_rpow_mono {α : ℕ →₀ ℕ} {p q : ℝ} (hpq : p ≤ q) :
    (twoN α : ℝ) ^ p ≤ (twoN α : ℝ) ^ q :=
  Real.rpow_le_rpow_of_exponent_le (mod_cast one_le_twoN α) hpq
theorem twoN_rpow_mono_idx {α β : ℕ →₀ ℕ} (h : α ≤ β) {q : ℝ} (hq : 0 ≤ q) :
    (twoN α : ℝ) ^ q ≤ (twoN β : ℝ) ^ q :=
  Real.rpow_le_rpow (Nat.cast_nonneg _) (mod_cast twoN_mono h) hq
theorem twoN_rpow_antitone_idx {α β : ℕ →₀ ℕ} (h : α ≤ β) {q : ℝ} (hq : q ≤ 0) :
    (twoN β : ℝ) ^ q ≤ (twoN α : ℝ) ^ q := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h; rw [twoN_rpow_add]
  exact mul_le_of_le_one_right (twoN_rpow_pos α q).le (twoN_rpow_le_one hq)
private lemma inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < (1 - x)⁻¹ := inv_pos.mpr (by linarith)
  rw [← Real.exp_log hpos]
  refine Real.exp_le_exp.mpr ((Real.log_le_sub_one_of_pos hpos).trans ?_)
  rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [(by linarith : 1 - x ≠ 0)]; ring,
    div_le_iff₀ (by linarith : 0 < 1 - x)]; nlinarith
theorem summable_twoN_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun α : ℕ →₀ ℕ ↦ (twoN α : ℝ) ^ (-p)) := by
  have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ p)⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine summable_of_sum_le (fun α ↦ (twoN_rpow_pos α (-p)).le)
    (c := Real.exp (2 * ∑' k : ℕ, ((k + 1 : ℝ) ^ p)⁻¹)) fun s ↦ ?_
  let N := (s.biUnion Finsupp.support).sup id + 1; let M := s.sup miLen + 1
  have hN : ∀ α ∈ s, α.support ⊆ range N := fun α hα k hk ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) (mem_biUnion.mpr ⟨α, hα, hk⟩)))
  have hM (α) (hα : α ∈ s) (k) : α k < M :=
    Nat.lt_succ_of_le ((apply_le_miLen α k).trans (le_sup hα))
  let ιMap : s → Fin N → Fin M := fun α k ↦ ⟨α.1 k.1, hM α.1 α.2 k.1⟩
  have hInj : Function.Injective ιMap := fun ⟨α, hα⟩ ⟨β, hβ⟩ hab ↦ Subtype.ext <| by
    ext k; by_cases hk : k < N
    · exact congrArg Fin.val (congrFun hab ⟨k, hk⟩)
    · rw [Finsupp.notMem_support_iff.mp fun h ↦ hk (mem_range.mp (hN α hα h)),
        Finsupp.notMem_support_iff.mp fun h ↦ hk (mem_range.mp (hN β hβ h))]
  let g : Fin N → Fin M → ℝ := fun k m ↦ ((2 * ((k.1 : ℝ) + 1)) ^ (-p)) ^ m.1
  have hsub : ∑ α ∈ s, (twoN α : ℝ) ^ (-p) ≤ ∏ k : Fin N, ∑ m : Fin M, g k m := by
    rw [Fintype.prod_sum g, ← sum_attach s]
    have heq : ∑ α ∈ s.attach, (twoN α.1 : ℝ) ^ (-p) =
        ∑ α ∈ s.attach, ∏ k : Fin N, g k (ιMap α k) := sum_congr rfl fun α _ ↦ by
      rw [twoN_eq_prod_subset (hN α.1 α.2), ← Fin.prod_univ_eq_prod_range]
      push_cast; rw [← Real.finsetProd_rpow _ _ fun _ _ ↦ by positivity]
      exact prod_congr rfl fun k _ ↦ by
        simp only [g, ιMap, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * ((k.1 : ℝ) + 1)), mul_comm _ (-p)]
    rw [heq, ← sum_image (f := fun f : Fin N → Fin M ↦ ∏ k : Fin N, g k (f k))
      fun _ _ _ _ h ↦ hInj h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
  have hprod : ∏ k : Fin N, ∑ m : Fin M, g k m ≤
      ∏ k : Fin N, Real.exp (2 * ((2 * ((k.1 : ℝ) + 1)) ^ (-p))) := by
    refine prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun k _ ↦ ?_
    set x : ℝ := (2 * ((k.1 : ℝ) + 1)) ^ (-p)
    have hx_le : x ≤ 1 / 2 := (Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by linarith [(Nat.cast_nonneg k.1 : 0 ≤ (k.1 : ℝ))]) (by linarith)).trans <|
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : -p < -1)).le.trans_eq (by norm_num)
    have hgeom : ∑ m : Fin M, x ^ m.1 ≤ (1 - x)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ x ^ m), geom_sum_eq (by linarith),
        ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith : 0 < 1 - x).le)
        (by linarith [pow_nonneg (by positivity : 0 ≤ x) M])
    exact hgeom.trans (inv_one_sub_le_exp_two_mul (by positivity) hx_le)
  refine hsub.trans (hprod.trans ?_); rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ (2 * ((k : ℝ) + 1)) ^ (-p))]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun k _ ↦ ?_).trans
    (hsum.sum_le_tsum (range N) fun k _ ↦ by positivity)) (by norm_num)
  rw [← Real.rpow_neg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [(Nat.cast_nonneg k : 0 ≤ (k : ℝ))]) (by linarith)
theorem summable_two_pow_mul_twoN_rpow_neg {p : ℝ} (hp : 2 < p) :
    Summable (fun α : ℕ →₀ ℕ ↦ (2 ^ miLen α : ℝ) * (twoN α : ℝ) ^ (-p)) := by
  refine (summable_twoN_rpow_neg (by linarith : 1 < p - 1)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun α ↦ ?_
  have h : (twoN α : ℝ) ^ (-(p - 1)) = (twoN α : ℝ) * (twoN α : ℝ) ^ (-p) := by
    rw [show -(p - 1) = 1 + -p by ring, twoN_rpow_add_exp, Real.rpow_one]
  exact h ▸ mul_le_mul_of_nonneg_right (mod_cast two_pow_miLen_le_twoN α)
    (twoN_rpow_pos α (-p)).le
theorem one_le_tsum_twoN_rpow_neg {p : ℝ} (hp : 1 < p) :
    1 ≤ ∑' α : ℕ →₀ ℕ, (twoN α : ℝ) ^ (-p) := by
  simpa using (summable_twoN_rpow_neg hp).le_tsum 0 fun α _ ↦ (twoN_rpow_pos α (-p)).le
theorem tsum_twoN_rpow_neg_pos {p : ℝ} (hp : 1 < p) :
    0 < ∑' α : ℕ →₀ ℕ, (twoN α : ℝ) ^ (-p) := zero_lt_one.trans_le (one_le_tsum_twoN_rpow_neg hp)

/-! ### 3. Gamma and factorial bounds -/

theorem gamma_add_one_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.Gamma (x + 1) * Real.Gamma (y + 1) ≤ Real.Gamma (x + y + 1) := by
  rcases hx.eq_or_lt with rfl | hxpos; · simp
  rcases hy.eq_or_lt with rfl | hypos; · simp
  have hsum : 0 < x + y := add_pos hxpos hypos; let t : ℝ := x / (x + y)
  have ht0 : 0 ≤ t := div_nonneg hxpos.le hsum.le
  have ht1 : 0 ≤ 1 - t := by rw [one_sub_div hsum.ne', add_sub_cancel_left]; positivity
  have hc1 := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr (by linarith : 0 < x + y + 1)) ht1 ht0 (by ring)
  have hc2 := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr (by linarith : 0 < x + y + 1)) ht0 ht1 (by ring)
  simp only [Function.comp_apply, Real.Gamma_one, Real.log_one, smul_eq_mul, mul_zero,
    zero_add] at hc1 hc2
  rw [show (1 - t) * 1 + t * (x + y + 1) = x + 1 by dsimp [t]; field_simp [hsum.ne']; ring] at hc1
  rw [show t * 1 + (1 - t) * (x + y + 1) = y + 1 by dsimp [t]; field_simp [hsum.ne']; ring] at hc2
  rw [← Real.log_le_log_iff (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)),
    Real.log_mul (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne']; linarith
theorem gamma_add_one_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.Gamma (x + 1) ≤ Real.Gamma (y + 1) := Real.Gamma_strictMonoOn_Ici.monotoneOn
  (by simp only [Set.mem_Ici]; linarith) (by simp only [Set.mem_Ici]; linarith) (by linarith)
theorem one_le_gamma_add_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.Gamma (x + 1) := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two] using gamma_add_one_mono le_rfl hx
theorem gamma_rpow_cube_mul_le {r : ℝ} (hr : 2 ≤ r) (a b : ℕ) :
    Real.Gamma (r ^ (a ^ 3) + 1) * Real.Gamma (r ^ (b ^ 3) + 1) ≤
      Real.Gamma (r ^ ((a + b) ^ 3) + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha; · simp [show (1 : ℝ) + 1 = 2 by norm_num]
  rcases Nat.eq_zero_or_pos b with rfl | hb; · simp [show (1 : ℝ) + 1 = 2 by norm_num]
  have ha2 : 2 ≤ r ^ (a ^ 3) :=
    hr.trans (by simpa using pow_le_pow_right₀ (by linarith) (Nat.pow_pos ha))
  have hb2 : 2 ≤ r ^ (b ^ 3) :=
    hr.trans (by simpa using pow_le_pow_right₀ (by linarith) (Nat.pow_pos hb))
  refine (gamma_add_one_mul_le (by positivity) (by positivity)).trans
    (gamma_add_one_mono (by linarith) ?_)
  have hexp : a ^ 3 + b ^ 3 ≤ (a + b) ^ 3 := by
    have : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by ring
    omega
  exact (by nlinarith : r ^ (a ^ 3) + r ^ (b ^ 3) ≤ r ^ (a ^ 3) * r ^ (b ^ 3)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hexp)
theorem gamma_rpow_cube_mono {r s : ℝ} (hr : 2 ≤ r) (hrs : r ≤ s) (a : ℕ) :
    Real.Gamma (r ^ (a ^ 3) + 1) ≤ Real.Gamma (s ^ (a ^ 3) + 1) :=
  gamma_add_one_mono (one_le_pow₀ (by linarith)) (pow_le_pow_left₀ (by linarith) hrs _)
theorem gamma_nat_pow_add_one (r₀ n : ℕ) :
    Real.Gamma ((r₀ : ℝ) ^ n + 1) = ((r₀ ^ n).factorial : ℝ) := by
  simpa [Nat.cast_pow] using Real.Gamma_nat_eq_factorial (r₀ ^ n)
theorem gamma_rpow_cube_div_le {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 * r ≤ r₀) {n : ℕ} (hn : 2 ≤ n) :
    Real.Gamma (r ^ (n ^ 3) + 1) * r₀ ≤ Real.Gamma (r₀ ^ (n ^ 3) + 1) := by
  have hr₀2 : 2 ≤ r₀ := by linarith
  have hn3 : 8 ≤ n ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hn 3)
  have hdiv : r ^ (n ^ 3) ≤ r₀ ^ (n ^ 3) / 2 := (pow_le_pow_left₀ (by linarith)
    (by linarith : r ≤ r₀ / 2) _).trans <| by
    rw [div_pow]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mod_cast Nat.le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn3))
  have hy : r₀ ≤ r₀ ^ (n ^ 3) - r ^ (n ^ 3) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hr₀2 7
    have := pow_le_pow_right₀ (by linarith : 1 ≤ r₀) hn3; nlinarith
  have hGr₀ : r₀ ≤ Real.Gamma (r₀ + 1) := by
    rw [Real.Gamma_add_one (by linarith)]
    have : 1 ≤ Real.Gamma r₀ :=
      Real.Gamma_two ▸ Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num) hr₀2 hr₀2
    nlinarith
  have hadd := gamma_add_one_mul_le (x := r ^ (n ^ 3))
    (y := r₀ ^ (n ^ 3) - r ^ (n ^ 3)) (by positivity) (by linarith)
  rw [show r ^ (n ^ 3) + (r₀ ^ (n ^ 3) - r ^ (n ^ 3)) = r₀ ^ (n ^ 3) by ring] at hadd
  exact (mul_le_mul_of_nonneg_left (hGr₀.trans (gamma_add_one_mono (by linarith) hy))
    (Real.Gamma_pos_of_pos (by positivity)).le).trans hadd
theorem nat_factorial_pow_mul_le {r₀ p q : ℕ} (hr : 2 ≤ r₀) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (r₀ ^ p).factorial * (r₀ ^ q).factorial ≤ (r₀ ^ (p + q)).factorial := by
  have hp2 : 2 ≤ r₀ ^ p := le_trans hr (Nat.le_self_pow (by omega) r₀)
  have hq2 : 2 ≤ r₀ ^ q := le_trans hr (Nat.le_self_pow (by omega) r₀)
  exact (Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans
    (Nat.factorial_le (by rw [pow_add]; nlinarith))
theorem nat_factorial_pow_cube_mul_le {r₀ : ℕ} (hr : 2 ≤ r₀) (a b : ℕ) :
    (r₀ ^ (a ^ 3)).factorial * (r₀ ^ (b ^ 3)).factorial ≤ (r₀ ^ ((a + b) ^ 3)).factorial := by
  rcases Nat.eq_zero_or_pos a with rfl | ha; · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb; · simp
  refine (nat_factorial_pow_mul_le hr (Nat.pow_pos ha) (Nat.pow_pos hb)).trans ?_
  have : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by ring
  exact Nat.factorial_le (Nat.pow_le_pow_right (by omega) (by omega))
theorem nat_cube_sum_le_pred_cube_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ^ 3 + b ^ 3 ≤ (a + b - 1) ^ 3 + 1 := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha; obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega]
  have : (a' + b' + 1) ^ 3 + 1 =
      (a' + 1) ^ 3 + (b' + 1) ^ 3 + (3 * a' ^ 2 * b' + 3 * a' * b' ^ 2 + 6 * a' * b') := by ring
  omega
theorem nat_sub_cube_add_cube_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (n - m) ^ 3 + m ^ 3 ≤ (n - 1) ^ 3 + 1 := by
  simpa [Nat.sub_add_cancel hmn.le] using
    nat_cube_sum_le_pred_cube_add_one (a := n - m) (b := m) (by omega) hm
private lemma nat_sum_cube_le_cube_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, a i ^ 3 ≤ (∑ i ∈ s, a i) ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have : (a i + ∑ j ∈ s, a j) ^ 3 = a i ^ 3 + (∑ j ∈ s, a j) ^ 3 +
        (3 * a i ^ 2 * ∑ j ∈ s, a j + 3 * a i * (∑ j ∈ s, a j) ^ 2) := by ring
    omega
theorem nat_factorial_pow_cube_prod_le {ι : Type*} (s : Finset ι) {r₀ : ℕ} (hr : 2 ≤ r₀)
    (a : ι → ℕ) (hs : 2 ≤ s.card) (ha : ∀ i ∈ s, 1 ≤ a i) :
    ∏ i ∈ s, (r₀ ^ (a i ^ 3)).factorial ≤ (r₀ ^ ((∑ i ∈ s, a i - 1) ^ 3 + 1)).factorial := by
  classical
  have hprod : ∀ t : Finset ι, t.Nonempty → (∀ i ∈ t, 1 ≤ a i) →
      ∏ i ∈ t, (r₀ ^ (a i ^ 3)).factorial ≤ (r₀ ^ (∑ i ∈ t, a i ^ 3)).factorial := by
    intro t ht hat; induction ht using Finset.Nonempty.cons_induction with
    | singleton i => simp
    | cons i t hi ht' ih =>
      rw [prod_cons, sum_cons]; obtain ⟨j, hj⟩ := ht'
      have h2 : 1 ≤ ∑ x ∈ t, a x ^ 3 := Nat.le_trans (Nat.pow_pos (hat j (mem_cons_of_mem hj)))
        (single_le_sum (f := fun x ↦ a x ^ 3) (fun _ _ ↦ Nat.zero_le _) hj)
      exact (Nat.mul_le_mul_left _ (ih fun j hj ↦ hat j (mem_cons_of_mem hj))).trans
        (nat_factorial_pow_mul_le hr (Nat.pow_pos (hat i (mem_cons_self i t))) h2)
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨j₀, hj₀⟩ := card_pos.mp (by rw [card_erase_of_mem hi₀]; omega)
  refine (hprod s ⟨i₀, hi₀⟩ ha).trans (Nat.factorial_le (Nat.pow_le_pow_right (by omega) ?_))
  rw [← add_sum_erase s (fun i ↦ a i ^ 3) hi₀, ← add_sum_erase s a hi₀]
  exact (Nat.add_le_add_left (nat_sum_cube_le_cube_sum _ _) _).trans
    (nat_cube_sum_le_pred_cube_add_one (ha i₀ hi₀) ((ha j₀ (erase_subset _ _ hj₀)).trans
      (single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) hj₀)))
theorem nat_factorial_step2_mul_le {r₀ n : ℕ} (hr : 2 ≤ r₀) (hn : 1 ≤ n) :
    (r₀ ^ (n ^ 3 + 1)).factorial * (r₀ ^ ((n + 1) ^ 3 - n ^ 3 - 1)).factorial ≤
      (r₀ ^ ((n + 1) ^ 3)).factorial := by
  have hcube : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
  have : 1 ≤ n ^ 2 := Nat.pow_pos hn
  simpa [show n ^ 3 + 1 + ((n + 1) ^ 3 - n ^ 3 - 1) = (n + 1) ^ 3 by rw [hcube]; omega] using
    nat_factorial_pow_mul_le hr (by omega : 1 ≤ n ^ 3 + 1)
      (by rw [hcube]; omega : 1 ≤ (n + 1) ^ 3 - n ^ 3 - 1)
theorem nat_sq_succ_le_diff_cube {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) ^ 2 ≤ (n + 1) ^ 3 - n ^ 3 - 1 := by
  have := (by ring : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1)
  have := (by ring : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1); have : 1 ≤ n ^ 2 := Nat.pow_pos hn; omega
theorem nat_factorial_le_two_pow_cube (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    rw [Nat.factorial_succ]
    exact (Nat.mul_le_mul n.lt_two_pow_self ih).trans
      ((pow_add 2 n (n ^ 3)).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem miFact_le_pow_cube_factorial {r₀ : ℕ} (hr : 2 ≤ r₀) (α : ℕ →₀ ℕ) :
    miFact α ≤ (r₀ ^ (miLen α ^ 3)).factorial :=
  (miFact_le_miLen_factorial α).trans <| (nat_factorial_le_two_pow_cube (miLen α)).trans <|
    (Nat.pow_le_pow_left hr _).trans (Nat.self_le_factorial _)

/-! ### 4. Chain combinatorics, Lemma 2.2, and Wick multinomial expansion -/

/-- The finite set of strictly intermediate nonzero multi-indices `0 < γ < α`. -/
noncomputable def properPosBelow (α : ℕ →₀ ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.antidiagonal α).image Prod.fst).filter fun γ ↦ 0 < γ ∧ γ < α

theorem properPosBelow_def : properPosBelow = fun α : ℕ →₀ ℕ ↦
    ((Finset.antidiagonal α).image Prod.fst).filter fun γ ↦ 0 < γ ∧ γ < α := (rfl)
@[simp] theorem mem_properPosBelow {α γ : ℕ →₀ ℕ} : γ ∈ properPosBelow α ↔ 0 < γ ∧ γ < α := by
  rw [properPosBelow_def, mem_filter, mem_image]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h0, hlt⟩ ↦ ⟨⟨(γ, α - γ), ?_, rfl⟩, h0, hlt⟩⟩
  rw [mem_antidiagonal, add_tsub_cancel_of_le hlt.le]

/-- Ordered decompositions of `α` into `k` nonzero multi-indices. -/
noncomputable def orderedDecomp (α : ℕ →₀ ℕ) (k : ℕ) : Finset (Fin k → ℕ →₀ ℕ) :=
  (finAntidiagonal k α).filter fun δ ↦ ∀ i, δ i ≠ 0

theorem orderedDecomp_def : orderedDecomp = fun α k ↦
    (finAntidiagonal k α).filter fun δ ↦ ∀ i, δ i ≠ 0 := (rfl)
@[simp] theorem mem_orderedDecomp {α : ℕ →₀ ℕ} {k : ℕ} {δ : Fin k → ℕ →₀ ℕ} :
    δ ∈ orderedDecomp α k ↔ (∑ i, δ i = α) ∧ ∀ i, δ i ≠ 0 := by
  rw [orderedDecomp_def, mem_filter, mem_finAntidiagonal]
@[simp] theorem orderedDecomp_zero_left {k : ℕ} (hk : 1 ≤ k) : orderedDecomp 0 k = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro δ hδ; rw [mem_orderedDecomp] at hδ
  have h := congrArg miLen hδ.1; rw [miLen_zero, miLen_sum] at h
  exact (sum_pos (fun i _ ↦ miLen_pos_iff.mpr (hδ.2 i)) ⟨⟨0, hk⟩, mem_univ _⟩).ne' h
theorem orderedDecomp_zero_right {α : ℕ →₀ ℕ} (hα : α ≠ 0) : orderedDecomp α 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro δ hδ; simp [(mem_orderedDecomp.mp hδ).1.symm] at hα
@[simp] theorem orderedDecomp_one {α : ℕ →₀ ℕ} (hα : α ≠ 0) :
    orderedDecomp α 1 = {fun _ ↦ α} := by
  ext δ; simp only [mem_orderedDecomp, Fin.sum_univ_one, Fin.forall_fin_one, mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ by subst h; ext i; rw [Fin.eq_zero i], fun h ↦ by subst h; exact ⟨rfl, hα⟩⟩
theorem orderedDecomp_eq_empty_of_miLen_lt {α : ℕ →₀ ℕ} {k : ℕ} (hk : miLen α < k) :
    orderedDecomp α k = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro δ hδ; rw [mem_orderedDecomp] at hδ
  have h : k ≤ ∑ i : Fin k, miLen (δ i) := by
    simpa using sum_le_sum (s := (univ : Finset (Fin k)))
      fun i _ ↦ Nat.succ_le_of_lt (miLen_pos_iff.mpr (hδ.2 i))
  rw [← miLen_sum, hδ.1] at h; omega

private lemma card_antidiagonalTuple_eq_choose (k n : ℕ) (hk : 1 ≤ k) :
    (Finset.Nat.antidiagonalTuple k n).card = (n + k - 1).choose (k - 1) := by
  rw [← piAntidiag_univ_fin_eq_antidiagonalTuple, ← map_sym_eq_piAntidiag, card_map,
    ← Fintype.card_coe, Fintype.card_congr ⟨fun m ↦ m.1, fun m ↦ ⟨m, by simp⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq,
    ← Nat.choose_symm (by omega : k - 1 ≤ n + k - 1), show n + k - 1 - (k - 1) = n by omega,
    add_comm k n]

/-- Combinatorial bound `N(α, k) ≤ 2 ^ (k * |α|)` for ordered decompositions. -/
theorem orderedDecomp_card_le {α : ℕ →₀ ℕ} (_hα : α ≠ 0) {k : ℕ}
    (hk₁ : 1 ≤ k) (_hk₂ : k ≤ miLen α) : (orderedDecomp α k).card ≤ 2 ^ (k * miLen α) := by
  let s := α.support
  let T := Fintype.piFinset fun j : s ↦ Finset.Nat.antidiagonalTuple k (α j.1)
  let Φ : (Fin k → ℕ →₀ ℕ) → (s → Fin k → ℕ) := fun δ j i ↦ (δ i) j.1
  have hΦ_mem : ∀ δ ∈ orderedDecomp α k, Φ δ ∈ T := fun δ hδ ↦ Fintype.mem_piFinset.mpr fun j ↦
    Finset.Nat.mem_antidiagonalTuple.mpr <| by
      change ∑ i : Fin k, (δ i) j.1 = α j.1
      rw [← Finsupp.finsetSum_apply, (mem_orderedDecomp.mp hδ).1]
  have hΦ_inj : Set.InjOn Φ (orderedDecomp α k) := fun δ₁ hδ₁ δ₂ hδ₂ heq ↦ by
    simp only [mem_coe, mem_orderedDecomp] at hδ₁ hδ₂; ext i j
    by_cases hj : j ∈ s
    · exact congrFun (congrFun heq ⟨j, hj⟩) i
    · have hz : ∀ δ : Fin k → ℕ →₀ ℕ, ∑ i', δ i' = α → δ i j = 0 := fun δ hsum ↦ by
        have h := single_le_sum (f := fun i' : Fin k ↦ δ i' j)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        rw [← Finsupp.finsetSum_apply, hsum, Finsupp.notMem_support_iff.mp hj] at h; omega
      rw [hz δ₁ hδ₁.1, hz δ₂ hδ₂.1]
  have hcard2 : T.card ≤ 2 ^ (miLen α + s.card * (k - 1)) := by
    rw [Fintype.card_piFinset,
      prod_coe_sort s fun j ↦ (Finset.Nat.antidiagonalTuple k (α j)).card]
    refine (prod_le_prod (g := fun j ↦ 2 ^ (α j + (k - 1))) fun j _ ↦ ?_).trans_eq ?_
    · rw [card_antidiagonalTuple_eq_choose k (α j) hk₁, show α j + k - 1 = α j + (k - 1) by omega]
      exact Nat.choose_le_two_pow _ _
    · simp_rw [pow_add]; rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, ← pow_mul,
        mul_comm (k - 1) s.card]; rfl
  have hexp : miLen α + s.card * (k - 1) ≤ k * miLen α := by
    have : 1 + (k - 1) = k := by omega
    nlinarith [Nat.mul_le_mul_right (k - 1) (card_support_le_miLen α)]
  exact (card_le_card_of_injOn Φ hΦ_mem hΦ_inj).trans
    (hcard2.trans (Nat.pow_le_pow_right (by norm_num) hexp))

/-- Strictly decreasing nested chains `[γ₁, ..., γ_{k-1}]` with `0 < γ_{k-1} < ... < γ₁ < α`. -/
noncomputable def nestedChains (α : ℕ →₀ ℕ) : ℕ → Finset (List (ℕ →₀ ℕ))
  | 0 => ∅
  | 1 => if α = 0 then ∅ else {[]}
  | k + 2 =>
    (properPosBelow α).biUnion fun γ ↦
      (nestedChains γ (k + 1)).map ⟨fun l ↦ γ :: l, List.cons_injective⟩

theorem nestedChains_zero (α : ℕ →₀ ℕ) : nestedChains α 0 = ∅ := (rfl)
theorem nestedChains_one (α : ℕ →₀ ℕ) : nestedChains α 1 = if α = 0 then ∅ else {[]} := (rfl)
theorem nestedChains_add_two (α : ℕ →₀ ℕ) (k : ℕ) :
    nestedChains α (k + 2) = (properPosBelow α).biUnion fun γ ↦
      (nestedChains γ (k + 1)).map ⟨fun l ↦ γ :: l, List.cons_injective⟩ := (rfl)
private lemma mem_nestedChains_add_two {α : ℕ →₀ ℕ} {k : ℕ} {l : List (ℕ →₀ ℕ)} :
    l ∈ nestedChains α (k + 2) ↔
      ∃ γ ∈ properPosBelow α, ∃ l' ∈ nestedChains γ (k + 1), γ :: l' = l := by
  simp [nestedChains_add_two]
theorem sum_nestedChains_add_two {M : Type*} [AddCommMonoid M] (α : ℕ →₀ ℕ) (k : ℕ)
    (F : List (ℕ →₀ ℕ) → M) : ∑ l ∈ nestedChains α (k + 2), F l =
      ∑ γ ∈ properPosBelow α, ∑ l ∈ nestedChains γ (k + 1), F (γ :: l) := by
  rw [nestedChains_add_two, sum_biUnion]
  · exact sum_congr rfl fun γ _ ↦ by rw [sum_map]; rfl
  · intro γ₁ _ γ₂ _ hne; exact disjoint_left.mpr fun l hl₁ hl₂ ↦ by
      rcases mem_map.mp hl₁ with ⟨_, _, rfl⟩; rcases mem_map.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Successive differences `[α - γ₁, γ₁ - γ₂, ..., γ_{k-1}]` attached to a nested chain. -/
noncomputable def chainDiffs (α : ℕ →₀ ℕ) : List (ℕ →₀ ℕ) → List (ℕ →₀ ℕ)
  | [] => [α]
  | γ :: l => (α - γ) :: chainDiffs γ l

@[simp] theorem chainDiffs_nil (α : ℕ →₀ ℕ) : chainDiffs α [] = [α] := (rfl)
@[simp] theorem chainDiffs_cons (α γ : ℕ →₀ ℕ) (l : List (ℕ →₀ ℕ)) :
    chainDiffs α (γ :: l) = (α - γ) :: chainDiffs γ l := (rfl)

private noncomputable def chainToDecomp (α : ℕ →₀ ℕ) (k : ℕ) (l : List (ℕ →₀ ℕ)) :
    Fin k → ℕ →₀ ℕ := fun i ↦ (chainDiffs α l)[i.1]?.getD 0

private lemma chainToDecomp_cons (α γ : ℕ →₀ ℕ) (k : ℕ) (l : List (ℕ →₀ ℕ)) :
    chainToDecomp α (k + 1 + 1) (γ :: l) = Fin.cons (α - γ) (chainToDecomp γ (k + 1) l) := by
  ext i x; cases i using Fin.cases <;> simp [chainToDecomp]

private lemma chainToDecomp_bijOn (m : ℕ) : ∀ α : ℕ →₀ ℕ,
    Set.BijOn (chainToDecomp α (m + 1)) (nestedChains α (m + 1) : Set (List (ℕ →₀ ℕ)))
      (orderedDecomp α (m + 1) : Set (Fin (m + 1) → ℕ →₀ ℕ)) := by
  induction m with
  | zero =>
    intro α; rw [Nat.zero_add]; by_cases hα : α = 0
    · subst hα; simp [nestedChains_one, orderedDecomp_zero_left]
    · have h0 : chainToDecomp α 1 [] = fun _ ↦ α := by
        ext i x; simp [chainToDecomp, Fin.eq_zero i]
      simp only [nestedChains_one, hα, ↓reduceIte, orderedDecomp_one hα, coe_singleton]
      exact ⟨fun _ ha ↦ ha ▸ h0, fun _ hx _ hy _ ↦
        (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm,
        fun _ hb ↦ ⟨[], rfl, hb ▸ h0⟩⟩
  | succ m ih =>
    intro α; refine ⟨fun l hl ↦ ?_, fun l₁ hl₁ l₂ hl₂ heq ↦ ?_, fun δ hδ ↦ ?_⟩
    · rcases mem_nestedChains_add_two.mp (mem_coe.mp hl) with ⟨γ, hγ, l', hl', rfl⟩
      rw [mem_properPosBelow] at hγ
      have hη := (ih γ).mapsTo hl'; simp only [mem_coe, mem_orderedDecomp] at hη ⊢
      rw [chainToDecomp_cons, Fin.sum_univ_succ]
      refine ⟨by change (α - γ) + ∑ i, chainToDecomp γ (m + 1) l' i = α
                 rw [hη.1, tsub_add_cancel_of_le hγ.2.le], fun i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => exact fun h0 ↦ not_le_of_gt hγ.2 (tsub_eq_zero_iff_le.mp h0)
      | succ j => exact hη.2 j
    · rcases mem_nestedChains_add_two.mp (mem_coe.mp hl₁) with ⟨γ₁, hγ₁, l₁', hl₁', rfl⟩
      rcases mem_nestedChains_add_two.mp (mem_coe.mp hl₂) with ⟨γ₂, hγ₂, l₂', hl₂', rfl⟩
      rw [mem_properPosBelow] at hγ₁ hγ₂; rw [chainToDecomp_cons, chainToDecomp_cons] at heq
      have hγ : γ₁ = γ₂ := by
        rw [← tsub_tsub_cancel_of_le hγ₁.2.le, ← tsub_tsub_cancel_of_le hγ₂.2.le,
          show α - γ₁ = α - γ₂ by simpa using congrFun heq 0]
      subst hγ
      rw [(ih γ₁).injOn hl₁' hl₂' (by
        ext j x; simpa using congrArg (fun f : ℕ →₀ ℕ ↦ f x) (congrFun heq j.succ))]
    · simp only [mem_coe, mem_orderedDecomp] at hδ
      let γ : ℕ →₀ ℕ := ∑ i : Fin (m + 1), δ i.succ
      have hγ_pos : 0 < γ := lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (hδ.2 (Fin.succ 0)))
        (single_le_sum (f := fun i : Fin (m + 1) ↦ δ i.succ) (fun _ _ ↦ bot_le) (mem_univ 0))
      have hsum_α : δ 0 + γ = α := by rw [← hδ.1, Fin.sum_univ_succ]
      have hγ_lt : γ < α := hsum_α ▸ lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr (hδ.2 0))
      obtain ⟨l', hl', heq'⟩ := (ih γ).surjOn
        (by rw [mem_coe, mem_orderedDecomp]; exact ⟨rfl, fun i ↦ hδ.2 i.succ⟩)
      refine ⟨γ :: l', mem_coe.mpr (mem_nestedChains_add_two.mpr
          ⟨γ, mem_properPosBelow.mpr ⟨hγ_pos, hγ_lt⟩, l', hl', rfl⟩), ?_⟩
      rw [chainToDecomp_cons, heq', show α - γ = δ 0 by rw [← hsum_α]; ext x; simp]
      exact Fin.cons_self_tail δ

/-- Equivalence between `nestedChains α k` and `orderedDecomp α k` when `α ≠ 0 ∨ 1 ≤ k`. -/
noncomputable def nestedChainsEquivOrderedDecomp (α : ℕ →₀ ℕ) (k : ℕ)
    (h : α ≠ 0 ∨ 1 ≤ k) : {l // l ∈ nestedChains α k} ≃ {δ // δ ∈ orderedDecomp α k} :=
  match k with
  | 0 => have hα : α ≠ 0 := h.resolve_right (by omega)
    ⟨fun ⟨_, hl⟩ ↦ absurd hl (by simp [nestedChains_zero]),
     fun ⟨_, hδ⟩ ↦ absurd hδ (by simp [orderedDecomp_zero_right hα]),
     fun ⟨_, hl⟩ ↦ absurd hl (by simp [nestedChains_zero]),
     fun ⟨_, hδ⟩ ↦ absurd hδ (by simp [orderedDecomp_zero_right hα])⟩
  | m + 1 => (chainToDecomp_bijOn m α).equiv _

theorem nestedChains_card_eq_orderedDecomp_card {α : ℕ →₀ ℕ} {k : ℕ} (h : α ≠ 0 ∨ 1 ≤ k) :
    (nestedChains α k).card = (orderedDecomp α k).card := by
  rw [← Fintype.card_coe (nestedChains α k), ← Fintype.card_coe (orderedDecomp α k)]
  exact Fintype.card_congr (nestedChainsEquivOrderedDecomp α k h)
theorem nestedChains_card_le {α : ℕ →₀ ℕ} (hα : α ≠ 0) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ miLen α) : (nestedChains α k).card ≤ 2 ^ (k * miLen α) :=
  (nestedChains_card_eq_orderedDecomp_card (Or.inl hα)).trans_le
    (orderedDecomp_card_le hα hk₁ hk₂)
theorem sum_orderedDecomp_eq_sum_nestedChains {M : Type*} [AddCommMonoid M]
    (α : ℕ →₀ ℕ) {k : ℕ} (hk : 1 ≤ k) (F : (Fin k → ℕ →₀ ℕ) → M) :
    ∑ δ ∈ orderedDecomp α k, F δ =
      ∑ l ∈ nestedChains α k, F (fun i ↦ (chainDiffs α l)[i.1]?.getD 0) := by
  cases k with
  | zero => omega
  | succ m =>
    have hbij := chainToDecomp_bijOn m α; symm
    exact sum_bij (fun l _ ↦ chainToDecomp α (m + 1) l) (fun l hl ↦ hbij.mapsTo hl)
      (fun l₁ hl₁ l₂ hl₂ ↦ hbij.injOn hl₁ hl₂)
      (fun δ hδ ↦ by simpa [Set.mem_image] using hbij.surjOn hδ) fun _ _ ↦ rfl
theorem sum_orderedDecomp_two {M : Type*} [AddCommMonoid M] (α : ℕ →₀ ℕ)
    (F : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → M) :
    ∑ δ ∈ orderedDecomp α 2, F (δ 0) (δ 1) = ∑ γ ∈ properPosBelow α, F (α - γ) γ := by
  rw [sum_orderedDecomp_eq_sum_nestedChains α (by norm_num) (fun δ ↦ F (δ 0) (δ 1)),
    sum_nestedChains_add_two α 0]
  exact sum_congr rfl fun γ hγ ↦ by simp [nestedChains_one, (mem_properPosBelow.mp hγ).1.ne']
theorem sum_orderedDecomp_three {M : Type*} [AddCommMonoid M] (α : ℕ →₀ ℕ)
    (F : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → M) :
    ∑ δ ∈ orderedDecomp α 3, F (δ 0) (δ 1) (δ 2) =
      ∑ γ₁ ∈ properPosBelow α, ∑ γ₂ ∈ properPosBelow γ₁, F (α - γ₁) (γ₁ - γ₂) γ₂ := by
  rw [sum_orderedDecomp_eq_sum_nestedChains α (by norm_num) (fun δ ↦ F (δ 0) (δ 1) (δ 2)),
    sum_nestedChains_add_two α 1]
  refine sum_congr rfl fun γ₁ _ ↦ ?_; rw [sum_nestedChains_add_two γ₁ 0]
  exact sum_congr rfl fun γ₂ hγ₂ ↦ by simp [nestedChains_one, (mem_properPosBelow.mp hγ₂).1.ne']

/-! ### 5. Wick convolution and multinomial power identity -/

/-- Discrete multi-index Cauchy convolution `(f * g) α = ∑_{β + γ = α} f β * g γ`. -/
noncomputable def wickConv {R : Type*} [AddCommMonoid R] [Mul R]
    (f g : (ℕ →₀ ℕ) → R) (α : ℕ →₀ ℕ) : R :=
  ∑ p ∈ Finset.antidiagonal α, f p.1 * g p.2

theorem wickConv_def {R : Type*} [AddCommMonoid R] [Mul R] :
    (wickConv : ((ℕ →₀ ℕ) → R) → ((ℕ →₀ ℕ) → R) → (ℕ →₀ ℕ) → R) =
      fun f g α ↦ ∑ p ∈ Finset.antidiagonal α, f p.1 * g p.2 := (rfl)
@[simp] theorem wickConv_apply {R : Type*} [AddCommMonoid R] [Mul R]
    (f g : (ℕ →₀ ℕ) → R) (α : ℕ →₀ ℕ) :
    wickConv f g α = ∑ p ∈ Finset.antidiagonal α, f p.1 * g p.2 := (rfl)
theorem wickConv_comm {R : Type*} [AddCommMonoid R] [CommMagma R]
    (f g : (ℕ →₀ ℕ) → R) : wickConv f g = wickConv g f := by
  ext α; rw [wickConv_apply, wickConv_apply]
  exact sum_equiv (Equiv.prodComm _ _) (by simp [add_comm]) (by simp [mul_comm])

/-- Iterated `n`-fold Wick convolution power `f ^[*n]` on `(ℕ →₀ ℕ) → R`. -/
noncomputable def wickPow {R : Type*} [Semiring R] (f : (ℕ →₀ ℕ) → R) : ℕ → (ℕ →₀ ℕ) → R
  | 0, α => if α = 0 then 1 else 0
  | n + 1, α => wickConv f (wickPow f n) α

@[simp] theorem wickPow_zero {R : Type*} [Semiring R] (f : (ℕ →₀ ℕ) → R) (α : ℕ →₀ ℕ) :
    wickPow f 0 α = if α = 0 then 1 else 0 := (rfl)
theorem wickPow_succ {R : Type*} [Semiring R] (f : (ℕ →₀ ℕ) → R) (n : ℕ) :
    wickPow f (n + 1) = wickConv f (wickPow f n) := (rfl)
@[simp] theorem wickPow_one {R : Type*} [Semiring R] (f : (ℕ →₀ ℕ) → R) : wickPow f 1 = f := by
  ext α; rw [wickPow_succ, wickConv_apply]
  have hmem : (α, (0 : ℕ →₀ ℕ)) ∈ Finset.antidiagonal α := by simp [mem_antidiagonal]
  rw [sum_eq_single (α, (0 : ℕ →₀ ℕ)) ?_ (fun h ↦ absurd hmem h)]; · simp
  · rintro ⟨β, γ⟩ hmem' hne; rw [mem_antidiagonal] at hmem'
    have hγ : γ ≠ 0 := fun h0 ↦ hne (Prod.ext (by simpa [h0] using hmem') h0)
    simp [hγ]
theorem wickPow_eq_sum_finAntidiagonal {R : Type*} [CommSemiring R]
    (f : (ℕ →₀ ℕ) → R) (n : ℕ) (α : ℕ →₀ ℕ) :
    wickPow f n α = ∑ δ ∈ finAntidiagonal n α, ∏ i : Fin n, f (δ i) := by
  induction n generalizing α with
  | zero =>
    by_cases hα : α = 0
    · subst hα; simp only [wickPow_zero, ↓reduceIte]; symm
      rw [sum_eq_single 0 (fun δ _ h ↦ absurd (Subsingleton.elim δ 0) h)
        (by simp [mem_finAntidiagonal])]; simp
    · simp only [wickPow_zero, hα, ↓reduceIte]; symm
      exact sum_eq_zero fun δ hδ ↦
        absurd ((mem_finAntidiagonal.mp hδ).symm.trans (Fin.sum_univ_zero δ)) hα
  | succ n ih =>
    rw [wickPow_succ, wickConv_apply]; simp_rw [ih, mul_sum]
    rw [sum_sigma' (antidiagonal α) (fun ab ↦ finAntidiagonal n ab.2)
      (fun ab δ ↦ f ab.1 * ∏ i, f (δ i))]
    refine sum_bij (fun x _ ↦ Fin.cons x.1.1 x.2) ?_ ?_ ?_ fun ⟨⟨a, b⟩, δ⟩ _ ↦
        by rw [Fin.prod_univ_succ]; rfl
    · rintro ⟨⟨a, b⟩, δ⟩ hx; simp only [mem_sigma, mem_antidiagonal, mem_finAntidiagonal] at hx ⊢
      rw [Fin.sum_univ_succ]; simpa [hx.2] using hx.1
    · rintro ⟨⟨a₁, b₁⟩, δ₁⟩ h₁ ⟨⟨a₂, b₂⟩, δ₂⟩ h₂ heq
      simp only [mem_sigma, mem_finAntidiagonal] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp heq; obtain rfl : b₁ = b₂ := h₁.2.symm.trans h₂.2; rfl
    · intro δ hδ; rw [mem_finAntidiagonal] at hδ
      exact ⟨⟨(δ 0, ∑ i : Fin n, δ i.succ), Fin.tail δ⟩,
        by simp [mem_antidiagonal, mem_finAntidiagonal, ← Fin.sum_univ_succ, hδ]; rfl,
        Fin.cons_self_tail δ⟩
@[simp] theorem wickPow_zero_idx {R : Type*} [CommSemiring R] (f : (ℕ →₀ ℕ) → R) (n : ℕ) :
    wickPow f n 0 = f 0 ^ n := by
  rw [wickPow_eq_sum_finAntidiagonal, sum_eq_single (0 : Fin n → ℕ →₀ ℕ)]
  · simp
  · intro δ hδ hne; rw [mem_finAntidiagonal] at hδ; exfalso; apply hne; ext i x
    have hle := single_le_sum (f := fun j : Fin n ↦ δ j x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    rw [← Finsupp.finsetSum_apply, hδ] at hle; exact Nat.eq_zero_of_le_zero (by simpa using hle)
  · simp [mem_finAntidiagonal]

/-- Multinomial expansion of `wickPow f n α` for `α ≠ 0` in terms of `orderedDecomp α k`. -/
theorem wickPow_eq_sum_orderedDecomp {R : Type*} [CommSemiring R]
    (f : (ℕ →₀ ℕ) → R) (n : ℕ) {α : ℕ →₀ ℕ} (hα : α ≠ 0) :
    wickPow f n α = ∑ k ∈ Icc 1 (min n (miLen α)),
      Nat.choose n k • (f 0 ^ (n - k) * ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, f (δ i)) := by
  classical
  rw [wickPow_eq_sum_finAntidiagonal]
  let nz : (Fin n → ℕ →₀ ℕ) → Finset (Fin n) := fun δ ↦ univ.filter fun i ↦ δ i ≠ 0
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Finset (Fin n)))) (g := nz)
      (fun _ _ ↦ mem_univ _),
    ← sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin n)))) (t := range (n + 1))
      (g := card) fun S _ ↦ mem_range.mpr
        (Nat.lt_succ_of_le ((card_le_univ S).trans_eq (Fintype.card_fin n)))]
  have hinner : ∀ k ∈ range (n + 1), ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      (∑ δ ∈ finAntidiagonal n α with nz δ = S, ∏ i : Fin n, f (δ i)) =
        f 0 ^ (n - k) * ∑ η ∈ orderedDecomp α k, ∏ j : Fin k, f (η j) := by
    intro k _ S hS
    have hSk : S.card = k := (mem_powersetCard.mp hS).2
    let e : Fin k ≃o S := S.orderIsoOfFin hSk
    let toSub : (Fin n → ℕ →₀ ℕ) → (Fin k → ℕ →₀ ℕ) := fun δ j ↦ δ (e j).1
    let toFull : (Fin k → ℕ →₀ ℕ) → (Fin n → ℕ →₀ ℕ) :=
      fun η i ↦ if hi : i ∈ S then η (e.symm ⟨i, hi⟩) else 0
    have hz : ∀ {δ}, nz δ = S → ∀ {i}, i ∉ S → δ i = 0 := fun {δ} hδ {i} hi ↦ by
      rw [← hδ] at hi; simpa [nz] using hi
    rw [mul_sum]
    refine sum_bij' (fun δ _ ↦ toSub δ) (fun η _ ↦ toFull η) ?_ ?_ ?_
      (fun η _ ↦ by ext j x; simp [toFull, toSub, (e j).2]) ?_
    · intro δ hδ; rw [mem_filter, mem_finAntidiagonal] at hδ; rw [mem_orderedDecomp]
      refine ⟨?_, fun j ↦ by simpa [nz, ← hδ.2] using (e j).2⟩
      rw [← hδ.1, ← sum_subset (subset_univ S) fun i _ hi ↦ hz hδ.2 hi, ← sum_attach S]
      exact Fintype.sum_equiv e.toEquiv (fun j ↦ δ (e j).1) (fun x : S ↦ δ x.1) fun _ ↦ rfl
    · intro η hη; rw [mem_orderedDecomp] at hη; rw [mem_filter, mem_finAntidiagonal]
      refine ⟨?_, (by ext i; simp only [nz, mem_filter, mem_univ, true_and, ne_eq];
                       by_cases hi : i ∈ S <;> simp [toFull, hi, hη.2])⟩
      rw [← sum_subset (subset_univ S) fun i _ hi ↦ by simp [toFull, hi], ← sum_attach S]
      trans ∑ x : S, η (e.symm x)
      · exact sum_congr rfl fun x _ ↦ by simp [toFull, x.2]
      · exact (Fintype.sum_equiv e.symm.toEquiv (fun x : S ↦ η (e.symm x)) η
          fun _ ↦ rfl).trans hη.1
    · intro δ hδ; ext i x; by_cases hi : i ∈ S
      · simp [toFull, toSub, hi]
      · simp [toFull, hi, hz (mem_filter.mp hδ).2 hi]
    · intro δ hδ; rw [← prod_compl_mul_prod S fun i ↦ f (δ i)]; congr 1
      · rw [prod_congr rfl fun i hi ↦ by rw [hz (mem_filter.mp hδ).2 (mem_compl.mp hi)],
          prod_const, card_compl, Fintype.card_fin, hSk]
      · exact (prod_attach S fun i ↦ f (δ i)).symm.trans
          (Fintype.prod_equiv e.toEquiv (fun j ↦ f (δ (e j).1)) (fun x : S ↦ f (δ x.1))
            fun _ ↦ rfl).symm
  have hrow : ∀ k ∈ range (n + 1),
      (∑ S ∈ univ with S.card = k,
        ∑ δ ∈ finAntidiagonal n α with nz δ = S, ∏ i : Fin n, f (δ i)) =
      Nat.choose n k • (f 0 ^ (n - k) * ∑ η ∈ orderedDecomp α k, ∏ j : Fin k, f (η j)) := by
    intro k hk
    rw [show univ.filter (fun S : Finset (Fin n) ↦ S.card = k) =
        (univ : Finset (Fin n)).powersetCard k from by ext S; simp [mem_powersetCard],
      sum_congr rfl (hinner k hk), sum_const, card_powersetCard, card_univ, Fintype.card_fin]
  rw [sum_congr rfl hrow]; symm
  refine sum_subset (fun k hk ↦ mem_range.mpr (by rw [mem_Icc] at hk; omega)) fun k hk h ↦ ?_
  rw [mem_range] at hk; rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with hk0 | hgt
  · rw [show k = 0 by omega, orderedDecomp_zero_right hα]; simp
  · simp [orderedDecomp_eq_empty_of_miLen_lt (by omega : miLen α < k)]

end Papers.arxiv_2303_07348
