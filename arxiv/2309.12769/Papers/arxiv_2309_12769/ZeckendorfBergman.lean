module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2309_12769.AperiodicBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bergman Golden-Ratio Expansions and Zeckendorf Concatenation

## Main declarations

- `zlucas`, `zlucas_def`, `zlucas_natCast`, `coe_lucas_eq`, `coe_zlucas_eq`: integer-indexed
  Lucas sequence and Binet formulas over `ℝ`.
- `isZeckendorfRep_append`, `isZeckendorfRep_flatten`, `zeckendorf_add_of_gap`,
  `zeckendorfDigitSum_add_of_gap`, `zeckendorf_flatten_sum`: concatenation and flattening lemmas
  for gap-separated Zeckendorf representations.
- `IsBergmanRep`, `bergmanSum`, `bergmanConjSum`: non-adjacent integer-exponent base-`φ`
  expansions (`b + 2 ≤ a`), uniqueness (`IsBergmanRep.eq_of_bergmanSum_eq`), existence
  (`exists_bergmanRep`), extremal exponent bounds (`forall_le_of_bergmanSum_lt`,
  `forall_ge_of_abs_bergmanConjSum_lt`), and exact shift-to-Fibonacci/Zeckendorf bridges
  (`sum_intFib_shift_of_bergmanSum_eq_mul_sqrt5`, `zeckendorf_shift_sum_of_isBergmanRep`).
- `exists_bergmanRep_one_sub_mul_sqrt5_diff`, `exists_bergmanRep_one_add_mul_sqrt5_parity`:
  parity-flipping Bergman representations for `(1 ± d * φ ^ t) * √5` used in the polynomial
  Zeckendorf collision construction.
- `lucas_le_of_le`, `lucas_le_two_mul_goldenRatio_pow`, `goldenRatio_pow_div_two_le_lucas`,
  `lucas_add_le_three_pow_mul`, `goldenRatio_pow_le_three_mul_fib`, `mem_zeckendorf_lt_of_lt_fib`,
  `exists_bergmanRep_nat_mul_sqrt5`: Lucas/Fibonacci growth and Zeckendorf index bounds.

## Source correspondence

Supporting Fibonacci, Lucas, Zeckendorf concatenation, and golden-ratio representation machinery
for the polynomial Zeckendorf sum-of-digits bound (`\cite{JPS21}`) in Section 2 of
`arXiv:2309.12769` (`main.tex` lines 353–357), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_12769

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-! ## Integer Fibonacci, Lucas Binet Identities, and Golden Ratio Bounds -/

/-- Binet's formula for natural-indexed Lucas numbers. -/
theorem coe_lucas_eq (n : ℕ) : (Nat.lucas n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [Nat.lucas_zero, pow_zero]; norm_num
  | one => simp [Nat.lucas_one]
  | more n ih0 ih1 =>
    have hadd : (Nat.lucas (n + 2) : ℝ) = (Nat.lucas n : ℝ) + (Nat.lucas (n + 1) : ℝ) := by
      exact_mod_cast Nat.lucas_add_two n
    rw [hadd, ih0, ih1]
    have hphi : φ ^ (n + 2) = φ ^ n + φ ^ (n + 1) := by
      rw [pow_add, Real.goldenRatio_sq]; ring
    have hpsi : ψ ^ (n + 2) = ψ ^ n + ψ ^ (n + 1) := by
      rw [pow_add, Real.goldenConj_sq]; ring
    linarith

/-- Integer-indexed companion Lucas sequence `zlucas z = 2 * Int.fib (z + 1) - Int.fib z`. -/
def zlucas (z : ℤ) : ℤ :=
  2 * Int.fib (z + 1) - Int.fib z

theorem zlucas_def (z : ℤ) : zlucas z = 2 * Int.fib (z + 1) - Int.fib z :=
  Eq.refl _

@[simp]
theorem zlucas_natCast (n : ℕ) : zlucas (n : ℤ) = (Nat.lucas n : ℤ) := by
  rw [zlucas_def]
  have h1 : Int.fib ((n : ℤ) + 1) = (Nat.fib (n + 1) : ℤ) := by
    exact_mod_cast Int.fib_natCast (n + 1)
  have h0 : Int.fib (n : ℤ) = (Nat.fib n : ℤ) := Int.fib_natCast n
  have h2 := Nat.two_mul_fib_succ n
  omega

private lemma two_mul_goldenRatio_sub_one : 2 * φ - 1 = √5 := by
  rw [Real.goldenRatio]; ring

private lemma two_mul_goldenConj_sub_one : 2 * ψ - 1 = -√5 := by
  rw [Real.goldenConj]; ring

/-- Binet's formula for integer-indexed Lucas numbers. -/
theorem coe_zlucas_eq (z : ℤ) : (zlucas z : ℝ) = φ ^ z + ψ ^ z := by
  rw [zlucas_def]
  push_cast
  rw [Real.coe_intFib_eq (z + 1), Real.coe_intFib_eq z,
    zpow_add_one₀ Real.goldenRatio_ne_zero z, zpow_add_one₀ Real.goldenConj_ne_zero z]
  have hphi : 2 * (φ ^ z * φ) - φ ^ z = φ ^ z * √5 := by
    calc 2 * (φ ^ z * φ) - φ ^ z = φ ^ z * (2 * φ - 1) := by ring
      _ = φ ^ z * √5 := by rw [two_mul_goldenRatio_sub_one]
  have hpsi : 2 * (ψ ^ z * ψ) - ψ ^ z = -(ψ ^ z * √5) := by
    calc 2 * (ψ ^ z * ψ) - ψ ^ z = ψ ^ z * (2 * ψ - 1) := by ring
      _ = ψ ^ z * (-√5) := by rw [two_mul_goldenConj_sub_one]
      _ = -(ψ ^ z * √5) := by ring
  have hsq5 : (√5 : ℝ) ≠ 0 := by positivity
  calc 2 * ((φ ^ z * φ - ψ ^ z * ψ) / √5) - (φ ^ z - ψ ^ z) / √5
      = ((2 * (φ ^ z * φ) - φ ^ z) - (2 * (ψ ^ z * ψ) - ψ ^ z)) / √5 := by ring
    _ = (φ ^ z * √5 - -(ψ ^ z * √5)) / √5 := by rw [hphi, hpsi]
    _ = φ ^ z + ψ ^ z := by field_simp [hsq5]; ring

/-- Absolute value of `ψ ^ z` equals `φ ^ (-z)` for every `z : ℤ`. -/
theorem abs_goldenConj_zpow (z : ℤ) : |ψ ^ z| = φ ^ (-z) := by
  have hψ : |ψ| = φ⁻¹ := by
    rw [abs_of_neg Real.goldenConj_neg, Real.inv_goldenRatio]
  rw [abs_zpow, hψ, inv_zpow, zpow_neg]

private lemma goldenRatio_inv_add_self : φ⁻¹ + φ = √5 := by
  rw [Real.inv_goldenRatio, ← Real.goldenRatio_sub_goldenConj]; ring

private lemma goldenConj_inv_add_self : ψ⁻¹ + ψ = -√5 := by
  rw [Real.inv_goldenConj, ← Real.goldenRatio_sub_goldenConj]; ring

/-- Exact representation `φ ^ z = Int.fib (z - 1) + Int.fib z * φ` for every `z : ℤ`. -/
theorem goldenRatio_zpow_eq_fib (z : ℤ) :
    φ ^ z = (Int.fib (z - 1) : ℝ) + (Int.fib z : ℝ) * φ := by
  symm
  rw [Real.coe_intFib_eq (z - 1), Real.coe_intFib_eq z,
    zpow_sub_one₀ Real.goldenRatio_ne_zero z, zpow_sub_one₀ Real.goldenConj_ne_zero z]
  have h1 : φ ^ z * φ⁻¹ + φ ^ z * φ = φ ^ z * √5 := by
    calc φ ^ z * φ⁻¹ + φ ^ z * φ = φ ^ z * (φ⁻¹ + φ) := by ring
      _ = φ ^ z * √5 := by rw [goldenRatio_inv_add_self]
  have h2 : ψ ^ z * ψ⁻¹ + ψ ^ z * φ = 0 := by
    calc ψ ^ z * ψ⁻¹ + ψ ^ z * φ = ψ ^ z * (ψ⁻¹ + φ) := by ring
      _ = ψ ^ z * (-φ + φ) := by rw [Real.inv_goldenConj]
      _ = 0 := by ring
  have hsq5 : (√5 : ℝ) ≠ 0 := by positivity
  calc (φ ^ z * φ⁻¹ - ψ ^ z * ψ⁻¹) / √5 + (φ ^ z - ψ ^ z) / √5 * φ
      = ((φ ^ z * φ⁻¹ + φ ^ z * φ) - (ψ ^ z * ψ⁻¹ + ψ ^ z * φ)) / √5 := by ring
    _ = (φ ^ z * √5 - 0) / √5 := by rw [h1, h2]
    _ = φ ^ z := by field_simp [hsq5]; ring

/-- Exact representation `ψ ^ z = Int.fib (z - 1) + Int.fib z * ψ` for every `z : ℤ`. -/
theorem goldenConj_zpow_eq_fib (z : ℤ) :
    ψ ^ z = (Int.fib (z - 1) : ℝ) + (Int.fib z : ℝ) * ψ := by
  symm
  rw [Real.coe_intFib_eq (z - 1), Real.coe_intFib_eq z,
    zpow_sub_one₀ Real.goldenRatio_ne_zero z, zpow_sub_one₀ Real.goldenConj_ne_zero z]
  have h1 : φ ^ z * φ⁻¹ + φ ^ z * ψ = 0 := by
    calc φ ^ z * φ⁻¹ + φ ^ z * ψ = φ ^ z * (φ⁻¹ + ψ) := by ring
      _ = φ ^ z * (-ψ + ψ) := by rw [Real.inv_goldenRatio]
      _ = 0 := by ring
  have h2 : ψ ^ z * ψ⁻¹ + ψ ^ z * ψ = -(ψ ^ z * √5) := by
    calc ψ ^ z * ψ⁻¹ + ψ ^ z * ψ = ψ ^ z * (ψ⁻¹ + ψ) := by ring
      _ = ψ ^ z * (-√5) := by rw [goldenConj_inv_add_self]
      _ = -(ψ ^ z * √5) := by ring
  have hsq5 : (√5 : ℝ) ≠ 0 := by positivity
  calc (φ ^ z * φ⁻¹ - ψ ^ z * ψ⁻¹) / √5 + (φ ^ z - ψ ^ z) / √5 * ψ
      = ((φ ^ z * φ⁻¹ + φ ^ z * ψ) - (ψ ^ z * ψ⁻¹ + ψ ^ z * ψ)) / √5 := by ring
    _ = (0 - -(ψ ^ z * √5)) / √5 := by rw [h1, h2]
    _ = ψ ^ z := by field_simp [hsq5]; ring

/-- Linear independence of `1` and `φ` over `ℤ`. -/
theorem int_add_mul_goldenRatio_inj {u₁ v₁ u₂ v₂ : ℤ}
    (h : (u₁ : ℝ) + (v₁ : ℝ) * φ = (u₂ : ℝ) + (v₂ : ℝ) * φ) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hv : v₁ = v₂ := by
    by_contra hne
    have hsub : (v₁ : ℝ) - (v₂ : ℝ) ≠ 0 := by
      have : ((v₁ - v₂ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      push_cast at this
      exact this
    have hrat : φ = (((((u₂ - u₁ : ℤ) : ℚ) / ((v₁ - v₂ : ℤ) : ℚ)) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hsub]
      linear_combination h
    exact Real.goldenRatio_irrational ⟨_, hrat.symm⟩
  subst hv
  exact ⟨by exact_mod_cast (by linarith : (u₁ : ℝ) = (u₂ : ℝ)), rfl⟩

/-- Nonzero elements of `ℤ[ψ]` do not vanish. -/
theorem int_add_mul_goldenConj_ne_zero {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) :
    (u : ℝ) + (v : ℝ) * ψ ≠ 0 := by
  intro h0
  by_cases hv : v = 0
  · subst hv
    have hu : u = 0 := by exact_mod_cast (by simpa using h0 : (u : ℝ) = 0)
    rcases h with h1 | h2 <;> contradiction
  · have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    have hrat : ψ = (((((-u : ℤ) : ℚ) / (v : ℚ)) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hv']
      linear_combination h0
    exact Real.goldenConj_irrational ⟨_, hrat.symm⟩

/-- Algebraic norm identity `(u + v * φ) * (u + v * ψ) = u ^ 2 + u * v - v ^ 2`. -/
theorem norm_goldenRatio_mul_goldenConj (u v : ℤ) :
    ((u : ℝ) + (v : ℝ) * φ) * ((u : ℝ) + (v : ℝ) * ψ) = ((u ^ 2 + u * v - v ^ 2 : ℤ) : ℝ) := by
  push_cast
  linear_combination (u : ℝ) * (v : ℝ) * Real.goldenRatio_add_goldenConj +
    (v : ℝ) ^ 2 * Real.goldenRatio_mul_goldenConj

/-- Fibonacci upper bound `(Nat.fib n : ℝ) ≤ φ ^ n`. -/
theorem fib_le_goldenRatio_pow (n : ℕ) : (Nat.fib n : ℝ) ≤ φ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Real.one_lt_goldenRatio.le
  | more n ih0 ih1 =>
    have hadd : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    have hphi : φ ^ (n + 2) = φ ^ n + φ ^ (n + 1) := by
      rw [pow_add, Real.goldenRatio_sq]; ring
    linarith

/-- Fibonacci lower bound `φ ^ n ≤ (Nat.fib (n + 2) : ℝ)`. -/
theorem goldenRatio_pow_le_fib_add_two (n : ℕ) : φ ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hf3 : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib_add_two]
    rw [pow_one, hf3]
    exact Real.goldenRatio_lt_two.le
  | more n ih0 ih1 =>
    have hadd : (Nat.fib (n + 4) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := n + 2)
    have hphi : φ ^ (n + 2) = φ ^ n + φ ^ (n + 1) := by
      rw [pow_add, Real.goldenRatio_sq]; ring
    linarith

/-- Every positive real number lies in `[φ ^ k, φ ^ (k + 1))` for some `k : ℤ`. -/
theorem exists_goldenRatio_zpow_sandwich {r : ℝ} (hr : 0 < r) :
    ∃ k : ℤ, φ ^ k ≤ r ∧ r < φ ^ (k + 1) := by
  let k : ℤ := ⌊Real.logb φ r⌋
  refine ⟨k, ?_, ?_⟩
  · have hle : (k : ℝ) ≤ Real.logb φ r := Int.floor_le _
    calc φ ^ k = φ ^ (k : ℝ) := (Real.rpow_intCast φ k).symm
      _ ≤ φ ^ (Real.logb φ r) :=
        Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le hle
      _ = r := Real.rpow_logb Real.goldenRatio_pos Real.one_lt_goldenRatio.ne' hr
  · have hlt : Real.logb φ r < ((k + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    calc r = φ ^ (Real.logb φ r) :=
        (Real.rpow_logb Real.goldenRatio_pos Real.one_lt_goldenRatio.ne' hr).symm
      _ < φ ^ ((k + 1 : ℤ) : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt Real.one_lt_goldenRatio hlt
      _ = φ ^ (k + 1) := Real.rpow_intCast φ (k + 1)

/-- Strict monotonicity of `z ↦ φ ^ z` on `ℤ`. -/
theorem goldenRatio_zpow_strictMono : StrictMono fun z : ℤ ↦ φ ^ z := by
  intro a b hab
  dsimp only
  rw [← Real.rpow_intCast φ a, ← Real.rpow_intCast φ b]
  exact Real.rpow_lt_rpow_of_exponent_lt Real.one_lt_goldenRatio (by exact_mod_cast hab)

@[simp]
theorem goldenRatio_zpow_lt_iff {a b : ℤ} : φ ^ a < φ ^ b ↔ a < b :=
  goldenRatio_zpow_strictMono.lt_iff_lt

@[simp]
theorem goldenRatio_zpow_le_iff {a b : ℤ} : φ ^ a ≤ φ ^ b ↔ a ≤ b :=
  goldenRatio_zpow_strictMono.le_iff_le

/-! ## Zeckendorf Concatenation and Flattening -/

/-- Concatenating two valid Zeckendorf representations with gap `≥ 2` at the boundary produces a
valid Zeckendorf representation. -/
theorem isZeckendorfRep_append {l₁ l₂ : List ℕ} (hl₁ : l₁.IsZeckendorfRep)
    (hl₂ : l₂.IsZeckendorfRep) (hgap : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, b + 2 ≤ a) :
    (l₁ ++ l₂).IsZeckendorfRep := by
  induction l₁ with
  | nil => simpa using hl₂
  | cons a t ih =>
    rw [List.isZeckendorfRep_cons_iff] at hl₁
    rcases hl₁ with ⟨ha2, hhead, ht⟩
    cases t with
    | nil =>
      rw [List.singleton_append, List.isZeckendorfRep_cons_iff]
      refine ⟨ha2, fun b hb ↦ hgap a (by simp) b hb, hl₂⟩
    | cons c t' =>
      rw [List.cons_append, List.isZeckendorfRep_cons_iff]
      have hlast : (a :: c :: t').getLast? = (c :: t').getLast? := by simp
      refine ⟨ha2, ?_, ih ht (by simpa [hlast] using hgap)⟩
      simpa using hhead

/-- Flattening a list of pairwise gap-separated Zeckendorf representations yields a valid
Zeckendorf representation. -/
theorem isZeckendorfRep_flatten {ls : List (List ℕ)}
    (hls : ∀ l ∈ ls, l.IsZeckendorfRep)
    (hgap : ls.Pairwise fun l₁ l₂ ↦ ∀ a ∈ l₁, ∀ b ∈ l₂, b + 2 ≤ a) :
    ls.flatten.IsZeckendorfRep := by
  induction ls with
  | nil => simp
  | cons l rest ih =>
    rw [List.pairwise_cons] at hgap
    have hl : l.IsZeckendorfRep := hls l List.mem_cons_self
    have hrest : rest.flatten.IsZeckendorfRep :=
      ih (fun r hr ↦ hls r (List.mem_cons_of_mem l hr)) hgap.2
    rw [List.flatten_cons]
    refine isZeckendorfRep_append hl hrest fun a ha b hb ↦ ?_
    have ha' : a ∈ l := List.mem_of_getLast? ha
    have hb' : b ∈ rest.flatten := List.mem_of_head? hb
    rw [List.mem_flatten] at hb'
    rcases hb' with ⟨l₂, hl₂, hbl₂⟩
    exact hgap.1 l₂ hl₂ a ha' b hbl₂

/-- Zeckendorf representation of `A + B` when `A` and `B` have gap `≥ 2` at the boundary. -/
theorem zeckendorf_add_of_gap {A B : ℕ}
    (hgap : ∀ a ∈ A.zeckendorf.getLast?, ∀ b ∈ B.zeckendorf.head?, b + 2 ≤ a) :
    Nat.zeckendorf (A + B) = A.zeckendorf ++ B.zeckendorf := by
  have hrep := isZeckendorfRep_append (Nat.isZeckendorfRep_zeckendorf A)
    (Nat.isZeckendorfRep_zeckendorf B) hgap
  have hsum : ((A.zeckendorf ++ B.zeckendorf).map Nat.fib).sum = A + B := by
    simp [Nat.sum_zeckendorf_fib]
  rw [← hsum]
  exact Nat.zeckendorf_sum_fib hrep

/-- Additivity of `zeckendorfDigitSum` under a gap-`2` separation at the boundary. -/
theorem zeckendorfDigitSum_add_of_gap {A B : ℕ}
    (hgap : ∀ a ∈ A.zeckendorf.getLast?, ∀ b ∈ B.zeckendorf.head?, b + 2 ≤ a) :
    zeckendorfDigitSum (A + B) = zeckendorfDigitSum A + zeckendorfDigitSum B := by
  simp only [zeckendorfDigitSum_apply, zeckendorf_add_of_gap hgap, List.length_append]

/-- Zeckendorf representation of the sum of Fibonacci sums of a pairwise gap-separated list of
Zeckendorf representations. -/
theorem zeckendorf_flatten_sum {ls : List (List ℕ)}
    (hls : ∀ l ∈ ls, l.IsZeckendorfRep)
    (hgap : ls.Pairwise fun l₁ l₂ ↦ ∀ a ∈ l₁, ∀ b ∈ l₂, b + 2 ≤ a) :
    Nat.zeckendorf (ls.map fun l ↦ (l.map Nat.fib).sum).sum = ls.flatten := by
  have hrep := isZeckendorfRep_flatten hls hgap
  have hsum : ∀ ls' : List (List ℕ),
      (ls'.flatten.map Nat.fib).sum = (ls'.map fun l ↦ (l.map Nat.fib).sum).sum := fun ls' ↦ by
    induction ls' with
    | nil => simp
    | cons l rest ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]
  rw [← hsum ls]
  exact Nat.zeckendorf_sum_fib hrep

/-! ## Bergman `φ`-Representations in `ℤ[φ]` -/

/-- A list `S : List ℤ` is a valid Bergman `φ`-representation if it is strictly decreasing with
adjacent gaps at least `2`. -/
def IsBergmanRep (S : List ℤ) : Prop :=
  S.Pairwise fun a b ↦ b + 2 ≤ a

theorem isBergmanRep_def (S : List ℤ) : IsBergmanRep S = S.Pairwise fun a b ↦ b + 2 ≤ a :=
  Eq.refl _

@[simp]
theorem isBergmanRep_nil : IsBergmanRep [] := by
  rw [isBergmanRep_def]; exact List.Pairwise.nil

@[simp]
theorem isBergmanRep_singleton (a : ℤ) : IsBergmanRep [a] := by
  rw [isBergmanRep_def]; exact List.pairwise_singleton _ _

theorem isBergmanRep_cons_iff {a : ℤ} {T : List ℤ} :
    IsBergmanRep (a :: T) ↔ (∀ b ∈ T, b + 2 ≤ a) ∧ IsBergmanRep T := by
  rw [isBergmanRep_def, isBergmanRep_def, List.pairwise_cons]

theorem IsBergmanRep.of_cons {a : ℤ} {T : List ℤ} (h : IsBergmanRep (a :: T)) :
    IsBergmanRep T :=
  (isBergmanRep_cons_iff.mp h).2

theorem IsBergmanRep.append {S₁ S₂ : List ℤ} (h₁ : IsBergmanRep S₁) (h₂ : IsBergmanRep S₂)
    (hgap : ∀ a ∈ S₁, ∀ b ∈ S₂, b + 2 ≤ a) : IsBergmanRep (S₁ ++ S₂) := by
  rw [isBergmanRep_def] at h₁ h₂ ⊢
  exact List.pairwise_append.mpr ⟨h₁, h₂, hgap⟩

theorem IsBergmanRep.map_add {S : List ℤ} (hS : IsBergmanRep S) (c : ℤ) :
    IsBergmanRep (S.map (· + c)) := by
  rw [isBergmanRep_def] at hS ⊢
  rw [List.pairwise_map]
  exact hS.imp fun h ↦ by omega

/-- Real value `∑_{j ∈ S} φ ^ j` of a Bergman index list `S`. -/
noncomputable def bergmanSum (S : List ℤ) : ℝ :=
  (S.map fun j : ℤ ↦ φ ^ j).sum

theorem bergmanSum_def (S : List ℤ) : bergmanSum S = (S.map fun j : ℤ ↦ φ ^ j).sum :=
  Eq.refl _

@[simp]
theorem bergmanSum_nil : bergmanSum [] = 0 := by
  rw [bergmanSum_def]; simp

@[simp]
theorem bergmanSum_cons (a : ℤ) (T : List ℤ) :
    bergmanSum (a :: T) = φ ^ a + bergmanSum T := by
  simp [bergmanSum_def]

@[simp]
theorem bergmanSum_append (S₁ S₂ : List ℤ) :
    bergmanSum (S₁ ++ S₂) = bergmanSum S₁ + bergmanSum S₂ := by
  simp [bergmanSum_def]

theorem bergmanSum_map_add (S : List ℤ) (c : ℤ) :
    bergmanSum (S.map (· + c)) = φ ^ c * bergmanSum S := by
  induction S with
  | nil => simp
  | cons a T ih =>
    simp only [List.map_cons, bergmanSum_cons, ih]
    rw [zpow_add₀ Real.goldenRatio_ne_zero]
    ring

/-- Conjugate real value `∑_{j ∈ S} ψ ^ j` of a Bergman index list `S`. -/
noncomputable def bergmanConjSum (S : List ℤ) : ℝ :=
  (S.map fun j : ℤ ↦ ψ ^ j).sum

theorem bergmanConjSum_def (S : List ℤ) :
    bergmanConjSum S = (S.map fun j : ℤ ↦ ψ ^ j).sum :=
  Eq.refl _

@[simp]
theorem bergmanConjSum_nil : bergmanConjSum [] = 0 := by
  rw [bergmanConjSum_def]; simp

@[simp]
theorem bergmanConjSum_cons (a : ℤ) (T : List ℤ) :
    bergmanConjSum (a :: T) = ψ ^ a + bergmanConjSum T := by
  simp [bergmanConjSum_def]

@[simp]
theorem bergmanConjSum_append (S₁ S₂ : List ℤ) :
    bergmanConjSum (S₁ ++ S₂) = bergmanConjSum S₁ + bergmanConjSum S₂ := by
  simp [bergmanConjSum_def]

private lemma goldenRatio_zpow_add_pred (a : ℤ) : φ ^ a + φ ^ (a - 1) = φ ^ (a + 1) := by
  have h1 : φ ^ a = φ ^ (a - 1) * φ := by
    rw [← zpow_add_one₀ Real.goldenRatio_ne_zero (a - 1), sub_add_cancel]
  have h2 : φ ^ (a + 1) = φ ^ (a - 1) * φ ^ 2 := by
    rw [show a + 1 = (a - 1) + 2 by omega, zpow_add₀ Real.goldenRatio_ne_zero]
    norm_cast
  rw [h1, h2, Real.goldenRatio_sq]; ring

/-- Upper bound `bergmanSum S < φ ^ (k + 1)` when all entries of `S` satisfy `j ≤ k`. -/
theorem bergmanSum_lt_of_forall_le {S : List ℤ} (hS : IsBergmanRep S) {k : ℤ}
    (hk : ∀ j ∈ S, j ≤ k) : bergmanSum S < φ ^ (k + 1) := by
  induction S generalizing k with
  | nil => rw [bergmanSum_nil]; exact zpow_pos Real.goldenRatio_pos (k + 1)
  | cons a T ih =>
    rw [isBergmanRep_cons_iff] at hS
    have ha : a ≤ k := hk a List.mem_cons_self
    have hT : bergmanSum T < φ ^ ((a - 2) + 1) :=
      ih hS.2 fun j hj ↦ by have := hS.1 j hj; omega
    rw [show (a - 2) + 1 = a - 1 by omega] at hT
    rw [bergmanSum_cons]
    have hsum : φ ^ a + bergmanSum T < φ ^ (a + 1) := by
      linarith [goldenRatio_zpow_add_pred a]
    exact hsum.trans_le ((goldenRatio_zpow_le_iff).mpr (by omega))

theorem goldenRatio_zpow_le_bergmanSum_cons (a : ℤ) (T : List ℤ) :
    φ ^ a ≤ bergmanSum (a :: T) := by
  rw [bergmanSum_cons]
  have hT : 0 ≤ bergmanSum T := by
    rw [bergmanSum_def]
    exact List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact (zpow_pos Real.goldenRatio_pos j).le
  linarith

/-- Upper-bound consequence: if `bergmanSum S < φ ^ R`, every index in `S` is at most `R - 1`. -/
theorem forall_le_of_bergmanSum_lt {S : List ℤ} (hS : IsBergmanRep S) {R : ℤ}
    (hR : bergmanSum S < φ ^ R) : ∀ j ∈ S, j ≤ R - 1 := by
  cases S with
  | nil => simp
  | cons a T =>
    have ha_lt : a < R := (goldenRatio_zpow_lt_iff).mp
      ((goldenRatio_zpow_le_bergmanSum_cons a T).trans_lt hR)
    rw [isBergmanRep_cons_iff] at hS
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hjT
    · omega
    · have := hS.1 j hjT; omega

private lemma sum_goldenRatio_neg_lt_of_forall_ge {S : List ℤ} (hS : IsBergmanRep S) {m : ℤ}
    (hm : ∀ j ∈ S, m ≤ j) : (S.map fun j : ℤ ↦ φ ^ (-j)).sum < φ ^ (-m + 1) := by
  induction S using List.reverseRecOn generalizing m with
  | nil => simp [zpow_pos Real.goldenRatio_pos]
  | append_singleton T a ih =>
    rw [isBergmanRep_def, List.pairwise_append] at hS
    have hT_rep : IsBergmanRep T := by rw [isBergmanRep_def]; exact hS.1
    have hTa : ∀ j ∈ T, a + 2 ≤ j := fun j hj ↦ hS.2.2 j hj a (List.mem_singleton.mpr rfl)
    have hT_lt := ih hT_rep hTa
    have hma : m ≤ a := hm a (by simp)
    rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hstep : (T.map fun j : ℤ ↦ φ ^ (-j)).sum + φ ^ (-a) < φ ^ (-a + 1) := by
      rw [show -(a + 2) + 1 = -a - 1 by omega] at hT_lt
      linarith [goldenRatio_zpow_add_pred (-a)]
    exact hstep.trans_le ((goldenRatio_zpow_le_iff).mpr (by omega))

/-- Conjugate sum upper bound `|bergmanConjSum S| < φ ^ (-m + 1)` when `∀ j ∈ S, m ≤ j`. -/
theorem abs_bergmanConjSum_lt_of_forall_ge {S : List ℤ} (hS : IsBergmanRep S) {m : ℤ}
    (hm : ∀ j ∈ S, m ≤ j) : |bergmanConjSum S| < φ ^ (-m + 1) := by
  have hle : |bergmanConjSum S| ≤ (S.map fun j : ℤ ↦ φ ^ (-j)).sum := by
    induction S with
    | nil => simp
    | cons a T ih =>
      rw [bergmanConjSum_cons, List.map_cons, List.sum_cons, ← abs_goldenConj_zpow a]
      exact (abs_add_le (ψ ^ a) (bergmanConjSum T)).trans
        (add_le_add (le_refl _) (ih hS.of_cons fun j hj ↦ hm j (List.mem_cons_of_mem _ hj)))
  exact hle.trans_lt (sum_goldenRatio_neg_lt_of_forall_ge hS hm)

private lemma goldenRatio_zpow_lt_abs_bergmanConjSum_append_singleton {T : List ℤ} {a : ℤ}
    (hS : IsBergmanRep (T ++ [a])) : φ ^ (-a - 2) < |bergmanConjSum (T ++ [a])| := by
  rw [isBergmanRep_def, List.pairwise_append] at hS
  have hT_rep : IsBergmanRep T := by rw [isBergmanRep_def]; exact hS.1
  have hTa : ∀ j ∈ T, a + 2 ≤ j := fun j hj ↦ hS.2.2 j hj a (List.mem_singleton.mpr rfl)
  have hT_abs := abs_bergmanConjSum_lt_of_forall_ge hT_rep hTa
  rw [show -(a + 2) + 1 = -a - 1 by omega] at hT_abs
  rw [bergmanConjSum_append, bergmanConjSum_cons, bergmanConjSum_nil, add_zero]
  have htri : |ψ ^ a| - |bergmanConjSum T| ≤ |bergmanConjSum T + ψ ^ a| := by
    have h := abs_sub_abs_le_abs_sub (ψ ^ a) (-bergmanConjSum T)
    simpa [abs_neg, add_comm, sub_neg_eq_add] using h
  rw [abs_goldenConj_zpow a] at htri
  have hid : φ ^ (-a) - φ ^ (-a - 1) = φ ^ (-a - 2) := by
    have := goldenRatio_zpow_add_pred (-a - 1)
    rw [show -a - 1 - 1 = -a - 2 by omega, show -a - 1 + 1 = -a by omega] at this
    linarith
  linarith

/-- Lower-bound consequence: if `|bergmanConjSum S| < φ ^ R`, every index in `S` is at least
`-R - 1`. -/
theorem forall_ge_of_abs_bergmanConjSum_lt {S : List ℤ} (hS : IsBergmanRep S) {R : ℤ}
    (hR : |bergmanConjSum S| < φ ^ R) : ∀ j ∈ S, -R - 1 ≤ j := by
  induction S using List.reverseRecOn with
  | nil => simp
  | append_singleton T a _ =>
    have hlt := (goldenRatio_zpow_lt_abs_bergmanConjSum_append_singleton hS).trans hR
    have ha : -a - 2 < R := (goldenRatio_zpow_lt_iff).mp hlt
    rw [isBergmanRep_def, List.pairwise_append] at hS
    intro j hj
    rcases List.mem_append.mp hj with hjT | hja
    · have := hS.2.2 j hjT a (List.mem_singleton.mpr rfl); omega
    · rw [List.mem_singleton.mp hja]; omega

/-- Uniqueness of Bergman `φ`-representations. -/
theorem IsBergmanRep.eq_of_bergmanSum_eq {S₁ S₂ : List ℤ} (h₁ : IsBergmanRep S₁)
    (h₂ : IsBergmanRep S₂) (hsum : bergmanSum S₁ = bergmanSum S₂) : S₁ = S₂ := by
  induction S₁ generalizing S₂ with
  | nil =>
    cases S₂ with
    | nil => rfl
    | cons b T₂ =>
      have hpos : 0 < bergmanSum (b :: T₂) :=
        lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos b) (goldenRatio_zpow_le_bergmanSum_cons b T₂)
      rw [← hsum, bergmanSum_nil] at hpos
      exact absurd hpos (lt_irrefl 0)
  | cons a T₁ ih =>
    cases S₂ with
    | nil =>
      have hpos : 0 < bergmanSum (a :: T₁) :=
        lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos a) (goldenRatio_zpow_le_bergmanSum_cons a T₁)
      rw [hsum, bergmanSum_nil] at hpos
      exact absurd hpos (lt_irrefl 0)
    | cons b T₂ =>
      rw [isBergmanRep_cons_iff] at h₁ h₂
      have ha_lo : φ ^ a ≤ bergmanSum (a :: T₁) := goldenRatio_zpow_le_bergmanSum_cons a T₁
      have hb_lo : φ ^ b ≤ bergmanSum (b :: T₂) := goldenRatio_zpow_le_bergmanSum_cons b T₂
      have ha_hi : bergmanSum (a :: T₁) < φ ^ (a + 1) := by
        rw [bergmanSum_cons]
        have hT := bergmanSum_lt_of_forall_le h₁.2 (k := a - 2)
          fun j hj ↦ by have := h₁.1 j hj; omega
        rw [show (a - 2) + 1 = a - 1 by omega] at hT
        linarith [goldenRatio_zpow_add_pred a]
      have hb_hi : bergmanSum (b :: T₂) < φ ^ (b + 1) := by
        rw [bergmanSum_cons]
        have hT := bergmanSum_lt_of_forall_le h₂.2 (k := b - 2)
          fun j hj ↦ by have := h₂.1 j hj; omega
        rw [show (b - 2) + 1 = b - 1 by omega] at hT
        linarith [goldenRatio_zpow_add_pred b]
      have hab : a = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : bergmanSum (a :: T₁) < bergmanSum (b :: T₂) :=
            ha_hi.trans_le (((goldenRatio_zpow_le_iff).mpr (by omega)).trans hb_lo)
          linarith
        · have : bergmanSum (b :: T₂) < bergmanSum (a :: T₁) :=
            hb_hi.trans_le (((goldenRatio_zpow_le_iff).mpr (by omega)).trans ha_lo)
          linarith
      subst hab
      rw [bergmanSum_cons, bergmanSum_cons] at hsum
      congr 1
      exact ih h₁.2 h₂.2 (add_left_cancel hsum)

private lemma norm_one_unit_eq_goldenRatio_zpow {u v : ℤ}
    (hpos : 0 < (u : ℝ) + (v : ℝ) * φ) (hnorm : |(u ^ 2 + u * v - v ^ 2 : ℤ)| = 1) :
    ∃ n : ℤ, (u : ℝ) + (v : ℝ) * φ = φ ^ n := by
  obtain ⟨n, hn_lo, hn_hi⟩ := exists_goldenRatio_zpow_sandwich hpos
  let a : ℤ := u * Int.fib (-n - 1) + v * Int.fib (-n)
  let b : ℤ := u * Int.fib (-n) + v * (Int.fib (-n - 1) + Int.fib (-n))
  have hmul_phi : ((u : ℝ) + (v : ℝ) * φ) * φ ^ (-n) = (a : ℝ) + (b : ℝ) * φ := by
    rw [goldenRatio_zpow_eq_fib (-n)]
    have hsq := Real.goldenRatio_sq
    dsimp [a, b]
    push_cast
    linear_combination (v : ℝ) * (Int.fib (-n) : ℝ) * hsq
  have hmul_psi : ((u : ℝ) + (v : ℝ) * ψ) * ψ ^ (-n) = (a : ℝ) + (b : ℝ) * ψ := by
    rw [goldenConj_zpow_eq_fib (-n)]
    have hsq := Real.goldenConj_sq
    dsimp [a, b]
    push_cast
    linear_combination (v : ℝ) * (Int.fib (-n) : ℝ) * hsq
  have hprod : ((a : ℝ) + (b : ℝ) * φ) * ((a : ℝ) + (b : ℝ) * ψ) =
      (((u : ℝ) + (v : ℝ) * φ) * ((u : ℝ) + (v : ℝ) * ψ)) * (φ * ψ) ^ (-n) := by
    rw [← hmul_phi, ← hmul_psi, mul_zpow]
    ring
  have hab_norm : |((a : ℝ) + (b : ℝ) * φ) * ((a : ℝ) + (b : ℝ) * ψ)| = 1 := by
    rw [hprod, abs_mul, norm_goldenRatio_mul_goldenConj, Real.goldenRatio_mul_goldenConj,
      abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
    exact_mod_cast hnorm
  have h1_le : 1 ≤ (a : ℝ) + (b : ℝ) * φ := by
    rw [← hmul_phi, zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (zpow_pos Real.goldenRatio_pos n),
      one_mul]
    exact hn_lo
  have h_lt_phi : (a : ℝ) + (b : ℝ) * φ < φ := by
    rw [← hmul_phi, zpow_neg, mul_inv_lt_iff₀ (zpow_pos Real.goldenRatio_pos n),
      ← zpow_one_add₀ Real.goldenRatio_ne_zero n, add_comm 1 n]
    exact hn_hi
  have hpsi_abs : |(a : ℝ) + (b : ℝ) * ψ| ≤ 1 := by
    rw [abs_mul] at hab_norm
    rw [abs_of_pos (by linarith)] at hab_norm
    have hdiv : |(a : ℝ) + (b : ℝ) * ψ| = 1 / ((a : ℝ) + (b : ℝ) * φ) :=
      eq_div_of_mul_eq (by linarith) (by linarith)
    rw [hdiv]
    exact div_le_one_of_le₀ h1_le (by linarith)
  have hpsi_bnd := abs_le.mp hpsi_abs
  have hdiff : (b : ℝ) * √5 = ((a : ℝ) + (b : ℝ) * φ) - ((a : ℝ) + (b : ℝ) * ψ) := by
    rw [← Real.goldenRatio_sub_goldenConj]; ring
  have hb_nonneg : 0 ≤ b := by
    by_contra! hb_neg
    have hb_real : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
    have hsq5 : (2 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hb_lt2 : b < 2 := by
    by_contra! hb_ge
    have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge
    have hsq5 : (2 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt_phi2 : φ < 2 := Real.goldenRatio_lt_two
    nlinarith
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with hb0 | hb1
  · rw [hb0] at h1_le h_lt_phi hmul_phi
    simp only [Int.cast_zero, zero_mul, add_zero] at h1_le h_lt_phi hmul_phi
    have ha_ge : 1 ≤ a := by exact_mod_cast h1_le
    have ha_lt2 : (a : ℝ) < 2 := h_lt_phi.trans Real.goldenRatio_lt_two
    have ha_lt : a < 2 := by exact_mod_cast ha_lt2
    have ha1 : a = 1 := by omega
    rw [ha1, Int.cast_one] at hmul_phi
    refine ⟨n, ?_⟩
    calc (u : ℝ) + (v : ℝ) * φ = (((u : ℝ) + (v : ℝ) * φ) * φ ^ (-n)) * φ ^ n := by
          rw [mul_assoc, ← zpow_add₀ Real.goldenRatio_ne_zero (-n) n, neg_add_cancel, zpow_zero,
            mul_one]
      _ = φ ^ n := by rw [hmul_phi, one_mul]
  · exfalso
    rw [hb1] at h1_le h_lt_phi
    simp only [Int.cast_one, one_mul] at h1_le h_lt_phi
    have ha_neg : a < 0 := by exact_mod_cast (by linarith : (a : ℝ) < 0)
    have ha_gt : (-1 : ℝ) < (a : ℝ) := by linarith [Real.goldenRatio_lt_two]
    have ha_gt_int : -1 < a := by exact_mod_cast ha_gt
    omega

/-- Existence of a valid Bergman `φ`-representation for every positive element of `ℤ[φ]`. -/
theorem exists_bergmanRep (u v : ℤ) (hpos : 0 < (u : ℝ) + (v : ℝ) * φ) :
    ∃ S : List ℤ, IsBergmanRep S ∧ bergmanSum S = (u : ℝ) + (v : ℝ) * φ := by
  let C : ℝ := |(u : ℝ) + (v : ℝ) * ψ|
  obtain ⟨m_nat, hm_nat⟩ := pow_unbounded_of_one_lt (C + φ) Real.one_lt_goldenRatio
  let M₀ : ℤ := -(m_nat : ℤ) - 1
  have hM₀_bnd : φ ^ (M₀ + 1) * (C + φ) < 1 := by
    rw [show M₀ + 1 = -(m_nat : ℤ) by dsimp [M₀]; omega, zpow_neg, zpow_natCast]
    exact (inv_mul_lt_iff₀ (pow_pos Real.goldenRatio_pos m_nat)).mpr (by linarith)
  have hstep : ∀ (N : ℕ) (S_acc : List ℤ) (u' v' k : ℤ),
      IsBergmanRep S_acc →
      (u : ℝ) + (v : ℝ) * φ - bergmanSum S_acc = (u' : ℝ) + (v' : ℝ) * φ →
      φ ^ k ≤ (u' : ℝ) + (v' : ℝ) * φ →
      (u' : ℝ) + (v' : ℝ) * φ < φ ^ (k + 1) →
      (∀ x ∈ S_acc, k + 2 ≤ x) →
      Int.toNat (k - M₀ + 1) ≤ N →
      ∃ S : List ℤ, IsBergmanRep S ∧ bergmanSum S = (u : ℝ) + (v : ℝ) * φ := by
    intro N
    induction N with
    | zero =>
      intro S_acc u' v' k hS_acc hrem hlo hhi hgap hN
      have hk_lt : k < M₀ := by omega
      let u'' : ℤ := u' - Int.fib (k - 1)
      let v'' : ℤ := v' - Int.fib k
      have hsum_k : (u' : ℝ) + (v' : ℝ) * φ - φ ^ k = (u'' : ℝ) + (v'' : ℝ) * φ := by
        rw [goldenRatio_zpow_eq_fib k]; dsimp [u'', v'']; push_cast; ring
      have hrem' : (u : ℝ) + (v : ℝ) * φ - bergmanSum (S_acc ++ [k]) =
          (u'' : ℝ) + (v'' : ℝ) * φ := by
        rw [bergmanSum_append, bergmanSum_cons, bergmanSum_nil, add_zero, sub_add_eq_sub_sub,
          hrem, hsum_k]
      have hnonneg' : 0 ≤ (u'' : ℝ) + (v'' : ℝ) * φ := by linarith
      have hS_app : IsBergmanRep (S_acc ++ [k]) :=
        hS_acc.append (isBergmanRep_singleton k) fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hy]; exact hgap x hx
      rcases eq_or_lt_of_le hnonneg' with hzero | hpos'
      · refine ⟨S_acc ++ [k], hS_app, ?_⟩
        linarith
      · have hlt_km1 : (u'' : ℝ) + (v'' : ℝ) * φ < φ ^ (k - 1) := by
          linarith [goldenRatio_zpow_add_pred k]
        let L := S_acc ++ [k]
        have hL_ge : ∀ x ∈ L, k ≤ x := fun x hx ↦ by
          rcases List.mem_append.mp hx with hxS | hxk
          · have := hgap x hxS; omega
          · rw [List.mem_singleton.mp hxk]
        have hL_conj : |bergmanConjSum L| < φ ^ (-k + 1) :=
          abs_bergmanConjSum_lt_of_forall_ge hS_app hL_ge
        have hconj_eq : bergmanConjSum L =
            ((u : ℝ) + (v : ℝ) * ψ) - ((u'' : ℝ) + (v'' : ℝ) * ψ) := by
          have hL_sum : bergmanSum L =
              ((L.map fun j ↦ Int.fib (j - 1)).sum : ℝ) +
                ((L.map fun j ↦ Int.fib j).sum : ℝ) * φ := by
            clear hL_conj hL_ge hS_app hlt_km1 hpos' hnonneg' hrem' hsum_k hrem hlo hhi hgap hN
            induction L with
            | nil => simp
            | cons a T ihL =>
              simp only [List.map_cons, List.sum_cons, bergmanSum_cons, ihL,
                goldenRatio_zpow_eq_fib a]
              push_cast; ring
          have hu_eq : (u : ℝ) + (v : ℝ) * φ =
              ((u'' + (L.map fun j ↦ Int.fib (j - 1)).sum : ℤ) : ℝ) +
                ((v'' + (L.map fun j ↦ Int.fib j).sum : ℤ) : ℝ) * φ := by
            have hu_eq' : (u : ℝ) + (v : ℝ) * φ =
                ((u'' : ℝ) + (v'' : ℝ) * φ) + bergmanSum L := by linarith [hrem']
            rw [hu_eq', hL_sum]
            push_cast
            ring
          obtain ⟨hu1, hv1⟩ := int_add_mul_goldenRatio_inj hu_eq
          have hL_csum : bergmanConjSum L =
              ((L.map fun j ↦ Int.fib (j - 1)).sum : ℝ) +
                ((L.map fun j ↦ Int.fib j).sum : ℝ) * ψ := by
            clear hu1 hv1 hu_eq hL_sum hL_conj hL_ge hS_app hlt_km1 hpos' hnonneg' hrem' hsum_k
              hrem hlo hhi hgap hN
            induction L with
            | nil => simp
            | cons a T ihL =>
              simp only [List.map_cons, List.sum_cons, bergmanConjSum_cons, ihL,
                goldenConj_zpow_eq_fib a]
              push_cast; ring
          rw [hL_csum]
          have hu_r : (u : ℝ) = (u'' : ℝ) + ((L.map fun j ↦ Int.fib (j - 1)).sum : ℝ) := by
            exact_mod_cast hu1
          have hv_r : (v : ℝ) = (v'' : ℝ) + ((L.map fun j ↦ Int.fib j).sum : ℝ) := by
            exact_mod_cast hv1
          rw [hu_r, hv_r]; ring
        have hconj_bnd : |(u'' : ℝ) + (v'' : ℝ) * ψ| < (C + φ) + φ ^ (-k + 1) := by
          have h1 : |(u'' : ℝ) + (v'' : ℝ) * ψ| ≤ C + |bergmanConjSum L| := by
            have heq : (u'' : ℝ) + (v'' : ℝ) * ψ =
                ((u : ℝ) + (v : ℝ) * ψ) - bergmanConjSum L := by linarith
            rw [heq]
            simpa [C] using abs_sub_le ((u : ℝ) + (v : ℝ) * ψ) 0 (bergmanConjSum L)
          have hphi_pos : 0 < φ := Real.goldenRatio_pos
          linarith
        have hprod_lt : ((u'' : ℝ) + (v'' : ℝ) * φ) * |(u'' : ℝ) + (v'' : ℝ) * ψ| < 2 := by
          have h1 : ((u'' : ℝ) + (v'' : ℝ) * φ) * |(u'' : ℝ) + (v'' : ℝ) * ψ| <
              φ ^ (k - 1) * ((C + φ) + φ ^ (-k + 1)) :=
            mul_lt_mul'' hlt_km1 hconj_bnd hpos'.le (abs_nonneg _)
          have h2 : φ ^ (k - 1) * ((C + φ) + φ ^ (-k + 1)) =
              φ ^ (k - 1) * (C + φ) + 1 := by
            rw [mul_add, ← zpow_add₀ Real.goldenRatio_ne_zero (k - 1) (-k + 1),
              show k - 1 + (-k + 1) = 0 by omega, zpow_zero]
          have h3 : φ ^ (k - 1) ≤ φ ^ (M₀ + 1) :=
            (goldenRatio_zpow_le_iff).mpr (by omega)
          have hCphi_nonneg : 0 ≤ C + φ := by
            have hC0 : 0 ≤ C := abs_nonneg _
            linarith [Real.goldenRatio_pos]
          have h4 : φ ^ (k - 1) * (C + φ) < 1 :=
            (mul_le_mul_of_nonneg_right h3 hCphi_nonneg).trans_lt hM₀_bnd
          linarith
        have hnz : u'' ≠ 0 ∨ v'' ≠ 0 := by
          by_contra! h0
          rw [h0.1, h0.2] at hpos'
          simp at hpos'
        have hnorm_pos : 0 < |(u'' ^ 2 + u'' * v'' - v'' ^ 2 : ℤ)| := by
          have := int_add_mul_goldenConj_ne_zero hnz
          have hne : ((u'' ^ 2 + u'' * v'' - v'' ^ 2 : ℤ) : ℝ) ≠ 0 := by
            rw [← norm_goldenRatio_mul_goldenConj]
            exact mul_ne_zero hpos'.ne' this
          exact abs_pos.mpr (by exact_mod_cast hne)
        have hnorm_lt : |((u'' ^ 2 + u'' * v'' - v'' ^ 2 : ℤ) : ℝ)| < 2 := by
          rw [← norm_goldenRatio_mul_goldenConj, abs_mul, abs_of_pos hpos']
          exact hprod_lt
        have hnorm_lt_int : |(u'' ^ 2 + u'' * v'' - v'' ^ 2 : ℤ)| < 2 := by
          rw [← Int.cast_lt (R := ℝ), Int.cast_abs]
          exact hnorm_lt
        have hnorm_one : |(u'' ^ 2 + u'' * v'' - v'' ^ 2 : ℤ)| = 1 := by omega
        obtain ⟨n, hn⟩ := norm_one_unit_eq_goldenRatio_zpow hpos' hnorm_one
        have hn_lt : n < k - 1 := (goldenRatio_zpow_lt_iff).mp (hn ▸ hlt_km1)
        refine ⟨L ++ [n], hS_app.append (isBergmanRep_singleton n) (fun x hx y hy ↦ by
          rw [List.mem_singleton.mp hy]; have := hL_ge x hx; omega), ?_⟩
        rw [bergmanSum_append, bergmanSum_cons, bergmanSum_nil, add_zero]
        linarith [hrem', hn]
    | succ N ih =>
      intro S_acc u' v' k hS_acc hrem hlo hhi hgap hN
      by_cases hk : k < M₀
      · exact ih S_acc u' v' k hS_acc hrem hlo hhi hgap (by omega)
      · have hk_ge : M₀ ≤ k := by omega
        let u'' : ℤ := u' - Int.fib (k - 1)
        let v'' : ℤ := v' - Int.fib k
        have hsum_k : (u' : ℝ) + (v' : ℝ) * φ - φ ^ k = (u'' : ℝ) + (v'' : ℝ) * φ := by
          rw [goldenRatio_zpow_eq_fib k]; dsimp [u'', v'']; push_cast; ring
        have hrem' : (u : ℝ) + (v : ℝ) * φ - bergmanSum (S_acc ++ [k]) =
            (u'' : ℝ) + (v'' : ℝ) * φ := by
          rw [bergmanSum_append, bergmanSum_cons, bergmanSum_nil, add_zero, sub_add_eq_sub_sub,
            hrem, hsum_k]
        have hnonneg' : 0 ≤ (u'' : ℝ) + (v'' : ℝ) * φ := by linarith
        have hS_app : IsBergmanRep (S_acc ++ [k]) :=
          hS_acc.append (isBergmanRep_singleton k) fun x hx y hy ↦ by
            rw [List.mem_singleton.mp hy]; exact hgap x hx
        rcases eq_or_lt_of_le hnonneg' with hzero | hpos'
        · refine ⟨S_acc ++ [k], hS_app, ?_⟩
          linarith
        · have hlt_km1 : (u'' : ℝ) + (v'' : ℝ) * φ < φ ^ (k - 1) := by
            linarith [goldenRatio_zpow_add_pred k]
          obtain ⟨k', hk'_lo, hk'_hi⟩ := exists_goldenRatio_zpow_sandwich hpos'
          have hk'_lt : k' < k - 1 :=
            (goldenRatio_zpow_lt_iff).mp (hk'_lo.trans_lt hlt_km1)
          have hgap' : ∀ x ∈ S_acc ++ [k], k' + 2 ≤ x := fun x hx ↦ by
            rcases List.mem_append.mp hx with hxS | hxk
            · have := hgap x hxS; omega
            · rw [List.mem_singleton.mp hxk]; omega
          exact ih (S_acc ++ [k]) u'' v'' k' hS_app hrem' hk'_lo hk'_hi hgap' (by omega)
  obtain ⟨k₀, hk₀_lo, hk₀_hi⟩ := exists_goldenRatio_zpow_sandwich hpos
  exact hstep (Int.toNat (k₀ - M₀ + 1)) [] u v k₀ isBergmanRep_nil (by simp)
    hk₀_lo hk₀_hi (by simp) le_rfl

/-! ## Shift-to-Fibonacci and Zeckendorf Bridges -/

private lemma bergmanSum_fib_decomp (S : List ℤ) :
    bergmanSum S =
      ((S.map fun j ↦ Int.fib (j - 1)).sum : ℝ) +
        ((S.map fun j ↦ Int.fib j).sum : ℝ) * φ := by
  induction S with
  | nil => simp
  | cons a T ih =>
    simp only [List.map_cons, List.sum_cons, bergmanSum_cons, ih, goldenRatio_zpow_eq_fib a]
    push_cast; ring

private lemma bergmanConjSum_fib_decomp (S : List ℤ) :
    bergmanConjSum S =
      ((S.map fun j ↦ Int.fib (j - 1)).sum : ℝ) +
        ((S.map fun j ↦ Int.fib j).sum : ℝ) * ψ := by
  induction S with
  | nil => simp
  | cons a T ih =>
    simp only [List.map_cons, List.sum_cons, bergmanConjSum_cons, ih, goldenConj_zpow_eq_fib a]
    push_cast; ring

/-- If `bergmanSum S = u + v * φ` for `u, v : ℤ`, then `bergmanConjSum S = u + v * ψ`. -/
theorem bergmanConjSum_eq_of_bergmanSum_eq {S : List ℤ} {u v : ℤ}
    (h : bergmanSum S = (u : ℝ) + (v : ℝ) * φ) :
    bergmanConjSum S = (u : ℝ) + (v : ℝ) * ψ := by
  rw [bergmanSum_fib_decomp] at h
  obtain ⟨hu, hv⟩ := int_add_mul_goldenRatio_inj h
  rw [bergmanConjSum_fib_decomp, hu, hv]

/-- Exact Binet shift formula for `∑ j ∈ S, Int.fib (M + j)` when `bergmanSum S = u + v * φ`. -/
theorem sum_intFib_shift_of_bergmanSum_eq {S : List ℤ} {u v : ℤ}
    (h : bergmanSum S = (u : ℝ) + (v : ℝ) * φ) (M : ℤ) :
    ((S.map fun j ↦ Int.fib (M + j)).sum : ℝ) =
      (φ ^ M * ((u : ℝ) + (v : ℝ) * φ) - ψ ^ M * ((u : ℝ) + (v : ℝ) * ψ)) / √5 := by
  have hconj := bergmanConjSum_eq_of_bergmanSum_eq h
  have hsum : ∀ T : List ℤ, ((T.map fun j ↦ Int.fib (M + j)).sum : ℝ) =
      (φ ^ M * bergmanSum T - ψ ^ M * bergmanConjSum T) / √5 := fun T ↦ by
    induction T with
    | nil => simp
    | cons a T' ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, bergmanSum_cons,
        bergmanConjSum_cons, Real.coe_intFib_eq (M + a),
        zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
      rw [ih]
      ring
  rw [hsum S, h, hconj]

/-- Exact Lucas identity `∑ j ∈ S, Int.fib (M + j) = A * zlucas M` when
`bergmanSum S = A * √5`. -/
theorem sum_intFib_shift_of_bergmanSum_eq_mul_sqrt5 {S : List ℤ} {A : ℤ}
    (h : bergmanSum S = (A : ℝ) * √5) (M : ℤ) :
    (S.map fun j ↦ Int.fib (M + j)).sum = A * zlucas M := by
  have hsqrt5 : √5 = (-1 : ℤ) + (2 : ℤ) * φ := by
    rw [← Real.goldenRatio_sub_goldenConj, ← Real.one_sub_goldenConj]
    push_cast; ring
  have hrep : bergmanSum S = ((-A : ℤ) : ℝ) + ((2 * A : ℤ) : ℝ) * φ := by
    rw [h, hsqrt5]; push_cast; ring
  have hreal := sum_intFib_shift_of_bergmanSum_eq hrep M
  have hsq5 : (√5 : ℝ) ≠ 0 := by positivity
  have hphi_eq : ((-A : ℤ) : ℝ) + ((2 * A : ℤ) : ℝ) * φ = (A : ℝ) * √5 := by
    rw [hsqrt5]; push_cast; ring
  have hpsi_eq : ((-A : ℤ) : ℝ) + ((2 * A : ℤ) : ℝ) * ψ = -((A : ℝ) * √5) := by
    have hnsqrt5 : -√5 = (-1 : ℤ) + (2 : ℤ) * ψ := by
      rw [← Real.goldenRatio_sub_goldenConj, ← Real.one_sub_goldenRatio]
      push_cast; ring
    calc ((-A : ℤ) : ℝ) + ((2 * A : ℤ) : ℝ) * ψ = (A : ℝ) * ((-1 : ℤ) + (2 : ℤ) * ψ) := by
          push_cast; ring
      _ = (A : ℝ) * (-√5) := by rw [hnsqrt5]
      _ = -((A : ℝ) * √5) := by ring
  rw [hphi_eq, hpsi_eq] at hreal
  have hlhs : ((S.map fun j ↦ Int.fib (M + j)).sum : ℝ) = ((A * zlucas M : ℤ) : ℝ) := by
    rw [hreal, Int.cast_mul, coe_zlucas_eq]
    field_simp [hsq5]
    ring
  exact_mod_cast hlhs

/-- Shifting a Bergman representation `S` by `M` so all entries are `≥ 2` yields a valid
Zeckendorf representation. -/
theorem isZeckendorfRep_shift_of_isBergmanRep {S : List ℤ} (hS : IsBergmanRep S) (M : ℤ)
    (hge : ∀ j ∈ S, 2 ≤ M + j) : (S.map fun j ↦ (M + j).toNat).IsZeckendorfRep := by
  induction S with
  | nil => simp
  | cons a T ih =>
    rw [isBergmanRep_cons_iff] at hS
    have ha2 : 2 ≤ (M + a).toNat := by
      have := hge a List.mem_cons_self; omega
    have hT_rep : (T.map fun j ↦ (M + j).toNat).IsZeckendorfRep :=
      ih hS.2 fun j hj ↦ hge j (List.mem_cons_of_mem a hj)
    rw [List.map_cons, List.isZeckendorfRep_cons_iff]
    refine ⟨ha2, ?_, hT_rep⟩
    intro b hb
    cases T with
    | nil => simp at hb
    | cons c T' =>
      simp only [List.map_cons, List.head?_cons, Option.mem_some_iff] at hb
      subst hb
      have hc_le : c + 2 ≤ a := hS.1 c List.mem_cons_self
      have hc2 : 2 ≤ M + c := hge c (List.mem_cons_of_mem a List.mem_cons_self)
      omega

/-- Exact Zeckendorf representation of `A * Nat.lucas M` from the Bergman representation of
`A * √5`. -/
theorem zeckendorf_shift_sum_of_isBergmanRep {S : List ℤ} (hS : IsBergmanRep S) {A : ℕ}
    (hsum : bergmanSum S = (A : ℝ) * √5) (M : ℕ) (hge : ∀ j ∈ S, 2 ≤ (M : ℤ) + j) :
    Nat.zeckendorf (A * Nat.lucas M) = S.map fun j ↦ ((M : ℤ) + j).toNat := by
  have hrep := isZeckendorfRep_shift_of_isBergmanRep hS (M : ℤ) hge
  have hz_aux : ∀ T : List ℤ, (∀ j ∈ T, 2 ≤ (M : ℤ) + j) →
      (((T.map fun j ↦ ((M : ℤ) + j).toNat).map Nat.fib).sum : ℤ) =
        (T.map fun j ↦ Int.fib ((M : ℤ) + j)).sum := fun T hT ↦ by
    induction T with
    | nil => simp
    | cons a T' ih =>
      have ha : 0 ≤ (M : ℤ) + a := by have := hT a List.mem_cons_self; omega
      have hfib_eq : (Nat.fib ((M : ℤ) + a).toNat : ℤ) = Int.fib ((M : ℤ) + a) := by
        rw [← Int.fib_natCast, Int.toNat_of_nonneg ha]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, hfib_eq,
        ih fun j hj ↦ hT j (List.mem_cons_of_mem a hj)]
  have hfib_sum : ((S.map fun j ↦ ((M : ℤ) + j).toNat).map Nat.fib).sum = A * Nat.lucas M := by
    have hz := hz_aux S hge
    have hmul := sum_intFib_shift_of_bergmanSum_eq_mul_sqrt5 (A := (A : ℤ))
      (by exact_mod_cast hsum) (M : ℤ)
    rw [zlucas_natCast] at hmul
    exact_mod_cast hz.trans hmul
  rw [← hfib_sum]
  exact Nat.zeckendorf_sum_fib hrep

/-! ## Parity-Flipping Bergman Representations for `1 ± d * φ ^ t` -/

private lemma sum_range_goldenRatio_neg_two_mul (r : ℕ) :
    ((List.range r).map fun i : ℕ ↦ φ ^ (-2 * ((i : ℤ) + 1))).sum =
      φ ^ (-1 : ℤ) - φ ^ (-(2 * (r : ℤ) + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih]
    have hrel := goldenRatio_zpow_add_pred (-2 * ((r : ℤ) + 1))
    rw [show -2 * ((r : ℤ) + 1) + 1 = -(2 * (r : ℤ) + 1) by omega,
      show -2 * ((r : ℤ) + 1) - 1 = -(2 * ((r : ℤ) + 1) + 1) by omega] at hrel
    push_cast
    linarith

/-- For any `d ≥ 1`, sufficiently negative odd shifts `t₁ = -(2 * K + 1)` and `t₂ = t₁ + 2` give
positive `(1 - d * φ ^ tᵢ) * √5` whose Bergman representations differ in length by exactly `1`. -/
theorem exists_bergmanRep_one_sub_mul_sqrt5_diff {d : ℕ} (hd : 1 ≤ d) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let t₁ : ℤ := -(2 * (K : ℤ) + 1)
      let t₂ : ℤ := t₁ + 2
      ∃ B₁ B₂ : List ℤ, IsBergmanRep B₁ ∧ IsBergmanRep B₂ ∧
        bergmanSum B₁ = (1 - (d : ℝ) * φ ^ t₁) * √5 ∧
        bergmanSum B₂ = (1 - (d : ℝ) * φ ^ t₂) * √5 ∧
        B₁.length = B₂.length + 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((d : ℝ) * √5) Real.one_lt_goldenRatio
  let M : ℕ := m + 2
  have hM_lt : (d : ℝ) * √5 * φ ^ (-(2 * (M : ℤ) + 1)) < φ ^ (-3 : ℤ) := by
    have hpow : (d : ℝ) * √5 < φ ^ (2 * (M : ℤ) - 2) := by
      have hm_le : (m : ℤ) ≤ 2 * (M : ℤ) - 2 := by dsimp [M]; omega
      have h1 : (d : ℝ) * √5 < φ ^ (m : ℤ) := by simpa [zpow_natCast] using hm
      exact h1.trans_le ((goldenRatio_zpow_le_iff).mpr hm_le)
    rw [show (-3 : ℤ) = (2 * (M : ℤ) - 2) + (-(2 * (M : ℤ) + 1)) by omega,
      zpow_add₀ Real.goldenRatio_ne_zero]
    exact mul_lt_mul_of_pos_right hpow (zpow_pos Real.goldenRatio_pos _)
  have hR₀_pos : 0 < φ ^ (-1 : ℤ) - (d : ℝ) * √5 * φ ^ (-(2 * (M : ℤ) + 1)) := by
    have h2 : φ ^ (-2 : ℤ) < φ ^ (-1 : ℤ) - (d : ℝ) * √5 * φ ^ (-(2 * (M : ℤ) + 1)) := by
      have := goldenRatio_zpow_add_pred (-1)
      rw [show (-1 : ℤ) - 1 = -2 by omega, show (-1 : ℤ) + 1 = 0 by omega] at this
      have h3 := goldenRatio_zpow_add_pred (-2)
      rw [show (-2 : ℤ) - 1 = -3 by omega, show (-2 : ℤ) + 1 = -1 by omega] at h3
      linarith
    exact (zpow_pos Real.goldenRatio_pos (-2)).trans h2
  have hR₀_int : ∃ u₀ v₀ : ℤ,
      φ ^ (-1 : ℤ) - (d : ℝ) * √5 * φ ^ (-(2 * (M : ℤ) + 1)) = (u₀ : ℝ) + (v₀ : ℝ) * φ := by
    have hsqrt5 : √5 = (-1 : ℤ) + (2 : ℤ) * φ := by
      rw [← Real.goldenRatio_sub_goldenConj, ← Real.one_sub_goldenConj]
      push_cast; ring
    rw [goldenRatio_zpow_eq_fib (-1), goldenRatio_zpow_eq_fib (-(2 * (M : ℤ) + 1)), hsqrt5]
    let a := Int.fib (-(2 * (M : ℤ) + 1) - 1)
    let b := Int.fib (-(2 * (M : ℤ) + 1))
    let p : ℤ := -a + 2 * b
    let q : ℤ := 2 * a + b
    refine ⟨Int.fib (-2) - (d : ℤ) * p, Int.fib (-1) - (d : ℤ) * q, ?_⟩
    have hsq := Real.goldenRatio_sq
    dsimp [p, q, a, b]
    push_cast
    linear_combination -2 * ((d : ℝ) * (Int.fib (-(2 * (M : ℤ) + 1)) : ℝ)) * hsq
  rcases hR₀_int with ⟨u₀, v₀, hR₀_eq⟩
  obtain ⟨S₀, hS₀_rep, hS₀_sum⟩ := exists_bergmanRep u₀ v₀ (hR₀_eq ▸ hR₀_pos)
  rw [← hR₀_eq] at hS₀_sum
  have hS₀_lt : bergmanSum S₀ < φ ^ (-1 : ℤ) := by
    have hpos_term : 0 < (d : ℝ) * √5 * φ ^ (-(2 * (M : ℤ) + 1)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hsq5_pos : (0 : ℝ) < √5 := by positivity
      exact mul_pos (mul_pos hd_pos hsq5_pos) (zpow_pos Real.goldenRatio_pos _)
    linarith
  have hS₀_le : ∀ j ∈ S₀, j ≤ -2 := by
    intro j hj
    have := forall_le_of_bergmanSum_lt hS₀_rep hS₀_lt j hj
    omega
  refine ⟨M + 2, by dsimp [M]; omega, fun K hK ↦ ?_⟩
  let build : ℕ → List ℤ := fun r ↦
    1 :: ((List.range r).map (fun i : ℕ ↦ -2 * ((i : ℤ) + 1))) ++ S₀.map (· - 2 * (r : ℤ))
  have hbuild_rep : ∀ r : ℕ, 1 ≤ r → IsBergmanRep (build r) := fun r hr ↦ by
    let P := 1 :: (List.range r).map (fun i : ℕ ↦ -2 * ((i : ℤ) + 1))
    have hP_tail : IsBergmanRep ((List.range r).map (fun i : ℕ ↦ -2 * ((i : ℤ) + 1))) := by
      rw [isBergmanRep_def, List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h ↦ by omega
    have hP_rep : IsBergmanRep P := by
      rw [isBergmanRep_cons_iff]
      refine ⟨fun b hb ↦ ?_, hP_tail⟩
      rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
      omega
    have hS₀_shift : IsBergmanRep (S₀.map (· - 2 * (r : ℤ))) := by
      simpa [sub_eq_add_neg] using hS₀_rep.map_add (-2 * (r : ℤ))
    refine hP_rep.append hS₀_shift fun a ha b hb ↦ ?_
    rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
    have hj2 := hS₀_le j hj
    rcases List.mem_cons.mp ha with rfl | haP
    · omega
    · rcases List.mem_map.mp haP with ⟨i, hi, rfl⟩
      have hi_lt : i < r := List.mem_range.mp hi
      omega
  have hbuild_sum : ∀ r : ℕ,
      bergmanSum (build r) = (1 - (d : ℝ) * φ ^ (-(2 * ((r + M : ℕ) : ℤ) + 1))) * √5 := fun r ↦ by
    rw [bergmanSum_append, bergmanSum_cons]
    have hS₀_shift_sum : bergmanSum (S₀.map (· - 2 * (r : ℤ))) =
        φ ^ (-2 * (r : ℤ)) * bergmanSum S₀ := by
      simpa [sub_eq_add_neg] using bergmanSum_map_add S₀ (-2 * (r : ℤ))
    have hrange_sum :
        bergmanSum ((List.range r).map fun i : ℕ ↦ -2 * ((i : ℤ) + 1)) =
          φ ^ (-1 : ℤ) - φ ^ (-(2 * (r : ℤ) + 1)) := by
      simpa [bergmanSum_def, List.map_map, Function.comp_def] using
        sum_range_goldenRatio_neg_two_mul r
    have hadd_1 : φ ^ (1 : ℤ) + φ ^ (-1 : ℤ) = √5 := by
      rw [zpow_one, zpow_neg, zpow_one, Real.inv_goldenRatio, ← Real.goldenRatio_sub_goldenConj]
      ring
    rw [hS₀_shift_sum, hrange_sum, hS₀_sum]
    have hpow1 : φ ^ (-2 * (r : ℤ)) * φ ^ (-1 : ℤ) = φ ^ (-(2 * (r : ℤ) + 1)) := by
      rw [← zpow_add₀ Real.goldenRatio_ne_zero]; ring_nf
    have hpow2 : φ ^ (-2 * (r : ℤ)) * φ ^ (-(2 * (M : ℤ) + 1)) =
        φ ^ (-(2 * ((r + M : ℕ) : ℤ) + 1)) := by
      rw [← zpow_add₀ Real.goldenRatio_ne_zero]; push_cast; ring_nf
    calc φ ^ (1 : ℤ) + (φ ^ (-1 : ℤ) - φ ^ (-(2 * (r : ℤ) + 1))) +
          φ ^ (-2 * (r : ℤ)) * (φ ^ (-1 : ℤ) - (d : ℝ) * √5 * φ ^ (-(2 * (M : ℤ) + 1)))
        = (φ ^ (1 : ℤ) + φ ^ (-1 : ℤ)) - φ ^ (-(2 * (r : ℤ) + 1)) +
            φ ^ (-2 * (r : ℤ)) * φ ^ (-1 : ℤ) -
            (d : ℝ) * √5 * (φ ^ (-2 * (r : ℤ)) * φ ^ (-(2 * (M : ℤ) + 1))) := by ring
      _ = √5 - (d : ℝ) * √5 * φ ^ (-(2 * ((r + M : ℕ) : ℤ) + 1)) := by
          rw [hadd_1, hpow1, hpow2]; ring
      _ = (1 - (d : ℝ) * φ ^ (-(2 * ((r + M : ℕ) : ℤ) + 1))) * √5 := by ring
  let r₁ := K - M
  let r₂ := K - 1 - M
  have hr₁_eq : r₁ + M = K := by omega
  have hr₂_eq : -(2 * ((r₂ + M : ℕ) : ℤ) + 1) = -(2 * (K : ℤ) + 1) + 2 := by
    have : r₂ + M = K - 1 := by omega
    rw [this]; push_cast [show 1 ≤ K by omega]; ring
  refine ⟨build r₁, build r₂, hbuild_rep r₁ (by omega), hbuild_rep r₂ (by omega), ?_, ?_, ?_⟩
  · simpa [hr₁_eq] using hbuild_sum r₁
  · have h2 := hbuild_sum r₂
    rw [hr₂_eq] at h2
    exact h2
  · dsimp [build]
    simp only [List.length_append, List.length_map, List.length_range]
    omega

private lemma decompose_bottom_gap_two_run : ∀ (S : List ℤ), IsBergmanRep S → S ≠ [] →
    ∃ (U : List ℤ) (a : ℤ) (L : ℕ), 1 ≤ L ∧
      S = U ++ (List.range L).reverse.map (fun i : ℕ ↦ a + 2 * (i : ℤ)) ∧
      (∀ u ∈ U, a + 2 * (L : ℤ) + 1 ≤ u) := by
  intro S
  induction S using List.reverseRecOn with
  | nil => intro _ h; exact absurd rfl h
  | append_singleton T a ih =>
    intro hS _
    rw [isBergmanRep_def, List.pairwise_append] at hS
    have hT_rep : IsBergmanRep T := by rw [isBergmanRep_def]; exact hS.1
    have hTa : ∀ u ∈ T, a + 2 ≤ u := fun u hu ↦ hS.2.2 u hu a (List.mem_singleton.mpr rfl)
    rcases eq_or_ne T [] with rfl | hT_ne
    · refine ⟨[], a, 1, le_rfl, ?_, by simp⟩
      simp
    · obtain ⟨U', a', L', hL', hTeq, hU'⟩ := ih hT_rep hT_ne
      have ha'_in : a' ∈ T := by
        rw [hTeq]
        refine List.mem_append.mpr (Or.inr ?_)
        refine List.mem_map.mpr ⟨0, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), by simp⟩
      have ha'_ge : a + 2 ≤ a' := hTa a' ha'_in
      by_cases heq : a' = a + 2
      · refine ⟨U', a, L' + 1, by omega, ?_, ?_⟩
        · rw [hTeq, heq, List.append_assoc]
          congr 1
          calc (List.range L').reverse.map (fun i : ℕ ↦ a + 2 + 2 * (i : ℤ)) ++ [a]
              = (List.range L').reverse.map (fun i : ℕ ↦ a + 2 * ((i + 1 : ℕ) : ℤ)) ++ [a] := by
                congr 1; refine List.map_congr_left fun i _ ↦ ?_; push_cast; ring
            _ = (List.map (· + 1) (List.range L')).reverse.map (fun i : ℕ ↦ a + 2 * (i : ℤ)) ++
                  [a] := by
                rw [← List.map_reverse, List.map_map]; rfl
            _ = ((List.map (· + 1) (List.range L')).reverse ++ [0]).map
                  (fun i : ℕ ↦ a + 2 * (i : ℤ)) := by
                simp
            _ = (0 :: List.map (· + 1) (List.range L')).reverse.map
                  (fun i : ℕ ↦ a + 2 * (i : ℤ)) := by
                rw [List.reverse_cons]
            _ = (List.range (L' + 1)).reverse.map (fun i : ℕ ↦ a + 2 * (i : ℤ)) := by
                rw [← List.range_succ_eq_map]
        · intro u hu
          have := hU' u hu
          push_cast; omega
      · refine ⟨T, a, 1, le_rfl, ?_, fun u hu ↦ ?_⟩
        · simp
        · rw [hTeq, List.mem_append] at hu
          rcases hu with huU' | huR
          · have := hU' u huU'; omega
          · rcases List.mem_map.mp huR with ⟨i, _, rfl⟩
            omega

private lemma goldenRatio_add_sum_even_run (L : ℕ) :
    φ + ((List.range L).reverse.map fun i : ℕ ↦ φ ^ (2 * (i : ℤ) + 2)).sum =
      φ ^ (2 * (L : ℤ) + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.sum_cons, add_left_comm, ih]
    have h := goldenRatio_zpow_add_pred (2 * (L : ℤ) + 2)
    rw [show 2 * (L : ℤ) + 2 - 1 = 2 * (L : ℤ) + 1 by omega,
      show 2 * (L : ℤ) + 2 + 1 = 2 * ((L + 1 : ℕ) : ℤ) + 1 by push_cast; omega] at h
    linarith

private lemma goldenRatio_sq_add_sum_odd_run {L : ℕ} (hL : 1 ≤ L) :
    φ ^ (2 : ℤ) + (((List.range L).reverse.dropLast).map fun i : ℕ ↦ φ ^ (2 * (i : ℤ) + 1)).sum =
      φ ^ (2 * (L : ℤ)) := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases eq_or_ne L 0 with rfl | hL0
    · simp
    · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
      have hne : (List.range L).reverse ≠ [] := by
        simp [Nat.ne_of_gt hL1]
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.dropLast_cons_of_ne_nil hne, List.map_cons, List.sum_cons, add_left_comm, ih hL1]
      have h := goldenRatio_zpow_add_pred (2 * (L : ℤ) + 1)
      rw [show 2 * (L : ℤ) + 1 - 1 = 2 * (L : ℤ) by omega,
        show 2 * (L : ℤ) + 1 + 1 = 2 * ((L + 1 : ℕ) : ℤ) by push_cast; omega] at h
      linarith

private lemma mem_le_sum_natAbs (l : List ℤ) {j : ℤ} (hj : j ∈ l) :
    j ≤ (l.map fun x ↦ (x.natAbs : ℤ)).sum ∧
      -(l.map fun x ↦ (x.natAbs : ℤ)).sum ≤ j := by
  have hsum_nn : ∀ r : List ℤ, 0 ≤ (r.map fun x ↦ (x.natAbs : ℤ)).sum := fun r ↦
    List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact Int.natCast_nonneg _
  induction l with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with rfl | hj'
    · have := hsum_nn xs; omega
    · have := ih hj'; omega

private lemma mul_list_sum_real (c : ℝ) (l : List ℝ) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

/-- For any `d ≥ 1`, there exist `t₀ < tstar` of the same parity (`2 ∣ (tstar - t₀)`) such that
the Bergman representations of `(1 + d * φ ^ t₀) * √5` and `(1 + d * φ ^ tstar) * √5` have
opposite-parity lengths. -/
theorem exists_bergmanRep_one_add_mul_sqrt5_parity {d : ℕ} (hd : 1 ≤ d) :
    ∃ t₀ tstar : ℤ, t₀ < tstar ∧ 2 ∣ (tstar - t₀) ∧
      ∃ B₀ Bstar : List ℤ, IsBergmanRep B₀ ∧ IsBergmanRep Bstar ∧
        bergmanSum B₀ = (1 + (d : ℝ) * φ ^ t₀) * √5 ∧
        bergmanSum Bstar = (1 + (d : ℝ) * φ ^ tstar) * √5 ∧
        (B₀.length + Bstar.length) % 2 = 1 := by
  have hd_pos : 0 < (d : ℝ) * √5 := mul_pos (by exact_mod_cast hd) (by positivity)
  have hd_int : (d : ℝ) * √5 = ((-d : ℤ) : ℝ) + ((2 * d : ℤ) : ℝ) * φ := by
    rw [← Real.goldenRatio_sub_goldenConj, ← Real.one_sub_goldenConj]
    push_cast; ring
  obtain ⟨Td, hTd_rep, hTd_sum⟩ := exists_bergmanRep (-d) (2 * d) (hd_int ▸ hd_pos)
  rw [← hd_int] at hTd_sum
  have hTd_ne : Td ≠ [] := by
    rintro rfl; simp only [bergmanSum_nil] at hTd_sum; linarith
  obtain ⟨U, a, L, hL_pos, hTd_eq, hU_ge⟩ := decompose_bottom_gap_two_run Td hTd_rep hTd_ne
  have hU_rep : IsBergmanRep U := by
    rw [hTd_eq, isBergmanRep_def, List.pairwise_append] at hTd_rep
    rw [isBergmanRep_def]; exact hTd_rep.1
  let sumAbs : ℤ := (Td.map fun j ↦ (j.natAbs : ℤ)).sum
  have hmem_le_sumAbs : ∀ j ∈ Td, j ≤ sumAbs ∧ -sumAbs ≤ j := fun j hj ↦
    mem_le_sum_natAbs Td hj
  have ha_in : a ∈ Td := by
    rw [hTd_eq]
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨0, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), by simp⟩))
  have ha_bnd := hmem_le_sumAbs a ha_in
  have hadd_1 : φ + φ ^ (-1 : ℤ) = √5 := by
    rw [zpow_neg, zpow_one, Real.inv_goldenRatio, ← Real.goldenRatio_sub_goldenConj]
    ring
  let mkB₀ : ℤ → List ℤ := fun t₀ ↦ [1, -1] ++ Td.map (· + t₀)
  have hmkB₀ : ∀ t₀ : ℤ, (∀ j ∈ Td, t₀ + j ≤ -3) →
      IsBergmanRep (mkB₀ t₀) ∧ bergmanSum (mkB₀ t₀) = (1 + (d : ℝ) * φ ^ t₀) * √5 ∧
        (mkB₀ t₀).length = Td.length + 2 := fun t₀ ht₀ ↦ by
    refine ⟨?_, ?_, ?_⟩
    · have h1m1 : IsBergmanRep [1, -1] := by
        rw [isBergmanRep_cons_iff]
        exact ⟨fun b hb ↦ by rw [List.mem_singleton.mp hb]; omega, isBergmanRep_singleton (-1)⟩
      refine h1m1.append (hTd_rep.map_add t₀) fun x hx y hy ↦ ?_
      rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
      have := ht₀ j hj
      rcases List.mem_cons.mp hx with rfl | hx1
      · omega
      · rw [List.mem_singleton.mp hx1]; omega
    · rw [bergmanSum_append, bergmanSum_cons, bergmanSum_cons, bergmanSum_nil, add_zero,
        zpow_one, hadd_1, bergmanSum_map_add, hTd_sum]
      ring
    · simp [mkB₀]
  have hTd_len : Td.length = U.length + L := by
    rw [hTd_eq, List.length_append, List.length_map, List.length_reverse, List.length_range]
  by_cases hL_odd : L % 2 = 1
  · let tstar : ℤ := 2 - a
    let t₀ : ℤ := tstar - 2 * (sumAbs + 10)
    have ht₀_lt : t₀ < tstar := by dsimp [t₀]; omega
    have ht₀_dvd : 2 ∣ (tstar - t₀) := ⟨sumAbs + 10, by dsimp [t₀]; ring⟩
    have ht₀_bnd : ∀ j ∈ Td, t₀ + j ≤ -3 := fun j hj ↦ by
      have hj_bnd := hmem_le_sumAbs j hj
      dsimp [t₀, tstar]; omega
    obtain ⟨hB₀_rep, hB₀_sum, hB₀_len⟩ := hmkB₀ t₀ ht₀_bnd
    let Bstar : List ℤ := U.map (· + tstar) ++ [2 * (L : ℤ) + 1, -1]
    have hBstar_rep : IsBergmanRep Bstar := by
      have htail : IsBergmanRep [2 * (L : ℤ) + 1, -1] := by
        rw [isBergmanRep_cons_iff]
        exact ⟨fun b hb ↦ by rw [List.mem_singleton.mp hb]; omega, isBergmanRep_singleton (-1)⟩
      refine (hU_rep.map_add tstar).append htail fun x hx y hy ↦ ?_
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have hu_ge := hU_ge u hu
      rcases List.mem_cons.mp hy with rfl | hy1
      · dsimp [tstar]; omega
      · rw [List.mem_singleton.mp hy1]; dsimp [tstar]; omega
    have hBstar_sum : bergmanSum Bstar = (1 + (d : ℝ) * φ ^ tstar) * √5 := by
      have hTd_split : (d : ℝ) * √5 = bergmanSum U +
          bergmanSum ((List.range L).reverse.map fun i : ℕ ↦ a + 2 * (i : ℤ)) := by
        rw [← hTd_sum, hTd_eq, bergmanSum_append]
      have hshift_run : φ ^ tstar *
          bergmanSum ((List.range L).reverse.map fun i : ℕ ↦ a + 2 * (i : ℤ)) =
          ((List.range L).reverse.map fun i : ℕ ↦ φ ^ (2 * (i : ℤ) + 2)).sum := by
        rw [bergmanSum_def, mul_list_sum_real, List.map_map, List.map_map]
        congr 1; refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply]
        rw [← zpow_add₀ Real.goldenRatio_ne_zero, show tstar + (a + 2 * (i : ℤ)) =
          2 * (i : ℤ) + 2 by dsimp [tstar]; omega]
      rw [bergmanSum_append, bergmanSum_map_add, bergmanSum_cons, bergmanSum_cons,
        bergmanSum_nil, add_zero, show (1 + (d : ℝ) * φ ^ tstar) * √5 =
          √5 + φ ^ tstar * ((d : ℝ) * √5) by ring, hTd_split, mul_add, hshift_run, ← hadd_1]
      linarith [goldenRatio_add_sum_even_run L]
    have hBstar_len : Bstar.length = U.length + 2 := by simp [Bstar]
    refine ⟨t₀, tstar, ht₀_lt, ht₀_dvd, mkB₀ t₀, Bstar, hB₀_rep, hBstar_rep,
      hB₀_sum, hBstar_sum, ?_⟩
    rw [hB₀_len, hBstar_len, hTd_len]
    omega
  · have hL_even : L % 2 = 0 := by omega
    have hL2 : 2 ≤ L := by omega
    let tstar : ℤ := 1 - a
    let t₀ : ℤ := tstar - 2 * (sumAbs + 10)
    have ht₀_lt : t₀ < tstar := by dsimp [t₀]; omega
    have ht₀_dvd : 2 ∣ (tstar - t₀) := ⟨sumAbs + 10, by dsimp [t₀]; ring⟩
    have ht₀_bnd : ∀ j ∈ Td, t₀ + j ≤ -3 := fun j hj ↦ by
      have hj_bnd := hmem_le_sumAbs j hj
      dsimp [t₀, tstar]; omega
    obtain ⟨hB₀_rep, hB₀_sum, hB₀_len⟩ := hmkB₀ t₀ ht₀_bnd
    let Bstar : List ℤ := U.map (· + tstar) ++ [2 * (L : ℤ), 0, -3]
    have hBstar_rep : IsBergmanRep Bstar := by
      have htail : IsBergmanRep [2 * (L : ℤ), 0, -3] := by
        rw [isBergmanRep_cons_iff, isBergmanRep_cons_iff]
        refine ⟨fun b hb ↦ ?_, ⟨fun b hb ↦ by rw [List.mem_singleton.mp hb]; omega,
          isBergmanRep_singleton (-3)⟩⟩
        rcases List.mem_cons.mp hb with rfl | hb1
        · omega
        · rw [List.mem_singleton.mp hb1]; omega
      refine (hU_rep.map_add tstar).append htail fun x hx y hy ↦ ?_
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have hu_ge := hU_ge u hu
      rcases List.mem_cons.mp hy with rfl | hy1
      · dsimp [tstar]; omega
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · dsimp [tstar]; omega
        · rw [List.mem_singleton.mp hy2]; dsimp [tstar]; omega
    have hBstar_sum : bergmanSum Bstar = (1 + (d : ℝ) * φ ^ tstar) * √5 := by
      have hTd_split : (d : ℝ) * √5 = bergmanSum U +
          bergmanSum ((List.range L).reverse.map fun i : ℕ ↦ a + 2 * (i : ℤ)) := by
        rw [← hTd_sum, hTd_eq, bergmanSum_append]
      have hshift_run : φ ^ tstar *
          bergmanSum ((List.range L).reverse.map fun i : ℕ ↦ a + 2 * (i : ℤ)) =
          ((List.range L).reverse.map fun i : ℕ ↦ φ ^ (2 * (i : ℤ) + 1)).sum := by
        rw [bergmanSum_def, mul_list_sum_real, List.map_map, List.map_map]
        congr 1; refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply]
        rw [← zpow_add₀ Real.goldenRatio_ne_zero, show tstar + (a + 2 * (i : ℤ)) =
          2 * (i : ℤ) + 1 by dsimp [tstar]; omega]
      have hrange_split :
          ((List.range L).reverse.map fun i : ℕ ↦ φ ^ (2 * (i : ℤ) + 1)).sum =
            (((List.range L).reverse.dropLast).map fun i : ℕ ↦ φ ^ (2 * (i : ℤ) + 1)).sum +
              φ := by
        have hL_eq : L = (L - 1) + 1 := by omega
        have hdrop : (List.range L).reverse = (List.range L).reverse.dropLast ++ [0] := by
          rw [hL_eq, List.range_succ_eq_map, List.reverse_cons, List.dropLast_concat]
        conv_lhs => rw [hdrop, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        simp
      have h2phi : φ ^ (-1 : ℤ) + (φ + φ) =
          φ ^ (2 : ℤ) + φ ^ (0 : ℤ) + φ ^ (-3 : ℤ) := by
        have hsq := Real.goldenRatio_sq
        have hinv : φ ^ (-1 : ℤ) = φ - 1 := by
          rw [zpow_neg, zpow_one, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring
        have hm3 : φ ^ (-3 : ℤ) = 2 * φ - 3 := by
          have h1 := goldenRatio_zpow_add_pred (-2)
          rw [show (-2 : ℤ) - 1 = -3 by omega, show (-2 : ℤ) + 1 = -1 by omega] at h1
          have h2 := goldenRatio_zpow_add_pred (-1)
          rw [show (-1 : ℤ) - 1 = -2 by omega, show (-1 : ℤ) + 1 = 0 by omega] at h2
          rw [zpow_zero] at h2
          linarith
        rw [zpow_zero, show φ ^ (2 : ℤ) = φ ^ 2 by norm_cast, hsq, hinv, hm3]
        ring
      rw [bergmanSum_append, bergmanSum_map_add, bergmanSum_cons, bergmanSum_cons,
        bergmanSum_cons, bergmanSum_nil, add_zero, show (1 + (d : ℝ) * φ ^ tstar) * √5 =
          √5 + φ ^ tstar * ((d : ℝ) * √5) by ring, hTd_split, mul_add, hshift_run, hrange_split,
        ← hadd_1]
      linarith [goldenRatio_sq_add_sum_odd_run (L := L) (by omega), h2phi]
    have hBstar_len : Bstar.length = U.length + 3 := by simp [Bstar]
    refine ⟨t₀, tstar, ht₀_lt, ht₀_dvd, mkB₀ t₀, Bstar, hB₀_rep, hBstar_rep,
      hB₀_sum, hBstar_sum, ?_⟩
    rw [hB₀_len, hBstar_len, hTd_len]
    omega

/-! ## Lucas, Fibonacci, and Zeckendorf Index Bounds -/

/-- Monotonicity of `Nat.lucas` on indices `≥ 1`. -/
theorem lucas_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.lucas a ≤ Nat.lucas b :=
  Nat.lucas_strictMonoOn.monotoneOn ha (ha.trans hab) hab

/-- Upper bound `Nat.lucas n ≤ 2 * φ ^ n` for every `n : ℕ`. -/
theorem lucas_le_two_mul_goldenRatio_pow (n : ℕ) : (Nat.lucas n : ℝ) ≤ 2 * φ ^ n := by
  rw [coe_lucas_eq]
  have h2 : |ψ ^ n| = φ ^ (-(n : ℤ)) := by
    simpa [zpow_natCast] using abs_goldenConj_zpow (n : ℤ)
  have h3 : φ ^ (-(n : ℤ)) ≤ φ ^ (n : ℤ) := (goldenRatio_zpow_le_iff).mpr (by omega)
  linarith [le_abs_self (ψ ^ n), zpow_natCast φ n]

/-- Lower bound `φ ^ n / 2 ≤ Nat.lucas n` for every `n : ℕ`. -/
theorem goldenRatio_pow_div_two_le_lucas (n : ℕ) : φ ^ n / 2 ≤ (Nat.lucas n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.lucas_zero]; norm_num
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp only [pow_one, Nat.lucas_one, Nat.cast_one]
      linarith [Real.goldenRatio_lt_two]
    · rw [coe_lucas_eq]
      have habs : |ψ ^ n| ≤ φ ^ (-2 : ℤ) := by
        simpa [zpow_natCast] using (abs_goldenConj_zpow (n : ℤ)).le.trans
          ((goldenRatio_zpow_le_iff (a := -(n : ℤ)) (b := -2)).mpr (by omega))
      have hphi_ge : φ ^ (2 : ℤ) ≤ φ ^ n := by
        simpa [zpow_natCast] using (goldenRatio_zpow_le_iff (a := 2) (b := n)).mpr (by omega)
      have hsq : φ ^ (2 : ℤ) = φ + 1 := by
        rw [show φ ^ (2 : ℤ) = φ ^ 2 by norm_cast, Real.goldenRatio_sq]
      have hinv2 : φ ^ (-2 : ℤ) = 2 - φ := by
        have h := goldenRatio_zpow_add_pred (-1)
        rw [show (-1 : ℤ) - 1 = -2 by omega, show (-1 : ℤ) + 1 = 0 by omega, zpow_zero,
          zpow_neg, zpow_one, Real.inv_goldenRatio, ← Real.one_sub_goldenConj] at h
        linarith
      have hsq5 : (2 : ℝ) < √5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hphi : φ = (1 + √5) / 2 := rfl
      linarith [(abs_le.mp habs).1]

/-- Growth bound `Nat.lucas (n + a) ≤ 3 ^ a * Nat.lucas n` for `1 ≤ n`. -/
theorem lucas_add_le_three_pow_mul {n a : ℕ} (hn : 1 ≤ n) :
    Nat.lucas (n + a) ≤ 3 ^ a * Nat.lucas n := by
  have hstep : ∀ m : ℕ, 1 ≤ m → Nat.lucas (m + 1) ≤ 3 * Nat.lucas m := fun m hm ↦ by
    rcases m with _ | _ | m
    · omega
    · rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl,
        Nat.lucas_two, Nat.lucas_one]
    · rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, Nat.lucas_add_two]
      have := lucas_le_of_le (by omega) (by omega : m + 1 ≤ m + 1 + 1)
      omega
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (hstep (n + a) (by omega)).trans (Nat.mul_le_mul_left 3 ih)

/-- Lower bound `φ ^ n ≤ 3 * Nat.fib n` for `1 ≤ n`. -/
theorem goldenRatio_pow_le_three_mul_fib {n : ℕ} (hn : 1 ≤ n) :
    φ ^ n ≤ 3 * (Nat.fib n : ℝ) := by
  have hsucc : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
    rcases n with _ | _ | n
    · omega
    · decide
    · rw [show n + 1 + 1 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two]
      have := Nat.fib_mono (by omega : n + 1 ≤ n + 1 + 1)
      omega
  have h2 : (Nat.fib (n + 2) : ℝ) ≤ 3 * (Nat.fib n : ℝ) := by
    exact_mod_cast (by rw [Nat.fib_add_two]; omega : Nat.fib (n + 2) ≤ 3 * Nat.fib n)
  linarith [goldenRatio_pow_le_fib_add_two n]

/-- Every Zeckendorf index of `x < Nat.fib B` is strictly less than `B`. -/
theorem mem_zeckendorf_lt_of_lt_fib {x B : ℕ} (hx : x < Nat.fib B) :
    ∀ b ∈ x.zeckendorf, b < B := by
  intro b hb
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [Nat.zeckendorf_zero] at hb; simp at hb
  · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hlt : x.greatestFib < B := Nat.greatestFib_lt.mpr hx
    have hmem_le : b ≤ x.greatestFib := by
      rw [Nat.zeckendorf_of_pos hpos] at hb
      rcases List.mem_cons.mp hb with rfl | htail
      · exact le_rfl
      · have hrep := Nat.isZeckendorfRep_zeckendorf x
        rw [Nat.zeckendorf_of_pos hpos] at hrep
        exact (List.pairwise_cons.mp hrep.pairwise_gt).1 b htail |>.le
    omega

/-- Existence and index bounds for the Bergman representation of `A * √5` when
`1 ≤ A` and `A * √5 < φ ^ B`. -/
theorem exists_bergmanRep_nat_mul_sqrt5 {A : ℕ} {B : ℤ} (hA : 1 ≤ A)
    (hB : (A : ℝ) * √5 < φ ^ B) :
    ∃ S : List ℤ, IsBergmanRep S ∧ bergmanSum S = (A : ℝ) * √5 ∧
      ∀ j ∈ S, -B - 1 ≤ j ∧ j ≤ B - 1 := by
  have hpos : (0 : ℝ) < (A : ℝ) * √5 := mul_pos (by exact_mod_cast hA) (by positivity)
  have hid : (A : ℝ) * √5 = ((-(A : ℤ) : ℤ) : ℝ) + ((2 * (A : ℤ) : ℤ) : ℝ) * φ := by
    rw [← Real.goldenRatio_sub_goldenConj, ← Real.one_sub_goldenConj]; push_cast; ring
  obtain ⟨S, hS_rep, hS_sum⟩ := exists_bergmanRep (-(A : ℤ)) (2 * (A : ℤ)) (hid ▸ hpos)
  have hS_conj : bergmanConjSum S = -((A : ℝ) * √5) := by
    have hc := bergmanConjSum_eq_of_bergmanSum_eq hS_sum
    rw [hc, ← Real.goldenRatio_sub_goldenConj, ← Real.one_sub_goldenRatio]; push_cast; ring
  rw [← hid] at hS_sum
  exact ⟨S, hS_rep, hS_sum, fun j hj ↦
    ⟨forall_ge_of_abs_bergmanConjSum_lt hS_rep (by rwa [hS_conj, abs_neg, abs_of_pos hpos]) j hj,
     forall_le_of_bergmanSum_lt hS_rep (hS_sum.symm ▸ hB) j hj⟩⟩

end Papers.arxiv_2309_12769
