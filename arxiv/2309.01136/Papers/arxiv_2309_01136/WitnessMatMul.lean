module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Lingas, Mia Persson, "$(\min,+)$
   Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences",
   arXiv:2309.01136, https://arxiv.org/abs/2309.01136, DOI:
   https://doi.org/10.1016/j.tcs.2025.115158. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_01136/README.md.
-/

public import Papers.arxiv_2309_01136.FFTConvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fact 1: Extreme-Witness Boolean Matrix Product via Rectangular BMM (`arXiv:2309.01136`)

This module formalizes Fact 1 (`\label{fac: minwit}`, Czumaj–Kowaluk–Lingas 2007) as used in
Sections 2–3 of Lingas and Persson (`arXiv:2309.01136`): `minWitnessMatViaRectBMM` and
`maxWitnessMatViaRectBMM` reduce minimum and maximum witness Boolean matrix multiplication to
rectangular Boolean matrix multiplication in $O(n^{2+\lambda})$ total operations whenever
rectangular $(n \times n^\lambda) \times (n^\lambda \times n)$ Boolean matrix multiplication runs
in $O(n^{1+2\lambda})$ time ($\lambda \ge 1/2$, e.g. $\lambda = 0.569$).

## Main definitions

* `rectBoolMatMul`, `blockSliceCols`, `blockSliceRows`: rectangular Boolean matrix product and
  width-`ℓ` block slicing.
* `minWitnessMatViaRectBMM`, `maxWitnessMatViaRectBMM`: Czumaj–Kowaluk–Lingas block reductions
  for minimum and maximum witnesses.

## Main results

* `eval_minWitnessMatViaRectBMM`, `eval_maxWitnessMatViaRectBMM`: exact witness correctness.
* `cost_minWitnessMatViaRectBMM_le_rpow`, `cost_maxWitnessMatViaRectBMM_le_rpow`:
  $O(n^{2+\lambda})$ total-operation bounds.
-/

public section

namespace Papers.arxiv_2309_01136

open Cslib Cslib.FreeM Cslib.Query

/-- Rectangular Boolean matrix product of an `n × ℓ` and an `ℓ × n` Boolean matrix. -/
def rectBoolMatMul {n ℓ : ℕ} (A : Matrix (Fin n) (Fin ℓ) Bool)
    (B : Matrix (Fin ℓ) (Fin n) Bool) : Matrix (Fin n) (Fin n) Bool :=
  Matrix.of fun i j => decide (∃ t : Fin ℓ, A i t = true ∧ B t j = true)

/-- Extract block `b` of width `ℓ` from columns of `A : Matrix (Fin n) (Fin n) Bool`. -/
def blockSliceCols {n : ℕ} (ℓ b : ℕ) (A : Matrix (Fin n) (Fin n) Bool) :
    Matrix (Fin n) (Fin ℓ) Bool :=
  Matrix.of fun i t => if h : b * ℓ + t.1 < n then A i ⟨b * ℓ + t.1, h⟩ else false

/-- Extract block `b` of height `ℓ` from rows of `B : Matrix (Fin n) (Fin n) Bool`. -/
def blockSliceRows {n : ℕ} (ℓ b : ℕ) (B : Matrix (Fin n) (Fin n) Bool) :
    Matrix (Fin ℓ) (Fin n) Bool :=
  Matrix.of fun t j => if h : b * ℓ + t.1 < n then B ⟨b * ℓ + t.1, h⟩ j else false

/-- Entrywise characterization of `rectBoolMatMul`. -/
theorem rectBoolMatMul_eq_true_iff {n ℓ : ℕ} (A : Matrix (Fin n) (Fin ℓ) Bool)
    (B : Matrix (Fin ℓ) (Fin n) Bool) (i j : Fin n) :
    rectBoolMatMul A B i j = true ↔ ∃ t : Fin ℓ, A i t = true ∧ B t j = true := by
  simp [rectBoolMatMul]

/-- Entrywise characterization of `blockSliceCols`. -/
@[simp]
theorem blockSliceCols_apply {n : ℕ} (ℓ b : ℕ) (A : Matrix (Fin n) (Fin n) Bool)
    (i : Fin n) (t : Fin ℓ) :
    blockSliceCols ℓ b A i t = if h : b * ℓ + t.1 < n then A i ⟨b * ℓ + t.1, h⟩ else false := by
  rfl

/-- Entrywise characterization of `blockSliceRows`. -/
@[simp]
theorem blockSliceRows_apply {n : ℕ} (ℓ b : ℕ) (B : Matrix (Fin n) (Fin n) Bool)
    (t : Fin ℓ) (j : Fin n) :
    blockSliceRows ℓ b B t j = if h : b * ℓ + t.1 < n then B ⟨b * ℓ + t.1, h⟩ j else false := by
  rfl

/-- **Fact 1 (minimum witness reduction, Czumaj–Kowaluk–Lingas 2007)**: reduces `n × n`
minimum-witness Boolean matrix product to `blockCount n ℓ` rectangular `(n × ℓ) × (ℓ × n)`
Boolean matrix products plus `O(n² (blockCount n ℓ + ℓ))` elementary steps. -/
def minWitnessMatViaRectBMM {Q : Type → Type} {n : ℕ} (ℓ : ℕ) (tick : FreeM Q Unit)
    (rectBMM : Matrix (Fin n) (Fin ℓ) Bool → Matrix (Fin ℓ) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool))
    (A B : Matrix (Fin n) (Fin n) Bool) : FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n))) := do
  let g := blockCount n ℓ
  let D ← tabulate g fun b => rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)
  tabulateMatrix n fun i j => do
    let bi ← foldFinM g
      (fun b cur => do
        tick
        pure (if cur.isNone && D b i j then some b else cur))
      none
    match bi with
    | none => pure none
    | some b => scanBlockMinQ tick ℓ b.1 fun k => A i k && B k j

/-- **Fact 1 (maximum witness reduction, Czumaj–Kowaluk–Lingas 2007)**. -/
def maxWitnessMatViaRectBMM {Q : Type → Type} {n : ℕ} (ℓ : ℕ) (tick : FreeM Q Unit)
    (rectBMM : Matrix (Fin n) (Fin ℓ) Bool → Matrix (Fin ℓ) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool))
    (A B : Matrix (Fin n) (Fin n) Bool) : FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n))) := do
  let g := blockCount n ℓ
  let D ← tabulate g fun b => rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)
  tabulateMatrix n fun i j => do
    let bi ← foldFinM g
      (fun b cur => do
        tick
        pure (if cur.isNone && D b.rev i j then some b.rev else cur))
      none
    match bi with
    | none => pure none
    | some b => scanBlockMaxQ tick ℓ b.1 fun k => A i k && B k j

/-- Correctness of `minWitnessMatViaRectBMM`. -/
theorem eval_minWitnessMatViaRectBMM {Q : Type → Type} {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {rectBMM : Matrix (Fin n) (Fin ℓ) Bool → Matrix (Fin ℓ) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hrect : ∀ X Y, (rectBMM X Y).eval oracle = rectBoolMatMul X Y)
    (A B : Matrix (Fin n) (Fin n) Bool) :
    IsMinMatWitnessMatrix A B ((minWitnessMatViaRectBMM ℓ tick rectBMM A B).eval oracle) := by
  intro i j
  have hn : 0 < n := by have := i.2; omega
  set g := blockCount n ℓ
  have hcov : n ≤ g * ℓ := le_blockCount_mul hn hℓ
  have heval_ij : (minWitnessMatViaRectBMM ℓ tick rectBMM A B).eval oracle i j =
      match firstSomeFin (fun b : Fin g =>
          rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j) with
      | none => none
      | some b =>
        (firstSomeFin fun t : Fin ℓ =>
          if h : b.1 * ℓ + t.1 < n then A i ⟨b.1 * ℓ + t.1, h⟩ && B ⟨b.1 * ℓ + t.1, h⟩ j
          else false).bind
          (fun t => if h : b.1 * ℓ + t.1 < n then some ⟨b.1 * ℓ + t.1, h⟩ else none) := by
    simp only [minWitnessMatViaRectBMM, FreeM.eval_bind, eval_tabulate, eval_tabulateMatrix,
      Matrix.of_apply, hrect]
    rw [eval_foldFinM oracle g _ _
      (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) none, foldFin_firstSome]
    cases firstSomeFin (fun b : Fin g =>
        rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j) with
    | none => rfl
    | some b => exact eval_scanBlockMinQ oracle tick ℓ b.1 _
  rw [heval_ij]
  constructor
  · constructor
    · intro hnone k hkwit
      let b : Fin g := ⟨k.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le k.2 hcov)⟩
      let t : Fin ℓ := ⟨k.1 % ℓ, Nat.mod_lt k.1 hℓ⟩
      have hidx : b.1 * ℓ + t.1 = k.1 := by
        simp only [b, t]; have := Nat.div_add_mod' k.1 ℓ; omega
      have hb_hit :
          rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j = true := by
        rw [rectBoolMatMul_eq_true_iff]
        have hlt : b.1 * ℓ + t.1 < n := hidx ▸ k.2
        have hfin : (⟨b.1 * ℓ + t.1, hlt⟩ : Fin n) = k := Fin.ext hidx
        exact ⟨t, by simp [hlt, hfin, hkwit.1], by simp [hlt, hfin, hkwit.2]⟩
      cases hf : firstSomeFin (fun b : Fin g =>
          rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j) with
      | none =>
        have := (firstSomeFin_eq_none_iff _).mp hf b
        rw [hb_hit] at this; exact Bool.noConfusion this
      | some b₀ =>
        rw [hf] at hnone
        dsimp only at hnone
        obtain ⟨hb₀, _⟩ := firstSomeFin_eq_some_spec hf
        rw [rectBoolMatMul_eq_true_iff] at hb₀
        obtain ⟨t₀, ht₀A, ht₀B⟩ := hb₀
        simp only [blockSliceCols_apply, blockSliceRows_apply] at ht₀A ht₀B
        by_cases hlt₀ : b₀.1 * ℓ + t₀.1 < n
        · simp only [hlt₀, ↓reduceDIte] at ht₀A ht₀B
          have hpt₀ : (if h : b₀.1 * ℓ + t₀.1 < n then
              A i ⟨b₀.1 * ℓ + t₀.1, h⟩ && B ⟨b₀.1 * ℓ + t₀.1, h⟩ j else false) = true := by
            simp [hlt₀, ht₀A, ht₀B]
          cases hft : firstSomeFin (fun t : Fin ℓ =>
              if h : b₀.1 * ℓ + t.1 < n then
                A i ⟨b₀.1 * ℓ + t.1, h⟩ && B ⟨b₀.1 * ℓ + t.1, h⟩ j
              else false) with
          | none =>
            have := (firstSomeFin_eq_none_iff _).mp hft t₀
            rw [hpt₀] at this; exact Bool.noConfusion this
          | some t₁ =>
            rw [hft, Option.bind_some] at hnone
            obtain ⟨ht₁, _⟩ := firstSomeFin_eq_some_spec hft
            by_cases hlt₁ : b₀.1 * ℓ + t₁.1 < n
            · simp [hlt₁] at hnone
            · simp [hlt₁] at ht₁
        · simp [hlt₀] at ht₀A
    · intro hno
      have hfalse : ∀ b : Fin g,
          rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j = false := by
        intro b
        rw [Bool.eq_false_iff, ne_eq, rectBoolMatMul_eq_true_iff]
        rintro ⟨t, htA, htB⟩
        simp only [blockSliceCols_apply, blockSliceRows_apply] at htA htB
        by_cases hlt : b.1 * ℓ + t.1 < n
        · simp only [hlt, ↓reduceDIte] at htA htB
          exact hno ⟨b.1 * ℓ + t.1, hlt⟩ ⟨htA, htB⟩
        · simp [hlt] at htA
      rw [(firstSomeFin_eq_none_iff _).mpr hfalse]
  · intro k hsome
    cases hf : firstSomeFin (fun b : Fin g =>
        rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j) with
    | none => rw [hf] at hsome; cases hsome
    | some b =>
      rw [hf] at hsome
      dsimp only at hsome
      obtain ⟨_, hmin_b⟩ := firstSomeFin_eq_some_spec hf
      simp only [Option.bind_eq_some_iff] at hsome
      obtain ⟨t, hft, htsome⟩ := hsome
      obtain ⟨hpt, hmin_t⟩ := firstSomeFin_eq_some_spec hft
      by_cases hlt : b.1 * ℓ + t.1 < n
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at htsome
        subst htsome
        simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at hpt
        refine ⟨hpt, fun k' hk' => ?_⟩
        let b' : Fin g := ⟨k'.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le k'.2 hcov)⟩
        let t' : Fin ℓ := ⟨k'.1 % ℓ, Nat.mod_lt k'.1 hℓ⟩
        have hidx' : b'.1 * ℓ + t'.1 = k'.1 := by
          simp only [b', t']; have := Nat.div_add_mod' k'.1 ℓ; omega
        have hb'_hit : rectBoolMatMul (blockSliceCols ℓ b'.1 A) (blockSliceRows ℓ b'.1 B) i j =
            true := by
          rw [rectBoolMatMul_eq_true_iff]
          have hlt' : b'.1 * ℓ + t'.1 < n := hidx' ▸ k'.2
          have hfin' : (⟨b'.1 * ℓ + t'.1, hlt'⟩ : Fin n) = k' := Fin.ext hidx'
          exact ⟨t', by simp [hlt', hfin', hk'.1], by simp [hlt', hfin', hk'.2]⟩
        have hble : b ≤ b' := hmin_b b' hb'_hit
        rcases eq_or_lt_of_le hble with heq | hltb
        · have hbeq : b'.1 = b.1 := congrArg Fin.val heq.symm
          have hidx'' : b.1 * ℓ + t'.1 = k'.1 := hbeq ▸ hidx'
          have hpt' : (if h : b.1 * ℓ + t'.1 < n then
              A i ⟨b.1 * ℓ + t'.1, h⟩ && B ⟨b.1 * ℓ + t'.1, h⟩ j else false) = true := by
            have hlt' : b.1 * ℓ + t'.1 < n := hidx'' ▸ k'.2
            simp [hlt', show (⟨b.1 * ℓ + t'.1, hlt'⟩ : Fin n) = k' from Fin.ext hidx'',
              hk'.1, hk'.2]
          have htle : t ≤ t' := hmin_t t' hpt'
          simp only [Fin.le_def] at htle ⊢
          omega
        · have h1 : b.1 + 1 ≤ b'.1 := hltb
          have h2 : (b.1 + 1) * ℓ ≤ k'.1 :=
            le_trans (Nat.mul_le_mul_right ℓ h1) (Nat.div_mul_le_self k'.1 ℓ)
          simp only [Fin.le_def]
          have : t.1 < ℓ := t.2
          nlinarith
      · simp [hlt] at htsome

/-- Correctness of `maxWitnessMatViaRectBMM`. -/
theorem eval_maxWitnessMatViaRectBMM {Q : Type → Type} {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {rectBMM : Matrix (Fin n) (Fin ℓ) Bool → Matrix (Fin ℓ) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hrect : ∀ X Y, (rectBMM X Y).eval oracle = rectBoolMatMul X Y)
    (A B : Matrix (Fin n) (Fin n) Bool) :
    IsMaxMatWitnessMatrix A B ((maxWitnessMatViaRectBMM ℓ tick rectBMM A B).eval oracle) := by
  intro i j
  have hn : 0 < n := by have := i.2; omega
  set g := blockCount n ℓ
  have hcov : n ≤ g * ℓ := le_blockCount_mul hn hℓ
  have heval_ij : (maxWitnessMatViaRectBMM ℓ tick rectBMM A B).eval oracle i j =
      match lastSomeFin (fun b : Fin g =>
          rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j) with
      | none => none
      | some b =>
        (lastSomeFin fun t : Fin ℓ =>
          if h : b.1 * ℓ + t.1 < n then A i ⟨b.1 * ℓ + t.1, h⟩ && B ⟨b.1 * ℓ + t.1, h⟩ j
          else false).bind
          (fun t => if h : b.1 * ℓ + t.1 < n then some ⟨b.1 * ℓ + t.1, h⟩ else none) := by
    simp only [maxWitnessMatViaRectBMM, FreeM.eval_bind, eval_tabulate, eval_tabulateMatrix,
      Matrix.of_apply, hrect]
    rw [eval_foldFinM oracle g _ _
      (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) none,
      foldFin_lastSome (fun b : Fin g =>
        rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j)]
    cases lastSomeFin (fun b : Fin g =>
        rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j) with
    | none => rfl
    | some b => exact eval_scanBlockMaxQ oracle tick ℓ b.1 _
  rw [heval_ij]
  constructor
  · constructor
    · intro hnone k hkwit
      let b : Fin g := ⟨k.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le k.2 hcov)⟩
      let t : Fin ℓ := ⟨k.1 % ℓ, Nat.mod_lt k.1 hℓ⟩
      have hidx : b.1 * ℓ + t.1 = k.1 := by
        simp only [b, t]; have := Nat.div_add_mod' k.1 ℓ; omega
      have hb_hit :
          rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j = true := by
        rw [rectBoolMatMul_eq_true_iff]
        have hlt : b.1 * ℓ + t.1 < n := hidx ▸ k.2
        have hfin : (⟨b.1 * ℓ + t.1, hlt⟩ : Fin n) = k := Fin.ext hidx
        exact ⟨t, by simp [hlt, hfin, hkwit.1], by simp [hlt, hfin, hkwit.2]⟩
      cases hf : lastSomeFin (fun b : Fin g =>
          rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j) with
      | none =>
        have := (lastSomeFin_eq_none_iff _).mp hf b
        rw [hb_hit] at this; exact Bool.noConfusion this
      | some b₀ =>
        rw [hf] at hnone
        dsimp only at hnone
        obtain ⟨hb₀, _⟩ := lastSomeFin_eq_some_spec hf
        rw [rectBoolMatMul_eq_true_iff] at hb₀
        obtain ⟨t₀, ht₀A, ht₀B⟩ := hb₀
        simp only [blockSliceCols_apply, blockSliceRows_apply] at ht₀A ht₀B
        by_cases hlt₀ : b₀.1 * ℓ + t₀.1 < n
        · simp only [hlt₀, ↓reduceDIte] at ht₀A ht₀B
          have hpt₀ : (if h : b₀.1 * ℓ + t₀.1 < n then
              A i ⟨b₀.1 * ℓ + t₀.1, h⟩ && B ⟨b₀.1 * ℓ + t₀.1, h⟩ j else false) = true := by
            simp [hlt₀, ht₀A, ht₀B]
          cases hft : lastSomeFin (fun t : Fin ℓ =>
              if h : b₀.1 * ℓ + t.1 < n then
                A i ⟨b₀.1 * ℓ + t.1, h⟩ && B ⟨b₀.1 * ℓ + t.1, h⟩ j
              else false) with
          | none =>
            have := (lastSomeFin_eq_none_iff _).mp hft t₀
            rw [hpt₀] at this; exact Bool.noConfusion this
          | some t₁ =>
            rw [hft, Option.bind_some] at hnone
            obtain ⟨ht₁, _⟩ := lastSomeFin_eq_some_spec hft
            by_cases hlt₁ : b₀.1 * ℓ + t₁.1 < n
            · simp [hlt₁] at hnone
            · simp [hlt₁] at ht₁
        · simp [hlt₀] at ht₀A
    · intro hno
      have hfalse : ∀ b : Fin g,
          rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j = false := by
        intro b
        rw [Bool.eq_false_iff, ne_eq, rectBoolMatMul_eq_true_iff]
        rintro ⟨t, htA, htB⟩
        simp only [blockSliceCols_apply, blockSliceRows_apply] at htA htB
        by_cases hlt : b.1 * ℓ + t.1 < n
        · simp only [hlt, ↓reduceDIte] at htA htB
          exact hno ⟨b.1 * ℓ + t.1, hlt⟩ ⟨htA, htB⟩
        · simp [hlt] at htA
      rw [(lastSomeFin_eq_none_iff _).mpr hfalse]
  · intro k hsome
    cases hf : lastSomeFin (fun b : Fin g =>
        rectBoolMatMul (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B) i j) with
    | none => rw [hf] at hsome; cases hsome
    | some b =>
      rw [hf] at hsome
      dsimp only at hsome
      obtain ⟨_, hmax_b⟩ := lastSomeFin_eq_some_spec hf
      simp only [Option.bind_eq_some_iff] at hsome
      obtain ⟨t, hft, htsome⟩ := hsome
      obtain ⟨hpt, hmax_t⟩ := lastSomeFin_eq_some_spec hft
      by_cases hlt : b.1 * ℓ + t.1 < n
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at htsome
        subst htsome
        simp only [hlt, ↓reduceDIte, Bool.and_eq_true] at hpt
        refine ⟨hpt, fun k' hk' => ?_⟩
        let b' : Fin g := ⟨k'.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le k'.2 hcov)⟩
        let t' : Fin ℓ := ⟨k'.1 % ℓ, Nat.mod_lt k'.1 hℓ⟩
        have hidx' : b'.1 * ℓ + t'.1 = k'.1 := by
          simp only [b', t']; have := Nat.div_add_mod' k'.1 ℓ; omega
        have hb'_hit : rectBoolMatMul (blockSliceCols ℓ b'.1 A) (blockSliceRows ℓ b'.1 B) i j =
            true := by
          rw [rectBoolMatMul_eq_true_iff]
          have hlt' : b'.1 * ℓ + t'.1 < n := hidx' ▸ k'.2
          have hfin' : (⟨b'.1 * ℓ + t'.1, hlt'⟩ : Fin n) = k' := Fin.ext hidx'
          exact ⟨t', by simp [hlt', hfin', hk'.1], by simp [hlt', hfin', hk'.2]⟩
        have hble : b' ≤ b := hmax_b b' hb'_hit
        rcases eq_or_lt_of_le hble with heq | hltb
        · have hbeq : b'.1 = b.1 := congrArg Fin.val heq
          have hidx'' : b.1 * ℓ + t'.1 = k'.1 := hbeq ▸ hidx'
          have hpt' : (if h : b.1 * ℓ + t'.1 < n then
              A i ⟨b.1 * ℓ + t'.1, h⟩ && B ⟨b.1 * ℓ + t'.1, h⟩ j else false) = true := by
            have hlt' : b.1 * ℓ + t'.1 < n := hidx'' ▸ k'.2
            simp [hlt', show (⟨b.1 * ℓ + t'.1, hlt'⟩ : Fin n) = k' from Fin.ext hidx'',
              hk'.1, hk'.2]
          have htle : t' ≤ t := hmax_t t' hpt'
          simp only [Fin.le_def] at htle ⊢
          omega
        · have h1 : b'.1 + 1 ≤ b.1 := hltb
          have h2 : k'.1 < (b'.1 + 1) * ℓ := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.lt_div_mul_add hℓ
          have h3 : (b'.1 + 1) * ℓ ≤ b.1 * ℓ := Nat.mul_le_mul_right ℓ h1
          simp only [Fin.le_def]
          omega
      · simp [hlt] at htsome

/-- Bounds on `⌈n^λ⌉₊` and `blockCount n ⌈n^λ⌉₊` for `0 < n` and `1/2 ≤ λ ≤ 1`. -/
theorem blockCount_ceil_rpow_bounds {n : ℕ} (hn : 0 < n) {lam : ℝ}
    (hlam1 : (1 / 2 : ℝ) ≤ lam) (hlam2 : lam ≤ 1) :
    (⌈(n : ℝ) ^ lam⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ lam ∧
    (blockCount n ⌈(n : ℝ) ^ lam⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (1 - lam) ∧
    (blockCount n ⌈(n : ℝ) ^ lam⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ lam := by
  set ℓ := ⌈(n : ℝ) ^ lam⌉₊
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ lam := Real.one_le_rpow hn_real (by linarith)
  have hℓ_ge : (n : ℝ) ^ lam ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_le : (ℓ : ℝ) ≤ 2 * (n : ℝ) ^ lam := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ lam by positivity)
    linarith
  have hg_le : (blockCount n ℓ : ℝ) ≤ 2 * (n : ℝ) ^ (1 - lam) := by
    rw [blockCount_of_pos hn]
    have hdiv : (((n - 1) / ℓ : ℕ) : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := by
      have h1 : (((n - 1) / ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ (n : ℝ) := by
        have : (n - 1) / ℓ * ℓ ≤ n := (Nat.div_mul_le_self (n - 1) ℓ).trans (Nat.sub_le n 1)
        exact_mod_cast this
      exact (le_div_iff₀ (by positivity)).mpr h1
    have hdiv2 : (n : ℝ) / (ℓ : ℝ) ≤ (n : ℝ) ^ (1 - lam) := by
      rw [div_le_iff₀ (by positivity)]
      calc (n : ℝ) = (n : ℝ) ^ (1 - lam + lam) := by rw [sub_add_cancel, Real.rpow_one]
        _ = (n : ℝ) ^ (1 - lam) * (n : ℝ) ^ lam := Real.rpow_add hn_pos _ _
        _ ≤ (n : ℝ) ^ (1 - lam) * (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_left hℓ_ge (by positivity)
    have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - lam) := Real.one_le_rpow hn_real (by linarith)
    push_cast
    linarith
  have hg_le_lam : (blockCount n ℓ : ℝ) ≤ 2 * (n : ℝ) ^ lam :=
    hg_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_real (by linarith)) zero_le_two)
  exact ⟨hℓ_le, hg_le, hg_le_lam⟩

/-- **Fact 1 cost bound (Czumaj–Kowaluk–Lingas 2007)**: choosing `ℓ = ⌈n^λ⌉` with `1/2 ≤ λ ≤ 1`,
if rectangular `(n × ℓ) × (ℓ × n)` BMM costs at most `c * n^(1 + 2λ)`, then
`minWitnessMatViaRectBMM` costs at most `(2c + 4 ct) * n^(2 + λ)` (e.g. `O(n^2.569)` when
`λ = 0.569`). -/
theorem cost_minWitnessMatViaRectBMM_le_rpow {Q : Type → Type} {n : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {c ct lam : ℝ} (hc : 0 ≤ c) (hct : 0 ≤ ct)
    (hlam1 : (1 / 2 : ℝ) ≤ lam) (hlam2 : lam ≤ 1)
    (htick : tick.cost oracle weight ≤ ct)
    {rectBMM : Matrix (Fin n) (Fin ⌈(n : ℝ) ^ lam⌉₊) Bool →
      Matrix (Fin ⌈(n : ℝ) ^ lam⌉₊) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hrect : ∀ X Y, (rectBMM X Y).cost oracle weight ≤ c * (n : ℝ) ^ (1 + 2 * lam))
    (A B : Matrix (Fin n) (Fin n) Bool) :
    (minWitnessMatViaRectBMM ⌈(n : ℝ) ^ lam⌉₊ tick rectBMM A B).cost oracle weight ≤
      (2 * c + 4 * ct) * (n : ℝ) ^ (2 + lam) := by
  let ℓ := ⌈(n : ℝ) ^ lam⌉₊
  let g := blockCount n ℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hℓ_le, hg_le, hg_le_lam⟩ := blockCount_ceil_rpow_bounds hn hlam1 hlam2
  rw [minWitnessMatViaRectBMM, FreeM.cost_bind, cost_tabulate, cost_tabulateMatrix]
  have hpart1 : ∑ b : Fin g, (rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).cost
      oracle weight ≤ 2 * c * (n : ℝ) ^ (2 + lam) := by
    have h1 : ∑ b : Fin g, (rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).cost
        oracle weight ≤ (g : ℝ) * (c * (n : ℝ) ^ (1 + 2 * lam)) := by
      calc _ ≤ ∑ _b : Fin g, (c * (n : ℝ) ^ (1 + 2 * lam)) :=
            Finset.sum_le_sum fun b _ => hrect _ _
        _ = (g : ℝ) * (c * (n : ℝ) ^ (1 + 2 * lam)) := by simp
    have hpow_mul : (n : ℝ) ^ (1 - lam) * (n : ℝ) ^ (1 + 2 * lam) = (n : ℝ) ^ (2 + lam) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc _ ≤ (g : ℝ) * (c * (n : ℝ) ^ (1 + 2 * lam)) := h1
      _ ≤ (2 * (n : ℝ) ^ (1 - lam)) * (c * (n : ℝ) ^ (1 + 2 * lam)) :=
          mul_le_mul_of_nonneg_right hg_le (by positivity)
      _ = 2 * c * ((n : ℝ) ^ (1 - lam) * (n : ℝ) ^ (1 + 2 * lam)) := by ring
      _ = 2 * c * (n : ℝ) ^ (2 + lam) := by rw [hpow_mul]
  have hpart2 : ∑ i : Fin n, ∑ j : Fin n,
      (do
        let bi ← foldFinM g (fun b (cur : Option (Fin g)) => do
          tick
          pure (if cur.isNone && ((tabulate g fun b =>
            rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).eval oracle b i j)
            then some b else cur)) none
        match bi with
        | none => pure none
        | some b => scanBlockMinQ tick ℓ b.1 fun k => A i k && B k j).cost oracle weight ≤
      4 * ct * (n : ℝ) ^ (2 + lam) := by
    have hstep : ∀ i j : Fin n,
        (do
          let bi ← foldFinM g (fun b (cur : Option (Fin g)) => do
            tick
            pure (if cur.isNone && ((tabulate g fun b =>
              rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).eval oracle b i j)
              then some b else cur)) none
          match bi with
          | none => pure none
          | some b => scanBlockMinQ tick ℓ b.1 fun k => A i k && B k j).cost oracle weight ≤
        4 * ct * (n : ℝ) ^ lam := by
      intro i j
      rw [FreeM.cost_bind]
      let fstep : Fin g → Option (Fin g) → FreeM Q (Option (Fin g)) := fun b cur => do
        tick
        pure (if cur.isNone && ((tabulate g fun b =>
          rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).eval oracle b i j)
          then some b else cur)
      have hfold : (foldFinM g fstep none).cost oracle weight ≤ (g : ℝ) * ct := by
        refine (cost_foldFinM_le oracle weight g fstep ct (fun _ _ => ?_) none).trans
          (by simp [nsmul_eq_mul])
        simpa [fstep, FreeM.cost_bind, FreeM.cost_pure] using htick
      have hmatch : (match (foldFinM g fstep none).eval oracle with
          | none => pure none
          | some b => scanBlockMinQ tick ℓ b.1 fun k => A i k && B k j).cost oracle weight ≤
          (ℓ : ℝ) * ct := by
        cases (foldFinM g fstep none).eval oracle with
        | none => simp only [FreeM.cost_pure]; positivity
        | some b => exact cost_scanBlockMinQ_le oracle weight tick htick ℓ b.1 _
      have hsum_gl : (g : ℝ) + (ℓ : ℝ) ≤ 4 * (n : ℝ) ^ lam := by linarith
      nlinarith
    have hpow2 : (n : ℝ) * ((n : ℝ) * (4 * ct * (n : ℝ) ^ lam)) =
        4 * ct * (n : ℝ) ^ (2 + lam) := by
      have : (n : ℝ) ^ (2 + lam) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ lam := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_cast
      rw [this]; ring
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (4 * ct * (n : ℝ) ^ lam) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hstep i j
      _ = (n : ℝ) * ((n : ℝ) * (4 * ct * (n : ℝ) ^ lam)) := by simp
      _ = 4 * ct * (n : ℝ) ^ (2 + lam) := hpow2
  linarith

/-- Maximum-witness counterpart of `cost_minWitnessMatViaRectBMM_le_rpow`. -/
theorem cost_maxWitnessMatViaRectBMM_le_rpow {Q : Type → Type} {n : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {c ct lam : ℝ} (hc : 0 ≤ c) (hct : 0 ≤ ct)
    (hlam1 : (1 / 2 : ℝ) ≤ lam) (hlam2 : lam ≤ 1)
    (htick : tick.cost oracle weight ≤ ct)
    {rectBMM : Matrix (Fin n) (Fin ⌈(n : ℝ) ^ lam⌉₊) Bool →
      Matrix (Fin ⌈(n : ℝ) ^ lam⌉₊) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hrect : ∀ X Y, (rectBMM X Y).cost oracle weight ≤ c * (n : ℝ) ^ (1 + 2 * lam))
    (A B : Matrix (Fin n) (Fin n) Bool) :
    (maxWitnessMatViaRectBMM ⌈(n : ℝ) ^ lam⌉₊ tick rectBMM A B).cost oracle weight ≤
      (2 * c + 4 * ct) * (n : ℝ) ^ (2 + lam) := by
  let ℓ := ⌈(n : ℝ) ^ lam⌉₊
  let g := blockCount n ℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hℓ_le, hg_le, hg_le_lam⟩ := blockCount_ceil_rpow_bounds hn hlam1 hlam2
  rw [maxWitnessMatViaRectBMM, FreeM.cost_bind, cost_tabulate, cost_tabulateMatrix]
  have hpart1 : ∑ b : Fin g, (rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).cost
      oracle weight ≤ 2 * c * (n : ℝ) ^ (2 + lam) := by
    have h1 : ∑ b : Fin g, (rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).cost
        oracle weight ≤ (g : ℝ) * (c * (n : ℝ) ^ (1 + 2 * lam)) := by
      calc _ ≤ ∑ _b : Fin g, (c * (n : ℝ) ^ (1 + 2 * lam)) :=
            Finset.sum_le_sum fun b _ => hrect _ _
        _ = (g : ℝ) * (c * (n : ℝ) ^ (1 + 2 * lam)) := by simp
    have hpow_mul : (n : ℝ) ^ (1 - lam) * (n : ℝ) ^ (1 + 2 * lam) = (n : ℝ) ^ (2 + lam) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc _ ≤ (g : ℝ) * (c * (n : ℝ) ^ (1 + 2 * lam)) := h1
      _ ≤ (2 * (n : ℝ) ^ (1 - lam)) * (c * (n : ℝ) ^ (1 + 2 * lam)) :=
          mul_le_mul_of_nonneg_right hg_le (by positivity)
      _ = 2 * c * ((n : ℝ) ^ (1 - lam) * (n : ℝ) ^ (1 + 2 * lam)) := by ring
      _ = 2 * c * (n : ℝ) ^ (2 + lam) := by rw [hpow_mul]
  have hpart2 : ∑ i : Fin n, ∑ j : Fin n,
      (do
        let bi ← foldFinM g (fun b (cur : Option (Fin g)) => do
          tick
          pure (if cur.isNone && ((tabulate g fun b =>
            rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).eval oracle b.rev i j)
            then some b.rev else cur)) none
        match bi with
        | none => pure none
        | some b => scanBlockMaxQ tick ℓ b.1 fun k => A i k && B k j).cost oracle weight ≤
      4 * ct * (n : ℝ) ^ (2 + lam) := by
    have hstep : ∀ i j : Fin n,
        (do
          let bi ← foldFinM g (fun b (cur : Option (Fin g)) => do
            tick
            pure (if cur.isNone && ((tabulate g fun b =>
              rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).eval oracle b.rev i j)
              then some b.rev else cur)) none
          match bi with
          | none => pure none
          | some b => scanBlockMaxQ tick ℓ b.1 fun k => A i k && B k j).cost oracle weight ≤
        4 * ct * (n : ℝ) ^ lam := by
      intro i j
      rw [FreeM.cost_bind]
      let fstep : Fin g → Option (Fin g) → FreeM Q (Option (Fin g)) := fun b cur => do
        tick
        pure (if cur.isNone && ((tabulate g fun b =>
          rectBMM (blockSliceCols ℓ b.1 A) (blockSliceRows ℓ b.1 B)).eval oracle b.rev i j)
          then some b.rev else cur)
      have hfold : (foldFinM g fstep none).cost oracle weight ≤ (g : ℝ) * ct := by
        refine (cost_foldFinM_le oracle weight g fstep ct (fun _ _ => ?_) none).trans
          (by simp [nsmul_eq_mul])
        simpa [fstep, FreeM.cost_bind, FreeM.cost_pure] using htick
      have hmatch : (match (foldFinM g fstep none).eval oracle with
          | none => pure none
          | some b => scanBlockMaxQ tick ℓ b.1 fun k => A i k && B k j).cost oracle weight ≤
          (ℓ : ℝ) * ct := by
        cases (foldFinM g fstep none).eval oracle with
        | none => simp only [FreeM.cost_pure]; positivity
        | some b => exact cost_scanBlockMaxQ_le oracle weight tick htick ℓ b.1 _
      have hsum_gl : (g : ℝ) + (ℓ : ℝ) ≤ 4 * (n : ℝ) ^ lam := by linarith
      nlinarith
    have hpow2 : (n : ℝ) * ((n : ℝ) * (4 * ct * (n : ℝ) ^ lam)) =
        4 * ct * (n : ℝ) ^ (2 + lam) := by
      have : (n : ℝ) ^ (2 + lam) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ lam := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_cast
      rw [this]; ring
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (4 * ct * (n : ℝ) ^ lam) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hstep i j
      _ = (n : ℝ) * ((n : ℝ) * (4 * ct * (n : ℝ) ^ lam)) := by simp
      _ = 4 * ct * (n : ℝ) ^ (2 + lam) := hpow2
  linarith

end Papers.arxiv_2309_01136
