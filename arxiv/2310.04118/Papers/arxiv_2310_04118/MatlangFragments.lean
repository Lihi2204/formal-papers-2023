module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.Matlang

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal Forms and Diagonal Characterizations of `MATLANG` Fragments

This module proves the simplified `fc-MATLANG` normal form (`prop:simplified-fcLang-equals-fcLang`)
and diagonal-expression characterizations (`prop:fcLang-diagonal-expressions` and
`prop:simpleLang-diagonal-expressions`) from Appendices A.3 and A.5 of `arXiv:2310.04118`.

## Main results
- `MatlangExpr.simplified_fcLang_equiv_fcLang` (`prop:simplified-fcLang-equals-fcLang`)
- `MatlangExpr.fcLang_isDiagonal_iff` (`prop:fcLang-diagonal-expressions`, with `α ≠ 1`)
- `MatlangExpr.iden_one_not_isDiagonal` (witness that `I^1` is non-diagonal by definition)
- `MatlangExpr.simpleLang_diagonal_counterexample` (disproof of literal
  `prop:simpleLang-diagonal-expressions` when `×` is included in `simple-MATLANG`)
- `MatlangExpr.simpleLang_isDiagonal_iff_scalarFree` and `MatlangExpr.simpleLang_isDiagonal_sharp`
-/

namespace Papers.arxiv_2310_04118

public section

namespace MatlangExpr

variable {M S : Type*} [DecidableEq M] [DecidableEq S]

/-- Helper lemma for `prop:simplified-fcLang-equals-fcLang`: multiplying a simplified `fc-MATLANG`
expression on the right by a vector-typed simplified `fc-MATLANG` expression is expressible in
simplified `fc-MATLANG`. -/
private theorem simpFc_mul_right_vec {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    {e₁ v₂ : MatlangExpr M S} {α β γ : SizeSym S}
    (hs₁ : IsSimpFc Sch e₁) (hs₂ : IsSimpFc Sch v₂)
    (ht₁ : HasType Sch e₁ (α, β)) (ht₂ : HasType Sch v₂ (β, γ))
    (hv₂ : MatType.IsVector (β, γ)) :
    ∃ e' : MatlangExpr M S, IsSimpFc Sch e' ∧ HasType Sch e' (α, γ) ∧
      Equiv K Sch e' (.mul e₁ v₂) := by
  have hα := ht₁.sizes_mem.1
  have hβ := ht₁.sizes_mem.2
  have hγ := ht₂.sizes_mem.2
  rcases hv₂ with rfl | rfl
  · let e' : MatlangExpr M S :=
      .hadamard (.mul e₁ (.trans (.ones γ))) (.trans (.mul (.trans v₂) (.trans (.ones α))))
    refine ⟨e', ?_, ?_, ?_⟩
    · exact .hadamard (.mul_ones_trans hs₁ hγ) (.trans (.mul_ones_trans (.trans hs₂) hα))
    · exact .hadamard (.mul ht₁ (.trans (.ones hγ)))
        (.trans (.mul (.trans ht₂) (.trans (.ones hα))))
    · intro I i j
      rw [evalEntry_hadamard, evalEntry_trans,
        evalEntry_mul I ht₁ (.trans (.ones hγ)),
        evalEntry_mul I (.trans ht₂) (.trans (.ones hα)),
        evalEntry_mul I ht₁ ht₂]
      have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by
        simp [MatInstance.dim_eq, I.sizeVal_one]
      rw [sum_fin_congr h1 (fun k => evalEntry I e₁ i (succPNat k) *
            evalEntry I (.trans (.ones γ)) (succPNat k) j),
          sum_fin_congr h1 (fun k => evalEntry I (.trans v₂) j (succPNat k) *
            evalEntry I (.trans (.ones α)) (succPNat k) i),
          sum_fin_congr h1 (fun k => evalEntry I e₁ i (succPNat k) *
            evalEntry I v₂ (succPNat k) j)]
      simp only [Fin.sum_univ_one, Fin.val_zero, succPNat_zero, evalEntry_trans,
        evalEntry_ones I hγ, evalEntry_ones I hα]
      by_cases hi : i ≤ I.dim α hα
      · by_cases hj : j ≤ I.dim γ hγ
        · simp [hi, hj]
        · have h20 := evalEntry_eq_zero_of_out_of_bounds I ht₂ (i := 1) (j := j) (fun h => hj h.2)
          simp [hj, h20]
      · have h10 := evalEntry_eq_zero_of_out_of_bounds I ht₁ (i := i) (j := 1) (fun h => hi h.1)
        simp [hi, h10]
  · let e' : MatlangExpr M S :=
      .mul (.hadamard e₁ (.trans (.mul v₂ (.trans (.ones α))))) (.ones β)
    refine ⟨e', ?_, ?_, ?_⟩
    · exact .mul_ones (.hadamard hs₁ (.trans (.mul_ones_trans hs₂ hα))) hβ
    · exact .mul (.hadamard ht₁ (.trans (.mul ht₂ (.trans (.ones hα))))) (.ones hβ)
    · intro I i j
      have hhad : HasType Sch (.hadamard e₁ (.trans (.mul v₂ (.trans (.ones α))))) (α, β) :=
        .hadamard ht₁ (.trans (.mul ht₂ (.trans (.ones hα))))
      rw [evalEntry_mul I hhad (.ones hβ), evalEntry_mul I ht₁ ht₂]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [evalEntry_hadamard, evalEntry_trans,
        evalEntry_mul I ht₂ (.trans (.ones hα)), evalEntry_ones I hβ]
      have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by
        simp [MatInstance.dim_eq, I.sizeVal_one]
      rw [sum_fin_congr h1 (fun x => evalEntry I v₂ (succPNat k.val) (succPNat x) *
            evalEntry I (.trans (.ones α)) (succPNat x) i)]
      simp only [Fin.sum_univ_one, Fin.val_zero, succPNat_zero, evalEntry_trans,
        evalEntry_ones I hα]
      have hk : succPNat k.val ≤ I.dim β hβ := k.isLt
      by_cases hj : j = 1
      · subst hj
        by_cases hi : i ≤ I.dim α hα
        · simp [hk, hi]
        · have h10 := evalEntry_eq_zero_of_out_of_bounds I ht₁
            (i := i) (j := succPNat k.val) (fun h => hi h.1)
          simp [hi, h10]
      · have h20 := evalEntry_eq_zero_of_out_of_bounds I ht₂
          (i := succPNat k.val) (j := j)
          (fun h => hj (by
            have hle : j ≤ 1 := by simpa [MatInstance.dim_eq, I.sizeVal_one] using h.2
            exact le_antisymm hle one_le))
        simp [hj, h20]

/-- **Proposition (`prop:simplified-fcLang-equals-fcLang`)**: Every well-typed `fc-MATLANG`
expression is equivalent to a simplified `fc-MATLANG` expression of the same type (and vice
versa, since `IsSimpFc → IsFc`). -/
public theorem simplified_fcLang_equiv_fcLang {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    {e : MatlangExpr M S} {t : MatType S} (hfc : IsFc Sch e) (ht : HasType Sch e t) :
    ∃ e' : MatlangExpr M S, IsSimpFc Sch e' ∧ HasType Sch e' t ∧ Equiv K Sch e' e := by
  induction hfc generalizing t with
  | mat hA => exact ⟨_, .mat hA, ht, fun _ _ _ => rfl⟩
  | ones hα => exact ⟨_, .ones hα, ht, fun _ _ _ => rfl⟩
  | iden hα => exact ⟨_, .iden hα, ht, fun _ _ _ => rfl⟩
  | trans _ ih =>
    cases ht with | trans ht =>
    obtain ⟨e', hs', ht', heq⟩ := ih ht
    exact ⟨.trans e', .trans hs', .trans ht', fun I i j => heq I j i⟩
  | smul _ _ ih₁ ih₂ =>
    cases ht with | smul ht₁ ht₂ =>
    obtain ⟨e₁', hs₁', ht₁', heq₁⟩ := ih₁ ht₁
    obtain ⟨e₂', hs₂', ht₂', heq₂⟩ := ih₂ ht₂
    refine ⟨.smul e₁' e₂', .smul hs₁' hs₂', .smul ht₁' ht₂', fun I i j => ?_⟩
    rw [evalEntry_smul, evalEntry_smul, heq₁ I 1 1, heq₂ I i j]
  | hadamard _ _ ih₁ ih₂ =>
    cases ht with | hadamard ht₁ ht₂ =>
    obtain ⟨e₁', hs₁', ht₁', heq₁⟩ := ih₁ ht₁
    obtain ⟨e₂', hs₂', ht₂', heq₂⟩ := ih₂ ht₂
    refine ⟨.hadamard e₁' e₂', .hadamard hs₁' hs₂', .hadamard ht₁' ht₂', fun I i j => ?_⟩
    rw [evalEntry_hadamard, evalEntry_hadamard, heq₁ I i j, heq₂ I i j]
  | mul_right_vec _ _ ht₂ hv₂ ih₁ ih₂ =>
    cases ht with | mul ht₁ ht₂' =>
    have hteq := ht₂.unique ht₂'
    subst hteq
    obtain ⟨e₁', hs₁', ht₁', heq₁⟩ := ih₁ ht₁
    obtain ⟨e₂', hs₂', ht₂'', heq₂⟩ := ih₂ ht₂
    obtain ⟨e', hs', ht', heq'⟩ := simpFc_mul_right_vec (K := K) hs₁' hs₂' ht₁' ht₂'' hv₂
    refine ⟨e', hs', ht', fun I i j => ?_⟩
    rw [heq' I i j, evalEntry_mul I ht₁' ht₂'', evalEntry_mul I ht₁ ht₂]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [heq₁, heq₂]
  | mul_left_vec _ _ ht₁ hv₁ ih₁ ih₂ =>
    cases ht with | mul ht₁' ht₂ =>
    have hteq := ht₁.unique ht₁'
    subst hteq
    obtain ⟨e₁', hs₁', ht₁'', heq₁⟩ := ih₁ ht₁
    obtain ⟨e₂', hs₂', ht₂', heq₂⟩ := ih₂ ht₂
    have hv₁T : MatType.IsVector (_, _) := hv₁.symm
    obtain ⟨e', hs', ht', heq'⟩ :=
      simpFc_mul_right_vec (K := K) (.trans hs₂') (.trans hs₁') (.trans ht₂') (.trans ht₁'') hv₁T
    refine ⟨.trans e', .trans hs', .trans ht', fun I i j => ?_⟩
    rw [evalEntry_trans, heq' I j i, evalEntry_mul I (.trans ht₂') (.trans ht₁''),
      evalEntry_mul I ht₁ ht₂]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evalEntry_trans, evalEntry_trans, heq₁, heq₂, mul_comm]

/-- Syntactic diagonal-marker predicate on simplified `fc-MATLANG` expressions: whether `e`
contains an `iden α` (`α ≠ 1`) factor in its Hadamard/transpose/scalar-mul skeleton. -/
@[expose] public def hasDiagFactor : MatlangExpr M S → Bool
  | .mat _ => false
  | .ones _ => false
  | .iden α => decide (α ≠ .one)
  | .trans e => e.hasDiagFactor
  | .mul _ _ => false
  | .add _ _ => false
  | .smul _ e₂ => e₂.hasDiagFactor
  | .hadamard e₁ e₂ => e₁.hasDiagFactor || e₂.hasDiagFactor

/-- Over every nontrivial commutative semiring `K`, for any `k : ℕ`, either `(2 : K)^k ≠ 0` or
`(3 : K)^k ≠ 0` (via Bézout's identity for `gcd(2^k, 3^k) = 1`). -/
private theorem two_pow_or_three_pow_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K] (k : ℕ) :
    ((2 : K) ^ k ≠ 0) ∨ ((3 : K) ^ k ≠ 0) := by
  cases k with
  | zero => exact Or.inl (by simp)
  | succ k =>
    by_contra h
    push Not at h
    rcases h with ⟨h2, h3⟩
    have hcop : Nat.Coprime (2 ^ (k + 1)) (3 ^ (k + 1)) := (by decide : Nat.Coprime 2 3).pow _ _
    have hbez := Nat.gcd_eq_gcd_ab (2 ^ (k + 1)) (3 ^ (k + 1))
    rw [hcop.gcd_eq_one] at hbez
    have heq : (1 : ℤ) = (2 ^ (k + 1) : ℕ) * Nat.gcdA (2 ^ (k + 1)) (3 ^ (k + 1)) +
        (3 ^ (k + 1) : ℕ) * Nat.gcdB (2 ^ (k + 1)) (3 ^ (k + 1)) := by simpa using hbez
    have hnat : ∃ a b : ℕ, a * 2 ^ (k + 1) = b * 3 ^ (k + 1) + 1 ∨
        b * 3 ^ (k + 1) = a * 2 ^ (k + 1) + 1 := by
      generalize Nat.gcdA (2 ^ (k + 1)) (3 ^ (k + 1)) = A at heq
      generalize Nat.gcdB (2 ^ (k + 1)) (3 ^ (k + 1)) = B at heq
      set m : ℕ := 2 ^ (k + 1)
      set n : ℕ := 3 ^ (k + 1)
      have hm2 : 2 ≤ m := by
        have := Nat.one_le_pow k 2 (by decide)
        change 2 ≤ 2 ^ (k + 1); rw [pow_succ]; omega
      have hn3 : 3 ≤ n := by
        have := Nat.one_le_pow k 3 (by decide)
        change 3 ≤ 3 ^ (k + 1); rw [pow_succ]; omega
      by_cases hA : 0 ≤ A
      · obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ℤ) = A := ⟨A.toNat, Int.toNat_of_nonneg hA⟩
        by_cases hB : 0 ≤ B
        · obtain ⟨b, rfl⟩ : ∃ b : ℕ, (b : ℤ) = B := ⟨B.toNat, Int.toNat_of_nonneg hB⟩
          have h1 : m * a + n * b = 1 := by exact_mod_cast heq.symm
          have hma : m * a = 0 ∨ 2 ≤ m * a := by
            cases a with
            | zero => exact Or.inl (Nat.mul_zero m)
            | succ a' => exact Or.inr (by nlinarith)
          have hnb : n * b = 0 ∨ 3 ≤ n * b := by
            cases b with
            | zero => exact Or.inl (Nat.mul_zero n)
            | succ b' => exact Or.inr (by nlinarith)
          omega
        · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -B := ⟨(-B).toNat, Int.toNat_of_nonneg (by omega)⟩
          have hB' : B = -(b : ℤ) := by omega
          rw [hB'] at heq
          refine ⟨a, b, Or.inl ?_⟩
          have hz : ((a * m : ℕ) : ℤ) = ((b * n + 1 : ℕ) : ℤ) := by
            push_cast; linarith
          exact_mod_cast hz
      · obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = -A := ⟨(-A).toNat, Int.toNat_of_nonneg (by omega)⟩
        have hA' : A = -(a : ℤ) := by omega
        rw [hA'] at heq
        by_cases hB : 0 ≤ B
        · obtain ⟨b, rfl⟩ : ∃ b : ℕ, (b : ℤ) = B := ⟨B.toNat, Int.toNat_of_nonneg hB⟩
          refine ⟨a, b, Or.inr ?_⟩
          have hz : ((b * n : ℕ) : ℤ) = ((a * m + 1 : ℕ) : ℤ) := by
            push_cast; linarith
          exact_mod_cast hz
        · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -B := ⟨(-B).toNat, Int.toNat_of_nonneg (by omega)⟩
          have hB' : B = -(b : ℤ) := by omega
          rw [hB'] at heq
          have h1 : (0 : ℤ) ≤ (m : ℤ) * (a : ℤ) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          have h2' : (0 : ℤ) ≤ (n : ℤ) * (b : ℤ) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          linarith
    rcases hnat with ⟨a, b, hab | hab⟩
    · have hc : ((a * 2 ^ (k + 1) : ℕ) : K) = ((b * 3 ^ (k + 1) + 1 : ℕ) : K) :=
        congrArg Nat.cast hab
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
        h2, h3, mul_zero, zero_add] at hc
      exact one_ne_zero hc.symm
    · have hc : ((b * 3 ^ (k + 1) : ℕ) : K) = ((a * 2 ^ (k + 1) + 1 : ℕ) : K) :=
        congrArg Nat.cast hab
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
        h2, h3, mul_zero, zero_add] at hc
      exact one_ne_zero hc.symm

/-- Single-dimension all-ones instance assigning `d` to `α` (`α ≠ 1`), `1` to all other size
symbols, and `1` to every matrix entry. -/
private def singleDimOnes (K : Type*) [One K] (Sch : MatSchema M S)
    (α : SizeSym S) (hne : α ≠ .one) (d : ℕ+) : MatInstance K Sch where
  sizeVal s _ := if s = α then d else 1
  sizeVal_one := by simp [hne.symm]
  matVal _ _ := Matrix.of fun _ _ => 1

/-- Any well-typed simplified `fc-MATLANG` expression with `hasDiagFactor = true` has square
non-scalar type `(α, α)` with `α ≠ 1`. -/
public theorem hasDiagFactor_type_eq {Sch : MatSchema M S} {e : MatlangExpr M S}
    {α β : SizeSym S} (hs : IsSimpFc Sch e) (ht : HasType Sch e (α, β))
    (hd : e.hasDiagFactor = true) : α = β ∧ α ≠ .one := by
  induction hs generalizing α β with
  | mat _ => simp [hasDiagFactor] at hd
  | ones _ => simp [hasDiagFactor] at hd
  | iden _ =>
    cases ht
    simp only [hasDiagFactor, decide_eq_true_eq] at hd
    exact ⟨rfl, hd⟩
  | trans _ ih =>
    cases ht with | trans ht =>
    obtain ⟨h1, h2⟩ := ih ht hd
    exact ⟨h1.symm, h1 ▸ h2⟩
  | smul _ _ _ ih₂ =>
    cases ht with | smul _ ht₂ => exact ih₂ ht₂ hd
  | hadamard _ _ ih₁ ih₂ =>
    cases ht with | hadamard ht₁ ht₂ =>
    simp only [hasDiagFactor, Bool.or_eq_true] at hd
    rcases hd with h₁ | h₂
    · exact ih₁ ht₁ h₁
    · exact ih₂ ht₂ h₂
  | mul_ones _ _ => simp [hasDiagFactor] at hd
  | mul_ones_trans _ _ => simp [hasDiagFactor] at hd

/-- On `singleDimOnes K Sch α hne d`, every well-typed simplified `fc-MATLANG` expression evaluates
on all in-bounds entries `(i, j)` to `(d : K)^k` (or `δ_{ij} · (d : K)^k` when
`hasDiagFactor = true`). -/
private theorem evalEntry_singleDimOnes_simpFc {K : Type*} [CommSemiring K]
    {Sch : MatSchema M S} (α : SizeSym S) (hne : α ≠ .one)
    {e : MatlangExpr M S} {t : MatType S}
    (hs : IsSimpFc Sch e) (ht : HasType Sch e t) :
    ∃ k : ℕ, ∀ (d : ℕ+) (i j : ℕ+),
      i ≤ (singleDimOnes K Sch α hne d).dim t.1 ht.sizes_mem.1 →
      j ≤ (singleDimOnes K Sch α hne d).dim t.2 ht.sizes_mem.2 →
      evalEntry (singleDimOnes K Sch α hne d) e i j =
        if e.hasDiagFactor then (if i = j then (d : K) ^ k else 0) else (d : K) ^ k := by
  induction hs generalizing t with
  | @mat A hA =>
    cases ht
    refine ⟨0, fun d i j hi hj => ?_⟩
    rw [evalEntry_mat _ hA]
    simp only [hasDiagFactor, Bool.false_eq_true, ↓reduceIte, pow_zero, MatInstance.entry_eq,
      singleDimOnes, MatInstance.dim_eq] at hi hj ⊢
    have hi' : i.val - 1 < ((if (Sch.typeOf A).1 = α then d else 1 : ℕ+) : ℕ) := by
      have h1 := i.pos; have h2 : (i : ℕ) ≤ ((if (Sch.typeOf A).1 = α then d else 1 : ℕ+) : ℕ) := hi
      omega
    have hj' : j.val - 1 < ((if (Sch.typeOf A).2 = α then d else 1 : ℕ+) : ℕ) := by
      have h1 := j.pos; have h2 : (j : ℕ) ≤ ((if (Sch.typeOf A).2 = α then d else 1 : ℕ+) : ℕ) := hj
      omega
    simp [hi', hj']
  | ones hγ =>
    cases ht
    refine ⟨0, fun d i j hi hj => ?_⟩
    rw [evalEntry_ones _ hγ]
    have hj1 : j = 1 := le_antisymm
      (by simpa [singleDimOnes, MatInstance.dim_eq, hne.symm] using hj) one_le
    simp [hasDiagFactor, hi, hj1]
  | @iden γ' hγ =>
    cases ht
    refine ⟨0, fun d i j hi hj => ?_⟩
    rw [evalEntry_iden _ hγ]
    by_cases hγ1 : γ' = .one
    · subst hγ1
      have hi1 : i = 1 := le_antisymm
        (by simpa [singleDimOnes, MatInstance.dim_eq, hne.symm] using hi) one_le
      have hj1 : j = 1 := le_antisymm
        (by simpa [singleDimOnes, MatInstance.dim_eq, hne.symm] using hj) one_le
      simp [hasDiagFactor, hi1, hj1]
    · simp [hasDiagFactor, hγ1, hi]
  | trans _ ih =>
    cases ht with | trans ht =>
    obtain ⟨k, hk⟩ := ih ht
    refine ⟨k, fun d i j hi hj => ?_⟩
    rw [evalEntry_trans, hk d j i hj hi]
    simp only [hasDiagFactor, eq_comm]
  | @smul e₁ e₂ hs₁ _ ih₁ ih₂ =>
    cases ht with | smul ht₁ ht₂ =>
    have hnd₁ : e₁.hasDiagFactor = false := by
      cases h : e₁.hasDiagFactor
      · rfl
      · exfalso; exact (hasDiagFactor_type_eq hs₁ ht₁ h).2 rfl
    obtain ⟨k₁, hk₁⟩ := ih₁ ht₁
    obtain ⟨k₂, hk₂⟩ := ih₂ ht₂
    refine ⟨k₁ + k₂, fun d i j hi hj => ?_⟩
    rw [evalEntry_smul,
      hk₁ d 1 1 (by simp [singleDimOnes, MatInstance.dim_eq, hne.symm])
        (by simp [singleDimOnes, MatInstance.dim_eq, hne.symm]),
      hk₂ d i j hi hj]
    simp only [hasDiagFactor, hnd₁, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : e₂.hasDiagFactor = true <;> by_cases hij : i = j <;>
      simp [h2, hij, pow_add]
  | @hadamard e₁ e₂ _ _ ih₁ ih₂ =>
    cases ht with | hadamard ht₁ ht₂ =>
    obtain ⟨k₁, hk₁⟩ := ih₁ ht₁
    obtain ⟨k₂, hk₂⟩ := ih₂ ht₂
    refine ⟨k₁ + k₂, fun d i j hi hj => ?_⟩
    rw [evalEntry_hadamard, hk₁ d i j hi hj, hk₂ d i j hi hj]
    simp only [hasDiagFactor]
    by_cases h1 : e₁.hasDiagFactor = true <;> by_cases h2 : e₂.hasDiagFactor = true <;>
      by_cases hij : i = j <;> simp [h1, h2, hij, pow_add]
  | @mul_ones e₁ γ' hse hγ ih =>
    cases ht with | mul ht₁ ht₂ =>
    cases ht₂
    obtain ⟨k, hk⟩ := ih ht₁
    cases hdf : e₁.hasDiagFactor with
    | false =>
      by_cases hγα : γ' = α
      · subst hγα
        refine ⟨k + 1, fun d i j hi hj => ?_⟩
        rw [evalEntry_mul _ ht₁ (.ones hγ)]
        have hj1 : j = 1 := le_antisymm
          (by simpa [singleDimOnes, MatInstance.dim_eq, hne.symm] using hj) one_le
        have hdim : ((singleDimOnes K Sch γ' hne d).dim γ' ht₁.sizes_mem.2 : ℕ) = (d : ℕ) := by
          simp [singleDimOnes, MatInstance.dim_eq]
        rw [sum_fin_congr hdim (fun x =>
          evalEntry (singleDimOnes K Sch γ' hne d) e₁ i (succPNat x) *
          evalEntry (singleDimOnes K Sch γ' hne d) (.ones γ') (succPNat x) j)]
        have hsum :
            ∑ x : Fin d,
              evalEntry (singleDimOnes K Sch γ' hne d) e₁ i (succPNat x.val) *
              evalEntry (singleDimOnes K Sch γ' hne d) (.ones γ') (succPNat x.val) j =
            ∑ _x : Fin d, (d : K) ^ k := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hx : succPNat x.val ≤ (singleDimOnes K Sch γ' hne d).dim γ' ht₁.sizes_mem.2 := by
            have hxlt : x.val < (d : ℕ) := x.isLt
            change x.val + 1 ≤ ((if γ' = γ' then d else 1 : ℕ+) : ℕ)
            simp only [↓reduceIte]; omega
          rw [hk d i _ hi hx, hdf, evalEntry_ones _ hγ, hj1]
          simp [hx]
        rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_succ']
        simp [hasDiagFactor]
      · refine ⟨k, fun d i j hi hj => ?_⟩
        rw [evalEntry_mul _ ht₁ (.ones hγ)]
        have hj1 : j = 1 := le_antisymm
          (by simpa [singleDimOnes, MatInstance.dim_eq, hne.symm] using hj) one_le
        have hdim : ((singleDimOnes K Sch α hne d).dim γ' ht₁.sizes_mem.2 : ℕ) = 1 := by
          simp [singleDimOnes, MatInstance.dim_eq, hγα]
        rw [sum_fin_congr hdim (fun x =>
          evalEntry (singleDimOnes K Sch α hne d) e₁ i (succPNat x) *
          evalEntry (singleDimOnes K Sch α hne d) (.ones γ') (succPNat x) j), Fin.sum_univ_one]
        simp only [Fin.val_zero, succPNat_zero]
        rw [hk d i 1 hi (by simp [singleDimOnes, MatInstance.dim_eq, hγα]), hdf,
          evalEntry_ones _ hγ, hj1]
        simp [singleDimOnes, MatInstance.dim_eq, hγα, hasDiagFactor]
    | true =>
      obtain ⟨rfl, _⟩ := hasDiagFactor_type_eq hse ht₁ hdf
      refine ⟨k, fun d i j hi hj => ?_⟩
      rw [evalEntry_mul _ ht₁ (.ones hγ)]
      have hj1 : j = 1 := le_antisymm
        (by simpa [singleDimOnes, MatInstance.dim_eq, hne.symm] using hj) one_le
      have hi' : i.val - 1 < ((singleDimOnes K Sch α hne d).dim _ ht₁.sizes_mem.2 : ℕ) := by
        have h1 := i.pos
        have h2 : (i : ℕ) ≤ ((singleDimOnes K Sch α hne d).dim _ ht₁.sizes_mem.2 : ℕ) := hi
        omega
      rw [Finset.sum_eq_single ⟨i.val - 1, hi'⟩]
      · rw [succPNat_pred, hk d i i hi hi, hdf, evalEntry_ones _ hγ, hj1]
        simp [hasDiagFactor, hi]
      · intro b _ hbne
        have hb : succPNat b.val ≤ (singleDimOnes K Sch α hne d).dim _ ht₁.sizes_mem.2 := b.isLt
        rw [hk d i _ hi hb, hdf]
        have hneq : i ≠ succPNat b.val := by
          intro heq; apply hbne; ext; dsimp
          have := congrArg PNat.val heq; simp only [succPNat_val] at this
          have := i.pos; omega
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
  | @mul_ones_trans e₁ γ' hse hγ ih =>
    cases ht with | mul ht₁ ht₂ =>
    cases ht₂ with | trans ht₂ =>
    cases ht₂
    have hnd₁ : e₁.hasDiagFactor = false := by
      cases h : e₁.hasDiagFactor
      · rfl
      · exfalso
        have ⟨heq, hne'⟩ := hasDiagFactor_type_eq hse ht₁ h
        exact hne' heq
    obtain ⟨k, hk⟩ := ih ht₁
    refine ⟨k, fun d i j hi hj => ?_⟩
    rw [evalEntry_mul _ ht₁ (.trans (.ones hγ))]
    have hdim : ((singleDimOnes K Sch α hne d).dim .one ht₁.sizes_mem.2 : ℕ) = 1 := by
      simp [singleDimOnes, MatInstance.dim_eq, hne.symm]
    rw [sum_fin_congr hdim (fun x =>
      evalEntry (singleDimOnes K Sch α hne d) e₁ i (succPNat x) *
      evalEntry (singleDimOnes K Sch α hne d) (.trans (.ones γ')) (succPNat x) j),
      Fin.sum_univ_one]
    simp only [Fin.val_zero, succPNat_zero]
    rw [hk d i 1 hi (by simp [singleDimOnes, MatInstance.dim_eq, hne.symm]), hnd₁,
      evalEntry_trans, evalEntry_ones _ hγ]
    simp [hasDiagFactor, hj]

/-- A well-typed simplified `fc-MATLANG` expression is diagonal (over any nontrivial commutative
semiring `K`) if and only if `hasDiagFactor e = true`. -/
public theorem isDiagonal_iff_hasDiagFactor {K : Type*} [CommSemiring K] [Nontrivial K]
    {Sch : MatSchema M S} {e : MatlangExpr M S} {t : MatType S}
    (hs : IsSimpFc Sch e) (ht : HasType Sch e t) :
    IsDiagonal K Sch e ↔ e.hasDiagFactor = true := by
  constructor
  · rintro ⟨α, hne, ht', hdiag⟩
    have htEq := ht.unique ht'
    subst htEq
    by_contra hnd
    have hnd' : e.hasDiagFactor = false := Bool.eq_false_iff.mpr hnd
    obtain ⟨k, hk⟩ := evalEntry_singleDimOnes_simpFc (K := K) α hne hs ht'
    rcases two_pow_or_three_pow_ne_zero (K := K) k with h2 | h3
    · have hval := hk 2 1 2
        (by simp [singleDimOnes, MatInstance.dim_eq])
        (by simp [singleDimOnes, MatInstance.dim_eq])
      rw [hnd'] at hval
      have hz := hdiag (singleDimOnes K Sch α hne 2) 1 2 (by decide)
      rw [hz] at hval
      exact h2 hval.symm
    · have hval := hk 3 1 2
        (by simp [singleDimOnes, MatInstance.dim_eq])
        (by simp [singleDimOnes, MatInstance.dim_eq])
      rw [hnd'] at hval
      have hz := hdiag (singleDimOnes K Sch α hne 3) 1 2 (by decide)
      rw [hz] at hval
      exact h3 hval.symm
  · intro hd
    rcases t with ⟨α, β⟩
    obtain ⟨rfl, hne⟩ := hasDiagFactor_type_eq hs ht hd
    refine ⟨α, hne, ht, ?_⟩
    clear hne
    induction hs generalizing α with
    | mat _ => simp [hasDiagFactor] at hd
    | ones _ => simp [hasDiagFactor] at hd
    | iden hα =>
      cases ht
      intro I i j hij
      rw [evalEntry_iden _ hα]
      simp [hij]
    | trans _ ih =>
      cases ht with | trans ht =>
      intro I i j hij
      exact ih hd _ ht I j i hij.symm
    | smul _ _ _ ih₂ =>
      cases ht with | smul _ ht₂ =>
      intro I i j hij
      rw [evalEntry_smul, ih₂ hd _ ht₂ I i j hij, mul_zero]
    | hadamard _ _ ih₁ ih₂ =>
      cases ht with | hadamard ht₁ ht₂ =>
      simp only [hasDiagFactor, Bool.or_eq_true] at hd
      intro I i j hij
      rw [evalEntry_hadamard]
      rcases hd with h₁ | h₂
      · rw [ih₁ h₁ _ ht₁ I i j hij, zero_mul]
      · rw [ih₂ h₂ _ ht₂ I i j hij, mul_zero]
    | mul_ones _ _ => simp [hasDiagFactor] at hd
    | mul_ones_trans _ _ => simp [hasDiagFactor] at hd

/-- Replace every `iden α` in a simplified `fc-MATLANG` expression by `ones α · (ones α)^T`,
preserving diagonal entries while removing all diagonal factors. -/
@[expose] public def stripDiag : MatlangExpr M S → MatlangExpr M S
  | .mat A => .mat A
  | .ones α => .ones α
  | .iden α => .mul (.ones α) (.trans (.ones α))
  | .trans e => .trans e.stripDiag
  | .mul e₁ e₂ => .mul e₁ e₂
  | .add e₁ e₂ => .add e₁.stripDiag e₂.stripDiag
  | .smul e₁ e₂ => .smul e₁ e₂.stripDiag
  | .hadamard e₁ e₂ => .hadamard e₁.stripDiag e₂.stripDiag

omit [DecidableEq M] in
private theorem stripDiag_hasDiagFactor_false (e : MatlangExpr M S) :
    e.stripDiag.hasDiagFactor = false := by
  induction e with
  | mat _ => rfl
  | ones _ => rfl
  | iden _ => rfl
  | trans _ ih => exact ih
  | mul _ _ => rfl
  | add _ _ => rfl
  | smul _ _ _ ih₂ => exact ih₂
  | hadamard _ _ ih₁ ih₂ => simp [stripDiag, hasDiagFactor, ih₁, ih₂]

private theorem stripDiag_isSimpFc {Sch : MatSchema M S} {e : MatlangExpr M S}
    (hs : IsSimpFc Sch e) : IsSimpFc Sch e.stripDiag := by
  induction hs with
  | mat hA => exact .mat hA
  | ones hα => exact .ones hα
  | iden hα => exact .mul_ones_trans (.ones hα) hα
  | trans _ ih => exact .trans ih
  | smul h₁ _ _ ih₂ => exact .smul h₁ ih₂
  | hadamard _ _ ih₁ ih₂ => exact .hadamard ih₁ ih₂
  | mul_ones h hα _ => exact .mul_ones h hα
  | mul_ones_trans h hα _ => exact .mul_ones_trans h hα

private theorem stripDiag_hasType {Sch : MatSchema M S} {e : MatlangExpr M S} {t : MatType S}
    (ht : HasType Sch e t) : HasType Sch e.stripDiag t := by
  induction ht with
  | mat hA => exact .mat hA
  | ones hα => exact .ones hα
  | iden hα => exact .mul (.ones hα) (.trans (.ones hα))
  | trans _ ih => exact .trans ih
  | mul h₁ h₂ _ _ => exact .mul h₁ h₂
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | smul h₁ _ _ ih₂ => exact .smul h₁ ih₂
  | hadamard _ _ ih₁ ih₂ => exact .hadamard ih₁ ih₂

private theorem evalEntry_stripDiag_diag {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) {e : MatlangExpr M S} {α : SizeSym S}
    (ht : HasType Sch e (α, α)) (i : ℕ+) :
    evalEntry I e.stripDiag i i = evalEntry I e i i := by
  cases e with
  | mat _ => rfl
  | ones _ => rfl
  | iden γ =>
    cases ht
    rename_i hγ
    rw [stripDiag, evalEntry_mul I (.ones hγ) (.trans (.ones hγ)), evalEntry_iden I hγ]
    have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by simp [MatInstance.dim_eq, I.sizeVal_one]
    rw [sum_fin_congr h1 (fun k => evalEntry I (.ones α) i (succPNat k) *
      evalEntry I (.trans (.ones α)) (succPNat k) i), Fin.sum_univ_one]
    simp only [Fin.val_zero, succPNat_zero, evalEntry_trans, evalEntry_ones I hγ]
    by_cases hi : i ≤ I.dim α hγ <;> simp [hi]
  | trans e₁ =>
    cases ht with | trans ht₁ => exact evalEntry_stripDiag_diag I ht₁ i
  | mul _ _ => rfl
  | add e₁ e₂ =>
    cases ht with | add ht₁ ht₂ =>
    rw [stripDiag, evalEntry_add, evalEntry_add,
      evalEntry_stripDiag_diag I ht₁ i, evalEntry_stripDiag_diag I ht₂ i]
  | smul e₁ e₂ =>
    cases ht with | smul ht₁ ht₂ =>
    rw [stripDiag, evalEntry_smul, evalEntry_smul, evalEntry_stripDiag_diag I ht₂ i]
  | hadamard e₁ e₂ =>
    cases ht with | hadamard ht₁ ht₂ =>
    rw [stripDiag, evalEntry_hadamard, evalEntry_hadamard,
      evalEntry_stripDiag_diag I ht₁ i, evalEntry_stripDiag_diag I ht₂ i]

/-- **Proposition (`prop:fcLang-diagonal-expressions`)** (with the `α ≠ 1` guard from
`def:diagonal-expressions`): a well-typed `fc-MATLANG` expression `e` is a diagonal expression
over `K` if and only if there is `α ≠ 1` such that `e` is equivalent to `I^α` or `I^α ⊙ e'`
for a non-diagonal `fc-MATLANG` expression `e' : (α, α)`. -/
public theorem fcLang_isDiagonal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {Sch : MatSchema M S} {e : MatlangExpr M S} {t : MatType S}
    (hfc : IsFc Sch e) (ht : HasType Sch e t) :
    IsDiagonal K Sch e ↔
      ∃ α : SizeSym S, α ≠ .one ∧ α ∈ Sch.sizes ∧
        (Equiv K Sch e (.iden α) ∨
          ∃ e' : MatlangExpr M S, IsFc Sch e' ∧ HasType Sch e' (α, α) ∧
            ¬ IsDiagonal K Sch e' ∧ Equiv K Sch e (.hadamard (.iden α) e')) := by
  constructor
  · intro hdiag
    obtain ⟨α, hne, ht', hzero⟩ := hdiag
    have htEq := ht.unique ht'
    subst htEq
    obtain ⟨e₀, hs₀, ht₀, heq₀⟩ := simplified_fcLang_equiv_fcLang (K := K) hfc ht'
    have hα := ht'.sizes_mem.1
    refine ⟨α, hne, hα, Or.inr ⟨e₀.stripDiag, (stripDiag_isSimpFc hs₀).toFc,
      stripDiag_hasType ht₀, ?_, ?_⟩⟩
    · rw [isDiagonal_iff_hasDiagFactor (stripDiag_isSimpFc hs₀) (stripDiag_hasType ht₀)]
      simp [stripDiag_hasDiagFactor_false]
    · intro I i j
      rw [evalEntry_hadamard, evalEntry_iden I hα]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i ≤ I.dim α hα
        · simp only [hi, and_self, ↓reduceIte, one_mul]
          rw [evalEntry_stripDiag_diag I ht₀ i, heq₀ I i i]
        · simp only [hi, false_and, ↓reduceIte, zero_mul]
          exact evalEntry_eq_zero_of_out_of_bounds I ht' (fun h => hi h.1)
      · simp only [hij, and_false, ↓reduceIte, zero_mul]
        exact hzero I i j hij
  · rintro ⟨α, hne, hα, heq | ⟨e', hfc', ht', _, heq⟩⟩
    · have htEq : t = (α, α) := by
        rcases t with ⟨β, γ⟩
        have check_eq : ∀ δ : SizeSym S, (δ = β ∨ δ = γ) → δ = α := by
          intro δ hδ
          by_contra hδα
          let I := singleDimOnes K Sch α hne 2
          have h1 := heq I 2 2
          rw [evalEntry_iden I hα] at h1
          have h2 : evalEntry I e 2 2 = 0 :=
            evalEntry_eq_zero_of_out_of_bounds I ht (fun h => by
              rcases hδ with rfl | rfl
              · have : (2 : ℕ+) ≤ 1 := by simpa [I, singleDimOnes, MatInstance.dim_eq,
                hδα] using h.1
                exact absurd this (by decide)
              · have : (2 : ℕ+) ≤ 1 := by simpa [I, singleDimOnes, MatInstance.dim_eq,
                hδα] using h.2
                exact absurd this (by decide))
          rw [h2] at h1
          simp only [I, singleDimOnes, MatInstance.dim_eq, ↓reduceIte, le_refl, and_self] at h1
          exact one_ne_zero h1.symm
        rw [check_eq β (Or.inl rfl), check_eq γ (Or.inr rfl)]
      subst htEq
      refine ⟨α, hne, ht, fun I i j hij => ?_⟩
      rw [heq I i j, evalEntry_iden I hα]
      simp [hij]
    · obtain ⟨e₀', hs₀', ht₀', heq₀'⟩ := simplified_fcLang_equiv_fcLang (K := K) hfc' ht'
      obtain ⟨k, hk⟩ := evalEntry_singleDimOnes_simpFc (K := K) α hne hs₀' ht₀'
      have htype : t = (α, α) := by
        rcases t with ⟨β, γ⟩
        have check_eq_d : ∀ (d : ℕ+), (2 : ℕ+) ≤ d → (d : K) ^ k ≠ 0 →
            ∀ δ : SizeSym S, (δ = β ∨ δ = γ) → δ = α := by
          intro d hd2 hdk δ hδ
          by_contra hδα
          let I := singleDimOnes K Sch α hne d
          have h1 := heq I 2 2
          rw [evalEntry_hadamard, evalEntry_iden I hα, ← heq₀' I 2 2,
            hk d 2 2 (by simpa [singleDimOnes, MatInstance.dim_eq] using hd2)
              (by simpa [singleDimOnes, MatInstance.dim_eq] using hd2)] at h1
          have h2 : evalEntry I e 2 2 = 0 :=
            evalEntry_eq_zero_of_out_of_bounds I ht (fun h => by
              rcases hδ with rfl | rfl
              · have : (2 : ℕ+) ≤ 1 := by simpa [I, singleDimOnes, MatInstance.dim_eq,
                hδα] using h.1
                exact absurd this (by decide)
              · have : (2 : ℕ+) ≤ 1 := by simpa [I, singleDimOnes, MatInstance.dim_eq,
                hδα] using h.2
                exact absurd this (by decide))
          rw [h2] at h1
          simp only [I, singleDimOnes, MatInstance.dim_eq, ↓reduceIte, hd2, and_self, one_mul] at h1
          cases e₀'.hasDiagFactor <;> simp at h1 <;> exact hdk h1.symm
        rcases two_pow_or_three_pow_ne_zero (K := K) k with hd2 | hd3
        · rw [check_eq_d 2 (le_refl 2) hd2 β (Or.inl rfl),
              check_eq_d 2 (le_refl 2) hd2 γ (Or.inr rfl)]
        · rw [check_eq_d 3 (by decide) hd3 β (Or.inl rfl),
              check_eq_d 3 (by decide) hd3 γ (Or.inr rfl)]
      subst htype
      refine ⟨α, hne, ht, fun I i j hij => ?_⟩
      rw [heq I i j, evalEntry_hadamard, evalEntry_iden I hα]
      simp [hij]

/-- **Formalization Note witness for `prop:fcLang-diagonal-expressions`**: `I^1` is NOT a diagonal
expression under `def:diagonal-expressions` (since `def:diagonal-expressions` requires `α ≠ 1`). -/
public theorem iden_one_not_isDiagonal {K : Type*} [CommSemiring K] {Sch : MatSchema M S} :
    ¬ IsDiagonal K Sch (.iden .one) := by
  rintro ⟨α, hne, ht, _⟩
  cases ht
  exact hne rfl

/-- **Sharp characterization (`prop:simpleLang-diagonal-expressions`, scalar-multiplication-free
fragment)**: a well-typed scalar-multiplication-free `simple-MATLANG` expression `e` is diagonal
iff `e` is equivalent to `I^α` or `I^α ⊙ e'` for a non-diagonal scalar-free `simple-MATLANG`
expression `e' : (α, α)` with `α ≠ 1`. -/
public theorem simpleLang_isDiagonal_iff_scalarFree {K : Type*} [CommSemiring K] [Nontrivial K]
    {Sch : MatSchema M S} {e : MatlangExpr M S} {t : MatType S}
    (hsf : IsScalarFreeSimple Sch e) (ht : HasType Sch e t) :
    IsDiagonal K Sch e ↔
      ∃ α : SizeSym S, α ≠ .one ∧ α ∈ Sch.sizes ∧
        (Equiv K Sch e (.iden α) ∨
          ∃ e' : MatlangExpr M S, IsScalarFreeSimple Sch e' ∧ HasType Sch e' (α, α) ∧
            ¬ IsDiagonal K Sch e' ∧ Equiv K Sch e (.hadamard (.iden α) e')) := by
  constructor
  · intro hdiag
    have hd : e.hasDiagFactor = true :=
      (isDiagonal_iff_hasDiagFactor hsf.toSimple.toSimpFc ht).mp hdiag
    rcases t with ⟨α, β⟩
    obtain ⟨rfl, hne⟩ := hasDiagFactor_type_eq hsf.toSimple.toSimpFc ht hd
    have hα := ht.sizes_mem.1
    refine ⟨α, hne, hα, ?_⟩
    clear hdiag
    induction hsf with
    | mat _ => simp [hasDiagFactor] at hd
    | ones _ => simp [hasDiagFactor] at hd
    | iden _ =>
      cases ht
      exact Or.inl (fun _ _ _ => rfl)
    | trans h₁ ih =>
      cases ht with | trans ht₁ =>
      rcases ih hd ht₁ with heq | ⟨e', hsf', ht', hnd', heq⟩
      · refine Or.inl fun I i j => ?_
        rw [evalEntry_trans, heq I j i, evalEntry_iden I hα, evalEntry_iden I hα]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      · refine Or.inr ⟨.trans e', .trans hsf', .trans ht', ?_, ?_⟩
        · intro hdt
          apply hnd'
          rcases hdt with ⟨γ, hγ, htT, hz⟩
          cases htT with | trans htT =>
          have hEq := ht'.unique htT
          cases hEq
          exact ⟨α, hne, ht', fun I i j hij => hz I j i hij.symm⟩
        · intro I i j
          rw [evalEntry_trans, heq I j i, evalEntry_hadamard, evalEntry_hadamard,
            evalEntry_trans, evalEntry_iden I hα, evalEntry_iden I hα]
          by_cases hij : i = j <;> simp [hij, eq_comm]
    | @hadamard e₁ e₂ h₁ h₂ ih₁ ih₂ =>
      cases ht with | hadamard ht₁ ht₂ =>
      cases hd₁ : e₁.hasDiagFactor <;> cases hd₂ : e₂.hasDiagFactor
      · simp [hasDiagFactor, hd₁, hd₂] at hd
      · rcases ih₂ hd₂ ht₂ with heq₂ | ⟨e₂', hsf₂', ht₂', hnd₂', heq₂⟩
        · refine Or.inr ⟨e₁, h₁, ht₁, ?_, fun I i j => ?_⟩
          · rw [isDiagonal_iff_hasDiagFactor h₁.toSimple.toSimpFc ht₁]; simp [hd₁]
          · rw [evalEntry_hadamard, evalEntry_hadamard, heq₂ I i j, mul_comm]
        · refine Or.inr ⟨.hadamard e₁ e₂', .hadamard h₁ hsf₂', .hadamard ht₁ ht₂', ?_,
            fun I i j => ?_⟩
          · rw [isDiagonal_iff_hasDiagFactor
              (.hadamard h₁.toSimple.toSimpFc hsf₂'.toSimple.toSimpFc)
              (.hadamard ht₁ ht₂')]
            have hd₂' : e₂'.hasDiagFactor = false :=
              Bool.eq_false_iff.mpr fun h =>
                hnd₂' ((isDiagonal_iff_hasDiagFactor hsf₂'.toSimple.toSimpFc ht₂').mpr h)
            simp [hasDiagFactor, hd₁, hd₂']
          · rw [evalEntry_hadamard, heq₂ I i j, evalEntry_hadamard, evalEntry_hadamard,
              evalEntry_hadamard]
            ring
      · rcases ih₁ hd₁ ht₁ with heq₁ | ⟨e₁', hsf₁', ht₁', hnd₁', heq₁⟩
        · refine Or.inr ⟨e₂, h₂, ht₂, ?_, fun I i j => ?_⟩
          · rw [isDiagonal_iff_hasDiagFactor h₂.toSimple.toSimpFc ht₂]; simp [hd₂]
          · rw [evalEntry_hadamard, evalEntry_hadamard, heq₁ I i j]
        · refine Or.inr ⟨.hadamard e₁' e₂, .hadamard hsf₁' h₂, .hadamard ht₁' ht₂, ?_,
            fun I i j => ?_⟩
          · rw [isDiagonal_iff_hasDiagFactor
              (.hadamard hsf₁'.toSimple.toSimpFc h₂.toSimple.toSimpFc)
              (.hadamard ht₁' ht₂)]
            have hd₁' : e₁'.hasDiagFactor = false :=
              Bool.eq_false_iff.mpr fun h =>
                hnd₁' ((isDiagonal_iff_hasDiagFactor hsf₁'.toSimple.toSimpFc ht₁').mpr h)
            simp [hasDiagFactor, hd₁', hd₂]
          · rw [evalEntry_hadamard, heq₁ I i j, evalEntry_hadamard, evalEntry_hadamard,
              evalEntry_hadamard]
            ring
      · rcases ih₁ hd₁ ht₁ with heq₁ | ⟨e₁', hsf₁', ht₁', hnd₁', heq₁⟩
        · rcases ih₂ hd₂ ht₂ with heq₂ | ⟨e₂', hsf₂', ht₂', hnd₂', heq₂⟩
          · refine Or.inl fun I i j => ?_
            rw [evalEntry_hadamard, heq₁ I i j, heq₂ I i j, evalEntry_iden I hα]
            split_ifs <;> simp
          · refine Or.inr ⟨e₂', hsf₂', ht₂', hnd₂', fun I i j => ?_⟩
            rw [evalEntry_hadamard, heq₁ I i j, heq₂ I i j, evalEntry_hadamard,
              evalEntry_iden I hα]
            split_ifs <;> simp
        · rcases ih₂ hd₂ ht₂ with heq₂ | ⟨e₂', hsf₂', ht₂', hnd₂', heq₂⟩
          · refine Or.inr ⟨e₁', hsf₁', ht₁', hnd₁', fun I i j => ?_⟩
            rw [evalEntry_hadamard, heq₁ I i j, heq₂ I i j, evalEntry_hadamard,
              evalEntry_iden I hα]
            split_ifs <;> simp
          · refine Or.inr ⟨.hadamard e₁' e₂', .hadamard hsf₁' hsf₂', .hadamard ht₁' ht₂', ?_,
              fun I i j => ?_⟩
            · rw [isDiagonal_iff_hasDiagFactor
                (.hadamard hsf₁'.toSimple.toSimpFc hsf₂'.toSimple.toSimpFc)
                (.hadamard ht₁' ht₂')]
              have hd₁' : e₁'.hasDiagFactor = false :=
                Bool.eq_false_iff.mpr fun h =>
                  hnd₁' ((isDiagonal_iff_hasDiagFactor hsf₁'.toSimple.toSimpFc ht₁').mpr h)
              have hd₂' : e₂'.hasDiagFactor = false :=
                Bool.eq_false_iff.mpr fun h =>
                  hnd₂' ((isDiagonal_iff_hasDiagFactor hsf₂'.toSimple.toSimpFc ht₂').mpr h)
              simp [hasDiagFactor, hd₁', hd₂']
            · rw [evalEntry_hadamard, heq₁ I i j, heq₂ I i j, evalEntry_hadamard,
                evalEntry_hadamard, evalEntry_hadamard, evalEntry_hadamard, evalEntry_iden I hα]
              split_ifs <;> simp
    | mul_ones _ _ => simp [hasDiagFactor] at hd
  · rintro ⟨α, hne, hα, heq | ⟨e', hsf', ht', hnd', heq⟩⟩
    · exact (fcLang_isDiagonal_iff hsf.toSimple.toSimpFc.toFc ht).mpr
        ⟨α, hne, hα, Or.inl heq⟩
    · exact (fcLang_isDiagonal_iff hsf.toSimple.toSimpFc.toFc ht).mpr
        ⟨α, hne, hα, Or.inr ⟨e', hsf'.toSimple.toSimpFc.toFc, ht', hnd', heq⟩⟩

/-- **Formalization Note counterexample to literal `prop:simpleLang-diagonal-expressions`**:
when `simple-MATLANG` includes scalar multiplication `e₁ × e₂` (as in Section 5), the diagonal
`simple-MATLANG` expression `S × I^α` over schema `{S : (1, 1), α}` cannot be written as `I^α`
or `I^α ⊙ e'` for any non-diagonal `e' ∈ simple-MATLANG` (over any nontrivial commutative
semiring `K`). -/
public theorem simpleLang_diagonal_counterexample (K : Type*) [CommSemiring K] [Nontrivial K] :
    let Sch : MatSchema Unit Unit :=
      { mats := {()}
        sizes := {.one, .sym ()}
        typeOf := fun _ => (.one, .one)
        one_mem := by simp
        type_mem := fun _ _ => by simp }
    let e : MatlangExpr Unit Unit := .smul (.mat ()) (.iden (.sym ()))
    IsSimple Sch e ∧ HasType Sch e (.sym (), .sym ()) ∧ IsDiagonal K Sch e ∧
      ¬ Equiv K Sch e (.iden (.sym ())) ∧
      ∀ e' : MatlangExpr Unit Unit, IsSimple Sch e' → HasType Sch e' (.sym (), .sym ()) →
        IsDiagonal K Sch e' := by
  intro Sch e
  have hS : () ∈ Sch.mats := by simp [Sch]
  have hα : SizeSym.sym () ∈ Sch.sizes := by simp [Sch]
  have hsimp : IsSimple Sch e := .smul (.mat hS) (.iden hα)
  have ht : HasType Sch e (.sym (), .sym ()) := .smul (.mat hS) (.iden hα)
  have hdiag : IsDiagonal K Sch e := by
    rw [isDiagonal_iff_hasDiagFactor hsimp.toSimpFc ht]
    simp [e, hasDiagFactor]
  have hne_iden : ¬ Equiv K Sch e (.iden (.sym ())) := by
    intro heq
    let I0 : MatInstance K Sch :=
      { sizeVal := fun _ _ => 1
        sizeVal_one := rfl
        matVal := fun _ _ => Matrix.of fun _ _ => 0 }
    have h1 := heq I0 1 1
    rw [evalEntry_smul, evalEntry_mat I0 hS, evalEntry_iden I0 hα] at h1
    simp [I0, MatInstance.entry_eq, MatInstance.dim_eq] at h1
    exact one_ne_zero h1.symm
  have hall_diag : ∀ e' : MatlangExpr Unit Unit, IsSimple Sch e' →
      HasType Sch e' (.sym (), .sym ()) → IsDiagonal K Sch e' := by
    intro e' hs' ht'
    rw [isDiagonal_iff_hasDiagFactor hs'.toSimpFc ht']
    generalize hty : (SizeSym.sym (), SizeSym.sym ()) = ty at ht'
    induction hs' generalizing ty with
    | mat hA =>
      cases ht'
      simp [Sch] at hty
    | ones _ =>
      cases ht'
      simp at hty
    | iden _ =>
      cases ht'
      injection hty with h1 _
      subst h1
      simp [hasDiagFactor]
    | trans _ ih =>
      cases ht' with | trans ht' =>
      injection hty with h1 h2
      subst h1; subst h2
      exact ih _ rfl ht'
    | smul _ _ _ ih₂ =>
      cases ht' with | smul _ ht₂ => exact ih₂ _ hty ht₂
    | hadamard _ _ ih₁ _ =>
      cases ht' with | hadamard ht₁ _ =>
      simp [hasDiagFactor, ih₁ _ hty ht₁]
    | mul_ones _ _ =>
      cases ht' with | mul _ ht₂ =>
      cases ht₂
      simp at hty
  exact ⟨hsimp, ht, hdiag, hne_iden, hall_diag⟩

/-- **Sharp characterization of diagonal expressions in full `simple-MATLANG` (with `×`)**:
every diagonal `simple-MATLANG` expression `e : (α, α)` is equivalent to either `t × I^α` or
`I^α ⊙ e'` for a scalar `t ∈ simple-MATLANG` and a non-diagonal `e' ∈ simple-MATLANG`. -/
public theorem simpleLang_isDiagonal_sharp {K : Type*} [CommSemiring K] [Nontrivial K]
    {Sch : MatSchema M S} {e : MatlangExpr M S} {t : MatType S}
    (hs : IsSimple Sch e) (ht : HasType Sch e t) :
    IsDiagonal K Sch e ↔
      ∃ α : SizeSym S, α ≠ .one ∧ α ∈ Sch.sizes ∧
        ((∃ s : MatlangExpr M S, IsSimple Sch s ∧ HasType Sch s (.one, .one) ∧
            Equiv K Sch e (.smul s (.iden α))) ∨
          ∃ e' : MatlangExpr M S, IsSimple Sch e' ∧ HasType Sch e' (α, α) ∧
            ¬ IsDiagonal K Sch e' ∧ Equiv K Sch e (.hadamard (.iden α) e')) := by
  constructor
  · intro hdiag
    have hd : e.hasDiagFactor = true :=
      (isDiagonal_iff_hasDiagFactor hs.toSimpFc ht).mp hdiag
    rcases t with ⟨α, β⟩
    obtain ⟨rfl, hne⟩ := hasDiagFactor_type_eq hs.toSimpFc ht hd
    have hα := ht.sizes_mem.1
    refine ⟨α, hne, hα, ?_⟩
    clear hdiag
    induction hs with
    | mat _ => simp [hasDiagFactor] at hd
    | ones _ => simp [hasDiagFactor] at hd
    | iden _ =>
      cases ht
      refine Or.inl ⟨.ones .one, .ones Sch.one_mem, .ones Sch.one_mem, fun I i j => ?_⟩
      rw [evalEntry_smul, evalEntry_ones I Sch.one_mem]
      simp [MatInstance.dim_eq, I.sizeVal_one]
    | trans _ ih =>
      cases ht with | trans ht₁ =>
      rcases ih hd ht₁ with ⟨s, hs', hts', heq⟩ | ⟨e', he', hte', hnd', heq⟩
      · refine Or.inl ⟨s, hs', hts', fun I i j => ?_⟩
        rw [evalEntry_trans, heq I j i, evalEntry_smul, evalEntry_smul,
          evalEntry_iden I hα, evalEntry_iden I hα]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      · refine Or.inr ⟨.trans e', .trans he', .trans hte', ?_, fun I i j => ?_⟩
        · rw [isDiagonal_iff_hasDiagFactor (.trans he'.toSimpFc) (.trans hte')]
          have hnd'' : e'.hasDiagFactor = false :=
            Bool.eq_false_iff.mpr fun h =>
              hnd' ((isDiagonal_iff_hasDiagFactor he'.toSimpFc hte').mpr h)
          simp [hasDiagFactor, hnd'']
        · rw [evalEntry_trans, heq I j i, evalEntry_hadamard, evalEntry_hadamard,
            evalEntry_trans, evalEntry_iden I hα, evalEntry_iden I hα]
          by_cases hij : i = j <;> simp [hij, eq_comm]
    | smul hs₁ _ _ ih₂ =>
      cases ht with | smul ht₁ ht₂ =>
      rcases ih₂ hd ht₂ with ⟨s, hss, hts, heq⟩ | ⟨e', he', hte', hnd', heq⟩
      · refine Or.inl ⟨.hadamard _ s, .hadamard hs₁ hss, .hadamard ht₁ hts, fun I i j => ?_⟩
        rw [evalEntry_smul, heq I i j, evalEntry_smul, evalEntry_smul, evalEntry_hadamard]
        ring
      · refine Or.inr ⟨.smul _ e', .smul hs₁ he', .smul ht₁ hte', ?_, fun I i j => ?_⟩
        · rw [isDiagonal_iff_hasDiagFactor (.smul hs₁.toSimpFc he'.toSimpFc) (.smul ht₁ hte')]
          have hnd'' : e'.hasDiagFactor = false :=
            Bool.eq_false_iff.mpr fun h =>
              hnd' ((isDiagonal_iff_hasDiagFactor he'.toSimpFc hte').mpr h)
          simp [hasDiagFactor, hnd'']
        · rw [evalEntry_smul, heq I i j, evalEntry_hadamard, evalEntry_hadamard, evalEntry_smul]
          ring
    | @hadamard e₁ e₂ h₁ h₂ ih₁ ih₂ =>
      cases ht with | hadamard ht₁ ht₂ =>
      cases hd₁ : e₁.hasDiagFactor <;> cases hd₂ : e₂.hasDiagFactor
      · simp [hasDiagFactor, hd₁, hd₂] at hd
      · rcases ih₂ hd₂ ht₂ with ⟨s, hss, hts, heq₂⟩ | ⟨e₂', he₂', ht₂', hnd₂', heq₂⟩
        · refine Or.inr ⟨.smul s e₁, .smul hss h₁, .smul hts ht₁, ?_, fun I i j => ?_⟩
          · rw [isDiagonal_iff_hasDiagFactor (.smul hss.toSimpFc h₁.toSimpFc) (.smul hts ht₁)]
            simp [hasDiagFactor, hd₁]
          · rw [evalEntry_hadamard, heq₂ I i j, evalEntry_smul, evalEntry_hadamard, evalEntry_smul]
            ring
        · refine Or.inr ⟨.hadamard e₁ e₂', .hadamard h₁ he₂', .hadamard ht₁ ht₂', ?_,
            fun I i j => ?_⟩
          · rw [isDiagonal_iff_hasDiagFactor (.hadamard h₁.toSimpFc he₂'.toSimpFc)
              (.hadamard ht₁ ht₂')]
            have hnd'' : e₂'.hasDiagFactor = false :=
              Bool.eq_false_iff.mpr fun h =>
                hnd₂' ((isDiagonal_iff_hasDiagFactor he₂'.toSimpFc ht₂').mpr h)
            simp [hasDiagFactor, hd₁, hnd'']
          · rw [evalEntry_hadamard, heq₂ I i j, evalEntry_hadamard, evalEntry_hadamard,
              evalEntry_hadamard]
            ring
      · rcases ih₁ hd₁ ht₁ with ⟨s, hss, hts, heq₁⟩ | ⟨e₁', he₁', ht₁', hnd₁', heq₁⟩
        · refine Or.inr ⟨.smul s e₂, .smul hss h₂, .smul hts ht₂, ?_, fun I i j => ?_⟩
          · rw [isDiagonal_iff_hasDiagFactor (.smul hss.toSimpFc h₂.toSimpFc) (.smul hts ht₂)]
            simp [hasDiagFactor, hd₂]
          · rw [evalEntry_hadamard, heq₁ I i j, evalEntry_smul, evalEntry_hadamard, evalEntry_smul]
            ring
        · refine Or.inr ⟨.hadamard e₁' e₂, .hadamard he₁' h₂, .hadamard ht₁' ht₂, ?_,
            fun I i j => ?_⟩
          · rw [isDiagonal_iff_hasDiagFactor (.hadamard he₁'.toSimpFc h₂.toSimpFc)
              (.hadamard ht₁' ht₂)]
            have hnd'' : e₁'.hasDiagFactor = false :=
              Bool.eq_false_iff.mpr fun h =>
                hnd₁' ((isDiagonal_iff_hasDiagFactor he₁'.toSimpFc ht₁').mpr h)
            simp [hasDiagFactor, hnd'', hd₂]
          · rw [evalEntry_hadamard, heq₁ I i j, evalEntry_hadamard, evalEntry_hadamard,
              evalEntry_hadamard]
            ring
      · rcases ih₁ hd₁ ht₁ with ⟨s₁, hs₁', hts₁, heq₁⟩ | ⟨e₁', he₁', ht₁', hnd₁', heq₁⟩
        · rcases ih₂ hd₂ ht₂ with ⟨s₂, hs₂', hts₂, heq₂⟩ | ⟨e₂', he₂', ht₂', hnd₂', heq₂⟩
          · refine Or.inl ⟨.hadamard s₁ s₂, .hadamard hs₁' hs₂', .hadamard hts₁ hts₂,
              fun I i j => ?_⟩
            rw [evalEntry_hadamard, heq₁ I i j, heq₂ I i j, evalEntry_smul, evalEntry_smul,
              evalEntry_smul, evalEntry_hadamard, evalEntry_iden I hα]
            split_ifs <;> ring
          · refine Or.inr ⟨.smul s₁ e₂', .smul hs₁' he₂', .smul hts₁ ht₂', ?_, fun I i j => ?_⟩
            · rw [isDiagonal_iff_hasDiagFactor (.smul hs₁'.toSimpFc he₂'.toSimpFc)
                (.smul hts₁ ht₂')]
              have hnd'' : e₂'.hasDiagFactor = false :=
                Bool.eq_false_iff.mpr fun h =>
                  hnd₂' ((isDiagonal_iff_hasDiagFactor he₂'.toSimpFc ht₂').mpr h)
              simp [hasDiagFactor, hnd'']
            · rw [evalEntry_hadamard, heq₁ I i j, heq₂ I i j, evalEntry_smul, evalEntry_hadamard,
                evalEntry_hadamard, evalEntry_smul, evalEntry_iden I hα]
              split_ifs <;> ring
        · rcases ih₂ hd₂ ht₂ with ⟨s₂, hs₂', hts₂, heq₂⟩ | ⟨e₂', he₂', ht₂', hnd₂', heq₂⟩
          · refine Or.inr ⟨.smul s₂ e₁', .smul hs₂' he₁', .smul hts₂ ht₁', ?_, fun I i j => ?_⟩
            · rw [isDiagonal_iff_hasDiagFactor (.smul hs₂'.toSimpFc he₁'.toSimpFc)
                (.smul hts₂ ht₁')]
              have hnd'' : e₁'.hasDiagFactor = false :=
                Bool.eq_false_iff.mpr fun h =>
                  hnd₁' ((isDiagonal_iff_hasDiagFactor he₁'.toSimpFc ht₁').mpr h)
              simp [hasDiagFactor, hnd'']
            · rw [evalEntry_hadamard, heq₁ I i j, heq₂ I i j, evalEntry_smul, evalEntry_hadamard,
                evalEntry_hadamard, evalEntry_smul, evalEntry_iden I hα]
              split_ifs <;> ring
          · refine Or.inr ⟨.hadamard e₁' e₂', .hadamard he₁' he₂', .hadamard ht₁' ht₂', ?_,
              fun I i j => ?_⟩
            · rw [isDiagonal_iff_hasDiagFactor (.hadamard he₁'.toSimpFc he₂'.toSimpFc)
                (.hadamard ht₁' ht₂')]
              have hnd₁'' : e₁'.hasDiagFactor = false :=
                Bool.eq_false_iff.mpr fun h =>
                  hnd₁' ((isDiagonal_iff_hasDiagFactor he₁'.toSimpFc ht₁').mpr h)
              have hnd₂'' : e₂'.hasDiagFactor = false :=
                Bool.eq_false_iff.mpr fun h =>
                  hnd₂' ((isDiagonal_iff_hasDiagFactor he₂'.toSimpFc ht₂').mpr h)
              simp [hasDiagFactor, hnd₁'', hnd₂'']
            · rw [evalEntry_hadamard, heq₁ I i j, heq₂ I i j, evalEntry_hadamard,
                evalEntry_hadamard, evalEntry_hadamard, evalEntry_hadamard, evalEntry_iden I hα]
              split_ifs <;> ring
    | mul_ones _ _ => simp [hasDiagFactor] at hd
  · rintro ⟨α, hne, hα, ⟨s, hss, hts, heq⟩ | ⟨e', he', hte', hnd', heq⟩⟩
    · have heq' : Equiv K Sch e
          (.hadamard (.iden α) (.smul s (.mul (.ones α) (.trans (.ones α))))) := by
        intro I i j
        rw [heq I i j, evalEntry_smul, evalEntry_hadamard, evalEntry_smul,
          evalEntry_mul I (.ones hα) (.trans (.ones hα)), evalEntry_iden I hα]
        have h1 : (I.dim .one Sch.one_mem : ℕ) = 1 := by simp [MatInstance.dim_eq, I.sizeVal_one]
        rw [sum_fin_congr h1 (fun k => evalEntry I (.ones α) i (succPNat k) *
          evalEntry I (.trans (.ones α)) (succPNat k) j), Fin.sum_univ_one]
        simp only [Fin.val_zero, succPNat_zero, evalEntry_trans, evalEntry_ones I hα]
        by_cases hij : i ≤ I.dim α hα ∧ i = j
        · rcases hij with ⟨hi, rfl⟩; simp [hi]
        · simp [hij]
      have hnd'' : ¬ IsDiagonal K Sch (.smul s (.mul (.ones α) (.trans (.ones α)))) := by
        rw [isDiagonal_iff_hasDiagFactor (.smul hss.toSimpFc (.mul_ones_trans (.ones hα) hα))
          (.smul hts (.mul (.ones hα) (.trans (.ones hα))))]
        simp [hasDiagFactor]
      exact (fcLang_isDiagonal_iff hs.toSimpFc.toFc ht).mpr
        ⟨α, hne, hα, Or.inr ⟨_, (IsSimpFc.smul hss.toSimpFc (.mul_ones_trans (.ones hα) hα)).toFc,
          HasType.smul hts (.mul (.ones hα) (.trans (.ones hα))), hnd'', heq'⟩⟩
    · exact (fcLang_isDiagonal_iff hs.toSimpFc.toFc ht).mpr
        ⟨α, hne, hα, Or.inr ⟨e', he'.toSimpFc.toFc, hte', hnd', heq⟩⟩

end MatlangExpr

end

namespace MatlangExpr

public theorem hasDiagFactor_mat {M S : Type*} [DecidableEq S] (A : M) :
    (MatlangExpr.mat (S := S) A).hasDiagFactor = false := rfl
public theorem hasDiagFactor_ones {M S : Type*} [DecidableEq S] (α : SizeSym S) :
    (MatlangExpr.ones (M := M) α).hasDiagFactor = false := rfl
public theorem hasDiagFactor_iden {M S : Type*} [DecidableEq S] (α : SizeSym S) :
    (MatlangExpr.iden (M := M) α).hasDiagFactor = decide (α ≠ .one) := rfl
public theorem hasDiagFactor_trans {M S : Type*} [DecidableEq S] (e : MatlangExpr M S) :
    e.trans.hasDiagFactor = e.hasDiagFactor := rfl
public theorem hasDiagFactor_mul {M S : Type*} [DecidableEq S] (e₁ e₂ : MatlangExpr M S) :
    (e₁.mul e₂).hasDiagFactor = false := rfl
public theorem hasDiagFactor_add {M S : Type*} [DecidableEq S] (e₁ e₂ : MatlangExpr M S) :
    (e₁.add e₂).hasDiagFactor = false := rfl
public theorem hasDiagFactor_smul {M S : Type*} [DecidableEq S] (e₁ e₂ : MatlangExpr M S) :
    (e₁.smul e₂).hasDiagFactor = e₂.hasDiagFactor := rfl
public theorem hasDiagFactor_hadamard {M S : Type*} [DecidableEq S] (e₁ e₂ : MatlangExpr M S) :
    (e₁.hadamard e₂).hasDiagFactor = (e₁.hasDiagFactor || e₂.hasDiagFactor) := rfl

end MatlangExpr

end Papers.arxiv_2310_04118
