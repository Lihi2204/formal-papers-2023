module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss and Csaba Sándor,
   "Unique representations of integers by linear forms", arXiv:2303.09878,
   https://arxiv.org/abs/2303.09878, Journal of Combinatorial Theory, Series A (2025),
   doi:10.1016/j.jcta.2025.106007. Original paper copyright (c) 2023-2025 Sándor Z. Kiss and
   Csaba Sándor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Ring

/-!
# Definitions and Digit-Sum API for Unique Representations by Linear Forms

Core definitions and base-$b$ digit-sum characterizations for Sándor Z. Kiss and Csaba Sándor,
*"Unique representations of integers by linear forms"*
([arXiv:2303.09878](https://arxiv.org/abs/2303.09878)):

1. Additive representation sets and counting functions $R_{A,k}(n)$, $R_{A,k}^{\le}(n)$, and
   $R_{A,\underline{\lambda}}(n)$ for linear forms over $\mathbb{N}$.
2. Prefix products $U_i, V_i$ (`partialProd`) and mixed-radix exponent sets $S$ and $T$
   (`exponentSFin`, `exponentSInf`, `exponentTFin`, `exponentTInf`, `exponentTInfLast`), indexed
   0-based so `u 0`, `v 0` denote $u_1, v_1$.
3. Base-$b$ coefficient sets $\Lambda_b$ (`coeffSetFin`, `coeffSetInf`) and restricted base-$b$
   digit-sum sets $A_b$ (`digitSums`, `digitSetFin`, `digitSetInf`, `digitSetInfLast`), together
   with their base-$b$ digit characterization via `(a / b ^ t) % b = 0`.

## Main declarations

* `Papers.arxiv_2303_09878.repSet`, `Papers.arxiv_2303_09878.repCount`,
  `Papers.arxiv_2303_09878.orderedRepSet`, `Papers.arxiv_2303_09878.orderedRepCount`,
  `Papers.arxiv_2303_09878.linearRepSet`, `Papers.arxiv_2303_09878.linearRepCount`.
* `Papers.arxiv_2303_09878.partialProd`, `Papers.arxiv_2303_09878.exponentSFin`,
  `Papers.arxiv_2303_09878.exponentSInf`, `Papers.arxiv_2303_09878.exponentTFin`,
  `Papers.arxiv_2303_09878.exponentTInf`, `Papers.arxiv_2303_09878.exponentTInfLast`.
* `Papers.arxiv_2303_09878.coeffSetFin`, `Papers.arxiv_2303_09878.coeffSetInf`,
  `Papers.arxiv_2303_09878.digitSums`, `Papers.arxiv_2303_09878.digitSetFin`,
  `Papers.arxiv_2303_09878.digitSetInf`, `Papers.arxiv_2303_09878.digitSetInfLast`.
* `Papers.arxiv_2303_09878.mem_digitSums_iff_forall_mod_eq_zero`,
  `Papers.arxiv_2303_09878.mem_digitSums_finset_iff`,
  `Papers.arxiv_2303_09878.digitSums_inter_Iio_pow`.

## Source correspondence

Corresponds to Section 1 (`main.tex`, lines 75–143) of `arXiv:2303.09878`:
* Representation functions $R_{A,k}(n)$, $R_{A,k}^{\le}(n)$, $R_{A,\underline{\lambda}}(n)$
  (`main.tex`, lines 76–87): `repSet`, `repCount`, `orderedRepSet`, `orderedRepCount`,
  `linearRepSet`, `linearRepCount`.
* Partial products $U_i, V_i$ and exponent sets $S(\dots), T(\dots)$ (`main.tex`, lines 99–124):
  `partialProd`, `exponentSFin`, `exponentSInf`, `exponentTFin`, `exponentTInf`,
  `exponentTInfLast`.
* Coefficient sets $\Lambda_\lambda(\dots)$ and digit sets $A_\lambda(\dots)$ (`main.tex`,
  lines 126–142): `coeffSetFin`, `coeffSetInf`, `digitSums`, `digitSetFin`, `digitSetInf`,
  `digitSetInfLast`.

## Formalization Notes

None in the Section 1 definitions; sequences $(u_1, u_2, \dots)$ and $(v_1, v_2, \dots)$ are
indexed 0-based as `u v : ℕ → ℕ`, and restricted base-$b$ digit sums over possibly infinite
exponent sets $T \subseteq \mathbb{N}$ are modeled via finitely supported digit functions
`δ : ℕ →₀ ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2303_09878

/-! ### 1. Additive representation sets and counting functions -/

/-- The set of `k`-tuples `a : Fin k → ℕ` with entries in `A` summing to `n`. -/
def repSet (A : Set ℕ) (k n : ℕ) : Set (Fin k → ℕ) :=
  {a | (∀ i, a i ∈ A) ∧ ∑ i, a i = n}

theorem repSet_def (A : Set ℕ) (k n : ℕ) :
    repSet A k n = {a | (∀ i, a i ∈ A) ∧ ∑ i, a i = n} := rfl

@[simp]
theorem mem_repSet_iff {A : Set ℕ} {k n : ℕ} {a : Fin k → ℕ} :
    a ∈ repSet A k n ↔ (∀ i, a i ∈ A) ∧ ∑ i, a i = n := Iff.rfl

/-- The unweighted `k`-fold representation count $R_{A,k}(n)$, defined as `(repSet A k n).ncard`. -/
noncomputable def repCount (A : Set ℕ) (k n : ℕ) : ℕ := (repSet A k n).ncard

theorem repCount_def (A : Set ℕ) (k n : ℕ) : repCount A k n = (repSet A k n).ncard := rfl

/-- For any `A : Set ℕ` and `k, n : ℕ`, `repSet A k n` is finite. -/
theorem repSet_finite (A : Set ℕ) (k n : ℕ) : (repSet A k n).Finite := by
  refine (Set.Finite.pi fun _ : Fin k ↦ Set.finite_Iic n).subset ?_
  rintro a ⟨-, rfl⟩ i -
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The set of monotone `k`-tuples `a : Fin k → ℕ` with entries in `A` summing to `n`. -/
def orderedRepSet (A : Set ℕ) (k n : ℕ) : Set (Fin k → ℕ) :=
  {a | (∀ i, a i ∈ A) ∧ Monotone a ∧ ∑ i, a i = n}

theorem orderedRepSet_def (A : Set ℕ) (k n : ℕ) :
    orderedRepSet A k n = {a | (∀ i, a i ∈ A) ∧ Monotone a ∧ ∑ i, a i = n} := rfl

@[simp]
theorem mem_orderedRepSet_iff {A : Set ℕ} {k n : ℕ} {a : Fin k → ℕ} :
    a ∈ orderedRepSet A k n ↔ (∀ i, a i ∈ A) ∧ Monotone a ∧ ∑ i, a i = n := Iff.rfl

/-- The ordered `k`-fold representation count $R_{A,k}^{\le}(n)$, defined as
`(orderedRepSet A k n).ncard`. -/
noncomputable def orderedRepCount (A : Set ℕ) (k n : ℕ) : ℕ := (orderedRepSet A k n).ncard

theorem orderedRepCount_def (A : Set ℕ) (k n : ℕ) :
    orderedRepCount A k n = (orderedRepSet A k n).ncard := rfl

/-- For any `A : Set ℕ` and `k, n : ℕ`, `orderedRepSet A k n` is finite. -/
theorem orderedRepSet_finite (A : Set ℕ) (k n : ℕ) : (orderedRepSet A k n).Finite :=
  (repSet_finite A k n).subset fun _ ha ↦ ⟨ha.1, ha.2.2⟩

/-- The set of `m`-tuples `a : Fin m → ℕ` with entries in `A` satisfying
`∑ i, lam i * a i = n`. -/
def linearRepSet (A : Set ℕ) {m : ℕ} (lam : Fin m → ℕ) (n : ℕ) : Set (Fin m → ℕ) :=
  {a | (∀ i, a i ∈ A) ∧ ∑ i, lam i * a i = n}

theorem linearRepSet_def (A : Set ℕ) {m : ℕ} (lam : Fin m → ℕ) (n : ℕ) :
    linearRepSet A lam n = {a | (∀ i, a i ∈ A) ∧ ∑ i, lam i * a i = n} := rfl

@[simp]
theorem mem_linearRepSet_iff {A : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ} {a : Fin m → ℕ} :
    a ∈ linearRepSet A lam n ↔ (∀ i, a i ∈ A) ∧ ∑ i, lam i * a i = n := Iff.rfl

/-- The linear-form representation count $R_{A,\underline{\lambda}}(n)$, defined as
`(linearRepSet A lam n).ncard`. -/
noncomputable def linearRepCount (A : Set ℕ) {m : ℕ} (lam : Fin m → ℕ) (n : ℕ) : ℕ :=
  (linearRepSet A lam n).ncard

theorem linearRepCount_def (A : Set ℕ) {m : ℕ} (lam : Fin m → ℕ) (n : ℕ) :
    linearRepCount A lam n = (linearRepSet A lam n).ncard := rfl

/-- Inclusion monotonicity of `linearRepSet` in the digit set `A`. -/
theorem linearRepSet_mono_left {A B : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ} (hAB : A ⊆ B) :
    linearRepSet A lam n ⊆ linearRepSet B lam n :=
  fun _ ha ↦ ⟨fun i ↦ hAB (ha.1 i), ha.2⟩

/-- When all coefficients `lam i` satisfy `1 ≤ lam i`, `linearRepSet A lam n` is finite. -/
theorem linearRepSet_finite {A : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ}
    (hlam : ∀ i, 1 ≤ lam i) : (linearRepSet A lam n).Finite := by
  refine (Set.Finite.pi fun _ : Fin m ↦ Set.finite_Iic n).subset ?_
  rintro a ⟨-, rfl⟩ i -
  calc
    a i = 1 * a i := (one_mul _).symm
    _ ≤ lam i * a i := Nat.mul_le_mul_right (a i) (hlam i)
    _ ≤ ∑ j, lam j * a j :=
      Finset.single_le_sum (f := fun j ↦ lam j * a j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Under `1 ≤ lam i`, `linearRepCount A lam n = 0` iff `linearRepSet A lam n = ∅`. -/
theorem linearRepCount_eq_zero_iff {A : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ}
    (hlam : ∀ i, 1 ≤ lam i) :
    linearRepCount A lam n = 0 ↔ linearRepSet A lam n = ∅ :=
  Set.ncard_eq_zero (linearRepSet_finite hlam)

/-- Under `1 ≤ lam i`, `linearRepCount A lam n = 0` iff no tuple in `A` represents `n`. -/
theorem linearRepCount_eq_zero_iff_forall {A : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ}
    (hlam : ∀ i, 1 ≤ lam i) :
    linearRepCount A lam n = 0 ↔ ∀ a : Fin m → ℕ, (∀ i, a i ∈ A) → ∑ i, lam i * a i ≠ n := by
  rw [linearRepCount_eq_zero_iff hlam, Set.eq_empty_iff_forall_notMem]
  simp only [mem_linearRepSet_iff, not_and]

/-- Under `1 ≤ lam i`, `0 < linearRepCount A lam n` iff `n` has a representation with entries in
`A`. -/
theorem linearRepCount_pos_iff {A : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ}
    (hlam : ∀ i, 1 ≤ lam i) :
    0 < linearRepCount A lam n ↔ ∃ a : Fin m → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, lam i * a i = n :=
  Set.ncard_pos (linearRepSet_finite hlam)

/-- Under `1 ≤ lam i`, `linearRepCount A lam n = 1` iff there exists a unique tuple
`a : Fin m → ℕ` with entries in `A` satisfying `∑ i, lam i * a i = n`. -/
theorem linearRepCount_eq_one_iff {A : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ}
    (hlam : ∀ i, 1 ≤ lam i) :
    linearRepCount A lam n = 1 ↔ ∃! a : Fin m → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, lam i * a i = n := by
  have hfin := linearRepSet_finite (A := A) (n := n) hlam
  rw [linearRepCount_def, Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : a ∈ linearRepSet A lam n :=
      hfin.mem_toFinset.mp (ha.symm ▸ Finset.mem_singleton_self a)
    exact ⟨a, hmem, fun b hb ↦ Finset.mem_singleton.mp (ha ▸ hfin.mem_toFinset.mpr hb)⟩
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, Finset.ext fun b ↦ ?_⟩
    rw [hfin.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun hb ↦ huniq b hb, fun hb ↦ hb.symm ▸ ha⟩

/-- Under `1 ≤ lam i`, `2 ≤ linearRepCount A lam n` iff `linearRepSet A lam n` contains two
distinct tuples. -/
theorem two_le_linearRepCount_iff {A : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ}
    (hlam : ∀ i, 1 ≤ lam i) :
    2 ≤ linearRepCount A lam n ↔
      ∃ a b : Fin m → ℕ, a ∈ linearRepSet A lam n ∧ b ∈ linearRepSet A lam n ∧ a ≠ b :=
  Set.one_lt_ncard_iff (linearRepSet_finite hlam)

/-- Under `1 ≤ lam i`, `linearRepCount` is monotone with respect to `A ⊆ B`. -/
theorem linearRepCount_mono_left {A B : Set ℕ} {m : ℕ} {lam : Fin m → ℕ} {n : ℕ}
    (hlam : ∀ i, 1 ≤ lam i) (hAB : A ⊆ B) :
    linearRepCount A lam n ≤ linearRepCount B lam n :=
  Set.ncard_le_ncard (linearRepSet_mono_left hAB) (linearRepSet_finite hlam)

/-! ### 2. Prefix products and mixed-radix exponent sets $S$ and $T$ -/

/-- Prefix product $U_i = \prod_{r=0}^{i-1} u(r)$ of a sequence `u : ℕ → ℕ`. -/
def partialProd (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ r ∈ Finset.range i, u r

/-- Definitional unfolding of `partialProd`. -/
theorem partialProd_def (u : ℕ → ℕ) (i : ℕ) : partialProd u i = ∏ r ∈ Finset.range i, u r := rfl

@[simp]
theorem partialProd_zero (u : ℕ → ℕ) : partialProd u 0 = 1 :=
  Finset.prod_range_zero u

@[simp]
theorem partialProd_succ (u : ℕ → ℕ) (i : ℕ) :
    partialProd u (i + 1) = partialProd u i * u i :=
  Finset.prod_range_succ u i

/-- Positivity of `partialProd u i` when `1 ≤ u r` for all `r < i`. -/
theorem partialProd_pos {u : ℕ → ℕ} {i : ℕ} (hu : ∀ r < i, 1 ≤ u r) : 0 < partialProd u i := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [partialProd_succ]
    exact Nat.mul_pos (ih fun r hr ↦ hu r (Nat.lt_succ_of_lt hr)) (hu m (Nat.lt_succ_self m))

/-- Lower bound `1 ≤ partialProd u i` when `1 ≤ u r` for all `r < i`. -/
theorem one_le_partialProd {u : ℕ → ℕ} {i : ℕ} (hu : ∀ r < i, 1 ≤ u r) : 1 ≤ partialProd u i :=
  partialProd_pos hu

/-- Congruence of `partialProd u i` from pointwise agreement on `r < i`. -/
theorem partialProd_congr {u₁ u₂ : ℕ → ℕ} {i : ℕ} (hu : ∀ r < i, u₁ r = u₂ r) :
    partialProd u₁ i = partialProd u₂ i :=
  Finset.prod_congr rfl fun r hr ↦ hu r (Finset.mem_range.mp hr)

/-- Updating `u` at index `h` does not change `partialProd` at any length `i ≤ h`. -/
theorem partialProd_update_of_le {u : ℕ → ℕ} {i h w : ℕ} (hi : i ≤ h) :
    partialProd (Function.update u h w) i = partialProd u i :=
  partialProd_congr fun _ hr ↦ Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hr hi)) w u

/-- Updating `u` at index `h` does not change `partialProd` at length `h`. -/
theorem partialProd_update_self (u : ℕ → ℕ) (h w : ℕ) :
    partialProd (Function.update u h w) h = partialProd u h :=
  partialProd_update_of_le le_rfl

/-- Evaluating `partialProd (Function.update u h w)` at `h + 1` multiplies `partialProd u h`
by `w`. -/
theorem partialProd_update_succ (u : ℕ → ℕ) (h w : ℕ) :
    partialProd (Function.update u h w) (h + 1) = partialProd u h * w := by
  rw [partialProd_succ, partialProd_update_self, Function.update_self]

/-- Exponential growth `2 ^ i ≤ partialProd u i` when `2 ≤ u r` for all `r < i`. -/
theorem two_pow_le_partialProd {u : ℕ → ℕ} {i : ℕ} (hu : ∀ r < i, 2 ≤ u r) :
    2 ^ i ≤ partialProd u i := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, partialProd_succ]
    exact Nat.mul_le_mul (ih fun r hr ↦ hu r (Nat.lt_succ_of_lt hr)) (hu m (Nat.lt_succ_self m))

/-- Each factor `u r` with `r < i` divides `partialProd u i`. -/
theorem dvd_partialProd_of_lt (u : ℕ → ℕ) {r i : ℕ} (hr : r < i) : u r ∣ partialProd u i :=
  Finset.dvd_prod_of_mem u (Finset.mem_range.mpr hr)

private def mixedRadix (bound weight : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {x | ∃ c : Fin k → ℕ, (∀ h : Fin k, c h < bound h) ∧ x = ∑ h : Fin k, c h * weight h}

private lemma mixedRadix_zero (b w : ℕ → ℕ) : mixedRadix b w 0 = {0} := by
  ext x
  simp only [mixedRadix, Set.mem_ofPred_eq, IsEmpty.forall_iff, Finset.univ_eq_empty,
    Finset.sum_empty, true_and, exists_const, Set.mem_singleton_iff]

private lemma mixedRadix_finite (b w : ℕ → ℕ) (k : ℕ) : (mixedRadix b w k).Finite := by
  refine ((Set.Finite.pi fun h : Fin k ↦ Set.finite_Iio (b h)).image
    fun c : Fin k → ℕ ↦ ∑ h : Fin k, c h * w h).subset ?_
  rintro x ⟨c, hc, rfl⟩
  exact ⟨c, fun h _ ↦ hc h, rfl⟩

private lemma mixedRadix_congr {b₁ b₂ w₁ w₂ : ℕ → ℕ} {k : ℕ}
    (hb : ∀ r < k, b₁ r = b₂ r) (hw : ∀ r < k, w₁ r = w₂ r) :
    mixedRadix b₁ w₁ k = mixedRadix b₂ w₂ k := by
  ext x
  simp only [mixedRadix, Set.mem_ofPred_eq]
  refine exists_congr fun c ↦ and_congr (forall_congr' fun h ↦ by rw [hb h h.isLt]) ?_
  exact Eq.congr_right (Finset.sum_congr rfl fun h _ ↦ by rw [hw h h.isLt])

private lemma mixedRadix_mono {b w : ℕ → ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hb : ∀ r < k₂, 1 ≤ b r) : mixedRadix b w k₁ ⊆ mixedRadix b w k₂ := by
  induction hk with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    refine (ih fun r hr ↦ hb r (Nat.lt_succ_of_lt hr)).trans ?_
    rintro x ⟨c, hc, rfl⟩
    refine ⟨Fin.snoc c 0, ?_, ?_⟩
    · intro h
      refine Fin.lastCases ?_ ?_ h
      · have hm := hb m (Nat.lt_succ_self m)
        simp only [Fin.snoc_last, Fin.val_last]
        omega
      · intro r
        simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hc r
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, zero_mul, add_zero]

private lemma mixedRadix_update_one {b₁ b₂ w₁ w₂ : ℕ → ℕ} {h : ℕ} (hb_last : b₁ h = 1)
    (hb : ∀ r < h, b₁ r = b₂ r) (hw : ∀ r < h, w₁ r = w₂ r) :
    mixedRadix b₁ w₁ (h + 1) = mixedRadix b₂ w₂ h := by
  ext x
  simp only [mixedRadix, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hlast : c (Fin.last h) = 0 := by
      have hlt := hc (Fin.last h)
      simp only [Fin.val_last, hb_last, Nat.lt_one_iff] at hlt
      exact hlt
    refine ⟨fun r ↦ c r.castSucc, fun r ↦ ?_, ?_⟩
    · have hlt := hc r.castSucc
      rwa [Fin.val_castSucc, hb r r.isLt] at hlt
    · rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Fin.val_castSucc, hw r r.isLt]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Fin.snoc c 0, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simp only [Fin.snoc_last, Fin.val_last, hb_last, zero_lt_one]
      · intro r'
        simp only [Fin.snoc_castSucc, Fin.val_castSucc, hb r' r'.isLt]
        exact hc r'
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hw r r.isLt]

/-- Finite mixed-radix exponent set $S(u_1, v_1, \dots, u_{k-1}, v_{k-1}, u_k)$ consisting of sums
$\sum_{h=0}^{k-1} i_h U_h V_h$ with $0 \le i_h < u_{h+1}$. -/
def exponentSFin (u v : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {s | ∃ i : Fin k → ℕ, (∀ h : Fin k, i h < u h) ∧
    s = ∑ h : Fin k, i h * (partialProd u h * partialProd v h)}

/-- Definitional unfolding of `exponentSFin`. -/
theorem exponentSFin_def (u v : ℕ → ℕ) (k : ℕ) :
    exponentSFin u v k = {s | ∃ i : Fin k → ℕ, (∀ h : Fin k, i h < u h) ∧
      s = ∑ h : Fin k, i h * (partialProd u h * partialProd v h)} := rfl

theorem mem_exponentSFin_iff {u v : ℕ → ℕ} {k s : ℕ} :
    s ∈ exponentSFin u v k ↔ ∃ i : Fin k → ℕ, (∀ h : Fin k, i h < u h) ∧
      s = ∑ h : Fin k, i h * (partialProd u h * partialProd v h) := Iff.rfl

/-- Infinite mixed-radix exponent set $S(u_1, v_1, \dots) = \bigcup_{k \ge 1} S_k$. -/
def exponentSInf (u v : ℕ → ℕ) : Set ℕ :=
  ⋃ k ∈ {k : ℕ | 1 ≤ k}, exponentSFin u v k

/-- Definitional unfolding of `exponentSInf`. -/
theorem exponentSInf_def (u v : ℕ → ℕ) :
    exponentSInf u v = ⋃ k ∈ {k : ℕ | 1 ≤ k}, exponentSFin u v k := rfl

theorem mem_exponentSInf_iff {u v : ℕ → ℕ} {s : ℕ} :
    s ∈ exponentSInf u v ↔ ∃ k, 1 ≤ k ∧ s ∈ exponentSFin u v k := by
  simp only [exponentSInf_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- Finite mixed-radix exponent set $T(u_1, v_1, \dots, u_k, v_k)$ consisting of sums
$\sum_{h=0}^{k-1} j_h U_{h+1} V_h$ with $0 \le j_h < v_{h+1}$. -/
def exponentTFin (u v : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {t | ∃ j : Fin k → ℕ, (∀ h : Fin k, j h < v h) ∧
    t = ∑ h : Fin k, j h * (partialProd u ((h : ℕ) + 1) * partialProd v h)}

/-- Definitional unfolding of `exponentTFin`. -/
theorem exponentTFin_def (u v : ℕ → ℕ) (k : ℕ) :
    exponentTFin u v k = {t | ∃ j : Fin k → ℕ, (∀ h : Fin k, j h < v h) ∧
      t = ∑ h : Fin k, j h * (partialProd u ((h : ℕ) + 1) * partialProd v h)} := rfl

theorem mem_exponentTFin_iff {u v : ℕ → ℕ} {k t : ℕ} :
    t ∈ exponentTFin u v k ↔ ∃ j : Fin k → ℕ, (∀ h : Fin k, j h < v h) ∧
      t = ∑ h : Fin k, j h * (partialProd u ((h : ℕ) + 1) * partialProd v h) := Iff.rfl

/-- Infinite mixed-radix exponent set $T(u_1, v_1, \dots) = \bigcup_{k \ge 1} T_k$. -/
def exponentTInf (u v : ℕ → ℕ) : Set ℕ :=
  ⋃ k ∈ {k : ℕ | 1 ≤ k}, exponentTFin u v k

/-- Definitional unfolding of `exponentTInf`. -/
theorem exponentTInf_def (u v : ℕ → ℕ) :
    exponentTInf u v = ⋃ k ∈ {k : ℕ | 1 ≤ k}, exponentTFin u v k := rfl

theorem mem_exponentTInf_iff {u v : ℕ → ℕ} {t : ℕ} :
    t ∈ exponentTInf u v ↔ ∃ k, 1 ≤ k ∧ t ∈ exponentTFin u v k := by
  simp only [exponentTInf_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- Mixed-radix exponent set $T(u_1, v_1, \dots, u_k, \infty)$ with unbounded top coordinate
$j_{k-1} \in \mathbb{N}$. -/
def exponentTInfLast (u v : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {t | ∃ (j : Fin (k - 1) → ℕ) (jLast : ℕ), (∀ h : Fin (k - 1), j h < v h) ∧
    t = (∑ h : Fin (k - 1), j h * (partialProd u ((h : ℕ) + 1) * partialProd v h)) +
      jLast * (partialProd u k * partialProd v (k - 1))}

/-- Definitional unfolding of `exponentTInfLast`. -/
theorem exponentTInfLast_def (u v : ℕ → ℕ) (k : ℕ) :
    exponentTInfLast u v k =
      {t | ∃ (j : Fin (k - 1) → ℕ) (jLast : ℕ), (∀ h : Fin (k - 1), j h < v h) ∧
        t = (∑ h : Fin (k - 1), j h * (partialProd u ((h : ℕ) + 1) * partialProd v h)) +
          jLast * (partialProd u k * partialProd v (k - 1))} := rfl

theorem mem_exponentTInfLast_iff {u v : ℕ → ℕ} {k t : ℕ} :
    t ∈ exponentTInfLast u v k ↔
      ∃ (j : Fin (k - 1) → ℕ) (jLast : ℕ), (∀ h : Fin (k - 1), j h < v h) ∧
        t = (∑ h : Fin (k - 1), j h * (partialProd u ((h : ℕ) + 1) * partialProd v h)) +
          jLast * (partialProd u k * partialProd v (k - 1)) := Iff.rfl

@[simp]
theorem exponentSFin_zero (u v : ℕ → ℕ) : exponentSFin u v 0 = {0} :=
  mixedRadix_zero u (fun n ↦ partialProd u n * partialProd v n)

@[simp]
theorem exponentTFin_zero (u v : ℕ → ℕ) : exponentTFin u v 0 = {0} :=
  mixedRadix_zero v (fun n ↦ partialProd u (n + 1) * partialProd v n)

/-- Zero belongs to `exponentSFin u v k` whenever `1 ≤ u r` for all `r < k`. -/
theorem zero_mem_exponentSFin {u v : ℕ → ℕ} {k : ℕ} (hu : ∀ r < k, 1 ≤ u r) :
    0 ∈ exponentSFin u v k :=
  ⟨fun _ ↦ 0, fun h ↦ hu h h.isLt, by simp⟩

/-- Zero belongs to `exponentTFin u v k` whenever `1 ≤ v r` for all `r < k`. -/
theorem zero_mem_exponentTFin {u v : ℕ → ℕ} {k : ℕ} (hv : ∀ r < k, 1 ≤ v r) :
    0 ∈ exponentTFin u v k :=
  ⟨fun _ ↦ 0, fun h ↦ hv h h.isLt, by simp⟩

/-- Zero belongs to `exponentTInfLast u v k` whenever `1 ≤ v r` for all `r < k - 1`. -/
theorem zero_mem_exponentTInfLast {u v : ℕ → ℕ} {k : ℕ} (hv : ∀ r < k - 1, 1 ≤ v r) :
    0 ∈ exponentTInfLast u v k :=
  ⟨fun _ ↦ 0, 0, fun h ↦ hv h h.isLt, by simp⟩

/-- Each stage `exponentSFin u v k` with `1 ≤ k` is contained in `exponentSInf u v`. -/
theorem subset_exponentSInf {u v : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    exponentSFin u v k ⊆ exponentSInf u v :=
  fun _ hs ↦ mem_exponentSInf_iff.mpr ⟨k, hk, hs⟩

/-- Each stage `exponentTFin u v k` with `1 ≤ k` is contained in `exponentTInf u v`. -/
theorem subset_exponentTInf {u v : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    exponentTFin u v k ⊆ exponentTInf u v :=
  fun _ ht ↦ mem_exponentTInf_iff.mpr ⟨k, hk, ht⟩

/-- For every `u, v : ℕ → ℕ` and `k : ℕ`, `exponentSFin u v k` is finite. -/
theorem exponentSFin_finite (u v : ℕ → ℕ) (k : ℕ) : (exponentSFin u v k).Finite :=
  mixedRadix_finite u (fun n ↦ partialProd u n * partialProd v n) k

/-- For every `u, v : ℕ → ℕ` and `k : ℕ`, `exponentTFin u v k` is finite. -/
theorem exponentTFin_finite (u v : ℕ → ℕ) (k : ℕ) : (exponentTFin u v k).Finite :=
  mixedRadix_finite v (fun n ↦ partialProd u (n + 1) * partialProd v n) k

/-- `exponentSFin u v k` depends only on `u r` for `r < k` and `v r` for `r < k - 1`. -/
theorem exponentSFin_congr {u₁ u₂ v₁ v₂ : ℕ → ℕ} {k : ℕ}
    (hu : ∀ r < k, u₁ r = u₂ r) (hv : ∀ r < k - 1, v₁ r = v₂ r) :
    exponentSFin u₁ v₁ k = exponentSFin u₂ v₂ k :=
  mixedRadix_congr (w₁ := fun n ↦ partialProd u₁ n * partialProd v₁ n)
    (w₂ := fun n ↦ partialProd u₂ n * partialProd v₂ n) hu fun r hr ↦ by
      rw [partialProd_congr fun i hi ↦ hu i (lt_trans hi hr),
        partialProd_congr fun i hi ↦ hv i (by omega)]

/-- `exponentTFin u v k` depends only on `u r` and `v r` for `r < k`. -/
theorem exponentTFin_congr {u₁ u₂ v₁ v₂ : ℕ → ℕ} {k : ℕ}
    (hu : ∀ r < k, u₁ r = u₂ r) (hv : ∀ r < k, v₁ r = v₂ r) :
    exponentTFin u₁ v₁ k = exponentTFin u₂ v₂ k :=
  mixedRadix_congr (w₁ := fun n ↦ partialProd u₁ (n + 1) * partialProd v₁ n)
    (w₂ := fun n ↦ partialProd u₂ (n + 1) * partialProd v₂ n) hv fun r hr ↦ by
      rw [partialProd_congr fun i hi ↦ hu i (by omega),
        partialProd_congr fun i hi ↦ hv i (lt_trans hi hr)]

/-- `exponentTInfLast u v k` depends only on `u r` for `r < k` and `v r` for `r < k - 1`. -/
theorem exponentTInfLast_congr {u₁ u₂ v₁ v₂ : ℕ → ℕ} {k : ℕ}
    (hu : ∀ r < k, u₁ r = u₂ r) (hv : ∀ r < k - 1, v₁ r = v₂ r) :
    exponentTInfLast u₁ v₁ k = exponentTInfLast u₂ v₂ k := by
  ext t
  simp only [mem_exponentTInfLast_iff]
  refine exists_congr fun j ↦ exists_congr fun jLast ↦ and_congr ?_ ?_
  · exact forall_congr' fun h ↦ by rw [hv h h.isLt]
  · refine Eq.congr_right ?_
    have hsum :
        (∑ h : Fin (k - 1), j h * (partialProd u₁ ((h : ℕ) + 1) * partialProd v₁ h)) =
          ∑ h : Fin (k - 1), j h * (partialProd u₂ ((h : ℕ) + 1) * partialProd v₂ h) := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [partialProd_congr fun r hr ↦ hu r (by have := h.isLt; omega),
        partialProd_congr fun r hr ↦ hv r (lt_trans hr h.isLt)]
    rw [hsum, partialProd_congr hu, partialProd_congr hv]

/-- Monotonicity of `exponentSFin u v k` in `k` when `1 ≤ u r` for `r < k₂`. -/
theorem exponentSFin_mono {u v : ℕ → ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hu : ∀ r < k₂, 1 ≤ u r) :
    exponentSFin u v k₁ ⊆ exponentSFin u v k₂ :=
  mixedRadix_mono (w := fun n ↦ partialProd u n * partialProd v n) hk hu

/-- Monotonicity of `exponentTFin u v k` in `k` when `1 ≤ v r` for `r < k₂`. -/
theorem exponentTFin_mono {u v : ℕ → ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hv : ∀ r < k₂, 1 ≤ v r) :
    exponentTFin u v k₁ ⊆ exponentTFin u v k₂ :=
  mixedRadix_mono (w := fun n ↦ partialProd u (n + 1) * partialProd v n) hk hv

/-- Monotonicity of `exponentSFin (Function.update u h w) v (h + 1)` with respect to `w`. -/
theorem exponentSFin_update_mono {u v : ℕ → ℕ} {h w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    exponentSFin (Function.update u h w₁) v (h + 1) ⊆
      exponentSFin (Function.update u h w₂) v (h + 1) := by
  rintro s ⟨i, hi, rfl⟩
  refine ⟨i, fun r ↦ ?_, Finset.sum_congr rfl fun r _ ↦ ?_⟩
  · by_cases hr : (r : ℕ) = h
    · exact lt_of_lt_of_le (by simpa [hr] using hi r) (by simp [hr, hw])
    · simpa only [Function.update_of_ne hr] using hi r
  · have hle : (r : ℕ) ≤ h := Nat.le_of_lt_succ r.isLt
    rw [partialProd_update_of_le hle, partialProd_update_of_le hle]

/-- Monotonicity of `exponentTFin u (Function.update v h w) (h + 1)` with respect to `w`. -/
theorem exponentTFin_update_mono {u v : ℕ → ℕ} {h w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    exponentTFin u (Function.update v h w₁) (h + 1) ⊆
      exponentTFin u (Function.update v h w₂) (h + 1) := by
  rintro t ⟨j, hj, rfl⟩
  refine ⟨j, fun r ↦ ?_, Finset.sum_congr rfl fun r _ ↦ ?_⟩
  · by_cases hr : (r : ℕ) = h
    · exact lt_of_lt_of_le (by simpa [hr] using hj r) (by simp [hr, hw])
    · simpa only [Function.update_of_ne hr] using hj r
  · have hle : (r : ℕ) ≤ h := Nat.le_of_lt_succ r.isLt
    rw [partialProd_update_of_le hle, partialProd_update_of_le hle]

private lemma exponentSFin_update_one_all (u v : ℕ → ℕ) (h : ℕ) :
    exponentSFin (Function.update u h 1) v (h + 1) = exponentSFin u v h :=
  mixedRadix_update_one (w₁ := fun n ↦ partialProd (Function.update u h 1) n * partialProd v n)
    (w₂ := fun n ↦ partialProd u n * partialProd v n) (Function.update_self h 1 u)
    (fun _ hr ↦ Function.update_of_ne (Nat.ne_of_lt hr) 1 u)
    fun _ hr ↦ by rw [partialProd_update_of_le (le_of_lt hr)]

/-- For `1 ≤ h`, setting `u h = 1` reduces `exponentSFin (Function.update u h 1) v (h + 1)` to
`exponentSFin u v h`. -/
theorem exponentSFin_update_one {u v : ℕ → ℕ} {h : ℕ} (hh : 1 ≤ h) :
    exponentSFin (Function.update u h 1) v (h + 1) = exponentSFin u v h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact exponentSFin_update_one_all u v (m + 1)

/-- Setting `u 0 = 1` reduces `exponentSFin (Function.update u 0 1) v 1` to `{0}`. -/
theorem exponentSFin_update_zero_one (u v : ℕ → ℕ) :
    exponentSFin (Function.update u 0 1) v 1 = {0} := by
  rw [exponentSFin_update_one_all, exponentSFin_zero]

/-- Setting `v h = 1` reduces `exponentTFin u (Function.update v h 1) (h + 1)` to
`exponentTFin u v h`. -/
theorem exponentTFin_update_one (u v : ℕ → ℕ) (h : ℕ) :
    exponentTFin u (Function.update v h 1) (h + 1) = exponentTFin u v h :=
  mixedRadix_update_one
    (w₁ := fun n ↦ partialProd u (n + 1) * partialProd (Function.update v h 1) n)
    (w₂ := fun n ↦ partialProd u (n + 1) * partialProd v n) (Function.update_self h 1 v)
    (fun _ hr ↦ Function.update_of_ne (Nat.ne_of_lt hr) 1 v)
    fun _ hr ↦ by rw [partialProd_update_of_le (le_of_lt hr)]

/-- For `1 ≤ k`, `exponentTInfLast u v k` is the increasing union of
`exponentTFin u (Function.update v (k - 1) w) k` over `w ≥ 1`. -/
theorem exponentTInfLast_eq_iUnion {u v : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    exponentTInfLast u v k =
      ⋃ w ∈ {w : ℕ | 1 ≤ w}, exponentTFin u (Function.update v (k - 1) w) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change {t | ∃ (j : Fin m → ℕ) (jLast : ℕ), (∀ h : Fin m, j h < v h) ∧
      t = (∑ h : Fin m, j h * (partialProd u ((h : ℕ) + 1) * partialProd v h)) +
        jLast * (partialProd u (m + 1) * partialProd v m)} =
    ⋃ w ∈ {w : ℕ | 1 ≤ w}, exponentTFin u (Function.update v m w) (m + 1)
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_exponentTFin_iff]
  constructor
  · rintro ⟨j, jLast, hj, rfl⟩
    refine ⟨jLast + 1, Nat.succ_le_succ (Nat.zero_le _), Fin.snoc j jLast, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simp only [Fin.snoc_last, Fin.val_last, Function.update_self, Nat.lt_succ_self]
      · intro r'
        simp only [Fin.snoc_castSucc, Fin.val_castSucc,
          Function.update_of_ne (Nat.ne_of_lt r'.isLt)]
        exact hj r'
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last,
        partialProd_update_self]
      refine congrArg (· + jLast * (partialProd u (m + 1) * partialProd v m)) ?_
      exact Finset.sum_congr rfl fun r _ ↦ by rw [partialProd_update_of_le (le_of_lt r.isLt)]
  · rintro ⟨w, -, j', hj', rfl⟩
    refine ⟨fun r ↦ j' r.castSucc, j' (Fin.last m), fun r ↦ ?_, ?_⟩
    · have hlt := hj' r.castSucc
      rwa [Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r.isLt)] at hlt
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, partialProd_update_self]
      refine congrArg (· + j' (Fin.last m) * (partialProd u (m + 1) * partialProd v m)) ?_
      exact Finset.sum_congr rfl fun r _ ↦ by rw [partialProd_update_of_le (le_of_lt r.isLt)]

private lemma lt_of_mem_exponentSFin_aux {u v : ℕ → ℕ} {k s : ℕ}
    (hv : ∀ r < k - 1, 1 ≤ v r) (hs : s ∈ exponentSFin u v k) :
    s < partialProd u k * partialProd v (k - 1) := by
  induction k generalizing s with
  | zero =>
    rw [exponentSFin_zero, Set.mem_singleton_iff] at hs
    simp [hs]
  | succ m ih =>
    obtain ⟨i, hi, rfl⟩ := hs
    cases m with
    | zero =>
      rw [Fin.sum_univ_one]
      simpa using hi 0
    | succ n =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
      have hs₀ : ∑ h : Fin (n + 1), i h.castSucc * (partialProd u h * partialProd v h) <
          partialProd u (n + 1) * partialProd v n :=
        ih (fun r hr ↦ hv r (by omega)) ⟨fun h ↦ i h.castSucc, fun h ↦ hi h.castSucc, rfl⟩
      have hstep : partialProd u (n + 1) * partialProd v n ≤
          partialProd u (n + 1) * partialProd v (n + 1) := by
        rw [partialProd_succ v n, ← mul_assoc]
        exact Nat.le_mul_of_pos_right _ (hv n (Nat.lt_succ_self n))
      have hilast : i (Fin.last (n + 1)) + 1 ≤ u (n + 1) := hi (Fin.last (n + 1))
      calc
        (∑ h : Fin (n + 1), i h.castSucc * (partialProd u h * partialProd v h)) +
            i (Fin.last (n + 1)) * (partialProd u (n + 1) * partialProd v (n + 1))
          < partialProd u (n + 1) * partialProd v (n + 1) +
              i (Fin.last (n + 1)) * (partialProd u (n + 1) * partialProd v (n + 1)) :=
            Nat.add_lt_add_right (lt_of_lt_of_le hs₀ hstep) _
        _ = (i (Fin.last (n + 1)) + 1) * (partialProd u (n + 1) * partialProd v (n + 1)) := by
            ring
        _ ≤ u (n + 1) * (partialProd u (n + 1) * partialProd v (n + 1)) :=
            Nat.mul_le_mul_right _ hilast
        _ = partialProd u (n + 1 + 1) * partialProd v (n + 1) := by
            rw [partialProd_succ u (n + 1)]
            ring

/-- Every exponent `s ∈ exponentSFin u v k` is strictly bounded by
`partialProd u k * partialProd v (k - 1)` when `1 ≤ k`, `1 ≤ u r` for `r < k`, and `1 ≤ v r` for
`r < k - 1`. -/
theorem lt_of_mem_exponentSFin {u v : ℕ → ℕ} {k s : ℕ}
    (hk : 1 ≤ k) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k - 1, 1 ≤ v r)
    (hs : s ∈ exponentSFin u v k) :
    s < partialProd u k * partialProd v (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases eq_or_ne s 0 with rfl | _
  · exact Nat.mul_pos (partialProd_pos hu) (partialProd_pos hv)
  · exact lt_of_mem_exponentSFin_aux hv hs

private lemma lt_of_mem_exponentTFin_aux {u v : ℕ → ℕ} {k t : ℕ}
    (hu : ∀ r < k, 1 ≤ u r) (ht : t ∈ exponentTFin u v k) :
    t < partialProd u k * partialProd v k := by
  induction k generalizing t with
  | zero =>
    rw [exponentTFin_zero, Set.mem_singleton_iff] at ht
    simp [ht]
  | succ m ih =>
    obtain ⟨j, hj, rfl⟩ := ht
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ht₀ : ∑ h : Fin m, j h.castSucc * (partialProd u ((h : ℕ) + 1) * partialProd v h) <
        partialProd u m * partialProd v m :=
      ih (fun r hr ↦ hu r (Nat.lt_succ_of_lt hr))
        ⟨fun h ↦ j h.castSucc, fun h ↦ hj h.castSucc, rfl⟩
    have hstep : partialProd u m * partialProd v m ≤ partialProd u (m + 1) * partialProd v m :=
      Nat.mul_le_mul_right _
        (by rw [partialProd_succ]; exact Nat.le_mul_of_pos_right _ (hu m (Nat.lt_succ_self m)))
    have hjlast : j (Fin.last m) + 1 ≤ v m := hj (Fin.last m)
    calc
      (∑ h : Fin m, j h.castSucc * (partialProd u ((h : ℕ) + 1) * partialProd v h)) +
          j (Fin.last m) * (partialProd u (m + 1) * partialProd v m)
        < partialProd u (m + 1) * partialProd v m +
            j (Fin.last m) * (partialProd u (m + 1) * partialProd v m) :=
          Nat.add_lt_add_right (lt_of_lt_of_le ht₀ hstep) _
      _ = (j (Fin.last m) + 1) * (partialProd u (m + 1) * partialProd v m) := by ring
      _ ≤ v m * (partialProd u (m + 1) * partialProd v m) := Nat.mul_le_mul_right _ hjlast
      _ = partialProd u (m + 1) * partialProd v (m + 1) := by
          rw [partialProd_succ v m]
          ring

/-- Every exponent `t ∈ exponentTFin u v k` is strictly bounded by
`partialProd u k * partialProd v k` when `1 ≤ u r` and `1 ≤ v r` for `r < k`. -/
theorem lt_of_mem_exponentTFin {u v : ℕ → ℕ} {k t : ℕ}
    (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k, 1 ≤ v r) (ht : t ∈ exponentTFin u v k) :
    t < partialProd u k * partialProd v k := by
  rcases eq_or_ne t 0 with rfl | _
  · exact Nat.mul_pos (partialProd_pos hu) (partialProd_pos hv)
  · exact lt_of_mem_exponentTFin_aux hu ht

/-! ### 3. Coefficient sets $\Lambda_b$ and base-$b$ digit sets $A_b$ -/

/-- Finite coefficient set $\Lambda_b(u_1, v_1, \dots, u_k) = \{b^s : s \in S_k\}$. -/
def coeffSetFin (b : ℕ) (u v : ℕ → ℕ) (k : ℕ) : Set ℕ := (fun s ↦ b ^ s) '' exponentSFin u v k

theorem coeffSetFin_def (b : ℕ) (u v : ℕ → ℕ) (k : ℕ) :
    coeffSetFin b u v k = (fun s ↦ b ^ s) '' exponentSFin u v k := rfl

theorem mem_coeffSetFin_iff {b : ℕ} {u v : ℕ → ℕ} {k x : ℕ} :
    x ∈ coeffSetFin b u v k ↔ ∃ s ∈ exponentSFin u v k, b ^ s = x := Iff.rfl

/-- Infinite coefficient set $\Lambda_b(u_1, v_1, \dots) = \{b^s : s \in S_\infty\}$. -/
def coeffSetInf (b : ℕ) (u v : ℕ → ℕ) : Set ℕ := (fun s ↦ b ^ s) '' exponentSInf u v

theorem coeffSetInf_def (b : ℕ) (u v : ℕ → ℕ) :
    coeffSetInf b u v = (fun s ↦ b ^ s) '' exponentSInf u v := rfl

theorem mem_coeffSetInf_iff {b : ℕ} {u v : ℕ → ℕ} {x : ℕ} :
    x ∈ coeffSetInf b u v ↔ ∃ s ∈ exponentSInf u v, b ^ s = x := Iff.rfl

@[simp]
theorem coeffSetFin_zero (b : ℕ) (u v : ℕ → ℕ) : coeffSetFin b u v 0 = {1} := by
  simp [coeffSetFin_def]

/-- For any `b`, `u`, `v`, and `k`, `coeffSetFin b u v k` is finite. -/
theorem coeffSetFin_finite (b : ℕ) (u v : ℕ → ℕ) (k : ℕ) : (coeffSetFin b u v k).Finite :=
  (exponentSFin_finite u v k).image _

/-- `coeffSetInf b u v` is the union of `coeffSetFin b u v k` over `k ≥ 1`. -/
theorem coeffSetInf_eq_iUnion (b : ℕ) (u v : ℕ → ℕ) :
    coeffSetInf b u v = ⋃ k ∈ {k : ℕ | 1 ≤ k}, coeffSetFin b u v k :=
  Set.image_iUnion₂ _ _

/-- `coeffSetFin b u v k` depends only on `u r` for `r < k` and `v r` for `r < k - 1`. -/
theorem coeffSetFin_congr {b : ℕ} {u₁ u₂ v₁ v₂ : ℕ → ℕ} {k : ℕ}
    (hu : ∀ r < k, u₁ r = u₂ r) (hv : ∀ r < k - 1, v₁ r = v₂ r) :
    coeffSetFin b u₁ v₁ k = coeffSetFin b u₂ v₂ k := by
  rw [coeffSetFin_def, coeffSetFin_def, exponentSFin_congr hu hv]

/-- Monotonicity of `coeffSetFin b u v k` in `k` when `1 ≤ u r` for `r < k₂`. -/
theorem coeffSetFin_mono {b : ℕ} {u v : ℕ → ℕ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hu : ∀ r < k₂, 1 ≤ u r) :
    coeffSetFin b u v k₁ ⊆ coeffSetFin b u v k₂ :=
  Set.image_mono (exponentSFin_mono hk hu)

/-- Setting `u h = 1` reduces `coeffSetFin b (Function.update u h 1) v (h + 1)` to
`coeffSetFin b u v h`. -/
theorem coeffSetFin_update_one (b : ℕ) (u v : ℕ → ℕ) (h : ℕ) :
    coeffSetFin b (Function.update u h 1) v (h + 1) = coeffSetFin b u v h := by
  rw [coeffSetFin_def, coeffSetFin_def, exponentSFin_update_one_all]

/-- `1` belongs to `coeffSetFin b u v k` whenever `1 ≤ u r` for all `r < k`. -/
theorem one_mem_coeffSetFin {b : ℕ} {u v : ℕ → ℕ} {k : ℕ} (hu : ∀ r < k, 1 ≤ u r) :
    1 ∈ coeffSetFin b u v k :=
  ⟨0, zero_mem_exponentSFin hu, pow_zero b⟩

/-- Every element of `coeffSetFin b u v k` is strictly bounded by
`b ^ (partialProd u k * partialProd v (k - 1))` when `2 ≤ b`, `1 ≤ k`, `1 ≤ u r` for `r < k`,
and `1 ≤ v r` for `r < k - 1`. -/
theorem lt_of_mem_coeffSetFin {b : ℕ} {u v : ℕ → ℕ} {k x : ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k - 1, 1 ≤ v r)
    (hx : x ∈ coeffSetFin b u v k) :
    x < b ^ (partialProd u k * partialProd v (k - 1)) := by
  obtain ⟨s, hs, rfl⟩ := hx
  exact Nat.pow_lt_pow_right hb (lt_of_mem_exponentSFin hk hu hv hs)

/-- When `1 ≤ b`, every element of `coeffSetFin b u v k` is positive. -/
theorem pos_of_mem_coeffSetFin {b : ℕ} {u v : ℕ → ℕ} {k x : ℕ}
    (hb : 1 ≤ b) (hx : x ∈ coeffSetFin b u v k) : 0 < x := by
  obtain ⟨s, -, rfl⟩ := hx
  exact Nat.pow_pos hb

/-- When `1 ≤ b`, every element of `coeffSetInf b u v` is positive. -/
theorem pos_of_mem_coeffSetInf {b : ℕ} {u v : ℕ → ℕ} {x : ℕ}
    (hb : 1 ≤ b) (hx : x ∈ coeffSetInf b u v) : 0 < x := by
  obtain ⟨s, -, rfl⟩ := hx
  exact Nat.pow_pos hb

/-- The set of natural numbers expressible as a finite base-`b` digit sum
$\sum_{t \in T} \delta_t b^t$ with digits $0 \le \delta_t < b$ supported in `T`. -/
def digitSums (b : ℕ) (T : Set ℕ) : Set ℕ :=
  {a : ℕ | ∃ δ : ℕ →₀ ℕ,
    (↑δ.support : Set ℕ) ⊆ T ∧ (∀ t, δ t < b) ∧ a = δ.sum (fun t d ↦ d * b ^ t)}

theorem digitSums_def (b : ℕ) (T : Set ℕ) :
    digitSums b T = {a : ℕ | ∃ δ : ℕ →₀ ℕ,
      (↑δ.support : Set ℕ) ⊆ T ∧ (∀ t, δ t < b) ∧ a = δ.sum (fun t d ↦ d * b ^ t)} := rfl

theorem mem_digitSums_iff {b : ℕ} {T : Set ℕ} {a : ℕ} :
    a ∈ digitSums b T ↔ ∃ δ : ℕ →₀ ℕ,
      (↑δ.support : Set ℕ) ⊆ T ∧ (∀ t, δ t < b) ∧ a = δ.sum (fun t d ↦ d * b ^ t) := Iff.rfl

/-- Finite digit-sum set $A_b(u_1, v_1, \dots, u_k, v_k)$ supported on `exponentTFin u v k`. -/
def digitSetFin (b : ℕ) (u v : ℕ → ℕ) (k : ℕ) : Set ℕ := digitSums b (exponentTFin u v k)

theorem digitSetFin_def (b : ℕ) (u v : ℕ → ℕ) (k : ℕ) :
    digitSetFin b u v k = digitSums b (exponentTFin u v k) := rfl

theorem mem_digitSetFin_iff {b : ℕ} {u v : ℕ → ℕ} {k a : ℕ} :
    a ∈ digitSetFin b u v k ↔ a ∈ digitSums b (exponentTFin u v k) := Iff.rfl

/-- Infinite digit-sum set $A_b(u_1, v_1, \dots)$ supported on `exponentTInf u v`. -/
def digitSetInf (b : ℕ) (u v : ℕ → ℕ) : Set ℕ := digitSums b (exponentTInf u v)

theorem digitSetInf_def (b : ℕ) (u v : ℕ → ℕ) :
    digitSetInf b u v = digitSums b (exponentTInf u v) := rfl

theorem mem_digitSetInf_iff {b : ℕ} {u v : ℕ → ℕ} {a : ℕ} :
    a ∈ digitSetInf b u v ↔ a ∈ digitSums b (exponentTInf u v) := Iff.rfl

/-- Digit-sum set $A_b(u_1, v_1, \dots, u_k, \infty)$ supported on `exponentTInfLast u v k`. -/
def digitSetInfLast (b : ℕ) (u v : ℕ → ℕ) (k : ℕ) : Set ℕ := digitSums b (exponentTInfLast u v k)

theorem digitSetInfLast_def (b : ℕ) (u v : ℕ → ℕ) (k : ℕ) :
    digitSetInfLast b u v k = digitSums b (exponentTInfLast u v k) := rfl

theorem mem_digitSetInfLast_iff {b : ℕ} {u v : ℕ → ℕ} {k a : ℕ} :
    a ∈ digitSetInfLast b u v k ↔ a ∈ digitSums b (exponentTInfLast u v k) := Iff.rfl

/-- Zero belongs to `digitSums b T` whenever `1 ≤ b`. -/
theorem zero_mem_digitSums {b : ℕ} {T : Set ℕ} (hb : 1 ≤ b) : 0 ∈ digitSums b T :=
  ⟨0, by simp, fun _ ↦ hb, by simp⟩

/-- Inclusion monotonicity of `digitSums b T` with respect to `T`. -/
theorem digitSums_mono {b : ℕ} {T₁ T₂ : Set ℕ} (hT : T₁ ⊆ T₂) :
    digitSums b T₁ ⊆ digitSums b T₂ :=
  fun _ ⟨δ, hsupp, hlt, ha⟩ ↦ ⟨δ, hsupp.trans hT, hlt, ha⟩

/-- When `1 ≤ b`, `digitSums b ∅ = {0}`. -/
theorem digitSums_empty {b : ℕ} (hb : 1 ≤ b) : digitSums b ∅ = {0} := by
  ext a
  simp only [Set.mem_singleton_iff]
  refine ⟨?_, fun ha ↦ ha ▸ zero_mem_digitSums hb⟩
  rintro ⟨δ, hsupp, -, ha⟩
  have h0 : δ = 0 := by
    ext t
    by_contra ht
    exact hsupp (Finsupp.mem_support_iff.mpr ht)
  simp [ha, h0]

/-- When `1 ≤ b`, `digitSums b {0}` is the set `Set.Iio b` of single base-`b` digits. -/
theorem digitSums_singleton_zero {b : ℕ} (hb : 1 ≤ b) : digitSums b {0} = Set.Iio b := by
  ext a
  simp only [mem_digitSums_iff, Set.mem_Iio]
  constructor
  · rintro ⟨δ, hsupp, hlt, rfl⟩
    have hsub : δ.support ⊆ {0} := Finset.coe_subset.mp (by simpa using hsupp)
    rw [Finsupp.sum_of_support_subset δ hsub _ (fun _ _ ↦ by simp)]
    simpa using hlt 0
  · intro ha
    refine ⟨Finsupp.single 0 a, ?_, fun t ↦ ?_, ?_⟩
    · exact le_trans (Finset.coe_subset.mpr Finsupp.support_single_subset) (by simp)
    · by_cases ht : t = 0
      · simpa [ht] using ha
      · rw [Finsupp.single_eq_of_ne ht]
        exact hb
    · rw [Finsupp.sum_single_index (by simp)]
      simp

/-- For `2 ≤ b` and `t ∈ T`, the pure power `b ^ t` belongs to `digitSums b T`. -/
theorem pow_mem_digitSums {b : ℕ} {T : Set ℕ} {t : ℕ} (hb : 2 ≤ b) (ht : t ∈ T) :
    b ^ t ∈ digitSums b T := by
  refine ⟨Finsupp.single t 1, ?_, fun s ↦ ?_, ?_⟩
  · refine Set.Subset.trans (Finset.coe_subset.mpr Finsupp.support_single_subset) ?_
    simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using ht
  · by_cases hs : s = t
    · subst hs
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hs]
      omega
  · rw [Finsupp.sum_single_index (by simp)]
    simp

/-- When `T` is finite, `digitSums b T` is finite. -/
theorem digitSums_finite {b : ℕ} {T : Set ℕ} (hT : T.Finite) : (digitSums b T).Finite := by
  refine (Set.finite_Iic (∑ t ∈ hT.toFinset, b * b ^ t)).subset ?_
  rintro a ⟨δ, hsupp, hlt, rfl⟩
  have hsub : δ.support ⊆ hT.toFinset := fun t ht ↦ hT.mem_toFinset.mpr (hsupp ht)
  rw [Set.mem_Iic, Finsupp.sum_of_support_subset δ hsub _ (fun _ _ ↦ by simp)]
  exact Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul_right (b ^ t) (le_of_lt (hlt t))

private lemma range_digit_sum_lt_pow {b : ℕ} {δ : ℕ → ℕ} {M : ℕ} (hδ : ∀ t < M, δ t < b) :
    ∑ t ∈ Finset.range M, δ t * b ^ t < b ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hlt := ih fun t ht ↦ hδ t (Nat.lt_succ_of_lt ht)
    have hm : δ m + 1 ≤ b := hδ m (Nat.lt_succ_self m)
    calc
      (∑ t ∈ Finset.range m, δ t * b ^ t) + δ m * b ^ m
        < b ^ m + δ m * b ^ m := Nat.add_lt_add_right hlt _
      _ = (δ m + 1) * b ^ m := by ring
      _ ≤ b * b ^ m := Nat.mul_le_mul_right _ hm

private lemma mod_pow_eq_sum_range_digits {b : ℕ} (hb : 1 ≤ b) (a M : ℕ) :
    a % b ^ M = ∑ t ∈ Finset.range M, ((a / b ^ t) % b) * b ^ t := by
  induction M with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hbm_pos : 0 < b ^ m := Nat.pow_pos hb
    set q := a / b ^ m
    set r := a % b ^ m
    have ha_eq : a = b ^ (m + 1) * (q / b) + ((q % b) * b ^ m + r) := by
      have h1 : a = b ^ m * q + r := (Nat.div_add_mod a (b ^ m)).symm
      have h2 : q = b * (q / b) + q % b := (Nat.div_add_mod q b).symm
      calc
        a = b ^ m * (b * (q / b) + q % b) + r := by rw [← h2]; exact h1
        _ = b ^ (m + 1) * (q / b) + ((q % b) * b ^ m + r) := by rw [pow_succ]; ring
    have hrem_lt : (q % b) * b ^ m + r < b ^ (m + 1) := by
      have hr_lt : r < b ^ m := Nat.mod_lt a hbm_pos
      have hq_le : q % b + 1 ≤ b := Nat.mod_lt q hb
      calc
        (q % b) * b ^ m + r < (q % b) * b ^ m + b ^ m := Nat.add_lt_add_left hr_lt _
        _ = (q % b + 1) * b ^ m := by ring
        _ ≤ b * b ^ m := Nat.mul_le_mul_right _ hq_le
        _ = b ^ (m + 1) := by rw [pow_succ']
    rw [ha_eq, Nat.mul_comm (b ^ (m + 1)) (q / b), Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hrem_lt, add_comm]

private lemma range_digit_sum_div_pow_mod {b : ℕ} (hb : 1 ≤ b) {δ : ℕ → ℕ} {M s : ℕ}
    (hs : s < M) (hδ : ∀ t < M, δ t < b) :
    ((∑ t ∈ Finset.range M, δ t * b ^ t) / b ^ s) % b = δ s := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · rw [Finset.sum_range_succ]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hfactor : δ m * b ^ m = b ^ s * (b * (δ m * b ^ d)) := by
        rw [hd, pow_add, pow_succ]
        ring
      rw [hfactor, Nat.add_mul_div_left _ _ (Nat.pow_pos hb), Nat.add_mul_mod_self_left]
      exact ih hlt fun t ht ↦ hδ t (Nat.lt_succ_of_lt ht)
    · rw [Finset.sum_range_succ, mul_comm (δ s) (b ^ s),
        Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
        Nat.div_eq_of_lt (range_digit_sum_lt_pow fun t ht ↦ hδ t (Nat.lt_succ_of_lt ht)),
        zero_add, Nat.mod_eq_of_lt (hδ s (Nat.lt_succ_self s))]

/-- Extracting the `s`-th base-`b` digit from a finite sum `∑ t ∈ F, δ t * b ^ t` with digits
`< b`. -/
theorem finset_sum_div_pow_mod {b : ℕ} {F : Finset ℕ} {δ : ℕ → ℕ} (hb : 1 ≤ b)
    (hδ : ∀ t ∈ F, δ t < b) (s : ℕ) :
    ((∑ t ∈ F, δ t * b ^ t) / b ^ s) % b = if s ∈ F then δ s else 0 := by
  classical
  let M := max s (F.sup id) + 1
  have hsM : s < M := Nat.lt_succ_of_le (le_max_left _ _)
  have hFM : F ⊆ Finset.range M := fun t ht ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) ht)
      (le_max_right _ _)))
  let δ' : ℕ → ℕ := fun t ↦ if t ∈ F then δ t else 0
  have hsum : ∑ t ∈ F, δ t * b ^ t = ∑ t ∈ Finset.range M, δ' t * b ^ t := by
    rw [← Finset.sum_subset hFM]
    · exact Finset.sum_congr rfl fun t ht ↦ by simp [δ', ht]
    · intro t _ htF
      simp [δ', htF]
  have hδ' : ∀ t < M, δ' t < b := fun t _ ↦ by
    by_cases ht : t ∈ F
    · simpa [δ', ht] using hδ t ht
    · simp only [δ', ht, ↓reduceIte]
      exact hb
  rw [hsum]
  exact range_digit_sum_div_pow_mod hb hsM hδ'

/-- Extracting the `s`-th base-`b` digit from a `Finsupp` sum `δ.sum (fun t d ↦ d * b ^ t)` with
digits `< b`. -/
theorem finsupp_sum_div_pow_mod {b : ℕ} {δ : ℕ →₀ ℕ} (hb : 1 ≤ b)
    (hδ : ∀ t, δ t < b) (s : ℕ) :
    (δ.sum (fun t d ↦ d * b ^ t) / b ^ s) % b = δ s := by
  rw [Finsupp.sum, finset_sum_div_pow_mod hb (fun t _ ↦ hδ t) s]
  by_cases hs : s ∈ δ.support
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hs).symm

/-- Base-`b` digit characterization of `digitSums b T`: for `2 ≤ b`, `a ∈ digitSums b T` iff
its base-`b` digit `(a / b ^ t) % b` vanishes at every `t ∉ T`. -/
theorem mem_digitSums_iff_forall_mod_eq_zero {b : ℕ} {T : Set ℕ} {a : ℕ} (hb : 2 ≤ b) :
    a ∈ digitSums b T ↔ ∀ t, t ∉ T → (a / b ^ t) % b = 0 := by
  have hb1 : 1 ≤ b := by omega
  constructor
  · rintro ⟨δ, hsupp, hlt, rfl⟩ t htT
    rw [finsupp_sum_div_pow_mod hb1 hlt t]
    by_contra hne
    exact htT (hsupp (Finsupp.mem_support_iff.mpr hne))
  · intro hmod
    have ha_lt : a < b ^ a := a.lt_pow_self hb
    refine ⟨Finsupp.onFinset (Finset.range a) (fun t ↦ (a / b ^ t) % b) ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_range]
      by_contra hge
      have hpow : b ^ a ≤ b ^ t := Nat.pow_le_pow_right hb1 (Nat.not_lt.mp hge)
      have hdiv : a / b ^ t = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le ha_lt hpow)
      simp [hdiv] at ht
    · intro t ht
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.onFinset_apply] at ht
      by_contra htT
      exact ht (hmod t htT)
    · intro t
      rw [Finsupp.onFinset_apply]
      exact Nat.mod_lt _ hb1
    · rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ by simp)]
      simp only [Finsupp.onFinset_apply]
      rw [← mod_pow_eq_sum_range_digits hb1 a a, Nat.mod_eq_of_lt ha_lt]

/-- Finite-set sum characterization of `digitSums b (↑F : Set ℕ)` for `2 ≤ b`. -/
theorem mem_digitSums_finset_iff {b : ℕ} {F : Finset ℕ} {a : ℕ} (hb : 2 ≤ b) :
    a ∈ digitSums b (↑F : Set ℕ) ↔
      ∃ δ : ℕ → ℕ, (∀ t ∈ F, δ t < b) ∧ a = ∑ t ∈ F, δ t * b ^ t := by
  constructor
  · rintro ⟨δ, hsupp, hlt, rfl⟩
    exact ⟨fun t ↦ δ t, fun t _ ↦ hlt t,
      Finsupp.sum_of_support_subset δ (Finset.coe_subset.mp hsupp) _ (fun _ _ ↦ by simp)⟩
  · rintro ⟨δ, hlt, rfl⟩
    rw [mem_digitSums_iff_forall_mod_eq_zero hb]
    intro t htF
    rw [Finset.mem_coe] at htF
    rw [finset_sum_div_pow_mod (by omega) hlt t]
    simp [htF]

/-- Truncation invariance of `digitSums`: if `T₁` and `T₂` agree below `M`, then `digitSums b T₁`
and `digitSums b T₂` have the same elements strictly below `b ^ M`. -/
theorem digitSums_inter_Iio_pow {b : ℕ} {T₁ T₂ : Set ℕ} {M : ℕ}
    (hb : 2 ≤ b) (hT : ∀ t < M, t ∈ T₁ ↔ t ∈ T₂) :
    digitSums b T₁ ∩ Set.Iio (b ^ M) = digitSums b T₂ ∩ Set.Iio (b ^ M) := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_Iio, mem_digitSums_iff_forall_mod_eq_zero hb]
  refine and_congr_left fun ha ↦ forall_congr' fun t ↦ ?_
  by_cases ht : t < M
  · rw [hT t ht]
  · have hpow : b ^ M ≤ b ^ t := Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)
    have hdiv : a / b ^ t = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le ha hpow)
    simp [hdiv]

/-- At stage `0`, `digitSetFin b u v 0 = Set.Iio b` whenever `1 ≤ b`. -/
theorem digitSetFin_zero {b : ℕ} {u v : ℕ → ℕ} (hb : 1 ≤ b) :
    digitSetFin b u v 0 = Set.Iio b := by
  rw [digitSetFin_def, exponentTFin_zero, digitSums_singleton_zero hb]

/-- Monotonicity of `digitSetFin b u v k` in `k` when `1 ≤ v r` for `r < k₂`. -/
theorem digitSetFin_mono {b : ℕ} {u v : ℕ → ℕ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hv : ∀ r < k₂, 1 ≤ v r) :
    digitSetFin b u v k₁ ⊆ digitSetFin b u v k₂ :=
  digitSums_mono (exponentTFin_mono hk hv)

/-- Monotonicity of `digitSetFin b u (Function.update v h w) (h + 1)` in `w`. -/
theorem digitSetFin_update_mono {b : ℕ} {u v : ℕ → ℕ} {h w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    digitSetFin b u (Function.update v h w₁) (h + 1) ⊆
      digitSetFin b u (Function.update v h w₂) (h + 1) :=
  digitSums_mono (exponentTFin_update_mono hw)

/-- Setting `v h = 1` reduces `digitSetFin b u (Function.update v h 1) (h + 1)` to
`digitSetFin b u v h`. -/
theorem digitSetFin_update_one (b : ℕ) (u v : ℕ → ℕ) (h : ℕ) :
    digitSetFin b u (Function.update v h 1) (h + 1) = digitSetFin b u v h := by
  rw [digitSetFin_def, digitSetFin_def, exponentTFin_update_one]

/-- Each stage `digitSetFin b u v k` with `1 ≤ k` is contained in `digitSetInf b u v`. -/
theorem subset_digitSetInf {b : ℕ} {u v : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    digitSetFin b u v k ⊆ digitSetInf b u v :=
  digitSums_mono (subset_exponentTInf hk)

private lemma digitSums_iUnion_ge_one_of_mono {b : ℕ} {S : ℕ → Set ℕ}
    (hmono : ∀ ⦃w₁ w₂⦄, 1 ≤ w₁ → w₁ ≤ w₂ → S w₁ ⊆ S w₂) :
    digitSums b (⋃ w ∈ {w : ℕ | 1 ≤ w}, S w) = ⋃ w ∈ {w : ℕ | 1 ≤ w}, digitSums b (S w) := by
  apply Set.Subset.antisymm
  · rintro a ⟨δ, hsupp, hlt, rfl⟩
    classical
    have hex : ∀ t : ℕ, t ∈ δ.support → ∃ w, 1 ≤ w ∧ t ∈ S w := fun t ht ↦ by
      simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hsupp ht
    let f : ℕ → ℕ := fun t ↦ if ht : t ∈ δ.support then Classical.choose (hex t ht) else 1
    let W : ℕ := max 1 (δ.support.sup f)
    have hW : 1 ≤ W := le_max_left 1 (δ.support.sup f)
    refine Set.mem_iUnion₂.mpr ⟨W, hW, δ, ?_, hlt, rfl⟩
    intro t ht
    have ht' : t ∈ δ.support := Finset.mem_coe.mp ht
    have hspec := Classical.choose_spec (hex t ht')
    have hf_le : f t ≤ W := le_trans (Finset.le_sup ht') (le_max_right _ _)
    have hft : Classical.choose (hex t ht') = f t := by simp only [f, ht', ↓reduceDIte]
    exact hmono hspec.1 (hft ▸ hf_le) hspec.2
  · exact Set.iUnion₂_subset fun w hw ↦ digitSums_mono (Set.subset_biUnion_of_mem hw)

/-- For `1 ≤ k`, `digitSetInfLast b u v k` is the increasing union of
`digitSetFin b u (Function.update v (k - 1) w) k` over `w ≥ 1`. -/
theorem digitSetInfLast_eq_iUnion {b : ℕ} {u v : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    digitSetInfLast b u v k =
      ⋃ w ∈ {w : ℕ | 1 ≤ w}, digitSetFin b u (Function.update v (k - 1) w) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [digitSetInfLast_def, exponentTInfLast_eq_iUnion hk]
  simp only [Nat.add_sub_cancel]
  exact digitSums_iUnion_ge_one_of_mono fun _ _ _ hw ↦ exponentTFin_update_mono hw

/-- `digitSetInf b u v` is the union of `digitSetFin b u v k` over `k ≥ 1`. -/
theorem digitSetInf_eq_iUnion (b : ℕ) (u v : ℕ → ℕ) :
    digitSetInf b u v = ⋃ k ∈ {k : ℕ | 1 ≤ k}, digitSetFin b u v k := by
  classical
  by_cases hv : ∀ r, 1 ≤ v r
  · rw [digitSetInf_def, exponentTInf_def]
    exact digitSums_iUnion_ge_one_of_mono fun _ _ _ hk ↦ exponentTFin_mono hk fun r _ ↦ hv r
  · push Not at hv
    simp only [Nat.lt_one_iff] at hv
    let r₀ := Nat.find hv
    have hr₀_eq : v r₀ = 0 := Nat.find_spec hv
    have hr₀_pos : ∀ r < r₀, 1 ≤ v r := fun r hr ↦ Nat.pos_of_ne_zero (Nat.find_min hv hr)
    have hempty : ∀ k, r₀ < k → exponentTFin u v k = ∅ := by
      intro k hk
      ext t
      simp only [mem_exponentTFin_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro j hj
      have hlt := hj ⟨r₀, hk⟩
      simp [hr₀_eq] at hlt
    apply Set.Subset.antisymm
    · rcases eq_or_lt_of_le (Nat.zero_le r₀) with hr0 | hr0
      · have hall : exponentTInf u v = ∅ := by
          ext t
          simp only [mem_exponentTInf_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro k hk ht
          rw [hempty k (hr0 ▸ hk)] at ht
          exact ht
        have h1 : exponentTFin u v 1 = ∅ := hempty 1 (hr0 ▸ zero_lt_one)
        intro a ha
        rw [digitSetInf_def, hall] at ha
        exact Set.mem_biUnion (le_refl 1) (by rwa [digitSetFin_def, h1])
      · have hunion : exponentTInf u v = exponentTFin u v r₀ := by
          refine Set.Subset.antisymm (Set.iUnion₂_subset fun k _ ↦ ?_) (subset_exponentTInf hr0)
          rcases le_or_gt k r₀ with hle | hgt
          · exact exponentTFin_mono hle hr₀_pos
          · rw [hempty k hgt]
            exact Set.empty_subset _
        intro a ha
        rw [digitSetInf_def, hunion] at ha
        exact Set.mem_biUnion hr0 ha
    · exact Set.iUnion₂_subset fun k hk ↦ subset_digitSetInf hk

/-- `digitSetFin b u v k` depends only on `u r` and `v r` for `r < k`. -/
theorem digitSetFin_congr {b : ℕ} {u₁ u₂ v₁ v₂ : ℕ → ℕ} {k : ℕ}
    (hu : ∀ r < k, u₁ r = u₂ r) (hv : ∀ r < k, v₁ r = v₂ r) :
    digitSetFin b u₁ v₁ k = digitSetFin b u₂ v₂ k := by
  rw [digitSetFin_def, digitSetFin_def, exponentTFin_congr hu hv]

/-- `digitSetInfLast b u v k` depends only on `u r` for `r < k` and `v r` for `r < k - 1`. -/
theorem digitSetInfLast_congr {b : ℕ} {u₁ u₂ v₁ v₂ : ℕ → ℕ} {k : ℕ}
    (hu : ∀ r < k, u₁ r = u₂ r) (hv : ∀ r < k - 1, v₁ r = v₂ r) :
    digitSetInfLast b u₁ v₁ k = digitSetInfLast b u₂ v₂ k := by
  rw [digitSetInfLast_def, digitSetInfLast_def, exponentTInfLast_congr hu hv]

/-- For any `b`, `u`, `v`, and `k`, `digitSetFin b u v k` is finite. -/
theorem digitSetFin_finite (b : ℕ) (u v : ℕ → ℕ) (k : ℕ) : (digitSetFin b u v k).Finite :=
  digitSums_finite (exponentTFin_finite u v k)

/-- Every element of `digitSetFin b u v k` is strictly bounded by
`b ^ (partialProd u k * partialProd v k)` when `2 ≤ b` and `1 ≤ u r, v r` for `r < k`. -/
theorem lt_of_mem_digitSetFin {b : ℕ} {u v : ℕ → ℕ} {k a : ℕ}
    (hb : 2 ≤ b) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k, 1 ≤ v r)
    (ha : a ∈ digitSetFin b u v k) :
    a < b ^ (partialProd u k * partialProd v k) := by
  obtain ⟨δ, hsupp, hlt, rfl⟩ := ha
  rcases eq_or_ne δ 0 with rfl | hne
  · simpa using Nat.pow_pos (Nat.one_le_of_lt hb)
  · have hsub : δ.support ⊆ Finset.range (partialProd u k * partialProd v k) := fun t ht ↦
      Finset.mem_range.mpr (lt_of_mem_exponentTFin hu hv (hsupp ht))
    rw [Finsupp.sum_of_support_subset δ hsub _ (fun _ _ ↦ by simp)]
    exact range_digit_sum_lt_pow fun t _ ↦ hlt t

/-- When `2 ≤ b`, `1 ≤ k`, and `2 ≤ u 0`, `b ∉ digitSetInfLast b u v k`. -/
theorem not_mem_digitSetInfLast_self {b : ℕ} {u v : ℕ → ℕ} {k : ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu₀ : 2 ≤ u 0) :
    b ∉ digitSetInfLast b u v k := by
  rw [digitSetInfLast_def, mem_digitSums_iff_forall_mod_eq_zero hb]
  intro hmod
  have h1_not_mem : 1 ∉ exponentTInfLast u v k := by
    rintro ⟨j, jLast, -, h1⟩
    have hdvd_sum :
        u 0 ∣ ∑ h : Fin (k - 1), j h * (partialProd u ((h : ℕ) + 1) * partialProd v h) :=
      Finset.dvd_sum fun h _ ↦ dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_partialProd_of_lt u (Nat.succ_pos _)) _) _
    have hdvd_last : u 0 ∣ jLast * (partialProd u k * partialProd v (k - 1)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_partialProd_of_lt u hk) _) _
    have hle : u 0 ≤ 1 := Nat.le_of_dvd zero_lt_one (h1 ▸ dvd_add hdvd_sum hdvd_last)
    omega
  have hzero := hmod 1 h1_not_mem
  rw [pow_one, Nat.div_self (by omega), Nat.mod_eq_of_lt hb] at hzero
  exact one_ne_zero hzero

/-- When `2 ≤ b`, `1 ≤ k`, and `2 ≤ u 0`, `digitSetInfLast b u v k` is a proper subset of `ℕ`. -/
theorem digitSetInfLast_ne_univ {b : ℕ} {u v : ℕ → ℕ} {k : ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu₀ : 2 ≤ u 0) :
    digitSetInfLast b u v k ≠ Set.univ :=
  fun heq ↦ not_mem_digitSetInfLast_self hb hk hu₀ (heq ▸ Set.mem_univ b)

end Papers.arxiv_2303_09878

end
