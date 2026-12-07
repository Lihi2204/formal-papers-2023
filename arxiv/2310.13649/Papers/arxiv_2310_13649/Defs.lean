module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Long increasing subsequences
   and non-algebraicity", arXiv:2310.13649v6, https://arxiv.org/abs/2310.13649v6, DOI:
   https://doi.org/10.46298/dmtcs.12539. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import PaperLib.RingTheory.PowerSeries.DFinite
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Tactic.FinCases

/-!
# Definitions for "Long Increasing Subsequences and Non-algebraicity"

Core definitions, pattern classes, generating series, and open-problem predicates for
Miklos Bona's paper *Long increasing subsequences and non-algebraicity* (`arXiv:2310.13649`,
`DMTCS` vol. 26:1, doi `10.46298/dmtcs.12539`).

## Main declarations

- `Papers.«arxiv-2310.13649».avoidsSet_singleton_eq_avoidsFinset`,
  `Papers.«arxiv-2310.13649».avCount`,
  `Papers.«arxiv-2310.13649».IsSetWilfEquivalent`,
  `Papers.«arxiv-2310.13649».AvClass`,
  `Papers.«arxiv-2310.13649».avSeries`,
  `Papers.«arxiv-2310.13649».ogf_avClass_eq_avSeries`:
  pattern-set avoidance (`avoidsSet`), counting sequences, Wilf-equivalence, and
  ordinary generating series.
- `Papers.«arxiv-2310.13649».insertLastValue`,
  `Papers.«arxiv-2310.13649».appendLastBelowSet`,
  `Papers.«arxiv-2310.13649».avoidsSet_appendLastBelowSet_iff`,
  `Papers.«arxiv-2310.13649».patternA`,
  `Papers.«arxiv-2310.13649».pattern213Tail`,
  `Papers.«arxiv-2310.13649».patternB`,
  `Papers.«arxiv-2310.13649».patternRevPrefix`,
  `Papers.«arxiv-2310.13649».patternAm`:
  the permutation classes `A_{k,k}`, `B_{k,k}`, and `A_{k,k,m}`, plus explicit finite
  identifications for `A_{3,3}`, `A_{4,4}`, `A_{5,5}`, `B_{5,5}`, and `A_{5,5,3}`.
- `Papers.«arxiv-2310.13649».conjectureAsym`,
  `Papers.«arxiv-2310.13649».conjectureNonAlg`,
  `Papers.«arxiv-2310.13649».ExistsRToLMaxBijection`:
  formal statements of the paper's conjectures and open right-to-left maximum bijection question
  (using canonical `Equiv.Perm.IsRightToLeftMaxAt`).

## Source correspondence

Compiled source: `finallongtail_qed_right_aligned.tex`:
- Section 1 (Introduction, lines 81-102): `avCount`, `AvClass`, `avSeries`,
  `ogf_avClass_eq_avSeries`.
- Section 2 (Tools, lines 107-108): `isAlgebraic_iff_exists_poly_relation`.
- Section 3 (lines 150-163, 273-274): `patternA`, `patternA_three_eq`, `patternA_four_eq`,
  `patternA_five_eq`, `conjectureAsym`, `conjectureNonAlg`.
- Section 4 (lines 292-296): `IsSetWilfEquivalent`, `pattern213Tail`, `patternB`,
  `patternB_five_eq`.
- Section 5 (lines 362-368): `patternRevPrefix`, `patternAm`, `patternAm_five_three_eq`,
  `ExistsRToLMaxBijection`.
-/

public section

open Filter Asymptotics

namespace Papers.arxiv_2310_13649

/-! ### Pattern-Set Avoidance, Generating Series, and Wilf-Equivalence -/

section SetAvoidance

/-- The finset of permutations of length `n` avoiding every pattern in `S`. -/
noncomputable def avoidsSet (n : ℕ) (S : Set PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter (Equiv.Perm (Fin n))
    (fun ω ↦ ∀ π ∈ S, ω ∈ Equiv.Perm.avoidsFinset n π)
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_avoidsSet {n : ℕ} {S : Set PatternPerm} {ω : Equiv.Perm (Fin n)} :
    ω ∈ avoidsSet n S ↔ ∀ π ∈ S, ω.AvoidsPattern π := by
  simp [avoidsSet, Equiv.Perm.mem_avoidsFinset]

@[simp]
theorem card_avoidsSet_zero (S : Set PatternPerm) : (avoidsSet 0 S).card = 1 := by
  have h1 : avoidsSet 0 S = {1} := by
    ext ω
    rw [mem_avoidsSet, Finset.mem_singleton, Subsingleton.elim ω 1]
    simp only [iff_true]
    intro π _
    rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    rintro ⟨e, _⟩
    exact Fin.elim0 (e ⟨0, π.size_pos⟩)
  rw [h1, Finset.card_singleton]

/-- For a singleton pattern `{π}`, `avoidsSet n {π}` coincides with
`Equiv.Perm.avoidsFinset n π`. -/
theorem avoidsSet_singleton_eq_avoidsFinset (n : ℕ) (π : PatternPerm) :
    avoidsSet n ({π} : Set PatternPerm) = Equiv.Perm.avoidsFinset n π := by
  ext ω
  simp [mem_avoidsSet, Equiv.Perm.mem_avoidsFinset]

/-- The number `|Av_n(S)|` of length-`n` permutations avoiding a finite pattern set `S`. -/
noncomputable def avCount (S : Finset PatternPerm) (n : ℕ) : ℕ :=
  (avoidsSet n (S : Set PatternPerm)).card

/-- Definitional unfolding of `avCount`. -/
theorem avCount_def (S : Finset PatternPerm) (n : ℕ) :
    avCount S n = (avoidsSet n (S : Set PatternPerm)).card := by
  rfl

/-- Singleton avoidance counts match `(Equiv.Perm.avoidsFinset n π).card`. -/
@[simp]
theorem avCount_singleton (π : PatternPerm) (n : ℕ) :
    avCount {π} n = (Equiv.Perm.avoidsFinset n π).card := by
  rw [avCount_def, Finset.coe_singleton, avoidsSet_singleton_eq_avoidsFinset]

/-- At length `0`, `avCount S 0 = 1`. -/
@[simp]
theorem avCount_zero (S : Finset PatternPerm) : avCount S 0 = 1 := by
  rw [avCount_def, card_avoidsSet_zero]

/-- Two finite pattern sets `S` and `T` are Wilf-equivalent when `|Av_n(S)| = |Av_n(T)|` for all
`n : ℕ`. -/
def IsSetWilfEquivalent (S T : Finset PatternPerm) : Prop :=
  ∀ n : ℕ, avCount S n = avCount T n

/-- Definitional unfolding of `IsSetWilfEquivalent`. -/
theorem isSetWilfEquivalent_def (S T : Finset PatternPerm) :
    IsSetWilfEquivalent S T ↔ ∀ n : ℕ, avCount S n = avCount T n :=
  Iff.rfl

@[refl]
theorem IsSetWilfEquivalent.refl (S : Finset PatternPerm) : IsSetWilfEquivalent S S :=
  fun _ ↦ rfl

@[symm]
theorem IsSetWilfEquivalent.symm {S T : Finset PatternPerm} (h : IsSetWilfEquivalent S T) :
    IsSetWilfEquivalent T S :=
  fun n ↦ (h n).symm

@[trans]
theorem IsSetWilfEquivalent.trans {S T U : Finset PatternPerm}
    (h1 : IsSetWilfEquivalent S T) (h2 : IsSetWilfEquivalent T U) :
    IsSetWilfEquivalent S U :=
  fun n ↦ (h1 n).trans (h2 n)

/-- On singleton pattern sets, `IsSetWilfEquivalent {σ} {τ}` agrees with
`PatternPerm.IsWilfEquivalent σ τ`. -/
@[simp]
theorem isSetWilfEquivalent_singleton_iff (σ τ : PatternPerm) :
    IsSetWilfEquivalent {σ} {τ} ↔ PatternPerm.IsWilfEquivalent σ τ := by
  simp only [isSetWilfEquivalent_def, PatternPerm.isWilfEquivalent_def, avCount_singleton]
  refine forall_congr' fun n ↦ ?_
  simp only [Equiv.Perm.avoidsFinset_def]

/-- A levelwise bijection between `S`-avoiding and `T`-avoiding permutations witnesses
`IsSetWilfEquivalent S T`. -/
theorem isSetWilfEquivalent_of_equiv {S T : Finset PatternPerm}
    (e : ∀ n : ℕ,
      {ω : Equiv.Perm (Fin n) // ω ∈ avoidsSet n (S : Set PatternPerm)} ≃
        {ω : Equiv.Perm (Fin n) // ω ∈ avoidsSet n (T : Set PatternPerm)}) :
    IsSetWilfEquivalent S T := by
  intro n
  rw [avCount_def, avCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (e n)

/-- The graded combinatorial class `Av(S)` of all permutations avoiding `S`. -/
@[expose] def AvClass (S : Finset PatternPerm) : Type :=
  Σ n : ℕ, {ω : Equiv.Perm (Fin n) // ω ∈ avoidsSet n (S : Set PatternPerm)}

/-- The ordinary generating power series `A_S(z) = ∑_{n ≥ 0} |Av_n(S)| z^n`. -/
noncomputable def avSeries (R : Type*) [Semiring R] (S : Finset PatternPerm) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (avCount S n : R)

/-- Definitional unfolding of `avSeries`. -/
theorem avSeries_def (R : Type*) [Semiring R] (S : Finset PatternPerm) :
    avSeries R S = PowerSeries.mk fun n ↦ (avCount S n : R) := by
  rfl

/-- The `n`-th coefficient of `avSeries R S` is `(avCount S n : R)`. -/
@[simp, grind =]
theorem coeff_avSeries (R : Type*) [Semiring R] (S : Finset PatternPerm) (n : ℕ) :
    PowerSeries.coeff n (avSeries R S) = (avCount S n : R) := by
  rw [avSeries_def, PowerSeries.coeff_mk]

/-- Ring homomorphisms commute with forming `avSeries`. -/
@[simp]
theorem map_avSeries {R S' : Type*} [Semiring R] [Semiring S'] (φ : R →+* S')
    (P : Finset PatternPerm) :
    PowerSeries.map φ (avSeries R P) = avSeries S' P := by
  ext n
  simp

/-- `avSeries R S` coincides with the canonical combinatorial `Combinatorics.ogf` of `AvClass S`
graded by permutation length. -/
theorem ogf_avClass_eq_avSeries (R : Type*) [Semiring R] (S : Finset PatternPerm) :
    Combinatorics.ogf R (Sigma.fst : AvClass S → ℕ) = avSeries R S := by
  ext n
  rw [Combinatorics.coeff_ogf, coeff_avSeries, Combinatorics.countingSeq_def, avCount_def]
  have hfib : Combinatorics.sizeFiber (Sigma.fst : AvClass S → ℕ) n =
      Set.range (fun ω :
          {ω : Equiv.Perm (Fin n) // ω ∈ avoidsSet n (S : Set PatternPerm)} ↦
        (⟨n, ω⟩ : AvClass S)) := by
    ext ⟨m, ω⟩
    simp only [Combinatorics.mem_sizeFiber_iff, Set.mem_range]
    constructor
    · intro hm
      subst hm
      exact ⟨ω, rfl⟩
    · rintro ⟨_, h⟩
      exact congrArg Sigma.fst h.symm
  have hinj : Function.Injective
      (fun ω :
          {ω : Equiv.Perm (Fin n) // ω ∈ avoidsSet n (S : Set PatternPerm)} ↦
        (⟨n, ω⟩ : AvClass S)) := by
    intro a b h
    have heq := Sigma.ext_iff.mp h
    exact eq_of_heq heq.2
  rw [hfib, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Wilf-equivalent finite pattern sets have identical ordinary generating series. -/
theorem avSeries_eq_of_isSetWilfEquivalent (R : Type*) [Semiring R]
    {S T : Finset PatternPerm} (h : IsSetWilfEquivalent S T) :
    avSeries R S = avSeries R T := by
  ext n
  simp [h n]

/-- A power series over `ℂ` is algebraic over `ℂ[X]` iff there exist polynomials `P_0, ..., P_d`
with `P_d ≠ 0` such that `∑_{j=0}^d P_j(z) A(z)^j = 0`. -/
theorem isAlgebraic_iff_exists_poly_relation (A : PowerSeries ℂ) :
    IsAlgebraic (Polynomial ℂ) A ↔
      ∃ (d : ℕ) (P : Fin (d + 1) → Polynomial ℂ),
        P (Fin.last d) ≠ 0 ∧
          ∑ j : Fin (d + 1),
            algebraMap (Polynomial ℂ) (PowerSeries ℂ) (P j) * A ^ (j : ℕ) = 0 := by
  constructor
  · rintro ⟨p, hp0, hpa⟩
    refine ⟨p.natDegree, fun j ↦ p.coeff j, ?_, ?_⟩
    · simpa using Polynomial.leadingCoeff_ne_zero.mpr hp0
    · rw [← hpa, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range (fun i ↦
          algebraMap (Polynomial ℂ) (PowerSeries ℂ) (p.coeff i) * A ^ i)]
  · rintro ⟨d, P, hPd, hsum⟩
    let p : Polynomial (Polynomial ℂ) := ∑ j : Fin (d + 1), Polynomial.monomial j (P j)
    refine ⟨p, ?_, ?_⟩
    · intro hp0
      have hlast := congrArg (fun q : Polynomial (Polynomial ℂ) ↦ q.coeff d) hp0
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Polynomial.coeff_zero] at hlast
      rw [Finset.sum_eq_single (Fin.last d)] at hlast
      · simp only [Fin.val_last, Finsupp.single_eq_same] at hlast
        exact hPd hlast
      · intro b _ hbd
        have hne : (b : ℕ) ≠ d := fun heq ↦ hbd (Fin.ext heq)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ (Fin.last d)) hmem
    · simp only [p, map_sum, Polynomial.aeval_monomial]
      exact hsum

end SetAvoidance

/-! ### Pattern Classes `A_{k,k}`, `B_{k,k}`, and `A_{k,k,m}` -/

section PatternClasses

/-- Given a pattern `q` of length `ℓ` and an index `a : Fin ℓ`, construct the length-`(ℓ + 1)`
pattern whose first `ℓ` entries are order-isomorphic to `q` and whose last entry has value
`a.castSucc < ℓ`. -/
@[expose] def insertLastValue (q : PatternPerm) (a : Fin q.size) : PatternPerm :=
  PatternPerm.ofPerm (Nat.succ_pos q.size)
    { toFun := Fin.lastCases a.castSucc (fun i ↦ Fin.succAbove a.castSucc (q.perm i))
      invFun := fun y ↦
        if _ : y = a.castSucc then Fin.last q.size
        else Fin.castSucc (q.perm.symm (Fin.predAbove a y))
      left_inv := fun x ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) x
        · simp
        · have hne : Fin.succAbove a.castSucc (q.perm i) ≠ a.castSucc :=
            Fin.succAbove_ne a.castSucc (q.perm i)
          simp [hne]
      right_inv := fun y ↦ by
        by_cases h : y = a.castSucc
        · simp [h]
        · simp [h, Fin.succAbove_predAbove h] }

@[simp]
theorem size_insertLastValue (q : PatternPerm) (a : Fin q.size) :
    (insertLastValue q a).size = q.size + 1 :=
  rfl

theorem perm_insertLastValue_castSucc (q : PatternPerm) (a i : Fin q.size) :
    (insertLastValue q a).perm (Fin.castSucc i) = Fin.succAbove a.castSucc (q.perm i) := by
  change (Fin.lastCases a.castSucc (fun j ↦ Fin.succAbove a.castSucc (q.perm j))
    (Fin.castSucc i)) = Fin.succAbove a.castSucc (q.perm i)
  simp

theorem perm_insertLastValue_last (q : PatternPerm) (a : Fin q.size) :
    (insertLastValue q a).perm (Fin.last q.size) = a.castSucc := by
  change (Fin.lastCases a.castSucc (fun j ↦ Fin.succAbove a.castSucc (q.perm j))
    (Fin.last q.size)) = a.castSucc
  simp

/-- The finite set of all length-`(q.size + 1)` patterns starting with `q` and ending in an entry
strictly smaller than `q.size + 1` (in `1`-indexed values). -/
def appendLastBelowSet (q : PatternPerm) : Finset PatternPerm :=
  Finset.univ.image (insertLastValue q)

/-- Definitional unfolding of `appendLastBelowSet`. -/
theorem appendLastBelowSet_def (q : PatternPerm) :
    appendLastBelowSet q = Finset.univ.image (insertLastValue q) := by
  rfl

@[simp, grind =]
theorem mem_appendLastBelowSet {q π : PatternPerm} :
    π ∈ appendLastBelowSet q ↔ ∃ a : Fin q.size, insertLastValue q a = π := by
  simp [appendLastBelowSet_def]

/-- `insertLastValue q` is injective in `a : Fin q.size`. -/
theorem insertLastValue_injective (q : PatternPerm) :
    Function.Injective (insertLastValue q) := by
  intro a b hab
  have hlast := congrArg
    (fun ρ : PatternPerm ↦ if h : q.size < ρ.size then (ρ.perm ⟨q.size, h⟩).val else 0) hab
  simp only [size_insertLastValue, Nat.lt_succ_self, ↓reduceDIte] at hlast
  change ((insertLastValue q a).perm (Fin.last q.size)).val =
    ((insertLastValue q b).perm (Fin.last q.size)).val at hlast
  rw [perm_insertLastValue_last, perm_insertLastValue_last] at hlast
  exact Fin.ext hlast

/-- For every `q : PatternPerm`, `appendLastBelowSet q` has exactly `q.size` elements. -/
@[simp]
theorem card_appendLastBelowSet (q : PatternPerm) :
    (appendLastBelowSet q).card = q.size := by
  rw [appendLastBelowSet_def, Finset.card_image_of_injective _ (insertLastValue_injective q),
    Finset.card_fin]

/-- Every pattern in `appendLastBelowSet q` has size `q.size + 1`. -/
theorem size_of_mem_appendLastBelowSet {q π : PatternPerm} (hπ : π ∈ appendLastBelowSet q) :
    π.size = q.size + 1 := by
  rcases mem_appendLastBelowSet.mp hπ with ⟨a, rfl⟩
  exact size_insertLastValue q a

/-- Universal characterization: a permutation `ω : Equiv.Perm (Fin n)` avoids
`appendLastBelowSet q` iff for every copy `e : Fin q.size ↪o Fin n` of `q` in `ω` and every
index `j > e (last)`, `ω j` is strictly greater than every `ω (e i)` (equivalently, no `j`
strictly to the right of `e` has `ω j` below the maximum value of the `q`-copy). -/
theorem avoidsSet_appendLastBelowSet_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (q : PatternPerm) :
    ω ∈ avoidsSet n (appendLastBelowSet q : Set PatternPerm) ↔
      ∀ (e : Fin q.size ↪o Fin n),
        IsOrderIsomorphic (fun i ↦ ω (e i)) q.perm →
        ∀ j : Fin n, e ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ < j →
          ∀ i : Fin q.size, ω (e i) < ω j := by
  have hiso_q : ∀ (e : Fin q.size ↪o Fin n),
      IsOrderIsomorphic (fun i ↦ ω (e i)) q.perm →
      ∀ (j : Fin n) (hj : e ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ < j)
        (hlt : ∃ i : Fin q.size, ω j < ω (e i)),
        ∃ a : Fin q.size, ω.ContainsPattern (insertLastValue q a) := by
    intro e he j hj ⟨i₀, hi₀⟩
    let s := Finset.univ.filter (fun i : Fin q.size ↦ ω (e i) < ω j)
    have hs_lt : s.card < q.size := by
      have hi₀_nmem : i₀ ∉ s := by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact hi₀.le
      calc s.card ≤ (Finset.univ.erase i₀).card := Finset.card_le_card (by
            intro i hi
            rw [Finset.mem_erase]
            exact ⟨fun heq ↦ hi₀_nmem (heq ▸ hi), Finset.mem_univ _⟩)
        _ = q.size - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        _ < q.size := Nat.sub_lt q.size_pos one_pos
    let a : Fin q.size := ⟨s.card, hs_lt⟩
    refine ⟨a, ?_⟩
    rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    let f : Fin (q.size + 1) → Fin n := Fin.lastCases j e
    have hf_sm : StrictMono f := by
      intro x y hxy
      cases x using Fin.lastCases with
      | last => exact absurd hxy (not_lt_of_ge (Fin.le_last y))
      | cast ix =>
        cases y using Fin.lastCases with
        | last =>
          have hle : ix ≤ ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ :=
            Fin.le_def.mpr (Nat.le_sub_one_of_lt ix.isLt)
          simpa [f] using (e.monotone hle).trans_lt hj
        | cast iy =>
          simpa [f] using e.strictMono (Fin.castSucc_lt_castSucc_iff.mp hxy)
    refine ⟨OrderEmbedding.ofStrictMono f hf_sm, ?_⟩
    rw [isOrderIsomorphic_def]
    intro x y
    have hbij : ∀ i : Fin q.size, ω (e i) < ω j ↔ (q.perm i).val < a.val := by
      intro i
      have hcard_lt : ∀ u : Fin q.size,
          (Finset.univ.filter (fun r : Fin q.size ↦ q.perm r < q.perm u)).card =
            (q.perm u).val := by
        intro u
        have himg : (Finset.univ.filter (fun r : Fin q.size ↦ q.perm r < q.perm u)).image q.perm =
            Finset.Iio (q.perm u) := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Iio]
          exact ⟨fun ⟨r, hr, hr'⟩ ↦ hr'.symm ▸ hr, fun hv ↦ ⟨q.perm.symm v, by simpa using hv,
            q.perm.apply_symm_apply v⟩⟩
        rw [← Finset.card_image_of_injective _ q.perm.injective, himg, Fin.card_Iio]
      have hdown : ∀ u v : Fin q.size, u ∈ s → q.perm v < q.perm u → v ∈ s := by
        intro u v hu huv
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact (((isOrderIsomorphic_def _ _).mp he v u).mpr huv).trans hu
      have hs_eq_pref : ∀ r : Fin q.size, r ∈ s ↔ (q.perm r).val < s.card := by
        intro r
        constructor
        · intro hr
          rw [← hcard_lt r]
          refine Finset.card_lt_card ⟨fun u hu ↦ hdown r u hr ((Finset.mem_filter.mp hu).2), ?_⟩
          intro hsub_s
          have hr' := hsub_s hr
          simp at hr'
        · intro hr
          by_contra hr_nmem
          have hle_all : ∀ u ∈ s, q.perm u < q.perm r := by
            intro u hu
            rcases lt_or_ge (q.perm u) (q.perm r) with hlt | hge
            · exact hlt
            · rcases eq_or_lt_of_le hge with heq | hgt
              · exact absurd (q.perm.injective heq ▸ hu) hr_nmem
              · exact absurd (hdown u r hu hgt) hr_nmem
          have hsub_lt : s ⊆ Finset.univ.filter (fun u : Fin q.size ↦ q.perm u < q.perm r) :=
            fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_all u hu⟩
          have hcard_le := (Finset.card_le_card hsub_lt).trans_eq (hcard_lt r)
          omega
      simpa [s, a] using hs_eq_pref i
    change ω (f x) < ω (f y) ↔
      ((insertLastValue q a).perm x).val < ((insertLastValue q a).perm y).val
    cases x using Fin.lastCases with
    | last =>
      cases y using Fin.lastCases with
      | last => simp [f]
      | cast iy =>
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, perm_insertLastValue_last,
          perm_insertLastValue_castSucc, Fin.val_castSucc]
        have hne : ω j ≠ ω (e iy) := fun h ↦ by
          have := ω.injective h
          have hlt : e iy < j :=
            (e.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt iy.isLt))).trans_lt hj
          exact hlt.ne this.symm
        rw [← not_le, le_iff_lt_or_eq, or_iff_left hne.symm, hbij iy]
        dsimp [Fin.succAbove]
        split_ifs with hlt
        · rw [Fin.lt_def] at hlt
          simp only [Fin.val_castSucc] at hlt ⊢
          omega
        · rw [Fin.lt_def] at hlt
          simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢
          omega
    | cast ix =>
      cases y using Fin.lastCases with
      | last =>
        simp only [f, Fin.lastCases_castSucc, Fin.lastCases_last, perm_insertLastValue_castSucc,
          perm_insertLastValue_last, Fin.val_castSucc]
        rw [hbij ix]
        dsimp [Fin.succAbove]
        split_ifs with hlt
        · rw [Fin.lt_def] at hlt
          simp only [Fin.val_castSucc] at hlt ⊢
        · rw [Fin.lt_def] at hlt
          simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢
          omega
      | cast iy =>
        simp only [f, Fin.lastCases_castSucc, perm_insertLastValue_castSucc]
        change ω (e ix) < ω (e iy) ↔
          Fin.succAbove a.castSucc (q.perm ix) < Fin.succAbove a.castSucc (q.perm iy)
        rw [(Fin.strictMono_succAbove a.castSucc).lt_iff_lt]
        exact ((isOrderIsomorphic_def _ _).mp he ix iy)
  rw [mem_avoidsSet]
  simp only [Finset.mem_coe]
  constructor
  · intro h e he j hj i
    by_cases hlt : ω (e i) < ω j
    · exact hlt
    · have hne : ω j ≠ ω (e i) := fun h' ↦ by
        have hji : j = e i := ω.injective h'
        have hij : e i < j :=
          (e.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))).trans_lt hj
        exact hij.ne hji.symm
      have hgt : ω j < ω (e i) := lt_of_le_of_ne (not_lt.mp hlt) hne
      obtain ⟨a, ha⟩ := hiso_q e he j hj ⟨i, hgt⟩
      exact absurd ha ((Equiv.Perm.avoidsPattern_iff _ _).mp
        (h (insertLastValue q a) (mem_appendLastBelowSet.mpr ⟨a, rfl⟩)))
  · intro h π hπ
    rcases mem_appendLastBelowSet.mp hπ with ⟨a, rfl⟩
    rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    rintro ⟨e, he⟩
    let e0 : Fin q.size ↪o Fin n := (Fin.castSuccOrderEmb).trans e
    have he0_iso : IsOrderIsomorphic (fun i ↦ ω (e0 i)) q.perm := by
      rw [isOrderIsomorphic_def]
      intro i j
      have hij := ((isOrderIsomorphic_def _ _).mp he (Fin.castSucc i) (Fin.castSucc j))
      change ω (e i.castSucc) < ω (e j.castSucc) ↔
        ((insertLastValue q a).perm i.castSucc).val <
          ((insertLastValue q a).perm j.castSucc).val at hij
      simp only [perm_insertLastValue_castSucc] at hij
      change ω (e0 i) < ω (e0 j) ↔
        Fin.succAbove a.castSucc (q.perm i) < Fin.succAbove a.castSucc (q.perm j) at hij
      rw [(Fin.strictMono_succAbove a.castSucc).lt_iff_lt] at hij
      exact hij
    have hj_gt : e0 ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩ < e (Fin.last q.size) :=
      e.strictMono (Fin.lt_def.mpr (by
        simp only [Fin.val_last]
        exact Nat.sub_lt q.size_pos one_pos))
    let i_max := q.perm.symm ⟨q.size - 1, Nat.sub_lt q.size_pos one_pos⟩
    have h_gt_last := h e0 he0_iso (e (Fin.last q.size)) hj_gt i_max
    have h_lt_last : ω (e (Fin.last q.size)) < ω (e0 i_max) := by
      have hcmp := ((isOrderIsomorphic_def _ _).mp he (Fin.last q.size) (Fin.castSucc i_max))
      change ω (e (Fin.last q.size)) < ω (e i_max.castSucc) ↔
        ((insertLastValue q a).perm (Fin.last q.size)).val <
          ((insertLastValue q a).perm i_max.castSucc).val at hcmp
      rw [perm_insertLastValue_last, perm_insertLastValue_castSucc, Equiv.apply_symm_apply] at hcmp
      apply hcmp.mpr
      change a.castSucc.val < (Fin.succAbove a.castSucc ⟨q.size - 1, _⟩).val
      dsimp [Fin.succAbove]
      split_ifs with hlt
      · rw [Fin.lt_def] at hlt
        have ha_lt := a.isLt
        simp only [Fin.val_castSucc] at hlt ⊢
        omega
      · have hpos := q.size_pos
        have ha_lt := a.isLt
        change a.val < q.size - 1 + 1
        omega
    exact h_gt_last.asymm h_lt_last

/-- The pattern `213...ℓ` of length `ℓ ≥ 2` (`21` for `ℓ = 2`, `21 ⊕ 1...(ℓ-2)` for `ℓ ≥ 3`). -/
@[expose] def pattern213Tail (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : PatternPerm :=
  if h2 : ℓ = 2 then PatternPerm.perm21
  else PatternPerm.perm21.directSum (PatternPerm.increasingPerm (ℓ - 2) (by omega))

@[simp]
theorem size_pattern213Tail (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : (pattern213Tail ℓ hℓ).size = ℓ := by
  unfold pattern213Tail
  split_ifs with h2
  · simp [h2]
  · simp; omega

@[simp]
theorem pattern213Tail_three :
    pattern213Tail 3 (by decide) = PatternPerm.perm213 := by
  apply PatternPerm.eq_of_size_eq (by simp)
  intro i
  fin_cases i <;> decide

/-- The pattern `m(m-1)...21(m+1)...k` of length `k` obtained by reversing the prefix of length `m`
(`1 ≤ m ≤ k`). -/
@[expose] def patternRevPrefix (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) : PatternPerm :=
  if h : m = k then PatternPerm.decreasingPerm m hm
  else (PatternPerm.decreasingPerm m hm).directSum
    (PatternPerm.increasingPerm (k - m) (by omega))

@[simp]
theorem size_patternRevPrefix (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) :
    (patternRevPrefix k m hm hmk).size = k := by
  unfold patternRevPrefix
  split_ifs with h
  · simp [h]
  · simp; omega

/-- At `m = 2` and `2 ≤ k`, `patternRevPrefix k 2` agrees with `pattern213Tail k`. -/
theorem patternRevPrefix_two_eq_pattern213Tail (k : ℕ) (hk : 2 ≤ k) :
    patternRevPrefix k 2 (by decide) hk = pattern213Tail k hk := by
  have hdec : PatternPerm.decreasingPerm 2 (by decide) = PatternPerm.perm21 := by
    apply PatternPerm.eq_of_size_eq (by decide)
    intro i
    fin_cases i <;> decide
  unfold patternRevPrefix pattern213Tail
  by_cases h2 : k = 2
  · subst h2
    simpa using hdec
  · simp [h2, Ne.symm h2, hdec]

private lemma perm_val_last_of_eq {σ τ : PatternPerm} (h : σ = τ) :
    (σ.perm ⟨σ.size - 1, Nat.sub_lt σ.size_pos one_pos⟩).val =
      (τ.perm ⟨τ.size - 1, Nat.sub_lt τ.size_pos one_pos⟩).val := by
  subst h
  rfl

/-- The last entry of `patternRevPrefix k m hm hmk` is the maximum value `k - 1` whenever
`m < k`. -/
theorem perm_patternRevPrefix_last {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k) :
    (patternRevPrefix k m hm hmk.le).perm
        ⟨(patternRevPrefix k m hm hmk.le).size - 1,
          Nat.sub_lt (patternRevPrefix k m hm hmk.le).size_pos one_pos⟩ =
      ⟨(patternRevPrefix k m hm hmk.le).size - 1,
        Nat.sub_lt (patternRevPrefix k m hm hmk.le).size_pos one_pos⟩ := by
  let σ := PatternPerm.decreasingPerm m hm
  let τ := PatternPerm.increasingPerm (k - m) (by omega)
  have hσ : σ.size = m := PatternPerm.size_decreasingPerm m hm
  have hτ : τ.size = k - m := PatternPerm.size_increasingPerm (k - m) (by omega)
  have h_eq : patternRevPrefix k m hm hmk.le = σ.directSum τ := by
    simp [patternRevPrefix, hmk.ne, σ, τ]
  have hsz : (σ.directSum τ).size = σ.size + τ.size := PatternPerm.size_directSum σ τ
  let j : Fin τ.size := ⟨k - m - 1, by rw [hτ]; omega⟩
  have hid : (⟨(σ.directSum τ).size - 1, Nat.sub_lt (σ.directSum τ).size_pos one_pos⟩ :
      Fin (σ.directSum τ).size) = Fin.natAdd σ.size j := by
    ext
    simp only [hsz, Fin.val_natAdd, hσ, hτ, j]
    omega
  rw [Fin.ext_iff, perm_val_last_of_eq h_eq]
  change ((σ.directSum τ).perm ⟨(σ.directSum τ).size - 1,
    Nat.sub_lt (σ.directSum τ).size_pos one_pos⟩).val =
      (patternRevPrefix k m hm hmk.le).size - 1
  rw [hid, PatternPerm.perm_directSum_natAdd]
  simp only [Fin.val_natAdd, τ, PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply, j, hσ,
    size_patternRevPrefix]
  omega

/-- The last entry of `pattern213Tail ℓ hℓ` is the maximum value `ℓ - 1` whenever `3 ≤ ℓ`. -/
theorem perm_pattern213Tail_last {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (pattern213Tail ℓ (by omega)).perm
        ⟨(pattern213Tail ℓ (by omega)).size - 1,
          Nat.sub_lt (pattern213Tail ℓ (by omega)).size_pos one_pos⟩ =
      ⟨(pattern213Tail ℓ (by omega)).size - 1,
        Nat.sub_lt (pattern213Tail ℓ (by omega)).size_pos one_pos⟩ := by
  rw [← patternRevPrefix_two_eq_pattern213Tail]
  exact perm_patternRevPrefix_last (by decide) (by omega)

/-- The finite pattern class `A_{k,k}` (`k ≥ 2`) consisting of the `k - 1` patterns of length `k`
starting with `12...(k-1)` and ending in an entry strictly smaller than `k`. -/
def patternA (k : ℕ) (hk : 2 ≤ k := by omega) : Finset PatternPerm :=
  appendLastBelowSet (PatternPerm.increasingPerm (k - 1) (by omega))

/-- Definitional unfolding of `patternA`. -/
theorem patternA_def (k : ℕ) (hk : 2 ≤ k) :
    patternA k hk = appendLastBelowSet (PatternPerm.increasingPerm (k - 1) (by omega)) := by
  rfl

/-- `patternA k hk` has cardinality `k - 1`. -/
@[simp]
theorem card_patternA (k : ℕ) (hk : 2 ≤ k) : (patternA k hk).card = k - 1 := by
  simp [patternA_def]

/-- The finite pattern class `B_{k,k}` (`k ≥ 3`) consisting of the `k - 1` patterns of length `k`
whose first `k - 1` entries form `213...(k-1)` and whose last entry is strictly smaller than `k`.
-/
def patternB (k : ℕ) (hk : 3 ≤ k := by omega) : Finset PatternPerm :=
  appendLastBelowSet (pattern213Tail (k - 1) (by omega))

/-- Definitional unfolding of `patternB`. -/
theorem patternB_def (k : ℕ) (hk : 3 ≤ k) :
    patternB k hk = appendLastBelowSet (pattern213Tail (k - 1) (by omega)) := by
  rfl

/-- `patternB k hk` has cardinality `k - 1`. -/
@[simp]
theorem card_patternB (k : ℕ) (hk : 3 ≤ k) : (patternB k hk).card = k - 1 := by
  simp [patternB_def]

/-- The generalized finite pattern class `A_{k,k,m}` (`1 ≤ m < k - 1`) consisting of the `k - 1`
patterns of length `k` whose first `k - 1` entries form `m(m-1)...21(m+1)...(k-1)` and whose last
entry is strictly smaller than `k`. -/
def patternAm (k m : ℕ) (hm : 1 ≤ m := by omega) (hmk : m < k - 1 := by omega) :
    Finset PatternPerm :=
  appendLastBelowSet (patternRevPrefix (k - 1) m hm hmk.le)

/-- Definitional unfolding of `patternAm`. -/
theorem patternAm_def (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k - 1) :
    patternAm k m hm hmk = appendLastBelowSet (patternRevPrefix (k - 1) m hm hmk.le) := by
  rfl

/-- `patternAm k m hm hmk` has cardinality `k - 1`. -/
@[simp]
theorem card_patternAm (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k - 1) :
    (patternAm k m hm hmk).card = k - 1 := by
  simp [patternAm_def]

/-- `patternB k hk` coincides with `patternAm k 2`. -/
theorem patternB_eq_patternAm_two (k : ℕ) (hk : 4 ≤ k) :
    patternB k (by omega) = patternAm k 2 (by decide) (by omega) := by
  rw [patternB_def, patternAm_def, patternRevPrefix_two_eq_pattern213Tail]

/-! ### Explicit Finite Class Verifications (`A_{3,3}`, `A_{4,4}`, `A_{5,5}`, `B_{5,5}`,
`A_{5,5,3}`) -/

/-- Explicit elements of `A_{3,3} = {132, 231}`. -/
theorem patternA_three_eq :
    patternA 3 (by decide) = {PatternPerm.perm132, PatternPerm.perm231} := by
  decide

/-- Explicit elements of `A_{4,4} = {1243, 1342, 2341}`. -/
theorem patternA_four_eq :
    patternA 4 (by decide) =
      {PatternPerm.perm1243,
       PatternPerm.ofList [1, 3, 4, 2] (by decide) (by decide) (by decide),
       PatternPerm.ofList [2, 3, 4, 1] (by decide) (by decide) (by decide)} := by
  decide

/-- Explicit elements of `A_{5,5} = {12354, 12453, 13452, 23451}`. -/
theorem patternA_five_eq :
    patternA 5 (by decide) =
      {PatternPerm.ofList [1, 2, 3, 5, 4] (by decide) (by decide) (by decide),
       PatternPerm.ofList [1, 2, 4, 5, 3] (by decide) (by decide) (by decide),
       PatternPerm.ofList [1, 3, 4, 5, 2] (by decide) (by decide) (by decide),
       PatternPerm.ofList [2, 3, 4, 5, 1] (by decide) (by decide) (by decide)} := by
  decide

/-- Explicit elements of `B_{5,5} = {21354, 21453, 31452, 32451}`. -/
theorem patternB_five_eq :
    patternB 5 (by decide) =
      {PatternPerm.ofList [2, 1, 3, 5, 4] (by decide) (by decide) (by decide),
       PatternPerm.ofList [2, 1, 4, 5, 3] (by decide) (by decide) (by decide),
       PatternPerm.ofList [3, 1, 4, 5, 2] (by decide) (by decide) (by decide),
       PatternPerm.ofList [3, 2, 4, 5, 1] (by decide) (by decide) (by decide)} := by
  decide

/-- Explicit elements of `A_{5,5,3} = {32154, 42153, 43152, 43251}`. -/
theorem patternAm_five_three_eq :
    patternAm 5 3 (by decide) (by decide) =
      {PatternPerm.ofList [3, 2, 1, 5, 4] (by decide) (by decide) (by decide),
       PatternPerm.ofList [4, 2, 1, 5, 3] (by decide) (by decide) (by decide),
       PatternPerm.ofList [4, 3, 1, 5, 2] (by decide) (by decide) (by decide),
       PatternPerm.ofList [4, 3, 2, 5, 1] (by decide) (by decide) (by decide)} := by
  decide

end PatternClasses

/-! ### Open Conjectures and the Right-to-Left Maximum Bijection Question -/

section OpenProblems

/-- Conjecture (`\label{asym}`): there exists a constant `R` such that
`|Av_n(A_{5,5})| ~ R * 10^n / n^4` as `n → ∞`. -/
def conjectureAsym : Prop :=
  ∃ R : ℝ,
    (fun n : ℕ ↦ (avCount (patternA 5 (by decide)) n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ R * (10 : ℝ) ^ n / (n : ℝ) ^ 4)

/-- Definitional unfolding of `conjectureAsym`. -/
theorem conjectureAsym_def :
    conjectureAsym ↔
      ∃ R : ℝ,
        (fun n : ℕ ↦ (avCount (patternA 5 (by decide)) n : ℝ)) ~[atTop]
          (fun n : ℕ ↦ R * (10 : ℝ) ^ n / (n : ℝ) ^ 4) :=
  Iff.rfl

/-- Conjecture (`\label{nonalg}`): the generating series `A_{A_{5,5}}(z)` is not algebraic over
`ℂ[X]` (proved unconditionally later in the formalization). -/
def conjectureNonAlg : Prop :=
  ¬ IsAlgebraic (Polynomial ℂ) (avSeries ℂ (patternA 5 (by decide)))

/-- Definitional unfolding of `conjectureNonAlg`. -/
theorem conjectureNonAlg_def :
    conjectureNonAlg ↔ ¬ IsAlgebraic (Polynomial ℂ) (avSeries ℂ (patternA 5 (by decide))) :=
  Iff.rfl

/-- Open question (`\label{bijective}`): for parameters `k, m` (`1 ≤ m ≤ k`), whether for all
`n : ℕ` there exists a bijection `G : Av_n(12...k) ≃ Av_n(m(m-1)...21(m+1)...k)` fixing all
right-to-left maxima (preserving `Equiv.Perm.IsRightToLeftMaxAt` positions and their values). -/
def ExistsRToLMaxBijection (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hmk : m ≤ k) : Prop :=
  ∀ n : ℕ,
    ∃ G :
        Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm k hk) ≃
          Equiv.Perm.avoidsFinset n (patternRevPrefix k m hm hmk),
      ∀ (p : Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm k hk)) (i : Fin n),
        (p.1.IsRightToLeftMaxAt i ↔ (G p).1.IsRightToLeftMaxAt i) ∧
          (p.1.IsRightToLeftMaxAt i → (G p).1 i = p.1 i)

/-- Definitional unfolding of `ExistsRToLMaxBijection`. -/
theorem existsRToLMaxBijection_def (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hmk : m ≤ k) :
    ExistsRToLMaxBijection k m hk hm hmk ↔
      ∀ n : ℕ,
        ∃ G :
            Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm k hk) ≃
              Equiv.Perm.avoidsFinset n (patternRevPrefix k m hm hmk),
          ∀ (p : Equiv.Perm.avoidsFinset n (PatternPerm.increasingPerm k hk)) (i : Fin n),
            (p.1.IsRightToLeftMaxAt i ↔ (G p).1.IsRightToLeftMaxAt i) ∧
              (p.1.IsRightToLeftMaxAt i → (G p).1 i = p.1 i) :=
  Iff.rfl

end OpenProblems

end Papers.arxiv_2310_13649

