module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Permutation Patterns
   of the Iterated Syracuse Function", arXiv:2308.00644, https://arxiv.org/abs/2308.00644v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Papers.arxiv_2308_00644.SyracuseDefs

import Mathlib.Tactic.FinCases

/-!
# Permutation Patterns of Syracuse Orbit Tuples

Formalizes permutation patterns of distinct real/integer $n$-tuples and initial segments
$(m, S(m), \dots, S^{n-1}(m))$ of the Syracuse function for Melvyn B. Nathanson, *Permutation
Patterns of the Iterated Syracuse Function* (`arXiv:2308.00644`, Integers 24A (2024), #A14,
pp. 1–24).

Every declaration lives inside `namespace Papers.arxiv_2308_00644` and is proved under standard
Lean axioms.

## Main declarations

- `existsUnique_perm_sorting`, `perm1342`, `example_tuple_7_13_18_11`, `perm1234`..`perm2143`.
- `syracuseTuple`, `HasSyracusePattern`, `syracusePatternSet`,
  `syracusePatternSet_subset_omegaSet`, `zero_not_mem_syracusePatternSet`,
  `disjoint_syracusePatternSet_of_ne`, `hasSyracusePattern_perm12_iff`..`perm2143_iff`.
- `hasSyracusePattern_of_appendTop`, `not_exists_hasSyracusePattern_appendTop`.

## Source correspondence

- `main.tex` Section 1 (lines 284–347).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_00644

/-! ### 1. Permutation Patterns of Tuples and Length-4 Constants -/

/-- The paper's sorted-rearrangement characterization of the permutation pattern
`PatternPerm.ofTuple`: for an injective $n$-tuple $x$, there is a unique permutation
$\sigma \in \Sigma_n$ such that $x_i = y_{\sigma(i)}$ for a strictly increasing rearrangement
$y_0 < \dots < y_{n-1}$, and $\sigma$ coincides with `(PatternPerm.ofTuple hn x hx).perm`. -/
theorem existsUnique_perm_sorting {n : ℕ} (hn : 0 < n) {α : Type*} [LinearOrder α]
    (x : Fin n → α) (hx : Function.Injective x) :
    ∃! p : Equiv.Perm (Fin n), ∃ y : Fin n → α, StrictMono y ∧ ∀ i : Fin n, x i = y (p i) := by
  let π := PatternPerm.ofTuple hn x hx
  let p : Equiv.Perm (Fin n) := π.perm
  refine ⟨p, ?_, ?_⟩
  · refine ⟨fun r ↦ x (p.symm r), fun r₁ r₂ hr ↦ ?_, fun i ↦ ?_⟩
    · have hiso := PatternPerm.isOrderIsomorphic_ofTuple hn x hx
      refine (hiso (p.symm r₁) (p.symm r₂)).mp ?_
      change p (p.symm r₁) < p (p.symm r₂)
      rwa [p.apply_symm_apply, p.apply_symm_apply]
    · dsimp only
      rw [p.symm_apply_apply]
  · rintro q ⟨y, hy, hxy⟩
    have hiso_q : IsOrderIsomorphic q x := fun i j ↦ by
      rw [hxy i, hxy j]
      exact hy.lt_iff_lt.symm
    exact IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
      (hiso_q.trans (PatternPerm.isOrderIsomorphic_ofTuple hn x hx).symm)

/-- The permutation `(1, 3, 4, 2)`. -/
def perm1342 : PatternPerm := PatternPerm.ofList [1, 3, 4, 2] (by decide) (by decide) (by decide)

/-- The concrete tuple `(7, 13, 18, 11)` has permutation pattern `(1, 3, 4, 2)`. -/
theorem example_tuple_7_13_18_11 :
    PatternPerm.ofTuple (by omega) (![7, 13, 18, 11] : Fin 4 → ℕ) (by decide) = perm1342 := by
  symm
  refine PatternPerm.ofTuple_eq_of_isOrderIsomorphic (by omega) (by decide) rfl fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> decide

/-- Length-4 permutation pattern `(1, 2, 3, 4)`. -/
def perm1234 : PatternPerm := PatternPerm.ofList [1, 2, 3, 4] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(1, 2, 4, 3)`. -/
def perm1243 : PatternPerm := PatternPerm.ofList [1, 2, 4, 3] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(2, 3, 4, 1)`. -/
def perm2341 : PatternPerm := PatternPerm.ofList [2, 3, 4, 1] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(1, 3, 2, 4)`. -/
def perm1324 : PatternPerm := PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(2, 4, 3, 1)`. -/
def perm2431 : PatternPerm := PatternPerm.ofList [2, 4, 3, 1] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(1, 4, 2, 3)`. -/
def perm1423 : PatternPerm := PatternPerm.ofList [1, 4, 2, 3] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(1, 4, 3, 2)`. -/
def perm1432 : PatternPerm := PatternPerm.ofList [1, 4, 3, 2] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(2, 1, 3, 4)`. -/
def perm2134 : PatternPerm := PatternPerm.ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(3, 1, 4, 2)`. -/
def perm3142 : PatternPerm := PatternPerm.ofList [3, 1, 4, 2] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(3, 2, 4, 1)`. -/
def perm3241 : PatternPerm := PatternPerm.ofList [3, 2, 4, 1] (by decide) (by decide) (by decide)
/-- Length-4 permutation pattern `(2, 1, 4, 3)`. -/
def perm2143 : PatternPerm := PatternPerm.ofList [2, 1, 4, 3] (by decide) (by decide) (by decide)

@[simp] theorem size_perm1234 : perm1234.size = 4 := by rfl
@[simp] theorem size_perm1243 : perm1243.size = 4 := by rfl
@[simp] theorem size_perm1342 : perm1342.size = 4 := by rfl
@[simp] theorem size_perm2341 : perm2341.size = 4 := by rfl
@[simp] theorem size_perm1324 : perm1324.size = 4 := by rfl
@[simp] theorem size_perm2431 : perm2431.size = 4 := by rfl
@[simp] theorem size_perm1423 : perm1423.size = 4 := by rfl
@[simp] theorem size_perm1432 : perm1432.size = 4 := by rfl
@[simp] theorem size_perm2134 : perm2134.size = 4 := by rfl
@[simp] theorem size_perm3142 : perm3142.size = 4 := by rfl
@[simp] theorem size_perm3241 : perm3241.size = 4 := by rfl
@[simp] theorem size_perm2143 : perm2143.size = 4 := by rfl

theorem val_perm_perm1234 (i : Fin 4) :
    (perm1234.perm (i.cast size_perm1234.symm)).val = ([0, 1, 2, 3] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm1243 (i : Fin 4) :
    (perm1243.perm (i.cast size_perm1243.symm)).val = ([0, 1, 3, 2] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm1342 (i : Fin 4) :
    (perm1342.perm (i.cast size_perm1342.symm)).val = ([0, 2, 3, 1] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm2341 (i : Fin 4) :
    (perm2341.perm (i.cast size_perm2341.symm)).val = ([1, 2, 3, 0] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm1324 (i : Fin 4) :
    (perm1324.perm (i.cast size_perm1324.symm)).val = ([0, 2, 1, 3] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm2431 (i : Fin 4) :
    (perm2431.perm (i.cast size_perm2431.symm)).val = ([1, 3, 2, 0] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm1423 (i : Fin 4) :
    (perm1423.perm (i.cast size_perm1423.symm)).val = ([0, 3, 1, 2] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm1432 (i : Fin 4) :
    (perm1432.perm (i.cast size_perm1432.symm)).val = ([0, 3, 2, 1] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm2134 (i : Fin 4) :
    (perm2134.perm (i.cast size_perm2134.symm)).val = ([1, 0, 2, 3] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm3142 (i : Fin 4) :
    (perm3142.perm (i.cast size_perm3142.symm)).val = ([2, 0, 3, 1] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm3241 (i : Fin 4) :
    (perm3241.perm (i.cast size_perm3241.symm)).val = ([2, 1, 3, 0] : List ℕ)[i.val] := by
  fin_cases i <;> rfl
theorem val_perm_perm2143 (i : Fin 4) :
    (perm2143.perm (i.cast size_perm2143.symm)).val = ([1, 0, 3, 2] : List ℕ)[i.val] := by
  fin_cases i <;> rfl

/-! ### 2. Syracuse Orbit Tuples and Pattern Characterization -/

/-- The initial length-`n` Syracuse orbit tuple $(m, S(m), \dots, S^{n-1}(m))$. -/
def syracuseTuple (n m : ℕ) : Fin n → ℕ :=
  fun i ↦ Nat.collatzSyracuseStep^[i.1] m

/-- Coordinate evaluation for `syracuseTuple`. -/
@[simp]
theorem syracuseTuple_apply (n m : ℕ) (i : Fin n) :
    syracuseTuple n m i = Nat.collatzSyracuseStep^[i.1] m := by rfl

/-- An odd integer $m \in \Omega$ has Syracuse permutation pattern $\sigma$ when its orbit tuple
of length `σ.size` has distinct coordinates and standardizes to $\sigma$. -/
def HasSyracusePattern (σ : PatternPerm) (m : ℕ) : Prop :=
  Odd m ∧
    ∃ h : Function.Injective (syracuseTuple σ.size m),
      PatternPerm.ofTuple σ.size_pos (syracuseTuple σ.size m) h = σ

/-- Definitional unfolding of `HasSyracusePattern`. -/
lemma hasSyracusePattern_def (σ : PatternPerm) (m : ℕ) :
    HasSyracusePattern σ m =
      (Odd m ∧ ∃ h : Function.Injective (syracuseTuple σ.size m),
        PatternPerm.ofTuple σ.size_pos (syracuseTuple σ.size m) h = σ) := by rfl

/-- Set of odd positive integers whose Syracuse orbit tuple has permutation pattern `σ`. -/
def syracusePatternSet (σ : PatternPerm) : Set ℕ :=
  {m : ℕ | HasSyracusePattern σ m}

/-- Membership characterization for `syracusePatternSet`. -/
@[simp]
theorem mem_syracusePatternSet (σ : PatternPerm) (m : ℕ) :
    m ∈ syracusePatternSet σ ↔ HasSyracusePattern σ m := by rfl

/-- Every `syracusePatternSet σ` is a subset of `omegaSet`. -/
theorem syracusePatternSet_subset_omegaSet (σ : PatternPerm) :
    syracusePatternSet σ ⊆ omegaSet :=
  fun _ hm ↦ mem_omegaSet.mpr hm.1

/-- `0` never belongs to `syracusePatternSet σ`. -/
theorem zero_not_mem_syracusePatternSet (σ : PatternPerm) :
    0 ∉ syracusePatternSet σ := fun h0 ↦
  absurd (mem_omegaSet.mp (syracusePatternSet_subset_omegaSet σ h0)) (by decide)

/-- Order-isomorphism characterization of `HasSyracusePattern`. -/
theorem hasSyracusePattern_iff_isOrderIsomorphic (σ : PatternPerm) (m : ℕ) :
    HasSyracusePattern σ m ↔
      Odd m ∧ Function.Injective (syracuseTuple σ.size m) ∧
        IsOrderIsomorphic (syracuseTuple σ.size m) σ.perm := by
  constructor
  · rintro ⟨hm, hinj, h⟩
    rw [← h]
    exact ⟨hm, hinj, (PatternPerm.isOrderIsomorphic_ofTuple _ _ hinj).symm⟩
  · rintro ⟨hm, hinj, hiso⟩
    refine ⟨hm, hinj, ?_⟩
    exact (PatternPerm.ofTuple_eq_of_isOrderIsomorphic σ.size_pos hinj rfl hiso.symm).symm

/-- Distinct Syracuse pattern sets of permutations of the same size are disjoint. -/
theorem disjoint_syracusePatternSet_of_ne {σ τ : PatternPerm} (hsz : σ.size = τ.size)
    (hne : σ ≠ τ) : Disjoint (syracusePatternSet σ) (syracusePatternSet τ) := by
  rw [Set.disjoint_left]
  rintro m hmσ hmτ
  rw [mem_syracusePatternSet, hasSyracusePattern_iff_isOrderIsomorphic] at hmσ hmτ
  rcases hmσ with ⟨_, _, hiso₁⟩
  rcases hmτ with ⟨_, _, hiso₂⟩
  apply hne
  refine PatternPerm.eq_of_size_eq hsz fun i ↦ ?_
  let q : Equiv.Perm (Fin σ.size) :=
    (Fin.castOrderIso hsz).toEquiv.trans (τ.perm.trans (Fin.castOrderIso hsz.symm).toEquiv)
  have hperm_eq : σ.perm = q := by
    refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun a b ↦ ?_
    calc
      σ.perm a < σ.perm b ↔ syracuseTuple σ.size m a < syracuseTuple σ.size m b := (hiso₁ a b).symm
      _ ↔ syracuseTuple τ.size m (a.cast hsz) < syracuseTuple τ.size m (b.cast hsz) := by
        simp [syracuseTuple]
      _ ↔ τ.perm (a.cast hsz) < τ.perm (b.cast hsz) := hiso₂ _ _
      _ ↔ q a < q b := by rfl
  have hq : σ.perm i = q i := congrArg (· i) hperm_eq
  simpa [q] using congrArg Fin.val hq

private lemma hasSyracusePattern_of_comp {σ : PatternPerm} {m : ℕ} (hm : Odd m)
    {g : Fin σ.size → ℕ} (hg : StrictMono g)
    (hcomp : ∀ u : Fin σ.size, syracuseTuple σ.size m u = g (σ.perm u)) :
    HasSyracusePattern σ m := by
  rw [hasSyracusePattern_iff_isOrderIsomorphic]
  have hinj : Function.Injective (syracuseTuple σ.size m) := fun i j hij ↦ by
    rw [hcomp i, hcomp j] at hij
    exact σ.perm.injective (hg.injective hij)
  refine ⟨hm, hinj, fun i j ↦ ?_⟩
  rw [hcomp i, hcomp j]
  exact hg.lt_iff_lt

private lemma hasSyracusePattern_two_iff {σ : PatternPerm} (hsz : σ.size = 2)
    (a b : Fin 2)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0) (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (m : ℕ) :
    HasSyracusePattern σ m ↔
      Odd m ∧ syracuseTuple σ.size m (a.cast hsz.symm) <
        syracuseTuple σ.size m (b.cast hsz.symm) := by
  constructor
  · intro h
    rw [hasSyracusePattern_iff_isOrderIsomorphic] at h
    rcases h with ⟨hm, _, hiso⟩
    refine ⟨hm, (hiso _ _).mpr ?_⟩
    rw [Fin.lt_def, ha, hb]
    omega
  · rintro ⟨hm, h1⟩
    let a' : Fin σ.size := a.cast hsz.symm
    let b' : Fin σ.size := b.cast hsz.symm
    have h1' : syracuseTuple σ.size m a' < syracuseTuple σ.size m b' := h1
    let g : Fin σ.size → ℕ := fun r ↦
      if r.val = 0 then syracuseTuple σ.size m a' else syracuseTuple σ.size m b'
    have hg_strict : StrictMono g := by
      intro x y hxy
      have hx : x.val < 2 := hsz ▸ x.isLt
      have hy : y.val < 2 := hsz ▸ y.isLt
      dsimp only [g]
      split_ifs <;> omega
    refine hasSyracusePattern_of_comp hm hg_strict fun u ↦ ?_
    have hu : (σ.perm u).val < 2 := hsz ▸ (σ.perm u).isLt
    have ha' : (σ.perm a').val = 0 := ha
    have hb' : (σ.perm b').val = 1 := hb
    rcases (by omega : (σ.perm u).val = 0 ∨ (σ.perm u).val = 1) with h0 | h1v
    · have heq : u = a' := σ.perm.injective (Fin.ext (by rw [h0, ha']))
      rw [heq]; dsimp only [g]; rw [ha']; simp
    · have heq : u = b' := σ.perm.injective (Fin.ext (by rw [h1v, hb']))
      rw [heq]; dsimp only [g]; rw [hb']; simp

private lemma hasSyracusePattern_three_iff {σ : PatternPerm} (hsz : σ.size = 3)
    (a b c : Fin 3)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0)
    (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2) (m : ℕ) :
    HasSyracusePattern σ m ↔
      Odd m ∧
        syracuseTuple σ.size m (a.cast hsz.symm) < syracuseTuple σ.size m (b.cast hsz.symm) ∧
        syracuseTuple σ.size m (b.cast hsz.symm) < syracuseTuple σ.size m (c.cast hsz.symm) := by
  constructor
  · intro h
    rw [hasSyracusePattern_iff_isOrderIsomorphic] at h
    rcases h with ⟨hm, _, hiso⟩
    refine ⟨hm, (hiso _ _).mpr ?_, (hiso _ _).mpr ?_⟩
    · rw [Fin.lt_def, ha, hb]; omega
    · rw [Fin.lt_def, hb, hc]; omega
  · rintro ⟨hm, h1, h2⟩
    let a' : Fin σ.size := a.cast hsz.symm
    let b' : Fin σ.size := b.cast hsz.symm
    let c' : Fin σ.size := c.cast hsz.symm
    have h1' : syracuseTuple σ.size m a' < syracuseTuple σ.size m b' := h1
    have h2' : syracuseTuple σ.size m b' < syracuseTuple σ.size m c' := h2
    let g : Fin σ.size → ℕ := fun r ↦
      if r.val = 0 then syracuseTuple σ.size m a'
      else if r.val = 1 then syracuseTuple σ.size m b'
      else syracuseTuple σ.size m c'
    have hg_strict : StrictMono g := by
      intro x y hxy
      have hx : x.val < 3 := hsz ▸ x.isLt
      have hy : y.val < 3 := hsz ▸ y.isLt
      dsimp only [g]
      split_ifs <;> omega
    refine hasSyracusePattern_of_comp hm hg_strict fun u ↦ ?_
    have hu : (σ.perm u).val < 3 := hsz ▸ (σ.perm u).isLt
    have ha' : (σ.perm a').val = 0 := ha
    have hb' : (σ.perm b').val = 1 := hb
    have hc' : (σ.perm c').val = 2 := hc
    rcases (by omega : (σ.perm u).val = 0 ∨ (σ.perm u).val = 1 ∨ (σ.perm u).val = 2) with
      h0 | h1v | h2v
    · have heq : u = a' := σ.perm.injective (Fin.ext (by rw [h0, ha']))
      rw [heq]; dsimp only [g]; rw [ha']; simp
    · have heq : u = b' := σ.perm.injective (Fin.ext (by rw [h1v, hb']))
      rw [heq]; dsimp only [g]; rw [hb']; simp
    · have heq : u = c' := σ.perm.injective (Fin.ext (by rw [h2v, hc']))
      rw [heq]; dsimp only [g]; rw [hc']; simp

private lemma hasSyracusePattern_four_iff {σ : PatternPerm} (hsz : σ.size = 4)
    (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0)
    (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2)
    (hd : (σ.perm (d.cast hsz.symm)).val = 3) (m : ℕ) :
    HasSyracusePattern σ m ↔
      Odd m ∧
        syracuseTuple σ.size m (a.cast hsz.symm) < syracuseTuple σ.size m (b.cast hsz.symm) ∧
        syracuseTuple σ.size m (b.cast hsz.symm) < syracuseTuple σ.size m (c.cast hsz.symm) ∧
        syracuseTuple σ.size m (c.cast hsz.symm) < syracuseTuple σ.size m (d.cast hsz.symm) := by
  constructor
  · intro h
    rw [hasSyracusePattern_iff_isOrderIsomorphic] at h
    rcases h with ⟨hm, _, hiso⟩
    refine ⟨hm, (hiso _ _).mpr ?_, (hiso _ _).mpr ?_, (hiso _ _).mpr ?_⟩
    · rw [Fin.lt_def, ha, hb]; omega
    · rw [Fin.lt_def, hb, hc]; omega
    · rw [Fin.lt_def, hc, hd]; omega
  · rintro ⟨hm, h1, h2, h3⟩
    let a' : Fin σ.size := a.cast hsz.symm
    let b' : Fin σ.size := b.cast hsz.symm
    let c' : Fin σ.size := c.cast hsz.symm
    let d' : Fin σ.size := d.cast hsz.symm
    have h1' : syracuseTuple σ.size m a' < syracuseTuple σ.size m b' := h1
    have h2' : syracuseTuple σ.size m b' < syracuseTuple σ.size m c' := h2
    have h3' : syracuseTuple σ.size m c' < syracuseTuple σ.size m d' := h3
    let g : Fin σ.size → ℕ := fun r ↦
      if r.val = 0 then syracuseTuple σ.size m a'
      else if r.val = 1 then syracuseTuple σ.size m b'
      else if r.val = 2 then syracuseTuple σ.size m c'
      else syracuseTuple σ.size m d'
    have hg_strict : StrictMono g := by
      intro x y hxy
      have hx : x.val < 4 := hsz ▸ x.isLt
      have hy : y.val < 4 := hsz ▸ y.isLt
      dsimp only [g]
      split_ifs <;> omega
    refine hasSyracusePattern_of_comp hm hg_strict fun u ↦ ?_
    have hu : (σ.perm u).val < 4 := hsz ▸ (σ.perm u).isLt
    have ha' : (σ.perm a').val = 0 := ha
    have hb' : (σ.perm b').val = 1 := hb
    have hc' : (σ.perm c').val = 2 := hc
    have hd' : (σ.perm d').val = 3 := hd
    rcases (by omega : (σ.perm u).val = 0 ∨ (σ.perm u).val = 1 ∨
        (σ.perm u).val = 2 ∨ (σ.perm u).val = 3) with h0 | h1v | h2v | h3v
    · have heq : u = a' := σ.perm.injective (Fin.ext (by rw [h0, ha']))
      rw [heq]; dsimp only [g]; rw [ha']; simp
    · have heq : u = b' := σ.perm.injective (Fin.ext (by rw [h1v, hb']))
      rw [heq]; dsimp only [g]; rw [hb']; simp
    · have heq : u = c' := σ.perm.injective (Fin.ext (by rw [h2v, hc']))
      rw [heq]; dsimp only [g]; rw [hc']; simp
    · have heq : u = d' := σ.perm.injective (Fin.ext (by rw [h3v, hd']))
      rw [heq]; dsimp only [g]; rw [hd']; simp

@[simp] theorem hasSyracusePattern_perm12_iff (m : ℕ) :
    HasSyracusePattern PatternPerm.perm12 m ↔ Odd m ∧ m < Nat.collatzSyracuseStep m := by
  simpa using hasSyracusePattern_two_iff rfl 0 1 rfl rfl m

@[simp] theorem hasSyracusePattern_perm21_iff (m : ℕ) :
    HasSyracusePattern PatternPerm.perm21 m ↔ Odd m ∧ Nat.collatzSyracuseStep m < m := by
  simpa using hasSyracusePattern_two_iff rfl 1 0 rfl rfl m

@[simp] theorem hasSyracusePattern_perm123_iff (m : ℕ) :
    HasSyracusePattern PatternPerm.perm123 m ↔
      Odd m ∧ m < Nat.collatzSyracuseStep m ∧
        Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[2] m := by
  simpa using hasSyracusePattern_three_iff rfl 0 1 2 rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm132_iff (m : ℕ) :
    HasSyracusePattern PatternPerm.perm132 m ↔
      Odd m ∧ m < Nat.collatzSyracuseStep^[2] m ∧
        Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep m := by
  simpa using hasSyracusePattern_three_iff PatternPerm.size_perm132 0 2 1 rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm213_iff (m : ℕ) :
    HasSyracusePattern PatternPerm.perm213 m ↔
      Odd m ∧ Nat.collatzSyracuseStep m < m ∧ m < Nat.collatzSyracuseStep^[2] m := by
  simpa using hasSyracusePattern_three_iff PatternPerm.size_perm213 1 0 2 rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm231_iff (m : ℕ) :
    HasSyracusePattern PatternPerm.perm231 m ↔
      Odd m ∧ Nat.collatzSyracuseStep^[2] m < m ∧ m < Nat.collatzSyracuseStep m := by
  simpa using hasSyracusePattern_three_iff PatternPerm.size_perm231 2 0 1 rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm312_iff (m : ℕ) :
    HasSyracusePattern PatternPerm.perm312 m ↔
      Odd m ∧ Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[2] m ∧
        Nat.collatzSyracuseStep^[2] m < m := by
  simpa using hasSyracusePattern_three_iff PatternPerm.size_perm312 1 2 0 rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm321_iff (m : ℕ) :
    HasSyracusePattern PatternPerm.perm321 m ↔
      Odd m ∧ Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep m ∧
        Nat.collatzSyracuseStep m < m := by
  simpa using hasSyracusePattern_three_iff rfl 2 1 0 (by decide) (by decide) (by decide) m

@[simp] theorem hasSyracusePattern_perm1234_iff (m : ℕ) :
    HasSyracusePattern perm1234 m ↔
      Odd m ∧ m < Nat.collatzSyracuseStep m ∧
        Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[2] m ∧
        Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep^[3] m := by
  simpa using hasSyracusePattern_four_iff size_perm1234 0 1 2 3 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm1243_iff (m : ℕ) :
    HasSyracusePattern perm1243 m ↔
      Odd m ∧ m < Nat.collatzSyracuseStep m ∧
        Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[3] m ∧
        Nat.collatzSyracuseStep^[3] m < Nat.collatzSyracuseStep^[2] m := by
  simpa using hasSyracusePattern_four_iff size_perm1243 0 1 3 2 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm1342_iff (m : ℕ) :
    HasSyracusePattern perm1342 m ↔
      Odd m ∧ m < Nat.collatzSyracuseStep^[3] m ∧
        Nat.collatzSyracuseStep^[3] m < Nat.collatzSyracuseStep m ∧
        Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[2] m := by
  simpa using hasSyracusePattern_four_iff size_perm1342 0 3 1 2 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm2341_iff (m : ℕ) :
    HasSyracusePattern perm2341 m ↔
      Odd m ∧ Nat.collatzSyracuseStep^[3] m < m ∧
        m < Nat.collatzSyracuseStep m ∧
        Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[2] m := by
  simpa using hasSyracusePattern_four_iff size_perm2341 3 0 1 2 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm1324_iff (m : ℕ) :
    HasSyracusePattern perm1324 m ↔
      Odd m ∧ m < Nat.collatzSyracuseStep^[2] m ∧
        Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep m ∧
        Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[3] m := by
  simpa using hasSyracusePattern_four_iff size_perm1324 0 2 1 3 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm2431_iff (m : ℕ) :
    HasSyracusePattern perm2431 m ↔
      Odd m ∧ Nat.collatzSyracuseStep^[3] m < m ∧
        m < Nat.collatzSyracuseStep^[2] m ∧
        Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep m := by
  simpa using hasSyracusePattern_four_iff size_perm2431 3 0 2 1 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm1423_iff (m : ℕ) :
    HasSyracusePattern perm1423 m ↔
      Odd m ∧ m < Nat.collatzSyracuseStep^[2] m ∧
        Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep^[3] m ∧
        Nat.collatzSyracuseStep^[3] m < Nat.collatzSyracuseStep m := by
  simpa using hasSyracusePattern_four_iff size_perm1423 0 2 3 1 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm1432_iff (m : ℕ) :
    HasSyracusePattern perm1432 m ↔
      Odd m ∧ m < Nat.collatzSyracuseStep^[3] m ∧
        Nat.collatzSyracuseStep^[3] m < Nat.collatzSyracuseStep^[2] m ∧
        Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep m := by
  simpa using hasSyracusePattern_four_iff size_perm1432 0 3 2 1 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm2134_iff (m : ℕ) :
    HasSyracusePattern perm2134 m ↔
      Odd m ∧ Nat.collatzSyracuseStep m < m ∧
        m < Nat.collatzSyracuseStep^[2] m ∧
        Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep^[3] m := by
  simpa using hasSyracusePattern_four_iff size_perm2134 1 0 2 3 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm3142_iff (m : ℕ) :
    HasSyracusePattern perm3142 m ↔
      Odd m ∧ Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[3] m ∧
        Nat.collatzSyracuseStep^[3] m < m ∧
        m < Nat.collatzSyracuseStep^[2] m := by
  simpa using hasSyracusePattern_four_iff size_perm3142 1 3 0 2 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm3241_iff (m : ℕ) :
    HasSyracusePattern perm3241 m ↔
      Odd m ∧ Nat.collatzSyracuseStep^[3] m < Nat.collatzSyracuseStep m ∧
        Nat.collatzSyracuseStep m < m ∧
        m < Nat.collatzSyracuseStep^[2] m := by
  simpa using hasSyracusePattern_four_iff size_perm3241 3 1 0 2 rfl rfl rfl rfl m

@[simp] theorem hasSyracusePattern_perm2143_iff (m : ℕ) :
    HasSyracusePattern perm2143 m ↔
      Odd m ∧ Nat.collatzSyracuseStep m < m ∧
        m < Nat.collatzSyracuseStep^[3] m ∧
        Nat.collatzSyracuseStep^[3] m < Nat.collatzSyracuseStep^[2] m := by
  simpa using hasSyracusePattern_four_iff size_perm2143 1 0 3 2 rfl rfl rfl rfl m

/-- Pattern-extension heredity: if $(m, \dots, S^n(m))$ has permutation pattern `σ.appendTop`,
then $(m, \dots, S^{n-1}(m))$ has permutation pattern `σ`. -/
theorem hasSyracusePattern_of_appendTop {σ : PatternPerm} {m : ℕ}
    (h : HasSyracusePattern σ.appendTop m) : HasSyracusePattern σ m := by
  rw [hasSyracusePattern_iff_isOrderIsomorphic] at h ⊢
  rcases h with ⟨hm, hinj, hiso⟩
  refine ⟨hm, ?_, ?_⟩
  · intro i j hij
    exact Fin.castSucc_inj.mp (hinj (by simpa [syracuseTuple] using hij))
  · intro i j
    have h' := hiso (Fin.castSucc i) (Fin.castSucc j)
    change Nat.collatzSyracuseStep^[i.1] m < Nat.collatzSyracuseStep^[j.1] m ↔
      σ.appendTop.perm (Fin.castSucc i) < σ.appendTop.perm (Fin.castSucc j) at h'
    rw [PatternPerm.perm_appendTop_castSucc, PatternPerm.perm_appendTop_castSucc] at h'
    exact h'.trans Fin.castSucc_lt_castSucc_iff

/-- Non-occurrence propagation: if no $m$ has Syracuse pattern `σ`, then no $m$ has Syracuse
pattern `σ.appendTop`. -/
theorem not_exists_hasSyracusePattern_appendTop {σ : PatternPerm}
    (h : ∀ m : ℕ, ¬ HasSyracusePattern σ m) : ∀ m : ℕ, ¬ HasSyracusePattern σ.appendTop m :=
  fun m hm ↦ h m (hasSyracusePattern_of_appendTop hm)

end Papers.arxiv_2308_00644
