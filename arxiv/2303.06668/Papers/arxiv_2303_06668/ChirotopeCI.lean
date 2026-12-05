module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.OrientedMatroidCI
public import Papers.arxiv_2303_06668.ChirotopeCircuits

/-!
# Oriented CI-Structures from Chirotopes

This module formalizes the Section 3 Proposition of Chen (`arXiv:2303.06668`, lines 324–333),
expressing `orientedCI (chirotopeOrientedMatroid χ)` from `χ : OrientedMatroid.Chirotope E r`:
1. Tuple extension helpers `appendBasisExt` and `appendBasisExtTwo` combining a basis tuple
   `b : Fin s → E` of `K` with an extension tuple avoiding `insert i (insert j K)`.
2. The raw verbatim formula `chirotopeRawCI χ` (lines 327–329) and verification that it agrees
   with `orientedCI (chirotopeOrientedMatroid χ)` whenever `(ij|K) ∉ [[chirotopeMatroid χ]]`
   (for every basis `b` of `K` and every valid extension `a`) or `rk(ijK) ≤ rk(K) + 1`.
3. The pure-chirotope repaired formula `chirotopeCI χ` adding the rank-2 extension guard
   (`¬ ∃ c, χ (i, j, b, c) ≠ 0`) and the unconditional identity
   `chirotopeCI_eq_orientedCI : chirotopeCI χ = orientedCI (chirotopeOrientedMatroid χ)`.
4. The discrepancy witness `erratum_chirotope_raw_formula_triangle` on
   `OrientedMatroid.triangleChirotope` (`U_{2,3}` at `(0, 1 | ∅)`) and non-vacuity witness
   `triangleChirotope_orientedCI_eval_zero_one_two` at `(0, 1 | {2})`.

## Source correspondence

- `matroidci.tex` lines 324–333: `chirotopeRawCI`, `chirotope_dep_exists_ext`,
  `chirotope_dep_eval_eq_of_ext`, `chirotopeRawCI_eval_eq_orientedCI_of_rk_le`,
  `chirotopeCI`, `chirotopeCI_eq_orientedCI`.

## Formalization notes

The verbatim formula in lines 327–329 can return a nonzero sign when `(ij|K) ∈ [[M]]` with
`rk(ijK) = rk(K) + 2` (witnessed by `erratum_chirotope_raw_formula_triangle` on `U_{2,3}`); the
guard `¬ ∃ c, χ (i, j, b, c) ≠ 0` in `chirotopeCI` repairs the identity unconditionally. See
`README.md#formalization-notes`.
-/

public section

open Set Matroid OrientedMatroid

namespace Papers.arxiv_2303_06668

/-! ### 1. Basis Extension Tuple Helpers -/

section TupleExtensions

private def concatTuple {E : Type*} {s n m : ℕ} (hm : s + n = m) (b : Fin s → E)
    (a : Fin n → E) (k : Fin m) : E :=
  if h : k.val < s then b ⟨k.val, h⟩ else a ⟨k.val - s, by have := k.isLt; omega⟩

private lemma range_concatTuple {E : Type*} {s n m : ℕ} (hm : s + n = m) (b : Fin s → E)
    (a : Fin n → E) : Set.range (concatTuple hm b a) = Set.range b ∪ Set.range a := by
  ext x; simp only [concatTuple, mem_range, mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    split_ifs with h
    · exact Or.inl ⟨⟨k.val, h⟩, rfl⟩
    · exact Or.inr ⟨⟨k.val - s, by have := k.isLt; omega⟩, rfl⟩
  · rintro (⟨p, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨⟨p.val, by have := p.isLt; omega⟩, by simp [p.isLt]⟩
    · exact ⟨⟨s + q.val, by have := q.isLt; omega⟩, by simp⟩

private lemma injective_concatTuple {E : Type*} {s n m : ℕ} (hm : s + n = m) {b : Fin s → E}
    {a : Fin n → E} (hb : Function.Injective b) (ha : Function.Injective a)
    (hdisj : Disjoint (Set.range b) (Set.range a)) :
    Function.Injective (concatTuple hm b a) := by
  intro k₁ k₂ hk; simp only [concatTuple] at hk
  split_ifs at hk with h1 h2 h2
  · have hEq : (⟨k₁.val, h1⟩ : Fin s) = ⟨k₂.val, h2⟩ := hb hk
    exact Fin.ext (@congrArg (Fin s) ℕ _ _ Fin.val hEq)
  · exact (disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hk.symm⟩).elim
  · exact (disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hk⟩).elim
  · have hEq := congrArg Fin.val (ha hk); dsimp at hEq; exact Fin.ext (by omega)

/-- Concatenates a basis tuple `b : Fin s → E` of `K` with an `(r - s - 1)`-element extension
`a : Fin (r - s - 1) → E` into an `(r - 1)`-tuple (meaningful when `s + 1 ≤ r`). -/
def appendBasisExt {E : Type*} {s r : ℕ} (hs : s + 1 ≤ r) (b : Fin s → E)
    (a : Fin (r - s - 1) → E) : Fin (r - 1) → E :=
  concatTuple (by omega) b a

theorem appendBasisExt_def {E : Type*} {s r : ℕ} (hs : s + 1 ≤ r) (b : Fin s → E)
    (a : Fin (r - s - 1) → E) (k : Fin (r - 1)) :
    appendBasisExt hs b a k =
      if h : k.val < s then b ⟨k.val, h⟩ else a ⟨k.val - s, by have := k.isLt; omega⟩ := by rfl

theorem range_appendBasisExt {E : Type*} {s r : ℕ} (hs : s + 1 ≤ r) (b : Fin s → E)
    (a : Fin (r - s - 1) → E) : Set.range (appendBasisExt hs b a) = Set.range b ∪ Set.range a :=
  range_concatTuple _ b a

theorem injective_appendBasisExt {E : Type*} {s r : ℕ} (hs : s + 1 ≤ r) {b : Fin s → E}
    {a : Fin (r - s - 1) → E} (hb : Function.Injective b) (ha : Function.Injective a)
    (hdisj : Disjoint (Set.range b) (Set.range a)) :
    Function.Injective (appendBasisExt hs b a) :=
  injective_concatTuple _ hb ha hdisj

/-- Concatenates a basis tuple `b : Fin s → E` of `K` with an `(r - s - 2)`-element extension
`c : Fin (r - s - 2) → E` into an `(r - 2)`-tuple (meaningful when `s + 2 ≤ r`). -/
def appendBasisExtTwo {E : Type*} {s r : ℕ} (hs : s + 2 ≤ r) (b : Fin s → E)
    (c : Fin (r - s - 2) → E) : Fin (r - 2) → E :=
  concatTuple (by omega) b c

theorem appendBasisExtTwo_def {E : Type*} {s r : ℕ} (hs : s + 2 ≤ r) (b : Fin s → E)
    (c : Fin (r - s - 2) → E) (k : Fin (r - 2)) :
    appendBasisExtTwo hs b c k =
      if h : k.val < s then b ⟨k.val, h⟩ else c ⟨k.val - s, by have := k.isLt; omega⟩ := by rfl

theorem range_appendBasisExtTwo {E : Type*} {s r : ℕ} (hs : s + 2 ≤ r) (b : Fin s → E)
    (c : Fin (r - s - 2) → E) :
    Set.range (appendBasisExtTwo hs b c) = Set.range b ∪ Set.range c :=
  range_concatTuple _ b c

theorem injective_appendBasisExtTwo {E : Type*} {s r : ℕ} (hs : s + 2 ≤ r) {b : Fin s → E}
    {c : Fin (r - s - 2) → E} (hb : Function.Injective b) (hc : Function.Injective c)
    (hdisj : Disjoint (Set.range b) (Set.range c)) :
    Function.Injective (appendBasisExtTwo hs b c) :=
  injective_concatTuple _ hb hc hdisj

private lemma range_prependOne {E : Type*} {r : ℕ} (hr : 1 ≤ r) (a : E) (u : Fin (r - 1) → E) :
    Set.range (prependOne a u) = insert a (Set.range u) := by
  ext x; simp only [mem_range, mem_insert_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim
    (fun hxa ↦ ⟨⟨0, hr⟩, by simp [prependOne_def, hxa]⟩)
    fun ⟨j, hj⟩ ↦ ⟨⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩, by simp [prependOne_def, hj]⟩⟩
  by_cases hk0 : k.val = 0
  · exact Or.inl (by simpa [prependOne_def, hk0] using hk.symm)
  · exact Or.inr ⟨⟨k.val - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hk0) k.isLt⟩,
      by simpa [prependOne_def, hk0] using hk⟩

private lemma injective_prependOne {E : Type*} {r : ℕ} {a : E} {u : Fin (r - 1) → E}
    (hu : Function.Injective u) (ha : a ∉ Set.range u) :
    Function.Injective (prependOne a u) := by
  intro i j hij; by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · simp only [prependOne_def, hi, hj, ↓reduceDIte] at hij; exact (ha ⟨_, hij.symm⟩).elim
  · simp only [prependOne_def, hi, hj, ↓reduceDIte] at hij; exact (ha ⟨_, hij⟩).elim
  · simp only [prependOne_def, hi, hj, ↓reduceDIte] at hij
    have hEq := congrArg Fin.val (hu hij); dsimp at hEq
    have _ := i.isLt; have _ := j.isLt; exact Fin.ext (by omega)

private lemma range_prependTwo {E : Type*} {r : ℕ} (hr : 2 ≤ r) (a b : E)
    (γ : Fin (r - 2) → E) : Set.range (prependTwo a b γ) = insert a (insert b (Set.range γ)) := by
  ext x; simp only [mem_range, mem_insert_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h0 : k.val = 0
    · exact Or.inl (by simpa [prependTwo_def, h0] using hk.symm)
    · by_cases h1 : k.val = 1
      · exact Or.inr (Or.inl (by simpa [prependTwo_def, h0, h1] using hk.symm))
      · exact Or.inr (Or.inr ⟨⟨k.val - 2, by have := k.isLt; omega⟩,
          by simpa [prependTwo_def, h0, h1] using hk⟩)
  · rcases h with rfl | rfl | ⟨j, rfl⟩
    · exact ⟨⟨0, by omega⟩, prependTwo_zero hr x b γ⟩
    · exact ⟨⟨1, by omega⟩, prependTwo_one hr a x γ⟩
    · exact ⟨⟨j.val + 2, by have := j.isLt; omega⟩, prependTwo_add_two hr a b γ j⟩

private lemma injective_prependTwo {E : Type*} {r : ℕ} {a b : E} {γ : Fin (r - 2) → E}
    (hab : a ≠ b) (hγ : Function.Injective γ) (ha : a ∉ Set.range γ) (hb : b ∉ Set.range γ) :
    Function.Injective (prependTwo a b γ) := by
  intro i j hij; simp only [prependTwo_def] at hij
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · exact Fin.ext (hi0.trans hj0.symm)
  · simp only [hi0, hj0, ↓reduceDIte] at hij
    split_ifs at hij; exacts [(hab hij).elim, (ha ⟨_, hij.symm⟩).elim]
  · simp only [hi0, hj0, ↓reduceDIte] at hij
    split_ifs at hij; exacts [(hab hij.symm).elim, (ha ⟨_, hij⟩).elim]
  · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
    · exact Fin.ext (hi1.trans hj1.symm)
    · simp only [hj0, hi1, hj1, ↓reduceDIte] at hij; exact (hb ⟨_, hij.symm⟩).elim
    · simp only [hi0, hi1, hj1, ↓reduceDIte] at hij; exact (hb ⟨_, hij⟩).elim
    · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hij
      have hEq := congrArg Fin.val (hγ hij); dsimp at hEq
      have _ := i.isLt; have _ := j.isLt; exact Fin.ext (by omega)

private lemma chirotope_injective_of_ne_zero {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ : Chirotope E r) {b : Fin r → E} (hb : χ b ≠ 0) : Function.Injective b :=
  by_contra fun h ↦ hb (χ.toFun_eq_zero_of_not_injective h)

private lemma chirotope_prependOne_ne_zero_iff {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ : Chirotope E r) (hr : 1 ≤ r) {a : E} {u : Fin (r - 1) → E} :
    χ (prependOne a u) ≠ 0 ↔ Function.Injective u ∧ a ∉ Set.range u ∧
      (chirotopeMatroid χ).IsBase (insert a (Set.range u)) := by
  refine ⟨fun hne ↦ ?_, fun ⟨hu, ha, hB⟩ ↦ ?_⟩
  · have hinj := chirotope_injective_of_ne_zero χ hne
    have hu : Function.Injective u := fun i j hij ↦ by
      have hEq : prependOne a u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ =
          prependOne a u ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
        simpa [prependOne_def] using hij
      have h1 := congrArg Fin.val (hinj hEq); dsimp at h1
      have _ := i.isLt; have _ := j.isLt; exact Fin.ext (by omega)
    have ha : a ∉ Set.range u := by
      rintro ⟨i, rfl⟩
      have hEq : prependOne (u i) u ⟨0, hr⟩ =
          prependOne (u i) u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by simp [prependOne_def]
      have h1 := congrArg Fin.val (hinj hEq); dsimp at h1; omega
    exact ⟨hu, ha, range_prependOne hr a u ▸ (chirotopeMatroid_isBase_iff χ).mpr ⟨_, rfl, hne⟩⟩
  · rwa [← chirotopeMatroid_isBase_iff_of_injective χ (injective_prependOne hu ha),
      range_prependOne hr]

private lemma chirotope_prependTwo_ne_zero_iff {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ : Chirotope E r) (hr : 2 ≤ r) {a b : E} {γ : Fin (r - 2) → E} :
    χ (prependTwo a b γ) ≠ 0 ↔ a ≠ b ∧ Function.Injective γ ∧ a ∉ Set.range γ ∧
      b ∉ Set.range γ ∧
      (chirotopeMatroid χ).IsBase (insert a (insert b (Set.range γ))) := by
  refine ⟨fun hne ↦ ?_, fun ⟨hab, hγ, ha, hb, hB⟩ ↦ ?_⟩
  · have hinj := chirotope_injective_of_ne_zero χ hne
    have hab : a ≠ b := fun h ↦ by
      have hEq : prependTwo a b γ ⟨0, by omega⟩ = prependTwo a b γ ⟨1, by omega⟩ := by
        rw [prependTwo_zero hr, prependTwo_one hr, h]
      have h1 := congrArg Fin.val (hinj hEq); dsimp at h1; omega
    have hγ : Function.Injective γ := fun i j hij ↦ by
      have hEq : prependTwo a b γ ⟨i.val + 2, by have := i.isLt; omega⟩ =
          prependTwo a b γ ⟨j.val + 2, by have := j.isLt; omega⟩ := by
        simpa [prependTwo_add_two hr] using hij
      have h1 := congrArg Fin.val (hinj hEq); dsimp at h1
      have _ := i.isLt; have _ := j.isLt; exact Fin.ext (by omega)
    have ha : a ∉ Set.range γ := by
      rintro ⟨i, rfl⟩
      have h1 := congrArg Fin.val (hinj (by rw [prependTwo_zero hr, prependTwo_add_two hr] :
        prependTwo (γ i) b γ ⟨0, by omega⟩ = prependTwo (γ i) b γ ⟨i.val + 2, by
          have := i.isLt; omega⟩))
      dsimp at h1; omega
    have hb : b ∉ Set.range γ := by
      rintro ⟨i, rfl⟩
      have h1 := congrArg Fin.val (hinj (by rw [prependTwo_one hr, prependTwo_add_two hr] :
        prependTwo a (γ i) γ ⟨1, by omega⟩ = prependTwo a (γ i) γ ⟨i.val + 2, by
          have := i.isLt; omega⟩))
      dsimp at h1; omega
    exact ⟨hab, hγ, ha, hb,
      range_prependTwo hr a b γ ▸ (chirotopeMatroid_isBase_iff χ).mpr ⟨_, rfl, hne⟩⟩
  · rwa [← chirotopeMatroid_isBase_iff_of_injective χ (injective_prependTwo hab hγ ha hb),
      range_prependTwo hr]

private noncomputable def tupleOfCardEquiv {E : Type*} [Fintype E] {k : ℕ} (S : Set E)
    (hS : S.ncard = k) : (toFinite S).toFinset ≃ Fin k :=
  Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card S (toFinite S), hS])

private noncomputable def tupleOfCard {E : Type*} [Fintype E] {k : ℕ} (S : Set E)
    (hS : S.ncard = k) : Fin k → E :=
  fun i ↦ ((tupleOfCardEquiv S hS).symm i).val

private lemma injective_tupleOfCard {E : Type*} [Fintype E] {k : ℕ} {S : Set E}
    (hS : S.ncard = k) : Function.Injective (tupleOfCard S hS) :=
  Subtype.val_injective.comp (Equiv.injective _)

private lemma range_tupleOfCard {E : Type*} [Fintype E] {k : ℕ} {S : Set E}
    (hS : S.ncard = k) : Set.range (tupleOfCard S hS) = S := by
  ext x; simp only [tupleOfCard, mem_range]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hj]; exact (toFinite S).mem_toFinset.mp ((tupleOfCardEquiv S hS).symm j).2
  · exact ⟨tupleOfCardEquiv S hS ⟨x, (toFinite S).mem_toFinset.mpr hx⟩, by simp [tupleOfCardEquiv]⟩

private lemma injective_of_isBasis_range {E : Type*} {M : Matroid E}
    {K : Set E} {b : Fin (M.rk K) → E} (hb : M.IsBasis (Set.range b) K) :
    Function.Injective b := by
  have hcard : Nat.card (Fin (M.rk K)) = Nat.card (Set.range b) := calc
    Nat.card (Fin (M.rk K)) = M.rk K := Nat.card_fin _
    _ = (Set.range b).ncard := hb.rk_eq_ncard
    _ = Nat.card (Set.range b) := Set.ncard_def _
  have hbij : Function.Bijective (Set.rangeFactorization b) :=
    (Nat.bijective_iff_surjective_and_card _).mpr ⟨Set.rangeFactorization_surjective, hcard⟩
  exact fun x y hxy ↦ hbij.1 (Subtype.ext hxy)

private noncomputable def basisTuple {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ : Chirotope E r) (K : Set E) : Fin ((chirotopeMatroid χ).rk K) → E :=
  tupleOfCard ((chirotopeMatroid χ).exists_isBasis K (chirotopeMatroid_E χ ▸ subset_univ _)).choose
    ((chirotopeMatroid χ).exists_isBasis K
      (chirotopeMatroid_E χ ▸ subset_univ _)).choose_spec.rk_eq_ncard.symm

private lemma basisTuple_isBasis {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (χ : Chirotope E r) (K : Set E) :
    (chirotopeMatroid χ).IsBasis (Set.range (basisTuple χ K)) K := by
  rw [basisTuple, range_tupleOfCard]
  exact ((chirotopeMatroid χ).exists_isBasis K
    (chirotopeMatroid_E χ ▸ subset_univ _)).choose_spec

end TupleExtensions

/-! ### 2. Chirotope Conditional Independence Formula and Sharp Repair -/

section ChirotopeCI

variable {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}

omit [Fintype E] [DecidableEq E] in
private lemma isCircuit_in_basis_of_dep {M : Matroid E} [M.Finite] {i j : E} {K B : Set E}
    (hdep : (matroidCI M).Dep i j K) (hB : M.IsBasis B K) :
    (matroidCI M).Dep i j B := by
  obtain ⟨hs, hrki, hrkj, hrkij⟩ := (matroidCI_dep_iff_rk M i j K).mp hdep
  obtain ⟨hij, hiE, hjE, _, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
  have hcl_ins : ∀ x, M.closure (insert x B) = M.closure (insert x K) := fun x ↦ by
    rw [← M.closure_insert_closure_eq_closure_insert, hB.closure_eq_closure,
      M.closure_insert_closure_eq_closure_insert]
  have hcl_ij : M.closure (insert i (insert j B)) = M.closure (insert i (insert j K)) := by
    rw [← M.closure_insert_closure_eq_closure_insert, hcl_ins j,
      M.closure_insert_closure_eq_closure_insert]
  have hrk_cl : ∀ S₁ S₂ : Set E, M.closure S₁ = M.closure S₂ → M.rk S₁ = M.rk S₂ :=
    fun _ _ h ↦ by rw [← rk_closure_eq, h, rk_closure_eq]
  refine (matroidCI_dep_iff_rk M i j B).mpr ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, hiE, hjE,
    hB.indep.subset_ground, fun h ↦ hiK (hB.subset h), fun h ↦ hjK (hB.subset h)⟩, ?_⟩
  have rB := hrk_cl B K hB.closure_eq_closure
  have ri := hrk_cl _ _ (hcl_ins i); have rj := hrk_cl _ _ (hcl_ins j)
  have rij := hrk_cl _ _ hcl_ij; omega

omit [Fintype E] [DecidableEq E] in
private lemma sdiff_disjoint_of_closure {M : Matroid E} [M.Finite] {B' S : Set E}
    (hB' : M.Indep B') (hSB' : S ⊆ B') {x : E} (hx : x ∈ B' \ S)
    (hxcl : x ∈ M.closure S) : False := by
  have hxcl' : x ∈ M.closure (B' \ {x}) :=
    M.closure_mono (show S ⊆ B' \ {x} from fun y hy ↦ ⟨hSB' hy, fun h ↦ hx.2 (h ▸ hy)⟩) hxcl
  have hsum := ncard_sdiff_singleton_add_one hx.1 hB'.finite
  have hrk1 : M.rk B' = B'.ncard := hB'.rk_eq_ncard
  have hrk2 : M.rk (B' \ {x}) = (B' \ {x}).ncard := (hB'.sdiff {x}).rk_eq_ncard
  have hrk3 : M.rk (insert x (B' \ {x})) = M.rk (B' \ {x}) :=
    (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hB'.subset_ground hx.1)).mp hxcl'
  rw [insert_sdiff_singleton, insert_eq_of_mem hx.1] at hrk3
  omega

/-- For `(ij|K) ∉ [[chirotopeMatroid χ]]` and ANY basis `b` of `K`, `M.rk K + 1 ≤ r` and there
exists an extension tuple `a` avoiding `insert i (insert j K)` with `χ (prependOne i ...) ≠ 0`. -/
theorem chirotope_dep_exists_ext (χ : Chirotope E r) {i j : E} {K : Set E}
    (hdep : (matroidCI (chirotopeMatroid χ)).Dep i j K) :
    ∃ (hs : (chirotopeMatroid χ).rk K + 1 ≤ r),
      ∀ b : Fin ((chirotopeMatroid χ).rk K) → E,
        (chirotopeMatroid χ).IsBasis (Set.range b) K →
        ∃ a : Fin (r - (chirotopeMatroid χ).rk K - 1) → E,
          Set.range a ⊆ Set.univ \ insert i (insert j K) ∧
            χ (prependOne i (appendBasisExt hs b a)) ≠ 0 := by
  let M := chirotopeMatroid χ
  have hME : M.E = Set.univ := chirotopeMatroid_E χ
  obtain ⟨hstmt, hrki, _, _⟩ := (matroidCI_dep_iff_rk M i j K).mp hdep
  obtain ⟨hij, _, _, _, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hstmt
  have hs : M.rk K + 1 ≤ r := calc
    M.rk K + 1 = M.rk (insert i K) := hrki.symm
    _ ≤ M.rank := M.rk_le_rank _
    _ = r := chirotopeMatroid_rank χ
  refine ⟨hs, fun b hb ↦ ?_⟩
  let B := Set.range b
  have hb_inj := injective_of_isBasis_range hb
  have h15 := (matroidCI_dep_tfae_six M (hME ▸ subset_univ K) hij (hME ▸ mem_univ i)
    (hME ▸ mem_univ j) hiK hjK).out 1 5 (h₁ := rfl) (h₂ := rfl)
  have hBi_bas := (h15.mp hdep B hb).1
  obtain ⟨B', hB', hBi_sub⟩ := hBi_bas.indep.exists_isBase_superset
  let A := B' \ insert i B
  have hA_sub : A ⊆ Set.univ \ insert i (insert j K) := fun x hxA ↦
    ⟨mem_univ x, fun hxijK ↦ by
      rcases hxijK with rfl | rfl | hxK
      · exact hxA.2 (Or.inl rfl)
      · exact sdiff_disjoint_of_closure hB'.indep hBi_sub hxA
          (hBi_bas.subset_closure (Or.inr (Or.inl rfl)))
      · exact sdiff_disjoint_of_closure hB'.indep hBi_sub hxA
          (M.closure_mono (subset_insert i B) (hb.subset_closure hxK))⟩
  have hiB : i ∉ B := fun h ↦ hiK (hb.subset h)
  have hA_card : A.ncard = r - M.rk K - 1 := by
    rw [ncard_sdiff' hBi_sub hB'.indep.finite, hB'.ncard_eq_rank, chirotopeMatroid_rank,
      ncard_insert_of_notMem hiB hb.indep.finite, ← hb.rk_eq_ncard]
    dsimp only [M]; omega
  let a := tupleOfCard A hA_card
  have ha_range : Set.range a = A := range_tupleOfCard hA_card
  have hdisj_BA : Disjoint B A := disjoint_left.mpr fun x hxB hxA ↦ hxA.2 (Or.inr hxB)
  refine ⟨a, ha_range ▸ hA_sub, (chirotope_prependOne_ne_zero_iff χ (by omega)).mpr
    ⟨injective_appendBasisExt hs hb_inj (injective_tupleOfCard _) (ha_range ▸ hdisj_BA), ?_, ?_⟩⟩
  · rw [range_appendBasisExt, ha_range]; exact fun h ↦ h.elim hiB fun hxA ↦ hxA.2 (Or.inl rfl)
  · rw [range_appendBasisExt, ha_range]
    have hEq : insert i (B ∪ A) = B' := by
      ext x; simp only [A, mem_insert_iff, mem_union, mem_sdiff]
      by_cases hxi : x = i <;> by_cases hxB : x ∈ B <;>
        simp [hxi, hxB, hBi_sub (Or.inl rfl), fun h ↦ hBi_sub (Or.inr h)]
    rwa [hEq]

/-- For `(ij|K) ∉ [[chirotopeMatroid χ]]`, every basis `b` of `K` and every extension `a` avoiding
`insert i (insert j K)` with `χ (prependOne i ...) ≠ 0` computes `(orientedCI ℳ).eval i j K`. -/
theorem chirotope_dep_eval_eq_of_ext (χ : Chirotope E r) {i j : E} {K : Set E}
    (hdep : (matroidCI (chirotopeMatroid χ)).Dep i j K)
    (hs : (chirotopeMatroid χ).rk K + 1 ≤ r) {b : Fin ((chirotopeMatroid χ).rk K) → E}
    (hb : (chirotopeMatroid χ).IsBasis (Set.range b) K)
    {a : Fin (r - (chirotopeMatroid χ).rk K - 1) → E}
    (ha_sub : Set.range a ⊆ Set.univ \ insert i (insert j K))
    (hi_ne : χ (prependOne i (appendBasisExt hs b a)) ≠ 0) :
    (orientedCI (chirotopeOrientedMatroid χ)).eval i j K =
      -χ (prependOne i (appendBasisExt hs b a)) *
        χ (prependOne j (appendBasisExt hs b a)) := by
  let M := chirotopeMatroid χ; let ℳ := chirotopeOrientedMatroid χ
  have hME : M.E = Set.univ := chirotopeMatroid_E χ
  let u := appendBasisExt hs b a
  obtain ⟨hij, _, _, _, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hdep.1
  obtain ⟨_, ⟨C, hC, hijC, hCB⟩, _⟩ :=
    (matroidCI_dep_iff_circuits M i j (Set.range b)).mp (isCircuit_in_basis_of_dep hdep hb)
  have hCK : C ⊆ insert i (insert j K) :=
    hCB.trans (insert_subset_insert (insert_subset_insert hb.subset))
  have hCu : C ⊆ insert i (insert j (Set.range u)) := hCB.trans
    (insert_subset_insert (insert_subset_insert (range_appendBasisExt hs b a ▸ subset_union_left)))
  have hC_om : ℳ.underlyingMatroid.IsCircuit C := by
    simpa [ℳ, chirotopeOrientedMatroid_underlyingMatroid] using hC
  obtain ⟨X, hX, hXC⟩ := ℳ.underlyingMatroid_isCircuit_iff.mp hC_om
  have hdep_om : (matroidCI ℳ.underlyingMatroid).Dep i j K := by
    rwa [chirotopeOrientedMatroid_underlyingMatroid]
  rw [orientedCI_eval_eq_sign_mul ℳ hdep_om hX (hXC ▸ hijC) (hXC ▸ hCK)]
  have hr : 1 ≤ r := by omega
  obtain ⟨hu_inj, _, hBi⟩ := (chirotope_prependOne_ne_zero_iff χ hr).mp hi_ne
  have hj_not : j ∉ Set.range u := by
    rw [range_appendBasisExt]; rintro (hjB | hja)
    · exact hjK (hb.subset hjB)
    · exact (ha_sub hja).2 (Or.inr (Or.inl rfl))
  have hi_cl : i ∈ M.closure (insert j (Set.range u)) := M.closure_mono
    (show C \ {i} ⊆ insert j (Set.range u) from
      fun x hx ↦ (hCu hx.1).elim (fun h ↦ (hx.2 h).elim) id)
    (hC.mem_closure_sdiff_singleton_of_mem (hijC (Or.inl rfl)))
  have hcl_univ : M.closure (insert j (Set.range u)) = Set.univ := Subset.antisymm
    (hME ▸ M.closure_subset_ground _)
    (by rw [← hME, ← hBi.closure_eq, ← M.closure_closure (insert j (Set.range u))]
        exact M.closure_subset_closure (insert_subset hi_cl
          ((subset_insert j _).trans (M.subset_closure _ (hME ▸ subset_univ _)))))
  have hrk_u : M.rk (insert j (Set.range u)) = r := by
    rw [← rk_closure_eq, hcl_univ, ← hME, rk_ground, chirotopeMatroid_rank]
  have hcard_u : (insert j (Set.range u)).ncard = r := by
    rw [ncard_insert_of_notMem hj_not (toFinite _), Set.ncard_range_of_injective hu_inj,
      Nat.card_fin]; omega
  have hind_u : M.Indep (insert j (Set.range u)) := by
    rw [← M.nullity_eq_zero_iff_indep (hME ▸ subset_univ _) (toFinite _)]
    have hsum := M.rk_add_nullity (X := insert j (Set.range u)) (toFinite _)
    rw [hME, inter_univ] at hsum; omega
  have hj_ne : χ (prependOne j u) ≠ 0 := (chirotope_prependOne_ne_zero_iff χ hr).mpr
    ⟨hu_inj, hj_not, isBase_iff_indep_closure_eq.mpr ⟨hind_u, hcl_univ.trans hME.symm⟩⟩
  exact chirotopeOrientedMatroid_sign_mul χ hX (hXC ▸ hijC (Or.inl rfl))
    (hXC ▸ hijC (Or.inr rfl)) hij (hXC ▸ hCu) hj_ne

private lemma chirotope_prependOne_eq_zero_of_rk_insert_eq (χ : Chirotope E r) {x : E} {K : Set E}
    (hxK : x ∉ K)
    (hrk_x : (chirotopeMatroid χ).rk (insert x K) = (chirotopeMatroid χ).rk K)
    (hs : (chirotopeMatroid χ).rk K + 1 ≤ r) {b : Fin ((chirotopeMatroid χ).rk K) → E}
    (hb : (chirotopeMatroid χ).IsBasis (Set.range b) K)
    (a : Fin (r - (chirotopeMatroid χ).rk K - 1) → E) :
    χ (prependOne x (appendBasisExt hs b a)) = 0 := by
  by_contra hne
  let M := chirotopeMatroid χ
  have hME : M.E = Set.univ := chirotopeMatroid_E χ
  obtain ⟨_, _, hBx⟩ := (chirotope_prependOne_ne_zero_iff χ (by omega)).mp hne
  have hind : M.Indep (insert x (Set.range b)) := hBx.indep.subset
    (insert_subset_insert (range_appendBasisExt hs b a ▸ subset_union_left))
  have hcard : (insert x (Set.range b)).ncard = M.rk K + 1 := by
    rw [ncard_insert_of_notMem (fun h ↦ hxK (hb.subset h)) hb.indep.finite, ← hb.rk_eq_ncard]
  have hx_cl : x ∈ M.closure (Set.range b) := by
    rw [hb.closure_eq_closure,
      mem_closure_iff_rk_insert_eq (M.isRkFinite_set K) (hME ▸ mem_univ x)]
    exact hrk_x
  have hrk_b : M.rk (insert x (Set.range b)) = M.rk K := by
    rw [(mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hME ▸ mem_univ x)).mp hx_cl,
      hb.indep.rk_eq_ncard, ← hb.rk_eq_ncard]
  rw [hind.rk_eq_ncard, hcard] at hrk_b; omega

/-- When `(ij|K) ∈ [[chirotopeMatroid χ]]` and `rk(ijK) ≤ rk(K) + 1`, every basis `b` of `K` and
every extension `a` yields product `0`. -/
theorem chirotope_indep_ext_sign_mul_eq_zero (χ : Chirotope E r) {i j : E} {K : Set E}
    (hstmt : CIStatement.mkStmt i j K ∈ ciStatements Set.univ)
    (hndep : ¬ (matroidCI (chirotopeMatroid χ)).Dep i j K)
    (hrk : (chirotopeMatroid χ).rk (insert i (insert j K)) ≤ (chirotopeMatroid χ).rk K + 1)
    (hs : (chirotopeMatroid χ).rk K + 1 ≤ r) {b : Fin ((chirotopeMatroid χ).rk K) → E}
    (hb : (chirotopeMatroid χ).IsBasis (Set.range b) K)
    (a : Fin (r - (chirotopeMatroid χ).rk K - 1) → E) :
    -χ (prependOne i (appendBasisExt hs b a)) *
      χ (prependOne j (appendBasisExt hs b a)) = 0 := by
  let M := chirotopeMatroid χ
  obtain ⟨_, _, _, _, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hstmt
  have hind : (matroidCI M).Indep i j K :=
    by_contra fun hni ↦ hndep ⟨by simpa [matroidCI_ground, chirotopeMatroid_E] using hstmt, hni⟩
  obtain ⟨_, hsem⟩ := (matroidCI_indep_iff M i j K).mp hind
  have hm_i : M.rk K ≤ M.rk (insert i K) := M.rk_mono (subset_insert i K)
  have hm_j : M.rk K ≤ M.rk (insert j K) := M.rk_mono (subset_insert j K)
  have hrk' : M.rk (insert i (insert j K)) ≤ M.rk K + 1 := hrk
  rcases (by omega : M.rk (insert i K) = M.rk K ∨ M.rk (insert j K) = M.rk K) with h | h
  · simp [chirotope_prependOne_eq_zero_of_rk_insert_eq χ hiK h hs hb a]
  · simp [chirotope_prependOne_eq_zero_of_rk_insert_eq χ hjK h hs hb a]

/-- Equivalence between the pure-chirotope rank-2 extension condition
`∃ c, χ (i, j, b, c) ≠ 0` and `rk(ijK) = rk(K) + 2`. -/
theorem exists_prependTwo_ne_zero_iff_rk_eq_add_two (χ : Chirotope E r) {i j : E} {K : Set E}
    (hstmt : CIStatement.mkStmt i j K ∈ ciStatements Set.univ)
    {b : Fin ((chirotopeMatroid χ).rk K) → E}
    (hb : (chirotopeMatroid χ).IsBasis (Set.range b) K) :
    (∃ (h2 : (chirotopeMatroid χ).rk K + 2 ≤ r)
        (c : Fin (r - (chirotopeMatroid χ).rk K - 2) → E),
      Set.range c ⊆ Set.univ \ insert i (insert j K) ∧
        χ (prependTwo i j (appendBasisExtTwo h2 b c)) ≠ 0) ↔
      (chirotopeMatroid χ).rk (insert i (insert j K)) = (chirotopeMatroid χ).rk K + 2 := by
  let M := chirotopeMatroid χ; let B := Set.range b
  have hME : M.E = Set.univ := chirotopeMatroid_E χ
  obtain ⟨hij, _, _, _, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hstmt
  have hb_inj := injective_of_isBasis_range hb
  have hiB : i ∉ B := fun h ↦ hiK (hb.subset h)
  have hjB : j ∉ B := fun h ↦ hjK (hb.subset h)
  have hcard_B : (insert i (insert j B)).ncard = M.rk K + 2 := by
    rw [ncard_insert_of_notMem (by rintro (rfl | h); exacts [hij rfl, hiB h])
      (hb.indep.finite.insert j), ncard_insert_of_notMem hjB hb.indep.finite, ← hb.rk_eq_ncard]
  have hle_two : M.rk (insert i (insert j K)) ≤ M.rk K + 2 :=
    (rk_insert_le (M.isRkFinite_set _) i).trans (Nat.add_le_add_right (rk_insert_le
      (M.isRkFinite_set _) j) 1)
  constructor
  · rintro ⟨h2, c, _, hne⟩
    obtain ⟨_, _, _, _, hBij⟩ := (chirotope_prependTwo_ne_zero_iff χ (by omega)).mp hne
    have hind : M.Indep (insert i (insert j B)) := hBij.indep.subset (insert_subset_insert
      (insert_subset_insert (range_appendBasisExtTwo h2 b c ▸ subset_union_left)))
    have hle : M.rk K + 2 ≤ M.rk (insert i (insert j K)) := by
      rw [← hcard_B, ← hind.rk_eq_ncard]
      exact M.rk_mono (insert_subset_insert (insert_subset_insert hb.subset))
    dsimp only [M] at hle hle_two; omega
  · intro hrk2
    have h2 : M.rk K + 2 ≤ r := calc
      M.rk K + 2 = M.rk (insert i (insert j K)) := hrk2.symm
      _ ≤ M.rank := M.rk_le_rank _
      _ = r := chirotopeMatroid_rank χ
    have hcl_ij : M.closure (insert i (insert j B)) = M.closure (insert i (insert j K)) := by
      rw [← M.closure_insert_closure_eq_closure_insert,
        ← M.closure_insert_closure_eq_closure_insert (X := B), hb.closure_eq_closure,
        Matroid.closure_insert_closure_eq_closure_insert (e := j),
        M.closure_insert_closure_eq_closure_insert]
    have hrk_B : M.rk (insert i (insert j B)) = M.rk K + 2 := by
      rw [← rk_closure_eq, hcl_ij, rk_closure_eq, hrk2]
    have hind_B : M.Indep (insert i (insert j B)) := by
      rw [← M.nullity_eq_zero_iff_indep (hME ▸ subset_univ _) (toFinite _)]
      have hsum := M.rk_add_nullity (X := insert i (insert j B)) (toFinite _)
      rw [hME, inter_univ] at hsum; omega
    obtain ⟨B', hB', hB_sub⟩ := hind_B.exists_isBase_superset
    let C' := B' \ insert i (insert j B)
    have hC'_sub : C' ⊆ Set.univ \ insert i (insert j K) := fun x hxC' ↦
      ⟨mem_univ x, fun hxijK ↦ by
        rcases hxijK with rfl | rfl | hxK
        · exact hxC'.2 (Or.inl rfl)
        · exact hxC'.2 (Or.inr (Or.inl rfl))
        · exact sdiff_disjoint_of_closure hB'.indep hB_sub hxC'
            (M.closure_mono ((subset_insert j B).trans (subset_insert i _))
              (hb.subset_closure hxK))⟩
    have hC'_card : C'.ncard = r - M.rk K - 2 := by
      rw [ncard_sdiff' hB_sub hB'.indep.finite, hB'.ncard_eq_rank, chirotopeMatroid_rank, hcard_B]
      omega
    let c := tupleOfCard C' hC'_card
    have hc_range : Set.range c = C' := range_tupleOfCard hC'_card
    have hdisj_BC : Disjoint B C' :=
      disjoint_left.mpr fun x hxB hxC' ↦ hxC'.2 (Or.inr (Or.inr hxB))
    refine ⟨h2, c, hc_range ▸ hC'_sub,
      (chirotope_prependTwo_ne_zero_iff χ (by omega)).mpr ⟨hij, ?_, ?_, ?_, ?_⟩⟩
    · exact injective_appendBasisExtTwo h2 hb_inj (injective_tupleOfCard _)
        (hc_range ▸ hdisj_BC)
    · rw [range_appendBasisExtTwo, hc_range]
      exact fun h ↦ h.elim hiB fun hxC' ↦ hxC'.2 (Or.inl rfl)
    · rw [range_appendBasisExtTwo, hc_range]
      exact fun h ↦ h.elim hjB fun hxC' ↦ hxC'.2 (Or.inr (Or.inl rfl))
    · rw [range_appendBasisExtTwo, hc_range]
      have hEq : insert i (insert j (B ∪ C')) = B' := by
        ext x; simp only [C', mem_insert_iff, mem_union, mem_sdiff]
        by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hxB : x ∈ B <;>
          simp [hxi, hxj, hxB, hB_sub (Or.inl rfl), hB_sub (Or.inr (Or.inl rfl)),
            fun h ↦ hB_sub (Or.inr (Or.inr h))]
      rwa [hEq]

section
attribute [local instance] Classical.propDecidable

private noncomputable def chirotopeRawOrdered (χ : Chirotope E r) (i j : E) (K : Set E) :
    SignType :=
  let s := (chirotopeMatroid χ).rk K
  let b := basisTuple χ K
  if h : ∃ (hs : s + 1 ≤ r) (a : Fin (r - s - 1) → E),
      Set.range a ⊆ Set.univ \ insert i (insert j K) ∧
        χ (prependOne i (appendBasisExt hs b a)) ≠ 0 then
    -χ (prependOne i (appendBasisExt h.choose b h.choose_spec.choose)) *
      χ (prependOne j (appendBasisExt h.choose b h.choose_spec.choose))
  else 0

private noncomputable def chirotopeRawFun (χ : Chirotope E r) (s : CIStatement E) : SignType :=
  if s ∈ ciStatements Set.univ then chirotopeRawOrdered χ s.pair.out.1 s.pair.out.2 s.cond
  else 0

/-- The raw verbatim chirotope CI formula `\sigma_\chi` from lines 327–329 of `matroidci.tex`. -/
noncomputable def chirotopeRawCI (χ : Chirotope E r) : OrientedCIStructure E where
  ground := Set.univ
  toFun := chirotopeRawFun χ
  zero_outside s hs := by classical simp [chirotopeRawFun, hs]

@[simp] theorem chirotopeRawCI_ground (χ : Chirotope E r) :
    (chirotopeRawCI χ).ground = Set.univ := by rfl

private noncomputable def chirotopeOrdered (χ : Chirotope E r) (i j : E) (K : Set E) :
    SignType :=
  if ∃ (h2 : (chirotopeMatroid χ).rk K + 2 ≤ r)
      (c : Fin (r - (chirotopeMatroid χ).rk K - 2) → E),
      Set.range c ⊆ Set.univ \ insert i (insert j K) ∧
        χ (prependTwo i j (appendBasisExtTwo h2 (basisTuple χ K) c)) ≠ 0 then
    0
  else chirotopeRawOrdered χ i j K

private noncomputable def chirotopeFun (χ : Chirotope E r) (s : CIStatement E) : SignType :=
  if s ∈ ciStatements Set.univ then chirotopeOrdered χ s.pair.out.1 s.pair.out.2 s.cond else 0

/-- The sharp repaired pure-chirotope CI-structure `chirotopeCI χ`, which adds the rank-2
extension guard `¬ ∃ c, χ (i, j, b, c) ≠ 0` to `chirotopeRawCI χ` so that it equals
`orientedCI (chirotopeOrientedMatroid χ)` unconditionally. -/
noncomputable def chirotopeCI (χ : Chirotope E r) : OrientedCIStructure E where
  ground := Set.univ
  toFun := chirotopeFun χ
  zero_outside s hs := by classical simp [chirotopeFun, hs]

theorem chirotopeCI_ground (χ : Chirotope E r) :
    (chirotopeCI χ).ground = Set.univ := by rfl

end

omit [Fintype E] [DecidableEq E] in
private lemma out_pair_eq (i j : E) :
    ((s(i, j) : Sym2 E).out.1 = i ∧ (s(i, j) : Sym2 E).out.2 = j) ∨
      ((s(i, j) : Sym2 E).out.1 = j ∧ (s(i, j) : Sym2 E).out.2 = i) :=
  Sym2.eq_iff.mp (Quot.out_eq (s(i, j) : Sym2 E))

private lemma chirotopeRawOrdered_eq_orientedCI_of_rk_le (χ : Chirotope E r) {i j : E} {K : Set E}
    (hstmt : CIStatement.mkStmt i j K ∈ ciStatements Set.univ)
    (hrk : (chirotopeMatroid χ).rk (insert i (insert j K)) ≤ (chirotopeMatroid χ).rk K + 1) :
    chirotopeRawOrdered χ i j K = (orientedCI (chirotopeOrientedMatroid χ)).eval i j K := by
  classical
  let M := chirotopeMatroid χ; let ℳ := chirotopeOrientedMatroid χ
  by_cases hdep : (matroidCI M).Dep i j K
  · obtain ⟨hs, hex⟩ := chirotope_dep_exists_ext χ hdep
    obtain ⟨a, ha_sub, ha_ne⟩ := hex (basisTuple χ K) (basisTuple_isBasis χ K)
    have hex' : ∃ (hs' : (chirotopeMatroid χ).rk K + 1 ≤ r)
        (a' : Fin (r - (chirotopeMatroid χ).rk K - 1) → E),
        Set.range a' ⊆ Set.univ \ insert i (insert j K) ∧
          χ (prependOne i (appendBasisExt hs' (basisTuple χ K) a')) ≠ 0 := ⟨hs, a, ha_sub, ha_ne⟩
    dsimp only [chirotopeRawOrdered]; split_ifs
    exact (chirotope_dep_eval_eq_of_ext χ hdep hex'.choose (basisTuple_isBasis χ K)
      hex'.choose_spec.choose_spec.1 hex'.choose_spec.choose_spec.2).symm
  · have hndep_om : ¬ (matroidCI ℳ.underlyingMatroid).Dep i j K := by
      rwa [chirotopeOrientedMatroid_underlyingMatroid]
    rw [(orientedCI_eval_eq_zero_iff ℳ i j K).mpr hndep_om]
    dsimp only [chirotopeRawOrdered]; split_ifs with hex'
    · exact chirotope_indep_ext_sign_mul_eq_zero χ hstmt hdep hrk hex'.choose
        (basisTuple_isBasis χ K) hex'.choose_spec.choose
    · rfl

private lemma chirotopeOrdered_eq_orientedCI (χ : Chirotope E r) {i j : E} {K : Set E}
    (hstmt : CIStatement.mkStmt i j K ∈ ciStatements Set.univ) :
    chirotopeOrdered χ i j K = (orientedCI (chirotopeOrientedMatroid χ)).eval i j K := by
  classical
  let M := chirotopeMatroid χ; let ℳ := chirotopeOrientedMatroid χ
  dsimp only [chirotopeOrdered]; split_ifs with hguard
  · have hrk2 := (exists_prependTwo_ne_zero_iff_rk_eq_add_two χ hstmt
      (basisTuple_isBasis χ K)).mp hguard
    have hndep : ¬ (matroidCI ℳ.underlyingMatroid).Dep i j K := fun hd ↦ by
      rw [chirotopeOrientedMatroid_underlyingMatroid, matroidCI_dep_iff_rk] at hd; omega
    exact ((orientedCI_eval_eq_zero_iff ℳ i j K).mpr hndep).symm
  · have hne2 : M.rk (insert i (insert j K)) ≠ M.rk K + 2 :=
      mt (exists_prependTwo_ne_zero_iff_rk_eq_add_two χ hstmt (basisTuple_isBasis χ K)).mpr hguard
    have hle2 : M.rk (insert i (insert j K)) ≤ M.rk K + 2 := (rk_insert_le (M.isRkFinite_set _)
      i).trans (Nat.add_le_add_right (rk_insert_le (M.isRkFinite_set _) j) 1)
    dsimp only [M] at hne2 hle2
    exact chirotopeRawOrdered_eq_orientedCI_of_rk_le χ hstmt (by omega)

/-- Repaired **Section 3 Proposition** (`\label{chirotopeci}`, lines 324–333) for the raw
chirotope formula: `chirotopeRawCI χ` agrees with `orientedCI (chirotopeOrientedMatroid χ)`
whenever `rk(ijK) ≤ rk(K) + 1` (in particular, on all dependent statements `(ij|K) ∉ [[M]]`). -/
theorem chirotopeRawCI_eval_eq_orientedCI_of_rk_le (χ : Chirotope E r) (i j : E) (K : Set E)
    (hrk : (chirotopeMatroid χ).rk (insert i (insert j K)) ≤ (chirotopeMatroid χ).rk K + 1) :
    (chirotopeRawCI χ).eval i j K = (orientedCI (chirotopeOrientedMatroid χ)).eval i j K := by
  classical
  let ℳ := chirotopeOrientedMatroid χ
  by_cases hstmt : CIStatement.mkStmt i j K ∈ ciStatements Set.univ
  · rw [OrientedCIStructure.eval_def]
    change chirotopeRawFun χ (CIStatement.mkStmt i j K) = (orientedCI ℳ).eval i j K
    dsimp only [chirotopeRawFun]; split_ifs
    simp only [CIStatement.mkStmt_pair, CIStatement.mkStmt_cond]
    rcases out_pair_eq i j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact chirotopeRawOrdered_eq_orientedCI_of_rk_le χ hstmt hrk
    · rw [h1, h2, (orientedCI ℳ).eval_comm i j K]
      exact chirotopeRawOrdered_eq_orientedCI_of_rk_le χ
        (by simpa [CIStatement.mkStmt_comm] using hstmt) (by rwa [insert_comm j i K])
  · rw [OrientedCIStructure.eval_eq_zero_of_notMem (by simpa using hstmt),
      OrientedCIStructure.eval_eq_zero_of_notMem
        (by simpa [ℳ, chirotopeOrientedMatroid_ground] using hstmt)]

/-- **Unconditional Section 3 Proposition** (`\label{chirotopeci}`, lines 324–333): the
pure-chirotope repaired CI-structure `chirotopeCI χ` equals
`orientedCI (chirotopeOrientedMatroid χ)`. -/
@[simp] theorem chirotopeCI_eq_orientedCI (χ : Chirotope E r) :
    chirotopeCI χ = orientedCI (chirotopeOrientedMatroid χ) := by
  classical
  let ℳ := chirotopeOrientedMatroid χ
  refine OrientedCIStructure.ext_eval
    (by simp [chirotopeCI_ground, chirotopeOrientedMatroid_ground]) fun i j K ↦ ?_
  by_cases hstmt : CIStatement.mkStmt i j K ∈ ciStatements Set.univ
  · rw [OrientedCIStructure.eval_def]
    change chirotopeFun χ (CIStatement.mkStmt i j K) = (orientedCI ℳ).eval i j K
    dsimp only [chirotopeFun]; split_ifs
    simp only [CIStatement.mkStmt_pair, CIStatement.mkStmt_cond]
    rcases out_pair_eq i j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact chirotopeOrdered_eq_orientedCI χ hstmt
    · rw [h1, h2, (orientedCI ℳ).eval_comm i j K]
      exact chirotopeOrdered_eq_orientedCI χ (by simpa [CIStatement.mkStmt_comm] using hstmt)
  · rw [OrientedCIStructure.eval_eq_zero_of_notMem (by simpa [chirotopeCI_ground] using hstmt),
      OrientedCIStructure.eval_eq_zero_of_notMem
        (by simpa [ℳ, chirotopeOrientedMatroid_ground] using hstmt)]

end ChirotopeCI

/-! ### 3. Erratum Witness and Non-Vacuity on `triangleChirotope` (`U_{2,3}`) -/

section Witnesses

private lemma triangleChirotope_zero_two : OrientedMatroid.triangleChirotope ![0, 2] = -1 := by
  have h : (triangleConfigMatrix.submatrix id ![0, 2]).det = ((1 : ℚ) * (-1) - (-1) * 0) := by
    rw [Matrix.det_fin_two]; rfl
  change SignType.sign (triangleConfigMatrix.submatrix id ![0, 2]).det = -1; rw [h]; norm_num

private lemma triangleChirotope_one_two : OrientedMatroid.triangleChirotope ![1, 2] = 1 := by
  have h : (triangleConfigMatrix.submatrix id ![1, 2]).det = ((0 : ℚ) * (-1) - (-1) * 1) := by
    rw [Matrix.det_fin_two]; rfl
  change SignType.sign (triangleConfigMatrix.submatrix id ![1, 2]).det = 1; rw [h]; norm_num

private lemma triangleChirotope_isBase_zero_one :
    (chirotopeMatroid OrientedMatroid.triangleChirotope).IsBase ({0, 1} : Set (Fin 3)) :=
  (chirotopeMatroid_isBase_iff _).mpr ⟨![0, 1], by ext x; fin_cases x <;> simp,
    by rw [triangleChirotope_zero_one]; decide⟩

/-- Discrepancy witness for lines 324–333 of `matroidci.tex`: on `U_{2,3}` (`triangleChirotope`),
`(0, 1 | ∅) ∈ [[chirotopeMatroid triangleChirotope]]` so `(orientedCI ...).eval 0 1 ∅ = 0`,
whereas the raw verbatim formula `(chirotopeRawCI triangleChirotope).eval 0 1 ∅` evaluates to
`1 ≠ 0`. -/
theorem erratum_chirotope_raw_formula_triangle :
    (chirotopeRawCI OrientedMatroid.triangleChirotope).eval 0 1 ∅ = 1 ∧
      (orientedCI (chirotopeOrientedMatroid OrientedMatroid.triangleChirotope)).eval 0 1 ∅ = 0 := by
  classical
  let χ := OrientedMatroid.triangleChirotope
  let M := chirotopeMatroid χ; let ℳ := chirotopeOrientedMatroid χ
  have hrk01 : M.rk ({0, 1} : Set (Fin 3)) = 2 := by
    rw [triangleChirotope_isBase_zero_one.indep.rk_eq_ncard, ncard_pair (by decide)]
  have hndep : ¬ (matroidCI ℳ.underlyingMatroid).Dep 0 1 ∅ := fun hd ↦ by
    rw [chirotopeOrientedMatroid_underlyingMatroid, matroidCI_dep_iff_rk] at hd
    have h01 : insert (0 : Fin 3) (insert 1 (∅ : Set (Fin 3))) = {0, 1} := by ext x; simp
    have hrk_eq := hd.2.2.2; rw [h01, rk_empty _] at hrk_eq; dsimp only [M] at hrk01; omega
  refine ⟨?_, (orientedCI_eval_eq_zero_iff ℳ 0 1 ∅).mpr hndep⟩
  have hstmt : CIStatement.mkStmt (0 : Fin 3) 1 ∅ ∈ ciStatements Set.univ :=
    mem_ciStatements_mkStmt_iff.mpr
      ⟨by decide, mem_univ _, mem_univ _, subset_univ _, notMem_empty _, notMem_empty _⟩
  rw [OrientedCIStructure.eval_def]
  change chirotopeRawFun χ (CIStatement.mkStmt 0 1 ∅) = 1
  dsimp only [chirotopeRawFun]; split_ifs
  simp only [CIStatement.mkStmt_pair, CIStatement.mkStmt_cond]
  have hrk0 : (chirotopeMatroid χ).rk (∅ : Set (Fin 3)) = 0 := rk_empty _
  have hex_fun : ∀ x y : Fin 3, x ≠ y → (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) →
      chirotopeRawOrdered χ x y ∅ = 1 := by
    intro x y _ hxy
    have hs : (chirotopeMatroid χ).rk (∅ : Set (Fin 3)) + 1 ≤ 2 := by rw [hrk0]; omega
    let a0 : Fin (2 - (chirotopeMatroid χ).rk (∅ : Set (Fin 3)) - 1) → Fin 3 := fun _ ↦ 2
    have ha0_sub : Set.range a0 ⊆ Set.univ \ insert x (insert y (∅ : Set (Fin 3))) := by
      rintro _ ⟨_, rfl⟩; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [a0]
    have h02 : ∀ u : Fin 3, u ≠ 0 → u ≠ 1 → u = 2 := by decide
    have hprep : ∀ (z : Fin 3) (hs' : (chirotopeMatroid χ).rk (∅ : Set (Fin 3)) + 1 ≤ 2)
        (a' : Fin (2 - (chirotopeMatroid χ).rk (∅ : Set (Fin 3)) - 1) → Fin 3),
        Set.range a' ⊆ Set.univ \ insert x (insert y (∅ : Set (Fin 3))) →
        prependOne z (appendBasisExt hs' (basisTuple χ ∅) a') = ![z, 2] := by
      intro z hs' a' ha'_sub
      have ha'_eq : appendBasisExt hs' (basisTuple χ ∅) a' = fun _ ↦ 2 := by
        funext k; have hk_val : k.val = 0 := by have := k.isLt; omega
        have hnot_lt : ¬ (k.val < (chirotopeMatroid χ).rk (∅ : Set (Fin 3))) := by rw [hrk0]; omega
        simp only [appendBasisExt, concatTuple, hnot_lt, ↓reduceDIte]
        have hv := (ha'_sub
          (mem_range_self ⟨k.val - (chirotopeMatroid χ).rk (∅ : Set (Fin 3)), by omega⟩)).2
        simp only [mem_insert_iff, mem_empty_iff_false, or_false, not_or] at hv
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h02 _ hv.1 hv.2; exact h02 _ hv.2 hv.1]
      rw [ha'_eq]; ext k; fin_cases k <;> simp [prependOne_def]
    have hex : ∃ (hs' : (chirotopeMatroid χ).rk (∅ : Set (Fin 3)) + 1 ≤ 2)
        (a' : Fin (2 - (chirotopeMatroid χ).rk (∅ : Set (Fin 3)) - 1) → Fin 3),
        Set.range a' ⊆ Set.univ \ insert x (insert y (∅ : Set (Fin 3))) ∧
          χ (prependOne x (appendBasisExt hs' (basisTuple χ ∅) a')) ≠ 0 := by
      refine ⟨hs, a0, ha0_sub, ?_⟩; rw [hprep x hs a0 ha0_sub]
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [rw [triangleChirotope_zero_two]; rw [triangleChirotope_one_two]] <;> decide
    dsimp only [chirotopeRawOrdered]; split_ifs
    rw [hprep x hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.1,
      hprep y hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.1]
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [rw [triangleChirotope_zero_two, triangleChirotope_one_two];
        rw [triangleChirotope_one_two, triangleChirotope_zero_two]] <;> decide
  rcases out_pair_eq (0 : Fin 3) 1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hex_fun 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩)
  · rw [h1, h2]; exact hex_fun 1 0 (by decide) (Or.inr ⟨rfl, rfl⟩)

/-- Non-vacuity witness on `triangleChirotope` (`U_{2,3}`): `(0, 1 | {2})` is conditionally
dependent (`(0, 1 | {2}) ∉ [[M]]`), and `(chirotopeCI triangleChirotope).eval 0 1 {2} = 1 =
(orientedCI (chirotopeOrientedMatroid triangleChirotope)).eval 0 1 {2}`. -/
theorem triangleChirotope_orientedCI_eval_zero_one_two :
    (chirotopeCI OrientedMatroid.triangleChirotope).eval 0 1 {2} = 1 ∧
      (orientedCI
        (chirotopeOrientedMatroid OrientedMatroid.triangleChirotope)).eval 0 1 {2} = 1 := by
  let χ := OrientedMatroid.triangleChirotope
  let M := chirotopeMatroid χ; let ℳ := chirotopeOrientedMatroid χ
  have hME : M.E = Set.univ := chirotopeMatroid_E χ
  have hB02 : M.IsBase ({0, 2} : Set (Fin 3)) := (chirotopeMatroid_isBase_iff _).mpr
    ⟨![0, 2], by ext x; fin_cases x <;> simp, by rw [triangleChirotope_zero_two]; decide⟩
  have hB12 : M.IsBase ({1, 2} : Set (Fin 3)) := (chirotopeMatroid_isBase_iff _).mpr
    ⟨![1, 2], by ext x; fin_cases x <;> simp, by rw [triangleChirotope_one_two]; decide⟩
  have hrk2 : M.rk ({2} : Set (Fin 3)) = 1 := by
    rw [(hB02.indep.subset (by simp)).rk_eq_ncard, ncard_singleton]
  have hdep : (matroidCI M).Dep 0 1 ({2} : Set (Fin 3)) := by
    rw [matroidCI_dep_iff_rk]
    refine ⟨mem_ciStatements_mkStmt_iff.mpr
      ⟨by decide, hME ▸ mem_univ _, hME ▸ mem_univ _, hME ▸ subset_univ _, by simp, by simp⟩, ?_⟩
    have hr02 : M.rk (insert (0 : Fin 3) {2}) = 2 := by
      rw [hB02.indep.rk_eq_ncard, ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
    have hr12 : M.rk (insert (1 : Fin 3) {2}) = 2 := by
      rw [hB12.indep.rk_eq_ncard, ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
    have hle : M.rk (insert (0 : Fin 3) (insert 1 {2})) ≤ 2 := calc
      M.rk (insert (0 : Fin 3) (insert 1 {2})) ≤ M.rank := M.rk_le_rank _
      _ = 2 := chirotopeMatroid_rank χ
    have hge : 2 ≤ M.rk (insert (0 : Fin 3) (insert 1 {2})) := calc
      2 = M.rk (insert (0 : Fin 3) {2}) := hr02.symm
      _ ≤ M.rk (insert (0 : Fin 3) (insert 1 {2})) :=
        M.rk_mono (fun x hx ↦ by simp only [mem_insert_iff] at hx ⊢; tauto)
    omega
  have hb_bas : M.IsBasis (Set.range (fun _ : Fin (M.rk ({2} : Set (Fin 3))) ↦ (2 : Fin 3)))
      ({2} : Set (Fin 3)) := by
    rw [show Set.range (fun _ : Fin (M.rk ({2} : Set (Fin 3))) ↦ (2 : Fin 3)) = {2} from by
      ext x; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, by rw [hrk2]; omega⟩, h.symm⟩⟩]
    exact (hB02.indep.subset (by simp)).isBasis_self
  let a0 : Fin (2 - M.rk ({2} : Set (Fin 3)) - 1) → Fin 3 :=
    fun k ↦ (Nat.not_lt_zero k.val (by omega)).elim
  have ha_sub : Set.range a0 ⊆ Set.univ \ insert 0 (insert 1 ({2} : Set (Fin 3))) := by
    rintro x ⟨⟨k, hk⟩, _⟩; exact (Nat.not_lt_zero k (by omega)).elim
  have hs : M.rk ({2} : Set (Fin 3)) + 1 ≤ 2 := by omega
  have hprep : ∀ z : Fin 3, prependOne z (appendBasisExt hs
      (fun _ : Fin (M.rk ({2} : Set (Fin 3))) ↦ (2 : Fin 3)) a0) = ![z, 2] := fun z ↦ by
    ext k; fin_cases k <;> simp [prependOne_def, appendBasisExt_def, hrk2]
  have heval := chirotope_dep_eval_eq_of_ext χ hdep hs hb_bas ha_sub
    (by rw [hprep 0, triangleChirotope_zero_two]; decide)
  rw [hprep 0, hprep 1, triangleChirotope_zero_two, triangleChirotope_one_two] at heval
  have heval1 : (orientedCI ℳ).eval 0 1 {2} = 1 := heval.trans (by decide)
  exact ⟨by rw [chirotopeCI_eq_orientedCI, heval1], heval1⟩

end Witnesses

end Papers.arxiv_2303_06668
