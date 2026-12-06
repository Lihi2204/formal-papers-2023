module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Van Over, Bowen Li, Edwin K. P.
   Chong, Ali Pezeshki, "An Improved Greedy Curvature Bound in Finite-Horizon String
   Optimization with Application to a Sensor Coverage Problem", arXiv:2308.15758,
   https://arxiv.org/abs/2308.15758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Papers.arxiv_2308_15758.Defs
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Set Matroids, String Extensions, and the Basis-Ordering Lemma

Formalizes Section II.B (Definition 1, Remark 3), Section II.C (Definition 3, Remarks 5–6,
Lemmas 1–2), and Section IV (Lemma 3, Remark 7) of Van Over, Li, Chong, and Pezeshki
(`arXiv:2308.15758`).

## Main definitions

- `Papers.arxiv_2308_15758.IsFiniteRankSetMatroid`: Definition 1 (`main.tex:170-178`), proved
  equivalent to Mathlib's canonical `Matroid α` with `M.eRank = K`.
- `Papers.arxiv_2308_15758.IsSetSubmodularOn`: set submodularity on independent sets of a
  matroid `M` (Remark 3, `main.tex:180-182`), with bridges from `Cslib` and `TauCeti`
  submodularity predicates.
- `Papers.arxiv_2308_15758.strPermSet`, `Papers.arxiv_2308_15758.stringMatroidOfMatroid`,
  `Papers.arxiv_2308_15758.stringToSet`: the string permutation map `φ = StrP`, the induced
  string matroid `𝒜*_K(N, X)`, and the projection map `ψ` (`main.tex:201-211`).
- `Papers.arxiv_2308_15758.stringExtension`: the string extension `f̃(A) := f(ψ(A))`
  (Definition 3, `main.tex:215-217`).

## Main results

- `Papers.arxiv_2308_15758.isFiniteRankStringMatroid_ofMatroid` (Lemma 1, `main.tex:225-230`):
  if `M` is a finite rank `K` set matroid, then `𝒜*_K(M)` is a finite rank `K` string matroid.
- `Papers.arxiv_2308_15758.isStringSubmodularOn_stringExtension` (Lemma 2, `main.tex:233-246`):
  the string extension of a set submodular function on `M` is string submodular on `𝒜*_K(M)`.
- `Papers.arxiv_2308_15758.exists_basis_ordering_greedy` (Lemma 3, `main.tex:328-333`):
  Conforti–Cornuéjols ordering of any basis `Ω` against a greedy basis `G_K`, proved via
  `PaperLib.Combinatorics.Matroid.BasisExchange`.
-/

public section

namespace Papers.arxiv_2308_15758

variable {α : Type*}

/-- Definition 1 (`main.tex:170-178`) and Remark 3 (`main.tex:180-182`): a family `X` of subsets of
a ground set `N` is a finite rank `K` set matroid if `X` consists of subsets of `N` of cardinality
at most `K`, is closed under subsets, satisfies single-element augmentation when `|T| + 1 = |S|`,
and contains a basis of size `K`. -/
structure IsFiniteRankSetMatroid (N : Set α) (X : Set (Set α)) (K : ℕ) : Prop where
  /-- Every independent set is a subset of the ground set `N`. -/
  subset_ground : ∀ ⦃S : Set α⦄, S ∈ X → S ⊆ N
  /-- Axiom 1: `|S| ≤ K` for all `S ∈ X`. -/
  encard_le : ∀ ⦃S : Set α⦄, S ∈ X → S.encard ≤ K
  /-- Axiom 2: `X` is downward closed under set inclusion. -/
  subset_closed : ∀ ⦃S T : Set α⦄, S ∈ X → T ⊆ S → T ∈ X
  /-- Axiom 3: if `S, T ∈ X` with `|T| + 1 = |S|`, some `j ∈ S \ T` extends `T` in `X`. -/
  augment :
    ∀ ⦃S T : Set α⦄, S ∈ X → T ∈ X → T.encard + 1 = S.encard →
      ∃ j ∈ S \ T, insert j T ∈ X
  /-- Exact rank `K`: `X` contains a basis of cardinality `K`. -/
  exists_basis : ∃ B ∈ X, B.encard = K

/-- Any canonical Mathlib `Matroid α` with `M.eRank = K` satisfies Definition 1. -/
theorem Matroid.isFiniteRankSetMatroid_of_eRank_eq (M : Matroid α) {K : ℕ} (hK : M.eRank = K) :
    IsFiniteRankSetMatroid M.E {S : Set α | M.Indep S} K where
  subset_ground _ hS := hS.subset_ground
  encard_le _ hS := hK ▸ hS.encard_le_eRank
  subset_closed _ _ hS hTS := hS.subset hTS
  augment S T hS hT hcard := by
    have hfinT : T.Finite :=
      Set.finite_of_encard_le_coe (k := K) (hK ▸ hT.encard_le_eRank)
    have hlt : T.encard < S.encard := by
      rw [← hcard, ← hfinT.cast_ncard_eq]
      exact_mod_cast Nat.lt_succ_self T.ncard
    exact hT.exists_insert_of_encard_lt hS hlt
  exists_basis := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact ⟨B, hB.indep, hK ▸ hB.encard_eq_eRank⟩

/-- Every finite rank `K` set matroid in the sense of Definition 1 induces a canonical Mathlib
`Matroid α` with the same ground set, independent sets, and `eRank = K`. -/
@[nolint defsWithUnderscore]
noncomputable def IsFiniteRankSetMatroid.toMatroid {N : Set α} {X : Set (Set α)} {K : ℕ}
    (hX : IsFiniteRankSetMatroid N X K) : Matroid α :=
  (IndepMatroid.ofBddAugment N (fun S ↦ S ∈ X)
    (by
      rcases hX.exists_basis with ⟨B, hB, _⟩
      exact hX.subset_closed hB (Set.empty_subset B))
    (fun _ _ hJ hIJ ↦ hX.subset_closed hJ hIJ)
    (fun I J hI hJ hlt ↦ by
      have hIfin : I.Finite := Set.finite_of_encard_le_coe (hX.encard_le hI)
      have hJfin : J.Finite := Set.finite_of_encard_le_coe (hX.encard_le hJ)
      have hlt_nat : I.ncard < J.ncard := by
        rw [← ENat.natCast_lt_natCast, hIfin.cast_ncard_eq, hJfin.cast_ncard_eq]
        exact hlt
      obtain ⟨J', hJ'sub, hJ'card⟩ :=
        Set.exists_subset_card_eq (Nat.succ_le_of_lt hlt_nat : I.ncard + 1 ≤ J.ncard)
      have hJ'mem : J' ∈ X := hX.subset_closed hJ hJ'sub
      have hJ'fin : J'.Finite := hJfin.subset hJ'sub
      have hcard_eq : I.encard + 1 = J'.encard := by
        rw [← hIfin.cast_ncard_eq, ← hJ'fin.cast_ncard_eq, hJ'card]
        norm_cast
      rcases hX.augment hJ'mem hI hcard_eq with ⟨j, ⟨hjJ', hjI⟩, hinsert⟩
      exact ⟨j, hJ'sub hjJ', hjI, hinsert⟩)
    ⟨K, fun S hS ↦ hX.encard_le hS⟩
    (fun _ hS ↦ hX.subset_ground hS)).matroid

/-- The induced Mathlib matroid has the exact same independent sets as `X`. -/
theorem IsFiniteRankSetMatroid.toMatroid_indep_iff {N : Set α} {X : Set (Set α)} {K : ℕ}
    (hX : IsFiniteRankSetMatroid N X K) (S : Set α) :
    hX.toMatroid.Indep S ↔ S ∈ X :=
  (by simp [IsFiniteRankSetMatroid.toMatroid] : hX.toMatroid.Indep S ↔ S ∈ X)

/-- The induced Mathlib matroid has `eRank = K`. -/
theorem IsFiniteRankSetMatroid.toMatroid_eRank_eq {N : Set α} {X : Set (Set α)} {K : ℕ}
    (hX : IsFiniteRankSetMatroid N X K) : hX.toMatroid.eRank = K := by
  apply le_antisymm
  · obtain ⟨B, hB⟩ := hX.toMatroid.exists_isBase
    rw [← hB.encard_eq_eRank]
    exact hX.encard_le ((hX.toMatroid_indep_iff B).mp hB.indep)
  · rcases hX.exists_basis with ⟨B, hBmem, hBcard⟩
    rw [← hBcard]
    exact ((hX.toMatroid_indep_iff B).mpr hBmem).encard_le_eRank

/-- Set submodularity of `f : Set α → ℝ` on a matroid `M` (Remark 3, `main.tex:180-182`): `f` is
monotone on independent sets and has diminishing returns for independent single-element
insertions. -/
structure IsSetSubmodularOn (f : Set α → ℝ) (M : Matroid α) : Prop where
  /-- Monotonicity on independent sets: `S ⊆ T → f(S) ≤ f(T)`. -/
  monotoneOn : ∀ ⦃S T : Set α⦄, M.Indep S → M.Indep T → S ⊆ T → f S ≤ f T
  /-- Diminishing returns on independent insertions: `S ⊆ T → ρ_a(T) ≤ ρ_a(S)`. -/
  diminishingReturnsOn :
    ∀ ⦃S T : Set α⦄, M.Indep S → M.Indep T → S ⊆ T →
      ∀ a : α, M.Indep (insert a S) → M.Indep (insert a T) →
        f (insert a T) - f T ≤ f (insert a S) - f S

/-- Bridge from `TauCeti.IsSubmodular` and `Monotone` on `Set α → ℝ` to `IsSetSubmodularOn`. -/
theorem isSetSubmodularOn_of_tauCeti {M : Matroid α} {f : Set α → ℝ}
    (hmono : Monotone f) (hsub : TauCeti.IsSubmodular f) : IsSetSubmodularOn f M where
  monotoneOn _ _ _ _ hST := hmono hST
  diminishingReturnsOn S T _ _ hST a _ _ := by
    by_cases haT : a ∈ T
    · have h1 : insert a T = T := Set.insert_eq_of_mem haT
      have h2 : f S ≤ f (insert a S) := hmono (Set.subset_insert a S)
      rw [h1]
      linarith
    · have haS : a ∉ S := fun h ↦ haT (hST h)
      have hsup : insert a S ∪ T = insert a T := by
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl (fun hx ↦ Or.inr (hST hx))) Or.inr,
          fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr⟩
      have hinf : insert a S ∩ T = S := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hx ↦ (haT (hx ▸ h2)).elim) id,
          fun hx ↦ ⟨Or.inr hx, hST hx⟩⟩
      have hle := hsub.apply (insert a S) T
      change f (insert a S ∪ T) + f (insert a S ∩ T) ≤ f (insert a S) + f T at hle
      rw [hsup, hinf] at hle
      linarith

/-- Lift a finite-set function `f : Finset α → ℝ` to `Set α → ℝ` (returning `0` on infinite
sets). -/
@[nolint defsWithUnderscore]
noncomputable def liftFinsetFun (f : Finset α → ℝ) (S : Set α) : ℝ := by
  classical
  exact if h : S.Finite then f h.toFinset else 0

/-- On any finite set `S : Finset α`, `liftFinsetFun f (S : Set α) = f S`. -/
theorem liftFinsetFun_coe (f : Finset α → ℝ) (S : Finset α) :
    liftFinsetFun f (S : Set α) = f S := by
  classical
  simp [liftFinsetFun]

/-- Bridge from `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and `Monotone` on `Finset α → ℝ`
to `IsSetSubmodularOn` on any finite-rank matroid `M`. -/
theorem isSetSubmodularOn_liftFinsetFun [DecidableEq α] {M : Matroid α} [M.RankFinite]
    {f : Finset α → ℝ} (hmono : Monotone f)
    (hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular f) :
    IsSetSubmodularOn (liftFinsetFun f) M where
  monotoneOn S T hS hT hST := by
    classical
    have hSfin : S.Finite := hS.finite
    have hTfin : T.Finite := hT.finite
    simp only [liftFinsetFun, hSfin, hTfin, ↓reduceDIte]
    exact hmono (Set.Finite.toFinset_subset_toFinset.mpr hST)
  diminishingReturnsOn S T hS hT hST a hSa hTa := by
    classical
    have hSfin : S.Finite := hS.finite
    have hTfin : T.Finite := hT.finite
    have hSafin : (insert a S).Finite := hSa.finite
    have hTafin : (insert a T).Finite := hTa.finite
    simp only [liftFinsetFun, hSfin, hTfin, hSafin, hTafin, ↓reduceDIte]
    have h1 : hSafin.toFinset = insert a hSfin.toFinset := by
      ext x; simp
    have h2 : hTafin.toFinset = insert a hTfin.toFinset := by
      ext x; simp
    rw [h1, h2]
    have hsubFin : hSfin.toFinset ⊆ hTfin.toFinset :=
      Set.Finite.toFinset_subset_toFinset.mpr hST
    exact hsub.marginalGain_le_of_monotone hmono a hsubFin

/-- The projection map `ψ : 𝒜* → Set α` sending a string to the set of its elements
(`main.tex:204`). -/
@[nolint defsWithUnderscore]
def stringToSet (A : List α) : Set α :=
  {x : α | x ∈ A}

/-- The string permutation set `StrP(S) = φ(S)` of all duplicate-free strings whose elements are
precisely `S` (`main.tex:202`). -/
@[nolint defsWithUnderscore]
def strPermSet (S : Set α) : Set (List α) :=
  {A : List α | A.Nodup ∧ stringToSet A = S}

/-- Membership characterization for `stringToSet`. -/
theorem mem_stringToSet_iff (A : List α) (x : α) : x ∈ stringToSet A ↔ x ∈ A := by
  rfl

/-- `stringToSet [] = ∅`. -/
theorem stringToSet_nil : stringToSet ([] : List α) = ∅ := by
  ext x; simp [stringToSet]

/-- Remark 5(1) (`main.tex:208`): if `A ≼ B`, then `ψ(A) ⊆ ψ(B)`. -/
theorem stringToSet_subset_of_prefix {A B : List α} (h : A <+: B) :
    stringToSet A ⊆ stringToSet B :=
  fun _ hx ↦ h.subset hx

/-- Remark 5(2) (`main.tex:209`): appending a single action `a` inserts `a` into `ψ(A)`. -/
theorem stringToSet_append_singleton (A : List α) (a : α) :
    stringToSet (A ++ [a]) = insert a (stringToSet A) := by
  ext x
  simp [stringToSet, or_comm]

/-- For a duplicate-free string `A`, `ψ(A)` is finite with `encard` equal to `A.length`. -/
theorem encard_stringToSet_of_nodup {A : List α} (hnd : A.Nodup) :
    (stringToSet A).encard = A.length := by
  classical
  have hset : stringToSet A = (A.toFinset : Set α) := by
    ext x; simp [stringToSet]
  rw [hset, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnd]

/-- For any finite set `S`, there exists a duplicate-free string `A` with `ψ(A) = S` and
`A.length = S.ncard`. -/
theorem exists_strPermSet_of_finite {S : Set α} (hS : S.Finite) :
    ∃ A : List α, A ∈ strPermSet S ∧ A.length = S.ncard := by
  classical
  refine ⟨hS.toFinset.toList, ⟨Finset.nodup_toList _, ?_⟩, ?_⟩
  · ext x; simp [stringToSet]
  · rw [Finset.length_toList, Set.ncard_eq_toFinset_card S hS]

/-- The string matroid `𝒜*_K(N, X) = ⋃_{S ∈ X} φ(S)` arising from a set matroid `M`
(`main.tex:202`). -/
@[nolint defsWithUnderscore]
def stringMatroidOfMatroid (M : Matroid α) : Set (List α) :=
  ⋃ (S : Set α) (_ : M.Indep S), strPermSet S

/-- Membership in `𝒜*_K(M)` holds iff `A` has no duplicate actions and `ψ(A)` is independent
in `M`. -/
theorem mem_stringMatroidOfMatroid_iff (M : Matroid α) (A : List α) :
    A ∈ stringMatroidOfMatroid M ↔ A.Nodup ∧ M.Indep (stringToSet A) := by
  constructor
  · rintro ⟨_, ⟨S, rfl⟩, ⟨_, ⟨hS, rfl⟩, hnd, hset⟩⟩
    exact ⟨hnd, hset.symm ▸ hS⟩
  · rintro ⟨hnd, hind⟩
    exact Set.mem_iUnion₂.mpr ⟨stringToSet A, hind, hnd, rfl⟩

/-- Feasibility of action `a` at `A` in `𝒜*_K(M)` for `A ∈ 𝒜*_K(M)` holds iff `a ∉ A` and
`insert a (ψ A)` is independent in `M`. -/
theorem isFeasible_stringMatroidOfMatroid_iff {M : Matroid α} {A : List α}
    (hA : A ∈ stringMatroidOfMatroid M) (a : α) :
    IsFeasible (stringMatroidOfMatroid M) A a ↔
      a ∉ A ∧ M.Indep (insert a (stringToSet A)) := by
  rw [isFeasible_iff, mem_stringMatroidOfMatroid_iff, stringToSet_append_singleton]
  have hnd : A.Nodup := ((mem_stringMatroidOfMatroid_iff M A).mp hA).1
  rw [List.nodup_append]
  constructor
  · rintro ⟨⟨_, _, hdisj⟩, hind⟩
    exact ⟨fun ha ↦ hdisj a ha a (List.mem_singleton_self a) rfl, hind⟩
  · rintro ⟨ha, hind⟩
    refine ⟨⟨hnd, List.nodup_singleton a, ?_⟩, hind⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    exact ha (hy ▸ hxy ▸ hx)

/-- Definition 3 (`main.tex:215-217`): the string extension `f̃(A) := f(ψ(A))` of a set function
`f : Set α → ℝ`. -/
@[nolint defsWithUnderscore]
def stringExtension (f : Set α → ℝ) (A : List α) : ℝ :=
  f (stringToSet A)

/-- Evaluation characterization of `stringExtension`. -/
theorem stringExtension_eq (f : Set α → ℝ) (A : List α) :
    stringExtension f A = f (stringToSet A) := by
  rfl

/-- When `f(∅) = 0`, its string extension satisfies `f̃([]) = 0`. -/
theorem stringExtension_nil {f : Set α → ℝ} (hf0 : f ∅ = 0) :
    stringExtension f [] = 0 := by
  rw [stringExtension_eq, stringToSet_nil, hf0]

/-- Remark 6 (`main.tex:219-221`): `f̃` depends only on the set of actions in the string, so it is
invariant under permutations. -/
theorem stringExtension_eq_of_perm (f : Set α → ℝ) {A B : List α} (h : A.Perm B) :
    stringExtension f A = stringExtension f B := by
  have hset : stringToSet A = stringToSet B := by
    ext x
    exact h.mem_iff
  simp [stringExtension, hset]

/-- Remark 6 (set-equality form): if `ψ(A) = ψ(B)`, then `f̃(A) = f̃(B)`. -/
theorem stringExtension_eq_of_stringToSet_eq (f : Set α → ℝ) {A B : List α}
    (h : stringToSet A = stringToSet B) :
    stringExtension f A = stringExtension f B := by
  simp [stringExtension, h]

/-- Lemma 1 (`main.tex:225-230`): if `M` is a finite rank `K` set matroid (`M.eRank = K`), then
`𝒜*_K(M)` is a finite rank `K` string matroid. -/
theorem isFiniteRankStringMatroid_ofMatroid (M : Matroid α) {K : ℕ} (hK : M.eRank = K) :
    IsFiniteRankStringMatroid (stringMatroidOfMatroid M) K where
  length_le A hA := by
    rcases (mem_stringMatroidOfMatroid_iff M A).mp hA with ⟨hnd, hind⟩
    have hle : (A.length : ℕ∞) ≤ K := by
      rw [← encard_stringToSet_of_nodup hnd, ← hK]
      exact hind.encard_le_eRank
    exact Nat.cast_le.mp hle
  prefix_closed A B hB hpref := by
    rcases (mem_stringMatroidOfMatroid_iff M B).mp hB with ⟨hnd, hind⟩
    exact (mem_stringMatroidOfMatroid_iff M A).mpr
      ⟨hpref.nodup hnd, hind.subset (stringToSet_subset_of_prefix hpref)⟩
  augment A B hA hB hlen := by
    rcases (mem_stringMatroidOfMatroid_iff M A).mp hA with ⟨hndA, hindA⟩
    rcases (mem_stringMatroidOfMatroid_iff M B).mp hB with ⟨hndB, hindB⟩
    have hlt : (stringToSet A).encard < (stringToSet B).encard := by
      rw [encard_stringToSet_of_nodup hndA, encard_stringToSet_of_nodup hndB]
      exact_mod_cast (by omega : A.length < B.length)
    rcases hindA.exists_insert_of_encard_lt hindB hlt with ⟨j, ⟨hjB, hjA⟩, hinsert⟩
    refine ⟨j, hjB, (mem_stringMatroidOfMatroid_iff M (A ++ [j])).mpr ?_⟩
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hndA, List.nodup_singleton j, fun x hx y hy ↦ by
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun hxy ↦ hjA (hxy ▸ hx)⟩
    · rw [stringToSet_append_singleton]
      exact hinsert
  exists_basis := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBcard : B.encard = K := hK ▸ hB.encard_eq_eRank
    have hBfin : B.Finite := Set.finite_of_encard_le_coe hBcard.le
    rcases exists_strPermSet_of_finite hBfin with ⟨L, ⟨hnd, hset⟩, hLlen⟩
    refine ⟨L, (mem_stringMatroidOfMatroid_iff M L).mpr ⟨hnd, hset.symm ▸ hB.indep⟩, ?_⟩
    have hncard : B.ncard = K := by
      rw [← Nat.cast_inj (R := ℕ∞), hBfin.cast_ncard_eq, hBcard]
    omega

/-- Lemma 2 (`main.tex:233-246`): if `f` is a set submodular function on a set matroid `M`, then
its string extension `f̃` is string submodular on `𝒜*_K(M)`. -/
theorem isStringSubmodularOn_stringExtension {M : Matroid α} {f : Set α → ℝ}
    (hf : IsSetSubmodularOn f M) :
    IsStringSubmodularOn (stringExtension f) (stringMatroidOfMatroid M) where
  forwardMonotone := (isForwardMonotoneOn_iff _ _).mpr fun A B hA hB hpref ↦ by
    have hindA := ((mem_stringMatroidOfMatroid_iff M A).mp hA).2
    have hindB := ((mem_stringMatroidOfMatroid_iff M B).mp hB).2
    exact hf.monotoneOn hindA hindB (stringToSet_subset_of_prefix hpref)
  diminishingReturns := (hasDiminishingReturnsOn_iff _ _).mpr fun A B hA hB hpref a haA haB ↦ by
    have hindA := ((mem_stringMatroidOfMatroid_iff M A).mp hA).2
    have hindB := ((mem_stringMatroidOfMatroid_iff M B).mp hB).2
    have hindAa := ((isFeasible_stringMatroidOfMatroid_iff hA a).mp haA).2
    have hindBa := ((isFeasible_stringMatroidOfMatroid_iff hB a).mp haB).2
    rw [discreteDeriv_eq_sub, discreteDeriv_eq_sub,
      stringExtension_eq, stringExtension_eq, stringExtension_eq, stringExtension_eq,
      stringToSet_append_singleton, stringToSet_append_singleton]
    exact hf.diminishingReturnsOn hindA hindB (stringToSet_subset_of_prefix hpref) a hindAa hindBa

/-- Any string of length `K` in `𝒜*_K(M)` (where `M.eRank = K`) projects via `ψ` to a basis of
`M`. -/
theorem isBase_stringToSet_of_length_eq {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    {A : List α} (hA : A ∈ stringMatroidOfMatroid M) (hAlen : A.length = K) :
    M.IsBase (stringToSet A) := by
  rcases (mem_stringMatroidOfMatroid_iff M A).mp hA with ⟨hnd, hind⟩
  have hfin : (stringToSet A).Finite :=
    Set.finite_of_encard_le_coe (k := K) (by rw [encard_stringToSet_of_nodup hnd, hAlen])
  refine hind.isBase_of_eRk_ge hfin ?_
  rw [hind.eRk_eq_encard, encard_stringToSet_of_nodup hnd, hAlen, hK]

/-- Basis-ordering half of Lemma 3 (`main.tex:326-333`): given any basis string `G` of length `K`
in `𝒜*_K(M)` and any basis `Ω` of `M`, there is a duplicate-free ordering `O` of `Ω` such that
`G.take i ++ [O[i]] ∈ 𝒜*_K(M)` for every `i < K`, and whenever `O[i] ∈ ψ(G) ∩ Ω` we have
`O[i] = G[i]`. Proved via Brualdi's basis-exchange bijection from
`PaperLib.Combinatorics.Matroid.BasisExchange`. -/
theorem exists_basis_ordering_of_isBase {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    {G : List α} (hG : G ∈ stringMatroidOfMatroid M) (hGlen : G.length = K)
    {Ω : Set α} (hΩ : M.IsBase Ω) :
    ∃ O : List α, ∃ hOlen : O.length = K,
      O ∈ stringMatroidOfMatroid M ∧
      stringToSet O = Ω ∧
      ComponentFeasibleAlong (stringMatroidOfMatroid M) G O K ∧
      ∀ (i : Fin K), O[i.1]'(hOlen.symm ▸ i.2) ∈ stringToSet G ∩ Ω →
        O[i.1]'(hOlen.symm ▸ i.2) = G[i.1]'(hGlen.symm ▸ i.2) := by
  classical
  have hGbase : M.IsBase (stringToSet G) := isBase_stringToSet_of_length_eq hK hG hGlen
  have hGnd : G.Nodup := ((mem_stringMatroidOfMatroid_iff M G).mp hG).1
  have hGfin : (stringToSet G).Finite :=
    Set.finite_of_encard_le_coe (k := K) (by rw [encard_stringToSet_of_nodup hGnd, hGlen])
  obtain ⟨φ, hφ⟩ :=
    Matroid.IsBase.exists_exchange_equiv hGbase hΩ (hGfin.sdiff)
  let ord : Fin K → α := fun i ↦
    if h : G[i.1]'(hGlen.symm ▸ i.2) ∈ Ω then
      G[i.1]'(hGlen.symm ▸ i.2)
    else
      (φ ⟨G[i.1]'(hGlen.symm ▸ i.2), List.getElem_mem _, h⟩ : α)
  let O : List α := List.ofFn ord
  have hOlen : O.length = K := List.length_ofFn
  have hOget : ∀ i : Fin K, O[i.1]'(hOlen.symm ▸ i.2) = ord i := fun i ↦ List.getElem_ofFn _
  have hG_inj : Function.Injective (fun i : Fin K ↦ G[i.1]'(hGlen.symm ▸ i.2)) := by
    intro i j hij
    have hval : i.1 = j.1 := (List.Nodup.getElem_inj_iff hGnd).mp hij
    exact Fin.ext hval
  have hord_inj : Function.Injective ord := by
    intro i j hij
    by_cases hi : G[i.1]'(hGlen.symm ▸ i.2) ∈ Ω <;>
    by_cases hj : G[j.1]'(hGlen.symm ▸ j.2) ∈ Ω
    · simp only [ord, hi, hj, ↓reduceDIte] at hij
      exact hG_inj hij
    · simp only [ord, hi, hj, ↓reduceDIte] at hij
      have hnotG :
          (φ ⟨G[j.1]'(hGlen.symm ▸ j.2), List.getElem_mem _, hj⟩ : α) ∉ stringToSet G :=
        (φ ⟨G[j.1]'(hGlen.symm ▸ j.2), List.getElem_mem _, hj⟩).2.2
      exact (hnotG (hij ▸ List.getElem_mem _)).elim
    · simp only [ord, hi, hj, ↓reduceDIte] at hij
      have hnotG :
          (φ ⟨G[i.1]'(hGlen.symm ▸ i.2), List.getElem_mem _, hi⟩ : α) ∉ stringToSet G :=
        (φ ⟨G[i.1]'(hGlen.symm ▸ i.2), List.getElem_mem _, hi⟩).2.2
      exact (hnotG (hij.symm ▸ List.getElem_mem _)).elim
    · simp only [ord, hi, hj, ↓reduceDIte] at hij
      have hsub :
          (⟨G[i.1]'(hGlen.symm ▸ i.2), List.getElem_mem _, hi⟩ : ↑(stringToSet G \ Ω)) =
          ⟨G[j.1]'(hGlen.symm ▸ j.2), List.getElem_mem _, hj⟩ :=
        φ.injective (Subtype.ext hij)
      exact hG_inj (congrArg Subtype.val hsub)
  have hOnd : O.Nodup := List.nodup_ofFn.mpr hord_inj
  have hOset : stringToSet O = Ω := by
    ext y
    constructor
    · intro hy
      rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
      by_cases hi : G[i.1]'(hGlen.symm ▸ i.2) ∈ Ω
      · simp [ord, hi]
      · simp only [ord, hi, ↓reduceDIte]
        exact (φ ⟨G[i.1]'(hGlen.symm ▸ i.2), List.getElem_mem _, hi⟩).2.1
    · intro hyΩ
      by_cases hyG : y ∈ stringToSet G
      · rcases List.mem_iff_getElem.mp hyG with ⟨k, hk, rfl⟩
        have hk' : k < K := hGlen ▸ hk
        refine List.mem_ofFn.mpr ⟨⟨k, hk'⟩, ?_⟩
        simp [ord, hyΩ]
      · let xSub : ↑(stringToSet G \ Ω) := φ.symm ⟨y, hyΩ, hyG⟩
        rcases List.mem_iff_getElem.mp xSub.2.1 with ⟨k, hk, hkx⟩
        have hk' : k < K := hGlen ▸ hk
        have hk_notΩ : G[k]'hk ∉ Ω := hkx ▸ xSub.2.2
        refine List.mem_ofFn.mpr ⟨⟨k, hk'⟩, ?_⟩
        have hsub_eq :
            (⟨G[k]'hk, List.getElem_mem _, hk_notΩ⟩ : ↑(stringToSet G \ Ω)) = xSub :=
          Subtype.ext hkx
        simp only [ord, hk_notΩ, ↓reduceDIte]
        rw [hsub_eq]
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hyΩ, hyG⟩)
  have hOmem : O ∈ stringMatroidOfMatroid M :=
    (mem_stringMatroidOfMatroid_iff M O).mpr ⟨hOnd, hOset.symm ▸ hΩ.indep⟩
  have hcomp : ComponentFeasibleAlong (stringMatroidOfMatroid M) G O K := by
    refine ⟨hGlen, hOlen, ?_, ?_⟩
    · intro i
      refine (mem_stringMatroidOfMatroid_iff M _).mpr ⟨List.nodup_singleton _, ?_⟩
      have hsub : stringToSet [O[i.1]'(hOlen.symm ▸ i.2)] ⊆ Ω := by
        intro x hx
        have hxe : x = O[i.1]'(hOlen.symm ▸ i.2) := by simpa [stringToSet] using hx
        rw [hxe, ← hOset]
        exact List.getElem_mem _
      exact hΩ.indep.subset hsub
    · intro i
      have htake_mem : G.take i.1 ∈ stringMatroidOfMatroid M :=
        (isFiniteRankStringMatroid_ofMatroid M hK).take_mem hG i.1
      rw [isFeasible_stringMatroidOfMatroid_iff htake_mem, hOget i]
      by_cases hi : G[i.1]'(hGlen.symm ▸ i.2) ∈ Ω
      · simp only [ord, hi, ↓reduceDIte]
        refine ⟨?_, ?_⟩
        · intro hmem
          rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hj_eq⟩
          have hj_lt : j < i.1 := by
            have := List.length_take (i := i.1) (l := G)
            omega
          have hget_take : (G.take i.1)[j]'hj = G[j]'(by omega) := List.getElem_take
          rw [hget_take] at hj_eq
          have heq : j = i.1 := (List.Nodup.getElem_inj_iff hGnd).mp hj_eq
          omega
        · refine hGbase.indep.subset ?_
          intro x hx
          rcases hx with rfl | hx
          · exact List.getElem_mem _
          · exact (List.take_prefix i.1 G).subset hx
      · simp only [ord, hi, ↓reduceDIte]
        let gx : ↑(stringToSet G \ Ω) := ⟨G[i.1]'(hGlen.symm ▸ i.2), List.getElem_mem _, hi⟩
        have hnotG : (φ gx : α) ∉ stringToSet G := (φ gx).2.2
        refine ⟨fun hmem ↦ hnotG ((List.take_prefix i.1 G).subset hmem), ?_⟩
        have hbase_exch :
            M.IsBase (insert (φ gx : α) (stringToSet G \ {G[i.1]'(hGlen.symm ▸ i.2)})) :=
          hφ gx
        refine hbase_exch.indep.subset ?_
        intro x hx
        rcases hx with rfl | hx
        · exact Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ ⟨(List.take_prefix i.1 G).subset hx, ?_⟩
          intro hxe
          have hmem : G[i.1]'(hGlen.symm ▸ i.2) ∈ G.take i.1 := hxe ▸ hx
          rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hj_eq⟩
          have hj_lt : j < i.1 := by
            have := List.length_take (i := i.1) (l := G)
            omega
          have hget_take : (G.take i.1)[j]'hj = G[j]'(by omega) := List.getElem_take
          rw [hget_take] at hj_eq
          have heq : j = i.1 := (List.Nodup.getElem_inj_iff hGnd).mp hj_eq
          omega
  refine ⟨O, hOlen, hOmem, hOset, hcomp, ?_⟩
  intro i hi_inter
  have hget := hOget i
  rw [hget] at hi_inter ⊢
  by_cases hi : G[i.1]'(hGlen.symm ▸ i.2) ∈ Ω
  · simp [ord, hi]
  · simp only [ord, hi, ↓reduceDIte] at hi_inter
    exact ((φ ⟨G[i.1]'(hGlen.symm ▸ i.2), List.getElem_mem _, hi⟩).2.2 hi_inter.1).elim

/-- Lemma 3 (`main.tex:328-333`, Conforti–Cornuéjols 1984): for any finite rank `K` set matroid `M`,
greedy basis string `G` of `f̃` on `𝒜*_K(M)`, and any basis `Ω` of `M`, the elements of `Ω` can be
ordered as a duplicate-free string `O` such that `O` satisfies Remark 2 along `G`,
`ρ_{O[i]}(G.take i) ≤ ρ_{G[i]}(G.take i)` for all `i < K`, and `O[i] = G[i]` whenever
`O[i] ∈ ψ(G) ∩ Ω`. -/
theorem exists_basis_ordering_greedy {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    {f : Set α → ℝ} {G : List α}
    (hG : IsGreedyString (stringMatroidOfMatroid M) (stringExtension f) G K)
    {Ω : Set α} (hΩ : M.IsBase Ω) :
    ∃ O : List α, ∃ hOlen : O.length = K,
      O ∈ stringMatroidOfMatroid M ∧
      stringToSet O = Ω ∧
      ComponentFeasibleAlong (stringMatroidOfMatroid M) G O K ∧
      (∀ i : Fin K,
        discreteDeriv (stringExtension f) (G.take i.1) (O[i.1]'(hOlen.symm ▸ i.2)) ≤
          discreteDeriv (stringExtension f) (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2))) ∧
      (∀ i : Fin K,
        O[i.1]'(hOlen.symm ▸ i.2) ∈ stringToSet G ∩ Ω →
          O[i.1]'(hOlen.symm ▸ i.2) = G[i.1]'(hG.length_eq.symm ▸ i.2)) := by
  rcases exists_basis_ordering_of_isBase hK hG.mem hG.length_eq hΩ with
    ⟨O, hOlen, hOmem, hOset, hcomp, hfix⟩
  exact ⟨O, hOlen, hOmem, hOset, hcomp,
    fun i ↦ hG.discreteDeriv_le i (hcomp.feasible_at_greedy i), hfix⟩

/-- Any finite-ground-set matroid `M` of finite rank `K` produces a finite string matroid
`𝒜*_K(M)`. -/
theorem finite_stringMatroidOfMatroid {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    (hfin : M.E.Finite) : (stringMatroidOfMatroid M).Finite := by
  have hsub : stringMatroidOfMatroid M ⊆
      (fun l : List M.E ↦ l.map Subtype.val) '' uniformStringMatroid M.E K := by
    intro A hA
    have hlen : A.length ≤ K := (isFiniteRankStringMatroid_ofMatroid M hK).length_le hA
    have hind : M.Indep (stringToSet A) := ((mem_stringMatroidOfMatroid_iff M A).mp hA).2
    have hmemE : ∀ x ∈ A, x ∈ M.E := fun x hx ↦ hind.subset_ground hx
    refine ⟨A.attach.map (fun x ↦ ⟨x.1, hmemE x.1 x.2⟩), ?_, ?_⟩
    · rw [mem_uniformStringMatroid_iff]
      simpa using hlen
    · simp
  have : Finite M.E := hfin.to_subtype
  exact ((finite_uniformStringMatroid (α := M.E) K).image _).subset hsub

end Papers.arxiv_2308_15758
