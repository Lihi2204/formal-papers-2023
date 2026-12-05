module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Simple proofs for lattice
   coverings and sparse tensors", arXiv:2311.03344, https://arxiv.org/abs/2311.03344v1, DOI:
   https://doi.org/10.1016/j.ejc.2024.103975. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SliceRank.Covering
public import Papers.arxiv_2311_03344.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Independent Subsets and Linear Coordinate Restrictions

This module formalizes $M$-independent subsets of finite lattice sets, the $M$-independence
number, the linear coordinate-restriction theorem, the probabilistic off-diagonal coordinate
restriction lemma, and the off-diagonal covering-number restriction theorem.

## Main declarations

- `Papers.arxiv_2311_03344.IsFamilyIndependent` and
  `Papers.arxiv_2311_03344.familyIndependenceNumber`: $M$-independence (no two distinct points
  share an $M$-subspace) and the maximum size of an $M$-independent subset, together with
  `coveringNumber_eq_card_of_isFamilyIndependent`.
- `Papers.arxiv_2311_03344.coveringNumber_le_card_mul_familyIndependenceNumber`: repaired lower
  bound $\mathrm{coveringNumber}(M, A) \le |M| \cdot I_M(A)$ on the $M$-independence number.
- `Papers.arxiv_2311_03344.exists_counterexample_lemma_3_1_literal`: explicit counterexample on
  $\mathrm{Fin}\ 2 \to \mathrm{Fin}\ 2$ showing that $I_M(A) \ge |A| / |M|$ fails in general.
- `Papers.arxiv_2311_03344.exists_boxRestrict_coveringNumber_ge`: existence of coordinate sets
  $X_i$ of cardinality at most $l$ with $\mathrm{coveringNumber}(M, A(X)) \ge l$ whenever
  $\mathrm{coveringNumber}(M, A) \ge |M| l$.
- `Papers.arxiv_2311_03344.offDiagonalSet`,
  `Papers.arxiv_2311_03344.exists_pairwiseDisjoint_card_boxRestrict_ge`, and
  `Papers.arxiv_2311_03344.exists_pairwiseDisjoint_boxRestrict_coveringNumber_ge`: the diagonal
  collision set $E$, existence of pairwise-disjoint coordinate sets $X_i$ capturing at least a
  $d^{-d}$ fraction of $A \setminus E$, and the linear off-diagonal restriction theorem.

## Source correspondence

Sections 2.3 and 3 of `main.tex` (`arXiv:2311.03344v1`):

- :
  `Papers.arxiv_2311_03344.IsFamilyIndependent`,
  `Papers.arxiv_2311_03344.familyIndependenceNumber`,
  `Papers.arxiv_2311_03344.coveringNumber_eq_card_of_isFamilyIndependent`,
  `Papers.arxiv_2311_03344.coveringNumber_le_card_mul_familyIndependenceNumber`,
  `Papers.arxiv_2311_03344.exists_counterexample_lemma_3_1_literal`.
- :
  `Papers.arxiv_2311_03344.exists_boxRestrict_coveringNumber_ge`.
- :
  `Papers.arxiv_2311_03344.offDiagonalSet`,
  `Papers.arxiv_2311_03344.exists_pairwiseDisjoint_card_boxRestrict_ge`.
- :
  `Papers.arxiv_2311_03344.exists_pairwiseDisjoint_boxRestrict_coveringNumber_ge`.

## Formalization Notes

- In  (`arXiv:2311.03344v1`,
  Section 3.1), the conclusion is written $I_M(A) \ge |A|/|M|$, whereas the proof establishes
  $I_M(A) \ge \mathrm{Mc}(A)/|M|$ (i.e. $\mathrm{Mc}(A) \le |M| \cdot I_M(A)$). When $A$ is a
  line of size $2$ in $[2] \times [2]$ and $M = \{\{2\}\}$, we have $\mathrm{Mc}(A) = 1 \ge l = 1$
  and $I_M(A) = 1 < 2 = |A|/|M|$. Both the repaired bound and the counterexample are formalized
  below.
-/

@[expose] public section

namespace Papers.arxiv_2311_03344

open PaperLib.Combinatorics

/-! ### $M$-Independent Subsets and $M$-Independence Number -/

section FamilyIndependence

variable {ι : Type*} {α : ι → Type*}

/-- A finite subset $A \subseteq \prod_{i \in \iota} \alpha_i$ is **$M$-independent** if no two
distinct elements $x, y \in A$ are contained in a common $M$-subspace. -/
def IsFamilyIndependent (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ S, IsFamilySubspace M S → ¬ (x ∈ S ∧ y ∈ S)

/-- Definitional unfolding of `IsFamilyIndependent`. -/
lemma isFamilyIndependent_def (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) :
    IsFamilyIndependent M A =
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ S, IsFamilySubspace M S → ¬ (x ∈ S ∧ y ∈ S)) := rfl

@[simp, grind =]
lemma isFamilyIndependent_iff (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) :
    IsFamilyIndependent M A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ S, IsFamilySubspace M S → ¬ (x ∈ S ∧ y ∈ S) := Iff.rfl

/-- Subsets preserve `IsFamilyIndependent`. -/
lemma IsFamilyIndependent.subset {M : Finset (Finset ι)} {A₁ A₂ : Finset (∀ i, α i)}
    (h : IsFamilyIndependent M A₂) (hsub : A₁ ⊆ A₂) : IsFamilyIndependent M A₁ :=
  fun x hx y hy hxy S hS ↦ h x (hsub hx) y (hsub hy) hxy S hS

lemma isFamilyIndependent_empty (M : Finset (Finset ι)) :
    IsFamilyIndependent (α := α) M ∅ :=
  fun _ hx ↦ (Finset.notMem_empty _ hx).elim

lemma isFamilyIndependent_singleton (M : Finset (Finset ι)) (x : ∀ i, α i) :
    IsFamilyIndependent M {x} := by
  intro a ha b hb hab
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
  exact (hab rfl).elim

/-- The **$M$-independence number** $I_M(A)$ of a finite subset
$A \subseteq \prod_{i \in \iota} \alpha_i$, defined as the largest cardinality of an
$M$-independent subset $A' \subseteq A$. -/
noncomputable def familyIndependenceNumber (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) : ℕ :=
  sSup {k : ℕ | ∃ A' ⊆ A, IsFamilyIndependent M A' ∧ A'.card = k}

/-- Definitional unfolding of `familyIndependenceNumber`. -/
lemma familyIndependenceNumber_def (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) :
    familyIndependenceNumber M A =
      sSup {k : ℕ | ∃ A' ⊆ A, IsFamilyIndependent M A' ∧ A'.card = k} := rfl

private lemma familyIndependenceSet_nonempty (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) :
    {k : ℕ | ∃ A' ⊆ A, IsFamilyIndependent M A' ∧ A'.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset A, isFamilyIndependent_empty M, Finset.card_empty⟩

private lemma familyIndependenceSet_bddAbove (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) :
    BddAbove {k : ℕ | ∃ A' ⊆ A, IsFamilyIndependent M A' ∧ A'.card = k} :=
  ⟨A.card, fun _ ⟨_, hsub, _, hcard⟩ ↦ hcard ▸ Finset.card_le_card hsub⟩

/-- There exists an $M$-independent subset $A' \subseteq A$ attaining
`familyIndependenceNumber M A`. -/
lemma exists_subset_isFamilyIndependent_card_eq (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) :
    ∃ A' ⊆ A, IsFamilyIndependent M A' ∧ A'.card = familyIndependenceNumber M A :=
  Nat.sSup_mem (familyIndependenceSet_nonempty M A) (familyIndependenceSet_bddAbove M A)

/-- Any $M$-independent subset $A' \subseteq A$ has cardinality at most
`familyIndependenceNumber M A`. -/
lemma IsFamilyIndependent.card_le_familyIndependenceNumber {M : Finset (Finset ι)}
    {A A' : Finset (∀ i, α i)} (hsub : A' ⊆ A) (hind : IsFamilyIndependent M A') :
    A'.card ≤ familyIndependenceNumber M A :=
  le_csSup (familyIndependenceSet_bddAbove M A) ⟨A', hsub, hind, rfl⟩

/-- Any $M$-independent subset $A$ has $M$-covering number equal to $|A|$. -/
theorem coveringNumber_eq_card_of_isFamilyIndependent [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty)
    {A : Finset (∀ i, α i)} (hind : IsFamilyIndependent M A) :
    coveringNumber M A = A.card := by
  apply le_antisymm (coveringNumber_le_card hM A)
  set k := coveringNumber M A
  obtain ⟨S, hS, hcov⟩ := (hasCoveringNumberLe_iff M A k).mp
    (hasCoveringNumberLe_coveringNumber hM A)
  let f : {x // x ∈ A} → Fin k := fun x ↦ (hcov x.1 x.2).choose
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hxy' : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hne
    have hxS : x.1 ∈ S (f x) := (hcov x.1 x.2).choose_spec
    have hyS : y.1 ∈ S (f x) := hxy ▸ (hcov y.1 y.2).choose_spec
    exact hind x.1 x.2 y.1 y.2 hxy' (S (f x)) (hS (f x)) ⟨hxS, hyS⟩
  calc
    A.card = Fintype.card {x // x ∈ A} := (Fintype.card_coe A).symm
    _ ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective f hinj
    _ = k := Fintype.card_fin k

end FamilyIndependence

/-! ### Repaired Lower Bound on $M$-Independence Number and Counterexample -/

section IndependenceBound

variable {ι : Type*} {α : ι → Type*}

/-- Every finite lattice subset $A$ satisfies $\mathrm{coveringNumber}(M, A) \le |M| \cdot I_M(A)$.
In particular, if $\mathrm{coveringNumber}(M, A) \ge |M| l$, then $I_M(A) \ge l$. -/
theorem coveringNumber_le_card_mul_familyIndependenceNumber [Finite ι] [∀ i, Finite (α i)]
    {M : Finset (Finset ι)} (hM : M.Nonempty) (A : Finset (∀ i, α i)) :
    coveringNumber M A ≤ M.card * familyIndependenceNumber M A := by
  classical
  obtain ⟨A', hA'A, hind, hcardA'⟩ := exists_subset_isFamilyIndependent_card_eq M A
  have hcov_pt : ∀ x ∈ A, ∃ B ∈ M, ∃ u ∈ A', x ∈ boxSubspace B u := by
    intro x hxA
    by_cases hxA' : x ∈ A'
    · obtain ⟨B, hBM⟩ := hM
      exact ⟨B, hBM, x, hxA', self_mem_boxSubspace B x⟩
    · have hnot : ¬ IsFamilyIndependent M (insert x A') := by
        intro hind'
        have hsub : insert x A' ⊆ A := Finset.insert_subset_iff.mpr ⟨hxA, hA'A⟩
        have hle := hind'.card_le_familyIndependenceNumber hsub
        rw [Finset.card_insert_of_notMem hxA', hcardA'] at hle
        omega
      rw [isFamilyIndependent_iff] at hnot
      push Not at hnot
      obtain ⟨y, hy, z, hz, hyz, S, hSM, hyS, hzS⟩ := hnot
      obtain ⟨B, hBM, hBS⟩ := (isFamilySubspace_iff M S).mp hSM
      rcases Finset.mem_insert.mp hy with rfl | hyA'
      · rcases Finset.mem_insert.mp hz with rfl | hzA'
        · exact (hyz rfl).elim
        · refine ⟨B, hBM, z, hzA', ?_⟩
          rw [← hBS.eq_boxSubspace_of_mem hzS]
          exact hyS
      · rcases Finset.mem_insert.mp hz with rfl | hzA'
        · refine ⟨B, hBM, y, hyA', ?_⟩
          rw [← hBS.eq_boxSubspace_of_mem hyS]
          exact hzS
        · exact (hind y hyA' z hzA' hyz S hSM ⟨hyS, hzS⟩).elim
  let eM : Fin M.card ≃ {B // B ∈ M} := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let eA' : Fin A'.card ≃ {u // u ∈ A'} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe A')).symm
  let e : Fin (M.card * A'.card) ≃ Fin M.card × Fin A'.card := finProdFinEquiv.symm
  have hle : coveringNumber M A ≤ M.card * A'.card := by
    rw [coveringNumber_def]
    refine Nat.sInf_le ((hasCoveringNumberLe_iff M A (M.card * A'.card)).mpr
      ⟨fun r ↦ boxSubspace (eM (e r).1).1 (eA' (e r).2).1,
        fun r ↦ isFamilySubspace_boxSubspace (eM (e r).1).2 (eA' (e r).2).1, fun x hxA ↦ ?_⟩)
    obtain ⟨B, hBM, u, huA', hxS⟩ := hcov_pt x hxA
    let r : Fin (M.card * A'.card) := e.symm (eM.symm ⟨B, hBM⟩, eA'.symm ⟨u, huA'⟩)
    refine ⟨r, ?_⟩
    have her : e r = (eM.symm ⟨B, hBM⟩, eA'.symm ⟨u, huA'⟩) := e.apply_symm_apply _
    have hBval : (eM (e r).1).1 = B := by
      rw [her]
      simp
    have huval : (eA' (e r).2).1 = u := by
      rw [her]
      simp
    dsimp only
    rw [hBval, huval]
    exact hxS
  rwa [hcardA'] at hle

/-- Concrete counterexample on `Fin 2 → Fin 2` showing that `I_M(A) ≥ |A| / |M|` need not hold
under `1 ≤ coveringNumber M A`: taking `M = {{1}}` and `A` to be a line of `2` points gives
`coveringNumber M A = 1`, `M.card = 1`, `familyIndependenceNumber M A = 1`, and `A.card = 2`. -/
theorem exists_counterexample_lemma_3_1_literal :
    ∃ (M : Finset (Finset (Fin 2))) (A : Finset (Fin 2 → Fin 2)),
      M.Nonempty ∧
      1 ≤ coveringNumber M A ∧
      ¬ (A.card ≤ M.card * familyIndependenceNumber M A) := by
  let B₀ : Finset (Fin 2) := {1}
  let M : Finset (Finset (Fin 2)) := {B₀}
  let A : Finset (Fin 2 → Fin 2) := boxSubspace B₀ (fun _ : Fin 2 ↦ (0 : Fin 2))
  refine ⟨M, A, Finset.singleton_nonempty B₀, ?_, ?_⟩
  · by_contra hlt
    have hzero : coveringNumber M A = 0 := by omega
    rw [coveringNumber_eq_zero_iff (Finset.singleton_nonempty B₀)] at hzero
    exact (boxSubspace_nonempty B₀ _).ne_empty hzero
  · have hAcard : A.card = 2 := by
      simp [A, B₀, card_boxSubspace]
    have hMcard : M.card = 1 := Finset.card_singleton B₀
    have hind_le : familyIndependenceNumber M A ≤ 1 := by
      obtain ⟨A', hA'A, hind, hcardA'⟩ := exists_subset_isFamilyIndependent_card_eq M A
      rw [← hcardA']
      by_contra hgt
      have hgt1 : 1 < A'.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
      have hAM : IsFamilySubspace M A :=
        isFamilySubspace_boxSubspace (Finset.mem_singleton_self B₀) _
      exact hind x hx y hy hxy A hAM ⟨hA'A hx, hA'A hy⟩
    rw [hAcard, hMcard]
    omega

end IndependenceBound

/-! ### Linear Coordinate-Restriction Bound -/

section LinearBound

/-- If $d, l \ge 1$, $M$ is nonempty, and $\mathrm{coveringNumber}(M, A) \ge |M| l$, then there
exist coordinate subsets $X_i \subseteq \alpha_i$ each of size at most $l$ such that
$\mathrm{coveringNumber}(M, A(X)) \ge l$. -/
theorem exists_boxRestrict_coveringNumber_ge {d l : ℕ} {α : Fin d → Type*}
    (_hd : 1 ≤ d) (_hl : 1 ≤ l) [∀ i : Fin d, Finite (α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty)
    {A : Finset (∀ i : Fin d, α i)}
    (hcov : M.card * l ≤ coveringNumber M A) :
    ∃ X : ∀ i : Fin d, Finset (α i),
      (∀ i, (X i).card ≤ l) ∧ l ≤ coveringNumber M (boxRestrict A X) := by
  classical
  have hle_ind : l ≤ familyIndependenceNumber M A := by
    have hmul : M.card * l ≤ M.card * familyIndependenceNumber M A :=
      hcov.trans (coveringNumber_le_card_mul_familyIndependenceNumber hM A)
    exact Nat.le_of_mul_le_mul_left hmul hM.card_pos
  obtain ⟨A', hA'A, hind, hcardA'⟩ := exists_subset_isFamilyIndependent_card_eq M A
  obtain ⟨A'', hA''A', hcardA''⟩ := Finset.exists_subset_card_eq (hcardA' ▸ hle_ind)
  let X : ∀ i : Fin d, Finset (α i) := fun i ↦ A''.image fun x ↦ x i
  refine ⟨X, fun i ↦ ?_, ?_⟩
  · exact (Finset.card_image_le).trans (le_of_eq hcardA'')
  · have hA''_sub : A'' ⊆ boxRestrict A X := by
      intro x hx
      exact mem_boxRestrict_iff.mpr
        ⟨hA'A (hA''A' hx), fun i ↦ Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    have hcovA'' : coveringNumber M A'' = l :=
      (coveringNumber_eq_card_of_isFamilyIndependent hM (hind.subset hA''A')).trans hcardA''
    exact hcovA'' ▸ coveringNumber_mono hM hA''_sub

end LinearBound

/-! ### Off-Diagonal Set and Pairwise-Disjoint Coordinate Restrictions -/

section OffDiagonal

/-- The off-diagonal collision set $E \subseteq \prod_{i \in \mathrm{Fin}\ d} \mathrm{Fin}(n_i)$
consisting of tuples whose coordinates are not pairwise distinct. -/
noncomputable def offDiagonalSet {d : ℕ} (n : Fin d → ℕ) :
    Finset (∀ i : Fin d, Fin (n i)) := by
  classical
  exact Finset.univ.filter fun x ↦ ¬ Function.Injective fun i ↦ (x i).1

/-- Definitional unfolding of `offDiagonalSet`. -/
lemma offDiagonalSet_def {d : ℕ} (n : Fin d → ℕ) :
    offDiagonalSet n = by
      classical
      exact Finset.univ.filter fun x ↦ ¬ Function.Injective fun i ↦ (x i).1 := rfl

@[simp, grind =]
lemma mem_offDiagonalSet_iff {d : ℕ} {n : Fin d → ℕ} {x : ∀ i : Fin d, Fin (n i)} :
    x ∈ offDiagonalSet n ↔ ¬ Function.Injective fun i ↦ (x i).1 := by
  classical
  simp [offDiagonalSet_def]

private lemma card_mul_card_coloring_agree {d N : ℕ} (f : Fin d → Fin N)
    (hf : Function.Injective f) :
    d ^ d * Fintype.card {c : Fin N → Fin d // ∀ i : Fin d, c (f i) = i} =
      Fintype.card (Fin N → Fin d) := by
  classical
  let S : Finset (Fin N) := Finset.univ.image f
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hdN : d ≤ N := by
    simpa using Fintype.card_le_of_injective f hf
  let e : {c : Fin N → Fin d // ∀ i : Fin d, c (f i) = i} ≃ ({k : Fin N // k ∉ S} → Fin d) :=
    { toFun := fun c k ↦ c.1 k.1
      invFun := fun g ↦
        ⟨fun k ↦ if hk : k ∈ S then (Finset.mem_image.mp hk).choose else g ⟨k, hk⟩,
          fun i ↦ by
            have hk : f i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
            simp only [hk, ↓reduceDIte]
            exact hf (Finset.mem_image.mp hk).choose_spec.2⟩
      left_inv := fun c ↦ Subtype.ext <| funext fun k ↦ by
        by_cases hk : k ∈ S
        · simp only [hk, ↓reduceDIte]
          have hspec := (Finset.mem_image.mp hk).choose_spec
          exact (c.2 _).symm.trans (congr_arg c.1 hspec.2)
        · simp only [hk, ↓reduceDIte]
      right_inv := fun g ↦ funext fun ⟨k, hk⟩ ↦ by simp only [hk, ↓reduceDIte] }
  have hcard_eq : Fintype.card {c : Fin N → Fin d // ∀ i : Fin d, c (f i) = i} = d ^ (N - d) := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl (· ∈ S), Fintype.card_coe, Fintype.card_fin, hScard]
  rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, ← pow_add, Nat.add_sub_of_le hdN,
    Fintype.card_fin]

/-- Probabilistic coordinate-restriction bound: for any $d \ge 1$ and finite subset
$A \subseteq \prod_{i} \mathrm{Fin}(n_i)$, there exist coordinate subsets $X_i$ with pairwise
disjoint value images such that $|A \setminus E| \le d^d |A(X)|$. -/
theorem exists_pairwiseDisjoint_card_boxRestrict_ge {d : ℕ} {n : Fin d → ℕ}
    (hd : 1 ≤ d) (_hn : ∀ i, 0 < n i)
    (A : Finset (∀ i : Fin d, Fin (n i))) :
    ∃ X : ∀ i : Fin d, Finset (Fin (n i)),
      (Pairwise fun i j ↦ Disjoint ((X i).image Fin.val) ((X j).image Fin.val)) ∧
      (A \ offDiagonalSet n).card ≤ d ^ d * (boxRestrict A X).card := by
  classical
  let N : ℕ := Finset.univ.sup n
  let Ω : Finset (Fin N → Fin d) := Finset.univ
  have hNbound : ∀ (i : Fin d) (a : Fin (n i)), a.1 < N := fun i a ↦
    Nat.lt_of_lt_of_le a.2 (Finset.le_sup (Finset.mem_univ i))
  let X : (Fin N → Fin d) → ∀ i : Fin d, Finset (Fin (n i)) := fun c i ↦
    Finset.univ.filter fun a : Fin (n i) ↦ c ⟨a.1, hNbound i a⟩ = i
  have hdisj : ∀ c : Fin N → Fin d,
      Pairwise fun i j ↦ Disjoint ((X c i).image Fin.val) ((X c j).image Fin.val) := by
    intro c i j hij
    rw [Finset.disjoint_left]
    intro m hmi hmj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmi
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmj
    have hca : c ⟨a.1, hNbound i a⟩ = i := (Finset.mem_filter.mp ha).2
    have hcb : c ⟨b.1, hNbound j b⟩ = j := (Finset.mem_filter.mp hb).2
    have heq : (⟨b.1, hNbound j b⟩ : Fin N) = ⟨a.1, hNbound i a⟩ := Fin.ext hba
    rw [heq, hca] at hcb
    exact hij hcb
  let A₀ : Finset (∀ i : Fin d, Fin (n i)) := A \ offDiagonalSet n
  have hmem_iff : ∀ (c : Fin N → Fin d) (x : ∀ i : Fin d, Fin (n i)),
      (∀ i, x i ∈ X c i) ↔ ∀ i, c ⟨(x i).1, hNbound i (x i)⟩ = i := by
    intro c x
    simp [X]
  have hterm : ∀ x ∈ A₀,
      d ^ d * (Ω.filter fun c ↦ ∀ i, x i ∈ X c i).card = Ω.card := by
    intro x hxA₀
    have hinj : Function.Injective fun i : Fin d ↦ (x i).1 := by
      have hnot := (Finset.mem_sdiff.mp hxA₀).2
      rw [mem_offDiagonalSet_iff, not_not] at hnot
      exact hnot
    let f : Fin d → Fin N := fun i ↦ ⟨(x i).1, hNbound i (x i)⟩
    have hfinj : Function.Injective f := fun i j hij ↦
      hinj (congr_arg Fin.val hij)
    have hfilter_eq : (Ω.filter fun c ↦ ∀ i, x i ∈ X c i).card =
        Fintype.card {c : Fin N → Fin d // ∀ i, c (f i) = i} := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun c ↦ ?_)
      simp only [hmem_iff, f]
    rw [hfilter_eq, card_mul_card_coloring_agree f hfinj]
    simp [Ω]
  have hsum :
      ∑ _c ∈ Ω, A₀.card ≤ ∑ c ∈ Ω, d ^ d * (boxRestrict A₀ (X c)).card := by
    have hcard_box : ∀ c ∈ Ω,
        (boxRestrict A₀ (X c)).card = ∑ x ∈ A₀, if (∀ i, x i ∈ X c i) then 1 else 0 := by
      intro c _
      rw [boxRestrict_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> rfl
    have hfilter_card : ∀ x ∈ A₀,
        (Ω.filter fun c ↦ ∀ i, x i ∈ X c i).card =
          ∑ c ∈ Ω, if (∀ i, x i ∈ X c i) then 1 else 0 := fun x _ ↦ Finset.card_filter _ Ω
    have hswap : ∑ c ∈ Ω, (boxRestrict A₀ (X c)).card =
        ∑ x ∈ A₀, (Ω.filter fun c ↦ ∀ i, x i ∈ X c i).card := by
      calc
        ∑ c ∈ Ω, (boxRestrict A₀ (X c)).card
          = ∑ c ∈ Ω, ∑ x ∈ A₀, if (∀ i, x i ∈ X c i) then 1 else 0 :=
            Finset.sum_congr rfl hcard_box
        _ = ∑ x ∈ A₀, ∑ c ∈ Ω, if (∀ i, x i ∈ X c i) then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ A₀, (Ω.filter fun c ↦ ∀ i, x i ∈ X c i).card :=
            Finset.sum_congr rfl fun x hx ↦ (hfilter_card x hx).symm
    refine le_of_eq ?_
    calc
      ∑ _c ∈ Ω, A₀.card = Ω.card * A₀.card := by simp
      _ = ∑ _x ∈ A₀, Ω.card := by simp [Nat.mul_comm]
      _ = ∑ x ∈ A₀, d ^ d * (Ω.filter fun c ↦ ∀ i, x i ∈ X c i).card :=
          Finset.sum_congr rfl fun x hx ↦ (hterm x hx).symm
      _ = d ^ d * ∑ x ∈ A₀, (Ω.filter fun c ↦ ∀ i, x i ∈ X c i).card :=
          (Finset.mul_sum _ _ _).symm
      _ = d ^ d * ∑ c ∈ Ω, (boxRestrict A₀ (X c)).card := by rw [hswap]
      _ = ∑ c ∈ Ω, d ^ d * (boxRestrict A₀ (X c)).card := Finset.mul_sum _ _ _
  have hΩne : Ω.Nonempty := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le hΩne hsum
  refine ⟨X c, hdisj c, hc.trans ?_⟩
  exact Nat.mul_le_mul_left _
    (Finset.card_le_card (boxRestrict_mono_left Finset.sdiff_subset (X c)))

/-- Off-diagonal linear coordinate-restriction theorem: if $d, l \ge 1$, $M$ is nonempty, and
$\mathrm{coveringNumber}(M, A \setminus E) \ge d^d |M| l$, then there exist pairwise-disjoint
coordinate subsets $X_i \subseteq \mathrm{Fin}(n_i)$ such that
$\mathrm{coveringNumber}(M, A(X)) \ge l$. -/
theorem exists_pairwiseDisjoint_boxRestrict_coveringNumber_ge {d l : ℕ} {n : Fin d → ℕ}
    (hd : 1 ≤ d) (_hl : 1 ≤ l) (hn : ∀ i, 0 < n i)
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty)
    {A : Finset (∀ i : Fin d, Fin (n i))}
    (hcov : d ^ d * M.card * l ≤ coveringNumber M (A \ offDiagonalSet n)) :
    ∃ X : ∀ i : Fin d, Finset (Fin (n i)),
      (Pairwise fun i j ↦ Disjoint ((X i).image Fin.val) ((X j).image Fin.val)) ∧
      l ≤ coveringNumber M (boxRestrict A X) := by
  classical
  have : ∀ i : Fin d, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  let A₀ : Finset (∀ i : Fin d, Fin (n i)) := A \ offDiagonalSet n
  have hle_ind : d ^ d * l ≤ familyIndependenceNumber M A₀ := by
    have hmul : M.card * (d ^ d * l) ≤ M.card * familyIndependenceNumber M A₀ := by
      calc
        M.card * (d ^ d * l) = d ^ d * (M.card * l) := (Nat.mul_left_comm (d ^ d) M.card l).symm
        _ = d ^ d * M.card * l := (Nat.mul_assoc (d ^ d) M.card l).symm
        _ ≤ coveringNumber M A₀ := hcov
        _ ≤ M.card * familyIndependenceNumber M A₀ :=
            coveringNumber_le_card_mul_familyIndependenceNumber hM A₀
    exact Nat.le_of_mul_le_mul_left hmul hM.card_pos
  obtain ⟨A', hA'A₀, hind, hcardA'⟩ := exists_subset_isFamilyIndependent_card_eq M A₀
  obtain ⟨A'', hA''A', hcardA''⟩ := Finset.exists_subset_card_eq (hcardA' ▸ hle_ind)
  have hA''_sdiff : A'' \ offDiagonalSet n = A'' := by
    ext x
    simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
    intro hxA''
    exact (Finset.mem_sdiff.mp (hA'A₀ (hA''A' hxA''))).2
  obtain ⟨X, hdisj, hcard_res⟩ := exists_pairwiseDisjoint_card_boxRestrict_ge hd hn A''
  rw [hA''_sdiff, hcardA''] at hcard_res
  have hd_pow_pos : 0 < d ^ d := Nat.pow_pos (by omega)
  have hl_le : l ≤ (boxRestrict A'' X).card := Nat.le_of_mul_le_mul_left hcard_res hd_pow_pos
  have hind_res : IsFamilyIndependent M (boxRestrict A'' X) :=
    (hind.subset hA''A').subset (boxRestrict_subset A'' X)
  have hcov_res : coveringNumber M (boxRestrict A'' X) = (boxRestrict A'' X).card :=
    coveringNumber_eq_card_of_isFamilyIndependent hM hind_res
  have hA''A : A'' ⊆ A := (hA''A'.trans hA'A₀).trans Finset.sdiff_subset
  refine ⟨X, hdisj, ?_⟩
  calc
    l ≤ (boxRestrict A'' X).card := hl_le
    _ = coveringNumber M (boxRestrict A'' X) := hcov_res.symm
    _ ≤ coveringNumber M (boxRestrict A X) :=
        coveringNumber_mono hM (boxRestrict_mono_left hA''A X)

end OffDiagonal

end Papers.arxiv_2311_03344
