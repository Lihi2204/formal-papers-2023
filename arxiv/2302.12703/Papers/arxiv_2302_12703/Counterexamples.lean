module

public import Papers.arxiv_2302_12703.Classification

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Herzog, Takayuki Hibi, "Reflexive
   polytopes and discrete polymatroids", arXiv:2302.12703 (v1), https://arxiv.org/abs/2302.12703v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12703/README.md.
-/

/-!
# Counterexamples Witnessing Statement Discrepancies

Constructs genuine discrete-polymatroid counterexamples demonstrating the two statement
discrepancies in Theorem  of `arXiv:2302.12703v1`, together with explicit
negated-claim disproof theorems and non-degenerate standing-hypothesis witnesses:

1. Both a 2-dimensional hypercube polymatroid `productTwoSquare` and a connected 3-dimensional
   discrete polymatroid `connectedThreeCounterexample` containing all canonical unit vectors have
   reflexive independence polytopes yet fail union closure on `insert ∅ (closedInseparable P)` at
   disjoint closed-inseparable singletons `{0}` and `{1}`.
2. For every discrete polymatroid `P`, `∅ ∉ closedInseparable P`, so no discrete polymatroid on
   `Fin 1` can literally satisfy `closedInseparable P = ⊤` for the bounded sublattice `⊤`.

## Main declarations

- `Papers.arxiv_2302_12703.productTwoSquare`,
  `Papers.arxiv_2302_12703.isDiscretePolymatroid_productTwoSquare`,
  `Papers.arxiv_2302_12703.productTwoSquare_counterexample`: 2-dimensional product polymatroid
  `{0, 1, 2}²` with reflexive independence polytope where `{0}, {1} ∈ closedInseparable` and
  `{0, 1} ∉ insert ∅ (closedInseparable)`.
- `Papers.arxiv_2302_12703.connectedThreePolymatroid`,
  `Papers.arxiv_2302_12703.connectedThreeCounterexample`,
  `Papers.arxiv_2302_12703.connectedThreeCounterexample_spec`: connected 3-dimensional discrete
  polymatroid containing all `unitVec 3 i` with reflexive independence polytope where
  `{0}, {1} ∈ closedInseparable` yet `{0, 1} ∉ insert ∅ (closedInseparable)`.
- `Papers.arxiv_2302_12703.not_forall_isBoundedSublattice_closedInseparable` and
  `Papers.arxiv_2302_12703.not_forall_isBoundedSublattice_closedInseparable_of_connected`:
  direct negated-claim refutations of Theorem `(a)` in general and under
  polymatroid connectedness.
- `Papers.arxiv_2302_12703.empty_notMem_closedInseparable`,
  `Papers.arxiv_2302_12703.not_eq_closedInseparable_top_one`, and
  `Papers.arxiv_2302_12703.not_exists_closedInseparable_eq_of_isBoundedSublattice`: `∅` is
  excluded from `closedInseparable P`, refuting literal equality `closedInseparable P = L` for any
  bounded sublattice `L`.
- `Papers.arxiv_2302_12703.exists_connected_reflexive_discretePolymatroid`,
  `Papers.arxiv_2302_12703.exists_nontrivial_boundedSublattice_reflexive`, and
  `Papers.arxiv_2302_12703.exists_nonreflexive_discretePolymatroid_unitVec`: non-degenerate
  joint-hypothesis witnesses for connected reflexive discrete polymatroids, nontrivial bounded
  sublattices realized by reflexive discrete polymatroids, and non-reflexive discrete polymatroids
  containing all canonical unit vectors.

## Source correspondence

- `main.tex` (`arXiv:2302.12703v1`, Section 1, Theorem
   parts `(a)` and `(b)` at lines 302–307 and lines 353–357).

## Formalization Notes

- Provides the formal counterexample witnesses documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_12703

open Set Finset Function

section ErrataWitnesses

private lemma isDiscretePolymatroid_box (d n : ℕ) :
    IsDiscretePolymatroid (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 2)) ∧
      ∀ i : Fin d, unitVec d i ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 2) := by
  rw [isDiscretePolymatroid_def]
  refine ⟨⟨⟨0, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by simp)⟩,
    fun u hu v hvu ↦ Fintype.mem_piFinset.mpr fun i ↦ by
      have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hu i)
      exact Finset.mem_range.mpr (by have := hvu i; omega),
    fun u hu v hv hlt ↦ ?_⟩, fun i ↦ Fintype.mem_piFinset.mpr fun j ↦ by
      by_cases hji : j = i <;> simp [unitVec_apply, hji]⟩
  have hex : ∃ i : Fin d, u i < v i := by
    by_contra! hle
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle i
    omega
  obtain ⟨i, hlt_i⟩ := hex
  refine ⟨i, hlt_i, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
  have huj := Finset.mem_range.mp (Fintype.mem_piFinset.mp hu j)
  have hvj := Finset.mem_range.mp (Fintype.mem_piFinset.mp hv j)
  by_cases hji : j = i
  · subst hji; exact Finset.mem_range.mpr (by simp; omega)
  · simp [unitVec_apply, hji]; omega

/-- The 2-dimensional hypercube discrete polymatroid `{0, 1, 2}²`. -/
def productTwoSquare : Finset (Fin 2 → ℕ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 3

/-- `productTwoSquare` is a discrete polymatroid containing every canonical unit vector
`unitVec 2 i`. -/
theorem isDiscretePolymatroid_productTwoSquare :
    IsDiscretePolymatroid productTwoSquare ∧ ∀ i : Fin 2, unitVec 2 i ∈ productTwoSquare :=
  isDiscretePolymatroid_box 2 1

/-- `productTwoSquare` has a reflexive independence polytope up to shift, yet `{0}` and `{1}` belong
to `closedInseparable productTwoSquare` while `{0, 1}` does not belong to
`insert ∅ (closedInseparable productTwoSquare)`. -/
theorem productTwoSquare_counterexample :
    IsReflexiveUpToShift (independencePolytope productTwoSquare) ∧
      ({0} : Finset (Fin 2)) ∈ closedInseparable productTwoSquare ∧
      ({1} : Finset (Fin 2)) ∈ closedInseparable productTwoSquare ∧
      ({0, 1} : Finset (Fin 2)) ∉ insert ∅ (closedInseparable productTwoSquare) := by
  obtain ⟨hP, hunit⟩ := isDiscretePolymatroid_productTwoSquare
  have hrk : ∀ X : Finset (Fin 2), groundRank productTwoSquare X = 2 * X.card := fun X ↦ by
    refine le_antisymm ?_ ?_
    · rw [groundRank_def]
      refine Finset.sup_le fun u hu ↦ ?_
      have h2 : ∀ i ∈ X, u i ≤ 2 := fun i _ ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu i))
      calc ∑ i ∈ X, u i ≤ ∑ _i ∈ X, 2 := Finset.sum_le_sum h2
        _ = 2 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · let u : Fin 2 → ℕ := fun _ ↦ 2
      have hu : u ∈ productTwoSquare :=
        Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by decide)
      have hsum : ∑ i ∈ X, u i = 2 * X.card := by
        simp [u, Finset.sum_const, smul_eq_mul, mul_comm]
      exact hsum ▸ sum_le_groundRank hu X
  have h01_eq : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
  have hcl : ∀ A : Finset (Fin 2),
      A ∈ closedInseparable productTwoSquare ↔ A = {0} ∨ A = {1} := fun A ↦ by
    rw [mem_closedInseparable_iff, isRhoClosed_def, isRhoInseparable_def]
    constructor
    · intro hA
      rcases Finset.eq_empty_or_nonempty A with rfl | ⟨a, ha⟩
      · exact absurd hA.1.1 (by simp)
      · by_cases hc : A.card = 1
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc
          fin_cases j <;> simp
        · exfalso
          have hA2 : A = {0, 1} := by
            have hcard2 : A.card ≤ 2 := by simpa using Finset.card_le_univ A
            have hpos := Finset.Nonempty.card_pos ⟨a, ha⟩
            have hc2 : A.card = 2 := by omega
            exact Finset.eq_of_subset_of_card_le (h01_eq ▸ Finset.subset_univ A) (by simp [hc2])
          subst hA2
          have hin := hA.2.2 {0} {1} (by simp) (by simp) (by decide) (by ext i; simp)
          rw [hrk {0, 1}, hrk {0}, hrk {1}] at hin
          norm_num at hin
    · rintro (rfl | rfl)
      · refine ⟨⟨by simp, Fin.forall_fin_two.mpr ⟨fun hi ↦ by simp at hi, fun _ ↦ by
            rw [hrk {0}, hrk (insert 1 {0})]
            decide⟩⟩,
          ⟨by simp, fun A₁ A₂ h1 h2 hd hu ↦ ?_⟩⟩
        have hc : ({0} : Finset (Fin 2)).card = A₁.card + A₂.card := by
          rw [← hu, Finset.card_union_of_disjoint hd]
        have := h1.card_pos; have := h2.card_pos; simp at hc; omega
      · refine ⟨⟨by simp, Fin.forall_fin_two.mpr ⟨fun _ ↦ by
            rw [hrk {1}, hrk (insert 0 {1})]
            decide, fun hi ↦ by simp at hi⟩⟩,
          ⟨by simp, fun A₁ A₂ h1 h2 hd hu ↦ ?_⟩⟩
        have hc : ({1} : Finset (Fin 2)).card = A₁.card + A₂.card := by
          rw [← hu, Finset.card_union_of_disjoint hd]
        have := h1.card_pos; have := h2.card_pos; simp at hc; omega
  have hrefl : IsReflexiveUpToShift (independencePolytope productTwoSquare) := by
    rw [isReflexiveUpToShift_independencePolytope_iff hP hunit]
    intro A hA
    rcases (hcl A).mp hA with rfl | rfl <;> simp [hrk]
  refine ⟨hrefl, (hcl {0}).mpr (Or.inl rfl), (hcl {1}).mpr (Or.inr rfl), fun hm ↦ ?_⟩
  simp only [Finset.mem_insert, hcl] at hm
  rcases hm with h | h | h <;> exact (by decide : ¬ _) h

/-- Connected 3-dimensional polymatroid with rank `ρ(∅) = 0`, `ρ({i}) = 2`,
`ρ({0, 2}) = ρ({1, 2}) = 3`, and `ρ({0, 1}) = ρ({0, 1, 2}) = 4`. -/
noncomputable def connectedThreePolymatroid : Polymatroid (Fin 3) := by
  classical
  let rFun : Finset (Fin 3) → ℕ := fun S ↦
    if S = ∅ then 0
    else if S = {0} ∨ S = {1} ∨ S = {2} then 2
    else if S = {0, 2} ∨ S = {1, 2} then 3
    else 4
  exact Polymatroid.ofSetRank Set.univ Set.finite_univ (fun S ↦ rFun S.toFinite.toFinset)
    (by simp [rFun])
    (fun X Y hXY _ ↦ by
      have hsub : X.toFinite.toFinset ⊆ Y.toFinite.toFinset := fun i hi ↦ by
        rw [Set.Finite.mem_toFinset] at hi ⊢; exact hXY hi
      revert hsub
      generalize X.toFinite.toFinset = A
      generalize Y.toFinite.toFinset = B
      intro hsub
      revert A B hsub
      decide)
    (fun X Y _ _ ↦ by
      have h1 : (X ∩ Y).toFinite.toFinset = X.toFinite.toFinset ∩ Y.toFinite.toFinset := by
        ext; simp
      have h2 : (X ∪ Y).toFinite.toFinset = X.toFinite.toFinset ∪ Y.toFinite.toFinset := by
        ext; simp
      rw [h1, h2]
      generalize X.toFinite.toFinset = A
      generalize Y.toFinite.toFinset = B
      revert A B
      decide)

/-- Discrete polymatroid corresponding to `connectedThreePolymatroid`. -/
noncomputable def connectedThreeCounterexample : Finset (Fin 3 → ℕ) :=
  ofPolymatroid connectedThreePolymatroid

private lemma toPolymatroid_connectedThreeCounterexample_eq
    (hP : IsDiscretePolymatroid connectedThreeCounterexample) :
    toPolymatroid hP = connectedThreePolymatroid := by
  have hE : connectedThreePolymatroid.E = Set.univ := by
    rw [connectedThreePolymatroid, Polymatroid.ofSetRank_ground]
  refine Polymatroid.ext (by rw [toPolymatroid_ground, hE]) fun X _ ↦ ?_
  have hX : X = (X.toFinite.toFinset : Set (Fin 3)) := (Set.Finite.coe_toFinset _).symm
  rw [hX, toPolymatroid_rk, connectedThreeCounterexample, groundRank_ofPolymatroid _ hE]

/-- `connectedThreeCounterexample` is a connected discrete polymatroid on `Fin 3` containing all
`unitVec 3 i` whose independence polytope is reflexive up to shift, yet `{0}` and `{1}` belong to
`closedInseparable` while `{0, 1}` does not belong to `insert ∅ (closedInseparable)`. -/
theorem connectedThreeCounterexample_spec :
    IsDiscretePolymatroid connectedThreeCounterexample ∧
      (∀ i : Fin 3, unitVec 3 i ∈ connectedThreeCounterexample) ∧
      connectedThreePolymatroid.Connected ∧
      IsReflexiveUpToShift (independencePolytope connectedThreeCounterexample) ∧
      ({0} : Finset (Fin 3)) ∈ closedInseparable connectedThreeCounterexample ∧
      ({1} : Finset (Fin 3)) ∈ closedInseparable connectedThreeCounterexample ∧
      ({0, 1} : Finset (Fin 3)) ∉ insert ∅ (closedInseparable connectedThreeCounterexample) := by
  have hE : connectedThreePolymatroid.E = Set.univ := by
    rw [connectedThreePolymatroid, Polymatroid.ofSetRank_ground]
  have hP := isDiscretePolymatroid_ofPolymatroid connectedThreePolymatroid hE
  have hrk : ∀ S : Finset (Fin 3), groundRank connectedThreeCounterexample S =
      if S = ∅ then 0
      else if S = {0} ∨ S = {1} ∨ S = {2} then 2
      else if S = {0, 2} ∨ S = {1, 2} then 3
      else 4 := fun S ↦ by
    rw [connectedThreeCounterexample, groundRank_ofPolymatroid _ hE, connectedThreePolymatroid,
      Polymatroid.ofSetRank_rk, Set.inter_univ]
    congr 1; ext i; simp
  have hunit : ∀ i : Fin 3, unitVec 3 i ∈ connectedThreeCounterexample := fun i ↦
    hP.mem_of_forall_sum_le_groundRank fun X ↦ by
      dsimp only [connectedThreeCounterexample] at hrk ⊢
      rw [hrk X]
      by_cases hiX : i ∈ X
      · have hXne : X.Nonempty := ⟨i, hiX⟩
        simp only [unitVec_apply, Finset.sum_ite_eq', hiX, ↓reduceIte, hXne.ne_empty]
        split_ifs <;> omega
      · simp [unitVec_apply, hiX]
  have hconn : connectedThreePolymatroid.Connected := by
    rw [Polymatroid.connected_iff_forall_r_lt_rk_add_rk_compl]
    intro X _ hXne hXtop
    let Xf := X.toFinite.toFinset
    have hXf_coe : (Xf : Set (Fin 3)) = X := Set.Finite.coe_toFinset _
    have hXfc_coe : ((Finset.univ \ Xf : Finset (Fin 3)) : Set (Fin 3)) = Set.univ \ X := by
      ext i; simp [Xf]
    have hXne' : Xf.Nonempty := by rwa [← Finset.coe_nonempty, hXf_coe]
    have hXtop' : Xf ≠ Finset.univ := fun h ↦ hXtop (by rw [← hXf_coe, h]; exact Finset.coe_univ)
    have h4 : connectedThreePolymatroid.r = 4 := by
      rw [Polymatroid.r_def, hE, connectedThreePolymatroid, Polymatroid.ofSetRank_rk,
        Set.inter_univ]
      have hto : (Set.univ : Set (Fin 3)).toFinite.toFinset = Finset.univ := by ext; simp
      rw [hto]; decide
    have hrk_pm : ∀ S : Finset (Fin 3), connectedThreePolymatroid.rk (S : Set (Fin 3)) =
        groundRank connectedThreeCounterexample S := fun S ↦ by
      rw [← groundRank_ofPolymatroid connectedThreePolymatroid hE S]; rfl
    rw [hE, h4, ← hXfc_coe, ← hXf_coe, hrk_pm Xf, hrk_pm (Finset.univ \ Xf), hrk Xf,
      hrk (Finset.univ \ Xf)]
    revert hXne' hXtop'
    generalize Xf = A
    intro hAne hAtop
    revert A hAne hAtop
    decide
  have hcl : ∀ A : Finset (Fin 3),
      A ∈ closedInseparable connectedThreeCounterexample ↔
        A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 2} ∨ A = {1, 2} ∨ A = Finset.univ := fun A ↦ by
    rw [mem_closedInseparable_iff, isRhoClosed_def, isRhoInseparable_def]
    simp_rw [hrk]
    revert A
    decide
  have hrefl : IsReflexiveUpToShift (independencePolytope connectedThreeCounterexample) := by
    dsimp only [connectedThreeCounterexample] at hP hunit hcl hrk ⊢
    rw [isReflexiveUpToShift_independencePolytope_iff hP hunit]
    intro A hA
    rw [hrk A]
    rcases (hcl A).mp hA with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨hP, hunit, hconn, hrefl, (hcl {0}).mpr (Or.inl rfl),
    (hcl {1}).mpr (Or.inr (Or.inl rfl)), fun hm ↦ ?_⟩
  simp only [Finset.mem_insert, hcl] at hm
  rcases hm with h | h | h | h | h | h | h <;> exact (by decide : ¬ _) h

/-- Direct negated-claim refutation of Theorem `(a)` (`main.tex`, lines
302–304) under all standing hypotheses, witnessed by `productTwoSquare`. -/
theorem not_forall_isBoundedSublattice_closedInseparable :
    ¬ ∀ (d : ℕ) (P : Finset (Fin d → ℕ)),
      IsDiscretePolymatroid P →
      (∀ i : Fin d, unitVec d i ∈ P) →
      IsReflexiveUpToShift (independencePolytope P) →
      ∃ L : Sublattice (Finset (Fin d)),
        (L : Set (Finset (Fin d))) =
          ((insert ∅ (closedInseparable P) : Finset (Finset (Fin d))) : Set (Finset (Fin d))) ∧
        IsBoundedSublattice L := by
  intro h
  obtain ⟨hP, hunit⟩ := isDiscretePolymatroid_productTwoSquare
  obtain ⟨hrefl, h0, h1, h01⟩ := productTwoSquare_counterexample
  obtain ⟨L, hL, _⟩ := h 2 productTwoSquare hP hunit hrefl
  have h0L : ({0} : Finset (Fin 2)) ∈ L := by
    rw [← SetLike.mem_coe, hL, Finset.mem_coe]
    exact Finset.mem_insert_of_mem h0
  have h1L : ({1} : Finset (Fin 2)) ∈ L := by
    rw [← SetLike.mem_coe, hL, Finset.mem_coe]
    exact Finset.mem_insert_of_mem h1
  have hsupL : ({0, 1} : Finset (Fin 2)) ∈ L := by
    simpa using L.sup_mem h0L h1L
  rw [← SetLike.mem_coe, hL, Finset.mem_coe] at hsupL
  exact h01 hsupL

/-- Direct negated-claim refutation of Theorem `(a)` (`main.tex`, lines
302–304) even when restricted to connected discrete polymatroids, witnessed by
`connectedThreeCounterexample`. -/
theorem not_forall_isBoundedSublattice_closedInseparable_of_connected :
    ¬ ∀ (d : ℕ) [NeZero d] (P : Finset (Fin d → ℕ)) (hP : IsDiscretePolymatroid P),
      (∀ i : Fin d, unitVec d i ∈ P) →
      (toPolymatroid hP).Connected →
      IsReflexiveUpToShift (independencePolytope P) →
      ∃ L : Sublattice (Finset (Fin d)),
        (L : Set (Finset (Fin d))) =
          ((insert ∅ (closedInseparable P) : Finset (Finset (Fin d))) : Set (Finset (Fin d))) ∧
        IsBoundedSublattice L := by
  intro h
  obtain ⟨hP, hunit, hconn, hrefl, h0, h1, h01⟩ := connectedThreeCounterexample_spec
  have hconn' : (toPolymatroid hP).Connected := by
    rwa [toPolymatroid_connectedThreeCounterexample_eq hP]
  obtain ⟨L, hL, _⟩ := h 3 connectedThreeCounterexample hP hunit hconn' hrefl
  have h0L : ({0} : Finset (Fin 3)) ∈ L := by
    rw [← SetLike.mem_coe, hL, Finset.mem_coe]
    exact Finset.mem_insert_of_mem h0
  have h1L : ({1} : Finset (Fin 3)) ∈ L := by
    rw [← SetLike.mem_coe, hL, Finset.mem_coe]
    exact Finset.mem_insert_of_mem h1
  have hsupL : ({0, 1} : Finset (Fin 3)) ∈ L := by
    simpa using L.sup_mem h0L h1L
  rw [← SetLike.mem_coe, hL, Finset.mem_coe] at hsupL
  exact h01 hsupL

/-- `∅` never belongs to `closedInseparable P`. -/
theorem empty_notMem_closedInseparable {d : ℕ} (P : Finset (Fin d → ℕ)) :
    (∅ : Finset (Fin d)) ∉ closedInseparable P :=
  fun h ↦ by simpa using closedInseparable_nonempty h

/-- Concrete `d = 1`, `L = ⊤` counterexample to literal equality `closedInseparable P = L` for a
bounded sublattice `L`. -/
theorem not_eq_closedInseparable_top_one :
    ¬ ∃ P : Finset (Fin 1 → ℕ),
      (closedInseparable P : Set (Finset (Fin 1))) = (⊤ : Sublattice (Finset (Fin 1))) := by
  rintro ⟨P, heq⟩
  have hmem : (∅ : Finset (Fin 1)) ∈ (closedInseparable P : Set (Finset (Fin 1))) := by
    rw [heq]; trivial
  exact empty_notMem_closedInseparable P hmem

/-- For every dimension `d` and every bounded sublattice `L` of `Finset (Fin d)`, no discrete
polymatroid `P` satisfies `(closedInseparable P : Set _) = (L : Set _)` literally, since `∅ ∈ L`
whereas `∅ ∉ closedInseparable P`. -/
theorem not_exists_closedInseparable_eq_of_isBoundedSublattice {d : ℕ}
    (L : Sublattice (Finset (Fin d))) (hL : IsBoundedSublattice L) :
    ¬ ∃ P : Finset (Fin d → ℕ),
      IsDiscretePolymatroid P ∧
        (closedInseparable P : Set (Finset (Fin d))) = (L : Set (Finset (Fin d))) := by
  rintro ⟨P, _, heq⟩
  have hmem : (∅ : Finset (Fin d)) ∈ (closedInseparable P : Set (Finset (Fin d))) := by
    rw [heq]
    exact (isBoundedSublattice_iff.mp hL).1
  exact empty_notMem_closedInseparable P hmem

end ErrataWitnesses

section NonVacuityWitnesses

/-- Non-degenerate standing-hypothesis witness for a connected 3-dimensional discrete polymatroid
containing all canonical unit vectors whose independence polytope is reflexive up to shift. -/
theorem exists_connected_reflexive_discretePolymatroid :
    ∃ (P : Finset (Fin 3 → ℕ)) (hP : IsDiscretePolymatroid P),
      (∀ i : Fin 3, unitVec 3 i ∈ P) ∧
      (toPolymatroid hP).Connected ∧
      IsReflexiveUpToShift (independencePolytope P) := by
  obtain ⟨hP, hunit, hconn, hrefl, -⟩ := connectedThreeCounterexample_spec
  have hconn' : (toPolymatroid hP).Connected := by
    rwa [toPolymatroid_connectedThreeCounterexample_eq hP]
  exact ⟨connectedThreeCounterexample, hP, hunit, hconn', hrefl⟩

/-- Non-degenerate joint-hypothesis witness constructing a nontrivial proper bounded sublattice
`{∅, {1}, Finset.univ}` of `Finset (Fin 2)` and its realizing reflexive discrete polymatroid. -/
theorem exists_nontrivial_boundedSublattice_reflexive :
    ∃ (L : Sublattice (Finset (Fin 2))),
      IsBoundedSublattice L ∧
      ({1} : Finset (Fin 2)) ∈ L ∧
      ({0} : Finset (Fin 2)) ∉ L ∧
      ∃ P : Finset (Fin 2 → ℕ),
        IsDiscretePolymatroid P ∧
        (∀ i : Fin 2, unitVec 2 i ∈ P) ∧
        IsReflexiveUpToShift (independencePolytope P) ∧
        ((insert ∅ (closedInseparable P) : Finset (Finset (Fin 2))) :
          Set (Finset (Fin 2))) = (L : Set (Finset (Fin 2))) := by
  let S : Finset (Finset (Fin 2)) := {∅, {1}, Finset.univ}
  have hsup : SupClosed (S : Set (Finset (Fin 2))) := by
    intro A hA B hB
    change A ∪ B ∈ S
    change A ∈ S at hA
    change B ∈ S at hB
    revert A B hA hB
    decide
  have hinf : InfClosed (S : Set (Finset (Fin 2))) := by
    intro A hA B hB
    change A ∩ B ∈ S
    change A ∈ S at hA
    change B ∈ S at hB
    revert A B hA hB
    decide
  let L : Sublattice (Finset (Fin 2)) := ⟨(S : Set (Finset (Fin 2))), hsup, hinf⟩
  have hL : IsBoundedSublattice L := isBoundedSublattice_iff.mpr
    ⟨show (∅ : Finset (Fin 2)) ∈ S by decide, show (Finset.univ : Finset (Fin 2)) ∈ S by decide⟩
  have h1 : ({1} : Finset (Fin 2)) ∈ L := show ({1} : Finset (Fin 2)) ∈ S by decide
  have h0 : ({0} : Finset (Fin 2)) ∉ L := show ({0} : Finset (Fin 2)) ∉ S by decide
  let P := ofSublattice L hL
  have hP : IsDiscretePolymatroid P := isDiscretePolymatroid_ofSublattice L hL
  have hunit : ∀ i : Fin 2, unitVec 2 i ∈ P := unitVec_mem_ofSublattice L hL
  have hrefl : IsReflexiveUpToShift (independencePolytope P) :=
    isReflexiveUpToShift_ofSublattice L hL
  have hset : ((insert ∅ (closedInseparable P) : Finset (Finset (Fin 2))) :
      Set (Finset (Fin 2))) = (L : Set (Finset (Fin 2))) := by
    ext A
    simp only [Finset.mem_insert, SetLike.mem_coe]
    dsimp only [P]
    rw [closedInseparable_ofSublattice L hL]
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp [(isBoundedSublattice_iff.mp hL).1]
    · simp [hAne, hAne.ne_empty]
  exact ⟨L, hL, h1, h0, P, hP, hunit, hrefl, hset⟩

/-- Non-degenerate witness of a discrete polymatroid on `Fin 2` containing all canonical unit
vectors whose independence polytope is not reflexive up to shift (`{0, 1}²`). -/
theorem exists_nonreflexive_discretePolymatroid_unitVec :
    ∃ P : Finset (Fin 2 → ℕ),
      IsDiscretePolymatroid P ∧
      (∀ i : Fin 2, unitVec 2 i ∈ P) ∧
      ¬ IsReflexiveUpToShift (independencePolytope P) := by
  let P : Finset (Fin 2 → ℕ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 2
  obtain ⟨hP, hunit⟩ := isDiscretePolymatroid_box 2 0
  have hrk : ∀ X : Finset (Fin 2), groundRank P X = X.card := fun X ↦ by
    refine le_antisymm ?_ ?_
    · rw [groundRank_def]
      refine Finset.sup_le fun u hu ↦ ?_
      have h1 : ∀ i ∈ X, u i ≤ 1 := fun i _ ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu i))
      calc ∑ i ∈ X, u i ≤ ∑ _i ∈ X, 1 := Finset.sum_le_sum h1
        _ = X.card := by simp
    · let u : Fin 2 → ℕ := fun _ ↦ 1
      have hu : u ∈ P := Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by decide)
      have hsum : ∑ i ∈ X, u i = X.card := by simp [u]
      exact hsum ▸ sum_le_groundRank hu X
  have h0 : ({0} : Finset (Fin 2)) ∈ closedInseparable P := by
    rw [mem_closedInseparable_iff, isRhoClosed_def, isRhoInseparable_def]
    refine ⟨⟨by simp, Fin.forall_fin_two.mpr ⟨fun hi ↦ by simp at hi, fun _ ↦ by
        rw [hrk {0}, hrk (insert 1 {0})]
        decide⟩⟩,
      ⟨by simp, fun A₁ A₂ h1 h2 hd hu ↦ ?_⟩⟩
    have hc : ({0} : Finset (Fin 2)).card = A₁.card + A₂.card := by
      rw [← hu, Finset.card_union_of_disjoint hd]
    have := h1.card_pos; have := h2.card_pos; simp at hc; omega
  refine ⟨P, hP, hunit, fun hrefl ↦ ?_⟩
  have heq := (isReflexiveUpToShift_independencePolytope_iff hP hunit).mp hrefl {0} h0
  rw [hrk {0}] at heq
  simp at heq

end NonVacuityWitnesses

end Papers.arxiv_2302_12703
