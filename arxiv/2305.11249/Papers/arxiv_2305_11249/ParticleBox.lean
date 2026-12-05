module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.SimplexSlice
public import Papers.arxiv_2305_11249.SymmetricGroupRSK

/-!
# Degeneracies in Particle-Box Systems and Random Bijections

Formalization of Section 5 (general particle-box systems) and Section 5.2 (random bijections) of
Bernat Bassols-Cornudella and Francesco Viganò, *Binomial Cayley Graphs and Applications to
Dynamics on Finite Spaces* (`accepted_arxiv.tex`), over Mathlib,
`PaperLib.Topology.Dimension.SimplexSlice`, and `Papers.«arxiv-2305.11249».SymmetricGroupRSK`.

## Main declarations

- Order-embedding combinatorics: `orderEmbFinEquivPowersetCard`, `card_orderEmbedding_fin`.
- Restriction matrices, solution sets, and degeneracy: `restrictionMatrix`,
  `restrictionMatrix_mulVec`, `solutionSet`, `mem_solutionSet_iff`, `degeneracy`,
  `degeneracy_eq_zero_iff_eq_singleton`.
- Identity-marginal uniqueness: `eq_single_of_restrictionMatrix_one_eq_delta`,
  `eq_single_id_of_restrictionMatrix_one_all`, `degeneracy_one_single_id_all`,
  `eq_single_one_of_restrictionMatrix_one_bij`, `degeneracy_one_single_one_bij`.
- General degeneracy dimension bounds: `sum_col_restrictionMatrix`,
  `ker_restrictionMatrix_le_zeroSum`, `degeneracy_le_finrank_ker`,
  `degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet`,
  `degeneracy_eq_finrank_ker_of_interior`, `degeneracy_eq_finrank_ker_of_codimOneFacet`.
- Two-particle two-box benchmark & boundary analysis: `rmk122KernelVec`, `rmk122Atomic`,
  `rmk122Uniform`, `ker_restrictionMatrix_two_one_eq_span`, `finrank_ker_restrictionMatrix_two_one`,
  `solutionSet_two_one_atomic`, `degeneracy_two_one_atomic`, `degeneracy_two_one_uniform`,
  `mem_solutionSet_two_one_uniform_iff`, `rmk122Uniform_add_quarter_mem`,
  `rmk122Uniform_sub_quarter_mem`, `rmk122Uniform_add_half_notMem_stdSimplexSet`,
  `rmk122Uniform_sub_half_notMem_stdSimplexSet`.
- Gram matrix invariance & general Gram entry formula: `ker_transpose_mul_self_mulVecLin`,
  `finrank_ker_transpose_mul_self`, `rank_transpose_mul_self`,
  `transpose_mul_restrictionMatrix_apply`.
- Random bijections (`S_m`): `bijRestrictionMatrix`, `bijRestrictionMatrix_mulVec`,
  `transpose_mul_restrictionMatrix_perm`, `transpose_mul_bijRestrictionMatrix`,
  `ker_bijRestrictionMatrix_eq_ker_restrictionMatrix`,
  `ker_bijRestrictionMatrix_eq_ker_realRightWalkMatrix`,
  `ker_restrictionMatrix_perm_eq_ker_realRightWalkMatrix`,
  `rank_bijRestrictionMatrix_eq_card_hasIncreasingSubseq`,
  `rank_restrictionMatrix_perm_eq_card_hasIncreasingSubseq`,
  `finrank_ker_restrictionMatrix_perm_eq_card_no_increasingSubseq`, `degeneracy_perm_le`,
  `degeneracy_perm_eq_of_interior_or_codimOneFacet`, `witness_permFinThree_particle_box`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 5 setup (`\label{eq:restriction_k}`, `\label{eq:matrix_M}`, `\label{eq:degeneracy}`,
    lines 741–784): `restrictionMatrix`, `restrictionMatrix_mulVec`, `solutionSet`,
    `mem_solutionSet_iff`.
  - Example 5.1 (`\label{ex.identity}`, lines 785–787):
    `eq_single_of_restrictionMatrix_one_eq_delta`, `eq_single_id_of_restrictionMatrix_one_all`,
    `degeneracy_one_single_id_all`, `eq_single_one_of_restrictionMatrix_one_bij`,
    `degeneracy_one_single_one_bij`.
  - Definition 5.2 & zero-degeneracy equivalence (lines 791–795): `degeneracy`,
    `degeneracy_eq_zero_iff_eq_singleton`.
  - Theorem 5.3 (`\label{thm.degeneracy-k-hom}`, lines 797–807): `sum_col_restrictionMatrix`,
    `ker_restrictionMatrix_le_zeroSum`, `degeneracy_le_finrank_ker`,
    `degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet`,
    `degeneracy_eq_finrank_ker_of_interior`, `degeneracy_eq_finrank_ker_of_codimOneFacet`.
  - Remark 5.4 (`\label{rmk.degeneracy_122}`, lines 809–825): `rmk122KernelVec`, `rmk122Atomic`,
    `rmk122Uniform`, `ker_restrictionMatrix_two_one_eq_span`,
    `finrank_ker_restrictionMatrix_two_one`, `solutionSet_two_one_atomic`,
    `degeneracy_two_one_atomic`, `degeneracy_two_one_uniform`,
    `mem_solutionSet_two_one_uniform_iff`, `rmk122Uniform_add_quarter_mem`,
    `rmk122Uniform_sub_quarter_mem`, `rmk122Uniform_add_half_notMem_stdSimplexSet`,
    `rmk122Uniform_sub_half_notMem_stdSimplexSet`.
  - Gram matrix kernel/rank reduction (line 834): `ker_transpose_mul_self_mulVecLin`,
    `finrank_ker_transpose_mul_self`, `rank_transpose_mul_self`,
    `transpose_mul_restrictionMatrix_apply`.
  - Section 5.2 Random bijections & Corollary 5.7 (`\label{cor.degeneracy_random_bijections}`,
    lines 871–886, resolving da Costa et al. Conjecture 30): `bijRestrictionMatrix`,
    `bijRestrictionMatrix_mulVec`, `transpose_mul_restrictionMatrix_perm`,
    `transpose_mul_bijRestrictionMatrix`, `ker_bijRestrictionMatrix_eq_ker_restrictionMatrix`,
    `ker_bijRestrictionMatrix_eq_ker_realRightWalkMatrix`,
    `ker_restrictionMatrix_perm_eq_ker_realRightWalkMatrix`,
    `rank_bijRestrictionMatrix_eq_card_hasIncreasingSubseq`,
    `rank_restrictionMatrix_perm_eq_card_hasIncreasingSubseq`,
    `finrank_ker_restrictionMatrix_perm_eq_card_no_increasingSubseq`, `degeneracy_perm_le`,
    `degeneracy_perm_eq_of_interior_or_codimOneFacet`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11249

open RepresentationTheory TopologicalSpace

open scoped BigOperators Matrix Pointwise

/-! ### 1. Strictly Increasing $k$-Tuples and Subset Cardinality -/

section OrderEmbeddingCombinatorics

/-- Canonical bijection between strictly increasing `k`-tuples `Fin k ↪o Fin n` and
`k`-element subsets of `Fin n`. -/
def orderEmbFinEquivPowersetCard (n k : ℕ) :
    (Fin k ↪o Fin n) ≃ {s : Finset (Fin n) // s.card = k} where
  toFun i := ⟨Finset.univ.image i, by
    rw [Finset.card_image_of_injective _ i.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun s := s.1.orderEmbOfFin s.2
  left_inv i :=
    (Finset.orderEmbOfFin_unique' _ fun r ↦ Finset.mem_image_of_mem i (Finset.mem_univ r)).symm
  right_inv s := Subtype.ext (Finset.image_orderEmbOfFin_univ s.1 s.2)

@[simp]
theorem orderEmbFinEquivPowersetCard_apply_coe (n k : ℕ) (i : Fin k ↪o Fin n) :
    (orderEmbFinEquivPowersetCard n k i : Finset (Fin n)) = Finset.univ.image i := (rfl)

@[simp]
theorem orderEmbFinEquivPowersetCard_symm_apply (n k : ℕ)
    (s : {s : Finset (Fin n) // s.card = k}) :
    (orderEmbFinEquivPowersetCard n k).symm s = s.1.orderEmbOfFin s.2 := (rfl)

/-- The number of strictly increasing `k`-tuples `Fin k ↪o Fin n` equals `Nat.choose n k`. -/
theorem card_orderEmbedding_fin (n k : ℕ) :
    Fintype.card (Fin k ↪o Fin n) = Nat.choose n k := by
  let e : {s : Finset (Fin n) // s.card = k} ≃
      (Finset.univ : Finset (Fin n)).powersetCard k :=
    { toFun s := ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun s := ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr ((orderEmbFinEquivPowersetCard n k).trans e), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end OrderEmbeddingCombinatorics

/-! ### 2. Restriction Matrices, Solution Sets, and Degeneracy -/

section RestrictionMatrixAndDegeneracy

/-- The `k`-th restriction matrix `M^k` of a particle-box family `eval : S → (Fin n → M)`:
entry `((i, j), f)` equals `1` if `eval f (i r) = j r` for all `r : Fin k`, and `0` otherwise. -/
def restrictionMatrix (n k : ℕ) {M S : Type*} [DecidableEq M] (eval : S → (Fin n → M)) :
    Matrix ((Fin k ↪o Fin n) × (Fin k → M)) S ℝ :=
  Matrix.of fun row f ↦ if (fun r ↦ eval f (row.1 r)) = row.2 then 1 else 0

theorem restrictionMatrix_def (n k : ℕ) {M S : Type*} [DecidableEq M] (eval : S → (Fin n → M)) :
    restrictionMatrix n k eval =
      Matrix.of fun row f ↦ if (fun r ↦ eval f (row.1 r)) = row.2 then 1 else 0 := (rfl)

@[simp, grind =]
theorem restrictionMatrix_apply (n k : ℕ) {M S : Type*} [DecidableEq M] (eval : S → (Fin n → M))
    (i : Fin k ↪o Fin n) (j : Fin k → M) (f : S) :
    restrictionMatrix n k eval (i, j) f =
      if (fun r ↦ eval f (i r)) = j then 1 else 0 := (rfl)

/-- Action of `restrictionMatrix n k eval` on a weight vector `p : S → ℝ`: entry `(i, j)` sums
`p f` over all admissible arrangements `f` placing particle `i r` in box `j r`. -/
theorem restrictionMatrix_mulVec (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) (p : S → ℝ) (i : Fin k ↪o Fin n) (j : Fin k → M) :
    (restrictionMatrix n k eval *ᵥ p) (i, j) =
      ∑ f ∈ Finset.univ.filter (fun f : S ↦ (fun r ↦ eval f (i r)) = j), p f := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [restrictionMatrix_apply]
  split_ifs <;> simp

/-- The set `(p + ker M^k) ∩ Δ` of probability distributions on `S` sharing the `k`-th
restriction of `p`. -/
def solutionSet (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) (p : S → ℝ) : Set (S → ℝ) :=
  (p +ᵥ (LinearMap.ker (restrictionMatrix n k eval).mulVecLin : Set (S → ℝ))) ∩ stdSimplexSet S

theorem solutionSet_def (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) (p : S → ℝ) :
    solutionSet n k eval p =
      (p +ᵥ (LinearMap.ker (restrictionMatrix n k eval).mulVecLin : Set (S → ℝ))) ∩
        stdSimplexSet S := (rfl)

/-- A vector `q : S → ℝ` lies in `solutionSet n k eval p` if and only if `q` is a probability
distribution on `S` with the same `k`-th restriction as `p`. -/
theorem mem_solutionSet_iff (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) (p q : S → ℝ) :
    q ∈ solutionSet n k eval p ↔
      q ∈ stdSimplexSet S ∧
        restrictionMatrix n k eval *ᵥ q = restrictionMatrix n k eval *ᵥ p := by
  rw [solutionSet_def, Set.mem_inter_iff, Set.mem_vadd_set, and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨w, hw, hpw⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    rw [vadd_eq_add] at hpw
    rw [← hpw, Matrix.mulVec_add, hw, add_zero]
  · intro hq
    refine ⟨q - p, ?_, by simp [vadd_eq_add]⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hq,
      sub_self]

/-- Any probability distribution `p ∈ stdSimplexSet S` belongs to its own solution set. -/
theorem self_mem_solutionSet (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) {p : S → ℝ} (hp : p ∈ stdSimplexSet S) :
    p ∈ solutionSet n k eval p :=
  (mem_solutionSet_iff n k eval p p).mpr ⟨hp, rfl⟩

/-- The degeneracy of `p : S → ℝ` under `k`-particle observations: the Lebesgue covering dimension
of the affine simplex slice `solutionSet n k eval p`. -/
noncomputable def degeneracy (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) (p : S → ℝ) : WithBot ℕ∞ :=
  coveringDim ↥(solutionSet n k eval p)

theorem degeneracy_def (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) (p : S → ℝ) :
    degeneracy n k eval p = coveringDim ↥(solutionSet n k eval p) := (rfl)

/-- For any probability distribution `p ∈ stdSimplexSet S`, the degeneracy of `p` vanishes if and
only if `p` is the unique element of `solutionSet n k eval p`. -/
theorem degeneracy_eq_zero_iff_eq_singleton (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) {p : S → ℝ} (hp : p ∈ stdSimplexSet S) :
    degeneracy n k eval p = 0 ↔ solutionSet n k eval p = {p} := by
  have hp_mem : p ∈ solutionSet n k eval p := self_mem_solutionSet n k eval hp
  rw [degeneracy_def, solutionSet_def,
    coveringDim_inter_stdSimplexSet_eq_zero_iff_subsingleton p
      (LinearMap.ker (restrictionMatrix n k eval).mulVecLin) ⟨p, hp_mem⟩]
  rw [← solutionSet_def]
  exact ⟨fun hsub ↦ hsub.eq_singleton_of_mem hp_mem, fun hsing ↦ by rw [hsing]; simp⟩

end RestrictionMatrixAndDegeneracy

/-! ### 3. Uniqueness of the Atomic Identity Distribution -/

section IdentityExample

/-- If `eval : S → (Fin m → Fin m)` is injective and contains a representative `f₀` of `id`, then
any distribution `p ∈ stdSimplexSet S` whose `1`-restriction is the Kronecker delta
`δ(i 0 = j 0)` equals the atomic distribution `Pi.single f₀ 1`. -/
theorem eq_single_of_restrictionMatrix_one_eq_delta (m : ℕ) {S : Type*} [Fintype S]
    [DecidableEq S] (eval : S → (Fin m → Fin m)) (heval : Function.Injective eval)
    (f₀ : S) (hf₀ : eval f₀ = id) {p : S → ℝ} (hp : p ∈ stdSimplexSet S)
    (h1 : ∀ (i : Fin 1 ↪o Fin m) (j : Fin 1 → Fin m),
      (restrictionMatrix m 1 eval *ᵥ p) (i, j) = if i 0 = j 0 then 1 else 0) :
    p = Pi.single f₀ 1 := by
  have hzero : ∀ f : S, f ≠ f₀ → p f = 0 := by
    intro f hne
    have hfn : eval f ≠ id := fun h ↦ hne (heval (h.trans hf₀.symm))
    have hex : ∃ x : Fin m, eval f x ≠ x := by
      by_contra hall
      push Not at hall
      exact hfn (funext hall)
    obtain ⟨x, hx⟩ := hex
    let i : Fin 1 ↪o Fin m := Finset.orderEmbOfFin {x} (Finset.card_singleton x)
    let j : Fin 1 → Fin m := fun _ ↦ eval f x
    have hi0 : i 0 = x := Finset.orderEmbOfFin_singleton x 0
    have hrow := h1 i j
    rw [restrictionMatrix_mulVec, hi0, ite_eq_right hx.symm] at hrow
    have hmem : f ∈ Finset.univ.filter (fun g : S ↦ (fun r : Fin 1 ↦ eval g (i r)) = j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, funext fun r ↦ ?_⟩
      rw [Fin.eq_zero r, hi0]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ hp.1 g).mp hrow f hmem
  have hsum := hp.2
  rw [Finset.sum_eq_single f₀ (fun f _ hf ↦ hzero f hf) (fun h ↦ absurd (Finset.mem_univ f₀) h)]
    at hsum
  funext f
  by_cases hf : f = f₀
  · subst hf; simp [hsum]
  · simp [hf, hzero f hf]

private lemma restrictionMatrix_one_single_id (m : ℕ) {S : Type*} [Fintype S] [DecidableEq S]
    (eval : S → (Fin m → Fin m)) (f₀ : S) (hf₀ : eval f₀ = id) (i : Fin 1 ↪o Fin m)
    (j : Fin 1 → Fin m) :
    (restrictionMatrix m 1 eval *ᵥ Pi.single f₀ (1 : ℝ)) (i, j) =
      if i 0 = j 0 then 1 else 0 := by
  rw [restrictionMatrix_mulVec]
  by_cases hij : i 0 = j 0
  · have hmem : f₀ ∈ Finset.univ.filter (fun g : S ↦ (fun r : Fin 1 ↦ eval g (i r)) = j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, funext fun r ↦ ?_⟩
      rw [Fin.eq_zero r, hf₀, id_eq, hij]
    rw [Finset.sum_eq_single f₀ (fun g _ hg ↦ Pi.single_eq_of_ne hg 1) (fun h ↦ absurd hmem h),
      Pi.single_eq_same, ite_eq_left hij]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hne : g ≠ f₀ := by
      rintro rfl
      have heq := congrFun (Finset.mem_filter.mp hg).2 0
      rw [hf₀, id_eq] at heq
      exact hij heq
    exact Pi.single_eq_of_ne hne 1

private lemma single_one_mem_stdSimplexSet {S : Type*} [Fintype S] [DecidableEq S] (f₀ : S) :
    Pi.single f₀ (1 : ℝ) ∈ stdSimplexSet S := by
  refine ⟨fun f ↦ ?_, by simp⟩
  by_cases hf : f = f₀
  · subst hf; simp
  · simp [hf]

/-- Uniqueness for all maps `Σ_all = (Fin m → Fin m)`: a probability distribution whose
`1`-restriction is `δ(i 0 = j 0)` must be the atomic distribution on `id`. -/
theorem eq_single_id_of_restrictionMatrix_one_all (m : ℕ) {p : (Fin m → Fin m) → ℝ}
    (hp : p ∈ stdSimplexSet (Fin m → Fin m))
    (h1 : ∀ (i : Fin 1 ↪o Fin m) (j : Fin 1 → Fin m),
      (restrictionMatrix m 1 (id : (Fin m → Fin m) → (Fin m → Fin m)) *ᵥ p) (i, j) =
        if i 0 = j 0 then 1 else 0) :
    p = Pi.single (id : Fin m → Fin m) 1 :=
  eq_single_of_restrictionMatrix_one_eq_delta m id Function.injective_id id rfl hp h1

/-- For `Σ_all = (Fin m → Fin m)` and `k = 1`, the atomic identity distribution has singleton
solution set and degeneracy `0`. -/
theorem degeneracy_one_single_id_all (m : ℕ) :
    solutionSet m 1 (id : (Fin m → Fin m) → (Fin m → Fin m)) (Pi.single id 1) =
        {Pi.single id 1} ∧
      degeneracy m 1 (id : (Fin m → Fin m) → (Fin m → Fin m)) (Pi.single id 1) = 0 := by
  have hp : Pi.single (id : Fin m → Fin m) (1 : ℝ) ∈ stdSimplexSet (Fin m → Fin m) :=
    single_one_mem_stdSimplexSet id
  have hsing : solutionSet m 1 (id : (Fin m → Fin m) → (Fin m → Fin m)) (Pi.single id 1) =
      {Pi.single id 1} := by
    ext q
    rw [mem_solutionSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hq, hmul⟩ ↦ eq_single_id_of_restrictionMatrix_one_all m hq fun i j ↦ ?_,
      by rintro rfl; exact ⟨hp, rfl⟩⟩
    rw [hmul]
    exact restrictionMatrix_one_single_id m id id rfl i j
  exact ⟨hsing, (degeneracy_eq_zero_iff_eq_singleton m 1 id hp).mpr hsing⟩

/-- Uniqueness for bijections `Σ_bij = Equiv.Perm (Fin m)`: a probability distribution whose
`1`-restriction is `δ(i 0 = j 0)` must be the atomic distribution on `1`. -/
theorem eq_single_one_of_restrictionMatrix_one_bij (m : ℕ) {p : Equiv.Perm (Fin m) → ℝ}
    (hp : p ∈ stdSimplexSet (Equiv.Perm (Fin m)))
    (h1 : ∀ (i : Fin 1 ↪o Fin m) (j : Fin 1 → Fin m),
      (restrictionMatrix m 1 (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m)) *ᵥ p) (i, j) =
        if i 0 = j 0 then 1 else 0) :
    p = Pi.single (1 : Equiv.Perm (Fin m)) 1 :=
  eq_single_of_restrictionMatrix_one_eq_delta m
    (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m)) DFunLike.coe_injective 1 rfl hp h1

/-- For `Σ_bij = Equiv.Perm (Fin m)` and `k = 1`, the atomic identity distribution has singleton
solution set and degeneracy `0`. -/
theorem degeneracy_one_single_one_bij (m : ℕ) :
    solutionSet m 1 (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m))
        (Pi.single (1 : Equiv.Perm (Fin m)) 1) =
        {Pi.single (1 : Equiv.Perm (Fin m)) 1} ∧
      degeneracy m 1 (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m))
        (Pi.single (1 : Equiv.Perm (Fin m)) 1) = 0 := by
  let eval : Equiv.Perm (Fin m) → (Fin m → Fin m) := fun σ ↦ (σ : Fin m → Fin m)
  have hp : Pi.single (1 : Equiv.Perm (Fin m)) (1 : ℝ) ∈ stdSimplexSet (Equiv.Perm (Fin m)) :=
    single_one_mem_stdSimplexSet 1
  have hsing : solutionSet m 1 eval (Pi.single 1 1) = {Pi.single 1 1} := by
    ext q
    rw [mem_solutionSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hq, hmul⟩ ↦ eq_single_one_of_restrictionMatrix_one_bij m hq fun i j ↦ ?_,
      by rintro rfl; exact ⟨hp, rfl⟩⟩
    rw [hmul]
    exact restrictionMatrix_one_single_id m eval 1 rfl i j
  exact ⟨hsing, (degeneracy_eq_zero_iff_eq_singleton m 1 eval hp).mpr hsing⟩

end IdentityExample

/-! ### 4. General Degeneracy Bounds and Exact Dimension Formula -/

section GeneralDegeneracyBounds

/-- Every column of `restrictionMatrix n k eval` sums to `Nat.choose n k`. -/
theorem sum_col_restrictionMatrix (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype M]
    (eval : S → (Fin n → M)) (f : S) :
    ∑ row : (Fin k ↪o Fin n) × (Fin k → M), restrictionMatrix n k eval row f =
      (Nat.choose n k : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin k ↪o Fin n,
      (∑ j : Fin k → M, restrictionMatrix n k eval (i, j) f) = 1 := fun i ↦ by
    simp only [restrictionMatrix_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_orderEmbedding_fin]

/-- For `k ≤ n`, the kernel of `(restrictionMatrix n k eval).mulVecLin` is orthogonal to the
all-ones vector, i.e., contained in `Submodule.zeroSum ℝ ℝ S`. -/
theorem ker_restrictionMatrix_le_zeroSum {n k : ℕ} (hk : k ≤ n)
    {M S : Type*} [DecidableEq M] [Finite M] [Fintype S] (eval : S → (Fin n → M)) :
    LinearMap.ker (restrictionMatrix n k eval).mulVecLin ≤ Submodule.zeroSum ℝ ℝ S := by
  let _ := Fintype.ofFinite M
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  rw [Submodule.mem_zeroSum_iff]
  have hsum : (Nat.choose n k : ℝ) * ∑ f : S, v f = 0 := by
    calc (Nat.choose n k : ℝ) * ∑ f : S, v f
        = ∑ f : S, (Nat.choose n k : ℝ) * v f := Finset.mul_sum ..
      _ = ∑ f : S, (∑ row : (Fin k ↪o Fin n) × (Fin k → M),
            restrictionMatrix n k eval row f) * v f :=
          Finset.sum_congr rfl fun f _ ↦ by rw [sum_col_restrictionMatrix]
      _ = ∑ f : S, ∑ row : (Fin k ↪o Fin n) × (Fin k → M),
            restrictionMatrix n k eval row f * v f :=
          Finset.sum_congr rfl fun f _ ↦ Finset.sum_mul ..
      _ = ∑ row : (Fin k ↪o Fin n) × (Fin k → M),
            ∑ f : S, restrictionMatrix n k eval row f * v f := Finset.sum_comm
      _ = ∑ row : (Fin k ↪o Fin n) × (Fin k → M),
            (restrictionMatrix n k eval *ᵥ v) row := rfl
      _ = 0 := by simp [hv]
  have hch : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  exact (mul_eq_zero.mp hsum).resolve_left hch

/-- Unconditional upper bound: the degeneracy of any `p : S → ℝ` is at most
`Module.finrank ℝ (LinearMap.ker (restrictionMatrix n k eval).mulVecLin)`. -/
theorem degeneracy_le_finrank_ker (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) (p : S → ℝ) :
    degeneracy n k eval p ≤
      Module.finrank ℝ (LinearMap.ker (restrictionMatrix n k eval).mulVecLin) :=
  coveringDim_inter_stdSimplexSet_le p (LinearMap.ker (restrictionMatrix n k eval).mulVecLin)

/-- Exact degeneracy formula: when `k ≤ n` and `p` lies in the interior or on an open
codimension-`1` facet of `stdSimplexSet S`, the degeneracy of `p` equals
`Module.finrank ℝ (LinearMap.ker (restrictionMatrix n k eval).mulVecLin)`. -/
theorem degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet {n k : ℕ} (hk : k ≤ n)
    {M S : Type*} [DecidableEq M] [Finite M] [Fintype S] (eval : S → (Fin n → M))
    {p : S → ℝ}
    (hp : p ∈ stdSimplexInterior S ∨ p ∈ stdSimplexCodimOneFacet S) :
    degeneracy n k eval p =
      Module.finrank ℝ (LinearMap.ker (restrictionMatrix n k eval).mulVecLin) := by
  have hp_set : p ∈ stdSimplexSet S :=
    hp.elim (fun h ↦ stdSimplexInterior_subset_stdSimplexSet S h)
      (fun h ↦ stdSimplexCodimOneFacet_subset_stdSimplexSet S h)
  exact coveringDim_inter_stdSimplexSet_eq hp_set
    (ker_restrictionMatrix_le_zeroSum hk eval)
    ((mem_stdSimplexInterior_or_codimOneFacet_iff hp_set).mp hp)

/-- Exact degeneracy formula for interior points `p ∈ stdSimplexInterior S`. -/
theorem degeneracy_eq_finrank_ker_of_interior {n k : ℕ} (hk : k ≤ n)
    {M S : Type*} [DecidableEq M] [Finite M] [Fintype S] (eval : S → (Fin n → M))
    {p : S → ℝ} (hp : p ∈ stdSimplexInterior S) :
    degeneracy n k eval p =
      Module.finrank ℝ (LinearMap.ker (restrictionMatrix n k eval).mulVecLin) :=
  degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet hk eval (Or.inl hp)

/-- Exact degeneracy formula for open codimension-`1` facet points
`p ∈ stdSimplexCodimOneFacet S`. -/
theorem degeneracy_eq_finrank_ker_of_codimOneFacet {n k : ℕ} (hk : k ≤ n)
    {M S : Type*} [DecidableEq M] [Finite M] [Fintype S] (eval : S → (Fin n → M))
    {p : S → ℝ} (hp : p ∈ stdSimplexCodimOneFacet S) :
    degeneracy n k eval p =
      Module.finrank ℝ (LinearMap.ker (restrictionMatrix n k eval).mulVecLin) :=
  degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet hk eval (Or.inr hp)

end GeneralDegeneracyBounds

/-! ### 5. Two-Particle Two-Box Benchmark (`k = 1`, `n = 2`, `m = 2`) -/

section BenchmarkTwoByTwo

/-- The kernel generator `v = (1, -1, -1, 1)` on `Fin 2 → Fin 2`, assigning `+1` to diagonal
arrangements `f 0 = f 1` and `-1` to off-diagonal arrangements `f 0 ≠ f 1`. -/
def rmk122KernelVec : (Fin 2 → Fin 2) → ℝ :=
  fun f ↦ if f 0 = f 1 then 1 else -1

/-- The atomic distribution `e₁ = (1, 0, 0, 0)` on `Fin 2 → Fin 2` supported on `![0, 0]`. -/
def rmk122Atomic : (Fin 2 → Fin 2) → ℝ :=
  Pi.single (fun _ : Fin 2 ↦ (0 : Fin 2)) 1

/-- The uniform distribution `μ = (1/4, 1/4, 1/4, 1/4)` on `Fin 2 → Fin 2`. -/
noncomputable def rmk122Uniform : (Fin 2 → Fin 2) → ℝ :=
  fun _ ↦ (1 / 4 : ℝ)

private lemma sum_fin2_fin2 (g : (Fin 2 → Fin 2) → ℝ) :
    ∑ f : Fin 2 → Fin 2, g f =
      g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
  let e : Fin 4 ≃ (Fin 2 → Fin 2) :=
    { toFun := ![ ![0, 0], ![0, 1], ![1, 0], ![1, 1] ]
      invFun f := ⟨2 * (f 0).val + (f 1).val, by have := (f 0).isLt; have := (f 1).isLt; omega⟩
      left_inv i := by fin_cases i <;> rfl
      right_inv f := by
        funext r
        have h0 : f 0 = 0 ∨ f 0 = 1 := by omega
        have h1 : f 1 = 0 ∨ f 1 = 1 := by omega
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> fin_cases r <;> simp [h0, h1] }
  rw [← Fintype.sum_equiv e (fun i ↦ g (e i)) g (fun _ ↦ rfl), Fin.sum_univ_four]
  simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc]

private lemma fin2_fin2_cases (f : Fin 2 → Fin 2) :
    f = ![0, 0] ∨ f = ![0, 1] ∨ f = ![1, 0] ∨ f = ![1, 1] := by
  have h0 : f 0 = 0 ∨ f 0 = 1 := by omega
  have h1 : f 1 = 0 ∨ f 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; funext r; fin_cases r <;> simp [h0, h1]
  · right; left; funext r; fin_cases r <;> simp [h0, h1]
  · right; right; left; funext r; fin_cases r <;> simp [h0, h1]
  · right; right; right; funext r; fin_cases r <;> simp [h0, h1]

private lemma rmk122KernelVec_mem_ker :
    rmk122KernelVec ∈
      LinearMap.ker (restrictionMatrix 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2))).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, sum_fin2_fin2]
  simp only [restrictionMatrix_apply, id_eq, rmk122KernelVec]
  have hi : i 0 = 0 ∨ i 0 = 1 := by omega
  have hj : j 0 = 0 ∨ j 0 = 1 := by omega
  have hfun : ∀ f : Fin 2 → Fin 2, ((fun r : Fin 1 ↦ f (i r)) = j) ↔ f (i 0) = j 0 := fun f ↦
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun r ↦ by rw [Fin.eq_zero r]; exact h⟩
  simp_rw [hfun]
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]

/-- For `k = 1`, `n = 2`, `m = 2`, and `Σ_all = (Fin 2 → Fin 2)`, the kernel of
`(restrictionMatrix 2 1 id).mulVecLin` is spanned by `rmk122KernelVec = (1, -1, -1, 1)`. -/
theorem ker_restrictionMatrix_two_one_eq_span :
    LinearMap.ker (restrictionMatrix 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2))).mulVecLin =
      ℝ ∙ rmk122KernelVec := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hrow : ∀ (x y : Fin 2),
        (restrictionMatrix 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) *ᵥ w)
          (Finset.orderEmbOfFin {x} (Finset.card_singleton x), fun _ ↦ y) = 0 := fun x y ↦
      congrFun hw _
    have hsum_xy : ∀ (x y : Fin 2),
        (if (![0, 0] : Fin 2 → Fin 2) x = y then w ![0, 0] else 0) +
        (if (![0, 1] : Fin 2 → Fin 2) x = y then w ![0, 1] else 0) +
        (if (![1, 0] : Fin 2 → Fin 2) x = y then w ![1, 0] else 0) +
        (if (![1, 1] : Fin 2 → Fin 2) x = y then w ![1, 1] else 0) = 0 := fun x y ↦ by
      have h := hrow x y
      rw [Matrix.mulVec, dotProduct, sum_fin2_fin2] at h
      have hcond : ∀ f : Fin 2 → Fin 2,
          ((fun r : Fin 1 ↦ f (Finset.orderEmbOfFin {x} (Finset.card_singleton x) r)) =
            fun _ ↦ y) ↔ f x = y := fun f ↦
        ⟨fun hf ↦ by simpa [Finset.orderEmbOfFin_singleton] using congrFun hf 0,
         fun hf ↦ funext fun r ↦ by rw [Fin.eq_zero r, Finset.orderEmbOfFin_singleton]; exact hf⟩
      simpa only [restrictionMatrix_apply, id_eq, hcond, ite_mul, one_mul, zero_mul] using h
    have h00 := hsum_xy 0 0
    have h10 := hsum_xy 1 0
    have h11 := hsum_xy 1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, add_zero, zero_add] at h00 h10 h11
    rw [Submodule.mem_span_singleton]
    refine ⟨w ![0, 0], funext fun f ↦ ?_⟩
    rcases fin2_fin2_cases f with rfl | rfl | rfl | rfl <;>
      simp [rmk122KernelVec] <;> linarith
  · rw [Submodule.span_singleton_le_iff_mem]
    exact rmk122KernelVec_mem_ker

/-- The kernel of `restrictionMatrix 2 1 id` on `Fin 2 → Fin 2` has real dimension `1`. -/
theorem finrank_ker_restrictionMatrix_two_one :
    Module.finrank ℝ
      (LinearMap.ker (restrictionMatrix 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2))).mulVecLin) =
      1 := by
  rw [ker_restrictionMatrix_two_one_eq_span]
  refine finrank_span_singleton fun h ↦ ?_
  have h0 : rmk122KernelVec ![0, 0] = 0 := congrFun h ![0, 0]
  simp [rmk122KernelVec] at h0

/-- The atomic distribution `rmk122Atomic` lies in `stdSimplexSet (Fin 2 → Fin 2)`. -/
theorem rmk122Atomic_mem_stdSimplexSet :
    rmk122Atomic ∈ stdSimplexSet (Fin 2 → Fin 2) :=
  single_one_mem_stdSimplexSet _

/-- At the atomic distribution `e₁ = (1, 0, 0, 0)`, the solution set is `{e₁}`. -/
theorem solutionSet_two_one_atomic :
    solutionSet 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) rmk122Atomic = {rmk122Atomic} := by
  ext q
  rw [solutionSet_def, ker_restrictionMatrix_two_one_eq_span, Set.mem_inter_iff, Set.mem_vadd_set,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨w, hw, hpw⟩, hq⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨t, rfl⟩
    rw [vadd_eq_add] at hpw
    have h01 : 0 ≤ q ![0, 1] := hq.1 ![0, 1]
    have h11 : 0 ≤ q ![1, 1] := hq.1 ![1, 1]
    rw [← hpw] at h01 h11
    have hne01 : (![0, 1] : Fin 2 → Fin 2) ≠ fun _ ↦ 0 := fun h ↦ by
      have := congrFun h 1; simp at this
    have hne11 : (![1, 1] : Fin 2 → Fin 2) ≠ fun _ ↦ 0 := fun h ↦ by
      have := congrFun h 0; simp at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmk122Atomic, rmk122KernelVec,
      Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne11, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_ne_one, ↓reduceIte, zero_add] at h01 h11
    have ht : t = 0 := by linarith
    rw [← hpw, ht, zero_smul, add_zero]
  · rintro rfl
    exact ⟨⟨0, Submodule.zero_mem _, by simp [vadd_eq_add]⟩, rmk122Atomic_mem_stdSimplexSet⟩

/-- At the atomic distribution `e₁ = (1, 0, 0, 0)`, the degeneracy equals `0`. -/
theorem degeneracy_two_one_atomic :
    degeneracy 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) rmk122Atomic = 0 :=
  (degeneracy_eq_zero_iff_eq_singleton 2 1 id rmk122Atomic_mem_stdSimplexSet).mpr
    solutionSet_two_one_atomic

/-- The uniform distribution `μ = (1/4, 1/4, 1/4, 1/4)` lies in `stdSimplexInterior`. -/
theorem rmk122Uniform_mem_stdSimplexInterior :
    rmk122Uniform ∈ stdSimplexInterior (Fin 2 → Fin 2) := by
  refine ⟨fun _ ↦ by norm_num [rmk122Uniform], ?_⟩
  rw [sum_fin2_fin2]
  norm_num [rmk122Uniform]

/-- At the uniform distribution `μ = (1/4, 1/4, 1/4, 1/4)`, the degeneracy equals `1`. -/
theorem degeneracy_two_one_uniform :
    degeneracy 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) rmk122Uniform = 1 := by
  rw [degeneracy_eq_finrank_ker_of_interior (by omega) id rmk122Uniform_mem_stdSimplexInterior,
    finrank_ker_restrictionMatrix_two_one]
  norm_num

/-- Complete parametrization of the slice `(μ + ker M¹) ∩ Δ`: `q` lies in the solution set at
`rmk122Uniform` if and only if `q = rmk122Uniform + t • rmk122KernelVec` for some `|t| ≤ 1/4`. -/
theorem mem_solutionSet_two_one_uniform_iff (q : (Fin 2 → Fin 2) → ℝ) :
    q ∈ solutionSet 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) rmk122Uniform ↔
      ∃ t : ℝ, |t| ≤ 1 / 4 ∧ q = rmk122Uniform + t • rmk122KernelVec := by
  rw [solutionSet_def, ker_restrictionMatrix_two_one_eq_span, Set.mem_inter_iff, Set.mem_vadd_set]
  constructor
  · rintro ⟨⟨w, hw, hpw⟩, hq⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨t, rfl⟩
    rw [vadd_eq_add] at hpw
    have h00 : 0 ≤ q ![0, 0] := hq.1 ![0, 0]
    have h01 : 0 ≤ q ![0, 1] := hq.1 ![0, 1]
    rw [← hpw] at h00 h01
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmk122Uniform, rmk122KernelVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one] at h00 h01
    exact ⟨t, abs_le.mpr ⟨by linarith, by linarith⟩, hpw.symm⟩
  · rintro ⟨t, ht, rfl⟩
    have htb := abs_le.mp ht
    refine ⟨⟨t • rmk122KernelVec, Submodule.smul_mem _ t (Submodule.subset_span rfl),
        by simp [vadd_eq_add]⟩, ?_, ?_⟩
    · intro f
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmk122Uniform, rmk122KernelVec]
      split_ifs <;> linarith
    · rw [sum_fin2_fin2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmk122Uniform, rmk122KernelVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring

/-- Upper boundary point `μ + (1/4) • v = (1/2, 0, 0, 1/2)` in the solution set at `μ`. -/
theorem rmk122Uniform_add_quarter_mem :
    rmk122Uniform + (1 / 4 : ℝ) • rmk122KernelVec ∈
        solutionSet 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) rmk122Uniform ∧
      ∀ f : Fin 2 → Fin 2,
        (rmk122Uniform + (1 / 4 : ℝ) • rmk122KernelVec) f =
          if f 0 = f 1 then 1 / 2 else 0 := by
  refine ⟨(mem_solutionSet_two_one_uniform_iff _).mpr ⟨1 / 4, by norm_num, rfl⟩, fun f ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmk122Uniform, rmk122KernelVec]
  split_ifs <;> norm_num

/-- Lower boundary point `μ - (1/4) • v = (0, 1/2, 1/2, 0)` in the solution set at `μ`. -/
theorem rmk122Uniform_sub_quarter_mem :
    rmk122Uniform - (1 / 4 : ℝ) • rmk122KernelVec ∈
        solutionSet 2 1 (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) rmk122Uniform ∧
      ∀ f : Fin 2 → Fin 2,
        (rmk122Uniform - (1 / 4 : ℝ) • rmk122KernelVec) f =
          if f 0 = f 1 then 0 else 1 / 2 := by
  refine ⟨(mem_solutionSet_two_one_uniform_iff _).mpr
      ⟨-(1 / 4), by norm_num, by rw [sub_eq_add_neg, neg_smul]⟩, fun f ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rmk122Uniform, rmk122KernelVec]
  split_ifs <;> norm_num

/-- Boundary scaling counterexample: `μ + (1/2) • v` leaves the probability simplex `Δ` (its
`![0, 1]` entry equals `-1/4 < 0`). -/
theorem rmk122Uniform_add_half_notMem_stdSimplexSet :
    rmk122Uniform + (1 / 2 : ℝ) • rmk122KernelVec ∉ stdSimplexSet (Fin 2 → Fin 2) := by
  intro hmem
  have hneg := hmem.1 ![0, 1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmk122Uniform, rmk122KernelVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, ↓reduceIte] at hneg
  norm_num at hneg

/-- Boundary scaling counterexample: `μ - (1/2) • v` leaves the probability simplex `Δ` (its
`![0, 0]` entry equals `-1/4 < 0`). -/
theorem rmk122Uniform_sub_half_notMem_stdSimplexSet :
    rmk122Uniform - (1 / 2 : ℝ) • rmk122KernelVec ∉ stdSimplexSet (Fin 2 → Fin 2) := by
  intro hmem
  have hneg := hmem.1 ![0, 0]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rmk122Uniform, rmk122KernelVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at hneg
  norm_num at hneg

end BenchmarkTwoByTwo

/-! ### 6. Gram Matrix Kernel/Rank Invariance and General Gram Entry Formula -/

section GramMatrix

/-- Kernel invariance under the real Gram matrix: `ker (Mᵀ * M) = ker M` for any finite real
matrix `M : Matrix ι κ ℝ`. -/
theorem ker_transpose_mul_self_mulVecLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) :
    LinearMap.ker (Mᵀ * M).mulVecLin = LinearMap.ker M.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    have hdot : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
      calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v)
          = (v ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ v) := by rw [Matrix.vecMul_transpose]
        _ = v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) := (Matrix.dotProduct_mulVec v Mᵀ (M *ᵥ v)).symm
        _ = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  · intro hv
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- Kernel-dimension invariance under the real Gram matrix. -/
theorem finrank_ker_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) :
    Module.finrank ℝ (LinearMap.ker (Mᵀ * M).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
  rw [ker_transpose_mul_self_mulVecLin M]

/-- Rank invariance under the real Gram matrix: `Matrix.rank (Mᵀ * M) = Matrix.rank M`. -/
theorem rank_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    Matrix.rank (Mᵀ * M) = Matrix.rank M := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Mᵀ * M).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change Matrix.rank (Mᵀ * M) + _ = _ at h1
  change Matrix.rank M + _ = _ at h2
  rw [finrank_ker_transpose_mul_self M] at h1
  omega

/-- General Gram matrix entry formula for `restrictionMatrix n k eval`: entry `(f, g)` equals
`Nat.choose #{x : Fin n | eval f x = eval g x} k`. -/
theorem transpose_mul_restrictionMatrix_apply (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype M]
    (eval : S → (Fin n → M)) (f g : S) :
    ((restrictionMatrix n k eval)ᵀ * restrictionMatrix n k eval) f g =
      (Nat.choose (Finset.univ.filter fun x : Fin n ↦ eval f x = eval g x).card k : ℝ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ i : Fin k ↪o Fin n,
      (∑ j : Fin k → M,
          (restrictionMatrix n k eval)ᵀ f (i, j) * restrictionMatrix n k eval (i, j) g) =
        if (fun r ↦ eval f (i r)) = (fun r ↦ eval g (i r)) then 1 else 0 := fun i ↦ by
    simp only [Matrix.transpose_apply, restrictionMatrix_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (fun r ↦ eval f (i r))
      (fun j ↦ if (fun r ↦ eval g (i r)) = j then (1 : ℝ) else 0),
      ite_eq_left (Finset.mem_univ _)]
    by_cases h : (fun r ↦ eval f (i r)) = (fun r ↦ eval g (i r))
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  simp_rw [hinner]
  rw [Finset.sum_boole]
  congr 1
  let A : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ eval f x = eval g x
  rw [← Finset.card_powersetCard k A]
  refine Finset.card_bij (fun i _ ↦ Finset.univ.image i) (fun i hi ↦ ?_)
    (fun i₁ _ i₂ _ h ↦ ?_) (fun s hs ↦ ?_)
  · have hfg : (fun r ↦ eval f (i r)) = (fun r ↦ eval g (i r)) := (Finset.mem_filter.mp hi).2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hfg r⟩
    · rw [Finset.card_image_of_injective _ i.injective, Finset.card_univ, Fintype.card_fin]
  · exact (orderEmbFinEquivPowersetCard n k).injective (Subtype.ext h)
  · rcases Finset.mem_powersetCard.mp hs with ⟨hsA, hscard⟩
    refine ⟨s.orderEmbOfFin hscard, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun r ↦ ?_⟩,
      Finset.image_orderEmbOfFin_univ s hscard⟩
    exact (Finset.mem_filter.mp (hsA (Finset.orderEmbOfFin_mem s hscard r))).2

end GramMatrix

/-! ### 7. Random Bijections (`S_m`) -/

section RandomBijections

/-- The reduced-row `k`-th restriction matrix for random bijections `Σ_bij = Equiv.Perm (Fin m)`,
indexed by strictly increasing particle tuples `Fin k ↪o Fin m` and injective box tuples
`Fin k ↪ Fin m`. -/
def bijRestrictionMatrix (m k : ℕ) :
    Matrix ((Fin k ↪o Fin m) × (Fin k ↪ Fin m)) (Equiv.Perm (Fin m)) ℝ :=
  Matrix.of fun row σ ↦ if (fun r ↦ σ (row.1 r)) = (row.2 : Fin k → Fin m) then 1 else 0

theorem bijRestrictionMatrix_def (m k : ℕ) :
    bijRestrictionMatrix m k =
      Matrix.of fun row σ ↦ if (fun r ↦ σ (row.1 r)) = (row.2 : Fin k → Fin m) then 1 else 0 :=
  (rfl)

@[simp, grind =]
theorem bijRestrictionMatrix_apply (m k : ℕ) (i : Fin k ↪o Fin m) (j : Fin k ↪ Fin m)
    (σ : Equiv.Perm (Fin m)) :
    bijRestrictionMatrix m k (i, j) σ =
      if (fun r ↦ σ (i r)) = (j : Fin k → Fin m) then 1 else 0 := (rfl)

/-- Action of `bijRestrictionMatrix m k` on `p : Equiv.Perm (Fin m) → ℝ`. -/
theorem bijRestrictionMatrix_mulVec (m k : ℕ) (p : Equiv.Perm (Fin m) → ℝ)
    (i : Fin k ↪o Fin m) (j : Fin k ↪ Fin m) :
    (bijRestrictionMatrix m k *ᵥ p) (i, j) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
        (fun r ↦ σ (i r)) = (j : Fin k → Fin m)), p σ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [bijRestrictionMatrix_apply]
  split_ifs <;> simp

private lemma card_eq_perm_eq_fixedPointWeight (m : ℕ) (σ τ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun x : Fin m ↦ σ x = τ x).card = fixedPointWeight m (τ * σ⁻¹) := by
  rw [fixedPointWeight_def]
  refine Finset.card_bij (fun x _ ↦ σ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, σ.symm_apply_apply, hx]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨σ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply y⟩
    simpa [Equiv.Perm.mul_apply] using hy.symm

/-- Gram matrix identity for the full restriction matrix on `Equiv.Perm (Fin m)`:
`(M^k)ᵀ * M^k = A_Bin(S_m, F, k)`. -/
theorem transpose_mul_restrictionMatrix_perm (m k : ℕ) :
    (restrictionMatrix m k (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m)))ᵀ *
        restrictionMatrix m k (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m)) =
      realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)) := by
  ext σ τ
  rw [transpose_mul_restrictionMatrix_apply, realRightWalkMatrix_apply, binomialWeight_apply,
    card_eq_perm_eq_fixedPointWeight]

/-- Gram matrix identity for the reduced-row bijection restriction matrix on `Equiv.Perm (Fin m)`:
`(M^k_bij)ᵀ * M^k_bij = A_Bin(S_m, F, k)`. -/
theorem transpose_mul_bijRestrictionMatrix (m k : ℕ) :
    (bijRestrictionMatrix m k)ᵀ * bijRestrictionMatrix m k =
      realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)) := by
  rw [← transpose_mul_restrictionMatrix_perm]
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let j₀ : Fin k ↪ Fin m := i.toEmbedding.trans σ.toEmbedding
  have hj₀_val : (j₀ : Fin k → Fin m) = fun r ↦ σ (i r) := rfl
  have hlhs :
      (∑ j : Fin k ↪ Fin m,
          (bijRestrictionMatrix m k)ᵀ σ (i, j) * bijRestrictionMatrix m k (i, j) τ) =
        if (fun r ↦ τ (i r)) = (fun r ↦ σ (i r)) then 1 else 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp only [Matrix.transpose_apply, bijRestrictionMatrix_apply, hj₀_val, ↓reduceIte, one_mul]
    · intro j _ hj
      have hne : (fun r ↦ σ (i r)) ≠ (j : Fin k → Fin m) := fun h ↦
        hj (DFunLike.ext' (hj₀_val.trans h)).symm
      simp [Matrix.transpose_apply, bijRestrictionMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hrhs :
      (∑ j : Fin k → Fin m,
          (restrictionMatrix m k (fun π : Equiv.Perm (Fin m) ↦ (π : Fin m → Fin m)))ᵀ σ (i, j) *
            restrictionMatrix m k (fun π : Equiv.Perm (Fin m) ↦ (π : Fin m → Fin m)) (i, j) τ) =
        if (fun r ↦ τ (i r)) = (fun r ↦ σ (i r)) then 1 else 0 := by
    simp only [Matrix.transpose_apply, restrictionMatrix_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (fun r ↦ σ (i r))
      (fun j ↦ if (fun r ↦ τ (i r)) = j then (1 : ℝ) else 0), ite_eq_left (Finset.mem_univ _)]
  rw [hlhs, hrhs]

/-- The reduced-row bijection restriction matrix and the full restriction matrix on
`Equiv.Perm (Fin m)` have identical kernels. -/
theorem ker_bijRestrictionMatrix_eq_ker_restrictionMatrix (m k : ℕ) :
    LinearMap.ker (bijRestrictionMatrix m k).mulVecLin =
      LinearMap.ker
        (restrictionMatrix m k (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m))).mulVecLin := by
  rw [← ker_transpose_mul_self_mulVecLin, transpose_mul_bijRestrictionMatrix,
    ← transpose_mul_restrictionMatrix_perm, ker_transpose_mul_self_mulVecLin]

/-- The kernel of `bijRestrictionMatrix m k` coincides with the kernel of the binomial Cayley
adjacency matrix on `Equiv.Perm (Fin m)`. -/
theorem ker_bijRestrictionMatrix_eq_ker_realRightWalkMatrix (m k : ℕ) :
    LinearMap.ker (bijRestrictionMatrix m k).mulVecLin =
      LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)))) := by
  rw [← ker_transpose_mul_self_mulVecLin, transpose_mul_bijRestrictionMatrix, Matrix.toLin'_apply']

/-- The kernel of `restrictionMatrix m k` on `Equiv.Perm (Fin m)` coincides with the kernel of
the binomial Cayley adjacency matrix on `Equiv.Perm (Fin m)`. -/
theorem ker_restrictionMatrix_perm_eq_ker_realRightWalkMatrix (m k : ℕ) :
    LinearMap.ker
        (restrictionMatrix m k (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m))).mulVecLin =
      LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)))) := by
  rw [← ker_bijRestrictionMatrix_eq_ker_restrictionMatrix,
    ker_bijRestrictionMatrix_eq_ker_realRightWalkMatrix]

/-- For `k ≤ m`, the rank of `bijRestrictionMatrix m k` equals the number of permutations in
`Equiv.Perm (Fin m)` admitting an `(m - k)`-increasing subsequence. -/
theorem rank_bijRestrictionMatrix_eq_card_hasIncreasingSubseq {m k : ℕ} (hk : k ≤ m) :
    Matrix.rank (bijRestrictionMatrix m k) =
      Fintype.card {σ : Equiv.Perm (Fin m) // HasIncreasingSubseq σ (m - k)} := by
  rw [← rank_transpose_mul_self, transpose_mul_bijRestrictionMatrix]
  exact rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq hk

/-- For `k ≤ m`, the rank of `restrictionMatrix m k` on `Equiv.Perm (Fin m)` equals the number of
permutations in `Equiv.Perm (Fin m)` admitting an `(m - k)`-increasing subsequence. -/
theorem rank_restrictionMatrix_perm_eq_card_hasIncreasingSubseq {m k : ℕ} (hk : k ≤ m) :
    Matrix.rank
        (restrictionMatrix m k (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m))) =
      Fintype.card {σ : Equiv.Perm (Fin m) // HasIncreasingSubseq σ (m - k)} := by
  rw [← rank_transpose_mul_self, transpose_mul_restrictionMatrix_perm]
  exact rank_realRightWalkMatrix_fixedPointWeight_eq_card_hasIncreasingSubseq hk

/-- For `k ≤ m`, the kernel dimension of `restrictionMatrix m k` on `Equiv.Perm (Fin m)` equals
the number of permutations in `Equiv.Perm (Fin m)` with no `(m - k)`-increasing subsequence. -/
theorem finrank_ker_restrictionMatrix_perm_eq_card_no_increasingSubseq {m k : ℕ} (hk : k ≤ m) :
    Module.finrank ℝ (LinearMap.ker
        (restrictionMatrix m k (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m))).mulVecLin) =
      Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} := by
  rw [ker_restrictionMatrix_perm_eq_ker_realRightWalkMatrix]
  exact finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq hk

/-- Upper bound for random bijections: for `k ≤ m`, the degeneracy of any `p` on
`Equiv.Perm (Fin m)` is at most the number of permutations with no `(m - k)`-increasing
subsequence. -/
theorem degeneracy_perm_le {m k : ℕ} (hk : k ≤ m) (p : Equiv.Perm (Fin m) → ℝ) :
    degeneracy m k (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m)) p ≤
      (Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} : ℕ) := by
  rw [← finrank_ker_restrictionMatrix_perm_eq_card_no_increasingSubseq hk]
  exact degeneracy_le_finrank_ker m k _ p

/-- Exact degeneracy formula for random bijections: for `k ≤ m` and `p` in the interior or on an
open codimension-`1` facet of `stdSimplexSet (Equiv.Perm (Fin m))`, the degeneracy of `p` equals
the number of permutations with no `(m - k)`-increasing subsequence. -/
theorem degeneracy_perm_eq_of_interior_or_codimOneFacet {m k : ℕ} (hk : k ≤ m)
    {p : Equiv.Perm (Fin m) → ℝ}
    (hp : p ∈ stdSimplexInterior (Equiv.Perm (Fin m)) ∨
      p ∈ stdSimplexCodimOneFacet (Equiv.Perm (Fin m))) :
    degeneracy m k (fun σ : Equiv.Perm (Fin m) ↦ (σ : Fin m → Fin m)) p =
      (Fintype.card {σ : Equiv.Perm (Fin m) // ¬ HasIncreasingSubseq σ (m - k)} : ℕ) := by
  rw [← finrank_ker_restrictionMatrix_perm_eq_card_no_increasingSubseq hk]
  exact degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet hk _ hp

/-- Concrete non-vacuity witness on `S_3` (`m = 3`, `k = 1`): `bijRestrictionMatrix 3 1` has
rank `5`, and the uniform distribution on `Equiv.Perm (Fin 3)` has degeneracy `1`. -/
theorem witness_permFinThree_particle_box :
    Matrix.rank (bijRestrictionMatrix 3 1) = 5 ∧
      degeneracy 3 1 (fun σ : Equiv.Perm (Fin 3) ↦ (σ : Fin 3 → Fin 3))
        (fun _ ↦ (1 / 6 : ℝ)) = 1 := by
  have hcard : Fintype.card {σ : Equiv.Perm (Fin 3) // HasIncreasingSubseq σ 2} = 5 ∧
      Fintype.card {σ : Equiv.Perm (Fin 3) // ¬ HasIncreasingSubseq σ 2} = 1 := by
    have h6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    have hno : Fintype.card {σ : Equiv.Perm (Fin 3) // ¬ HasIncreasingSubseq σ 2} = 1 := by
      have hw := witness_permFinThree_rsk_and_tensorRep.2.2.2.2.2.1
      rw [← finrank_ker_realRightWalkMatrix_fixedPointWeight_eq_card_no_increasingSubseq
        (m := 3) (k := 1) (by omega)]
      exact hw
    have hcomp := Fintype.card_subtype_compl (fun σ : Equiv.Perm (Fin 3) ↦ HasIncreasingSubseq σ 2)
    have hle : Fintype.card {σ : Equiv.Perm (Fin 3) // HasIncreasingSubseq σ 2} ≤ 6 :=
      h6 ▸ Fintype.card_subtype_le _
    omega
  refine ⟨?_, ?_⟩
  · rw [rank_bijRestrictionMatrix_eq_card_hasIncreasingSubseq (by omega)]
    exact hcard.1
  · have hunif : (fun _ : Equiv.Perm (Fin 3) ↦ (1 / 6 : ℝ)) ∈
        stdSimplexInterior (Equiv.Perm (Fin 3)) := by
      refine ⟨fun _ ↦ by norm_num, ?_⟩
      simp [Fintype.card_perm, Fintype.card_fin]
      norm_num
    rw [degeneracy_perm_eq_of_interior_or_codimOneFacet (by omega) (Or.inl hunif), hcard.2]
    norm_num

end RandomBijections

end Papers.arxiv_2305_11249
