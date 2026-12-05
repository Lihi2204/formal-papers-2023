module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi,
"A hook formula for eigenvalues of k-point fixing graph", arXiv:2302.00929 (v1),
https://arxiv.org/abs/2302.00929v1. Original paper copyright (c) 2023 Mahdi Ebrahimi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See Papers/arxiv_2302_00929/README.md.
-/
public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Arrangement Graphs, $k$-Point Fixing Graphs, and Zieschang's Character Eigenvalue Formula

This module formalizes the foundational graph-theoretic and representation-theoretic constructions
from Section 1 of Mahdi Ebrahimi, *A hook formula for eigenvalues of $k$-point fixing graph*
(`arXiv:2302.00929v1`, `main.tex`, lines 41--70 and 99--100) under
standard Lean axioms, inside `namespace Papers.arxiv_2302_00929`:

1. **Arrangement graph $A(n, k, r)$**: modeled on $k$-permutations `Fin k ↪ Fin n`, with
   transitive post-composition automorphisms (`arrangementGraphPermIso`) and vertex regularity
   (`isRegularOfDegree_arrangementGraph`, `exists_isRegularOfDegree_arrangementGraph`).
2. **$k$-point fixing graph $\mathcal{F}(n, k) = \Gamma(\mathfrak{S}_n, S(n, k))$**: right Cayley
   graph on `Equiv.Perm (Fin n)` over `Equiv.Perm.rencontres (Fin n) k` (`pointFixingGraph`),
   fixed-point adjacency characterizations for $k < n$, agreement with `SimpleGraph.mulCayley`,
   graph isomorphisms with $A(n, n, n - k)$ ($k \le n$) and `Equiv.Perm.derangementGraph ⊤`
   ($k = 0$), equality with `SimpleGraph.transpositionGraph n` at $k = n - 2$ ($n \ge 2$), and
   $|S(n, k)|$-regularity for $k < n$.
3. **Zieschang's eigenvalue formula $\eta_\lambda(k)$ and integrality**: character-sum formulas for
   `pointFixingEigenval`, Zieschang's characteristic polynomial, spectrum multiset, and
   multiplicity specializations for $k < n$, the $k = 0$ derangement and $k = n - 2$ total-content
   bridges, and integrality of all eigenvalues of $\mathcal{F}(n, k)$.

## Main declarations

- `arrangementGraph`, `arrangementGraphPermIso`, `isRegularOfDegree_arrangementGraph`:
  $(n, k, r)$-arrangement graph $A(n, k, r)$ and its vertex regularity.
- `pointFixingGraph`, `pointFixingGraphIsoArrangement`, `pointFixingGraphZeroIsoDerangementGraph`,
  `pointFixingGraph_sub_two_eq_transpositionGraph`: $k$-point fixing graph $\mathcal{F}(n, k)$ and
  its arrangement, derangement, and transposition identifications.
- `normalCayley_spectrumMultiset`, `normalCayley_eigenvalueMultiplicity`,
  `mem_spectrumMultiset_normalCayley_iff_exists_isIrreducible`: Zieschang's general normal Cayley
  spectrum.
- `pointFixingEigenval`, `charpoly_adjMatrix_pointFixingGraph`, `spectrumMultiset_pointFixingGraph`,
  `eigenvalueMultiplicity_pointFixingGraph`,
  `exists_int_eq_of_mem_spectrumMultiset_pointFixingGraph`:
  Zieschang eigenvalue formula and integrality of $\mathcal{F}(n, k)$.

## Source correspondence

- `main.tex`, Section 1:
  - Line 58 ($A(n, k, r)$ and regularity): `arrangementGraph`, `arrangementGraphPermIso`,
    `exists_arrangementGraphPermIso_apply_eq`, `isRegularOfDegree_arrangementGraph`,
    `exists_isRegularOfDegree_arrangementGraph`.
  - Lines 42 and 60 ($\mathcal{F}(n, k) := \Gamma(\mathfrak{S}_n, S(n, k))$,
    $\mathcal{F}(n, k) = A(n, n, n - k)$, and integrality): `pointFixingGraph`,
    `pointFixingGraph_adj_iff_fixedPointCount`, `pointFixingGraphIsoArrangement`,
    `pointFixingGraphZeroIsoDerangementGraph`, `isRegularOfDegree_pointFixingGraph`,
    `exists_int_eq_pointFixingEigenval`, `exists_int_eq_of_mem_spectrumMultiset_pointFixingGraph`.
  -  (lines 64--69, Zieschang's normal Cayley spectrum for $\Gamma(G, S)$ and
    $\mathcal{F}(n, k)$):
    `normalCayley_spectrumMultiset`, `normalCayley_eigenvalueMultiplicity`,
    `mem_spectrumMultiset_normalCayley_iff_exists_isIrreducible`,
    `pointFixingEigenval`, `pointFixingEigenval_eq_sum_spechtChar_div_finrank`,
    `pointFixingEigenval_eq_sum_spechtChar_div_standardCount`,
    `charpoly_adjMatrix_pointFixingGraph`, `spectrumMultiset_pointFixingGraph`,
    `eigenvalueMultiplicity_pointFixingGraph`, `mem_spectrumMultiset_pointFixingGraph_iff`,
    `pointFixingEigenval_mem_spectrumMultiset`,
    `pointFixingEigenval_zero_eq_normalCayleyCharVal_derangements`.
  - Lines 99--100 ($T_n = \mathcal{F}(n, n - 2)$): `pointFixingGraph_sub_two_eq_transpositionGraph`,
    `pointFixingEigenval_sub_two_eq_totalContent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00929

open SimpleGraph
open scoped BigOperators Matrix Pointwise Polynomial

/-! ### 1. The Arrangement Graph $A(n, k, r)$ -/

section ArrangementGraph

/-- The **$(n, k, r)$-arrangement graph** $A(n, k, r)$ on $k$-permutations `Fin k ↪ Fin n`, with
distinct $k$-permutations adjacent iff they differ in exactly $r$ positions. -/
def arrangementGraph (n k r : ℕ) : SimpleGraph (Fin k ↪ Fin n) where
  Adj f g := f ≠ g ∧ (Finset.univ.filter fun i : Fin k ↦ f i ≠ g i).card = r
  symm := ⟨fun f g ⟨hne, hcard⟩ ↦ ⟨hne.symm, by rw [← hcard]; congr 1; ext i; simp [ne_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `arrangementGraph`. -/
theorem arrangementGraph_def (n k r : ℕ) :
    arrangementGraph n k r =
      { Adj := fun f g ↦ f ≠ g ∧ (Finset.univ.filter fun i : Fin k ↦ f i ≠ g i).card = r
        symm := ⟨fun f g ⟨hne, hcard⟩ ↦
          ⟨hne.symm, by rw [← hcard]; congr 1; ext i; simp [ne_comm]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem arrangementGraph_adj {n k r : ℕ} {f g : Fin k ↪ Fin n} :
    (arrangementGraph n k r).Adj f g ↔
      f ≠ g ∧ (Finset.univ.filter fun i : Fin k ↦ f i ≠ g i).card = r := Iff.rfl

/-- For $r \ge 1$, $f$ and $g$ are adjacent in `arrangementGraph n k r` iff they differ
in $r$ positions. -/
theorem arrangementGraph_adj_of_pos {n k r : ℕ} (hr : 1 ≤ r) {f g : Fin k ↪ Fin n} :
    (arrangementGraph n k r).Adj f g ↔
      (Finset.univ.filter fun i : Fin k ↦ f i ≠ g i).card = r := by
  rw [arrangementGraph_adj]
  refine ⟨And.right, fun hcard ↦ ⟨fun hfg ↦ ?_, hcard⟩⟩
  subst hfg
  simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty] at hcard
  omega

/-- Decidable adjacency instance for `arrangementGraph n k r`. -/
instance instDecidableRelArrangementGraphAdj (n k r : ℕ) :
    DecidableRel (arrangementGraph n k r).Adj := fun f g ↦
  decidable_of_iff
    ((∃ i : Fin k, f i ≠ g i) ∧ (Finset.univ.filter fun i : Fin k ↦ f i ≠ g i).card = r)
    (by rw [arrangementGraph_adj, DFunLike.ne_iff])

/-- Post-composition by $\sigma \in \mathfrak{S}_n$ as a graph automorphism of
`arrangementGraph n k r`. -/
def arrangementGraphPermIso (n k r : ℕ) (σ : Equiv.Perm (Fin n)) :
    arrangementGraph n k r ≃g arrangementGraph n k r where
  toEquiv :=
    { toFun := fun f ↦ f.trans σ.toEmbedding
      invFun := fun f ↦ f.trans σ⁻¹.toEmbedding
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun f ↦ by ext i; simp }
  map_rel_iff' {f g} := by
    change (arrangementGraph n k r).Adj (f.trans σ.toEmbedding) (g.trans σ.toEmbedding) ↔
      (arrangementGraph n k r).Adj f g
    simp only [arrangementGraph_adj, DFunLike.ne_iff, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, σ.injective.ne_iff]

/-- Definitional expansion of `arrangementGraphPermIso`. -/
theorem arrangementGraphPermIso_def (n k r : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin k ↪ Fin n) :
    arrangementGraphPermIso n k r σ f = f.trans σ.toEmbedding := rfl

@[simp, grind =]
theorem arrangementGraphPermIso_apply (n k r : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin k ↪ Fin n) :
    arrangementGraphPermIso n k r σ f = f.trans σ.toEmbedding := rfl

@[simp, grind =]
theorem arrangementGraphPermIso_symm (n k r : ℕ) (σ : Equiv.Perm (Fin n)) :
    (arrangementGraphPermIso n k r σ).symm = arrangementGraphPermIso n k r σ⁻¹ := rfl

@[simp]
theorem arrangementGraphPermIso_symm_apply (n k r : ℕ) (σ : Equiv.Perm (Fin n))
    (f : Fin k ↪ Fin n) :
    (arrangementGraphPermIso n k r σ).symm f = f.trans σ⁻¹.toEmbedding := rfl

@[simp]
theorem arrangementGraphPermIso_one (n k r : ℕ) :
    arrangementGraphPermIso n k r 1 = SimpleGraph.Iso.refl := by ext f i; simp

@[simp]
theorem arrangementGraphPermIso_mul (n k r : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    arrangementGraphPermIso n k r (σ * τ) =
      (arrangementGraphPermIso n k r τ).trans (arrangementGraphPermIso n k r σ) := by
  ext f i; simp

private noncomputable def embRangeEquiv {n k : ℕ} (f : Fin k ↪ Fin n) :
    Fin k ≃ {x : Fin n // x ∈ Finset.univ.map f} where
  toFun i := ⟨f i, Finset.mem_map_of_mem f (Finset.mem_univ i)⟩
  invFun x := (Finset.mem_map.mp x.2).choose
  left_inv i :=
    f.injective (Finset.mem_map.mp (Finset.mem_map_of_mem f (Finset.mem_univ i))).choose_spec.2
  right_inv x := Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2

/-- The post-composition action of $\mathfrak{S}_n$ on `arrangementGraph n k r` is
transitive on vertices. -/
theorem exists_arrangementGraphPermIso_apply_eq {n k r : ℕ} (f g : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), arrangementGraphPermIso n k r σ f = g := by
  let Sf : Finset (Fin n) := Finset.univ.map f
  let Sg : Finset (Fin n) := Finset.univ.map g
  have hcompl : Fintype.card {x : Fin n // x ∉ Sf} = Fintype.card {x : Fin n // x ∉ Sg} := by
    rw [Fintype.card_of_subtype Sfᶜ (fun _ ↦ Finset.mem_compl),
      Fintype.card_of_subtype Sgᶜ (fun _ ↦ Finset.mem_compl),
      Finset.card_compl, Finset.card_compl, Finset.card_map, Finset.card_map]
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ Sf)).symm.trans
      ((Equiv.sumCongr ((embRangeEquiv f).symm.trans (embRangeEquiv g))
        (Fintype.equivOfCardEq hcompl)).trans (Equiv.sumCompl (· ∈ Sg)))
  refine ⟨σ, DFunLike.ext _ _ fun i ↦ ?_⟩
  have hmem : f i ∈ Sf := Finset.mem_map_of_mem f (Finset.mem_univ i)
  have heq : (Equiv.sumCompl (· ∈ Sf)).symm (f i) = Sum.inl ⟨f i, hmem⟩ :=
    (Equiv.sumCompl (· ∈ Sf)).injective (by simp)
  change σ (f i) = g i
  simp [σ, heq, embRangeEquiv]

/-- For $k \le n$, `arrangementGraph n k r` is regular of degree equal to the degree of
`Fin.castLEEmb hk`. -/
theorem isRegularOfDegree_arrangementGraph {n k : ℕ} (hk : k ≤ n) (r : ℕ) :
    (arrangementGraph n k r).IsRegularOfDegree
      ((arrangementGraph n k r).degree (Fin.castLEEmb hk)) := by
  intro f
  obtain ⟨σ, rfl⟩ := exists_arrangementGraphPermIso_apply_eq (r := r) (Fin.castLEEmb hk) f
  exact (arrangementGraphPermIso n k r σ).degree_eq (Fin.castLEEmb hk)

/-- Every arrangement graph `arrangementGraph n k r` is regular of some degree $d$. -/
theorem exists_isRegularOfDegree_arrangementGraph (n k r : ℕ) :
    ∃ d : ℕ, (arrangementGraph n k r).IsRegularOfDegree d := by
  rcases le_or_gt k n with hk | hgt
  · exact ⟨_, isRegularOfDegree_arrangementGraph hk r⟩
  · refine ⟨0, fun f ↦ False.elim ?_⟩
    have hle : k ≤ n := by simpa using Fintype.card_le_of_embedding f
    omega

end ArrangementGraph

/-! ### 2. Rencontre Connection Sets and the $k$-Point Fixing Graph $\mathcal{F}(n, k)$ -/

section RencontreSet

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (α) in
/-- The set of $k$-rencontres in $\mathrm{Perm}(\alpha)$ is closed under group inversion. -/
theorem coe_rencontres_inv (k : ℕ) :
    (Equiv.Perm.rencontres α k : Set (Equiv.Perm α))⁻¹ =
      (Equiv.Perm.rencontres α k : Set (Equiv.Perm α)) := by
  ext σ
  simp only [Set.mem_inv, Finset.mem_coe, Equiv.Perm.mem_rencontres_iff,
    Equiv.Perm.fixedPointCount_inv]

/-- Any conjugate $\tau \sigma \tau^{-1}$ of $\sigma \in \mathrm{rencontres}\; \alpha\; k$ belongs
to `Equiv.Perm.rencontres α k`. -/
theorem conj_mem_rencontres {σ : Equiv.Perm α} {k : ℕ} (hσ : σ ∈ Equiv.Perm.rencontres α k)
    (τ : Equiv.Perm α) :
    τ * σ * τ⁻¹ ∈ Equiv.Perm.rencontres α k := by
  rw [Equiv.Perm.mem_rencontres_iff] at hσ ⊢
  rw [Equiv.Perm.fixedPointCount_conj, hσ]

/-- Conjugation in $\mathrm{Perm}(\alpha)$ preserves membership in `Equiv.Perm.rencontres α k`. -/
theorem conj_mem_rencontres_iff (τ σ : Equiv.Perm α) (k : ℕ) :
    τ * σ * τ⁻¹ ∈ Equiv.Perm.rencontres α k ↔ σ ∈ Equiv.Perm.rencontres α k := by
  simp only [Equiv.Perm.mem_rencontres_iff, Equiv.Perm.fixedPointCount_conj]

/-- For $k < n$, the identity permutation does not belong to `Equiv.Perm.rencontres (Fin n) k`. -/
theorem one_notMem_rencontres_of_lt {n k : ℕ} (hk : k < n) :
    (1 : Equiv.Perm (Fin n)) ∉ Equiv.Perm.rencontres (Fin n) k := by
  rw [Equiv.Perm.mem_rencontres_iff, Equiv.Perm.fixedPointCount_one, Fintype.card_fin]
  exact hk.ne'

variable (α) in
/-- Coercing `Equiv.Perm.rencontres α 0` to `Set (Equiv.Perm α)` yields `derangements α`. -/
theorem coe_rencontres_zero :
    (Equiv.Perm.rencontres α 0 : Set (Equiv.Perm α)) = derangements α := by
  rw [Equiv.Perm.rencontres_zero, Set.coe_toFinset]

/-- For $n \ge 2$, `Equiv.Perm.rencontres (Fin n) (n - 2)` coincides with the set of
transpositions in $\mathfrak{S}_n$. -/
theorem coe_rencontres_sub_two_eq_setOf_isSwap {n : ℕ} (hn : 2 ≤ n) :
    (Equiv.Perm.rencontres (Fin n) (n - 2) : Set (Equiv.Perm (Fin n))) =
      {σ : Equiv.Perm (Fin n) | σ.IsSwap} := by
  ext σ
  simp only [Finset.mem_coe, Equiv.Perm.mem_rencontres_iff, Set.mem_ofPred_eq,
    ← Equiv.Perm.card_support_eq_two]
  have hsum := Equiv.Perm.fixedPointCount_add_card_support σ
  rw [Fintype.card_fin] at hsum; omega

end RencontreSet

section PointFixingGraph

private lemma one_notMem_coe_rencontres {n k : ℕ} (hk : k < n) :
    (1 : Equiv.Perm (Fin n)) ∉ (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n))) :=
  Finset.mem_coe.not.mpr (one_notMem_rencontres_of_lt hk)

private lemma isConjInvariant_coe_rencontres (n k : ℕ) :
    ∀ s ∈ (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n))),
      ∀ t : Equiv.Perm (Fin n),
        t * s * t⁻¹ ∈ (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n))) :=
  fun _ hs t ↦ conj_mem_rencontres hs t

/-- The **$k$-point fixing graph** $\mathcal{F}(n, k) = \Gamma(\mathfrak{S}_n, S(n, k))$ on
`Equiv.Perm (Fin n)`, generated by `Equiv.Perm.rencontres (Fin n) k`. -/
def pointFixingGraph (n k : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  rightCayley (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n)))

/-- Definitional unfolding of `pointFixingGraph`. -/
theorem pointFixingGraph_def (n k : ℕ) :
    pointFixingGraph n k =
      rightCayley (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n))) := rfl

@[simp, grind =]
theorem pointFixingGraph_adj {n k : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    (pointFixingGraph n k).Adj σ τ ↔ σ ≠ τ ∧ (τ * σ⁻¹).fixedPointCount = k := by
  rw [pointFixingGraph_def, rightCayley_adj_of_symm (coe_rencontres_inv (Fin n) k),
    Finset.mem_coe, Equiv.Perm.mem_rencontres_iff]

/-- Decidable adjacency instance for `pointFixingGraph n k`. -/
instance instDecidableRelPointFixingGraphAdj (n k : ℕ) :
    DecidableRel (pointFixingGraph n k).Adj := fun σ τ ↦
  decidable_of_iff (σ ≠ τ ∧ (τ * σ⁻¹).fixedPointCount = k) pointFixingGraph_adj.symm

/-- For $k < n$, $\sigma$ and $\tau$ are adjacent in `pointFixingGraph n k` iff
$\tau \sigma^{-1}$ fixes exactly $k$ points. -/
theorem pointFixingGraph_adj_iff_mul_inv_fixedPointCount {n k : ℕ} (hk : k < n)
    (σ τ : Equiv.Perm (Fin n)) :
    (pointFixingGraph n k).Adj σ τ ↔ (τ * σ⁻¹).fixedPointCount = k := by
  rw [pointFixingGraph_def,
    rightCayley_adj_iff_mem_of_notMem_one (one_notMem_coe_rencontres hk)
      (coe_rencontres_inv (Fin n) k),
    Finset.mem_coe, Equiv.Perm.mem_rencontres_iff]

/-- For $k < n$, $\sigma$ and $\tau$ are adjacent in `pointFixingGraph n k` iff
$\sigma \tau^{-1}$ fixes exactly $k$ points. -/
theorem pointFixingGraph_adj_iff_fixedPointCount {n k : ℕ} (hk : k < n)
    (σ τ : Equiv.Perm (Fin n)) :
    (pointFixingGraph n k).Adj σ τ ↔ (σ * τ⁻¹).fixedPointCount = k := by
  rw [pointFixingGraph_adj_iff_mul_inv_fixedPointCount hk]
  have hinv : (σ * τ⁻¹)⁻¹ = τ * σ⁻¹ := by simp [mul_inv_rev]
  rw [← Equiv.Perm.fixedPointCount_inv (σ * τ⁻¹), hinv]

/-- Because `Equiv.Perm.rencontres (Fin n) k` is conjugation-invariant,
`pointFixingGraph n k` equals `SimpleGraph.mulCayley`. -/
theorem pointFixingGraph_eq_mulCayley (n k : ℕ) :
    pointFixingGraph n k =
      mulCayley (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n))) :=
  rightCayley_eq_mulCayley_of_isConjInvariant (isConjInvariant_coe_rencontres n k)

/-- Graph isomorphism $\mathcal{F}(n, k) \simeq_g A(n, n, n - k)$ for $k \le n$, given on vertices
by `Equiv.toEmbedding`. -/
noncomputable def pointFixingGraphIsoArrangement (n k : ℕ) (hk : k ≤ n) :
    pointFixingGraph n k ≃g arrangementGraph n n (n - k) where
  toEquiv :=
    { toFun := fun σ ↦ σ.toEmbedding
      invFun := fun f ↦
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
      left_inv := fun σ ↦ by ext i; simp
      right_inv := fun f ↦ by ext i; simp }
  map_rel_iff' {σ τ} := by
    change (arrangementGraph n n (n - k)).Adj σ.toEmbedding τ.toEmbedding ↔
      (pointFixingGraph n k).Adj σ τ
    rw [arrangementGraph_adj, pointFixingGraph_adj]
    have hne : σ.toEmbedding ≠ τ.toEmbedding ↔ σ ≠ τ := by simp [DFunLike.ne_iff]
    have hsupp : (Finset.univ.filter fun i : Fin n ↦ σ i ≠ τ i).card = (τ * σ⁻¹).support.card :=
      Finset.card_equiv σ fun i ↦ by simp [Equiv.Perm.inv_def, ne_comm]
    have hsum := Equiv.Perm.fixedPointCount_add_card_support (τ * σ⁻¹)
    rw [Fintype.card_fin] at hsum
    simp only [hne, Equiv.toEmbedding_apply, hsupp]
    exact and_congr_right fun _ ↦ by omega

@[simp, grind =]
theorem pointFixingGraphIsoArrangement_apply (n k : ℕ) (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    pointFixingGraphIsoArrangement n k hk σ = σ.toEmbedding := rfl

/-- The derangement graph on a subgroup `G ≤ Equiv.Perm α`: distinct elements `x, y ∈ G` are
adjacent iff `x * y⁻¹` is a derangement of `α`. -/
def Equiv.Perm.derangementGraph {α : Type*} (G : Subgroup (Equiv.Perm α)) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x : Equiv.Perm α) * (y : Equiv.Perm α)⁻¹ ∈ derangements α
  symm := ⟨fun x y ⟨hne, hder⟩ ↦ ⟨hne.symm, by
    have hinv : (y : Equiv.Perm α) * (x : Equiv.Perm α)⁻¹ =
        ((x : Equiv.Perm α) * (y : Equiv.Perm α)⁻¹)⁻¹ := by simp [mul_inv_rev]
    rw [hinv]
    exact (_root_.Equiv.Perm.inv_mem_derangements_iff _).mpr hder⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem Equiv.Perm.derangementGraph_adj_iff {α : Type*} (G : Subgroup (Equiv.Perm α))
    (x y : G) :
    (Equiv.Perm.derangementGraph G).Adj x y ↔
      x ≠ y ∧ (x : Equiv.Perm α) * (y : Equiv.Perm α)⁻¹ ∈ derangements α := Iff.rfl

/-- Graph isomorphism between $\mathcal{F}(n, 0)$ and `Equiv.Perm.derangementGraph ⊤`. -/
def pointFixingGraphZeroIsoDerangementGraph (n : ℕ) :
    pointFixingGraph n 0 ≃g
      Equiv.Perm.derangementGraph (⊤ : Subgroup (Equiv.Perm (Fin n))) where
  toEquiv := Subgroup.topEquiv.symm.toEquiv
  map_rel_iff' {σ τ} := by
    change (Equiv.Perm.derangementGraph (⊤ : Subgroup (Equiv.Perm (Fin n)))).Adj
        (Subgroup.topEquiv.symm σ) (Subgroup.topEquiv.symm τ) ↔
      (pointFixingGraph n 0).Adj σ τ
    rw [Equiv.Perm.derangementGraph_adj_iff, pointFixingGraph_adj,
      Subgroup.topEquiv.symm.injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    change σ * τ⁻¹ ∈ derangements (Fin n) ↔ (τ * σ⁻¹).fixedPointCount = 0
    rw [Equiv.Perm.mem_derangements_iff_fixedPointCount_eq_zero]
    have hinv : (σ * τ⁻¹)⁻¹ = τ * σ⁻¹ := by simp [mul_inv_rev]
    rw [← Equiv.Perm.fixedPointCount_inv (σ * τ⁻¹), hinv]

@[simp, grind =]
theorem coe_pointFixingGraphZeroIsoDerangementGraph_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (pointFixingGraphZeroIsoDerangementGraph n σ : Equiv.Perm (Fin n)) = σ := rfl

@[simp, grind =]
theorem pointFixingGraphZeroIsoDerangementGraph_symm_apply (n : ℕ)
    (x : (⊤ : Subgroup (Equiv.Perm (Fin n)))) :
    (pointFixingGraphZeroIsoDerangementGraph n).symm x = (x : Equiv.Perm (Fin n)) := rfl

/-- For $n \ge 2$, $\mathcal{F}(n, n - 2)$ equals `SimpleGraph.transpositionGraph n`. -/
theorem pointFixingGraph_sub_two_eq_transpositionGraph {n : ℕ} (hn : 2 ≤ n) :
    pointFixingGraph n (n - 2) = transpositionGraph n := by
  rw [pointFixingGraph_def, transpositionGraph_def,
    coe_rencontres_sub_two_eq_setOf_isSwap hn]

/-- For $k < n$, `pointFixingGraph n k` is regular of degree `n.rencontreNumber k`. -/
theorem isRegularOfDegree_pointFixingGraph {n k : ℕ} (hk : k < n) :
    (pointFixingGraph n k).IsRegularOfDegree (n.rencontreNumber k) := by
  let S : Set (Equiv.Perm (Fin n)) := Equiv.Perm.rencontres (Fin n) k
  let _ : DecidableRel (rightCayley S).Adj := instDecidableRelPointFixingGraphAdj n k
  have hcard : Nat.card S = n.rencontreNumber k := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_rencontres_fin]
  rw [← hcard]
  exact isRegularOfDegree_rightCayley S (one_notMem_coe_rencontres hk)
    (coe_rencontres_inv (Fin n) k)

end PointFixingGraph

/-! ### 3. Zieschang's Character Eigenvalue Formula $\eta_\lambda(k)$ and Integrality -/

section PointFixingSpectrum

/-- **Theorem 1.1 (, spectrum multiset)**: for any finite group $G$ and
conjugation-invariant inverse-closed subset $S \subseteq G$ with $1 \notin S$, the eigenvalues of
the normal Cayley graph $\Gamma(G, S)$ over any complete family of pairwise inequivalent complex
irreducible representations $\rho_i$ are $\eta_{\rho_i} = \chi_i(1)^{-1} \sum_{a \in S} \chi_i(a)$
with multiplicity $\chi_i(1)^2$. -/
theorem normalCayley_spectrumMultiset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hpw : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    (rightCayley S).spectrumMultiset =
      ∑ i : ι, (Module.finrank ℂ (V i) ^ 2) • {(normalCayleyCharVal S (ρ i)).re} :=
  spectrumMultiset_rightCayley h1 hSymm hConj ρ hpw hcard

/-- **Theorem 1.1 (, eigenvalue multiplicity)**: for any normal Cayley graph
$\Gamma(G, S)$ and $\theta \in \mathbb{R}$, the multiplicity of $\theta$ equals
$\sum_{\eta_{\rho_i} = \theta} \chi_i(1)^2$. -/
theorem normalCayley_eigenvalueMultiplicity {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj]
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hpw : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    (rightCayley S).eigenvalueMultiplicity θ =
      (let _ := Classical.propDecidable
       ∑ i : ι,
         if (normalCayleyCharVal S (ρ i)).re = θ then Module.finrank ℂ (V i) ^ 2 else 0) :=
  eigenvalueMultiplicity_rightCayley h1 hSymm hConj ρ hpw hcard θ

/-- **Theorem 1.1 (, spectral membership)**: $\theta \in \mathbb{R}$ is an
eigenvalue of a normal Cayley graph $\Gamma(G, S)$ iff $\theta = (\mathrm{normalCayleyCharVal}\;
S\; \sigma).\mathrm{re}$ for some finite-dimensional complex irreducible representation $\sigma$
of $G$. -/
theorem mem_spectrumMultiset_normalCayley_iff_exists_isIrreducible {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S)
    (hConj : ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S) [DecidableRel (rightCayley S).Adj] (θ : ℝ) :
    θ ∈ (rightCayley S).spectrumMultiset ↔
      ∃ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)),
        σ.IsIrreducible ∧ (normalCayleyCharVal S σ).re = θ :=
  mem_spectrumMultiset_rightCayley_iff_exists_isIrreducible h1 hSymm hConj θ

/-- The **Zieschang eigenvalue** $\eta_\lambda(k) \in \mathbb{R}$ of $\mathcal{F}(n, k)$ attached to
$\lambda \vdash n$, defined via `SimpleGraph.normalCayleyCharVal` on `TauCeti.spechtModuleℂ lam`. -/
noncomputable def pointFixingEigenval {n : ℕ} (lam : n.Partition) (k : ℕ) : ℝ :=
  (normalCayleyCharVal (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n)))
    (TauCeti.spechtModuleℂ lam).ρ).re

/-- Definitional expansion of `pointFixingEigenval`. -/
theorem pointFixingEigenval_def {n : ℕ} (lam : n.Partition) (k : ℕ) :
    pointFixingEigenval lam k =
      (normalCayleyCharVal (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n)))
        (TauCeti.spechtModuleℂ lam).ρ).re := rfl

/-- Coercing `pointFixingEigenval lam k` to $\mathbb{C}$ recovers `SimpleGraph.normalCayleyCharVal`
on `TauCeti.spechtModuleℂ lam`. -/
@[simp]
theorem ofReal_pointFixingEigenval {n : ℕ} (lam : n.Partition) (k : ℕ) :
    (pointFixingEigenval lam k : ℂ) =
      normalCayleyCharVal (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n)))
        (TauCeti.spechtModuleℂ lam).ρ := by
  rw [pointFixingEigenval_def]
  exact ofReal_re_normalCayleyCharVal (coe_rencontres_inv (Fin n) k)
    (TauCeti.spechtModuleℂ lam).ρ

/-- Character-sum formula for `pointFixingEigenval` over $\dim_{\mathbb{Q}} S^\lambda$:
$$\eta_\lambda(k) =
  \frac{1}{\dim_{\mathbb{Q}} S^\lambda} \sum_{\sigma \in S(n, k)} \chi^\lambda(\sigma).$$ -/
theorem pointFixingEigenval_eq_sum_spechtChar_div_finrank {n : ℕ} (lam : n.Partition) (k : ℕ) :
    pointFixingEigenval lam k =
      (∑ σ ∈ Equiv.Perm.rencontres (Fin n) k, (TauCeti.spechtChar lam σ : ℝ)) /
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℝ) := by
  apply Complex.ofReal_injective
  rw [ofReal_pointFixingEigenval, normalCayleyCharVal_eq_sum_div_finrank,
    TauCeti.finrank_spechtModuleℂ]
  dsimp only
  have hfilt : ∀ (inst : DecidablePred
      (· ∈ (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n))))),
      @Finset.filter _ _ inst Finset.univ = Equiv.Perm.rencontres (Fin n) k := fun inst ↦ by
    ext σ; simp
  rw [hfilt]
  have hchar : ∀ σ ∈ Equiv.Perm.rencontres (Fin n) k,
      Representation.character (TauCeti.spechtModuleℂ lam).ρ σ =
        (TauCeti.spechtChar lam σ : ℂ) := fun σ _ ↦
    TauCeti.character_spechtModuleℂ_intCast lam σ
  rw [Finset.sum_congr rfl hchar]
  push_cast; rfl

/-- Character-sum formula for `pointFixingEigenval` over `TauCeti.standardCount`:
$$\eta_\lambda(k) = \frac{1}{f^\lambda} \sum_{\sigma \in S(n, k)} \chi^\lambda(\sigma).$$ -/
theorem pointFixingEigenval_eq_sum_spechtChar_div_standardCount {n : ℕ} (lam : n.Partition)
    (k : ℕ) :
    pointFixingEigenval lam k =
      (∑ σ ∈ Equiv.Perm.rencontres (Fin n) k, (TauCeti.spechtChar lam σ : ℝ)) /
        (TauCeti.standardCount (YoungDiagram.ofPartition lam) : ℝ) := by
  rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank, TauCeti.finrank_spechtModule]

private lemma spechtModuleℂ_pairwise_isEmpty_equiv_pfg (n : ℕ) :
    Pairwise fun lam μ : n.Partition ↦
      IsEmpty (Representation.Equiv (TauCeti.spechtModuleℂ lam).ρ (TauCeti.spechtModuleℂ μ).ρ) :=
  fun _ _ hne ↦ ⟨fun e ↦ hne (TauCeti.spechtModuleℂ_character_injective
    (Representation.char_iso e))⟩

private lemma card_partition_eq_card_conjClasses_pfg (n : ℕ) :
    Nat.card n.Partition = Nat.card (ConjClasses (Equiv.Perm (Fin n))) :=
  Nat.card_congr (TauCeti.partitionEquivConjClasses n)

private lemma spechtModuleℂ_isIrreducible_pfg {n : ℕ} (lam : n.Partition) :
    Representation.IsIrreducible (TauCeti.spechtModuleℂ lam).ρ :=
  FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)

/-- **Adjacency characteristic polynomial of $\mathcal{F}(n, k)$** ($k < n$):
$$\chi_{\mathcal{F}(n, k)}(X) =
  \prod_{\lambda \vdash n} \bigl(X - \eta_\lambda(k)\bigr)^{(f^\lambda)^2}.$$ -/
theorem charpoly_adjMatrix_pointFixingGraph {n k : ℕ} (hk : k < n) :
    ((pointFixingGraph n k).adjMatrix ℝ).charpoly =
      ∏ lam : n.Partition,
        (Polynomial.X - Polynomial.C (pointFixingEigenval lam k)) ^
          (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2) := by
  let _ := @spechtModuleℂ_isIrreducible_pfg n
  let _ : DecidableRel
      (rightCayley (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n)))).Adj :=
    instDecidableRelPointFixingGraphAdj n k
  exact charpoly_adjMatrix_rightCayley (one_notMem_coe_rencontres hk)
    (coe_rencontres_inv (Fin n) k) (isConjInvariant_coe_rencontres n k)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ)
    (spechtModuleℂ_pairwise_isEmpty_equiv_pfg n) (card_partition_eq_card_conjClasses_pfg n)

/-- **Adjacency spectrum multiset of $\mathcal{F}(n, k)$** ($k < n$). -/
theorem spectrumMultiset_pointFixingGraph {n k : ℕ} (hk : k < n) :
    (pointFixingGraph n k).spectrumMultiset =
      ∑ lam : n.Partition,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2) • {pointFixingEigenval lam k} := by
  let _ := @spechtModuleℂ_isIrreducible_pfg n
  let _ : DecidableRel
      (rightCayley (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n)))).Adj :=
    instDecidableRelPointFixingGraphAdj n k
  exact spectrumMultiset_rightCayley (one_notMem_coe_rencontres hk)
    (coe_rencontres_inv (Fin n) k) (isConjInvariant_coe_rencontres n k)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ)
    (spechtModuleℂ_pairwise_isEmpty_equiv_pfg n) (card_partition_eq_card_conjClasses_pfg n)

/-- **Eigenvalue multiplicity formula for $\mathcal{F}(n, k)$** ($k < n$). -/
theorem eigenvalueMultiplicity_pointFixingGraph {n k : ℕ} (hk : k < n) (θ : ℝ) :
    (pointFixingGraph n k).eigenvalueMultiplicity θ =
      (let _ := Classical.propDecidable
       ∑ lam : n.Partition,
         if pointFixingEigenval lam k = θ then
           Module.finrank ℂ (TauCeti.spechtModuleℂ lam) ^ 2
         else 0) := by
  let _ := @spechtModuleℂ_isIrreducible_pfg n
  let _ : DecidableRel
      (rightCayley (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n)))).Adj :=
    instDecidableRelPointFixingGraphAdj n k
  exact eigenvalueMultiplicity_rightCayley (one_notMem_coe_rencontres hk)
    (coe_rencontres_inv (Fin n) k) (isConjInvariant_coe_rencontres n k)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ)
    (spechtModuleℂ_pairwise_isEmpty_equiv_pfg n) (card_partition_eq_card_conjClasses_pfg n) θ

/-- **Spectral membership characterization for $\mathcal{F}(n, k)$** ($k < n$). -/
theorem mem_spectrumMultiset_pointFixingGraph_iff {n k : ℕ} (hk : k < n) (θ : ℝ) :
    θ ∈ (pointFixingGraph n k).spectrumMultiset ↔
      ∃ lam : n.Partition, pointFixingEigenval lam k = θ := by
  let _ := @spechtModuleℂ_isIrreducible_pfg n
  let _ : DecidableRel
      (rightCayley (Equiv.Perm.rencontres (Fin n) k : Set (Equiv.Perm (Fin n)))).Adj :=
    instDecidableRelPointFixingGraphAdj n k
  exact mem_spectrumMultiset_rightCayley_iff (one_notMem_coe_rencontres hk)
    (coe_rencontres_inv (Fin n) k) (isConjInvariant_coe_rencontres n k)
    (fun lam : n.Partition ↦ (TauCeti.spechtModuleℂ lam).ρ)
    (spechtModuleℂ_pairwise_isEmpty_equiv_pfg n) (card_partition_eq_card_conjClasses_pfg n) θ

/-- For $k < n$ and $\lambda \vdash n$, `pointFixingEigenval lam k` lies in
`spectrumMultiset (pointFixingGraph n k)`. -/
theorem pointFixingEigenval_mem_spectrumMultiset {n k : ℕ} (hk : k < n) (lam : n.Partition) :
    pointFixingEigenval lam k ∈ (pointFixingGraph n k).spectrumMultiset :=
  (mem_spectrumMultiset_pointFixingGraph_iff hk (pointFixingEigenval lam k)).mpr ⟨lam, rfl⟩

/-- At $k = 0$, `pointFixingEigenval lam 0` coincides with the real part of
`SimpleGraph.normalCayleyCharVal` over `derangements (Fin n)` for all $n \in \mathbb{N}$. -/
theorem pointFixingEigenval_zero_eq_normalCayleyCharVal_derangements {n : ℕ}
    (lam : n.Partition) :
    pointFixingEigenval lam 0 =
      (normalCayleyCharVal (derangements (Fin n)) (TauCeti.spechtModuleℂ lam).ρ).re := by
  rw [pointFixingEigenval_def, coe_rencontres_zero]

/-- For $n \ge 2$, $\eta_\lambda(n - 2)$ coincides with `lam.totalContent`. -/
theorem pointFixingEigenval_sub_two_eq_totalContent {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    pointFixingEigenval lam (n - 2) = (lam.totalContent : ℝ) := by
  rw [pointFixingEigenval_def, coe_rencontres_sub_two_eq_setOf_isSwap hn,
    normalCayleyCharVal_isSwap_spechtModuleℂ, Complex.intCast_re]

/-- **Integrality of $\eta_\lambda(k)$**: for every $\lambda \vdash n$ and $k \in \mathbb{N}$,
`pointFixingEigenval lam k` is an integer. -/
theorem exists_int_eq_pointFixingEigenval {n : ℕ} (lam : n.Partition) (k : ℕ) :
    ∃ z : ℤ, (z : ℝ) = pointFixingEigenval lam k := by
  rcases lt_trichotomy k n with hk | rfl | hgt
  · have hmem : pointFixingEigenval lam k ∈ Set.range (Rat.cast : ℚ → ℝ) := by
      refine ⟨(∑ σ ∈ Equiv.Perm.rencontres (Fin n) k, (TauCeti.spechtChar lam σ : ℚ)) /
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ), ?_⟩
      rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank]; push_cast; rfl
    have hroot :
        (((pointFixingGraph n k).adjMatrix ℝ).charpoly).eval (pointFixingEigenval lam k) = 0 :=
      (mem_spectrumMultiset_iff_eval_charpoly_eq_zero _ _).mp
        (pointFixingEigenval_mem_spectrumMultiset hk lam)
    have hmap :
        ((pointFixingGraph n k).adjMatrix ℝ).charpoly =
          (((pointFixingGraph n k).adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) := by
      rw [← Matrix.charpoly_map]; congr 1; ext σ τ
      simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
    have hint : IsIntegral ℤ (pointFixingEigenval lam k) := by
      refine ⟨((pointFixingGraph n k).adjMatrix ℤ).charpoly, Matrix.charpoly_monic _, ?_⟩
      rw [← Polynomial.eval_map]
      have hring : algebraMap ℤ ℝ = Int.castRingHom ℝ := rfl
      rw [hring, ← hmap]; exact hroot
    exact (IsIntegral.mem_range_ratCast_iff hint).mp hmem
  · refine ⟨1, ?_⟩
    have hself := Equiv.Perm.rencontres_card_self (Fin k)
    rw [Fintype.card_fin] at hself
    have hpos : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne'
    rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank, hself, Finset.sum_singleton,
      TauCeti.spechtChar_one, Int.cast_natCast, div_self hpos, Int.cast_one]
  · refine ⟨0, ?_⟩
    rw [pointFixingEigenval_eq_sum_spechtChar_div_finrank,
      Equiv.Perm.rencontres_eq_empty_of_lt (by simpa using hgt),
      Finset.sum_empty, zero_div, Int.cast_zero]

/-- **Integrality of $\mathcal{F}(n, k)$**: for $k < n$, every adjacency eigenvalue in
`spectrumMultiset (pointFixingGraph n k)` is an integer. -/
theorem exists_int_eq_of_mem_spectrumMultiset_pointFixingGraph {n k : ℕ} (hk : k < n) {θ : ℝ}
    (hθ : θ ∈ (pointFixingGraph n k).spectrumMultiset) :
    ∃ z : ℤ, (z : ℝ) = θ := by
  obtain ⟨lam, rfl⟩ := (mem_spectrumMultiset_pointFixingGraph_iff hk θ).mp hθ
  exact exists_int_eq_pointFixingEigenval lam k

end PointFixingSpectrum

end Papers.arxiv_2302_00929
