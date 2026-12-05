module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2304_09978.AffineEmbedding

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.PiLex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Deviation-Gain Linear Operators, Symmetric Game Metric, and Game-Theoretic Ratings

Formalizes deviation gains as linear operators and matrices with rank $|A| - |A_{-p}|$, optimality
of the $|A_{-p}|$ linear offset degree-of-freedom reduction, player- and strategy-permutation
symmetric game embeddings and pseudometrics, and affine rank-invariance of average and Nash-average
strategy ratings from Sections 3.1, 3.3, Appendix A, and Appendix B of `arXiv:2304.09978v1`.

## Main declarations

- `Papers.«arxiv-2304.09978».wsceLinearMap`, `Papers.«arxiv-2304.09978».ceLinearMap`,
  `Papers.«arxiv-2304.09978».cceLinearMap`, `Papers.«arxiv-2304.09978».wsceMatrix`,
  `Papers.«arxiv-2304.09978».ceMatrix`, `Papers.«arxiv-2304.09978».cceMatrix`,
  `Papers.«arxiv-2304.09978».finrank_range_wsceLinearMap`,
  `Papers.«arxiv-2304.09978».finrank_range_ceLinearMap`,
  `Papers.«arxiv-2304.09978».finrank_range_cceLinearMap`: deviation-gain linear operators, matrices,
  kernels, and $|A| - |A_{-p}|$ rank formulas.
- `Papers.«arxiv-2304.09978».centerLinearMap`,
  `Papers.«arxiv-2304.09978».finrank_ker_centerLinearMap`,
  `Papers.«arxiv-2304.09978».finrank_ker_le_of_equilibrium_invariant_linear`: linear offset
  projection and optimality of the $|A_{-p}|$ linear degree-of-freedom reduction.
- `Papers.«arxiv-2304.09978».permuteStrategies`, `Papers.«arxiv-2304.09978».permGameSym`,
  `Papers.«arxiv-2304.09978».symEquilDist`, `Papers.«arxiv-2304.09978».symLexEmbed`: player and
  strategy symmetries, symmetric equilibrium-invariant distance, and lexicographic canonical form.
- `Papers.«arxiv-2304.09978».strategyRank`, `Papers.«arxiv-2304.09978».avgRating`,
  `Papers.«arxiv-2304.09978».nashAvgRating`,
  `Papers.«arxiv-2304.09978».strategyRank_nashAvgRating_affineTransform`,
  `Papers.«arxiv-2304.09978».strategyRank_nashAvgRating_equilEmbed`: strategy ratings and affine
  rank-invariance.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.09978v1`):
- `\label{sec:gains_as_linear_operators}`, `\label{lemma:deviation_gain_rank}`: `wsceLinearMap`,
  `ceLinearMap`, `cceLinearMap`, `wsceMatrix`, `ceMatrix`, `cceMatrix`,
  `finrank_range_wsceLinearMap`, `finrank_range_ceLinearMap`, `finrank_range_cceLinearMap`,
  `rank_wsceMatrix`, `rank_ceMatrix`, `rank_cceMatrix`, `centerLinearMap`,
  `finrank_ker_centerLinearMap`, `finrank_ker_le_of_equilibrium_invariant_linear`.
- `\label{eq:sym_embedding_function}`, `\label{eq:symmetric_distance_metric}`: `permuteStrategies`,
  `card_strategyPerm`, `card_playerPerm`, `permGameSym`, `equilEmbed_permGameSym`,
  `equilDist_permGameSym_both`, `symEquilDist`, `symEquilDist_comm`, `symEquilDist_triangle`,
  `symEquilDist_eq_zero_iff_of_nontrivial`, `symLexEmbed`, `symLexEps`.
- `\label{sec:game_theoretic_rating}`: `strategyRank`, `strategyRank_example`, `avgRating`,
  `nashAvgRating`, `nashAvgRating_eq_mixedPayoff`, `strategyRank_nashAvgRating_affineTransform`,
  `strategyRank_nashAvgRating_equilEmbed`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09978

section DeviationGainLinearOperators
variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

private theorem piSplitAt_symm_restrictOther (a : ∀ j, A j) (p : ι) (x : A p) :
    (Equiv.piSplitAt p A).symm (x, restrictOther a p) = Function.update a p x := by
  ext j; by_cases hjp : j = p
  · subst hjp; simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hjp]

private theorem restrictOther_piSplitAt_symm (p : ι) (x : A p)
    (r : ∀ j : {j // j ≠ p}, A j.1) :
    restrictOther ((Equiv.piSplitAt p A).symm (x, r)) p = r := by
  ext j; simp [Equiv.piSplitAt, j.2]

/-- Linear operator sending player $p$'s payoff $g : (\prod_j A_j) \to \mathbb{R}$ to its WSCE
deviation-gain tensor on $A_p \times A_p \times \prod_{j \neq p} A_j$. -/
noncomputable def wsceLinearMap (p : ι) :
    ((∀ j, A j) → ℝ) →ₗ[ℝ] (A p × A p × (∀ j : {j // j ≠ p}, A j.1) → ℝ) where
  toFun g x := g ((Equiv.piSplitAt p A).symm (x.1, x.2.2)) -
    g ((Equiv.piSplitAt p A).symm (x.2.1, x.2.2))
  map_add' g₁ g₂ := by ext x; simp; ring
  map_smul' c g := by ext x; simp; ring
@[simp, grind =] theorem wsceLinearMap_apply (p : ι) (g : (∀ j, A j) → ℝ)
    (a' a'' : A p) (r : ∀ j : {j // j ≠ p}, A j.1) :
    wsceLinearMap p g (a', a'', r) =
      g ((Equiv.piSplitAt p A).symm (a', r)) - g ((Equiv.piSplitAt p A).symm (a'', r)) := rfl
/-- Evaluating `wsceLinearMap p (G p)` on `(a', a'', restrictOther a p)` recovers `wsceGain`. -/
theorem wsceLinearMap_apply_restrictOther (G : ι → (∀ j, A j) → ℝ) (p : ι)
    (a' a'' : A p) (a : ∀ j, A j) :
    wsceLinearMap p (G p) (a', a'', restrictOther a p) = wsceGain G p a' a'' a := by
  rw [wsceLinearMap_apply, piSplitAt_symm_restrictOther, piSplitAt_symm_restrictOther,
    wsceGain_apply]

/-- Linear operator sending player $p$'s payoff $g : (\prod_j A_j) \to \mathbb{R}$ to its CE
deviation-gain tensor on $A_p \times A_p \times \prod_j A_j$. -/
noncomputable def ceLinearMap [∀ i, DecidableEq (A i)] (p : ι) :
    ((∀ j, A j) → ℝ) →ₗ[ℝ] (A p × A p × (∀ j, A j) → ℝ) where
  toFun g x := ceGain (fun _ ↦ g) p x.1 x.2.1 x.2.2
  map_add' g₁ g₂ := by ext ⟨a', a'', a⟩; simp only [ceGain_apply, Pi.add_apply]; split_ifs <;> ring
  map_smul' c g := by
    ext ⟨a', a'', a⟩; simp only [ceGain_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
@[simp, grind =] theorem ceLinearMap_apply [∀ i, DecidableEq (A i)] (p : ι) (g : (∀ j, A j) → ℝ)
    (a' a'' : A p) (a : ∀ j, A j) : ceLinearMap p g (a', a'', a) = ceGain (fun _ ↦ g) p a' a'' a :=
  rfl

/-- Linear operator sending player $p$'s payoff $g : (\prod_j A_j) \to \mathbb{R}$ to its CCE
deviation-gain tensor on $A_p \times \prod_j A_j$. -/
noncomputable def cceLinearMap (p : ι) :
    ((∀ j, A j) → ℝ) →ₗ[ℝ] (A p × (∀ j, A j) → ℝ) where
  toFun g x := cceGain (fun _ ↦ g) p x.1 x.2
  map_add' g₁ g₂ := by ext ⟨a', a⟩; simp only [cceGain_apply, Pi.add_apply]; ring
  map_smul' c g := by
    ext ⟨a', a⟩; simp only [cceGain_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
@[simp, grind =] theorem cceLinearMap_apply (p : ι) (g : (∀ j, A j) → ℝ) (a' : A p)
    (a : ∀ j, A j) : cceLinearMap p g (a', a) = cceGain (fun _ ↦ g) p a' a := rfl

theorem mem_ker_wsceLinearMap_iff (p : ι) {g : (∀ j, A j) → ℝ} :
    g ∈ LinearMap.ker (wsceLinearMap (A := A) p) ↔ IsTrivialPayoff (fun _ ↦ g) p := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h ↦ (isTrivialPayoff_iff_wsceGain_eq_zero (fun _ ↦ g) p).mpr fun a' a'' a ↦ ?_,
    fun ⟨b, hb⟩ ↦ ?_⟩
  · rw [← wsceLinearMap_apply_restrictOther (fun _ ↦ g), h]; rfl
  · ext ⟨a', a'', r⟩
    simp only [wsceLinearMap_apply, Pi.zero_apply, hb, restrictOther_piSplitAt_symm, sub_self]

theorem mem_ker_cceLinearMap_iff (p : ι) {g : (∀ j, A j) → ℝ} :
    g ∈ LinearMap.ker (cceLinearMap (A := A) p) ↔ IsTrivialPayoff (fun _ ↦ g) p := by
  rw [LinearMap.mem_ker, isTrivialPayoff_iff_forall_update]
  refine ⟨fun h a x y ↦ ?_, fun h ↦ ?_⟩
  · have hxy := congr_fun h (x, Function.update a p y)
    simp only [cceLinearMap_apply, cceGain_apply, Function.update_idem, Pi.zero_apply] at hxy
    exact sub_eq_zero.mp hxy
  · ext ⟨a', a⟩; simp only [cceLinearMap_apply, cceGain_apply, Pi.zero_apply]
    simpa only [Function.update_eq_self] using sub_eq_zero.mpr (h a a' (a p))

theorem mem_ker_ceLinearMap_iff [∀ i, DecidableEq (A i)] (p : ι) {g : (∀ j, A j) → ℝ} :
    g ∈ LinearMap.ker (ceLinearMap (A := A) p) ↔ IsTrivialPayoff (fun _ ↦ g) p := by
  rw [LinearMap.mem_ker, isTrivialPayoff_iff_forall_update]
  refine ⟨fun h a x y ↦ ?_, fun h ↦ ?_⟩
  · have hxy := congr_fun h (x, y, Function.update a p y)
    simp only [ceLinearMap_apply, ceGain_apply, Function.update_self, ↓reduceIte,
      Function.update_idem, Pi.zero_apply] at hxy
    exact sub_eq_zero.mp hxy
  · ext ⟨a', a'', a⟩; simp only [ceLinearMap_apply, ceGain_apply, Pi.zero_apply]
    split_ifs
    · simpa only [Function.update_eq_self] using sub_eq_zero.mpr (h a a' (a p))
    · rfl

/-- The kernel of `wsceLinearMap p` consists precisely of trivial payoffs for player $p$. -/
theorem ker_wsceLinearMap_eq (p : ι) :
    (LinearMap.ker (wsceLinearMap (A := A) p) : Set ((∀ j, A j) → ℝ)) =
      {g | IsTrivialPayoff (fun _ ↦ g) p} := by ext g; exact mem_ker_wsceLinearMap_iff p
/-- The kernel of `cceLinearMap p` consists precisely of trivial payoffs for player $p$. -/
theorem ker_cceLinearMap_eq (p : ι) :
    (LinearMap.ker (cceLinearMap (A := A) p) : Set ((∀ j, A j) → ℝ)) =
      {g | IsTrivialPayoff (fun _ ↦ g) p} := by ext g; exact mem_ker_cceLinearMap_iff p
/-- The kernel of `ceLinearMap p` consists precisely of trivial payoffs for player $p$. -/
theorem ker_ceLinearMap_eq [∀ i, DecidableEq (A i)] (p : ι) :
    (LinearMap.ker (ceLinearMap (A := A) p) : Set ((∀ j, A j) → ℝ)) =
      {g | IsTrivialPayoff (fun _ ↦ g) p} := by ext g; exact mem_ker_ceLinearMap_iff p

/-- `wsceLinearMap p` and `cceLinearMap p` share the exact same kernel submodule. -/
theorem ker_wsceLinearMap_eq_ker_cceLinearMap (p : ι) :
    LinearMap.ker (wsceLinearMap (A := A) p) = LinearMap.ker (cceLinearMap (A := A) p) := by
  ext g; rw [mem_ker_wsceLinearMap_iff, mem_ker_cceLinearMap_iff]
/-- `ceLinearMap p` and `cceLinearMap p` share the exact same kernel submodule. -/
theorem ker_ceLinearMap_eq_ker_cceLinearMap [∀ i, DecidableEq (A i)] (p : ι) :
    LinearMap.ker (ceLinearMap (A := A) p) = LinearMap.ker (cceLinearMap (A := A) p) := by
  ext g; rw [mem_ker_ceLinearMap_iff, mem_ker_cceLinearMap_iff]

/-- Linear equivalence between opponent-only functions on $\prod_{j \neq p} A_j$ and
`LinearMap.ker (cceLinearMap p)` when $A_p$ is nonempty. -/
noncomputable def kerCceLinearEquiv (p : ι) [Nonempty (A p)] :
    ((∀ j : {j // j ≠ p}, A j.1) → ℝ) ≃ₗ[ℝ] LinearMap.ker (cceLinearMap (A := A) p) where
  toFun b := ⟨fun a ↦ b (restrictOther a p), (mem_ker_cceLinearMap_iff p).mpr ⟨b, fun _ ↦ rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g r := g.1 ((Equiv.piSplitAt p A).symm (Classical.arbitrary (A p), r))
  left_inv b := by ext r; simp [restrictOther_piSplitAt_symm]
  right_inv g := by
    ext a
    have hupd := (isTrivialPayoff_iff_forall_update (fun _ ↦ g.1) p).mp
      ((mem_ker_cceLinearMap_iff p).mp g.2) a (Classical.arbitrary (A p)) (a p)
    simpa only [piSplitAt_symm_restrictOther, Function.update_eq_self] using hupd
end DeviationGainLinearOperators

section OperatorMatricesAndRank
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Dimension $|A_{-p}|$ of the kernel of `cceLinearMap p`. -/
theorem finrank_ker_cceLinearMap (p : ι) [Nonempty (A p)] :
    Module.finrank ℝ (LinearMap.ker (cceLinearMap (A := A) p)) =
      Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  rw [← (kerCceLinearEquiv (A := A) p).finrank_eq, Module.finrank_pi]
/-- Dimension $|A_{-p}|$ of the kernel of `wsceLinearMap p`. -/
theorem finrank_ker_wsceLinearMap (p : ι) [Nonempty (A p)] :
    Module.finrank ℝ (LinearMap.ker (wsceLinearMap (A := A) p)) =
      Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  rw [ker_wsceLinearMap_eq_ker_cceLinearMap, finrank_ker_cceLinearMap]
/-- Rank $|A| - |A_{-p}|$ of the WSCE deviation-gain linear operator `wsceLinearMap p`. -/
theorem finrank_range_wsceLinearMap (p : ι) [Nonempty (A p)] :
    Module.finrank ℝ (LinearMap.range (wsceLinearMap (A := A) p)) =
      Fintype.card (∀ j, A j) - Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (wsceLinearMap (A := A) p)
  rw [finrank_ker_wsceLinearMap, Module.finrank_pi] at h; omega
/-- Rank $|A| - |A_{-p}|$ of the CCE deviation-gain linear operator `cceLinearMap p`. -/
theorem finrank_range_cceLinearMap (p : ι) [Nonempty (A p)] :
    Module.finrank ℝ (LinearMap.range (cceLinearMap (A := A) p)) =
      Fintype.card (∀ j, A j) - Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (cceLinearMap (A := A) p)
  rw [finrank_ker_cceLinearMap, Module.finrank_pi] at h; omega

variable [∀ i, DecidableEq (A i)]

/-- Dimension $|A_{-p}|$ of the kernel of `ceLinearMap p`. -/
theorem finrank_ker_ceLinearMap (p : ι) [Nonempty (A p)] :
    Module.finrank ℝ (LinearMap.ker (ceLinearMap (A := A) p)) =
      Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  rw [ker_ceLinearMap_eq_ker_cceLinearMap, finrank_ker_cceLinearMap]
/-- Rank $|A| - |A_{-p}|$ of the CE deviation-gain linear operator `ceLinearMap p`. -/
theorem finrank_range_ceLinearMap (p : ι) [Nonempty (A p)] :
    Module.finrank ℝ (LinearMap.range (ceLinearMap (A := A) p)) =
      Fintype.card (∀ j, A j) - Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (ceLinearMap (A := A) p)
  rw [finrank_ker_ceLinearMap, Module.finrank_pi] at h; omega

/-- Matrix representation $T^{\mathrm{WSCE}}_p$ of `wsceLinearMap p` in the standard basis. -/
noncomputable def wsceMatrix (p : ι) :
    Matrix (A p × A p × (∀ j : {j // j ≠ p}, A j.1)) (∀ j, A j) ℝ :=
  LinearMap.toMatrix' (wsceLinearMap (A := A) p)
/-- Matrix representation $T^{\mathrm{CE}}_p$ of `ceLinearMap p` in the standard basis. -/
noncomputable def ceMatrix (p : ι) : Matrix (A p × A p × (∀ j, A j)) (∀ j, A j) ℝ :=
  LinearMap.toMatrix' (ceLinearMap (A := A) p)
/-- Matrix representation $T^{\mathrm{CCE}}_p$ of `cceLinearMap p` in the standard basis. -/
noncomputable def cceMatrix (p : ι) : Matrix (A p × (∀ j, A j)) (∀ j, A j) ℝ :=
  LinearMap.toMatrix' (cceLinearMap (A := A) p)

@[simp] theorem mulVec_wsceMatrix (p : ι) (g : (∀ j, A j) → ℝ) :
    (wsceMatrix (A := A) p).mulVec g = wsceLinearMap p g := by
  rw [← Matrix.toLin'_apply, wsceMatrix, Matrix.toLin'_toMatrix']
@[simp] theorem mulVec_ceMatrix (p : ι) (g : (∀ j, A j) → ℝ) :
    (ceMatrix (A := A) p).mulVec g = ceLinearMap p g := by
  rw [← Matrix.toLin'_apply, ceMatrix, Matrix.toLin'_toMatrix']
@[simp] theorem mulVec_cceMatrix (p : ι) (g : (∀ j, A j) → ℝ) :
    (cceMatrix (A := A) p).mulVec g = cceLinearMap p g := by
  rw [← Matrix.toLin'_apply, cceMatrix, Matrix.toLin'_toMatrix']

/-- Rank $|A| - |A_{-p}|$ of the WSCE operator matrix `wsceMatrix p`. -/
theorem rank_wsceMatrix (p : ι) [Nonempty (A p)] : (wsceMatrix (A := A) p).rank =
    Fintype.card (∀ j, A j) - Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ _) (Pi.basisFun ℝ _),
    Matrix.toLin_eq_toLin', wsceMatrix, Matrix.toLin'_toMatrix', finrank_range_wsceLinearMap]
/-- Rank $|A| - |A_{-p}|$ of the CE operator matrix `ceMatrix p`. -/
theorem rank_ceMatrix (p : ι) [Nonempty (A p)] : (ceMatrix (A := A) p).rank =
    Fintype.card (∀ j, A j) - Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ _) (Pi.basisFun ℝ _),
    Matrix.toLin_eq_toLin', ceMatrix, Matrix.toLin'_toMatrix', finrank_range_ceLinearMap]
/-- Rank $|A| - |A_{-p}|$ of the CCE operator matrix `cceMatrix p`. -/
theorem rank_cceMatrix (p : ι) [Nonempty (A p)] : (cceMatrix (A := A) p).rank =
    Fintype.card (∀ j, A j) - Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ _) (Pi.basisFun ℝ _),
    Matrix.toLin_eq_toLin', cceMatrix, Matrix.toLin'_toMatrix', finrank_range_cceLinearMap]
end OperatorMatricesAndRank

section LinearOffsetRankReduction
variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Linear centering projection $g \mapsto \bar{g}$ subtracting player $p$'s mean payoff. -/
noncomputable def centerLinearMap (p : ι) : ((∀ j, A j) → ℝ) →ₗ[ℝ] ((∀ j, A j) → ℝ) where
  toFun g := centerPayoff (fun _ ↦ g) p
  map_add' g₁ g₂ := by
    ext a; simp only [centerPayoff_apply, playerMean_apply, Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c g := by
    ext a; simp only [centerPayoff_apply, playerMean_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← Finset.mul_sum]; ring
@[simp, grind =] theorem centerLinearMap_apply (p : ι) (g : (∀ j, A j) → ℝ) (a : ∀ j, A j) :
    centerLinearMap p g a = centerPayoff (fun _ ↦ g) p a := rfl

/-- `centerLinearMap p` is an idempotent linear projection. -/
@[simp] theorem centerLinearMap_idem (p : ι) :
    centerLinearMap (A := A) p ∘ₗ centerLinearMap (A := A) p = centerLinearMap (A := A) p := by
  ext g a; rw [LinearMap.comp_apply, centerLinearMap_apply, centerLinearMap_apply,
    centerPayoff_apply, playerMean_apply]
  simp_rw [centerLinearMap_apply]; rw [sum_update_centerPayoff_eq_zero, zero_div, sub_zero]
/-- `cceLinearMap p` is invariant under precomposition with `centerLinearMap p`. -/
@[simp] theorem cceLinearMap_comp_centerLinearMap (p : ι) :
    cceLinearMap (A := A) p ∘ₗ centerLinearMap (A := A) p = cceLinearMap (A := A) p := by
  ext g ⟨a', a⟩
  simp only [LinearMap.comp_apply, cceLinearMap_apply, cceGain_apply, centerLinearMap_apply,
    centerPayoff_apply, playerMean_update_self]; ring
/-- `wsceLinearMap p` is invariant under precomposition with `centerLinearMap p`. -/
@[simp] theorem wsceLinearMap_comp_centerLinearMap (p : ι) :
    wsceLinearMap (A := A) p ∘ₗ centerLinearMap (A := A) p = wsceLinearMap (A := A) p := by
  ext g ⟨a', a'', r⟩
  let a₁ := (Equiv.piSplitAt p A).symm (a', r)
  have ha₂ : (Equiv.piSplitAt p A).symm (a'', r) = Function.update a₁ p a'' := by
    rw [← piSplitAt_symm_restrictOther, restrictOther_piSplitAt_symm]
  simp only [LinearMap.comp_apply, wsceLinearMap_apply, a₁, ha₂, centerLinearMap_apply,
    centerPayoff_apply, playerMean_update_self]; ring
/-- `ceLinearMap p` is invariant under precomposition with `centerLinearMap p`. -/
@[simp] theorem ceLinearMap_comp_centerLinearMap [∀ i, DecidableEq (A i)] (p : ι) :
    ceLinearMap (A := A) p ∘ₗ centerLinearMap (A := A) p = ceLinearMap (A := A) p := by
  ext g ⟨a', a'', a⟩
  simp only [LinearMap.comp_apply, ceLinearMap_apply, ceGain_apply, centerLinearMap_apply]
  split_ifs
  · simp only [centerPayoff_apply, playerMean_update_self]; ring
  · rfl

/-- `centerLinearMap p` and `cceLinearMap p` share the exact same kernel submodule. -/
theorem ker_centerLinearMap_eq_ker_cceLinearMap (p : ι) :
    LinearMap.ker (centerLinearMap (A := A) p) = LinearMap.ker (cceLinearMap (A := A) p) := by
  ext g; rw [LinearMap.mem_ker, mem_ker_cceLinearMap_iff, isTrivialPayoff_iff_centerPayoff_eq_zero]
  rfl

private theorem update_centerLinearMap_eq_affineTransform (G : ι → (∀ j, A j) → ℝ) (p : ι) :
    Function.update G p (centerLinearMap p (G p)) = affineTransform G (fun _ ↦ 1) (fun q r ↦
      if q = p then -((∑ x : A q, G q ((Equiv.piSplitAt q A).symm (x, r))) /
        (Fintype.card (A q) : ℝ)) else 0) := by
  ext q a; by_cases h : q = p
  · subst h; simp only [Function.update_self, centerLinearMap_apply, centerPayoff_apply,
      playerMean_apply, affineTransform_apply, one_mul, ↓reduceIte, piSplitAt_symm_restrictOther]
    ring
  · simp [affineTransform_apply, h]

/-- Applying `centerLinearMap p` to player $p$'s payoff preserves pure Nash equilibria. -/
theorem isNashEquilibrium_update_centerLinearMap_iff (G : ι → (∀ j, A j) → ℝ) (p : ι)
    (a : ∀ j, A j) :
    GameTheory.IsNashEquilibrium (Function.update G p (centerLinearMap p (G p))) a ↔
      GameTheory.IsNashEquilibrium G a := by
  simp only [GameTheory.isNashEquilibrium_iff_forall_isBestResponse, GameTheory.isBestResponse_iff]
  refine forall_congr' fun q ↦ forall_congr' fun y ↦ ?_
  by_cases h : q = p
  · subst h; simp [centerLinearMap_apply, centerPayoff_apply, playerMean_update_self]
  · simp [h]

variable [Fintype ι]

/-- Applying `centerLinearMap p` to player $p$'s payoff preserves correlated equilibria. -/
theorem isCorrelatedEquilibrium_update_centerLinearMap_iff (G : ι → (∀ j, A j) → ℝ) (p : ι)
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    GameTheory.IsCorrelatedEquilibrium (Function.update G p (centerLinearMap p (G p))) σ ↔
      GameTheory.IsCorrelatedEquilibrium G σ := by
  rw [update_centerLinearMap_eq_affineTransform]
  exact isCorrelatedEquilibrium_affineTransform_iff fun _ ↦ zero_lt_one

/-- Applying `centerLinearMap p` to player $p$'s payoff preserves mixed Nash equilibria. -/
theorem isMixedNashEquilibrium_update_centerLinearMap_iff (G : ι → (∀ j, A j) → ℝ) (p : ι)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    GameTheory.IsMixedNashEquilibrium (Function.update G p (centerLinearMap p (G p))) μ ↔
      GameTheory.IsMixedNashEquilibrium G μ := by
  rw [update_centerLinearMap_eq_affineTransform]
  exact isMixedNashEquilibrium_affineTransform_iff fun _ ↦ zero_lt_one

/-- `centerLinearMap p` reduces degrees of freedom by $\dim \ker = |A_{-p}|$. -/
theorem finrank_ker_centerLinearMap (p : ι) [Nonempty (A p)] :
    Module.finrank ℝ (LinearMap.ker (centerLinearMap (A := A) p)) =
      Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  rw [ker_centerLinearMap_eq_ker_cceLinearMap, finrank_ker_cceLinearMap]
/-- `centerLinearMap p` has image dimension $|A| - |A_{-p}|$. -/
theorem finrank_range_centerLinearMap (p : ι) [Nonempty (A p)] :
    Module.finrank ℝ (LinearMap.range (centerLinearMap (A := A) p)) =
      Fintype.card (∀ j, A j) - Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (centerLinearMap (A := A) p)
  rw [finrank_ker_centerLinearMap, Module.finrank_pi] at h; omega

/-- Optimality of the $|A_{-p}|$ linear offset rank reduction: for any linear operator
$L : ((\prod_j A_j) \to \mathbb{R}) \to_l V$ whose kernel elements admit every profile as a best
response for player $p$, $\ker L \le \ker(\mathrm{centerLinearMap}\ p)$, so $\dim \ker L \le
|A_{-p}|$ and $\dim \mathrm{range}\, L \ge |A| - |A_{-p}|$. -/
theorem finrank_ker_le_of_equilibrium_invariant_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : ι) [Nonempty (A p)] (L : ((∀ j, A j) → ℝ) →ₗ[ℝ] V)
    (hL : ∀ g : (∀ j, A j) → ℝ, L g = 0 →
      ∀ a : ∀ j, A j, GameTheory.IsBestResponse (fun _ ↦ g) p a (a p)) :
    LinearMap.ker L ≤ LinearMap.ker (centerLinearMap (A := A) p) ∧
      Module.finrank ℝ (LinearMap.ker L) ≤ Fintype.card (∀ j : {j // j ≠ p}, A j.1) ∧
      Fintype.card (∀ j, A j) - Fintype.card (∀ j : {j // j ≠ p}, A j.1) ≤
        Module.finrank ℝ (LinearMap.range L) := by
  have hle : LinearMap.ker L ≤ LinearMap.ker (centerLinearMap (A := A) p) := by
    intro g hg
    rw [ker_centerLinearMap_eq_ker_cceLinearMap, mem_ker_cceLinearMap_iff,
      isTrivialPayoff_iff_forall_update]
    intro a x y
    have hbr := fun b ↦ GameTheory.isBestResponse_iff.mp (hL g hg b)
    have h1 := hbr (Function.update a p y) x
    have h2 := hbr (Function.update a p x) y
    simp only [Function.update_idem, Function.update_self] at h1 h2
    exact le_antisymm h1 h2
  have hker : Module.finrank ℝ (LinearMap.ker L) ≤ Fintype.card (∀ j : {j // j ≠ p}, A j.1) :=
    (Submodule.finrank_mono hle).trans_eq (finrank_ker_centerLinearMap p)
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi] at hsum
  exact ⟨hle, hker, by omega⟩

/-- Any linear transform on player $p$'s payoff preserving pure Nash equilibria reduces player
$p$'s payoff space by at most $|A_{-p}|$ dimensions. -/
theorem finrank_ker_le_of_isNashEquilibrium_invariant (p : ι) [Nonempty (A p)]
    (L : ((∀ j, A j) → ℝ) →ₗ[ℝ] ((∀ j, A j) → ℝ))
    (hL : ∀ (G : ι → (∀ j, A j) → ℝ) (a : ∀ j, A j),
      GameTheory.IsNashEquilibrium (Function.update G p (L (G p))) a ↔
        GameTheory.IsNashEquilibrium G a) :
    Module.finrank ℝ (LinearMap.ker L) ≤ Fintype.card (∀ j : {j // j ≠ p}, A j.1) := by
  refine (finrank_ker_le_of_equilibrium_invariant_linear p L fun g hg a ↦ ?_).2.1
  let G : ι → (∀ j, A j) → ℝ := fun q b ↦ if q = p then g b else 0
  have h0 : GameTheory.IsNashEquilibrium (Function.update G p (L (G p))) a := by
    have hG : G p = g := by ext b; simp [G]
    have hzero : Function.update G p (L (G p)) = 0 := by
      ext q b; by_cases hq : q = p <;> simp [G, hq, hG, hg]
    rw [hzero]; exact fun _ _ ↦ le_rfl
  exact GameTheory.isBestResponse_iff.mpr fun y ↦ by
    simpa [G] using (hL G a).mp h0 p y

/-- Any linear transform on player $p$'s payoff preserving mixed Nash equilibria reduces player
$p$'s payoff space by at most $|A_{-p}|$ dimensions. -/
theorem finrank_ker_le_of_isMixedNashEquilibrium_invariant (p : ι) [Nonempty (A p)]
    (L : ((∀ j, A j) → ℝ) →ₗ[ℝ] ((∀ j, A j) → ℝ))
    (hL : ∀ (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i)),
      GameTheory.IsMixedNashEquilibrium (Function.update G p (L (G p))) μ ↔
        GameTheory.IsMixedNashEquilibrium G μ) :
    Module.finrank ℝ (LinearMap.ker L) ≤ Fintype.card (∀ j : {j // j ≠ p}, A j.1) :=
  finrank_ker_le_of_isNashEquilibrium_invariant p L fun G a ↦ by
    simpa only [← GameTheory.isMixedNashEquilibrium_single_iff] using
      hL G (fun i ↦ Convexity.StdSimplex.single (a i))

/-- Any linear transform on player $p$'s payoff preserving correlated equilibria reduces player
$p$'s payoff space by at most $|A_{-p}|$ dimensions. -/
theorem finrank_ker_le_of_isCorrelatedEquilibrium_invariant (p : ι) [Nonempty (A p)]
    (L : ((∀ j, A j) → ℝ) →ₗ[ℝ] ((∀ j, A j) → ℝ))
    (hL : ∀ (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j)),
      GameTheory.IsCorrelatedEquilibrium (Function.update G p (L (G p))) σ ↔
        GameTheory.IsCorrelatedEquilibrium G σ) :
    Module.finrank ℝ (LinearMap.ker L) ≤ Fintype.card (∀ j : {j // j ≠ p}, A j.1) :=
  finrank_ker_le_of_isNashEquilibrium_invariant p L fun G a ↦ by
    simpa only [← GameTheory.isCorrelatedEquilibrium_single_iff] using
      hL G (Convexity.StdSimplex.single a)
end LinearOffsetRankReduction

section SymmetricEmbedding
/-- Strategy-permutation action $(\tau \cdot G)_p(a) = G_p(j \mapsto \tau_j(a_j))$ on a general
normal-form game. -/
def permuteStrategies {ι : Type*} {A : ι → Type*} (τ : ∀ p, Equiv.Perm (A p))
    (G : ι → (∀ j, A j) → ℝ) : ι → (∀ j, A j) → ℝ := fun p a ↦ G p (fun j ↦ τ j (a j))
@[simp, grind =] theorem permuteStrategies_apply {ι : Type*} {A : ι → Type*}
    (τ : ∀ p, Equiv.Perm (A p)) (G : ι → (∀ j, A j) → ℝ) (p : ι) (a : ∀ j, A j) :
    permuteStrategies τ G p a = G p (fun j ↦ τ j (a j)) := rfl

/-- Number $\prod_p |A_p|!$ of joint strategy-permutation symmetries. -/
theorem card_strategyPerm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)] :
    Fintype.card (∀ p, Equiv.Perm (A p)) = ∏ p, (Fintype.card (A p)).factorial := by
  rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun _ _ ↦ Fintype.card_perm
/-- Number $|\iota|!$ of player-permutation symmetries. -/
theorem card_playerPerm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Equiv.Perm ι) = (Fintype.card ι).factorial := Fintype.card_perm

section HomogeneousSymmetry
variable {ι α : Type*}

private def profileEquiv (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α) : (ι → α) ≃ (ι → α) where
  toFun a q := τ q (a (ω.symm q))
  invFun b p := (τ (ω p)).symm (b (ω p))
  left_inv a := by ext p; simp
  right_inv b := by ext q; simp

/-- Combined player-permutation $\omega$ and strategy-permutation $\tau$ action
$G^{\mathrm{sym}}_p(a) = G_{\omega(p)}(q \mapsto \tau_q(a_{\omega^{-1}(q)}))$. -/
def permGameSym (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α) (G : ι → (ι → α) → ℝ) :
    ι → (ι → α) → ℝ := fun p a ↦ G (ω p) (fun q ↦ τ q (a (ω.symm q)))
@[simp, grind =] theorem permGameSym_apply (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G : ι → (ι → α) → ℝ) (p : ι) (a : ι → α) :
    permGameSym ω τ G p a = G (ω p) (fun q ↦ τ q (a (ω.symm q))) := rfl
@[simp] theorem permGameSym_one (G : ι → (ι → α) → ℝ) : permGameSym 1 1 G = G := rfl

/-- Semidirect composition law for `permGameSym`. -/
theorem permGameSym_comp (ω₁ ω₂ : Equiv.Perm ι) (τ₁ τ₂ : ι → Equiv.Perm α)
    (G : ι → (ι → α) → ℝ) : permGameSym ω₁ τ₁ (permGameSym ω₂ τ₂ G) =
      permGameSym (ω₂ * ω₁) (fun r ↦ τ₂ r * τ₁ (ω₂.symm r)) G := rfl
/-- Inverse action law for `permGameSym`. -/
@[simp] theorem permGameSym_inv (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α) (G : ι → (ι → α) → ℝ) :
    permGameSym ω.symm (fun r ↦ (τ (ω r)).symm) (permGameSym ω τ G) = G := by
  ext p a; simp [permGameSym_apply]

private theorem profileEquiv_update [DecidableEq ι] (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (a : ι → α) (p : ι) (x : α) :
    (fun q ↦ τ q (Function.update a p x (ω.symm q))) =
      Function.update (profileEquiv ω τ a) (ω p) (τ (ω p) x) := by
  ext q; by_cases hq : q = ω p
  · subst hq; simp [profileEquiv]
  · have hne : ω.symm q ≠ p := fun h ↦ hq (by rw [← h, ω.apply_symm_apply])
    simp [profileEquiv, hq, hne]

private theorem isTrivialPayoff_permGameSym_imp (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    {G : ι → (ι → α) → ℝ} {p : ι} (h : IsTrivialPayoff G (ω p)) :
    IsTrivialPayoff (permGameSym ω τ G) p := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun r ↦ b fun q ↦ τ q.1 (r ⟨ω.symm q.1, fun h0 ↦ q.2 (ω.symm_apply_eq.mp h0)⟩),
    fun a ↦ hb _⟩
/-- `IsNontrivialPayoff` is preserved along player reindexing under `permGameSym`. -/
@[simp] theorem isNontrivialPayoff_permGameSym_iff (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G : ι → (ι → α) → ℝ) (p : ι) :
    IsNontrivialPayoff (permGameSym ω τ G) p ↔ IsNontrivialPayoff G (ω p) := by
  refine not_congr ⟨fun h ↦ ?_, isTrivialPayoff_permGameSym_imp ω τ⟩
  have h' := isTrivialPayoff_permGameSym_imp ω.symm (fun r ↦ (τ (ω r)).symm)
    (p := ω p) (by simpa using h)
  simpa using h'
end HomogeneousSymmetry

section SymmetricMetric
variable {ι α : Type*} [DecidableEq ι] [Fintype α]

private theorem centerPayoff_permGameSym (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G : ι → (ι → α) → ℝ) (p : ι) (a : ι → α) :
    centerPayoff (permGameSym ω τ G) p a = centerPayoff G (ω p) (profileEquiv ω τ a) := by
  have hmean : playerMean (permGameSym ω τ G) p a = playerMean G (ω p) (profileEquiv ω τ a) := by
    simp only [playerMean_apply, permGameSym_apply]; simp_rw [profileEquiv_update]
    rw [Equiv.sum_comp (τ (ω p)) (fun y ↦ G (ω p) (Function.update (profileEquiv ω τ a) (ω p) y))]
  rw [centerPayoff_apply, centerPayoff_apply, hmean]; rfl

variable [Fintype ι]

private theorem equilNorm_permGameSym (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G : ι → (ι → α) → ℝ) (p : ι) : equilNorm (permGameSym ω τ G) p = equilNorm G (ω p) := by
  have hn : frobNorm (centerPayoff (permGameSym ω τ G) p) = frobNorm (centerPayoff G (ω p)) := by
    simp only [frobNorm_apply, centerPayoff_permGameSym]
    rw [(profileEquiv ω τ).sum_comp (fun b ↦ (centerPayoff G (ω p) b) ^ 2)]
  simp only [equilNorm_apply, hn]
/-- `equilEmbed` commutes with player and strategy permutations `permGameSym ω τ`. -/
@[simp] theorem equilEmbed_permGameSym (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G : ι → (ι → α) → ℝ) : equilEmbed (permGameSym ω τ G) = permGameSym ω τ (equilEmbed G) := by
  ext p a; rw [equilEmbed_apply, permGameSym_apply, equilEmbed_apply, centerPayoff_permGameSym,
    equilNorm_permGameSym]; rfl
/-- `equilEps` commutes with `permGameSym ω τ` and player-permuted tolerances `ε ∘ ω`. -/
@[simp] theorem equilEps_permGameSym (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G : ι → (ι → α) → ℝ) (ε : ι → ℝ) (p : ι) :
    equilEps (permGameSym ω τ G) (ε ∘ ω) p = equilEps G ε (ω p) := by
  simp only [equilEps_apply, Function.comp_apply, equilNorm_permGameSym]
/-- Isometric invariance of `equilDist` under simultaneous `permGameSym ω τ` on both games. -/
theorem equilDist_permGameSym_both (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ) (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) :
    equilDist (permGameSym ω τ G₁) (ε₁ ∘ ω) (permGameSym ω τ G₂) (ε₂ ∘ ω) =
      equilDist G₁ ε₁ G₂ ε₂ := by
  have hp (p : ι) : equilPlayerDist (permGameSym ω τ G₁) (permGameSym ω τ G₂) p =
      equilPlayerDist G₁ G₂ (ω p) := by
    simp only [equilPlayerDist_apply, equilEmbed_permGameSym, frobInner_apply]
    exact congr_arg Real.arccos ((profileEquiv ω τ).sum_comp
      (fun b ↦ equilEmbed G₁ (ω p) b * equilEmbed G₂ (ω p) b))
  simp only [equilDist_apply, equilGameDist_apply, hp, equilEps_permGameSym]
  rw [Equiv.sum_comp ω (fun q ↦ (equilPlayerDist G₁ G₂ q) ^ 2),
    Equiv.sum_comp ω (fun q ↦ (equilEps G₁ ε₁ q - equilEps G₂ ε₂ q) ^ 2)]

variable [DecidableEq α]

/-- Equilibrium-symmetric distance minimizing `equilDist` over all player permutations $\omega$ and
strategy permutations $\tau$. -/
noncomputable def symEquilDist (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun g : Equiv.Perm ι × (ι → Equiv.Perm α) ↦
    equilDist (permGameSym g.1 g.2 G₁) (ε₁ ∘ g.1) G₂ ε₂
@[grind =] theorem symEquilDist_apply (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) : symEquilDist G₁ ε₁ G₂ ε₂ =
      Finset.univ.inf' Finset.univ_nonempty fun g : Equiv.Perm ι × (ι → Equiv.Perm α) ↦
        equilDist (permGameSym g.1 g.2 G₁) (ε₁ ∘ g.1) G₂ ε₂ := rfl
/-- `symEquilDist` is bounded above by `equilDist` at any symmetry `(ω, τ)`. -/
theorem symEquilDist_le (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ) (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) :
    symEquilDist G₁ ε₁ G₂ ε₂ ≤ equilDist (permGameSym ω τ G₁) (ε₁ ∘ ω) G₂ ε₂ :=
  Finset.inf'_le _ (Finset.mem_univ (ω, τ))
/-- `symEquilDist` is bounded above by `equilDist`. -/
theorem symEquilDist_le_equilDist (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) :
    symEquilDist G₁ ε₁ G₂ ε₂ ≤ equilDist G₁ ε₁ G₂ ε₂ := by
  simpa using symEquilDist_le 1 1 G₁ ε₁ G₂ ε₂
/-- Nonnegativity of `symEquilDist`. -/
theorem symEquilDist_nonneg (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) : 0 ≤ symEquilDist G₁ ε₁ G₂ ε₂ :=
  Finset.le_inf' _ _ fun _ _ ↦ equilDist_nonneg _ _ _ _
/-- Left invariance of `symEquilDist` under `permGameSym ω τ`. -/
@[simp] theorem symEquilDist_permGameSym_left (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ) (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) :
    symEquilDist (permGameSym ω τ G₁) (ε₁ ∘ ω) G₂ ε₂ = symEquilDist G₁ ε₁ G₂ ε₂ := by
  have hge (ω₀ : Equiv.Perm ι) (τ₀ : ι → Equiv.Perm α) (H : ι → (ι → α) → ℝ) (δ : ι → ℝ) :
      symEquilDist H δ G₂ ε₂ ≤ symEquilDist (permGameSym ω₀ τ₀ H) (δ ∘ ω₀) G₂ ε₂ :=
    Finset.le_inf' _ _ fun ⟨ω', τ'⟩ _ ↦ by
      rw [permGameSym_comp, Function.comp_assoc]; exact symEquilDist_le _ _ H δ G₂ ε₂
  refine le_antisymm ?_ (hge ω τ G₁ ε₁)
  have hinv := hge ω.symm (fun r ↦ (τ (ω r)).symm) (permGameSym ω τ G₁) (ε₁ ∘ ω)
  have heps : (ε₁ ∘ ω) ∘ ω.symm = ε₁ := by ext p; simp
  rwa [permGameSym_inv, heps] at hinv
/-- Symmetry of `symEquilDist`. -/
theorem symEquilDist_comm (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) :
    symEquilDist G₁ ε₁ G₂ ε₂ = symEquilDist G₂ ε₂ G₁ ε₁ := by
  have hle (H₁ : ι → (ι → α) → ℝ) (δ₁ : ι → ℝ) (H₂ : ι → (ι → α) → ℝ) (δ₂ : ι → ℝ) :
      symEquilDist H₂ δ₂ H₁ δ₁ ≤ symEquilDist H₁ δ₁ H₂ δ₂ :=
    Finset.le_inf' _ _ fun ⟨ω, τ⟩ _ ↦ by
      let τ' : ι → Equiv.Perm α := fun r ↦ (τ (ω r)).symm
      have heps : (δ₁ ∘ ω) ∘ ω.symm = δ₁ := by ext p; simp
      calc symEquilDist H₂ δ₂ H₁ δ₁
        _ ≤ equilDist (permGameSym ω.symm τ' H₂) (δ₂ ∘ ω.symm) H₁ δ₁ := symEquilDist_le _ _ _ _ _ _
        _ = equilDist (permGameSym ω.symm τ' H₂) (δ₂ ∘ ω.symm)
              (permGameSym ω.symm τ' (permGameSym ω τ H₁)) ((δ₁ ∘ ω) ∘ ω.symm) := by
            rw [permGameSym_inv, heps]
        _ = equilDist (permGameSym ω τ H₁) (δ₁ ∘ ω) H₂ δ₂ := by
            rw [equilDist_permGameSym_both, equilDist_comm]
  exact le_antisymm (hle G₂ ε₂ G₁ ε₁) (hle G₁ ε₁ G₂ ε₂)
/-- Right invariance of `symEquilDist` under `permGameSym ω τ`. -/
@[simp] theorem symEquilDist_permGameSym_right (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α)
    (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ) (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) :
    symEquilDist G₁ ε₁ (permGameSym ω τ G₂) (ε₂ ∘ ω) = symEquilDist G₁ ε₁ G₂ ε₂ := by
  rw [symEquilDist_comm, symEquilDist_permGameSym_left, symEquilDist_comm]
/-- Triangle inequality for `symEquilDist`. -/
theorem symEquilDist_triangle (G₁ : ι → (ι → α) → ℝ) (ε₁ : ι → ℝ)
    (G₂ : ι → (ι → α) → ℝ) (ε₂ : ι → ℝ) (G₃ : ι → (ι → α) → ℝ) (ε₃ : ι → ℝ) :
    symEquilDist G₁ ε₁ G₃ ε₃ ≤ symEquilDist G₁ ε₁ G₂ ε₂ + symEquilDist G₂ ε₂ G₃ ε₃ := by
  obtain ⟨⟨ω₁, τ₁⟩, _, h₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun g : Equiv.Perm ι × (ι → Equiv.Perm α) ↦ equilDist (permGameSym g.1 g.2 G₁) (ε₁ ∘ g.1) G₂ ε₂
  obtain ⟨⟨ω₂, τ₂⟩, _, h₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun g : Equiv.Perm ι × (ι → Equiv.Perm α) ↦ equilDist (permGameSym g.1 g.2 G₂) (ε₂ ∘ g.1) G₃ ε₃
  rw [← symEquilDist_apply] at h₁ h₂
  rw [h₁, h₂, ← equilDist_permGameSym_both ω₂ τ₂ (permGameSym ω₁ τ₁ G₁) (ε₁ ∘ ω₁) G₂ ε₂,
    permGameSym_comp, Function.comp_assoc]
  exact (symEquilDist_le _ _ G₁ ε₁ G₃ ε₃).trans (equilDist_triangle _ _ _ _ _ _)
/-- For nontrivial games, `symEquilDist` vanishes iff the games agree after embedding up to some
player permutation $\omega$ and strategy permutations $\tau$. -/
theorem symEquilDist_eq_zero_iff_of_nontrivial {G₁ G₂ : ι → (ι → α) → ℝ} {ε₁ ε₂ : ι → ℝ}
    (h₁ : ∀ p, IsNontrivialPayoff G₁ p) (h₂ : ∀ p, IsNontrivialPayoff G₂ p) :
    symEquilDist G₁ ε₁ G₂ ε₂ = 0 ↔ ∃ (ω : Equiv.Perm ι) (τ : ι → Equiv.Perm α),
      equilEmbed (permGameSym ω τ G₁) = equilEmbed G₂ ∧
        equilEps (permGameSym ω τ G₁) (ε₁ ∘ ω) = equilEps G₂ ε₂ := by
  refine ⟨fun h0 ↦ ?_, fun ⟨ω, τ, hG, hε⟩ ↦ ?_⟩
  · obtain ⟨⟨ω, τ⟩, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun g :
      Equiv.Perm ι × (ι → Equiv.Perm α) ↦ equilDist (permGameSym g.1 g.2 G₁) (ε₁ ∘ g.1) G₂ ε₂
    rw [symEquilDist_apply, hmin] at h0
    have h1' : ∀ p, IsNontrivialPayoff (permGameSym ω τ G₁) p := fun p ↦
      (isNontrivialPayoff_permGameSym_iff ω τ G₁ p).mpr (h₁ (ω p))
    exact ⟨ω, τ, (equilDist_eq_zero_iff_of_nontrivial h1' h₂).mp h0⟩
  · have h1' : ∀ p, IsNontrivialPayoff (permGameSym ω τ G₁) p := fun p ↦
      (isNontrivialPayoff_permGameSym_iff ω τ G₁ p).mpr (h₁ (ω p))
    have hd0 : equilDist (permGameSym ω τ G₁) (ε₁ ∘ ω) G₂ ε₂ = 0 :=
      (equilDist_eq_zero_iff_of_nontrivial h1' h₂).mpr ⟨hG, hε⟩
    exact le_antisymm ((symEquilDist_le ω τ G₁ ε₁ G₂ ε₂).trans_eq hd0)
      (symEquilDist_nonneg G₁ ε₁ G₂ ε₂)
end SymmetricMetric

section LexicographicSymmetricEmbedding
variable {n m : ℕ}

/-- Canonical strategy-sorting permutation $\tau^*_p$ obtained by sorting opponent profiles and
lexicographically sorting player $p$'s strategies via `Tuple.sort`. -/
noncomputable def symLexStrategyPerm (G : Fin n → (Fin n → Fin m) → ℝ) (p : Fin n) :
    Equiv.Perm (Fin m) :=
  Tuple.sort fun ap : Fin m ↦
    let f : Fin (Fintype.card ({j : Fin n // j ≠ p} → Fin m)) → ℝ := fun idx ↦
      G p ((Equiv.piSplitAt p (fun _ ↦ Fin m)).symm (ap, (Fintype.equivFin _).symm idx))
    (toLex (f ∘ Tuple.sort f) : Lex (Fin (Fintype.card ({j : Fin n // j ≠ p} → Fin m)) → ℝ))

/-- Canonical player-sorting permutation $\omega^*$ obtained by sorting each player's payoff tensor
and lexicographically sorting players via `Tuple.sort`. -/
noncomputable def symLexPlayerPerm (G : Fin n → (Fin n → Fin m) → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort fun p : Fin n ↦
    let f : Fin (Fintype.card (Fin n → Fin m)) → ℝ :=
      fun idx ↦ G p ((Fintype.equivFin (Fin n → Fin m)).symm idx)
    (toLex (f ∘ Tuple.sort f) : Lex (Fin (Fintype.card (Fin n → Fin m)) → ℝ))

/-- Canonical lexicographically sorted symmetric game representative $G^{\mathrm{sym}}$. -/
noncomputable def symLexEmbed (G : Fin n → (Fin n → Fin m) → ℝ) : Fin n → (Fin n → Fin m) → ℝ :=
  permGameSym (symLexPlayerPerm G) (symLexStrategyPerm G) G
/-- Canonical player-reindexed tolerance vector $\varepsilon^{\mathrm{sym}} =
\varepsilon \circ \omega^*$. -/
noncomputable def symLexEps (G : Fin n → (Fin n → Fin m) → ℝ) (ε : Fin n → ℝ) : Fin n → ℝ :=
  ε ∘ symLexPlayerPerm G
/-- `symLexEmbed` is realized by `permGameSym` at `(symLexPlayerPerm G, symLexStrategyPerm G)`. -/
theorem symLexEmbed_eq_permGameSym (G : Fin n → (Fin n → Fin m) → ℝ) :
    symLexEmbed G = permGameSym (symLexPlayerPerm G) (symLexStrategyPerm G) G := rfl

@[simp] theorem symEquilDist_symLexEmbed_left (G G₂ : Fin n → (Fin n → Fin m) → ℝ)
    (ε ε₂ : Fin n → ℝ) :
    symEquilDist (symLexEmbed G) (symLexEps G ε) G₂ ε₂ = symEquilDist G ε G₂ ε₂ :=
  symEquilDist_permGameSym_left _ _ G ε G₂ ε₂

/-- For any nontrivial game $G$, `symLexEmbed G` has zero `symEquilDist` to $G$. -/
theorem symEquilDist_symLexEmbed_self_of_nontrivial {G : Fin n → (Fin n → Fin m) → ℝ}
    (ε : Fin n → ℝ) (hG : ∀ p, IsNontrivialPayoff G p) :
    symEquilDist (symLexEmbed G) (symLexEps G ε) G ε = 0 := by
  rw [symEquilDist_symLexEmbed_left]
  exact le_antisymm ((symEquilDist_le_equilDist G ε G ε).trans_eq
    (equilDist_self_of_nontrivial ε hG)) (symEquilDist_nonneg G ε G ε)
end LexicographicSymmetricEmbedding
end SymmetricEmbedding

section GameTheoreticRating
/-- Strict-lower-count strategy rank $w_p(a_p) = |\{b \mid r(b) < r(a_p)\}|$, assigning equal rank
to equal ratings. -/
noncomputable def strategyRank {α : Type*} [Fintype α] (r : α → ℝ) (a : α) : ℕ :=
  (@Finset.filter α (fun b ↦ r b < r a) (Classical.decPred _) Finset.univ).card

/-- Concrete rating example $[1.1, -0.2, 0.3, 0.3] \mapsto [3, 0, 1, 1]$. -/
theorem strategyRank_example : strategyRank (![(1.1 : ℝ), -0.2, 0.3, 0.3]) = ![3, 0, 1, 1] := by
  have hmem (a : Fin 4) (s : Finset (Fin 4))
      (hs : ∀ b : Fin 4, (![(1.1 : ℝ), -0.2, 0.3, 0.3] b < ![(1.1 : ℝ), -0.2, 0.3, 0.3] a) ↔
        b ∈ s) : strategyRank (![(1.1 : ℝ), -0.2, 0.3, 0.3]) a = s.card := by
    dsimp only [strategyRank]; congr 1; ext b; simp [hs b]
  ext a; fin_cases a
  · exact (hmem 0 {1, 2, 3} fun b ↦ by fin_cases b <;> norm_num).trans (by decide)
  · exact (hmem 1 ∅ fun b ↦ by fin_cases b <;> norm_num).trans (by decide)
  · exact (hmem 2 {1} fun b ↦ by fin_cases b <;> norm_num).trans (by decide)
  · exact (hmem 3 {1} fun b ↦ by fin_cases b <;> norm_num).trans (by decide)

/-- `strategyRank` is invariant under positive affine transformations $r \mapsto s \cdot r + c$. -/
theorem strategyRank_pos_affine {α : Type*} [Fintype α] (r : α → ℝ) {s : ℝ} (hs : 0 < s)
    (c : ℝ) : strategyRank (fun a ↦ s * r a + c) = strategyRank r := by
  ext a; dsimp only [strategyRank]; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_lt_add_iff_right,
    mul_lt_mul_iff_right₀ hs]

section RatingsOnGames
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Uniform opponent-average rating $r^{\mathrm{avg}}_p(a_p) =
\frac{1}{|A_{-p}|} \sum_{a_{-p}} G_p(a_p, a_{-p})$. -/
noncomputable def avgRating (G : ι → (∀ j, A j) → ℝ) (p : ι) (ap : A p) : ℝ :=
  (∑ aOther : (∀ j : {j // j ≠ p}, A j.1), G p ((Equiv.piSplitAt p A).symm (ap, aOther))) /
    (Fintype.card (∀ j : {j // j ≠ p}, A j.1) : ℝ)
@[grind =] theorem avgRating_apply (G : ι → (∀ j, A j) → ℝ) (p : ι) (ap : A p) :
    avgRating G p ap = (∑ aOther : (∀ j : {j // j ≠ p}, A j.1),
      G p ((Equiv.piSplitAt p A).symm (ap, aOther))) /
        (Fintype.card (∀ j : {j // j ≠ p}, A j.1) : ℝ) := rfl

/-- Under `affineTransform G s b`, `avgRating` scales by $s_p$ plus an $a_p$-independent offset. -/
theorem avgRating_affineTransform (G : ι → (∀ j, A j) → ℝ) (s : ι → ℝ)
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) (p : ι) (ap : A p) :
    avgRating (affineTransform G s b) p ap = s p * avgRating G p ap +
      (∑ aOther : (∀ j : {j // j ≠ p}, A j.1), b p aOther) /
        (Fintype.card (∀ j : {j // j ≠ p}, A j.1) : ℝ) := by
  simp only [avgRating_apply, affineTransform_apply, restrictOther_piSplitAt_symm,
    Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
/-- Rank-invariance of `avgRating` under positive playerwise affine transformations. -/
theorem strategyRank_avgRating_affineTransform (G : ι → (∀ j, A j) → ℝ) (s : ι → ℝ)
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) {p : ι} (hs : 0 < s p) :
    strategyRank (avgRating (affineTransform G s b) p) = strategyRank (avgRating G p) := by
  rw [funext (avgRating_affineTransform G s b p)]; exact strategyRank_pos_affine _ hs _
/-- `equilEmbed` preserves the `avgRating` strategy ranking of every player. -/
@[simp] theorem strategyRank_avgRating_equilEmbed (G : ι → (∀ j, A j) → ℝ) (p : ι) :
    strategyRank (avgRating (equilEmbed G) p) = strategyRank (avgRating G p) := by
  rw [equilEmbed_eq_affineTransform G]
  exact strategyRank_avgRating_affineTransform G _ _ (inv_pos.mpr (equilNorm_pos G p))

/-- Opponent-mixed (Nash-average) strategy rating
$r^{\mathrm{NA}}_p(a_p) = \sum_{a_{-p}} G_p(a_p, a_{-p}) \prod_{q \neq p} \mu_q(a_q)$. -/
noncomputable def nashAvgRating (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (p : ι) (ap : A p) : ℝ :=
  ∑ aOther : (∀ j : {j // j ≠ p}, A j.1),
    G p ((Equiv.piSplitAt p A).symm (ap, aOther)) * ∏ q : {j // j ≠ p}, (μ q.1).weights (aOther q)
@[grind =] theorem nashAvgRating_apply (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (p : ι) (ap : A p) :
    nashAvgRating G μ p ap = ∑ aOther : (∀ j : {j // j ≠ p}, A j.1),
      G p ((Equiv.piSplitAt p A).symm (ap, aOther)) *
        ∏ q : {j // j ≠ p}, (μ q.1).weights (aOther q) := rfl

/-- `nashAvgRating G μ p ap` agrees with `GameTheory.mixedPayoff` under pure play `ap`. -/
theorem nashAvgRating_eq_mixedPayoff (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (p : ι) (ap : A p) :
    nashAvgRating G μ p ap =
      GameTheory.mixedPayoff G p (Function.update μ p (Convexity.StdSimplex.single ap)) := by
  classical
  rw [GameTheory.mixedPayoff_def, ← (Equiv.piSplitAt p A).symm.sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun aOther _ ↦ ?_
  rw [Finset.sum_eq_single ap]
  · have hap : (Equiv.piSplitAt p A).symm (ap, aOther) p = ap := by simp [Equiv.piSplitAt]
    simp only [Fintype.prod_eq_mul_prod_subtype_ne _ p, Function.update_self, hap,
      Convexity.StdSimplex.weights_single, Finsupp.single_eq_same, one_mul]
    have hprod : (∏ q : {j // j ≠ p}, (Function.update μ p (.single ap) q.1).weights
        ((Equiv.piSplitAt p A).symm (ap, aOther) q.1)) =
        ∏ q : {j // j ≠ p}, (μ q.1).weights (aOther q) :=
      Finset.prod_congr rfl fun q _ ↦ by simp [Equiv.piSplitAt, q.2]
    rw [hprod, mul_comm]
  · intro x _ hne
    have hx : (Equiv.piSplitAt p A).symm (x, aOther) p = x := by simp [Equiv.piSplitAt]
    simp only [Fintype.prod_eq_mul_prod_subtype_ne _ p, Function.update_self, hx,
      Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne' hne.symm, zero_mul]
  · intro hap; exact (hap (Finset.mem_univ ap)).elim

/-- Under `affineTransform G s b`, `nashAvgRating` scales by $s_p$ plus an $a_p$-independent
expected offset. -/
theorem nashAvgRating_affineTransform (G : ι → (∀ j, A j) → ℝ) (s : ι → ℝ)
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (p : ι) (ap : A p) :
    nashAvgRating (affineTransform G s b) μ p ap = s p * nashAvgRating G μ p ap +
      ∑ aOther : (∀ j : {j // j ≠ p}, A j.1),
        b p aOther * ∏ q : {j // j ≠ p}, (μ q.1).weights (aOther q) := by
  simp only [nashAvgRating_apply, affineTransform_apply, restrictOther_piSplitAt_symm, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
/-- Rank-invariance of `nashAvgRating` under positive playerwise affine transformations. -/
theorem strategyRank_nashAvgRating_affineTransform (G : ι → (∀ j, A j) → ℝ) (s : ι → ℝ)
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    {p : ι} (hs : 0 < s p) :
    strategyRank (nashAvgRating (affineTransform G s b) μ p) =
      strategyRank (nashAvgRating G μ p) := by
  rw [funext (nashAvgRating_affineTransform G s b μ p)]; exact strategyRank_pos_affine _ hs _
/-- `equilEmbed` preserves the `nashAvgRating` strategy ranking of every player. -/
@[simp] theorem strategyRank_nashAvgRating_equilEmbed (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (p : ι) :
    strategyRank (nashAvgRating (equilEmbed G) μ p) = strategyRank (nashAvgRating G μ p) := by
  rw [equilEmbed_eq_affineTransform G]
  exact strategyRank_nashAvgRating_affineTransform G _ _ μ (inv_pos.mpr (equilNorm_pos G p))
end RatingsOnGames
end GameTheoreticRating

end Papers.arxiv_2304_09978

end
