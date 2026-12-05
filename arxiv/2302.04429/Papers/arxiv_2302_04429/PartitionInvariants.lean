module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v2), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import PaperLib.NumberTheory.HilbertSymbol.KaplanskyRadical
import TauCeti.NumberTheory.LocalField.Squares

/-!
# Ramified Quadratic Character and Combinatorial Partition Invariants

This module formalizes the ramified quadratic character $\chi$ and the combinatorial partition,
crossing, shift, and local factor invariants for Masahiro Watanabe, *On the calculation of the
ramified Siegel series* (`arXiv:2302.04429v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.ramifiedQuadChar`: the ramified quadratic character
  $\chi(x) = (\pi, x)_F$ defined via the local Hilbert symbol.
- `Papers.arxiv_2302_04429.involutionSet`, `fixedCount`, `blockFixedCount`, `twoCycleCount`:
  involutions $\sigma \in \mathfrak{S}_n$ and fixed-point / $2$-cycle counts $c_1(\sigma)$,
  $c_1^{(k)}(\sigma)$, $c_2(\sigma)$.
- `Papers.arxiv_2302_04429.IsSigmaPartition`, `sigmaPartitions`, `tailCount`, `tailTriangular`,
  `partitionInversion`, `sigmaCrossing`: ordered $\sigma$-stable partitions
  $I_0 \sqcup \dots \sqcup I_r = \mathrm{Fin}\, n$ and invariants $n^{(k)}$, $n(k)$,
  $\tau(\{I_i\})$, $t(\sigma, \{I_i\})$.
- `Papers.arxiv_2302_04429.sigmaShift`, `blockLowerBound`, `oddNegIndexSet`, `rhoTildeTwo`,
  `xiFactorChi`, `xiFactorTriv`, `nuIndexSet`: shift exponents $e_{\sigma,i,k}$, block bounds
  $b_l(\sigma, B)$, parity-filtered negative index sets $B_i(\lambda)$, exponents
  $2\tilde{\rho}_{l,\lambda}(\sigma; B)$, local factors $\xi_{i,\lambda}(B)_\chi$ and
  $\xi_{i,\lambda}(B)_1$, and summation index sets $\{\nu\}_k^t$.

## Source correspondence

- `On_the_calculation_of_the_ramified_Siegel_series_250901.tex`
  lines 168–215, 231–233, 621–641, 844–868, 885–889, 1263–1272, 1293–1296: $\chi$,
  $\sigma$-stable partitions, $c_1^{(k)}(\sigma)$, $c_2(\sigma)$, $n^{(k)}$, $n(k)$, $\tau$, $t$,
  $e_{\sigma,i,k}$, $b_l(\sigma, B)$, $B_i(\lambda)$, $\tilde{\rho}_{l,\lambda}$,
  $\xi_{i,\lambda}(B)_\chi$, $\xi_{i,\lambda}(B)_1$, and $\{\nu\}_k^t$.

## Formalization notes

- In `On_the_calculation_of_the_ramified_Siegel_series_250901.tex` lines 209–214, 862–867,
  1266–1271, and 1315–1328 (see also lines 206–215, 859–868, 1104–1107, 1177–1194, and
  1263–1272), $\xi_{i,\lambda}(B)_\chi$ and $\xi_{i,\lambda}(B)_1$ list the cases
  $e_i + \lambda \ge 0$ and $e_i + \lambda = -1$ (which cover all indices occurring in the main
  theorem sums since $\lambda_l \ge -b_l(\sigma, B) \ge -e_i - 1$ whenever $\sigma(i) = i$); for
  $e_i + \lambda \le -2$ the underlying unit Gauss integral
  $I^*(-\varepsilon v_i \pi^{e_i + \lambda})$ vanishes
  (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex` lines 1018–1024 and 1088–1094,
  specifically line 1093), so `xiFactorChi` and `xiFactorTriv` evaluate to $0$ when
  $e_i + \lambda < -1$.
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing TauCeti
open scoped ValuativeRel

/-! ### Ramified Quadratic Character -/

/-- The ramified quadratic character $\chi(x) = (\pi, x)_F$ defined via the local Hilbert symbol
for a fixed uniformizer $\pi \in F^\times$ in residue characteristic $\ne 2$. -/
noncomputable def ramifiedQuadChar {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) : Fˣ →* ℂˣ where
  toFun x := Units.map (Int.castRingHom ℂ).toMonoidHom (TauCeti.hilbertSymbol ϖ x)
  map_one' := by simp
  map_mul' x y := by
    have h2 : (2 : F) ≠ 0 := (h2u.map (Subring.subtype 𝒪[F])).ne_zero
    rw [TauCeti.hilbertSymbol_mul_right h2, map_mul]

/-- Explicit formula for `ramifiedQuadChar`. -/
theorem ramifiedQuadChar_def {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ x : Fˣ) :
    ramifiedQuadChar h2u ϖ x =
      Units.map (Int.castRingHom ℂ).toMonoidHom (TauCeti.hilbertSymbol ϖ x) := by rfl

/-- Evaluation of `ramifiedQuadChar` in terms of the local Hilbert symbol. -/
@[simp, grind =]
theorem ramifiedQuadChar_apply {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ x : Fˣ) :
    ramifiedQuadChar h2u ϖ x =
      Units.map (Int.castRingHom ℂ).toMonoidHom (TauCeti.hilbertSymbol ϖ x) := by rfl

/-- Every value of `ramifiedQuadChar` squares to $1$. -/
theorem ramifiedQuadChar_sq {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ x : Fˣ) :
    ramifiedQuadChar h2u ϖ x ^ 2 = 1 := by
  rw [ramifiedQuadChar_apply, ← map_pow]
  rcases Int.units_eq_one_or (TauCeti.hilbertSymbol ϖ x) with h | h <;> simp [h]

/-- Evaluation $\chi(-\pi) = 1$ of the ramified quadratic character. -/
theorem ramifiedQuadChar_neg_self {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) :
    ramifiedQuadChar h2u ϖ (-ϖ) = 1 := by simp [TauCeti.hilbertSymbol_neg_self]

/-- Identity $\chi(\pi) = \chi(-1)$ for the ramified quadratic character. -/
theorem ramifiedQuadChar_self {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) :
    ramifiedQuadChar h2u ϖ ϖ = ramifiedQuadChar h2u ϖ (-1) := by
  simp [TauCeti.hilbertSymbol_self]

/-- Non-triviality of `ramifiedQuadChar` when $\pi$ is a uniformizer and
$2 \in \mathfrak{o}_F^\times$. -/
theorem ramifiedQuadChar_ne_one {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) :
    ramifiedQuadChar h2u ϖ ≠ 1 := by
  have h2 : (2 : F) ≠ 0 := (h2u.map (Subring.subtype 𝒪[F])).ne_zero
  have hnsq : ¬ IsSquare ϖ := TauCeti.not_isSquare_of_isUniformizer ((isUniformizer_def ϖ).mpr hϖ)
  obtain ⟨b, hb⟩ := TauCeti.exists_hilbertSymbol_eq_neg_one h2 hnsq
  intro h1; have hb1 := congrArg (fun φ : Fˣ →* ℂˣ ↦ (φ b : ℂ)) h1
  simp [hb] at hb1; norm_num at hb1

/-! ### Combinatorial Partition and Exponent Invariants -/

/-- Set of involutions $\{\sigma \in \mathfrak{S}_n \mid \sigma^2 = 1\}$. -/
def involutionSet (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ σ * σ = 1

/-- Explicit filter definition of `involutionSet`. -/
theorem involutionSet_def (n : ℕ) :
    involutionSet n = Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ * σ = 1 := by rfl

/-- Membership in `involutionSet` is equivalent to $\sigma^2 = 1$. -/
@[simp, grind =]
theorem mem_involutionSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ involutionSet n ↔ σ * σ = 1 := by simp [involutionSet]

/-- Pointwise involution identity $\sigma(\sigma(i)) = i$ for $\sigma$ in `involutionSet n`. -/
theorem involutionSet_apply_apply {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ involutionSet n)
    (i : Fin n) : σ (σ i) = i :=
  Equiv.Perm.ext_iff.mp (mem_involutionSet_iff.mp hσ) i

/-- Number of fixed points $c_1(\sigma) = \#\{i \in \mathrm{Fin}\, n \mid \sigma(i) = i\}$. -/
def fixedCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = i).card

/-- Explicit cardinality formula for `fixedCount`. -/
theorem fixedCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    fixedCount σ = (Finset.univ.filter fun i : Fin n ↦ σ i = i).card := by rfl

/-- Number of fixed points $c_1^{(k)}(\sigma) = \#\{i \in I_k \mid \sigma(i) = i\}$ in a block. -/
def blockFixedCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  (S.filter fun i : Fin n ↦ σ i = i).card

/-- Explicit cardinality formula for `blockFixedCount`. -/
theorem blockFixedCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    blockFixedCount σ S = (S.filter fun i : Fin n ↦ σ i = i).card := by rfl

/-- Fixed-point count on the full index set equals `fixedCount`. -/
@[simp, grind =]
theorem blockFixedCount_univ {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    blockFixedCount σ Finset.univ = fixedCount σ := by rfl

/-- Number of $2$-cycles
$c_2(\sigma) = \frac{1}{2} \#\{i \in \mathrm{Fin}\, n \mid \sigma(i) \neq i\}$. -/
def twoCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i).card / 2

/-- Explicit formula for `twoCycleCount`. -/
theorem twoCycleCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    twoCycleCount σ = (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i).card / 2 := by rfl

/-- Decomposition $c_1(\sigma) + 2 c_2(\sigma) = n$ for any involution
$\sigma \in \mathfrak{S}_n$. -/
theorem fixedCount_add_two_mul_twoCycleCount {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ involutionSet n) : fixedCount σ + 2 * twoCycleCount σ = n := by
  let S_ne := Finset.univ.filter fun i : Fin n ↦ σ i ≠ i
  let S_lt := Finset.univ.filter fun i : Fin n ↦ i < σ i
  let S_gt := Finset.univ.filter fun i : Fin n ↦ σ i < i
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : S_ne = S_lt ∪ S_gt := by
    ext i; simp only [S_ne, S_lt, S_gt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and, ne_iff_lt_or_gt, or_comm]
  have hbij : S_lt.card = S_gt.card :=
    Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [involutionSet_apply_apply hσ]; exact (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [involutionSet_apply_apply hσ]; exact (Finset.mem_filter.mp hj).2⟩,
        involutionSet_apply_apply hσ j⟩)
  have heven : S_ne.card = 2 * S_lt.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij, two_mul]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n ↦ σ i = i)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have h2c : 2 * twoCycleCount σ = S_ne.card := by
    rw [twoCycleCount_def, heven, Nat.mul_div_cancel_left _ (by omega)]
  rw [fixedCount_def, h2c]; exact hpart

/-- Predicate characterizing ordered partitions $I_0 \sqcup \dots \sqcup I_r = \mathrm{Fin}\, n$
into nonempty, pairwise disjoint, $\sigma$-stable subsets. -/
def IsSigmaPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) : Prop :=
  (∀ S ∈ L, S.Nonempty) ∧ L.Pairwise Disjoint ∧
    (∀ S ∈ L, ∀ i ∈ S, σ i ∈ S) ∧ L.foldr (· ∪ ·) ∅ = Finset.univ

/-- Unfolding characterization of `IsSigmaPartition`. -/
theorem isSigmaPartition_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) :
    IsSigmaPartition σ L ↔
      (∀ S ∈ L, S.Nonempty) ∧ L.Pairwise Disjoint ∧
        (∀ S ∈ L, ∀ i ∈ S, σ i ∈ S) ∧ L.foldr (· ∪ ·) ∅ = Finset.univ := by rfl

/-- Decidability of `IsSigmaPartition`. -/
scoped instance instDecidableIsSigmaPartition {n : ℕ} (σ : Equiv.Perm (Fin n))
    (L : List (Finset (Fin n))) : Decidable (IsSigmaPartition σ L) :=
  decidable_of_iff _ (isSigmaPartition_def σ L).symm

private lemma length_le_of_pairwise_disjoint_nonempty {α : Type*} [Fintype α]
    {L : List (Finset α)} (hne : ∀ S ∈ L, S.Nonempty) (hdisj : L.Pairwise Disjoint) :
    L.length ≤ Fintype.card α := by
  classical
  have hdisj_foldr : ∀ {S : Finset α} {M : List (Finset α)},
      (∀ T ∈ M, Disjoint S T) → Disjoint S (M.foldr (· ∪ ·) (∅ : Finset α)) := by
    intro S M h
    induction M with
    | nil => simp
    | cons T M ih =>
      simp only [List.foldr_cons, Finset.disjoint_union_right]
      exact ⟨h T List.mem_cons_self, ih fun A hA ↦ h A (List.mem_cons_of_mem _ hA)⟩
  have hlen_le : ∀ {M : List (Finset α)}, (∀ S ∈ M, S.Nonempty) →
      M.length ≤ (M.map Finset.card).sum := by
    intro M hM
    induction M with
    | nil => simp
    | cons S M ih =>
      have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos (hM S List.mem_cons_self)
      have h2 := ih (fun A hA ↦ hM A (List.mem_cons_of_mem _ hA))
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hsum : (L.map Finset.card).sum = (L.foldr (· ∪ ·) (∅ : Finset α)).card := by
    induction L with
    | nil => simp
    | cons S L ih =>
      rw [List.pairwise_cons] at hdisj
      have hdsj := hdisj_foldr hdisj.1
      rw [List.map_cons, List.sum_cons, List.foldr_cons, Finset.card_union_of_disjoint hdsj,
        ih (fun A hA ↦ hne A (List.mem_cons_of_mem _ hA)) hdisj.2]
  exact (hlen_le hne).trans (hsum ▸ Finset.card_le_univ _)

/-- Finite set of all ordered $\sigma$-stable partitions
$I_0 \sqcup \dots \sqcup I_r = \mathrm{Fin}\, n$. -/
def sigmaPartitions (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (List (Finset (Fin n))) :=
  ((Finset.range (n + 1)).biUnion fun k ↦
    (Fintype.piFinset fun _ : Fin k ↦
      (Finset.univ : Finset (Finset (Fin n)))).image List.ofFn).filter
    (IsSigmaPartition σ)

/-- Explicit construction of `sigmaPartitions`. -/
theorem sigmaPartitions_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    sigmaPartitions n σ =
      ((Finset.range (n + 1)).biUnion fun k ↦
        (Fintype.piFinset fun _ : Fin k ↦
          (Finset.univ : Finset (Finset (Fin n)))).image List.ofFn).filter
        (IsSigmaPartition σ) := by rfl

/-- Membership in `sigmaPartitions` is equivalent to `IsSigmaPartition`. -/
@[simp, grind =]
theorem mem_sigmaPartitions_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))} :
    L ∈ sigmaPartitions n σ ↔ IsSigmaPartition σ L := by
  simp only [sigmaPartitions, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and,
    and_iff_right_iff_imp]
  intro hL
  have hlen : L.length < n + 1 := by
    have h := length_le_of_pairwise_disjoint_nonempty hL.1 hL.2.1
    rw [Fintype.card_fin] at h; omega
  exact ⟨L.length, hlen, fun i ↦ L[i], List.ofFn_getElem⟩

/-- Tail cardinality $n^{(k)} = \sum_{l=k}^r \# I_l$. -/
def tailCount {n : ℕ} (L : List (Finset (Fin n))) (k : ℕ) : ℕ :=
  ((L.drop k).map Finset.card).sum

/-- Explicit formula for `tailCount`. -/
theorem tailCount_def {n : ℕ} (L : List (Finset (Fin n))) (k : ℕ) :
    tailCount L k = ((L.drop k).map Finset.card).sum := by rfl

/-- `tailCount` vanishes past the length of the partition. -/
@[simp, grind =]
theorem tailCount_of_length_le {n : ℕ} (L : List (Finset (Fin n))) {k : ℕ} (hk : L.length ≤ k) :
    tailCount L k = 0 := by simp [tailCount, List.drop_of_length_le hk]

/-- Triangular tail invariant $n(k) = \frac{n^{(k)}(n^{(k)} + 1)}{2}$. -/
def tailTriangular {n : ℕ} (L : List (Finset (Fin n))) (k : ℕ) : ℕ :=
  tailCount L k * (tailCount L k + 1) / 2

/-- Explicit formula for `tailTriangular`. -/
theorem tailTriangular_def {n : ℕ} (L : List (Finset (Fin n))) (k : ℕ) :
    tailTriangular L k = tailCount L k * (tailCount L k + 1) / 2 := by rfl

/-- `tailTriangular` vanishes past the length of the partition. -/
@[simp, grind =]
theorem tailTriangular_of_length_le {n : ℕ} (L : List (Finset (Fin n))) {k : ℕ}
    (hk : L.length ≤ k) : tailTriangular L k = 0 := by simp [tailTriangular, hk]

/-- Partition inversion count
$\tau(\{I_i\}) = \sum_{l=1}^r
  \#\{(i, j) \in I_l \times (I_0 \cup \dots \cup I_{l-1}) \mid j < i\}$. -/
def partitionInversion {n : ℕ} (L : List (Finset (Fin n))) : ℕ :=
  ∑ l ∈ Finset.range L.length,
    (((L.getD l ∅) ×ˢ ((L.take l).foldr (· ∪ ·) ∅)).filter
      fun p : Fin n × Fin n ↦ p.2 < p.1).card

/-- Explicit formula for `partitionInversion`. -/
theorem partitionInversion_def {n : ℕ} (L : List (Finset (Fin n))) :
    partitionInversion L = ∑ l ∈ Finset.range L.length,
      (((L.getD l ∅) ×ˢ ((L.take l).foldr (· ∪ ·) ∅)).filter
        fun p : Fin n × Fin n ↦ p.2 < p.1).card := by rfl

/-- `partitionInversion` of the empty list is zero. -/
@[simp, grind =]
theorem partitionInversion_nil {n : ℕ} : partitionInversion ([] : List (Finset (Fin n))) = 0 := by
  simp [partitionInversion]

/-- Crossing count
$t(\sigma, \{I_i\}) = \sum_{l=0}^r \#\{(i, j) \in I_l \times I_l \mid
  i < j < \sigma(i),\, \sigma(j) < \sigma(i)\}$. -/
def sigmaCrossing {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) : ℕ :=
  ∑ l ∈ Finset.range L.length,
    (((L.getD l ∅) ×ˢ (L.getD l ∅)).filter
      fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card

/-- Explicit formula for `sigmaCrossing`. -/
theorem sigmaCrossing_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) :
    sigmaCrossing σ L = ∑ l ∈ Finset.range L.length,
      (((L.getD l ∅) ×ˢ (L.getD l ∅)).filter
        fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card := by rfl

/-- `sigmaCrossing` on the empty partition is zero. -/
@[simp, grind =]
theorem sigmaCrossing_nil {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sigmaCrossing σ ([] : List (Finset (Fin n))) = 0 := by simp [sigmaCrossing]

/-- Shift exponent $e_{\sigma, i, k} \in \{0, 1, 2\}$. -/
def sigmaShift {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) : ℤ :=
  if k ≤ i ∧ k ≤ σ i then 0
  else if (σ i < k ∧ k ≤ i) ∨ (i < k ∧ k ≤ σ i) then 1
  else 2

/-- Explicit formula for `sigmaShift`. -/
theorem sigmaShift_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    sigmaShift σ i k =
      if k ≤ i ∧ k ≤ σ i then 0
      else if (σ i < k ∧ k ≤ i) ∨ (i < k ∧ k ≤ σ i) then 1
      else 2 := by rfl

/-- Specialization of `sigmaShift` at a fixed point $\sigma(i) = i$. -/
@[simp, grind =]
theorem sigmaShift_fixed {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} (hi : σ i = i) (k : Fin n) :
    sigmaShift σ i k = if k ≤ i then 0 else 2 := by
  simp only [sigmaShift, hi, and_self]; split_ifs <;> first | rfl | omega

/-- Block lower bound
$b_l(\sigma, B) = \min(\{e_i \mid i \in I_l, \sigma(i) > i\} \cup
  \{e_i + 1 \mid i \in I_l, \sigma(i) \le i\})$. -/
def blockLowerBound {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (e : Fin n → ℤ) : ℤ :=
  if hS : S.Nonempty then S.inf' hS fun i ↦ if i < σ i then e i else e i + 1 else 0

/-- Explicit formula for `blockLowerBound`. -/
theorem blockLowerBound_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (e : Fin n → ℤ) :
    blockLowerBound σ S e =
      if hS : S.Nonempty then S.inf' hS fun i ↦ if i < σ i then e i else e i + 1 else 0 := by rfl

/-- Evaluation of `blockLowerBound` on a nonempty block. -/
@[simp, grind =]
theorem blockLowerBound_of_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)}
    (hS : S.Nonempty) (e : Fin n → ℤ) :
    blockLowerBound σ S e = S.inf' hS fun i ↦ if i < σ i then e i else e i + 1 := by
  simp [blockLowerBound, hS]

/-- Pointwise upper bound on `blockLowerBound` for any element of the block. -/
theorem blockLowerBound_le_of_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (e : Fin n → ℤ) :
    blockLowerBound σ S e ≤ if i < σ i then e i else e i + 1 := by
  rw [blockLowerBound_of_nonempty σ ⟨i, hi⟩]; exact Finset.inf'_le _ hi

/-- Parity-filtered negative-exponent index set $B_i(\lambda)$. -/
def oddNegIndexSet {n : ℕ} (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) : Finset (Fin n) :=
  (Finset.univ.filter fun k : Fin n ↦ k < i ∧ e k + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e k - lam)) ∪
    (Finset.univ.filter fun k : Fin n ↦ i < k ∧ e k + lam + 2 < 0 ∧ ¬ (2 : ℤ) ∣ (e k - lam))

/-- Explicit union formula for `oddNegIndexSet`. -/
theorem oddNegIndexSet_def {n : ℕ} (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) :
    oddNegIndexSet e i lam =
      (Finset.univ.filter fun k : Fin n ↦ k < i ∧ e k + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e k - lam)) ∪
        (Finset.univ.filter fun k : Fin n ↦
          i < k ∧ e k + lam + 2 < 0 ∧ ¬ (2 : ℤ) ∣ (e k - lam)) := by
  rfl

/-- Membership characterization for `oddNegIndexSet`. -/
@[simp, grind =]
theorem mem_oddNegIndexSet_iff {n : ℕ} {e : Fin n → ℤ} {i k : Fin n} {lam : ℤ} :
    k ∈ oddNegIndexSet e i lam ↔
      (k < i ∧ e k + lam < 0 ∧ ¬ (2 : ℤ) ∣ (e k - lam)) ∨
        (i < k ∧ e k + lam + 2 < 0 ∧ ¬ (2 : ℤ) ∣ (e k - lam)) := by
  simp [oddNegIndexSet]

/-- Twice the exponent
$2\tilde{\rho}_{l,\lambda}(\sigma; B) =
  \sum_{i \in I_l}\sum_{k=1}^n \min(e_k + e_{\sigma, i, k} + \lambda, 0)$. -/
def rhoTildeTwo {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (e : Fin n → ℤ)
    (lam : ℤ) : ℤ :=
  ∑ i ∈ S, ∑ k : Fin n, min (e k + sigmaShift σ i k + lam) 0

/-- Explicit double-sum formula for `rhoTildeTwo`. -/
theorem rhoTildeTwo_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (e : Fin n → ℤ)
    (lam : ℤ) :
    rhoTildeTwo σ S e lam = ∑ i ∈ S, ∑ k : Fin n, min (e k + sigmaShift σ i k + lam) 0 := by rfl

/-- `rhoTildeTwo` on the empty block is zero. -/
@[simp, grind =]
theorem rhoTildeTwo_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n → ℤ) (lam : ℤ) :
    rhoTildeTwo σ ∅ e lam = 0 := by simp [rhoTildeTwo]

/-- Local factor $\xi_{i, \lambda}(B)_\chi$ for the ramified quadratic character $\chi$. -/
noncomputable def xiFactorChi {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (q : ℕ) (chiUnit : 𝒪[F]ˣ → ℂ) (chiNegOne : ℂ) (α : Fin n → 𝒪[F]ˣ)
    (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) : ℂ :=
  let B := oddNegIndexSet e i lam
  (∏ k ∈ B, chiUnit (α k)) *
    if 0 ≤ e i + lam then
      if Even B.card then 0 else (1 - (q : ℂ)⁻¹) * chiNegOne ^ (B.card / 2 + 1)
    else if e i + lam = -1 then
      if Even B.card then chiUnit (α i) * chiNegOne ^ (B.card / 2 + 1)
      else -((q : ℂ) ^ (-(1 : ℂ) / 2)) * chiNegOne ^ (B.card / 2 + 1)
    else 0

/-- Explicit formula for `xiFactorChi`. -/
theorem xiFactorChi_def {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (q : ℕ) (chiUnit : 𝒪[F]ˣ → ℂ) (chiNegOne : ℂ) (α : Fin n → 𝒪[F]ˣ)
    (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) :
    xiFactorChi q chiUnit chiNegOne α e i lam =
      let B := oddNegIndexSet e i lam
      (∏ k ∈ B, chiUnit (α k)) *
        if 0 ≤ e i + lam then
          if Even B.card then 0 else (1 - (q : ℂ)⁻¹) * chiNegOne ^ (B.card / 2 + 1)
        else if e i + lam = -1 then
          if Even B.card then chiUnit (α i) * chiNegOne ^ (B.card / 2 + 1)
          else -((q : ℂ) ^ (-(1 : ℂ) / 2)) * chiNegOne ^ (B.card / 2 + 1)
        else 0 := by rfl

/-- Local factor $\xi_{i, \lambda}(B)_1$ for the trivial character $\mathbf{1}$. -/
noncomputable def xiFactorTriv {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (q : ℕ) (chiUnit : 𝒪[F]ˣ → ℂ) (chiNegOne : ℂ) (α : Fin n → 𝒪[F]ˣ)
    (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) : ℂ :=
  let B := oddNegIndexSet e i lam
  (∏ k ∈ B, chiUnit (α k)) *
    if 0 ≤ e i + lam then
      if Even B.card then (1 - (q : ℂ)⁻¹) * chiNegOne ^ (B.card / 2) else 0
    else if e i + lam = -1 then
      if Even B.card then -((q : ℂ) ^ (-(1 : ℂ) / 2)) * chiNegOne ^ (B.card / 2)
      else chiUnit (α i) * chiNegOne ^ (B.card / 2 + 1)
    else 0

/-- Explicit formula for `xiFactorTriv`. -/
theorem xiFactorTriv_def {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (q : ℕ) (chiUnit : 𝒪[F]ˣ → ℂ) (chiNegOne : ℂ) (α : Fin n → 𝒪[F]ˣ)
    (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) :
    xiFactorTriv q chiUnit chiNegOne α e i lam =
      let B := oddNegIndexSet e i lam
      (∏ k ∈ B, chiUnit (α k)) *
        if 0 ≤ e i + lam then
          if Even B.card then (1 - (q : ℂ)⁻¹) * chiNegOne ^ (B.card / 2) else 0
        else if e i + lam = -1 then
          if Even B.card then -((q : ℂ) ^ (-(1 : ℂ) / 2)) * chiNegOne ^ (B.card / 2)
          else chiUnit (α i) * chiNegOne ^ (B.card / 2 + 1)
        else 0 := by rfl

/-- Finite summation index set $\{\nu\}_k^t$ of tuples
$(\nu_0, \nu_1, \dots, \nu_{k-1}) \in \mathbb{Z} \times \mathbb{Z}_{>0}^{k-1}$ satisfying
$-b_l(\sigma, B) \le \nu_0 + \dots + \nu_l \le -1$ for all $0 \le l < k$. -/
def nuIndexSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) (k : ℕ)
    (e : Fin n → ℤ) : Finset (Fin k → ℤ) :=
  let B : ℤ := (Finset.univ.sup (fun l : Fin k ↦
    (blockLowerBound σ (L.getD l.val ∅) e).natAbs) + 1 : ℕ)
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-B) B).filter fun ν ↦
    (∀ l : Fin k, 1 ≤ l.val → 0 < ν l) ∧
    ∀ l : Fin k, -blockLowerBound σ (L.getD l.val ∅) e ≤
      (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) ∧
      (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) ≤ -1

/-- Explicit construction of `nuIndexSet`. -/
theorem nuIndexSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) (k : ℕ)
    (e : Fin n → ℤ) :
    nuIndexSet σ L k e =
      let B : ℤ := (Finset.univ.sup (fun l : Fin k ↦
        (blockLowerBound σ (L.getD l.val ∅) e).natAbs) + 1 : ℕ)
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-B) B).filter fun ν ↦
        (∀ l : Fin k, 1 ≤ l.val → 0 < ν l) ∧
        ∀ l : Fin k, -blockLowerBound σ (L.getD l.val ∅) e ≤
          (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) ∧
          (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) ≤ -1 := by rfl

/-- Membership in `nuIndexSet` is equivalent to the positivity and partial-sum inequalities. -/
@[grind =]
theorem mem_nuIndexSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))} {k : ℕ}
    {e : Fin n → ℤ} {ν : Fin k → ℤ} :
    ν ∈ nuIndexSet σ L k e ↔
      (∀ l : Fin k, 1 ≤ l.val → 0 < ν l) ∧
      ∀ l : Fin k, -blockLowerBound σ (L.getD l.val ∅) e ≤
        (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) ∧
        (∑ m ∈ Finset.univ.filter (· ≤ l), ν m) ≤ -1 := by
  simp only [nuIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  rintro ⟨hpos, hsum⟩ l
  set M := Finset.univ.sup (fun j : Fin k ↦ (blockLowerBound σ (L.getD j.val ∅) e).natAbs) + 1
  have hb_bound (j : Fin k) : |blockLowerBound σ (L.getD j.val ∅) e| ≤ (M : ℤ) - 1 := by
    have hle : (blockLowerBound σ (L.getD j.val ∅) e).natAbs ≤ M - 1 := by
      have : (blockLowerBound σ (L.getD j.val ∅) e).natAbs ≤
          Finset.univ.sup (fun j : Fin k ↦ (blockLowerBound σ (L.getD j.val ∅) e).natAbs) :=
        Finset.le_sup (f := fun j : Fin k ↦ (blockLowerBound σ (L.getD j.val ∅) e).natAbs)
          (Finset.mem_univ j)
      dsimp [M]; omega
    have hle' : ((blockLowerBound σ (L.getD j.val ∅) e).natAbs : ℤ) ≤ (M : ℤ) - 1 := by omega
    rwa [Int.natCast_natAbs] at hle'
  rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
  · have hsingle : (Finset.univ.filter (· ≤ l)) = {l} := by
      ext m; simp [Fin.le_def, hl0, Fin.ext_iff]
    have h0 := hsum l; rw [hsingle, Finset.sum_singleton] at h0
    have hb0 := abs_le.mp (hb_bound l); omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlpos)
    let l' : Fin k := ⟨j, by omega⟩
    have hsplit : (Finset.univ.filter (· ≤ l)) = insert l (Finset.univ.filter (· ≤ l')) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, l', hj]; omega
    have hnotmem : l ∉ Finset.univ.filter (· ≤ l') := by simp [Fin.le_def, l', hj]
    have hsum_l := (hsum l).2; rw [hsplit, Finset.sum_insert hnotmem] at hsum_l
    have hsum_l' := (hsum l').1; have hbl' := abs_le.mp (hb_bound l')
    have hpos_l := hpos l (by omega); omega

end Papers.arxiv_2302_04429
