module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Preliminaries on Permutations, Pattern Avoidance, and Twin-Width

Formalization of the definitions, operations, permutation classes, and twin-width properties
for permutations, real sequences, and planar point sets in general position, under standard Lean
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Planar Points, Sequences, and Pattern Avoidance -/

/-- Canonical planar point carrier `ℝ²`. -/
abbrev Point2 := EuclideanSpace ℝ (Fin 2)

/-- The `x`-coordinate of a planar point. -/
def xCoord (p : Point2) : ℝ := p 0

theorem xCoord_def (p : Point2) : xCoord p = p 0 := rfl

theorem xCoord_apply (p : Point2) : xCoord p = p 0 := rfl

/-- The `y`-coordinate of a planar point. -/
def yCoord (p : Point2) : ℝ := p 1

theorem yCoord_def (p : Point2) : yCoord p = p 1 := rfl

theorem yCoord_apply (p : Point2) : yCoord p = p 1 := rfl

/-- Construct a planar point from its `x`- and `y`-coordinates. -/
def mkPoint2 (x y : ℝ) : Point2 :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem xCoord_mkPoint2 (x y : ℝ) : xCoord (mkPoint2 x y) = x := rfl

@[simp]
theorem yCoord_mkPoint2 (x y : ℝ) : yCoord (mkPoint2 x y) = y := rfl

theorem point2_ext {p q : Point2} (hx : xCoord p = xCoord q) (hy : yCoord p = yCoord q) :
    p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

@[simp]
theorem mkPoint2_xCoord_yCoord (p : Point2) : mkPoint2 (xCoord p) (yCoord p) = p :=
  point2_ext (xCoord_mkPoint2 _ _) (yCoord_mkPoint2 _ _)

@[simp]
theorem mkPoint2_inj {x₁ y₁ x₂ y₂ : ℝ} :
    mkPoint2 x₁ y₁ = mkPoint2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg xCoord h, by simpa using congrArg yCoord h⟩,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- A real sequence is in general position if its entries are pairwise distinct. -/
def InGeneralPositionSeq {n : ℕ} (X : Fin n → ℝ) : Prop :=
  Function.Injective X

/-- A finite planar point set is in general position if no two distinct points share an
`x`- or `y`-coordinate. -/
def InGeneralPosition (P : Finset Point2) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → xCoord p ≠ xCoord q ∧ yCoord p ≠ yCoord q

theorem InGeneralPosition.subset {P Q : Finset Point2} (hQ : InGeneralPosition Q)
    (hPQ : P ⊆ Q) : InGeneralPosition P :=
  fun p hp q hq hpq ↦ hQ p (hPQ hp) q (hPQ hq) hpq

theorem InGeneralPosition.xCoord_inj {P : Finset Point2} (hP : InGeneralPosition P)
    {p q : Point2} (hp : p ∈ P) (hq : q ∈ P) (hx : xCoord p = xCoord q) : p = q := by
  by_contra hpq; exact (hP p hp q hq hpq).1 hx

theorem InGeneralPosition.yCoord_inj {P : Finset Point2} (hP : InGeneralPosition P)
    {p q : Point2} (hp : p ∈ P) (hq : q ∈ P) (hy : yCoord p = yCoord q) : p = q := by
  by_contra hpq; exact (hP p hp q hq hpq).2 hy

/-- Two sequences of the same length are order-isomorphic if they induce the same strict
order on indices. -/
def SeqOrderIso {m : ℕ} (x y : Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, x i < x j ↔ y i < y j

/-- A sequence `X` contains a sequence `Y` if some increasing subsequence of `X` is
order-isomorphic to `Y`. -/
def SeqContainsSeq {n m : ℕ} (X : Fin n → ℝ) (Y : Fin m → ℝ) : Prop :=
  ∃ ι : Fin m ↪o Fin n, ∀ j ℓ : Fin m, X (ι j) < X (ι ℓ) ↔ Y j < Y ℓ

/-- A sequence `X` avoids a sequence `Y`. -/
def SeqAvoidsSeq {n m : ℕ} (X : Fin n → ℝ) (Y : Fin m → ℝ) : Prop :=
  ¬ SeqContainsSeq X Y

/-- A sequence `X` contains a permutation pattern `π` if some increasing subsequence of `X`
is order-isomorphic to `π`. -/
def SeqContainsPattern {n k : ℕ} (X : Fin n → ℝ) (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ ι : Fin k ↪o Fin n, ∀ j ℓ : Fin k, X (ι j) < X (ι ℓ) ↔ π j < π ℓ

/-- A sequence `X` avoids a permutation pattern `π`. -/
def SeqAvoidsPattern {n k : ℕ} (X : Fin n → ℝ) (π : Equiv.Perm (Fin k)) : Prop :=
  ¬ SeqContainsPattern X π

/-- A permutation `τ` contains a permutation pattern `π`. -/
def PermContainsPattern {n k : ℕ} (τ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) : Prop :=
  SeqContainsPattern (fun i : Fin n ↦ (τ i : ℝ)) π

/-- A permutation `τ` avoids a permutation pattern `π`. -/
def PermAvoidsPattern {n k : ℕ} (τ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) : Prop :=
  ¬ PermContainsPattern τ π

/-- A planar point set `P` contains a permutation pattern `π` if some `k`-tuple of points
in `P` ordered strictly left-to-right has `y`-coordinates order-isomorphic to `π`. -/
def PointSetContainsPattern {k : ℕ} (P : Finset Point2) (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Point2, (∀ i, f i ∈ P) ∧
    (∀ i j, i < j → xCoord (f i) < xCoord (f j)) ∧
    (∀ i j, yCoord (f i) < yCoord (f j) ↔ π i < π j)

/-- A planar point set `P` avoids a permutation pattern `π`. -/
def PointSetAvoidsPattern {k : ℕ} (P : Finset Point2) (π : Equiv.Perm (Fin k)) : Prop :=
  ¬ PointSetContainsPattern P π

theorem PointSetAvoidsPattern_def {k : ℕ} (P : Finset Point2) (π : Equiv.Perm (Fin k)) :
    PointSetAvoidsPattern P π ↔ ¬ PointSetContainsPattern P π := Iff.rfl

theorem PointSetAvoidsPattern_iff {k : ℕ} (P : Finset Point2) (π : Equiv.Perm (Fin k)) :
    PointSetAvoidsPattern P π ↔ ¬ PointSetContainsPattern P π := Iff.rfl

/-- Canonical planar point set `{((i : ℝ) + 1, (π i : ℝ) + 1) | i : Fin k}` representing a
permutation `π`. -/
noncomputable def permPointSet {k : ℕ} (π : Equiv.Perm (Fin k)) : Finset Point2 := by
  classical
  exact Finset.univ.image fun i : Fin k ↦ mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1)

theorem permPointSet_def {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permPointSet π =
      Finset.univ.image (fun i : Fin k ↦ mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1)) := by
  classical
  rfl

theorem permPointSet_embed_injective {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Function.Injective (fun i : Fin k ↦ mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1)) := by
  intro i j hij
  have hx := congrArg xCoord hij
  simp only [xCoord_mkPoint2, add_left_inj, Nat.cast_inj, Fin.val_inj] at hx; exact hx

@[simp]
theorem card_permPointSet {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (permPointSet π).card = k := by
  classical
  rw [permPointSet, Finset.card_image_of_injective _ (permPointSet_embed_injective π),
    Finset.card_univ, Fintype.card_fin]

theorem inGeneralPosition_permPointSet {k : ℕ} (π : Equiv.Perm (Fin k)) :
    InGeneralPosition (permPointSet π) := by
  classical
  intro p hp q hq hpq
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h ↦ hpq (by subst h; rfl)
  exact ⟨by simpa only [xCoord_mkPoint2, ne_eq, add_left_inj, Nat.cast_inj, Fin.val_inj] using hij,
    by simpa only [yCoord_mkPoint2, ne_eq, add_left_inj, Nat.cast_inj, Fin.val_inj] using
      π.injective.ne hij⟩

theorem pointSetContainsPattern_permPointSet_iff {n k : ℕ}
    (τ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) :
    PointSetContainsPattern (permPointSet τ) π ↔ PermContainsPattern τ π := by
  classical
  constructor
  · rintro ⟨f, hfP, hfx, hfy⟩
    choose idx hidx using fun i ↦ Finset.mem_image.mp (hfP i)
    have hidx_lt : ∀ i j : Fin k, i < j → idx i < idx j := by
      intro i j hij
      have h1 := hfx i j hij
      rw [← (hidx i).2, ← (hidx j).2, xCoord_mkPoint2, xCoord_mkPoint2] at h1
      simp only [add_lt_add_iff_right, Nat.cast_lt] at h1
      exact h1
    refine ⟨OrderEmbedding.ofStrictMono idx hidx_lt, fun i j ↦ ?_⟩
    have h1 := hfy i j
    rw [← (hidx i).2, ← (hidx j).2, yCoord_mkPoint2, yCoord_mkPoint2, add_lt_add_iff_right] at h1
    exact h1
  · rintro ⟨ι, hι⟩
    refine ⟨fun i ↦ mkPoint2 ((ι i : ℝ) + 1) ((τ (ι i) : ℝ) + 1), ?_, ?_, ?_⟩
    · intro i
      exact Finset.mem_image.mpr ⟨ι i, Finset.mem_univ _, rfl⟩
    · intro i j hij
      simp only [xCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt]
      exact ι.strictMono hij
    · intro i j
      simp only [yCoord_mkPoint2, add_lt_add_iff_right]
      exact hι i j

theorem PointSetContainsPattern.mono {k : ℕ} {P Q : Finset Point2} {π : Equiv.Perm (Fin k)}
    (hPQ : P ⊆ Q) (hP : PointSetContainsPattern P π) : PointSetContainsPattern Q π := by
  rcases hP with ⟨f, hfP, hfx, hfy⟩; exact ⟨f, fun i ↦ hPQ (hfP i), hfx, hfy⟩

theorem SeqContainsPattern.trans {n m k : ℕ} {X : Fin n → ℝ}
    {τ : Equiv.Perm (Fin m)} {π : Equiv.Perm (Fin k)}
    (hX : SeqContainsPattern X τ) (hτ : PermContainsPattern τ π) :
    SeqContainsPattern X π := by
  rcases hX with ⟨ι₁, hι₁⟩; rcases hτ with ⟨ι₂, hι₂⟩
  refine ⟨ι₂.trans ι₁, fun j ℓ ↦ ?_⟩
  simp only [RelEmbedding.coe_trans, Function.comp_apply]; rw [hι₁]; simpa using hι₂ j ℓ

theorem PermContainsPattern.trans {n m k : ℕ} {σ : Equiv.Perm (Fin n)}
    {τ : Equiv.Perm (Fin m)} {π : Equiv.Perm (Fin k)}
    (hσ : PermContainsPattern σ τ) (hτ : PermContainsPattern τ π) :
    PermContainsPattern σ π :=
  SeqContainsPattern.trans hσ hτ

theorem PointSetContainsPattern.trans {m k : ℕ} {P : Finset Point2}
    {τ : Equiv.Perm (Fin m)} {π : Equiv.Perm (Fin k)}
    (hP : PointSetContainsPattern P τ) (hτ : PermContainsPattern τ π) :
    PointSetContainsPattern P π := by
  rcases hP with ⟨f, hfP, hfx, hfy⟩; rcases hτ with ⟨ι, hι⟩
  exact ⟨fun i ↦ f (ι i), fun i ↦ hfP (ι i), fun i j hij ↦ hfx (ι i) (ι j) (ι.strictMono hij),
    fun i j ↦ by rw [hfy]; simpa using hι i j⟩

/-- The `k × k` permutation matrix `M_π` with `(M_π)_{r, c} = true` iff `r = π c`. -/
def permMatrix {k : ℕ} (π : Equiv.Perm (Fin k)) : Matrix (Fin k) (Fin k) Bool :=
  fun r c ↦ decide (r = π c)

theorem permMatrix_def {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permMatrix π = fun r c ↦ decide (r = π c) := rfl

/-- A `0`-`1` matrix `M` contains a `0`-`1` matrix `P` if `P` is obtained from a submatrix of `M`
by turning zero or more `1`-entries into `0`. -/
def MatrixContains {m n r s : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin r) (Fin s) Bool) : Prop :=
  ∃ (ι : Fin r ↪o Fin m) (κ : Fin s ↪o Fin n),
    ∀ i j, P i j = true → M (ι i) (κ j) = true

theorem matrixContains_permMatrix_iff {n k : ℕ}
    (τ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) :
    MatrixContains (permMatrix τ) (permMatrix π) ↔ PermContainsPattern τ π := by
  constructor
  · rintro ⟨ι, κ, h⟩
    refine ⟨κ, fun i j ↦ ?_⟩
    have hi : ι (π i) = τ (κ i) := by
      have h0 := h (π i) i (by simp [permMatrix])
      simpa [permMatrix] using h0
    have hj : ι (π j) = τ (κ j) := by
      have h0 := h (π j) j (by simp [permMatrix])
      simpa [permMatrix] using h0
    have hcast : (τ (κ i) : ℝ) < (τ (κ j) : ℝ) ↔ τ (κ i) < τ (κ j) := Nat.cast_lt
    rw [hcast, ← hi, ← hj, ι.lt_iff_lt]
  · rintro ⟨κ, hκ⟩
    have hmono : StrictMono (fun r : Fin k ↦ τ (κ (π.symm r))) := by
      intro r₁ r₂ hr
      have h1 := (hκ (π.symm r₁) (π.symm r₂)).mpr (by simpa using hr)
      simp only [Nat.cast_lt] at h1
      exact h1
    refine ⟨OrderEmbedding.ofStrictMono _ hmono, κ, fun i j hij ↦ ?_⟩
    simp only [permMatrix, decide_eq_true_eq] at hij ⊢
    subst hij
    simp [OrderEmbedding.coe_ofStrictMono]

/-! ### 2. Operations on Permutations and Special Classes -/

/-- Reversal of a permutation: reading `π` backwards. -/
def permRev {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  Fin.revPerm.trans π

/-- Complement of a permutation: replacing each `π i` with `k + 1 - π i` (in `1`-indexed
notation). -/
def permCompl {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  π.trans Fin.revPerm

/-- The identity (increasing) permutation `1 2 ... k`. -/
def idPerm (k : ℕ) : Equiv.Perm (Fin k) := 1

/-- The decreasing permutation `k (k - 1) ... 1`. -/
def revPerm (k : ℕ) : Equiv.Perm (Fin k) := Fin.revPerm

@[simp]
theorem permRev_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (i : Fin k) :
    permRev π i = π i.rev := rfl

@[simp]
theorem permCompl_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (i : Fin k) :
    permCompl π i = (π i).rev := rfl

@[simp]
theorem permRev_permRev {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permRev (permRev π) = π := by
  ext i; simp

@[simp]
theorem permCompl_permCompl {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permCompl (permCompl π) = π := by
  ext i; simp

/-- Direct sum `π ⊕ ρ` of a `k`-permutation `π` and an `ℓ`-permutation `ρ`. -/
def permDirectSum {k ℓ : ℕ} (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ)) :
    Equiv.Perm (Fin (k + ℓ)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr π ρ).trans finSumFinEquiv)

/-- Skew sum `π ⊖ ρ` of a `k`-permutation `π` and an `ℓ`-permutation `ρ`. -/
def permSkewSum {k ℓ : ℕ} (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ)) :
    Equiv.Perm (Fin (k + ℓ)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr π ρ).trans
      ((Equiv.sumComm (Fin k) (Fin ℓ)).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_comm ℓ k)))))

@[simp]
theorem permDirectSum_castAdd {k ℓ : ℕ} (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ))
    (i : Fin k) :
    permDirectSum π ρ (Fin.castAdd ℓ i) = Fin.castAdd ℓ (π i) := by
  simp [permDirectSum]

@[simp]
theorem permDirectSum_natAdd {k ℓ : ℕ} (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ))
    (j : Fin ℓ) :
    permDirectSum π ρ (Fin.natAdd k j) = Fin.natAdd k (ρ j) := by
  simp [permDirectSum]

@[simp]
theorem permSkewSum_castAdd {k ℓ : ℕ} (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ))
    (i : Fin k) :
    permSkewSum π ρ (Fin.castAdd ℓ i) = (Fin.natAdd ℓ (π i)).cast (Nat.add_comm ℓ k) := by
  simp [permSkewSum]

@[simp]
theorem permSkewSum_natAdd {k ℓ : ℕ} (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ))
    (j : Fin ℓ) :
    permSkewSum π ρ (Fin.natAdd k j) = (Fin.castAdd k (ρ j)).cast (Nat.add_comm ℓ k) := by
  simp [permSkewSum]

/-- Prefix sum of block sizes `∑ j < i, m j`. -/
def blockOffset {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.Iio i, m j

theorem blockOffset_def {k : ℕ} (m : Fin k → ℕ) (i : Fin k) :
    blockOffset m i = ∑ j ∈ Finset.Iio i, m j := rfl

theorem blockOffset_zero {k : ℕ} (m : Fin (k + 1) → ℕ) :
    blockOffset m 0 = 0 := by
  simp [blockOffset]

theorem blockOffset_add_lt_sum {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (a : Fin (m i)) :
    blockOffset m i + a.val < ∑ j : Fin k, m j := by
  have hsum : ∑ j ∈ insert i (Finset.Iio i), m j ≤ ∑ j : Fin k, m j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert (Finset.notMem_Iio_self), add_comm] at hsum
  exact lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) hsum

theorem blockOffset_le_of_lt {k : ℕ} (m : Fin k → ℕ) {i₁ i₂ : Fin k} (h : i₁ < i₂) :
    blockOffset m i₁ + m i₁ ≤ blockOffset m i₂ := by
  have hsub : insert i₁ (Finset.Iio i₁) ⊆ Finset.Iio i₂ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_Iio.mpr h
    · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp hx') h)
  have hsum : ∑ j ∈ insert i₁ (Finset.Iio i₁), m j ≤ ∑ j ∈ Finset.Iio i₂, m j :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert (Finset.notMem_Iio_self), add_comm] at hsum
  exact hsum

/-- Equivalence between dependent pairs `(i : Fin k) × Fin (m i)` (ordered lexicographically)
and `Fin (∑ i, m i)`. -/
noncomputable def sigmaFinEquiv {k : ℕ} (m : Fin k → ℕ) :
    ((i : Fin k) × Fin (m i)) ≃ Fin (∑ i : Fin k, m i) := by
  let f : ((i : Fin k) × Fin (m i)) → Fin (∑ i, m i) := fun p ↦
    ⟨blockOffset m p.1 + p.2.val, blockOffset_add_lt_sum m p.1 p.2⟩
  have hmono : ∀ p₁ p₂ : (i : Fin k) × Fin (m i),
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2.val < p₂.2.val) → (f p₁).val < (f p₂).val := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ (hi | ⟨rfl, ha⟩)
    · exact lt_of_lt_of_le (Nat.add_lt_add_left a₁.isLt _)
        (le_trans (blockOffset_le_of_lt m hi) (Nat.le_add_right _ _))
    · exact Nat.add_lt_add_left ha _
  have hinj : Function.Injective f := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · exact absurd (congrArg Fin.val h) (ne_of_lt (hmono _ _ (Or.inl hi)))
    · rcases lt_trichotomy a₁.val a₂.val with ha | ha | ha
      · exact absurd (congrArg Fin.val h) (ne_of_lt (hmono _ _ (Or.inr ⟨rfl, ha⟩)))
      · rw [Fin.val_inj.mp ha]
      · exact absurd (congrArg Fin.val h).symm (ne_of_lt (hmono _ _ (Or.inr ⟨rfl, ha⟩)))
    · exact absurd (congrArg Fin.val h).symm (ne_of_lt (hmono _ _ (Or.inl hi)))
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [Fintype.card_sigma]
  exact Equiv.ofBijective f hbij

@[simp]
theorem sigmaFinEquiv_val {k : ℕ} (m : Fin k → ℕ) (p : (i : Fin k) × Fin (m i)) :
    (sigmaFinEquiv m p).val = blockOffset m p.1 + p.2.val := rfl

theorem sigmaFinEquiv_lt_iff {k : ℕ} (m : Fin k → ℕ) (p₁ p₂ : (i : Fin k) × Fin (m i)) :
    sigmaFinEquiv m p₁ < sigmaFinEquiv m p₂ ↔
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2.val < p₂.2.val) := by
  have hmono : ∀ q₁ q₂ : (i : Fin k) × Fin (m i),
      q₁.1 < q₂.1 ∨ (q₁.1 = q₂.1 ∧ q₁.2.val < q₂.2.val) →
        (sigmaFinEquiv m q₁).val < (sigmaFinEquiv m q₂).val := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ (hi | ⟨rfl, ha⟩)
    · dsimp [sigmaFinEquiv]
      exact lt_of_lt_of_le (Nat.add_lt_add_left a₁.isLt _)
        (le_trans (blockOffset_le_of_lt m hi) (Nat.le_add_right _ _))
    · dsimp [sigmaFinEquiv]
      exact Nat.add_lt_add_left ha _
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases p₁ with ⟨i₁, a₁⟩
    rcases p₂ with ⟨i₂, a₂⟩
    dsimp only at hnot
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · exact not_lt.mpr hnot.1 hi
    · rcases lt_trichotomy a₁.val a₂.val with ha | ha | ha
      · exact not_lt.mpr (hnot.2 rfl) ha
      · obtain rfl : a₁ = a₂ := Fin.val_inj.mp ha
        exact lt_irrefl _ h
      · exact lt_asymm h (hmono _ _ (Or.inr ⟨rfl, ha⟩))
    · exact lt_asymm h (hmono _ _ (Or.inl hi))
  · exact hmono p₁ p₂

/-- Inflation of a `k`-permutation `π` by permutations `ρ i` of lengths `m i`. -/
noncomputable def permInflation {k : ℕ} (π : Equiv.Perm (Fin k))
    (m : Fin k → ℕ) (ρ : ∀ i : Fin k, Equiv.Perm (Fin (m i))) :
    Equiv.Perm (Fin (∑ i : Fin k, m i)) :=
  (sigmaFinEquiv m).symm.trans
    ((Equiv.sigmaCongrRight ρ).trans
      ((Equiv.sigmaCongrLeft π.symm).symm.trans
        ((sigmaFinEquiv (fun j : Fin k ↦ m (π.symm j))).trans
          (finCongr (Equiv.sum_comp π.symm m)))))

/-- Uniform inflation of `π` by a single `r`-permutation `ρ`. -/
noncomputable def permUniformInflation {k r : ℕ}
    (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (k * r)) :=
  (finCongr (show ∑ _ : Fin k, r = k * r by simp [Finset.sum_const])).symm.trans
    ((permInflation π (fun _ ↦ r) (fun _ ↦ ρ)).trans
      (finCongr (show ∑ _ : Fin k, r = k * r by simp [Finset.sum_const])))

theorem permInflation_apply_sigma {k : ℕ} (π : Equiv.Perm (Fin k))
    (m : Fin k → ℕ) (ρ : ∀ i : Fin k, Equiv.Perm (Fin (m i)))
    (i : Fin k) (a : Fin (m i)) :
    (permInflation π m ρ (sigmaFinEquiv m ⟨i, a⟩)).val =
      blockOffset (fun j ↦ m (π.symm j)) (π i) + (ρ i a).val := by
  dsimp only [permInflation, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  let eL : ((j : Fin k) × Fin (m (π.symm j))) ≃ ((i : Fin k) × Fin (m i)) :=
    Equiv.sigmaCongrLeft (β := fun i ↦ Fin (m i)) π.symm
  have hsymm : eL.symm ⟨i, ρ i a⟩ =
      ⟨π i, (ρ i a).cast (congrArg m (Equiv.symm_apply_apply π i)).symm⟩ := by
    apply eL.injective
    rw [Equiv.apply_symm_apply]
    ext
    · simp [eL]
    · simp only [eL, Equiv.sigmaCongrLeft]
      rw [Fin.heq_ext_iff (by simp)]
      simp
  change (sigmaFinEquiv (fun j ↦ m (π.symm j)) (eL.symm ⟨i, ρ i a⟩)).val = _
  rw [hsymm]
  simp [sigmaFinEquiv]

/-- The canonical `k × ℓ` grid permutation corresponding to points
`((i - 1) * ℓ + (ℓ - j + 1), (j - 1) * k + i)` in `1`-indexed coordinates. -/
def canonicalGridPerm (k ℓ : ℕ) : Equiv.Perm (Fin (k * ℓ)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin k)) Fin.revPerm).trans
      ((Equiv.prodComm (Fin k) (Fin ℓ)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm ℓ k)))))

theorem canonicalGridPerm_apply_prod (k ℓ : ℕ) (i : Fin k) (j : Fin ℓ) :
    (canonicalGridPerm k ℓ (finProdFinEquiv (i, j.rev))).val = j.val * k + i.val := by
  simp only [canonicalGridPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Equiv.prodComm_apply, finCongr_apply, Fin.val_cast]
  simp only [finProdFinEquiv, Prod.map_apply, id_eq, Fin.revPerm_apply, Fin.rev_rev,
    Prod.swap_prod_mk, Equiv.coe_fn_mk]
  rw [Nat.mul_comm j.val k]
  omega

/-- A `k * ℓ`-permutation `π` is a `k × ℓ` grid permutation if it admits a point set
`P ⊆ [0, 1]²` with exactly one point in each grid cell
`[(i - 1)/k, i/k] × [(j - 1)/ℓ, j/ℓ]`. -/
def IsGridPerm (k ℓ : ℕ) (π : Equiv.Perm (Fin (k * ℓ))) : Prop :=
  ∃ P : Finset Point2, InGeneralPosition P ∧
    PointSetContainsPattern P π ∧ P.card = k * ℓ ∧
    (∀ p ∈ P, 0 ≤ xCoord p ∧ xCoord p ≤ 1 ∧ 0 ≤ yCoord p ∧ yCoord p ≤ 1) ∧
    ∀ (i : Fin k) (j : Fin ℓ),
      (P.filter fun p ↦
        (i : ℝ) / k ≤ xCoord p ∧ xCoord p ≤ ((i : ℝ) + 1) / k ∧
        (j : ℝ) / ℓ ≤ yCoord p ∧ yCoord p ≤ ((j : ℝ) + 1) / ℓ).card = 1

theorem permContainsPattern_canonicalGridPerm_diag {k : ℕ} (π : Equiv.Perm (Fin k)) :
    PermContainsPattern (canonicalGridPerm k k) π := by
  have hmono : StrictMono (fun r : Fin k ↦ finProdFinEquiv (r, (π r).rev)) := by
    intro r₁ r₂ hr
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.mk_lt_mk, Fin.val_rev]
    have h1 : (π r₁).rev.val < k := (π r₁).rev.isLt
    simp only [Fin.val_rev] at h1
    nlinarith [show r₁.val + 1 ≤ r₂.val from hr]
  refine ⟨OrderEmbedding.ofStrictMono _ hmono, fun r₁ r₂ ↦ ?_⟩
  simp only [OrderEmbedding.coe_ofStrictMono, canonicalGridPerm_apply_prod, Nat.cast_lt]
  have hr₁ : r₁.val < k := r₁.isLt
  have hr₂ : r₂.val < k := r₂.isLt
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hr : r₁ = r₂ := π.injective heq.symm
      subst hr; exact lt_irrefl _ h
    · have hmul : ((π r₂).val + 1) * k ≤ (π r₁).val * k := Nat.mul_le_mul_right k hlt
      have h1 : (π r₁).val * k + r₁.val < (π r₂).val * k + r₂.val := h
      nlinarith
  · intro h
    have hlt' : (π r₁).val + 1 ≤ (π r₂).val := h
    nlinarith

/-- A real sequence is `k`-increasing if it avoids the decreasing pattern `D_{k+1}`. -/
def IsKIncreasingSeq (k : ℕ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  SeqAvoidsPattern X (revPerm (k + 1))

/-- A real sequence is `k`-decreasing if it avoids the increasing pattern `I_{k+1}`. -/
def IsKDecreasingSeq (k : ℕ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  SeqAvoidsPattern X (idPerm (k + 1))

/-- A planar point set is `k`-increasing if it avoids the decreasing pattern `D_{k+1}`. -/
def IsKIncreasingPointSet (k : ℕ) (P : Finset Point2) : Prop :=
  PointSetAvoidsPattern P (revPerm (k + 1))

/-- A planar point set is `k`-decreasing if it avoids the increasing pattern `I_{k+1}`. -/
def IsKDecreasingPointSet (k : ℕ) (P : Finset Point2) : Prop :=
  PointSetAvoidsPattern P (idPerm (k + 1))

/-- A permutation is separable if it is the trivial `1`-permutation or built recursively from
smaller separable permutations via direct sum (`⊕`) and skew sum (`⊖`). -/
inductive IsSeparablePerm : ∀ {n : ℕ}, Equiv.Perm (Fin n) → Prop
  | one (π : Equiv.Perm (Fin 1)) : IsSeparablePerm π
  | directSum {k ℓ : ℕ} {π : Equiv.Perm (Fin k)} {ρ : Equiv.Perm (Fin ℓ)} :
      IsSeparablePerm π → IsSeparablePerm ρ → IsSeparablePerm (permDirectSum π ρ)
  | skewSum {k ℓ : ℕ} {π : Equiv.Perm (Fin k)} {ρ : Equiv.Perm (Fin ℓ)} :
      IsSeparablePerm π → IsSeparablePerm ρ → IsSeparablePerm (permSkewSum π ρ)

/-- A permutation is `k`-separable if it is the trivial `1`-permutation or the inflation of a
nonempty permutation of length `t ≤ k` by `k`-separable permutations. -/
inductive IsKSeparablePerm (k : ℕ) : ∀ {n : ℕ}, Equiv.Perm (Fin n) → Prop
  | one (π : Equiv.Perm (Fin 1)) : IsKSeparablePerm k π
  | inflate {t : ℕ} (_ : 1 ≤ t) (_ : t ≤ k) (π : Equiv.Perm (Fin t)) (m : Fin t → ℕ)
      (ρ : ∀ i : Fin t, Equiv.Perm (Fin (m i))) :
      (∀ i, IsKSeparablePerm k (ρ i)) → IsKSeparablePerm k (permInflation π m ρ)

/-- A real sequence is separable if it is order-isomorphic to a separable permutation. -/
def IsSeparableSeq {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), IsSeparablePerm π ∧ SeqOrderIso X (fun i ↦ (π i : ℝ))

/-- A real sequence is `k`-separable if it is order-isomorphic to a `k`-separable permutation. -/
def IsKSeparableSeq (k : ℕ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), IsKSeparablePerm k π ∧ SeqOrderIso X (fun i ↦ (π i : ℝ))

theorem IsSeparablePerm.one_le_len {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : IsSeparablePerm π) : 1 ≤ n := by
  induction h with
  | one _ => exact le_rfl
  | directSum _ _ ih₁ ih₂ => omega
  | skewSum _ _ ih₁ ih₂ => omega

theorem IsKSeparablePerm.one_le_len {k n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : IsKSeparablePerm k π) : 1 ≤ n := by
  induction h with
  | one _ => exact le_rfl
  | @inflate t ht₀ _ _ m _ _ ih =>
    have h0 : Fin t := ⟨0, ht₀⟩
    have hle : m h0 ≤ ∑ i : Fin t, m i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h0)
    exact le_trans (ih h0) hle

/-- Contiguous block slice of a sequence `X` given block sizes `m : Fin t → ℕ` with
`∑ i, m i = n`. -/
noncomputable def seqBlock {n t : ℕ} (X : Fin n → ℝ) (m : Fin t → ℕ) (hm : ∑ i : Fin t, m i = n)
    (i : Fin t) (a : Fin (m i)) : ℝ :=
  X ((sigmaFinEquiv m ⟨i, a⟩).cast hm)

theorem seqBlock_def {n t : ℕ} (X : Fin n → ℝ) (m : Fin t → ℕ) (hm : ∑ i : Fin t, m i = n)
    (i : Fin t) (a : Fin (m i)) :
    seqBlock X m hm i a = X ((sigmaFinEquiv m ⟨i, a⟩).cast hm) := rfl

@[simp]
theorem seqBlock_apply {n t : ℕ} (X : Fin n → ℝ) (m : Fin t → ℕ) (hm : ∑ i : Fin t, m i = n)
    (i : Fin t) (a : Fin (m i)) :
    seqBlock X m hm i a = X ((sigmaFinEquiv m ⟨i, a⟩).cast hm) := rfl

theorem IsKSeparableSeq.exists_block_decomp {k n : ℕ} {X : Fin n → ℝ}
    (hX : IsKSeparableSeq k X) (hn : 2 ≤ n) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (_ : t ≤ k) (π : Equiv.Perm (Fin t)) (m : Fin t → ℕ)
      (hm : ∑ i : Fin t, m i = n),
      (∀ i : Fin t, IsKSeparableSeq k (seqBlock X m hm i)) ∧
      (∀ (i j : Fin t) (a : Fin (m i)) (b : Fin (m j)),
        π i < π j → seqBlock X m hm i a < seqBlock X m hm j b) := by
  rcases hX with ⟨σ, hσ, hord⟩
  rcases hσ with _ | ⟨_, _, π, m, ρ, hρ⟩
  · omega
  · refine ⟨_, ‹_›, ‹_›, π, m, rfl, fun i ↦ ⟨ρ i, hρ i, fun a b ↦ ?_⟩, fun i j a b hij ↦ ?_⟩
    · rw [seqBlock, seqBlock, hord]
      dsimp only
      simp only [Fin.cast_eq_self, Nat.cast_lt,
        permInflation_apply_sigma, add_lt_add_iff_left]
    · rw [seqBlock, seqBlock, hord]
      dsimp only
      simp only [Fin.cast_eq_self, Nat.cast_lt, permInflation_apply_sigma]
      have hlt : (ρ i a).val < m (π.symm (π i)) := by simp
      have hle := blockOffset_le_of_lt (fun r ↦ m (π.symm r)) hij
      omega

/-- The pattern `231` as a permutation of `Fin 3` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
noncomputable def pattern231 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![1, 2, 0] (by decide)

/-- The pattern `312` as a permutation of `Fin 3` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
noncomputable def pattern312 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![2, 0, 1] (by decide)

/-- The pattern `132` as a permutation of `Fin 3` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1`). -/
noncomputable def pattern132 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![0, 2, 1] (by decide)

/-- The pattern `213` as a permutation of `Fin 3` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2`). -/
noncomputable def pattern213 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![1, 0, 2] (by decide)

/-- The pattern `321` as a permutation of `Fin 3` (`0 ↦ 2, 1 ↦ 1, 2 ↦ 0`). -/
noncomputable def pattern321 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![2, 1, 0] (by decide)

@[simp] theorem pattern231_zero : pattern231 0 = 1 := rfl
@[simp] theorem pattern231_one : pattern231 1 = 2 := rfl
@[simp] theorem pattern231_two : pattern231 2 = 0 := rfl

theorem pattern231_apply (i : Fin 3) : pattern231 i = (![1, 2, 0] : Fin 3 → Fin 3) i := rfl

@[simp] theorem pattern312_zero : pattern312 0 = 2 := rfl
@[simp] theorem pattern312_one : pattern312 1 = 0 := rfl
@[simp] theorem pattern312_two : pattern312 2 = 1 := rfl

@[simp] theorem pattern132_zero : pattern132 0 = 0 := rfl
@[simp] theorem pattern132_one : pattern132 1 = 2 := rfl
@[simp] theorem pattern132_two : pattern132 2 = 1 := rfl

@[simp] theorem pattern213_zero : pattern213 0 = 1 := rfl
@[simp] theorem pattern213_one : pattern213 1 = 0 := rfl
@[simp] theorem pattern213_two : pattern213 2 = 2 := rfl

@[simp] theorem pattern321_zero : pattern321 0 = 2 := rfl
@[simp] theorem pattern321_one : pattern321 1 = 1 := rfl
@[simp] theorem pattern321_two : pattern321 2 = 0 := rfl

theorem isSeparablePerm_pattern231 : IsSeparablePerm pattern231 := by
  have heq : pattern231 =
      permSkewSum (permDirectSum (1 : Equiv.Perm (Fin 1)) (1 : Equiv.Perm (Fin 1)))
        (1 : Equiv.Perm (Fin 1)) := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact IsSeparablePerm.skewSum
    (IsSeparablePerm.directSum (IsSeparablePerm.one _) (IsSeparablePerm.one _))
    (IsSeparablePerm.one _)

theorem isSeparablePerm_pattern312 : IsSeparablePerm pattern312 := by
  have heq : pattern312 =
      permSkewSum (1 : Equiv.Perm (Fin 1))
        (permDirectSum (1 : Equiv.Perm (Fin 1)) (1 : Equiv.Perm (Fin 1))) := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact IsSeparablePerm.skewSum
    (IsSeparablePerm.one _)
    (IsSeparablePerm.directSum (IsSeparablePerm.one _) (IsSeparablePerm.one _))

theorem isSeparablePerm_pattern132 : IsSeparablePerm pattern132 := by
  have heq : pattern132 =
      permDirectSum (1 : Equiv.Perm (Fin 1))
        (permSkewSum (1 : Equiv.Perm (Fin 1)) (1 : Equiv.Perm (Fin 1))) := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact IsSeparablePerm.directSum
    (IsSeparablePerm.one _)
    (IsSeparablePerm.skewSum (IsSeparablePerm.one _) (IsSeparablePerm.one _))

theorem isSeparablePerm_pattern213 : IsSeparablePerm pattern213 := by
  have heq : pattern213 =
      permDirectSum (permSkewSum (1 : Equiv.Perm (Fin 1)) (1 : Equiv.Perm (Fin 1)))
        (1 : Equiv.Perm (Fin 1)) := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact IsSeparablePerm.directSum
    (IsSeparablePerm.skewSum (IsSeparablePerm.one _) (IsSeparablePerm.one _))
    (IsSeparablePerm.one _)

/-- Structural decomposition of a nonempty `231`-avoiding sequence: if `X : Fin (n + 1) → ℝ`
avoids `231` and `b = X 0`, then `X` decomposes as `[b] ++ X₁ ++ X₂` where all entries of `X₁`
are `≤ b`, all entries of `X₂` are `≥ b`, and both `X₁` and `X₂` avoid `231`. -/
theorem exists_decomp_of_avoids_231 {n : ℕ} {X : Fin (n + 1) → ℝ}
    (hX : SeqAvoidsPattern X pattern231) :
    ∃ (n₁ n₂ : ℕ) (hn : 1 + n₁ + n₂ = n + 1),
      (∀ r : Fin n₁, X ⟨1 + r.val, by omega⟩ ≤ X 0) ∧
      (∀ s : Fin n₂, X 0 ≤ X ⟨1 + n₁ + s.val, by omega⟩) ∧
      SeqAvoidsPattern (fun r : Fin n₁ ↦ X ⟨1 + r.val, by omega⟩) pattern231 ∧
      SeqAvoidsPattern (fun s : Fin n₂ ↦ X ⟨1 + n₁ + s.val, by omega⟩) pattern231 := by
  have hno231 : ∀ (i j : Fin (n + 1)), 0 < i → i < j → X 0 < X i → X 0 ≤ X j := by
    intro i j hi0 hij hxi
    by_contra hxj
    push Not at hxj
    apply hX
    let f : Fin 3 → Fin (n + 1) := ![0, i, j]
    have hf : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | exact hi0
        | exact lt_trans hi0 hij
        | exact hij
    refine ⟨OrderEmbedding.ofStrictMono f hf, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp only [OrderEmbedding.coe_ofStrictMono] <;>
      constructor <;> intro h <;> first
        | exact absurd h (lt_irrefl _)
        | exact hxi
        | exact hxj
        | exact lt_trans hxj hxi
        | exact absurd (lt_trans h hxi) (lt_irrefl _)
        | exact absurd (lt_trans h hxj) (lt_irrefl _)
        | exact absurd (lt_trans h (lt_trans hxj hxi)) (lt_irrefl _)
        | exact absurd h (by decide)
        | decide
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i.succ < X 0
  let m : ℕ := S.sup fun i : Fin n ↦ i.val + 1
  have hm : m ≤ n := Finset.sup_le fun i _ ↦ i.isLt
  refine ⟨m, n - m, by omega, ?_, ?_, ?_, ?_⟩
  · intro r
    have hr_lt : r.val < m := r.isLt
    rcases (Finset.lt_sup_iff.mp hr_lt) with ⟨v, hvS, hrv⟩
    have hvlt : X v.succ < X 0 := (Finset.mem_filter.mp hvS).2
    by_cases hrv_eq : r.val = v.val
    · have : (⟨1 + r.val, by omega⟩ : Fin (n + 1)) = v.succ := by ext; simp; omega
      rw [this]; exact le_of_lt hvlt
    · have hlt : (⟨1 + r.val, by omega⟩ : Fin (n + 1)) < v.succ := by
        simp only [Fin.lt_def, Fin.val_succ]; omega
      by_contra hgt
      push Not at hgt
      have hle := hno231 ⟨1 + r.val, by omega⟩ v.succ (by simp [Fin.lt_def]) hlt hgt
      linarith
  · intro s
    have hs_lt : s.val < n - m := s.isLt
    by_contra hlt0
    push Not at hlt0
    have hmem : (⟨m + s.val, by omega⟩ : Fin n) ∈ S := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      have : (⟨m + s.val, by omega⟩ : Fin n).succ = ⟨1 + m + s.val, by omega⟩ := by
        ext; simp; omega
      rwa [this]
    have hle_sup := Finset.le_sup (f := fun i : Fin n ↦ i.val + 1) hmem
    simp only at hle_sup
    omega
  · rintro ⟨ι, hι⟩
    apply hX
    let emb : Fin m ↪o Fin (n + 1) :=
      OrderEmbedding.ofStrictMono (fun r : Fin m ↦ ⟨1 + r.val, by omega⟩)
        (fun a b hab ↦ by simp only [Fin.lt_def] at hab ⊢; omega)
    exact ⟨ι.trans emb, fun j ℓ ↦ hι j ℓ⟩
  · rintro ⟨ι, hι⟩
    apply hX
    let emb : Fin (n - m) ↪o Fin (n + 1) :=
      OrderEmbedding.ofStrictMono (fun s : Fin (n - m) ↦ ⟨1 + m + s.val, by omega⟩)
        (fun a b hab ↦ by simp only [Fin.lt_def] at hab ⊢; omega)
    exact ⟨ι.trans emb, fun j ℓ ↦ hι j ℓ⟩

/-! ### 3. Axis-Parallel Rectangles, Merge Sequences, Red Graphs, and Twin-Width -/

/-- A closed axis-parallel rectangle `[xMin, xMax] × [yMin, yMax]` in `ℝ²`. -/
@[ext]
structure AxisRect where
  /-- Left `x`-coordinate. -/ xMin : ℝ
  /-- Right `x`-coordinate. -/ xMax : ℝ
  /-- Bottom `y`-coordinate. -/ yMin : ℝ
  /-- Top `y`-coordinate. -/ yMax : ℝ
  hx : xMin ≤ xMax
  hy : yMin ≤ yMax

namespace AxisRect

/-- Membership of a planar point in an axis-parallel rectangle. -/
def mem (R : AxisRect) (p : Point2) : Prop :=
  R.xMin ≤ xCoord p ∧ xCoord p ≤ R.xMax ∧ R.yMin ≤ yCoord p ∧ yCoord p ≤ R.yMax

instance instMembership : Membership Point2 AxisRect where
  mem R p := R.mem p

/-- Degenerate rectangle consisting of a single point `p`. -/
def singleton (p : Point2) : AxisRect where
  xMin := xCoord p
  xMax := xCoord p
  yMin := yCoord p
  yMax := yCoord p
  hx := le_rfl
  hy := le_rfl

theorem singleton_def (p : Point2) :
    singleton p = ⟨xCoord p, xCoord p, yCoord p, yCoord p, le_rfl, le_rfl⟩ := rfl

@[simp] theorem singleton_xMin (p : Point2) : (singleton p).xMin = xCoord p := rfl
@[simp] theorem singleton_xMax (p : Point2) : (singleton p).xMax = xCoord p := rfl
@[simp] theorem singleton_yMin (p : Point2) : (singleton p).yMin = yCoord p := rfl
@[simp] theorem singleton_yMax (p : Point2) : (singleton p).yMax = yCoord p := rfl

@[simp]
theorem singleton_inj {p q : Point2} : singleton p = singleton q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact point2_ext (congrArg xMin h) (congrArg yMin h)

@[simp]
theorem mem_singleton_iff {p q : Point2} : p ∈ singleton q ↔ p = q := by
  change (singleton q).mem p ↔ p = q
  simp only [mem, singleton_xMin, singleton_xMax, singleton_yMin, singleton_yMax]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ point2_ext (le_antisymm h2 h1) (le_antisymm h4 h3),
    fun h ↦ by subst h; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩⟩

/-- Smallest axis-parallel rectangle enclosing `R ∪ S` (the bounding box of `R` and `S`). -/
def merge (R S : AxisRect) : AxisRect where
  xMin := min R.xMin S.xMin
  xMax := max R.xMax S.xMax
  yMin := min R.yMin S.yMin
  yMax := max R.yMax S.yMax
  hx := le_trans (min_le_left _ _) (le_trans R.hx (le_max_left _ _))
  hy := le_trans (min_le_left _ _) (le_trans R.hy (le_max_left _ _))

theorem merge_def (R S : AxisRect) :
    R.merge S = ⟨min R.xMin S.xMin, max R.xMax S.xMax, min R.yMin S.yMin, max R.yMax S.yMax,
      le_trans (min_le_left _ _) (le_trans R.hx (le_max_left _ _)),
      le_trans (min_le_left _ _) (le_trans R.hy (le_max_left _ _))⟩ := rfl

@[simp] theorem merge_xMin (R S : AxisRect) : (R.merge S).xMin = min R.xMin S.xMin := rfl
@[simp] theorem merge_xMax (R S : AxisRect) : (R.merge S).xMax = max R.xMax S.xMax := rfl
@[simp] theorem merge_yMin (R S : AxisRect) : (R.merge S).yMin = min R.yMin S.yMin := rfl
@[simp] theorem merge_yMax (R S : AxisRect) : (R.merge S).yMax = max R.yMax S.yMax := rfl

theorem merge_comm (R S : AxisRect) : R.merge S = S.merge R := by
  ext <;> simp [min_comm, max_comm]

theorem merge_assoc (R S T : AxisRect) : (R.merge S).merge T = R.merge (S.merge T) := by
  ext <;> simp [min_assoc, max_assoc]

@[simp]
theorem merge_self (R : AxisRect) : R.merge R = R := by
  ext <;> simp

/-- Width `xMax - xMin` of an axis-parallel rectangle. -/
def width (R : AxisRect) : ℝ := R.xMax - R.xMin

theorem width_def (R : AxisRect) : R.width = R.xMax - R.xMin := rfl

/-- Height `yMax - yMin` of an axis-parallel rectangle. -/
def height (R : AxisRect) : ℝ := R.yMax - R.yMin

theorem height_def (R : AxisRect) : R.height = R.yMax - R.yMin := rfl

/-- Two rectangles are homogeneous if their projections onto both the `x`- and `y`-axis
are disjoint. -/
def IsHomogeneous (R S : AxisRect) : Prop :=
  (R.xMax < S.xMin ∨ S.xMax < R.xMin) ∧ (R.yMax < S.yMin ∨ S.yMax < R.yMin)

theorem IsHomogeneous_def (R S : AxisRect) :
    R.IsHomogeneous S ↔
      (R.xMax < S.xMin ∨ S.xMax < R.xMin) ∧ (R.yMax < S.yMin ∨ S.yMax < R.yMin) := Iff.rfl

noncomputable instance instDecidableRelIsHomogeneous : DecidableRel AxisRect.IsHomogeneous :=
  fun _ _ ↦ Classical.propDecidable _

theorem isHomogeneous_symm {R S : AxisRect} (h : R.IsHomogeneous S) : S.IsHomogeneous R :=
  ⟨h.1.symm, h.2.symm⟩

theorem not_isHomogeneous_self (R : AxisRect) : ¬ R.IsHomogeneous R := by
  rintro ⟨hx | hx, _⟩ <;> linarith [R.hx]

/-- The finite set of corner points of `R`. -/
noncomputable def corners (R : AxisRect) : Finset Point2 :=
  {mkPoint2 R.xMin R.yMin, mkPoint2 R.xMin R.yMax,
   mkPoint2 R.xMax R.yMin, mkPoint2 R.xMax R.yMax}

/-- Containment relation `R ≤ S` (`R` is a sub-rectangle of `S`). -/
def Subrect (R S : AxisRect) : Prop :=
  S.xMin ≤ R.xMin ∧ R.xMax ≤ S.xMax ∧ S.yMin ≤ R.yMin ∧ R.yMax ≤ S.yMax

instance instLE : LE AxisRect where
  le := Subrect

theorem subrect_refl (R : AxisRect) : R ≤ R :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem subrect_trans {R S T : AxisRect} (h₁ : R ≤ S) (h₂ : S ≤ T) : R ≤ T :=
  ⟨le_trans h₂.1 h₁.1, le_trans h₁.2.1 h₂.2.1, le_trans h₂.2.2.1 h₁.2.2.1,
    le_trans h₁.2.2.2 h₂.2.2.2⟩

theorem left_le_merge (R S : AxisRect) : R ≤ R.merge S :=
  ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩

theorem right_le_merge (R S : AxisRect) : S ≤ R.merge S :=
  ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩

theorem merge_le {R S B : AxisRect} (hR : R ≤ B) (hS : S ≤ B) : R.merge S ≤ B :=
  ⟨le_min hR.1 hS.1, max_le hR.2.1 hS.2.1, le_min hR.2.2.1 hS.2.2.1, max_le hR.2.2.2 hS.2.2.2⟩

theorem isHomogeneous_of_subrect {R' R S' S : AxisRect}
    (hR : R' ≤ R) (hS : S' ≤ S) (h : R.IsHomogeneous S) : R'.IsHomogeneous S' := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with hx | hx
    · exact Or.inl (by linarith [hR.2.1, hS.1])
    · exact Or.inr (by linarith [hS.2.1, hR.1])
  · rcases h.2 with hy | hy
    · exact Or.inl (by linarith [hR.2.2.2, hS.2.2.1])
    · exact Or.inr (by linarith [hS.2.2.2, hR.2.2.1])

/-- Bounding box of a nonempty finite set of planar points. -/
noncomputable def bbox (S : Finset Point2) (hS : S.Nonempty) : AxisRect where
  xMin := S.inf' hS xCoord
  xMax := S.sup' hS xCoord
  yMin := S.inf' hS yCoord
  yMax := S.sup' hS yCoord
  hx := by
    rcases hS with ⟨p, hp⟩
    exact le_trans (Finset.inf'_le xCoord hp) (Finset.le_sup' xCoord hp)
  hy := by
    rcases hS with ⟨p, hp⟩
    exact le_trans (Finset.inf'_le yCoord hp) (Finset.le_sup' yCoord hp)

@[simp] theorem bbox_xMin (S : Finset Point2) (hS : S.Nonempty) :
    (bbox S hS).xMin = S.inf' hS xCoord := rfl
@[simp] theorem bbox_xMax (S : Finset Point2) (hS : S.Nonempty) :
    (bbox S hS).xMax = S.sup' hS xCoord := rfl
@[simp] theorem bbox_yMin (S : Finset Point2) (hS : S.Nonempty) :
    (bbox S hS).yMin = S.inf' hS yCoord := rfl
@[simp] theorem bbox_yMax (S : Finset Point2) (hS : S.Nonempty) :
    (bbox S hS).yMax = S.sup' hS yCoord := rfl

@[simp]
theorem bbox_singleton (p : Point2) :
    bbox {p} (Finset.singleton_nonempty p) = singleton p := by
  ext <;> simp [bbox]

theorem bbox_union {A B : Finset Point2} (hA : A.Nonempty) (hB : B.Nonempty) :
    bbox (A ∪ B) (hA.mono Finset.subset_union_left) = (bbox A hA).merge (bbox B hB) := by
  ext <;> simp only [bbox, merge_xMin, merge_xMax, merge_yMin, merge_yMax]
  · rw [Finset.inf'_union]
  · rw [Finset.sup'_union]
  · rw [Finset.inf'_union]
  · rw [Finset.sup'_union]

theorem bbox_mono {A B : Finset Point2} (hA : A.Nonempty) (hAB : A ⊆ B) :
    bbox A hA ≤ bbox B (hA.mono hAB) :=
  ⟨Finset.inf'_mono xCoord hAB hA, Finset.sup'_mono xCoord hAB hA,
    Finset.inf'_mono yCoord hAB hA, Finset.sup'_mono yCoord hAB hA⟩

theorem singleton_le_bbox {p : Point2} {S : Finset Point2} (hp : p ∈ S) :
    singleton p ≤ bbox S ⟨p, hp⟩ :=
  ⟨Finset.inf'_le xCoord hp, Finset.le_sup' xCoord hp,
    Finset.inf'_le yCoord hp, Finset.le_sup' yCoord hp⟩

end AxisRect

noncomputable instance instDecidableEqAxisRect : DecidableEq AxisRect :=
  Classical.decEq _

/-- The red graph on a finite family `ℱ` of axis-parallel rectangles: two distinct rectangles
are adjacent iff they are not homogeneous. -/
def redGraph (ℱ : Finset AxisRect) : SimpleGraph ℱ where
  Adj R S := R ≠ S ∧ ¬ R.val.IsHomogeneous S.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hh ↦ h.2 (AxisRect.isHomogeneous_symm hh)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

noncomputable instance instDecidableRelRedGraphAdj (ℱ : Finset AxisRect) :
    DecidableRel (redGraph ℱ).Adj :=
  fun _ _ ↦ Classical.propDecidable _

theorem redGraph_degree_eq (ℱ : Finset AxisRect) (R : AxisRect) (hR : R ∈ ℱ) :
    (redGraph ℱ).degree ⟨R, hR⟩ =
      (ℱ.filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S).card := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
  refine Finset.card_bij (fun S _ ↦ S.val) ?_ ?_ ?_
  · intro S hS
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hS
    simp only [Finset.mem_filter]
    exact ⟨S.prop, fun h ↦ hS.1 (Subtype.ext h.symm), hS.2⟩
  · intro S₁ _ S₂ _ h
    exact Subtype.ext h
  · intro S hS
    simp only [Finset.mem_filter] at hS
    refine ⟨⟨S, hS.1⟩, ?_, rfl⟩
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
    exact ⟨fun h ↦ hS.2.1 (congrArg Subtype.val h.symm), hS.2.2⟩

theorem redGraph_degree_lt_card (ℱ : Finset AxisRect) (R : AxisRect) (hR : R ∈ ℱ) :
    (redGraph ℱ).degree ⟨R, hR⟩ < ℱ.card := by
  classical
  rw [redGraph_degree_eq]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem := hsub hR
  simp only [Finset.mem_filter, ne_eq, not_true_eq_false, false_and, and_false] at hmem

/-- A merge sequence of a finite planar point set `P` of size `n = P.card`: a sequence
`ℱ_0, ..., ℱ_{n-1}` of rectangle families starting with singletons of `P`, ending at a single
bounding box, where each step merges two distinct rectangles. -/
structure MergeSequence (P : Finset Point2) where
  /-- Rectangle family at step `i`. -/ families : Fin P.card → Finset AxisRect
  init : ∀ h : 0 < P.card, families ⟨0, h⟩ = P.image AxisRect.singleton
  step : ∀ (i : ℕ) (hi : i + 1 < P.card),
    ∃ R S, R ∈ families ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
      S ∈ families ⟨i, Nat.lt_of_succ_lt hi⟩ ∧ R ≠ S ∧
      families ⟨i + 1, hi⟩ =
        insert (R.merge S) ((families ⟨i, Nat.lt_of_succ_lt hi⟩ \ {R}) \ {S})
  final_card : ∀ h : 0 < P.card, (families ⟨P.card - 1, Nat.sub_lt h Nat.one_pos⟩).card = 1

theorem MergeSequence.card_families {P : Finset Point2} (ms : MergeSequence P)
    (i : Fin P.card) : (ms.families i).card = P.card - i.val := by
  have hstep_le : ∀ (j : ℕ) (hj : j < P.card), (ms.families ⟨j, hj⟩).card ≤ P.card - j := by
    intro j hj
    induction j with
    | zero =>
      rw [ms.init hj, Finset.card_image_of_injective _ (fun _ _ h ↦ AxisRect.singleton_inj.mp h),
        Nat.sub_zero]
    | succ j ihj =>
      rcases ms.step j hj with ⟨R', S', hR', hS', hRS', hnext'⟩
      have ihj' := ihj (Nat.lt_of_succ_lt hj)
      rw [hnext']
      have hrem' : ((ms.families ⟨j, Nat.lt_of_succ_lt hj⟩ \ {R'}) \ {S'}).card =
          (ms.families ⟨j, Nat.lt_of_succ_lt hj⟩).card - 2 := by
        rw [Finset.card_sdiff_of_subset (by simp [hS', hRS'.symm]),
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hR')]
        simp; omega
      have hcard_ins := Finset.card_insert_le (R'.merge S')
        ((ms.families ⟨j, Nat.lt_of_succ_lt hj⟩ \ {R'}) \ {S'})
      omega
  have hstep_ge : ∀ (j : ℕ) (hj : j < P.card), P.card - j ≤ (ms.families ⟨j, hj⟩).card := by
    intro j hj
    induction j with
    | zero =>
      rw [ms.init hj, Finset.card_image_of_injective _ (fun _ _ h ↦ AxisRect.singleton_inj.mp h),
        Nat.sub_zero]
    | succ j ihj =>
      rcases ms.step j hj with ⟨R', S', hR', hS', hRS', hnext'⟩
      have ihj' := ihj (Nat.lt_of_succ_lt hj)
      have hle_j := hstep_le j (Nat.lt_of_succ_lt hj)
      have h2 : 2 ≤ (ms.families ⟨j, Nat.lt_of_succ_lt hj⟩).card := by omega
      rw [hnext']
      have hrem' : ((ms.families ⟨j, Nat.lt_of_succ_lt hj⟩ \ {R'}) \ {S'}).card =
          (ms.families ⟨j, Nat.lt_of_succ_lt hj⟩).card - 2 := by
        rw [Finset.card_sdiff_of_subset (by simp [hS', hRS'.symm]),
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hR')]
        simp; omega
      by_cases hmem : R'.merge S' ∈ (ms.families ⟨j, Nat.lt_of_succ_lt hj⟩ \ {R'}) \ {S'}
      · exfalso
        have h1 : (insert (R'.merge S')
            ((ms.families ⟨j, Nat.lt_of_succ_lt hj⟩ \ {R'}) \ {S'})).card =
            (ms.families ⟨j, Nat.lt_of_succ_lt hj⟩).card - 2 := by
          rw [Finset.insert_eq_of_mem hmem, hrem']
        have hdrop : ∀ (t : ℕ) (ht : j + 1 + t < P.card),
            (ms.families ⟨j + 1 + t, ht⟩).card ≤ P.card - (j + 2 + t) := by
          intro t ht
          induction t with
          | zero =>
            simp only [Nat.add_zero] at ht ⊢
            rw [hnext', h1]
            omega
          | succ t iht =>
            have ht' : j + 1 + t + 1 < P.card := by omega
            rcases ms.step (j + 1 + t) ht' with ⟨R₂, S₂, hR₂, hS₂, hRS₂, hnext₂⟩
            have iht' := iht (Nat.lt_of_succ_lt ht')
            have h2_t : 2 ≤ (ms.families ⟨j + 1 + t, Nat.lt_of_succ_lt ht'⟩).card :=
              Finset.one_lt_card.mpr ⟨R₂, hR₂, S₂, hS₂, hRS₂⟩
            have heq_idx : (⟨j + 1 + (t + 1), ht⟩ : Fin P.card) =
                ⟨j + 1 + t + 1, ht'⟩ := by ext; simp; omega
            rw [heq_idx, hnext₂]
            have hrem₂ : ((ms.families ⟨j + 1 + t, Nat.lt_of_succ_lt ht'⟩ \ {R₂}) \ {S₂}).card =
                (ms.families ⟨j + 1 + t, Nat.lt_of_succ_lt ht'⟩).card - 2 := by
              rw [Finset.card_sdiff_of_subset (by simp [hS₂, hRS₂.symm]),
                Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hR₂)]
              simp; omega
            have hcard_ins₂ := Finset.card_insert_le (R₂.merge S₂)
              ((ms.families ⟨j + 1 + t, Nat.lt_of_succ_lt ht'⟩ \ {R₂}) \ {S₂})
            omega
        have hlast := hdrop (P.card - 1 - (j + 1)) (by omega)
        have hidx : (⟨j + 1 + (P.card - 1 - (j + 1)), by omega⟩ : Fin P.card) =
            ⟨P.card - 1, Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos⟩ := by
          ext; simp; omega
        rw [hidx, ms.final_card (Nat.zero_lt_of_lt hj)] at hlast
        omega
      · rw [Finset.card_insert_of_notMem hmem, hrem']
        omega
  exact le_antisymm (hstep_le i.val i.isLt) (hstep_ge i.val i.isLt)

/-- A merge sequence is `d`-wide if every rectangle in every step has degree strictly less
than `d` in the corresponding red graph. -/
def MergeSequence.IsWide {P : Finset Point2} (ms : MergeSequence P) (d : ℕ) : Prop :=
  ∀ (i : Fin P.card) (R : AxisRect) (hR : R ∈ ms.families i),
    (redGraph (ms.families i)).degree ⟨R, hR⟩ < d

/-- A stuttering `d`-wide merge sequence starting from `ℱ₀` and ending at a singleton family. -/
structure StutterMergeSeq (ℱ₀ : Finset AxisRect) (d : ℕ) where
  /-- Number of steps. -/ len : ℕ
  /-- Rectangle family at step `t`. -/ families : Fin (len + 1) → Finset AxisRect
  init : families 0 = ℱ₀
  step : ∀ (t : ℕ) (ht : t < len),
    families ⟨t + 1, Nat.succ_lt_succ ht⟩ = families ⟨t, Nat.lt_succ_of_lt ht⟩ ∨
    ∃ R S, R ∈ families ⟨t, Nat.lt_succ_of_lt ht⟩ ∧
      S ∈ families ⟨t, Nat.lt_succ_of_lt ht⟩ ∧ R ≠ S ∧
      families ⟨t + 1, Nat.succ_lt_succ ht⟩ =
        insert (R.merge S) ((families ⟨t, Nat.lt_succ_of_lt ht⟩ \ {R}) \ {S}) ∧
      (families ⟨t + 1, Nat.succ_lt_succ ht⟩).card =
        (families ⟨t, Nat.lt_succ_of_lt ht⟩).card - 1
  final_card : (families ⟨len, Nat.lt_succ_self len⟩).card = 1
  wide : ∀ (t : Fin (len + 1)) (R : AxisRect) (hR : R ∈ families t),
    (redGraph (families t)).degree ⟨R, hR⟩ < d

private theorem stutterMergeSeq_compress :
    ∀ (L : ℕ) (ℱ₀ : Finset AxisRect) (d : ℕ) (sms : StutterMergeSeq ℱ₀ d),
      sms.len = L →
      ∃ fam : Fin ℱ₀.card → Finset AxisRect,
        (∀ h : 0 < ℱ₀.card, fam ⟨0, h⟩ = ℱ₀) ∧
        (∀ (i : ℕ) (hi : i + 1 < ℱ₀.card),
          ∃ R S, R ∈ fam ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
            S ∈ fam ⟨i, Nat.lt_of_succ_lt hi⟩ ∧ R ≠ S ∧
            fam ⟨i + 1, hi⟩ = insert (R.merge S) ((fam ⟨i, Nat.lt_of_succ_lt hi⟩ \ {R}) \ {S})) ∧
        (∀ h : 0 < ℱ₀.card, (fam ⟨ℱ₀.card - 1, Nat.sub_lt h Nat.one_pos⟩).card = 1) ∧
        (∀ (i : Fin ℱ₀.card) (R : AxisRect) (hR : R ∈ fam i),
          (redGraph (fam i)).degree ⟨R, hR⟩ < d)
  | 0, ℱ₀, d, sms, hL => by
    have h1 : ℱ₀.card = 1 := by
      rw [← sms.init]
      have : (0 : Fin (sms.len + 1)) = ⟨sms.len, Nat.lt_succ_self _⟩ := by ext; simp [hL]
      rw [this, sms.final_card]
    refine ⟨fun _ ↦ ℱ₀, fun _ ↦ rfl, fun _ hi ↦ by omega, fun _ ↦ h1, fun i R hR ↦ ?_⟩
    have hR0 : R ∈ sms.families 0 := by rw [sms.init]; exact hR
    have hw := sms.wide 0 R hR0
    rw [redGraph_degree_eq] at hw ⊢
    simpa [sms.init] using hw
  | L + 1, ℱ₀, d, sms, hL => by
    have h0lt : 0 < sms.len := by omega
    have h0eq : (⟨0, Nat.lt_succ_of_lt h0lt⟩ : Fin (sms.len + 1)) = 0 := rfl
    rcases sms.step 0 h0lt with heq | ⟨R, S, hR, hS, hRS, hnext, hcard1⟩
    · let sms' : StutterMergeSeq ℱ₀ d := {
        len := L
        families := fun t ↦ sms.families ⟨t.val + 1, by omega⟩
        init := by
          have h1eq : (⟨(0 : Fin (L + 1)).val + 1, by omega⟩ : Fin (sms.len + 1)) =
              ⟨0 + 1, Nat.succ_lt_succ h0lt⟩ := rfl
          rw [h1eq, heq, h0eq, sms.init]
        step := fun t ht ↦ sms.step (t + 1) (by omega)
        final_card := by
          have : (⟨L + 1, by omega⟩ : Fin (sms.len + 1)) =
              ⟨sms.len, Nat.lt_succ_self _⟩ := by ext; simp [hL]
          rw [this, sms.final_card]
        wide := fun t R hR ↦ sms.wide ⟨t.val + 1, by omega⟩ R hR
      }
      exact stutterMergeSeq_compress L ℱ₀ d sms' rfl
    · rw [h0eq, sms.init] at hR hS hnext hcard1
      let ℱ₁ := insert (R.merge S) ((ℱ₀ \ {R}) \ {S})
      have hcard_pos : 2 ≤ ℱ₀.card := Finset.one_lt_card.mpr ⟨R, hR, S, hS, hRS⟩
      have hcard_ℱ₁ : ℱ₁.card = ℱ₀.card - 1 := by
        simpa [ℱ₁, hnext] using hcard1
      let sms' : StutterMergeSeq ℱ₁ d := {
        len := L
        families := fun t ↦ sms.families ⟨t.val + 1, by omega⟩
        init := by
          have h1eq : (⟨(0 : Fin (L + 1)).val + 1, by omega⟩ : Fin (sms.len + 1)) =
              ⟨0 + 1, Nat.succ_lt_succ h0lt⟩ := rfl
          rw [h1eq, hnext]
        step := fun t ht ↦ sms.step (t + 1) (by omega)
        final_card := by
          have : (⟨L + 1, by omega⟩ : Fin (sms.len + 1)) =
              ⟨sms.len, Nat.lt_succ_self _⟩ := by ext; simp [hL]
          rw [this, sms.final_card]
        wide := fun t R hR ↦ sms.wide ⟨t.val + 1, by omega⟩ R hR
      }
      rcases stutterMergeSeq_compress L ℱ₁ d sms' rfl with
        ⟨fam', hinit', hstep', hfinal', hwide'⟩
      refine ⟨fun idx ↦ if h0 : idx.val = 0 then ℱ₀ else fam' ⟨idx.val - 1, by omega⟩,
        fun h ↦ by simp, fun i hi ↦ ?_, fun h ↦ ?_, fun idx T hT ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hipos
        · simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            add_tsub_cancel_right]
          rw [hinit' (by omega)]
          exact ⟨R, S, hR, hS, hRS, rfl⟩
        · have hne0 : i ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          rcases hstep' (i - 1) (by omega) with ⟨R', S', hR', hS', hRS', hnext'⟩
          have heq1 : (⟨i - 1 + 1, by omega⟩ : Fin ℱ₁.card) = ⟨i + 1 - 1, by omega⟩ := by
            ext; simp; omega
          rw [heq1] at hnext'
          exact ⟨R', S', hR', hS', hRS', hnext'⟩
      · have hne0 : ℱ₀.card - 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        have heq1 : (⟨ℱ₀.card - 1 - 1, by omega⟩ : Fin ℱ₁.card) =
            ⟨ℱ₁.card - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by ext; simp; omega
        rw [heq1]
        exact hfinal' (by omega)
      · rw [redGraph_degree_eq]
        by_cases h0 : idx.val = 0
        · have hT0 : T ∈ sms.families 0 := by
            simp only [h0, ↓reduceDIte] at hT
            rw [sms.init]; exact hT
          have hw := sms.wide 0 T hT0
          rw [redGraph_degree_eq] at hw
          simpa [h0, sms.init] using hw
        · have hT' : T ∈ fam' ⟨idx.val - 1, by omega⟩ := by
            simp only [h0, ↓reduceDIte] at hT; exact hT
          have hw := hwide' ⟨idx.val - 1, by omega⟩ T hT'
          rw [redGraph_degree_eq] at hw
          simpa [h0] using hw

theorem mergeSequence_of_stutter {P : Finset Point2} {d : ℕ}
    (sms : StutterMergeSeq (P.image AxisRect.singleton) d) :
    ∃ ms : MergeSequence P, ms.IsWide d := by
  have hcard : (P.image AxisRect.singleton).card = P.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ AxisRect.singleton_inj.mp h)
  rcases stutterMergeSeq_compress sms.len (P.image AxisRect.singleton) d sms rfl with
    ⟨fam, hinit, hstep, hfinal, hwide⟩
  refine ⟨{
    families := fun i ↦ fam (i.cast hcard.symm)
    init := fun h ↦ hinit (hcard ▸ h)
    step := fun i hi ↦ hstep i (hcard ▸ hi)
    final_card := fun h ↦ by
      have heq : (⟨P.card - 1, Nat.sub_lt h Nat.one_pos⟩ : Fin P.card).cast hcard.symm =
          ⟨(P.image AxisRect.singleton).card - 1, Nat.sub_lt (hcard ▸ h) Nat.one_pos⟩ := by
        ext; simp [hcard]
      rw [heq]
      exact hfinal (hcard ▸ h)
  }, fun i R hR ↦ hwide (i.cast hcard.symm) R hR⟩

private def lexPtLt (p q : Point2) : Prop :=
  xCoord p < xCoord q ∨ (xCoord p = xCoord q ∧ yCoord p < yCoord q)

theorem exists_wide_mergeSequence {P : Finset Point2} (hP : P.Nonempty) :
    ∃ d, ∃ ms : MergeSequence P, ms.IsWide d := by
  suffices h : ∀ (n : ℕ) (Q : Finset Point2), Q.card = n → Q.Nonempty →
      ∃ ms : MergeSequence Q, ms.IsWide Q.card by
    rcases h P.card P rfl hP with ⟨ms, hms⟩
    exact ⟨P.card, ms, hms⟩
  intro n
  induction n with
  | zero => intro Q hQ hQne; exfalso; exact Finset.card_ne_zero_of_mem hQne.choose_spec hQ
  | succ n ih =>
    intro Q hQ hQne
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · refine ⟨{
        families := fun _ ↦ Q.image AxisRect.singleton
        init := fun _ ↦ rfl
        step := fun _ hi ↦ by omega
        final_card := fun _ ↦ by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ AxisRect.singleton_inj.mp h), hQ]
      }, fun i R hR ↦ ?_⟩
      have hlt := redGraph_degree_lt_card (Q.image AxisRect.singleton) R hR
      rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ AxisRect.singleton_inj.mp h)] at hlt
    · let xmin := Q.inf' hQne xCoord
      let Qxmin := Q.filter fun q ↦ xCoord q = xmin
      have hQxmin : Qxmin.Nonempty := by
        rcases Finset.exists_mem_eq_inf' hQne xCoord with ⟨q₀, hq₀, hxq₀⟩
        exact ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, hxq₀.symm⟩⟩
      let p := Classical.choose (Finset.exists_mem_eq_inf' hQxmin yCoord)
      have hp_spec := Classical.choose_spec (Finset.exists_mem_eq_inf' hQxmin yCoord)
      have hpQ : p ∈ Q := (Finset.mem_filter.mp hp_spec.1).1
      have hpx : xCoord p = xmin := (Finset.mem_filter.mp hp_spec.1).2
      have hpy : ∀ q ∈ Qxmin, yCoord p ≤ yCoord q := fun q hq ↦
        hp_spec.2 ▸ Finset.inf'_le yCoord hq
      have hp_lex : ∀ q ∈ Q, q ≠ p → lexPtLt p q := by
        intro q hq hqp
        have hle : xCoord p ≤ xCoord q := hpx ▸ Finset.inf'_le xCoord hq
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, lt_of_le_of_ne ?_ ?_⟩
          · exact hpy q (Finset.mem_filter.mpr ⟨hq, heq.symm.trans hpx⟩)
          · intro hy; exact hqp (point2_ext heq.symm hy.symm)
      let Q' := Q.erase p
      have hQ'card : Q'.card = n := by rw [Finset.card_erase_of_mem hpQ, hQ]; omega
      have hQ'ne : Q'.Nonempty := Finset.card_pos.mp (by omega)
      rcases ih Q' hQ'card hQ'ne with ⟨ms', _⟩
      have hlex_fam : ∀ (k : ℕ) (hk : k < Q'.card) (R : AxisRect),
          R ∈ ms'.families ⟨k, hk⟩ →
            xCoord p < R.xMax ∨ (xCoord p = R.xMax ∧ yCoord p < R.yMax) := by
        intro k
        induction k with
        | zero =>
          intro hk R hR
          rw [ms'.init hk] at hR
          rcases Finset.mem_image.mp hR with ⟨q, hq, rfl⟩
          exact hp_lex q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
        | succ k ihk =>
          intro hk R hR
          rcases ms'.step k hk with ⟨A, B, hA, hB, _, hnext⟩
          rw [hnext] at hR
          rcases Finset.mem_insert.mp hR with rfl | hR'
          · rcases ihk (Nat.lt_of_succ_lt hk) A hA with hAx | ⟨hAx, hAy⟩ <;>
              rcases ihk (Nat.lt_of_succ_lt hk) B hB with hBx | ⟨hBx, hBy⟩
            · exact Or.inl (lt_max_iff.mpr (Or.inl hAx))
            · exact Or.inl (lt_max_iff.mpr (Or.inl hAx))
            · exact Or.inl (lt_max_iff.mpr (Or.inr hBx))
            · exact Or.inr
                ⟨(by simp only [AxisRect.merge_xMax, ← hAx, ← hBx, max_self]),
                 lt_max_iff.mpr (Or.inl hAy)⟩
          · exact ihk (Nat.lt_of_succ_lt hk) R
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1
      have hp_not_mem : ∀ (t : Fin Q'.card),
          AxisRect.singleton p ∉ ms'.families t := by
        intro t hmem
        rcases hlex_fam t.val t.isLt (AxisRect.singleton p) hmem with h | ⟨_, h⟩ <;>
          exact lt_irrefl _ h
      have hfinal' : (ms'.families ⟨Q'.card - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).card = 1 :=
        ms'.final_card (by omega)
      rcases Finset.card_eq_one.mp hfinal' with ⟨Rlast, hRlast⟩
      let fam : Fin Q.card → Finset AxisRect := fun idx ↦
        if hi : idx.val < n then
          insert (AxisRect.singleton p) (ms'.families ⟨idx.val, by omega⟩)
        else {Rlast.merge (AxisRect.singleton p)}
      refine ⟨{
        families := fam
        init := fun _ ↦ by
          simp only [fam, hnpos, ↓reduceDIte, ms'.init (by omega)]
          ext R
          simp only [Finset.mem_insert, Finset.mem_image, Q', Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨q, ⟨_, hq⟩, rfl⟩)
            · exact ⟨p, hpQ, rfl⟩
            · exact ⟨q, hq, rfl⟩
          · rintro ⟨q, hq, rfl⟩
            by_cases hqp : q = p
            · subst hqp; exact Or.inl rfl
            · exact Or.inr ⟨q, ⟨hqp, hq⟩, rfl⟩
        step := fun i hi ↦ by
          by_cases hin : i + 1 < n
          · have hi0 : i < n := by omega
            simp only [fam, hi0, hin, ↓reduceDIte]
            rcases ms'.step i (by omega) with ⟨A, B, hA, hB, hAB, hnext⟩
            refine ⟨A, B, Finset.mem_insert_of_mem hA, Finset.mem_insert_of_mem hB, hAB, ?_⟩
            have hpA : AxisRect.singleton p ≠ A := fun h ↦ hp_not_mem ⟨i, by omega⟩ (h ▸ hA)
            have hpB : AxisRect.singleton p ≠ B := fun h ↦ hp_not_mem ⟨i, by omega⟩ (h ▸ hB)
            rw [hnext]
            ext T
            simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | ⟨⟨hT, hTA⟩, hTB⟩)
              · exact Or.inr ⟨⟨Or.inl rfl, hpA⟩, hpB⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨Or.inr hT, hTA⟩, hTB⟩
            · rintro (rfl | ⟨⟨rfl | hT, hTA⟩, hTB⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨⟨hT, hTA⟩, hTB⟩)
          · have hi_eq : i = n - 1 := by omega
            have hi0 : i < n := by omega
            have hnot : ¬ i + 1 < n := hin
            simp only [fam, hi0, hnot, ↓reduceDIte]
            have hidx_eq : (⟨i, by omega⟩ : Fin Q'.card) =
                ⟨Q'.card - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
              ext; simp [hQ'card, hi_eq]
            rw [hidx_eq, hRlast]
            have hpR : AxisRect.singleton p ≠ Rlast := fun h ↦
              hp_not_mem ⟨Q'.card - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
                (by rw [hRlast]; exact Finset.mem_singleton.mpr h)
            refine ⟨Rlast, AxisRect.singleton p, by simp, by simp, hpR.symm, ?_⟩
            ext T
            simp [hpR]
        final_card := fun _ ↦ by
          have hnot : ¬ (Q.card - 1) < n := by omega
          simp [fam, hnot]
      }, fun i R hR ↦ ?_⟩
      dsimp only at hR ⊢
      have hlt := redGraph_degree_lt_card (fam i) R hR
      by_cases hi : i.val < n
      · have hmc := ms'.card_families ⟨i.val, by omega⟩
        have hQ'eq : Q'.card - i.val = n - i.val := by rw [hQ'card]
        have hcard_i : (fam i).card = Q.card - i.val := by
          simp only [fam, hi, ↓reduceDIte]
          rw [Finset.card_insert_of_notMem (hp_not_mem ⟨i.val, by omega⟩), hmc, hQ'eq]
          omega
        omega
      · have hcard_i : (fam i).card = 1 := by
          simp only [fam, hi, ↓reduceDIte, Finset.card_singleton]
        omega

/-- The twin-width `tww(P)` of a finite planar point set `P`: the minimum integer `d` such that
`P` admits a `d`-wide merge sequence (`0` when `P = ∅`). -/
noncomputable def pointSetTwinWidth (P : Finset Point2) : ℕ :=
  if hP : P.Nonempty then
    @Nat.find (fun d ↦ ∃ ms : MergeSequence P, ms.IsWide d) (Classical.decPred _)
      (exists_wide_mergeSequence hP)
  else 0

/-- The twin-width `tww(π)` of a permutation `π`. -/
theorem pointSetTwinWidth_def (P : Finset Point2) :
    pointSetTwinWidth P =
      if hP : P.Nonempty then
        @Nat.find (fun d ↦ ∃ ms : MergeSequence P, ms.IsWide d) (Classical.decPred _)
          (exists_wide_mergeSequence hP)
      else 0 := rfl

/-- The twin-width `tww(π)` of a permutation `π`. -/
noncomputable def permTwinWidth {k : ℕ} (π : Equiv.Perm (Fin k)) : ℕ :=
  pointSetTwinWidth (permPointSet π)

theorem permTwinWidth_def {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permTwinWidth π = pointSetTwinWidth (permPointSet π) := rfl

theorem pointSetTwinWidth_spec {P : Finset Point2} (hP : P.Nonempty) :
    ∃ ms : MergeSequence P, ms.IsWide (pointSetTwinWidth P) := by
  simp only [pointSetTwinWidth, hP, ↓reduceDIte]
  exact @Nat.find_spec (fun d ↦ ∃ ms : MergeSequence P, ms.IsWide d) (Classical.decPred _)
    (exists_wide_mergeSequence hP)

theorem pointSetTwinWidth_le {P : Finset Point2} (hP : P.Nonempty) {d : ℕ}
    {ms : MergeSequence P} (hms : ms.IsWide d) :
    pointSetTwinWidth P ≤ d := by
  simp only [pointSetTwinWidth, hP, ↓reduceDIte]
  exact @Nat.find_min' (fun d ↦ ∃ ms : MergeSequence P, ms.IsWide d) (Classical.decPred _)
    (exists_wide_mergeSequence hP) d ⟨ms, hms⟩

theorem one_le_pointSetTwinWidth {P : Finset Point2} (hP : P.Nonempty) :
    1 ≤ pointSetTwinWidth P := by
  rcases pointSetTwinWidth_spec hP with ⟨ms, hms⟩
  have hpos : 0 < P.card := hP.card_pos
  have hmem : AxisRect.singleton hP.choose ∈ ms.families ⟨0, hpos⟩ := by
    rw [ms.init hpos]
    exact Finset.mem_image.mpr ⟨hP.choose, hP.choose_spec, rfl⟩
  have hlt := hms ⟨0, hpos⟩ _ hmem
  omega

theorem permTwinWidth_one : permTwinWidth (1 : Equiv.Perm (Fin 1)) = 1 := by
  have hP : (permPointSet (1 : Equiv.Perm (Fin 1))).Nonempty := by
    rw [← Finset.card_pos, card_permPointSet]; exact Nat.one_pos
  refine le_antisymm ?_ (one_le_pointSetTwinWidth hP)
  rcases exists_wide_mergeSequence hP with ⟨_, ms, _⟩
  refine pointSetTwinWidth_le hP (ms := ms) fun i R hR ↦ ?_
  have hlt := redGraph_degree_lt_card (ms.families i) R hR
  have hcard := ms.card_families i
  simp only [card_permPointSet] at hcard
  omega

/-- Bounding box of `A`, defaulting to the singleton `{0}` when `A` is empty. -/
noncomputable def bboxOpt (A : Finset Point2) : AxisRect :=
  if hA : A.Nonempty then AxisRect.bbox A hA else AxisRect.singleton 0

theorem bboxOpt_of_nonempty {A : Finset Point2} (hA : A.Nonempty) :
    bboxOpt A = AxisRect.bbox A hA := by
  simp only [bboxOpt, hA, ↓reduceDIte]

theorem bboxOpt_singleton (p : Point2) :
    bboxOpt {p} = AxisRect.singleton p := by
  rw [bboxOpt_of_nonempty (Finset.singleton_nonempty p), AxisRect.bbox_singleton]

theorem bboxOpt_union {A B : Finset Point2} (hA : A.Nonempty) (hB : B.Nonempty) :
    bboxOpt (A ∪ B) = (bboxOpt A).merge (bboxOpt B) := by
  rw [bboxOpt_of_nonempty (hA.mono Finset.subset_union_left),
    bboxOpt_of_nonempty hA, bboxOpt_of_nonempty hB, AxisRect.bbox_union]

theorem bboxOpt_injOn_of_generalPosition {P : Finset Point2} (hP : InGeneralPosition P)
    {Fam : Finset (Finset Point2)} (hne : ∀ A ∈ Fam, A.Nonempty ∧ A ⊆ P)
    (hdisj : (Fam : Set (Finset Point2)).PairwiseDisjoint id) :
    Set.InjOn bboxOpt Fam := by
  intro A hA B hB hab
  by_contra hAB
  rw [bboxOpt_of_nonempty (hne A hA).1, bboxOpt_of_nonempty (hne B hB).1] at hab
  rcases Finset.exists_mem_eq_sup' (hne A hA).1 xCoord with ⟨p, hpA, hxp⟩
  rcases Finset.exists_mem_eq_sup' (hne B hB).1 xCoord with ⟨q, hqB, hxq⟩
  have hpq : p ≠ q := fun h ↦
    Finset.disjoint_left.mp (hdisj hA hB hAB) hpA (h ▸ hqB)
  have hxeq : xCoord p = xCoord q := by
    have := congrArg AxisRect.xMax hab
    simpa [AxisRect.bbox, hxp, hxq] using this
  exact hpq (hP.xCoord_inj ((hne A hA).2 hpA) ((hne B hB).2 hqB) hxeq)

end Papers.arxiv_2310_04236
