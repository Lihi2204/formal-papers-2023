module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cayley Graphs, Storage Codes, and the Generalized BCH Family

This module formalizes the foundational definitions and basic properties from Sections 1, 2.1,
and 3 of `arXiv:2310.04820v1`: Cayley graphs on finite groups, binary linear storage codes on
simple graphs, code and matrix rates, the BCH and generalized BCH coset matrices over
$\mathbb{F}_{2^m}^2$, the rank comparison between $H_m$ and $W_m = H_m + J$, and the rank
reduction for even exponents $n = 2k$.

## Main declarations

- `cayleyLeftGraph`, `cayleyLeftGraph_iso_mulCayley`: Cayley graph with adjacency
  `g₁ * g₂⁻¹ ∈ S` and isomorphism to Mathlib's `SimpleGraph.mulCayley`.
- `storageParityCheckMatrix`, `storageCode`, `mem_storageCode_iff`: binary linear storage code on
  a simple graph via `H := A(Γ) + I` and its neighbor-recovery characterization.
- `codeRate`, `matrixRate`, `IsUnitRateFamily`, `codeRate_storageCode_eq`,
  `completeGraph_storageCode_rate`: rates of storage codes and parity-check matrices.
- `rank_allOnesMatrix`, `rank_sub_one_le_add_allOnes`, `rank_add_allOnes_le_add_one`: rank
  stability under adding the all-ones matrix $J$.
- `bchGenSet`, `bchGraph`, `bchCosetMatrix`, `bchStorageCode`, `bchShiftedMatrix`: the
  generalized BCH family $F_n$ (`n = 3` gives the original BCH family).
- `rank_bchCosetMatrix_two_mul`: rank invariance of $H_{2k,m}$ vs $H_{k,m}$ via Frobenius.
- `tendsto_codeRate_bchStorageCode_one_of_matrixRate`: reduction from unit rate of $C_{n,m}$ to
  vanishing rate of $W_{n,m}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.04820v1`):
- Section 1 (L233–237): `storageParityCheckMatrix`, `storageCode`, `mem_storageCode_iff`,
  `codeRate`, `matrixRate`, `IsUnitRateFamily`, `completeGraph_storageCode_rate`.
- Section 2.1 Definition (L257–259): `cayleyLeftGraph`, `cayleyLeftGraph_iso_mulCayley`.
- Section 2.1 (L262–300): `bchGenSet`, `bchGraph`, `bchCosetMatrix`, `bchStorageCode`,
  `bchShiftedMatrix`, `rank_sub_one_le_add_allOnes`, `rank_add_allOnes_le_add_one`,
  `tendsto_codeRate_bchStorageCode_one_of_matrixRate`.
- Section 3 Remark (L572–574): `rank_bchCosetMatrix_two_mul`.
-/

public section

namespace Papers.arxiv_2310_04820

open Filter
open scoped Pointwise

/-- Finite instance on `GaloisField 2 m` scoped to `Papers.«arxiv-2310.04820»`. -/
noncomputable scoped instance instFintypeGaloisField (m : ℕ) : Fintype (GaloisField 2 m) :=
  Fintype.ofFinite (GaloisField 2 m)

/-! ### 1. Cayley Graphs -/

/-- The Cayley graph on a group `G` with left-division adjacency `g₁ * g₂⁻¹ ∈ S`, assuming
`1 ∉ S` and `S⁻¹ = S`. -/
def cayleyLeftGraph (G : Type*) [Group G] (S : Set G) (h1 : (1 : G) ∉ S)
    (hinv : S⁻¹ = S) : SimpleGraph G where
  Adj g₁ g₂ := g₁ * g₂⁻¹ ∈ S
  symm := ⟨fun {g₁ g₂} h ↦ by
    have hmem : (g₁ * g₂⁻¹)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr h
    rw [hinv, mul_inv_rev, inv_inv] at hmem
    exact hmem⟩
  loopless := ⟨fun g h ↦ by rw [mul_inv_cancel] at h; exact h1 h⟩

/-- Definitional expansion of `cayleyLeftGraph`. -/
theorem cayleyLeftGraph_adj {G : Type*} [Group G] (S : Set G) (h1 : (1 : G) ∉ S)
    (hinv : S⁻¹ = S) (g₁ g₂ : G) :
    (cayleyLeftGraph G S h1 hinv).Adj g₁ g₂ ↔ g₁ * g₂⁻¹ ∈ S := by
  rfl

/-- `cayleyLeftGraph G S` is isomorphic to Mathlib's `SimpleGraph.mulCayley S` via inversion
`g ↦ g⁻¹`. -/
def cayleyLeftGraph_iso_mulCayley (G : Type*) [Group G] (S : Set G) (h1 : (1 : G) ∉ S)
    (hinv : S⁻¹ = S) :
    cayleyLeftGraph G S h1 hinv ≃g SimpleGraph.mulCayley S where
  toEquiv := Equiv.inv G
  map_rel_iff' {g₁ g₂} := by
    simp only [Equiv.inv_apply, SimpleGraph.mulCayley_adj, inv_inv, ne_eq, inv_inj,
      cayleyLeftGraph_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · have : (g₂ * g₁⁻¹)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr h
        rwa [hinv, mul_inv_rev, inv_inv] at this
    · intro h
      refine ⟨fun heq ↦ ?_, Or.inl h⟩
      subst heq
      rw [mul_inv_cancel] at h
      exact h1 h

/-- For a symmetric connection set `S` in an abelian additive group with `0 ∉ S`, adjacency in
`SimpleGraph.addCayley S` is `x - y ∈ S`. -/
theorem addCayley_adj_iff_sub_mem {G : Type*} [AddCommGroup G] {S : Set G}
    (h0 : (0 : G) ∉ S) (hneg : -S = S) (x y : G) :
    (SimpleGraph.addCayley S).Adj x y ↔ x - y ∈ S := by
  rw [SimpleGraph.addCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · have h1 : -(-x + y) ∈ -S := Set.neg_mem_neg.mpr h
      rw [hneg] at h1
      simpa [sub_eq_add_neg, add_comm] using h1
    · simpa [sub_eq_add_neg, add_comm] using h
  · intro h
    refine ⟨fun heq ↦ ?_, Or.inr (by simpa [sub_eq_add_neg, add_comm] using h)⟩
    subst heq
    rw [sub_self] at h
    exact h0 h

/-! ### 2. Binary Linear Storage Codes and Rates -/

/-- Parity-check matrix `H := A(Γ) + I` over `ZMod 2` associated with a simple graph `Γ`. -/
noncomputable def storageParityCheckMatrix {V : Type*} (Γ : SimpleGraph V) :
    Matrix V V (ZMod 2) := by
  classical
  exact Γ.adjMatrix (ZMod 2) + 1

/-- Definitional expansion of `storageParityCheckMatrix`. -/
theorem storageParityCheckMatrix_def {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] :
    storageParityCheckMatrix Γ = Γ.adjMatrix (ZMod 2) + 1 := by
  ext u v
  unfold storageParityCheckMatrix
  by_cases huv : Γ.Adj u v <;> by_cases heq : u = v <;>
    simp [Matrix.add_apply, SimpleGraph.adjMatrix_apply, huv, heq]

/-- Entrywise evaluation of `storageParityCheckMatrix Γ`. -/
@[simp]
theorem storageParityCheckMatrix_apply {V : Type*} (Γ : SimpleGraph V) (u v : V)
    [Decidable (Γ.Adj u v ∨ u = v)] :
    storageParityCheckMatrix Γ u v = if Γ.Adj u v ∨ u = v then 1 else 0 := by
  classical
  rw [storageParityCheckMatrix_def, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
    Matrix.one_apply]
  by_cases huv : Γ.Adj u v <;> by_cases heq : u = v
  · subst heq; exact absurd huv (Γ.loopless.irrefl _)
  · simp [huv, heq]
  · simp [heq]
  · simp [huv, heq]

/-- The binary linear storage code on a simple graph `Γ`, defined as the kernel of
`storageParityCheckMatrix Γ = A(Γ) + I` over `ZMod 2`. -/
noncomputable def storageCode {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    TauCeti.LinearCode (ZMod 2) V :=
  (storageParityCheckMatrix Γ).checkedBy

/-- Definitional expansion of `storageCode`. -/
theorem storageCode_def {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    storageCode Γ = (storageParityCheckMatrix Γ).checkedBy := by
  rfl

/-- Every codeword `c ∈ storageCode Γ` satisfies the local neighbor-recovery equation
`c v = ∑ u ∈ Γ.neighborFinset v, c u` at each vertex `v`. -/
theorem mem_storageCode_iff {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (c : V → ZMod 2) :
    c ∈ storageCode Γ ↔ ∀ v : V, c v = ∑ u ∈ Γ.neighborFinset v, c u := by
  classical
  rw [storageCode_def, Matrix.mem_checkedBy_iff, storageParityCheckMatrix_def,
    Matrix.add_mulVec, Matrix.one_mulVec]
  constructor
  · intro h v
    have hv := congr_fun h v
    rw [Pi.add_apply, Pi.zero_apply, SimpleGraph.adjMatrix_mulVec_apply] at hv
    have hsum : ∑ u ∈ Γ.neighborFinset v, c u + c v = 0 := hv
    have hv' := congr_arg (· + c v) hsum
    simpa [add_assoc, CharTwo.add_self_eq_zero] using hv'.symm
  · intro h
    ext v
    rw [Pi.add_apply, Pi.zero_apply, SimpleGraph.adjMatrix_mulVec_apply, ← h v,
      CharTwo.add_self_eq_zero]

/-- The rate `dim(C) / n` of a linear code `C` of length `n = Fintype.card ι`. -/
noncomputable def codeRate {F ι : Type*} [Field F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) : ℝ :=
  (Module.finrank F C : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `codeRate`. -/
theorem codeRate_def {F ι : Type*} [Field F] [Fintype ι] (C : TauCeti.LinearCode F ι) :
    codeRate C = (Module.finrank F C : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

/-- The rate `rank(A) / n` of an `n × n` square matrix `A`. -/
noncomputable def matrixRate {V F : Type*} [Field F] [Fintype V] (A : Matrix V V F) : ℝ :=
  (A.rank : ℝ) / (Fintype.card V : ℝ)

/-- Definitional expansion of `matrixRate`. -/
theorem matrixRate_def {V F : Type*} [Field F] [Fintype V] (A : Matrix V V F) :
    matrixRate A = (A.rank : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- A family of code rates is of unit rate if its rate tends to `1`. -/
def IsUnitRateFamily (R : ℕ → ℝ) : Prop :=
  Tendsto R atTop (nhds 1)

/-- Definitional expansion of `IsUnitRateFamily`. -/
theorem isUnitRateFamily_def (R : ℕ → ℝ) :
    IsUnitRateFamily R = Tendsto R atTop (nhds 1) := by
  rfl

/-- Rate of a binary storage code expressed as `1 - matrixRate (storageParityCheckMatrix Γ)`. -/
theorem codeRate_storageCode_eq {V : Type*} [Fintype V] [Nonempty V] (Γ : SimpleGraph V) :
    codeRate (storageCode Γ) = 1 - matrixRate (storageParityCheckMatrix Γ) := by
  rw [codeRate_def, matrixRate_def, storageCode_def, Matrix.finrank_checkedBy]
  have hle : (storageParityCheckMatrix Γ).rank ≤ Fintype.card V :=
    Matrix.rank_le_card_width _
  have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.cast_sub hle]
  field_simp

/-! ### 3. Rank Stability Under Adding the All-Ones Matrix -/

/-- The all-ones matrix `J` on `V × V` over `F`. -/
def allOnesMatrix (V F : Type*) [One F] : Matrix V V F :=
  Matrix.of fun _ _ ↦ (1 : F)

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp]
theorem allOnesMatrix_apply {V F : Type*} [One F] (x y : V) :
    allOnesMatrix V F x y = 1 := by
  rfl

/-- Over any field `F` and nonempty finite index type `V`, the all-ones matrix has rank `1`. -/
theorem rank_allOnesMatrix {V F : Type*} [Field F] [Fintype V] [Nonempty V] :
    (allOnesMatrix V F).rank = 1 := by
  classical
  have hmul : allOnesMatrix V F = Matrix.vecMulVec (fun _ ↦ (1 : F)) (fun _ ↦ (1 : F)) := by
    ext i j; simp [Matrix.vecMulVec]
  refine le_antisymm ?_ ?_
  · rw [hmul]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    obtain ⟨v⟩ := ‹Nonempty V›
    let f : Fin 1 ↪ V := ⟨fun _ ↦ v, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    refine ⟨f, f, ?_⟩
    simp

/-- The storage code on the complete graph `K_n` (`n ≥ 1`) has rate `1 - 1 / n`, so the
complete-graph storage code family is of unit rate. -/
theorem completeGraph_storageCode_rate (n : ℕ) [NeZero n] :
    codeRate (storageCode (⊤ : SimpleGraph (Fin n))) = 1 - 1 / (n : ℝ) := by
  classical
  rw [codeRate_storageCode_eq, matrixRate_def, Fintype.card_fin]
  have hmat : storageParityCheckMatrix (⊤ : SimpleGraph (Fin n)) =
      allOnesMatrix (Fin n) (ZMod 2) := by
    ext i j
    rw [storageParityCheckMatrix_apply, allOnesMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmat, rank_allOnesMatrix, Nat.cast_one]

/-- Lower rank bound under adding the all-ones matrix `J`: `rank(A) - 1 ≤ rank(A + J)`. -/
theorem rank_sub_one_le_add_allOnes {V F : Type*} [Field F] [Fintype V] [Nonempty V]
    (A : Matrix V V F) :
    A.rank - 1 ≤ (A + allOnesMatrix V F).rank := by
  have h : A = (A + allOnesMatrix V F) + (-allOnesMatrix V F) := by simp
  have h1 : A.rank ≤ (A + allOnesMatrix V F).rank + (-allOnesMatrix V F).rank := by
    conv_lhs => rw [h]
    exact Matrix.rank_add_le _ _
  rw [Matrix.rank_neg, rank_allOnesMatrix] at h1
  omega

/-- Upper rank bound under adding the all-ones matrix `J`: `rank(A + J) ≤ rank(A) + 1`. -/
theorem rank_add_allOnes_le_add_one {V F : Type*} [Field F] [Fintype V] [Nonempty V]
    (A : Matrix V V F) :
    (A + allOnesMatrix V F).rank ≤ A.rank + 1 := by
  calc
    (A + allOnesMatrix V F).rank ≤ A.rank + (allOnesMatrix V F).rank := Matrix.rank_add_le _ _
    _ = A.rank + 1 := by rw [rank_allOnesMatrix]

/-! ### 4. The Generalized BCH Family -/

/-- The curve set `S_{n,m} := {(a, a^n) | a ∈ 𝔽_{2^m}} ⊆ 𝔽_{2^m}^2`. -/
def bchGenSet (n m : ℕ) : Set (GaloisField 2 m × GaloisField 2 m) :=
  {p | p.2 = p.1 ^ n}

/-- Membership characterization for `bchGenSet`. -/
@[simp]
theorem mem_bchGenSet_iff {n m : ℕ} {p : GaloisField 2 m × GaloisField 2 m} :
    p ∈ bchGenSet n m ↔ p.2 = p.1 ^ n := by
  rfl

/-- Symmetry of `bchGenSet n m` in characteristic `2`. -/
theorem neg_bchGenSet (n m : ℕ) : -(bchGenSet n m) = bchGenSet n m := by
  ext p
  simp [CharTwo.neg_eq]

/-- The generalized BCH Cayley graph `Γ_{n,m} := Cay(𝔽_{2^m}^2, S_{n,m} \ {0})`. -/
noncomputable def bchGraph (n m : ℕ) : SimpleGraph (GaloisField 2 m × GaloisField 2 m) :=
  SimpleGraph.addCayley (bchGenSet n m \ {(0, 0)})

/-- Adjacency characterization in `bchGraph n m`. -/
theorem bchGraph_adj_iff (n m : ℕ) (x y : GaloisField 2 m × GaloisField 2 m) :
    (bchGraph n m).Adj x y ↔ x ≠ y ∧ x - y ∈ bchGenSet n m := by
  have h0 : ((0 : GaloisField 2 m), (0 : GaloisField 2 m)) = 0 := rfl
  rw [bchGraph, h0, SimpleGraph.addCayley_erase_zero, SimpleGraph.addCayley_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, ?_⟩
      have h' : -(-x + y) ∈ -(bchGenSet n m) := Set.neg_mem_neg.mpr h
      rw [neg_bchGenSet] at h'
      simpa [sub_eq_add_neg, add_comm] using h'
    · exact ⟨hne, by simpa [sub_eq_add_neg, add_comm] using h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inr (by simpa [sub_eq_add_neg, add_comm] using h)⟩

/-- The coset parity-check matrix `H_{n,m} := A(Γ_{n,m}) + I` over `ZMod 2`. -/
noncomputable def bchCosetMatrix (n m : ℕ) :
    Matrix (GaloisField 2 m × GaloisField 2 m) (GaloisField 2 m × GaloisField 2 m) (ZMod 2) :=
  storageParityCheckMatrix (bchGraph n m)

/-- Entrywise formula for `bchCosetMatrix n m` when `n ≥ 1`. -/
@[simp]
theorem bchCosetMatrix_apply {n m : ℕ} (hn : 1 ≤ n)
    (x y : GaloisField 2 m × GaloisField 2 m) [Decidable (x - y ∈ bchGenSet n m)] :
    bchCosetMatrix n m x y = if x - y ∈ bchGenSet n m then 1 else 0 := by
  classical
  unfold bchCosetMatrix
  rw [storageParityCheckMatrix_apply, bchGraph_adj_iff]
  by_cases hxy : x = y
  · subst hxy
    simp [bchGenSet, zero_pow (Nat.ne_of_gt hn)]
  · simp [hxy]

/-- The generalized BCH binary linear storage code `C_{n,m}` on `Γ_{n,m}`. -/
noncomputable def bchStorageCode (n m : ℕ) :
    TauCeti.LinearCode (ZMod 2) (GaloisField 2 m × GaloisField 2 m) :=
  storageCode (bchGraph n m)

/-- `bchStorageCode n m` is the code checked by `bchCosetMatrix n m`. -/
theorem bchStorageCode_eq_checkedBy (n m : ℕ) :
    bchStorageCode n m = (bchCosetMatrix n m).checkedBy := by
  simp [bchStorageCode, bchCosetMatrix, storageCode_def]

/-- The shifted matrix `W_{n,m} := H_{n,m} + J` over `ZMod 2`. -/
noncomputable def bchShiftedMatrix (n m : ℕ) :
    Matrix (GaloisField 2 m × GaloisField 2 m) (GaloisField 2 m × GaloisField 2 m) (ZMod 2) :=
  bchCosetMatrix n m + allOnesMatrix _ (ZMod 2)

/-- Entrywise formula for `bchShiftedMatrix n m` when `n ≥ 1`. -/
@[simp]
theorem bchShiftedMatrix_apply {n m : ℕ} (hn : 1 ≤ n)
    (x y : GaloisField 2 m × GaloisField 2 m) [Decidable (x - y ∈ bchGenSet n m)] :
    bchShiftedMatrix n m x y = if x - y ∈ bchGenSet n m then 0 else 1 := by
  rw [bchShiftedMatrix, Matrix.add_apply, bchCosetMatrix_apply hn, allOnesMatrix_apply]
  split_ifs
  · decide
  · ring

/-- Doubling the exponent `n` preserves the `ZMod 2`-rank of the coset matrix `H_{n,m}`,
explaining why `n` may be restricted to odd integers. -/
theorem rank_bchCosetMatrix_two_mul {k m : ℕ} (hk : 1 ≤ k) :
    (bchCosetMatrix (2 * k) m).rank = (bchCosetMatrix k m).rank := by
  classical
  let φ : Gal(GaloisField 2 m / ZMod 2) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 m)
  let e : (GaloisField 2 m × GaloisField 2 m) ≃ (GaloisField 2 m × GaloisField 2 m) :=
    Equiv.prodCongr (Equiv.refl _) φ.toEquiv
  have hφ : ⇑φ = (· ^ 2) := by
    simpa [ZMod.card] using
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 m)
  have hsub : (bchCosetMatrix (2 * k) m).submatrix e e = bchCosetMatrix k m := by
    ext x y
    rw [Matrix.submatrix_apply, bchCosetMatrix_apply (by omega), bchCosetMatrix_apply hk]
    simp only [e, Equiv.prodCongr_apply, AlgEquiv.toEquiv_eq_coe, mem_bchGenSet_iff,
      Prod.fst_sub, Prod.snd_sub]
    have hpow : (x.1 - y.1) ^ (2 * k) = ((x.1 - y.1) ^ k) ^ 2 := by
      rw [mul_comm, pow_mul]
    have hsub2 : φ x.2 - φ y.2 = (x.2 - y.2) ^ 2 := by
      rw [← map_sub]
      exact congrFun hφ (x.2 - y.2)
    have hiff : φ x.2 - φ y.2 = (x.1 - y.1) ^ (2 * k) ↔ x.2 - y.2 = (x.1 - y.1) ^ k := by
      rw [hsub2, hpow]
      have hinj : Function.Injective (fun z : GaloisField 2 m ↦ z ^ 2) := by
        rw [← hφ]
        exact φ.injective
      exact hinj.eq_iff
    by_cases h : x.2 - y.2 = (x.1 - y.1) ^ k
    · have h' := hiff.mpr h
      simp [h, h']
    · have h' : ¬ (φ x.2 - φ y.2 = (x.1 - y.1) ^ (2 * k)) := fun hp ↦ h (hiff.mp hp)
      simp [h, h']
  rw [← hsub, Matrix.rank_submatrix]

/-- If `matrixRate (bchShiftedMatrix n ·)` tends to `0` as `m → ∞`, then the generalized BCH
storage code family `{bchStorageCode n m}` is of unit rate. -/
theorem tendsto_codeRate_bchStorageCode_one_of_matrixRate {n : ℕ}
    (hW : Tendsto (fun m ↦ matrixRate (bchShiftedMatrix n m)) atTop (nhds 0)) :
    IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode n m)) := by
  rw [isUnitRateFamily_def]
  have hcard : ∀ m : ℕ, 1 ≤ m →
      (Fintype.card (GaloisField 2 m × GaloisField 2 m) : ℝ) = (4 : ℝ) ^ m := by
    intro m hm
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]
    push_cast
    rw [← mul_pow]
    norm_num
  have h1 : Tendsto (fun m ↦ (1 : ℝ) / (Fintype.card (GaloisField 2 m × GaloisField 2 m) : ℝ))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (4 : ℝ) ^ m) atTop (nhds 0) := by
      simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : ((1 : ℝ) / 4) < 1)
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [hcard m hm]
  have hH_le : ∀ᶠ m in atTop,
      matrixRate (bchCosetMatrix n m) ≤
        matrixRate (bchShiftedMatrix n m) +
          1 / (Fintype.card (GaloisField 2 m × GaloisField 2 m) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m _hm
    rw [matrixRate_def, matrixRate_def, bchShiftedMatrix]
    have hr := rank_sub_one_le_add_allOnes (bchCosetMatrix n m)
    have hr_le : (bchCosetMatrix n m).rank ≤
        (bchCosetMatrix n m + allOnesMatrix _ (ZMod 2)).rank + 1 := by
      omega
    have hpos : (0 : ℝ) < Fintype.card (GaloisField 2 m × GaloisField 2 m) := by positivity
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr_le) hpos.le
  have hH0 : Tendsto (fun m ↦ matrixRate (bchCosetMatrix n m)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hW.add h1)
      (Eventually.of_forall fun m ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hH_le
  have hC : ∀ m : ℕ, codeRate (bchStorageCode n m) = 1 - matrixRate (bchCosetMatrix n m) := by
    intro m
    simpa [bchStorageCode, bchCosetMatrix] using codeRate_storageCode_eq (bchGraph n m)
  simp_rw [hC]
  simpa using tendsto_const_nhds.sub hH0

end Papers.arxiv_2310_04820
