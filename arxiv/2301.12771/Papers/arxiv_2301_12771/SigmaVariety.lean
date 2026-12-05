module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.RingTheory.MvPolynomial.TranslationInvariantSymmetric
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.NoetherianSpace
public import Papers.arxiv_2301_12771.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Quotient Variety $\Sigma_n$

This module formalizes Section 2.1 ("The variety $\Sigma_n$") of Riccardo Camerlo and Carla
Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`, lines 333–476).

## Main declarations

- **Standard open set $D(f_n)$ and quotient projections**: `eval_diffProdPoly_ne_zero_iff`,
  `DistinctTupleSet`, `DistinctTuple`, `distinctTupleTopology`, `thetaMap`, `thetaPrimeMap`,
  `thetaCompMap`, `finSubsetTopology`, `sigmaFinTopology`,
  `sigmaFinTopology_eq_coinduced_thetaCompMap`.
- **Coordinate rings $\Gamma(D(f_n))$, $\Gamma(\mathcal{P}_n)$, and $\Gamma(\Sigma_n)$**:
  `GammaDfn`, `mkGammaDfn`, `evalGammaDfn`, `evalGammaDfn_injective`, `GammaFinSubset`,
  `mem_gammaFinSubset_iff_exists_isSymmetric`, `evalGammaFinSubset`, `GammaSigmaFin`,
  `evalGammaSigmaFin`, `evalGammaSigmaFin_injective`.
- **Regular functions and Zariski quotient topology on $\Sigma_n$**:
  `mkGammaDfn_mem_gammaSigmaFin_iff_of_isSymmetric`, `mkGammaDfn_mem_gammaSigmaFin_iff`,
  `mem_gammaSigmaFin_iff_exists`, `exists_symm_homog_transInv_zeroLocus_of_isClosed`,
  `exists_symm_homog_transInv_zeroLocus_distinctTuple`, `isClosed_sigmaFin_zeroSet`,
  `exists_zeroSet_eq_of_isClosed_sigmaFin`.
- **Irreducibility, Noetherianity, and separation of $\Sigma_n$**:
  `instIrreducibleSpaceDistinctTuple`, `instIrreducibleSpaceFinSubsetSet`,
  `instIrreducibleSpaceSigmaFin`, `instIsDomainGammaFinSubset`, `instIsDomainGammaSigmaFin`,
  `instNoetherianSpaceDistinctTuple`, `instNoetherianSpaceFinSubsetSet`,
  `instNoetherianSpaceSigmaFin`, `instT1SpaceSigmaFin`.

## Source correspondence

- `\label{170920221559}`, `\label{justf}` (lines 338–366): `eval_diffProdPoly_ne_zero_iff`,
  `DistinctTupleSet`, `DistinctTuple`, `distinctTupleTopology`, `thetaMap`, `thetaMap_surjective`,
  `thetaMap_eq_iff`, `thetaPrimeMap`, `thetaPrimeMap_surjective`, `thetaPrimeMap_eq_iff`,
  `thetaCompMap`, `thetaCompMap_surjective`, `finSubsetTopology`, `sigmaFinTopology`,
  `sigmaFinTopology_eq_coinduced_thetaCompMap`, `GammaDfn`, `mkGammaDfn`, `evalGammaDfn`,
  `evalGammaDfn_injective`, `GammaFinSubset`, `mem_gammaFinSubset_iff_exists_isSymmetric`,
  `evalGammaFinSubset`, `GammaSigmaFin`, `evalGammaSigmaFin`, `evalGammaSigmaFin_injective`.
- `\label{lemnnrgamma}` (lines 367–400): `mkGammaDfn_mem_gammaSigmaFin_iff_of_isSymmetric`,
  `mkGammaDfn_mem_gammaSigmaFin_iff`, `mem_gammaSigmaFin_iff_exists`.
- Proposition and Claim (lines 403–456): `zeroLocus_eq_zeroLocus_span_isSymmetric`,
  `exists_symm_homog_transInv_zeroLocus_of_isClosed`,
  `exists_symm_homog_transInv_zeroLocus_distinctTuple`, `isClosed_sigmaFin_zeroSet`,
  `exists_zeroSet_eq_of_isClosed_sigmaFin`.
- Corollary (lines 460–467): `instIrreducibleSpaceSigmaFin`, `instIsDomainGammaSigmaFin`,
  `instNoetherianSpaceSigmaFin`, `instT1SpaceSigmaFin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Set TopologicalSpace

/-! ### 1. The standard open set $D(f_n)$ and its Zariski subspace topology -/

section DistinctTuples

/-- Evaluating `MvPolynomial.diffProdPoly n k` at `a : Fin n → k` is nonzero iff `a` is
injective. -/
theorem eval_diffProdPoly_ne_zero_iff {k : Type*} [Field k] {n : ℕ} {a : Fin n → k} :
    MvPolynomial.eval a (MvPolynomial.diffProdPoly n k) ≠ 0 ↔ Function.Injective a := by
  rw [MvPolynomial.diffProdPoly_def, map_prod, Finset.prod_ne_zero_iff]
  refine ⟨fun h i j hij ↦ ?_, fun ha p hp ↦ ?_⟩
  · by_cases hne : i = j
    · exact hne
    · exact (h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) (by simp [hij])).elim
  · rw [Finset.mem_filter] at hp
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, sub_ne_zero]
    exact fun heq ↦ hp.2 (ha heq)

/-- The standard open subset $D(f_n) = \{a \in k^n \mid f_n(a) \neq 0\}$ of `Fin n → k`. -/
def DistinctTupleSet (k : Type*) [Field k] (n : ℕ) : Set (Fin n → k) :=
  {a : Fin n → k | MvPolynomial.eval a (MvPolynomial.diffProdPoly n k) ≠ 0}

namespace DistinctTupleSet

/-- Definitional characterization of `DistinctTupleSet`. -/
theorem setOf_def (k : Type*) [Field k] (n : ℕ) :
    DistinctTupleSet k n =
      {a : Fin n → k | MvPolynomial.eval a (MvPolynomial.diffProdPoly n k) ≠ 0} := rfl

@[simp, grind =]
theorem mem_iff {k : Type*} [Field k] {n : ℕ} {a : Fin n → k} :
    a ∈ DistinctTupleSet k n ↔ MvPolynomial.eval a (MvPolynomial.diffProdPoly n k) ≠ 0 := Iff.rfl

/-- Membership in `DistinctTupleSet k n` is equivalent to `Function.Injective a`. -/
theorem mem_iff_injective {k : Type*} [Field k] {n : ℕ} {a : Fin n → k} :
    a ∈ DistinctTupleSet k n ↔ Function.Injective a := eval_diffProdPoly_ne_zero_iff

end DistinctTupleSet

/-- Over any field `k`, `MvPolynomial.diffProdPoly n k` is nonzero. -/
theorem diffProdPoly_ne_zero (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial.diffProdPoly n k ≠ 0 := by
  rw [MvPolynomial.diffProdPoly_def, Finset.prod_ne_zero_iff]
  exact fun p hp hsub ↦ (Finset.mem_filter.mp hp).2 (MvPolynomial.X_injective (sub_eq_zero.mp hsub))

/-- Over an infinite field `k`, `DistinctTupleSet k n` is nonempty for every `n : ℕ`. -/
theorem distinctTupleSet_nonempty (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    (DistinctTupleSet k n).Nonempty :=
  ⟨fun i : Fin n ↦ Infinite.natEmbedding k i, DistinctTupleSet.mem_iff_injective.mpr fun _ _ h ↦
    Fin.ext ((Infinite.natEmbedding k).injective h)⟩

/-- `DistinctTupleSet k n` is open in the classical affine Zariski topology on `Fin n → k`. -/
theorem isOpen_affineZariski_distinctTupleSet (k : Type*) [Field k] (n : ℕ) :
    @IsOpen (Fin n → k) (affineZariskiTopology k (Fin n)) (DistinctTupleSet k n) := by
  rw [isOpen_affineZariski_iff]
  refine ⟨Ideal.span {MvPolynomial.diffProdPoly n k}, ?_⟩
  ext a; simp [MvPolynomial.zeroLocus_span, DistinctTupleSet.mem_iff, MvPolynomial.aeval_def,
    MvPolynomial.eval_eq]

/-- Over an infinite field `k`, any polynomial vanishing on `DistinctTupleSet k n` is zero. -/
theorem eq_zero_of_eval_eq_zero_on_distinctTupleSet {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {p : MvPolynomial (Fin n) k} (hp : ∀ a ∈ DistinctTupleSet k n, MvPolynomial.eval a p = 0) :
    p = 0 := by
  have hmul : p * MvPolynomial.diffProdPoly n k = 0 := MvPolynomial.funext fun a ↦ by
    rw [map_mul, map_zero]
    by_cases ha : MvPolynomial.eval a (MvPolynomial.diffProdPoly n k) = 0
    · rw [ha, mul_zero]
    · rw [hp a ha, zero_mul]
  exact (mul_eq_zero.mp hmul).resolve_right (diffProdPoly_ne_zero k n)

/-- Over an infinite field `k`, the vanishing ideal of `DistinctTupleSet k n` is `⊥`. -/
@[simp]
theorem vanishingIdeal_distinctTupleSet (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    MvPolynomial.vanishingIdeal k (DistinctTupleSet k n) = ⊥ :=
  eq_bot_iff.mpr fun _ hp ↦ Ideal.mem_bot.mpr <|
    eq_zero_of_eval_eq_zero_on_distinctTupleSet fun a ha ↦ by
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq] using hp a ha

/-- Over an infinite field `k`, `DistinctTupleSet k n` is Zariski dense in `Fin n → k`. -/
theorem dense_affineZariski_distinctTupleSet (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    @Dense (Fin n → k) (affineZariskiTopology k (Fin n)) (DistinctTupleSet k n) :=
  dense_affineZariski_of_vanishingIdeal_eq_bot (vanishingIdeal_distinctTupleSet k n)

/-- The type $D(f_n)$ of `n`-tuples in `k` with pairwise distinct coordinates. -/
def DistinctTuple (k : Type*) [Field k] (n : ℕ) : Type _ :=
  {a : Fin n → k // a ∈ DistinctTupleSet k n}

theorem distinctTuple_def (k : Type*) [Field k] (n : ℕ) :
    DistinctTuple k n = {a : Fin n → k // a ∈ DistinctTupleSet k n} := rfl

/-- The Zariski subspace topology on `DistinctTuple k n` induced from
`AlgebraicGeometry.affineZariskiTopology k (Fin n)`. -/
@[instance_reducible]
def distinctTupleTopology (k : Type*) [Field k] (n : ℕ) :
    TopologicalSpace (DistinctTuple k n) :=
  @instTopologicalSpaceSubtype (Fin n → k) (· ∈ DistinctTupleSet k n)
    (affineZariskiTopology k (Fin n))

theorem distinctTupleTopology_def (k : Type*) [Field k] (n : ℕ) :
    distinctTupleTopology k n =
      TopologicalSpace.induced Subtype.val (affineZariskiTopology k (Fin n)) := rfl

/-- Subspace Zariski topology instance on `DistinctTuple k n`. -/
instance instTopologicalSpaceDistinctTuple (k : Type*) [Field k] (n : ℕ) :
    TopologicalSpace (DistinctTuple k n) := distinctTupleTopology k n

namespace DistinctTuple

variable {k : Type*} [Field k] {n : ℕ}

/-- Constructor for `DistinctTuple k n`. -/
def mk (a : Fin n → k) (ha : a ∈ DistinctTupleSet k n) : DistinctTuple k n := ⟨a, ha⟩

theorem mk_def (a : Fin n → k) (ha : a ∈ DistinctTupleSet k n) : mk a ha = ⟨a, ha⟩ := rfl
@[simp, grind =] theorem val_mk (a : Fin n → k) (ha : a ∈ DistinctTupleSet k n) :
    (mk a ha).1 = a := rfl
@[ext] theorem ext {a b : DistinctTuple k n} (h : a.1 = b.1) : a = b := Subtype.ext h

/-- The underlying coordinate function of `a : DistinctTuple k n` is injective. -/
theorem injective (a : DistinctTuple k n) : Function.Injective a.1 :=
  DistinctTupleSet.mem_iff_injective.mp a.2

/-- Non-vanishing of `diffProdPoly` at `a : DistinctTuple k n`. -/
theorem eval_diffProdPoly_ne_zero (a : DistinctTuple k n) :
    MvPolynomial.eval a.1 (MvPolynomial.diffProdPoly n k) ≠ 0 := a.2

instance [Infinite k] : Nonempty (DistinctTuple k n) :=
  (distinctTupleSet_nonempty k n).to_subtype

/-- Coordinate-permutation action of `Equiv.Perm (Fin n)` on `DistinctTuple k n`. -/
instance instMulActionPerm : MulAction (Equiv.Perm (Fin n)) (DistinctTuple k n) where
  smul σ a := ⟨a.1 ∘ σ.symm,
    DistinctTupleSet.mem_iff_injective.mpr (a.injective.comp σ.symm.injective)⟩
  one_smul _ := ext rfl
  mul_smul _ _ _ := ext rfl

@[simp, grind =] theorem coe_smul_perm (σ : Equiv.Perm (Fin n)) (a : DistinctTuple k n) :
    (σ • a : DistinctTuple k n).1 = a.1 ∘ σ.symm := rfl
@[simp, grind =] theorem smul_perm_apply (σ : Equiv.Perm (Fin n)) (a : DistinctTuple k n)
    (i : Fin n) : (σ • a).1 i = a.1 (σ.symm i) := rfl

/-- Componentwise action of `LinearPoly k` on `DistinctTuple k n`. -/
instance instMulActionLinearPoly : MulAction (LinearPoly k) (DistinctTuple k n) where
  smul L a := ⟨fun i ↦ L.eval (a.1 i),
    DistinctTupleSet.mem_iff_injective.mpr (L.eval_injective.comp a.injective)⟩
  one_smul a := ext (funext fun i ↦ LinearPoly.eval_one (a.1 i))
  mul_smul L₁ L₂ a := ext (funext fun i ↦ LinearPoly.eval_mul L₁ L₂ (a.1 i))

@[simp, grind =] theorem coe_smul_linearPoly (L : LinearPoly k) (a : DistinctTuple k n) :
    (L • a : DistinctTuple k n).1 = fun i ↦ L.eval (a.1 i) := rfl
@[simp, grind =] theorem smul_linearPoly_apply (L : LinearPoly k) (a : DistinctTuple k n)
    (i : Fin n) : (L • a).1 i = L.eval (a.1 i) := rfl

end DistinctTuple

end DistinctTuples

/-! ### 2. Quotient projections $\theta : D(f_n) \to \mathcal{P}_n$ and
$\theta' : \mathcal{P}_n \to \Sigma_n$ -/

section QuotientProjections

/-- The quotient projection $\theta : D(f_n) \to \mathcal{P}_n$ sending `a` to `Set.range a.1`. -/
def thetaMap (k : Type*) [Field k] (n : ℕ) (a : DistinctTuple k n) : FinSubsetSet k n :=
  ⟨Set.range a.1, mem_finSubsetSet_iff.mpr
    ⟨Set.finite_range a.1, by rw [Set.ncard_range_of_injective a.injective, Nat.card_fin]⟩⟩

theorem thetaMap_def (k : Type*) [Field k] (n : ℕ) (a : DistinctTuple k n) :
    thetaMap k n a = ⟨Set.range a.1, mem_finSubsetSet_iff.mpr
      ⟨Set.finite_range a.1, by rw [Set.ncard_range_of_injective a.injective, Nat.card_fin]⟩⟩ := rfl
@[simp, grind =] theorem coe_thetaMap {k : Type*} [Field k] {n : ℕ} (a : DistinctTuple k n) :
    (thetaMap k n a : Set k) = Set.range a.1 := rfl

/-- The quotient projection $\theta' : \mathcal{P}_n \to \Sigma_n$ sending `A` to `[A]`. -/
def thetaPrimeMap (k : Type*) [Field k] (n : ℕ) (A : FinSubsetSet k n) : SigmaFin k n :=
  SigmaFin.mk A.1 A.2

theorem thetaPrimeMap_def (k : Type*) [Field k] (n : ℕ) (A : FinSubsetSet k n) :
    thetaPrimeMap k n A = SigmaFin.mk A.1 A.2 := rfl
@[simp, grind =] theorem val_thetaPrimeMap {k : Type*} [Field k] {n : ℕ} (A : FinSubsetSet k n) :
    (thetaPrimeMap k n A).1 = PolyClass.mk A.1 := rfl

/-- The composite quotient projection $\theta' \circ \theta : D(f_n) \to \Sigma_n$. -/
def thetaCompMap (k : Type*) [Field k] (n : ℕ) : DistinctTuple k n → SigmaFin k n :=
  thetaPrimeMap k n ∘ thetaMap k n

theorem thetaCompMap_def (k : Type*) [Field k] (n : ℕ) :
    thetaCompMap k n = thetaPrimeMap k n ∘ thetaMap k n := rfl
@[simp, grind =] theorem thetaCompMap_apply {k : Type*} [Field k] {n : ℕ} (a : DistinctTuple k n) :
    thetaCompMap k n a = thetaPrimeMap k n (thetaMap k n a) := rfl

/-- `thetaMap k n` is surjective: every `n`-element subset of `k` has an injective enumeration. -/
theorem thetaMap_surjective (k : Type*) [Field k] (n : ℕ) :
    Function.Surjective (thetaMap k n) := fun A ↦ by
  have hA := mem_finSubsetSet_iff.mp A.2
  have _ : Finite (A : Set k) := hA.1.to_subtype
  let _ : Fintype (A : Set k) := Fintype.ofFinite _
  obtain ⟨e⟩ := Fintype.card_eq.mp (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hA.2] :
    Fintype.card (Fin n) = Fintype.card (A : Set k))
  refine ⟨DistinctTuple.mk (fun i ↦ (e i : k))
    (DistinctTupleSet.mem_iff_injective.mpr (Subtype.coe_injective.comp e.injective)),
    Subtype.ext ?_⟩
  ext x; simp only [coe_thetaMap, DistinctTuple.val_mk, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- The fibers of `thetaMap k n` are the `Equiv.Perm (Fin n)`-orbits by coordinate reindexing. -/
theorem thetaMap_eq_iff {k : Type*} [Field k] {n : ℕ} {a b : DistinctTuple k n} :
    thetaMap k n a = thetaMap k n b ↔ ∃ σ : Equiv.Perm (Fin n), b.1 = a.1 ∘ σ := by
  rw [Subtype.ext_iff, coe_thetaMap, coe_thetaMap]
  refine ⟨fun hrng ↦ ?_, fun ⟨σ, hσ⟩ ↦ by rw [hσ, Set.range_comp, Equiv.range_eq_univ, image_univ]⟩
  choose f hf using fun j : Fin n ↦ Set.mem_range.mp (hrng.symm ▸ Set.mem_range_self j)
  have hfinj : Function.Injective f := fun j₁ j₂ h ↦
    b.injective ((hf j₁).symm.trans ((congrArg a.1 h).trans (hf j₂)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), (funext hf).symm⟩

/-- Action-orbit form of `thetaMap_eq_iff`. -/
theorem thetaMap_eq_iff_exists_smul {k : Type*} [Field k] {n : ℕ} {a b : DistinctTuple k n} :
    thetaMap k n a = thetaMap k n b ↔ ∃ σ : Equiv.Perm (Fin n), b = σ • a := by
  rw [thetaMap_eq_iff]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, DistinctTuple.ext (by rw [DistinctTuple.coe_smul_perm,
      Equiv.symm_symm, hσ])⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by rw [hσ, DistinctTuple.coe_smul_perm]⟩⟩

@[simp, grind =] theorem thetaMap_smul_perm {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (a : DistinctTuple k n) : thetaMap k n (σ • a) = thetaMap k n a :=
  (thetaMap_eq_iff_exists_smul.mpr ⟨σ, rfl⟩).symm

/-- `thetaMap k n` is equivariant with respect to `LinearPoly k`. -/
@[simp, grind =] theorem thetaMap_smul_linearPoly {k : Type*} [Field k] {n : ℕ}
    (L : LinearPoly k) (a : DistinctTuple k n) : thetaMap k n (L • a) = L • thetaMap k n a := by
  apply Subtype.ext
  rw [coe_thetaMap, LinearPoly.coe_smul_finSubsetSet, LinearPoly.smul_set_def, coe_thetaMap]
  ext y; simp

/-- `thetaPrimeMap k n` is surjective onto `SigmaFin k n`. -/
theorem thetaPrimeMap_surjective (k : Type*) [Field k] (n : ℕ) :
    Function.Surjective (thetaPrimeMap k n) := fun Θ ↦ by
  obtain ⟨A, hA, rfl⟩ := Θ.exists_rep; exact ⟨⟨A, hA⟩, rfl⟩

/-- `thetaCompMap k n` is surjective onto `SigmaFin k n`. -/
theorem thetaCompMap_surjective (k : Type*) [Field k] (n : ℕ) :
    Function.Surjective (thetaCompMap k n) :=
  (thetaPrimeMap_surjective k n).comp (thetaMap_surjective k n)

/-- `thetaPrimeMap` is invariant under the `LinearPoly k`-action $\alpha$. -/
@[simp, grind =] theorem thetaPrimeMap_smul_linearPoly {k : Type*} [Field k] {n : ℕ}
    (L : LinearPoly k) (A : FinSubsetSet k n) :
    thetaPrimeMap k n (L • A) = thetaPrimeMap k n A := by
  rw [thetaPrimeMap_def, thetaPrimeMap_def, SigmaFin.mk_eq_mk]
  exact (LinearPoly.polyBireducible_of_smul L rfl).symm

@[grind =] theorem thetaCompMap_smul_perm {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (a : DistinctTuple k n) :
    thetaCompMap k n (σ • a) = thetaCompMap k n a := by
  rw [thetaCompMap_apply, thetaMap_smul_perm, thetaCompMap_apply]

@[grind =] theorem thetaCompMap_smul_linearPoly {k : Type*} [Field k] {n : ℕ}
    (L : LinearPoly k) (a : DistinctTuple k n) :
    thetaCompMap k n (L • a) = thetaCompMap k n a := by
  rw [thetaCompMap_apply, thetaMap_smul_linearPoly, thetaPrimeMap_smul_linearPoly,
    thetaCompMap_apply]

/-- Over an algebraically closed field of characteristic zero, the fibers of `thetaPrimeMap k n`
are precisely the `LinearPoly k`-orbits on `FinSubsetSet k n`. -/
theorem thetaPrimeMap_eq_iff {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {A B : FinSubsetSet k n} :
    thetaPrimeMap k n A = thetaPrimeMap k n B ↔ ∃ L : LinearPoly k, L • A = B := by
  rw [thetaPrimeMap_def, thetaPrimeMap_def, SigmaFin.mk_eq_mk,
    polyBireducible_finSubsetSet_iff_exists_linearPoly A.2 B.2]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨L, Subtype.ext hL⟩, fun ⟨L, hL⟩ ↦ ⟨L, congrArg Subtype.val hL⟩⟩

/-- Over an algebraically closed field of characteristic zero, fibers of `thetaCompMap k n` are
joint `(LinearPoly k, Equiv.Perm (Fin n))`-orbits. -/
theorem thetaCompMap_eq_iff {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {a b : DistinctTuple k n} :
    thetaCompMap k n a = thetaCompMap k n b ↔
      ∃ (L : LinearPoly k) (σ : Equiv.Perm (Fin n)), b = σ • (L • a) := by
  rw [thetaCompMap_apply, thetaCompMap_apply, thetaPrimeMap_eq_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨L, σ, h⟩ ↦ ⟨L, by rw [h, thetaMap_smul_perm,
      thetaMap_smul_linearPoly]⟩⟩
  rw [← thetaMap_smul_linearPoly, thetaMap_eq_iff_exists_smul] at hL
  exact ⟨L, hL⟩

/-- Quotient topology on `FinSubsetSet k n` coinduced from `DistinctTuple k n` via `thetaMap`. -/
@[instance_reducible]
def finSubsetTopology (k : Type*) [Field k] (n : ℕ) : TopologicalSpace (FinSubsetSet k n) :=
  TopologicalSpace.coinduced (thetaMap k n) (distinctTupleTopology k n)

theorem finSubsetTopology_def (k : Type*) [Field k] (n : ℕ) :
    finSubsetTopology k n =
      TopologicalSpace.coinduced (thetaMap k n) (distinctTupleTopology k n) := rfl

/-- Quotient Zariski topology instance on `FinSubsetSet k n`. -/
instance instTopologicalSpaceFinSubsetSet (k : Type*) [Field k] (n : ℕ) :
    TopologicalSpace (FinSubsetSet k n) := finSubsetTopology k n

/-- Quotient topology on `SigmaFin k n` coinduced from `FinSubsetSet k n` via `thetaPrimeMap`. -/
@[instance_reducible]
def sigmaFinTopology (k : Type*) [Field k] (n : ℕ) : TopologicalSpace (SigmaFin k n) :=
  TopologicalSpace.coinduced (thetaPrimeMap k n) (finSubsetTopology k n)

theorem sigmaFinTopology_def (k : Type*) [Field k] (n : ℕ) :
    sigmaFinTopology k n =
      TopologicalSpace.coinduced (thetaPrimeMap k n) (finSubsetTopology k n) := rfl

/-- Quotient Zariski topology instance on `SigmaFin k n`. -/
instance instTopologicalSpaceSigmaFin (k : Type*) [Field k] (n : ℕ) :
    TopologicalSpace (SigmaFin k n) := sigmaFinTopology k n

/-- `sigmaFinTopology k n` equals the topology coinduced from `DistinctTuple k n` via
`thetaCompMap k n`. -/
theorem sigmaFinTopology_eq_coinduced_thetaCompMap (k : Type*) [Field k] (n : ℕ) :
    sigmaFinTopology k n =
      TopologicalSpace.coinduced (thetaCompMap k n) (distinctTupleTopology k n) := by
  rw [sigmaFinTopology_def, finSubsetTopology_def, thetaCompMap_def, coinduced_compose]

/-- `thetaMap k n` is continuous. -/
theorem continuous_thetaMap (k : Type*) [Field k] (n : ℕ) : Continuous (thetaMap k n) :=
  continuous_coinduced_rng

/-- `thetaPrimeMap k n` is continuous. -/
theorem continuous_thetaPrimeMap (k : Type*) [Field k] (n : ℕ) : Continuous (thetaPrimeMap k n) :=
  continuous_coinduced_rng

/-- `thetaCompMap k n` is continuous. -/
theorem continuous_thetaCompMap (k : Type*) [Field k] (n : ℕ) : Continuous (thetaCompMap k n) :=
  (continuous_thetaPrimeMap k n).comp (continuous_thetaMap k n)

/-- `thetaMap k n` is a quotient map. -/
theorem isQuotientMap_thetaMap (k : Type*) [Field k] (n : ℕ) :
    Topology.IsQuotientMap (thetaMap k n) := ⟨⟨rfl⟩, thetaMap_surjective k n⟩

/-- `thetaPrimeMap k n` is a quotient map. -/
theorem isQuotientMap_thetaPrimeMap (k : Type*) [Field k] (n : ℕ) :
    Topology.IsQuotientMap (thetaPrimeMap k n) := ⟨⟨rfl⟩, thetaPrimeMap_surjective k n⟩

/-- `thetaCompMap k n` is a quotient map. -/
theorem isQuotientMap_thetaCompMap (k : Type*) [Field k] (n : ℕ) :
    Topology.IsQuotientMap (thetaCompMap k n) :=
  ⟨⟨sigmaFinTopology_eq_coinduced_thetaCompMap k n⟩, thetaCompMap_surjective k n⟩

end QuotientProjections

/-! ### 3. Coordinate rings $\Gamma(D(f_n))$, $\Gamma(\mathcal{P}_n)$, and $\Gamma(\Sigma_n)$ -/

section CoordinateRings

/-- The coordinate ring $\Gamma(D(f_n)) = k[X_1, \dots, X_n]_{f_n}$ of regular functions on
`DistinctTuple k n`, realized as `Localization.Away (MvPolynomial.diffProdPoly n k)`. -/
abbrev GammaDfn (k : Type*) [Field k] (n : ℕ) : Type _ :=
  Localization.Away (MvPolynomial.diffProdPoly n k)

private theorem powers_diffProdPoly_le_nonZeroDivisors (k : Type*) [Field k] (n : ℕ) :
    Submonoid.powers (MvPolynomial.diffProdPoly n k) ≤
      nonZeroDivisors (MvPolynomial (Fin n) k) := by
  rintro _ ⟨r, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero r (diffProdPoly_ne_zero k n))

/-- `algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n)` is injective over every field `k`. -/
theorem algebraMap_gammaDfn_injective (k : Type*) [Field k] (n : ℕ) :
    Function.Injective (algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n)) :=
  IsLocalization.injective (GammaDfn k n) (powers_diffProdPoly_le_nonZeroDivisors k n)

/-- `GammaDfn k n` is an integral domain over every field `k`. -/
instance instIsDomainGammaDfn (k : Type*) [Field k] (n : ℕ) : IsDomain (GammaDfn k n) :=
  IsLocalization.isDomain_localization (powers_diffProdPoly_le_nonZeroDivisors k n)

/-- The fraction $g / f_n^r$ in `GammaDfn k n`. -/
noncomputable def mkGammaDfn {k : Type*} [Field k] {n : ℕ}
    (g : MvPolynomial (Fin n) k) (r : ℕ) : GammaDfn k n :=
  algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) g *
    (IsLocalization.Away.invSelf (S := GammaDfn k n) (MvPolynomial.diffProdPoly n k)) ^ r

theorem mkGammaDfn_def {k : Type*} [Field k] {n : ℕ} (g : MvPolynomial (Fin n) k) (r : ℕ) :
    mkGammaDfn g r = algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) g *
      (IsLocalization.Away.invSelf (S := GammaDfn k n) (MvPolynomial.diffProdPoly n k)) ^ r := rfl

@[simp, grind =] theorem mkGammaDfn_zero_right {k : Type*} [Field k] {n : ℕ}
    (g : MvPolynomial (Fin n) k) :
    mkGammaDfn g 0 = algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) g := by
  simp [mkGammaDfn_def]

@[simp, grind =] theorem mkGammaDfn_zero_left {k : Type*} [Field k] {n : ℕ} (r : ℕ) :
    mkGammaDfn (0 : MvPolynomial (Fin n) k) r = 0 := by simp [mkGammaDfn_def]

theorem mkGammaDfn_mul_algebraMap_pow {k : Type*} [Field k] {n : ℕ}
    (g : MvPolynomial (Fin n) k) (r : ℕ) :
    mkGammaDfn g r *
        algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) (MvPolynomial.diffProdPoly n k ^ r) =
      algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) g := by
  rw [mkGammaDfn_def, map_pow, mul_assoc, ← mul_pow, mul_comm _ (algebraMap _ _ _),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

theorem mkGammaDfn_add {k : Type*} [Field k] {n : ℕ}
    (g₁ g₂ : MvPolynomial (Fin n) k) (r : ℕ) :
    mkGammaDfn (g₁ + g₂) r = mkGammaDfn g₁ r + mkGammaDfn g₂ r := by simp [mkGammaDfn_def, add_mul]

theorem mkGammaDfn_smul {k : Type*} [Field k] {n : ℕ}
    (c : k) (g : MvPolynomial (Fin n) k) (r : ℕ) :
    mkGammaDfn (c • g) r = c • mkGammaDfn g r := by
  rw [mkGammaDfn_def, mkGammaDfn_def, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (GammaDfn k n),
    Algebra.smul_def, mul_assoc]

theorem mkGammaDfn_mul {k : Type*} [Field k] {n : ℕ}
    (g₁ g₂ : MvPolynomial (Fin n) k) (r₁ r₂ : ℕ) :
    mkGammaDfn (g₁ * g₂) (r₁ + r₂) = mkGammaDfn g₁ r₁ * mkGammaDfn g₂ r₂ := by
  simp only [mkGammaDfn_def, map_mul, pow_add]; ring

theorem mkGammaDfn_pow {k : Type*} [Field k] {n : ℕ} (g : MvPolynomial (Fin n) k) (r m : ℕ) :
    (mkGammaDfn g r) ^ m = mkGammaDfn (g ^ m) (r * m) := by
  simp only [mkGammaDfn_def, mul_pow, map_pow, ← pow_mul]

/-- Every element of `GammaDfn k n` has the form `mkGammaDfn g r`. -/
theorem exists_mkGammaDfn {k : Type*} [Field k] {n : ℕ} (F : GammaDfn k n) :
    ∃ (g : MvPolynomial (Fin n) k) (r : ℕ), F = mkGammaDfn g r := by
  obtain ⟨r, g, hF⟩ := IsLocalization.Away.surj (MvPolynomial.diffProdPoly n k) F
  refine ⟨g, r, ?_⟩
  have hmul :
      F * algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) (MvPolynomial.diffProdPoly n k) ^ r *
        (IsLocalization.Away.invSelf (S := GammaDfn k n) (MvPolynomial.diffProdPoly n k)) ^ r =
      mkGammaDfn g r :=
    congrArg (· *
      (IsLocalization.Away.invSelf (S := GammaDfn k n) (MvPolynomial.diffProdPoly n k)) ^ r) hF
  rwa [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one] at hmul

/-- Evaluation `k`-algebra homomorphism `MvPolynomial (Fin n) k →ₐ[k] (DistinctTuple k n → k)`. -/
noncomputable def evalTupleAlgHom (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] (DistinctTuple k n → k) :=
  AlgHom.pi fun a ↦ MvPolynomial.aeval a.1

@[simp, grind =] theorem evalTupleAlgHom_apply {k : Type*} [Field k] {n : ℕ}
    (g : MvPolynomial (Fin n) k) (a : DistinctTuple k n) :
    evalTupleAlgHom k n g a = MvPolynomial.eval a.1 g := by
  simp [evalTupleAlgHom, MvPolynomial.aeval_def, MvPolynomial.eval_eq]

/-- `evalTupleAlgHom k n (MvPolynomial.diffProdPoly n k)` is a unit in `DistinctTuple k n → k`. -/
theorem isUnit_evalTupleAlgHom_diffProdPoly (k : Type*) [Field k] (n : ℕ) :
    IsUnit (evalTupleAlgHom k n (MvPolynomial.diffProdPoly n k)) :=
  ⟨⟨fun a ↦ MvPolynomial.eval a.1 (MvPolynomial.diffProdPoly n k),
    fun a ↦ (MvPolynomial.eval a.1 (MvPolynomial.diffProdPoly n k))⁻¹,
    funext fun a ↦ mul_inv_cancel₀ a.eval_diffProdPoly_ne_zero,
    funext fun a ↦ inv_mul_cancel₀ a.eval_diffProdPoly_ne_zero⟩,
    funext fun a ↦ (evalTupleAlgHom_apply (MvPolynomial.diffProdPoly n k) a).symm⟩

/-- Canonical `k`-algebra homomorphism evaluating `GammaDfn k n` on `DistinctTuple k n`. -/
noncomputable def evalGammaDfn {k : Type*} [Field k] {n : ℕ} :
    GammaDfn k n →ₐ[k] (DistinctTuple k n → k) :=
  IsLocalization.Away.liftAlgHom (MvPolynomial.diffProdPoly n k)
    (isUnit_evalTupleAlgHom_diffProdPoly k n)

theorem evalGammaDfn_def {k : Type*} [Field k] {n : ℕ} :
    evalGammaDfn (k := k) (n := n) = IsLocalization.Away.liftAlgHom (MvPolynomial.diffProdPoly n k)
      (isUnit_evalTupleAlgHom_diffProdPoly k n) := rfl

@[simp, grind =] theorem evalGammaDfn_algebraMap {k : Type*} [Field k] {n : ℕ}
    (g : MvPolynomial (Fin n) k) (a : DistinctTuple k n) :
    evalGammaDfn (algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) g) a =
      MvPolynomial.eval a.1 g := by
  rw [evalGammaDfn_def, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  exact evalTupleAlgHom_apply g a

@[simp, grind =] theorem evalGammaDfn_mkGammaDfn {k : Type*} [Field k] {n : ℕ}
    (g : MvPolynomial (Fin n) k) (r : ℕ) (a : DistinctTuple k n) :
    evalGammaDfn (mkGammaDfn g r) a =
      MvPolynomial.eval a.1 g / (MvPolynomial.eval a.1 (MvPolynomial.diffProdPoly n k)) ^ r := by
  have hspec := congrArg (fun x ↦ evalGammaDfn x a) (mkGammaDfn_mul_algebraMap_pow g r)
  simp only [map_mul, Pi.mul_apply, map_pow, Pi.pow_apply, evalGammaDfn_algebraMap] at hspec
  exact eq_div_of_mul_eq (pow_ne_zero r a.eval_diffProdPoly_ne_zero) hspec

/-- Over an infinite field `k`, `evalGammaDfn` is injective. -/
theorem evalGammaDfn_injective (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    Function.Injective (evalGammaDfn (k := k) (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  obtain ⟨g, r, rfl⟩ := exists_mkGammaDfn F
  have hg : g = 0 := eq_zero_of_eval_eq_zero_on_distinctTupleSet fun a ha ↦ by
    have ha' := congrFun hF (DistinctTuple.mk a ha)
    rw [evalGammaDfn_mkGammaDfn, DistinctTuple.val_mk, Pi.zero_apply, div_eq_zero_iff] at ha'
    exact ha'.resolve_right (pow_ne_zero r ha)
  rw [hg, mkGammaDfn_zero_left]

/-- Auxiliary unit proof for lifting `rename σ` to `GammaDfn k n`. -/
theorem isUnit_algebraMap_rename_diffProdPoly {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    IsUnit (((Algebra.ofId (MvPolynomial (Fin n) k) (GammaDfn k n)).restrictScalars k).comp
      (MvPolynomial.rename σ) (MvPolynomial.diffProdPoly n k)) := by
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply,
    MvPolynomial.isSymmetric_diffProdPoly σ]
  exact IsLocalization.Away.algebraMap_isUnit (MvPolynomial.diffProdPoly n k)

/-- `k`-algebra endomorphism of `GammaDfn k n` induced by `rename σ` for
`σ : Equiv.Perm (Fin n)`. -/
noncomputable def permGammaDfnAlgHom {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : GammaDfn k n →ₐ[k] GammaDfn k n :=
  IsLocalization.Away.liftAlgHom (MvPolynomial.diffProdPoly n k)
    (isUnit_algebraMap_rename_diffProdPoly (k := k) σ)

theorem permGammaDfnAlgHom_def {k : Type*} [Field k] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permGammaDfnAlgHom (k := k) σ = IsLocalization.Away.liftAlgHom (MvPolynomial.diffProdPoly n k)
      (isUnit_algebraMap_rename_diffProdPoly (k := k) σ) := rfl

@[simp, grind =] theorem permGammaDfnAlgHom_algebraMap {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (g : MvPolynomial (Fin n) k) :
    permGammaDfnAlgHom σ (algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) g) =
      algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) (MvPolynomial.rename σ g) := by
  rw [permGammaDfnAlgHom_def, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl

@[simp, grind =] theorem permGammaDfnAlgHom_mkGammaDfn {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (g : MvPolynomial (Fin n) k) (r : ℕ) :
    permGammaDfnAlgHom σ (mkGammaDfn g r) = mkGammaDfn (MvPolynomial.rename σ g) r := by
  have hspec := congrArg (permGammaDfnAlgHom σ) (mkGammaDfn_mul_algebraMap_pow g r)
  rw [map_mul, permGammaDfnAlgHom_algebraMap, permGammaDfnAlgHom_algebraMap, map_pow,
    MvPolynomial.isSymmetric_diffProdPoly σ] at hspec
  have hu : IsUnit (algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n)
      (MvPolynomial.diffProdPoly n k ^ r)) := by
    rw [map_pow]; exact IsLocalization.Away.algebraMap_pow_isUnit (MvPolynomial.diffProdPoly n k) r
  exact hu.mul_right_cancel (hspec.trans (mkGammaDfn_mul_algebraMap_pow _ r).symm)

@[simp] theorem permGammaDfnAlgHom_one {k : Type*} [Field k] {n : ℕ} :
    permGammaDfnAlgHom (k := k) (1 : Equiv.Perm (Fin n)) = AlgHom.id k (GammaDfn k n) := by
  refine AlgHom.ext fun F ↦ ?_
  obtain ⟨g, r, rfl⟩ := exists_mkGammaDfn F
  rw [permGammaDfnAlgHom_mkGammaDfn, Equiv.Perm.coe_one, MvPolynomial.rename_id_apply,
    AlgHom.id_apply]

theorem permGammaDfnAlgHom_mul {k : Type*} [Field k] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permGammaDfnAlgHom (k := k) (σ * τ) =
      (permGammaDfnAlgHom σ).comp (permGammaDfnAlgHom τ) := by
  refine AlgHom.ext fun F ↦ ?_
  obtain ⟨g, r, rfl⟩ := exists_mkGammaDfn F
  rw [AlgHom.comp_apply, permGammaDfnAlgHom_mkGammaDfn, permGammaDfnAlgHom_mkGammaDfn,
    permGammaDfnAlgHom_mkGammaDfn, Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename]

/-- Compatibility between `permGammaDfnAlgHom` and coordinate permutation on `DistinctTuple k n`. -/
theorem evalGammaDfn_permGammaDfnAlgHom {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (F : GammaDfn k n) (a : DistinctTuple k n) :
    evalGammaDfn (permGammaDfnAlgHom σ F) a = evalGammaDfn F (σ.symm • a) := by
  obtain ⟨g, r, rfl⟩ := exists_mkGammaDfn F
  have hnum : MvPolynomial.eval a.1 (MvPolynomial.rename σ g) =
      MvPolynomial.eval (σ.symm • a).1 g := by
    rw [DistinctTuple.coe_smul_perm, Equiv.symm_symm, MvPolynomial.eval_rename]
  have hden : MvPolynomial.eval (σ.symm • a).1 (MvPolynomial.diffProdPoly n k) =
      MvPolynomial.eval a.1 (MvPolynomial.diffProdPoly n k) := by
    rw [DistinctTuple.coe_smul_perm, Equiv.symm_symm, ← MvPolynomial.eval_rename,
      MvPolynomial.isSymmetric_diffProdPoly σ]
  rw [permGammaDfnAlgHom_mkGammaDfn, evalGammaDfn_mkGammaDfn, evalGammaDfn_mkGammaDfn, hnum, hden]

/-- The `Equiv.Perm (Fin n)`-invariant subalgebra $\Gamma(\mathcal{P}_n)$ of `GammaDfn k n`. -/
noncomputable def GammaFinSubset (k : Type*) [Field k] (n : ℕ) :
    Subalgebra k (GammaDfn k n) where
  carrier := {F : GammaDfn k n | ∀ σ : Equiv.Perm (Fin n), permGammaDfnAlgHom σ F = F}
  algebraMap_mem' c σ := (permGammaDfnAlgHom σ).commutes c
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]

theorem gammaFinSubset_def (k : Type*) [Field k] (n : ℕ) :
    (GammaFinSubset k n : Set (GammaDfn k n)) =
      {F : GammaDfn k n | ∀ σ : Equiv.Perm (Fin n), permGammaDfnAlgHom σ F = F} := rfl

@[grind =] theorem mem_gammaFinSubset_iff {k : Type*} [Field k] {n : ℕ} {F : GammaDfn k n} :
    F ∈ GammaFinSubset k n ↔ ∀ σ : Equiv.Perm (Fin n), permGammaDfnAlgHom σ F = F := Iff.rfl

/-- `mkGammaDfn g r ∈ GammaFinSubset k n` iff `g.IsSymmetric`. -/
@[simp, grind =] theorem mkGammaDfn_mem_gammaFinSubset_iff {k : Type*} [Field k] {n : ℕ}
    {g : MvPolynomial (Fin n) k} {r : ℕ} :
    mkGammaDfn g r ∈ GammaFinSubset k n ↔ g.IsSymmetric := by
  rw [mem_gammaFinSubset_iff]
  refine ⟨fun h σ ↦ ?_, fun hg σ ↦ by rw [permGammaDfnAlgHom_mkGammaDfn, hg σ]⟩
  have hσ := h σ; rw [permGammaDfnAlgHom_mkGammaDfn] at hσ
  have hmul : mkGammaDfn (MvPolynomial.rename σ g) r *
      algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) (MvPolynomial.diffProdPoly n k ^ r) =
      mkGammaDfn g r *
      algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n) (MvPolynomial.diffProdPoly n k ^ r) :=
    congrArg (· * algebraMap (MvPolynomial (Fin n) k) (GammaDfn k n)
      (MvPolynomial.diffProdPoly n k ^ r)) hσ
  rw [mkGammaDfn_mul_algebraMap_pow, mkGammaDfn_mul_algebraMap_pow] at hmul
  exact algebraMap_gammaDfn_injective k n hmul

/-- Exact representation of $\Gamma(\mathcal{P}_n)$ (`\eqref{justf}`). -/
theorem mem_gammaFinSubset_iff_exists_isSymmetric {k : Type*} [Field k] {n : ℕ}
    {F : GammaDfn k n} :
    F ∈ GammaFinSubset k n ↔
      ∃ (g : MvPolynomial (Fin n) k) (r : ℕ), g.IsSymmetric ∧ F = mkGammaDfn g r := by
  refine ⟨fun hF ↦ ?_, fun ⟨g, r, hg, hEq⟩ ↦ hEq ▸ mkGammaDfn_mem_gammaFinSubset_iff.mpr hg⟩
  obtain ⟨g, r, hEq⟩ := exists_mkGammaDfn F; subst hEq
  exact ⟨g, r, mkGammaDfn_mem_gammaFinSubset_iff.mp hF, rfl⟩

/-- Elements of `GammaFinSubset k n` evaluate constantly along fibers of `thetaMap k n`. -/
theorem evalGammaDfn_eq_of_thetaMap_eq {k : Type*} [Field k] {n : ℕ}
    {F : GammaDfn k n} (hF : F ∈ GammaFinSubset k n)
    {a b : DistinctTuple k n} (hab : thetaMap k n a = thetaMap k n b) :
    evalGammaDfn F a = evalGammaDfn F b := by
  obtain ⟨σ, rfl⟩ := thetaMap_eq_iff_exists_smul.mp hab
  have h1 := evalGammaDfn_permGammaDfnAlgHom σ.symm F a
  rwa [Equiv.symm_symm, hF σ.symm] at h1

/-- Over an infinite field `k`, `F ∈ GammaFinSubset k n` iff `evalGammaDfn F` is
`Equiv.Perm (Fin n)`-invariant. -/
theorem mem_gammaFinSubset_iff_evalGammaDfn_perm {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {F : GammaDfn k n} :
    F ∈ GammaFinSubset k n ↔
      ∀ (σ : Equiv.Perm (Fin n)) (a : DistinctTuple k n),
        evalGammaDfn F (σ • a) = evalGammaDfn F a := by
  rw [mem_gammaFinSubset_iff]
  refine ⟨fun hF σ a ↦ ?_, fun h σ ↦ evalGammaDfn_injective k n (funext fun a ↦ ?_)⟩
  · have h1 := evalGammaDfn_permGammaDfnAlgHom σ.symm F a
    rw [Equiv.symm_symm, hF σ.symm] at h1; exact h1.symm
  · rw [evalGammaDfn_permGammaDfnAlgHom, h σ.symm a]

/-- Descended `k`-algebra evaluation map `GammaFinSubset k n →ₐ[k] (FinSubsetSet k n → k)`. -/
noncomputable def evalGammaFinSubset {k : Type*} [Field k] {n : ℕ} :
    GammaFinSubset k n →ₐ[k] (FinSubsetSet k n → k) where
  toFun F A := evalGammaDfn F.1 (Classical.choose (thetaMap_surjective k n A))
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by simp
  map_zero' := funext fun _ ↦ by simp
  map_add' _ _ := funext fun _ ↦ by simp
  commutes' _ := funext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]

theorem evalGammaFinSubset_def {k : Type*} [Field k] {n : ℕ}
    (F : GammaFinSubset k n) (A : FinSubsetSet k n) :
    evalGammaFinSubset F A = evalGammaDfn F.1 (Classical.choose (thetaMap_surjective k n A)) := rfl

@[simp, grind =] theorem evalGammaFinSubset_thetaMap {k : Type*} [Field k] {n : ℕ}
    (F : GammaFinSubset k n) (a : DistinctTuple k n) :
    evalGammaFinSubset F (thetaMap k n a) = evalGammaDfn F.1 a :=
  evalGammaDfn_eq_of_thetaMap_eq F.2
    (Classical.choose_spec (thetaMap_surjective k n (thetaMap k n a)))

/-- Over an infinite field `k`, `evalGammaFinSubset` is injective. -/
theorem evalGammaFinSubset_injective (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    Function.Injective (evalGammaFinSubset (k := k) (n := n)) := fun F G hFG ↦
  Subtype.ext <| evalGammaDfn_injective k n <| funext fun a ↦ by
    simpa only [evalGammaFinSubset_thetaMap] using congrFun hFG (thetaMap k n a)

/-- The subalgebra $\mathcal{A} = \Gamma(\Sigma_n)$ of `GammaDfn k n` consisting of elements of
`GammaFinSubset k n` invariant under `LinearPoly k` on `DistinctTuple k n`. -/
noncomputable def GammaSigmaFin (k : Type*) [Field k] (n : ℕ) :
    Subalgebra k (GammaDfn k n) where
  carrier := {F : GammaDfn k n |
    F ∈ GammaFinSubset k n ∧
      ∀ (L : LinearPoly k) (a : DistinctTuple k n), evalGammaDfn F (L • a) = evalGammaDfn F a}
  algebraMap_mem' c := ⟨(GammaFinSubset k n).algebraMap_mem c, fun _ _ ↦ by
    simp [Algebra.algebraMap_eq_smul_one]⟩
  mul_mem' {F G} hF hG := ⟨(GammaFinSubset k n).mul_mem hF.1 hG.1, fun L a ↦ by
    simp only [map_mul, Pi.mul_apply, hF.2 L a, hG.2 L a]⟩
  add_mem' {F G} hF hG := ⟨(GammaFinSubset k n).add_mem hF.1 hG.1, fun L a ↦ by
    simp only [map_add, Pi.add_apply, hF.2 L a, hG.2 L a]⟩

theorem gammaSigmaFin_def (k : Type*) [Field k] (n : ℕ) :
    (GammaSigmaFin k n : Set (GammaDfn k n)) =
      {F : GammaDfn k n | F ∈ GammaFinSubset k n ∧
        ∀ (L : LinearPoly k) (a : DistinctTuple k n), evalGammaDfn F (L • a) = evalGammaDfn F a} :=
  rfl

@[simp, grind =] theorem mem_gammaSigmaFin_iff {k : Type*} [Field k] {n : ℕ} {F : GammaDfn k n} :
    F ∈ GammaSigmaFin k n ↔ F ∈ GammaFinSubset k n ∧
      ∀ (L : LinearPoly k) (a : DistinctTuple k n), evalGammaDfn F (L • a) = evalGammaDfn F a :=
  Iff.rfl

/-- Inclusion `GammaSigmaFin k n ≤ GammaFinSubset k n`. -/
theorem gammaSigmaFin_le_gammaFinSubset (k : Type*) [Field k] (n : ℕ) :
    GammaSigmaFin k n ≤ GammaFinSubset k n := fun _ hF ↦ hF.1

/-- Elements of `GammaSigmaFin k n` evaluate constantly along fibers of `thetaCompMap k n`. -/
theorem evalGammaDfn_eq_of_thetaCompMap_eq {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {F : GammaDfn k n} (hF : F ∈ GammaSigmaFin k n)
    {a b : DistinctTuple k n} (hab : thetaCompMap k n a = thetaCompMap k n b) :
    evalGammaDfn F a = evalGammaDfn F b := by
  obtain ⟨L, σ, rfl⟩ := thetaCompMap_eq_iff.mp hab
  rw [evalGammaDfn_eq_of_thetaMap_eq hF.1 (thetaMap_smul_perm σ (L • a)), hF.2 L a]

/-- Descended `k`-algebra evaluation map `GammaSigmaFin k n →ₐ[k] (SigmaFin k n → k)`. -/
noncomputable def evalGammaSigmaFin {k : Type*} [Field k] {n : ℕ} :
    GammaSigmaFin k n →ₐ[k] (SigmaFin k n → k) where
  toFun F Θ := evalGammaDfn F.1 (Classical.choose (thetaCompMap_surjective k n Θ))
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by simp
  map_zero' := funext fun _ ↦ by simp
  map_add' _ _ := funext fun _ ↦ by simp
  commutes' _ := funext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]

theorem evalGammaSigmaFin_def {k : Type*} [Field k] {n : ℕ}
    (F : GammaSigmaFin k n) (Θ : SigmaFin k n) :
    evalGammaSigmaFin F Θ =
      evalGammaDfn F.1 (Classical.choose (thetaCompMap_surjective k n Θ)) := rfl

@[grind =] theorem evalGammaSigmaFin_thetaCompMap {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (F : GammaSigmaFin k n) (a : DistinctTuple k n) :
    evalGammaSigmaFin F (thetaCompMap k n a) = evalGammaDfn F.1 a :=
  evalGammaDfn_eq_of_thetaCompMap_eq F.2
    (Classical.choose_spec (thetaCompMap_surjective k n (thetaCompMap k n a)))

@[simp, grind =] theorem evalGammaSigmaFin_thetaPrimeMap {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (F : GammaSigmaFin k n) (A : FinSubsetSet k n) :
    evalGammaSigmaFin F (thetaPrimeMap k n A) = evalGammaFinSubset ⟨F.1, F.2.1⟩ A := by
  obtain ⟨a, rfl⟩ := thetaMap_surjective k n A
  rw [← thetaCompMap_apply, evalGammaSigmaFin_thetaCompMap, evalGammaFinSubset_thetaMap]

/-- `evalGammaSigmaFin` is injective. -/
theorem evalGammaSigmaFin_injective (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) :
    Function.Injective (evalGammaSigmaFin (k := k) (n := n)) := fun F G hFG ↦
  Subtype.ext <| evalGammaDfn_injective k n <| funext fun a ↦ by
    simpa only [evalGammaSigmaFin_thetaCompMap] using congrFun hFG (thetaCompMap k n a)

/-- `F ∈ GammaSigmaFin k n` iff `evalGammaDfn F` factors through `thetaCompMap k n`. -/
theorem mem_gammaSigmaFin_iff_factors_thetaCompMap {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} {F : GammaDfn k n} :
    F ∈ GammaSigmaFin k n ↔
      ∃ φ : SigmaFin k n → k, evalGammaDfn F = φ ∘ thetaCompMap k n := by
  refine ⟨fun hF ↦ ⟨evalGammaSigmaFin ⟨F, hF⟩, funext fun a ↦
      (evalGammaSigmaFin_thetaCompMap ⟨F, hF⟩ a).symm⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨mem_gammaFinSubset_iff_evalGammaDfn_perm.mpr fun σ a ↦ ?_, fun L a ↦ ?_⟩⟩
  · rw [hφ, Function.comp_apply, Function.comp_apply, thetaCompMap_smul_perm]
  · rw [hφ, Function.comp_apply, Function.comp_apply, thetaCompMap_smul_linearPoly]

end CoordinateRings

/-! ### 4. Homogeneous translation-invariant characterization of $\mathcal{A}$
(Lemma `\label{lemnnrgamma}`) -/

section LemmaHomogeneousTranslationInvariant

private theorem eval_smul_of_isHomogeneous {k σ : Type*} [CommRing k] {p : MvPolynomial σ k}
    {d : ℕ} (hp : p.IsHomogeneous d) (s : k) (a : σ → k) :
    MvPolynomial.eval (s • a) p = s ^ d * MvPolynomial.eval a p := by
  change MvPolynomial.IsWeightedHomogeneous 1 p d at hp
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add f g _ _ hf hg => simp [hf, hg, mul_add]
  | monomial m c hm =>
    have hdeg : (∑ i ∈ m.support, m i) = d := by
      have hm' : (m.sum fun _ c ↦ c) = d := by simpa [Finsupp.weight_apply, smul_eq_mul] using hm
      exact hm'
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]; ring

private theorem aeval_self_eq_eval {k σ : Type*} [CommRing k] (x : σ → k) (p : MvPolynomial σ k) :
    MvPolynomial.aeval x p = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hf]

private theorem eval_aeval_C_mul_X {k σ : Type*} [CommRing k]
    (s : k) (a : σ → k) (p : MvPolynomial σ k) :
    MvPolynomial.eval a (MvPolynomial.aeval (fun i : σ ↦ MvPolynomial.C s * MvPolynomial.X i) p) =
      MvPolynomial.eval (s • a) p := by
  rw [← aeval_self_eq_eval, ← aeval_self_eq_eval]
  have hcomp : (MvPolynomial.aeval a).comp
      (MvPolynomial.aeval (fun i : σ ↦ MvPolynomial.C s * MvPolynomial.X i)) =
      MvPolynomial.aeval (s • a) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [Pi.smul_apply, smul_eq_mul]
  exact AlgHom.congr_fun hcomp p

private noncomputable def scaleEvalPoly {k σ : Type*} [CommRing k]
    (h : MvPolynomial σ k) (a : σ → k) : Polynomial k :=
  ∑ i ∈ Finset.range (h.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval a (MvPolynomial.homogeneousComponent i h)) * Polynomial.X ^ i

private theorem eval_scaleEvalPoly {k σ : Type*} [CommRing k]
    (h : MvPolynomial σ k) (a : σ → k) (s : k) :
    (scaleEvalPoly h a).eval s = MvPolynomial.eval (s • a) h := by
  have hev_sum : ∀ t : Finset ℕ,
      (∑ i ∈ t, Polynomial.C (MvPolynomial.eval a (MvPolynomial.homogeneousComponent i h)) *
        Polynomial.X ^ i).eval s =
      ∑ i ∈ t, s ^ i * MvPolynomial.eval a (MvPolynomial.homogeneousComponent i h) := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j s' hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.eval_add, ih,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rw [scaleEvalPoly, hev_sum]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous i h) s a).symm

private theorem coeff_scaleEvalPoly {k σ : Type*} [CommRing k]
    (h : MvPolynomial σ k) (a : σ → k) (i : ℕ) :
    (scaleEvalPoly h a).coeff i = MvPolynomial.eval a (MvPolynomial.homogeneousComponent i h) := by
  have hcoeff_sum : ∀ (t : Finset ℕ) (f : ℕ → Polynomial k),
      (∑ b ∈ t, f b).coeff i = ∑ b ∈ t, (f b).coeff i := fun t f ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j s' hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.coeff_add, ih]
  rw [scaleEvalPoly, hcoeff_sum]
  by_cases hi : i < h.totalDegree + 1
  · rw [Finset.sum_eq_single i]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro b _ hbi
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hbi), mul_zero]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hi)).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.homogeneousComponent_eq_zero i h (by omega), map_zero]
    · intro b hb
      rw [Finset.mem_range] at hb
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- **Lemma `\label{lemnnrgamma}`** (for symmetric `g`): over an infinite field `k`, if `g` is
symmetric, then $F = g / f_n^r$ belongs to $\mathcal{A} = \Gamma(\Sigma_n)$ iff `g` is homogeneous
of degree $n(n-1)r$ and translation invariant. -/
theorem mkGammaDfn_mem_gammaSigmaFin_iff_of_isSymmetric {k : Type*} [Field k] [Infinite k]
    {n : ℕ} {g : MvPolynomial (Fin n) k} (hg : g.IsSymmetric) (r : ℕ) :
    mkGammaDfn g r ∈ GammaSigmaFin k n ↔
      g.IsHomogeneous (n * (n - 1) * r) ∧ g.IsTranslationInvariant := by
  rw [mem_gammaSigmaFin_iff, and_iff_right (mkGammaDfn_mem_gammaFinSubset_iff.mpr hg)]
  refine ⟨fun hinv ↦ ⟨?_, ?_⟩, fun ⟨hhom, htrans⟩ L a ↦ ?_⟩
  · set d := n * (n - 1) * r
    have hscale_on_open : ∀ (s : k), s ≠ 0 → ∀ a ∈ DistinctTupleSet k n,
        MvPolynomial.eval (s • a) g = s ^ d * MvPolynomial.eval a g := by
      intro s hs a ha
      let L : LinearPoly k := ⟨s, 0, hs⟩
      let aT : DistinctTuple k n := DistinctTuple.mk a ha
      have hL := hinv L aT
      have hLa : (L • aT).1 = s • a := funext fun i ↦ by simp [aT, L, LinearPoly.eval_def]
      rw [evalGammaDfn_mkGammaDfn, evalGammaDfn_mkGammaDfn, hLa, DistinctTuple.val_mk,
        eval_smul_of_isHomogeneous MvPolynomial.isHomogeneous_diffProdPoly s a, mul_pow,
        ← pow_mul] at hL
      have hden : s ^ d * MvPolynomial.eval a (MvPolynomial.diffProdPoly n k) ^ r ≠ 0 :=
        mul_ne_zero (pow_ne_zero d hs) (pow_ne_zero r ha)
      have hclear := (div_eq_div_iff hden (pow_ne_zero r ha)).mp hL
      exact mul_right_cancel₀ (pow_ne_zero r ha) (by linear_combination hclear)
    have hscale_all : ∀ (s : k), s ≠ 0 → ∀ a : Fin n → k,
        MvPolynomial.eval (s • a) g = s ^ d * MvPolynomial.eval a g := by
      intro s hs a
      have hpoly_eq :
          MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.C s * MvPolynomial.X i) g -
            MvPolynomial.C (s ^ d) * g = 0 :=
        eq_zero_of_eval_eq_zero_on_distinctTupleSet fun b hb ↦ by
          rw [map_sub, map_mul, MvPolynomial.eval_C, eval_aeval_C_mul_X,
            hscale_on_open s hs b hb, sub_self]
      have hev := congrArg (MvPolynomial.eval a) (sub_eq_zero.mp hpoly_eq)
      rwa [eval_aeval_C_mul_X, map_mul, MvPolynomial.eval_C] at hev
    have hcomp_zero : ∀ (i : ℕ), i ≠ d → MvPolynomial.homogeneousComponent i g = 0 := fun i hid ↦ by
      refine MvPolynomial.funext fun a ↦ ?_
      rw [map_zero]
      let P : Polynomial k :=
        scaleEvalPoly g a - Polynomial.C (MvPolynomial.eval a g) * Polynomial.X ^ d
      have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
        ((Set.finite_singleton (0 : k)).infinite_compl.mono fun s hs ↦ by
          rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eval_scaleEvalPoly,
            hscale_all s hs a, mul_comm, sub_self])
      have hci := congrArg (fun q : Polynomial k ↦ q.coeff i) hP0
      rwa [Polynomial.coeff_sub, coeff_scaleEvalPoly, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right hid, mul_zero, sub_zero, Polynomial.coeff_zero] at hci
    rw [← MvPolynomial.sum_homogeneousComponent g]
    refine MvPolynomial.IsHomogeneous.sum _ _ d fun i _ ↦ ?_
    by_cases hid : i = d
    · subst hid; exact MvPolynomial.homogeneousComponent_isHomogeneous d g
    · rw [hcomp_zero i hid]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [MvPolynomial.isTranslationInvariant_iff_forall_translateAlgHom]
    intro t; rw [← sub_eq_zero]
    refine eq_zero_of_eval_eq_zero_on_distinctTupleSet fun a ha ↦ ?_
    let L : LinearPoly k := ⟨1, t, one_ne_zero⟩
    let aT : DistinctTuple k n := DistinctTuple.mk a ha
    have hL := hinv L aT
    have hLa : (L • aT).1 = fun i ↦ a i + t := funext fun i ↦ by simp [aT, L, LinearPoly.eval_def]
    have hdf : MvPolynomial.eval (fun i ↦ a i + t) (MvPolynomial.diffProdPoly n k) =
        MvPolynomial.eval a (MvPolynomial.diffProdPoly n k) := by
      rw [← MvPolynomial.eval_translateAlgHom,
        MvPolynomial.isTranslationInvariant_diffProdPoly.translateAlgHom t]
    rw [evalGammaDfn_mkGammaDfn, evalGammaDfn_mkGammaDfn, hLa, DistinctTuple.val_mk, hdf] at hL
    rw [map_sub, MvPolynomial.eval_translateAlgHom, (div_left_inj₀ (pow_ne_zero r ha)).mp hL,
      sub_self]
  · rw [evalGammaDfn_mkGammaDfn, evalGammaDfn_mkGammaDfn]
    have hLa : (L • a).1 = fun i ↦ (L.coeff • a.1) i + L.const :=
      funext fun i ↦ by simp [LinearPoly.eval_def]
    have hg_shift : MvPolynomial.eval (L • a).1 g =
        L.coeff ^ (n * (n - 1) * r) * MvPolynomial.eval a.1 g := by
      rw [hLa, ← MvPolynomial.eval_translateAlgHom, htrans.translateAlgHom L.const,
        eval_smul_of_isHomogeneous hhom L.coeff a.1]
    have hf_shift : MvPolynomial.eval (L • a).1 (MvPolynomial.diffProdPoly n k) ^ r =
        L.coeff ^ (n * (n - 1) * r) *
          MvPolynomial.eval a.1 (MvPolynomial.diffProdPoly n k) ^ r := by
      rw [hLa, ← MvPolynomial.eval_translateAlgHom,
        MvPolynomial.isTranslationInvariant_diffProdPoly.translateAlgHom L.const,
        eval_smul_of_isHomogeneous MvPolynomial.isHomogeneous_diffProdPoly L.coeff a.1,
        mul_pow, ← pow_mul]
    rw [hg_shift, hf_shift,
      mul_div_mul_left _ _ (pow_ne_zero (n * (n - 1) * r) L.coeff_ne_zero)]

/-- Unconditional version of Lemma `\label{lemnnrgamma}` over an infinite field `k`. -/
theorem mkGammaDfn_mem_gammaSigmaFin_iff {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {g : MvPolynomial (Fin n) k} {r : ℕ} :
    mkGammaDfn g r ∈ GammaSigmaFin k n ↔
      g.IsSymmetric ∧ g.IsHomogeneous (n * (n - 1) * r) ∧ g.IsTranslationInvariant := by
  refine ⟨fun h ↦ ?_, fun ⟨hg, hhom, htrans⟩ ↦
    (mkGammaDfn_mem_gammaSigmaFin_iff_of_isSymmetric hg r).mpr ⟨hhom, htrans⟩⟩
  have hg : g.IsSymmetric := mkGammaDfn_mem_gammaFinSubset_iff.mp h.1
  exact ⟨hg, (mkGammaDfn_mem_gammaSigmaFin_iff_of_isSymmetric hg r).mp h⟩

/-- Existential description of $\mathcal{A} = \Gamma(\Sigma_n)$ over an infinite field `k`. -/
theorem mem_gammaSigmaFin_iff_exists {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {F : GammaDfn k n} :
    F ∈ GammaSigmaFin k n ↔
      ∃ (g : MvPolynomial (Fin n) k) (r : ℕ),
        g.IsSymmetric ∧ g.IsHomogeneous (n * (n - 1) * r) ∧ g.IsTranslationInvariant ∧
          F = mkGammaDfn g r := by
  refine ⟨fun hF ↦ ?_, fun ⟨g, r, hg, hhom, htrans, hEq⟩ ↦
    hEq ▸ mkGammaDfn_mem_gammaSigmaFin_iff.mpr ⟨hg, hhom, htrans⟩⟩
  obtain ⟨g, r, hEq⟩ := exists_mkGammaDfn F; subst hEq
  obtain ⟨hg, hhom, htrans⟩ := mkGammaDfn_mem_gammaSigmaFin_iff.mp hF
  exact ⟨g, r, hg, hhom, htrans, rfl⟩

end LemmaHomogeneousTranslationInvariant

/-! ### 5. Quotient topology generated by $\mathcal{A} = \Gamma(\Sigma_n)$
(Proposition and Claim, lines 403–456) -/

section ZariskiQuotientProposition

private theorem mem_zeroLocus_span_iff {k σ : Type*} [Field k]
    {S : Set (MvPolynomial σ k)} {x : σ → k} :
    x ∈ MvPolynomial.zeroLocus k (Ideal.span S) ↔
      ∀ p ∈ S, MvPolynomial.eval x p = 0 := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  refine ⟨fun hx p hp ↦ ?_, fun hx p hp ↦ ?_⟩
  · rw [← aeval_self_eq_eval]; exact hx p (Ideal.subset_span hp)
  · refine Submodule.span_induction (fun q hq ↦ ?_) (map_zero _)
      (fun f g _ _ hf hg ↦ by rw [map_add, hf, hg, add_zero])
      (fun c f _ hf ↦ by rw [smul_eq_mul, map_mul, hf, mul_zero]) hp
    rw [aeval_self_eq_eval]; exact hx q hq

/-- Symmetric-equation reduction (Sturmfels Prop. 2.6.4 on zero loci): for any `Equiv.Perm (Fin n)`-
invariant ideal `I` of `MvPolynomial (Fin n) k`, `zeroLocus k I` coincides with the zero locus of
the symmetric polynomials in `I`. -/
theorem zeroLocus_eq_zeroLocus_span_isSymmetric {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : ∀ (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) k},
      f ∈ I → MvPolynomial.rename σ f ∈ I) :
    MvPolynomial.zeroLocus k I = MvPolynomial.zeroLocus k
      (Ideal.span {f : MvPolynomial (Fin n) k | f ∈ I ∧ f.IsSymmetric}) := by
  let T₀ : Set (MvPolynomial (Fin n) k) := {f | f ∈ I ∧ f.IsSymmetric}
  refine Subset.antisymm
    (MvPolynomial.zeroLocus_anti_mono (Ideal.span_le.mpr fun _ hf ↦ hf.1)) fun x hx ↦ ?_
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro f hf
  let G := Equiv.Perm (Fin n)
  let R := MvPolynomial (Fin n) k
  let Q : Polynomial R := ∏ σ : G, (Polynomial.X - Polynomial.C (MvPolynomial.rename σ f))
  have hQ_eval : Q.eval f = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Equiv.Perm.coe_one,
      MvPolynomial.rename_id_apply, sub_self]
  let D : Polynomial R := Q - Polynomial.X ^ Fintype.card G
  have hD_symm : ∀ (i : ℕ) (τ : G), MvPolynomial.rename τ (D.coeff i) = D.coeff i := fun i τ ↦ by
    let φ : R →+* R := (MvPolynomial.rename τ).toRingHom
    have hmapQ : Q.map φ = Q := by
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hfun : (fun σ : G ↦ Polynomial.X - Polynomial.C (φ (MvPolynomial.rename σ f))) =
          fun σ : G ↦ Polynomial.X - Polynomial.C (MvPolynomial.rename (τ * σ) f) :=
        funext fun σ ↦ by
        change Polynomial.X - Polynomial.C (MvPolynomial.rename τ (MvPolynomial.rename σ f)) = _
        rw [MvPolynomial.rename_rename, Equiv.Perm.coe_mul]
      rw [hfun]
      exact Equiv.prod_comp (Equiv.mulLeft τ)
        (fun σ : G ↦ Polynomial.X - Polynomial.C (MvPolynomial.rename σ f))
    have hmapD : D.map φ = D := by
      rw [Polynomial.map_sub, hmapQ, Polynomial.map_pow, Polynomial.map_X]
    have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff i) hmapD
    rwa [Polynomial.coeff_map] at hcoeff
  have hD_memI : ∀ i : ℕ, D.coeff i ∈ I := fun i ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map]
    have hmod : Q.map (Ideal.Quotient.mk I) =
        (Polynomial.X : Polynomial (R ⧸ I)) ^ Fintype.card G := by
      simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hzero : ∀ σ : G, Ideal.Quotient.mk I (MvPolynomial.rename σ f) = 0 := fun σ ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (hI σ hf)
      simp [hzero, Finset.prod_const, Finset.card_univ]
    simp [D, Polynomial.map_sub, hmod]
  have hf_pow : f ^ Fintype.card G ∈ Ideal.span T₀ := by
    have hev : f ^ Fintype.card G = -D.eval f := by simp [D, Polynomial.eval_sub, hQ_eval]
    rw [hev, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine neg_mem (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ ?_)
    exact Ideal.subset_span ⟨hD_memI i, fun τ ↦ hD_symm i τ⟩
  have hzero_pow : (MvPolynomial.aeval x f) ^ Fintype.card G = 0 := by
    rw [← map_pow]; exact MvPolynomial.mem_zeroLocus_iff.mp hx _ hf_pow
  exact (pow_eq_zero_iff Fintype.card_ne_zero).mp hzero_pow

/-- **Ambient Claim** (lines 418–448): over a characteristic-zero field `k`, any Zariski-closed
subset `Z` of `Fin n → k` symmetric under permutations and invariant under nonzero scaling and
uniform translation is the zero locus of symmetric, homogeneous, translation-invariant
polynomials. -/
theorem exists_symm_homog_transInv_zeroLocus_of_isClosed {k : Type*} [Field k] [CharZero k]
    {n : ℕ} {Z : Set (Fin n → k)}
    (hZ : @IsClosed (Fin n → k) (affineZariskiTopology k (Fin n)) Z)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)), ∀ a ∈ Z, (a ∘ σ) ∈ Z)
    (hscale : ∀ (s : k), s ≠ 0 → ∀ a ∈ Z, s • a ∈ Z)
    (htrans : ∀ (t : k), ∀ a ∈ Z, (fun i ↦ a i + t) ∈ Z) :
    ∃ S : Set (MvPolynomial (Fin n) k),
      (∀ p ∈ S, p.IsSymmetric ∧ (∃ d : ℕ, p.IsHomogeneous d) ∧ p.IsTranslationInvariant) ∧
        Z = MvPolynomial.zeroLocus k (Ideal.span S) := by
  let I : Ideal (MvPolynomial (Fin n) k) := MvPolynomial.vanishingIdeal k Z
  have hZ_eq : Z = MvPolynomial.zeroLocus k I := by
    rw [← MvPolynomial.zariskiClosure_apply]
    exact (isClosed_affineZariski_iff_zariskiClosure.mp hZ).symm
  have hI_sym : ∀ (σ : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) k},
      f ∈ I → MvPolynomial.rename σ f ∈ I := fun σ f hf a ha ↦ by
    rw [aeval_self_eq_eval, MvPolynomial.eval_rename, ← aeval_self_eq_eval]
    exact hf (a ∘ σ) (hsym σ a ha)
  let T₀ : Set (MvPolynomial (Fin n) k) := {f | f ∈ I ∧ f.IsSymmetric}
  have hZ_T₀ : Z = MvPolynomial.zeroLocus k (Ideal.span T₀) :=
    hZ_eq.trans (zeroLocus_eq_zeroLocus_span_isSymmetric I hI_sym)
  let T₁ : Set (MvPolynomial (Fin n) k) :=
    {p | ∃ h ∈ T₀, ∃ d : ℕ, p = MvPolynomial.homogeneousComponent d h}
  have hT₁_props : ∀ p ∈ T₁, p.IsSymmetric ∧ ∃ d : ℕ, p.IsHomogeneous d := by
    rintro p ⟨h, hh, d, rfl⟩
    exact ⟨fun σ ↦ by rw [MvPolynomial.rename_homogeneousComponent, hh.2 σ],
      d, MvPolynomial.homogeneousComponent_isHomogeneous d h⟩
  have hZ_T₁ : Z = MvPolynomial.zeroLocus k (Ideal.span T₁) := by
    ext a
    refine ⟨fun ha ↦ mem_zeroLocus_span_iff.mpr ?_, fun ha ↦ ?_⟩
    · rintro p ⟨h, hh, d, rfl⟩
      have hQ0 : scaleEvalPoly h a = 0 := Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.finite_singleton (0 : k)).infinite_compl.mono fun s hs ↦ by
          rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_scaleEvalPoly]
          exact mem_zeroLocus_span_iff.mp (hZ_T₀ ▸ hscale s hs a ha) h hh)
      rw [← coeff_scaleEvalPoly, hQ0, Polynomial.coeff_zero]
    · rw [hZ_T₀, mem_zeroLocus_span_iff]
      intro h hh
      rw [← MvPolynomial.sum_homogeneousComponent h, map_sum]
      exact Finset.sum_eq_zero fun d _ ↦ mem_zeroLocus_span_iff.mp ha _ ⟨h, hh, d, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨T₁, fun p hp ↦ ?_, hZ_T₁⟩
    obtain ⟨hps, hph⟩ := hT₁_props p hp
    exact ⟨hps, hph, by
      rw [MvPolynomial.eq_C_of_isEmpty p]; exact MvPolynomial.isTranslationInvariant_C _⟩
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let S : Set (MvPolynomial (Fin n) k) := MvPolynomial.centerEndo (Fin n) k '' T₁
    refine ⟨S, ?_, ?_⟩
    · rintro _ ⟨h, hh, rfl⟩
      obtain ⟨hhs, d, hhd⟩ := hT₁_props h hh
      exact ⟨hhs.centerEndo, ⟨d, hhd.centerEndo⟩, MvPolynomial.isTranslationInvariant_centerEndo h⟩
    · ext a
      let m : k := (Fintype.card (Fin n) : ℚ)⁻¹ • ∑ j : Fin n, a j
      have ha_iff : a ∈ Z ↔ (fun i ↦ a i - m) ∈ Z :=
        ⟨fun ha ↦ by simpa only [sub_eq_add_neg] using htrans (-m) a ha,
          fun ha' ↦ by simpa only [sub_add_cancel] using htrans m (fun i ↦ a i - m) ha'⟩
      rw [ha_iff, hZ_T₁, mem_zeroLocus_span_iff, mem_zeroLocus_span_iff]
      refine ⟨fun h p ⟨q, hq, hq_eq⟩ ↦ by rw [← hq_eq, MvPolynomial.eval_centerEndo]; exact h q hq,
        fun h q hq ↦ ?_⟩
      have hq' := h (MvPolynomial.centerEndo (Fin n) k q) ⟨q, hq, rfl⟩
      rwa [MvPolynomial.eval_centerEndo] at hq'

/-- **$D(f_n)$ Claim** (lines 418–448): over a characteristic-zero field `k`, any Zariski-closed
subset `C''` of `DistinctTuple k n` invariant under `Equiv.Perm (Fin n)` and `LinearPoly k` is cut
out inside `DistinctTuple k n` by symmetric, homogeneous, translation-invariant polynomials. -/
theorem exists_symm_homog_transInv_zeroLocus_distinctTuple {k : Type*} [Field k] [CharZero k]
    {n : ℕ} {C'' : Set (DistinctTuple k n)} (hC'' : IsClosed C'')
    (hsym : ∀ (σ : Equiv.Perm (Fin n)), ∀ a ∈ C'', σ • a ∈ C'')
    (hlin : ∀ (L : LinearPoly k), ∀ a ∈ C'', L • a ∈ C'') :
    ∃ S : Set (MvPolynomial (Fin n) k),
      (∀ p ∈ S, p.IsSymmetric ∧ (∃ d : ℕ, p.IsHomogeneous d) ∧ p.IsTranslationInvariant) ∧
        C'' = {a : DistinctTuple k n | ∀ p ∈ S, MvPolynomial.eval a.1 p = 0} := by
  let proj : DistinctTuple k n → (Fin n → k) := fun a ↦ a.1
  let U : Set (Fin n → k) := proj '' C''
  let Z : Set (Fin n → k) := MvPolynomial.zariskiClosure k U
  have hZ_closed : @IsClosed (Fin n → k) (affineZariskiTopology k (Fin n)) Z := by
    rw [isClosed_affineZariski_iff_zariskiClosure]
    exact (MvPolynomial.zariskiClosure k).idempotent U
  have hC''_eq : C'' = proj ⁻¹' Z := by
    have hC''_ind : @IsClosed (DistinctTuple k n)
        (TopologicalSpace.induced proj (affineZariskiTopology k (Fin n))) C'' := hC''
    rw [@isClosed_induced_iff (DistinctTuple k n) (Fin n → k)
      (affineZariskiTopology k (Fin n))] at hC''_ind
    obtain ⟨W, hW_closed, hW_eq⟩ := hC''_ind
    refine Subset.antisymm (fun a ha ↦ (MvPolynomial.zariskiClosure k).le_closure U ⟨a, ha, rfl⟩)
      fun a ha ↦ ?_
    have hUZ : U ⊆ W := by rintro _ ⟨b, hb, rfl⟩; rw [← hW_eq] at hb; exact hb
    have hZW : Z ⊆ W := by
      rw [← isClosed_affineZariski_iff_zariskiClosure.mp hW_closed]
      exact (MvPolynomial.zariskiClosure k).monotone hUZ
    rw [← hW_eq]; exact hZW ha
  have hZ_sym : ∀ (σ : Equiv.Perm (Fin n)), ∀ a ∈ Z, (a ∘ σ) ∈ Z := fun σ a ha ↦ by
    rw [MvPolynomial.mem_zariskiClosure_iff] at ha ⊢
    intro p hp
    rw [aeval_self_eq_eval, ← MvPolynomial.eval_rename, ← aeval_self_eq_eval]
    refine ha (MvPolynomial.rename σ p) ?_
    rintro _ ⟨b, hb, rfl⟩
    rw [aeval_self_eq_eval, MvPolynomial.eval_rename, ← aeval_self_eq_eval]
    refine hp _ ⟨σ.symm • b, hsym σ.symm b hb, ?_⟩
    change (σ.symm • b).1 = b.1 ∘ σ
    rw [DistinctTuple.coe_smul_perm, Equiv.symm_symm]
  have hZ_scale : ∀ (s : k), s ≠ 0 → ∀ a ∈ Z, s • a ∈ Z := fun s hs a ha ↦ by
    let L : LinearPoly k := ⟨s, 0, hs⟩
    rw [MvPolynomial.mem_zariskiClosure_iff] at ha ⊢
    intro p hp
    rw [aeval_self_eq_eval, ← eval_aeval_C_mul_X, ← aeval_self_eq_eval]
    refine ha _ ?_
    rintro _ ⟨b, hb, rfl⟩
    rw [aeval_self_eq_eval, eval_aeval_C_mul_X, ← aeval_self_eq_eval]
    exact hp _ ⟨L • b, hlin L b hb, funext fun i ↦ by simp [proj, L, LinearPoly.eval_def]⟩
  have hZ_trans : ∀ (t : k), ∀ a ∈ Z, (fun i ↦ a i + t) ∈ Z := fun t a ha ↦ by
    let L : LinearPoly k := ⟨1, t, one_ne_zero⟩
    rw [MvPolynomial.mem_zariskiClosure_iff] at ha ⊢
    intro p hp
    rw [aeval_self_eq_eval, ← MvPolynomial.eval_translateAlgHom, ← aeval_self_eq_eval]
    refine ha (MvPolynomial.translateAlgHom (Fin n) k t p) ?_
    rintro _ ⟨b, hb, rfl⟩
    rw [aeval_self_eq_eval, MvPolynomial.eval_translateAlgHom, ← aeval_self_eq_eval]
    exact hp _ ⟨L • b, hlin L b hb, funext fun i ↦ by simp [proj, L, LinearPoly.eval_def]⟩
  obtain ⟨S, hS_props, hZ_S⟩ :=
    exists_symm_homog_transInv_zeroLocus_of_isClosed hZ_closed hZ_sym hZ_scale hZ_trans
  refine ⟨S, hS_props, ?_⟩
  ext a; change a ∈ C'' ↔ ∀ p ∈ S, MvPolynomial.eval a.1 p = 0
  rw [hC''_eq]; change a.1 ∈ Z ↔ ∀ p ∈ S, MvPolynomial.eval a.1 p = 0
  rw [hZ_S, mem_zeroLocus_span_iff]

/-- **Proposition (1)** (line 405): for every $F \in \mathcal{A} = \Gamma(\Sigma_n)$, its zero set
$\{\Theta \in \Sigma_n \mid F(\Theta) = 0\}$ is closed in $\Sigma_n$. -/
theorem isClosed_sigmaFin_zeroSet {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (F : GammaSigmaFin k n) :
    IsClosed {Θ : SigmaFin k n | evalGammaSigmaFin F Θ = 0} := by
  rw [← (isQuotientMap_thetaCompMap k n).isClosed_preimage]
  obtain ⟨g, r, hF⟩ := exists_mkGammaDfn F.1
  let proj : DistinctTuple k n → (Fin n → k) := fun a ↦ a.1
  have hpre : thetaCompMap k n ⁻¹' {Θ : SigmaFin k n | evalGammaSigmaFin F Θ = 0} =
      proj ⁻¹' MvPolynomial.zeroLocus k (Ideal.span {g}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, evalGammaSigmaFin_thetaCompMap, hF,
      evalGammaDfn_mkGammaDfn, div_eq_zero_iff, pow_eq_zero_iff', a.eval_diffProdPoly_ne_zero,
      false_and, or_false, proj]
    rw [mem_zeroLocus_span_iff, Set.forall_mem_singleton]
  rw [hpre]
  exact @IsClosed.preimage (DistinctTuple k n) (Fin n → k) (distinctTupleTopology k n)
    (affineZariskiTopology k (Fin n)) proj
    (@continuous_induced_dom _ _ proj (affineZariskiTopology k (Fin n))) _
    (isClosed_affineZariski_zeroLocus _)

private theorem sigmaFin_zero_subsingleton (k : Type*) [Field k] :
    Subsingleton (SigmaFin k 0) where
  allEq Θ Ξ := by
    obtain ⟨A, hA, rfl⟩ := Θ.exists_rep; obtain ⟨B, hB, rfl⟩ := Ξ.exists_rep
    have hAe : A = ∅ := (Set.ncard_eq_zero (mem_finSubsetSet_iff.mp hA).1).mp
      (mem_finSubsetSet_iff.mp hA).2
    have hBe : B = ∅ := (Set.ncard_eq_zero (mem_finSubsetSet_iff.mp hB).1).mp
      (mem_finSubsetSet_iff.mp hB).2
    subst hAe hBe; rfl

/-- **Proposition (2)** (line 406): every closed subset $C \subseteq \Sigma_n$ is the common zero
set of some subset $\mathcal{B} \subseteq \mathcal{A} = \Gamma(\Sigma_n)$. -/
theorem exists_zeroSet_eq_of_isClosed_sigmaFin {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {C : Set (SigmaFin k n)} (hC : IsClosed C) :
    ∃ B : Set (GammaSigmaFin k n),
      C = {Θ : SigmaFin k n | ∀ F ∈ B, evalGammaSigmaFin F Θ = 0} := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hsub : Subsingleton (SigmaFin k n) := by
      interval_cases n
      · exact sigmaFin_zero_subsingleton k
      · exact sigmaFin_one_subsingleton k
    by_cases hCe : C = ∅
    · subst hCe; exact ⟨{1}, by ext Θ; simp⟩
    · obtain ⟨Θ₀, hΘ₀⟩ := Set.nonempty_iff_ne_empty.mpr hCe
      have hCu : C = Set.univ := Set.eq_univ_of_forall fun Θ ↦ hsub.elim Θ₀ Θ ▸ hΘ₀
      subst hCu; exact ⟨∅, by ext Θ; simp⟩
  · have hdeg_pos : n * (n - 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
    let C'' : Set (DistinctTuple k n) := thetaCompMap k n ⁻¹' C
    have hC''_closed : IsClosed C'' := hC.preimage (continuous_thetaCompMap k n)
    have hC''_sym : ∀ (σ : Equiv.Perm (Fin n)), ∀ a ∈ C'', σ • a ∈ C'' := fun σ a ha ↦ by
      change thetaCompMap k n (σ • a) ∈ C; rwa [thetaCompMap_smul_perm]
    have hC''_lin : ∀ (L : LinearPoly k), ∀ a ∈ C'', L • a ∈ C'' := fun L a ha ↦ by
      change thetaCompMap k n (L • a) ∈ C; rwa [thetaCompMap_smul_linearPoly]
    obtain ⟨S, hS_props, hC''_eq⟩ :=
      exists_symm_homog_transInv_zeroLocus_distinctTuple hC''_closed hC''_sym hC''_lin
    choose γ hγ using fun p : S ↦ (hS_props p.1 p.2).2.1
    let toGamma : S → GammaSigmaFin k n := fun p ↦
      ⟨mkGammaDfn (p.1 ^ (n * (n - 1))) (γ p), by
        rw [mkGammaDfn_mem_gammaSigmaFin_iff]
        refine ⟨(MvPolynomial.symmetricSubalgebra (Fin n) k).pow_mem (hS_props p.1 p.2).1 _,
          ?_, (hS_props p.1 p.2).2.2.pow _⟩
        rw [mul_comm (n * (n - 1)) (γ p)]
        exact (hγ p).pow (n * (n - 1))⟩
    refine ⟨Set.range toGamma, ?_⟩
    ext Θ; obtain ⟨a, rfl⟩ := thetaCompMap_surjective k n Θ
    have ha_mem : thetaCompMap k n a ∈ C ↔ a ∈ C'' := Iff.rfl
    rw [ha_mem, hC''_eq]
    simp only [Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      toGamma, evalGammaSigmaFin_thetaCompMap, evalGammaDfn_mkGammaDfn, map_pow, div_eq_zero_iff,
      pow_eq_zero_iff hdeg_pos]
    exact ⟨fun h p ↦ Or.inl (h p.1 p.2),
      fun h p hp ↦ (h ⟨p, hp⟩).resolve_right (pow_ne_zero (γ ⟨p, hp⟩) a.eval_diffProdPoly_ne_zero)⟩

end ZariskiQuotientProposition

/-! ### 6. Irreducibility, Noetherianity, Integral Domain, and $T_1$ Properties
(Corollary, lines 460–467) -/

section IrreducibilityAndVarietyProperties

/-- Over an infinite field `k`, `DistinctTupleSet k n` is Zariski irreducible in `Fin n → k`. -/
theorem isIrreducible_affineZariski_distinctTupleSet (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    @IsIrreducible (Fin n → k) (affineZariskiTopology k (Fin n)) (DistinctTupleSet k n) := by
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, vanishingIdeal_distinctTupleSet]
  exact Ideal.isPrime_bot

/-- Over an infinite field `k`, `DistinctTuple k n` ($D(f_n)$) is an irreducible space. -/
instance instIrreducibleSpaceDistinctTuple (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    IrreducibleSpace (DistinctTuple k n) :=
  @Subtype.irreducibleSpace (Fin n → k) (affineZariskiTopology k (Fin n))
    (DistinctTupleSet k n) (isIrreducible_affineZariski_distinctTupleSet k n)

/-- Over an infinite field `k`, `FinSubsetSet k n` ($\mathcal{P}_n$) is an irreducible space. -/
instance instIrreducibleSpaceFinSubsetSet (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    IrreducibleSpace (FinSubsetSet k n) := by
  rw [irreducibleSpace_def, Set.top_eq_univ,
    ← Set.image_univ_of_surjective (thetaMap_surjective k n)]
  exact (IrreducibleSpace.isIrreducible_univ (DistinctTuple k n)).image (thetaMap k n)
    (continuous_thetaMap k n).continuousOn

/-- **Corollary** (line 460): over an infinite field `k`, $\Sigma_n$ is an irreducible space. -/
instance instIrreducibleSpaceSigmaFin (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    IrreducibleSpace (SigmaFin k n) := by
  rw [irreducibleSpace_def, Set.top_eq_univ,
    ← Set.image_univ_of_surjective (thetaCompMap_surjective k n)]
  exact (IrreducibleSpace.isIrreducible_univ (DistinctTuple k n)).image (thetaCompMap k n)
    (continuous_thetaCompMap k n).continuousOn

/-- $\Gamma(\mathcal{P}_n)$ is an integral domain over every field `k`. -/
instance instIsDomainGammaFinSubset (k : Type*) [Field k] (n : ℕ) :
    IsDomain (GammaFinSubset k n) :=
  Function.Injective.isDomain (GammaFinSubset k n).val.toRingHom Subtype.val_injective

/-- $\mathcal{A} = \Gamma(\Sigma_n)$ is an integral domain over every field `k`. -/
instance instIsDomainGammaSigmaFin (k : Type*) [Field k] (n : ℕ) :
    IsDomain (GammaSigmaFin k n) :=
  Function.Injective.isDomain (GammaSigmaFin k n).val.toRingHom Subtype.val_injective

/-- `(Fin n → k, affineZariskiTopology k (Fin n))` is a Noetherian topological space. -/
theorem noetherianSpace_affineZariski (k : Type*) [Field k] (n : ℕ) :
    @NoetherianSpace (Fin n → k) (affineZariskiTopology k (Fin n)) := by
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  let φ : Opens (Fin n → k) → Ideal (MvPolynomial (Fin n) k) :=
    fun U ↦ MvPolynomial.vanishingIdeal k (U : Set (Fin n → k))ᶜ
  have hstrict : StrictMono φ := fun U₁ U₂ hlt ↦ by
    refine lt_of_le_of_ne
      (MvPolynomial.vanishingIdeal_anti_mono (Set.compl_subset_compl.mpr hlt.le)) fun heq ↦
        hlt.ne ?_
    have hcl₁ : MvPolynomial.zariskiClosure k (U₁ : Set (Fin n → k))ᶜ = (U₁ : Set (Fin n → k))ᶜ :=
      isClosed_affineZariski_iff_zariskiClosure.mp U₁.2.isClosed_compl
    have hcl₂ : MvPolynomial.zariskiClosure k (U₂ : Set (Fin n → k))ᶜ = (U₂ : Set (Fin n → k))ᶜ :=
      isClosed_affineZariski_iff_zariskiClosure.mp U₂.2.isClosed_compl
    have hcl_eq : (U₁ : Set (Fin n → k))ᶜ = (U₂ : Set (Fin n → k))ᶜ := by
      rw [← hcl₁, ← hcl₂, MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply]
      exact congrArg (MvPolynomial.zeroLocus k) heq
    exact SetLike.ext' (compl_injective hcl_eq)
  exact StrictMono.wellFoundedGT hstrict

/-- `DistinctTuple k n` ($D(f_n)$) is a Noetherian topological space. -/
instance instNoetherianSpaceDistinctTuple (k : Type*) [Field k] (n : ℕ) :
    NoetherianSpace (DistinctTuple k n) :=
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have _ : NoetherianSpace (Fin n → k) := noetherianSpace_affineZariski k n
  NoetherianSpace.set (DistinctTupleSet k n)

/-- `FinSubsetSet k n` ($\mathcal{P}_n$) is a Noetherian topological space. -/
instance instNoetherianSpaceFinSubsetSet (k : Type*) [Field k] (n : ℕ) :
    NoetherianSpace (FinSubsetSet k n) :=
  noetherianSpace_of_surjective (thetaMap k n) (continuous_thetaMap k n)
    (thetaMap_surjective k n)

/-- `SigmaFin k n` ($\Sigma_n$) is a Noetherian topological space. -/
instance instNoetherianSpaceSigmaFin (k : Type*) [Field k] (n : ℕ) :
    NoetherianSpace (SigmaFin k n) :=
  noetherianSpace_of_surjective (thetaCompMap k n) (continuous_thetaCompMap k n)
    (thetaCompMap_surjective k n)

/-- Points of `FinSubsetSet k n` are closed (`T1Space`). -/
instance instT1SpaceFinSubsetSet (k : Type*) [Field k] (n : ℕ) :
    T1Space (FinSubsetSet k n) := by
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have _ : T1Space (Fin n → k) := t1Space_affineZariski
  have _ : T1Space (DistinctTuple k n) := Subtype.t1Space
  refine ⟨fun A ↦ ?_⟩
  rw [← (isQuotientMap_thetaMap k n).isClosed_preimage]
  obtain ⟨a, rfl⟩ := thetaMap_surjective k n A
  have hfib : thetaMap k n ⁻¹' {thetaMap k n a} = ⋃ σ : Equiv.Perm (Fin n), {σ • a} := by
    ext b; rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, thetaMap_eq_iff_exists_smul]
    simp [eq_comm]
  rw [hfib]
  exact isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton

/-- Over an algebraically closed field of characteristic zero, points of `SigmaFin k n` are closed
(`T1Space`). -/
instance instT1SpaceSigmaFin (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) :
    T1Space (SigmaFin k n) := by
  refine ⟨fun Θ ↦ ?_⟩
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hsub : Subsingleton (SigmaFin k n) := by
      interval_cases n
      · exact sigmaFin_zero_subsingleton k
      · exact sigmaFin_one_subsingleton k
    have heq : ({Θ} : Set (SigmaFin k n)) = Set.univ :=
      Set.eq_univ_of_forall fun Ξ ↦ Set.mem_singleton_iff.mpr (hsub.elim Ξ Θ)
    rw [heq]; exact isClosed_univ
  · rw [← (isQuotientMap_thetaCompMap k n).isClosed_preimage]
    obtain ⟨b, rfl⟩ := thetaCompMap_surjective k n Θ
    let plane : Equiv.Perm (Fin n) → Submodule k (Fin n → k) :=
      fun σ ↦ Submodule.span k {fun _ ↦ 1, b.1 ∘ σ}
    let W : Set (Fin n → k) := ⋃ σ : Equiv.Perm (Fin n), (plane σ : Set (Fin n → k))
    have hW_closed : @IsClosed (Fin n → k) (affineZariskiTopology k (Fin n)) W :=
      @isClosed_iUnion_of_finite (Fin n → k) (Equiv.Perm (Fin n))
        (affineZariskiTopology k (Fin n)) _ _ fun σ ↦ isClosed_affineZariski_submodule (plane σ)
    let proj : DistinctTuple k n → (Fin n → k) := fun a ↦ a.1
    have hfib : thetaCompMap k n ⁻¹' {thetaCompMap k n b} = proj ⁻¹' W := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, W, Set.mem_iUnion, SetLike.mem_coe,
        plane, Submodule.mem_span_pair, proj]
      refine ⟨fun hxb ↦ ?_, fun ⟨σ, c', c, hc⟩ ↦ ?_⟩
      · obtain ⟨L, σ, hEq⟩ := thetaCompMap_eq_iff.mp hxb.symm
        refine ⟨σ.symm, L.const, L.coeff, funext fun i ↦ ?_⟩
        have hi := congrArg (fun z : DistinctTuple k n ↦ z.1 i) hEq
        simpa only [DistinctTuple.smul_perm_apply, DistinctTuple.smul_linearPoly_apply,
          LinearPoly.eval_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
          Function.comp_apply, add_comm] using hi.symm
      · have hc0 : c ≠ 0 := fun hc0 ↦ by
          subst hc0
          have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
          have hx0 := congrFun hc ⟨0, by omega⟩
          have hx1 := congrFun hc ⟨1, by omega⟩
          simp only [zero_smul, add_zero, Pi.smul_apply, smul_eq_mul, mul_one] at hx0 hx1
          exact h01 (x.injective (hx0.symm.trans hx1))
        let L : LinearPoly k := ⟨c, c', hc0⟩
        refine (thetaCompMap_eq_iff.mpr ⟨L, σ.symm, DistinctTuple.ext (funext fun i ↦ ?_)⟩).symm
        have hi := congrFun hc i
        simpa only [DistinctTuple.smul_perm_apply, Equiv.symm_symm,
          DistinctTuple.smul_linearPoly_apply, LinearPoly.eval_def, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_one, Function.comp_apply, add_comm] using hi.symm
    rw [hfib]
    exact @IsClosed.preimage (DistinctTuple k n) (Fin n → k) (distinctTupleTopology k n)
      (affineZariskiTopology k (Fin n)) proj
      (@continuous_induced_dom _ _ proj (affineZariskiTopology k (Fin n))) _ hW_closed

end IrreducibilityAndVarietyProperties

end Papers.arxiv_2301_12771
