module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.Variety.AffineDimension
public import Papers.arxiv_2301_12771.Exceptional
public import Papers.arxiv_2301_12771.SigmaVariety

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Normalized Open Locus $D(S_n)$ and Krull Dimension of $\Sigma_n$

This module formalizes the normalized open locus $D(S_n)$, the commutative diagram of quotient
morphisms between $D(f_n)$, $\mathcal{P}_n$, $D(S_n)$, and $\Sigma_n$, and the topological Krull
dimension of polynomial bireducibility classes and of $\Sigma_n$ (together with the preimage
dimension shift formula along $\theta' \circ \theta$) from Riccardo Camerlo and Carla Massaza,
*Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`, lines 544–555, 611–663, and 1093–1097), proved under
standard Lean axioms.

## Main declarations

- **Normalized open locus $D(S_n)$ and diagram morphisms**: `snPoly`, `LambdaOpenSet`,
  `LambdaTuple`, `etaMap`, `continuous_etaMap`, `xiMap`, `continuous_xiMap`, `etaMap_comp_xiMap`,
  `etaMap_surjective`, `image_preimage_etaMap_singleton`, `etaPrimeMap`,
  `etaPrimeMap_comp_etaMap`, `ncard_preimage_etaPrimeMap`, `isQuotientMap_etaPrimeMap`,
  `isClosed_sigmaFin_iff_preimage_etaPrimeMap`.
- **Finite-group quotient Krull dimension and dimension of $\Sigma_n$**:
  `isClosedMap_of_finite_mulAction`, `topologicalKrullDim_quotient_of_finite_mulAction`,
  `isClosed_polyBireducibleClass_finSubsetSet`,
  `topologicalKrullDim_polyBireducibleClass_finSubsetSet`,
  `topologicalKrullDim_eq_preimage_etaPrimeMap`, `topologicalKrullDim_sigmaFin`,
  `topologicalKrullDim_preimage_thetaCompMap`,
  `topologicalKrullDim_preimage_thetaCompMap_of_isClosed`,
  `topologicalKrullDim_sigmaFin_of_preimage_thetaCompMap`,
  `topologicalKrullDim_sigmaFin_of_isClosed_preimage_thetaCompMap`.

## Source correspondence

- `\label{02102022}` (lines 544–555): `isClosed_polyBireducibleClass_finSubsetSet`,
  `topologicalKrullDim_polyBireducibleClass_finSubsetSet`, `topologicalKrullDim_sigmaFin`.
- `\label{deflambda}`–`\label{pointszerone}` (lines 611–663): `snPoly`, `LambdaOpenSet`,
  `LambdaTuple`, `etaMap`, `continuous_etaMap`, `xiMap`, `continuous_xiMap`, `etaMap_comp_xiMap`,
  `etaMap_surjective`, `image_preimage_etaMap_singleton`, `etaPrimeMap`,
  `etaPrimeMap_comp_etaMap`, `ncard_preimage_etaPrimeMap`, `isQuotientMap_etaPrimeMap`,
  `isClosed_sigmaFin_iff_preimage_etaPrimeMap`.
- `\label{13082022}` (lines 1093–1097): `topologicalKrullDim_preimage_thetaCompMap`,
  `topologicalKrullDim_preimage_thetaCompMap_of_isClosed`,
  `topologicalKrullDim_sigmaFin_of_preimage_thetaCompMap`,
  `topologicalKrullDim_sigmaFin_of_isClosed_preimage_thetaCompMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Order Polynomial Set TopologicalSpace Topology

/-! ### 1. Normalized open locus $D(S_n)$ and morphisms $\eta, \xi, \eta'$ -/

section LambdaOpenAndDiagram

/-- Defining polynomial
$S_n(\Lambda_3, \dots, \Lambda_n) = \prod_h \Lambda_h(\Lambda_h - 1) \cdot
\prod_{h < h'} (\Lambda_h - \Lambda_{h'})$ on `Fin (n - 2)`. -/
noncomputable def snPoly (k : Type*) [CommRing k] (n : ℕ) : MvPolynomial (Fin (n - 2)) k :=
  (∏ h : Fin (n - 2), MvPolynomial.X h * (MvPolynomial.X h - 1)) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (n - 2) × Fin (n - 2) ↦ p.1 < p.2),
      (MvPolynomial.X p.1 - MvPolynomial.X p.2)

theorem snPoly_def (k : Type*) [CommRing k] (n : ℕ) :
    snPoly k n = (∏ h : Fin (n - 2), MvPolynomial.X h * (MvPolynomial.X h - 1)) *
      ∏ p ∈ Finset.univ.filter (fun p : Fin (n - 2) × Fin (n - 2) ↦ p.1 < p.2),
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) := rfl

/-- `snPoly k n` evaluates to a nonzero scalar at `v` iff `v` avoids `0, 1` and is injective. -/
theorem eval_snPoly_ne_zero_iff {k : Type*} [Field k] {n : ℕ} {v : Fin (n - 2) → k} :
    MvPolynomial.eval v (snPoly k n) ≠ 0 ↔
      (∀ h : Fin (n - 2), v h ≠ 0 ∧ v h ≠ 1) ∧ Function.Injective v := by
  rw [snPoly_def, map_mul, mul_ne_zero_iff, map_prod, map_prod, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  refine ⟨fun ⟨h01, hdiff⟩ ↦ ⟨fun h ↦ ?_, fun i j hij ↦ ?_⟩,
    fun ⟨h01, hinj⟩ ↦ ⟨fun h _ ↦ ?_, fun p hp ↦ ?_⟩⟩
  · have hh := h01 h (Finset.mem_univ h)
    rwa [map_mul, map_sub, MvPolynomial.eval_X, map_one, mul_ne_zero_iff, sub_ne_zero] at hh
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hdiff (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) (by simp [hij])
    · exact hdiff (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) (by simp [hij])
  · rw [map_mul, map_sub, MvPolynomial.eval_X, map_one, mul_ne_zero_iff, sub_ne_zero]; exact h01 h
  · rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, sub_ne_zero]
    exact fun heq ↦ (Finset.mem_filter.mp hp).2.ne (hinj heq)

/-- Over any field `k`, `snPoly k n` is nonzero. -/
theorem snPoly_ne_zero (k : Type*) [Field k] (n : ℕ) : snPoly k n ≠ 0 := by
  rw [snPoly_def, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  refine ⟨fun h _ ↦ mul_ne_zero (MvPolynomial.X_ne_zero h) fun h1 ↦ ?_, fun p hp hsub ↦ ?_⟩
  · simpa using congrArg (MvPolynomial.eval (fun _ : Fin (n - 2) ↦ (0 : k))) h1
  · exact (Finset.mem_filter.mp hp).2.ne (MvPolynomial.X_injective (sub_eq_zero.mp hsub))

/-- The standard Zariski-open subset $D(S_n) \subseteq k^{n-2}$ (`\eqref{eqlambdah}`). -/
def LambdaOpenSet (k : Type*) [Field k] (n : ℕ) : Set (Fin (n - 2) → k) :=
  {v : Fin (n - 2) → k | MvPolynomial.eval v (snPoly k n) ≠ 0}

theorem lambdaOpenSet_def (k : Type*) [Field k] (n : ℕ) :
    LambdaOpenSet k n = {v : Fin (n - 2) → k | MvPolynomial.eval v (snPoly k n) ≠ 0} := rfl

@[simp, grind =]
theorem mem_lambdaOpenSet_iff {k : Type*} [Field k] {n : ℕ} {v : Fin (n - 2) → k} :
    v ∈ LambdaOpenSet k n ↔
      (∀ h : Fin (n - 2), v h ≠ 0 ∧ v h ≠ 1) ∧ Function.Injective v := eval_snPoly_ne_zero_iff

/-- `LambdaOpenSet k n` is open in `affineZariskiTopology k (Fin (n - 2))`. -/
theorem isOpen_affineZariski_lambdaOpenSet (k : Type*) [Field k] (n : ℕ) :
    @IsOpen (Fin (n - 2) → k) (affineZariskiTopology k (Fin (n - 2))) (LambdaOpenSet k n) := by
  convert isOpen_affineZariski_basicOpen (snPoly k n) using 1
  ext v; simp [lambdaOpenSet_def, MvPolynomial.aeval_def, MvPolynomial.eval_eq]

/-- Over an infinite field `k`, `LambdaOpenSet k n` is nonempty for every `n : ℕ`. -/
theorem lambdaOpenSet_nonempty (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    (LambdaOpenSet k n).Nonempty := by
  have _ : Infinite ↥(({0, 1} : Set k)ᶜ) :=
    (((Set.finite_singleton (1 : k)).insert 0).infinite_compl).to_subtype
  let e := Infinite.natEmbedding ↥(({0, 1} : Set k)ᶜ)
  refine ⟨fun h ↦ (e h.1).1, mem_lambdaOpenSet_iff.mpr ⟨fun h ↦ ?_,
    fun _ _ hij ↦ Fin.ext (e.injective (Subtype.ext hij))⟩⟩
  have hp : (e h.1).1 ∉ ({0, 1} : Set k) := (e h.1).2
  simpa [not_or] using hp

/-- The variety $D(S_n)$ of normalized distinct tuples in `Fin (n - 2) → k`. -/
def LambdaTuple (k : Type*) [Field k] (n : ℕ) : Type _ :=
  {v : Fin (n - 2) → k // v ∈ LambdaOpenSet k n}

theorem lambdaTuple_def (k : Type*) [Field k] (n : ℕ) :
    LambdaTuple k n = {v : Fin (n - 2) → k // v ∈ LambdaOpenSet k n} := rfl

/-- Subspace Zariski topology on `LambdaTuple k n` induced from `affineZariskiTopology`. -/
@[instance_reducible]
def lambdaTupleTopology (k : Type*) [Field k] (n : ℕ) : TopologicalSpace (LambdaTuple k n) :=
  @instTopologicalSpaceSubtype (Fin (n - 2) → k) (· ∈ LambdaOpenSet k n)
    (affineZariskiTopology k (Fin (n - 2)))

/-- Subspace Zariski topology instance on `LambdaTuple k n`. -/
instance instTopologicalSpaceLambdaTuple (k : Type*) [Field k] (n : ℕ) :
    TopologicalSpace (LambdaTuple k n) := lambdaTupleTopology k n

/-- `LambdaTuple k n` is a Noetherian topological space. -/
instance instNoetherianSpaceLambdaTuple (k : Type*) [Field k] (n : ℕ) :
    NoetherianSpace (LambdaTuple k n) :=
  let _ : TopologicalSpace (Fin (n - 2) → k) := affineZariskiTopology k (Fin (n - 2))
  NoetherianSpace.set (LambdaOpenSet k n)

namespace LambdaTuple

/-- Constructor for `LambdaTuple k n`. -/
def mk {k : Type*} [Field k] {n : ℕ} (v : Fin (n - 2) → k) (hv : v ∈ LambdaOpenSet k n) :
    LambdaTuple k n := ⟨v, hv⟩

@[simp, grind =]
theorem val_mk {k : Type*} [Field k] {n : ℕ} (v : Fin (n - 2) → k) (hv : v ∈ LambdaOpenSet k n) :
    (mk v hv).1 = v := rfl

@[ext]
theorem ext {k : Type*} [Field k] {n : ℕ} {u v : LambdaTuple k n} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

instance {k : Type*} [Field k] [Infinite k] {n : ℕ} : Nonempty (LambdaTuple k n) :=
  (lambdaOpenSet_nonempty k n).to_subtype

end LambdaTuple

private lemma continuous_eval_div_affineZariski {k X σ τ : Type*} [Field k]
    [TopologicalSpace X] {φ : X → (σ → k)}
    (hφ : @Continuous X (σ → k) _ (affineZariskiTopology k σ) φ)
    (num : τ → MvPolynomial σ k) (den : MvPolynomial σ k)
    (hden : ∀ x : X, MvPolynomial.eval (φ x) den ≠ 0) :
    @Continuous X (τ → k) _ (affineZariskiTopology k τ)
      (fun x i ↦ MvPolynomial.eval (φ x) (num i) / MvPolynomial.eval (φ x) den) := by
  classical
  let _ : TopologicalSpace (σ → k) := affineZariskiTopology k σ
  let _ : TopologicalSpace (τ → k) := affineZariskiTopology k τ
  let f : X → (τ → k) := fun x i ↦ MvPolynomial.eval (φ x) (num i) / MvPolynomial.eval (φ x) den
  rw [continuous_iff_isClosed]; intro S hS
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.mp hS
  have hpreI : f ⁻¹' MvPolynomial.zeroLocus k I =
      ⋂ p ∈ (I : Set (MvPolynomial τ k)), {x : X | MvPolynomial.eval (f x) p = 0} := by
    ext x; simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_def, MvPolynomial.eval_eq]
  rw [hpreI]; refine isClosed_biInter fun p _ ↦ ?_
  let q : MvPolynomial σ k := ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
    den ^ (p.totalDegree - m.sum fun _ e ↦ e) * ∏ i ∈ m.support, num i ^ m i
  have hq_eval (x : X) : MvPolynomial.eval (φ x) q =
      MvPolynomial.eval (φ x) den ^ p.totalDegree * MvPolynomial.eval (f x) p := by
    set δ := MvPolynomial.eval (φ x) den
    have hnum_eq (i : τ) : MvPolynomial.eval (φ x) (num i) = δ * f x i :=
      (mul_div_cancel₀ _ (hden x)).symm
    conv_rhs => rw [MvPolynomial.eval_eq, Finset.mul_sum]
    simp only [q, map_sum, map_mul, MvPolynomial.eval_C, map_pow, map_prod]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hprod : (∏ i ∈ m.support, MvPolynomial.eval (φ x) (num i) ^ m i) =
        δ ^ (m.sum fun _ e ↦ e) * ∏ i ∈ m.support, f x i ^ m i := by
      simp only [hnum_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finsupp.sum]
    rw [hprod, show p.coeff m * δ ^ (p.totalDegree - m.sum fun _ e ↦ e) *
        (δ ^ (m.sum fun _ e ↦ e) * ∏ i ∈ m.support, f x i ^ m i) =
        (δ ^ (p.totalDegree - m.sum fun _ e ↦ e) * δ ^ (m.sum fun _ e ↦ e)) *
          (p.coeff m * ∏ i ∈ m.support, f x i ^ m i) by ring,
      ← pow_add, Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm)]
  have hset : {x : X | MvPolynomial.eval (f x) p = 0} =
      φ ⁻¹' MvPolynomial.zeroLocus k (Ideal.span {q}) := by
    ext x
    have haev : MvPolynomial.aeval (φ x) q = MvPolynomial.eval (φ x) q := by
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add r s hr hs => rw [map_add, map_add, hr, hs]
      | mul_X r i hr => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hr]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, MvPolynomial.zeroLocus_span,
      Set.mem_singleton_iff, forall_eq, haev, hq_eval x, mul_eq_zero]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (pow_ne_zero _ (hden x))⟩
  rw [hset]; exact (isClosed_affineZariski_zeroLocus _).preimage hφ

/-- Normalization morphism $\eta : D(f_n) \to D(S_n)$ (`\eqref{deflambda}`, line 624). -/
def etaMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (b : DistinctTuple k n) :
    LambdaTuple k n :=
  ⟨fun h ↦ lambdaCoord hn b.1 ⟨h.1 + 2, by omega⟩, by
    have hmem := mem_lambdaOpen_of_injective hn b.injective
    refine mem_lambdaOpenSet_iff.mpr
      ⟨fun h ↦ hmem.1 ⟨h.1 + 2, by omega⟩ (Nat.le_add_left 2 h.1), fun h₁ h₂ heq ↦ ?_⟩
    by_contra hne
    exact hmem.2 ⟨h₁.1 + 2, by omega⟩ ⟨h₂.1 + 2, by omega⟩
      (Nat.le_add_left 2 h₁.1) (Nat.le_add_left 2 h₂.1)
      (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h))) heq⟩

theorem etaMap_def {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (b : DistinctTuple k n) :
    (etaMap hn b).1 = fun h ↦ lambdaCoord hn b.1 ⟨h.1 + 2, by omega⟩ := rfl

@[simp, grind =]
theorem coe_etaMap_apply {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (b : DistinctTuple k n) (h : Fin (n - 2)) :
    (etaMap hn b).1 h = lambdaCoord hn b.1 ⟨h.1 + 2, by omega⟩ := rfl

@[simp, grind =]
theorem etaMap_smul_linearPoly {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (L : LinearPoly k) (b : DistinctTuple k n) :
    etaMap hn (L • b) = etaMap hn b :=
  LambdaTuple.ext (funext fun h ↦ lambdaCoord_linearPoly hn L b.1 ⟨h.1 + 2, by omega⟩)

/-- `etaMap hn` is Zariski-continuous (`DistinctTuple k n → LambdaTuple k n`). -/
theorem continuous_etaMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    Continuous (etaMap (k := k) hn) := by
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  let _ : TopologicalSpace (Fin (n - 2) → k) := affineZariskiTopology k (Fin (n - 2))
  let den : MvPolynomial (Fin n) k := MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.X ⟨1, by omega⟩
  let num : Fin (n - 2) → MvPolynomial (Fin n) k :=
    fun h ↦ MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.X ⟨h.1 + 2, by omega⟩
  have hden : ∀ b : DistinctTuple k n, MvPolynomial.eval b.1 den ≠ 0 := fun b ↦ by
    simp only [den, map_sub, MvPolynomial.eval_X, sub_ne_zero]
    exact b.injective.ne (by simp [Fin.ext_iff])
  have hcont := continuous_eval_div_affineZariski
    (continuous_subtype_val : Continuous (fun b : DistinctTuple k n ↦ b.1)) num den hden
  have heq : (fun b : DistinctTuple k n ↦ (etaMap hn b).1) =
      fun b h ↦ MvPolynomial.eval b.1 (num h) / MvPolynomial.eval b.1 den := by
    ext b h; simp [num, den, lambdaCoord_def]
  refine Continuous.subtype_mk ?_ fun b ↦ (etaMap hn b).2
  rwa [heq]

private noncomputable def xiPoly (k : Type*) [CommRing k] (n : ℕ) (j : Fin n) :
    MvPolynomial (Fin (n - 2)) k :=
  if hj0 : j.1 = 0 then 0 else if hj1 : j.1 = 1 then 1 else MvPolynomial.X ⟨j.1 - 2, by omega⟩

/-- Right-inverse morphism $\xi : D(S_n) \to D(f_n)$ sending
$(\lambda_3, \dots, \lambda_n) \mapsto (0, 1, \lambda_3, \dots, \lambda_n)$
(`\label{pointszerone}`(4), line 650). -/
def xiMap {k : Type*} [Field k] {n : ℕ} (v : LambdaTuple k n) :
    DistinctTuple k n :=
  ⟨fun j ↦ if hj0 : j.1 = 0 then 0 else if hj1 : j.1 = 1 then 1 else v.1 ⟨j.1 - 2, by omega⟩,
    DistinctTupleSet.mem_iff_injective.mpr fun i j hij ↦ by
      obtain ⟨hv01, hvinj⟩ := mem_lambdaOpenSet_iff.mp v.2
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      · by_cases hj1 : j.1 = 1
        · simp only [hi0, hj1, ↓reduceDIte] at hij; exact absurd hij zero_ne_one
        · simp only [hi0, hj0, hj1, ↓reduceDIte] at hij; exact absurd hij.symm (hv01 _).1
      · by_cases hi1 : i.1 = 1
        · simp only [hi1, hj0, ↓reduceDIte] at hij; exact absurd hij one_ne_zero
        · simp only [hi0, hi1, hj0, ↓reduceDIte] at hij; exact absurd hij (hv01 _).1
      · by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
        · exact Fin.ext (hi1.trans hj1.symm)
        · simp only [hi1, hj0, hj1, ↓reduceDIte] at hij; exact absurd hij.symm (hv01 _).2
        · simp only [hi0, hi1, hj1, ↓reduceDIte] at hij; exact absurd hij (hv01 _).2
        · simp only [hi0, hi1, hj0, hj1, ↓reduceDIte] at hij
          have hidx := congrArg Fin.val (hvinj hij); dsimp only at hidx; exact Fin.ext (by omega)⟩

theorem xiMap_def {k : Type*} [Field k] {n : ℕ} (v : LambdaTuple k n) (j : Fin n) :
    (xiMap v).1 j =
      if hj0 : j.1 = 0 then 0 else if hj1 : j.1 = 1 then 1 else v.1 ⟨j.1 - 2, by omega⟩ := rfl

private lemma aeval_xiPoly {k : Type*} [Field k] {n : ℕ}
    (v : LambdaTuple k n) (j : Fin n) :
    MvPolynomial.aeval v.1 (xiPoly k n j) = (xiMap v).1 j := by
  rw [xiMap_def]; dsimp only [xiPoly]; split_ifs <;> simp

@[simp, grind =]
theorem xiMap_zero {k : Type*} [Field k] {n : ℕ} {h0 : 0 < n} (v : LambdaTuple k n) :
    (xiMap v).1 ⟨0, h0⟩ = 0 := rfl

@[simp, grind =]
theorem xiMap_one {k : Type*} [Field k] {n : ℕ} {h1 : 1 < n} (v : LambdaTuple k n) :
    (xiMap v).1 ⟨1, h1⟩ = 1 := rfl

@[simp, grind =]
theorem xiMap_add_two {k : Type*} [Field k] {n : ℕ} (v : LambdaTuple k n)
    (h : Fin (n - 2)) : (xiMap v).1 ⟨h.1 + 2, by omega⟩ = v.1 h := by simp [xiMap_def]

/-- `xiMap` is Zariski-continuous (`LambdaTuple k n → DistinctTuple k n`). -/
theorem continuous_xiMap {k : Type*} [Field k] {n : ℕ} :
    Continuous (xiMap (k := k) (n := n)) := by
  let _ : TopologicalSpace (Fin (n - 2) → k) := affineZariskiTopology k (Fin (n - 2))
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have hpoly : Continuous (fun v : Fin (n - 2) → k ↦ fun j ↦ MvPolynomial.aeval v (xiPoly k n j)) :=
    continuous_polynomialMap_affineZariski (xiPoly k n)
  have heq : (fun v : LambdaTuple k n ↦ (xiMap v).1) =
      fun v j ↦ MvPolynomial.aeval v.1 (xiPoly k n j) := by
    ext v j; exact (aeval_xiPoly v j).symm
  refine Continuous.subtype_mk ?_ fun v ↦ (xiMap v).2
  rw [heq]
  exact hpoly.comp (continuous_subtype_val : Continuous (fun v : LambdaTuple k n ↦ v.1))

/-- `xiMap` is a right inverse to `etaMap hn` (`\label{pointszerone}`(4)). -/
@[simp, grind =]
theorem etaMap_xiMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (v : LambdaTuple k n) :
    etaMap hn (xiMap v) = v := by ext h; simp [lambdaCoord_def]

/-- Functional composition form of `etaMap_xiMap`. -/
theorem etaMap_comp_xiMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    etaMap (k := k) hn ∘ xiMap = id := funext (etaMap_xiMap hn)

/-- `etaMap hn` is surjective onto `LambdaTuple k n` (line 622). -/
theorem etaMap_surjective {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (etaMap (k := k) hn) := Function.LeftInverse.surjective (etaMap_xiMap hn)

/-- `xiMap` is injective for `2 ≤ n`. -/
theorem xiMap_injective {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (xiMap (k := k) (n := n)) := Function.LeftInverse.injective (etaMap_xiMap hn)

private lemma lambdaCoord_xiMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (v : LambdaTuple k n) : lambdaCoord hn (xiMap v).1 = (xiMap v).1 := by
  ext j; rcases eq_or_ne j.1 0 with hj0 | hj0
  · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj, lambdaCoord_zero, xiMap_zero]
  · rcases eq_or_ne j.1 1 with hj1 | hj1
    · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hj, lambdaCoord_one hn (by simp), xiMap_one]
    · have hj : j = ⟨(j.1 - 2) + 2, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel (by omega : 2 ≤ j.1)).symm
      rw [hj, xiMap_add_two v ⟨j.1 - 2, by omega⟩, lambdaCoord_def, xiMap_zero, xiMap_one,
        xiMap_add_two v ⟨j.1 - 2, by omega⟩]; ring

private lemma lambdaCoord_eq_of_etaMap_eq {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {a b : DistinctTuple k n} (h : etaMap hn a = etaMap hn b) :
    lambdaCoord hn a.1 = lambdaCoord hn b.1 := by
  ext j; rcases eq_or_ne j.1 0 with hj0 | hj0
  · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj, lambdaCoord_zero, lambdaCoord_zero]
  · rcases eq_or_ne j.1 1 with hj1 | hj1
    · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [hj, lambdaCoord_one hn (a.injective.ne h01), lambdaCoord_one hn (b.injective.ne h01)]
    · rw [show j = ⟨(j.1 - 2) + 2, by omega⟩ from
        Fin.ext (Nat.sub_add_cancel (by omega : 2 ≤ j.1)).symm]
      exact congrArg (fun u : LambdaTuple k n ↦ u.1 ⟨j.1 - 2, by omega⟩) h

/-- **Remark `\label{pointszerone}`(2)** (line 644): the fiber `(etaMap hn) ⁻¹' {v}` maps to the
characteristic plane through `(xiMap v).1` deprived of `diagLine k n`. -/
theorem image_preimage_etaMap_singleton {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (v : LambdaTuple k n) :
    Subtype.val '' (etaMap hn ⁻¹' {v}) =
      (charPlane (xiMap v).1 1 : Set (Fin n → k)) \ diagLine k n := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  ext x; simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe]
  constructor
  · rintro ⟨b_raw, hb_eq, rfl⟩
    let b : DistinctTuple k n := b_raw
    obtain rfl : etaMap hn b = v := hb_eq
    have hlam : lambdaCoord hn b.1 = lambdaCoord hn (xiMap (etaMap hn b)).1 :=
      lambdaCoord_eq_of_etaMap_eq hn (etaMap_xiMap hn _).symm
    have hplane : charPlane b.1 1 = charPlane (xiMap (etaMap hn b)).1 1 :=
      (charPlane_one_eq_iff_lambdaCoord_eq hn b.injective (xiMap _).injective).mpr hlam
    exact ⟨hplane ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl),
      fun hd ↦ h01 (b.injective ((mem_diagLine_iff_forall (by omega)).mp hd _ _))⟩
  · rintro ⟨hx, hx_not⟩
    have hx_inj := injective_of_mem_charPlane_sdiff_diagLine (xiMap v).injective hx hx_not
    let b_x : DistinctTuple k n :=
      DistinctTuple.mk x (DistinctTupleSet.mem_iff_injective.mpr hx_inj)
    refine ⟨b_x, ?_, rfl⟩
    change etaMap hn b_x = v
    refine LambdaTuple.ext (funext fun h ↦ ?_)
    rw [coe_etaMap_apply, DistinctTuple.val_mk, lambdaCoord_eq_of_mem_charPlane_one hn hx hx_not,
      lambdaCoord_xiMap hn v, xiMap_add_two]

/-- Quotient morphism $\eta' = \theta' \circ \theta \circ \xi : D(S_n) \to \Sigma_n$
(`\label{pointszerone}`(4), line 651). -/
def etaPrimeMap {k : Type*} [Field k] {n : ℕ} :
    LambdaTuple k n → SigmaFin k n := thetaCompMap k n ∘ xiMap

theorem etaPrimeMap_def {k : Type*} [Field k] {n : ℕ} :
    etaPrimeMap (k := k) (n := n) = thetaCompMap k n ∘ xiMap := rfl

@[simp, grind =]
theorem etaPrimeMap_apply {k : Type*} [Field k] {n : ℕ} (v : LambdaTuple k n) :
    etaPrimeMap v = thetaCompMap k n (xiMap v) := rfl

/-- `etaPrimeMap` is continuous. -/
theorem continuous_etaPrimeMap {k : Type*} [Field k] {n : ℕ} :
    Continuous (etaPrimeMap (k := k) (n := n)) :=
  (continuous_thetaCompMap k n).comp continuous_xiMap

private lemma exists_linearPoly_xiMap_etaMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (b : DistinctTuple k n) : ∃ L : LinearPoly k, L • b = xiMap (etaMap hn b) := by
  have hmem : b.1 ∈ (charPlane (xiMap (etaMap hn b)).1 1 : Set (Fin n → k)) \ diagLine k n := by
    rw [← image_preimage_etaMap_singleton hn (etaMap hn b)]; exact ⟨b, rfl, rfl⟩
  obtain ⟨L, hL⟩ := exists_linearPoly_of_mem_charPlane_sdiff_diagLine hmem.1 hmem.2
  exact ⟨L, DistinctTuple.ext (funext fun j ↦ by simpa using hL j)⟩

/-- Commutativity of diagram `\label{commdiag}` (pointwise form):
$\eta'(\eta(b)) = (\theta' \circ \theta)(b)$. -/
@[grind =]
theorem etaPrimeMap_etaMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (b : DistinctTuple k n) :
    etaPrimeMap (etaMap hn b) = thetaCompMap k n b := by
  obtain ⟨L, hL⟩ := exists_linearPoly_xiMap_etaMap hn b
  rw [etaPrimeMap_apply, ← hL, thetaCompMap_smul_linearPoly]

/-- **Commutative Diagram `\label{commdiag}`** (lines 651–655):
$\eta' \circ \eta = \theta' \circ \theta$. -/
theorem etaPrimeMap_comp_etaMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    etaPrimeMap (k := k) (n := n) ∘ etaMap hn = thetaCompMap k n := funext (etaPrimeMap_etaMap hn)

/-- `etaPrimeMap` is surjective onto `SigmaFin k n` for `2 ≤ n`. -/
theorem etaPrimeMap_surjective {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (etaPrimeMap (k := k) (n := n)) := fun Θ ↦ by
  obtain ⟨b, rfl⟩ := thetaCompMap_surjective k n Θ; exact ⟨etaMap hn b, etaPrimeMap_etaMap hn b⟩

/-- **Remark `\label{pointszerone}`(5)** (line 660): `F ⊆ SigmaFin k n` is closed iff
`etaPrimeMap ⁻¹' F` is closed in `LambdaTuple k n`. -/
theorem isClosed_sigmaFin_iff_preimage_etaPrimeMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {F : Set (SigmaFin k n)} : IsClosed F ↔ IsClosed (etaPrimeMap ⁻¹' F) := by
  refine ⟨fun hF ↦ hF.preimage continuous_etaPrimeMap, fun hpre ↦ ?_⟩
  rw [← (isQuotientMap_thetaCompMap k n).isClosed_preimage, ← etaPrimeMap_comp_etaMap hn,
    Set.preimage_comp]
  exact hpre.preimage (continuous_etaMap hn)

/-- **Remark `\label{pointszerone}`(5)** (quotient-map form, line 661): `etaPrimeMap` is a
topological quotient map from `LambdaTuple k n` onto `SigmaFin k n` for `2 ≤ n`. -/
theorem isQuotientMap_etaPrimeMap {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    Topology.IsQuotientMap (etaPrimeMap (k := k) (n := n)) := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩, etaPrimeMap_surjective hn⟩
  rw [← isClosed_compl_iff, isClosed_sigmaFin_iff_preimage_etaPrimeMap hn, Set.preimage_compl,
    isClosed_compl_iff]
  rfl

/-- **Remark `\label{pointszerone}`(4)** (fiber cardinality, line 656): for `B ∈ FinSubsetSet k n`,
the fiber `etaPrimeMap ⁻¹' {SigmaFin.mk B hB}` has cardinality `charNumber n B`. -/
theorem ncard_preimage_etaPrimeMap {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    (etaPrimeMap ⁻¹' {SigmaFin.mk B hB}).ncard = charNumber (k := k) n B := by
  let Φ : LambdaTuple k n → Submodule k (Fin n → k) := fun v ↦ charPlane (xiMap v).1 1
  have hΦ_inj : Function.Injective Φ := fun v₁ v₂ h12 ↦ by
    have hlam := (charPlane_one_eq_iff_lambdaCoord_eq hn (xiMap v₁).injective
      (xiMap v₂).injective).mp h12
    rw [lambdaCoord_xiMap hn v₁, lambdaCoord_xiMap hn v₂] at hlam
    exact xiMap_injective hn (DistinctTuple.ext hlam)
  have himg : Φ '' (etaPrimeMap ⁻¹' {SigmaFin.mk B hB}) = charPlanes (k := k) n B := by
    ext π; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Φ]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [etaPrimeMap_apply, thetaCompMap_apply, thetaPrimeMap_def, SigmaFin.mk_eq_mk] at hv
      rw [← charPlanes_eq_of_polyBireducible (thetaMap k n (xiMap v)).2 hB hv]
      exact ⟨(xiMap v).1, rfl, rfl⟩
    · rintro ⟨b, hb_rng, rfl⟩
      have hb_inj := injective_of_range_eq_finSubsetSet hB hb_rng
      let bT : DistinctTuple k n := ⟨b, DistinctTupleSet.mem_iff_injective.mpr hb_inj⟩
      refine ⟨etaMap hn bT, ?_,
        (charPlane_one_eq_iff_lambdaCoord_eq hn (xiMap _).injective hb_inj).mpr
          (lambdaCoord_eq_of_etaMap_eq hn (etaMap_xiMap hn _))⟩
      rw [etaPrimeMap_etaMap, thetaCompMap_apply, thetaPrimeMap_def, SigmaFin.mk_eq_mk,
        coe_thetaMap]
      exact hb_rng ▸ PolyBireducible.refl B
  rw [charNumber_def, ← himg, Set.ncard_image_of_injective _ hΦ_inj]

end LambdaOpenAndDiagram

/-! ### 2. Finite-group quotient Krull dimension, Corollary `\label{02102022}`, and
Equation `\eqref{13082022}` -/

section FiniteGroupQuotientDim

/-- If a finite group `G` acts continuously on `X` and `π : X → Y` is a quotient map whose fibers
are the `G`-orbits, then `π` is a closed map. -/
theorem isClosedMap_of_finite_mulAction {G X Y : Type*} [Group G] [Finite G]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [ContinuousConstSMul G X]
    {π : X → Y} (hπ : Topology.IsQuotientMap π)
    (horb : ∀ x x' : X, π x = π x' ↔ ∃ g : G, g • x = x') :
    IsClosedMap π := fun F hF ↦ by
  rw [← hπ.isClosed_preimage]
  have hpre : π ⁻¹' (π '' F) = ⋃ g : G, (fun x : X ↦ g⁻¹ • x) ⁻¹' F := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    exact ⟨fun ⟨y, hyF, hyx⟩ ↦ let ⟨g, hg⟩ := (horb y x).mp hyx; ⟨g, by simpa [← hg] using hyF⟩,
      fun ⟨g, hgF⟩ ↦ ⟨g⁻¹ • x, hgF, (horb (g⁻¹ • x) x).mpr ⟨g, smul_inv_smul g x⟩⟩⟩
  rw [hpre]; exact isClosed_iUnion_of_finite fun g ↦ hF.preimage (continuous_const_smul g⁻¹)

private lemma exists_irreducibleClosed_image_eq {X Y : Type*} [TopologicalSpace X]
    [NoetherianSpace X] [TopologicalSpace Y] {π : X → Y} (hclosed : IsClosedMap π)
    {W : Set X} (hW : IsClosed W) {Z : IrreducibleCloseds Y} (hWZ : π '' W = (Z : Set Y)) :
    ∃ C' : IrreducibleCloseds X, (C' : Set X) ⊆ W ∧ π '' (C' : Set X) = (Z : Set Y) := by
  classical
  have _ : NoetherianSpace ↥W := NoetherianSpace.set W
  have hfin : (irreducibleComponents ↥W).Finite := NoetherianSpace.finite_irreducibleComponents
  let T : Finset (Set Y) := hfin.toFinset.image (fun K : Set ↥W ↦ π '' (Subtype.val '' K))
  have hT_closed : ∀ A ∈ T, IsClosed A := fun A hA ↦ by
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hA
    exact hclosed _ (hW.isClosedEmbedding_subtypeVal.isClosedMap K
      (isClosed_of_mem_irreducibleComponents K (hfin.mem_toFinset.mp hK)))
  have hZ_sub : (Z : Set Y) ⊆ ⋃₀ (T : Set (Set Y)) := by
    rw [← hWZ]; rintro _ ⟨x, hxW, rfl⟩
    have hx_mem : (⟨x, hxW⟩ : ↥W) ∈ ⋃₀ irreducibleComponents ↥W := by
      rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨K, hK, hxK⟩ := Set.mem_sUnion.mp hx_mem
    exact Set.mem_sUnion.mpr ⟨π '' (Subtype.val '' K),
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨K, hfin.mem_toFinset.mpr hK, rfl⟩),
      ⟨x, ⟨⟨x, hxW⟩, hxK, rfl⟩, rfl⟩⟩
  obtain ⟨A, hAT, hZA⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible T hT_closed hZ_sub
  obtain ⟨K, hK_fin, rfl⟩ := Finset.mem_image.mp hAT
  have hK : K ∈ irreducibleComponents ↥W := hfin.mem_toFinset.mp hK_fin
  have hKW : Subtype.val '' K ⊆ W := by rintro _ ⟨w, _, rfl⟩; exact w.2
  refine ⟨⟨Subtype.val '' K, hK.1.image Subtype.val continuous_subtype_val.continuousOn,
    hW.isClosedEmbedding_subtypeVal.isClosedMap K (isClosed_of_mem_irreducibleComponents K hK)⟩,
    hKW, Subset.antisymm ((Set.image_mono hKW).trans hWZ.le) hZA⟩

private lemma lift_ltSeries_of_closed_surjective {X Y : Type*} [TopologicalSpace X]
    [NoetherianSpace X] [TopologicalSpace Y] {π : X → Y}
    (hcont : Continuous π) (hclosed : IsClosedMap π) :
    ∀ (m : ℕ) (p : LTSeries (IrreducibleCloseds Y)), p.length = m →
      ∀ C : IrreducibleCloseds X, π '' (C : Set X) = (p.last : Set Y) →
      ∃ q : LTSeries (IrreducibleCloseds X), q.length = m ∧ q.last = C
  | 0, _, _, C, _ => ⟨RelSeries.singleton _ C, rfl, rfl⟩
  | m + 1, p, hp, C, hC => by
    let p' : LTSeries (IrreducibleCloseds Y) := p.eraseLast
    have hp'_len : p'.length = m := by simp [p', hp]
    have hlt : p'.last < p.last := by
      let idx : Fin p.length := ⟨m, by omega⟩
      have hstep := p.step idx
      have h1 : p idx.castSucc = p'.last := by
        change p idx.castSucc = p ⟨(Fin.last p'.length).1, _⟩
        congr 1; ext; simp [p', idx, hp]
      have h2 : p idx.succ = p.last := by
        change p idx.succ = p ⟨p.length, _⟩; congr 1; ext; simp [idx, hp]
      rwa [h1, h2] at hstep
    have hW_closed : IsClosed ((C : Set X) ∩ π ⁻¹' (p'.last : Set Y)) :=
      C.isClosed.inter (p'.last.isClosed.preimage hcont)
    have hW_img : π '' ((C : Set X) ∩ π ⁻¹' (p'.last : Set Y)) = (p'.last : Set Y) := by
      refine Subset.antisymm (fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hx.2) fun y hy ↦ ?_
      obtain ⟨x, hxC, rfl⟩ : y ∈ π '' (C : Set X) := hC.symm ▸ hlt.le hy
      exact ⟨x, ⟨hxC, hy⟩, rfl⟩
    obtain ⟨C', hC'_sub, hC'_img⟩ := exists_irreducibleClosed_image_eq hclosed hW_closed hW_img
    have hC'_lt : C' < C := lt_of_le_of_ne (hC'_sub.trans Set.inter_subset_left) fun heq ↦
      hlt.ne (IrreducibleCloseds.ext (hC'_img.symm.trans ((congrArg (fun D : IrreducibleCloseds X ↦
        π '' (D : Set X)) heq).trans hC)))
    obtain ⟨q', hq'_len, hq'_last⟩ :=
      lift_ltSeries_of_closed_surjective hcont hclosed m p' hp'_len C' hC'_img
    exact ⟨q'.snoc C (hq'_last ▸ hC'_lt), by simp [hq'_len], RelSeries.last_snoc _ _ _⟩

private lemma topologicalKrullDim_eq_of_finite_mulAction_univ {G X Y : Type*} [Group G] [Finite G]
    [TopologicalSpace X] [NoetherianSpace X] [TopologicalSpace Y]
    [MulAction G X] [ContinuousConstSMul G X]
    {π : X → Y} (hπ : Topology.IsQuotientMap π)
    (horb : ∀ x x' : X, π x = π x' ↔ ∃ g : G, g • x = x') :
    topologicalKrullDim Y = topologicalKrullDim X := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hcont : Continuous π := hπ.continuous
  have hclosed : IsClosedMap π := isClosedMap_of_finite_mulAction hπ horb
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · obtain ⟨C_top, _, hC_top⟩ := exists_irreducibleClosed_image_eq hclosed
      (p.last.isClosed.preimage hcont) (Set.image_preimage_eq _ hπ.surjective)
    obtain ⟨q, hq_len, _⟩ :=
      lift_ltSeries_of_closed_surjective hcont hclosed p.length p rfl C_top hC_top
    exact hq_len ▸ q.length_le_krullDim
  · let f : IrreducibleCloseds X → IrreducibleCloseds Y := fun C ↦
      ⟨π '' (C : Set X), C.isIrreducible.image π hcont.continuousOn, hclosed _ C.isClosed⟩
    refine Order.krullDim_le_of_strictMono f fun C₀ C₁ hlt ↦
      lt_of_le_of_ne (Set.image_mono hlt.le) fun heq ↦ hlt.not_ge ?_
    have himg_eq : π '' (C₀ : Set X) = π '' (C₁ : Set X) := congrArg SetLike.coe heq
    let W : G → Set X := fun g ↦ (fun z : X ↦ g⁻¹ • z) ⁻¹' (C₀ : Set X)
    have hC₁_cov : (C₁ : Set X) ⊆ ⋃₀ (Finset.univ.image W : Set (Set X)) := fun x hx₁ ↦ by
      obtain ⟨y, hy₀, hyx⟩ : π x ∈ π '' (C₀ : Set X) := himg_eq ▸ ⟨x, hx₁, rfl⟩
      obtain ⟨g, rfl⟩ := (horb y x).mp hyx
      exact Set.mem_sUnion.mpr ⟨W g, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_univ g)), by simpa [W] using hy₀⟩
    have hW_closed : ∀ A ∈ Finset.univ.image W, IsClosed A := fun A hA ↦ by
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hA
      exact C₀.isClosed.preimage (continuous_const_smul g⁻¹)
    obtain ⟨A, hA, hC₁A⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp C₁.isIrreducible _ hW_closed hC₁_cov
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hA
    have hpow : ∀ (m : ℕ) {y : X}, y ∈ (C₀ : Set X) → (g⁻¹ ^ m) • y ∈ (C₀ : Set X) := by
      intro m; induction m with
      | zero => intro y hy; simpa using hy
      | succ m ih => intro y hy; rw [pow_succ', mul_smul]; exact hC₁A (hlt.le (ih hy))
    intro x hx₁
    have hstep := hpow (Fintype.card G - 1) (hC₁A hx₁)
    have hcard : g⁻¹ ^ (Fintype.card G - 1) * g⁻¹ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one]
    rwa [← mul_smul, hcard, one_smul] at hstep

/-- If a finite group `G` acts continuously on a Noetherian space `X` and `π : X → Y` is a
quotient map whose fibers are the `G`-orbits, then for **every** subset `S : Set Y`, `S` and
`π ⁻¹' S` have equal topological Krull dimension. -/
theorem topologicalKrullDim_quotient_of_finite_mulAction {G X Y : Type*} [Group G] [Finite G]
    [TopologicalSpace X] [NoetherianSpace X] [TopologicalSpace Y]
    [MulAction G X] [ContinuousConstSMul G X]
    {π : X → Y} (hπ : Topology.IsQuotientMap π)
    (horb : ∀ x x' : X, π x = π x' ↔ ∃ g : G, g • x = x') (S : Set Y) :
    topologicalKrullDim S = topologicalKrullDim (π ⁻¹' S) := by
  have hclosed : IsClosedMap π := isClosedMap_of_finite_mulAction hπ horb
  have hinv : ∀ (g : G) {x : X}, x ∈ π ⁻¹' S → g • x ∈ π ⁻¹' S := fun g x hx ↦ by
    simpa [← (horb x (g • x)).mpr ⟨g, rfl⟩] using hx
  let actS : MulAction G ↥(π ⁻¹' S) :=
    { smul := fun g x ↦ ⟨g • x.1, hinv g x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1) }
  let contS : @ContinuousConstSMul G ↥(π ⁻¹' S) _ actS.toSMul :=
    ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩
  let πS : ↥(π ⁻¹' S) → ↥S := fun x ↦ ⟨π x.1, x.2⟩
  have hπS_cont : Continuous πS :=
    Continuous.subtype_mk (hπ.continuous.comp continuous_subtype_val) _
  have hπS_surj : Function.Surjective πS := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hπ.surjective y; exact ⟨⟨x, hy⟩, rfl⟩
  have hπS_closed : IsClosedMap πS := fun F' hF' ↦ by
    obtain ⟨F, hF, rfl⟩ := isClosed_induced_iff.mp hF'
    have himg : πS '' (Subtype.val ⁻¹' F) = (Subtype.val : ↥S → Y) ⁻¹' (π '' F) := by
      ext ⟨y, hy⟩; simp only [Set.mem_image, Subtype.exists, Set.mem_preimage, Subtype.mk.injEq, πS]
      exact ⟨fun ⟨x, _, hxF, hxy⟩ ↦ ⟨x, hxF, hxy⟩, fun ⟨x, hxF, hxy⟩ ↦ ⟨x, hxy ▸ hy, hxF, hxy⟩⟩
    rw [himg]; exact (hclosed F hF).preimage continuous_subtype_val
  exact @topologicalKrullDim_eq_of_finite_mulAction_univ G ↥(π ⁻¹' S) ↥S _ _ _
    (NoetherianSpace.set _) _ actS contS πS (hπS_closed.isQuotientMap hπS_cont hπS_surj)
    fun x₁ x₂ ↦ by simp only [Subtype.ext_iff, πS, horb]; rfl

private lemma continuous_linearMap_affineZariski {k : Type*} [Field k] {m n : ℕ}
    (f : (Fin m → k) →ₗ[k] (Fin n → k)) :
    @Continuous (Fin m → k) (Fin n → k)
      (affineZariskiTopology k (Fin m)) (affineZariskiTopology k (Fin n)) f := by
  let p : Fin n → MvPolynomial (Fin m) k :=
    fun j ↦ ∑ i : Fin m, MvPolynomial.C (f (Pi.single i 1) j) * MvPolynomial.X i
  have heq : (f : (Fin m → k) → (Fin n → k)) = fun u j ↦ MvPolynomial.aeval u (p j) := by
    ext u j
    have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : k) := by ext r; simp [Pi.single_apply]
    conv_lhs => rw [hu]
    simp [p, map_sum, Finset.sum_apply, mul_comm]
  rw [heq]; exact continuous_polynomialMap_affineZariski p

private lemma topologicalKrullDim_range_inter_open_of_leftInverse {k : Type*} [Field k]
    [IsAlgClosed k] {m n : ℕ} (f : (Fin m → k) →ₗ[k] (Fin n → k))
    (g : (Fin n → k) →ₗ[k] (Fin m → k)) (hgf : ∀ u, g (f u) = u)
    {U : Set (Fin n → k)} (hU : @IsOpen (Fin n → k) (affineZariskiTopology k (Fin n)) U)
    (hne : (Set.range f ∩ U).Nonempty) :
    @topologicalKrullDim {x : Fin n → k // x ∈ Set.range f ∩ U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin n))) =
      ((m : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin m → k) := affineZariskiTopology k (Fin m)
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have hf_cont : Continuous f := continuous_linearMap_affineZariski f
  have hg_cont : Continuous g := continuous_linearMap_affineZariski g
  obtain ⟨_, ⟨⟨u₀, rfl⟩, hu₀⟩⟩ := hne
  have hmem_to : ∀ u : {u : Fin m → k // u ∈ f ⁻¹' U}, f u.1 ∈ Set.range f ∩ U :=
    fun u ↦ ⟨⟨u.1, rfl⟩, u.2⟩
  have hmem_inv : ∀ x : {x : Fin n → k // x ∈ Set.range f ∩ U}, g x.1 ∈ f ⁻¹' U := fun x ↦ by
    obtain ⟨u, hu⟩ := x.2.1; change f (g x.1) ∈ U; rw [← hu, hgf u]; exact hu ▸ x.2.2
  let e : {u : Fin m → k // u ∈ f ⁻¹' U} ≃ₜ {x : Fin n → k // x ∈ Set.range f ∩ U} :=
    { toFun := fun u ↦ ⟨f u.1, hmem_to u⟩
      invFun := fun x ↦ ⟨g x.1, hmem_inv x⟩
      left_inv := fun u ↦ Subtype.ext (hgf u.1)
      right_inv := fun x ↦ Subtype.ext (by
        obtain ⟨u, hu⟩ := x.2.1; change f (g x.1) = x.1; rw [← hu, hgf u])
      continuous_toFun := Continuous.subtype_mk (hf_cont.comp continuous_subtype_val) hmem_to
      continuous_invFun := Continuous.subtype_mk (hg_cont.comp continuous_subtype_val) hmem_inv }
  rw [← e.isHomeomorph.topologicalKrullDim_eq,
    AlgebraicGeometry.topologicalKrullDim_of_isOpen_nonempty (hU.preimage hf_cont) ⟨u₀, hu₀⟩,
    Nat.card_fin]

private instance instContinuousConstSMulPermDistinctTuple (k : Type*) [Field k] (n : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (DistinctTuple k n) where
  continuous_const_smul σ := by
    let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
    exact Continuous.subtype_mk
      ((continuous_precomp_affineZariski σ.symm).comp continuous_subtype_val) _

/-- **Corollary `\label{02102022}`(1a)** (line 546): every polynomial bireducibility class `[B]`
is closed in `FinSubsetSet k n`. -/
theorem isClosed_polyBireducibleClass_finSubsetSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    IsClosed {A : FinSubsetSet k n | PolyBireducible A.1 B} := by
  have heq : {A : FinSubsetSet k n | PolyBireducible A.1 B} =
      thetaPrimeMap k n ⁻¹' {SigmaFin.mk B hB} := by
    ext A; simp [thetaPrimeMap_def, SigmaFin.mk_eq_mk]
  rw [heq]; exact isClosed_singleton.preimage (continuous_thetaPrimeMap k n)

/-- **Corollary `\label{02102022}`(1b)** (line 546): for `2 ≤ n` and `B ∈ FinSubsetSet k n`, the
polynomial bireducibility class `{A : FinSubsetSet k n | PolyBireducible A.1 B}` has Krull
dimension `2`. -/
theorem topologicalKrullDim_polyBireducibleClass_finSubsetSet {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    topologicalKrullDim {A : FinSubsetSet k n | PolyBireducible A.1 B} = 2 := by
  let S : Set (FinSubsetSet k n) := {A | PolyBireducible A.1 B}
  rw [topologicalKrullDim_quotient_of_finite_mulAction (G := Equiv.Perm (Fin n))
    (isQuotientMap_thetaMap k n)
    (fun a a' ↦ by rw [thetaMap_eq_iff_exists_smul]; simp [eq_comm]) S]
  obtain ⟨b, hb_inj, hb_rng⟩ := exists_enum_of_mem_finSubsetSet hB
  let P : Equiv.Perm (Fin n) → Set (DistinctTuple k n) :=
    fun σ ↦ Subtype.val ⁻¹' (charPlane b σ : Set (Fin n → k))
  have hpre_eq : thetaMap k n ⁻¹' S = ⋃ σ : Equiv.Perm (Fin n), P σ := by
    have hiun := iUnion_charPlane_sdiff_diagLine_eq hn hB hb_rng
    ext a
    have ha_not : a.1 ∉ diagLine k n := fun hd ↦
      (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)
        (a.injective ((mem_diagLine_iff_forall (by omega)).mp hd _ _))
    have hmem : a.1 ∈ {x : Fin n → k | x ∈ DistinctTupleSet k n ∧ PolyBireducible (Set.range x) B} ↔
        a ∈ thetaMap k n ⁻¹' S :=
      ⟨fun h ↦ by simpa [S, coe_thetaMap] using h.2,
        fun h ↦ ⟨a.2, by simpa [S, coe_thetaMap] using h⟩⟩
    rw [← hmem, hiun]
    simp only [Set.mem_iUnion, Set.mem_sdiff, SetLike.mem_coe, ha_not, not_false_eq_true, and_true]
    rfl
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have hP_closed : ∀ σ : Equiv.Perm (Fin n), IsClosed (P σ) := fun σ ↦
    (isClosed_affineZariski_submodule (charPlane b σ)).preimage continuous_subtype_val
  rw [(Homeomorph.setCongr hpre_eq).isHomeomorph.topologicalKrullDim_eq,
    AlgebraicGeometry.topologicalKrullDim_iUnion_of_isClosed hP_closed]
  have hP_dim : ∀ σ : Equiv.Perm (Fin n), topologicalKrullDim (P σ) = 2 := fun σ ↦ by
    have h01 : b (σ ⟨0, by omega⟩) - b (σ ⟨1, by omega⟩) ≠ 0 :=
      sub_ne_zero.mpr ((hb_inj.comp σ.injective).ne (by simp [Fin.ext_iff]))
    let f : (Fin 2 → k) →ₗ[k] (Fin n → k) :=
      { toFun := fun u j ↦ u 0 * b (σ j) + u 1
        map_add' := fun u₁ u₂ ↦ funext fun j ↦ by simp; ring
        map_smul' := fun c u ↦ funext fun j ↦ by simp; ring }
    let g : (Fin n → k) →ₗ[k] (Fin 2 → k) :=
      { toFun := fun x i ↦
          if i = 0 then (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) /
              (b (σ ⟨0, by omega⟩) - b (σ ⟨1, by omega⟩))
          else x ⟨0, by omega⟩ - ((x ⟨0, by omega⟩ - x ⟨1, by omega⟩) /
              (b (σ ⟨0, by omega⟩) - b (σ ⟨1, by omega⟩))) * b (σ ⟨0, by omega⟩)
        map_add' := fun x₁ x₂ ↦ funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi] <;> ring
        map_smul' := fun c x ↦ funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi] <;> ring }
    have hgf : ∀ u : Fin 2 → k, g (f u) = u := fun u ↦ by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, f, g]
        field_simp [h01]; ring
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, LinearMap.coe_mk, AddHom.coe_mk,
          ↓reduceIte, f, g]
        field_simp [h01]; ring
    have hrng : Set.range f = (charPlane b σ : Set (Fin n → k)) := by
      ext x; simp only [Set.mem_range, SetLike.mem_coe, mem_charPlane_iff]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, u 1, fun j ↦ (congrFun hu j).symm⟩,
        fun ⟨c, c', hc⟩ ↦ ⟨![c, c'], funext fun j ↦ (hc j).symm⟩⟩
    have hne : (Set.range f ∩ DistinctTupleSet k n).Nonempty :=
      ⟨b ∘ σ, hrng ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl),
        DistinctTupleSet.mem_iff_injective.mpr (hb_inj.comp σ.injective)⟩
    have hpre_dim : topologicalKrullDim (P σ) =
        @topologicalKrullDim {x : Fin n → k // x ∈ Set.range f ∩ DistinctTupleSet k n} _ := by
      have h := IsEmbedding.subtypeVal (p := (· ∈ DistinctTupleSet k n))
        |>.topologicalKrullDim_preimage (Set.range f)
      rw [Subtype.range_val] at h
      exact (Homeomorph.setCongr (congrArg (Subtype.val ⁻¹' ·) hrng.symm)).isHomeomorph
        |>.topologicalKrullDim_eq.trans h
    exact hpre_dim.trans ((topologicalKrullDim_range_inter_open_of_leftInverse f g hgf
      (isOpen_affineZariski_distinctTupleSet k n) hne).trans rfl)
  simp [hP_dim]

private lemma smul_perm_smul_linearPoly {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (L : LinearPoly k) (a : DistinctTuple k n) :
    σ • (L • a) = L • (σ • a) := DistinctTuple.ext rfl

/-- Coordinate-permutation scalar multiplication of `Equiv.Perm (Fin n)` on `LambdaTuple k n`. -/
instance instSMulPermLambdaTuple (k : Type*) [Field k] (n : ℕ) :
    SMul (Equiv.Perm (Fin n)) (LambdaTuple k n) where
  smul σ v := if hn : 2 ≤ n then etaMap hn (σ • xiMap v) else v

private lemma smul_perm_lambdaTuple_eq {k : Type*} [Field k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : LambdaTuple k n) :
    σ • v = if hn : 2 ≤ n then etaMap hn (σ • xiMap v) else v := rfl

/-- Coordinate-permutation action of `Equiv.Perm (Fin n)` on `LambdaTuple k n` induced via
`etaMap hn` and `xiMap`. -/
instance instMulActionPermLambdaTuple (k : Type*) [Field k] (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (LambdaTuple k n) where
  one_smul v := by
    rw [smul_perm_lambdaTuple_eq]
    split_ifs with hn
    · rw [one_smul, etaMap_xiMap]
    · rfl
  mul_smul σ τ v := by
    rw [smul_perm_lambdaTuple_eq, smul_perm_lambdaTuple_eq, smul_perm_lambdaTuple_eq]
    split_ifs with hn
    · obtain ⟨L, hL⟩ := exists_linearPoly_xiMap_etaMap hn (τ • xiMap v)
      rw [← hL, smul_perm_smul_linearPoly, etaMap_smul_linearPoly, mul_smul]
    · rfl

@[simp, grind =]
theorem smul_perm_lambdaTuple_of_two_le {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (v : LambdaTuple k n) :
    σ • v = etaMap hn (σ • xiMap v) := by
  rw [smul_perm_lambdaTuple_eq]; simp [hn]

/-- `etaMap hn` is `Equiv.Perm (Fin n)`-equivariant. -/
theorem etaMap_smul_perm {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (b : DistinctTuple k n) :
    etaMap hn (σ • b) = σ • etaMap hn b := by
  rw [smul_perm_lambdaTuple_of_two_le hn]
  obtain ⟨L, hL⟩ := exists_linearPoly_xiMap_etaMap hn b
  rw [← hL, smul_perm_smul_linearPoly, etaMap_smul_linearPoly]

instance instContinuousConstSMulPermLambdaTuple (k : Type*) [Field k] (n : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (LambdaTuple k n) where
  continuous_const_smul σ := by
    by_cases hn : 2 ≤ n
    · have heq : (fun v : LambdaTuple k n ↦ σ • v) = fun v ↦ etaMap hn (σ • xiMap v) :=
        funext (smul_perm_lambdaTuple_of_two_le hn σ)
      rw [heq]
      exact (continuous_etaMap hn).comp ((continuous_const_smul σ).comp continuous_xiMap)
    · have heq : (fun v : LambdaTuple k n ↦ σ • v) = id := funext fun v ↦ by
        rw [smul_perm_lambdaTuple_eq]; simp [hn]
      rw [heq]; exact continuous_id

/-- Over `[IsAlgClosed k] [CharZero k]`, the fibers of `etaPrimeMap` (`2 ≤ n`) are precisely the
`Equiv.Perm (Fin n)`-orbits on `LambdaTuple k n`. -/
theorem etaPrimeMap_eq_iff_exists_smul {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 2 ≤ n) {v₁ v₂ : LambdaTuple k n} :
    etaPrimeMap v₁ = etaPrimeMap v₂ ↔ ∃ σ : Equiv.Perm (Fin n), σ • v₁ = v₂ := by
  rw [etaPrimeMap_apply, etaPrimeMap_apply, thetaCompMap_eq_iff]
  refine ⟨fun ⟨L, σ, h⟩ ↦ ⟨σ, ?_⟩, fun ⟨σ, h⟩ ↦ ?_⟩
  · have heta := congrArg (etaMap hn) h
    rwa [etaMap_xiMap, smul_perm_smul_linearPoly, etaMap_smul_linearPoly,
      ← smul_perm_lambdaTuple_of_two_le hn, eq_comm] at heta
  · rw [← h, smul_perm_lambdaTuple_of_two_le hn]
    obtain ⟨L, hL⟩ := exists_linearPoly_xiMap_etaMap hn (σ • xiMap v₁)
    exact ⟨L, σ, by rw [← hL, smul_perm_smul_linearPoly]⟩

/-- For **every** subset `Z : Set (SigmaFin k n)` (`2 ≤ n`), `Z` and `etaPrimeMap ⁻¹' Z`
have equal topological Krull dimension. -/
theorem topologicalKrullDim_eq_preimage_etaPrimeMap {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) (Z : Set (SigmaFin k n)) :
    topologicalKrullDim Z = topologicalKrullDim (etaPrimeMap ⁻¹' Z) :=
  topologicalKrullDim_quotient_of_finite_mulAction (isQuotientMap_etaPrimeMap hn)
    (fun _ _ ↦ etaPrimeMap_eq_iff_exists_smul hn) Z

/-- **Corollary `\label{02102022}`(2)** (line 547): for `2 ≤ n`, $\dim(\Sigma_n) = n - 2$. -/
theorem topologicalKrullDim_sigmaFin {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 2 ≤ n) :
    topologicalKrullDim (SigmaFin k n) = ((n - 2 : ℕ) : WithBot ℕ∞) := by
  rw [← (Homeomorph.Set.univ (SigmaFin k n)).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_eq_preimage_etaPrimeMap hn Set.univ, Set.preimage_univ,
    (Homeomorph.Set.univ (LambdaTuple k n)).isHomeomorph.topologicalKrullDim_eq]
  exact (AlgebraicGeometry.topologicalKrullDim_of_isOpen_nonempty
    (isOpen_affineZariski_lambdaOpenSet k n) (lambdaOpenSet_nonempty k n)).trans (by simp)

private abbrev prodOpenSet (k : Type*) [Field k] (n : ℕ) : Set ((Fin 2 ⊕ Fin (n - 2)) → k) :=
  {z | z (.inl 1) ≠ 0 ∧ z ∘ Sum.inr ∈ LambdaOpenSet k n}

private noncomputable def prodToTuplePoly (k : Type*) [CommRing k] (n : ℕ) (j : Fin n) :
    MvPolynomial (Fin 2 ⊕ Fin (n - 2)) k :=
  if hj0 : j.1 = 0 then MvPolynomial.X (.inl 0)
  else if hj1 : j.1 = 1 then MvPolynomial.X (.inl 0) - MvPolynomial.X (.inl 1)
  else MvPolynomial.X (.inl 0) -
    MvPolynomial.X (.inl 1) * MvPolynomial.X (.inr ⟨j.1 - 2, by omega⟩)

private def prodToTupleFun {k : Type*} [Ring k] {n : ℕ}
    (z : (Fin 2 ⊕ Fin (n - 2)) → k) (j : Fin n) : k :=
  if hj0 : j.1 = 0 then z (.inl 0)
  else if hj1 : j.1 = 1 then z (.inl 0) - z (.inl 1)
  else z (.inl 0) - z (.inl 1) * z (.inr ⟨j.1 - 2, by omega⟩)

private lemma aeval_prodToTuplePoly {k : Type*} [Field k] {n : ℕ}
    (z : (Fin 2 ⊕ Fin (n - 2)) → k) (j : Fin n) :
    MvPolynomial.aeval z (prodToTuplePoly k n j) = prodToTupleFun z j := by
  dsimp only [prodToTuplePoly, prodToTupleFun]; split_ifs <;> simp

private lemma prodToTupleFun_eq_smul_xiMap {k : Type*} [Field k] {n : ℕ}
    {z : (Fin 2 ⊕ Fin (n - 2)) → k} (hz : z ∈ prodOpenSet k n) :
    prodToTupleFun z =
      ((⟨-z (.inl 1), z (.inl 0), neg_ne_zero.mpr hz.1⟩ : LinearPoly k) •
        xiMap (LambdaTuple.mk (z ∘ Sum.inr) hz.2)).1 := by
  ext j
  rw [DistinctTuple.smul_linearPoly_apply, LinearPoly.eval_def, xiMap_def, LambdaTuple.val_mk]
  dsimp only [prodToTupleFun, Function.comp_apply]
  by_cases hj0 : j.1 = 0
  · simp [hj0]
  · by_cases hj1 : j.1 = 1 <;> simp [hj0, hj1] <;> ring

private noncomputable def distinctTupleProdHomeomorph {k : Type*} [Field k] {n : ℕ}
    (hn : 2 ≤ n) :
    @Homeomorph {z : (Fin 2 ⊕ Fin (n - 2)) → k // z ∈ prodOpenSet k n} (DistinctTuple k n)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin 2 ⊕ Fin (n - 2))))
      (distinctTupleTopology k n) := by
  let _ : TopologicalSpace ((Fin 2 ⊕ Fin (n - 2)) → k) :=
    affineZariskiTopology k (Fin 2 ⊕ Fin (n - 2))
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have hmem_fwd : ∀ z : {z // z ∈ prodOpenSet k n}, prodToTupleFun z.1 ∈ DistinctTupleSet k n :=
    fun z ↦ by rw [prodToTupleFun_eq_smul_xiMap z.2]; exact Subtype.prop _
  let invRaw : DistinctTuple k n → ((Fin 2 ⊕ Fin (n - 2)) → k) := fun b u ↦
    match u with
    | .inl i => if i = 0 then b.1 ⟨0, by omega⟩ else b.1 ⟨0, by omega⟩ - b.1 ⟨1, by omega⟩
    | .inr h => (etaMap hn b).1 h
  have hmem_bwd : ∀ b : DistinctTuple k n, invRaw b ∈ prodOpenSet k n := fun b ↦
    ⟨sub_ne_zero.mpr (b.injective.ne (by simp [Fin.ext_iff])), (etaMap hn b).2⟩
  have hcont_fwd : Continuous (fun z : {z // z ∈ prodOpenSet k n} ↦
      DistinctTuple.mk (prodToTupleFun z.1) (hmem_fwd z)) := by
    have hpoly : Continuous (prodToTupleFun (k := k) (n := n)) := by
      have heq : prodToTupleFun (k := k) (n := n) =
          fun z j ↦ MvPolynomial.aeval z (prodToTuplePoly k n j) :=
        funext fun z ↦ funext fun j ↦ (aeval_prodToTuplePoly z j).symm
      rw [heq]; exact continuous_polynomialMap_affineZariski (prodToTuplePoly k n)
    exact Continuous.subtype_mk (hpoly.comp continuous_subtype_val) hmem_fwd
  have hcont_bwd : Continuous (fun b : DistinctTuple k n ↦
      (⟨invRaw b, hmem_bwd b⟩ : {z // z ∈ prodOpenSet k n})) := by
    let den : MvPolynomial (Fin n) k := MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.X ⟨1, by omega⟩
    let num : (Fin 2 ⊕ Fin (n - 2)) → MvPolynomial (Fin n) k := fun u ↦ match u with
      | .inl i => if i = 0 then MvPolynomial.X ⟨0, by omega⟩ * den else den * den
      | .inr h => MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.X ⟨h.1 + 2, by omega⟩
    have hden : ∀ b : DistinctTuple k n, MvPolynomial.eval b.1 den ≠ 0 := fun b ↦ by
      simp only [den, map_sub, MvPolynomial.eval_X, sub_ne_zero]
      exact b.injective.ne (by simp [Fin.ext_iff])
    have hcont := continuous_eval_div_affineZariski
      (continuous_subtype_val : Continuous (fun b : DistinctTuple k n ↦ b.1)) num den hden
    have heq_bwd : invRaw = fun b u ↦
        MvPolynomial.eval b.1 (num u) / MvPolynomial.eval b.1 den := by
      ext b u
      have hb01 : b.1 ⟨0, by omega⟩ - b.1 ⟨1, by omega⟩ ≠ 0 := by
        simpa [den] using hden b
      cases u with
      | inl i => fin_cases i <;> simp [invRaw, num, den, mul_div_cancel_right₀ _ hb01]
      | inr h => simp [invRaw, num, den, lambdaCoord_def]
    refine Continuous.subtype_mk ?_ hmem_bwd
    rwa [heq_bwd]
  exact
    { toFun := fun z ↦ DistinctTuple.mk (prodToTupleFun z.1) (hmem_fwd z)
      invFun := fun b ↦ ⟨invRaw b, hmem_bwd b⟩
      left_inv := fun z ↦ Subtype.ext (funext fun u ↦ by
        cases u with
        | inl i => fin_cases i <;> simp [invRaw, prodToTupleFun]
        | inr h =>
          have hsmul : DistinctTuple.mk (prodToTupleFun z.1) (hmem_fwd z) =
              (⟨-z.1 (.inl 1), z.1 (.inl 0), neg_ne_zero.mpr z.2.1⟩ : LinearPoly k) •
                xiMap (LambdaTuple.mk (z.1 ∘ Sum.inr) z.2.2) :=
            DistinctTuple.ext (prodToTupleFun_eq_smul_xiMap z.2)
          change (etaMap hn (DistinctTuple.mk (prodToTupleFun z.1) (hmem_fwd z))).1 h = z.1 (.inr h)
          rw [hsmul, etaMap_smul_linearPoly, etaMap_xiMap, LambdaTuple.val_mk]; rfl)
      right_inv := fun b ↦ DistinctTuple.ext (funext fun j ↦ by
        have hb01 : b.1 ⟨0, by omega⟩ - b.1 ⟨1, by omega⟩ ≠ 0 :=
          sub_ne_zero.mpr (b.injective.ne (by simp [Fin.ext_iff]))
        dsimp only [DistinctTuple.val_mk, prodToTupleFun, invRaw]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte, ↓reduceIte]; exact congrArg b.1 (Fin.ext hj0).symm
        · by_cases hj1 : j.1 = 1
          · simp only [hj1, ↓reduceDIte, ↓reduceIte, one_ne_zero]
            rw [congrArg b.1 (Fin.ext hj1 : j = ⟨1, by omega⟩)]; ring
          · simp only [hj0, hj1, ↓reduceDIte, one_ne_zero, ↓reduceIte, coe_etaMap_apply,
              lambdaCoord_def]
            rw [show (⟨(j.1 - 2) + 2, by omega⟩ : Fin n) = j from
              Fin.ext (Nat.sub_add_cancel (by omega : 2 ≤ j.1)), mul_div_cancel₀ _ hb01]
            ring)
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }

private lemma isConstructible_image_of_isClosed_distinctTuple {k : Type*} [Field k] {n : ℕ}
    {S : Set (DistinctTuple k n)} (hS : IsClosed S) :
    @Topology.IsConstructible (Fin n → k) (affineZariskiTopology k (Fin n))
      (Subtype.val '' S) := by
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  let proj : DistinctTuple k n → (Fin n → k) := Subtype.val
  obtain ⟨F, hF, hFeq⟩ := @isClosed_induced_iff (DistinctTuple k n) (Fin n → k)
    (affineZariskiTopology k (Fin n)) _ |>.mp hS
  have himg : proj '' S = F ∩ DistinctTupleSet k n := by
    ext x; simp only [proj, ← hFeq, Set.mem_image, Set.mem_inter_iff]
    exact ⟨fun ⟨b, hbF, hbx⟩ ↦ hbx ▸ ⟨hbF, b.2⟩, fun ⟨hxF, hxD⟩ ↦ ⟨⟨x, hxD⟩, hxF, rfl⟩⟩
  change Topology.IsConstructible (proj '' S)
  rw [himg]
  exact (isConstructible_affineZariski_of_isClosed hF).inter
    (isConstructible_affineZariski_of_isOpen (isOpen_affineZariski_distinctTupleSet k n))

/-- **Equation `\eqref{13082022}`** (constructible preimage form, line 1095): for `2 ≤ n` and any
`Z : Set (SigmaFin k n)` such that `Subtype.val '' ((thetaCompMap k n) ⁻¹' Z)` is
Zariski-constructible in `Fin n → k`,
$\dim((\theta' \circ \theta)^{-1}(Z)) = 2 + \dim(Z)$. -/
theorem topologicalKrullDim_preimage_thetaCompMap {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {Z : Set (SigmaFin k n)}
    (hZ : @Topology.IsConstructible (Fin n → k) (affineZariskiTopology k (Fin n))
      (Subtype.val '' (thetaCompMap k n ⁻¹' Z))) :
    topologicalKrullDim (thetaCompMap k n ⁻¹' Z) =
      (2 : WithBot ℕ∞) + topologicalKrullDim Z := by
  let _ : TopologicalSpace (Fin 2 → k) := affineZariskiTopology k (Fin 2)
  let _ : TopologicalSpace (Fin (n - 2) → k) := affineZariskiTopology k (Fin (n - 2))
  let _ : TopologicalSpace ((Fin 2 ⊕ Fin (n - 2)) → k) :=
    affineZariskiTopology k (Fin 2 ⊕ Fin (n - 2))
  let U₂ : Set (Fin 2 → k) :=
    {u | MvPolynomial.aeval u (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ≠ 0}
  let embL : LambdaTuple k n → (Fin (n - 2) → k) := Subtype.val
  let T : Set (Fin (n - 2) → k) := embL '' (etaPrimeMap ⁻¹' Z)
  have hU₂_cons : Topology.IsConstructible U₂ := isConstructible_affineZariski_of_isOpen
    (isOpen_affineZariski_basicOpen (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k))
  have hT_eq : T = LambdaOpenSet k n ∩ (fun v j ↦ MvPolynomial.aeval v (xiPoly k n j)) ⁻¹'
      (Subtype.val '' (thetaCompMap k n ⁻¹' Z)) := by
    ext v; simp only [T, embL, Set.mem_image]
    refine ⟨fun ⟨w, hwZ, hvw⟩ ↦ ⟨hvw ▸ w.2, xiMap w, hwZ, funext fun j ↦
        hvw ▸ (aeval_xiPoly w j).symm⟩,
      fun ⟨hv, b, hbZ, hbv⟩ ↦ ⟨LambdaTuple.mk v hv, ?_, rfl⟩⟩
    have hb_eq : xiMap (LambdaTuple.mk v hv) = b := DistinctTuple.ext
      (funext fun j ↦ (aeval_xiPoly (LambdaTuple.mk v hv) j).symm.trans (congrFun hbv.symm j))
    change thetaCompMap k n (xiMap (LambdaTuple.mk v hv)) ∈ Z
    rwa [hb_eq]
  have hT_cons : Topology.IsConstructible T := by
    rw [hT_eq]
    exact (isConstructible_affineZariski_of_isOpen (isOpen_affineZariski_lambdaOpenSet k n)).inter
      (isConstructible_affineZariski_preimage_polynomialMap (xiPoly k n) hZ)
  let P_Z : Set ((Fin 2 ⊕ Fin (n - 2)) → k) := {z | z ∘ Sum.inl ∈ U₂ ∧ z ∘ Sum.inr ∈ T}
  have hP_sub : P_Z ⊆ prodOpenSet k n := fun z ⟨hz1, w, _, hweq⟩ ↦
    ⟨by simpa [U₂] using hz1, hweq ▸ w.2⟩
  have hpre_homeo :
      (distinctTupleProdHomeomorph hn) ⁻¹' (thetaCompMap k n ⁻¹' Z) =
        (Subtype.val : {z // z ∈ prodOpenSet k n} → _) ⁻¹' P_Z := by
    ext ⟨z, hz⟩; simp only [Set.mem_preimage, P_Z, Set.mem_ofPred_eq]
    have htheta : thetaCompMap k n (distinctTupleProdHomeomorph hn ⟨z, hz⟩) =
        etaPrimeMap (LambdaTuple.mk (z ∘ Sum.inr) hz.2) := by
      have hsmul : distinctTupleProdHomeomorph hn ⟨z, hz⟩ =
          (⟨-z (.inl 1), z (.inl 0), neg_ne_zero.mpr hz.1⟩ : LinearPoly k) •
            xiMap (LambdaTuple.mk (z ∘ Sum.inr) hz.2) :=
        DistinctTuple.ext (prodToTupleFun_eq_smul_xiMap hz)
      rw [hsmul, thetaCompMap_smul_linearPoly, etaPrimeMap_apply]
    rw [htheta]
    refine ⟨fun hzZ ↦ ⟨by simpa [U₂] using hz.1, ⟨LambdaTuple.mk (z ∘ Sum.inr) hz.2, hzZ, rfl⟩⟩,
      fun ⟨_, ⟨v, hvZ, hv_eq⟩⟩ ↦ ?_⟩
    rwa [show LambdaTuple.mk (z ∘ Sum.inr) hz.2 = v from LambdaTuple.ext hv_eq.symm]
  have hdim_pre : topologicalKrullDim (thetaCompMap k n ⁻¹' Z) =
      @topologicalKrullDim {z // z ∈ P_Z} _ := by
    have hemb := (distinctTupleProdHomeomorph hn).isEmbedding.topologicalKrullDim_preimage
      (thetaCompMap k n ⁻¹' Z)
    rw [Set.range_eq_univ.mpr (distinctTupleProdHomeomorph hn).surjective, Set.inter_univ] at hemb
    rw [← hemb, (Homeomorph.setCongr hpre_homeo).isHomeomorph.topologicalKrullDim_eq,
      IsEmbedding.subtypeVal.topologicalKrullDim_preimage P_Z, Subtype.range_val,
      Set.inter_eq_left.mpr hP_sub]
  have hdim_U₂ : @topologicalKrullDim {u // u ∈ U₂} _ = 2 := by
    rw [AlgebraicGeometry.topologicalKrullDim_basicOpen_eq (MvPolynomial.X_ne_zero (1 : Fin 2)),
      Nat.card_fin]
    rfl
  have hembL : Topology.IsEmbedding embL := Topology.IsEmbedding.subtypeVal
  have hdim_T : @topologicalKrullDim {v // v ∈ T} _ = topologicalKrullDim Z := by
    rw [← (hembL.homeomorphImage (etaPrimeMap ⁻¹' Z)).isHomeomorph.topologicalKrullDim_eq,
      ← topologicalKrullDim_eq_preimage_etaPrimeMap hn Z]
  rw [hdim_pre, AlgebraicGeometry.topologicalKrullDim_prod_affineZariski hU₂_cons hT_cons,
    hdim_U₂, hdim_T]

/-- Closed-subset specialization of `topologicalKrullDim_preimage_thetaCompMap`. -/
theorem topologicalKrullDim_preimage_thetaCompMap_of_isClosed {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n) {Z : Set (SigmaFin k n)}
    (hZ : IsClosed Z) :
    topologicalKrullDim (thetaCompMap k n ⁻¹' Z) =
      (2 : WithBot ℕ∞) + topologicalKrullDim Z :=
  topologicalKrullDim_preimage_thetaCompMap hn
    (isConstructible_image_of_isClosed_distinctTuple (hZ.preimage (continuous_thetaCompMap k n)))

/-- **Equation `\eqref{13082022}`** (dimension-subtraction form, line 1095): if
`Subtype.val '' ((thetaCompMap k n) ⁻¹' Z)` is Zariski-constructible and
$\dim((\theta' \circ \theta)^{-1}(Z)) = d + 2$, then $\dim(Z) = d$. -/
theorem topologicalKrullDim_sigmaFin_of_preimage_thetaCompMap {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n d : ℕ} (hn : 2 ≤ n) {Z : Set (SigmaFin k n)}
    (hZ : @Topology.IsConstructible (Fin n → k) (affineZariskiTopology k (Fin n))
      (Subtype.val '' (thetaCompMap k n ⁻¹' Z)))
    (hdim : topologicalKrullDim (thetaCompMap k n ⁻¹' Z) = ((d + 2 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim Z = ((d : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_preimage_thetaCompMap hn hZ] at hdim
  cases hx : topologicalKrullDim Z using WithBot.recBotCoe with
  | bot =>
    rw [hx] at hdim
    exact absurd hdim WithBot.bot_ne_coe
  | coe a =>
    cases a using ENat.recTopCoe with
    | top =>
      rw [hx] at hdim
      have h1 : (2 : ℕ∞) + ⊤ = ((d + 2 : ℕ) : ℕ∞) := WithBot.coe_inj.mp hdim
      rw [add_top] at h1
      exact absurd h1 (ENat.top_ne_natCast (d + 2))
    | coe m =>
      rw [hx] at hdim
      have h1 : ((2 + m : ℕ) : ℕ∞) = ((d + 2 : ℕ) : ℕ∞) := WithBot.coe_inj.mp hdim
      have hm : 2 + m = d + 2 := ENat.natCast_inj.mp h1
      exact congrArg (fun t : ℕ ↦ (t : WithBot ℕ∞)) (by omega)

/-- Closed-subset specialization of `topologicalKrullDim_sigmaFin_of_preimage_thetaCompMap`. -/
theorem topologicalKrullDim_sigmaFin_of_isClosed_preimage_thetaCompMap {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n d : ℕ} (hn : 2 ≤ n) {Z : Set (SigmaFin k n)}
    (hZ : IsClosed Z)
    (hdim : topologicalKrullDim (thetaCompMap k n ⁻¹' Z) = ((d + 2 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim Z = ((d : ℕ) : WithBot ℕ∞) :=
  topologicalKrullDim_sigmaFin_of_preimage_thetaCompMap hn
    (isConstructible_image_of_isClosed_distinctTuple (hZ.preimage (continuous_thetaCompMap k n)))
    hdim

end FiniteGroupQuotientDim

end Papers.arxiv_2301_12771
