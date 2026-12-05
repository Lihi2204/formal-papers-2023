module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Miller S. T. da Silva, "On the
   Extremality of the Tensor Product of Quantum Channels", arXiv:2305.05795 (v1),
   https://arxiv.org/abs/2305.05795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import Papers.arxiv_2305_05795.GramAndConvex

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Completely Positive, Trace-Preserving, and Unital Map Sets, Duality, and Choi Rank

Formalization of Section 2.3 of `arXiv:2305.05795v1`:

1. **Sets of CP, CPT, UCP, and UCPT maps**: `cpSet`, `cptSet`, `ucpSet`, `ucptSet`, and
   `ucptEndSet` in the finite-dimensional operator space
   `CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ`.
2. **Kraus representations, Choi matrix flattening, and Choi rank**: `flatChoi`, span invariance
   of Kraus representations (`span_range_eq_of_schrodingerKrausMap_eq`), Choi rank `choiRank`,
   minimal linearly independent Kraus decompositions (`exists_linearIndependent_schrodingerKraus`,
   `card_eq_choiRank_iff_linearIndependent`), and multiplicativity under tensor product
   (`choiRank_kronecker`).
3. **Heisenberg duality, tensor closure, convexity, and compactness**: `linearDual`, CP duality
   (`dual_schrodingerKrausMap`, `mem_cpSet_iff_linearDual_mem_cpSet`), Kraus tensor products
   (`kronecker_schrodingerKrausMap`), dual of tensor products (`dual_kronecker`), convexity and
   compactness of `cptSet`, `ucpSet`, and `ucptEndSet`, CPT–UCP anti-linear duality
   (`mem_cptSet_iff_linearDual_mem_ucpSet`), dimension equality for UCPT maps
   (`card_eq_of_nonempty_ucptSet`), and closure under Kronecker tensor products.

## Main declarations

- `cpSet`, `cptSet`, `ucpSet`, `ucptSet`, `ucptEndSet`.
- `flatChoi`, `span_range_eq_of_schrodingerKrausMap_eq`, `choiRank`,
  `exists_linearIndependent_schrodingerKraus`, `card_eq_choiRank_iff_linearIndependent`,
  `choiRank_kronecker`.
- `linearDual`, `dual_schrodingerKrausMap`, `mem_cpSet_iff_linearDual_mem_cpSet`,
  `kronecker_schrodingerKrausMap`, `dual_kronecker`, `convex_cptSet`, `isCompact_cptSet`,
  `kronecker_mem_cptSet`, `mem_cptSet_iff_linearDual_mem_ucpSet`, `convex_ucpSet`,
  `isCompact_ucpSet`, `kronecker_mem_ucpSet`, `card_eq_of_nonempty_ucptSet`,
  `convex_ucptEndSet`, `isCompact_ucptEndSet`, `kronecker_mem_ucptSet`.

## Source correspondence

Corresponds to
`on_the_extremality_of_the_tensor_product_of_quantum_channels.tex`
(`arXiv:2305.05795v1`), Section 2.3:
- `\label{lemma: duality of cps}`: `dual_schrodingerKrausMap`,
  `mem_cpSet_iff_linearDual_mem_cpSet`.
- `\label{lemma: tensor product operation elements}`: `kronecker_schrodingerKrausMap`.
- `\label{corollary: CR of tensor product}`: `choiRank_kronecker`.
- `\label{lemma: dual of tensor of cp maps}`: `dual_kronecker`.
- `\label{lemma: tensor product of cpt}`: `kronecker_mem_cptSet`.
- `\label{prop: duality cpt ucp}`: `mem_cptSet_iff_linearDual_mem_ucpSet`.
- `\label{lemma: tensor product of ucp}`: `kronecker_mem_ucpSet`.
- `\label{lemma: tensor product of ucpt}`: `kronecker_mem_ucptSet`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2305_05795

scoped instance instFiniteDimensionalCStarMatrix
    (m n : Type*) [Finite m] [Finite n] :
    FiniteDimensional ℂ (CStarMatrix m n ℂ) := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact LinearEquiv.finiteDimensional (hsToEuclidean m n).symm

scoped instance instFiniteDimensionalRealCStarMatrix
    (m n : Type*) [Finite m] [Finite n] :
    FiniteDimensional ℝ (CStarMatrix m n ℂ) :=
  Module.Finite.trans ℂ (CStarMatrix m n ℂ)

/-! ### Sets of CP, CPT, UCP, and UCPT maps -/

section MapSets

variable (n k : Type*) [Fintype n] [Fintype k]

/-- The set $CP(X, Y)$ of completely positive maps in
`CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ`. -/
def cpSet : Set (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :=
  {Φ | ∃ φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ, φ.toLinearMap = Φ.toLinearMap}

/-- The set $CPT(X, Y)$ of completely positive trace-preserving maps in
`CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ`. -/
def cptSet : Set (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :=
  {Φ | ∃ φ : QuantumInformation.QuantumChannel n k, φ.toCP.toLinearMap = Φ.toLinearMap}

/-- The set $UCP(X, Y)$ of unital completely positive maps in
`CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ`. -/
def ucpSet [DecidableEq n] [DecidableEq k] :
    Set (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :=
  {Φ | ∃ φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ,
    φ.toLinearMap = Φ.toLinearMap ∧ φ 1 = 1}

/-- The set $UCPT(X, Y) = UCP(X, Y) \cap CPT(X, Y)$ of unital completely positive trace-preserving
maps. -/
def ucptSet [DecidableEq n] [DecidableEq k] :
    Set (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :=
  ucpSet n k ∩ cptSet n k

/-- The set $UCPT(X) = UCPT(X, X)$ of unital quantum channels on `CStarMatrix n n ℂ`. -/
def ucptEndSet [DecidableEq n] :
    Set (CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ) :=
  ucptSet n n

variable {n k}

/-- Membership characterization for `cpSet`. -/
theorem mem_cpSet_iff {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ} :
    Φ ∈ cpSet n k ↔
      ∃ φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ, φ.toLinearMap = Φ.toLinearMap :=
  Iff.rfl

/-- Membership characterization for `cptSet`. -/
theorem mem_cptSet_iff {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ} :
    Φ ∈ cptSet n k ↔
      ∃ φ : QuantumInformation.QuantumChannel n k, φ.toCP.toLinearMap = Φ.toLinearMap :=
  Iff.rfl

/-- Equivalent characterization of `cptSet` as `cpSet` intersected with `IsTracePreserving`. -/
theorem mem_cptSet_iff_mem_cpSet_and_isTracePreserving
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ} :
    Φ ∈ cptSet n k ↔ Φ ∈ cpSet n k ∧ QuantumInformation.IsTracePreserving Φ.toLinearMap := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨⟨φ.toCP, hφ⟩, hφ ▸ φ.isTracePreserving⟩
  · rintro ⟨⟨φ, hφ⟩, htp⟩
    exact ⟨QuantumInformation.QuantumChannel.mk φ (hφ.symm ▸ htp), hφ⟩

/-- The continuous linear map of any `QuantumChannel n k` belongs to `cptSet n k`. -/
theorem toContinuousLinearMap_mem_cptSet (φ : QuantumInformation.QuantumChannel n k) :
    LinearMap.toContinuousLinearMap φ.toCP.toLinearMap ∈ cptSet n k :=
  ⟨φ, rfl⟩

/-- Membership characterization for `ucpSet`. -/
theorem mem_ucpSet_iff [DecidableEq n] [DecidableEq k]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ} :
    Φ ∈ ucpSet n k ↔
      ∃ φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ,
        φ.toLinearMap = Φ.toLinearMap ∧ φ 1 = 1 :=
  Iff.rfl

/-- Equivalent characterization of `ucpSet` as `cpSet` intersected with unitality `Φ 1 = 1`. -/
theorem mem_ucpSet_iff_mem_cpSet_and_one [DecidableEq n] [DecidableEq k]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ} :
    Φ ∈ ucpSet n k ↔ Φ ∈ cpSet n k ∧ Φ 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, h1⟩
    have hΦ1 : Φ 1 = 1 := by
      calc Φ 1 = Φ.toLinearMap 1 := rfl
        _ = φ.toLinearMap 1 := by rw [← hφ]
        _ = φ 1 := rfl
        _ = 1 := h1
    exact ⟨⟨φ, hφ⟩, hΦ1⟩
  · rintro ⟨⟨φ, hφ⟩, h1⟩
    have hφ1 : φ 1 = 1 := by
      calc φ 1 = φ.toLinearMap 1 := rfl
        _ = Φ.toLinearMap 1 := by rw [hφ]
        _ = Φ 1 := rfl
        _ = 1 := h1
    exact ⟨φ, hφ, hφ1⟩

/-- Membership characterization for `ucptSet`. -/
theorem mem_ucptSet_iff [DecidableEq n] [DecidableEq k]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ} :
    Φ ∈ ucptSet n k ↔ Φ ∈ ucpSet n k ∧ Φ ∈ cptSet n k :=
  Iff.rfl

/-- Membership characterization for `ucptEndSet`. -/
theorem mem_ucptEndSet_iff [DecidableEq n]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ} :
    Φ ∈ ucptEndSet n ↔ Φ ∈ ucpSet n n ∧ Φ ∈ cptSet n n :=
  Iff.rfl

/-- A unital quantum channel `φ : QuantumChannel n n` with `φ 1 = 1` lies in `ucptEndSet n`. -/
theorem toContinuousLinearMap_mem_ucptEndSet [DecidableEq n]
    (φ : QuantumInformation.QuantumChannel n n) (h1 : φ 1 = 1) :
    LinearMap.toContinuousLinearMap φ.toCP.toLinearMap ∈ ucptEndSet n :=
  ⟨⟨φ.toCP, rfl, h1⟩, ⟨φ, rfl⟩⟩

end MapSets

/-! ### Choi flattening, span invariance of Kraus operators, and Choi rank -/

section ChoiRank

/-- Flattened Choi matrix in `CStarMatrix (n × k) (n × k) ℂ` of a linear map
`Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ`. -/
def flatChoi {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    CStarMatrix (n × k) (n × k) ℂ :=
  CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)

/-- Entrywise evaluation of `flatChoi Φ`. -/
@[simp, grind =] theorem flatChoi_apply {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) (p q : n × k) :
    flatChoi Φ p q = Φ (CStarMatrix.stdBasis p.1 q.1) p.2 q.2 := rfl

/-- Vectorization of a Kraus matrix `K : CStarMatrix k n ℂ` as a vector `(n × k) → ℂ`
sending `(i, a)` to `K a i`. -/
def krausVec {n k : Type*} (K : CStarMatrix k n ℂ) : (n × k) → ℂ :=
  fun p ↦ K p.2 p.1

/-- `krausVec` is a `ℂ`-linear equivalence `CStarMatrix k n ℂ ≃ₗ[ℂ] ((n × k) → ℂ)`. -/
def krausVecLinearEquiv (n k : Type*) : CStarMatrix k n ℂ ≃ₗ[ℂ] ((n × k) → ℂ) where
  toFun := krausVec
  invFun v := CStarMatrix.ofMatrix (Matrix.of fun a i ↦ v (i, a))
  left_inv K := by ext a i; rfl
  right_inv v := by ext ⟨i, a⟩; rfl
  map_add' _ _ := by ext ⟨i, a⟩; rfl
  map_smul' _ _ := by ext ⟨i, a⟩; rfl

/-- The flattened Choi matrix of `CStarMatrix.schrodingerKrausLinearMap E` equals the sum of
rank-one outer products `∑ s, CStarMatrix.pureState (krausVec (E s))`. -/
theorem flatChoi_schrodingerKrausLinearMap {ι n k : Type*}
    [Fintype ι] [Fintype n] [Fintype k] [DecidableEq n]
    (E : ι → CStarMatrix k n ℂ) :
    flatChoi (CStarMatrix.schrodingerKrausLinearMap E) =
      ∑ s : ι, CStarMatrix.pureState (krausVec (E s)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [flatChoi_apply, CStarMatrix.schrodingerKrausLinearMap_apply, CStarMatrix.sum_apply,
    CStarMatrix.pureState_apply, krausVec]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hL (m : n) : (E s * CStarMatrix.stdBasis i j) a m = if m = j then E s a i else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
    · simp only [CStarMatrix.stdBasis_apply, true_and]
      by_cases hmj : j = m
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
    · intro r _ hr
      simp [CStarMatrix.stdBasis_apply, Ne.symm hr]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [CStarMatrix.mul_apply]
  simp_rw [hL, CStarMatrix.conjTranspose_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hm; simp [hm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma dotProduct_flatChoi_schrodingerKraus_eq_sum
    {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k] [DecidableEq n]
    (E : ι → CStarMatrix k n ℂ) (v : (n × k) → ℂ) :
    star v ⬝ᵥ (CStarMatrix.ofMatrix.symm (flatChoi (CStarMatrix.schrodingerKrausLinearMap E))) *ᵥ
        v =
      ∑ s : ι, star (∑ p : n × k, star (krausVec (E s) p) * v p) *
        (∑ p : n × k, star (krausVec (E s) p) * v p) := by
  rw [flatChoi_schrodingerKrausLinearMap]
  simp only [dotProduct, Matrix.mulVec, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply,
    CStarMatrix.pureState_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum,
    star_mul, star_star]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (n × k))) (t := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma sum_star_mul_eq_zero_iff {γ : Type*} [Fintype γ] (z : γ → ℂ) :
    (∑ g : γ, star (z g) * z g) = 0 ↔ ∀ g : γ, z g = 0 := by
  refine ⟨fun hsum g ↦ ?_, fun hz ↦ by simp [hz]⟩
  have hre : (∑ g : γ, star (z g) * z g).re = 0 := by rw [hsum]; rfl
  rw [Complex.re_sum] at hre
  have hnonneg : ∀ g ∈ (Finset.univ : Finset γ), 0 ≤ (star (z g) * z g).re := fun g _ ↦ by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add]
    nlinarith [sq_nonneg (z g).re, sq_nonneg (z g).im]
  have hg0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre g (Finset.mem_univ g)
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add] at hg0
  have hre0 : (z g).re = 0 := by nlinarith [sq_nonneg (z g).re, sq_nonneg (z g).im]
  have him0 : (z g).im = 0 := by nlinarith [sq_nonneg (z g).re, sq_nonneg (z g).im]
  exact Complex.ext hre0 him0

/-- Two finite Schrödinger–Kraus families representing the same completely positive map span the
exact same `ℂ`-subspace of `CStarMatrix k n ℂ`. -/
theorem span_range_eq_of_schrodingerKrausMap_eq {ι κ n k : Type*}
    [Fintype ι] [Fintype κ] [Fintype n] [Fintype k]
    {E : ι → CStarMatrix k n ℂ} {F : κ → CStarMatrix k n ℂ}
    (h : CStarMatrix.schrodingerKrausMap E = CStarMatrix.schrodingerKrausMap F) :
    Submodule.span ℂ (Set.range E) = Submodule.span ℂ (Set.range F) := by
  classical
  have hlin : CStarMatrix.schrodingerKrausLinearMap E = CStarMatrix.schrodingerKrausLinearMap F :=
    congrArg CompletelyPositiveMap.toLinearMap h
  have hchoi : flatChoi (CStarMatrix.schrodingerKrausLinearMap E) =
      flatChoi (CStarMatrix.schrodingerKrausLinearMap F) :=
    congrArg flatChoi hlin
  let e := krausVecLinearEquiv n k
  suffices hvec : Submodule.span ℂ (Set.range (e ∘ E)) = Submodule.span ℂ (Set.range (e ∘ F)) by
    have hmap := congrArg (Submodule.map e.symm.toLinearMap) hvec
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at hmap
    simpa [Function.comp_def] using hmap
  have horth : ∀ v : (n × k) → ℂ,
      (∀ s : ι, ∑ p : n × k, star (e (E s) p) * v p = 0) ↔
        (∀ t : κ, ∑ p : n × k, star (e (F t) p) * v p = 0) := by
    intro v
    have hquad :
        (∑ s : ι, star (∑ p : n × k, star (e (E s) p) * v p) *
          (∑ p : n × k, star (e (E s) p) * v p)) =
        (∑ t : κ, star (∑ p : n × k, star (e (F t) p) * v p) *
          (∑ p : n × k, star (e (F t) p) * v p)) := by
      change (∑ s : ι, star (∑ p : n × k, star (krausVec (E s) p) * v p) *
          (∑ p : n × k, star (krausVec (E s) p) * v p)) =
        (∑ t : κ, star (∑ p : n × k, star (krausVec (F t) p) * v p) *
          (∑ p : n × k, star (krausVec (F t) p) * v p))
      rw [← dotProduct_flatChoi_schrodingerKraus_eq_sum E v,
        ← dotProduct_flatChoi_schrodingerKraus_eq_sum F v, hchoi]
    have h1 := sum_star_mul_eq_zero_iff (fun s : ι ↦ ∑ p : n × k, star (e (E s) p) * v p)
    have h2 := sum_star_mul_eq_zero_iff (fun t : κ ↦ ∑ p : n × k, star (e (F t) p) * v p)
    have h0eq :
        ((∑ s : ι, star (∑ p : n × k, star (e (E s) p) * v p) *
          (∑ p : n × k, star (e (E s) p) * v p)) = 0) ↔
        ((∑ t : κ, star (∑ p : n × k, star (e (F t) p) * v p) *
          (∑ p : n × k, star (e (F t) p) * v p)) = 0) := by
      rw [hquad]
    exact h1.symm.trans (h0eq.trans h2)
  let V₁ : Submodule ℂ (EuclideanSpace ℂ (n × k)) :=
    Submodule.span ℂ (Set.range fun s ↦ WithLp.toLp 2 (e (E s)))
  let V₂ : Submodule ℂ (EuclideanSpace ℂ (n × k)) :=
    Submodule.span ℂ (Set.range fun t ↦ WithLp.toLp 2 (e (F t)))
  have horth_eq : V₁ᗮ = V₂ᗮ := by
    ext u
    simp only [V₁, V₂, Submodule.mem_orthogonal]
    have hiff_span (W : Set (EuclideanSpace ℂ (n × k))) :
        (∀ x ∈ Submodule.span ℂ W, ⟪x, u⟫_ℂ = 0) ↔ (∀ x ∈ W, ⟪x, u⟫_ℂ = 0) := by
      refine ⟨fun h x hx ↦ h x (Submodule.subset_span hx), fun h x hx ↦ ?_⟩
      induction hx using Submodule.span_induction with
      | mem y hy => exact h y hy
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    rw [hiff_span, hiff_span]
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, PiLp.inner_apply,
      RCLike.inner_apply]
    simpa [mul_comm] using horth (WithLp.ofLp u)
  have hV_eq : V₁ = V₂ := by
    rw [← Submodule.orthogonal_orthogonal V₁, ← Submodule.orthogonal_orthogonal V₂, horth_eq]
  let toLpEquiv : ((n × k) → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (n × k) :=
    (WithLp.linearEquiv 2 ℂ ((n × k) → ℂ)).symm
  have hmap := congrArg (Submodule.map toLpEquiv.symm.toLinearMap) hV_eq
  rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at hmap
  exact hmap

/-- The *Choi rank* $CR(\varphi)$ of a completely positive map
`φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ`, defined as the minimum number of Schrödinger–Kraus
operators needed to represent `φ`. -/
def choiRank {n k : Type*} [Fintype n] [Fintype k]
    (φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) : ℕ :=
  sInf {r : ℕ | ∃ E : Fin r → CStarMatrix k n ℂ, φ = CStarMatrix.schrodingerKrausMap E}

/-- Upper bound `choiRank φ ≤ Fintype.card ι` from any finite Schrödinger–Kraus family
representing `φ`. -/
theorem choiRank_le_of_schrodingerKraus {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k]
    {φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ} {E : ι → CStarMatrix k n ℂ}
    (hE : φ = CStarMatrix.schrodingerKrausMap E) :
    choiRank φ ≤ Fintype.card ι := by
  refine Nat.sInf_le ?_
  let e := Fintype.equivFin ι
  refine ⟨E ∘ e.symm, hE.trans ?_⟩
  ext X a b
  simp only [CStarMatrix.schrodingerKrausMap_apply, Function.comp_apply]
  exact congrArg (fun M : CStarMatrix k k ℂ ↦ M a b)
    (Equiv.sum_comp e.symm fun s ↦ E s * X * (E s).conjTranspose).symm

/-- Every completely positive map admits a linearly independent Schrödinger–Kraus family of
cardinality `choiRank φ`. -/
theorem exists_linearIndependent_schrodingerKraus {n k : Type*} [Fintype n] [Fintype k]
    (φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    ∃ E : Fin (choiRank φ) → CStarMatrix k n ℂ,
      LinearIndependent ℂ E ∧ φ = CStarMatrix.schrodingerKrausMap E := by
  have hne : {r : ℕ | ∃ E : Fin r → CStarMatrix k n ℂ,
      φ = CStarMatrix.schrodingerKrausMap E}.Nonempty := by
    obtain ⟨K, hK⟩ := φ.exists_schrodingerKraus
    let e := Fintype.equivFin (n × k)
    refine ⟨Fintype.card (n × k), K ∘ e.symm, ?_⟩
    ext X a b
    rw [hK X]
    simp only [CStarMatrix.schrodingerKrausMap_apply, Function.comp_apply]
    exact congrArg (fun M : CStarMatrix k k ℂ ↦ M a b)
      (Equiv.sum_comp e.symm fun s ↦ K s * X * (K s).conjTranspose).symm
  obtain ⟨E, hE⟩ : ∃ E : Fin (choiRank φ) → CStarMatrix k n ℂ,
      φ = CStarMatrix.schrodingerKrausMap E := Nat.sInf_mem hne
  refine ⟨E, ?_, hE⟩
  by_contra hdep
  have hdep' : ¬∀ g : Fin (choiRank φ) → ℂ, ∑ i, g i • E i = 0 → ∀ i, g i = 0 :=
    fun h ↦ hdep (Fintype.linearIndependent_iff.mpr h)
  push Not at hdep'
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := hdep'
  have hcard_pos : 0 < choiRank φ := Fin.pos i₀
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  have hle_m : choiRank φ ≤ m := by
    let b : Fin (choiRank φ) → ℂ := fun i ↦ -(c i / c i₀)
    have hb_sum : E i₀ = ∑ i ∈ Finset.univ.erase i₀, b i • E i := by
      have h0 : c i₀ • E i₀ + ∑ i ∈ Finset.univ.erase i₀, c i • E i = 0 :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ c i • E i) (Finset.mem_univ i₀)).trans hc_sum
      calc E i₀ = (c i₀)⁻¹ • (c i₀ • E i₀) := by rw [smul_smul, inv_mul_cancel₀ hi₀, one_smul]
        _ = (c i₀)⁻¹ • (-∑ i ∈ Finset.univ.erase i₀, c i • E i) := by
            rw [eq_neg_of_add_eq_zero_left h0]
        _ = ∑ i ∈ Finset.univ.erase i₀, b i • E i := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [b]; rw [smul_smul, neg_smul]; congr 2; rw [div_eq_mul_inv]; ring
    let α : ℝ := ∑ i ∈ Finset.univ.erase i₀, Complex.normSq (b i)
    have hα_nonneg : 0 ≤ α := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    let γ : ℝ := if α = 0 then 1 / 2 else (Real.sqrt (1 + α) - 1) / α
    have hγ_spec : 2 * γ + α * γ ^ 2 = 1 := by
      dsimp only [γ]
      split_ifs with hα0
      · norm_num [hα0]
      · have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
        have hsq : Real.sqrt (1 + α) ^ 2 = 1 + α := Real.sq_sqrt (by linarith)
        field_simp [hα_pos.ne']
        nlinarith
    let G : Fin (choiRank φ) → CStarMatrix k n ℂ := fun i ↦
      E i + ((γ : ℂ) * star (b i)) • E i₀
    suffices hG_eq : CStarMatrix.schrodingerKrausMap
        (fun p : {i : Fin (choiRank φ) // i ≠ i₀} ↦ G p.1) =
        CStarMatrix.schrodingerKrausMap E by
      have hcard_sub : Fintype.card {i : Fin (choiRank φ) // i ≠ i₀} = m := by
        simp [Fintype.card_subtype_compl, hm]
      exact hcard_sub ▸ choiRank_le_of_schrodingerKraus (hE.trans hG_eq.symm)
    ext X : 1
    simp only [CStarMatrix.schrodingerKrausMap_apply]
    have hsum_sub :
        (∑ x : {i : Fin (choiRank φ) // i ≠ i₀}, G x.1 * X * (G x.1).conjTranspose) =
          ∑ i ∈ Finset.univ.erase i₀, G i * X * (G i).conjTranspose :=
      (Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp)
        (fun i ↦ G i * X * (G i).conjTranspose)).symm
    rw [hsum_sub]
    apply CStarMatrix.ofMatrix.symm.injective
    let Em : Fin (choiRank φ) → Matrix k n ℂ := fun i ↦ CStarMatrix.ofMatrix.symm (E i)
    let Xm : Matrix n n ℂ := CStarMatrix.ofMatrix.symm X
    let Gm : Fin (choiRank φ) → Matrix k n ℂ := fun i ↦
      Em i + ((γ : ℂ) * star (b i)) • Em i₀
    have hbm_sum : Em i₀ = ∑ i ∈ Finset.univ.erase i₀, b i • Em i :=
      congrArg CStarMatrix.ofMatrix.symm hb_sum
    have hterm (i : Fin (choiRank φ)) :
        Gm i * Xm * (Gm i)ᴴ =
          Em i * Xm * (Em i)ᴴ +
            ((γ : ℂ) * star (b i)) • (Em i₀ * Xm * (Em i)ᴴ) +
            ((γ : ℂ) * b i) • (Em i * Xm * (Em i₀)ᴴ) +
            ((γ : ℂ) ^ 2 * (Complex.normSq (b i) : ℂ)) •
              (Em i₀ * Xm * (Em i₀)ᴴ) := by
      have hstar_γ : star (γ : ℂ) = (γ : ℂ) := Complex.conj_ofReal γ
      have hnorm : star (b i) * b i = (Complex.normSq (b i) : ℂ) :=
        Complex.normSq_eq_conj_mul_self.symm
      dsimp only [Gm]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_mul, hstar_γ, star_star,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      have hcoef : b i * (γ : ℂ) * ((γ : ℂ) * star (b i)) =
          (γ : ℂ) ^ 2 * (Complex.normSq (b i) : ℂ) := by
        calc b i * (γ : ℂ) * ((γ : ℂ) * star (b i))
            = (γ : ℂ) ^ 2 * (star (b i) * b i) := by ring
          _ = (γ : ℂ) ^ 2 * (Complex.normSq (b i) : ℂ) := by rw [hnorm]
      rw [hcoef, mul_comm (b i) (γ : ℂ)]
      abel
    have htotal :
        ∑ i ∈ Finset.univ.erase i₀, Gm i * Xm * (Gm i)ᴴ =
          (∑ i ∈ Finset.univ.erase i₀, Em i * Xm * (Em i)ᴴ) +
            Em i₀ * Xm * (Em i₀)ᴴ := by
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 :
          ∑ i ∈ Finset.univ.erase i₀,
              ((γ : ℂ) * star (b i)) • (Em i₀ * Xm * (Em i)ᴴ) =
            (γ : ℂ) • (Em i₀ * Xm * (Em i₀)ᴴ) := by
        have hsum_b : ∑ i ∈ Finset.univ.erase i₀, star (b i) • (Em i)ᴴ = (Em i₀)ᴴ := by
          rw [hbm_sum, Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.conjTranspose_smul]
        calc ∑ i ∈ Finset.univ.erase i₀,
                ((γ : ℂ) * star (b i)) • (Em i₀ * Xm * (Em i)ᴴ)
            = (γ : ℂ) • ∑ i ∈ Finset.univ.erase i₀,
                Em i₀ * Xm * (star (b i) • (Em i)ᴴ) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.mul_smul, smul_smul]
          _ = (γ : ℂ) • (Em i₀ * Xm * ∑ i ∈ Finset.univ.erase i₀,
                star (b i) • (Em i)ᴴ) := by
              rw [Matrix.mul_sum]
          _ = (γ : ℂ) • (Em i₀ * Xm * (Em i₀)ᴴ) := by rw [hsum_b]
      have h2 :
          ∑ i ∈ Finset.univ.erase i₀,
              ((γ : ℂ) * b i) • (Em i * Xm * (Em i₀)ᴴ) =
            (γ : ℂ) • (Em i₀ * Xm * (Em i₀)ᴴ) := by
        calc ∑ i ∈ Finset.univ.erase i₀,
                ((γ : ℂ) * b i) • (Em i * Xm * (Em i₀)ᴴ)
            = (γ : ℂ) • ∑ i ∈ Finset.univ.erase i₀,
                (b i • Em i) * Xm * (Em i₀)ᴴ := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul]
          _ = (γ : ℂ) • ((∑ i ∈ Finset.univ.erase i₀, b i • Em i) * Xm * (Em i₀)ᴴ) := by
              rw [Matrix.sum_mul, Matrix.sum_mul]
          _ = (γ : ℂ) • (Em i₀ * Xm * (Em i₀)ᴴ) := by rw [← hbm_sum]
      have h3 :
          ∑ i ∈ Finset.univ.erase i₀,
              ((γ : ℂ) ^ 2 * (Complex.normSq (b i) : ℂ)) • (Em i₀ * Xm * (Em i₀)ᴴ) =
            ((α : ℂ) * (γ : ℂ) ^ 2) • (Em i₀ * Xm * (Em i₀)ᴴ) := by
        rw [← Finset.sum_smul, ← Finset.mul_sum]
        have hsum_α : ∑ i ∈ Finset.univ.erase i₀, (Complex.normSq (b i) : ℂ) = (α : ℂ) := by
          simp [α]
        rw [hsum_α, mul_comm]
      have hcomb : ((γ : ℂ) + ((γ : ℂ) + (α : ℂ) * (γ : ℂ) ^ 2)) = 1 := by
        exact_mod_cast (show γ + (γ + α * γ ^ 2) = 1 by linarith)
      rw [h1, h2, h3, add_assoc, add_assoc, ← add_smul, ← add_smul, hcomb, one_smul]
    change ∑ i ∈ Finset.univ.erase i₀, Gm i * Xm * (Gm i)ᴴ = ∑ s, Em s * Xm * (Em s)ᴴ
    rw [htotal, add_comm, Finset.add_sum_erase Finset.univ (fun i ↦ Em i * Xm * (Em i)ᴴ)
      (Finset.mem_univ i₀)]
  omega

/-- Any Schrödinger–Kraus family representing `φ` has cardinality at least `choiRank φ`, with
equality if and only if the family is linearly independent (Section 2.3 of `arXiv:2305.05795v1`). -/
theorem card_eq_choiRank_iff_linearIndependent {ι n k : Type*}
    [Fintype ι] [Fintype n] [Fintype k]
    {φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ} {E : ι → CStarMatrix k n ℂ}
    (hE : φ = CStarMatrix.schrodingerKrausMap E) :
    Fintype.card ι = choiRank φ ↔ LinearIndependent ℂ E := by
  obtain ⟨B, hB_li, hB_eq⟩ := exists_linearIndependent_schrodingerKraus φ
  have hspan : Submodule.span ℂ (Set.range E) = Submodule.span ℂ (Set.range B) :=
    span_range_eq_of_schrodingerKrausMap_eq (hE.symm.trans hB_eq)
  have hfinrank : Module.finrank ℂ (Submodule.span ℂ (Set.range E)) = choiRank φ := by
    rw [hspan, finrank_span_eq_card hB_li, Fintype.card_fin]
  rw [← hfinrank]
  exact (linearIndependent_iff_card_eq_finrank_span (R := ℂ) (b := E)).symm

end ChoiRank

/-! ### Duality, tensor products, convexity, and compactness -/

section DualityAndTensor

/-- Heisenberg dual on linear maps `CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ`, extending
`CompletelyPositiveMap.dual`. -/
def linearDual {n k : Type*} [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    CStarMatrix k k ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    CStarMatrix.trace (Φ (@CStarMatrix.stdBasis n (Classical.decEq n) j i) * X))
  map_add' X Y := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply,
      CStarMatrix.mul_add, CStarMatrix.trace_add]
  map_smul' c X := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, RingHom.id_apply,
      CStarMatrix.smul_apply, CStarMatrix.mul_smul, CStarMatrix.trace_smul, smul_eq_mul]

/-- Entrywise evaluation of `linearDual Φ X`. -/
@[simp, grind =] theorem linearDual_apply {n k : Type*} [Fintype k] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) (X : CStarMatrix k k ℂ) (i j : n) :
    linearDual Φ X i j = CStarMatrix.trace (Φ (CStarMatrix.stdBasis j i) * X) :=
  congrArg (fun d ↦ CStarMatrix.trace (Φ (@CStarMatrix.stdBasis n d j i) * X))
    (Subsingleton.elim (Classical.decEq n) ‹DecidableEq n›)

/-- `linearDual` agrees with `CompletelyPositiveMap.dual` on completely positive maps. -/
@[simp] theorem linearDual_toLinearMap {n k : Type*} [Fintype n] [Fintype k]
    (φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    linearDual φ.toLinearMap = φ.dual.toLinearMap := by
  classical
  ext X i j
  rw [linearDual_apply]
  change CStarMatrix.trace (φ (CStarMatrix.stdBasis j i) * X) = φ.dual X i j
  rw [CompletelyPositiveMap.dual_apply]

/-- Trace duality `trace (ρ * linearDual Φ X) = trace (Φ ρ * X)` for all linear maps `Φ`. -/
theorem trace_mul_linearDual {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ)
    (ρ : CStarMatrix n n ℂ) (X : CStarMatrix k k ℂ) :
    CStarMatrix.trace (ρ * linearDual Φ X) = CStarMatrix.trace (Φ ρ * X) := by
  classical
  calc CStarMatrix.trace (ρ * linearDual Φ X)
      = CStarMatrix.trace ((∑ i, ∑ j, ρ i j • CStarMatrix.stdBasis i j) * linearDual Φ X) := by
        rw [← CStarMatrix.matrix_eq_sum_stdBasis ρ]
    _ = ∑ i, ∑ j, ρ i j * CStarMatrix.trace (CStarMatrix.stdBasis i j * linearDual Φ X) := by
        simp [Finset.sum_mul]
    _ = ∑ i, ∑ j, ρ i j * CStarMatrix.trace (Φ (CStarMatrix.stdBasis i j) * X) := by
        simp
    _ = CStarMatrix.trace ((∑ i, ∑ j, ρ i j • Φ (CStarMatrix.stdBasis i j)) * X) := by
        simp [Finset.sum_mul]
    _ = CStarMatrix.trace (Φ (∑ i, ∑ j, ρ i j • CStarMatrix.stdBasis i j) * X) := by
        simp [map_sum, map_smul]
    _ = CStarMatrix.trace (Φ ρ * X) := by
        rw [← CStarMatrix.matrix_eq_sum_stdBasis ρ]

/-- Double `linearDual` is the identity. -/
@[simp] theorem linearDual_linearDual {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    linearDual (linearDual Φ) = Φ := by
  ext ρ : 1
  rw [CStarMatrix.ext_iff_trace_mul_right]
  intro X
  calc CStarMatrix.trace (linearDual (linearDual Φ) ρ * X)
      = CStarMatrix.trace (X * linearDual (linearDual Φ) ρ) := CStarMatrix.trace_mul_comm _ _
    _ = CStarMatrix.trace (linearDual Φ X * ρ) := trace_mul_linearDual _ _ _
    _ = CStarMatrix.trace (ρ * linearDual Φ X) := CStarMatrix.trace_mul_comm _ _
    _ = CStarMatrix.trace (Φ ρ * X) := trace_mul_linearDual _ _ _

/-- Lemma 2.5 (`\label{lemma: duality of cps}`), Kraus part: the Heisenberg dual of
`CStarMatrix.schrodingerKrausMap E` has Kraus operators `(E s).conjTranspose`. -/
theorem dual_schrodingerKrausMap {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k]
    (E : ι → CStarMatrix k n ℂ) :
    (CStarMatrix.schrodingerKrausMap E).dual =
      CStarMatrix.schrodingerKrausMap fun s ↦ (E s).conjTranspose := by
  refine CompletelyPositiveMap.ext fun B ↦ ?_
  rw [CStarMatrix.ext_iff_trace_mul_left]
  intro A
  rw [CompletelyPositiveMap.trace_mul_dual]
  simp only [CStarMatrix.schrodingerKrausMap_apply]
  have hL :
      CStarMatrix.trace ((∑ s : ι, E s * A * (E s).conjTranspose) * B) =
        ∑ s : ι, CStarMatrix.trace (E s * A * (E s).conjTranspose * B) := by
    rw [Finset.sum_mul, CStarMatrix.trace_sum]
  have hR :
      CStarMatrix.trace
        (A * ∑ s : ι, (E s).conjTranspose * B * ((E s).conjTranspose).conjTranspose) =
        ∑ s : ι, CStarMatrix.trace
          (A * ((E s).conjTranspose * B * ((E s).conjTranspose).conjTranspose)) := by
    rw [Finset.mul_sum, CStarMatrix.trace_sum]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [CStarMatrix.trace_def]
  change (CStarMatrix.ofMatrix.symm (E s) * CStarMatrix.ofMatrix.symm A *
      (CStarMatrix.ofMatrix.symm (E s))ᴴ * CStarMatrix.ofMatrix.symm B).trace =
    (CStarMatrix.ofMatrix.symm A * ((CStarMatrix.ofMatrix.symm (E s))ᴴ *
      CStarMatrix.ofMatrix.symm B * (CStarMatrix.ofMatrix.symm (E s))ᴴᴴ)).trace
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm (CStarMatrix.ofMatrix.symm (E s)), Matrix.mul_assoc]

/-- Lemma 2.5 (`\label{lemma: duality of cps}`): a map `Φ` is completely positive if and
only if its Heisenberg dual `linearDual Φ.toLinearMap` is completely positive. -/
theorem mem_cpSet_iff_linearDual_mem_cpSet {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :
    Φ ∈ cpSet n k ↔ LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap) ∈ cpSet k n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.dual, ?_⟩
    change φ.dual.toLinearMap = linearDual Φ.toLinearMap
    rw [← hφ, linearDual_toLinearMap]
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.dual, ?_⟩
    have hψ' : ψ.toLinearMap = linearDual Φ.toLinearMap := hψ
    calc ψ.dual.toLinearMap = linearDual ψ.toLinearMap := (linearDual_toLinearMap ψ).symm
      _ = linearDual (linearDual Φ.toLinearMap) := by rw [hψ']
      _ = Φ.toLinearMap := linearDual_linearDual Φ.toLinearMap

/-- Lemma 2.6 (`\label{lemma: tensor product operation elements}`): the Kronecker tensor product
of two Schrödinger–Kraus CP maps is represented by the Kronecker products of their Kraus
operators. -/
theorem kronecker_schrodingerKrausMap {ι κ n₁ k₁ n₂ k₂ : Type*}
    [Fintype ι] [Fintype κ] [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (E : ι → CStarMatrix k₁ n₁ ℂ) (F : κ → CStarMatrix k₂ n₂ ℂ) :
    (CStarMatrix.schrodingerKrausMap E).kronecker (CStarMatrix.schrodingerKrausMap F) =
      CStarMatrix.schrodingerKrausMap fun p : ι × κ ↦
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (E p.1) ⊗ₖ
          CStarMatrix.ofMatrix.symm (F p.2)) := by
  classical
  refine CompletelyPositiveMap.ext fun X ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  rw [CompletelyPositiveMap.kronecker_stdBasis, CStarMatrix.schrodingerKrausMap_apply,
    CStarMatrix.schrodingerKrausMap_apply, CStarMatrix.schrodingerKrausMap_apply,
    Fintype.sum_prod_type]
  have hterm (s : ι) (t : κ) :
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (E s) ⊗ₖ CStarMatrix.ofMatrix.symm (F t)) *
          CStarMatrix.stdBasis a b *
          (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (E s) ⊗ₖ
            CStarMatrix.ofMatrix.symm (F t))).conjTranspose =
        CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm
              (E s * CStarMatrix.stdBasis a.1 b.1 * (E s).conjTranspose) ⊗ₖ
            CStarMatrix.ofMatrix.symm
              (F t * CStarMatrix.stdBasis a.2 b.2 * (F t).conjTranspose)) := by
    apply CStarMatrix.ofMatrix.symm.injective
    have hbasis : CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis a b) =
        Matrix.single a.1 b.1 (1 : ℂ) ⊗ₖ Matrix.single a.2 b.2 (1 : ℂ) := by
      change Matrix.single a b (1 : ℂ) = _
      rw [Matrix.single_kronecker_single, mul_one]
    change (CStarMatrix.ofMatrix.symm (E s) ⊗ₖ CStarMatrix.ofMatrix.symm (F t)) *
        CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis a b) *
        (CStarMatrix.ofMatrix.symm (E s) ⊗ₖ CStarMatrix.ofMatrix.symm (F t)).conjTranspose =
      (CStarMatrix.ofMatrix.symm (E s) * Matrix.single a.1 b.1 (1 : ℂ) *
          (CStarMatrix.ofMatrix.symm (E s)).conjTranspose) ⊗ₖ
        (CStarMatrix.ofMatrix.symm (F t) * Matrix.single a.2 b.2 (1 : ℂ) *
          (CStarMatrix.ofMatrix.symm (F t)).conjTranspose)
    rw [hbasis, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
  simp_rw [hterm]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Corollary 2.7 (`\label{corollary: CR of tensor product}`): the Choi rank is multiplicative
under the Kronecker tensor product of completely positive maps:
$CR(\varepsilon \otimes \varepsilon') = CR(\varepsilon) CR(\varepsilon')$. -/
theorem choiRank_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (φ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (ψ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    choiRank (φ.kronecker ψ) = choiRank φ * choiRank ψ := by
  obtain ⟨E, hE_li, hE_eq⟩ := exists_linearIndependent_schrodingerKraus φ
  obtain ⟨F, hF_li, hF_eq⟩ := exists_linearIndependent_schrodingerKraus ψ
  have hkron : φ.kronecker ψ =
      CStarMatrix.schrodingerKrausMap fun p : Fin (choiRank φ) × Fin (choiRank ψ) ↦
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (E p.1) ⊗ₖ
          CStarMatrix.ofMatrix.symm (F p.2)) := by
    have hk := kronecker_schrodingerKrausMap E F
    rwa [← hE_eq, ← hF_eq] at hk
  have hli : LinearIndependent ℂ fun p : Fin (choiRank φ) × Fin (choiRank ψ) ↦
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (E p.1) ⊗ₖ
        CStarMatrix.ofMatrix.symm (F p.2)) :=
    linearIndependent_kronecker hE_li hF_li
  have hcard := (card_eq_choiRank_iff_linearIndependent hkron).mpr hli
  simpa [Fintype.card_prod] using hcard.symm

private lemma trace_ofMatrix_kronecker_mul {m₁ r₁ m₂ r₂ : Type*}
    [Fintype m₁] [Fintype r₁] [Fintype m₂] [Fintype r₂]
    (A₁ : Matrix m₁ r₁ ℂ) (A₂ : Matrix m₂ r₂ ℂ)
    (B₁ : Matrix r₁ m₁ ℂ) (B₂ : Matrix r₂ m₂ ℂ) :
    CStarMatrix.trace (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂) * CStarMatrix.ofMatrix (B₁ ⊗ₖ B₂)) =
      CStarMatrix.trace (CStarMatrix.ofMatrix A₁ * CStarMatrix.ofMatrix B₁) *
        CStarMatrix.trace (CStarMatrix.ofMatrix A₂ * CStarMatrix.ofMatrix B₂) := by
  simp only [CStarMatrix.trace_def]
  change ((A₁ ⊗ₖ A₂) * (B₁ ⊗ₖ B₂)).trace = (A₁ * B₁).trace * (A₂ * B₂).trace
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- Lemma 2.8 (`\label{lemma: dual of tensor of cp maps}`): the Heisenberg dual of a Kronecker
tensor product of completely positive maps equals the Kronecker tensor product of their duals:
$(\varepsilon \otimes \varepsilon')^\dagger = \varepsilon^\dagger \otimes \varepsilon'^\dagger$. -/
theorem dual_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (φ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (ψ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    (φ.kronecker ψ).dual = φ.dual.kronecker ψ.dual := by
  classical
  refine CompletelyPositiveMap.ext fun X ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  rw [CStarMatrix.ext_iff_trace_mul_left]
  intro Y
  rw [CStarMatrix.matrix_eq_sum_stdBasis Y, Finset.sum_mul, Finset.sum_mul,
    CStarMatrix.trace_sum, CStarMatrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, CStarMatrix.trace_sum, CStarMatrix.trace_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [CStarMatrix.smul_mul, CStarMatrix.smul_mul, CStarMatrix.trace_smul, CStarMatrix.trace_smul]
  congr 1
  rw [CompletelyPositiveMap.trace_mul_dual, CompletelyPositiveMap.kronecker_stdBasis,
    CompletelyPositiveMap.kronecker_stdBasis]
  have hbasis_ab : CStarMatrix.stdBasis a b =
      CStarMatrix.ofMatrix (Matrix.single a.1 b.1 (1 : ℂ) ⊗ₖ Matrix.single a.2 b.2 (1 : ℂ)) := by
    rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
  have hL_kron :
      CStarMatrix.trace (CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.stdBasis p.1 q.1)) ⊗ₖ
            CStarMatrix.ofMatrix.symm (ψ (CStarMatrix.stdBasis p.2 q.2))) *
        CStarMatrix.stdBasis a b) =
      CStarMatrix.trace (φ (CStarMatrix.stdBasis p.1 q.1) *
          CStarMatrix.ofMatrix (Matrix.single a.1 b.1 1)) *
        CStarMatrix.trace (ψ (CStarMatrix.stdBasis p.2 q.2) *
          CStarMatrix.ofMatrix (Matrix.single a.2 b.2 1)) := by
    rw [hbasis_ab, trace_ofMatrix_kronecker_mul, CStarMatrix.ofMatrix.apply_symm_apply,
      CStarMatrix.ofMatrix.apply_symm_apply]
  have hR_kron :
      CStarMatrix.trace (CStarMatrix.stdBasis p q *
        CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (φ.dual (CStarMatrix.stdBasis a.1 b.1)) ⊗ₖ
          CStarMatrix.ofMatrix.symm (ψ.dual (CStarMatrix.stdBasis a.2 b.2)))) =
      CStarMatrix.trace (CStarMatrix.ofMatrix (Matrix.single p.1 q.1 (1 : ℂ)) *
          φ.dual (CStarMatrix.stdBasis a.1 b.1)) *
        CStarMatrix.trace (CStarMatrix.ofMatrix (Matrix.single p.2 q.2 (1 : ℂ)) *
          ψ.dual (CStarMatrix.stdBasis a.2 b.2)) := by
    have hbasis_pq : CStarMatrix.stdBasis p q =
        CStarMatrix.ofMatrix (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
      rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
    rw [hbasis_pq, trace_ofMatrix_kronecker_mul, CStarMatrix.ofMatrix.apply_symm_apply,
      CStarMatrix.ofMatrix.apply_symm_apply]
  rw [hL_kron, hR_kron]
  have h1 : CStarMatrix.trace (φ (CStarMatrix.stdBasis p.1 q.1) *
      CStarMatrix.ofMatrix (Matrix.single a.1 b.1 1)) =
      CStarMatrix.trace (CStarMatrix.ofMatrix (Matrix.single p.1 q.1 (1 : ℂ)) *
        φ.dual (CStarMatrix.stdBasis a.1 b.1)) := by
    rw [← CStarMatrix.stdBasis_def, CompletelyPositiveMap.trace_mul_dual]; rfl
  have h2 : CStarMatrix.trace (ψ (CStarMatrix.stdBasis p.2 q.2) *
      CStarMatrix.ofMatrix (Matrix.single a.2 b.2 1)) =
      CStarMatrix.trace (CStarMatrix.ofMatrix (Matrix.single p.2 q.2 (1 : ℂ)) *
        ψ.dual (CStarMatrix.stdBasis a.2 b.2)) := by
    rw [← CStarMatrix.stdBasis_def, CompletelyPositiveMap.trace_mul_dual]; rfl
  rw [h1, h2]

/-- Section 2.3.1 (Proposition 2.9): $CPT(X, Y)$ is convex. -/
theorem convex_cptSet (n k : Type*) [Fintype n] [Fintype k] :
    Convex ℝ (cptSet n k) := by
  rintro Φ₁ ⟨φ₁, hφ₁⟩ Φ₂ ⟨φ₂, hφ₂⟩ a b ha hb hab
  let ψ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ :=
    CompletelyPositiveMap.addCP (CompletelyPositiveMap.smulNonneg a ha φ₁.toCP)
      (CompletelyPositiveMap.smulNonneg b hb φ₂.toCP)
  have htp : QuantumInformation.IsTracePreserving ψ.toLinearMap := by
    intro X
    change CStarMatrix.trace ((a : ℂ) • φ₁ X + (b : ℂ) • φ₂ X) = CStarMatrix.trace X
    rw [CStarMatrix.trace_add, CStarMatrix.trace_smul, CStarMatrix.trace_smul,
      φ₁.trace_map, φ₂.trace_map, smul_eq_mul, smul_eq_mul, ← add_mul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [habC, one_mul]
  refine ⟨QuantumInformation.QuantumChannel.mk ψ htp, ?_⟩
  ext X a' b'
  have h1 : φ₁.toCP.toLinearMap X = Φ₁ X := congrFun (congrArg DFunLike.coe hφ₁) X
  have h2 : φ₂.toCP.toLinearMap X = Φ₂ X := congrFun (congrArg DFunLike.coe hφ₂) X
  change ((a : ℂ) • φ₁.toCP.toLinearMap X + (b : ℂ) • φ₂.toCP.toLinearMap X) a' b' =
    (a • Φ₁ + b • Φ₂) X a' b'
  rw [h1, h2]
  rfl

private lemma cstarMatrix_nonneg_iff_posSemidef {m : Type*} [Fintype m]
    (M : CStarMatrix m m ℂ) :
    0 ≤ M ↔ (CStarMatrix.ofMatrix.symm M).PosSemidef := by
  classical
  let e : Matrix m m ℂ ≃⋆ₐ[ℂ] CStarMatrix m m ℂ := CStarMatrix.ofMatrixStarAlgEquiv
  rw [StarOrderedRing.nonneg_iff, ← Matrix.nonneg_iff_posSemidef, StarOrderedRing.nonneg_iff]
  have hclosure : AddSubmonoid.closure (Set.range fun X : CStarMatrix m m ℂ ↦ star X * X) =
      (AddSubmonoid.closure (Set.range fun B : Matrix m m ℂ ↦ star B * B)).map
        e.toAddMonoidHom := by
    rw [AddMonoidHom.map_mclosure]
    congr 1
    ext Y
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨X, rfl⟩
      refine ⟨e.symm X, ?_⟩
      change e (e.symm (star X * X)) = star X * X
      rw [e.apply_symm_apply]
    · rintro ⟨B, rfl⟩
      refine ⟨e B, ?_⟩
      change e (star B * B) = star (e B) * e B
      rw [map_mul, map_star]
  rw [hclosure, AddSubmonoid.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, hAM⟩
    have hAe : e.symm M = A := e.symm_apply_eq.mpr hAM.symm
    exact hAe ▸ hA
  · intro hM
    refine ⟨e.symm M, hM, e.apply_symm_apply M⟩

/-- Section 2.3.1 (Proposition 2.10): $CPT(X, Y)$ is compact in the norm topology. -/
theorem isCompact_cptSet (n k : Type*) [Fintype n] [Fintype k] :
    IsCompact (cptSet n k) := by
  classical
  have : FiniteDimensional ℝ (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :=
    Module.Finite.trans ℂ (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ)
  have instFD : FiniteDimensional ℝ (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℝ) fun _ _ h ↦
      DFunLike.coe_injective (funext fun x ↦ DFunLike.congr_fun h x)
  have : ProperSpace (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :=
    @FiniteDimensional.proper ℝ _ _ _ _ _ instFD
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have heq : cptSet n k =
        {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ |
          0 ≤ CStarMatrix.choiMatrix Φ.toLinearMap} ∩
          {Φ | QuantumInformation.IsTracePreserving Φ.toLinearMap} := by
      ext Φ
      rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving, mem_cpSet_iff,
        CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg]
      rfl
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · let hflat_lin : (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) →ₗ[ℂ]
          Matrix (n × k) (n × k) ℂ :=
        { toFun := fun Φ ↦ CStarMatrix.ofMatrix.symm (flatChoi Φ.toLinearMap)
          map_add' := fun Φ Ψ ↦ by ext p q; simp
          map_smul' := fun c Φ ↦ by ext p q; simp }
      have hflat_cont : Continuous hflat_lin := hflat_lin.continuous_of_finiteDimensional
      have hchoi_eq : {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ |
          0 ≤ CStarMatrix.choiMatrix Φ.toLinearMap} =
          {Φ | (hflat_lin Φ).IsHermitian} ∩
            {Φ | ∀ x : (n × k) →₀ ℂ,
              0 ≤ (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hflat_lin Φ i j * xj).re ∧
              (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hflat_lin Φ i j * xj).im = 0} := by
        ext Φ
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
          ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
        have hpos_iff :
            (0 : CStarMatrix (n × k) (n × k) ℂ) ≤
              CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ.toLinearMap) ↔
            (hflat_lin Φ).PosSemidef :=
          cstarMatrix_nonneg_iff_posSemidef
            (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ.toLinearMap))
        rw [hpos_iff]
        refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
        exact Complex.nonneg_iff.trans (and_congr_right fun _ ↦ eq_comm)
      rw [hchoi_eq]
      refine IsClosed.inter ?_ ?_
      · have hherm_eq : {Φ | (hflat_lin Φ).IsHermitian} =
            ⋂ p : n × k, ⋂ q : n × k,
              {Φ | star (hflat_lin Φ q p) = hflat_lin Φ p q} := by
          ext Φ
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian]
          exact ⟨fun h p q ↦ (Matrix.ext_iff (M := (hflat_lin Φ)ᴴ) (N := hflat_lin Φ)).mpr h p q,
            fun h ↦ (Matrix.ext_iff (M := (hflat_lin Φ)ᴴ) (N := hflat_lin Φ)).mp fun p q ↦ h p q⟩
        rw [hherm_eq]
        refine isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ ?_
        exact isClosed_eq
          (continuous_star.comp (continuous_pi_iff.mp (continuous_pi_iff.mp hflat_cont q) p))
          (continuous_pi_iff.mp (continuous_pi_iff.mp hflat_cont p) q)
      · have hpsd_eq :
            {Φ | ∀ x : (n × k) →₀ ℂ,
              0 ≤ (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hflat_lin Φ i j * xj).re ∧
              (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hflat_lin Φ i j * xj).im = 0} =
            ⋂ x : (n × k) →₀ ℂ,
              {Φ | 0 ≤ (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hflat_lin Φ i j * xj).re ∧
                (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hflat_lin Φ i j * xj).im = 0} := by
          ext Φ; simp
        rw [hpsd_eq]
        refine isClosed_iInter fun x ↦ ?_
        let quadLinC : (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) →ₗ[ℂ] ℂ :=
          { toFun := fun Φ ↦
              x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * hflat_lin Φ i j * xj
            map_add' := fun Φ Ψ ↦ by
              simp only [Finsupp.sum, map_add, Matrix.add_apply, mul_add, add_mul,
                Finset.sum_add_distrib]
            map_smul' := fun c Φ ↦ by
              simp only [Finsupp.sum, map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring }
        have hquadC : Continuous quadLinC := quadLinC.continuous_of_finiteDimensional
        exact (isClosed_le continuous_const (Complex.continuous_re.comp hquadC)).inter
          (isClosed_eq (Complex.continuous_im.comp hquadC) continuous_const)
    · have htp_eq : {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ |
          QuantumInformation.IsTracePreserving Φ.toLinearMap} =
          ⋂ X : CStarMatrix n n ℂ, {Φ | CStarMatrix.trace (Φ X) = CStarMatrix.trace X} := by
        ext Φ
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact QuantumInformation.isTracePreserving_iff Φ.toLinearMap
      rw [htp_eq]
      refine isClosed_iInter fun X ↦ ?_
      have heval_cont : Continuous (fun Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ ↦ Φ X) :=
        (ContinuousLinearMap.apply ℂ (CStarMatrix k k ℂ) X).continuous
      let trLin : CStarMatrix k k ℂ →ₗ[ℂ] ℂ :=
        { toFun := CStarMatrix.trace
          map_add' := CStarMatrix.trace_add
          map_smul' := fun c M ↦ by simp }
      exact isClosed_eq (trLin.continuous_of_finiteDimensional.comp heval_cont) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    let bound : ℝ := ∑ i : n, ∑ j : n, ∑ a : k, ∑ b : k,
      ‖(CStarMatrix.stdBasis a b : CStarMatrix k k ℂ)‖
    refine ⟨bound + 1, fun Φ hΦ ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hΦ
    have hΦ_eq : Φ = LinearMap.toContinuousLinearMap φ.toCP.toLinearMap := by
      ext X a b
      exact (congrFun (congrArg DFunLike.coe hφ) X ▸ rfl : Φ X a b = φ X a b)
    rw [hΦ_eq]
    have hpsd : Matrix.PosSemidef (CStarMatrix.ofMatrix.symm (flatChoi φ.toCP.toLinearMap)) := by
      have h0 : (0 : CStarMatrix (n × k) (n × k) ℂ) ≤ flatChoi φ.toCP.toLinearMap :=
        (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff
          (CStarMatrix.choiMatrix φ.toCP.toLinearMap)).mpr φ.toCP.choiMatrix_nonneg
      exact (cstarMatrix_nonneg_iff_posSemidef _).mp h0
    have hdiag_nonneg (p : n × k) :
        0 ≤ (CStarMatrix.ofMatrix.symm (flatChoi φ.toCP.toLinearMap) p p).re :=
      (Complex.nonneg_iff.mp hpsd.diag_nonneg).1
    have hdiag_le (i : n) (a : k) :
        (flatChoi φ.toCP.toLinearMap (i, a) (i, a)).re ≤ 1 := by
      have hsum_tr : ∑ b : k, (flatChoi φ.toCP.toLinearMap (i, b) (i, b)).re = 1 := by
        have htr : CStarMatrix.trace (φ (CStarMatrix.stdBasis i i)) = 1 := by
          rw [φ.trace_map, CStarMatrix.trace_stdBasis]
          simp
        have hre := congrArg Complex.re htr
        simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
          CStarMatrix.ofMatrix_symm_apply, Complex.re_sum, Complex.one_re] at hre
        exact hre
      rw [← hsum_tr]
      exact Finset.single_le_sum (f := fun b : k ↦ (flatChoi φ.toCP.toLinearMap (i, b) (i, b)).re)
        (fun b _ ↦ hdiag_nonneg (i, b)) (Finset.mem_univ a)
    have hentry_le (i j : n) (a b : k) :
        ‖φ (CStarMatrix.stdBasis i j) a b‖ ≤ 1 := by
      let A : Matrix (n × k) (n × k) ℂ :=
        CStarMatrix.ofMatrix.symm (flatChoi φ.toCP.toLinearMap)
      have hentry_eq : φ (CStarMatrix.stdBasis i j) a b = A (i, a) (j, b) := rfl
      rw [hentry_eq]
      by_cases hpq : (i, a) = (j, b)
      · obtain ⟨rfl, rfl⟩ : i = j ∧ a = b := Prod.mk.inj hpq
        have hd0 := Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := (i, a)))
        have hnorm_eq : ‖A (i, a) (i, a)‖ = (A (i, a) (i, a)).re := by
          have hz_eq : A (i, a) (i, a) = ((A (i, a) (i, a)).re : ℂ) :=
            Complex.ext rfl hd0.2.symm
          rw [hz_eq, Complex.norm_real, Real.norm_of_nonneg hd0.1]
          rfl
        rw [hnorm_eq]
        exact hdiag_le i a
      · by_cases h0 : A (i, a) (j, b) = 0
        · simp [h0]
        · set z : ℂ := A (i, a) (j, b)
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr h0
          set u : ℂ := -(star z / (‖z‖ : ℂ))
          have hmul : star z * z = ((‖z‖ : ℂ) ^ 2) := by
            rw [Complex.star_def, Complex.conj_mul']
          have hu_norm : star u * u = 1 := by
            simp only [u, star_neg, neg_mul, mul_neg, neg_neg, star_div₀, Complex.star_def,
              Complex.conj_ofReal, starRingEnd_self_apply]
            calc (z / (‖z‖ : ℂ)) * (starRingEnd ℂ z / (‖z‖ : ℂ))
                = (starRingEnd ℂ z * z) / ((‖z‖ : ℂ) ^ 2) := by ring
              _ = 1 := by
                  rw [Complex.conj_mul',
                    div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz_pos.ne'))]
          have huz : u * z = -(‖z‖ : ℂ) := by
            simp only [u, neg_mul]
            calc -(star z / (‖z‖ : ℂ) * z)
                = -((star z * z) / (‖z‖ : ℂ)) := by ring
              _ = -(((‖z‖ : ℂ) ^ 2) / (‖z‖ : ℂ)) := by rw [hmul]
              _ = -(‖z‖ : ℂ) := by
                  field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
          let x : (n × k) →₀ ℂ := Finsupp.single (i, a) 1 + Finsupp.single (j, b) u
          have hq := hpsd.2 x
          have hre : 0 ≤ (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * A p q * xq).re :=
            (Complex.nonneg_iff.mp hq).1
          have hsum_fintype : (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * A p q * xq) =
              ∑ p : n × k, ∑ q : n × k, star (x p) * A p q * x q := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          have hreduce (f : (n × k) → ℂ) (hf : ∀ r, r ≠ (i, a) → r ≠ (j, b) → f r = 0) :
              ∑ r : n × k, f r = f (i, a) + f (j, b) := by
            rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (i, a)),
              ← Finset.add_sum_erase (Finset.univ.erase (i, a)) f
                (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ (j, b)⟩)]
            have hrest : ∑ r ∈ (Finset.univ.erase (i, a)).erase (j, b), f r = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hr
              exact hf r hr.2.1 hr.1
            rw [hrest, add_zero]
          have hx_zero : ∀ r, r ≠ (i, a) → r ≠ (j, b) → x r = 0 := fun r h1 h2 ↦ by
            simp [x, h1, h2]
          have hsum_x : (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * A p q * xq) =
              (A (i, a) (i, a) + u * z) +
                (star u * A (j, b) (i, a) + star u * u * A (j, b) (j, b)) := by
            rw [hsum_fintype]
            have houter := hreduce (fun p ↦ ∑ q : n × k, star (x p) * A p q * x q)
              (fun p h1 h2 ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hx_zero p h1 h2])
            rw [houter]
            have hinner1 := hreduce (fun q ↦ star (x (i, a)) * A (i, a) q * x q)
              (fun q h1 h2 ↦ by simp [hx_zero q h1 h2])
            have hinner2 := hreduce (fun q ↦ star (x (j, b)) * A (j, b) q * x q)
              (fun q h1 h2 ↦ by simp [hx_zero q h1 h2])
            rw [hinner1, hinner2]
            simp only [x, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne (Ne.symm hpq),
              add_zero, zero_add, star_one, z]
            ring
          have hherm_entry : A (j, b) (i, a) = star z := by
            have hh : star (A (j, b) (i, a)) = A (i, a) (j, b) :=
              congrFun (congrFun hpsd.1 (i, a)) (j, b)
            exact ((congrArg star hh).symm.trans (star_star _)).symm
          rw [hsum_x, hherm_entry, hu_norm, huz] at hre
          have hstar_uz : star u * star z = -(‖z‖ : ℂ) := by
            calc star u * star z = star (z * u) := (star_mul z u).symm
              _ = star (u * z) := by rw [mul_comm]
              _ = star (-(‖z‖ : ℂ)) := by rw [huz]
              _ = -(‖z‖ : ℂ) := by
                  simp only [star_neg, Complex.star_def, Complex.conj_ofReal]
          rw [hstar_uz] at hre
          simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, one_mul] at hre
          have hd1' : (A (i, a) (i, a)).re ≤ 1 := hdiag_le i a
          have hd2' : (A (j, b) (j, b)).re ≤ 1 := hdiag_le j b
          linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
    have hX_entry (i j : n) : ‖X i j‖ ≤ ‖X‖ := CStarMatrix.norm_entry_le_norm
    calc ‖LinearMap.toContinuousLinearMap φ.toCP.toLinearMap X‖
        = ‖∑ i : n, ∑ j : n, X i j • φ (CStarMatrix.stdBasis i j)‖ := by
          congr 1
          exact CStarMatrix.apply_eq_sum_choiMatrix φ.toCP.toLinearMap X
      _ ≤ ∑ i : n, ∑ j : n, ‖X i j • φ (CStarMatrix.stdBasis i j)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
      _ ≤ ∑ i : n, ∑ j : n, ‖X‖ *
            ∑ a : k, ∑ b : k, ‖(CStarMatrix.stdBasis a b : CStarMatrix k k ℂ)‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul]
          refine mul_le_mul (hX_entry i j) ?_ (norm_nonneg _) (norm_nonneg _)
          calc ‖φ (CStarMatrix.stdBasis i j)‖
              = ‖∑ a : k, ∑ b : k, φ (CStarMatrix.stdBasis i j) a b •
                  CStarMatrix.stdBasis a b‖ := by
                congr 1; exact CStarMatrix.matrix_eq_sum_stdBasis _
            _ ≤ ∑ a : k, ∑ b : k, ‖φ (CStarMatrix.stdBasis i j) a b •
                  CStarMatrix.stdBasis a b‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
            _ ≤ ∑ a : k, ∑ b : k, ‖(CStarMatrix.stdBasis a b : CStarMatrix k k ℂ)‖ := by
                refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
                rw [norm_smul]
                exact mul_le_of_le_one_left (norm_nonneg _) (hentry_le i j a b)
      _ = bound * ‖X‖ := by
          simp only [bound, ← Finset.mul_sum, mul_comm]
      _ ≤ (bound + 1) * ‖X‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg X)

/-- Lemma 2.12 (`\label{lemma: tensor product of cpt}`): $CPT$ maps are closed under the
Kronecker tensor product. -/
theorem kronecker_mem_cptSet {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    {φ : QuantumInformation.QuantumChannel n₁ k₁}
    {ψ : QuantumInformation.QuantumChannel n₂ k₂} :
    LinearMap.toContinuousLinearMap (φ.kronecker ψ).toCP.toLinearMap ∈
      cptSet (n₁ × n₂) (k₁ × k₂) :=
  ⟨φ.kronecker ψ, rfl⟩

/-- Proposition 2.13 (`\label{prop: duality cpt ucp}`): a map `Φ` belongs to `cptSet n k`
if and only if its Heisenberg dual `LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap)`
belongs to `ucpSet k n`. -/
theorem mem_cptSet_iff_linearDual_mem_ucpSet {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :
    Φ ∈ cptSet n k ↔ LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap) ∈ ucpSet k n := by
  rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving, mem_ucpSet_iff_mem_cpSet_and_one,
    mem_cpSet_iff_linearDual_mem_cpSet]
  refine and_congr_right fun hcp ↦ ?_
  obtain ⟨ψ, hψ⟩ := hcp
  have hψ' : ψ.toLinearMap = linearDual Φ.toLinearMap := hψ
  have hΦ : Φ.toLinearMap = ψ.dual.toLinearMap := by
    calc Φ.toLinearMap = linearDual (linearDual Φ.toLinearMap) :=
          (linearDual_linearDual Φ.toLinearMap).symm
      _ = linearDual ψ.toLinearMap := by rw [← hψ']
      _ = ψ.dual.toLinearMap := linearDual_toLinearMap ψ
  rw [hΦ]
  have hdual :
      LinearMap.toContinuousLinearMap (linearDual ψ.dual.toLinearMap) 1 = ψ.dual.dual 1 := by
    change linearDual ψ.dual.toLinearMap 1 = ψ.dual.dual 1
    rw [linearDual_toLinearMap]
    rfl
  rw [hdual]
  exact QuantumInformation.isTracePreserving_iff_dual_one ψ.dual

/-- Dual counterpart of Proposition 2.13: `Φ ∈ ucpSet n k ↔ linearDual Φ ∈ cptSet k n`. -/
theorem mem_ucpSet_iff_linearDual_mem_cptSet {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :
    Φ ∈ ucpSet n k ↔ LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap) ∈ cptSet k n := by
  rw [mem_cptSet_iff_linearDual_mem_ucpSet]
  have hdd : LinearMap.toContinuousLinearMap
      (linearDual (LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap)).toLinearMap) =
      Φ := by
    ext X a b
    change linearDual (linearDual Φ.toLinearMap) X a b = Φ X a b
    rw [linearDual_linearDual]
    rfl
  rw [hdd]

/-- Section 2.3.2 (Proposition 2.14, convexity): $UCP(X, Y)$ is convex. -/
theorem convex_ucpSet (n k : Type*) [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] :
    Convex ℝ (ucpSet n k) := by
  rintro Φ₁ ⟨φ₁, hφ₁, h1₁⟩ Φ₂ ⟨φ₂, hφ₂, h1₂⟩ a b ha hb hab
  let ψ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ :=
    CompletelyPositiveMap.addCP (CompletelyPositiveMap.smulNonneg a ha φ₁)
      (CompletelyPositiveMap.smulNonneg b hb φ₂)
  refine ⟨ψ, ?_, ?_⟩
  · ext X a' b'
    have h1 : φ₁.toLinearMap X = Φ₁ X := congrFun (congrArg DFunLike.coe hφ₁) X
    have h2 : φ₂.toLinearMap X = Φ₂ X := congrFun (congrArg DFunLike.coe hφ₂) X
    change ((a : ℂ) • φ₁.toLinearMap X + (b : ℂ) • φ₂.toLinearMap X) a' b' =
      (a • Φ₁ + b • Φ₂) X a' b'
    rw [h1, h2]
    rfl
  · change (a : ℂ) • φ₁ 1 + (b : ℂ) • φ₂ 1 = 1
    rw [h1₁, h1₂, ← add_smul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [habC, one_smul]

/-- Section 2.3.2 (Proposition 2.14, compactness): $UCP(X, Y)$ is compact in the norm topology. -/
theorem isCompact_ucpSet (n k : Type*) [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] :
    IsCompact (ucpSet n k) := by
  have : FiniteDimensional ℝ (CStarMatrix k k ℂ →L[ℂ] CStarMatrix n n ℂ) :=
    Module.Finite.trans ℂ (CStarMatrix k k ℂ →L[ℂ] CStarMatrix n n ℂ)
  have : ContinuousSMul ℝ (CStarMatrix k k ℂ →L[ℂ] CStarMatrix n n ℂ) :=
    IsScalarTower.continuousSMul ℂ
  have : ContinuousSMul ℝ (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :=
    IsScalarTower.continuousSMul ℂ
  let hdual_real : (CStarMatrix k k ℂ →L[ℂ] CStarMatrix n n ℂ) →ₗ[ℝ]
      (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :=
    { toFun := fun Ψ ↦ LinearMap.toContinuousLinearMap (linearDual Ψ.toLinearMap)
      map_add' := fun Φ Ψ ↦ by
        ext X i j
        change linearDual (Φ.toLinearMap + Ψ.toLinearMap) X i j =
          linearDual Φ.toLinearMap X i j + linearDual Ψ.toLinearMap X i j
        simp [linearDual_apply, CStarMatrix.add_mul]
      map_smul' := fun r Φ ↦ by
        ext X i j
        change linearDual (r • Φ.toLinearMap) X i j = (r • linearDual Φ.toLinearMap) X i j
        simp [linearDual_apply] }
  have heq : ucpSet n k = ⇑hdual_real '' cptSet k n := by
    ext Φ
    simp only [Set.mem_image, mem_ucpSet_iff_linearDual_mem_cptSet]
    refine ⟨fun h ↦ ⟨LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap), h, ?_⟩, ?_⟩
    · change LinearMap.toContinuousLinearMap
        (linearDual (LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap)).toLinearMap) = Φ
      ext X a b
      change linearDual (linearDual Φ.toLinearMap) X a b = Φ X a b
      rw [linearDual_linearDual]
      rfl
    · rintro ⟨Ψ, hΨ, rfl⟩
      change LinearMap.toContinuousLinearMap
        (linearDual (LinearMap.toContinuousLinearMap (linearDual Ψ.toLinearMap)).toLinearMap) ∈
        cptSet k n
      have hdd : LinearMap.toContinuousLinearMap
          (linearDual (LinearMap.toContinuousLinearMap (linearDual Ψ.toLinearMap)).toLinearMap) =
          Ψ := by
        ext X a b
        change linearDual (linearDual Ψ.toLinearMap) X a b = Ψ X a b
        rw [linearDual_linearDual]
        rfl
      rwa [hdd]
  rw [heq]
  exact (isCompact_cptSet k n).image hdual_real.continuous_of_finiteDimensional

/-- Lemma 2.16 (`\label{lemma: tensor product of ucp}`): the Kronecker tensor product of two
unital completely positive maps is unital completely positive. -/
theorem kronecker_mem_ucpSet {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    [DecidableEq n₁] [DecidableEq k₁] [DecidableEq n₂] [DecidableEq k₂]
    {φ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ}
    {ψ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ}
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1) :
    LinearMap.toContinuousLinearMap (φ.kronecker ψ).toLinearMap ∈
      ucpSet (n₁ × n₂) (k₁ × k₂) := by
  refine ⟨φ.kronecker ψ, rfl, ?_⟩
  have hone_kron : (1 : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ) =
      CStarMatrix.ofMatrix ((1 : Matrix n₁ n₁ ℂ) ⊗ₖ (1 : Matrix n₂ n₂ ℂ)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
      simp [CStarMatrix.one_apply, h1, h2]
  rw [hone_kron, CompletelyPositiveMap.kronecker_ofMatrix_kronecker]
  change CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (φ 1) ⊗ₖ
    CStarMatrix.ofMatrix.symm (ψ 1)) = 1
  rw [hφ, hψ]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [CStarMatrix.one_apply, h1, h2]

/-- Section 2.3.3 (dimension equality): if $UCPT(X, Y)$ is nonempty, then $\dim X = \dim Y$. -/
theorem card_eq_of_nonempty_ucptSet {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (h : (ucptSet n k).Nonempty) :
    Fintype.card n = Fintype.card k := by
  obtain ⟨Φ, hucp, hcpt⟩ := h
  obtain ⟨φ, hφ, h1⟩ := hucp
  obtain ⟨ψ, hψ⟩ := hcpt
  have htr : CStarMatrix.trace (φ 1) = CStarMatrix.trace (1 : CStarMatrix n n ℂ) := by
    have htp := ψ.isTracePreserving 1
    change CStarMatrix.trace (ψ.toCP.toLinearMap 1) = CStarMatrix.trace (1 : CStarMatrix n n ℂ)
      at htp
    rw [hψ, ← hφ] at htp
    exact htp
  rw [h1, CStarMatrix.trace_one, CStarMatrix.trace_one] at htr
  exact (Nat.cast_injective htr).symm

/-- Section 2.3.3 (Proposition 2.17, convexity): $UCPT(X)$ is convex. -/
theorem convex_ucptEndSet (n : Type*) [Fintype n] [DecidableEq n] :
    Convex ℝ (ucptEndSet n) :=
  (convex_ucpSet n n).inter (convex_cptSet n n)

/-- Section 2.3.3 (Proposition 2.17, compactness): $UCPT(X)$ is compact in the norm topology. -/
theorem isCompact_ucptEndSet (n : Type*) [Fintype n] [DecidableEq n] :
    IsCompact (ucptEndSet n) :=
  (isCompact_ucpSet n n).inter (isCompact_cptSet n n)

/-- Lemma 2.19 (`\label{lemma: tensor product of ucpt}`): the Kronecker tensor product of two
unital quantum channels is a unital quantum channel. -/
theorem kronecker_mem_ucptSet {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    [DecidableEq n₁] [DecidableEq k₁] [DecidableEq n₂] [DecidableEq k₂]
    {φ : QuantumInformation.QuantumChannel n₁ k₁}
    {ψ : QuantumInformation.QuantumChannel n₂ k₂}
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1) :
    LinearMap.toContinuousLinearMap (φ.kronecker ψ).toCP.toLinearMap ∈
      ucptSet (n₁ × n₂) (k₁ × k₂) :=
  ⟨kronecker_mem_ucpSet hφ hψ, toContinuousLinearMap_mem_cptSet (φ.kronecker ψ)⟩

end DualityAndTensor

end Papers.arxiv_2305_05795
