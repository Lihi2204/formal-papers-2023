module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01724.DoubleDeterminantal

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Minor-Ideal Joins, Vanishing, and Primality of Double Determinantal Radicals

This module establishes the commutative-algebraic ingredients for Section 3.4 of
*Gröbner bases for bipartite determinantal ideals* (`arXiv:2305.01724v3`):

1. **Joins and dimension-vanishing of minor ideals:** using `Submodule.minorsIdeal_antitone` from
   `TauCeti.RingTheory.FittingIdeal.Basic`, we prove
   `N.minorsIdeal u ⊔ N.minorsIdeal v = N.minorsIdeal (min u v)` and vanishing of
   `(LinearMap.range M.mulVecLin).minorsIdeal u` when `u` exceeds the row or column dimension.
2. **Polynomial parametrization and radical primality of double flattening ideals:** over any
   field `K`, the zero locus of `doubleFlatteningIdeal K m n r (p + 1) (q + 1)` is the image of
   the polynomial map `doubleParamMap m n r p q` parametrizing tensors `A · B · C` of multilinear
   rank `≤ (p, q)`. Over an infinite field `K`, the vanishing ideal of this image is the kernel of
   `doubleParamAlgHom K m n r p q`, hence prime. Passing to `AlgebraicClosure k` via Hilbert's
   Nullstellensatz and contracting back along `k ↪ AlgebraicClosure k` proves that
   `(doubleFlatteningIdeal k m n r (p + 1) (q + 1)).radical` is prime over every field `k` in any
   characteristic.
3. **Single generic matrices and order-`n` flattening pairs:** specializing `r = 1, q = n` yields
   primality of the radical of the `(p + 1)`-minor ideal `(LinearMap.range ...).minorsIdeal` of a
   generic `m × n` matrix, and transporting along tensor index equivalences yields radical
   primality for any pair `(j, k)` (including `j = k`) of canonical flattenings of
   `genericTensor a k`.

## Main declarations

* `Papers.arxiv_2305_01724.minorIdeal_sup_minorIdeal`,
  `Papers.arxiv_2305_01724.minorIdeal_eq_bot_of_card_row_lt`,
  `Papers.arxiv_2305_01724.minorIdeal_eq_bot_of_card_col_lt`
* `Papers.arxiv_2305_01724.DoubleParamIdx`, `Papers.arxiv_2305_01724.doubleParamAlgHom`,
  `Papers.arxiv_2305_01724.doubleParamMap`, `Papers.arxiv_2305_01724.aeval_doubleParamMap`,
  `Papers.arxiv_2305_01724.zeroLocus_doubleFlatteningIdeal_eq_range`,
  `Papers.arxiv_2305_01724.vanishingIdeal_range_doubleParamMap`,
  `Papers.arxiv_2305_01724.isPrime_radical_doubleFlatteningIdeal`,
  `Papers.arxiv_2305_01724.isPrime_doubleFlatteningIdeal_of_isRadical`,
  `Papers.arxiv_2305_01724.isPrime_radical_doubleDeterminantalIdeal`,
  `Papers.arxiv_2305_01724.isPrime_doubleDeterminantalIdeal_of_isRadical`
* `Papers.arxiv_2305_01724.isPrime_radical_minorIdeal_generic`,
  `Papers.arxiv_2305_01724.isPrime_radical_minorIdeal_canonicalFlattening`,
  `Papers.arxiv_2305_01724.isPrime_radical_sup_minorIdeal_canonicalFlattening`,
  `Papers.arxiv_2305_01724.isPrime_sup_minorIdeal_canonicalFlattening_of_isRadical`

## Source correspondence

Corresponds to `arXiv:2305.01724v3` (`main.tex`), Section 3.4
(the `j = k` case of Corollary  and primality of the defining ideal of the
subspace variety in the corollary following ).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset

/-! ### Section 1: Joins and dimension-vanishing of `Submodule.minorsIdeal` -/

section MinorIdealJoins

/-- The join of the `u`-minor ideal and `v`-minor ideal of a submodule `N` is its
`min u v`-minor ideal. -/
theorem minorIdeal_sup_minorIdeal {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F]
    (N : Submodule R F) (u v : ℕ) :
    N.minorsIdeal u ⊔ N.minorsIdeal v = N.minorsIdeal (min u v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, sup_eq_left.mpr (N.minorsIdeal_antitone h)]
  · rw [min_eq_right h, sup_eq_right.mpr (N.minorsIdeal_antitone h)]

/-- If `u` exceeds the number of rows of `M`, then
`(LinearMap.range M.mulVecLin).minorsIdeal u = ⊥`. -/
theorem minorIdeal_eq_bot_of_card_row_lt {ι κ R : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) {u : ℕ} (h : Fintype.card ι < u) :
    (LinearMap.range M.mulVecLin).minorsIdeal u = ⊥ := by
  rw [minorIdeal_eq_span_embeddings, Ideal.span_eq_bot]
  rintro _ ⟨r, _, _⟩
  have hle := Fintype.card_le_of_injective r r.injective
  rw [Fintype.card_fin] at hle
  omega

/-- If `u` exceeds the number of columns of `M`, then
`(LinearMap.range M.mulVecLin).minorsIdeal u = ⊥`. -/
theorem minorIdeal_eq_bot_of_card_col_lt {ι κ R : Type*} [CommRing R] [Finite ι] [Fintype κ]
    (M : Matrix ι κ R) {u : ℕ} (h : Fintype.card κ < u) :
    (LinearMap.range M.mulVecLin).minorsIdeal u = ⊥ := by
  let := Fintype.ofFinite ι
  rw [← minorIdeal_transpose]
  exact minorIdeal_eq_bot_of_card_row_lt M.transpose h

end MinorIdealJoins

/-! ### Section 2: Polynomial parametrization and radical primality of double flattening ideals -/

section DoubleParametrization

/-- Parameter variable index type for `3`-tensors factored as `T_{i,j,l} = ∑_{α,β} A_{i,α} B_{j,β}
C_{α,β,l}` with `A : m × p`, `B : n × q`, and `C : p × q × r`. -/
abbrev DoubleParamIdx (m n r p q : ℕ) : Type :=
  (Fin m × Fin p) ⊕ (Fin n × Fin q) ⊕ (Fin p × Fin q × Fin r)

/-- Pullback algebra homomorphism associated to the multilinear-rank-`(p, q)` parametrization
`T_{i,j,l} = ∑_{α,β} A_{i,α} B_{j,β} C_{α,β,l}`. -/
noncomputable def doubleParamAlgHom (K : Type*) [CommRing K] (m n r p q : ℕ) :
    MvPolynomial (Fin m × Fin n × Fin r) K →ₐ[K]
      MvPolynomial (DoubleParamIdx m n r p q) K :=
  MvPolynomial.aeval fun ijk ↦
    ∑ α : Fin p, ∑ β : Fin q,
      MvPolynomial.X (Sum.inl (ijk.1, α)) *
        MvPolynomial.X (Sum.inr (Sum.inl (ijk.2.1, β))) *
        MvPolynomial.X (Sum.inr (Sum.inr (α, β, ijk.2.2)))

/-- Evaluation of `doubleParamAlgHom` on a coordinate indeterminate `X (i, j, l)`. -/
@[simp]
theorem doubleParamAlgHom_X (K : Type*) [CommRing K] (m n r p q : ℕ)
    (ijk : Fin m × Fin n × Fin r) :
    doubleParamAlgHom K m n r p q (MvPolynomial.X ijk) =
      ∑ α : Fin p, ∑ β : Fin q,
        MvPolynomial.X (Sum.inl (ijk.1, α)) *
          MvPolynomial.X (Sum.inr (Sum.inl (ijk.2.1, β))) *
          MvPolynomial.X (Sum.inr (Sum.inr (α, β, ijk.2.2))) :=
  MvPolynomial.aeval_X _ ijk

/-- Pointwise polynomial parametrization map sending `(A, B, C)` to the `m × n × r` tensor
`(i, j, l) ↦ ∑_{α,β} A_{i,α} B_{j,β} C_{α,β,l}`. -/
def doubleParamMap {K : Type*} [CommRing K] (m n r p q : ℕ)
    (v : DoubleParamIdx m n r p q → K) : Fin m × Fin n × Fin r → K :=
  fun ijk ↦
    ∑ α : Fin p, ∑ β : Fin q,
      v (Sum.inl (ijk.1, α)) *
        v (Sum.inr (Sum.inl (ijk.2.1, β))) *
        v (Sum.inr (Sum.inr (α, β, ijk.2.2)))

/-- Entrywise expansion of `doubleParamMap`. -/
@[simp]
theorem doubleParamMap_apply {K : Type*} [CommRing K] (m n r p q : ℕ)
    (v : DoubleParamIdx m n r p q → K) (ijk : Fin m × Fin n × Fin r) :
    doubleParamMap m n r p q v ijk =
      ∑ α : Fin p, ∑ β : Fin q,
        v (Sum.inl (ijk.1, α)) *
          v (Sum.inr (Sum.inl (ijk.2.1, β))) *
          v (Sum.inr (Sum.inr (α, β, ijk.2.2))) := by
  rfl

/-- Evaluating a polynomial at `doubleParamMap m n r p q v` equals pulling back along
`doubleParamAlgHom` and evaluating at `v`. -/
theorem aeval_doubleParamMap (K : Type*) [CommRing K] {m n r p q : ℕ}
    (f : MvPolynomial (Fin m × Fin n × Fin r) K) (v : DoubleParamIdx m n r p q → K) :
    MvPolynomial.aeval (doubleParamMap m n r p q v) f =
      MvPolynomial.aeval v (doubleParamAlgHom K m n r p q f) := by
  have h : MvPolynomial.aeval (doubleParamMap m n r p q v) =
      (MvPolynomial.aeval v).comp (doubleParamAlgHom K m n r p q) :=
    MvPolynomial.algHom_ext fun ijk ↦ by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, doubleParamAlgHom_X, map_sum, map_mul,
        doubleParamMap_apply]
  exact AlgHom.congr_fun h f

private lemma sum_fin_dite_lt {R : Type*} [AddCommMonoid R] {a b : ℕ} (hab : a ≤ b)
    (f : Fin a → R) :
    ∑ x : Fin b, (if h : x.val < a then f ⟨x.val, h⟩ else 0) = ∑ x : Fin a, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin b ↦ x.val < a)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin b ↦ ¬x.val < a),
      (if h : x.val < a then f ⟨x.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (x : Fin b) hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin a → ℕ) h))
    (fun y _ ↦ ⟨Fin.castLE hab y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)
    (fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2])

private theorem exists_row_combination_of_matrix {ι κ K : Type*} [Field K]
    [Finite ι] [Fintype κ] (M : Matrix ι κ K) :
    ∃ (idx : Fin M.rank → ι) (A : Matrix ι (Fin M.rank) K),
      ∀ i j, M i j = ∑ α : Fin M.rank, A i α * M (idx α) j := by
  classical
  obtain ⟨τ, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.row
  have hfin : Finite τ := Finite.of_injective a ha
  have hft : Fintype τ := Fintype.ofFinite τ
  have hcard : Fintype.card τ = M.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
      Matrix.rank_eq_finrank_span_row]
  let e : Fin M.rank ≃ τ := (Fintype.equivFinOfCardEq hcard).symm
  let idx : Fin M.rank → ι := a ∘ e
  have hli' : LinearIndependent K (M.row ∘ idx) := hli.comp e e.injective
  have hrange : Set.range (M.row ∘ idx) = Set.range (M.row ∘ a) := by
    ext v; simp only [Set.mem_range, Function.comp_apply, idx]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨t, ht⟩ ↦ ⟨e.symm t, by simpa using ht⟩⟩
  have hspan' : Submodule.span K (Set.range (M.row ∘ idx)) =
      Submodule.span K (Set.range M.row) := by rw [hrange, hspan]
  let b := Module.Basis.span hli'
  have hmem (i : ι) : M.row i ∈ Submodule.span K (Set.range (M.row ∘ idx)) := by
    rw [hspan']; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨idx, Matrix.of fun i α ↦ b.repr ⟨M.row i, hmem i⟩ α, fun i j ↦ ?_⟩
  have hcomb := b.sum_repr ⟨M.row i, hmem i⟩
  have hval := congrArg (fun x : Submodule.span K (Set.range (M.row ∘ idx)) ↦ (x : κ → K) j) hcomb
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Module.Basis.span_apply, b, Function.comp_apply, Matrix.row_apply] at hval
  simpa using hval.symm

private lemma minorIdeal_succ_le_ker_aeval_of_rank_le {K : Type*} [Field K] {σ ι κ : Type*}
    [Finite ι] [Fintype κ] {t : σ → K} {M : Matrix ι κ (MvPolynomial σ K)} {N : Matrix ι κ K}
    (hmap : ∀ r c, MvPolynomial.aeval t (M r c) = N r c) {p : ℕ} (hrank : N.rank ≤ p) :
    (LinearMap.range M.mulVecLin).minorsIdeal (p + 1) ≤
      RingHom.ker (MvPolynomial.aeval t).toRingHom := by
  rw [minorIdeal_eq_span_embeddings, Ideal.span_le]
  rintro _ ⟨rows, cols, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.map_det]
  have heq : (M.submatrix rows cols).map (MvPolynomial.aeval t) = N.submatrix rows cols := by
    ext i j; exact hmap (rows i) (cols j)
  change ((M.submatrix rows cols).map (MvPolynomial.aeval t)).det = 0
  rw [heq]
  exact Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hrank rows cols

private lemma rank_le_of_minorIdeal_succ_le_ker {K : Type*} [Field K] {σ ι κ : Type*}
    [Finite ι] [Fintype κ] {t : σ → K} {M : Matrix ι κ (MvPolynomial σ K)} {N : Matrix ι κ K}
    (hmap : ∀ r c, MvPolynomial.aeval t (M r c) = N r c) {p : ℕ}
    (hle : (LinearMap.range M.mulVecLin).minorsIdeal (p + 1) ≤
      RingHom.ker (MvPolynomial.aeval t).toRingHom) :
    N.rank ≤ p := by
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro rows cols
  have hzero := hle (Matrix.det_submatrix_mem_minorsIdeal_range M rows cols)
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.map_det] at hzero
  have heq : (M.submatrix rows cols).map (MvPolynomial.aeval t) = N.submatrix rows cols := by
    ext i j; exact hmap (rows i) (cols j)
  change ((M.submatrix rows cols).map (MvPolynomial.aeval t)).det = 0 at hzero
  rwa [heq] at hzero

/-- Over any field `K`, the zero locus of `doubleFlatteningIdeal K m n r (p + 1) (q + 1)` equals
the image of `doubleParamMap m n r p q`. -/
theorem zeroLocus_doubleFlatteningIdeal_eq_range (K : Type*) [Field K] (m n r p q : ℕ) :
    MvPolynomial.zeroLocus K (doubleFlatteningIdeal K m n r (p + 1) (q + 1)) =
      Set.range (doubleParamMap (K := K) m n r p q) := by
  ext t
  simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_range]
  let T : Fin m → Fin n → Fin r → K := fun i j l ↦ t (i, j, l)
  constructor
  · intro ht
    have hker : doubleFlatteningIdeal K m n r (p + 1) (q + 1) ≤
        RingHom.ker (MvPolynomial.aeval t).toRingHom := fun f hf ↦ ht f hf
    have h1 : (flattening1 T).rank ≤ p :=
      rank_le_of_minorIdeal_succ_le_ker (N := flattening1 T) (fun _ _ ↦ by simp [T])
        (le_trans le_sup_left hker)
    have h2 : (flattening2 T).rank ≤ q :=
      rank_le_of_minorIdeal_succ_le_ker (N := flattening2 T) (fun _ _ ↦ by simp [T])
        (le_trans le_sup_right hker)
    set r₁ := (flattening1 T).rank
    set r₂ := (flattening2 T).rank
    obtain ⟨idx₁, A, hA⟩ := exists_row_combination_of_matrix (flattening1 T)
    obtain ⟨idx₂, B, hB⟩ := exists_row_combination_of_matrix (flattening2 T)
    let v : DoubleParamIdx m n r p q → K := fun
      | Sum.inl (i, α) => if h : α.val < r₁ then A i ⟨α.val, h⟩ else 0
      | Sum.inr (Sum.inl (j, β)) => if h : β.val < r₂ then B j ⟨β.val, h⟩ else 0
      | Sum.inr (Sum.inr (α, β, l)) =>
          if h₁ : α.val < r₁ then
            if h₂ : β.val < r₂ then T (idx₁ ⟨α.val, h₁⟩) (idx₂ ⟨β.val, h₂⟩) l else 0
          else 0
    refine ⟨v, ?_⟩
    funext ⟨i, j, l⟩
    rw [doubleParamMap_apply]
    have hterm (α : Fin p) :
        (∑ β : Fin q, v (Sum.inl (i, α)) * v (Sum.inr (Sum.inl (j, β))) *
            v (Sum.inr (Sum.inr (α, β, l)))) =
          if h₁ : α.val < r₁ then
            ∑ β : Fin r₂, A i ⟨α.val, h₁⟩ * B j β * T (idx₁ ⟨α.val, h₁⟩) (idx₂ β) l
          else 0 := by
      by_cases h₁ : α.val < r₁
      · simp only [h₁, ↓reduceDIte]
        have hinner :
            (fun β : Fin q ↦ v (Sum.inl (i, α)) * v (Sum.inr (Sum.inl (j, β))) *
                v (Sum.inr (Sum.inr (α, β, l)))) =
              fun β : Fin q ↦
                if h₂ : β.val < r₂ then
                  A i ⟨α.val, h₁⟩ * B j ⟨β.val, h₂⟩ * T (idx₁ ⟨α.val, h₁⟩) (idx₂ ⟨β.val, h₂⟩) l
                else 0 := by
          funext β; by_cases h₂ : β.val < r₂ <;> simp [v, h₁, h₂]
        rw [hinner]
        exact sum_fin_dite_lt h2 fun β ↦
          A i ⟨α.val, h₁⟩ * B j β * T (idx₁ ⟨α.val, h₁⟩) (idx₂ β) l
      · simp only [h₁, ↓reduceDIte]
        exact Finset.sum_eq_zero fun β _ ↦ by simp [v, h₁]
    simp_rw [hterm]
    rw [sum_fin_dite_lt h1 fun α ↦ ∑ β : Fin r₂, A i α * B j β * T (idx₁ α) (idx₂ β) l]
    calc
      ∑ α : Fin r₁, ∑ β : Fin r₂, A i α * B j β * T (idx₁ α) (idx₂ β) l
          = ∑ α : Fin r₁, A i α * ∑ β : Fin r₂, B j β * T (idx₁ α) (idx₂ β) l := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      _ = ∑ α : Fin r₁, A i α * T (idx₁ α) j l :=
            Finset.sum_congr rfl fun α _ ↦ congrArg (A i α * ·) (hB j (l, idx₁ α)).symm
      _ = T i j l := (hA i (l, j)).symm
  · rintro ⟨v, rfl⟩
    have h1 : (flattening1 T).rank ≤ p := by
      rw [Matrix.rank_le_iff_exists_eq_mul]
      refine ⟨Matrix.of fun i α ↦ v (Sum.inl (i, α)),
        Matrix.of fun α lj ↦ ∑ β : Fin q,
          v (Sum.inr (Sum.inl (lj.2, β))) * v (Sum.inr (Sum.inr (α, β, lj.1))), ?_⟩
      ext i ⟨l, j⟩
      simp only [flattening1_apply, Matrix.mul_apply, Matrix.of_apply, T, doubleParamMap_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    have h2 : (flattening2 T).rank ≤ q := by
      rw [Matrix.rank_le_iff_exists_eq_mul]
      refine ⟨Matrix.of fun j β ↦ v (Sum.inr (Sum.inl (j, β))),
        Matrix.of fun β li ↦ ∑ α : Fin p,
          v (Sum.inl (li.2, α)) * v (Sum.inr (Sum.inr (α, β, li.1))), ?_⟩
      ext j ⟨l, i⟩
      simp only [flattening2_apply, Matrix.mul_apply, Matrix.of_apply, T, doubleParamMap_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    have hker : doubleFlatteningIdeal K m n r (p + 1) (q + 1) ≤
        RingHom.ker (MvPolynomial.aeval (doubleParamMap (K := K) m n r p q v)).toRingHom :=
      sup_le
        (minorIdeal_succ_le_ker_aeval_of_rank_le (N := flattening1 T) (fun _ _ ↦ by simp [T]) h1)
        (minorIdeal_succ_le_ker_aeval_of_rank_le (N := flattening2 T) (fun _ _ ↦ by simp [T]) h2)
    exact fun f hf ↦ hker hf

/-- Over any infinite field `K`, the vanishing ideal of the parametrized multilinear-rank-`(p, q)`
locus is the kernel of `doubleParamAlgHom K m n r p q`. -/
theorem vanishingIdeal_range_doubleParamMap (K : Type*) [Field K] [Infinite K] (m n r p q : ℕ) :
    MvPolynomial.vanishingIdeal K (Set.range (doubleParamMap (K := K) m n r p q)) =
      RingHom.ker (doubleParamAlgHom K m n r p q).toRingHom := by
  ext f
  simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  constructor
  · intro h
    refine MvPolynomial.funext fun v ↦ ?_
    rw [map_zero]
    change MvPolynomial.aeval v (doubleParamAlgHom K m n r p q f) = 0
    rw [← aeval_doubleParamMap]
    exact h v
  · intro hf v
    rw [aeval_doubleParamMap, hf, map_zero]

private lemma map_minorIdeal_ringHom {R S ι κ : Type*} [CommRing R] [CommRing S]
    [Finite ι] [Fintype κ] (φ : R →+* S) (M : Matrix ι κ R) (u : ℕ) :
    ((LinearMap.range M.mulVecLin).minorsIdeal u).map φ =
      (LinearMap.range (M.map φ).mulVecLin).minorsIdeal u := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix,
    Matrix.minorsIdeal_range_eq_span_det_submatrix, Ideal.map_span]
  refine congrArg Ideal.span ?_
  ext f; constructor
  · rintro ⟨_, ⟨⟨r, c⟩, rfl⟩, rfl⟩
    refine ⟨(r, c), ?_⟩; dsimp only; rw [RingHom.map_det]; rfl
  · rintro ⟨⟨r, c⟩, rfl⟩
    refine ⟨(M.submatrix r c).det, ⟨(r, c), rfl⟩, ?_⟩; dsimp only; rw [RingHom.map_det]; rfl

private lemma doubleFlatteningIdeal_eq_sup {R : Type*} [CommRing R] (m n r u v : ℕ) :
    doubleFlatteningIdeal R m n r u v =
      (LinearMap.range (flattening1 (genericTensor3 m n r R)).mulVecLin).minorsIdeal u ⊔
        (LinearMap.range (flattening2 (genericTensor3 m n r R)).mulVecLin).minorsIdeal v := rfl

private lemma map_doubleFlatteningIdeal {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (m n r u v : ℕ) :
    (doubleFlatteningIdeal R m n r u v).map (MvPolynomial.map φ) =
      doubleFlatteningIdeal S m n r u v := by
  simp only [doubleFlatteningIdeal_eq_sup, Ideal.map_sup, map_minorIdeal_ringHom]
  congr 1
  · rw [show (flattening1 (genericTensor3 m n r R)).map (MvPolynomial.map φ) =
        flattening1 (genericTensor3 m n r S) by
      ext i j; simp [Matrix.map_apply, flattening1_apply, genericTensor3_apply]]
  · rw [show (flattening2 (genericTensor3 m n r R)).map (MvPolynomial.map φ) =
        flattening2 (genericTensor3 m n r S) by
      ext i j; simp [Matrix.map_apply, flattening2_apply, genericTensor3_apply]]

/-- Over any field `k` (of arbitrary characteristic), the radical of
`doubleFlatteningIdeal k m n r (p + 1) (q + 1)` is a prime ideal. -/
theorem isPrime_radical_doubleFlatteningIdeal (k : Type*) [Field k] (m n r p q : ℕ) :
    (doubleFlatteningIdeal k m n r (p + 1) (q + 1)).radical.IsPrime := by
  let K := AlgebraicClosure k
  have hK_prime : (doubleFlatteningIdeal K m n r (p + 1) (q + 1)).radical.IsPrime := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K),
      zeroLocus_doubleFlatteningIdeal_eq_range K m n r p q,
      vanishingIdeal_range_doubleParamMap K m n r p q]
    exact RingHom.ker_isPrime (doubleParamAlgHom K m n r p q).toRingHom
  have hrad : (doubleFlatteningIdeal k m n r (p + 1) (q + 1)).radical =
      (doubleFlatteningIdeal K m n r (p + 1) (q + 1)).radical.comap
        (MvPolynomial.map (algebraMap k K)) := by
    rw [← map_doubleFlatteningIdeal (algebraMap k K), Ideal.comap_radical,
      comap_map_mvPolynomial_eq (F := K)]
  rw [hrad]
  exact hK_prime.comap _

/-- Whenever `doubleFlatteningIdeal k m n r (p + 1) (q + 1)` is radical, it is prime. -/
theorem isPrime_doubleFlatteningIdeal_of_isRadical (k : Type*) [Field k] (m n r p q : ℕ)
    (hrad : (doubleFlatteningIdeal k m n r (p + 1) (q + 1)).IsRadical) :
    (doubleFlatteningIdeal k m n r (p + 1) (q + 1)).IsPrime :=
  hrad.radical ▸ isPrime_radical_doubleFlatteningIdeal k m n r p q

/-- Over any field `k`, the radical of `doubleDeterminantalIdeal k m n r (p + 1) (q + 1)` is
prime. -/
theorem isPrime_radical_doubleDeterminantalIdeal (k : Type*) [Field k] (m n r p q : ℕ) :
    (doubleDeterminantalIdeal k m n r (p + 1) (q + 1)).radical.IsPrime := by
  rw [← doubleFlatteningIdeal_eq_doubleDeterminantalIdeal]
  exact isPrime_radical_doubleFlatteningIdeal k m n r p q

/-- Whenever `doubleDeterminantalIdeal k m n r (p + 1) (q + 1)` is radical, it is prime. -/
theorem isPrime_doubleDeterminantalIdeal_of_isRadical (k : Type*) [Field k] (m n r p q : ℕ)
    (hrad : (doubleDeterminantalIdeal k m n r (p + 1) (q + 1)).IsRadical) :
    (doubleDeterminantalIdeal k m n r (p + 1) (q + 1)).IsPrime :=
  hrad.radical ▸ isPrime_radical_doubleDeterminantalIdeal k m n r p q

end DoubleParametrization

/-! ### Section 3: Generic matrices and order-`n` canonical flattening pairs -/

section GenericMatrixAndOrderN

private lemma isPrime_radical_of_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} {J : Ideal S} (hmap : I.map e.toRingHom = J)
    (hp : I.radical.IsPrime) : J.radical.IsPrime := by
  have hker : RingHom.ker e.toRingHom ≤ I := fun x hx ↦ by
    rw [RingHom.mem_ker, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      EmbeddingLike.map_eq_zero_iff] at hx
    rw [hx]; exact I.zero_mem
  rw [← hmap, ← Ideal.map_radical_of_surjective e.surjective hker]
  have : I.radical.IsPrime := hp
  exact Ideal.map_isPrime_of_equiv e

/-- Over any field `k`, the radical of the `(p + 1)`-minor ideal of a generic `m × n` matrix is
prime. -/
theorem isPrime_radical_minorIdeal_generic (k : Type*) [Field k] (m n p : ℕ) :
    ((LinearMap.range (Matrix.of fun (i : Fin m) (j : Fin n) ↦
        (MvPolynomial.X (i, j) : MvPolynomial (Fin m × Fin n) k)).mulVecLin).minorsIdeal
      (p + 1)).radical.IsPrime := by
  let e : Fin m × Fin n × Fin 1 ≃ Fin m × Fin n :=
    { toFun := fun ijl ↦ (ijl.1, ijl.2.1)
      invFun := fun ij ↦ (ij.1, ij.2, 0)
      left_inv := fun ⟨i, j, l⟩ ↦ by fin_cases l; rfl
      right_inv := fun _ ↦ rfl }
  let φ : MvPolynomial (Fin m × Fin n × Fin 1) k ≃ₐ[k] MvPolynomial (Fin m × Fin n) k :=
    MvPolynomial.renameEquiv k e
  have hbot :
      (LinearMap.range (flattening2 (genericTensor3 m n 1 k)).mulVecLin).minorsIdeal (n + 1) =
        ⊥ :=
    minorIdeal_eq_bot_of_card_row_lt _ (by simp)
  let hcol : Fin 1 × Fin n ≃ Fin n :=
    { toFun := Prod.snd
      invFun := fun j ↦ (0, j)
      left_inv := fun ⟨l, _⟩ ↦ by fin_cases l; rfl
      right_inv := fun _ ↦ rfl }
  have hmap : (doubleFlatteningIdeal k m n 1 (p + 1) (n + 1)).map φ.toRingEquiv.toRingHom =
      (LinearMap.range (Matrix.of fun (i : Fin m) (j : Fin n) ↦
          (MvPolynomial.X (i, j) : MvPolynomial (Fin m × Fin n) k)).mulVecLin).minorsIdeal
        (p + 1) := by
    rw [doubleFlatteningIdeal_eq_sup, hbot, sup_bot_eq, map_minorIdeal_ringHom,
      Matrix.minorsIdeal_range_eq_span_det_submatrix,
      Matrix.minorsIdeal_range_eq_span_det_submatrix]
    refine congrArg Ideal.span (matrixMinors_eq_of_colEquiv hcol (fun i ⟨l, j⟩ ↦ ?_) (p + 1))
    simp [Matrix.map_apply, flattening1_apply, genericTensor3_apply, φ, e, hcol]
  exact isPrime_radical_of_map_ringEquiv φ.toRingEquiv hmap
    (isPrime_radical_doubleFlatteningIdeal k m n 1 p n)

/-- Over any field `k`, the radical of the `(b + 1)`-minor ideal of a single canonical flattening
of `genericTensor a k` is prime. -/
theorem isPrime_radical_minorIdeal_canonicalFlattening (k : Type*) [Field k] {n : ℕ}
    (a : Fin n → ℕ) (j : Fin n) (b : ℕ) :
    ((LinearMap.range (canonicalFlattening (genericTensor a k) j).mulVecLin).minorsIdeal
      (b + 1)).radical.IsPrime := by
  let cEquiv : OtherIdx a j ≃ Fin (Fintype.card (OtherIdx a j)) := Fintype.equivFin (OtherIdx a j)
  let e : Fin (a j) × Fin (Fintype.card (OtherIdx a j)) ≃ ((t : Fin n) → Fin (a t)) :=
    { toFun := fun rc ↦ insertCoord j rc.1 (cEquiv.symm rc.2)
      invFun := fun idx ↦ (idx j, cEquiv fun t ↦ idx t.1)
      left_inv := fun ⟨r, c⟩ ↦ by
        refine Prod.ext (insertCoord_self j r _) ?_
        dsimp only
        have hfun : (fun t : {t : Fin n // t ≠ j} ↦ insertCoord j r (cEquiv.symm c) t.1) =
            cEquiv.symm c := funext fun ⟨t, ht⟩ ↦ insertCoord_ne ht r _
        rw [hfun, Equiv.apply_symm_apply]
      right_inv := fun idx ↦ by
        funext t; dsimp only; by_cases ht : t = j
        · subst ht; exact insertCoord_self t (idx t) _
        · rw [insertCoord_ne ht, Equiv.symm_apply_apply] }
  let φ := MvPolynomial.renameEquiv k e
  have hmap :
      ((LinearMap.range (Matrix.of fun (r : Fin (a j))
            (c : Fin (Fintype.card (OtherIdx a j))) ↦
          (MvPolynomial.X (r, c) :
            MvPolynomial (Fin (a j) × Fin (Fintype.card (OtherIdx a j))) k)).mulVecLin).minorsIdeal
        (b + 1)).map φ.toRingEquiv.toRingHom =
      (LinearMap.range (canonicalFlattening (genericTensor a k) j).mulVecLin).minorsIdeal
        (b + 1) := by
    rw [map_minorIdeal_ringHom, Matrix.minorsIdeal_range_eq_span_det_submatrix,
      Matrix.minorsIdeal_range_eq_span_det_submatrix]
    refine congrArg Ideal.span (matrixMinors_eq_of_colEquiv cEquiv.symm (fun r c ↦ ?_) (b + 1))
    exact MvPolynomial.rename_X e (r, c)
  exact isPrime_radical_of_map_ringEquiv φ.toRingEquiv hmap
    (isPrime_radical_minorIdeal_generic k (a j) (Fintype.card (OtherIdx a j)) b)

/-- Over any field `k`, for any two axes `j, k_idx` (including `j = k_idx`) of an order-`n` tensor
of shape `a`, the radical of the ideal generated by the `(bj + 1)`-minors of the `j`-th flattening
and the `(bk + 1)`-minors of the `k_idx`-th flattening is prime. -/
theorem isPrime_radical_sup_minorIdeal_canonicalFlattening (k : Type*) [Field k] {n : ℕ}
    (a : Fin n → ℕ) (j k_idx : Fin n) (bj bk : ℕ) :
    ((LinearMap.range (canonicalFlattening (genericTensor a k) j).mulVecLin).minorsIdeal
        (bj + 1) ⊔
      (LinearMap.range (canonicalFlattening (genericTensor a k) k_idx).mulVecLin).minorsIdeal
        (bk + 1)).radical.IsPrime := by
  by_cases hjk : j = k_idx
  · subst hjk
    rw [minorIdeal_sup_minorIdeal]
    have hmin : min (bj + 1) (bk + 1) = min bj bk + 1 := by omega
    rw [hmin]
    exact isPrime_radical_minorIdeal_canonicalFlattening k a j (min bj bk)
  · let φ := MvPolynomial.renameEquiv k (tensorIdxEquiv a hjk).symm
    have h1 :
        (LinearMap.range (canonicalFlattening (genericTensor a k) j).mulVecLin).minorsIdeal
          (bj + 1) =
        (LinearMap.range (flatteningPairMat1 a hjk k).mulVecLin).minorsIdeal (bj + 1) :=
      (isFlatteningMatrix_canonicalFlattening _ j).minorIdeal_genericTensor_eq
        (isFlatteningMatrix_flatteningPairMat1 a hjk k) (bj + 1)
    have h2 :
        (LinearMap.range (canonicalFlattening (genericTensor a k) k_idx).mulVecLin).minorsIdeal
          (bk + 1) =
        (LinearMap.range (flatteningPairMat2 a hjk k).mulVecLin).minorsIdeal (bk + 1) :=
      (isFlatteningMatrix_canonicalFlattening _ k_idx).minorIdeal_genericTensor_eq
        (isFlatteningMatrix_flatteningPairMat2 a hjk k) (bk + 1)
    have hmap :
        (doubleFlatteningIdeal k (a j) (a k_idx) (pairRestCard a j k_idx) (bj + 1) (bk + 1)).map
            φ.toRingEquiv.toRingHom =
          (LinearMap.range (canonicalFlattening (genericTensor a k) j).mulVecLin).minorsIdeal
              (bj + 1) ⊔
            (LinearMap.range (canonicalFlattening (genericTensor a k) k_idx).mulVecLin).minorsIdeal
              (bk + 1) := by
      rw [h1, h2, doubleFlatteningIdeal_eq_sup, Ideal.map_sup, map_minorIdeal_ringHom,
        map_minorIdeal_ringHom]
      congr 1
      · rw [show (flattening1 (genericTensor3 (a j) (a k_idx) (pairRestCard a j k_idx) k)).map
            φ.toRingEquiv.toRingHom = flatteningPairMat1 a hjk k by
          ext p iq; simp [Matrix.map_apply, flattening1_apply, genericTensor3_apply, φ]]
      · rw [show (flattening2 (genericTensor3 (a j) (a k_idx) (pairRestCard a j k_idx) k)).map
            φ.toRingEquiv.toRingHom = flatteningPairMat2 a hjk k by
          ext q ip; simp [Matrix.map_apply, flattening2_apply, genericTensor3_apply, φ]]
    exact isPrime_radical_of_map_ringEquiv φ.toRingEquiv hmap
      (isPrime_radical_doubleFlatteningIdeal k (a j) (a k_idx) (pairRestCard a j k_idx) bj bk)

/-- Whenever the ideal generated by the `(bj + 1)`-minors of the `j`-th flattening and the
`(bk + 1)`-minors of the `k_idx`-th flattening of `genericTensor a k` is radical, it is prime. -/
theorem isPrime_sup_minorIdeal_canonicalFlattening_of_isRadical (k : Type*) [Field k] {n : ℕ}
    (a : Fin n → ℕ) (j k_idx : Fin n) (bj bk : ℕ)
    (hrad :
      ((LinearMap.range (canonicalFlattening (genericTensor a k) j).mulVecLin).minorsIdeal
          (bj + 1) ⊔
        (LinearMap.range (canonicalFlattening (genericTensor a k) k_idx).mulVecLin).minorsIdeal
          (bk + 1)).IsRadical) :
    ((LinearMap.range (canonicalFlattening (genericTensor a k) j).mulVecLin).minorsIdeal
        (bj + 1) ⊔
      (LinearMap.range (canonicalFlattening (genericTensor a k) k_idx).mulVecLin).minorsIdeal
        (bk + 1)).IsPrime :=
  hrad.radical ▸ isPrime_radical_sup_minorIdeal_canonicalFlattening k a j k_idx bj bk

end GenericMatrixAndOrderN

end Papers.arxiv_2305_01724
