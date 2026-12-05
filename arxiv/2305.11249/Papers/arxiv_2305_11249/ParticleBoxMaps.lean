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

public import Papers.arxiv_2305_11249.CyclicPowerSpectrum
public import Papers.arxiv_2305_11249.ParticleBox

/-!
# Random Maps, the da Costa Recurrence, and Degeneracies on Powers of Cyclic Groups

Formalization of Section 5.1 (`\label{sec.random_coalescing_maps}`: Equations `\eqref{eq:recursion}`
and `\eqref{eq:R_all}`, Corollary 5.5 `\label{cor.degeneracy_random_maps}`, and Remark 5.6 on
inclusion-matrix singular values) of Bernat Bassols-Cornudella and Francesco Viganò,
*Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
(`accepted_arxiv.tex`), over Mathlib,
`Papers.«arxiv-2305.11249».CyclicPowerSpectrum`, and `Papers.«arxiv-2305.11249».ParticleBox`.

## Main declarations

- Gram matrix identity, kernel, and rank for $\Sigma_{\mathrm{all}}$:
  `card_eq_zmod_eq_zeroCoordWeight`, `transpose_mul_restrictionMatrix_zmod`,
  `transpose_mul_restrictionMatrix_zmod_id`, `transpose_mul_restrictionMatrix_zmod_id_apply`,
  `ker_restrictionMatrix_mul_zmod_eq_ker_realRightWalkMatrix`,
  `finrank_ker_restrictionMatrix_zmod`, `finrank_ker_restrictionMatrix_all`,
  `rank_restrictionMatrix_zmod`, `rank_restrictionMatrix_all`.
- Closed-form solution to the da Costa et al. recurrence: `randomMapRank`, `daCostaRank`,
  `restrictionMatrix_zero_apply`, `rank_restrictionMatrix_zero`, `rank_restrictionMatrix_all_zero`,
  `randomMapRank_self`, `randomMapRank_self_pred`, `randomMapRank_recurrence`,
  `daCostaRank_eq_randomMapRank`, `rank_restrictionMatrix_zmod_eq_randomMapRank`,
  `rank_restrictionMatrix_zmod_eq_daCostaRank`, `rank_restrictionMatrix_all_eq_randomMapRank`,
  `rank_restrictionMatrix_all_eq_daCostaRank`, `rank_restrictionMatrix_zmod_recurrence`,
  `rank_restrictionMatrix_all_recurrence`.
- Degeneracy bounds and exact dimension formulas (Corollary 5.5):
  `degeneracy_zmod_le`, `degeneracy_all_le`, `degeneracy_zmod_eq_of_interior_or_codimOneFacet`,
  `degeneracy_all_eq_of_interior_or_codimOneFacet`, `degeneracy_zmod_eq_of_interior`,
  `degeneracy_zmod_eq_of_codimOneFacet`.
- Gram spectrum, singular-value square-root relation (Remark 5.6), and hypercube witnesses:
  `spectrum_transpose_mul_restrictionMatrix_zmod`, `spectrum_transpose_mul_restrictionMatrix_all`,
  `hasEigenvalue_transpose_mul_restrictionMatrix_zmod`,
  `dotProduct_restrictionMatrix_mulVec_eq_sq_sqrt_eigenvalue`,
  `witness_zmodTwo_three_ranks`, `witness_zmodTwo_three_degeneracies`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 5.1 Gram matrix identity & rank formula (`\label{sec.random_coalescing_maps}`,
    `\label{eq:R_all}`, lines 836–856): `card_eq_zmod_eq_zeroCoordWeight`,
    `transpose_mul_restrictionMatrix_zmod`, `transpose_mul_restrictionMatrix_zmod_id`,
    `transpose_mul_restrictionMatrix_zmod_id_apply`,
    `ker_restrictionMatrix_mul_zmod_eq_ker_realRightWalkMatrix`,
    `finrank_ker_restrictionMatrix_zmod`, `finrank_ker_restrictionMatrix_all`,
    `rank_restrictionMatrix_zmod`, `rank_restrictionMatrix_all`.
  - Section 5.1 da Costa et al. recurrence (`\label{eq:recursion}`, lines 839–856):
    `randomMapRank`, `daCostaRank`, `restrictionMatrix_zero_apply`, `rank_restrictionMatrix_zero`,
    `rank_restrictionMatrix_all_zero`, `randomMapRank_self`, `randomMapRank_self_pred`,
    `randomMapRank_recurrence`, `daCostaRank_eq_randomMapRank`,
    `rank_restrictionMatrix_zmod_eq_randomMapRank`, `rank_restrictionMatrix_zmod_eq_daCostaRank`,
    `rank_restrictionMatrix_zmod_recurrence`, `rank_restrictionMatrix_all_recurrence`.
  - Corollary 5.5 (`\label{cor.degeneracy_random_maps}`, lines 858–864):
    `degeneracy_zmod_le`, `degeneracy_all_le`, `degeneracy_zmod_eq_of_interior_or_codimOneFacet`,
    `degeneracy_all_eq_of_interior_or_codimOneFacet`, `degeneracy_zmod_eq_of_interior`,
    `degeneracy_zmod_eq_of_codimOneFacet`.
  - Remark 5.6 (lines 866–868, singular values of $M^k$ and eigenvalues of
    $\mathbf{A}_{\mathrm{Bin}}((\mathbb{Z}_m)^n, \mathcal{Z}, k)$):
    `spectrum_transpose_mul_restrictionMatrix_zmod`,
    `spectrum_transpose_mul_restrictionMatrix_all`,
    `hasEigenvalue_transpose_mul_restrictionMatrix_zmod`,
    `dotProduct_restrictionMatrix_mulVec_eq_sq_sqrt_eigenvalue`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11249

open RepresentationTheory TopologicalSpace

open scoped BigOperators Matrix Pointwise

/-! ### 1. Gram Matrix Identity, Kernel, and Rank for Random Maps ($\Sigma_{\mathrm{all}}$) -/

section GramKernelRankRandomMaps

private lemma restrictionMatrix_reindex (n k : ℕ) {M₁ M₂ S₁ S₂ : Type*}
    [DecidableEq M₁] [DecidableEq M₂] (eM : M₁ ≃ M₂) (eS : S₁ ≃ S₂)
    (eval₁ : S₁ → (Fin n → M₁)) (eval₂ : S₂ → (Fin n → M₂))
    (hcompat : ∀ s x, eM (eval₁ s x) = eval₂ (eS s) x) :
    (restrictionMatrix n k eval₁).reindex
        ((Equiv.refl (Fin k ↪o Fin n)).prodCongr (Equiv.arrowCongr (Equiv.refl (Fin k)) eM)) eS =
      restrictionMatrix n k eval₂ := by
  ext ⟨i, j⟩ s
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    restrictionMatrix_apply]
  have hiff :
      ((fun r ↦ eval₁ (eS.symm s) (i r)) = (Equiv.arrowCongr (Equiv.refl (Fin k)) eM).symm j) ↔
        (fun r ↦ eval₂ s (i r)) = j := by
    constructor
    · intro h
      funext r
      have hr := congrArg eM (congrFun h r)
      simpa [hcompat (eS.symm s) (i r), Equiv.arrowCongr] using hr
    · intro h
      funext r
      apply eM.injective
      have hr := congrFun h r
      simpa [hcompat (eS.symm s) (i r), Equiv.arrowCongr] using hr
  by_cases h : (fun r ↦ eval₂ s (i r)) = j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma reindex_mulVec_eq {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (M : Matrix ι₁ κ₁ ℝ) (v : κ₂ → ℝ) :
    (M.reindex e₁ e₂) *ᵥ v = fun i₂ ↦ (M *ᵥ (v ∘ e₂)) (e₁.symm i₂) := by
  funext i₂
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv e₂.symm _ _ fun j₂ ↦ by simp

private noncomputable def kerReindexMulVecLinEquiv {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (M : Matrix ι₁ κ₁ ℝ) :
    LinearMap.ker (M.reindex e₁ e₂).mulVecLin ≃ₗ[ℝ] LinearMap.ker M.mulVecLin where
  toFun v := ⟨v.1 ∘ e₂, by
    have hv : (M.reindex e₁ e₂) *ᵥ v.1 = 0 := v.2
    rw [reindex_mulVec_eq] at hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i₁
    simpa using congrFun hv (e₁ i₁)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun w := ⟨w.1 ∘ e₂.symm, by
    have hw : M *ᵥ w.1 = 0 := w.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, reindex_mulVec_eq]
    have hcomp : (w.1 ∘ e₂.symm) ∘ e₂ = w.1 := funext fun _ ↦ by simp
    rw [hcomp, hw]
    rfl⟩
  left_inv v := Subtype.ext <| funext fun j₂ ↦ congrArg v.1 (e₂.apply_symm_apply j₂)
  right_inv w := Subtype.ext <| funext fun j₁ ↦ congrArg w.1 (e₂.symm_apply_apply j₁)

private lemma finrank_ker_reindex_mulVecLin {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (M : Matrix ι₁ κ₁ ℝ) :
    Module.finrank ℝ (LinearMap.ker (M.reindex e₁ e₂).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) :=
  LinearEquiv.finrank_eq (kerReindexMulVecLinEquiv e₁ e₂ M)

private lemma transpose_mul_reindex {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (M : Matrix ι₁ κ₁ ℝ) :
    (M.reindex e₁ e₂)ᵀ * M.reindex e₁ e₂ = (Mᵀ * M).reindex e₂ e₂ := by
  ext j₂ k₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₁.symm _ _ fun i₂ ↦ rfl

/-- The number of coordinates on which `f g : Fin n → ZMod m` agree equals the zero-coordinate
weight of `Multiplicative.ofAdd (g - f)`. -/
theorem card_eq_zmod_eq_zeroCoordWeight (n m : ℕ) (f g : Fin n → ZMod m) :
    (Finset.univ.filter fun x : Fin n ↦ f x = g x).card =
      zeroCoordWeight n m (Multiplicative.ofAdd (g - f)) := by
  rw [zeroCoordWeight_def, toAdd_ofAdd]
  congr 1
  ext x
  simp [sub_eq_zero, eq_comm]

/-- Gram matrix identity for `restrictionMatrix` on `Multiplicative (Fin n → ZMod m)`:
`(M^k)ᵀ * M^k = A_Bin((ℤ_m)^n, Z, k)`. -/
theorem transpose_mul_restrictionMatrix_zmod (n m k : ℕ) [NeZero m] :
    (restrictionMatrix n k
        (Multiplicative.toAdd : Multiplicative (Fin n → ZMod m) → (Fin n → ZMod m)))ᵀ *
      restrictionMatrix n k
        (Multiplicative.toAdd : Multiplicative (Fin n → ZMod m) → (Fin n → ZMod m)) =
    realRightWalkMatrix
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ)) := by
  ext f g
  rw [transpose_mul_restrictionMatrix_apply, realRightWalkMatrix_apply, binomialWeight_apply,
    card_eq_zmod_eq_zeroCoordWeight]
  have hmul : Multiplicative.ofAdd (Multiplicative.toAdd g - Multiplicative.toAdd f) = g * f⁻¹ := by
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, ofAdd_toAdd, ofAdd_toAdd]
  rw [hmul]

private lemma restrictionMatrix_zmod_id_eq_reindex (n m k : ℕ) :
    restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) =
      (restrictionMatrix n k
        (Multiplicative.toAdd : Multiplicative (Fin n → ZMod m) → (Fin n → ZMod m))).reindex
        ((Equiv.refl (Fin k ↪o Fin n)).prodCongr
          (Equiv.arrowCongr (Equiv.refl (Fin k)) (Equiv.refl (ZMod m))))
        Multiplicative.toAdd :=
  (restrictionMatrix_reindex n k (Equiv.refl (ZMod m)) Multiplicative.toAdd
    Multiplicative.toAdd id fun _ _ ↦ rfl).symm

private lemma restrictionMatrix_zmod_eq_reindex_all (n m k : ℕ) [NeZero m] :
    restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) =
      (restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m))).reindex
        ((Equiv.refl (Fin k ↪o Fin n)).prodCongr
          (Equiv.arrowCongr (Equiv.refl (Fin k)) (ZMod.finEquiv m).toEquiv))
        (Equiv.arrowCongr (Equiv.refl (Fin n)) (ZMod.finEquiv m).toEquiv) :=
  (restrictionMatrix_reindex n k (ZMod.finEquiv m).toEquiv
    (Equiv.arrowCongr (Equiv.refl (Fin n)) (ZMod.finEquiv m).toEquiv) id id fun _ _ ↦ rfl).symm

/-- Gram matrix identity on `Fin n → ZMod m` (`eval = id`) via `Matrix.reindex` along
`Multiplicative.toAdd`. -/
theorem transpose_mul_restrictionMatrix_zmod_id (n m k : ℕ) [NeZero m] :
    (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)))ᵀ *
      restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) =
    (realRightWalkMatrix
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ))).reindex
      Multiplicative.toAdd Multiplicative.toAdd := by
  rw [restrictionMatrix_zmod_id_eq_reindex, transpose_mul_reindex,
    transpose_mul_restrictionMatrix_zmod]

/-- Entrywise Gram matrix formula on `Fin n → ZMod m`: entry `(f, g)` equals
`\binom{\mathsf{Z}(g - f)}{k}`. -/
theorem transpose_mul_restrictionMatrix_zmod_id_apply (n m k : ℕ) [NeZero m]
    (f g : Fin n → ZMod m) :
    ((restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)))ᵀ *
      restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))) f g =
    (binomialWeight (zeroCoordWeight n m) k (Multiplicative.ofAdd (g - f)) : ℝ) := by
  rw [transpose_mul_restrictionMatrix_apply, card_eq_zmod_eq_zeroCoordWeight, binomialWeight_apply]
  rfl

/-- The kernel of `restrictionMatrix` on `Multiplicative (Fin n → ZMod m)` coincides with the
kernel of the binomial Cayley adjacency matrix on `Multiplicative (Fin n → ZMod m)`. -/
theorem ker_restrictionMatrix_mul_zmod_eq_ker_realRightWalkMatrix (n m k : ℕ) [NeZero m] :
    LinearMap.ker
      (restrictionMatrix n k
        (Multiplicative.toAdd : Multiplicative (Fin n → ZMod m) → (Fin n → ZMod m))).mulVecLin =
    LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ)))) := by
  rw [← ker_transpose_mul_self_mulVecLin, transpose_mul_restrictionMatrix_zmod,
    Matrix.toLin'_apply']

/-- Exact kernel dimension of `restrictionMatrix n k id` on `Fin n → ZMod m` for `[NeZero m]` and
`k ≤ n`: equals $\sum_{t < n - k} \binom{n}{t} (m - 1)^{n - t}$. -/
theorem finrank_ker_restrictionMatrix_zmod (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ
      (LinearMap.ker
        (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))).mulVecLin) =
    ∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) := by
  rw [restrictionMatrix_zmod_id_eq_reindex, finrank_ker_reindex_mulVecLin,
    ker_restrictionMatrix_mul_zmod_eq_ker_realRightWalkMatrix,
    finrank_ker_realRightWalkMatrix_zeroCoordWeight n m hk]

/-- Exact kernel dimension of `restrictionMatrix n k id` on `Fin n → Fin m` for `[NeZero m]` and
`k ≤ n`: equals $\sum_{t < n - k} \binom{n}{t} (m - 1)^{n - t}$. -/
theorem finrank_ker_restrictionMatrix_all (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ
      (LinearMap.ker
        (restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m))).mulVecLin) =
    ∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) := by
  have hker := finrank_ker_restrictionMatrix_zmod n m hk
  rwa [restrictionMatrix_zmod_eq_reindex_all, finrank_ker_reindex_mulVecLin] at hker

/-- Closed-form rank of `restrictionMatrix n k id` on `Fin n → ZMod m` for `[NeZero m]` and `k ≤ n`:
equals $\sum_{t = 0}^k \binom{n}{t} (m - 1)^t$. -/
theorem rank_restrictionMatrix_zmod (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Matrix.rank (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))) =
      ∑ t ∈ Finset.range (k + 1), n.choose t * (m - 1) ^ t := by
  rw [restrictionMatrix_zmod_id_eq_reindex, Matrix.rank_reindex, ← rank_transpose_mul_self,
    transpose_mul_restrictionMatrix_zmod, rank_realRightWalkMatrix_zeroCoordWeight n m hk]

/-- Closed-form rank of `restrictionMatrix n k id` on `Fin n → Fin m` for `[NeZero m]` and `k ≤ n`:
equals $\sum_{t = 0}^k \binom{n}{t} (m - 1)^t$. -/
theorem rank_restrictionMatrix_all (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Matrix.rank (restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m))) =
      ∑ t ∈ Finset.range (k + 1), n.choose t * (m - 1) ^ t := by
  have hrk := rank_restrictionMatrix_zmod n m hk
  rwa [restrictionMatrix_zmod_eq_reindex_all, Matrix.rank_reindex] at hrk

end GramKernelRankRandomMaps

/-! ### 2. Closed-Form Solution to the da Costa et al. Recurrence -/

section DaCostaRecurrence

/-- Closed-form rank sequence $R^{n,m}_k = \sum_{t = 0}^k \binom{n}{t} (m - 1)^t$ for random
maps. -/
def randomMapRank (n m k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (k + 1), n.choose t * (m - 1) ^ t

theorem randomMapRank_def (n m k : ℕ) :
    randomMapRank n m k = ∑ t ∈ Finset.range (k + 1), n.choose t * (m - 1) ^ t := (rfl)

@[simp, grind =]
theorem randomMapRank_zero (n m : ℕ) : randomMapRank n m 0 = 1 := by
  simp [randomMapRank_def]

/-- Step identity for `randomMapRank n m (k + 1)`. -/
theorem randomMapRank_succ (n m k : ℕ) :
    randomMapRank n m (k + 1) = randomMapRank n m k + n.choose (k + 1) * (m - 1) ^ (k + 1) := by
  rw [randomMapRank_def, Finset.sum_range_succ, ← randomMapRank_def]

/-- Recursive rank sequence of da Costa et al.:
$R^{n,m}_0 = 1$ and $R^{n,m}_{k+1} = R^{n,m}_k + \binom{n}{k+1}(m^{k+1} - R^{k+1,m}_k)$. -/
def daCostaRank (m : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => daCostaRank m n k + n.choose (k + 1) * (m ^ (k + 1) - daCostaRank m (k + 1) k)

@[simp, grind =]
theorem daCostaRank_zero (m n : ℕ) : daCostaRank m n 0 = 1 := (rfl)

@[simp, grind =]
theorem daCostaRank_succ (m n k : ℕ) :
    daCostaRank m n (k + 1) =
      daCostaRank m n k + n.choose (k + 1) * (m ^ (k + 1) - daCostaRank m (k + 1) k) := (rfl)

/-- Every entry of the `0`-th restriction matrix `M^0` equals `1`. -/
@[simp, grind =]
theorem restrictionMatrix_zero_apply (n : ℕ) {M S : Type*} [DecidableEq M]
    (eval : S → (Fin n → M)) (row : (Fin 0 ↪o Fin n) × (Fin 0 → M)) (f : S) :
    restrictionMatrix n 0 eval row f = 1 := by
  have heq : (fun r : Fin 0 ↦ eval f (row.1 r)) = row.2 := funext fun r ↦ Fin.elim0 r
  rw [restrictionMatrix_apply, ite_eq_left heq]

/-- Initial condition at `k = 0`: `restrictionMatrix n 0 id` on `Fin n → ZMod m` has rank `1`,
matching `randomMapRank n m 0 = 1`. -/
theorem rank_restrictionMatrix_zero (n m : ℕ) [NeZero m] :
    Matrix.rank (restrictionMatrix n 0 (id : (Fin n → ZMod m) → (Fin n → ZMod m))) = 1 ∧
      randomMapRank n m 0 = 1 := by
  refine ⟨?_, randomMapRank_zero n m⟩
  rw [rank_restrictionMatrix_zmod n m (Nat.zero_le n)]
  simp

/-- Initial condition at `k = 0` on `Fin n → Fin m`: `restrictionMatrix n 0 id` has rank `1`. -/
theorem rank_restrictionMatrix_all_zero (n m : ℕ) [NeZero m] :
    Matrix.rank (restrictionMatrix n 0 (id : (Fin n → Fin m) → (Fin n → Fin m))) = 1 := by
  rw [rank_restrictionMatrix_all n m (Nat.zero_le n)]
  simp

/-- Binomial evaluation at `k = n`: for `[NeZero m]`, `randomMapRank k m k = m ^ k`. -/
theorem randomMapRank_self (k m : ℕ) [NeZero m] : randomMapRank k m k = m ^ k := by
  rw [randomMapRank_def]
  have hpow : m ^ k = ∑ t ∈ Finset.range (k + 1), (m - 1) ^ t * 1 ^ (k - t) * k.choose t := by
    have hp := add_pow (m - 1) 1 k
    rw [Nat.sub_add_cancel (NeZero.pos m)] at hp
    simpa only [Nat.cast_id] using hp
  rw [hpow]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [one_pow, mul_one, mul_comm]

/-- Key binomial identity behind the da Costa recurrence: for `[NeZero m]` and `1 ≤ k`,
`randomMapRank k m (k - 1) ≤ m ^ k` and `m ^ k - randomMapRank k m (k - 1) = (m - 1) ^ k`. -/
theorem randomMapRank_self_pred (k m : ℕ) [NeZero m] (hk : 1 ≤ k) :
    randomMapRank k m (k - 1) ≤ m ^ k ∧
      m ^ k - randomMapRank k m (k - 1) = (m - 1) ^ k := by
  have hsum : randomMapRank k m (k - 1) + (m - 1) ^ k = m ^ k := by
    have hsucc := randomMapRank_succ k m (k - 1)
    rw [Nat.sub_add_cancel hk, randomMapRank_self k m, Nat.choose_self, one_mul] at hsucc
    exact hsucc.symm
  omega

/-- The closed-form sum `randomMapRank` satisfies the da Costa recurrence
$R^{n,m}_k = R^{n,m}_{k-1} + \binom{n}{k} (m^k - R^{k,m}_{k-1})$ for `[NeZero m]` and `1 ≤ k`. -/
theorem randomMapRank_recurrence (n m : ℕ) [NeZero m] {k : ℕ} (hk : 1 ≤ k) :
    randomMapRank n m k =
      randomMapRank n m (k - 1) + n.choose k * (m ^ k - randomMapRank k m (k - 1)) := by
  have hsucc := randomMapRank_succ n m (k - 1)
  rw [Nat.sub_add_cancel hk] at hsucc
  rw [hsucc, (randomMapRank_self_pred k m hk).2]

/-- Exact agreement of the recursive da Costa sequence `daCostaRank` and the closed-form sum
`randomMapRank` for all `n k : ℕ` when `[NeZero m]`. -/
theorem daCostaRank_eq_randomMapRank (n m k : ℕ) [NeZero m] :
    daCostaRank m n k = randomMapRank n m k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hsub : m ^ (k + 1) - randomMapRank (k + 1) m k = (m - 1) ^ (k + 1) :=
      (randomMapRank_self_pred (k + 1) m (Nat.succ_pos k)).2
    rw [daCostaRank_succ, ih n, ih (k + 1), hsub, randomMapRank_succ]

/-- For `[NeZero m]` and `k ≤ n`, the rank of `restrictionMatrix n k id` on `Fin n → ZMod m` equals
`randomMapRank n m k`. -/
theorem rank_restrictionMatrix_zmod_eq_randomMapRank (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Matrix.rank (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))) =
      randomMapRank n m k :=
  rank_restrictionMatrix_zmod n m hk

/-- For `[NeZero m]` and `k ≤ n`, the rank of `restrictionMatrix n k id` on `Fin n → ZMod m` equals
`daCostaRank m n k`. -/
theorem rank_restrictionMatrix_zmod_eq_daCostaRank (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Matrix.rank (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))) =
      daCostaRank m n k := by
  rw [daCostaRank_eq_randomMapRank, rank_restrictionMatrix_zmod_eq_randomMapRank n m hk]

/-- For `[NeZero m]` and `k ≤ n`, the rank of `restrictionMatrix n k id` on `Fin n → Fin m` equals
`randomMapRank n m k`. -/
theorem rank_restrictionMatrix_all_eq_randomMapRank (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Matrix.rank (restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m))) =
      randomMapRank n m k :=
  rank_restrictionMatrix_all n m hk

/-- For `[NeZero m]` and `k ≤ n`, the rank of `restrictionMatrix n k id` on `Fin n → Fin m` equals
`daCostaRank m n k`. -/
theorem rank_restrictionMatrix_all_eq_daCostaRank (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Matrix.rank (restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m))) =
      daCostaRank m n k := by
  rw [daCostaRank_eq_randomMapRank, rank_restrictionMatrix_all_eq_randomMapRank n m hk]

/-- Direct matrix-rank form of the da Costa et al. recurrence on `Fin n → ZMod m` for `[NeZero m]`
and `1 ≤ k ≤ n`. -/
theorem rank_restrictionMatrix_zmod_recurrence (n m : ℕ) [NeZero m] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Matrix.rank (restrictionMatrix k (k - 1) (id : (Fin k → ZMod m) → (Fin k → ZMod m))) ≤ m ^ k ∧
      Matrix.rank (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))) =
        Matrix.rank (restrictionMatrix n (k - 1) (id : (Fin n → ZMod m) → (Fin n → ZMod m))) +
          n.choose k * (m ^ k -
            Matrix.rank (restrictionMatrix k (k - 1)
              (id : (Fin k → ZMod m) → (Fin k → ZMod m)))) := by
  rw [rank_restrictionMatrix_zmod_eq_randomMapRank k m (Nat.sub_le k 1),
    rank_restrictionMatrix_zmod_eq_randomMapRank n m hkn,
    rank_restrictionMatrix_zmod_eq_randomMapRank n m (le_trans (Nat.sub_le k 1) hkn)]
  exact ⟨(randomMapRank_self_pred k m hk1).1, randomMapRank_recurrence n m hk1⟩

/-- Direct matrix-rank form of the da Costa et al. recurrence on `Fin n → Fin m` for `[NeZero m]`
and `1 ≤ k ≤ n`. -/
theorem rank_restrictionMatrix_all_recurrence (n m : ℕ) [NeZero m] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Matrix.rank (restrictionMatrix k (k - 1) (id : (Fin k → Fin m) → (Fin k → Fin m))) ≤ m ^ k ∧
      Matrix.rank (restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m))) =
        Matrix.rank (restrictionMatrix n (k - 1) (id : (Fin n → Fin m) → (Fin n → Fin m))) +
          n.choose k * (m ^ k -
            Matrix.rank (restrictionMatrix k (k - 1)
              (id : (Fin k → Fin m) → (Fin k → Fin m)))) := by
  rw [rank_restrictionMatrix_all_eq_randomMapRank k m (Nat.sub_le k 1),
    rank_restrictionMatrix_all_eq_randomMapRank n m hkn,
    rank_restrictionMatrix_all_eq_randomMapRank n m (le_trans (Nat.sub_le k 1) hkn)]
  exact ⟨(randomMapRank_self_pred k m hk1).1, randomMapRank_recurrence n m hk1⟩

end DaCostaRecurrence

/-! ### 3. Degeneracy of Random Maps (Corollary 5.5) and Gram Spectrum (Remark 5.6) -/

section DegeneracyAndSingularValues

/-- Upper bound on the degeneracy of random maps on `Fin n → ZMod m`: for `[NeZero m]` and `k ≤ n`,
the degeneracy of any `p` is at most $\sum_{t < n - k} \binom{n}{t} (m - 1)^{n - t}$. -/
theorem degeneracy_zmod_le (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    (p : (Fin n → ZMod m) → ℝ) :
    degeneracy n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) p ≤
      (∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) : ℕ) := by
  rw [← finrank_ker_restrictionMatrix_zmod n m hk]
  exact degeneracy_le_finrank_ker n k id p

/-- Upper bound on the degeneracy of random maps on `Fin n → Fin m`: for `[NeZero m]` and `k ≤ n`,
the degeneracy of any `p` is at most $\sum_{t < n - k} \binom{n}{t} (m - 1)^{n - t}$. -/
theorem degeneracy_all_le (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    (p : (Fin n → Fin m) → ℝ) :
    degeneracy n k (id : (Fin n → Fin m) → (Fin n → Fin m)) p ≤
      (∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) : ℕ) := by
  rw [← finrank_ker_restrictionMatrix_all n m hk]
  exact degeneracy_le_finrank_ker n k id p

/-- Exact degeneracy formula for random maps on `Fin n → ZMod m`: when `[NeZero m]`, `k ≤ n`, and
`p` lies in the interior or on an open codimension-`1` facet of the simplex, the degeneracy equals
$\sum_{t < n - k} \binom{n}{t} (m - 1)^{n - t}$. -/
theorem degeneracy_zmod_eq_of_interior_or_codimOneFacet (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    {p : (Fin n → ZMod m) → ℝ}
    (hp : p ∈ stdSimplexInterior (Fin n → ZMod m) ∨
      p ∈ stdSimplexCodimOneFacet (Fin n → ZMod m)) :
    degeneracy n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) p =
      (∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) : ℕ) := by
  rw [← finrank_ker_restrictionMatrix_zmod n m hk]
  exact degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet hk id hp

/-- Exact degeneracy formula for random maps on `Fin n → Fin m`: when `[NeZero m]`, `k ≤ n`, and
`p` lies in the interior or on an open codimension-`1` facet of the simplex, the degeneracy equals
$\sum_{t < n - k} \binom{n}{t} (m - 1)^{n - t}$. -/
theorem degeneracy_all_eq_of_interior_or_codimOneFacet (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    {p : (Fin n → Fin m) → ℝ}
    (hp : p ∈ stdSimplexInterior (Fin n → Fin m) ∨
      p ∈ stdSimplexCodimOneFacet (Fin n → Fin m)) :
    degeneracy n k (id : (Fin n → Fin m) → (Fin n → Fin m)) p =
      (∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) : ℕ) := by
  rw [← finrank_ker_restrictionMatrix_all n m hk]
  exact degeneracy_eq_finrank_ker_of_interior_or_codimOneFacet hk id hp

/-- Exact degeneracy formula on `Fin n → ZMod m` for interior distributions. -/
theorem degeneracy_zmod_eq_of_interior (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    {p : (Fin n → ZMod m) → ℝ} (hp : p ∈ stdSimplexInterior (Fin n → ZMod m)) :
    degeneracy n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) p =
      (∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) : ℕ) :=
  degeneracy_zmod_eq_of_interior_or_codimOneFacet n m hk (Or.inl hp)

/-- Exact degeneracy formula on `Fin n → ZMod m` for open codimension-`1` facet distributions. -/
theorem degeneracy_zmod_eq_of_codimOneFacet (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    {p : (Fin n → ZMod m) → ℝ} (hp : p ∈ stdSimplexCodimOneFacet (Fin n → ZMod m)) :
    degeneracy n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) p =
      (∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) : ℕ) :=
  degeneracy_zmod_eq_of_interior_or_codimOneFacet n m hk (Or.inr hp)

/-- Gram-spectrum characterization on `Fin n → ZMod m`: for `[NeZero m]` and `k ≤ n`, the real
spectrum of `(M^k)ᵀ * M^k` consists precisely of
`((m ^ (n - k) * (zeroCoordWeight n m (Multiplicative.ofAdd y)).choose (n - k) : ℕ) : ℝ)` as `y`
ranges over `Fin n → ZMod m`. -/
theorem spectrum_transpose_mul_restrictionMatrix_zmod (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    spectrum ℝ ((restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)))ᵀ *
        restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))) =
      Set.range (fun y : Fin n → ZMod m ↦
        ((m ^ (n - k) *
          (zeroCoordWeight n m (Multiplicative.ofAdd y)).choose (n - k) : ℕ) : ℝ)) := by
  let hN := IsNormalWeight.binomialWeight (instIsNormalWeightZeroCoordWeight n m) k
  have hinv : ∀ x : Multiplicative (Fin n → ZMod m),
      (binomialWeight (zeroCoordWeight n m) k x⁻¹ : ℝ) =
        (binomialWeight (zeroCoordWeight n m) k x : ℝ) :=
    fun x ↦ congrArg Nat.cast (hN.inv_eq x)
  have hconj : ∀ s t : Multiplicative (Fin n → ZMod m),
      (binomialWeight (zeroCoordWeight n m) k (t * s * t⁻¹) : ℝ) =
        (binomialWeight (zeroCoordWeight n m) k s : ℝ) :=
    fun s t ↦ congrArg Nat.cast (hN.conj_eq s t)
  rw [transpose_mul_restrictionMatrix_zmod_id]
  change spectrum ℝ (Matrix.reindexAlgEquiv ℝ ℝ Multiplicative.toAdd
      (realRightWalkMatrix (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ)))) = _
  rw [AlgEquiv.spectrum_eq,
    spectrum_realRightWalkMatrix (cyclicPowerRep n m)
      (pairwise_isEmpty_equiv_cyclicPowerRep n m) (card_fin_zmod_eq_card_conjClasses n m)
      hinv hconj]
  ext μ
  simp only [Set.mem_range, Complex.ofReal_natCast,
    cayleyEigenvalue_zeroCoordWeight_binomial n m hk, Complex.natCast_re,
    cyclicPowerBinomialEigenvalue_def]

/-- Gram-spectrum characterization on `Fin n → Fin m` for `[NeZero m]` and `k ≤ n`. -/
theorem spectrum_transpose_mul_restrictionMatrix_all (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    spectrum ℝ ((restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m)))ᵀ *
        restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m))) =
      Set.range (fun y : Fin n → ZMod m ↦
        ((m ^ (n - k) *
          (zeroCoordWeight n m (Multiplicative.ofAdd y)).choose (n - k) : ℕ) : ℝ)) := by
  have hgram : (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)))ᵀ *
        restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) =
      Matrix.reindexAlgEquiv ℝ ℝ (Equiv.arrowCongr (Equiv.refl (Fin n)) (ZMod.finEquiv m).toEquiv)
        ((restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m)))ᵀ *
          restrictionMatrix n k (id : (Fin n → Fin m) → (Fin n → Fin m))) := by
    rw [restrictionMatrix_zmod_eq_reindex_all, transpose_mul_reindex]; rfl
  rw [← spectrum_transpose_mul_restrictionMatrix_zmod n m hk, hgram, AlgEquiv.spectrum_eq]

/-- Every `cyclicPowerBinomialEigenvalue n m k y` is a real eigenvalue of the Gram matrix
`(M^k)ᵀ * M^k` on `Fin n → ZMod m` for `[NeZero m]` and `k ≤ n`. -/
theorem hasEigenvalue_transpose_mul_restrictionMatrix_zmod (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ n) (y : Fin n → ZMod m) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)))ᵀ *
        restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))))
      (cyclicPowerBinomialEigenvalue n m k y : ℝ) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    spectrum_transpose_mul_restrictionMatrix_zmod n m hk]
  exact ⟨y, by rw [cyclicPowerBinomialEigenvalue_def]⟩

/-- Singular-value square-root relation: for any eigenvector `v` of `(M^k)ᵀ * M^k` with eigenvalue
`cyclicPowerBinomialEigenvalue n m k y`, the squared Euclidean norm
`(M^k *ᵥ v) ⬝ᵥ (M^k *ᵥ v)` equals `(√λ_y)² * (v ⬝ᵥ v)`. -/
theorem dotProduct_restrictionMatrix_mulVec_eq_sq_sqrt_eigenvalue (n m : ℕ) [NeZero m]
    (k : ℕ) (y : Fin n → ZMod m) {v : (Fin n → ZMod m) → ℝ}
    (hv : v ∈ Module.End.eigenspace
      (Matrix.toLin' ((restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)))ᵀ *
        restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))))
      (cyclicPowerBinomialEigenvalue n m k y : ℝ)) :
    (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) *ᵥ v) ⬝ᵥ
        (restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m)) *ᵥ v) =
      (Real.sqrt (cyclicPowerBinomialEigenvalue n m k y : ℝ)) ^ 2 * (v ⬝ᵥ v) := by
  let M := restrictionMatrix n k (id : (Fin n → ZMod m) → (Fin n → ZMod m))
  have heig : (Mᵀ * M) *ᵥ v = (cyclicPowerBinomialEigenvalue n m k y : ℝ) • v := by
    simpa [M, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv
  calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v)
      = (v ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) := (Matrix.dotProduct_mulVec v Mᵀ (M *ᵥ v)).symm
    _ = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = (cyclicPowerBinomialEigenvalue n m k y : ℝ) * (v ⬝ᵥ v) := by
        rw [heig, dotProduct_smul, smul_eq_mul]
    _ = (Real.sqrt (cyclicPowerBinomialEigenvalue n m k y : ℝ)) ^ 2 * (v ⬝ᵥ v) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Concrete non-vacuity witness on `(ℤ_2)^3` (`n = 3, m = 2`) for `k = 1` and `k = 2`:
verifies `randomMapRank 3 2 1 = 4`, `randomMapRank 3 2 2 = 7`, the da Costa recurrence step
`daCostaRank 2 3 2 = daCostaRank 2 3 1 + Nat.choose 3 2 * (2 ^ 2 - daCostaRank 2 2 1)`,
and restriction matrix ranks `4` and `7`. -/
theorem witness_zmodTwo_three_ranks :
    randomMapRank 3 2 1 = 4 ∧
      randomMapRank 3 2 2 = 7 ∧
      daCostaRank 2 3 1 = 4 ∧
      daCostaRank 2 2 1 = 3 ∧
      daCostaRank 2 3 2 = 7 ∧
      Matrix.rank (restrictionMatrix 3 1 (id : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2))) = 4 ∧
      Matrix.rank (restrictionMatrix 3 2 (id : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2))) = 7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [rank_restrictionMatrix_zmod_eq_randomMapRank 3 2 (by omega)]; decide
  · rw [rank_restrictionMatrix_zmod_eq_randomMapRank 3 2 (by omega)]; decide

/-- Concrete non-vacuity witness for degeneracies on `(ℤ_2)^3` (`n = 3, m = 2`):
uniform-distribution degeneracies equal `4` (at `k = 1`) and `1` (at `k = 2`), and the open
codimension-`1` facet distribution vanishing uniquely at `0` has degeneracy `1` (at `k = 2`). -/
theorem witness_zmodTwo_three_degeneracies :
    degeneracy 3 1 (id : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)) (fun _ ↦ (1 / 8 : ℝ)) = 4 ∧
      degeneracy 3 2 (id : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)) (fun _ ↦ (1 / 8 : ℝ)) = 1 ∧
      degeneracy 3 2 (id : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2))
        (fun f ↦ if f = 0 then 0 else (1 / 7 : ℝ)) = 1 := by
  have hunif : (fun _ : Fin 3 → ZMod 2 ↦ (1 / 8 : ℝ)) ∈
      stdSimplexInterior (Fin 3 → ZMod 2) :=
    ⟨fun _ ↦ by norm_num, by simp [ZMod.card]⟩
  have hfacet : (fun f : Fin 3 → ZMod 2 ↦ if f = 0 then (0 : ℝ) else (1 / 7 : ℝ)) ∈
      stdSimplexCodimOneFacet (Fin 3 → ZMod 2) := by
    refine ⟨⟨fun f ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩, 0, by simp, fun f hf ↦ ?_⟩
    · have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 3 → ZMod 2))
        (fun f ↦ if f = 0 then (0 : ℝ) else (1 / 7 : ℝ)) (Finset.mem_univ 0)
      rw [← hsplit]
      have herase : ∑ f ∈ (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0,
          (if f = 0 then (0 : ℝ) else (1 / 7 : ℝ)) =
          ∑ _f ∈ (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0, (1 / 7 : ℝ) :=
        Finset.sum_congr rfl fun f hf ↦ ite_eq_right (Finset.ne_of_mem_erase hf)
      rw [ite_eq_left rfl, zero_add, herase, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [ZMod.card]
    · dsimp only at hf
      by_contra hne
      rw [ite_eq_right hne] at hf
      norm_num at hf
  refine ⟨?_, ?_, ?_⟩
  · rw [degeneracy_zmod_eq_of_interior 3 2 (by omega) hunif]
    have hsum : (∑ t ∈ Finset.range (3 - 1), Nat.choose 3 t * (2 - 1) ^ (3 - t)) = 4 := by decide
    rw [hsum]; norm_num
  · rw [degeneracy_zmod_eq_of_interior 3 2 (by omega) hunif]
    have hsum : (∑ t ∈ Finset.range (3 - 2), Nat.choose 3 t * (2 - 1) ^ (3 - t)) = 1 := by decide
    rw [hsum]; norm_num
  · rw [degeneracy_zmod_eq_of_codimOneFacet 3 2 (by omega) hfacet]
    have hsum : (∑ t ∈ Finset.range (3 - 2), Nat.choose 3 t * (2 - 1) ^ (3 - t)) = 1 := by decide
    rw [hsum]; norm_num

end DegeneracyAndSingularValues

end Papers.arxiv_2305_11249
