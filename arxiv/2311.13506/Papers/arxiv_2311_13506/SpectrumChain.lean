module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13506.Spectrum

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.FinCases

/-!
# Spectral Decomposition of Multi-Component FFCN Chains

Recursive eigenvalue and generalized-eigenvector structure of the out-Laplacian of a
left-associated feedforward coalescence chain `N = N₀ ∘ N₁ ∘ ⋯ ∘ N_r`, proved under standard
Lean axioms.

## Main declarations

- `chainTailDim`, `chainCongr`, `coalesceChain`, `hasFeedforwardStructure_coalesceChain`,
  `coalesceChain_nonneg`: left-associated `r`-fold coalescence carrier, feedforward layer
  structure, and nonnegativity preservation.
- `X_pow_mul_charpoly_coalesceChain`, `charpoly_isRoot_coalesceChain_iff`,
  `charpoly_isRoot_coalesceChain_complex_iff`, `rootMultiplicity_zero_coalesceChain`,
  `rootMultiplicity_coalesceChain_of_ne_zero`: characteristic polynomial product relation,
  eigenvalue union, and algebraic multiplicities over `ℝ` and `ℂ`.
- `chainVecHead`, `chainHeadAt`, `chainVecFrom`, `chainFromAt`,
  `eq_chainVecHead_or_chainVecFrom`: canonical block decomposition of vectors across the `r + 1`
  network components.
- `exists_chainVecHead_mem_maxGenEigenspace_iff`, `exists_chainVecFrom_mem_maxGenEigenspace_iff`,
  `chainVecLast_mem_maxGenEigenspace_iff`, `chainVecHead_mem_ker_iff`,
  `chainVecFrom_mem_ker_iff`, `chainVecLast_mem_ker_iff`: generalized `μ`-eigenvector and kernel
  correspondences across all chain blocks.
- `not_prop_eig_geral_without_first_coord_zero`: connected nonnegative-weight sharpness witness
  showing that the first-coordinate condition `vᵢ 0 = 0` is required in the `μ ≠ 0` tail-block
  equivalences.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.1):
- `\label{prop:eig_geral}` `[1]` (L1485–1493): `X_pow_mul_charpoly_coalesceChain`,
  `charpoly_isRoot_coalesceChain_iff`, `charpoly_isRoot_coalesceChain_complex_iff`,
  `rootMultiplicity_zero_coalesceChain`, `rootMultiplicity_coalesceChain_of_ne_zero`.
- `\label{prop:eig_geral}` `[2]` (i)–(vi) (L1496–1515): `eq_chainVecHead_or_chainVecFrom`,
  `exists_chainVecHead_mem_maxGenEigenspace_iff`, `exists_chainVecFrom_mem_maxGenEigenspace_iff`,
  `chainVecLast_mem_maxGenEigenspace_iff`, `chainVecHead_mem_ker_iff`,
  `chainVecFrom_mem_ker_iff`, `chainVecLast_mem_ker_iff`.

## Formalization Notes

- `\label{prop:eig_geral}` `[2]` (ii)–(iii) (`main.tex:1504–1506`) omit the condition
  `v_{i,1} = 0` (`vᵢ 0 = 0`) on tail-block generalized eigenvectors for `μ ≠ 0` (which IS stated
  in parts (v)–(vi) at `μ = 0` and in Proposition 3.3 (iv) as `(0, 0, w) ↔ (0, w)`). Without
  `vᵢ 0 = 0`, `(0, v₂)` can lie in `maxGenEigenspace L_{N₁ ∘ N₂} μ` while
  `v₂ ∉ maxGenEigenspace L_{N₂} μ`, as certified on connected nonnegative-weight `2`-cell FFCNs
  by `not_prop_eig_geral_without_first_coord_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Polynomial

/-! ### Proposition 3.7: Multi-component FFCN chains -/

section PropEigGeral

private lemma fin_cons_zero_succ {m : ℕ} (y : Fin (m + 1) → ℝ) :
    Fin.cons (α := fun _ ↦ ℝ) (y 0) (fun i ↦ y i.succ) = y := by
  funext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma fin_snoc_zero_zero {m : ℕ} : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin m → ℝ) 0 = 0 := by
  funext i; exact Fin.lastCases (Fin.snoc_last _ _) (fun p ↦ Fin.snoc_castSucc _ _ p) i

private lemma map_pow_comm {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] (f : M₁ →ₗ[ℝ] M₂) (T₁ : Module.End ℝ M₁)
    (T₂ : Module.End ℝ M₂) (h : ∀ x, f (T₁ x) = T₂ (f x)) (k : ℕ) (x : M₁) :
    f ((T₁ ^ k) x) = (T₂ ^ k) (f x) := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

private lemma isRoot_iff_of_X_pow_mul_eq {K : Type*} [Field K] {r : ℕ} {p q : K[X]}
    (h : X ^ r * p = q) {μ : K} (hμ : μ ≠ 0) : p.IsRoot μ ↔ q.IsRoot μ := by
  have hev := congrArg (Polynomial.eval μ) h
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.IsRoot.def] at hev ⊢
  rw [← hev, mul_eq_zero, or_iff_right (pow_ne_zero r hμ)]

private lemma rootMultiplicity_zero_of_X_pow_mul_eq {K : Type*} [Field K] {r : ℕ} {p q : K[X]}
    (hp : p ≠ 0) (h : X ^ r * p = q) : r + p.rootMultiplicity 0 = q.rootMultiplicity 0 := by
  have hm := congrArg (Polynomial.rootMultiplicity 0) h
  rwa [mul_comm, show (X : K[X]) = X - C 0 by rw [map_zero, sub_zero],
    Polynomial.rootMultiplicity_mul_X_sub_C_pow hp, add_comm] at hm

private lemma rootMultiplicity_ne_zero_of_X_pow_mul_eq {K : Type*} [Field K] {r : ℕ} {p q : K[X]}
    (hp : p ≠ 0) (h : X ^ r * p = q) {μ : K} (hμ : μ ≠ 0) :
    p.rootMultiplicity μ = q.rootMultiplicity μ := by
  have hm := congrArg (Polynomial.rootMultiplicity μ) h
  have hxr : (X ^ r : K[X]).rootMultiplicity μ = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [hμ])
  rwa [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hp),
    hxr, zero_add] at hm

private lemma rootMultiplicity_finset_prod {K ι : Type*} [Field K] (s : Finset ι)
    (f : ι → K[X]) (hf : ∀ i ∈ s, f i ≠ 0) (μ : K) :
    (∏ i ∈ s, f i).rootMultiplicity μ = ∑ i ∈ s, (f i).rootMultiplicity μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht : ∀ i ∈ t, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.mpr ht)),
      ih ht, Finset.sum_insert hat]

/-- Total non-initial cell count `∑ i, m i` in a chain of `r + 1` networks of sizes `m i + 1`. -/
def chainTailDim : {r : ℕ} → (Fin (r + 1) → ℕ) → ℕ
  | 0, m => m 0
  | _ + 1, m => chainTailDim (m ∘ Fin.castSucc) + m (Fin.last _)

@[simp] theorem chainTailDim_zero (m : Fin 1 → ℕ) : chainTailDim m = m 0 := rfl

@[simp] theorem chainTailDim_succ {r : ℕ} (m : Fin (r + 2) → ℕ) :
    chainTailDim m = chainTailDim (m ∘ Fin.castSucc) + m (Fin.last (r + 1)) := rfl

theorem chainTailDim_eq_sum {r : ℕ} (m : Fin (r + 1) → ℕ) :
    chainTailDim m = ∑ i : Fin (r + 1), m i := by
  induction r with | zero => simp | succ r ih => simp [chainTailDim_succ, ih, Fin.sum_univ_castSucc]

/-- Index reassociation equivalence for appending the `(r + 2)`-nd component to a chain. -/
def chainCongr {r : ℕ} (m : Fin (r + 2) → ℕ) :
    Fin (chainTailDim (m ∘ Fin.castSucc) + 1 + m (Fin.last (r + 1))) ≃
      Fin (chainTailDim m + 1) where
  toFun := Fin.cast (Nat.succ_add (chainTailDim (m ∘ Fin.castSucc)) (m (Fin.last (r + 1))))
  invFun := Fin.cast (Nat.succ_add (chainTailDim (m ∘ Fin.castSucc)) (m (Fin.last (r + 1)))).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem chainCongr_apply {r : ℕ} (m : Fin (r + 2) → ℕ)
    (i : Fin (chainTailDim (m ∘ Fin.castSucc) + 1 + m (Fin.last (r + 1)))) :
    chainCongr m i =
      Fin.cast (Nat.succ_add (chainTailDim (m ∘ Fin.castSucc)) (m (Fin.last (r + 1)))) i := rfl

theorem chainCongr_symm_apply {r : ℕ} (m : Fin (r + 2) → ℕ)
    (i : Fin (chainTailDim m + 1)) :
    (chainCongr m).symm i =
      Fin.cast (Nat.succ_add (chainTailDim (m ∘ Fin.castSucc)) (m (Fin.last (r + 1)))).symm i :=
  rfl

/-- Left-associated coalescence `N₀ ∘ N₁ ∘ ⋯ ∘ N_r` of `r + 1` networks of sizes `m i + 1`. -/
def coalesceChain : {r : ℕ} → (m : Fin (r + 1) → ℕ) →
    (∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ) →
    Matrix (Fin (chainTailDim m + 1)) (Fin (chainTailDim m + 1)) ℝ
  | 0, _, W => W 0
  | _ + 1, m, W => (coalesceMatrix
      (coalesceChain (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc))
      (W (Fin.last _))).reindex (chainCongr m) (chainCongr m)

@[simp] theorem coalesceChain_zero (m : Fin 1 → ℕ)
    (W : ∀ i : Fin 1, Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ) : coalesceChain m W = W 0 := rfl

@[simp] theorem coalesceChain_succ {r : ℕ} (m : Fin (r + 2) → ℕ)
    (W : ∀ i : Fin (r + 2), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ) :
    coalesceChain m W = (coalesceMatrix
      (coalesceChain (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc))
      (W (Fin.last (r + 1)))).reindex (chainCongr m) (chainCongr m) := rfl

private lemma isFFCN_castSucc {r : ℕ} {m : Fin (r + 2) → ℕ}
    {W : ∀ i : Fin (r + 2), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ}
    (hff : ∀ i : Fin (r + 2), i ≠ 0 → IsFFCN (W i)) :
    ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i.castSucc) :=
  fun i hi ↦ hff i.castSucc fun h0 ↦ hi (Fin.ext (by simpa using congrArg Fin.val h0))

private lemma isFFCN_last {r : ℕ} {m : Fin (r + 2) → ℕ}
    {W : ∀ i : Fin (r + 2), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ}
    (hff : ∀ i : Fin (r + 2), i ≠ 0 → IsFFCN (W i)) : IsFFCN (W (Fin.last (r + 1))) :=
  hff (Fin.last (r + 1)) (by simp [Fin.ext_iff])

private lemma exists_layer_coalesceMatrix {m₁ m₂ d : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {layer₁ : Fin (m₁ + 1) → Fin (d + 1)} (hsurj₁ : Function.Surjective layer₁)
    (hlast₁ : layer₁ (Fin.last m₁) = Fin.last d)
    (hedge₁ : ∀ i j, W₁ i j ≠ 0 →
      (layer₁ i : ℕ) = (layer₁ j : ℕ) ∨ (layer₁ i : ℕ) = (layer₁ j : ℕ) + 1) :
    ∃ (d' : ℕ) (layer : Fin (m₁ + 1 + m₂) → Fin (d' + 1)),
      Function.Surjective layer ∧
        layer (Fin.cast (Nat.succ_add m₁ m₂).symm (Fin.last (m₁ + m₂))) = Fin.last d' ∧
        ∀ a b, coalesceMatrix W₁ W₂ a b ≠ 0 →
          (layer a : ℕ) = (layer b : ℕ) ∨ (layer a : ℕ) = (layer b : ℕ) + 1 := by
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · let layer : Fin (m₁ + 1 + 0) → Fin (d + 1) := Sum.elim layer₁ Fin.elim0 ∘ finSumFinEquiv.symm
    have hl_inl (k : Fin (m₁ + 1)) : layer (finSumFinEquiv (.inl k)) = layer₁ k := by
      dsimp only [layer, Function.comp_apply]; rw [finSumFinEquiv.symm_apply_apply]; rfl
    refine ⟨d, layer, fun y ↦ ?_, ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hsurj₁ y; exact ⟨finSumFinEquiv (.inl x), hl_inl x⟩
    · rw [show Fin.cast (Nat.succ_add m₁ 0).symm (Fin.last (m₁ + 0)) =
        finSumFinEquiv (.inl (Fin.last m₁)) from Fin.ext (by simp), hl_inl, hlast₁]
    · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a
      · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b
        · rw [hl_inl, hl_inl]
          rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
            coalesceMatrix_castAdd_castAdd] at hab
          split_ifs at hab with hc
          · exact .inl (by rw [hc.1, hc.2])
          · rw [add_zero] at hab; exact hedge₁ i j hab
        · exact Fin.elim0 j
      · exact Fin.elim0 i
  · let layer : Fin (m₁ + 1 + m₂) → Fin (d + 1 + 1) :=
      Sum.elim (Fin.castSucc ∘ layer₁) (fun _ ↦ Fin.last (d + 1)) ∘ finSumFinEquiv.symm
    have hl_inl (k : Fin (m₁ + 1)) : layer (finSumFinEquiv (.inl k)) = (layer₁ k).castSucc := by
      dsimp only [layer, Function.comp_apply]; rw [finSumFinEquiv.symm_apply_apply]; rfl
    have hl_inr (k : Fin m₂) : layer (finSumFinEquiv (.inr k)) = Fin.last (d + 1) := by
      dsimp only [layer, Function.comp_apply]; rw [finSumFinEquiv.symm_apply_apply]; rfl
    refine ⟨d + 1, layer, fun y ↦ ?_, ?_, fun a b hab ↦ ?_⟩
    · refine Fin.lastCases ⟨finSumFinEquiv (.inr ⟨0, hm₂⟩), hl_inr _⟩ (fun y' ↦ ?_) y
      obtain ⟨x, rfl⟩ := hsurj₁ y'; exact ⟨finSumFinEquiv (.inl x), hl_inl x⟩
    · rw [show Fin.cast (Nat.succ_add m₁ m₂).symm (Fin.last (m₁ + m₂)) =
        finSumFinEquiv (.inr ⟨m₂ - 1, Nat.sub_lt hm₂ one_pos⟩) from Fin.ext (by simp; omega)]
      exact hl_inr _
    · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b
      · rw [hl_inl, hl_inl, Fin.val_castSucc, Fin.val_castSucc]
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
          coalesceMatrix_castAdd_castAdd] at hab
        split_ifs at hab with hc
        · exact .inl (by rw [hc.1, hc.2])
        · rw [add_zero] at hab; exact hedge₁ i j hab
      · exfalso; apply hab
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, coalesceMatrix_castAdd_natAdd]
        split_ifs <;> [exact hff j; rfl]
      · rw [hl_inr, hl_inl, Fin.val_last, Fin.val_castSucc]
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          coalesceMatrix_natAdd_castAdd] at hab
        split_ifs at hab with hj
        · exact .inr (by rw [hj, hlast₁, Fin.val_last])
        · exact (hab rfl).elim
      · rw [hl_inr, hl_inr]; exact .inl rfl

private lemma exists_layer_coalesceChain {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) :
    ∃ (d : ℕ) (layer : Fin (chainTailDim m + 1) → Fin (d + 1)),
      Function.Surjective layer ∧ layer (Fin.last (chainTailDim m)) = Fin.last d ∧
        ∀ i j, coalesceChain m W i j ≠ 0 →
          (layer i : ℕ) = (layer j : ℕ) ∨ (layer i : ℕ) = (layer j : ℕ) + 1 := by
  induction r with
  | zero =>
    exact ⟨0, fun _ ↦ 0, fun y ↦ ⟨0, Fin.ext (by have := y.2; simp)⟩, rfl,
      fun _ _ _ ↦ .inl rfl⟩
  | succ r ih =>
    obtain ⟨d, layer₁, hsurj₁, hlast₁, hedge₁⟩ :=
      ih (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc) (isFFCN_castSucc hff)
    obtain ⟨d', layer, hsurj, hlast, hedge⟩ :=
      exists_layer_coalesceMatrix _ (isFFCN_last hff) hsurj₁ hlast₁ hedge₁
    refine ⟨d', layer ∘ (chainCongr m).symm, hsurj.comp (chainCongr m).symm.surjective, hlast,
      fun i j hij ↦ hedge ((chainCongr m).symm i) ((chainCongr m).symm j) ?_⟩
    rw [coalesceChain_succ] at hij
    exact hij

/-- Every multi-component FFCN chain `N₀ ∘ N₁ ∘ ⋯ ∘ N_r` has a feedforward layer structure. -/
theorem hasFeedforwardStructure_coalesceChain {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) :
    HasFeedforwardStructure (coalesceChain m W) := by
  obtain ⟨d, layer, hsurj, -, hedge⟩ := exists_layer_coalesceChain m W hff
  exact ⟨d + 1, layer, hsurj, hedge⟩

private lemma outLaplacian_reindex {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (A : Matrix (Fin n₁) (Fin n₁) ℝ) :
    (A.reindex e e).outLaplacian = A.outLaplacian.reindex e e := by
  ext i j; simp [Matrix.outLaplacian_apply, Matrix.outWeight_def, e.symm.sum_comp]

private lemma outLaplacian_coalesceChain_succ {r : ℕ} (m : Fin (r + 2) → ℕ)
    (W : ∀ i : Fin (r + 2), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ) :
    (coalesceChain m W).outLaplacian =
      (coalesceMatrix (coalesceChain (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc))
        (W (Fin.last (r + 1)))).outLaplacian.reindex (chainCongr m) (chainCongr m) := by
  rw [coalesceChain_succ, outLaplacian_reindex]

private lemma mem_maxGenEigenspace_reindex {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (A : Matrix (Fin n₁) (Fin n₁) ℝ) (μ : ℝ) (x : Fin n₁ → ℝ) :
    x ∘ e.symm ∈ Module.End.maxGenEigenspace (A.reindex e e).toLin' μ ↔
      x ∈ Module.End.maxGenEigenspace A.toLin' μ := by
  let Φ : (Fin n₁ → ℝ) ≃ₗ[ℝ] (Fin n₂ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hcomm (y : Fin n₁ → ℝ) : Φ.toLinearMap ((A.toLin' - μ • 1) y) =
      ((A.reindex e e).toLin' - μ • 1) (Φ.toLinearMap y) := by
    funext i; simp [Φ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  simp only [Module.End.mem_maxGenEigenspace]; refine exists_congr fun k ↦ ?_
  change (((A.reindex e e).toLin' - μ • 1) ^ k) (Φ.toLinearMap x) = 0 ↔
    ((A.toLin' - μ • 1) ^ k) x = 0
  rw [← map_pow_comm Φ.toLinearMap _ _ hcomm k x]
  exact ⟨fun h ↦ Φ.injective (h.trans (map_zero Φ).symm), fun h ↦ by rw [h, map_zero]⟩

private lemma mem_ker_reindex {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) (A : Matrix (Fin n₁) (Fin n₁) ℝ)
    (x : Fin n₁ → ℝ) :
    x ∘ e.symm ∈ LinearMap.ker (A.reindex e e).toLin' ↔ x ∈ LinearMap.ker A.toLin' := by
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply]; refine ⟨fun h ↦ funext fun i ↦ ?_,
    fun h ↦ funext fun j ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct, ← e.symm.sum_comp] using congrFun h (e i)
  · simpa [Matrix.mulVec, dotProduct, ← e.symm.sum_comp] using congrFun h (e.symm j)

/-- Nonnegativity of edge weights is preserved by `coalesceChain`. -/
theorem coalesceChain_nonneg {r : ℕ} {m : Fin (r + 1) → ℕ}
    {W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ}
    (hW : ∀ i i₁ j₁, 0 ≤ W i i₁ j₁) : ∀ i j, 0 ≤ coalesceChain m W i j := by
  induction r with
  | zero => exact hW 0
  | succ r ih => exact fun _ _ ↦ coalesceMatrix_nonneg (ih (fun k ↦ hW k.castSucc)) (hW _) _ _

/-- Polynomial product identity `X ^ r * χ(L_N) = ∏ i, χ(L_{Nᵢ})` for an FFCN chain. -/
theorem X_pow_mul_charpoly_coalesceChain {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) :
    X ^ r * (coalesceChain m W).outLaplacian.charpoly =
      ∏ i : Fin (r + 1), (W i).outLaplacian.charpoly := by
  induction r with
  | zero => rw [pow_zero, one_mul, coalesceChain_zero, Fin.prod_univ_one]; rfl
  | succ r ih =>
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rw [outLaplacian_coalesceChain_succ, Matrix.charpoly_reindex, pow_succ, mul_assoc,
      X_mul_charpoly_coalesceMatrix_outLaplacian _ (isFFCN_last hff), ← mul_assoc,
      ih (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc) (isFFCN_castSucc hff)]

private lemma X_pow_mul_charpoly_coalesceChain_complex {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) :
    X ^ r * ((coalesceChain m W).outLaplacian.map (algebraMap ℝ ℂ)).charpoly =
      ∏ i : Fin (r + 1), ((W i).outLaplacian.map (algebraMap ℝ ℂ)).charpoly := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (X_pow_mul_charpoly_coalesceChain m W hff)
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
    ← Matrix.charpoly_map] using h

private lemma isRoot_of_X_pow_mul_eq_prod {K ι : Type*} [Field K] {r : ℕ} {q : K[X]}
    {s : Finset ι} {f : ι → K[X]} {i₀ : ι} (hi₀ : i₀ ∈ s) (hq0 : q.IsRoot 0)
    (hf0 : (f i₀).IsRoot 0) (h : X ^ r * q = ∏ i ∈ s, f i) (μ : K) :
    q.IsRoot μ ↔ ∃ i ∈ s, (f i).IsRoot μ := by
  by_cases hμ : μ = 0
  · subst hμ; exact ⟨fun _ ↦ ⟨i₀, hi₀, hf0⟩, fun _ ↦ hq0⟩
  · rw [isRoot_iff_of_X_pow_mul_eq h hμ, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]; simp [Polynomial.IsRoot.def]

/-- **Proposition 3.7 [1]**: over `ℝ`, roots of `χ(L_N)` are the
union of roots of `χ(L_{Nᵢ})`. -/
theorem charpoly_isRoot_coalesceChain_iff {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) (μ : ℝ) :
    (coalesceChain m W).outLaplacian.charpoly.IsRoot μ ↔
      ∃ i : Fin (r + 1), (W i).outLaplacian.charpoly.IsRoot μ := by
  simpa using isRoot_of_X_pow_mul_eq_prod (Finset.mem_univ (0 : Fin (r + 1)))
    (isRoot_zero_charpoly_outLaplacian _) (isRoot_zero_charpoly_outLaplacian _)
    (X_pow_mul_charpoly_coalesceChain m W hff) μ

/-- **Proposition 3.7 [1]** over `ℂ`: complex eigenvalues of `L_N` are the union of those of
`L_{Nᵢ}`. -/
theorem charpoly_isRoot_coalesceChain_complex_iff {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) (μ : ℂ) :
    ((coalesceChain m W).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      ∃ i : Fin (r + 1), ((W i).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  simpa using isRoot_of_X_pow_mul_eq_prod (Finset.mem_univ (0 : Fin (r + 1)))
    (isRoot_zero_charpoly_outLaplacian_complex _) (isRoot_zero_charpoly_outLaplacian_complex _)
    (X_pow_mul_charpoly_coalesceChain_complex m W hff) μ

/-- **Proposition 3.7 [1] (i)**:
`m_a(0) = (∑ i, m_a^i(0)) - r`. -/
theorem rootMultiplicity_zero_coalesceChain {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) :
    (coalesceChain m W).outLaplacian.charpoly.rootMultiplicity 0 =
      (∑ i : Fin (r + 1), (W i).outLaplacian.charpoly.rootMultiplicity 0) - r := by
  have hm := rootMultiplicity_zero_of_X_pow_mul_eq
    (coalesceChain m W).outLaplacian.charpoly_monic.ne_zero
    (X_pow_mul_charpoly_coalesceChain m W hff)
  rw [rootMultiplicity_finset_prod Finset.univ _
    (fun i _ ↦ (W i).outLaplacian.charpoly_monic.ne_zero)] at hm; omega

/-- **Proposition 3.7 [1] (i)** over `ℂ`: `m_a(0) = (∑ i, m_a^i(0)) - r`. -/
theorem rootMultiplicity_zero_coalesceChain_complex {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) :
    ((coalesceChain m W).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity 0 =
      (∑ i : Fin (r + 1),
        ((W i).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity 0) - r := by
  have hm := rootMultiplicity_zero_of_X_pow_mul_eq
    ((coalesceChain m W).outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
    (X_pow_mul_charpoly_coalesceChain_complex m W hff)
  rw [rootMultiplicity_finset_prod Finset.univ _
    (fun i _ ↦ ((W i).outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero)] at hm; omega

/-- **Proposition 3.7 [1] (ii)**: over `ℝ`, for `μ ≠ 0`,
`m_a(μ) = ∑ i, m_a^i(μ)`. -/
theorem rootMultiplicity_coalesceChain_of_ne_zero {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) {μ : ℝ} (hμ : μ ≠ 0) :
    (coalesceChain m W).outLaplacian.charpoly.rootMultiplicity μ =
      ∑ i : Fin (r + 1), (W i).outLaplacian.charpoly.rootMultiplicity μ := by
  have hm := rootMultiplicity_ne_zero_of_X_pow_mul_eq
    (coalesceChain m W).outLaplacian.charpoly_monic.ne_zero
    (X_pow_mul_charpoly_coalesceChain m W hff) hμ
  rwa [rootMultiplicity_finset_prod Finset.univ _
    (fun i _ ↦ (W i).outLaplacian.charpoly_monic.ne_zero)] at hm

/-- **Proposition 3.7 [1] (ii)** over `ℂ`: for `μ ≠ 0`, `m_a(μ) = ∑ i, m_a^i(μ)`. -/
theorem rootMultiplicity_coalesceChain_complex_of_ne_zero {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) {μ : ℂ} (hμ : μ ≠ 0) :
    ((coalesceChain m W).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity μ =
      ∑ i : Fin (r + 1), ((W i).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity μ := by
  have hm := rootMultiplicity_ne_zero_of_X_pow_mul_eq
    ((coalesceChain m W).outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
    (X_pow_mul_charpoly_coalesceChain_complex m W hff) hμ
  rwa [rootMultiplicity_finset_prod Finset.univ _
    (fun i _ ↦ ((W i).outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero)] at hm

/-- Block concatenation `(v₁, w₂, ..., w_{r+1})` in `ℝ^{chainTailDim m + 1}`. -/
def chainVecHead : {r : ℕ} → {m : Fin (r + 1) → ℕ} →
    (Fin (m 0 + 1) → ℝ) → (∀ j : Fin r, Fin (m j.succ) → ℝ) → (Fin (chainTailDim m + 1) → ℝ)
  | 0, _, v₁, _ => v₁
  | _ + 1, m, v₁, w =>
    let x' := chainVecHead (m := m ∘ Fin.castSucc)
      (v₁ ∘ Fin.cast (congrArg (· + 1) (congrArg m Fin.castSucc_zero))) (fun j ↦ w j.castSucc)
    joinVec (Fin.init x') (x' (Fin.last _)) (w (Fin.last _)) ∘ (chainCongr m).symm

@[simp] theorem chainVecHead_zero {m : Fin 1 → ℕ}
    (v₁ : Fin (m 0 + 1) → ℝ) (w : ∀ j : Fin 0, Fin (m j.succ) → ℝ) :
    chainVecHead v₁ w = v₁ := rfl

@[simp] theorem chainVecHead_succ {r : ℕ} {m : Fin (r + 2) → ℕ}
    (v₁ : Fin (m 0 + 1) → ℝ) (w : ∀ j : Fin (r + 1), Fin (m j.succ) → ℝ) :
    chainVecHead v₁ w =
      let x' := chainVecHead (m := m ∘ Fin.castSucc)
        (v₁ ∘ Fin.cast (congrArg (· + 1) (congrArg m Fin.castSucc_zero))) (fun j ↦ w j.castSucc)
      joinVec (Fin.init x') (x' (Fin.last _)) (w (Fin.last r)) ∘ (chainCongr m).symm := rfl

/-- Coalescence-cell scalar `c_j` passed into component `j.succ` by `chainVecHead v₁ w`. -/
def chainHeadAt : {r : ℕ} → {m : Fin (r + 1) → ℕ} →
    (Fin (m 0 + 1) → ℝ) → (∀ j : Fin r, Fin (m j.succ) → ℝ) → Fin (r + 1) → ℝ
  | 0, _, v₁, _, _ => v₁ (Fin.last _)
  | r + 1, m, v₁, w, i =>
    let f := chainHeadAt (m := m ∘ Fin.castSucc)
      (v₁ ∘ Fin.cast (congrArg (· + 1) (congrArg m Fin.castSucc_zero))) (fun j ↦ w j.castSucc)
    Fin.lastCases (if h : 0 < m (Fin.last (r + 1)) then
      w (Fin.last r) ⟨m (Fin.last (r + 1)) - 1, Nat.sub_lt h one_pos⟩ else f (Fin.last r)) f i

@[simp] theorem chainHeadAt_succ_castSucc {r : ℕ} {m : Fin (r + 2) → ℕ}
    (v₁ : Fin (m 0 + 1) → ℝ) (w : ∀ j : Fin (r + 1), Fin (m j.succ) → ℝ) (i : Fin (r + 1)) :
    chainHeadAt v₁ w i.castSucc = chainHeadAt (m := m ∘ Fin.castSucc)
      (v₁ ∘ Fin.cast (congrArg (· + 1) (congrArg m Fin.castSucc_zero)))
      (fun j ↦ w j.castSucc) i := by
  dsimp only [chainHeadAt]; exact Fin.lastCases_castSucc i

@[simp] theorem chainHeadAt_zero {r : ℕ} {m : Fin (r + 1) → ℕ}
    (v₁ : Fin (m 0 + 1) → ℝ) (w : ∀ j : Fin r, Fin (m j.succ) → ℝ) :
    chainHeadAt v₁ w 0 = v₁ (Fin.last (m 0)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    conv_lhs => rw [show (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc from rfl]
    rw [chainHeadAt_succ_castSucc, ih]
    exact congrArg v₁ (Fin.ext (by simp))

private lemma chainVecHead_last {r : ℕ} {m : Fin (r + 1) → ℕ}
    (v₁ : Fin (m 0 + 1) → ℝ) (w : ∀ j : Fin r, Fin (m j.succ) → ℝ) :
    chainVecHead v₁ w (Fin.last (chainTailDim m)) = chainHeadAt v₁ w (Fin.last r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [chainVecHead_succ]; change (joinVec _ _ _ ∘ (chainCongr m).symm) _ =
      Fin.lastCases _ _ (Fin.last (r + 1))
    rw [Fin.lastCases_last]; dsimp only [Function.comp_apply]; split_ifs with hml
    · rw [show (chainCongr m).symm (Fin.last (chainTailDim m)) = Fin.natAdd
          (chainTailDim (m ∘ Fin.castSucc) + 1) ⟨m (Fin.last (r + 1)) - 1, Nat.sub_lt hml one_pos⟩
        from Fin.ext (by rw [chainCongr_symm_apply]; simp; omega), joinVec_natAdd]
    · rw [show (chainCongr m).symm (Fin.last (chainTailDim m)) = Fin.castAdd (m (Fin.last (r + 1)))
          (Fin.last (chainTailDim (m ∘ Fin.castSucc))) from
          Fin.ext (by rw [chainCongr_symm_apply]; simp; omega),
        joinVec_castAdd, Fin.snoc_last]; exact ih _ _

private lemma fun_eq_zero_of_comp_equiv {α β : Type*} (e : α ≃ β) {f : α → ℝ}
    (h : f ∘ e.symm = 0) : f = 0 :=
  funext fun k ↦ by have hk := congrFun h (e k); dsimp at hk; rwa [Equiv.symm_apply_apply] at hk

private lemma fin_cast_ne_zero {n₁ n₂ : ℕ} {h : n₁ = n₂} {v : Fin n₂ → ℝ} (hv : v ≠ 0) :
    v ∘ Fin.cast h ≠ 0 := fun h0 ↦ hv (by funext i; simpa using congrFun h0 (Fin.cast h.symm i))

private lemma snoc_init_eq_zero_of_joinVec_comp {r : ℕ} {m : Fin (r + 2) → ℕ}
    {x' : Fin (chainTailDim (m ∘ Fin.castSucc) + 1) → ℝ}
    {w_last : Fin (m (Fin.last (r + 1))) → ℝ}
    (h0 : joinVec (Fin.init x') (x' (Fin.last _)) w_last ∘ (chainCongr m).symm = 0) :
    x' = 0 := by
  obtain ⟨hi, hl, -⟩ := joinVec_eq_zero_iff.mp (fun_eq_zero_of_comp_equiv (chainCongr m) h0)
  rw [← Fin.snoc_init_self x', hi, hl, fin_snoc_zero_zero]

private lemma chainVecHead_ne_zero {r : ℕ} {m : Fin (r + 1) → ℕ}
    {v₁ : Fin (m 0 + 1) → ℝ} (hv : v₁ ≠ 0) (w : ∀ j : Fin r, Fin (m j.succ) → ℝ) :
    chainVecHead v₁ w ≠ 0 := by
  induction r with
  | zero => exact hv
  | succ r ih =>
    intro h0; rw [chainVecHead_succ] at h0
    exact ih (fin_cast_ne_zero (h := congrArg (· + 1) (congrArg m Fin.castSucc_zero)) hv)
      (fun j ↦ w j.castSucc) (snoc_init_eq_zero_of_joinVec_comp h0)

/-- Tail-block vector `(0, v_{s+1}, w_{s+2}, ..., w_{r+1})` starting at `s.succ`. -/
def chainVecFrom : {r : ℕ} → {m : Fin (r + 1) → ℕ} → (s : Fin r) →
    (Fin (m s.succ + 1) → ℝ) → (∀ j : Fin r, s < j → Fin (m j.succ) → ℝ) →
    (Fin (chainTailDim m + 1) → ℝ)
  | 0, _, s, _, _ => Fin.elim0 s
  | r + 1, m, s, vᵢ, w =>
    Fin.lastCases
      (motive := fun s : Fin (r + 1) ↦ (Fin (m s.succ + 1) → ℝ) →
        (∀ j : Fin (r + 1), s < j → Fin (m j.succ) → ℝ) → Fin (chainTailDim m + 1) → ℝ)
      (fun v_last _ ↦ joinVec (0 : Fin (chainTailDim (m ∘ Fin.castSucc)) → ℝ)
        (v_last 0) (fun p ↦ v_last p.succ) ∘ (chainCongr m).symm)
      (fun s' v_i w' ↦
        let x' := chainVecFrom (m := m ∘ Fin.castSucc) s' v_i (fun j hj ↦ w' j.castSucc hj)
        joinVec (Fin.init x') (x' (Fin.last _)) (w' (Fin.last r) s'.isLt) ∘ (chainCongr m).symm)
      s vᵢ w

@[simp] theorem chainVecFrom_last {r : ℕ} {m : Fin (r + 2) → ℕ}
    (v_last : Fin (m (Fin.last (r + 1)) + 1) → ℝ)
    (w : ∀ j : Fin (r + 1), Fin.last r < j → Fin (m j.succ) → ℝ) :
    chainVecFrom (Fin.last r) v_last w =
      joinVec (0 : Fin (chainTailDim (m ∘ Fin.castSucc)) → ℝ)
        (v_last 0) (fun p ↦ v_last p.succ) ∘ (chainCongr m).symm := by simp [chainVecFrom]

@[simp] theorem chainVecFrom_castSucc {r : ℕ} {m : Fin (r + 2) → ℕ} (s' : Fin r)
    (v_i : Fin (m s'.castSucc.succ + 1) → ℝ)
    (w : ∀ j : Fin (r + 1), s'.castSucc < j → Fin (m j.succ) → ℝ) :
    chainVecFrom s'.castSucc v_i w =
      let x' := chainVecFrom (m := m ∘ Fin.castSucc) s' v_i (fun j hj ↦ w j.castSucc hj)
      joinVec (Fin.init x') (x' (Fin.last _)) (w (Fin.last r) s'.isLt) ∘
        (chainCongr m).symm := by simp [chainVecFrom]

/-- Last coordinate of `chainVecFrom s vᵢ w`. -/
def chainVecFromLastCoord {r : ℕ} {m : Fin (r + 1) → ℕ} (s : Fin r)
    (vᵢ : Fin (m s.succ + 1) → ℝ) (w : ∀ j : Fin r, s < j → Fin (m j.succ) → ℝ) : ℝ :=
  chainVecFrom s vᵢ w (Fin.last (chainTailDim m))

lemma chainVecFromLastCoord_def {r : ℕ} {m : Fin (r + 1) → ℕ} (s : Fin r)
    (vᵢ : Fin (m s.succ + 1) → ℝ) (w : ∀ j : Fin r, s < j → Fin (m j.succ) → ℝ) :
    chainVecFromLastCoord s vᵢ w = chainVecFrom s vᵢ w (Fin.last (chainTailDim m)) := rfl

/-- Coalescence-cell scalar passed into component `j.succ` (`s < j`) by `chainVecFrom s vᵢ w`. -/
def chainFromAt : {r : ℕ} → {m : Fin (r + 1) → ℕ} → (s : Fin r) →
    (Fin (m s.succ + 1) → ℝ) → (∀ j : Fin r, s < j → Fin (m j.succ) → ℝ) →
    (j : Fin r) → s < j → ℝ
  | 0, _, s, _, _, _, _ => Fin.elim0 s
  | r + 1, m, s, vᵢ, w, j, hj =>
    Fin.lastCases
      (motive := fun s : Fin (r + 1) ↦ (Fin (m s.succ + 1) → ℝ) →
        (∀ k : Fin (r + 1), s < k → Fin (m k.succ) → ℝ) → ∀ j : Fin (r + 1), s < j → ℝ)
      (fun _ _ j hj ↦ (lt_irrefl _ (hj.trans_le (Fin.le_last j))).elim)
      (fun s' v_i w' j hj ↦ Fin.lastCases (motive := fun j : Fin (r + 1) ↦ s'.castSucc < j → ℝ)
        (fun _ ↦ chainVecFromLastCoord (m := m ∘ Fin.castSucc) s' v_i
          (fun k hk ↦ w' k.castSucc hk))
        (fun j' hj' ↦ chainFromAt (m := m ∘ Fin.castSucc) s' v_i
          (fun k hk ↦ w' k.castSucc hk) j' hj') j hj) s vᵢ w j hj

@[simp] theorem chainFromAt_castSucc_last {r : ℕ} {m : Fin (r + 2) → ℕ} (s' : Fin r)
    (v_i : Fin (m s'.castSucc.succ + 1) → ℝ)
    (w : ∀ k : Fin (r + 1), s'.castSucc < k → Fin (m k.succ) → ℝ)
    (hj : s'.castSucc < Fin.last r) :
    chainFromAt s'.castSucc v_i w (Fin.last r) hj =
      chainVecFromLastCoord (m := m ∘ Fin.castSucc) s' v_i (fun k hk ↦ w k.castSucc hk) := by
  simp [chainFromAt]

@[simp] theorem chainFromAt_castSucc_castSucc {r : ℕ} {m : Fin (r + 2) → ℕ} (s' j' : Fin r)
    (v_i : Fin (m s'.castSucc.succ + 1) → ℝ)
    (w : ∀ k : Fin (r + 1), s'.castSucc < k → Fin (m k.succ) → ℝ)
    (hj : s'.castSucc < j'.castSucc) :
    chainFromAt s'.castSucc v_i w j'.castSucc hj =
      chainFromAt (m := m ∘ Fin.castSucc) s' v_i (fun k hk ↦ w k.castSucc hk) j' hj := by
  simp [chainFromAt]

private lemma chainVecFrom_ne_zero {r : ℕ} {m : Fin (r + 1) → ℕ} (s : Fin r)
    {vᵢ : Fin (m s.succ + 1) → ℝ} (hv : vᵢ ≠ 0) (w : ∀ j : Fin r, s < j → Fin (m j.succ) → ℝ) :
    chainVecFrom s vᵢ w ≠ 0 := by
  induction r with
  | zero => exact Fin.elim0 s
  | succ r ih =>
    induction s using Fin.lastCases with
    | last => intro h0; rw [chainVecFrom_last] at h0
              obtain ⟨-, h00, ht⟩ := joinVec_eq_zero_iff.mp
                (fun_eq_zero_of_comp_equiv (chainCongr m) h0)
              exact hv (funext fun i ↦ Fin.cases h00 (congrFun ht) i)
    | cast s' => intro h0; rw [chainVecFrom_castSucc] at h0
                 exact ih s' hv _ (snoc_init_eq_zero_of_joinVec_comp h0)

/-- **Proposition 3.7 [2] (canonical block decomposition)**: every vector `x` in
`ℝ^{chainTailDim m + 1}` is either `0`, `chainVecHead v₁ w` with `v₁ ≠ 0`, or
`chainVecFrom s vᵢ w` with `vᵢ 0 = 0` and `vᵢ ≠ 0`. -/
theorem eq_chainVecHead_or_chainVecFrom {r : ℕ} {m : Fin (r + 1) → ℕ}
    (x : Fin (chainTailDim m + 1) → ℝ) :
    x = 0 ∨ (∃ (v₁ : Fin (m 0 + 1) → ℝ) (w : ∀ j : Fin r, Fin (m j.succ) → ℝ),
        v₁ ≠ 0 ∧ x = chainVecHead v₁ w) ∨
      (∃ (s : Fin r) (vᵢ : Fin (m s.succ + 1) → ℝ)
          (w : ∀ j : Fin r, s < j → Fin (m j.succ) → ℝ),
        vᵢ 0 = 0 ∧ vᵢ ≠ 0 ∧ x = chainVecFrom s vᵢ w) := by
  induction r with
  | zero => by_cases hx : x = 0 <;>
      [exact .inl hx; exact .inr (.inl ⟨x, fun j ↦ Fin.elim0 j, hx, rfl⟩)]
  | succ r ih =>
    let x_re := x ∘ chainCongr m
    let x' := Fin.snoc (α := fun _ ↦ ℝ) (Fin.init (x_re ∘ Fin.castAdd _))
      (x_re (Fin.castAdd _ (Fin.last _)))
    let w_last : Fin (m (Fin.last (r + 1))) → ℝ := x_re ∘ Fin.natAdd _
    have hx_eq : x = joinVec (Fin.init x') (x' (Fin.last _)) w_last ∘ (chainCongr m).symm := by
      funext k; have hxe := congrFun (eq_joinVec x_re) ((chainCongr m).symm k)
      have hinit : Fin.init x' = Fin.init (x_re ∘ Fin.castAdd _) := by
        funext p; simp [x', Fin.init_def]
      have hlast : x' (Fin.last _) = x_re (Fin.castAdd _ (Fin.last _)) := Fin.snoc_last _ _
      dsimp only [Function.comp_apply, w_last]; rw [hinit, hlast, ← hxe]
      exact (congrArg x (Equiv.apply_symm_apply (chainCongr m) k)).symm
    rcases ih (m := m ∘ Fin.castSucc) x' with
      hx0 | ⟨v₁, w', hv₁, hx'⟩ | ⟨s', vᵢ, w', hv0, hvᵢ, hx'⟩
    · by_cases hw0 : w_last = 0
      · left; rw [hx_eq, hx0, hw0, show Fin.init (0 : Fin _ → ℝ) = 0 from rfl, Pi.zero_apply,
          joinVec_zero]; rfl
      · refine .inr (.inr ⟨Fin.last r, Fin.cons (α := fun _ ↦ ℝ) 0 w_last,
          fun j hj ↦ (lt_irrefl _ (hj.trans_le (Fin.le_last j))).elim, rfl,
          fun h0 ↦ hw0 (by funext p; simpa using congrFun h0 p.succ), ?_⟩)
        rw [chainVecFrom_last, hx_eq, hx0]; refine congrArg (· ∘ (chainCongr m).symm) ?_; congr 1
    · refine .inr (.inl ⟨v₁ ∘ Fin.cast (congrArg (· + 1) (congrArg m Fin.castSucc_zero).symm),
        Fin.lastCases (motive := fun i : Fin (r + 1) ↦ Fin (m i.succ) → ℝ) w_last w',
        fin_cast_ne_zero hv₁, ?_⟩)
      rw [hx_eq, hx', chainVecHead_succ, show (v₁ ∘ Fin.cast (congrArg (· + 1)
          (congrArg m Fin.castSucc_zero).symm)) ∘ Fin.cast (congrArg (· + 1)
          (congrArg m Fin.castSucc_zero)) = v₁ from funext fun i ↦ congrArg v₁ (Fin.ext rfl),
        show (fun j : Fin r ↦ Fin.lastCases (motive := fun i : Fin (r + 1) ↦
          Fin (m i.succ) → ℝ) w_last w' j.castSucc) = w' from by funext j; simp,
        Fin.lastCases_last]
    · refine .inr (.inr ⟨s'.castSucc, vᵢ,
        Fin.lastCases (motive := fun j : Fin (r + 1) ↦ s'.castSucc < j → Fin (m j.succ) → ℝ)
          (fun _ ↦ w_last) (fun j hj ↦ w' j hj), hv0, hvᵢ, ?_⟩)
      rw [chainVecFrom_castSucc, hx_eq, hx', show (fun (j : Fin r) (hj : s' < j) ↦
          Fin.lastCases (motive := fun j : Fin (r + 1) ↦ s'.castSucc < j → Fin (m j.succ) → ℝ)
            (fun _ ↦ w_last) (fun j hj ↦ w' j hj) j.castSucc hj) = w' from by funext j hj; simp]
      dsimp only; rw [Fin.lastCases_last]

private lemma exists_joinVec_chain_succ_mem_maxGenEigenspace {r : ℕ} (m : Fin (r + 2) → ℕ)
    (W : ∀ i : Fin (r + 2), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : IsFFCN (W (Fin.last (r + 1)))) (μ : ℝ)
    (x' : Fin (chainTailDim (m ∘ Fin.castSucc) + 1) → ℝ) :
    (∃ w_last : Fin (m (Fin.last (r + 1))) → ℝ,
        joinVec (Fin.init x') (x' (Fin.last _)) w_last ∘ (chainCongr m).symm ∈
          Module.End.maxGenEigenspace (coalesceChain m W).outLaplacian.toLin' μ) ↔
      x' ∈ Module.End.maxGenEigenspace
        (coalesceChain (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc)).outLaplacian.toLin' μ := by
  refine ⟨fun ⟨w_last, hw⟩ ↦ ?_, fun hx' ↦ ?_⟩
  · rw [outLaplacian_coalesceChain_succ, mem_maxGenEigenspace_reindex] at hw
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ μ _).mp hw
    refine (Module.End.mem_maxGenEigenspace _ μ _).mpr ⟨k, ?_⟩
    have hproj := congrArg leftProj hk
    rwa [map_pow_comm leftProj _ _ (leftProj_outLaplacian_sub_smul _ hff μ) k, leftProj_joinVec,
      Fin.snoc_init_self, map_zero] at hproj
  · obtain ⟨w_last, -, hw⟩ := exists_joinVec_mem_maxGenEigenspace_and_mem_genEigenrange
      _ hff μ (Fin.init x') (x' (Fin.last _)) (by simpa [Fin.snoc_init_self] using hx')
    exact ⟨w_last, by rwa [outLaplacian_coalesceChain_succ, mem_maxGenEigenspace_reindex]⟩

private lemma joinVec_chain_succ_mem_ker_iff {r : ℕ} (m : Fin (r + 2) → ℕ)
    (W : ∀ i : Fin (r + 2), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : IsFFCN (W (Fin.last (r + 1))))
    (x' : Fin (chainTailDim (m ∘ Fin.castSucc) + 1) → ℝ)
    (w_last : Fin (m (Fin.last (r + 1))) → ℝ) :
    joinVec (Fin.init x') (x' (Fin.last _)) w_last ∘ (chainCongr m).symm ∈
        LinearMap.ker (coalesceChain m W).outLaplacian.toLin' ↔
      x' ∈ LinearMap.ker
          (coalesceChain (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc)).outLaplacian.toLin' ∧
        Fin.cons (α := fun _ ↦ ℝ) (x' (Fin.last _)) w_last ∈
          LinearMap.ker (W (Fin.last (r + 1))).outLaplacian.toLin' := by
  rw [outLaplacian_coalesceChain_succ, mem_ker_reindex,
    joinVec_mem_ker_coalesceMatrix_outLaplacian_iff _ hff, Fin.snoc_init_self]

private lemma fin_cast_pred_iff {r : ℕ} {m : Fin (r + 2) → ℕ}
    (P : ∀ i : Fin (r + 2), (Fin (m i + 1) → ℝ) → Prop) (v₁ : Fin (m 0 + 1) → ℝ)
    (h : (m ∘ Fin.castSucc) 0 + 1 = m 0 + 1) : P (Fin.castSucc 0) (v₁ ∘ Fin.cast h) ↔ P 0 v₁ := by
  have hw : ∀ (i : Fin (r + 2)) (hi : i = 0) (v : Fin (m i + 1) → ℝ),
      (∀ k, v k = v₁ ⟨k.1, by subst hi; exact k.2⟩) → (P i v ↔ P 0 v₁) := by
    rintro i rfl v hv; have : v = v₁ := funext hv; subst this; rfl
  exact hw _ Fin.castSucc_zero _ fun _ ↦ rfl

private lemma forall_fin_succ_gt_castSucc {r : ℕ} {s' : Fin r}
    (P : ∀ j : Fin (r + 1), s'.castSucc < j → Prop) :
    (∀ (j : Fin (r + 1)) (hj : s'.castSucc < j), P j hj) ↔
      P (Fin.last r) s'.isLt ∧ ∀ (j' : Fin r) (hj' : s' < j'), P j'.castSucc hj' :=
  ⟨fun h ↦ ⟨h _ _, fun _ _ ↦ h _ _⟩, fun ⟨hl, hr⟩ ↦ Fin.lastCases (fun _ ↦ hl) hr⟩

/-- **Proposition 3.7 [2] (i)**: for `μ : ℝ` and `v₁ ≠ 0`,
`chainVecHead v₁ w` is a generalized `μ`-eigenvector of `L_N` for some `w` iff `v₁` is a
generalized `μ`-eigenvector of `L_{N₀}`. -/
theorem exists_chainVecHead_mem_maxGenEigenspace_iff {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) (μ : ℝ) {v₁ : Fin (m 0 + 1) → ℝ}
    (hv_ne : v₁ ≠ 0) :
    (∃ w : ∀ j : Fin r, Fin (m j.succ) → ℝ, chainVecHead v₁ w ∈
        Module.End.maxGenEigenspace (coalesceChain m W).outLaplacian.toLin' μ ∧
          chainVecHead v₁ w ≠ 0) ↔
      v₁ ∈ Module.End.maxGenEigenspace (W 0).outLaplacian.toLin' μ := by
  induction r with
  | zero => exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨fun j ↦ Fin.elim0 j, h, hv_ne⟩⟩
  | succ r ih =>
    let v₁' : Fin ((m ∘ Fin.castSucc) 0 + 1) → ℝ :=
      v₁ ∘ Fin.cast (congrArg (· + 1) (congrArg m Fin.castSucc_zero))
    have hih := ih (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc) (isFFCN_castSucc hff)
      (v₁ := v₁') (fin_cast_ne_zero hv_ne)
    rw [fin_cast_pred_iff (fun i v ↦
      v ∈ Module.End.maxGenEigenspace (W i).outLaplacian.toLin' μ)] at hih
    refine ⟨fun ⟨w, hw, _⟩ ↦ ?_, fun hv₁ ↦ ?_⟩
    · rw [chainVecHead_succ] at hw
      exact hih.mp ⟨fun j ↦ w j.castSucc, (exists_joinVec_chain_succ_mem_maxGenEigenspace m W
        (isFFCN_last hff) μ _).mp ⟨w (Fin.last r), hw⟩,
        chainVecHead_ne_zero (fin_cast_ne_zero hv_ne) _⟩
    · obtain ⟨w', hw', -⟩ := hih.mpr hv₁
      obtain ⟨w_last, hw⟩ := (exists_joinVec_chain_succ_mem_maxGenEigenspace m W
        (isFFCN_last hff) μ _).mpr hw'
      refine ⟨Fin.lastCases w_last w', ?_, chainVecHead_ne_zero hv_ne _⟩
      rw [chainVecHead_succ, show (fun j : Fin r ↦ Fin.lastCases (motive := fun i : Fin (r + 1) ↦
          Fin (m i.succ) → ℝ) w_last w' j.castSucc) = w' from by funext j; simp,
        Fin.lastCases_last]; exact hw

/-- **Proposition 3.7 [2] (iii)**: for `μ ≠ 0` and the last
network `Fin.last r`, `(0, v_last)` (with `v_last 0 = 0`) is a generalized `μ`-eigenvector of
`L_N` iff `v_last` is a generalized `μ`-eigenvector of `L_{N_{r+1}}`. -/
theorem chainVecLast_mem_maxGenEigenspace_iff {r : ℕ} (m : Fin (r + 2) → ℕ)
    (W : ∀ i : Fin (r + 2), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 2), i ≠ 0 → IsFFCN (W i)) {μ : ℝ} (hμ : μ ≠ 0)
    (v_last : Fin (m (Fin.last (r + 1)) + 1) → ℝ) :
    (v_last 0 = 0 ∧ chainVecFrom (Fin.last r) v_last
        (fun _ h ↦ (lt_irrefl _ (h.trans_le (Fin.le_last _))).elim) ∈
          Module.End.maxGenEigenspace (coalesceChain m W).outLaplacian.toLin' μ) ↔
      v_last ∈ Module.End.maxGenEigenspace (W (Fin.last (r + 1))).outLaplacian.toLin' μ := by
  rw [chainVecFrom_last, outLaplacian_coalesceChain_succ, mem_maxGenEigenspace_reindex]
  refine ⟨fun ⟨hv0, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
  · rw [hv0, joinVec_zero_zero_mem_maxGenEigenspace_coalesceMatrix_outLaplacian_iff
      _ (isFFCN_last hff)] at hv; rwa [← hv0, fin_cons_zero_succ] at hv
  · have hv0 := isFFCN_maxGenEigenspace_first_coord_zero (isFFCN_last hff) hμ hv
    refine ⟨hv0, ?_⟩; rwa [hv0,
      joinVec_zero_zero_mem_maxGenEigenspace_coalesceMatrix_outLaplacian_iff _ (isFFCN_last hff),
      ← hv0, fin_cons_zero_succ]

/-- **Proposition 3.7 [2] (ii)**: for `μ ≠ 0`, `s`, and `vᵢ ≠ 0`,
`(vᵢ 0 = 0 ∧ ∃ w, chainVecFrom s vᵢ w ∈ maxGenEigenspace L_N μ ∧ ≠ 0)` iff
`vᵢ ∈ maxGenEigenspace L_{N_{s+1}} μ`. -/
theorem exists_chainVecFrom_mem_maxGenEigenspace_iff {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) {μ : ℝ} (hμ : μ ≠ 0)
    (s : Fin r) {vᵢ : Fin (m s.succ + 1) → ℝ} (hv_ne : vᵢ ≠ 0) :
    (vᵢ 0 = 0 ∧ ∃ w : ∀ j : Fin r, s < j → Fin (m j.succ) → ℝ,
        chainVecFrom s vᵢ w ∈
            Module.End.maxGenEigenspace (coalesceChain m W).outLaplacian.toLin' μ ∧
          chainVecFrom s vᵢ w ≠ 0) ↔
      vᵢ ∈ Module.End.maxGenEigenspace (W s.succ).outLaplacian.toLin' μ := by
  induction r with
  | zero => exact Fin.elim0 s
  | succ r ih =>
    induction s using Fin.lastCases with
    | last =>
      have hlast := chainVecLast_mem_maxGenEigenspace_iff m W hff hμ vᵢ
      have hweq : ∀ w : ∀ j : Fin (r + 1), Fin.last r < j → Fin (m j.succ) → ℝ,
          (fun j hj ↦ (lt_irrefl _ (hj.trans_le (Fin.le_last j))).elim) = w :=
        fun _ ↦ funext fun j ↦ funext fun hj ↦ (lt_irrefl _ (hj.trans_le (Fin.le_last j))).elim
      refine ⟨fun ⟨hv0, w, hw, _⟩ ↦ hlast.mp ⟨hv0, by rwa [hweq w]⟩, fun hv ↦ ?_⟩
      obtain ⟨hv0, hw⟩ := hlast.mpr hv
      exact ⟨hv0, _, hw, chainVecFrom_ne_zero (Fin.last r) hv_ne _⟩
    | cast s' =>
      refine ⟨fun ⟨hv0, w, hw, _⟩ ↦ ?_, fun hv_i ↦ ?_⟩
      · rw [chainVecFrom_castSucc] at hw
        exact (ih (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc) (isFFCN_castSucc hff) s' hv_ne).mp
          ⟨hv0, fun j hj ↦ w j.castSucc hj, (exists_joinVec_chain_succ_mem_maxGenEigenspace m W
            (isFFCN_last hff) μ _).mp ⟨w (Fin.last r) s'.isLt, hw⟩,
            chainVecFrom_ne_zero s' hv_ne _⟩
      · obtain ⟨hv0, w', hw', -⟩ :=
          (ih (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc) (isFFCN_castSucc hff) s' hv_ne).mpr hv_i
        obtain ⟨w_last, hw⟩ := (exists_joinVec_chain_succ_mem_maxGenEigenspace m W
          (isFFCN_last hff) μ _).mpr hw'
        let w : ∀ j : Fin (r + 1), s'.castSucc < j → Fin (m j.succ) → ℝ :=
          Fin.lastCases (motive := fun j : Fin (r + 1) ↦ s'.castSucc < j → Fin (m j.succ) → ℝ)
            (fun _ ↦ w_last) (fun j hj ↦ w' j hj)
        refine ⟨hv0, w, ?_, chainVecFrom_ne_zero s'.castSucc hv_ne w⟩
        rw [chainVecFrom_castSucc, show (fun (j : Fin r) (hj : s' < j) ↦ w j.castSucc hj) = w'
          from by funext j hj; simp [w]]; dsimp only [w]; rw [Fin.lastCases_last]; exact hw

/-- **Proposition 3.7 [2] (iv)**: for `μ = 0`, `chainVecHead v₁ w` is
in `ker L_N` iff `v₁ ∈ ker L_{N₀}` and `(chainHeadAt v₁ w j, w j) ∈ ker L_{N_{j+1}}` for all
`j : Fin r`. -/
theorem chainVecHead_mem_ker_iff {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i))
    (v₁ : Fin (m 0 + 1) → ℝ) (w : ∀ j : Fin r, Fin (m j.succ) → ℝ) :
    chainVecHead v₁ w ∈ LinearMap.ker (coalesceChain m W).outLaplacian.toLin' ↔
      v₁ ∈ LinearMap.ker (W 0).outLaplacian.toLin' ∧
        ∀ j : Fin r, Fin.cons (α := fun _ ↦ ℝ) (chainHeadAt v₁ w j.castSucc) (w j) ∈
          LinearMap.ker (W j.succ).outLaplacian.toLin' := by
  induction r with
  | zero => exact ⟨fun h ↦ ⟨h, fun j ↦ Fin.elim0 j⟩, fun h ↦ h.1⟩
  | succ r ih =>
    let v₁' : Fin ((m ∘ Fin.castSucc) 0 + 1) → ℝ :=
      v₁ ∘ Fin.cast (congrArg (· + 1) (congrArg m Fin.castSucc_zero))
    have hih := ih (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc) (isFFCN_castSucc hff) v₁'
      (fun j ↦ w j.castSucc)
    rw [fin_cast_pred_iff (fun i v ↦ v ∈ LinearMap.ker (W i).outLaplacian.toLin')] at hih
    rw [chainVecHead_succ, joinVec_chain_succ_mem_ker_iff m W (isFFCN_last hff),
      chainVecHead_last, hih, Fin.forall_fin_succ']
    simp_rw [show ∀ j : Fin r, chainHeadAt v₁ w j.castSucc.castSucc =
        chainHeadAt (m := m ∘ Fin.castSucc) v₁' (fun k ↦ w k.castSucc) j.castSucc from
        fun j ↦ by simp [chainHeadAt, v₁'],
      show chainHeadAt v₁ w (Fin.last r).castSucc =
        chainHeadAt (m := m ∘ Fin.castSucc) v₁' (fun k ↦ w k.castSucc) (Fin.last r) from
        by simp [chainHeadAt, v₁']]; tauto

/-- **Proposition 3.7 [2] (vi)**: for `μ = 0` and the last network,
`(v_last 0 = 0 ∧ chainVecFrom (Fin.last r) v_last w ∈ ker L_N)` iff
`v_last 0 = 0 ∧ v_last ∈ ker L_{N_{r+1}}`. -/
theorem chainVecLast_mem_ker_iff {r : ℕ} (m : Fin (r + 2) → ℕ)
    (W : ∀ i : Fin (r + 2), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 2), i ≠ 0 → IsFFCN (W i))
    (v_last : Fin (m (Fin.last (r + 1)) + 1) → ℝ) :
    (v_last 0 = 0 ∧ chainVecFrom (Fin.last r) v_last
        (fun _ h ↦ (lt_irrefl _ (h.trans_le (Fin.le_last _))).elim) ∈
          LinearMap.ker (coalesceChain m W).outLaplacian.toLin') ↔
      v_last 0 = 0 ∧ v_last ∈ LinearMap.ker (W (Fin.last (r + 1))).outLaplacian.toLin' := by
  rw [chainVecFrom_last, outLaplacian_coalesceChain_succ, mem_ker_reindex]
  refine ⟨fun ⟨hv0, hv⟩ ↦ ⟨hv0, ?_⟩, fun ⟨hv0, hv⟩ ↦ ⟨hv0, ?_⟩⟩
  · rw [hv0, joinVec_zero_zero_mem_ker_coalesceMatrix_outLaplacian_iff _ (isFFCN_last hff)] at hv
    rwa [← hv0, fin_cons_zero_succ] at hv
  · rwa [hv0, joinVec_zero_zero_mem_ker_coalesceMatrix_outLaplacian_iff _ (isFFCN_last hff),
      ← hv0, fin_cons_zero_succ]

/-- **Proposition 3.7 [2] (v)**: for `μ = 0` and intermediate block
`s`, `(vᵢ 0 = 0 ∧ chainVecFrom s vᵢ w ∈ ker L_N)` iff `vᵢ 0 = 0 ∧ vᵢ ∈ ker L_{N_{s+1}}` and
every subsequent `(chainFromAt s vᵢ w j hj, w j hj) ∈ ker L_{N_{j+1}}`. -/
theorem chainVecFrom_mem_ker_iff {r : ℕ} (m : Fin (r + 1) → ℕ)
    (W : ∀ i : Fin (r + 1), Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ)
    (hff : ∀ i : Fin (r + 1), i ≠ 0 → IsFFCN (W i)) (s : Fin r)
    (vᵢ : Fin (m s.succ + 1) → ℝ) (w : ∀ j : Fin r, s < j → Fin (m j.succ) → ℝ) :
    (vᵢ 0 = 0 ∧ chainVecFrom s vᵢ w ∈ LinearMap.ker (coalesceChain m W).outLaplacian.toLin') ↔
      vᵢ 0 = 0 ∧ vᵢ ∈ LinearMap.ker (W s.succ).outLaplacian.toLin' ∧
        ∀ (j : Fin r) (hj : s < j), Fin.cons (α := fun _ ↦ ℝ) (chainFromAt s vᵢ w j hj)
          (w j hj) ∈ LinearMap.ker (W j.succ).outLaplacian.toLin' := by
  induction r with
  | zero => exact Fin.elim0 s
  | succ r ih =>
    induction s using Fin.lastCases with
    | last =>
      have hvac : ∀ (j : Fin (r + 1)) (hj : Fin.last r < j), Fin.cons (α := fun _ ↦ ℝ)
          (chainFromAt (Fin.last r) vᵢ w j hj) (w j hj) ∈
          LinearMap.ker (W j.succ).outLaplacian.toLin' :=
        fun j hj ↦ (lt_irrefl _ (hj.trans_le (Fin.le_last j))).elim
      simpa [hvac] using chainVecLast_mem_ker_iff m W hff vᵢ
    | cast s' =>
      rw [chainVecFrom_castSucc, joinVec_chain_succ_mem_ker_iff m W (isFFCN_last hff),
        forall_fin_succ_gt_castSucc (fun j hj ↦
          Fin.cons (α := fun _ ↦ ℝ) (chainFromAt s'.castSucc vᵢ w j hj) (w j hj) ∈
            LinearMap.ker (W j.succ).outLaplacian.toLin')]
      have hih := ih (m ∘ Fin.castSucc) (fun i ↦ W i.castSucc) (isFFCN_castSucc hff) s' vᵢ
        (fun j hj ↦ w j.castSucc hj)
      simp_rw [chainFromAt_castSucc_last, chainFromAt_castSucc_castSucc,
        ← chainVecFromLastCoord_def]
      tauto

/-- Sharpness witness for Proposition 3.7 `[2]` (ii)–(iii): on connected nonnegative-weight
`2`-cell FFCNs, without requiring `vᵢ 0 = 0`, `(0_{ℝ^1}, v₂)` can be a generalized `1`-eigenvector
of `L_{N₁ ∘ N₂}` even when `v₂` is not a generalized `1`-eigenvector of `L_{N₂}`. -/
theorem not_prop_eig_geral_without_first_coord_zero :
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let W : ∀ i : Fin 2, Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ :=
      Fin.cases (motive := fun i ↦ Matrix (Fin (m i + 1)) (Fin (m i + 1)) ℝ) W₀
        (Fin.cases (motive := fun i : Fin 1 ↦ Matrix (Fin (m i.succ + 1)) (Fin (m i.succ + 1)) ℝ)
          W₁ (fun i ↦ Fin.elim0 i))
    let v₂ : Fin 2 → ℝ := ![1, 0]
    IsConnectedNetwork W₀ ∧ IsConnectedNetwork W₁ ∧
      (∀ i j, 0 ≤ W₀ i j) ∧ (∀ i j, 0 ≤ W₁ i j) ∧
      (∀ i : Fin 2, i ≠ 0 → IsFFCN (W i)) ∧
      joinVec (0 : Fin 1 → ℝ) (v₂ 0) (fun p ↦ v₂ p.succ) ∈
        Module.End.maxGenEigenspace (coalesceMatrix W₀ W₁).outLaplacian.toLin' 1 ∧
      chainVecFrom (m := m) (Fin.last 0) v₂
        (fun _ h ↦ (lt_irrefl _ (h.trans_le (Fin.le_last _))).elim) ∈
        Module.End.maxGenEigenspace (coalesceChain m W).outLaplacian.toLin' 1 ∧
      v₂ ∉ Module.End.maxGenEigenspace W₁.outLaplacian.toLin' 1 := by
  intro W₀ W₁ m W v₂
  have hconn : IsConnectedNetwork W₀ := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        ((couplingGraph_adj W₀ 0 1).mpr ⟨by decide, .inr (by simp [W₀])⟩)
    · exact SimpleGraph.Adj.reachable
        ((couplingGraph_adj W₀ 1 0).mpr ⟨by decide, .inl (by simp [W₀])⟩)
    · exact SimpleGraph.Reachable.refl _⟩
  have hnn : ∀ i j, 0 ≤ W₀ i j := fun i j ↦ by
    dsimp only [W₀, Matrix.of_apply]; split_ifs <;> norm_num
  have hff : IsFFCN W₁ := fun j ↦ by fin_cases j; simp [W₁]
  have hjoin : joinVec (0 : Fin 1 → ℝ) (v₂ 0) (fun p ↦ v₂ p.succ) ∈
      Module.End.maxGenEigenspace (coalesceMatrix W₀ W₁).outLaplacian.toLin' 1 := by
    refine (Module.End.mem_maxGenEigenspace _ 1 _).mpr ⟨2, ?_⟩
    have hW0 : W₀.outLaplacian *ᵥ Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 1 → ℝ) 1 =
        Fin.snoc (α := fun _ ↦ ℝ) 0 1 := by
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.outLaplacian_apply,
        Matrix.outWeight_def, Fin.sum_univ_two, W₀]
    have hfc1 : firstCol W₁.outLaplacian = ![-1] := by
      funext i; fin_cases i; simp [firstCol_apply, Matrix.outLaplacian_apply, W₁]
    have hB1 : dropFirstSubmatrix W₁.outLaplacian = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [dropFirstSubmatrix_apply, Matrix.outLaplacian_apply, Matrix.outWeight_def, W₁]
    let T := (coalesceMatrix W₀ W₁).outLaplacian.toLin' - (1 : Module.End ℝ _)
    have hstep1 : T (joinVec (0 : Fin 1 → ℝ) 1 0) = joinVec (0 : Fin 1 → ℝ) 0 ![-1] := by
      change (coalesceMatrix W₀ W₁).outLaplacian *ᵥ joinVec (0 : Fin 1 → ℝ) 1 0 -
        joinVec (0 : Fin 1 → ℝ) 1 0 = joinVec 0 0 ![-1]
      rw [coalesceMatrix_outLaplacian_mulVec_joinVec W₀ hff, hW0,
        show Fin.init (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 1 → ℝ) 1) = 0 from
          funext fun _ ↦ by simp [Fin.init_def], Fin.snoc_last,
        hfc1, hB1, Matrix.mulVec_zero, add_zero, one_smul, sub_eq_iff_eq_add, ← joinVec_add,
        zero_add, zero_add, add_zero]
    have hstep2 : T (joinVec (0 : Fin 1 → ℝ) 0 ![-1]) = 0 := by
      change (coalesceMatrix W₀ W₁).outLaplacian *ᵥ joinVec (0 : Fin 1 → ℝ) 0 ![-1] -
        joinVec (0 : Fin 1 → ℝ) 0 ![-1] = 0
      rw [coalesceMatrix_outLaplacian_mulVec_joinVec W₀ hff, fin_snoc_zero_zero, Matrix.mulVec_zero,
        Pi.zero_apply, zero_smul, zero_add, hB1, Matrix.one_mulVec,
        show Fin.init (0 : Fin 2 → ℝ) = 0 from rfl, sub_self]
    rw [show v₂ 0 = 1 from rfl,
      show (fun p : Fin 1 ↦ v₂ p.succ) = 0 from funext fun p ↦ by fin_cases p; simp [v₂],
      one_smul, sq, mul_apply_eq_comp]
    change T (T (joinVec (0 : Fin 1 → ℝ) 1 0)) = 0; rw [hstep1, hstep2]
  have hchain : chainVecFrom (m := m) (Fin.last 0) v₂
      (fun _ h ↦ (lt_irrefl _ (h.trans_le (Fin.le_last _))).elim) ∈
      Module.End.maxGenEigenspace (coalesceChain m W).outLaplacian.toLin' 1 := by
    rw [chainVecFrom_last, outLaplacian_coalesceChain_succ, mem_maxGenEigenspace_reindex]
    exact hjoin
  refine ⟨hconn, hconn, hnn, hnn, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; exact hff],
    hjoin, hchain, fun hv ↦ ?_⟩
  have hv0 := isFFCN_maxGenEigenspace_first_coord_zero hff (one_ne_zero (α := ℝ)) hv
  simp [v₂] at hv0

end PropEigGeral

end Papers.arxiv_2311_13506
