module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.BlockFramework
public import Papers.arxiv_2303_07302.Defs

/-!
# Combining Block Layouts

This module formalizes the layout-combining technique of Section 4.2 (`main.tex:971-986`):
after running Step 1 on a coarse partition of `M` blocks of size `k * p₂` to produce a coarse
block north-west triangular matrix, each anti-diagonal block is normalized in parallel (depth
`≤ d*(k * p₂)`) to the exchange matrix `J_{k * p₂}`. The resulting matrix is automatically
`p₂`-block north-west triangular on the refined partition of `M * k` blocks of size `p₂`, allowing
Steps 2 and 3 to run on the refined layout.

## Main definitions

- `blockRefineEquiv`: canonical refinement `Fin M × Fin (k * p₂) ≃ Fin (M * k) × Fin p₂`.

## Main results

- `block_combined_synthesis_depth`: combined-layout depth bound
  `M * d₁ + (M * k) * d₂ + d*(p₁) + d*(p₂)` (`main.tex:971-986`).
-/

public section

namespace Papers.arxiv_2303_07302

private theorem val_finProdFinEquiv {m p : ℕ} (i : Fin m) (a : Fin p) :
    (finProdFinEquiv (i, a)).val = i.val * p + a.val := by
  change a.val + p * i.val = i.val * p + a.val
  ac_rfl

/-- Canonical refinement equivalence identifying `M` blocks of size `k * p₂` with `M * k` blocks
of size `p₂`: `(i, finProdFinEquiv (r, a)) ↔ (finProdFinEquiv (i, r), a)`. -/
def blockRefineEquiv (M k p₂ : ℕ) : Fin M × Fin (k * p₂) ≃ Fin (M * k) × Fin p₂ :=
  ((Equiv.prodCongr (Equiv.refl (Fin M)) finProdFinEquiv.symm).trans
    (Equiv.prodAssoc (Fin M) (Fin k) (Fin p₂)).symm).trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin p₂)))

theorem blockRefineEquiv_apply {M k p₂ : ℕ} (i : Fin M) (r : Fin k) (a : Fin p₂) :
    blockRefineEquiv M k p₂ (i, finProdFinEquiv (r, a)) = (finProdFinEquiv (i, r), a) := by
  simp [blockRefineEquiv]

theorem blockRefineEquiv_symm_apply {M k p₂ : ℕ} (i : Fin M) (r : Fin k) (a : Fin p₂) :
    (blockRefineEquiv M k p₂).symm (finProdFinEquiv (i, r), a) = (i, finProdFinEquiv (r, a)) := by
  simp [blockRefineEquiv]

private theorem reindex_mul_eq {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e.symm]

/-- **Combining Block Layouts (`main.tex:971-986`)**:
given a hardware graph `G` on `V` equipped with a coarse block layout
`e₁ : Fin M × Fin (k * p₂) ≃ V` supporting Problem 1 (`≤ d₁`) and Problem 3 (`≤ dStar₁`), and the
refined block layout `e₂ = (blockRefineEquiv M k p₂).symm.trans e₁ : Fin (M * k) × Fin p₂ ≃ V`
supporting Problem 2 (`≤ d₂`) and Problem 3 (`≤ dStar₂`), every invertible operator on `V` can be
synthesized on `G` in depth at most `M * d₁ + (M * k) * d₂ + dStar₁ + dStar₂`. -/
theorem block_combined_synthesis_depth {V : Type*} [Fintype V] [DecidableEq V]
    {M k p₂ d₁ d₂ dStar₁ dStar₂ : ℕ} {G : SimpleGraph V}
    (e₁ : Fin M × Fin (k * p₂) ≃ V)
    (hP1 : HasPairProblem1 (G.comap e₁) d₁)
    (hP3₁ : HasBlockProblem3 (G.comap e₁) dStar₁)
    (hP2 : HasPairProblem2 (G.comap (e₁ ∘ (blockRefineEquiv M k p₂).symm)) d₂)
    (hP3₂ : HasBlockProblem3 (G.comap (e₁ ∘ (blockRefineEquiv M k p₂).symm)) dStar₂)
    (A : Matrix V V (ZMod 2)) (hA : IsUnit A) :
    Synthesizes G (M * d₁ + (M * k) * d₂ + dStar₁ + dStar₂) A := by
  classical
  let iso₁ : G.comap e₁ ≃g G :=
    { toEquiv := e₁, map_rel_iff' := Iff.rfl }
  let eRef : Fin M × Fin (k * p₂) ≃ Fin (M * k) × Fin p₂ := blockRefineEquiv M k p₂
  let isoRef : (G.comap e₁) ≃g (G.comap (e₁ ∘ eRef.symm)) :=
    { toEquiv := eRef
      map_rel_iff' := fun {x y} ↦ by simp [SimpleGraph.comap_adj, eRef] }
  -- Work on `G₁ = G.comap e₁`, then transport back via `iso₁`.
  refine synthesizes_of_iso iso₁ (fun A₁ hA₁ ↦ ?_) A hA
  rw [synthesizes_iff_reduce]
  -- Step 1: reduce `A₁` to a `(k * p₂)`-block NW triangular matrix `W₁`.
  obtain ⟨C₁, hd₁, hW₁_raw⟩ := blockStep1_to_blockNWTriangular hP1 A₁ hA₁
  let W₁ : Matrix (Fin M × Fin (k * p₂)) (Fin M × Fin (k * p₂)) (ZMod 2) := C₁.toMatrix * A₁
  have hW₁ : IsBlockNWTriangular W₁ := hW₁_raw
  rw [isBlockNWTriangular_iff] at hW₁
  -- Middle step: multiply each coarse block `i` by `exchangeMatrix (k * p₂) * (W₁[i, i.rev])⁻¹`.
  have hJ : IsUnit (exchangeMatrix (k * p₂)) :=
    ⟨⟨exchangeMatrix (k * p₂), exchangeMatrix (k * p₂),
      exchangeMatrix_mul_self _, exchangeMatrix_mul_self _⟩, rfl⟩
  let T : Fin M → Matrix (Fin (k * p₂)) (Fin (k * p₂)) (ZMod 2) :=
    fun i ↦ exchangeMatrix (k * p₂) * (hW₁.2 i).unit.inv
  have hT_unit : ∀ i, IsUnit (T i) := fun i ↦ hJ.mul ⟨(hW₁.2 i).unit⁻¹, rfl⟩
  obtain ⟨Cmid, hdmid, hCmid⟩ := parallelBlockOps hP3₁ T hT_unit
  let Wmid : Matrix (Fin M × Fin (k * p₂)) (Fin M × Fin (k * p₂)) (ZMod 2) := Cmid.toMatrix * W₁
  -- Verify `Wmid` reindexed by `eRef` is `p₂`-block NW triangular.
  let W₂ : Matrix (Fin (M * k) × Fin p₂) (Fin (M * k) × Fin p₂) (ZMod 2) :=
    Matrix.reindex eRef eRef Wmid
  have hWmid_zero : ∀ i j : Fin M, M - 1 < i.val + j.val →
      ∀ x y : Fin (k * p₂), Wmid (i, x) (j, y) = 0 := by
    intro i j hij x y
    rw [show Wmid (i, x) (j, y) = ∑ b, T i x b * W₁ (i, b) (j, y) from hCmid W₁ i x (j, y)]
    refine Finset.sum_eq_zero fun b _ ↦ by rw [hW₁.1 i j hij b y, mul_zero]
  have hWmid_anti : ∀ (i : Fin M) (x y : Fin (k * p₂)),
      Wmid (i, x) (i.rev, y) = exchangeMatrix (k * p₂) x y := by
    intro i x y
    rw [show Wmid (i, x) (i.rev, y) = ∑ b, T i x b * W₁ (i, b) (i.rev, y) from
      hCmid W₁ i x (i.rev, y)]
    have hmul : T i * (Matrix.of fun b c : Fin (k * p₂) ↦ W₁ (i, b) (i.rev, c)) =
        exchangeMatrix (k * p₂) := by
      dsimp only [T]
      have hinv : (hW₁.2 i).unit.inv * (Matrix.of fun b c : Fin (k * p₂) ↦ W₁ (i, b) (i.rev, c)) =
          1 :=
        (congrArg ((hW₁.2 i).unit.inv * ·) (hW₁.2 i).unit_spec.symm).trans (hW₁.2 i).unit.inv_val
      rw [Matrix.mul_assoc, hinv, mul_one]
    exact congrFun (congrFun hmul x) y
  have hW₂_nw : IsBlockNWTriangular W₂ := by
    rw [isBlockNWTriangular_iff]
    constructor
    · intro I J hIJ a b
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective I
      obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective J
      simp only [W₂, Matrix.reindex_apply, Matrix.submatrix_apply, eRef,
        blockRefineEquiv_symm_apply]
      rw [val_finProdFinEquiv, val_finProdFinEquiv] at hIJ
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 r
      have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
      have hMk_pos : 0 < M * k := Nat.mul_pos hM_pos hk_pos
      have hr := r.isLt
      have hs := s.isLt
      by_cases hbig : M - 1 < i.val + j.val
      · exact hWmid_zero i j hbig _ _
      · have hij_eq : i.val + j.val = M - 1 := by
          have hsum_ge : M * k ≤ (i.val + j.val) * k + (r.val + s.val) := by
            rw [Nat.add_mul]; omega
          by_contra hne
          have hle : i.val + j.val + 2 ≤ M := by omega
          have h1 : (i.val + j.val + 2) * k ≤ M * k := Nat.mul_le_mul_right k hle
          rw [Nat.add_mul, Nat.two_mul] at h1
          omega
        have hj_rev : j = i.rev := Fin.ext (by rw [Fin.val_rev]; have := i.isLt; omega)
        subst hj_rev
        rw [hWmid_anti i, exchangeMatrix_apply]
        have hne_rev : finProdFinEquiv (r, a) ≠ (finProdFinEquiv (s, b)).rev := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [Fin.val_rev, val_finProdFinEquiv, val_finProdFinEquiv] at hv
          have hrs : k ≤ r.val + s.val := by
            have h1 : (i.val + i.rev.val) * k = (M - 1) * k := by rw [hij_eq]
            rw [Nat.add_mul, Nat.sub_mul, one_mul] at h1
            have : k ≤ M * k := Nat.le_mul_of_pos_left k hM_pos
            omega
          have hp2_pos : 0 < p₂ := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 a
          have hmul_rs : k * p₂ ≤ r.val * p₂ + s.val * p₂ := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right p₂ hrs
          have hkp2 : 0 < k * p₂ := Nat.mul_pos hk_pos hp2_pos
          have hlt_b : s.val * p₂ + b.val + 1 ≤ k * p₂ := by
            have := (finProdFinEquiv (s, b)).isLt
            rw [val_finProdFinEquiv] at this
            omega
          omega
        simp [hne_rev]
    · intro I
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective I
      have hIrev : (finProdFinEquiv (i, r)).rev = finProdFinEquiv (i.rev, r.rev) := by
        apply Fin.ext
        rw [Fin.val_rev, val_finProdFinEquiv, val_finProdFinEquiv, Fin.val_rev, Fin.val_rev]
        have hi := i.isLt
        have hr := r.isLt
        have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; exact Fin.elim0 r)
        have hMk : k ≤ M * k := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; exact Fin.elim0 i)
        have hmul : (M - (i.val + 1)) * k = M * k - k - i.val * k := by
          rw [Nat.sub_mul, Nat.add_mul, one_mul]; omega
        rw [hmul]
        have hlt_ir : i.val * k + r.val < M * k := by
          have := (finProdFinEquiv (i, r)).isLt
          rwa [val_finProdFinEquiv] at this
        have hle_ik : i.val * k + k ≤ M * k := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right k hi
        omega
      have hblk : (Matrix.of fun a b : Fin p₂ ↦ W₂ (finProdFinEquiv (i, r), a)
            ((finProdFinEquiv (i, r)).rev, b)) = exchangeMatrix p₂ := by
        ext a b
        rw [hIrev]
        simp only [Matrix.of_apply, W₂, Matrix.reindex_apply, Matrix.submatrix_apply, eRef,
          blockRefineEquiv_symm_apply, hWmid_anti, exchangeMatrix_apply]
        have hiff : finProdFinEquiv (r, a) = (finProdFinEquiv (r.rev, b)).rev ↔ a = b.rev := by
          have hr_rev : (finProdFinEquiv (r.rev, b)).rev = finProdFinEquiv (r, b.rev) := by
            apply Fin.ext
            rw [Fin.val_rev, val_finProdFinEquiv, val_finProdFinEquiv, Fin.val_rev, Fin.val_rev]
            have hr := r.isLt
            have hb := b.isLt
            have hp2 : 1 ≤ p₂ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by
              subst h0; exact Fin.elim0 a)
            have hkp2 : p₂ ≤ k * p₂ := Nat.le_mul_of_pos_left p₂ (Nat.pos_of_ne_zero fun h0 ↦ by
              subst h0; exact Fin.elim0 r)
            have hmul : (k - (r.val + 1)) * p₂ = k * p₂ - p₂ - r.val * p₂ := by
              rw [Nat.sub_mul, Nat.add_mul, one_mul]; omega
            rw [hmul]
            have hle_rp : r.val * p₂ + p₂ ≤ k * p₂ := by
              rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right p₂ hr
            omega
          rw [hr_rev]
          constructor
          · intro h; exact congrArg Prod.snd (finProdFinEquiv.injective h)
          · intro h; rw [h]
        simp [hiff]
      rw [hblk]
      exact ⟨⟨exchangeMatrix p₂, exchangeMatrix p₂,
        exchangeMatrix_mul_self _, exchangeMatrix_mul_self _⟩, rfl⟩
  -- Step 2 & Step 3 on the refined layout, then pull back via `isoRef.symm`.
  obtain ⟨C₂, hd₂, hDiag⟩ := blockStep2_to_blockDiagonal hP2 hW₂_nw
  obtain ⟨C₃, hd₃, hId⟩ := blockStep3_of_blockDiagonal hP3₂ hDiag
  let C₂₃_ref : CNOTCircuit (G.comap (e₁ ∘ eRef.symm)) := C₂.append C₃
  let C₂₃ : CNOTCircuit (G.comap e₁) := C₂₃_ref.mapIso isoRef.symm
  have hC₂₃_mat : C₂₃.toMatrix * Wmid = 1 := by
    have hmat_iso : C₂₃.toMatrix = Matrix.reindex eRef.symm eRef.symm C₂₃_ref.toMatrix :=
      CNOTCircuit.toMatrix_mapIso isoRef.symm C₂₃_ref
    have hWmid_eq : Wmid = Matrix.reindex eRef.symm eRef.symm W₂ := by
      ext x y; simp [W₂]
    rw [hmat_iso, hWmid_eq, reindex_mul_eq]
    have hred : C₂₃_ref.toMatrix * W₂ = 1 := by
      rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc, hId]
    rw [hred]
    ext x y
    simp [Matrix.reindex_apply, Matrix.one_apply]
  refine ⟨(C₁.append Cmid).append C₂₃, ?_, ?_⟩
  · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_append, CNOTCircuit.depth_mapIso,
        CNOTCircuit.depth_append]
    omega
  · rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_append,
        Matrix.mul_assoc, Matrix.mul_assoc, hC₂₃_mat]

end Papers.arxiv_2303_07302

end
