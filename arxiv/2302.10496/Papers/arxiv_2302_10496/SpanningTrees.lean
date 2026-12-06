module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10496.BaseEulerianDigraphs

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spanning Trees of Power-Hypergraph Eulerian Digraphs (Section 4.2, Lemma 4.5)

This module formalizes Section 4.2 (Lemma 4.5, eq. (4.6), `sp21feb.tex`:509–514) of
`arXiv:2302.10496` (v1) on canonical `SimpleGraph` and `DirectedMultigraph` carriers under standard
Lean axioms:

* `edgeHalfArcSum`: undirected half-sum `(m*(i, j) + m*(j, i)) / 2` on an edge `{i, j}`.
* `det_sub_allOnes_core`: determinant `det(k I - J) = 2 * k ^ (k - 3)` on `Fin (k - 2)` (`3 ≤ k`).
* `spanningTreeCount_ofArcMult_powerEulerian` (Lemma 4.5): exact Schur-complement reduction of
  `t(D)` to `t(D*)` for every `m ∈ 𝔇_d(H^{(k)})` (`3 ≤ k`).
-/

public section

namespace Papers.arxiv_2302_10496

open scoped BigOperators Finset Matrix

/-- Half-sum `(mStar i j + mStar j i) / 2` over ℝ assigned to an undirected pair `e : Sym2 W`. -/
noncomputable def edgeHalfArcSum {W : Type*} (mStar : W → W → ℕ) (e : Sym2 W) : ℝ :=
  Sym2.lift ⟨fun i j : W ↦ ((mStar i j : ℝ) + (mStar j i : ℝ)) / 2,
    fun _ _ ↦ by dsimp only; ring⟩ e

/-- Unapplied definition of `edgeHalfArcSum`. -/
theorem edgeHalfArcSum_def {W : Type*} (mStar : W → W → ℕ) (e : Sym2 W) :
    edgeHalfArcSum mStar e =
      Sym2.lift ⟨fun i j : W ↦ ((mStar i j : ℝ) + (mStar j i : ℝ)) / 2,
        fun _ _ ↦ by dsimp only; ring⟩ e := by
  unfold edgeHalfArcSum; rfl

/-- Evaluation of `edgeHalfArcSum` on `s(i, j)`. -/
@[simp]
theorem edgeHalfArcSum_mk {W : Type*} (mStar : W → W → ℕ) (i j : W) :
    edgeHalfArcSum mStar s(i, j) = ((mStar i j : ℝ) + (mStar j i : ℝ)) / 2 := by
  rw [edgeHalfArcSum_def]; rfl

/-- Membership in `powerEulerianArcMults H k d` forces `W` to be nonempty. -/
theorem nonempty_of_mem_powerEulerianArcMults {W : Type*} [Fintype W] {H : SimpleGraph W}
    {k d : ℕ} {m : PowerVert H k → PowerVert H k → ℕ}
    (hm : m ∈ powerEulerianArcMults H k d) : Nonempty W := by
  classical
  rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k d m).mp
      ((mem_powerEulerianArcMults_iff H k d m).mp hm) with ⟨L, _, hwalk, hLm⟩
  have hwalk' : 0 < Hypermatrix.multiArcClosedWalkCount m := by
    rw [Hypermatrix.rootedTupleWalkCount_def, hLm] at hwalk
    convert hwalk using 2
  have hpos := (isBalanced_and_sum_pos_of_multiArcClosedWalkCount_pos hwalk').2
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  cases x with
  | inl w => exact ⟨w⟩
  | inr p =>
    rcases p with ⟨⟨e, _⟩, _⟩
    induction e using Sym2.ind with
    | _ a _ => exact ⟨a⟩

/-! ### 1. Core Block Matrix `k I - J` on `Fin (k - 2)` -/

private def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

private def coreBlockMat (k : ℕ) : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ :=
  (k : ℝ) • 1 - allOnesMat (k - 2)

private noncomputable def coreBlockInv (k : ℕ) : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ :=
  (2 * (k : ℝ))⁻¹ • ((2 : ℝ) • 1 + allOnesMat (k - 2))

private lemma allOnesMat_mul_allOnesMat (n : ℕ) :
    allOnesMat n * allOnesMat n = (n : ℝ) • allOnesMat n := by
  ext i j
  simp [allOnesMat, Matrix.mul_apply]

private lemma coreBlockMat_mul_inv {k : ℕ} (hk : 3 ≤ k) :
    coreBlockMat k * coreBlockInv k = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have h2k_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  ext i j
  have hmul : ((coreBlockMat k) * ((2 : ℝ) • 1 + allOnesMat (k - 2))) i j =
      (2 * (k : ℝ)) * (1 : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ) i j := by
    have hexp : coreBlockMat k * ((2 : ℝ) • 1 + allOnesMat (k - 2)) =
        (2 * (k : ℝ)) • 1 + ((k : ℝ) - 2 - ((k - 2 : ℕ) : ℝ)) • allOnesMat (k - 2) := by
      simp only [coreBlockMat]
      rw [sub_mul, mul_add, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
        smul_mul_assoc, one_mul, allOnesMat_mul_allOnesMat, smul_smul]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hk2, sub_self, zero_smul, add_zero, Matrix.smul_apply, smul_eq_mul]
  simp only [coreBlockInv, Matrix.mul_smul, Matrix.smul_apply, hmul, smul_eq_mul]
  field_simp [h2k_ne]

private lemma coreBlockInv_mul_mat {k : ℕ} (hk : 3 ≤ k) :
    coreBlockInv k * coreBlockMat k = 1 := by
  have htr : (coreBlockMat k * coreBlockInv k)ᵀ = (1 : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ)ᵀ :=
    congrArg Matrix.transpose (coreBlockMat_mul_inv hk)
  have hs1 : (coreBlockMat k)ᵀ = coreBlockMat k := by
    ext i j; simp [coreBlockMat, allOnesMat, Matrix.one_apply, eq_comm]
  have hs2 : (coreBlockInv k)ᵀ = coreBlockInv k := by
    ext i j
    simp only [coreBlockInv, allOnesMat, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, eq_comm]
  simpa [Matrix.transpose_mul, hs1, hs2] using htr

private lemma sum_coreBlockInv {k : ℕ} (hk : 3 ≤ k) :
    (∑ t₂ : Fin (k - 2), ∑ t₁ : Fin (k - 2), coreBlockInv k t₁ t₂) = ((k : ℝ) - 2) / 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  have hcol : ∀ t₂ : Fin (k - 2),
      ∑ t₁ : Fin (k - 2), ((2 : ℝ) • (1 : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ) +
        allOnesMat (k - 2)) t₁ t₂ = (k : ℝ) := fun t₂ ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allOnesMat, Matrix.of_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ t₁ : Fin (k - 2), (1 : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ) t₁ t₂) = 1 := by
      simp [Matrix.one_apply]
    have hJ : (∑ _t₁ : Fin (k - 2), (1 : ℝ)) = ((k - 2 : ℕ) : ℝ) := by simp
    rw [h1, hJ, hk2]; ring
  simp only [coreBlockInv, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  simp_rw [hcol]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk2]
  field_simp [hk_ne]

/-- For `3 ≤ k`, `det(k I - J) = 2 * k ^ (k - 3)` on `Fin (k - 2)`. -/
theorem det_sub_allOnes_core {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) • (1 : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ) -
      Matrix.of (fun _ _ ↦ (1 : ℝ))).det = 2 * (k : ℝ) ^ (k - 3) := by
  change (coreBlockMat k).det = 2 * (k : ℝ) ^ (k - 3)
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  let B : Matrix Unit (Fin (k - 2)) ℝ := Matrix.of fun _ _ ↦ 1
  let C : Matrix (Fin (k - 2)) Unit ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ := (k : ℝ) • 1
  let Dinv : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ := (k : ℝ)⁻¹ • 1
  have hDD : D * Dinv = 1 := by
    simp [D, Dinv, smul_smul, inv_mul_cancel₀ hk_ne]
  have hDD' : Dinv * D = 1 := by
    simp [D, Dinv, smul_smul, mul_inv_cancel₀ hk_ne]
  let _ : Invertible D := ⟨Dinv, hDD', hDD⟩
  have hCB : C * B = allOnesMat (k - 2) := by
    ext i j; simp [C, B, allOnesMat, Matrix.mul_apply]
  have h1 : (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B C D).det = (coreBlockMat k).det := by
    rw [Matrix.det_fromBlocks_one₁₁, hCB]; rfl
  have h2 : (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B C D).det = 2 * (k : ℝ) ^ (k - 3) := by
    rw [Matrix.det_fromBlocks₂₂]
    have hinv : (⅟D : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ) = Dinv := rfl
    have hDdet : D.det = (k : ℝ) ^ (k - 2) := by
      simp [D]
    have hSdet : ((1 : Matrix Unit Unit ℝ) - B * ⅟D * C).det = 2 * (k : ℝ)⁻¹ := by
      have hBDC : (B * Dinv * C) () () = ((k - 2 : ℕ) : ℝ) * (k : ℝ)⁻¹ := by
        simp [B, C, Dinv, Matrix.mul_apply, mul_comm]
      rw [hinv, Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq, hBDC, hk2]
      field_simp [hk_ne]
      ring
    have hpow : (k : ℝ) ^ (k - 2) = (k : ℝ) ^ (k - 3) * (k : ℝ) := by
      rw [← pow_succ, show k - 3 + 1 = k - 2 by omega]
    rw [hDdet, hSdet, hpow]
    field_simp [hk_ne]
  exact h1.symm.trans h2

/-! ### 2. Lemma 4.5: Spanning Tree Reduction from `D` to `D*` -/

private def reducedVertEquiv {W : Type*} (H : SimpleGraph W) (k : ℕ) (r₀ : W) :
    ({ v : W // v ≠ r₀ } ⊕ (H.edgeSet × Fin (k - 2))) ≃
      { x : PowerVert H k // x ≠ Sum.inl r₀ } where
  toFun
    | Sum.inl v => ⟨Sum.inl v.1, fun h ↦ v.2 (Sum.inl.inj h)⟩
    | Sum.inr p => ⟨Sum.inr p, Sum.inr_ne_inl⟩
  invFun x := match x with
    | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v, fun h ↦ hv (congrArg Sum.inl h)⟩
    | ⟨Sum.inr p, _⟩ => Sum.inr p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨v | p, _⟩ <;> rfl

/-- Lemma 4.5 (eq. (4.6), `sp21feb.tex`:509–514): for `3 ≤ k` and any Eulerian
arc-multiplicity matrix `m ∈ 𝔇_d(H^{(k)})`, the spanning tree count `t(D)` of
`D = ofArcMult m` reduces to `t(D*)` of `D* = ofArcMult (restrictArcMult m)` via
`t(D) = t(D*) * k^(|E|(k - 3) + |V| - 1) * 2^(|E| - |V| + 1) * ∏_{e ∈ E} c(e)^(k - 2)`. -/
theorem spanningTreeCount_ofArcMult_powerEulerian {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k d : ℕ} (hk : 3 ≤ k)
    {m : PowerVert H k → PowerVert H k → ℕ} (hm : m ∈ powerEulerianArcMults H k d) :
    ((DirectedMultigraph.ofArcMult m).spanningTreeCount : ℝ) =
      ((DirectedMultigraph.ofArcMult (restrictArcMult m)).spanningTreeCount : ℝ) *
        (k : ℝ) ^ (#H.edgeFinset * (k - 3) + Fintype.card W - 1) *
        (2 : ℝ) ^ ((#H.edgeFinset : ℤ) - (Fintype.card W : ℤ) + 1) *
        ∏ e ∈ H.edgeFinset, (edgeHalfArcSum (restrictArcMult m) e) ^ (k - 2) := by
  classical
  have hneW : Nonempty W := nonempty_of_mem_powerEulerianArcMults hm
  let r₀ : W := Classical.choice hneW
  set mStar := restrictArcMult m
  have hlift : liftArcMult H k mStar = m := liftArcMult_restrictArcMult hk hm
  obtain ⟨hsupp, _⟩ := restrictArcMult_supp_and_even hk hm
  have hbalD : (DirectedMultigraph.ofArcMult m).IsBalanced := by
    rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k d m).mp
        ((mem_powerEulerianArcMults_iff H k d m).mp hm) with ⟨L, _, hwalk, hLm⟩
    have hwalk' : 0 < Hypermatrix.multiArcClosedWalkCount m := by
      rw [Hypermatrix.rootedTupleWalkCount_def, hLm] at hwalk
      convert hwalk using 2
    exact (isBalanced_and_sum_pos_of_multiArcClosedWalkCount_pos hwalk').1
  have hbalStar : (DirectedMultigraph.ofArcMult mStar).IsBalanced :=
    isBalanced_restrictArcMult_of_mem_powerEulerianArcMults hk hm
  let cNat : H.edgeSet → ℕ := fun e ↦
    Sym2.lift ⟨fun a b ↦ (mStar a b + mStar b a) / 2, fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e.1
  let c : H.edgeSet → ℝ := fun e ↦ (cNat e : ℝ)
  have hc_pos_eq : ∀ e : H.edgeSet, 0 < c e ∧ c e = edgeHalfArcSum mStar e.1 := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := H.mem_edgeSet.mp he
      have hcore1 : mStar a b + mStar b a =
          2 * m (Sum.inr (⟨s(a, b), he⟩, ⟨0, by omega⟩)) (Sum.inl a) := by
        simpa [mStar, restrictArcMult_apply] using
          (powerEulerian_core_arcMult hk hm hab ⟨0, by omega⟩).1
      have hcore2 : 1 ≤ m (Sum.inr (⟨s(a, b), he⟩, ⟨0, by omega⟩)) (Sum.inl a) :=
        (powerEulerian_core_arcMult hk hm hab ⟨0, by omega⟩).2.2
      have hc_val : cNat ⟨s(a, b), he⟩ = (mStar a b + mStar b a) / 2 := rfl
      have hc_pos : 0 < cNat ⟨s(a, b), he⟩ := by rw [hc_val]; omega
      have htwo : 2 * cNat ⟨s(a, b), he⟩ = mStar a b + mStar b a := by rw [hc_val]; omega
      refine ⟨Nat.cast_pos.mpr hc_pos, ?_⟩
      rw [edgeHalfArcSum_mk]
      have hcast : (2 : ℝ) * (cNat ⟨s(a, b), he⟩ : ℝ) = (mStar a b : ℝ) + (mStar b a : ℝ) := by
        exact_mod_cast htwo
      linarith
  rw [hbalD.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix (Sum.inl r₀),
    hbalStar.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix r₀]
  let LD := (DirectedMultigraph.ofArcMult m).outLaplacianMatrix
    (1 : (Σ p : PowerVert H k × PowerVert H k, Fin (m p.1 p.2)) → ℝ)
  let LStar := (DirectedMultigraph.ofArcMult mStar).outLaplacianMatrix
    (1 : (Σ p : W × W, Fin (mStar p.1 p.2)) → ℝ)
  change (LD.submatrix (Subtype.val : { x : PowerVert H k // x ≠ Sum.inl r₀ } → PowerVert H k)
      Subtype.val).det =
    (LStar.submatrix (Subtype.val : { v : W // v ≠ r₀ } → W) Subtype.val).det *
      (k : ℝ) ^ (#H.edgeFinset * (k - 3) + Fintype.card W - 1) *
      (2 : ℝ) ^ ((#H.edgeFinset : ℤ) - (Fintype.card W : ℤ) + 1) *
      ∏ e ∈ H.edgeFinset, (edgeHalfArcSum mStar e) ^ (k - 2)
  let eRed := reducedVertEquiv H k r₀
  let Mhat : Matrix { v : W // v ≠ r₀ } { v : W // v ≠ r₀ } ℝ :=
    Matrix.of fun i j ↦ LD (Sum.inl i.1) (Sum.inl j.1)
  let Nhat : Matrix { v : W // v ≠ r₀ } (H.edgeSet × Fin (k - 2)) ℝ :=
    Matrix.of fun i p ↦ LD (Sum.inl i.1) (Sum.inr p)
  let Phat : Matrix (H.edgeSet × Fin (k - 2)) { v : W // v ≠ r₀ } ℝ :=
    Matrix.of fun p j ↦ LD (Sum.inr p) (Sum.inl j.1)
  let Q : Matrix (H.edgeSet × Fin (k - 2)) (H.edgeSet × Fin (k - 2)) ℝ :=
    Matrix.of fun p q ↦ LD (Sum.inr p) (Sum.inr q)
  have hblocks :
      (LD.submatrix (Subtype.val : { x : PowerVert H k // x ≠ Sum.inl r₀ } → PowerVert H k)
        Subtype.val).det =
      (Matrix.fromBlocks Mhat Nhat Phat Q).det := by
    rw [← Matrix.det_reindex_self eRed.symm]
    congr 1
    ext x y
    cases x <;> cases y <;> rfl
  rw [hblocks]
  have hQ_entry : ∀ (e₁ e₂ : H.edgeSet) (t₁ t₂ : Fin (k - 2)),
      Q (e₁, t₁) (e₂, t₂) = if e₁ = e₂ then c e₁ * coreBlockMat k t₁ t₂ else 0 := by
    intro e₁ e₂ t₁ t₂
    dsimp only [Q, LD]
    rw [Matrix.of_apply, DirectedMultigraph.outLaplacianMatrix_ofArcMult]
    by_cases he : e₁ = e₂
    · subst he
      rcases e₁ with ⟨e, he_mem⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := H.mem_edgeSet.mp he_mem
        set e₀ : H.edgeSet := ⟨s(a, b), he_mem⟩
        by_cases ht : t₁ = t₂
        · subst ht
          have hout : ∑ w : PowerVert H k, (m (Sum.inr (e₀, t₁)) w : ℝ) =
              ((k : ℝ) - 1) * c e₀ := by
            rw [← Nat.cast_sum, ← hlift, sum_out_liftArcMult_inr hk mStar hab t₁,
              Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            rfl
          have hself : m (Sum.inr (e₀, t₁)) (Sum.inr (e₀, t₁)) = 0 := by
            rw [← hlift]; exact liftArcMult_self H k mStar _
          simp only [↓reduceIte, hout, hself, Nat.cast_zero, sub_zero, coreBlockMat, allOnesMat,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
            mul_one]
          ring
        · have hne_inr : (Sum.inr (e₀, t₁) : PowerVert H k) ≠ Sum.inr (e₀, t₂) :=
            fun h ↦ ht (congrArg Prod.snd (Sum.inr.inj h))
          have hoff : m (Sum.inr (e₀, t₁)) (Sum.inr (e₀, t₂)) = cNat e₀ := by
            rw [← hlift]
            exact liftArcMult_inr_of_mem H k mStar hab t₁
              ((mem_powerHyperedge_inr_iff H k e₀ _).mpr rfl) hne_inr
          simp only [↓reduceIte, hne_inr, zero_sub, hoff, coreBlockMat, allOnesMat,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ht, Matrix.of_apply,
            smul_eq_mul, mul_zero]
          ring
    · have hne_inr : (Sum.inr (e₁, t₁) : PowerVert H k) ≠ Sum.inr (e₂, t₂) :=
        fun h ↦ he (congrArg Prod.fst (Sum.inr.inj h))
      have h0 : m (Sum.inr (e₁, t₁)) (Sum.inr (e₂, t₂)) = 0 := by
        rw [← hlift]
        exact liftArcMult_inr_of_not_mem H k mStar t₁ (by simp [Ne.symm he])
      simp [he, hne_inr, h0]
  let Qinv : Matrix (H.edgeSet × Fin (k - 2)) (H.edgeSet × Fin (k - 2)) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then (c p.1)⁻¹ * coreBlockInv k p.2 q.2 else 0
  have hQQinv : Q * Qinv = 1 := by
    ext ⟨e₁, t₁⟩ ⟨e₂, t₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hQ_entry]
    dsimp only [Qinv]
    simp_rw [Matrix.of_apply]
    rw [Finset.sum_eq_single e₁]
    · by_cases he : e₁ = e₂
      · subst he
        have hc_ne : c e₁ ≠ 0 := (hc_pos_eq e₁).1.ne'
        have hsum : (∑ x : Fin (k - 2),
            c e₁ * coreBlockMat k t₁ x * ((c e₁)⁻¹ * coreBlockInv k x t₂)) =
            (coreBlockMat k * coreBlockInv k) t₁ t₂ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          field_simp [hc_ne]
        simp only [↓reduceIte, hsum, coreBlockMat_mul_inv hk, Matrix.one_apply, Prod.mk.injEq,
          true_and]
      · simp [he]
    · intro e _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ e₁) h
  have hQinvQ : Qinv * Q = 1 := by
    ext ⟨e₁, t₁⟩ ⟨e₂, t₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [Qinv]
    simp_rw [Matrix.of_apply, hQ_entry]
    rw [Finset.sum_eq_single e₁]
    · by_cases he : e₁ = e₂
      · subst he
        have hc_ne : c e₁ ≠ 0 := (hc_pos_eq e₁).1.ne'
        have hsum : (∑ x : Fin (k - 2),
            (c e₁)⁻¹ * coreBlockInv k t₁ x * (c e₁ * coreBlockMat k x t₂)) =
            (coreBlockInv k * coreBlockMat k) t₁ t₂ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          field_simp [hc_ne]
        simp only [↓reduceIte, hsum, coreBlockInv_mul_mat hk, Matrix.one_apply, Prod.mk.injEq,
          true_and]
      · simp [he]
    · intro e _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ e₁) h
  let _ : Invertible Q := ⟨Qinv, hQinvQ, hQQinv⟩
  rw [Matrix.det_fromBlocks₂₂]
  have hinvQ : (⅟Q : Matrix (H.edgeSet × Fin (k - 2)) (H.edgeSet × Fin (k - 2)) ℝ) = Qinv := rfl
  rw [hinvQ]
  have hQdet : Q.det =
      (2 : ℝ) ^ #H.edgeFinset * (k : ℝ) ^ (#H.edgeFinset * (k - 3)) *
        ∏ e ∈ H.edgeFinset, (edgeHalfArcSum mStar e) ^ (k - 2) := by
    have hre : Q = (Matrix.blockDiagonal (fun e : H.edgeSet ↦ c e • coreBlockMat k)).reindex
        (Equiv.prodComm (Fin (k - 2)) H.edgeSet) (Equiv.prodComm (Fin (k - 2)) H.edgeSet) := by
      ext ⟨e₁, t₁⟩ ⟨e₂, t₂⟩
      rw [hQ_entry, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Equiv.prodComm_apply, Matrix.blockDiagonal_apply]
      simp only [Prod.swap_prod_mk, Matrix.smul_apply, smul_eq_mul]
    rw [hre, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
    have hblk : ∀ e : H.edgeSet,
        (c e • coreBlockMat k).det =
          (2 * (k : ℝ) ^ (k - 3)) * (edgeHalfArcSum mStar e.1) ^ (k - 2) := fun e ↦ by
      rw [Matrix.det_smul, Fintype.card_fin, (hc_pos_eq e).2]
      have hd : (coreBlockMat k).det = 2 * (k : ℝ) ^ (k - 3) := det_sub_allOnes_core hk
      rw [hd]; ring
    simp_rw [hblk]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcardE : (Finset.univ : Finset H.edgeSet).card = #H.edgeFinset := by
      rw [Finset.card_univ, ← Set.toFinset_card]; rfl
    have hprodE : (∏ e : H.edgeSet, (edgeHalfArcSum mStar e.1) ^ (k - 2)) =
        ∏ e ∈ H.edgeFinset, (edgeHalfArcSum mStar e) ^ (k - 2) := by
      refine Finset.prod_bij (fun e _ ↦ e.1)
        (fun e _ ↦ H.mem_edgeFinset.mpr e.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, H.mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcardE, hprodE, mul_pow, ← pow_mul, mul_comm (k - 3) #H.edgeFinset]
  have hSchur : Mhat - Nhat * Qinv * Phat =
      ((k : ℝ) / 2) • (LStar.submatrix
        (Subtype.val : { v : W // v ≠ r₀ } → W) Subtype.val) := by
    ext i j
    have hN_val : ∀ (e : H.edgeSet) (t : Fin (k - 2)),
        Nhat i (e, t) =
          if hi : i.1 ∈ e.1 then -(mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0 := by
      intro e t
      dsimp only [Nhat, LD]
      rw [Matrix.of_apply, DirectedMultigraph.outLaplacianMatrix_ofArcMult]
      simp only [reduceCtorEq, ↓reduceIte, zero_sub]
      rw [← hlift]
      by_cases hi : i.1 ∈ e.1
      · let b := Sym2.Mem.other hi
        have hs : s(i.1, b) = e.1 := Sym2.other_spec hi
        have hab : H.Adj i.1 b := H.mem_edgeSet.mp (hs.symm ▸ e.2)
        have he_eq : e = ⟨s(i.1, b), H.mem_edgeSet.mpr hab⟩ := Subtype.ext hs.symm
        have hval : liftArcMult H k mStar (Sum.inl i.1) (Sum.inr (e, t)) = mStar i.1 b := by
          rw [he_eq]
          exact liftArcMult_inl_inr_of_adj H k mStar hab t
        simp [hi, hval, b]
      · have hval : liftArcMult H k mStar (Sum.inl i.1) (Sum.inr (e, t)) = 0 :=
          liftArcMult_inl_inr_of_not_mem H k mStar hi t
        simp [hi, hval]
    have hP_val : ∀ (e : H.edgeSet) (t : Fin (k - 2)),
        Phat (e, t) j = if j.1 ∈ e.1 then -c e else 0 := by
      intro e t
      dsimp only [Phat, LD]
      rw [Matrix.of_apply, DirectedMultigraph.outLaplacianMatrix_ofArcMult]
      simp only [reduceCtorEq, ↓reduceIte, zero_sub]
      rw [← hlift]
      rcases e with ⟨e, he_mem⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := H.mem_edgeSet.mp he_mem
        by_cases hj : j.1 ∈ s(a, b)
        · have hy : (Sum.inl j.1 : PowerVert H k) ∈ powerHyperedge H k ⟨s(a, b), he_mem⟩ :=
            (mem_powerHyperedge_inl_iff H k _ j.1).mpr hj
          have hval : liftArcMult H k mStar (Sum.inr (⟨s(a, b), he_mem⟩, t)) (Sum.inl j.1) =
              cNat ⟨s(a, b), he_mem⟩ :=
            liftArcMult_inr_of_mem H k mStar hab t hy Sum.inr_ne_inl
          simp only [hj, ↓reduceIte, hval, c]
        · have hy : (Sum.inl j.1 : PowerVert H k) ∉ powerHyperedge H k ⟨s(a, b), he_mem⟩ :=
            fun h ↦ hj ((mem_powerHyperedge_inl_iff H k _ j.1).mp h)
          have hval : liftArcMult H k mStar (Sum.inr (⟨s(a, b), he_mem⟩, t)) (Sum.inl j.1) = 0 :=
            liftArcMult_inr_of_not_mem H k mStar t hy
          simp [hj, hval]
    have hNQP : (Nhat * Qinv * Phat) i j =
        (((k : ℝ) - 2) / 2) *
          ∑ e : H.edgeSet,
            if hi : i.1 ∈ e.1 then
              (if j.1 ∈ e.1 then (mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0)
            else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hstep1 : ∀ (e : H.edgeSet) (t₂ : Fin (k - 2)),
          (Nhat * Qinv) i (e, t₂) =
            (if hi : i.1 ∈ e.1 then -(mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0) *
              (c e)⁻¹ * ∑ t₁ : Fin (k - 2), coreBlockInv k t₁ t₂ := by
        intro e t₂
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single e]
        · simp_rw [hN_val e]
          dsimp only [Qinv]
          simp only [Matrix.of_apply, ↓reduceIte, ← Finset.mul_sum, mul_assoc]
        · intro e' _ hne
          refine Finset.sum_eq_zero fun t₁ _ ↦ ?_
          dsimp only [Qinv]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ e) h
      simp_rw [hstep1, hP_val]
      have hfactor : ∀ e : H.edgeSet,
          (∑ t₂ : Fin (k - 2),
            ((if hi : i.1 ∈ e.1 then -(mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0) *
              (c e)⁻¹ * ∑ t₁ : Fin (k - 2), coreBlockInv k t₁ t₂) *
              (if j.1 ∈ e.1 then -c e else 0)) =
          (((k : ℝ) - 2) / 2) *
            if hi : i.1 ∈ e.1 then
              (if j.1 ∈ e.1 then (mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0)
            else 0 := fun e ↦ by
        have hc_ne : c e ≠ 0 := (hc_pos_eq e).1.ne'
        have hsum_inv := sum_coreBlockInv hk
        by_cases hi : i.1 ∈ e.1
        · by_cases hj : j.1 ∈ e.1
          · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
            have hpull : (∑ t₂ : Fin (k - 2),
                -(mStar i.1 (Sym2.Mem.other hi) : ℝ) * (c e)⁻¹ *
                  (∑ t₁ : Fin (k - 2), coreBlockInv k t₁ t₂) * -c e) =
                (mStar i.1 (Sym2.Mem.other hi) : ℝ) *
                  ∑ t₂ : Fin (k - 2), ∑ t₁ : Fin (k - 2), coreBlockInv k t₁ t₂ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
              field_simp [hc_ne]
            rw [hpull, hsum_inv, mul_comm]
          · simp [hi, hj]
        · simp [hi]
      simp_rw [hfactor, ← Finset.mul_sum]
    have hM_val : Mhat i j =
        (if i = j then ((k : ℝ) - 1) * ∑ v : W, (mStar i.1 v : ℝ) else 0) -
          (mStar i.1 j.1 : ℝ) := by
      dsimp only [Mhat, LD]
      rw [Matrix.of_apply, DirectedMultigraph.outLaplacianMatrix_ofArcMult]
      have hmij : m (Sum.inl i.1) (Sum.inl j.1) = mStar i.1 j.1 := by
        rw [← hlift, liftArcMult_inl_inl]
        split_ifs with hij
        · rfl
        · exact (hsupp i.1 j.1 hij).symm
      rw [hmij]
      by_cases hij_eq : i = j
      · subst hij_eq
        have hout : ∑ w : PowerVert H k, (m (Sum.inl i.1) w : ℝ) =
            ((k : ℝ) - 1) * ∑ v : W, (mStar i.1 v : ℝ) := by
          rw [← Nat.cast_sum, ← hlift, sum_out_liftArcMult_inl hk hsupp i.1,
            Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_sum]
        simp [hout]
      · have hne_inl : (Sum.inl i.1 : PowerVert H k) ≠ Sum.inl j.1 :=
          fun h ↦ hij_eq (Subtype.ext (Sum.inl.inj h))
        simp [hij_eq, hne_inl]
    dsimp only [LStar]
    rw [Matrix.sub_apply, hM_val, hNQP, Matrix.smul_apply, Matrix.submatrix_apply,
      DirectedMultigraph.outLaplacianMatrix_ofArcMult, smul_eq_mul]
    by_cases hij_eq : i = j
    · subst hij_eq
      have hself0 : mStar i.1 i.1 = 0 := hsupp i.1 i.1 (H.loopless.irrefl i.1)
      have hsum_inc : (∑ e : H.edgeSet,
          if hi : i.1 ∈ e.1 then
            (if i.1 ∈ e.1 then (mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0)
          else 0) = ∑ v : W, (mStar i.1 v : ℝ) := by
        let f : { v : W // H.Adj i.1 v } → H.edgeSet :=
          fun v ↦ ⟨s(i.1, v.1), H.mem_edgeSet.mpr v.2⟩
        have hf_inj : Function.Injective f := by
          intro v₁ v₂ h
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Subtype.ext h2
          · exact absurd h1 (H.ne_of_adj v₂.2)
        have hsub : (∑ e ∈ Finset.univ.image f,
            if hi : i.1 ∈ e.1 then
              (if i.1 ∈ e.1 then (mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0)
            else 0) =
            ∑ e : H.edgeSet,
              if hi : i.1 ∈ e.1 then
                (if i.1 ∈ e.1 then (mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0)
              else 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
          by_cases hi : i.1 ∈ e.1
          · exfalso
            let v := Sym2.Mem.other hi
            have hs : s(i.1, v) = e.1 := Sym2.other_spec hi
            have hadj : H.Adj i.1 v := H.mem_edgeSet.mp (hs.symm ▸ e.2)
            exact he (Finset.mem_image.mpr ⟨⟨v, hadj⟩, Finset.mem_univ _, Subtype.ext hs⟩)
          · simp [hi]
        rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
        have hterm : ∀ v : { v : W // H.Adj i.1 v },
            (if hi : i.1 ∈ (f v).1 then
              (if i.1 ∈ (f v).1 then (mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0)
            else 0) = (mStar i.1 v.1 : ℝ) := fun ⟨v, hv⟩ ↦ by
          have hi : i.1 ∈ (f ⟨v, hv⟩).1 := Sym2.mem_mk_left i.1 v
          simp only [hi, ↓reduceDIte, ↓reduceIte]
          change (mStar i.1 (Sym2.Mem.other (Sym2.mem_mk_left i.1 v)) : ℝ) = _
          rw [sym2_other_mk_left]
        simp_rw [hterm]
        rw [← Finset.sum_subtype (Finset.univ.filter fun v : W ↦ H.Adj i.1 v)
          (fun _ ↦ by simp) (fun v ↦ (mStar i.1 v : ℝ))]
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        have h0 : mStar i.1 v = 0 := hsupp i.1 v (by simpa using hv)
        simp [h0]
      rw [hsum_inc]
      simp only [↓reduceIte, hself0, Nat.cast_zero, sub_zero]
      ring
    · have hne_val : i.1 ≠ j.1 := fun h ↦ hij_eq (Subtype.ext h)
      by_cases hadj : H.Adj i.1 j.1
      · let e₀ : H.edgeSet := ⟨s(i.1, j.1), H.mem_edgeSet.mpr hadj⟩
        have hsum_pair : (∑ e : H.edgeSet,
            if hi : i.1 ∈ e.1 then
              (if j.1 ∈ e.1 then (mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0)
            else 0) = (mStar i.1 j.1 : ℝ) := by
          rw [Finset.sum_eq_single e₀]
          · have hi : i.1 ∈ e₀.1 := Sym2.mem_mk_left i.1 j.1
            have hj : j.1 ∈ e₀.1 := Sym2.mem_mk_right i.1 j.1
            simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
            change (mStar i.1 (Sym2.Mem.other (Sym2.mem_mk_left i.1 j.1)) : ℝ) = _
            rw [sym2_other_mk_left]
          · intro e _ hne_e
            by_cases hi : i.1 ∈ e.1
            · by_cases hj : j.1 ∈ e.1
              · exfalso
                apply hne_e
                apply Subtype.ext
                rcases e with ⟨e₁, _⟩
                induction e₁ using Sym2.ind with
                | _ a b =>
                  simp only [Sym2.mem_iff] at hi hj
                  change s(a, b) = s(i.1, j.1)
                  rcases hi with hia | hib <;> rcases hj with hja | hjb
                  · exact absurd (hia.trans hja.symm) hne_val
                  · rw [← hia, ← hjb]
                  · rw [← hib, ← hja, Sym2.eq_swap]
                  · exact absurd (hib.trans hjb.symm) hne_val
              · simp [hi, hj]
            · simp [hi]
          · intro h; exact absurd (Finset.mem_univ e₀) h
        rw [hsum_pair]
        simp only [hij_eq, hne_val, ↓reduceIte, zero_sub]
        ring
      · have h0_m : mStar i.1 j.1 = 0 := hsupp i.1 j.1 hadj
        have hsum_0 : (∑ e : H.edgeSet,
            if hi : i.1 ∈ e.1 then
              (if j.1 ∈ e.1 then (mStar i.1 (Sym2.Mem.other hi) : ℝ) else 0)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases hi : i.1 ∈ e.1
          · by_cases hj : j.1 ∈ e.1
            · exfalso
              apply hadj
              have heq : e.1 = s(i.1, j.1) := by
                rcases e with ⟨e₁, _⟩
                induction e₁ using Sym2.ind with
                | _ a b =>
                  simp only [Sym2.mem_iff] at hi hj
                  change s(a, b) = s(i.1, j.1)
                  rcases hi with hia | hib <;> rcases hj with hja | hjb
                  · exact absurd (hia.trans hja.symm) hne_val
                  · rw [← hia, ← hjb]
                  · rw [← hib, ← hja, Sym2.eq_swap]
                  · exact absurd (hib.trans hjb.symm) hne_val
              exact H.mem_edgeSet.mp (heq ▸ e.2)
            · simp [hi, hj]
          · simp [hi]
        rw [hsum_0, h0_m]
        simp [hij_eq, hne_val]
  rw [hQdet, hSchur, Matrix.det_smul]
  have hcard_red : Fintype.card { v : W // v ≠ r₀ } = Fintype.card W - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcard_red, div_pow]
  set TStar := (LStar.submatrix (Subtype.val : { v : W // v ≠ r₀ } → W) Subtype.val).det
  set P := ∏ e ∈ H.edgeFinset, (edgeHalfArcSum mStar e) ^ (k - 2)
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hk_comb : (k : ℝ) ^ (#H.edgeFinset * (k - 3)) * (k : ℝ) ^ (Fintype.card W - 1) =
      (k : ℝ) ^ (#H.edgeFinset * (k - 3) + Fintype.card W - 1) := by
    rw [← pow_add]
    congr 1; omega
  have h2_ne : (2 : ℝ) ^ (Fintype.card W - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2_comb : (2 : ℝ) ^ #H.edgeFinset / (2 : ℝ) ^ (Fintype.card W - 1) =
      (2 : ℝ) ^ ((#H.edgeFinset : ℤ) - (Fintype.card W : ℤ) + 1) := by
    rw [← zpow_natCast (2 : ℝ) #H.edgeFinset,
      ← zpow_natCast (2 : ℝ) (Fintype.card W - 1),
      ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  calc
    ((2 : ℝ) ^ #H.edgeFinset * (k : ℝ) ^ (#H.edgeFinset * (k - 3)) * P) *
        ((k : ℝ) ^ (Fintype.card W - 1) / (2 : ℝ) ^ (Fintype.card W - 1) * TStar)
        = TStar * ((k : ℝ) ^ (#H.edgeFinset * (k - 3)) * (k : ℝ) ^ (Fintype.card W - 1)) *
            ((2 : ℝ) ^ #H.edgeFinset / (2 : ℝ) ^ (Fintype.card W - 1)) * P := by ring
    _ = TStar * (k : ℝ) ^ (#H.edgeFinset * (k - 3) + Fintype.card W - 1) *
          (2 : ℝ) ^ ((#H.edgeFinset : ℤ) - (Fintype.card W : ℤ) + 1) * P := by
        rw [hk_comb, h2_comb]

end Papers.arxiv_2302_10496
