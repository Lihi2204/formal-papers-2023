module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v1), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.PEPSStringBondUniqueness

/-!
# 2D PEPS Parent Hamiltonian Ground-State Uniqueness (Theorem 2)

This module completes the second part of **Theorem 2** (`cor:generic_L_PEPS`, lines 522–528 of
`ReviewVersionQuantumfinal.tex`) in Yifan Jia and Ángela Capel,
*A generic quantum Wielandt's inequality* (`arXiv:2301.08241v1`), proving under standard Lean
axioms that for physical dimension `4 ≤ g`, bond dimension `1 ≤ n`, injectivity scale
`L ≥ 2 * Nat.clog (Nat.sqrt g) n`, and periodic torus dimensions `M₁, M₂ ≥ max 1 L + 1`, the
translation-invariant 2D PEPS state `pepsZModTorusVec2D A` is almost surely nonzero and the unique
zero-energy ground state of the `(max 1 L + 1) × (max 1 L + 1)`-local parent Hamiltonian
`pepsParentHamiltonian2D A`:

- `borderedPatchMatrix`, `borderedPatchMatrix_det_eq_zero_iff`: bordered `(r + 1) × (r + 1)`
  patch-minor determinant characterization of membership in `LinearMap.range (pepsSquareGamma2D A)`.
- `torusStateCoordPoly`, `borderedPatchPolyMatrix`: multivariate polynomial encodings of torus
  PEPS coordinates and bordered patch-minor determinants.
- `generic_pepsParentHamiltonian2D_unique_ground_state` and
  `generic_pepsParentHamiltonian2D_unique_ground_state_of_two_le`: Zariski-open propagation from
  the deterministic string-bond witness (`stringBond_unique_ground_state`), showing that the
  failure locus has Lebesgue measure zero.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

open MeasureTheory

section GenericPEPSUniqueness

/-- Bordered `(r + 1) × (r + 1)` matrix (`r = Fintype.card (PEPS2DBdryIdx n L L)`) testing
whether a patch vector `v : (Fin L × Fin L → Fin g) → ℂ` belongs to
`LinearMap.range (pepsSquareGamma2D (L := L) A)` at row `α` relative to invertible minor
`pepsSquareMinorMatrix A cols`. -/
def borderedPatchMatrix {g n L : ℕ} (A : PEPS2DTensor g n)
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g))
    (v : (Fin L × Fin L → Fin g) → ℂ) (α : Fin L × Fin L → Fin g) :
    Matrix (PEPS2DBdryIdx n L L ⊕ Unit) (PEPS2DBdryIdx n L L ⊕ Unit) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl b₁, Sum.inl b₂ => pepsSquareContract A b₂ (cols b₁)
    | Sum.inl b₁, Sum.inr () => v (cols b₁)
    | Sum.inr (), Sum.inl b₂ => pepsSquareContract A b₂ α
    | Sum.inr (), Sum.inr () => v α

/-- When `(pepsSquareMinorMatrix A cols).det ≠ 0`, a patch vector `v` lies in
`LinearMap.range (pepsSquareGamma2D A)` iff `(borderedPatchMatrix A cols v α).det = 0` for all
`α`. -/
theorem borderedPatchMatrix_det_eq_zero_iff {g n L : ℕ}
    [DecidableEq (PEPS2DBdryIdx n L L)] {A : PEPS2DTensor g n}
    {cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g)}
    (hdet : (pepsSquareMinorMatrix A cols).det ≠ 0)
    (v : (Fin L × Fin L → Fin g) → ℂ) :
    v ∈ LinearMap.range (pepsSquareGamma2D (L := L) A) ↔
      ∀ α : Fin L × Fin L → Fin g, (borderedPatchMatrix A cols v α).det = 0 := by
  classical
  constructor
  · rintro ⟨X, rfl⟩ α
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨Sum.elim X (fun _ ↦ (-1 : ℂ)), ?_, ?_⟩
    · intro h0
      have h1 := congr_fun h0 (Sum.inr ())
      simp at h1
    · ext r
      rcases r with b₁ | ⟨⟩
      · simp [borderedPatchMatrix, Matrix.mulVec, dotProduct, pepsSquareGamma2D_apply, mul_comm]
      · simp [borderedPatchMatrix, Matrix.mulVec, dotProduct, pepsSquareGamma2D_apply, mul_comm]
  · intro hall
    let M : Matrix (PEPS2DBdryIdx n L L) (PEPS2DBdryIdx n L L) ℂ := pepsSquareMinorMatrix A cols
    let X : PEPS2DBdryIdx n L L → ℂ := M⁻¹.mulVec (fun b₁ ↦ v (cols b₁))
    have hMX : M.mulVec X = fun b₁ ↦ v (cols b₁) := by
      dsimp [X]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (Ne.isUnit hdet), Matrix.one_mulVec]
    have hM_inj : Function.Injective M.mulVec := by
      intro x₁ x₂ h
      have h0 : M.mulVec (x₁ - x₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
      by_contra hne
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x₁ - x₂, sub_ne_zero.mpr hne, h0⟩)
    refine ⟨X, funext fun α ↦ ?_⟩
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hall α)
    have hwr_ne : w (Sum.inr ()) ≠ 0 := by
      intro hwr0
      have hwl0 : (fun b ↦ w (Sum.inl b)) = 0 := by
        apply hM_inj
        ext b₁
        have hrow := congr_fun hw0 (Sum.inl b₁)
        simp only [borderedPatchMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_unique, Matrix.of_apply, Pi.zero_apply, hwr0, mul_zero, add_zero] at hrow
        simpa [M, pepsSquareMinorMatrix_apply, Matrix.mulVec, dotProduct] using hrow
      apply hw_ne
      funext r
      rcases r with b | ⟨⟩
      · exact congr_fun hwl0 b
      · exact hwr0
    let c : ℂ := -(w (Sum.inr ()))⁻¹
    have hwl_eq_X : (fun b ↦ c * w (Sum.inl b)) = X := by
      apply hM_inj
      rw [hMX]
      ext b₁
      have hrow := congr_fun hw0 (Sum.inl b₁)
      simp only [borderedPatchMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.of_apply, Pi.zero_apply] at hrow
      have hrow' := congr_arg (fun z : ℂ ↦ c * z) hrow
      dsimp [c] at hrow'
      rw [mul_add, mul_zero, Finset.mul_sum] at hrow'
      have hlast : -(w (Sum.inr ()))⁻¹ * (v (cols b₁) * w (Sum.inr ())) = -v (cols b₁) := by
        field_simp [hwr_ne]
      rw [hlast] at hrow'
      have hsum :
          (∑ b₂, -(w (Sum.inr ()))⁻¹ * (pepsSquareContract A b₂ (cols b₁) * w (Sum.inl b₂))) =
            M.mulVec (fun b ↦ -(w (Sum.inr ()))⁻¹ * w (Sum.inl b)) b₁ := by
        simp only [M, pepsSquareMinorMatrix_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b₂ _ ↦ by ring
      rw [hsum] at hrow'
      have hsub := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hrow')
      simpa [c] using hsub
    have hrow_r := congr_fun hw0 (Sum.inr ())
    simp only [borderedPatchMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.of_apply, Pi.zero_apply] at hrow_r
    have hrow_r' := congr_arg (fun z : ℂ ↦ c * z) hrow_r
    dsimp [c] at hrow_r'
    rw [mul_add, mul_zero, Finset.mul_sum] at hrow_r'
    have hlast_r : -(w (Sum.inr ()))⁻¹ * (v α * w (Sum.inr ())) = -v α := by
      field_simp [hwr_ne]
    rw [hlast_r] at hrow_r'
    have hsum_r : (∑ b₂, -(w (Sum.inr ()))⁻¹ * (pepsSquareContract A b₂ α * w (Sum.inl b₂))) =
        pepsSquareGamma2D (L := L) A X α := by
      rw [pepsSquareGamma2D_apply]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      have hb₂ := congr_fun hwl_eq_X b₂
      dsimp [c] at hb₂
      rw [← hb₂]; ring
    rw [hsum_r] at hrow_r'
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hrow_r')

/-- Multivariate polynomial representing `(pepsZModTorusVec2D A).ofLp σ`. -/
def torusStateCoordPoly {g n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (σ : ZMod M₁ × ZMod M₂ → Fin g) :
    MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ :=
  ∑ h : ZMod M₁ × ZMod M₂ → Fin n, ∑ v : ZMod M₁ × ZMod M₂ → Fin n,
    ∏ i : ZMod M₁, ∏ j : ZMod M₂,
      MvPolynomial.X (σ (i, j), h (i, j), h (i, j + 1), v (i, j), v (i + 1, j))

theorem aeval_torusStateCoordPoly {g n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (A : PEPS2DTensor g n) :
    MvPolynomial.aeval (peps2DCoordEquiv g n A) (torusStateCoordPoly σ) =
      (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A).ofLp σ := by
  let φ : MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (peps2DCoordEquiv g n A)
  change φ (torusStateCoordPoly σ) = _
  rw [pepsZModTorusVec2D_apply]
  dsimp [torusStateCoordPoly]
  simp [φ, map_sum, map_prod, peps2DCoordEquiv_apply]

/-- Polynomial bordered patch matrix on `MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ`. -/
def borderedPatchPolyMatrix {g n L : ℕ}
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g))
    (v : (Fin L × Fin L → Fin g) → MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ)
    (α : Fin L × Fin L → Fin g) :
    Matrix (PEPS2DBdryIdx n L L ⊕ Unit) (PEPS2DBdryIdx n L L ⊕ Unit)
      (MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ) :=
  let entry (b : PEPS2DBdryIdx n L L) (β : Fin L × Fin L → Fin g) :
      MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ :=
    ∑ h : Fin L × Fin (L + 1) → Fin n, ∑ v' : Fin (L + 1) × Fin L → Fin n,
      if (∀ i : Fin L, h (i, 0) = b.1 i ∧ h (i, Fin.last L) = b.2.1 i) ∧
         (∀ j : Fin L, v' (0, j) = b.2.2.1 j ∧ v' (Fin.last L, j) = b.2.2.2 j) then
        ∏ i : Fin L, ∏ j : Fin L,
          MvPolynomial.X (β (i, j), h (i, j.castSucc), h (i, j.succ),
            v' (i.castSucc, j), v' (i.succ, j))
      else 0
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl b₁, Sum.inl b₂ => entry b₂ (cols b₁)
    | Sum.inl b₁, Sum.inr () => v (cols b₁)
    | Sum.inr (), Sum.inl b₂ => entry b₂ α
    | Sum.inr (), Sum.inr () => v α

theorem aeval_borderedPatchPolyMatrix_det {g n L : ℕ} [DecidableEq (PEPS2DBdryIdx n L L)]
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g))
    (v : (Fin L × Fin L → Fin g) → MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ)
    (α : Fin L × Fin L → Fin g) (A : PEPS2DTensor g n) :
    MvPolynomial.aeval (peps2DCoordEquiv g n A) (borderedPatchPolyMatrix cols v α).det =
      (borderedPatchMatrix A cols
        (fun β ↦ MvPolynomial.aeval (peps2DCoordEquiv g n A) (v β)) α).det := by
  classical
  let φ : MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (peps2DCoordEquiv g n A)
  change φ (borderedPatchPolyMatrix cols v α).det = _
  rw [AlgHom.map_det]
  congr 1
  ext r c
  rcases r with b₁ | ⟨⟩ <;> rcases c with b₂ | ⟨⟩
  · simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, borderedPatchPolyMatrix,
      borderedPatchMatrix, Matrix.of_apply, pepsSquareContract_def, pepsRectContract_def, map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
    split_ifs <;> simp [φ, map_prod, peps2DCoordEquiv_apply]
  · simp [φ, borderedPatchPolyMatrix, borderedPatchMatrix]
  · simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, borderedPatchPolyMatrix,
      borderedPatchMatrix, Matrix.of_apply, pepsSquareContract_def, pepsRectContract_def, map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
    split_ifs <;> simp [φ, map_prod, peps2DCoordEquiv_apply]
  · simp [φ, borderedPatchPolyMatrix, borderedPatchMatrix]

/-- If `f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)` has `Module.finrank ℂ (LinearMap.ker f) ≤ 1`, then its
matrix `LinearMap.toMatrix' f` admits an invertible `(Fintype.card ι - 1) × (Fintype.card ι - 1)`
submatrix. -/
private lemma exists_submatrix_det_ne_zero_of_finrank_ker_le_one
    {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hker : Module.finrank ℂ (LinearMap.ker f) ≤ 1) :
    ∃ (rIdx : Fin (Fintype.card ι - 1) → κ) (cIdx : Fin (Fintype.card ι - 1) → ι),
      (Matrix.submatrix (LinearMap.toMatrix' f) rIdx cIdx).det ≠ 0 := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let k : ℕ := Fintype.card ι - 1
  have hrk_add := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card] at hrk_add
  have hrk : k ≤ Module.finrank ℂ (LinearMap.range f) := by omega
  let M : Matrix κ ι ℂ := LinearMap.toMatrix' f
  have hM_rank : k ≤ M.rank := by
    have hmul : LinearMap.range M.mulVecLin = LinearMap.range f := by
      ext y; simp [M, LinearMap.toMatrix'_mulVec]
    rw [Matrix.rank, hmul]; exact hrk
  rw [Matrix.rank_eq_finrank_span_cols] at hM_rank
  obtain ⟨s, hs_sub, hsp, hli⟩ := exists_linearIndependent ℂ (Set.range M.col)
  have _ : Finite s := ((Set.finite_range M.col).subset hs_sub).to_subtype
  let instFintypeS : Fintype s := Fintype.ofFinite s
  have hfin_s : Module.finrank ℂ (Submodule.span ℂ (Set.range ((↑) : s → κ → ℂ))) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range M.col)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsp]
  rw [finrank_span_eq_card hli] at hfin_s
  have hcard_eq : @Fintype.card { x // x ∈ s } _ = @Fintype.card s instFintypeS :=
    @Fintype.card_congr _ _ _ instFintypeS (Equiv.refl _)
  have hk_le_s : k ≤ @Fintype.card s instFintypeS := by omega
  let emb : Fin k ↪ s :=
    (Fin.castLEEmb hk_le_s).trans (@Fintype.equivFin s instFintypeS).symm.toEmbedding
  choose cIdx hcIdx using fun j : Fin k ↦ hs_sub (emb j).2
  let M₁ : Matrix κ (Fin k) ℂ := Matrix.of fun r (j : Fin k) ↦ M r (cIdx j)
  have hM₁_inj : Function.Injective M₁.mulVec := by
    intro x₁ x₂ hx
    have hx0 : M₁.mulVec (x₁ - x₂) = 0 := by rw [Matrix.mulVec_sub, hx, sub_self]
    have hlin : ∑ j : Fin k, (x₁ - x₂) j • ((emb j : s) : κ → ℂ) = 0 := by
      ext r
      have hr := congr_fun hx0 r
      simp only [M₁, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hr
      have hcol_r : ∀ j : Fin k, M r (cIdx j) = (emb j : s).1 r := fun j ↦
        congr_fun (hcIdx j) r
      simp_rw [hcol_r] at hr
      simpa [mul_comm] using hr
    have hli_emb := hli.comp emb emb.injective
    exact funext fun j ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_emb (x₁ - x₂) hlin j)
  obtain ⟨rIdx, hdet⟩ := exists_row_submatrix_det_ne_zero_of_mulVec_injective hM₁_inj
  refine ⟨rIdx, cIdx, ?_⟩
  have hsub_eq : Matrix.submatrix (LinearMap.toMatrix' f) rIdx cIdx =
      Matrix.submatrix M₁ rIdx id := by
    ext k₁ k₂; rfl
  rw [hsub_eq]
  exact hdet

/-- Converse rank bound: if `LinearMap.toMatrix' f` has an invertible
`(Fintype.card ι - 1) × (Fintype.card ι - 1)` submatrix, then
`Module.finrank ℂ (LinearMap.ker f) ≤ 1`. -/
private lemma finrank_ker_le_one_of_submatrix_det_ne_zero
    {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    {rIdx : Fin (Fintype.card ι - 1) → κ} {cIdx : Fin (Fintype.card ι - 1) → ι}
    (hdet : (Matrix.submatrix (LinearMap.toMatrix' f) rIdx cIdx).det ≠ 0) :
    Module.finrank ℂ (LinearMap.ker f) ≤ 1 := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let k : ℕ := Fintype.card ι - 1
  let N : Matrix (Fin k) (Fin k) ℂ := Matrix.submatrix (LinearMap.toMatrix' f) rIdx cIdx
  have hN_inj : Function.Injective N.mulVec := by
    intro x₁ x₂ hx
    have hx0 : N.mulVec (x₁ - x₂) = 0 := by rw [Matrix.mulVec_sub, hx, sub_self]
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x₁ - x₂, sub_ne_zero.mpr hne, hx0⟩)
  let lift : (Fin k → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun x i ↦ ∑ j : Fin k, if cIdx j = i then x j else 0
      map_add' := fun x y ↦ funext fun i ↦ by
        dsimp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      map_smul' := fun c x ↦ funext fun i ↦ by simp [Finset.mul_sum, mul_ite] }
  let g : (Fin k → ℂ) →ₗ[ℂ] LinearMap.range f := f.rangeRestrict.comp lift
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ hx
    have hx_val : f (lift x₁) = f (lift x₂) := congr_arg Subtype.val hx
    apply hN_inj
    ext a
    have ha := congr_fun hx_val (rIdx a)
    rw [← LinearMap.toMatrix'_mulVec f (lift x₁),
      ← LinearMap.toMatrix'_mulVec f (lift x₂)] at ha
    simp only [N, Matrix.submatrix_apply, Matrix.mulVec, dotProduct, lift, LinearMap.coe_mk,
      AddHom.coe_mk] at ha ⊢
    have hsum : ∀ x : Fin k → ℂ,
        (∑ i : ι, LinearMap.toMatrix' f (rIdx a) i *
          ∑ j : Fin k, if cIdx j = i then x j else 0) =
        ∑ j : Fin k, LinearMap.toMatrix' f (rIdx a) (cIdx j) * x j := by
      intro x
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (cIdx j) (fun i _ hi ↦ by simp [Ne.symm hi])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp
    rwa [hsum x₁, hsum x₂] at ha
  have hle_range : k ≤ Module.finrank ℂ (LinearMap.range f) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hg_inj
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have hrk_add := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card] at hrk_add
  omega

private lemma borderedPatchMatrix_updateCol {g n L : ℕ}
    [DecidableEq (PEPS2DBdryIdx n L L)] (A : PEPS2DTensor g n)
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g))
    (v : (Fin L × Fin L → Fin g) → ℂ) (α : Fin L × Fin L → Fin g) :
    borderedPatchMatrix A cols v α =
      (borderedPatchMatrix A cols 0 α).updateCol (Sum.inr ())
        (Sum.elim (fun b₁ ↦ v (cols b₁)) (fun _ ↦ v α)) := by
  ext r c
  rcases r with b₁ | ⟨⟩ <;> rcases c with b₂ | ⟨⟩ <;>
    simp [borderedPatchMatrix]

private lemma borderedPatchMatrix_det_add {g n L : ℕ}
    [DecidableEq (PEPS2DBdryIdx n L L)] (A : PEPS2DTensor g n)
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g))
    (v₁ v₂ : (Fin L × Fin L → Fin g) → ℂ) (α : Fin L × Fin L → Fin g) :
    (borderedPatchMatrix A cols (v₁ + v₂) α).det =
      (borderedPatchMatrix A cols v₁ α).det + (borderedPatchMatrix A cols v₂ α).det := by
  have hcol :
      (Sum.elim (fun b₁ ↦ (v₁ + v₂) (cols b₁)) (fun _ ↦ (v₁ + v₂) α) :
        PEPS2DBdryIdx n L L ⊕ Unit → ℂ) =
      Sum.elim (fun b₁ ↦ v₁ (cols b₁)) (fun _ ↦ v₁ α) +
        Sum.elim (fun b₁ ↦ v₂ (cols b₁)) (fun _ ↦ v₂ α) := by
    ext r; rcases r with b₁ | ⟨⟩ <;> rfl
  rw [borderedPatchMatrix_updateCol, hcol, Matrix.det_updateCol_add,
    ← borderedPatchMatrix_updateCol, ← borderedPatchMatrix_updateCol]

private lemma borderedPatchMatrix_det_smul {g n L : ℕ}
    [DecidableEq (PEPS2DBdryIdx n L L)] (A : PEPS2DTensor g n)
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g))
    (c : ℂ) (v : (Fin L × Fin L → Fin g) → ℂ) (α : Fin L × Fin L → Fin g) :
    (borderedPatchMatrix A cols (c • v) α).det =
      c * (borderedPatchMatrix A cols v α).det := by
  have hcol :
      (Sum.elim (fun b₁ ↦ (c • v) (cols b₁)) (fun _ ↦ (c • v) α) :
        PEPS2DBdryIdx n L L ⊕ Unit → ℂ) =
      c • Sum.elim (fun b₁ ↦ v (cols b₁)) (fun _ ↦ v α) := by
    ext r; rcases r with b₁ | ⟨⟩ <;> rfl
  rw [borderedPatchMatrix_updateCol, hcol, Matrix.det_updateCol_smul,
    ← borderedPatchMatrix_updateCol]

private def pepsParentHamiltonianSysMap {g n L' M₁ M₂ : ℕ}
    [DecidableEq (PEPS2DBdryIdx n L' L')]
    (cols : PEPS2DBdryIdx n L' L' → (Fin L' × Fin L' → Fin g))
    (A : PEPS2DTensor g n) :
    ((ZMod M₁ × ZMod M₂ → Fin g) → ℂ) →ₗ[ℂ]
      ((ZMod M₁ × ZMod M₂) × (ZMod M₁ × ZMod M₂ → Fin g) × (Fin L' × Fin L' → Fin g) → ℂ) where
  toFun φ q :=
    (borderedPatchMatrix A cols (fun β ↦ φ (patchUpdate2D (L := L') q.1.1 q.1.2 q.2.1 β))
      q.2.2).det
  map_add' φ₁ φ₂ := funext fun ⟨⟨x, y⟩, σ, α⟩ ↦
    borderedPatchMatrix_det_add A cols
      (fun β ↦ φ₁ (patchUpdate2D (L := L') x y σ β))
      (fun β ↦ φ₂ (patchUpdate2D (L := L') x y σ β)) α
  map_smul' c φ := funext fun ⟨⟨x, y⟩, σ, α⟩ ↦
    borderedPatchMatrix_det_smul A cols c
      (fun β ↦ φ (patchUpdate2D (L := L') x y σ β)) α

private def pepsParentHamiltonianSysPolyMatrix {g n L' M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    [DecidableEq (PEPS2DBdryIdx n L' L')]
    (cols : PEPS2DBdryIdx n L' L' → (Fin L' × Fin L' → Fin g)) :
    Matrix ((ZMod M₁ × ZMod M₂) × (ZMod M₁ × ZMod M₂ → Fin g) × (Fin L' × Fin L' → Fin g))
      (ZMod M₁ × ZMod M₂ → Fin g)
      (MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ) :=
  Matrix.of fun q τ ↦
    (borderedPatchPolyMatrix cols
      (fun β ↦ if patchUpdate2D (L := L') q.1.1 q.1.2 q.2.1 β = τ then 1 else 0) q.2.2).det

/-- Parent Hamiltonian ground-state uniqueness (`cor:generic_L_PEPS` in `arXiv:2301.08241v1`):
for physical dimension `4 ≤ g`, bond dimension `1 ≤ n`, injectivity scale
`L ≥ 2 * Nat.clog (Nat.sqrt g) n`, and periodic torus dimensions `M₁, M₂ ≥ max 1 L + 1`, the set
of 2D PEPS tensors `A : PEPS2DTensor g n` for which `pepsZModTorusVec2D A` fails to be the unique
zero-energy ground state of `pepsParentHamiltonian2D (L := max 1 L + 1) A` has Lebesgue measure
zero. -/
theorem generic_pepsParentHamiltonian2D_unique_ground_state {g n L M₁ M₂ : ℕ}
    (hg : 4 ≤ g) (hn : 1 ≤ n) (hL : 2 * Nat.clog (Nat.sqrt g) n ≤ L)
    (hM₁ : max 1 L + 1 ≤ M₁) (hM₂ : max 1 L + 1 ≤ M₂) :
    let L' : ℕ := max 1 L + 1
    have : NeZero M₁ := ⟨by omega⟩
    have : NeZero M₂ := ⟨by omega⟩
    volume {A : PEPS2DTensor g n |
      ¬ (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A ≠ 0 ∧
        LinearMap.ker (pepsParentHamiltonian2D (L := L') A) =
          Submodule.span ℂ {pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A})} = 0 := by
  classical
  intro L' _ _
  set d := Nat.sqrt g
  have hd2 : 2 ≤ d := Nat.le_sqrt.mpr (by omega)
  have hdsq : d ^ 2 ≤ g := by simpa [sq] using Nat.sqrt_le g
  have hg1 : 1 ≤ g := by omega
  let L₀ : ℕ := max 1 L
  have hL₀1 : 1 ≤ L₀ := le_max_left 1 L
  have hL₀_clog : 2 * Nat.clog d n ≤ L₀ := le_trans hL (le_max_right 1 L)
  obtain ⟨B, hBL₀⟩ := exists_spanning_tuple_of_ge hd2 hn hL₀_clog
  have hBL' : wordSpan B L' = ⊤ := wordSpan_eq_top_of_ge hL₀1 hBL₀ (by omega)
  let A₀ : PEPS2DTensor g n := stringBondTensor2D B B
  have hA₀_inj : Function.Injective (pepsSquareGamma2D (L := L') A₀) :=
    injective_pepsSquareGamma2D_stringBond hdsq hBL' hBL'
  obtain ⟨hψ₀_ne, hker₀⟩ := stringBond_unique_ground_state (M₁ := M₁) (M₂ := M₂)
    hn hL₀1 (by omega) (by omega) hdsq hBL₀
  have hψ₀_ne' : ∃ σ₀ : ZMod M₁ × ZMod M₂ → Fin g,
      (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀).ofLp σ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hψ₀_ne
    ext σ₀
    exact hall σ₀
  obtain ⟨σ₀, hσ₀_ne⟩ := hψ₀_ne'
  let M₀ : Matrix (Fin L' × Fin L' → Fin g) (PEPS2DBdryIdx n L' L') ℂ :=
    Matrix.of fun α b ↦ pepsSquareContract A₀ b α
  have hM₀_inj : Function.Injective M₀.mulVec := by
    intro X₁ X₂ hX
    exact hA₀_inj (funext fun α ↦ by
      simpa [M₀, pepsSquareGamma2D_apply, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hX α)
  obtain ⟨cols, hdet₀⟩ := exists_row_submatrix_det_ne_zero_of_mulVec_injective hM₀_inj
  have hdet₀' : (pepsSquareMinorMatrix A₀ cols).det ≠ 0 := hdet₀
  have hker_sysA₀ :
      Module.finrank ℂ (LinearMap.ker (pepsParentHamiltonianSysMap (M₁ := M₁) (M₂ := M₂) cols A₀)) ≤
        1 := by
    let eKer : LinearMap.ker (pepsParentHamiltonianSysMap (M₁ := M₁) (M₂ := M₂) cols A₀) ≃ₗ[ℂ]
        LinearMap.ker (pepsParentHamiltonian2D (L := L') A₀) :=
      { toFun := fun φ ↦ ⟨WithLp.toLp 2 φ.1, by
          rw [LinearMap.mem_ker,
            pepsParentHamiltonian2D_apply_eq_zero_iff hg1 (by omega) (by omega)]
          intro x y σ
          rw [borderedPatchMatrix_det_eq_zero_iff hdet₀']
          intro α
          exact congr_fun φ.2 ((x, y), σ, α)⟩
        invFun := fun ψ ↦ ⟨ψ.1.ofLp, by
          ext ⟨⟨x, y⟩, σ, α⟩
          have hmem :=
            (pepsParentHamiltonian2D_apply_eq_zero_iff hg1 (by omega) (by omega) A₀ ψ.1).mp
              ψ.2 x y σ
          exact ((borderedPatchMatrix_det_eq_zero_iff hdet₀' _).mp hmem) α⟩
        left_inv := fun φ ↦ Subtype.ext rfl
        right_inv := fun ψ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [LinearEquiv.finrank_eq eKer, hker₀, finrank_span_singleton hψ₀_ne]
  obtain ⟨rIdx, cIdx, hsub_det₀⟩ :=
    exists_submatrix_det_ne_zero_of_finrank_ker_le_one
      (pepsParentHamiltonianSysMap (M₁ := M₁) (M₂ := M₂) cols A₀) hker_sysA₀
  let subMinorPoly : MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ :=
    (Matrix.submatrix (pepsParentHamiltonianSysPolyMatrix (M₁ := M₁) (M₂ := M₂) cols)
      rIdx cIdx).det
  have haeval_sub : ∀ A : PEPS2DTensor g n,
      MvPolynomial.aeval (peps2DCoordEquiv g n A) subMinorPoly =
        (Matrix.submatrix
          (LinearMap.toMatrix' (pepsParentHamiltonianSysMap (M₁ := M₁) (M₂ := M₂) cols A))
          rIdx cIdx).det := by
    intro A
    let φ : MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval (peps2DCoordEquiv g n A)
    change φ subMinorPoly = _
    dsimp [subMinorPoly]
    rw [AlgHom.map_det]
    congr 1
    ext a b
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      pepsParentHamiltonianSysPolyMatrix, Matrix.of_apply, LinearMap.toMatrix'_apply,
      pepsParentHamiltonianSysMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [aeval_borderedPatchPolyMatrix_det]
    congr 2
    funext β
    simp [Pi.single_apply, eq_comm]
  have hsubPoly_ne : subMinorPoly ≠ 0 := by
    intro h0
    have hev := haeval_sub A₀
    rw [h0, map_zero] at hev
    exact hsub_det₀ hev.symm
  have htorusPoly_ne : torusStateCoordPoly (n := n) (M₁ := M₁) (M₂ := M₂) σ₀ ≠ 0 := by
    intro h0
    have hev := aeval_torusStateCoordPoly (n := n) (M₁ := M₁) (M₂ := M₂) σ₀ A₀
    rw [h0, map_zero] at hev
    exact hσ₀_ne hev.symm
  have hminorPoly_ne : pepsSquareMinorDetPoly (L := L') cols ≠ 0 := by
    intro h0
    have hev := aeval_pepsSquareMinorDetPoly (L := L') cols A₀
    rw [h0, map_zero] at hev
    exact hdet₀' hev.symm
  have hnull₁ : volume {A : PEPS2DTensor g n |
        MvPolynomial.aeval (peps2DCoordEquiv g n A) (pepsSquareMinorDetPoly (L := L') cols) = 0} =
      0 :=
    (volume_preserving_peps2DCoordEquiv g n).preimage_null
      (volume_setOf_mvPolynomial_aeval_eq_zero_complex hminorPoly_ne)
  have hnull₂ : volume {A : PEPS2DTensor g n |
        MvPolynomial.aeval (peps2DCoordEquiv g n A)
          (torusStateCoordPoly (n := n) (M₁ := M₁) (M₂ := M₂) σ₀) = 0} = 0 :=
    (volume_preserving_peps2DCoordEquiv g n).preimage_null
      (volume_setOf_mvPolynomial_aeval_eq_zero_complex htorusPoly_ne)
  have hnull₃ : volume {A : PEPS2DTensor g n |
        MvPolynomial.aeval (peps2DCoordEquiv g n A) subMinorPoly = 0} = 0 :=
    (volume_preserving_peps2DCoordEquiv g n).preimage_null
      (volume_setOf_mvPolynomial_aeval_eq_zero_complex hsubPoly_ne)
  refine measure_mono_null (fun A hA ↦ ?_)
    (measure_union_null (measure_union_null hnull₁ hnull₂) hnull₃)
  simp only [Set.mem_union, Set.mem_ofPred_eq, aeval_pepsSquareMinorDetPoly,
    aeval_torusStateCoordPoly, haeval_sub] at hA ⊢
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨hdetA, htorusA⟩, hsubA⟩ := hnot
  have hvec_ne : pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A ≠ 0 := by
    intro h0
    have h0' := congr_fun (congr_arg WithLp.ofLp h0) σ₀
    rw [WithLp.ofLp_zero, Pi.zero_apply] at h0'
    exact htorusA h0'
  have hker_sysA :
      Module.finrank ℂ (LinearMap.ker (pepsParentHamiltonianSysMap (M₁ := M₁) (M₂ := M₂) cols A)) ≤
        1 :=
    finrank_ker_le_one_of_submatrix_det_ne_zero
      (pepsParentHamiltonianSysMap (M₁ := M₁) (M₂ := M₂) cols A) hsubA
  have hker_ham_le :
      Module.finrank ℂ
        (LinearMap.ker (pepsParentHamiltonian2D (L := L') (M₁ := M₁) (M₂ := M₂) A)) ≤ 1 := by
    let eKerA :
        LinearMap.ker (pepsParentHamiltonian2D (L := L') (M₁ := M₁) (M₂ := M₂) A) ≃ₗ[ℂ]
          LinearMap.ker (pepsParentHamiltonianSysMap (M₁ := M₁) (M₂ := M₂) cols A) :=
      { toFun := fun ψ ↦ ⟨ψ.1.ofLp, by
          ext ⟨⟨x, y⟩, σ, α⟩
          have hmem :=
            (pepsParentHamiltonian2D_apply_eq_zero_iff hg1 (by omega) (by omega) A ψ.1).mp
              ψ.2 x y σ
          exact ((borderedPatchMatrix_det_eq_zero_iff hdetA _).mp hmem) α⟩
        invFun := fun φ ↦ ⟨WithLp.toLp 2 φ.1, by
          rw [LinearMap.mem_ker,
            pepsParentHamiltonian2D_apply_eq_zero_iff hg1 (by omega) (by omega)]
          intro x y σ
          rw [borderedPatchMatrix_det_eq_zero_iff hdetA]
          intro α
          exact congr_fun φ.2 ((x, y), σ, α)⟩
        left_inv := fun ψ ↦ Subtype.ext rfl
        right_inv := fun φ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [LinearEquiv.finrank_eq eKerA]
    exact hker_sysA
  have hspan_le : Submodule.span ℂ {pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A} ≤
      LinearMap.ker (pepsParentHamiltonian2D (L := L') (M₁ := M₁) (M₂ := M₂) A) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (pepsParentHamiltonian2D_apply_torusVec_eq_zero hg1 (by omega) (by omega) A)
  have hker_eq : LinearMap.ker (pepsParentHamiltonian2D (L := L') (M₁ := M₁) (M₂ := M₂) A) =
      Submodule.span ℂ {pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le hspan_le
    rw [finrank_span_singleton hvec_ne]
    exact hker_ham_le
  exact hA ⟨hvec_ne, hker_eq⟩

/-- Parent Hamiltonian ground-state uniqueness at literal `L + 1` scale (`cor:generic_L_PEPS`
in `arXiv:2301.08241v1`): for `4 ≤ g`, `2 ≤ n`, `2 * Nat.clog (Nat.sqrt g) n ≤ L`, and periodic
torus dimensions `M₁, M₂ ≥ L + 1`, the translation-invariant 2D PEPS state is almost surely the
unique zero-energy ground state of the `(L + 1) × (L + 1)`-local parent Hamiltonian. -/
theorem generic_pepsParentHamiltonian2D_unique_ground_state_of_two_le {g n L M₁ M₂ : ℕ}
    (hg : 4 ≤ g) (hn : 2 ≤ n) (hL : 2 * Nat.clog (Nat.sqrt g) n ≤ L)
    (hM₁ : L + 1 ≤ M₁) (hM₂ : L + 1 ≤ M₂) :
    have : NeZero M₁ := ⟨by omega⟩
    have : NeZero M₂ := ⟨by omega⟩
    volume {A : PEPS2DTensor g n |
      ¬ (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A ≠ 0 ∧
        LinearMap.ker (pepsParentHamiltonian2D (L := L + 1) A) =
          Submodule.span ℂ {pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A})} = 0 := by
  have hd2 : 2 ≤ Nat.sqrt g := Nat.le_sqrt.mpr (by omega)
  have hclog1 : 1 ≤ Nat.clog (Nat.sqrt g) n := by
    by_contra h0
    have heq : Nat.clog (Nat.sqrt g) n = 0 := by omega
    have hle := (Nat.clog_le_iff_le_pow (by omega)).mp (le_of_eq heq)
    rw [pow_zero] at hle
    omega
  have hmax : max 1 L = L := max_eq_right (by omega)
  have hmain := generic_pepsParentHamiltonian2D_unique_ground_state (M₁ := M₁) (M₂ := M₂)
    hg (by omega) hL (by rwa [hmax]) (by rwa [hmax])
  simpa [hmax] using hmain

end GenericPEPSUniqueness

end Papers.arxiv_2301_08241
