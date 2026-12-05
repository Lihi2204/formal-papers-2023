module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05157.ReedMullerDownset

/-!
# Chained Generator Matrix Property for $q$-ary Reed–Muller Codes (Theorem 11)

This module proves **Theorem 11** (`\label{theorem:RMqChainedMatrix}`, Langton & Raviv,
`arXiv:2305.05157v1`, Section 4.1) by combining:
* `ncard_prefixSupport_rmChainedGeneratorMatrix` (`ReedMullerGHW`): the cumulative support of the
  first $s + 1$ rows of `rmChainedGeneratorMatrix F r m` is the initial coordinate interval of size
  $1 + \mathrm{radix}_q(q - 1 - e^{(s)})$,
* `upShadow_card_le_ncard_subcodeSupport` (`ReedMullerFootprint`): every $(s + 1)$-dimensional
  subcode $D \le \mathrm{RM}_q(r, m)$ has support cardinality at least $|\mathrm{UpShadow}(A)|$ for
  an $(s + 1)$-element set $A$ of reduced exponents of degree $\le r$, and
* `exists_compl_radixVal_le_of_upShadow` (`ReedMullerDownset`): Clements–Lindström downset
  compression gives $1 + \mathrm{radix}_q(q - 1 - e^{(s)}) \le |\mathrm{UpShadow}(A)|$.

## Main declarations

* `Papers.«arxiv-2305.05157».isChainedGeneratorMatrix_rmChainedGeneratorMatrix`:
  `rmChainedGeneratorMatrix F r m` (with rows reindexed via `finCongr`) is a chained generator
  matrix of `TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)`.
* `Papers.«arxiv-2305.05157».isChainedCode_reedMullerCode`:
  `reedMullerCode F (r : ℤ) m` is a chained code (`IsChainedCode`) for every finite field $F$.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 4.1,
  `\label{theorem:RMqChainedMatrix}`): `isChainedGeneratorMatrix_rmChainedGeneratorMatrix`,
  `isChainedCode_reedMullerCode`.
-/

public section

open Finset Function Matrix Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section Theorem11ChainedRM

private lemma finCongr_symm_le_iff {m n : ℕ} (h : m = n) (s' : Fin n) (i : Fin m) :
    (finCongr h).symm s' ≤ i ↔ s' ≤ finCongr h i := by
  simp [finCongr, Fin.le_def]

private lemma ncard_subcodeSupport_map_funCongrLeft {F ι κ : Type*} [Field F]
    (D : LinearCode F ι) (e : ι ≃ κ) :
    (subcodeSupport (D.map (LinearEquiv.funCongrLeft F F e.symm :
      (ι → F) →ₗ[F] (κ → F)))).ncard = (subcodeSupport D).ncard := by
  have hbij : subcodeSupport (D.map (LinearEquiv.funCongrLeft F F e.symm :
      (ι → F) →ₗ[F] (κ → F))) = e '' subcodeSupport D := by
    ext x
    simp only [mem_subcodeSupport, Set.mem_image, Submodule.mem_map, LinearEquiv.coe_coe,
      LinearEquiv.funCongrLeft_apply]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hne⟩
      refine ⟨e.symm x, ⟨v, hv, hne⟩, e.apply_symm_apply x⟩
    · rintro ⟨y, ⟨v, hv, hne⟩, rfl⟩
      exact ⟨v ∘ e.symm, ⟨v, hv, rfl⟩, by simpa using hne⟩
  rw [hbij, Set.ncard_image_of_injective _ e.injective]

private lemma generalizedHammingWeight_reindex_eq {F ι κ : Type*} [Field F] [Finite ι] [Finite κ]
    (C : LinearCode F ι) (e : κ ≃ ι) (r : ℕ) (hr : r ≤ Module.finrank F C) :
    generalizedHammingWeight C r = generalizedHammingWeight (TauCeti.reindex C e) r := by
  have hdim : Module.finrank F (TauCeti.reindex C e) = Module.finrank F C :=
    finrank_reindex C e
  apply le_antisymm
  · obtain ⟨D, hDC, hD_dim, hD_ncard⟩ :=
      exists_subcode_ncard_subcodeSupport_eq (TauCeti.reindex C e) (r := r) (by omega)
    rw [← hD_ncard]
    let D' : LinearCode F ι :=
      D.map (LinearEquiv.funCongrLeft F F e.symm : (κ → F) →ₗ[F] (ι → F))
    have hD'_le : D' ≤ C := by
      rintro _ ⟨v, hv, rfl⟩
      rcases mem_reindex.mp (hDC hv) with ⟨f, hfC, hfv⟩
      have heq : LinearEquiv.funCongrLeft F F e.symm v = f := by
        ext x
        exact (hfv (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
      change (LinearEquiv.funCongrLeft F F e.symm) v ∈ C
      rwa [heq]
    have hD'_dim : Module.finrank F D' = r := by
      rw [LinearEquiv.finrank_map_eq, hD_dim]
    have hsupp := ncard_subcodeSupport_map_funCongrLeft D e
    change (subcodeSupport D').ncard = (subcodeSupport D).ncard at hsupp
    rw [← hsupp]
    exact generalizedHammingWeight_le_ncard_subcodeSupport hD'_le hD'_dim
  · obtain ⟨D, hDC, hD_dim, hD_ncard⟩ :=
      exists_subcode_ncard_subcodeSupport_eq C (r := r) hr
    rw [← hD_ncard]
    let D' : LinearCode F κ :=
      D.map (LinearEquiv.funCongrLeft F F e : (ι → F) →ₗ[F] (κ → F))
    have hD'_le : D' ≤ TauCeti.reindex C e := by
      rintro _ ⟨f, hf, rfl⟩
      exact mem_reindex.mpr ⟨f, hDC hf, fun _ ↦ rfl⟩
    have hD'_dim : Module.finrank F D' = r := by
      rw [LinearEquiv.finrank_map_eq, hD_dim]
    have hsupp := ncard_subcodeSupport_map_funCongrLeft D e.symm
    have hsupp' : (subcodeSupport D').ncard = (subcodeSupport D).ncard := by
      simpa [D'] using hsupp
    rw [← hsupp']
    exact generalizedHammingWeight_le_ncard_subcodeSupport hD'_le hD'_dim

/-- **Theorem 11 (`\label{theorem:RMqChainedMatrix}`, chained generator matrix)**:
for every finite field $F$ and $r, m \in \mathbb{N}$, `rmChainedGeneratorMatrix F r m` (with rows
indexed by `Fin (Module.finrank F C)` via `finCongr`) is a chained generator matrix of
`TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)`. -/
theorem isChainedGeneratorMatrix_rmChainedGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    (r m : ℕ) :
    IsChainedGeneratorMatrix
      (TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m))
      ((rmChainedGeneratorMatrix F r m).submatrix
        (finCongr (finrank_reindex_reedMullerCode F r m)) id) := by
  let C := TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)
  let hdim := finrank_reindex_reedMullerCode F r m
  let Γ : Matrix (Fin (Module.finrank F C)) (Fin (Fintype.card F ^ m)) F :=
    (rmChainedGeneratorMatrix F r m).submatrix (finCongr hdim) id
  have hrow_eq : ∀ i : Fin (Module.finrank F C),
      Γ.row i = (rmChainedGeneratorMatrix F r m).row (finCongr hdim i) := fun i ↦ by
    ext col; rfl
  have hgen_eq : Γ.generatedBy =
      TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m) := by
    ext x
    simp only [Matrix.mem_generatedBy_iff]
    rw [← generatedBy_rmChainedGeneratorMatrix_eq_reedMullerCode F r m, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨fun j ↦ a ((finCongr hdim).symm j), ?_⟩
      ext col
      simp only [Matrix.vecMul, dotProduct, Γ, Matrix.submatrix_apply, id_eq]
      exact (Equiv.sum_comp (finCongr hdim) fun j ↦
        a ((finCongr hdim).symm j) * rmChainedGeneratorMatrix F r m j col).symm.trans (by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Equiv.symm_apply_apply])
    · rintro ⟨b, rfl⟩
      refine ⟨fun i ↦ b (finCongr hdim i), ?_⟩
      ext col
      simp only [Matrix.vecMul, dotProduct, Γ, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp (finCongr hdim) fun j ↦
        b j * rmChainedGeneratorMatrix F r m j col
  have hgen : C.IsGeneratorMatrix Γ := by
    rw [LinearCode.isGeneratorMatrix_def]
    exact hgen_eq
  have hrow_mem : ∀ r₀ : Fin (Module.finrank F C), Γ.row r₀ ∈ C := fun r₀ ↦ by
    have hm : Γ.row r₀ ∈ Γ.generatedBy := Γ.row_mem_generatedBy r₀
    rwa [hgen_eq] at hm
  have hli : LinearIndependent F Γ.row := by
    have h1 : Γ.row = (rmChainedGeneratorMatrix F r m).row ∘ (finCongr hdim) := funext hrow_eq
    rw [h1]
    exact (linearIndependent_rmChainedGeneratorMatrix_row F r m).comp _ (finCongr hdim).injective
  have hprefix_ncard : ∀ i : Fin (Module.finrank F C),
      (⋃ i' ≤ i, Function.support (Γ.row i')).ncard =
        1 + radixVal (Fintype.card F) m
          (complExp (Fintype.card F) m
            (rmExponentsList (Fintype.card F) r m)[finCongr hdim i]) := by
    intro i
    have hunion_eq : (⋃ i' ≤ i, Function.support (Γ.row i')) =
        (⋃ s' ≤ finCongr hdim i,
          Function.support ((rmChainedGeneratorMatrix F r m).row s')) := by
      ext col
      simp only [Set.mem_iUnion, Function.mem_support, hrow_eq]
      constructor
      · rintro ⟨i', hi', hne⟩
        exact ⟨finCongr hdim i', hi', hne⟩
      · rintro ⟨s', hs', hne⟩
        refine ⟨(finCongr hdim).symm s', (finCongr_symm_le_iff hdim s' i).mpr hs', ?_⟩
        simpa using hne
    rw [hunion_eq, ncard_prefixSupport_rmChainedGeneratorMatrix F r m (finCongr hdim i)]
    congr 2
    ext k
    exact (complExp_apply _ _ _ _).symm
  have hghw : ∀ i : Fin (Module.finrank F C),
      generalizedHammingWeight C (i.1 + 1) =
        (⋃ i' ≤ i, Function.support (Γ.row i')).ncard := by
    intro i
    apply le_antisymm
    · let D₀ : Submodule F (Fin (Fintype.card F ^ m) → F) :=
        Submodule.span F (Set.range fun j : Fin (i.1 + 1) ↦ Γ.row ⟨j.1, by omega⟩)
      have hD₀_le : D₀ ≤ C := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact hrow_mem ⟨j.1, by omega⟩
      have hD₀_li : LinearIndependent F (fun j : Fin (i.1 + 1) ↦ Γ.row ⟨j.1, by omega⟩) :=
        hli.comp (fun j : Fin (i.1 + 1) ↦ (⟨j.1, by omega⟩ : Fin (Module.finrank F C)))
          (fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      have hD₀_dim : Module.finrank F D₀ = i.1 + 1 := by
        rw [finrank_span_eq_card hD₀_li, Fintype.card_fin]
      have hD₀_supp : subcodeSupport D₀ ⊆ ⋃ i' ≤ i, Function.support (Γ.row i') := by
        intro col hcol
        rcases mem_subcodeSupport.mp hcol with ⟨v, hv, hv_col⟩
        by_contra hnot
        have hv0 : v col = 0 := by
          clear hv_col
          induction hv using Submodule.span_induction with
          | mem w hw =>
            rcases hw with ⟨j, rfl⟩
            by_contra hne
            exact hnot (Set.mem_iUnion.mpr ⟨⟨j.1, by omega⟩,
              Set.mem_iUnion.mpr ⟨Fin.le_def.mpr (Nat.le_of_lt_succ j.2), hne⟩⟩)
          | zero => rfl
          | add a b _ _ iha ihb => simp [iha, ihb]
          | smul c' a _ iha => simp [iha]
        exact hv_col hv0
      have hghw_le := generalizedHammingWeight_le_ncard_subcodeSupport hD₀_le hD₀_dim
      exact le_trans hghw_le (Set.ncard_le_ncard hD₀_supp)
    · rw [hprefix_ncard i]
      obtain ⟨D, hDC, hD_dim, hD_ncard⟩ :=
        exists_subcode_ncard_subcodeSupport_eq C (r := i.1 + 1)
          (by omega : i.1 + 1 ≤ Module.finrank F C)
      rw [← hD_ncard]
      let e := vecEquivFin F m
      let φ : (Fin (Fintype.card F ^ m) → F) ≃ₗ[F] ((Fin m → F) → F) :=
        LinearEquiv.funCongrLeft F F e.symm
      let D_rm : Submodule F ((Fin m → F) → F) := D.map (φ : _ →ₗ[F] _)
      have hD_rm_le : D_rm ≤ reedMullerCode F (r : ℤ) m := by
        rintro _ ⟨v, hv, rfl⟩
        have hvC : v ∈ C := hDC hv
        rcases mem_reindex.mp hvC with ⟨f, hfRM, hfv⟩
        have heq_f : φ v = f := by
          ext x
          exact (hfv (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
        change φ v ∈ reedMullerCode F (r : ℤ) m
        rwa [heq_f]
      have hD_rm_dim : Module.finrank F D_rm = i.1 + 1 := by
        rw [LinearEquiv.finrank_map_eq, hD_dim]
      obtain ⟨A, hA_sub, hA_card, hup_le⟩ :=
        upShadow_card_le_ncard_subcodeSupport F m r D_rm hD_rm_le
      rw [hD_rm_dim] at hA_card
      have hlow := exists_compl_radixVal_le_of_upShadow Fintype.card_pos r m hA_sub
        (finCongr hdim i) hA_card
      have hsupp_eq : (subcodeSupport D_rm).ncard = (subcodeSupport D).ncard := by
        simpa [D_rm, φ] using ncard_subcodeSupport_map_funCongrLeft D e
      exact le_trans hlow (hsupp_eq ▸ hup_le)
  have hzero : ∀ (i : Fin (Module.finrank F C)) (j : Fin (Fintype.card F ^ m)),
      generalizedHammingWeight C (i.1 + 1) ≤ j.1 → Γ i j = 0 := by
    intro i j hge
    rw [hghw i, hprefix_ncard i] at hge
    have hnot : j ∉ ⋃ i' ≤ i, Function.support (Γ.row i') := by
      have hunion_eq : (⋃ i' ≤ i, Function.support (Γ.row i')) =
          (⋃ s' ≤ finCongr hdim i,
            Function.support ((rmChainedGeneratorMatrix F r m).row s')) := by
        ext col
        simp only [Set.mem_iUnion, Function.mem_support, hrow_eq]
        exact ⟨fun ⟨i', hi', hne⟩ ↦ ⟨finCongr hdim i', hi', hne⟩,
          fun ⟨s', hs', hne⟩ ↦ ⟨(finCongr hdim).symm s',
            (finCongr_symm_le_iff hdim s' i).mpr hs', by simpa using hne⟩⟩
      rw [hunion_eq, prefixSupport_rmChainedGeneratorMatrix F r m (finCongr hdim i),
        Set.mem_ofPred_eq]
      have hrad_eq : radixVal (Fintype.card F) m
          (fun idx ↦ Fintype.card F - 1 -
            (rmExponentsList (Fintype.card F) r m)[finCongr hdim i] idx) =
          radixVal (Fintype.card F) m
            (complExp (Fintype.card F) m
              (rmExponentsList (Fintype.card F) r m)[finCongr hdim i]) := by
        congr 1
        ext k
        exact (complExp_apply _ _ _ _).symm
      rw [hrad_eq]
      omega
    by_contra hne
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨le_rfl, hne⟩⟩)
  exact ⟨hgen, hli, hghw, hzero⟩

private lemma isChainedCode_of_isChainedCode_reindex
    {F ι κ : Type*} [Field F] [Finite ι] [Finite κ]
    (C : LinearCode F ι) (e : κ ≃ ι) (hC : IsChainedCode (TauCeti.reindex C e)) :
    IsChainedCode C := by
  rcases hC with ⟨c, hli, hghw⟩
  have hdim : Module.finrank F (TauCeti.reindex C e) = Module.finrank F C :=
    finrank_reindex C e
  let φ : (κ → F) ≃ₗ[F] (ι → F) := LinearEquiv.funCongrLeft F F e.symm
  let c' : Fin (Module.finrank F C) → C := fun i ↦
    ⟨φ (c (finCongr hdim.symm i)).1, by
      rcases mem_reindex.mp (c (finCongr hdim.symm i)).2 with ⟨f, hfC, hfeq⟩
      have heq : φ (c (finCongr hdim.symm i)).1 = f := by
        ext x
        exact (hfeq (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
      change (φ (c (finCongr hdim.symm i)).1) ∈ C
      rwa [heq]⟩
  refine ⟨c', ?_, ?_⟩
  · have hli_phi : LinearIndependent F (fun j ↦ φ (c j : κ → F)) :=
      hli.map' (φ : (κ → F) →ₗ[F] (ι → F)) φ.ker
    have hcomp : (fun i ↦ (c' i : ι → F)) =
        (fun j ↦ φ (c j : κ → F)) ∘ (finCongr hdim.symm) := by
      ext i x; rfl
    rw [hcomp]
    exact hli_phi.comp _ (finCongr hdim.symm).injective
  · intro r₀
    have hghw_eq := generalizedHammingWeight_reindex_eq C e (r₀.1 + 1) (by omega)
    rw [hghw_eq]
    have hghw_idx := hghw (finCongr hdim.symm r₀)
    have hval_eq : ((finCongr hdim.symm r₀) : Fin _).1 = r₀.1 := rfl
    rw [hval_eq] at hghw_idx
    rw [hghw_idx]
    have hsupp_union : (⋃ i ≤ r₀, Function.support (c' i : ι → F)) =
        e '' (⋃ j ≤ finCongr hdim.symm r₀, Function.support (c j : κ → F)) := by
      ext x
      simp only [Set.mem_iUnion, Function.mem_support, Set.mem_image, c',
        φ, LinearEquiv.funCongrLeft_apply]
      constructor
      · rintro ⟨i, hir, hne⟩
        refine ⟨e.symm x, ⟨finCongr hdim.symm i, hir, hne⟩, e.apply_symm_apply x⟩
      · rintro ⟨col, ⟨j, hj, hne⟩, rfl⟩
        refine ⟨finCongr hdim j, (finCongr_symm_le_iff hdim.symm j r₀).mp hj, ?_⟩
        simpa [e.symm_apply_apply] using hne
    rw [hsupp_union, Set.ncard_image_of_injective _ e.injective]

/-- **Theorem 11 (`\label{theorem:RMqChainedMatrix}`, chained code property)**:
for every finite field $F$ and $r, m \in \mathbb{N}$, the $q$-ary Reed–Muller code
$\mathrm{RM}_q(r, m) = \mathrm{reedMullerCode}\, F\, (r : \mathbb{Z})\, m$ satisfies the chain
condition (`IsChainedCode`). -/
theorem isChainedCode_reedMullerCode (F : Type*) [Field F] [Fintype F] (r m : ℕ) :
    IsChainedCode (reedMullerCode F (r : ℤ) m) :=
  isChainedCode_of_isChainedCode_reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)
    (isChainedGeneratorMatrix_rmChainedGeneratorMatrix F r m).isChainedCode

end Theorem11ChainedRM

end Papers.arxiv_2305_05157
