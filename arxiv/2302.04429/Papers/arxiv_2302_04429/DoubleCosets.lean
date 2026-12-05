module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v2), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2302_04429.SymplecticIwasawa
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Residue-Rank Characterization and Disjoint Open Symplectic Double Cosets

This module formalizes the residue-field rank invariant on $K = \mathrm{Sp}_n(\mathfrak{o}_F)$,
the rank characterization of parahoric double cosets $\Gamma w_i \Gamma$, and the disjoint open
double-coset decomposition $\mathrm{Sp}_n(F) = \bigsqcup_{i=0}^n P w_i \Gamma$ for Masahiro
Watanabe, *On the calculation of the ramified Siegel series* (`arXiv:2302.04429v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.lowerLeftMod`: reduction modulo $\mathfrak{m}_F$ of the lower-left
  $n \times n$ block of $k \in K = \mathrm{Sp}_n(\mathfrak{o}_F)$.
- `Papers.arxiv_2302_04429.mem_doubleCoset_weylRep_iff_rank`: $k \in \Gamma w_i \Gamma$ if and
  only if $\mathrm{rank}(\overline{C}_k) = i$.
- `Papers.arxiv_2302_04429.existsUnique_doubleCoset_weylRep`: complete disjoint decomposition
  $G = \bigsqcup_{i=0}^n P w_i \Gamma$.
- `Papers.arxiv_2302_04429.isOpen_doubleCoset_weylRep`: openness of each double coset
  $P w_i \Gamma$ in $\mathrm{Sp}_n(F)$.

## Source correspondence

- `On_the_calculation_of_the_ramified_Siegel_series_250901.tex`
  lines 133–140 and 312–327: double-coset representatives $w_i$, residue-rank characterization of
  $\Gamma \backslash K / \Gamma$, and decomposition $G = \bigsqcup_{i=0}^n P w_i \Gamma$.
-/

public section

namespace Papers.arxiv_2302_04429

open Matrix IsLocalRing TauCeti
open scoped ValuativeRel Topology

/-! ### Block Reduction Helpers -/

private lemma det_map_ringHom {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

private lemma coe_inv_glSymplectic {R : Type*} [CommRing R] {n : ℕ}
    (g : GLSymplectic (Fin n) R) :
    (g⁻¹ : GLSymplectic (Fin n) R).1.val =
      fromBlocks (g.1.val.toBlocks₂₂)ᵀ (-(g.1.val.toBlocks₁₂)ᵀ)
        (-(g.1.val.toBlocks₂₁)ᵀ) (g.1.val.toBlocks₁₁)ᵀ := by
  have hM := (GLSymplectic.mem_iff_mem_symplecticGroup (M := g.1)).mp g.2
  rw [show (g⁻¹ : GLSymplectic (Fin n) R).1.val = (g.1.val)⁻¹ from Matrix.coe_units_inv g.1,
    SymplecticGroup.inv_eq_symplectic_inv g.1.val hM]
  conv_lhs => rw [← g.1.val.fromBlocks_toBlocks]
  simp [Matrix.J, fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply]

private def blockA {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun r c ↦ ⟨k.1.1.val (Sum.inl r) (Sum.inl c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private def blockB {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun r c ↦ ⟨k.1.1.val (Sum.inl r) (Sum.inr c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private def blockC {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun r c ↦ ⟨k.1.1.val (Sum.inr r) (Sum.inl c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private def blockD {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun r c ↦ ⟨k.1.1.val (Sum.inr r) (Sum.inr c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private lemma blockA_mul {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k₁ k₂ : maxCompactSp F n) :
    blockA (k₁ * k₂) = blockA k₁ * blockA k₂ + blockB k₁ * blockC k₂ := by
  ext r c : 2; change (k₁.1.1.val * k₂.1.1.val) (Sum.inl r) (Sum.inl c) = _
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [blockA, blockB, blockC, Matrix.mul_apply]

private lemma blockC_mul {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k₁ k₂ : maxCompactSp F n) :
    blockC (k₁ * k₂) = blockC k₁ * blockA k₂ + blockD k₁ * blockC k₂ := by
  ext r c : 2; change (k₁.1.1.val * k₂.1.1.val) (Sum.inr r) (Sum.inl c) = _
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [blockA, blockC, blockD, Matrix.mul_apply]

private lemma blockC_map_residue_eq_zero {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {γ : GLSymplectic (Fin n) F} (hγ : γ ∈ siegelParahoric F n) :
    (blockC ⟨γ, (mem_siegelParahoric_iff.mp hγ).1⟩).map (residue 𝒪[F]) = 0 := by
  ext r c; simp only [Matrix.map_apply, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff]
  obtain ⟨m, hm, hm_eq⟩ := (mem_siegelParahoric_iff.mp hγ).2 r c
  rwa [show blockC ⟨γ, (mem_siegelParahoric_iff.mp hγ).1⟩ r c = m from Subtype.ext hm_eq.symm]

private lemma isUnit_blockA_map_residue {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {γ : GLSymplectic (Fin n) F} (hγ : γ ∈ siegelParahoric F n) :
    IsUnit ((blockA ⟨γ, (mem_siegelParahoric_iff.mp hγ).1⟩).map (residue 𝒪[F])).det := by
  have hγK := (mem_siegelParahoric_iff.mp hγ).1
  have hinv := (siegelParahoric F n).inv_mem hγ
  have hinvK := (mem_siegelParahoric_iff.mp hinv).1
  have h1 : (blockA (⟨γ, hγK⟩ * ⟨γ⁻¹, hinvK⟩)).map (residue 𝒪[F]) =
      (blockA ⟨γ, hγK⟩).map (residue 𝒪[F]) * (blockA ⟨γ⁻¹, hinvK⟩).map (residue 𝒪[F]) := by
    rw [blockA_mul, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      blockC_map_residue_eq_zero hinv, Matrix.mul_zero, add_zero]
  have hone : (blockA (⟨γ, hγK⟩ * ⟨γ⁻¹, hinvK⟩)).map (residue 𝒪[F]) = 1 := by
    ext r c
    have hsub : blockA (⟨γ, hγK⟩ * ⟨γ⁻¹, hinvK⟩) r c = (1 : Matrix (Fin n) (Fin n) 𝒪[F]) r c := by
      ext; by_cases hrc : r = c <;> simp [blockA, Matrix.one_apply, hrc]
    rw [Matrix.map_apply, hsub]; by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
  rw [hone] at h1; rw [← Matrix.isUnit_iff_isUnit_det]; exact IsUnit.of_mul_eq_one _ h1.symm

private noncomputable def unitMatrixOfResidueUnit {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (Ubar : GL (Fin n) 𝓀[F]) : GL (Fin n) 𝒪[F] :=
  let U₀ : Matrix (Fin n) (Fin n) 𝒪[F] :=
    Matrix.of fun r c ↦ Classical.choose (IsLocalRing.residue_surjective (Ubar.val r c))
  have hmap : U₀.map (residue 𝒪[F]) = Ubar.val := by
    ext r c; exact Classical.choose_spec (IsLocalRing.residue_surjective (Ubar.val r c))
  have hdet_res : IsUnit (residue 𝒪[F] U₀.det) := by
    rw [← det_map_ringHom, hmap]; exact (Matrix.isUnit_iff_isUnit_det Ubar.val).mp Ubar.isUnit
  Matrix.nonsingInvUnit U₀ ((IsLocalRing.residue_ne_zero_iff_isUnit U₀.det).mp hdet_res.ne_zero)

private lemma map_residue_unitMatrixOfResidueUnit {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (Ubar : GL (Fin n) 𝓀[F]) :
    (unitMatrixOfResidueUnit Ubar).val.map (residue 𝒪[F]) = Ubar.val := by
  ext r c; exact Classical.choose_spec (IsLocalRing.residue_surjective (Ubar.val r c))

private noncomputable def siegelLeviOfIntegerUnit {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (U₀ : GL (Fin n) 𝒪[F]) : GLSymplectic (Fin n) F :=
  siegelLevi (Units.map (RingHom.mapMatrix (Subring.subtype 𝒪[F])).toMonoidHom U₀)

private lemma siegelLeviOfIntegerUnit_mem_parabolic_inf_compact {F : Type*} [Field F]
    [ValuativeRel F] {n : ℕ} (U₀ : GL (Fin n) 𝒪[F]) :
    siegelLeviOfIntegerUnit U₀ ∈ siegelParabolic F n ⊓ maxCompactSp F n := by
  unfold siegelLeviOfIntegerUnit; rw [Subgroup.mem_inf]
  refine ⟨siegelLevi_mem_siegelParabolic _, ?_⟩
  rw [mem_maxCompactSp_iff]; intro x y; rw [coe_siegelLevi]
  cases x <;> cases y <;> simp [zero_mem]

private lemma isUnit_permMatrix {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnit (σ.permMatrix R) :=
  ⟨⟨σ.permMatrix R, σ⁻¹.permMatrix R,
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩, rfl⟩

/-! ### Residue Rank and Parahoric Double Cosets -/

/-- Reduction modulo $\mathfrak{m}_F$ of the lower-left $n \times n$ block of
$k \in K = \mathrm{Sp}_n(\mathfrak{o}_F)$. -/
noncomputable def lowerLeftMod {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k : maxCompactSp F n) : Matrix (Fin n) (Fin n) 𝓀[F] :=
  fun i j ↦ residue 𝒪[F] ⟨k.1.1.val (Sum.inr i) (Sum.inl j), (mem_maxCompactSp_iff.mp k.2) _ _⟩

/-- Entrywise evaluation of `lowerLeftMod`. -/
@[grind =]
theorem lowerLeftMod_apply {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k : maxCompactSp F n) (i j : Fin n) :
    lowerLeftMod k i j =
      residue 𝒪[F] ⟨k.1.1.val (Sum.inr i) (Sum.inl j), (mem_maxCompactSp_iff.mp k.2) _ _⟩ := by rfl

/-- Lower-left block modulo $\mathfrak{m}_F$ of the Weyl representative $w_i$. -/
theorem lowerLeftMod_weylRep {F : Type*} [Field F] [ValuativeRel F] (n : ℕ)
    (i : Fin (n + 1)) :
    lowerLeftMod ⟨weylRep F n i, weylRep_mem_maxCompactSp F n i⟩ =
      diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : 𝓀[F]) else 1 := by
  ext r c; rw [lowerLeftMod_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hk : r.val < n - i.val
    · have h0 : (⟨(weylRep F n i).1.val (Sum.inr r) (Sum.inl r),
          (mem_maxCompactSp_iff.mp (weylRep_mem_maxCompactSp F n i)) _ _⟩ : 𝒪[F]) = 0 := by
        ext; simp [coe_weylRep, diagonal, hk]
      rw [h0, map_zero]; simp [diagonal, hk]
    · have h1 : (⟨(weylRep F n i).1.val (Sum.inr r) (Sum.inl r),
          (mem_maxCompactSp_iff.mp (weylRep_mem_maxCompactSp F n i)) _ _⟩ : 𝒪[F]) = 1 := by
        ext; simp [coe_weylRep, diagonal, hk]
      rw [h1, map_one]; simp [diagonal, hk]
  · have h0 : (⟨(weylRep F n i).1.val (Sum.inr r) (Sum.inl c),
        (mem_maxCompactSp_iff.mp (weylRep_mem_maxCompactSp F n i)) _ _⟩ : 𝒪[F]) = 0 := by
      ext; simp [coe_weylRep, diagonal, hrc]
    rw [h0, map_zero]; simp [diagonal, hrc]

private lemma rank_lowerLeftMod_weylRep {F : Type*} [Field F] [ValuativeRel F] (n : ℕ)
    (i : Fin (n + 1)) :
    (lowerLeftMod ⟨weylRep F n i, weylRep_mem_maxCompactSp F n i⟩).rank = i.val := by
  classical
  have hi := i.isLt
  rw [lowerLeftMod_weylRep, Matrix.rank_diagonal]
  conv_rhs => rw [← Fintype.card_fin i.val]
  refine Fintype.card_congr
    ⟨fun x ↦ ⟨x.1.val - (n - i.val), by
        have hx := x.2; have hlt := x.1.isLt
        split_ifs at hx with h
        · exact absurd rfl hx
        · omega⟩,
      fun j ↦ ⟨⟨(n - i.val) + j.val, by have hj := j.isLt; omega⟩, by
        have hj := j.isLt
        simp [show ¬ (n - i.val) + j.val < n - i.val by omega]⟩,
      fun x ↦ Subtype.ext (Fin.ext (by
        have hx := x.2; have hlt := x.1.isLt
        split_ifs at hx with h
        · exact absurd rfl hx
        · dsimp; omega)),
      fun j ↦ Fin.ext (by dsimp; omega)⟩

private lemma lowerLeftMod_mul_parahoric_left {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {γ : GLSymplectic (Fin n) F} (hγ : γ ∈ siegelParahoric F n) (k : maxCompactSp F n) :
    ∃ Dbar : GL (Fin n) 𝓀[F],
      lowerLeftMod ⟨γ * k.1, (maxCompactSp F n).mul_mem (mem_siegelParahoric_iff.mp hγ).1 k.2⟩ =
        Dbar.val * lowerLeftMod k := by
  have hγK := (mem_siegelParahoric_iff.mp hγ).1
  let Dbar := (blockD ⟨γ, hγK⟩).map (residue 𝒪[F])
  have hdet : IsUnit Dbar.det := by
    rw [det_map_ringHom]
    have hD_eq : blockD ⟨γ, hγK⟩ =
        fun r c ↦ ⟨γ.1.val (Sum.inr r) (Sum.inr c), (mem_maxCompactSp_iff.mp hγK) _ _⟩ := rfl
    rw [hD_eq]; exact (isUnit_det_lowerRight_of_mem_siegelParahoric hγ).map _
  refine ⟨Matrix.nonsingInvUnit Dbar hdet, ?_⟩
  have h1 := congrArg (Matrix.map · (residue 𝒪[F])) (blockC_mul ⟨γ, hγK⟩ k)
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, blockC_map_residue_eq_zero hγ,
    Matrix.zero_mul, zero_add] at h1
  exact h1

private lemma lowerLeftMod_mul_parahoric_right {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k : maxCompactSp F n) {γ : GLSymplectic (Fin n) F} (hγ : γ ∈ siegelParahoric F n) :
    ∃ Abar : GL (Fin n) 𝓀[F],
      lowerLeftMod ⟨k.1 * γ, (maxCompactSp F n).mul_mem k.2 (mem_siegelParahoric_iff.mp hγ).1⟩ =
        lowerLeftMod k * Abar.val := by
  have hγK := (mem_siegelParahoric_iff.mp hγ).1
  refine ⟨Matrix.nonsingInvUnit _ (isUnit_blockA_map_residue hγ), ?_⟩
  have h1 := congrArg (Matrix.map · (residue 𝒪[F])) (blockC_mul k ⟨γ, hγK⟩)
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, blockC_map_residue_eq_zero hγ,
    Matrix.mul_zero, add_zero] at h1
  exact h1

private lemma exists_parabolic_compact_mul_weylRep_mul_parahoric {F : Type*} [Field F]
    [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) {i : Fin (n + 1)}
    (hrk : (lowerLeftMod k).rank = i.val) :
    ∃ p ∈ siegelParabolic F n ⊓ maxCompactSp F n, ∃ γ ∈ siegelParahoric F n,
      k.1 = p * weylRep F n i * γ := by
  have hi := i.isLt
  obtain ⟨Vbar, Ubar, e₀, hVbar, hUbar, hVU₀⟩ := Matrix.exists_rank_normal_form (lowerLeftMod k)
  let e : Fin n ≃ Fin i.val ⊕ Fin (n - i.val) :=
    e₀.trans (Equiv.sumCongr (finCongr hrk) (finCongr (by rw [Fintype.card_fin, hrk])))
  let w_diag : Matrix (Fin n) (Fin n) 𝓀[F] :=
    diagonal fun r : Fin n ↦ if r.val < n - i.val then (0 : 𝓀[F]) else 1
  let e_std : Fin n ≃ Fin i.val ⊕ Fin (n - i.val) :=
    { toFun := fun r ↦ if h : r.val < n - i.val then Sum.inr ⟨r.val, h⟩
        else Sum.inl ⟨r.val - (n - i.val), by have hr := r.isLt; omega⟩
      invFun := Sum.elim (fun a ↦ ⟨(n - i.val) + a.val, by have ha := a.isLt; omega⟩)
        (fun b ↦ ⟨b.val, by have hb := b.isLt; omega⟩)
      left_inv := fun r ↦ by
        have hr := r.isLt
        by_cases h : r.val < n - i.val <;> simp [h, Fin.ext_iff]; omega
      right_inv := fun x ↦ by
        cases x with
        | inl a => simp [show ¬ (n - i.val) + a.val < n - i.val by omega]
        | inr b => simp [b.isLt] }
  let π : Equiv.Perm (Fin n) := e.trans e_std.symm
  have hPπ : IsUnit (π.permMatrix 𝓀[F]).det :=
    (Matrix.isUnit_iff_isUnit_det (π.permMatrix 𝓀[F])).mp (isUnit_permMatrix π)
  have hPπT : IsUnit (π.permMatrix 𝓀[F])ᵀ.det := by rw [det_transpose]; exact hPπ
  have hw_eq : (fromBlocks (1 : Matrix (Fin i.val) (Fin i.val) 𝓀[F]) 0 0
      (0 : Matrix (Fin (n - i.val)) (Fin (n - i.val)) 𝓀[F])).submatrix e e =
      π.permMatrix 𝓀[F] * w_diag * (π.permMatrix 𝓀[F])ᵀ := by
    rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
    ext r c
    simp only [submatrix_apply, Function.comp_apply, id_eq, Equiv.Perm.inv_def,
      w_diag, diagonal, π, Equiv.trans_apply, Equiv.symm_symm]
    cases hr : e r <;> cases hc : e c <;>
      simp [e_std, Matrix.one_apply, Fin.ext_iff,
        show ∀ a : Fin i.val, ¬ (n - i.val) + a.val < n - i.val by omega]
    omega
  let Uπ := Matrix.nonsingInvUnit (π.permMatrix 𝓀[F]) hPπ
  let UπT := Matrix.nonsingInvUnit (π.permMatrix 𝓀[F])ᵀ hPπT
  let Lbar : GL (Fin n) 𝓀[F] :=
    Uπ⁻¹ * Matrix.nonsingInvUnit Vbar ((Matrix.isUnit_iff_isUnit_det Vbar).mp hVbar)
  let Rbar : GL (Fin n) 𝓀[F] :=
    Matrix.nonsingInvUnit Ubar ((Matrix.isUnit_iff_isUnit_det Ubar).mp hUbar) * UπT⁻¹
  have hLR_w : Lbar.val * lowerLeftMod k * Rbar.val = w_diag := by
    have hVU : Vbar * lowerLeftMod k * Ubar =
        (fromBlocks (1 : Matrix (Fin i.val) (Fin i.val) 𝓀[F]) 0 0
          (0 : Matrix (Fin (n - i.val)) (Fin (n - i.val)) 𝓀[F])).submatrix e e := by
      ext r c
      have hrc := congr_fun (congr_fun hVU₀ r) c
      simp only [submatrix_apply] at hrc ⊢
      rw [hrc]; simp only [e, Equiv.trans_apply]
      cases e₀ r <;> cases e₀ c <;> simp [Matrix.one_apply, finCongr_apply, Fin.ext_iff]
    have h1 : Uπ⁻¹.val * π.permMatrix 𝓀[F] = 1 := Units.inv_mul Uπ
    have h2 : (π.permMatrix 𝓀[F])ᵀ * UπT⁻¹.val = 1 := Units.mul_inv UπT
    have hLval : Lbar.val = Uπ⁻¹.val * Vbar := rfl
    have hRval : Rbar.val = Ubar * UπT⁻¹.val := rfl
    calc Lbar.val * lowerLeftMod k * Rbar.val
        = Uπ⁻¹.val * (Vbar * lowerLeftMod k * Ubar) * UπT⁻¹.val := by
            rw [hLval, hRval]; simp only [Matrix.mul_assoc]
      _ = (Uπ⁻¹.val * π.permMatrix 𝓀[F]) * w_diag * ((π.permMatrix 𝓀[F])ᵀ * UπT⁻¹.val) := by
            rw [hVU, hw_eq]; simp only [Matrix.mul_assoc]
      _ = w_diag := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  let L₀_pre := unitMatrixOfResidueUnit Lbar
  let L₀ : GL (Fin n) 𝒪[F] :=
    Matrix.nonsingInvUnit (L₀_pre.valᵀ)
      (by rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det L₀_pre.val).mp L₀_pre.isUnit)
  let R₀ := unitMatrixOfResidueUnit Rbar
  let p_L := siegelLeviOfIntegerUnit L₀; let p_R := siegelLeviOfIntegerUnit R₀
  have hp_L_mem := siegelLeviOfIntegerUnit_mem_parabolic_inf_compact L₀
  have hp_R_mem := siegelLeviOfIntegerUnit_mem_parabolic_inf_compact R₀
  let k₁ : maxCompactSp F n := ⟨p_L⁻¹ * k.1 * p_R, (maxCompactSp F n).mul_mem
    ((maxCompactSp F n).mul_mem ((maxCompactSp F n).inv_mem hp_L_mem.2) k.2) hp_R_mem.2⟩
  have hk₁_mod : lowerLeftMod k₁ = w_diag := by
    have hpL_inl (a b : Fin n) : (p_L⁻¹).1.val (Sum.inr a) (Sum.inl b) = 0 := by
      rw [coe_inv_glSymplectic]; unfold p_L siegelLeviOfIntegerUnit
      rw [coe_siegelLevi]; simp [toBlocks₂₁]
    have hpL_inr (a b : Fin n) : (p_L⁻¹).1.val (Sum.inr a) (Sum.inr b) = (L₀_pre.val a b : F) := by
      rw [coe_inv_glSymplectic]; unfold p_L siegelLeviOfIntegerUnit
      rw [coe_siegelLevi]; rfl
    have hentry : blockC k₁ = L₀_pre.val * blockC k * R₀.val := by
      ext r c : 2; change ((p_L⁻¹).1.val * k.1.1.val * p_R.1.val) (Sum.inr r) (Sum.inl c) = _
      unfold p_R siegelLeviOfIntegerUnit
      rw [coe_siegelLevi, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.mul_apply, Fintype.sum_sum_type,
        hpL_inl, zero_mul, zero_add, hpL_inr]
      simp [blockC, Finset.sum_mul]
    ext r c
    have hmap := congr_fun (congr_fun (congrArg (Matrix.map · (residue 𝒪[F])) hentry) r) c
    rw [Matrix.map_mul, Matrix.map_mul, map_residue_unitMatrixOfResidueUnit,
      map_residue_unitMatrixOfResidueUnit] at hmap
    exact hmap.trans (congr_fun (congr_fun hLR_w r) c)
  let C₁ := blockC k₁
  let M_piv : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.of fun r c ↦
    if c.val < n - i.val then (if r = c then 1 else 0) else C₁ r c
  have hM_piv_res : M_piv.map (residue 𝒪[F]) = 1 := by
    ext r c; simp only [Matrix.map_apply, M_piv, of_apply]
    by_cases hc : c.val < n - i.val
    · by_cases hrc : r = c <;> simp [hc, hrc, Matrix.one_apply]
    · simp only [hc, ↓reduceIte]
      have hrc_mod := congr_fun (congr_fun hk₁_mod r) c
      simp only [lowerLeftMod_apply, w_diag, diagonal_apply] at hrc_mod
      by_cases hrc : r = c
      · subst hrc; simp only [C₁, blockC, of_apply, hrc_mod, hc, ↓reduceIte, Matrix.one_apply]
      · simp only [C₁, blockC, of_apply, hrc_mod, hrc, ↓reduceIte, Matrix.one_apply]
  have hM_piv_det : IsUnit M_piv.det := (IsLocalRing.residue_ne_zero_iff_isUnit M_piv.det).mp
    (by rw [← det_map_ringHom, hM_piv_res, det_one]; exact one_ne_zero)
  let M₀ := Matrix.nonsingInvUnit M_piv hM_piv_det
  let L_M : GL (Fin n) 𝒪[F] := Matrix.nonsingInvUnit (M₀.valᵀ)
    (by rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det M₀.val).mp M₀.isUnit)
  let p_M := siegelLeviOfIntegerUnit L_M
  have hp_M_mem := siegelLeviOfIntegerUnit_mem_parabolic_inf_compact L_M
  let k₂ : maxCompactSp F n := ⟨p_M * k₁.1, (maxCompactSp F n).mul_mem hp_M_mem.2 k₁.2⟩
  obtain ⟨C₂, hC₂_def⟩ : ∃ C₂ : Matrix (Fin n) (Fin n) 𝒪[F], C₂ = (M₀⁻¹).val * C₁ := ⟨_, rfl⟩
  have hC₂_eq : blockC k₂ = C₂ := by
    ext r c : 2
    have hLM_inv : (L_M⁻¹).val = (M₀⁻¹).valᵀ := by
      apply Matrix.inv_eq_right_inv
      change M₀.valᵀ * (M₀⁻¹).valᵀ = 1
      rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]
    have hLM_invT :
        ((Units.map (RingHom.mapMatrix (Subring.subtype 𝒪[F])).toMonoidHom L_M)⁻¹).valᵀ =
          (M₀⁻¹).val.map (Subring.subtype 𝒪[F]) := by
      change (((L_M⁻¹).val).map (Subring.subtype 𝒪[F]))ᵀ = _
      rw [hLM_inv, Matrix.transpose_map, transpose_transpose]
    change (p_M.1.val * k₁.1.1.val) (Sum.inr r) (Sum.inl c) = _
    unfold p_M siegelLeviOfIntegerUnit
    rw [coe_siegelLevi, hLM_invT, Matrix.mul_apply, Fintype.sum_sum_type]
    simp [hC₂_def, C₁, blockC, Matrix.mul_apply]
  have hC₂_col_ge (r c : Fin n) (hc : n - i.val ≤ c.val) : C₂ r c = if r = c then 1 else 0 := by
    have hcol : M_piv *
          Matrix.of (fun (r' : Fin n) (_ : Fin 1) ↦ if r' = c then (1 : 𝒪[F]) else 0) =
        Matrix.of (fun (r' : Fin n) (_ : Fin 1) ↦ C₁ r' c) := by
      ext r' _; rw [Matrix.mul_apply, Finset.sum_eq_single c]
      · simp [M_piv, Nat.not_lt.mpr hc]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmul := congrArg ((M₀⁻¹).val * ·) hcol
    have hinvM₀ : (M₀⁻¹).val * M_piv = 1 := Units.inv_mul M₀
    rw [← Matrix.mul_assoc, hinvM₀, Matrix.one_mul] at hmul
    simpa [hC₂_def, Matrix.mul_apply] using (congr_fun (congr_fun hmul r) 0).symm
  have hC₂_col_lt (r c : Fin n) (hc : c.val < n - i.val) : C₂ r c ∈ 𝓂[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hM₀_res : (M₀⁻¹).val.map (residue 𝒪[F]) = 1 := by
      have h1 := congrArg (Matrix.map · (residue 𝒪[F])) (Units.mul_inv M₀)
      rw [Matrix.map_mul, Matrix.map_one (residue 𝒪[F]) (map_zero _) (map_one _)] at h1
      change M_piv.map (residue 𝒪[F]) * ((M₀⁻¹).val.map (residue 𝒪[F])) = 1 at h1
      rwa [hM_piv_res, Matrix.one_mul] at h1
    have hmap := congr_fun (congr_fun (congrArg (Matrix.map · (residue 𝒪[F])) hC₂_def) r) c
    rw [Matrix.map_mul, hM₀_res, Matrix.one_mul] at hmap
    have hC₁_res : C₁.map (residue 𝒪[F]) = w_diag := hk₁_mod
    rw [hC₁_res, Matrix.map_apply] at hmap
    rw [hmap]; by_cases hrc : r = c <;> simp [w_diag, diagonal, hrc, hc]
  let E : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.of fun r c ↦
    if ¬ r.val < n - i.val ∧ c.val < n - i.val then C₂ r c else 0
  have hEE : E * E = 0 := by
    refine Matrix.ext fun r c ↦ ?_; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x.val < n - i.val
    · simp only [E, of_apply, hx, not_true_eq_false, false_and, ↓reduceIte, mul_zero]
    · simp only [E, of_apply, hx, and_false, ↓reduceIte, zero_mul]
  let N₀ : GL (Fin n) 𝒪[F] := ⟨1 - E, 1 + E,
    by rw [mul_add, mul_one, sub_mul, one_mul, hEE, sub_zero]; abel,
    by rw [add_mul, one_mul, mul_sub, mul_one, hEE, sub_zero]; abel⟩
  let p_N := siegelLeviOfIntegerUnit N₀
  have hp_N_mem := siegelLeviOfIntegerUnit_mem_parabolic_inf_compact N₀
  let k₃ : maxCompactSp F n := ⟨k₂.1 * p_N, (maxCompactSp F n).mul_mem k₂.2 hp_N_mem.2⟩
  obtain ⟨C₃, hC₃_def⟩ : ∃ C₃ : Matrix (Fin n) (Fin n) 𝒪[F], C₃ = C₂ * (1 - E) := ⟨_, rfl⟩
  have hC₃_eq : blockC k₃ = C₃ := by
    ext r c : 2; change (k₂.1.1.val * p_N.1.val) (Sum.inr r) (Sum.inl c) = _
    unfold p_N siegelLeviOfIntegerUnit
    rw [coe_siegelLevi, Matrix.mul_apply, Fintype.sum_sum_type]
    have hC₂_r (x : Fin n) : k₂.1.1.val (Sum.inr r) (Sum.inl x) = (C₂ r x : F) :=
      congrArg Subtype.val (congr_fun (congr_fun hC₂_eq r) x)
    simp [hC₃_def, N₀, Matrix.mul_apply, hC₂_r]
  have hC₃_col_ge (r c : Fin n) (hc : n - i.val ≤ c.val) : C₃ r c = if r = c then 1 else 0 := by
    have hEc : ∀ x, E x c = 0 := fun x ↦ by simp [E, Nat.not_lt.mpr hc]
    have hmul : C₃ r c = C₂ r c := by simp [hC₃_def, Matrix.mul_apply, hEc, Matrix.one_apply]
    rw [hmul, hC₂_col_ge r c hc]
  have hC₃_bl (r c : Fin n) (hr : n - i.val ≤ r.val) (hc : c.val < n - i.val) : C₃ r c = 0 := by
    rw [hC₃_def]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_eq_single c]
    · simp only [↓reduceIte, mul_one]; rw [Finset.sum_eq_single r]
      · simp only [E, of_apply, Nat.not_lt.mpr hr, not_false_eq_true, hc, and_self, ↓reduceIte,
          hC₂_col_ge r r hr, one_mul, sub_self]
      · intro x _ hx; by_cases hxlt : x.val < n - i.val
        · simp only [E, of_apply, hxlt, not_true_eq_false, false_and, ↓reduceIte, mul_zero]
        · simp [hC₂_col_ge r x (Nat.le_of_not_lt hxlt), hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC₃_tl (r c : Fin n) (hc : c.val < n - i.val) : C₃ r c ∈ 𝓂[F] := by
    rw [hC₃_def]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_eq_single c]
    · simp only [↓reduceIte, mul_one]
      refine Ideal.sub_mem _ (hC₂_col_lt r c hc) (Ideal.sum_mem _ fun x _ ↦ ?_)
      by_cases hx : x.val < n - i.val
      · simp only [E, of_apply, hx, not_true_eq_false, false_and, ↓reduceIte, mul_zero, zero_mem]
      · simp only [E, of_apply, hx, not_false_eq_true, hc, and_self, ↓reduceIte]
        exact Ideal.mul_mem_left _ _ (hC₂_col_lt x c hc)
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  let A₃ := blockA k₃
  have hsymp₃ := (GLSymplectic.mem_iff' (M := k₃.1.1)).mp k₃.1.2
  have hA₃C₃ : A₃ᵀ * C₃ = C₃ᵀ * A₃ := by
    ext a b : 2; have h := congr_fun (congr_fun hsymp₃ (Sum.inl a)) (Sum.inl b)
    have hC₃_val (x y : Fin n) : k₃.1.1.val (Sum.inr x) (Sum.inl y) = (C₃ x y : F) :=
      congrArg Subtype.val (congr_fun (congr_fun hC₃_eq x) y)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero] at h
    simp [A₃, blockA, Matrix.mul_apply, hC₃_val] at h ⊢
    linear_combination -h
  have hA₃_symm (r c : Fin n) (hr : n - i.val ≤ r.val) (hc : n - i.val ≤ c.val) :
      A₃ r c = A₃ c r := by
    have h := congr_fun (congr_fun hA₃C₃ c) r; simp only [Matrix.mul_apply, transpose_apply] at h
    rw [Finset.sum_eq_single r, Finset.sum_eq_single c] at h
    · simpa [hC₃_col_ge r r hr, hC₃_col_ge c c hc] using h
    · intro x _ hx; simp [hC₃_col_ge x c hc, hx]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro x _ hx; simp [hC₃_col_ge x r hr, hx]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hA₃_bl (r c : Fin n) (hr : n - i.val ≤ r.val) (hc : c.val < n - i.val) : A₃ r c ∈ 𝓂[F] := by
    have h := congr_fun (congr_fun hA₃C₃ c) r; simp only [Matrix.mul_apply, transpose_apply] at h
    rw [Finset.sum_eq_single r] at h
    · simp only [hC₃_col_ge r r hr, ↓reduceIte, mul_one] at h; rw [h]
      exact Ideal.sum_mem _ fun x _ ↦ Ideal.mul_mem_right _ _ (hC₃_tl x c hc)
    · intro x _ hx; simp [hC₃_col_ge x r hr, hx]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  let T : Matrix (Fin n) (Fin n) F := Matrix.of fun r c ↦
    if ¬ r.val < n - i.val ∧ ¬ c.val < n - i.val then -(A₃ r c : F) else 0
  have hT : T.IsSymm := by
    ext r c; simp only [transpose_apply, T, of_apply]
    by_cases hr : r.val < n - i.val
    · simp only [hr, not_true_eq_false, false_and, and_false, ↓reduceIte]
    · by_cases hc : c.val < n - i.val
      · simp only [hc, not_true_eq_false, false_and, and_false, ↓reduceIte]
      · simp only [hr, hc, not_false_eq_true, and_self, ↓reduceIte,
          hA₃_symm c r (Nat.le_of_not_lt hc) (Nat.le_of_not_lt hr)]
  let p_T := siegelUnipUpper T hT
  have hp_T_mem : p_T ∈ siegelParabolic F n ⊓ maxCompactSp F n := by
    rw [Subgroup.mem_inf]; refine ⟨siegelUnipUpper_mem_siegelParabolic T hT, ?_⟩
    rw [mem_maxCompactSp_iff]; intro x y; rw [coe_siegelUnipUpper]
    cases x with
    | inl r =>
      cases y with
      | inl c => by_cases h : r = c <;> simp [h, zero_mem, one_mem]
      | inr c =>
        simp only [fromBlocks_apply₁₂, T, of_apply]
        split_ifs <;> simp [neg_mem_iff, zero_mem]
    | inr r =>
      cases y with
      | inl c => simp [zero_mem]
      | inr c => by_cases h : r = c <;> simp [h, zero_mem, one_mem]
  let k₄ : maxCompactSp F n := ⟨p_T * k₃.1, (maxCompactSp F n).mul_mem hp_T_mem.2 k₃.2⟩
  let γ := (weylRep F n i)⁻¹ * k₄.1
  have hγ_mem : γ ∈ siegelParahoric F n := by
    rw [mem_siegelParahoric_iff]
    refine ⟨(maxCompactSp F n).mul_mem ((maxCompactSp F n).inv_mem (weylRep_mem_maxCompactSp F n i))
      k₄.2, fun r c ↦ ?_⟩
    have hw_inv : ((weylRep F n i)⁻¹).1.val =
        fromBlocks (diagonal fun k : Fin n ↦ if k.val < n - i.val then (1 : F) else 0)
          (diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : F) else 1)
          (-(diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : F) else 1))
          (diagonal fun k : Fin n ↦ if k.val < n - i.val then (1 : F) else 0) := by
      rw [coe_inv_glSymplectic, coe_weylRep]; simp
    have hC₃_val (x y : Fin n) : k₃.1.1.val (Sum.inr x) (Sum.inl y) = (C₃ x y : F) :=
      congrArg Subtype.val (congr_fun (congr_fun hC₃_eq x) y)
    have hγ_entry : γ.1.val (Sum.inr r) (Sum.inl c) =
        if r.val < n - i.val then (C₃ r c : F)
        else -((A₃ r c : F) + ∑ s : Fin n, T r s * (C₃ s c : F)) := by
      change ((weylRep F n i)⁻¹.1.val * (p_T.1.val * k₃.1.1.val)) (Sum.inr r) (Sum.inl c) = _
      rw [hw_inv, coe_siegelUnipUpper, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, diagonal]
      by_cases hr : r.val < n - i.val <;>
        simp [hr, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, A₃, blockA, hC₃_val]
    rw [hγ_entry]
    by_cases hr : r.val < n - i.val
    · simp only [hr, ↓reduceIte]; by_cases hc : c.val < n - i.val
      · exact ⟨C₃ r c, hC₃_tl r c hc, rfl⟩
      · have hrc : r ≠ c := fun h ↦ hc (h ▸ hr)
        exact ⟨0, zero_mem _, by simp [hC₃_col_ge r c (Nat.le_of_not_lt hc), hrc]⟩
    · simp only [hr, ↓reduceIte]; by_cases hc : c.val < n - i.val
      · have hsum_zero : ∑ s : Fin n, T r s * (C₃ s c : F) = 0 := Finset.sum_eq_zero fun s _ ↦ by
          by_cases hs : s.val < n - i.val
          · simp only [T, of_apply, hs, not_true_eq_false, and_false, ↓reduceIte, zero_mul]
          · simp [hC₃_bl s c (Nat.le_of_not_lt hs) hc]
        rw [hsum_zero, add_zero]
        exact ⟨-A₃ r c, neg_mem (hA₃_bl r c (Nat.le_of_not_lt hr) hc), rfl⟩
      · have hsum_eq : ∑ s : Fin n, T r s * (C₃ s c : F) = -(A₃ r c : F) := by
          rw [Finset.sum_eq_single c]
          · simp only [T, of_apply, hr, hc, not_false_eq_true, and_self, ↓reduceIte,
              hC₃_col_ge c c (Nat.le_of_not_lt hc)]
            simp
          · intro s _ hs; simp [hC₃_col_ge s c (Nat.le_of_not_lt hc), hs]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [hsum_eq, add_neg_cancel, neg_zero]; exact ⟨0, zero_mem _, by simp⟩
  let P_K := siegelParabolic F n ⊓ maxCompactSp F n
  refine ⟨p_L * p_M⁻¹ * p_T⁻¹, P_K.mul_mem (P_K.mul_mem hp_L_mem (P_K.inv_mem hp_M_mem))
    (P_K.inv_mem hp_T_mem), γ * p_N⁻¹ * p_R⁻¹,
    (siegelParahoric F n).mul_mem ((siegelParahoric F n).mul_mem hγ_mem
      (siegelParabolic_inf_maxCompactSp_le_siegelParahoric F n (P_K.inv_mem hp_N_mem)))
      (siegelParabolic_inf_maxCompactSp_le_siegelParahoric F n (P_K.inv_mem hp_R_mem)), ?_⟩
  have hk₄_eq : weylRep F n i * γ = p_T * p_M * p_L⁻¹ * k.1 * p_R * p_N := by
    simp [γ, k₄, k₃, k₂, k₁, mul_assoc]
  calc k.1 = (p_L * p_M⁻¹ * p_T⁻¹) * (p_T * p_M * p_L⁻¹ * k.1 * p_R * p_N) * (p_N⁻¹ * p_R⁻¹) := by
        simp [mul_assoc]
    _ = (p_L * p_M⁻¹ * p_T⁻¹) * weylRep F n i * (γ * p_N⁻¹ * p_R⁻¹) := by
        rw [← hk₄_eq]; simp [mul_assoc]

/-- **Residue-rank characterization of $\Gamma w_i \Gamma$**: an element
$k \in K = \mathrm{Sp}_n(\mathfrak{o}_F)$ lies in $\Gamma w_i \Gamma$ if and only if the
lower-left $n \times n$ block of $k$ modulo $\mathfrak{m}_F$ has rank $i$. -/
theorem mem_doubleCoset_weylRep_iff_rank {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k : maxCompactSp F n) (i : Fin (n + 1)) :
    (∃ γ₁ ∈ siegelParahoric F n, ∃ γ₂ ∈ siegelParahoric F n,
        k.1 = γ₁ * weylRep F n i * γ₂) ↔
      (lowerLeftMod k).rank = i.val := by
  constructor
  · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, hk⟩
    have hγ₁K := (mem_siegelParahoric_iff.mp hγ₁).1
    have hγ₂K := (mem_siegelParahoric_iff.mp hγ₂).1
    obtain ⟨Dbar, hD⟩ := lowerLeftMod_mul_parahoric_left hγ₁
      ⟨weylRep F n i * γ₂, (maxCompactSp F n).mul_mem (weylRep_mem_maxCompactSp F n i) hγ₂K⟩
    obtain ⟨Abar, hA⟩ := lowerLeftMod_mul_parahoric_right
      ⟨weylRep F n i, weylRep_mem_maxCompactSp F n i⟩ hγ₂
    have hk_sub : k = ⟨γ₁ * (weylRep F n i * γ₂), (maxCompactSp F n).mul_mem hγ₁K
        ((maxCompactSp F n).mul_mem (weylRep_mem_maxCompactSp F n i) hγ₂K)⟩ :=
      Subtype.ext (by simpa [mul_assoc] using hk)
    rw [hk_sub, hD, hA,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det Dbar.val).mp Dbar.isUnit),
      Matrix.rank_mul_eq_left_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det Abar.val).mp Abar.isUnit),
      rank_lowerLeftMod_weylRep]
  · intro hrk
    obtain ⟨p, hp, γ₂, hγ₂, hk⟩ := exists_parabolic_compact_mul_weylRep_mul_parahoric k hrk
    exact ⟨p, siegelParabolic_inf_maxCompactSp_le_siegelParahoric F n hp, γ₂, hγ₂, hk⟩

/-- **Complete disjoint double-coset decomposition** $G = \bigsqcup_{i=0}^n P w_i \Gamma$. -/
theorem existsUnique_doubleCoset_weylRep {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (g : GLSymplectic (Fin n) F) :
    ∃! i : Fin (n + 1), ∃ p ∈ siegelParabolic F n, ∃ γ ∈ siegelParahoric F n,
      g = p * weylRep F n i * γ := by
  obtain ⟨p₀, hp₀, k₀, hk₀, rfl⟩ := iwasawa_decomp n g
  let i₀ : Fin (n + 1) :=
    ⟨(lowerLeftMod ⟨k₀, hk₀⟩).rank, Nat.lt_succ_of_le (Matrix.rank_le_width _)⟩
  obtain ⟨p₁, hp₁, γ₁, hγ₁, hk₀_eq⟩ :=
    exists_parabolic_compact_mul_weylRep_mul_parahoric ⟨k₀, hk₀⟩ (i := i₀) rfl
  dsimp only at hk₀_eq
  refine ⟨i₀, ⟨p₀ * p₁, (siegelParabolic F n).mul_mem hp₀ hp₁.1, γ₁, hγ₁,
    by rw [hk₀_eq]; simp [mul_assoc]⟩, ?_⟩
  rintro j ⟨p₂, hp₂, γ₂, hγ₂, heq⟩
  have hγ₁K := (mem_siegelParahoric_iff.mp hγ₁).1
  have hγ₂K := (mem_siegelParahoric_iff.mp hγ₂).1
  have hrel : (p₀ * p₁) * weylRep F n i₀ * γ₁ = p₂ * weylRep F n j * γ₂ := by
    rw [← heq, hk₀_eq]; simp [mul_assoc]
  have hp_eq : p₂⁻¹ * (p₀ * p₁) = weylRep F n j * (γ₂ * γ₁⁻¹) * (weylRep F n i₀)⁻¹ := by
    calc p₂⁻¹ * (p₀ * p₁)
        = p₂⁻¹ * ((p₀ * p₁) * weylRep F n i₀ * γ₁) * γ₁⁻¹ * (weylRep F n i₀)⁻¹ := by
          simp [mul_assoc]
      _ = p₂⁻¹ * (p₂ * weylRep F n j * γ₂) * γ₁⁻¹ * (weylRep F n i₀)⁻¹ := by rw [hrel]
      _ = weylRep F n j * (γ₂ * γ₁⁻¹) * (weylRep F n i₀)⁻¹ := by simp [mul_assoc]
  have hp_in_K : p₂⁻¹ * (p₀ * p₁) ∈ maxCompactSp F n := by
    rw [hp_eq]
    exact (maxCompactSp F n).mul_mem ((maxCompactSp F n).mul_mem (weylRep_mem_maxCompactSp F n j)
      ((maxCompactSp F n).mul_mem hγ₂K ((maxCompactSp F n).inv_mem hγ₁K)))
      ((maxCompactSp F n).inv_mem (weylRep_mem_maxCompactSp F n i₀))
  have hp_in_P : p₂⁻¹ * (p₀ * p₁) ∈ siegelParabolic F n :=
    (siegelParabolic F n).mul_mem ((siegelParabolic F n).inv_mem hp₂)
      ((siegelParabolic F n).mul_mem hp₀ hp₁.1)
  have hw_eq : weylRep F n j = (p₂⁻¹ * (p₀ * p₁)) * weylRep F n i₀ * (γ₁ * γ₂⁻¹) := by
    rw [hp_eq]; simp [mul_assoc]
  have hrk_j : (lowerLeftMod ⟨weylRep F n j, weylRep_mem_maxCompactSp F n j⟩).rank = i₀.val :=
    (mem_doubleCoset_weylRep_iff_rank ⟨weylRep F n j, weylRep_mem_maxCompactSp F n j⟩ i₀).mp
      ⟨p₂⁻¹ * (p₀ * p₁), siegelParabolic_inf_maxCompactSp_le_siegelParahoric F n ⟨hp_in_P, hp_in_K⟩,
        γ₁ * γ₂⁻¹, (siegelParahoric F n).mul_mem hγ₁ ((siegelParahoric F n).inv_mem hγ₂), hw_eq⟩
  rw [rank_lowerLeftMod_weylRep] at hrk_j; exact Fin.ext hrk_j

/-! ### Openness of Double Cosets -/

private lemma mem_integer_of_mem_valuationBall_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {x : F} (hx : x ∈ valuationBall F 1) :
    x ∈ 𝒪[F] := by
  have hball := image_maximalIdeal_pow_eq_valuationBall (K := F) 1
  rw [pow_one, Nat.cast_one] at hball; rw [← hball] at hx
  rcases hx with ⟨m, _, rfl⟩; exact m.2

private lemma isOpen_valuationBall_local {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℤ) :
    IsOpen (valuationBall F m) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ m ▸ Valuation.isOpen_integer.smul₀ (ϖ ^ m).ne_zero

private def principalCongruenceSubgroup (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    Subgroup (GLSymplectic (Fin n) F) where
  carrier := {g | ∀ x y, g.1.val x y - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) x y ∈
    valuationBall F 1}
  one_mem' x y := by simp
  mul_mem' {g h} hg hh x y := by
    rw [Set.mem_ofPred_eq] at hg hh
    have hg_int (a b) : g.1.val a b ∈ 𝒪[F] := by
      have h2 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) a b ∈ 𝒪[F] := by
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab, zero_mem, one_mem]
      simpa using Subring.add_mem _ (mem_integer_of_mem_valuationBall_one (hg a b)) h2
    have hdecomp : (g.1.val * h.1.val) x y - (1 : Matrix _ _ F) x y =
        (∑ z, g.1.val x z * (h.1.val z y - (1 : Matrix _ _ F) z y)) +
        (g.1.val x y - (1 : Matrix _ _ F) x y) := by
      rw [Matrix.mul_apply]; simp [mul_sub, Finset.sum_sub_distrib, Matrix.one_apply]
    change (g.1.val * h.1.val) x y - (1 : Matrix _ _ F) x y ∈ valuationBall F 1
    rw [hdecomp]; obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
    rw [valuationBall_eq_smul_integer hϖ 1] at hg hh ⊢; obtain ⟨u, hu, hu_eq⟩ := hg x y
    choose v hv hv_eq using fun z ↦ hh z y
    refine ⟨(∑ z, g.1.val x z * v z) + u,
      Subring.add_mem _ (Subring.sum_mem _ fun z _ ↦ Subring.mul_mem _ (hg_int x z) (hv z)) hu, ?_⟩
    simp only [smul_eq_mul, zpow_one, mul_add, Finset.mul_sum] at hu_eq hv_eq ⊢
    rw [hu_eq]; congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_assoc, mul_comm (ϖ : F), mul_assoc, hv_eq z]
  inv_mem' {g} hg x y := by
    rw [Set.mem_ofPred_eq] at hg
    have hg_int (a b) : g.1.val a b ∈ 𝒪[F] := by
      have h2 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) a b ∈ 𝒪[F] := by
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab, zero_mem, one_mem]
      simpa using Subring.add_mem _ (mem_integer_of_mem_valuationBall_one (hg a b)) h2
    have hinv_int (a b) : (g⁻¹).1.val a b ∈ 𝒪[F] := by
      rw [coe_inv_glSymplectic]; cases a <;> cases b <;>
        simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, neg_mem_iff, hg_int]
    have hdecomp : (g⁻¹).1.val x y - (1 : Matrix _ _ F) x y =
        -∑ z, (g⁻¹).1.val x z * (g.1.val z y - (1 : Matrix _ _ F) z y) := by
      have h1 : ∑ z, (g⁻¹).1.val x z * g.1.val z y = (1 : Matrix _ _ F) x y := by
        rw [← Matrix.mul_apply]; exact congr_fun (congr_fun (Units.inv_mul g.1) x) y
      have h2 : ∑ z, (g⁻¹).1.val x z * (1 : Matrix _ _ F) z y = (g⁻¹).1.val x y := by
        rw [← Matrix.mul_apply, Matrix.mul_one]
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, neg_sub]
    rw [hdecomp]; obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
    rw [valuationBall_eq_smul_integer hϖ 1] at hg ⊢; choose v hv hv_eq using fun z ↦ hg z y
    refine ⟨-∑ z, (g⁻¹).1.val x z * v z,
      Subring.neg_mem _ (Subring.sum_mem _ fun z _ ↦ Subring.mul_mem _ (hinv_int x z) (hv z)), ?_⟩
    simp only [smul_eq_mul, zpow_one, mul_neg, Finset.mul_sum] at hv_eq ⊢
    congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_assoc, mul_comm (ϖ : F), mul_assoc, hv_eq z]

private lemma isOpen_principalCongruenceSubgroup {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    IsOpen (principalCongruenceSubgroup F n : Set (GLSymplectic (Fin n) F)) := by
  have heq : (principalCongruenceSubgroup F n : Set (GLSymplectic (Fin n) F)) =
      ⋂ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
        (fun g : GLSymplectic (Fin n) F ↦ g.1.val p.1 p.2 -
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) p.1 p.2) ⁻¹' valuationBall F 1 := by
    ext g; simp [principalCongruenceSubgroup]
  rw [heq]; refine isOpen_iInter_of_finite fun p ↦ (isOpen_valuationBall_local 1).preimage ?_
  have h1 : Continuous (fun g : GLSymplectic (Fin n) F ↦ g.1.val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact ((continuous_apply p.2).comp ((continuous_apply p.1).comp h1)).sub continuous_const

private lemma principalCongruenceSubgroup_le_siegelParahoric {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    principalCongruenceSubgroup F n ≤ siegelParahoric F n := by
  intro g hg; rw [mem_siegelParahoric_iff, mem_maxCompactSp_iff]
  refine ⟨fun x y ↦ ?_, fun i j ↦ ?_⟩
  · have h2 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) x y ∈ 𝒪[F] := by
      by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy, zero_mem, one_mem]
    simpa using Subring.add_mem _ (mem_integer_of_mem_valuationBall_one (hg x y)) h2
  · have h1 := hg (Sum.inr i) (Sum.inl j)
    have hball := image_maximalIdeal_pow_eq_valuationBall (K := F) 1
    rw [pow_one, Nat.cast_one] at hball; rw [← hball] at h1; simpa [Matrix.one_apply] using h1

/-- Each double coset $P w_i \Gamma$ is open in $\mathrm{Sp}_n(F)$. -/
theorem isOpen_doubleCoset_weylRep {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (i : Fin (n + 1)) :
    IsOpen {g : GLSymplectic (Fin n) F | ∃ p ∈ siegelParabolic F n, ∃ γ ∈ siegelParahoric F n,
      g = p * weylRep F n i * γ} := by
  rw [isOpen_iff_mem_nhds]; rintro g ⟨p, hp, γ, hγ, rfl⟩
  have hnhds : (principalCongruenceSubgroup F n : Set (GLSymplectic (Fin n) F)) ∈ 𝓝 (1 : _) :=
    (isOpen_principalCongruenceSubgroup n).mem_nhds (principalCongruenceSubgroup F n).one_mem
  have ht : Filter.Tendsto (fun x : GLSymplectic (Fin n) F ↦ (p * weylRep F n i * γ)⁻¹ * x)
      (𝓝 (p * weylRep F n i * γ)) (𝓝 ((p * weylRep F n i * γ)⁻¹ * (p * weylRep F n i * γ))) :=
    (continuous_const.mul continuous_id).continuousAt
  rw [inv_mul_cancel] at ht
  refine Filter.mem_of_superset (ht hnhds) fun x hx ↦
    ⟨p, hp, γ * ((p * weylRep F n i * γ)⁻¹ * x),
      (siegelParahoric F n).mul_mem hγ (principalCongruenceSubgroup_le_siegelParahoric n hx),
      by simp [mul_assoc]⟩

end Papers.arxiv_2302_04429
