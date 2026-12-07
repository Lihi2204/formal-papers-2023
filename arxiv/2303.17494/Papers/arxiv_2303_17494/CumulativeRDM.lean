module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.FormFactors

import Mathlib.GroupTheory.Perm.Fin

/-!
# Reduced and Cumulative Reduced Density Matrices (§4.1 & §4.4.1)

Formalizes the reduced density matrix `ρ_S` and cumulative reduced density matrix `ρ_S^{cumul}` of
Etienne Granet, *"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v2`
(`main.tex:583, 587, 691, 695`), under standard Lean axioms (`modeContractOp` inversion lives in
`ModeContraction.lean` and Theorem 2 lives in `Theorem2RDM.lean`):

## Main declarations

* `Papers.arxiv_2303_17494.slaterModeVec`, `Papers.arxiv_2303_17494.slaterModeState`,
  `Papers.arxiv_2303_17494.inner_slaterModeVec_slaterMapEquiv_basis`: antisymmetric Slater
  wedge state vectors for arbitrary ordered `N`-tuples of wavelet modes.
* `Papers.arxiv_2303_17494.reducedDensityMat`, `Papers.arxiv_2303_17494.cumulativeRDM`,
  `Papers.arxiv_2303_17494.evolvedReducedDensityMat`,
  `Papers.arxiv_2303_17494.evolvedCumulativeRDM`: reduced density matrix `ρ_S`
  (`main.tex:583, 691`) and cumulative reduced density matrix `ρ_S^{cumul}`
  (`main.tex:587, 695`) for any box subset `S : Finset (Fin n)`, including canonical sorted-basis
  partial-trace agreement for singleton `S = {b}` (`reducedDensityMatState_singleton_eq_sorted`).

## Source correspondence

In `main.tex` (`arXiv:2303.17494v2`):
* §4.1 (`main.tex:580–589`): `reducedDensityMat`, `cumulativeRDM`,
  `reducedDensityMatState_singleton_eq_sorted`.
* §4.4.1 (`main.tex:688–697`): multi-box parameterization `S : Finset (Fin n)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set PaperLib
open scoped Real Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2303_17494

/-! ### 1. Antisymmetric Slater Mode Vectors for Arbitrary Ordered Tuples -/

theorem sign_cast_sq {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem strictMonoProdPerm_apply_symm {n N : ℕ} {v : Fin N → WaveletMode n}
    (hv : Function.Injective v) :
    let p := (Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm ⟨v, hv⟩
    v = p.1.1 ∘ p.2 := by
  intro p
  funext i
  have h := congrFun (congrArg Subtype.val
    ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).apply_symm_apply ⟨v, hv⟩)) i
  exact h.symm.trans (Matrix.strictMonoProdPermEquivInjective_apply p i)

theorem strictMonoProdPerm_symm_eq {n N : ℕ} {v : Fin N → WaveletMode n}
    (hv : Function.Injective v)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (σ : Equiv.Perm (Fin N))
    (h : v = α.1 ∘ σ) :
    (Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm ⟨v, hv⟩ = (α, σ) :=
  (Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm_apply_eq.mpr
    (Subtype.ext (funext fun i ↦ (congrFun h i).trans
      (Matrix.strictMonoProdPermEquivInjective_apply (α, σ) i).symm))

/-- Antisymmetric Slater state vector `|v_0 ∧ ... ∧ v_{N-1}⟩` in `SlaterSector n N` for an
arbitrary ordered tuple `v : Fin N → WaveletMode n`. Equals `0` when `v` has repeated modes, and
`sign σ • slaterBasis n N α` when `v = α.1 ∘ σ` with `StrictMono α.1`. -/
def slaterModeVec {n N : ℕ} (v : Fin N → WaveletMode n) : SlaterSector n N := by
  classical
  exact if hv : Function.Injective v then
    let p := (Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm ⟨v, hv⟩
    ((Equiv.Perm.sign p.2 : ℤ) : ℂ) • slaterBasis n N p.1
  else 0

/-- Underlying tensor `|v_0 ∧ ... ∧ v_{N-1}⟩` in `SymmetricFock.TensorPow (WaveletSpace n) N`. -/
def slaterModeState {n N : ℕ} (v : Fin N → WaveletMode n) :
    SymmetricFock.TensorPow (WaveletSpace n) N :=
  (slaterModeVec v : SymmetricFock.TensorPow (WaveletSpace n) N)

theorem slaterModeState_def {n N : ℕ} (v : Fin N → WaveletMode n) :
    slaterModeState v = (slaterModeVec v : SymmetricFock.TensorPow (WaveletSpace n) N) := by rfl

@[simp]
theorem coe_slaterModeVec {n N : ℕ} (v : Fin N → WaveletMode n) :
    (slaterModeVec v : SymmetricFock.TensorPow (WaveletSpace n) N) = slaterModeState v := by rfl

theorem slaterModeState_mem_slaterSector {n N : ℕ} (v : Fin N → WaveletMode n) :
    slaterModeState v ∈ SlaterSector n N :=
  (slaterModeVec v).2

theorem slaterModeVec_eq_zero_of_not_injective {n N : ℕ} {v : Fin N → WaveletMode n}
    (hv : ¬ Function.Injective v) : slaterModeVec v = 0 := by
  unfold slaterModeVec; rw [dite_eq_right hv]

theorem slaterModeState_eq_zero_of_not_injective {n N : ℕ} {v : Fin N → WaveletMode n}
    (hv : ¬ Function.Injective v) : slaterModeState v = 0 := by
  rw [slaterModeState_def, slaterModeVec_eq_zero_of_not_injective hv, ZeroMemClass.coe_zero]

theorem slaterModeVec_of_injective {n N : ℕ} {v : Fin N → WaveletMode n}
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (σ : Equiv.Perm (Fin N))
    (hv : v = α.1 ∘ σ) :
    slaterModeVec v = ((Equiv.Perm.sign σ : ℤ) : ℂ) • slaterBasis n N α := by
  have hinj : Function.Injective v := hv ▸ α.2.injective.comp σ.injective
  unfold slaterModeVec; rw [dite_eq_left hinj]
  rw [strictMonoProdPerm_symm_eq hinj α σ hv]

@[simp]
theorem slaterModeVec_strictMono {n N : ℕ} (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    slaterModeVec α.1 = slaterBasis n N α := by
  simpa using slaterModeVec_of_injective α (1 : Equiv.Perm (Fin N)) rfl

theorem slaterModeVec_comp_perm {n N : ℕ} (v : Fin N → WaveletMode n) (σ : Equiv.Perm (Fin N)) :
    slaterModeVec (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • slaterModeVec v := by
  by_cases hv : Function.Injective v
  · set p := (Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm ⟨v, hv⟩
    have hvp : v = p.1.1 ∘ p.2 := strictMonoProdPerm_apply_symm hv
    have hvσ : v ∘ σ = p.1.1 ∘ (p.2 * σ) := by
      funext i; simp [hvp]
    rw [slaterModeVec_of_injective p.1 (p.2 * σ) hvσ, slaterModeVec_of_injective p.1 p.2 hvp,
      smul_smul, map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have hvσ : ¬ Function.Injective (v ∘ σ) := fun h ↦ hv (by
      have h' := h.comp σ.symm.injective
      simpa [Function.comp_def] using h')
    rw [slaterModeVec_eq_zero_of_not_injective hvσ, slaterModeVec_eq_zero_of_not_injective hv,
      smul_zero]

theorem slaterModeState_comp_perm {n N : ℕ} (v : Fin N → WaveletMode n) (σ : Equiv.Perm (Fin N)) :
    slaterModeState (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • slaterModeState v := by
  rw [slaterModeState_def, slaterModeVec_comp_perm, SetLike.val_smul, slaterModeState_def]

/-- Exact determinant formula for the overlap `⟪slaterModeVec v, U^{∧ N} |α⟩⟫_ℂ` of any ordered
tuple `v : Fin N → WaveletMode n` against an evolved Slater basis state. -/
theorem inner_slaterModeVec_slaterMapEquiv_basis {n N : ℕ}
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n) (v : Fin N → WaveletMode n)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    ⟪slaterModeVec v, slaterMapEquiv U (slaterBasis n N α)⟫_ℂ =
      (Matrix.of fun i j : Fin N ↦
        ⟪waveletBasisVec (v i), U (waveletBasisVec (α.1 j))⟫_ℂ).det := by
  by_cases hv : Function.Injective v
  · set p := (Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm ⟨v, hv⟩
    have hvp : v = p.1.1 ∘ p.2 := strictMonoProdPerm_apply_symm hv
    rw [slaterModeVec_of_injective p.1 p.2 hvp, inner_smul_left, map_intCast,
      slaterMapEquiv_basis_det]
    have hsub : (Matrix.of fun i j : Fin N ↦
          ⟪waveletBasisVec (v i), U (waveletBasisVec (α.1 j))⟫_ℂ) =
        (Matrix.of fun i j : Fin N ↦
          ⟪waveletBasisVec (p.1.1 i), U (waveletBasisVec (α.1 j))⟫_ℂ).submatrix p.2 id := by
      ext i j; simp [hvp]
    rw [hsub, Matrix.det_permute]
  · rw [slaterModeVec_eq_zero_of_not_injective hv, inner_zero_left]
    rw [Function.not_injective_iff] at hv
    obtain ⟨i₁, i₂, hveq, hne⟩ := hv
    symm; exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [hveq])

theorem inner_slaterModeVec_dressedPsiOp_basis (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (u : Fin N → WaveletMode n)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    ⟪slaterModeVec u, slaterMapEquiv (dressedPsiOp L hL hn hv t) (slaterBasis n N α)⟫_ℂ =
      (Matrix.of fun i j : Fin N ↦ dressedPsi L hL hn hv t (u i) (α.1 j)).det := by
  rw [inner_slaterModeVec_slaterMapEquiv_basis]
  congr 1; ext i j; simp [dressedPsi_def]

/-! ### 2. Reduced Density Matrix `ρ_S` and Cumulative RDM `ρ_S^{cumul}` (§4.1 & §4.4.1) -/

/-- Concatenates `x : Fin M → WaveletMode n` and `R : Fin (N - M) → WaveletMode n` into an
ordered `N`-tuple `Fin N → WaveletMode n` when `M ≤ N`. -/
def appendModes {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) : Fin N → WaveletMode n :=
  (Fin.append x R) ∘ Fin.cast (Nat.add_sub_of_le hLe).symm

theorem appendModes_def {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) :
    appendModes hLe x R = (Fin.append x R) ∘ Fin.cast (Nat.add_sub_of_le hLe).symm := by rfl

@[simp]
theorem appendModes_castAdd {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) (i : Fin M) :
    appendModes hLe x R (Fin.cast (Nat.add_sub_of_le hLe) (Fin.castAdd (N - M) i)) = x i := by
  simp [appendModes_def]

@[simp]
theorem appendModes_natAdd {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) (j : Fin (N - M)) :
    appendModes hLe x R (Fin.cast (Nat.add_sub_of_le hLe) (Fin.natAdd M j)) = R j := by
  simp [appendModes_def]

private lemma appendModes_finSum_inl {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) (i : Fin M) :
    appendModes hLe x R
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLe))) (Sum.inl i)) =
      x i := by
  rw [Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, appendModes_castAdd]

private lemma appendModes_finSum_inr {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) (j : Fin (N - M)) :
    appendModes hLe x R
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLe))) (Sum.inr j)) =
      R j := by
  rw [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, appendModes_natAdd]

/-- Elementary outer-product summand `⟨x ∧ R | Ψ⟩ ⟨Ψ | y ∧ R⟩` for the reduced and cumulative
reduced density matrices of an `N`-particle state `Ψ ∈ SlaterSector n N`. -/
def rdmTerm {n M N : ℕ} (Ψ : SlaterSector n N) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) (R : Fin (N - M) → WaveletMode n) : ℂ :=
  ⟪slaterModeVec (appendModes hLe x R), Ψ⟫_ℂ *
    starRingEnd ℂ ⟪slaterModeVec (appendModes hLe y R), Ψ⟫_ℂ

theorem rdmTerm_def {n M N : ℕ} (Ψ : SlaterSector n N) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) (R : Fin (N - M) → WaveletMode n) :
    rdmTerm Ψ hLe x y R =
      ⟪slaterModeVec (appendModes hLe x R), Ψ⟫_ℂ *
        starRingEnd ℂ ⟪slaterModeVec (appendModes hLe y R), Ψ⟫_ℂ := by rfl

theorem rdmTerm_comp_perm {n M N : ℕ} (Ψ : SlaterSector n N) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) (R : Fin (N - M) → WaveletMode n)
    (τ : Equiv.Perm (Fin (N - M))) :
    rdmTerm Ψ hLe x y (R ∘ τ) = rdmTerm Ψ hLe x y R := by
  let e : Fin M ⊕ Fin (N - M) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLe))
  let σ : Equiv.Perm (Fin N) := e.permCongr (Equiv.sumCongr (Equiv.refl (Fin M)) τ)
  have hact (z : Fin M → WaveletMode n) : appendModes hLe z (R ∘ τ) = appendModes hLe z R ∘ σ := by
    funext k
    obtain ⟨s, rfl⟩ := e.surjective k
    cases s with
    | inl i =>
      rw [Function.comp_apply, Equiv.permCongr_apply, e.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.refl_apply, appendModes_finSum_inl, appendModes_finSum_inl]
    | inr j =>
      rw [Function.comp_apply, Equiv.permCongr_apply, e.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr, appendModes_finSum_inr, appendModes_finSum_inr]; rfl
  rw [rdmTerm_def, rdmTerm_def, hact x, hact y, slaterModeVec_comp_perm, slaterModeVec_comp_perm,
    inner_smul_left, inner_smul_left, map_mul, map_intCast, map_intCast]
  linear_combination (⟪slaterModeVec (appendModes hLe x R), Ψ⟫_ℂ *
    starRingEnd ℂ ⟪slaterModeVec (appendModes hLe y R), Ψ⟫_ℂ) * sign_cast_sq σ

theorem appendModes_injective_iff {n M N : ℕ} (hLe : M ≤ N)
    (x : Fin M → WaveletMode n) (R : Fin (N - M) → WaveletMode n) :
    Function.Injective (appendModes hLe x R) ↔
      Function.Injective x ∧ Function.Injective R ∧ Disjoint (Set.range R) (Set.range x) := by
  let e : Fin M ⊕ Fin (N - M) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLe))
  have hcomp : appendModes hLe x R ∘ e = Sum.elim x R := by
    funext s; cases s with
    | inl i => exact appendModes_finSum_inl hLe x R i
    | inr j => exact appendModes_finSum_inr hLe x R j
  rw [← e.injective_comp (f := appendModes hLe x R), hcomp]
  constructor
  · intro h
    refine ⟨fun i₁ i₂ hi ↦ Sum.inl.inj (h (a₁ := Sum.inl i₁) (a₂ := Sum.inl i₂) hi),
      fun j₁ j₂ hj ↦ Sum.inr.inj (h (a₁ := Sum.inr j₁) (a₂ := Sum.inr j₂) hj),
      Set.disjoint_left.mpr ?_⟩
    rintro w ⟨j, rfl⟩ ⟨i, hi⟩
    have hEq := h (a₁ := Sum.inl i) (a₂ := Sum.inr j) (by simpa using hi)
    nomatch hEq
  · rintro ⟨hx, hR, hdisj⟩ s₁ s₂ hs
    cases s₁ with
    | inl i₁ =>
      cases s₂ with
      | inl i₂ => exact congrArg Sum.inl (hx hs)
      | inr j₂ => exact False.elim (Set.disjoint_left.mp hdisj ⟨j₂, rfl⟩ ⟨i₁, hs⟩)
    | inr j₁ =>
      cases s₂ with
      | inl i₂ => exact False.elim (Set.disjoint_left.mp hdisj ⟨j₁, rfl⟩ ⟨i₂, hs.symm⟩)
      | inr j₂ => exact congrArg Sum.inr (hR hs)

private lemma summable_norm_inner_slaterModeVec_sq {n M N : ℕ} (Ψ : SlaterSector n N)
    (hLe : M ≤ N) (x : Fin M → WaveletMode n) :
    Summable fun R : {R : Fin (N - M) → WaveletMode n // StrictMono R} ↦
      ‖⟪slaterModeVec (appendModes hLe x R.1), Ψ⟫_ℂ‖ ^ 2 := by
  classical
  have hparseval : Summable fun α : {α : Fin N → WaveletMode n // StrictMono α} ↦
      ‖⟪slaterBasis n N α, Ψ⟫_ℂ‖ ^ 2 := by
    have hmem := lp.memℓp ((slaterBasis n N).repr Ψ)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
    refine hmem.congr fun α ↦ ?_
    simp [ENNReal.toReal_ofNat, HilbertBasis.repr_apply_apply]
  let P : {R : Fin (N - M) → WaveletMode n // StrictMono R} → Prop :=
    fun R ↦ Function.Injective (appendModes hLe x R.1)
  let sortMap : {R : {R : Fin (N - M) → WaveletMode n // StrictMono R} // P R} →
      {α : Fin N → WaveletMode n // StrictMono α} :=
    fun R ↦ ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
      ⟨appendModes hLe x R.1.1, R.2⟩).1
  have hsort_inj : Function.Injective sortMap := by
    rintro ⟨⟨R₁, hR₁⟩, hP₁⟩ ⟨⟨R₂, hR₂⟩, hP₂⟩ heq
    have himg (R : Fin (N - M) → WaveletMode n) (hP : Function.Injective (appendModes hLe x R)) :
        Finset.univ.image (((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
          ⟨appendModes hLe x R, hP⟩).1.1) = Finset.univ.image x ∪ Finset.univ.image R := by
      set p := (Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
        ⟨appendModes hLe x R, hP⟩
      have hvp : appendModes hLe x R = p.1.1 ∘ p.2 := strictMonoProdPerm_apply_symm hP
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨k, rfl⟩
        have hmem : appendModes hLe x R (p.2.symm k) = p.1.1 k := by
          simp [hvp]
        rw [← hmem]
        let e : Fin M ⊕ Fin (N - M) ≃ Fin N :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLe))
        obtain ⟨s, hs⟩ := e.surjective (p.2.symm k)
        rw [← hs]; cases s with
        | inl i => left; exact ⟨i, (appendModes_finSum_inl hLe x R i).symm⟩
        | inr j => right; exact ⟨j, (appendModes_finSum_inr hLe x R j).symm⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · refine ⟨p.2 (Fin.cast (Nat.add_sub_of_le hLe) (Fin.castAdd (N - M) i)), ?_⟩
          have h := congrFun hvp (Fin.cast (Nat.add_sub_of_le hLe) (Fin.castAdd (N - M) i))
          simpa using h.symm
        · refine ⟨p.2 (Fin.cast (Nat.add_sub_of_le hLe) (Fin.natAdd M j)), ?_⟩
          have h := congrFun hvp (Fin.cast (Nat.add_sub_of_le hLe) (Fin.natAdd M j))
          simpa using h.symm
    have hU : Finset.univ.image x ∪ Finset.univ.image R₁ =
        Finset.univ.image x ∪ Finset.univ.image R₂ := by
      rw [← himg R₁ hP₁, ← himg R₂ hP₂]; exact congrArg (fun α ↦ Finset.univ.image α.1) heq
    have hdisj₁ : Disjoint (Finset.univ.image R₁) (Finset.univ.image x) := by
      rw [Finset.disjoint_left]; intro w hw₁ hw₂
      rw [Finset.mem_image] at hw₁ hw₂
      rcases hw₁ with ⟨j, _, rfl⟩; rcases hw₂ with ⟨i, _, hi⟩
      exact Set.disjoint_left.mp ((appendModes_injective_iff hLe x R₁).mp hP₁).2.2 ⟨j, rfl⟩ ⟨i, hi⟩
    have hdisj₂ : Disjoint (Finset.univ.image R₂) (Finset.univ.image x) := by
      rw [Finset.disjoint_left]; intro w hw₁ hw₂
      rw [Finset.mem_image] at hw₁ hw₂
      rcases hw₁ with ⟨j, _, rfl⟩; rcases hw₂ with ⟨i, _, hi⟩
      exact Set.disjoint_left.mp ((appendModes_injective_iff hLe x R₂).mp hP₂).2.2 ⟨j, rfl⟩ ⟨i, hi⟩
    have hRimg : Finset.univ.image R₁ = Finset.univ.image R₂ := by
      ext w; constructor <;> intro hw
      · have hw' : w ∈ Finset.univ.image x ∪ Finset.univ.image R₂ :=
          hU ▸ Finset.mem_union_right _ hw
        exact (Finset.mem_union.mp hw').resolve_left (Finset.disjoint_left.mp hdisj₁ hw)
      · have hw' : w ∈ Finset.univ.image x ∪ Finset.univ.image R₁ :=
          hU.symm ▸ Finset.mem_union_right _ hw
        exact (Finset.mem_union.mp hw').resolve_left (Finset.disjoint_left.mp hdisj₂ hw)
    have hcard : (Finset.univ.image R₁).card = N - M := by
      rw [Finset.card_image_of_injective _ hR₁.injective, Finset.card_fin]
    have hReq : R₁ = R₂ := funext fun j ↦
      (congrFun (Finset.orderEmbOfFin_unique hcard
        (fun i ↦ Finset.mem_image_of_mem R₁ (Finset.mem_univ i)) hR₁) j).trans
      (congrFun (Finset.orderEmbOfFin_unique hcard
        (fun i ↦ hRimg ▸ Finset.mem_image_of_mem R₂ (Finset.mem_univ i)) hR₂) j).symm
    exact Subtype.ext (Subtype.ext hReq)
  have hsub : Summable fun R : ({R : {R : Fin (N - M) → WaveletMode n // StrictMono R} //
      P R}) ↦
      ‖⟪slaterModeVec (appendModes hLe x R.1.1), Ψ⟫_ℂ‖ ^ 2 := by
    refine (hparseval.comp_injective hsort_inj).congr fun R ↦ ?_
    set p := (Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
      ⟨appendModes hLe x R.1.1, R.2⟩
    have hvp : appendModes hLe x R.1.1 = p.1.1 ∘ p.2 := strictMonoProdPerm_apply_symm R.2
    change ‖⟪slaterBasis n N p.1, Ψ⟫_ℂ‖ ^ 2 = _
    rw [slaterModeVec_of_injective p.1 p.2 hvp, inner_smul_left, norm_mul, map_intCast,
      Complex.norm_intCast]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p.2) with h | h <;> simp [h]
  have hsub' : Summable (({R | P R} : Set _).indicator fun R ↦
      ‖⟪slaterModeVec (appendModes hLe x R.1), Ψ⟫_ℂ‖ ^ 2) :=
    (summable_subtype_iff_indicator (s := {R | P R})
      (f := fun R : {R : Fin (N - M) → WaveletMode n // StrictMono R} ↦
        ‖⟪slaterModeVec (appendModes hLe x R.1), Ψ⟫_ℂ‖ ^ 2)).mp hsub
  refine hsub'.congr fun R ↦ ?_
  by_cases hPR : P R
  · rw [Set.indicator_of_mem hPR]
  · rw [Set.indicator_of_notMem hPR, slaterModeVec_eq_zero_of_not_injective hPR,
      inner_zero_left, norm_zero, zero_pow (by decide)]

theorem summable_norm_rdmTerm {n M N : ℕ} (Ψ : SlaterSector n N) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) :
    Summable fun R : {R : Fin (N - M) → WaveletMode n // StrictMono R} ↦
      ‖rdmTerm Ψ hLe x y R.1‖ := by
  have hx := summable_norm_inner_slaterModeVec_sq Ψ hLe x
  have hy := summable_norm_inner_slaterModeVec_sq Ψ hLe y
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) ((hx.add hy).div_const 2)
  rw [rdmTerm_def, norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖⟪slaterModeVec (appendModes hLe x R.1), Ψ⟫_ℂ‖ -
    ‖⟪slaterModeVec (appendModes hLe y R.1), Ψ⟫_ℂ‖)]

theorem summable_rdmTerm {n M N : ℕ} (Ψ : SlaterSector n N) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) :
    Summable fun R : {R : Fin (N - M) → WaveletMode n // StrictMono R} ↦ rdmTerm Ψ hLe x y R.1 :=
  (summable_norm_rdmTerm Ψ hLe x y).of_norm

/-- Reduced density matrix `ρ_S` (`Eqs. 583, 691`) of an `N`-particle Slater state `Ψ` restricted
to a box subset `S : Finset (Fin n)`, obtained by tracing out all modes outside `S`. -/
def reducedDensityMatState {n N : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N)
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) : ℂ := by
  classical
  exact if h : M₁ = M₂ ∧ M₁ ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S) then
    ∑' R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R ∧ ∀ j, (R j).box ∉ S},
      rdmTerm Ψ h.2.1 x (y ∘ Fin.cast h.1) R.1
  else 0

/-- Cumulative reduced density matrix `ρ_S^{cumul}` (`Eqs. 587, 695`) of an `N`-particle Slater
state `Ψ` restricted to a box subset `S : Finset (Fin n)`. -/
def cumulativeRDMState {n N : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N)
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) : ℂ := by
  classical
  exact if h : M₁ = M₂ ∧ M₁ ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S) then
    ∑' R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R},
      rdmTerm Ψ h.2.1 x (y ∘ Fin.cast h.1) R.1
  else 0

/-- Reduced density matrix `ρ_S` (`Eqs. 583, 691`) for the state `U^{∧ N} |α₀⟩`. -/
def reducedDensityMat {n N : ℕ} (S : Finset (Fin n)) (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) : ℂ :=
  reducedDensityMatState S (slaterMapEquiv U (slaterBasis n N α₀)) x y

/-- Cumulative reduced density matrix `ρ_S^{cumul}` (`Eqs. 587, 695`) for `U^{∧ N} |α₀⟩`. -/
def cumulativeRDM {n N : ℕ} (S : Finset (Fin n)) (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) : ℂ :=
  cumulativeRDMState S (slaterMapEquiv U (slaterBasis n N α₀)) x y

/-- Time-evolved reduced density matrix `ρ_S(t)` under `dressedPsiOp L hL hn hv t`. -/
def evolvedReducedDensityMat (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (S : Finset (Fin n))
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) : ℂ :=
  reducedDensityMat S (dressedPsiOp L hL hn hv t) α₀ x y

/-- Time-evolved cumulative RDM `ρ_S^{cumul}(t)` under `dressedPsiOp L hL hn hv t`. -/
def evolvedCumulativeRDM (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (S : Finset (Fin n))
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) : ℂ :=
  cumulativeRDM S (dressedPsiOp L hL hn hv t) α₀ x y

theorem reducedDensityMat_def {n N : ℕ} (S : Finset (Fin n))
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    reducedDensityMat S U α₀ x y =
      reducedDensityMatState S (slaterMapEquiv U (slaterBasis n N α₀)) x y := by rfl

theorem cumulativeRDM_def {n N : ℕ} (S : Finset (Fin n))
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    cumulativeRDM S U α₀ x y =
      cumulativeRDMState S (slaterMapEquiv U (slaterBasis n N α₀)) x y := by rfl

theorem evolvedReducedDensityMat_def (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (S : Finset (Fin n))
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    evolvedReducedDensityMat L hL hn hv t S α₀ x y =
      reducedDensityMat S (dressedPsiOp L hL hn hv t) α₀ x y := by rfl

theorem evolvedCumulativeRDM_def (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (S : Finset (Fin n))
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    evolvedCumulativeRDM L hL hn hv t S α₀ x y =
      cumulativeRDM S (dressedPsiOp L hL hn hv t) α₀ x y := by rfl

theorem reducedDensityMatState_eq_tsum {n M N : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N)
    (hLe : M ≤ N) {x y : Fin M → WaveletMode n}
    (hx : ∀ i, (x i).box ∈ S) (hy : ∀ i, (y i).box ∈ S) :
    reducedDensityMatState S Ψ x y =
      ∑' R : {R : Fin (N - M) → WaveletMode n // StrictMono R ∧ ∀ j, (R j).box ∉ S},
        rdmTerm Ψ hLe x y R.1 := by
  unfold reducedDensityMatState
  rw [dite_eq_left ⟨rfl, hLe, hx, hy⟩]; rfl

theorem cumulativeRDMState_eq_tsum {n M N : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N)
    (hLe : M ≤ N) {x y : Fin M → WaveletMode n}
    (hx : ∀ i, (x i).box ∈ S) (hy : ∀ i, (y i).box ∈ S) :
    cumulativeRDMState S Ψ x y =
      ∑' R : {R : Fin (N - M) → WaveletMode n // StrictMono R}, rdmTerm Ψ hLe x y R.1 := by
  unfold cumulativeRDMState
  rw [dite_eq_left ⟨rfl, hLe, hx, hy⟩]; rfl

theorem reducedDensityMat_fun_eq {n N : ℕ} (S : Finset (Fin n))
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) :
    (fun {M₁ M₂} ↦ reducedDensityMat S U α₀ (M₁ := M₁) (M₂ := M₂)) =
      fun {M₁ M₂} ↦ reducedDensityMatState S (slaterMapEquiv U (slaterBasis n N α₀))
        (M₁ := M₁) (M₂ := M₂) := by
  funext M₁ M₂ x y; rfl

theorem cumulativeRDM_fun_eq {n N : ℕ} (S : Finset (Fin n))
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) :
    (fun {M₁ M₂} ↦ cumulativeRDM S U α₀ (M₁ := M₁) (M₂ := M₂)) =
      fun {M₁ M₂} ↦ cumulativeRDMState S (slaterMapEquiv U (slaterBasis n N α₀))
        (M₁ := M₁) (M₂ := M₂) := by
  funext M₁ M₂ x y; rfl

theorem reducedDensityMatState_eq_tsum_of_cond {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) {M₁ M₂ : ℕ} {x : Fin M₁ → WaveletMode n} {y : Fin M₂ → WaveletMode n}
    (h : M₁ = M₂ ∧ M₁ ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S)) :
    reducedDensityMatState S Ψ x y =
      ∑' R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R ∧ ∀ j, (R j).box ∉ S},
        rdmTerm Ψ h.2.1 x (y ∘ Fin.cast h.1) R.1 := by
  unfold reducedDensityMatState; rw [dite_eq_left h]

theorem cumulativeRDMState_eq_tsum_of_cond {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) {M₁ M₂ : ℕ} {x : Fin M₁ → WaveletMode n} {y : Fin M₂ → WaveletMode n}
    (h : M₁ = M₂ ∧ M₁ ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S)) :
    cumulativeRDMState S Ψ x y =
      ∑' R : {R : Fin (N - M₁) → WaveletMode n // StrictMono R},
        rdmTerm Ψ h.2.1 x (y ∘ Fin.cast h.1) R.1 := by
  unfold cumulativeRDMState; rw [dite_eq_left h]

theorem reducedDensityMatState_eq_zero_of_not {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) {M₁ M₂ : ℕ} {x : Fin M₁ → WaveletMode n} {y : Fin M₂ → WaveletMode n}
    (h : ¬ (M₁ = M₂ ∧ M₁ ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S))) :
    reducedDensityMatState S Ψ x y = 0 := by
  unfold reducedDensityMatState; rw [dite_eq_right h]

theorem cumulativeRDMState_eq_zero_of_not {n N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) {M₁ M₂ : ℕ} {x : Fin M₁ → WaveletMode n} {y : Fin M₂ → WaveletMode n}
    (h : ¬ (M₁ = M₂ ∧ M₁ ≤ N ∧ (∀ i, (x i).box ∈ S) ∧ (∀ i, (y i).box ∈ S))) :
    cumulativeRDMState S Ψ x y = 0 := by
  unfold cumulativeRDMState; rw [dite_eq_right h]

/-- Particle-number mismatch vanishing (`main.tex` L635) for `reducedDensityMatState`. -/
theorem reducedDensityMatState_of_ne {n N : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N)
    {M₁ M₂ : ℕ} (hne : M₁ ≠ M₂) (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    reducedDensityMatState S Ψ x y = 0 := by
  unfold reducedDensityMatState; rw [dite_eq_right fun h ↦ hne h.1]

/-- Particle-number mismatch vanishing (`main.tex` L635) for `cumulativeRDMState`. -/
theorem cumulativeRDMState_of_ne {n N : ℕ} (S : Finset (Fin n)) (Ψ : SlaterSector n N)
    {M₁ M₂ : ℕ} (hne : M₁ ≠ M₂) (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    cumulativeRDMState S Ψ x y = 0 := by
  unfold cumulativeRDMState; rw [dite_eq_right fun h ↦ hne h.1]

theorem cumulativeRDM_of_ne {n N : ℕ} (S : Finset (Fin n))
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (hne : M₁ ≠ M₂) (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    cumulativeRDM S U α₀ x y = 0 :=
  cumulativeRDMState_of_ne S _ hne x y

theorem evolvedCumulativeRDM_of_ne (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (S : Finset (Fin n))
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {M₁ M₂ : ℕ} (hne : M₁ ≠ M₂) (x : Fin M₁ → WaveletMode n) (y : Fin M₂ → WaveletMode n) :
    evolvedCumulativeRDM L hL hn hv t S α₀ x y = 0 :=
  cumulativeRDM_of_ne S _ α₀ hne x y

/-- Equivalence between the unconstrained ambient sum in `cumulativeRDMState` and the disjoint-mode
sum over `Disjoint (Set.range R) (Set.range x) ∧ Disjoint (Set.range R) (Set.range y)`
(`main.tex` L643–649). -/
theorem cumulativeRDMState_eq_disjoint_tsum {n M N : ℕ} (S : Finset (Fin n))
    (Ψ : SlaterSector n N) (hLe : M ≤ N) {x y : Fin M → WaveletMode n}
    (hx : ∀ i, (x i).box ∈ S) (hy : ∀ i, (y i).box ∈ S) :
    cumulativeRDMState S Ψ x y =
      ∑' R : {R : Fin (N - M) → WaveletMode n // StrictMono R ∧
        Disjoint (Set.range R) (Set.range x) ∧ Disjoint (Set.range R) (Set.range y)},
        rdmTerm Ψ hLe x y R.1 := by
  rw [cumulativeRDMState_eq_tsum S Ψ hLe hx hy]
  let P : {R : Fin (N - M) → WaveletMode n // StrictMono R} → Prop :=
    fun R ↦ Disjoint (Set.range R.1) (Set.range x) ∧ Disjoint (Set.range R.1) (Set.range y)
  let e : {R : Fin (N - M) → WaveletMode n // StrictMono R ∧
      Disjoint (Set.range R) (Set.range x) ∧ Disjoint (Set.range R) (Set.range y)} ≃
      {R : {R : Fin (N - M) → WaveletMode n // StrictMono R} // P R} :=
    { toFun := fun R ↦ ⟨⟨R.1, R.2.1⟩, R.2.2⟩
      invFun := fun R ↦ ⟨R.1.1, R.1.2, R.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.tsum_eq]
  refine (tsum_subtype_eq_of_support_subset (s := {R | P R}) fun R hne ↦ ?_).symm
  by_contra hP
  apply hne
  rw [rdmTerm_def]
  by_cases hdx : Disjoint (Set.range R.1) (Set.range x)
  · have hdy : ¬ Disjoint (Set.range R.1) (Set.range y) := fun h ↦ hP ⟨hdx, h⟩
    have hni : ¬ Function.Injective (appendModes hLe y R.1) := fun hi ↦
      hdy ((appendModes_injective_iff hLe y R.1).mp hi).2.2
    rw [slaterModeVec_eq_zero_of_not_injective hni, inner_zero_left, map_zero, mul_zero]
  · have hni : ¬ Function.Injective (appendModes hLe x R.1) := fun hi ↦
      hdx ((appendModes_injective_iff hLe x R.1).mp hi).2.2
    rw [slaterModeVec_eq_zero_of_not_injective hni, inner_zero_left, zero_mul]

/-- Canonical sorted `N`-tuple obtained from an injective concatenation `appendModes hLe x R`. -/
def sortedAppendModes {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) (hInj : Function.Injective (appendModes hLe x R)) :
    {α : Fin N → WaveletMode n // StrictMono α} :=
  ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
    ⟨appendModes hLe x R, hInj⟩).1

theorem appendModes_injective_of_box_disjoint {n M N : ℕ} (hLe : M ≤ N) (b : Fin n)
    {x : Fin M → WaveletMode n} {R : Fin (N - M) → WaveletMode n}
    (hx_mono : StrictMono x) (hR_mono : StrictMono R)
    (hx_box : ∀ i, (x i).box = b) (hR_box : ∀ j, (R j).box ≠ b) :
    Function.Injective (appendModes hLe x R) := by
  rw [appendModes_injective_iff]
  refine ⟨hx_mono.injective, hR_mono.injective, Set.disjoint_left.mpr ?_⟩
  rintro w ⟨j, rfl⟩ ⟨i, hi⟩
  exact hR_box j (by rw [← hi, hx_box i])

/-- For a singleton box `S = {b}`, `reducedDensityMatState {b}` agrees identically with the
canonical sorted-basis partial trace `∑' R, ⟪|sort(x ∪ R)⟩, Ψ⟫ ⟨Ψ, |sort(y ∪ R)⟩⟫`, with zero sign
discrepancy because the block-swap permutation moving `x` or `y` past the modes strictly to the
left of box `b` depends only on `R`. -/
theorem reducedDensityMatState_singleton_eq_sorted {n M N : ℕ} (b : Fin n) (Ψ : SlaterSector n N)
    (hLe : M ≤ N) {x y : Fin M → WaveletMode n}
    (hx_mono : StrictMono x) (hy_mono : StrictMono y)
    (hx_box : ∀ i, (x i).box = b) (hy_box : ∀ i, (y i).box = b) :
    reducedDensityMatState {b} Ψ x y =
      ∑' R : {R : Fin (N - M) → WaveletMode n // StrictMono R ∧ ∀ j, (R j).box ≠ b},
        ⟪slaterBasis n N (sortedAppendModes hLe x R.1
          (appendModes_injective_of_box_disjoint hLe b hx_mono R.2.1 hx_box R.2.2)), Ψ⟫_ℂ *
        starRingEnd ℂ ⟪slaterBasis n N (sortedAppendModes hLe y R.1
          (appendModes_injective_of_box_disjoint hLe b hy_mono R.2.1 hy_box R.2.2)), Ψ⟫_ℂ := by
  rw [reducedDensityMatState_eq_tsum {b} Ψ hLe (fun i ↦ Finset.mem_singleton.mpr (hx_box i))
    (fun i ↦ Finset.mem_singleton.mpr (hy_box i))]
  let eR : {R : Fin (N - M) → WaveletMode n // StrictMono R ∧ ∀ j, (R j).box ∉ ({b} : Finset _)} ≃
      {R : Fin (N - M) → WaveletMode n // StrictMono R ∧ ∀ j, (R j).box ≠ b} :=
    { toFun := fun R ↦ ⟨R.1, R.2.1, fun j ↦ by simpa using R.2.2 j⟩
      invFun := fun R ↦ ⟨R.1, R.2.1, fun j ↦ by simpa using R.2.2 j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eR.tsum_eq]
  refine tsum_congr fun R ↦ ?_
  classical
  set k : ℕ := (Finset.univ.filter fun j : Fin (N - M) ↦ (R.1 j).box < b).card
  have hk_le : k ≤ N - M :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hR_box_mono : Monotone fun j : Fin (N - M) ↦ (R.1 j).box := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rcases (WaveletMode.lt_iff _ _).mp (R.2.1 hlt) with h | h
      · exact h.le
      · exact h.1.le
  have hlt_iff (j : Fin (N - M)) : (R.1 j).box < b ↔ j.val < k := by
    have hfilt : Finset.univ.filter (fun j : Fin (N - M) ↦ (R.1 j).box < b) =
        Finset.univ.filter (fun j : Fin (N - M) ↦ j.val < k) := by
      have hsub_or : ∀ a c : Fin (N - M), (R.1 c).box < b → a ≤ c → (R.1 a).box < b :=
        fun a c hc hac ↦ lt_of_le_of_lt (hR_box_mono hac) hc
      by_contra hne
      have hcard_eq : (Finset.univ.filter (fun j : Fin (N - M) ↦ j.val < k)).card = k := by
        refine (Finset.card_bij (s := Finset.univ.filter fun j : Fin (N - M) ↦ j.val < k)
          (t := (Finset.univ : Finset (Fin k)))
          (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans ?_
        exact Finset.card_fin k
      have hex : ∃ a : Fin (N - M), (R.1 a).box < b ∧ ¬ a.val < k := by
        by_contra hall; push Not at hall
        have hss : Finset.univ.filter (fun j : Fin (N - M) ↦ (R.1 j).box < b) ⊆
            Finset.univ.filter (fun j : Fin (N - M) ↦ j.val < k) := fun j hj ↦ by
          rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hall j hj.2⟩
        exact hne (Finset.eq_of_subset_of_card_le hss (by rw [hcard_eq]))
      obtain ⟨a, ha_box, ha_ge⟩ := hex
      have hss : Finset.univ.filter (fun j : Fin (N - M) ↦ j.val < k) ⊂
          Finset.univ.filter (fun j : Fin (N - M) ↦ (R.1 j).box < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ hne heq.symm⟩
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hsub_or j a ha_box (Fin.le_def.mpr (by omega))⟩
      have hlt_card := Finset.card_lt_card hss
      rw [hcard_eq] at hlt_card; exact lt_irrefl k hlt_card
    have := Finset.ext_iff.mp hfilt j
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  let blockSwap : Equiv.Perm (Fin N) :=
    { toFun := fun i ↦
        if h1 : i.val < M then ⟨k + i.val, by omega⟩
        else if h2 : i.val < M + k then ⟨i.val - M, by omega⟩
        else i
      invFun := fun i ↦
        if h1 : i.val < k then ⟨M + i.val, by omega⟩
        else if h2 : i.val < k + M then ⟨i.val - k, by omega⟩
        else i
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        by_cases h1 : i.val < M
        · have hk : ¬ (k + i.val) < k := by omega
          have hkm : (k + i.val) < k + M := by omega
          simp only [h1, ↓reduceDIte, hk, hkm]
          omega
        · by_cases h2 : i.val < M + k
          · have hlt : (i.val - M) < k := by omega
            simp only [h1, ↓reduceDIte, h2, hlt]
            omega
          · have hk : ¬ i.val < k := by omega
            have hkm : ¬ i.val < k + M := by omega
            simp [h1, h2, hk, hkm]
      right_inv := fun i ↦ Fin.ext <| by
        dsimp only
        by_cases h1 : i.val < k
        · have hm : ¬ (M + i.val) < M := by omega
          have hmk : (M + i.val) < M + k := by omega
          simp only [h1, ↓reduceDIte, hm, hmk]
          omega
        · by_cases h2 : i.val < k + M
          · have hlt : (i.val - k) < M := by omega
            simp only [h1, ↓reduceDIte, h2, hlt]
            omega
          · have hm : ¬ i.val < M := by omega
            have hmk : ¬ i.val < M + k := by omega
            simp [h1, h2, hm, hmk] }
  have hsorted (z : Fin M → WaveletMode n) (hz_mono : StrictMono z) (hz_box : ∀ i, (z i).box = b) :
      StrictMono (appendModes hLe z R.1 ∘ blockSwap.symm) := by
    have hval (i : Fin N) :
        (appendModes hLe z R.1 (blockSwap.symm i)) =
          if h1 : i.val < k then R.1 ⟨i.val, by omega⟩
          else if h2 : i.val < k + M then z ⟨i.val - k, by omega⟩
          else R.1 ⟨i.val - M, by omega⟩ := by
      dsimp only [blockSwap, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
      split_ifs with h1 h2
      · have hidx : (⟨M + i.val, by omega⟩ : Fin N) =
            Fin.cast (Nat.add_sub_of_le hLe) (Fin.natAdd M ⟨i.val, by omega⟩) := by
          ext; simp
        rw [hidx, appendModes_natAdd]
      · have hidx : (⟨i.val - k, by omega⟩ : Fin N) =
            Fin.cast (Nat.add_sub_of_le hLe) (Fin.castAdd (N - M) ⟨i.val - k, by omega⟩) := by
          ext; simp
        rw [hidx, appendModes_castAdd]
      · have hidx : i = Fin.cast (Nat.add_sub_of_le hLe) (Fin.natAdd M ⟨i.val - M, by omega⟩) := by
          ext; simp; omega
        conv_lhs => rw [hidx]
        rw [appendModes_natAdd]
    intro i₁ i₂ hij
    change appendModes hLe z R.1 (blockSwap.symm i₁) < appendModes hLe z R.1 (blockSwap.symm i₂)
    rw [hval i₁, hval i₂]
    have hlt : i₁.val < i₂.val := hij
    split_ifs with h1 h2 h3 h4 h5
    · exact R.2.1 (Fin.mk_lt_mk.mpr (by omega))
    · rw [WaveletMode.lt_iff]; left; rw [hz_box]; exact (hlt_iff _).mpr h1
    · exact R.2.1 (Fin.mk_lt_mk.mpr (by omega))
    · omega
    · exact hz_mono (Fin.mk_lt_mk.mpr (by omega))
    · rw [WaveletMode.lt_iff]; left; rw [hz_box]
      have hge : ¬ (R.1 ⟨i₂.val - M, by omega⟩).box < b := by
        rw [hlt_iff]; simp; omega
      have hne : (R.1 ⟨i₂.val - M, by omega⟩).box ≠ b := by
        simpa using R.2.2 ⟨i₂.val - M, by omega⟩
      exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
    · omega
    · omega
    · exact R.2.1 (Fin.mk_lt_mk.mpr (by omega))
  have hvec (z : Fin M → WaveletMode n) (hz_mono : StrictMono z) (hz_box : ∀ i, (z i).box = b)
      (hInj : Function.Injective (appendModes hLe z R.1)) :
      slaterModeVec (appendModes hLe z R.1) =
        ((Equiv.Perm.sign blockSwap : ℤ) : ℂ) •
          slaterBasis n N (sortedAppendModes hLe z R.1 hInj) := by
    let αz : {α : Fin N → WaveletMode n // StrictMono α} :=
      ⟨appendModes hLe z R.1 ∘ blockSwap.symm, hsorted z hz_mono hz_box⟩
    have hcomp : appendModes hLe z R.1 = αz.1 ∘ blockSwap := by
      funext i; simp [αz]
    have hαeq : sortedAppendModes hLe z R.1 hInj = αz := by
      unfold sortedAppendModes
      rw [strictMonoProdPerm_symm_eq hInj αz blockSwap hcomp]
    rw [hαeq]; exact slaterModeVec_of_injective αz blockSwap hcomp
  rw [rdmTerm_def]
  have hInjx := appendModes_injective_of_box_disjoint hLe b hx_mono R.2.1 hx_box
    (fun j ↦ by simpa using R.2.2 j)
  have hInjy := appendModes_injective_of_box_disjoint hLe b hy_mono R.2.1 hy_box
    (fun j ↦ by simpa using R.2.2 j)
  rw [hvec x hx_mono hx_box hInjx, hvec y hy_mono hy_box hInjy, inner_smul_left, inner_smul_left,
    map_mul, map_intCast, map_intCast]
  linear_combination (⟪slaterBasis n N (sortedAppendModes hLe x R.1 hInjx), Ψ⟫_ℂ *
    starRingEnd ℂ ⟪slaterBasis n N (sortedAppendModes hLe y R.1 hInjy), Ψ⟫_ℂ) *
    sign_cast_sq blockSwap

theorem rdmTerm_cons_eq {n M N : ℕ} (Ψ : SlaterSector n N) (hLe' : M + 1 ≤ N)
    (w : WaveletMode n) (x y : Fin M → WaveletMode n)
    (R : Fin (N - (M + 1)) → WaveletMode n) :
    rdmTerm Ψ hLe' (Fin.cons w x) (Fin.cons w y) R =
      rdmTerm Ψ (by omega : M ≤ N) x y
        ((Fin.cons w R) ∘ Fin.cast (by omega : N - M = N - (M + 1) + 1)) := by
  have hLe : M ≤ N := by omega
  let hSub : N - M = N - (M + 1) + 1 := by omega
  let R' : Fin (N - M) → WaveletMode n := (Fin.cons w R) ∘ Fin.cast hSub
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun i ↦
        if h0 : i.val = 0 then ⟨M, by omega⟩
        else if hM : i.val ≤ M then ⟨i.val - 1, by omega⟩
        else i
      invFun := fun i ↦
        if hM : i.val < M then ⟨i.val + 1, by omega⟩
        else if hEq : i.val = M then ⟨0, by omega⟩
        else i
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases hM : i.val ≤ M
          · have hlt : i.val - 1 < M := by omega
            simp only [h0, ↓reduceDIte, hM, hlt]
            omega
          · have hnlt : ¬ i.val < M := by omega
            have hne : i.val ≠ M := by omega
            simp [h0, hM, hnlt, hne]
      right_inv := fun i ↦ Fin.ext <| by
        dsimp only
        by_cases hM : i.val < M
        · have hne0 : i.val + 1 ≠ 0 := by omega
          have hle : i.val + 1 ≤ M := by omega
          simp only [hM, ↓reduceDIte, hne0, hle]
          omega
        · by_cases hEq : i.val = M
          · simp [hEq]
          · have hne0 : i.val ≠ 0 := by omega
            have hnle : ¬ i.val ≤ M := by omega
            simp [hM, hEq, hne0, hnle] }
  have hact (z : Fin M → WaveletMode n) :
      appendModes hLe' (Fin.cons w z) R = appendModes hLe z R' ∘ σ := by
    funext i
    by_cases h0 : i.val = 0
    · have hi : i = Fin.cast (Nat.add_sub_of_le hLe') (Fin.castAdd (N - (M + 1)) 0) := by
        ext; simp [h0]
      have hσ : σ i = Fin.cast (Nat.add_sub_of_le hLe) (Fin.natAdd M ⟨0, by omega⟩) := by
        ext; simp [σ, h0]
      rw [hi, appendModes_castAdd, Fin.cons_zero, Function.comp_apply, ← hi, hσ,
        appendModes_natAdd]
      simp [R']
    · by_cases hM : i.val ≤ M
      · have hi : i = Fin.cast (Nat.add_sub_of_le hLe')
            (Fin.castAdd (N - (M + 1)) (Fin.succ ⟨i.val - 1, by omega⟩)) := by
          ext; simp; omega
        have hσ : σ i = Fin.cast (Nat.add_sub_of_le hLe)
            (Fin.castAdd (N - M) ⟨i.val - 1, by omega⟩) := by
          ext; simp [σ, h0, hM]
        rw [hi, appendModes_castAdd, Fin.cons_succ, Function.comp_apply, ← hi, hσ,
          appendModes_castAdd]
      · have hk0 : i.val - (M + 1) < N - (M + 1) := by have := i.isLt; omega
        let k₀ : Fin (N - (M + 1)) := ⟨i.val - (M + 1), hk0⟩
        have hi : i = Fin.cast (Nat.add_sub_of_le hLe') (Fin.natAdd (M + 1) k₀) := by
          ext; simp [k₀]; omega
        have hσ : σ i = Fin.cast (Nat.add_sub_of_le hLe)
            (Fin.natAdd M ⟨i.val - M, by have := i.isLt; omega⟩) := by
          ext; simp [σ, h0, hM]; omega
        rw [hi, appendModes_natAdd, Function.comp_apply, ← hi, hσ, appendModes_natAdd]
        have hcast : Fin.cast hSub ⟨i.val - M, by have := i.isLt; omega⟩ = Fin.succ k₀ := by
          ext; simp [k₀]; omega
        let consFun : Fin (N - (M + 1) + 1) → WaveletMode n := Fin.cons w R
        change R k₀ = consFun (Fin.cast hSub ⟨i.val - M, _⟩)
        rw [hcast]
        exact (Fin.cons_succ (α := fun _ ↦ WaveletMode n) w R k₀).symm
  rw [rdmTerm_def, rdmTerm_def, hact x, hact y, slaterModeVec_comp_perm, slaterModeVec_comp_perm,
    inner_smul_left, inner_smul_left, map_mul, map_intCast, map_intCast]
  linear_combination (⟪slaterModeVec (appendModes hLe x R'), Ψ⟫_ℂ *
    starRingEnd ℂ ⟪slaterModeVec (appendModes hLe y R'), Ψ⟫_ℂ) * sign_cast_sq σ

end Papers.arxiv_2303_17494

end
