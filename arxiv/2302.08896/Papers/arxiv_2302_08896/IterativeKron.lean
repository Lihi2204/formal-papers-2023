module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohan Wang, Zhiyong Sun, "Modelling and
   Kron reduction of power flow networks in directed graphs", arXiv:2302.08896 (v1),
   https://arxiv.org/abs/2302.08896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08896.Defs

/-!
# Equivalence of Block-by-Block and Iterative Kron Reduction

Formalizes Definition 1 and Remark 1 of Wang and Sun
(`arXiv:2302.08896v1`, following Sugiyama and Sato 2022) under standard Lean axioms:

1. **Single-vertex Schur complement**: `schurComplementOf_singleton_eq_iterativeKronStep` proves
   that block-by-block Schur complement eliminating a single vertex `k` coincides entrywise with
   `iterativeKronStep L k`.
2. **Crabtree–Haynsworth quotient identity**: `iterativeKronStep_quotient_eq` proves that
   eliminating one vertex `k ∉ α` via `iterativeKronStep L k` and then taking the Schur complement
   with respect to `α` yields the exact same reduced matrix as `schurComplementOf L α`.

## Main declarations

- `eraseEquivNe`, `eraseEquivNe_apply`, `eraseEquivNe_symm_apply`
- `retainedSubFinset`, `mem_retainedSubFinset_iff`
- `retainedAfterStepEquiv`, `retainedAfterStepEquiv_apply`, `retainedAfterStepEquiv_symm_apply`
- `schurComplementOf_singleton_eq_iterativeKronStep`, `iterativeKronStep_quotient_eq`

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.08896v1`):
  - Section 3.2, Definition 1 & Remark 1:
    `schurComplementOf_singleton_eq_iterativeKronStep`, `iterativeKronStep_quotient_eq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix
open Finset

namespace Papers.arxiv_2302_08896

section IterativeKronEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical subtype equivalence between `{v : V // v ∈ Finset.univ.erase k}` and
`{v : V // v ≠ k}`. -/
def eraseEquivNe (k : V) : {v : V // v ∈ Finset.univ.erase k} ≃ {v : V // v ≠ k} where
  toFun x := ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
  invFun x := ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Forward evaluation of `eraseEquivNe`. -/
@[simp, grind =]
theorem eraseEquivNe_apply (k : V) (x : {v : V // v ∈ Finset.univ.erase k}) :
    (eraseEquivNe k x).1 = x.1 := by unfold eraseEquivNe; rfl

/-- Inverse evaluation of `eraseEquivNe`. -/
@[simp, grind =]
theorem eraseEquivNe_symm_apply (k : V) (x : {v : V // v ≠ k}) :
    ((eraseEquivNe k).symm x).1 = x.1 := by unfold eraseEquivNe; rfl

/-- The retained subset `α` viewed inside `{v : V // v ≠ k}`. -/
def retainedSubFinset (α : Finset V) (k : V) : Finset {v : V // v ≠ k} :=
  Finset.univ.filter fun w : {v : V // v ≠ k} ↦ w.1 ∈ α

/-- Membership characterization for `retainedSubFinset`. -/
@[simp, grind =]
theorem mem_retainedSubFinset_iff {α : Finset V} {k : V} {w : {v : V // v ≠ k}} :
    w ∈ retainedSubFinset α k ↔ w.1 ∈ α := by simp [retainedSubFinset]

/-- Canonical subtype equivalence identifying `retainedSubFinset α k` with `α` when `k ∉ α`. -/
def retainedAfterStepEquiv {α : Finset V} {k : V} (hk : k ∉ α) :
    {w : {v : V // v ≠ k} // w ∈ retainedSubFinset α k} ≃ α where
  toFun x := ⟨x.1.1, mem_retainedSubFinset_iff.mp x.2⟩
  invFun u := ⟨⟨u.1, fun h ↦ hk (h ▸ u.2)⟩, mem_retainedSubFinset_iff.mpr u.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Forward evaluation of `retainedAfterStepEquiv`. -/
@[simp, grind =]
theorem retainedAfterStepEquiv_apply {α : Finset V} {k : V} (hk : k ∉ α)
    (x : {w : {v : V // v ≠ k} // w ∈ retainedSubFinset α k}) :
    (retainedAfterStepEquiv hk x).1 = x.1.1 := by unfold retainedAfterStepEquiv; rfl

/-- Inverse evaluation of `retainedAfterStepEquiv`. -/
@[simp, grind =]
theorem retainedAfterStepEquiv_symm_apply {α : Finset V} {k : V} (hk : k ∉ α) (u : α) :
    ((retainedAfterStepEquiv hk).symm u).1.1 = u.1 := by unfold retainedAfterStepEquiv; rfl

/-- Eliminating a single vertex `k` via `schurComplementOf L (Finset.univ.erase k)` agrees
entrywise with `iterativeKronStep L k`. -/
theorem schurComplementOf_singleton_eq_iterativeKronStep (L : Matrix V V ℝ) (k : V)
    (hk : L k k ≠ 0) (i j : {v : V // v ∈ Finset.univ.erase k}) :
    schurComplementOf L (Finset.univ.erase k) i j =
      iterativeKronStep L k (eraseEquivNe k i) (eraseEquivNe k j) := by
  let α := Finset.univ.erase k
  let p₀ : {v : V // v ∉ α} := ⟨k, Finset.notMem_erase k Finset.univ⟩
  have hp_uniq : ∀ p : {v : V // v ∉ α}, p = p₀ := fun p ↦ Subtype.ext <| by
    by_contra hne; exact p.2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p.1⟩)
  have hinv : (eliminatedBlock L α)⁻¹ = Matrix.of fun _ _ ↦ (L k k)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; ext p q
    rw [hp_uniq p, hp_uniq q, Matrix.mul_apply,
      Fintype.sum_eq_single p₀ (fun r hr ↦ (hr (hp_uniq r)).elim),
      Matrix.one_apply_eq, eliminatedBlock_def, Matrix.submatrix_apply, Matrix.of_apply]
    exact mul_inv_cancel₀ hk
  rw [schurComplementOf_def, iterativeKronStep_def, Matrix.sub_apply, hinv, Matrix.mul_apply,
    Fintype.sum_eq_single p₀ (fun r hr ↦ (hr (hp_uniq r)).elim), Matrix.mul_apply,
    Fintype.sum_eq_single p₀ (fun r hr ↦ (hr (hp_uniq r)).elim)]
  simp only [retainedBlock_def, retainedElimBlock_def, elimRetainedBlock_def,
    Matrix.submatrix_apply, Matrix.of_apply, eraseEquivNe_apply, div_eq_mul_inv, p₀]
  ring

private def elimSplitEquiv {α : Finset V} {k : V} (hk : k ∉ α) :
    Unit ⊕ {w : {v : V // v ≠ k} // w ∉ retainedSubFinset α k} ≃ {v : V // v ∉ α} where
  toFun
    | Sum.inl () => ⟨k, hk⟩
    | Sum.inr w => ⟨w.1.1, fun hmem ↦ w.2 (mem_retainedSubFinset_iff.mpr hmem)⟩
  invFun r :=
    if hr : r.1 = k then Sum.inl ()
    else Sum.inr ⟨⟨r.1, hr⟩, fun hmem ↦ r.2 (mem_retainedSubFinset_iff.mp hmem)⟩
  left_inv x := by cases x with | inl u => cases u; simp | inr w => simp [w.1.2]
  right_inv r := by
    by_cases hr : r.1 = k
    · simp only [hr, ↓reduceDIte]; exact Subtype.ext hr.symm
    · simp [hr]

private lemma sum_rank1_elim_eq {ι : Type*} [Fintype ι] (a b c : ℝ) (f g h : ι → ℝ) :
    a * ((b - ∑ q : ι, h q * g q) / c) + ∑ q : ι, f q * g q =
      (a * b / c) + ∑ q : ι, (f q - a * h q / c) * g q := by
  have h1 : a * ((b - ∑ q : ι, h q * g q) / c) = a * b / c - ∑ q : ι, (a * h q / c) * g q := by
    rw [sub_div, mul_sub, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h1, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Crabtree–Haynsworth single-step elimination identity: eliminating a single vertex `k ∉ α` via
`iterativeKronStep L k` and then taking the Schur complement with respect to the retained subset
`α` yields the exact same reduced matrix as `schurComplementOf L α` (`Remark 1`). -/
theorem iterativeKronStep_quotient_eq (L : Matrix V V ℝ) (α : Finset V) (k : V)
    (hk_notMem : k ∉ α) (hk_diag : L k k ≠ 0) (hunit : IsUnit (eliminatedBlock L α))
    (i j : {w : {v : V // v ≠ k} // w ∈ retainedSubFinset α k}) :
    schurComplementOf (iterativeKronStep L k) (retainedSubFinset α k) i j =
      schurComplementOf L α
        (retainedAfterStepEquiv hk_notMem i) (retainedAfterStepEquiv hk_notMem j) := by
  let α' := retainedSubFinset α k; let L' := iterativeKronStep L k
  let M := eliminatedBlock L α; let M' := eliminatedBlock L' α'
  let eβ := elimSplitEquiv hk_notMem
  have hM_inj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hM'_unit : IsUnit M' := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro y₁ y₂ hy
    have hy0 : M' *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
    let d : {w : {v : V // v ≠ k} // w ∉ α'} → ℝ := fun q ↦ y₁ q - y₂ q
    let z : {v : V // v ∉ α} → ℝ := fun r ↦ match eβ.symm r with
      | Sum.inl () => (0 - ∑ q : {w : {v : V // v ≠ k} // w ∉ α'}, L k q.1.1 * d q) / L k k
      | Sum.inr q => d q
    have hz_inl : z (eβ (Sum.inl ())) =
        (0 - ∑ q : {w : {v : V // v ≠ k} // w ∉ α'}, L k q.1.1 * d q) / L k k := by simp [z]
    have hz_inr : ∀ q : {w : {v : V // v ≠ k} // w ∉ α'}, z (eβ (Sum.inr q)) = d q :=
      fun q ↦ by simp [z]
    have hMz : M *ᵥ z = 0 := by
      ext r; rw [Pi.zero_apply, ← eβ.apply_symm_apply r]
      cases eβ.symm r with
      | inl u =>
        cases u
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eβ, Fintype.sum_sum_type,
          Fintype.sum_unique (ι := Unit)]
        simp only [hz_inl, hz_inr]
        simp only [M, eliminatedBlock_def, Matrix.submatrix_apply, eβ, elimSplitEquiv,
          Equiv.coe_fn_mk]
        rw [mul_div_cancel₀ _ hk_diag]; ring
      | inr p =>
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eβ, Fintype.sum_sum_type,
          Fintype.sum_unique (ι := Unit)]
        simp only [hz_inl, hz_inr]
        have hp_row : (M' *ᵥ d) p = 0 := congrFun hy0 p
        rw [Matrix.mulVec, dotProduct] at hp_row
        simp only [M, M', eliminatedBlock_def, Matrix.submatrix_apply, eβ, elimSplitEquiv,
          Equiv.coe_fn_mk] at hp_row ⊢
        simp only [L', iterativeKronStep_def] at hp_row
        rw [sum_rank1_elim_eq, hp_row]; ring
    have hz0 : z = 0 := hM_inj (hMz.trans (Matrix.mulVec_zero M).symm)
    ext q; exact sub_eq_zero.mp (by change d q = 0; rw [← hz_inr q, hz0, Pi.zero_apply])
  let j₀ := retainedAfterStepEquiv hk_notMem j; let i₀ := retainedAfterStepEquiv hk_notMem i
  let x : {v : V // v ∉ α} → ℝ := M⁻¹ *ᵥ (fun r ↦ elimRetainedBlock L α r j₀)
  let x' : {w : {v : V // v ≠ k} // w ∉ α'} → ℝ := M'⁻¹ *ᵥ (fun r' ↦ elimRetainedBlock L' α' r' j)
  have hMx : M *ᵥ x = fun r ↦ elimRetainedBlock L α r j₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec]
  have hM'x' : M' *ᵥ x' = fun r' ↦ elimRetainedBlock L' α' r' j := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M' (M'.isUnit_iff_isUnit_det.mp hM'_unit),
      Matrix.one_mulVec]
  let xtilde : {v : V // v ∉ α} → ℝ := fun r ↦ match eβ.symm r with
    | Sum.inl () => (L k j₀.1 - ∑ q : {w : {v : V // v ≠ k} // w ∉ α'}, L k q.1.1 * x' q) / L k k
    | Sum.inr q => x' q
  have hxtilde_inl : xtilde (eβ (Sum.inl ())) =
      (L k j₀.1 - ∑ q : {w : {v : V // v ≠ k} // w ∉ α'}, L k q.1.1 * x' q) / L k k := by
    simp [xtilde]
  have hxtilde_inr : ∀ q : {w : {v : V // v ≠ k} // w ∉ α'}, xtilde (eβ (Sum.inr q)) = x' q :=
    fun q ↦ by simp [xtilde]
  have hx_eq : xtilde = x := by
    apply hM_inj; rw [hMx]; ext r; rw [← eβ.apply_symm_apply r]
    cases eβ.symm r with
    | inl u =>
      cases u
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eβ, Fintype.sum_sum_type,
        Fintype.sum_unique (ι := Unit)]
      simp only [hxtilde_inl, hxtilde_inr]
      simp only [M, eliminatedBlock_def, elimRetainedBlock_def, Matrix.submatrix_apply,
        eβ, elimSplitEquiv, Equiv.coe_fn_mk]
      rw [mul_div_cancel₀ _ hk_diag]; ring
    | inr p =>
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eβ, Fintype.sum_sum_type,
        Fintype.sum_unique (ι := Unit)]
      simp only [hxtilde_inl, hxtilde_inr]
      have hp_eq := congrFun hM'x' p; rw [Matrix.mulVec, dotProduct] at hp_eq
      simp only [M, M', eliminatedBlock_def, elimRetainedBlock_def, Matrix.submatrix_apply,
        eβ, elimSplitEquiv, Equiv.coe_fn_mk, retainedAfterStepEquiv_apply, j₀] at hp_eq ⊢
      simp only [L', iterativeKronStep_def] at hp_eq
      rw [sum_rank1_elim_eq, hp_eq]; ring
  have hsc_orig : schurComplementOf L α i₀ j₀ =
      retainedBlock L α i₀ j₀ - ∑ r : {v : V // v ∉ α}, retainedElimBlock L α i₀ r * x r := by
    rw [schurComplementOf_def, Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have hsc_step : schurComplementOf L' α' i j = retainedBlock L' α' i j -
      ∑ p : {w : {v : V // v ≠ k} // w ∉ α'}, retainedElimBlock L' α' i p * x' p := by
    rw [schurComplementOf_def, Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]; rfl
  rw [hsc_step, hsc_orig, ← hx_eq, ← Equiv.sum_comp eβ, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  simp only [hxtilde_inl, hxtilde_inr]
  simp only [retainedBlock_def, retainedElimBlock_def, Matrix.submatrix_apply, eβ, elimSplitEquiv,
    Equiv.coe_fn_mk, retainedAfterStepEquiv_apply, i₀, j₀]
  simp only [L', iterativeKronStep_def]
  rw [sum_rank1_elim_eq]; ring

end IterativeKronEquivalence

end Papers.arxiv_2302_08896
