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

import Papers.arxiv_2302_08896.GraphRealization
import Papers.arxiv_2302_08896.LaplacianProperties

/-!
# Equivalence of Block-by-Block and Iterative Kron Reduction

Formalizes Definition 1 and Remark 1 of Wang and Sun
(`arXiv:2302.08896v1`, following Sugiyama and Sato 2022) under standard Lean axioms:

1. **Single-vertex Schur complement**: `schurComplementOf_singleton_eq_iterativeKronStep` proves
   that block-by-block Schur complement eliminating a single vertex `k` coincides entrywise with
   `iterativeKronStep L k`.
2. **Crabtree–Haynsworth quotient identity**: `isUnit_eliminatedBlock_iterativeKronStep` and
   `iterativeKronStep_quotient_eq` prove that eliminating one vertex `k ∉ α` via
   `iterativeKronStep L k` preserves invertibility of the remaining eliminated block and yields
   the exact same Schur complement with respect to `α` as `schurComplementOf L α`.
3. **Explicit multi-step iterative Kron sequence (Definition 1 & Remark 1)**:
   - `iterativeKronSeq` defines the recursive sequence `L^0 = L`,
     `L^l = L^{l-1} / L^{l-1}[{k_l},{k_l}]` eliminating `k_l = n + 1 - l` (`l = 1, ..., n - |α|`),
     and `iterativeKronSeq_eq_schurComplementOf` /
     `iterativeKronSeq_weightedLaplacian_eq_schurComplementOf` prove that `L^{n - |α|}` coincides
     with `schurComplementOf L α`.
   - `iterativeKronList` defines multi-step iterative elimination over an arbitrary ordered list
     `ks : List V` of eliminated vertices, and `iterativeKronList_eq_schurComplementOf` /
     `iterativeKronList_weightedLaplacian_eq_schurComplementOf` prove equivalence with
     block-by-block Schur complement.

## Main declarations

- `eraseEquivNe`, `eraseEquivNe_apply`, `eraseEquivNe_symm_apply`
- `retainedSubFinset`, `mem_retainedSubFinset_iff`
- `retainedAfterStepEquiv`, `retainedAfterStepEquiv_apply`, `retainedAfterStepEquiv_symm_apply`
- `schurComplementOf_singleton_eq_iterativeKronStep`,
  `isUnit_eliminatedBlock_iterativeKronStep`, `iterativeKronStep_quotient_eq`
- `iterativeKronSeq`, `iterativeKronSeq_zero`, `iterativeKronSeq_succ`,
  `retainedPrefix`, `finPrefixEquiv`, `iterativeKronSeq_eq_schurComplementOf`,
  `iterativeKronSeq_weightedLaplacian_eq_schurComplementOf`
- `liftListNe`, `iterativeKronList`, `IterativeKronListPivots`,
  `IterativeKronListPivots_iff`, `iterativeKronList_eq_schurComplementOf`,
  `iterativeKronList_weightedLaplacian_eq_schurComplementOf`

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.08896v1`):
  - Section 3.2, Definition 1 (`templateArxiv.tex:189-195`):
    `iterativeKronSeq`, `iterativeKronSeq_zero`, `iterativeKronSeq_succ`.
  - Section 3.2, Remark 1 (`templateArxiv.tex:198-200`):
    `schurComplementOf_singleton_eq_iterativeKronStep`, `iterativeKronStep_quotient_eq`,
    `iterativeKronSeq_eq_schurComplementOf`,
    `iterativeKronSeq_weightedLaplacian_eq_schurComplementOf`,
    `iterativeKronList_eq_schurComplementOf`,
    `iterativeKronList_weightedLaplacian_eq_schurComplementOf`.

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
@[nolint defsWithUnderscore]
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
@[nolint defsWithUnderscore]
def retainedSubFinset (α : Finset V) (k : V) : Finset {v : V // v ≠ k} :=
  Finset.univ.filter fun w : {v : V // v ≠ k} ↦ w.1 ∈ α

/-- Membership characterization for `retainedSubFinset`. -/
@[simp, grind =]
theorem mem_retainedSubFinset_iff {α : Finset V} {k : V} {w : {v : V // v ≠ k}} :
    w ∈ retainedSubFinset α k ↔ w.1 ∈ α := by simp [retainedSubFinset]

/-- Canonical subtype equivalence identifying `retainedSubFinset α k` with `α` when `k ∉ α`. -/
@[nolint defsWithUnderscore]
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

/-- Eliminating a single vertex `k ∉ α` with `L k k ≠ 0` preserves invertibility of the remaining
eliminated block `eliminatedBlock (iterativeKronStep L k) (retainedSubFinset α k)`. -/
theorem isUnit_eliminatedBlock_iterativeKronStep (L : Matrix V V ℝ) (α : Finset V) (k : V)
    (hk_notMem : k ∉ α) (hk_diag : L k k ≠ 0) (hunit : IsUnit (eliminatedBlock L α)) :
    IsUnit (eliminatedBlock (iterativeKronStep L k) (retainedSubFinset α k)) := by
  let α' := retainedSubFinset α k; let L' := iterativeKronStep L k
  let M := eliminatedBlock L α; let M' := eliminatedBlock L' α'
  let eβ := elimSplitEquiv hk_notMem
  have hM_inj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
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
  have hM'_unit : IsUnit M' :=
    isUnit_eliminatedBlock_iterativeKronStep L α k hk_notMem hk_diag hunit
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

private lemma schurComplementOf_univ (L : Matrix V V ℝ) (i j : (Finset.univ : Finset V)) :
    schurComplementOf L Finset.univ i j = L i.1 j.1 := by
  have hempty : IsEmpty {v : V // v ∉ (Finset.univ : Finset V)} :=
    ⟨fun x ↦ x.2 (Finset.mem_univ x.1)⟩
  rw [schurComplementOf_def, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_empty, sub_zero,
    retainedBlock_def, Matrix.submatrix_apply]

private lemma schurComplementOf_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W]
    (L : Matrix V V ℝ) (e : W ≃ V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock L α)) (i j : Finset.univ.filter fun w : W ↦ e w ∈ α) :
    let α' : Finset W := Finset.univ.filter fun w : W ↦ e w ∈ α
    schurComplementOf (L.submatrix e e) α' i j =
      schurComplementOf L α ⟨e i.1, (Finset.mem_filter.mp i.2).2⟩
        ⟨e j.1, (Finset.mem_filter.mp j.2).2⟩ := by
  intro α'
  let f : {w : W // w ∉ α'} ≃ {v : V // v ∉ α} :=
    { toFun := fun w ↦ ⟨e w.1, fun hv ↦ w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
      invFun := fun v ↦ ⟨e.symm v.1, fun hw ↦
        v.2 (by simpa [α'] using (Finset.mem_filter.mp hw).2)⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1) }
  have hM_eq : eliminatedBlock (L.submatrix e e) α' = (eliminatedBlock L α).submatrix f f := by
    ext p q; simp [eliminatedBlock_def, Matrix.submatrix_apply, f]
  have hM_inv : (eliminatedBlock (L.submatrix e e) α')⁻¹ =
      ((eliminatedBlock L α)⁻¹).submatrix f f := by
    rw [hM_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.submatrix_mul_equiv _ _ _ f,
      Matrix.mul_nonsing_inv _ ((eliminatedBlock L α).isUnit_iff_isUnit_det.mp hunit)]
    ext p q
    simp [Matrix.one_apply]
  rw [schurComplementOf_def, schurComplementOf_def, Matrix.sub_apply, Matrix.sub_apply, hM_inv,
    Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp f]
  congr 1
  · simp [retainedBlock_def, Matrix.submatrix_apply]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp f]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [retainedElimBlock_def, Matrix.submatrix_apply, f]
    · simp [elimRetainedBlock_def, Matrix.submatrix_apply, f]

private lemma isUnit_eliminatedBlock_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W]
    (L : Matrix V V ℝ) (e : W ≃ V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock L α)) :
    IsUnit (eliminatedBlock (L.submatrix e e) (Finset.univ.filter fun w : W ↦ e w ∈ α)) := by
  let α' : Finset W := Finset.univ.filter fun w : W ↦ e w ∈ α
  let f : {w : W // w ∉ α'} ≃ {v : V // v ∉ α} :=
    { toFun := fun w ↦ ⟨e w.1, fun hv ↦ w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
      invFun := fun v ↦ ⟨e.symm v.1, fun hw ↦
        v.2 (by simpa [α'] using (Finset.mem_filter.mp hw).2)⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1) }
  have hM_eq : eliminatedBlock (L.submatrix e e) α' = (eliminatedBlock L α).submatrix f f := by
    ext p q; simp [eliminatedBlock_def, Matrix.submatrix_apply, f]
  rw [hM_eq]
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro y₁ y₂ hy
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hy' : eliminatedBlock L α *ᵥ (y₁ ∘ f.symm) = eliminatedBlock L α *ᵥ (y₂ ∘ f.symm) := by
    ext v
    have hfv := congrFun hy (f.symm v)
    simpa [Matrix.mulVec, dotProduct, ← Equiv.sum_comp f] using hfv
  have heq := hinj hy'
  ext w
  simpa using congrFun heq (f w)

private lemma schurComplementOf_eq_of_eq {L : Matrix V V ℝ} {S₁ S₂ : Finset V} (hS : S₁ = S₂)
    {x₁ y₁ : S₁} {x₂ y₂ : S₂} (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) :
    schurComplementOf L S₁ x₁ y₁ = schurComplementOf L S₂ x₂ y₂ := by
  subst hS
  congr 1 <;> exact Subtype.ext ‹_›

private lemma iterativeKronStep_realizedWeightedDigraph (G : FiniteWeightedDigraph V) (k : V)
    (hk : G.weightedLaplacian k k ≠ 0) :
    (realizedWeightedDigraph (iterativeKronStep G.weightedLaplacian k)).weightedLaplacian =
      iterativeKronStep G.weightedLaplacian k := by
  let α₀ : Finset V := Finset.univ.erase k
  let p₀ : {v : V // v ∉ α₀} := ⟨k, Finset.notMem_erase k Finset.univ⟩
  have hp_uniq : ∀ p : {v : V // v ∉ α₀}, p = p₀ := fun p ↦ Subtype.ext <| by
    by_contra hne; exact p.2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p.1⟩)
  have hmul0 : eliminatedBlock G.weightedLaplacian α₀ *
      (Matrix.of fun _ _ ↦ (G.weightedLaplacian k k)⁻¹) = 1 := by
    ext p q
    rw [hp_uniq p, hp_uniq q, Matrix.mul_apply,
      Fintype.sum_eq_single p₀ (fun r hr ↦ (hr (hp_uniq r)).elim),
      Matrix.one_apply_eq, eliminatedBlock_def, Matrix.submatrix_apply, Matrix.of_apply]
    exact mul_inv_cancel₀ hk
  have hmul0' : (Matrix.of fun _ _ ↦ (G.weightedLaplacian k k)⁻¹) *
      eliminatedBlock G.weightedLaplacian α₀ = 1 := by
    ext p q
    rw [hp_uniq p, hp_uniq q, Matrix.mul_apply,
      Fintype.sum_eq_single p₀ (fun r hr ↦ (hr (hp_uniq r)).elim),
      Matrix.one_apply_eq, eliminatedBlock_def, Matrix.submatrix_apply, Matrix.of_apply]
    exact inv_mul_cancel₀ hk
  have hunit0 : IsUnit (eliminatedBlock G.weightedLaplacian α₀) :=
    ⟨⟨_, _, hmul0, hmul0'⟩, rfl⟩
  obtain ⟨_, hoff_sc, hrow_sc, _⟩ :=
    schurComplementOf_weightedLaplacian_isLaplacian G α₀ hunit0
  let L' := iterativeKronStep G.weightedLaplacian k
  have hL'_eq : ∀ i j : {v : V // v ≠ k},
      L' i j = schurComplementOf G.weightedLaplacian α₀
        ((eraseEquivNe k).symm i) ((eraseEquivNe k).symm j) := fun i j ↦ by
    have h := schurComplementOf_singleton_eq_iterativeKronStep G.weightedLaplacian k hk
      ((eraseEquivNe k).symm i) ((eraseEquivNe k).symm j)
    simpa [L'] using h.symm
  refine realizedWeightedDigraph_weightedLaplacian_eq L' (fun i j hij ↦ ?_) (fun i ↦ ?_)
  · rw [hL'_eq i j]
    exact hoff_sc _ _ (fun h ↦ hij ((eraseEquivNe k).symm.injective h))
  · simp_rw [hL'_eq i]
    rw [Equiv.sum_comp (eraseEquivNe k).symm]
    exact hrow_sc _

end IterativeKronEquivalence

/-! ### 2. Arbitrary-order list iterative Kron reduction (Remark 1) -/

section ListIterativeKron

/-- Restrict a list of eliminated vertices `ks : List V` to `{v : V // v ≠ k}` by filtering out `k`.
-/
@[nolint defsWithUnderscore]
def liftListNe {V : Type*} [DecidableEq V] (k : V) (ks : List V) : List {v : V // v ≠ k} :=
  ks.filterMap fun v ↦ if hv : v = k then none else some ⟨v, hv⟩

/-- Membership characterization for `liftListNe`. -/
@[simp, grind =]
theorem mem_liftListNe_iff {V : Type*} [DecidableEq V] {k : V} {ks : List V}
    {w : {v : V // v ≠ k}} :
    w ∈ liftListNe k ks ↔ w.1 ∈ ks := by
  simp only [liftListNe, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, h⟩
    split_ifs at h with hvk
    cases h
    exact hv
  · intro hw
    refine ⟨w.1, hw, ?_⟩
    simp [w.2]

private lemma length_liftListNe_le {V : Type*} [DecidableEq V] (k : V) (ks : List V) :
    (liftListNe k ks).length ≤ ks.length := by
  induction ks with
  | nil => simp [liftListNe]
  | cons a l ih =>
    by_cases ha : a = k
    · simp only [liftListNe, List.filterMap_cons, ha, ↓reduceDIte, List.length_cons] at ih ⊢
      exact Nat.le_succ_of_le ih
    · simp only [liftListNe, List.filterMap_cons, ha, ↓reduceDIte, List.length_cons] at ih ⊢
      exact Nat.succ_le_succ ih

/-- Recursive multi-step iterative Kron reduction eliminating the ordered list `ks : List V`
one vertex at a time (`Remark 1`). -/
@[nolint defsWithUnderscore]
noncomputable def iterativeKronList {V : Type*} [DecidableEq V] (L : Matrix V V ℝ) :
    (ks : List V) → Matrix {v : V // v ∉ ks} {v : V // v ∉ ks} ℝ
  | [] => L.submatrix Subtype.val Subtype.val
  | k :: ks =>
    (iterativeKronList (iterativeKronStep L k) (liftListNe k ks)).submatrix
      (fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (List.mem_cons.mpr (.inl h))⟩,
        fun hmem ↦ x.2 (List.mem_cons.mpr (.inr (mem_liftListNe_iff.mp hmem)))⟩)
      (fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (List.mem_cons.mpr (.inl h))⟩,
        fun hmem ↦ x.2 (List.mem_cons.mpr (.inr (mem_liftListNe_iff.mp hmem)))⟩)
termination_by ks => ks.length
decreasing_by exact Nat.lt_succ_of_le (length_liftListNe_le k ks)

/-- Entrywise evaluation of `iterativeKronList` on the empty elimination list. -/
@[simp]
theorem iterativeKronList_nil {V : Type*} [DecidableEq V] (L : Matrix V V ℝ)
    (i j : {v : V // v ∉ ([] : List V)}) :
    iterativeKronList L [] i j = L i.1 j.1 := by
  rw [iterativeKronList]
  rfl

/-- Entrywise evaluation of `iterativeKronList` on `k :: ks`. -/
theorem iterativeKronList_cons {V : Type*} [DecidableEq V] (L : Matrix V V ℝ)
    (k : V) (ks : List V) (i j : {v : V // v ∉ k :: ks}) :
    iterativeKronList L (k :: ks) i j =
      iterativeKronList (iterativeKronStep L k) (liftListNe k ks)
        ⟨⟨i.1, fun h ↦ i.2 (List.mem_cons.mpr (.inl h))⟩,
          fun hmem ↦ i.2 (List.mem_cons.mpr (.inr (mem_liftListNe_iff.mp hmem)))⟩
        ⟨⟨j.1, fun h ↦ j.2 (List.mem_cons.mpr (.inl h))⟩,
          fun hmem ↦ j.2 (List.mem_cons.mpr (.inr (mem_liftListNe_iff.mp hmem)))⟩ := by
  rw [iterativeKronList]
  rfl

/-- Nonzero diagonal-pivot condition at every step of `iterativeKronList L ks`. -/
@[nolint defsWithUnderscore]
def IterativeKronListPivots {V : Type*} [DecidableEq V] : Matrix V V ℝ → List V → Prop
  | _, [] => True
  | L, k :: ks =>
    L k k ≠ 0 ∧ IterativeKronListPivots (iterativeKronStep L k) (liftListNe k ks)
termination_by _ ks => ks.length
decreasing_by exact Nat.lt_succ_of_le (length_liftListNe_le k ks)

/-- Base case of `IterativeKronListPivots` for the empty list. -/
theorem iterativeKronListPivots_nil {V : Type*} [DecidableEq V] (L : Matrix V V ℝ) :
    IterativeKronListPivots L [] ↔ True := by
  rw [IterativeKronListPivots]

/-- Inductive characterization of `IterativeKronListPivots` for `k :: ks`. -/
theorem iterativeKronListPivots_cons {V : Type*} [DecidableEq V] (L : Matrix V V ℝ)
    (k : V) (ks : List V) :
    IterativeKronListPivots L (k :: ks) ↔
      L k k ≠ 0 ∧ IterativeKronListPivots (iterativeKronStep L k) (liftListNe k ks) := by
  rw [IterativeKronListPivots]

/-- Unfolding characterization of `IterativeKronListPivots` across `module` boundaries. -/
theorem IterativeKronListPivots_iff {V : Type*} [DecidableEq V] (L : Matrix V V ℝ) :
    ∀ ks : List V, IterativeKronListPivots L ks ↔
      match ks with
      | [] => True
      | k :: ks => L k k ≠ 0 ∧ IterativeKronListPivots (iterativeKronStep L k) (liftListNe k ks)
  | [] => iterativeKronListPivots_nil L
  | k :: ks => iterativeKronListPivots_cons L k ks

private lemma isUnit_eliminatedBlock_congr {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} {S₁ S₂ : Finset V} (hS : S₁ = S₂)
    (h : IsUnit (eliminatedBlock L S₁)) : IsUnit (eliminatedBlock L S₂) := by
  subst hS; exact h

private lemma iterativeKronList_eq_schurComplementOf_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (L : Matrix V V ℝ) (ks : List V), ks.length ≤ n →
      IterativeKronListPivots L ks →
      IsUnit (eliminatedBlock L (Finset.univ.filter (· ∉ ks))) →
      ∀ i j : {v : V // v ∉ ks},
        iterativeKronList L ks i j =
          schurComplementOf L (Finset.univ.filter (· ∉ ks))
            ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
            ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩ := by
  intro n
  induction n with
  | zero =>
    intro V _ _ L ks hlen hpiv hunit i j
    have hnil : ks = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    have huniv : Finset.univ.filter (· ∉ ([] : List V)) = Finset.univ := by simp
    let i' : (Finset.univ : Finset V) := ⟨i.1, Finset.mem_univ i.1⟩
    let j' : (Finset.univ : Finset V) := ⟨j.1, Finset.mem_univ j.1⟩
    rw [iterativeKronList_nil, ← schurComplementOf_univ L i' j']
    exact (schurComplementOf_eq_of_eq huniv rfl rfl).symm
  | succ n ih =>
    intro V _ _ L ks hlen hpiv hunit i j
    cases ks with
    | nil =>
      have huniv : Finset.univ.filter (· ∉ ([] : List V)) = Finset.univ := by simp
      let i' : (Finset.univ : Finset V) := ⟨i.1, Finset.mem_univ i.1⟩
      let j' : (Finset.univ : Finset V) := ⟨j.1, Finset.mem_univ j.1⟩
      rw [iterativeKronList_nil, ← schurComplementOf_univ L i' j']
      exact (schurComplementOf_eq_of_eq huniv rfl rfl).symm
    | cons k ks =>
      rw [iterativeKronListPivots_cons] at hpiv
      rcases hpiv with ⟨hk_diag, hpiv'⟩
      let α : Finset V := Finset.univ.filter (· ∉ k :: ks)
      have hk_notMem : k ∉ α := by simp [α]
      have hlen' : (liftListNe k ks).length ≤ n := by
        have h1 : (liftListNe k ks).length ≤ ks.length := length_liftListNe_le k ks
        simp only [List.length_cons] at hlen
        omega
      let i' : {w : {v : V // v ≠ k} // w ∉ liftListNe k ks} :=
        ⟨⟨i.1, fun h ↦ i.2 (List.mem_cons.mpr (.inl h))⟩,
          fun hmem ↦ i.2 (List.mem_cons.mpr (.inr (mem_liftListNe_iff.mp hmem)))⟩
      let j' : {w : {v : V // v ≠ k} // w ∉ liftListNe k ks} :=
        ⟨⟨j.1, fun h ↦ j.2 (List.mem_cons.mpr (.inl h))⟩,
          fun hmem ↦ j.2 (List.mem_cons.mpr (.inr (mem_liftListNe_iff.mp hmem)))⟩
      have hunit_step := isUnit_eliminatedBlock_iterativeKronStep L α k hk_notMem hk_diag hunit
      have hih := ih (iterativeKronStep L k) (liftListNe k ks) hlen' hpiv'
        (isUnit_eliminatedBlock_congr (by
          ext w
          simp only [mem_retainedSubFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_liftListNe_iff, α, List.mem_cons, not_or]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.2, h⟩⟩) hunit_step)
        i' j'
      have hi'_mem : i'.1 ∈ retainedSubFinset α k := by
        simp only [mem_retainedSubFinset_iff, α, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_cons, not_or]
        exact ⟨i'.1.2, fun h ↦ i'.2 (mem_liftListNe_iff.mpr h)⟩
      have hj'_mem : j'.1 ∈ retainedSubFinset α k := by
        simp only [mem_retainedSubFinset_iff, α, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_cons, not_or]
        exact ⟨j'.1.2, fun h ↦ j'.2 (mem_liftListNe_iff.mpr h)⟩
      have hquot := iterativeKronStep_quotient_eq L α k hk_notMem hk_diag hunit
        ⟨i'.1, hi'_mem⟩ ⟨j'.1, hj'_mem⟩
      rw [iterativeKronList_cons, hih]
      refine Eq.trans ?_ (hquot.trans (schurComplementOf_eq_of_eq rfl rfl rfl))
      refine schurComplementOf_eq_of_eq ?_ rfl rfl
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_liftListNe_iff,
        mem_retainedSubFinset_iff, α, List.mem_cons, not_or]
      exact ⟨fun h ↦ ⟨w.2, h⟩, fun h ↦ h.2⟩

/-- **Multi-step iterative Kron reduction equals block-by-block Schur complement (`Remark 1`)**:
for any matrix `L` and ordered list `ks : List V` with nonzero intermediate pivots and invertible
eliminated block on `ks`, `iterativeKronList L ks` agrees entrywise with
`schurComplementOf L (Finset.univ.filter (· ∉ ks))`. -/
theorem iterativeKronList_eq_schurComplementOf {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (ks : List V)
    (hpiv : IterativeKronListPivots L ks)
    (hunit : IsUnit (eliminatedBlock L (Finset.univ.filter (· ∉ ks))))
    (i j : {v : V // v ∉ ks}) :
    iterativeKronList L ks i j =
      schurComplementOf L (Finset.univ.filter (· ∉ ks))
        ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩ :=
  iterativeKronList_eq_schurComplementOf_aux ks.length L ks le_rfl hpiv hunit i j

private lemma iterativeKronList_weightedLaplacian_pivots_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : FiniteWeightedDigraph V) (ks : List V), ks.length ≤ n →
      IsUnit (eliminatedBlock G.weightedLaplacian (Finset.univ.filter (· ∉ ks))) →
      IterativeKronListPivots G.weightedLaplacian ks := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G ks hlen _
    have hnil : ks = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact (iterativeKronListPivots_nil G.weightedLaplacian).mpr trivial
  | succ n ih =>
    intro V _ _ G ks hlen hunit
    cases ks with
    | nil => exact (iterativeKronListPivots_nil G.weightedLaplacian).mpr trivial
    | cons k ks =>
      let α : Finset V := Finset.univ.filter (· ∉ k :: ks)
      have hk_notMem : k ∉ α := by simp [α]
      have hnot_sink : ¬ isSink G.digraph k := fun hsink ↦
        hk_notMem (sink_mem_of_isUnit_eliminatedBlock G hunit k hsink)
      have hk_pos : 0 < G.weightedLaplacian k k :=
        weightedLaplacian_diag_pos_of_not_isSink G hnot_sink
      have hk_diag : G.weightedLaplacian k k ≠ 0 := ne_of_gt hk_pos
      let G' := realizedWeightedDigraph (iterativeKronStep G.weightedLaplacian k)
      have hG'_lap : G'.weightedLaplacian = iterativeKronStep G.weightedLaplacian k :=
        iterativeKronStep_realizedWeightedDigraph G k hk_diag
      have hunit_step := isUnit_eliminatedBlock_iterativeKronStep
        G.weightedLaplacian α k hk_notMem hk_diag hunit
      have hlen' : (liftListNe k ks).length ≤ n := by
        have h1 : (liftListNe k ks).length ≤ ks.length := length_liftListNe_le k ks
        simp only [List.length_cons] at hlen
        omega
      have hpiv' := ih G' (liftListNe k ks) hlen'
        (isUnit_eliminatedBlock_congr (by
          ext w
          simp only [mem_retainedSubFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_liftListNe_iff, α, List.mem_cons, not_or]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.2, h⟩⟩) (hG'_lap ▸ hunit_step))
      rw [hG'_lap] at hpiv'
      exact (iterativeKronListPivots_cons G.weightedLaplacian k ks).mpr ⟨hk_diag, hpiv'⟩

/-- For a weighted directed graph `G`, whenever `eliminatedBlock G.weightedLaplacian α` is
invertible (`α = Finset.univ.filter (· ∉ ks)`), **every** intermediate step in any elimination
order `ks : List V` has a strictly positive diagonal pivot and `iterativeKronList
G.weightedLaplacian ks` equals `schurComplementOf G.weightedLaplacian α` (`Remark 1`). -/
theorem iterativeKronList_weightedLaplacian_eq_schurComplementOf {V : Type*} [Fintype V]
    [DecidableEq V] (G : FiniteWeightedDigraph V) (ks : List V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian (Finset.univ.filter (· ∉ ks)))) :
    IterativeKronListPivots G.weightedLaplacian ks ∧
      ∀ i j : {v : V // v ∉ ks},
        iterativeKronList G.weightedLaplacian ks i j =
          schurComplementOf G.weightedLaplacian (Finset.univ.filter (· ∉ ks))
            ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
            ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩ := by
  have hpiv := iterativeKronList_weightedLaplacian_pivots_aux ks.length G ks le_rfl hunit
  exact ⟨hpiv, iterativeKronList_eq_schurComplementOf G.weightedLaplacian ks hpiv hunit⟩

end ListIterativeKron

/-! ### 3. Explicit Definition 1 sequence `L^l` on `Fin n` -/

section SequenceIterativeKron

/-- The prefix retained subset `{0, ..., m - 1} : Finset (Fin n)`. -/
@[nolint defsWithUnderscore]
def retainedPrefix (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < m

/-- Membership characterization for `retainedPrefix`. -/
@[simp, grind =]
theorem mem_retainedPrefix_iff {n m : ℕ} {i : Fin n} :
    i ∈ retainedPrefix n m ↔ i.1 < m := by simp [retainedPrefix]

/-- Canonical equivalence `Fin m ≃ retainedPrefix n m` for `m ≤ n`. -/
@[nolint defsWithUnderscore]
def finPrefixEquiv {n m : ℕ} (hm : m ≤ n) : Fin m ≃ retainedPrefix n m where
  toFun i := ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, mem_retainedPrefix_iff.mpr i.2⟩
  invFun i := ⟨i.1.1, mem_retainedPrefix_iff.mp i.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

/-- Forward evaluation of `finPrefixEquiv`. -/
@[simp, grind =]
theorem finPrefixEquiv_apply {n m : ℕ} (hm : m ≤ n) (i : Fin m) :
    (finPrefixEquiv hm i).1.1 = i.1 := by
  unfold finPrefixEquiv
  rfl

private def castSubLast {n l : ℕ} (h : n - l ≠ 0) :
    Fin (n - (l + 1)) → {v : Fin (n - l) // v ≠ ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero h)
      zero_lt_one⟩} :=
  fun i ↦ ⟨⟨i.1, by omega⟩, fun heq ↦ by
    have := congrArg Fin.val heq
    dsimp only at this
    omega⟩

private def equivSubLast {n l : ℕ} (h : n - l ≠ 0) :
    Fin (n - (l + 1)) ≃ {v : Fin (n - l) // v ≠ ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero h)
      zero_lt_one⟩} where
  toFun := castSubLast h
  invFun v := ⟨v.1.1, by
    have h1 : v.1.1 < n - l := v.1.2
    have h2 : v.1.1 ≠ n - l - 1 := fun heq ↦ v.2 (Fin.ext heq)
    omega⟩
  left_inv i := Fin.ext rfl
  right_inv v := Subtype.ext (Fin.ext rfl)

/-- **Iterative Kron reduction sequence (`Definition 1`, eq. `(4)`)**:
given `L : Matrix (Fin n) (Fin n) ℝ`, defines `L^l : Matrix (Fin (n - l)) (Fin (n - l)) ℝ`
by `L^0 = L` and `L^{l+1} = L^l / L^l[{k_{l+1}}, {k_{l+1}}]` eliminating the last index
`k_{l+1} = n - l - 1` (i.e., `n + 1 - (l + 1)` in 1-indexed notation) at each step. -/
@[nolint defsWithUnderscore]
noncomputable def iterativeKronSeq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (l : ℕ) → Matrix (Fin (n - l)) (Fin (n - l)) ℝ
  | 0 => L
  | l + 1 =>
    if h : n - l = 0 then 0
    else
      let k : Fin (n - l) := ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one⟩
      (iterativeKronStep (iterativeKronSeq L l) k).submatrix (castSubLast h) (castSubLast h)

/-- Base case `L^0 = L` of `iterativeKronSeq` (`Definition 1`). -/
@[simp]
theorem iterativeKronSeq_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    iterativeKronSeq L 0 = L := by
  unfold iterativeKronSeq
  rfl

/-- Entrywise recursive step `L^{l+1}` of `iterativeKronSeq` (`Definition 1`). -/
theorem iterativeKronSeq_succ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) {l : ℕ} (hl : l < n)
    (i j : Fin (n - (l + 1))) :
    iterativeKronSeq L (l + 1) i j =
      let k : Fin (n - l) := ⟨n - l - 1, Nat.sub_lt (Nat.sub_pos_of_lt hl) zero_lt_one⟩
      iterativeKronStep (iterativeKronSeq L l) k
        ⟨⟨i.1, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp [k] at this; omega⟩
        ⟨⟨j.1, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp [k] at this; omega⟩ := by
  have h : n - l ≠ 0 := Nat.sub_ne_zero_of_lt hl
  unfold iterativeKronSeq
  simp only [h, ↓reduceDIte, Matrix.submatrix_apply, castSubLast]

private lemma iterativeKronSeq_step_invariant {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) (hl : l < n - m)
    (hunit : IsUnit (eliminatedBlock (iterativeKronSeq L l) (retainedPrefix (n - l) m)))
    (hpiv : (iterativeKronSeq L l) ⟨n - l - 1, Nat.sub_lt (by omega) zero_lt_one⟩
      ⟨n - l - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ≠ 0) :
    IsUnit (eliminatedBlock (iterativeKronSeq L (l + 1)) (retainedPrefix (n - (l + 1)) m)) ∧
      ∀ i j : Fin m,
        schurComplementOf (iterativeKronSeq L (l + 1)) (retainedPrefix (n - (l + 1)) m)
            (finPrefixEquiv (by omega) i) (finPrefixEquiv (by omega) j) =
          schurComplementOf (iterativeKronSeq L l) (retainedPrefix (n - l) m)
            (finPrefixEquiv (by omega) i) (finPrefixEquiv (by omega) j) := by
  have hl_n : l < n := by omega
  have hne : n - l ≠ 0 := Nat.sub_ne_zero_of_lt hl_n
  let k : Fin (n - l) := ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero hne) zero_lt_one⟩
  let αl := retainedPrefix (n - l) m
  have hk_notMem : k ∉ αl := by
    simp only [αl, mem_retainedPrefix_iff, k]; omega
  have hunit_step := isUnit_eliminatedBlock_iterativeKronStep
    (iterativeKronSeq L l) αl k hk_notMem hpiv hunit
  let e := equivSubLast hne
  have hfilter : (Finset.univ.filter fun w : Fin (n - (l + 1)) ↦
      e w ∈ retainedSubFinset αl k) = retainedPrefix (n - (l + 1)) m := by
    ext w
    simp [αl, e, equivSubLast, castSubLast]
  have hL_succ : iterativeKronSeq L (l + 1) =
      (iterativeKronStep (iterativeKronSeq L l) k).submatrix e e := by
    ext a b
    rw [iterativeKronSeq_succ L hl_n a b, Matrix.submatrix_apply]
    rfl
  have hunit_next : IsUnit (eliminatedBlock (iterativeKronSeq L (l + 1))
      (retainedPrefix (n - (l + 1)) m)) := by
    rw [hL_succ, ← hfilter]
    exact isUnit_eliminatedBlock_submatrix_equiv _ e _ hunit_step
  refine ⟨hunit_next, fun i j ↦ ?_⟩
  have hi_mem : i.1 < n - (l + 1) := by omega
  have hj_mem : j.1 < n - (l + 1) := by omega
  have hsub := schurComplementOf_submatrix_equiv
    (iterativeKronStep (iterativeKronSeq L l) k) e (retainedSubFinset αl k) hunit_step
    ⟨⟨i.1, hi_mem⟩, by simp [αl, e, equivSubLast, castSubLast]⟩
    ⟨⟨j.1, hj_mem⟩, by simp [αl, e, equivSubLast, castSubLast]⟩
  have hquot := iterativeKronStep_quotient_eq (iterativeKronSeq L l) αl k hk_notMem hpiv hunit
    ⟨e ⟨i.1, hi_mem⟩, by simp [αl, e, equivSubLast, castSubLast]⟩
    ⟨e ⟨j.1, hj_mem⟩, by simp [αl, e, equivSubLast, castSubLast]⟩
  rw [hL_succ]
  refine (schurComplementOf_eq_of_eq hfilter.symm
    (x₂ := ⟨⟨i.1, hi_mem⟩, by simp [αl, e, equivSubLast, castSubLast]⟩)
    (y₂ := ⟨⟨j.1, hj_mem⟩, by simp [αl, e, equivSubLast, castSubLast]⟩) rfl rfl).trans ?_
  rw [hsub]
  refine (schurComplementOf_eq_of_eq rfl
    (x₂ := ⟨e ⟨i.1, hi_mem⟩, by simp [αl, e, equivSubLast, castSubLast]⟩)
    (y₂ := ⟨e ⟨j.1, hj_mem⟩, by simp [αl, e, equivSubLast, castSubLast]⟩) rfl rfl).trans ?_
  rw [hquot]
  exact schurComplementOf_eq_of_eq rfl (Fin.ext rfl) (Fin.ext rfl)

/-- **Multi-step Definition 1 equivalence (`Remark 1`)**:
for any `L : Matrix (Fin n) (Fin n) ℝ` and `m ≤ n`, if `eliminatedBlock L (retainedPrefix n m)`
is invertible and every iterative step `l < n - m` has a nonzero diagonal pivot, then
`L^{n - m} = iterativeKronSeq L (n - m)` agrees entrywise with
`schurComplementOf L (retainedPrefix n m)`. -/
theorem iterativeKronSeq_eq_schurComplementOf {n m : ℕ} (hm : m ≤ n)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hunit : IsUnit (eliminatedBlock L (retainedPrefix n m)))
    (hpiv : ∀ l : ℕ, (hl : l < n - m) →
      (iterativeKronSeq L l)
        ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one⟩
        ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one⟩ ≠ 0)
    (i j : Fin m) :
    iterativeKronSeq L (n - m) (Fin.cast (by omega) i) (Fin.cast (by omega) j) =
      schurComplementOf L (retainedPrefix n m)
        (finPrefixEquiv hm i) (finPrefixEquiv hm j) := by
  have hinv : ∀ (t : ℕ) (ht : t ≤ n - m),
      IsUnit (eliminatedBlock (iterativeKronSeq L t) (retainedPrefix (n - t) m)) ∧
        ∀ a b : Fin m,
          schurComplementOf (iterativeKronSeq L t) (retainedPrefix (n - t) m)
              (finPrefixEquiv (by omega) a) (finPrefixEquiv (by omega) b) =
            schurComplementOf L (retainedPrefix n m)
              (finPrefixEquiv hm a) (finPrefixEquiv hm b) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨?_, fun a b ↦ ?_⟩
      · simpa using hunit
      · rfl
    | succ t ih =>
      obtain ⟨hu_t, heq_t⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨hu_s, heq_s⟩ :=
        iterativeKronSeq_step_invariant L t (by omega) hu_t (hpiv t (by omega))
      exact ⟨hu_s, fun a b ↦ (heq_s a b).trans (heq_t a b)⟩
  obtain ⟨_, heq⟩ := hinv (n - m) le_rfl
  have hfin : retainedPrefix (n - (n - m)) m = Finset.univ := by
    ext x
    simp only [mem_retainedPrefix_iff, Finset.mem_univ, iff_true]
    omega
  rw [← heq i j]
  symm
  refine (schurComplementOf_eq_of_eq hfin
    (x₂ := ⟨(finPrefixEquiv (by omega : m ≤ n - (n - m)) i).1, Finset.mem_univ _⟩)
    (y₂ := ⟨(finPrefixEquiv (by omega : m ≤ n - (n - m)) j).1, Finset.mem_univ _⟩)
    rfl rfl).trans ?_
  rw [schurComplementOf_univ]
  exact congrArg₂ (iterativeKronSeq L (n - m)) (Fin.ext rfl) (Fin.ext rfl)

/-- **Definition 1 & Remark 1 for weighted directed graphs**:
for any `G : FiniteWeightedDigraph (Fin n)` and `m ≤ n`, whenever
`eliminatedBlock G.weightedLaplacian (retainedPrefix n m)` is invertible, every step `l < n - m` of
`iterativeKronSeq G.weightedLaplacian` has a strictly positive diagonal pivot and
`iterativeKronSeq G.weightedLaplacian (n - m)` coincides with
`schurComplementOf G.weightedLaplacian (retainedPrefix n m)`. -/
theorem iterativeKronSeq_weightedLaplacian_eq_schurComplementOf {n m : ℕ} (hm : m ≤ n)
    (G : FiniteWeightedDigraph (Fin n))
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian (retainedPrefix n m))) :
    (∀ l : ℕ, (hl : l < n - m) →
      0 < (iterativeKronSeq G.weightedLaplacian l)
        ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one⟩
        ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one⟩) ∧
      ∀ i j : Fin m,
        iterativeKronSeq G.weightedLaplacian (n - m)
            (Fin.cast (by omega) i) (Fin.cast (by omega) j) =
          schurComplementOf G.weightedLaplacian (retainedPrefix n m)
            (finPrefixEquiv hm i) (finPrefixEquiv hm j) := by
  have hstate : ∀ t : ℕ, t ≤ n - m →
      ∃ Gt : FiniteWeightedDigraph (Fin (n - t)),
        Gt.weightedLaplacian = iterativeKronSeq G.weightedLaplacian t ∧
          IsUnit (eliminatedBlock Gt.weightedLaplacian (retainedPrefix (n - t) m)) := by
    intro t ht
    induction t with
    | zero => exact ⟨G, rfl, hunit⟩
    | succ t ih =>
      obtain ⟨Gt, hGt_lap, hGt_unit⟩ := ih (Nat.le_of_succ_le ht)
      have hl_n : t < n := by omega
      have hne : n - t ≠ 0 := Nat.sub_ne_zero_of_lt hl_n
      let k : Fin (n - t) := ⟨n - t - 1, Nat.sub_lt (Nat.pos_of_ne_zero hne) zero_lt_one⟩
      have hk_notMem : k ∉ retainedPrefix (n - t) m := by
        simp only [mem_retainedPrefix_iff, k]; omega
      have hnot_sink : ¬ isSink Gt.digraph k := fun hsink ↦
        hk_notMem (sink_mem_of_isUnit_eliminatedBlock Gt hGt_unit k hsink)
      have hk_pos : 0 < Gt.weightedLaplacian k k :=
        weightedLaplacian_diag_pos_of_not_isSink Gt hnot_sink
      have hk_diag : Gt.weightedLaplacian k k ≠ 0 := ne_of_gt hk_pos
      let Gstep := realizedWeightedDigraph (iterativeKronStep Gt.weightedLaplacian k)
      have hGstep_lap : Gstep.weightedLaplacian = iterativeKronStep Gt.weightedLaplacian k :=
        iterativeKronStep_realizedWeightedDigraph Gt k hk_diag
      let e := equivSubLast hne
      let Gnext : FiniteWeightedDigraph (Fin (n - (t + 1))) :=
        { digraph := { Adj := fun a b ↦ Gstep.digraph.Adj (e a) (e b) }
          decAdj := fun a b ↦ inferInstanceAs (Decidable (Gstep.digraph.Adj (e a) (e b)))
          loopless := fun a h ↦ Gstep.loopless.not_adj_self (e a) h
          weight := fun ed ↦ Gstep.weight ⟨(e ed.1.1, e ed.1.2), ed.2⟩
          weight_pos := fun ed ↦ Gstep.weight_pos ⟨(e ed.1.1, e ed.1.2), ed.2⟩ }
      have hGnext_lap : Gnext.weightedLaplacian =
          Gstep.weightedLaplacian.submatrix e e := by
        ext a b
        rcases eq_or_ne a b with rfl | hab
        · rw [Matrix.submatrix_apply, weightedLaplacian_apply_diag, weightedLaplacian_apply_diag,
            Matrix.outWeight_def, Matrix.outWeight_def, ← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases h : Gnext.digraph.Adj a c
          · have h' : Gstep.digraph.Adj (e a) (e c) := h
            simp [FiniteWeightedDigraph.adjMatrix_apply, h', Gnext]
          · have h' : ¬ Gstep.digraph.Adj (e a) (e c) := h
            simp [FiniteWeightedDigraph.adjMatrix_apply, h, h']
        · rw [Matrix.submatrix_apply, weightedLaplacian_apply_of_ne Gnext hab,
            weightedLaplacian_apply_of_ne Gstep (fun h ↦ hab (e.injective h))]
          by_cases h : Gnext.digraph.Adj a b
          · have h' : Gstep.digraph.Adj (e a) (e b) := h
            simp [FiniteWeightedDigraph.adjMatrix_apply, h', Gnext]
          · have h' : ¬ Gstep.digraph.Adj (e a) (e b) := h
            simp [FiniteWeightedDigraph.adjMatrix_apply, h, h']
      have hGnext_seq : Gnext.weightedLaplacian = iterativeKronSeq G.weightedLaplacian (t + 1) := by
        rw [hGnext_lap, hGstep_lap, hGt_lap]
        ext a b
        rw [Matrix.submatrix_apply, iterativeKronSeq_succ G.weightedLaplacian hl_n a b]
        rfl
      have hunit_step := isUnit_eliminatedBlock_iterativeKronStep
        Gt.weightedLaplacian (retainedPrefix (n - t) m) k hk_notMem hk_diag hGt_unit
      have hfilter : (Finset.univ.filter fun w : Fin (n - (t + 1)) ↦
          e w ∈ retainedSubFinset (retainedPrefix (n - t) m) k) =
          retainedPrefix (n - (t + 1)) m := by
        ext w
        simp [e, equivSubLast, castSubLast]
      have hunit_next : IsUnit (eliminatedBlock Gnext.weightedLaplacian
          (retainedPrefix (n - (t + 1)) m)) := by
        rw [hGnext_lap, ← hfilter]
        exact isUnit_eliminatedBlock_submatrix_equiv _ e _ (hGstep_lap ▸ hunit_step)
      exact ⟨Gnext, hGnext_seq, hunit_next⟩
  have hpiv_pos : ∀ l : ℕ, (hl : l < n - m) →
      0 < (iterativeKronSeq G.weightedLaplacian l)
        ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one⟩
        ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one⟩ := by
    intro l hl
    obtain ⟨Gl, hGl_lap, hGl_unit⟩ := hstate l (Nat.le_of_lt hl)
    have hne : n - l ≠ 0 := by omega
    let k : Fin (n - l) := ⟨n - l - 1, Nat.sub_lt (Nat.pos_of_ne_zero hne) zero_lt_one⟩
    have hk_notMem : k ∉ retainedPrefix (n - l) m := by
      simp only [mem_retainedPrefix_iff, k]; omega
    have hnot_sink : ¬ isSink Gl.digraph k := fun hsink ↦
      hk_notMem (sink_mem_of_isUnit_eliminatedBlock Gl hGl_unit k hsink)
    rw [← hGl_lap]
    exact weightedLaplacian_diag_pos_of_not_isSink Gl hnot_sink
  exact ⟨hpiv_pos, iterativeKronSeq_eq_schurComplementOf hm G.weightedLaplacian hunit
    fun l hl ↦ ne_of_gt (hpiv_pos l hl)⟩

end SequenceIterativeKron

end Papers.arxiv_2302_08896
