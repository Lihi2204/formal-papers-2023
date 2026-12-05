module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Santos, "Bounds on Binary
   Niederreiter-Rosenbloom-Tsfasman LCD codes", arXiv:2302.02037 (v1),
   https://arxiv.org/abs/2302.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02037.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Echelon Form and NRT Metric Equivalence

This module formalizes Theorem 1 (Section 2, Muniz 2011 Theorem 3.5) of
Welington Santos, *Bounds on Binary Niederreiter-Rosenbloom-Tsfasman LCD codes*
(`arXiv:2302.02037v1`), establishing that every `[n × s, k]` linear NRT code is NRT-equivalent to a
code admitting a generator matrix in block echelon form.

## Main declarations

* `IsBlockEchelonForm`: block echelon normal form for generator matrices in
  `Matrix (Fin k) (Fin n × Fin s) F`.
* `IsNRTEquiv`, `IsNRTEquiv.refl`, `IsNRTEquiv.trans`, `IsNRTEquiv.finrank_eq`,
  `IsNRTEquiv.nrtMinDist_eq`: NRT metric equivalence of linear array codes and invariance of
  dimension and minimum NRT distance.
* `alves_block_echelon_form`: Theorem 1 (`\label{marceloS}`, Muniz 2011 Theorem 3.5) reducing any
  `[n × s, k]` linear NRT code to an NRT-equivalent code with generator matrix in block echelon
  form.

## Source correspondence

* `main.tex`:
  * Theorem 1: `IsBlockEchelonForm`, `IsNRTEquiv`, `alves_block_echelon_form`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2302_02037

/-! ### 1. Block echelon form and NRT metric equivalence (Theorem 1) -/

section BlockEchelon

/-- A block generator matrix `G : Matrix (Fin k) (Fin n × Fin s) F` is in *block echelon form*
(Theorem 1) if:
(i) the nonzero rows of the first block `G_0` are distinct canonical vectors in strictly
    increasing NRT weight order at the top of `G`, and
(ii) whenever the last `t` rows of block `b` are zero, the last `t` rows of every earlier
    block `b' < b` are also zero. -/
def IsBlockEchelonForm {F : Type*} [Zero F] [One F] {k n s : ℕ} [NeZero n]
    (G : Matrix (Fin k) (Fin n × Fin s) F) : Prop :=
  (∃ (r : ℕ) (hr : r ≤ k) (c : Fin r → Fin s),
    StrictMono c ∧
    (∀ (i : Fin r) (j : Fin s),
      G ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ (0, j) =
        (Pi.single (c i) (1 : F) : Fin s → F) j) ∧
    (∀ i : Fin k, r ≤ i.val → ∀ j : Fin s, G i (0, j) = 0)) ∧
  (∀ (b : Fin n) (t : ℕ), t ≤ k →
    (∀ i : Fin k, k - t ≤ i.val → ∀ j : Fin s, G i (b, j) = 0) →
    ∀ b' : Fin n, b'.val < b.val →
      ∀ i : Fin k, k - t ≤ i.val → ∀ j : Fin s, G i (b', j) = 0)

/-- Two linear NRT codes `C, C' ≤ Matrix (Fin n) (Fin s) F` are *NRT equivalent* if there is an
`F`-linear equivalence of `Matrix (Fin n) (Fin s) F` preserving `nrtWeight` and mapping `C`
onto `C'`. -/
def IsNRTEquiv {F : Type*} [Field F] {n s : ℕ}
    (C C' : Submodule F (Matrix (Fin n) (Fin s) F)) : Prop :=
  ∃ e : Matrix (Fin n) (Fin s) F ≃ₗ[F] Matrix (Fin n) (Fin s) F,
    (∀ v, nrtWeight (e v) = nrtWeight v) ∧ C.map e.toLinearMap = C'

/-- `IsNRTEquiv` is reflexive. -/
theorem IsNRTEquiv.refl {F : Type*} [Field F] {n s : ℕ}
    (C : Submodule F (Matrix (Fin n) (Fin s) F)) : IsNRTEquiv C C :=
  ⟨LinearEquiv.refl F _, fun _ ↦ rfl, Submodule.map_id C⟩

/-- `IsNRTEquiv` is transitive. -/
theorem IsNRTEquiv.trans {F : Type*} [Field F] {n s : ℕ}
    {C₁ C₂ C₃ : Submodule F (Matrix (Fin n) (Fin s) F)}
    (h₁₂ : IsNRTEquiv C₁ C₂) (h₂₃ : IsNRTEquiv C₂ C₃) : IsNRTEquiv C₁ C₃ := by
  obtain ⟨e₁, hw₁, hm₁⟩ := h₁₂
  obtain ⟨e₂, hw₂, hm₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, fun v ↦ (hw₂ (e₁ v)).trans (hw₁ v), ?_⟩
  rw [LinearEquiv.coe_trans, Submodule.map_comp, hm₁, hm₂]

/-- NRT-equivalent codes have equal dimension. -/
theorem IsNRTEquiv.finrank_eq {F : Type*} [Field F] {n s : ℕ}
    {C C' : Submodule F (Matrix (Fin n) (Fin s) F)} (h : IsNRTEquiv C C') :
    Module.finrank F C' = Module.finrank F C := by
  obtain ⟨e, _, hm⟩ := h
  rw [← hm]
  exact (LinearEquiv.finrank_eq (e.submoduleMap C)).symm

/-- NRT-equivalent codes have equal minimum NRT distance. -/
theorem IsNRTEquiv.nrtMinDist_eq {F : Type*} [Field F] {n s : ℕ}
    {C C' : Submodule F (Matrix (Fin n) (Fin s) F)} (h : IsNRTEquiv C C') :
    nrtMinDist C' = nrtMinDist C := by
  obtain ⟨e, hw, hm⟩ := h
  rw [nrtMinDist_def, nrtMinDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, ← hm, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hev0, rfl⟩
    refine ⟨v, hv, fun hv0 ↦ hev0 (by simp [hv0]), (hw v).symm⟩
  · rintro ⟨v, hv, hv0, rfl⟩
    refine ⟨e v, ⟨v, hv, rfl⟩, fun hev0 ↦ hv0 (e.injective (by simpa using hev0)), hw v⟩

private def blockPermEquiv (F : Type*) [Field F] {n s : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin s) F ≃ₗ[F] Matrix (Fin n) (Fin s) F where
  toFun v := Matrix.of fun b j ↦ v (σ.symm b) j
  invFun v := Matrix.of fun b j ↦ v (σ b) j
  left_inv v := by ext b j; simp
  right_inv v := by ext b j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private theorem blockPermEquiv_apply {F : Type*} [Field F] {n s : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : Matrix (Fin n) (Fin s) F) (b : Fin n) (j : Fin s) :
    blockPermEquiv F σ v b j = v (σ.symm b) j := rfl

private theorem isNRTEquiv_map_blockPerm {F : Type*} [Field F] {n s : ℕ}
    (σ : Equiv.Perm (Fin n)) (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    IsNRTEquiv C (C.map (blockPermEquiv F σ).toLinearMap) :=
  ⟨blockPermEquiv F σ, fun v ↦
    Equiv.sum_comp σ.symm (fun b ↦ rowNrtWeight (v b)), rfl⟩

private def scaleCoordEquiv (F : Type*) [Field F] {s : ℕ} (a : Fin s) {α : F} (hα : α ≠ 0) :
    (Fin s → F) ≃ₗ[F] (Fin s → F) where
  toFun x j := if j = a then α * x j else x j
  invFun x j := if j = a then α⁻¹ * x j else x j
  left_inv x := by ext j; by_cases hj : j = a <;> simp [hj, inv_mul_cancel_left₀ hα]
  right_inv x := by ext j; by_cases hj : j = a <;> simp [hj, mul_inv_cancel_left₀ hα]
  map_add' x y := by ext j; by_cases hj : j = a <;> simp [hj, mul_add]
  map_smul' c x := by ext j; by_cases hj : j = a <;> simp [hj]; ring

private theorem rowNrtWeight_scaleCoordEquiv {F : Type*} [Field F] {s : ℕ} (a : Fin s) {α : F}
    (hα : α ≠ 0) (x : Fin s → F) :
    rowNrtWeight (scaleCoordEquiv F a hα x) = rowNrtWeight x := by
  apply le_antisymm
  · rw [rowNrtWeight_le_iff]
    intro j hj
    have h0 := (rowNrtWeight_le_iff x _).mp le_rfl j hj
    by_cases hja : j = a
    · subst hja; simp [scaleCoordEquiv, h0]
    · simp [scaleCoordEquiv, hja, h0]
  · rw [rowNrtWeight_le_iff]
    intro j hj
    have h0 : (if j = a then α * x j else x j) = 0 :=
      (rowNrtWeight_le_iff (scaleCoordEquiv F a hα x) _).mp le_rfl j hj
    split_ifs at h0 with hja
    · exact (mul_eq_zero.mp h0).resolve_left hα
    · exact h0

private def shearEquiv (F : Type*) [Field F] {s : ℕ} (a b : Fin s) (hab : a < b) (α : F) :
    (Fin s → F) ≃ₗ[F] (Fin s → F) where
  toFun x := x + (x b * α) • Pi.single a 1
  invFun x := x + (x b * (-α)) • Pi.single a 1
  left_inv x := by
    have hne : b ≠ a := ne_of_gt hab
    ext j
    by_cases hja : j = a
    · subst hja; simp [Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne hja]
  right_inv x := by
    have hne : b ≠ a := ne_of_gt hab
    ext j
    by_cases hja : j = a
    · subst hja; simp [Pi.single_eq_of_ne hne]
    · simp [Pi.single_eq_of_ne hja]
  map_add' x y := by ext j; simp [add_mul]; ring
  map_smul' c x := by ext j; simp; ring

private theorem rowNrtWeight_shearEquiv {F : Type*} [Field F] {s : ℕ} (a b : Fin s) (hab : a < b)
    (α : F) (x : Fin s → F) :
    rowNrtWeight (shearEquiv F a b hab α x) = rowNrtWeight x := by
  have hle : ∀ (β : F) (y : Fin s → F),
      rowNrtWeight (shearEquiv F a b hab β y) ≤ rowNrtWeight y := by
    intro β y
    by_cases hyb : y b = 0
    · have : shearEquiv F a b hab β y = y := by ext j; simp [shearEquiv, hyb]
      rw [this]
    · have hwb : b.val + 1 ≤ rowNrtWeight y := le_rowNrtWeight_of_ne_zero hyb
      calc rowNrtWeight (y + (y b * β) • Pi.single a 1)
          ≤ max (rowNrtWeight y) (rowNrtWeight ((y b * β) • Pi.single a 1)) :=
            rowNrtWeight_add_le _ _
        _ ≤ rowNrtWeight y := by
            refine max_le le_rfl ?_
            rw [rowNrtWeight_le_iff]
            intro j hj
            simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero]
            right
            apply Pi.single_eq_of_ne
            intro hja; subst hja; omega
  apply le_antisymm (hle α x)
  calc rowNrtWeight x
      = rowNrtWeight ((shearEquiv F a b hab α).symm (shearEquiv F a b hab α x)) := by
        rw [LinearEquiv.symm_apply_apply]
    _ = rowNrtWeight (shearEquiv F a b hab (-α) (shearEquiv F a b hab α x)) := rfl
    _ ≤ rowNrtWeight (shearEquiv F a b hab α x) := hle (-α) _

private def blockZeroEquiv (F : Type*) [Field F] {n s : ℕ} [NeZero n]
    (φ : (Fin s → F) ≃ₗ[F] (Fin s → F)) :
    Matrix (Fin n) (Fin s) F ≃ₗ[F] Matrix (Fin n) (Fin s) F where
  toFun v := Matrix.of fun b ↦ if b = 0 then φ (v 0) else v b
  invFun v := Matrix.of fun b ↦ if b = 0 then φ.symm (v 0) else v b
  left_inv v := by
    ext b j; by_cases hb : b = 0
    · subst hb
      have h0 : (Matrix.of fun b ↦ if b = 0 then φ (v 0) else v b) 0 = φ (v 0) := rfl
      simp [h0]
    · simp [hb]
  right_inv v := by
    ext b j; by_cases hb : b = 0
    · subst hb
      have h0 : (Matrix.of fun b ↦ if b = 0 then φ.symm (v 0) else v b) 0 = φ.symm (v 0) := rfl
      simp [h0]
    · simp [hb]
  map_add' u v := by
    ext b j; by_cases hb : b = 0
    · subst hb
      have h0 : (u + v) 0 = u 0 + v 0 := rfl
      simp [h0, map_add]
    · simp [hb]
  map_smul' c v := by
    ext b j; by_cases hb : b = 0
    · subst hb
      have h0 : (c • v) 0 = c • v 0 := rfl
      simp [h0, map_smul]
    · simp [hb]

private theorem isNRTEquiv_map_blockZero {F : Type*} [Field F] {n s : ℕ} [NeZero n]
    (φ : (Fin s → F) ≃ₗ[F] (Fin s → F)) (hφ : ∀ x, rowNrtWeight (φ x) = rowNrtWeight x)
    (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    IsNRTEquiv C (C.map (blockZeroEquiv F (n := n) φ).toLinearMap) := by
  refine ⟨blockZeroEquiv F (n := n) φ, fun v ↦ ?_, rfl⟩
  rw [nrtWeight_def, nrtWeight_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b = 0
  · subst hb
    have hrow : blockZeroEquiv F (n := n) φ v 0 = φ (v 0) := by ext j; simp [blockZeroEquiv]
    rw [hrow, hφ]
  · have hrow : blockZeroEquiv F (n := n) φ v b = v b := by ext j; simp [blockZeroEquiv, hb]
    rw [hrow]

private theorem exists_rowNrtIso_canonical_subspace {F : Type*} [Field F] {s : ℕ}
    (W : Submodule F (Fin s → F)) :
    ∃ (φ : (Fin s → F) ≃ₗ[F] (Fin s → F)) (c : Fin (Module.finrank F W) → Fin s),
      (∀ x, rowNrtWeight (φ x) = rowNrtWeight x) ∧
      StrictMono c ∧
      W.map φ.toLinearMap = Submodule.span F (Set.range fun i ↦ Pi.single (c i) (1 : F)) := by
  classical
  -- Induction on s (coordinate dimension) from right to left!
  induction s with
  | zero =>
      have hW0 : Module.finrank F W = 0 := by
        have := Submodule.finrank_le W
        simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
        omega
      refine ⟨LinearEquiv.refl F _, fun i ↦ Fin.elim0 (hW0 ▸ i), fun _ ↦ rfl,
        fun i ↦ Fin.elim0 (hW0 ▸ i), ?_⟩
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
      subst hbot
      have hemp : IsEmpty (Fin (Module.finrank F (⊥ : Submodule F (Fin 0 → F)))) := by
        rw [hW0]; exact Fin.isEmpty
      simp [Set.range_eq_empty]
  | succ s ihs =>
      let last : Fin (s + 1) := Fin.last s
      let projLast : W →ₗ[F] F :=
        { toFun := fun x ↦ x.1 last
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let initProj : (Fin (s + 1) → F) →ₗ[F] (Fin s → F) :=
        { toFun := fun x j ↦ x j.castSucc
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let snocZero : (Fin s → F) →ₗ[F] (Fin (s + 1) → F) :=
        { toFun := fun y ↦ Fin.snoc y 0
          map_add' := fun x y ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
          map_smul' := fun c x ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp }
      let W_init : Submodule F (Fin s → F) := W.comap snocZero
      obtain ⟨φ₀, c₀, hφ₀_wt, hc₀_mono, hW_init⟩ := ihs W_init
      let liftφ₀ : (Fin (s + 1) → F) ≃ₗ[F] (Fin (s + 1) → F) :=
        { toFun := fun x ↦ Fin.snoc (φ₀ (initProj x)) (x last)
          invFun := fun x ↦ Fin.snoc (φ₀.symm (initProj x)) (x last)
          left_inv := fun x ↦ by
            ext j; refine Fin.lastCases ?_ ?_ j <;> simp [last, initProj]
          right_inv := fun x ↦ by
            ext j; refine Fin.lastCases ?_ ?_ j <;> simp [last, initProj]
          map_add' := fun x y ↦ by
            have hadd : initProj (x + y) = initProj x + initProj y := rfl
            ext j
            refine Fin.lastCases ?_ ?_ j
            · simp [last]
            · intro i
              simp [hadd]
          map_smul' := fun c x ↦ by
            have hsmul : initProj (c • x) = c • initProj x := rfl
            ext j
            refine Fin.lastCases ?_ ?_ j
            · simp [last]
            · intro i
              simp [hsmul] }
      have hlift_wt : ∀ x : Fin (s + 1) → F, rowNrtWeight (liftφ₀ x) = rowNrtWeight x := by
        intro x
        by_cases hxl : x last = 0
        · have hx_eq : x = snocZero (initProj x) := by
            ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocZero, initProj, last, hxl]
          have hφx_eq : liftφ₀ x = snocZero (φ₀ (initProj x)) := by
            ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocZero, liftφ₀, last, hxl]
          have hsnoc_wt : ∀ y : Fin s → F, rowNrtWeight (snocZero y) = rowNrtWeight y := by
            intro y
            apply le_antisymm
            · rw [rowNrtWeight_le_iff]
              intro j
              refine Fin.lastCases ?_ ?_ j
              · intro _
                simp [snocZero]
              · intro i hi
                have hi' : rowNrtWeight y ≤ i.val := by simpa using hi
                simpa [snocZero] using (rowNrtWeight_le_iff y _).mp le_rfl i hi'
            · rw [rowNrtWeight_le_iff]
              intro i hi
              have := (rowNrtWeight_le_iff (snocZero y) _).mp le_rfl i.castSucc
                (by simpa using hi)
              simpa [snocZero] using this
          rw [hφx_eq, hsnoc_wt, hφ₀_wt, ← hsnoc_wt (initProj x), ← hx_eq]
        · have hlast_idx : (⟨(s + 1) - 1, by omega⟩ : Fin (s + 1)) = last :=
            Fin.ext (by simp [last])
          have h1 : rowNrtWeight (liftφ₀ x) = s + 1 := by
            rw [rowNrtWeight_eq_iff _ (by omega) le_rfl, hlast_idx]
            refine ⟨?_, fun j hj ↦ absurd j.isLt (by omega)⟩
            dsimp [liftφ₀]
            simpa [last] using hxl
          have h2 : rowNrtWeight x = s + 1 := by
            rw [rowNrtWeight_eq_iff _ (by omega) le_rfl, hlast_idx]
            exact ⟨hxl, fun j hj ↦ absurd j.isLt (by omega)⟩
          rw [h1, h2]
      have hinj_snoc : Function.Injective snocZero := fun y₁ y₂ h ↦ by
        ext i; simpa [snocZero] using congrFun h i.castSucc
      by_cases hker : ∀ x ∈ W, x last = 0
      · -- Case 1: W = snocZero '' W_init, so finrank W = finrank W_init!
        have hW_eq : W = W_init.map snocZero := by
          ext x
          simp only [Submodule.mem_map, W_init, Submodule.mem_comap]
          constructor
          · intro hx
            refine ⟨initProj x, ?_, ?_⟩
            · have : snocZero (initProj x) = x := by
                ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocZero, initProj, last, hker x hx]
              rwa [this]
            · ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocZero, initProj, last, hker x hx]
          · rintro ⟨y, hy, rfl⟩
            exact hy
        have hdim : Module.finrank F W = Module.finrank F W_init := by
          rw [hW_eq]
          let f : W_init →ₗ[F] (Fin (s + 1) → F) := snocZero.domRestrict W_init
          have hrange_f : LinearMap.range f = W_init.map snocZero := by
            ext z; simp [f]
          have hker_f : LinearMap.ker f = ⊥ :=
            LinearMap.ker_eq_bot.mpr (hinj_snoc.comp Subtype.val_injective)
          have hrk_f := LinearMap.finrank_range_add_finrank_ker f
          rw [hrange_f, hker_f, finrank_bot, add_zero] at hrk_f
          exact hrk_f
        let e_dim : Fin (Module.finrank F W) ≃ Fin (Module.finrank F W_init) := finCongr hdim
        refine ⟨liftφ₀, fun i ↦ (c₀ (e_dim i)).castSucc, hlift_wt,
          fun i₁ i₂ hlt ↦ Fin.castSucc_lt_castSucc_iff.mpr (hc₀_mono hlt), ?_⟩
        nth_rw 1 [hW_eq]
        rw [← Submodule.map_comp]
        have hcomp : liftφ₀.toLinearMap.comp snocZero = snocZero.comp φ₀.toLinearMap := by
          ext y j; refine Fin.lastCases ?_ ?_ j <;> simp [liftφ₀, snocZero, initProj, last]
        rw [hcomp, Submodule.map_comp, hW_init, Submodule.map_span]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨e_dim.symm i, ?_⟩
          ext j; refine Fin.lastCases ?_ ?_ j
          · simp [snocZero]
          · intro l
            by_cases hlc : l = c₀ i <;> simp [snocZero, hlc, Fin.castSucc_inj]
        · rintro ⟨i, rfl⟩
          refine ⟨e_dim i, ?_⟩
          ext j; refine Fin.lastCases ?_ ?_ j
          · simp [snocZero]
          · intro l
            by_cases hlc : l = c₀ (e_dim i) <;> simp [snocZero, hlc, Fin.castSucc_inj]
      · -- Case 2: exists w₀ ∈ W with w₀ last ≠ 0!
        push Not at hker
        obtain ⟨w₀, hw₀W, hw₀_last⟩ := hker
        have hdim : Module.finrank F W = Module.finrank F W_init + 1 := by
          let snocW : W_init →ₗ[F] W :=
            (snocZero.domRestrict W_init).codRestrict W fun y ↦ y.2
          have hker_eq : LinearMap.ker projLast = LinearMap.range snocW := by
            ext ⟨x, hxW⟩
            simp only [LinearMap.mem_ker, projLast, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.mem_range, Subtype.ext_iff]
            constructor
            · intro hxl
              have hx_eq : snocZero (initProj x) = x := by
                ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocZero, initProj, last, hxl]
              have hx_init : initProj x ∈ W_init := by
                change snocZero (initProj x) ∈ W
                rwa [hx_eq]
              exact ⟨⟨initProj x, hx_init⟩, hx_eq⟩
            · rintro ⟨⟨y, _⟩, rfl⟩
              change snocZero y last = 0
              simp [snocZero, last]
          have hrk := LinearMap.finrank_range_add_finrank_ker projLast
          have hrange : LinearMap.range projLast = ⊤ := by
            rw [eq_top_iff]
            intro c _
            refine ⟨⟨(c / w₀ last) • w₀, W.smul_mem _ hw₀W⟩, ?_⟩
            simp [projLast, div_mul_cancel₀ c hw₀_last]
          have hinj : Function.Injective snocW := by
            intro y₁ y₂ h
            exact Subtype.ext (hinj_snoc (congrArg Subtype.val h))
          have hker_snoc : LinearMap.ker snocW = ⊥ := LinearMap.ker_eq_bot.mpr hinj
          have hrk_snoc := LinearMap.finrank_range_add_finrank_ker snocW
          rw [hker_snoc, finrank_bot, add_zero] at hrk_snoc
          rw [hrange, finrank_top, Module.finrank_self, hker_eq, hrk_snoc] at hrk
          omega
        -- Apply liftφ₀, scaleCoord last (w₀ last)⁻¹, then clear init coords of w₁ via shears:
        let ψ₁ := liftφ₀.trans (scaleCoordEquiv F last (inv_ne_zero hw₀_last))
        have hψ₁_wt : ∀ x, rowNrtWeight (ψ₁ x) = rowNrtWeight x := fun x ↦
          (rowNrtWeight_scaleCoordEquiv last (inv_ne_zero hw₀_last) _).trans (hlift_wt x)
        let w₁ := ψ₁ w₀
        have hw₁_last : w₁ last = 1 := by
          simp [w₁, ψ₁, liftφ₀, scaleCoordEquiv, last, inv_mul_cancel₀ hw₀_last]
        have hex_clear : ∀ (m : ℕ), m ≤ s →
            ∃ ψ : (Fin (s + 1) → F) ≃ₗ[F] (Fin (s + 1) → F),
              (∀ x, rowNrtWeight (ψ x) = rowNrtWeight x) ∧
              (∀ x, ψ x last = x last) ∧
              (∀ j : Fin s, j.val < m → ψ w₁ j.castSucc = 0) ∧
              (∀ y : Fin s → F, ψ (snocZero y) = snocZero y) := by
          intro m
          induction m with
          | zero =>
              intro _
              exact ⟨LinearEquiv.refl F _, fun _ ↦ rfl, fun _ ↦ rfl,
                fun _ h ↦ absurd h (by omega), fun _ ↦ rfl⟩
          | succ m ih =>
              intro hm
              obtain ⟨ψ_prev, hwt_p, hlast_p, hzero_p, hsnoc_p⟩ := ih (by omega)
              let fm : Fin (s + 1) := ⟨m, by omega⟩
              have hlt : fm < last := Fin.lt_def.mpr (by simp [fm, last]; omega)
              let α := -(ψ_prev w₁ fm)
              let sh := shearEquiv F fm last hlt α
              refine ⟨ψ_prev.trans sh,
                fun x ↦ (rowNrtWeight_shearEquiv fm last hlt α _).trans (hwt_p x),
                fun x ↦ ?_, fun j hj ↦ ?_, fun y ↦ ?_⟩
              · have hne : last ≠ fm := ne_of_gt hlt
                simp [sh, shearEquiv, Pi.single_eq_of_ne hne, hlast_p x]
              · by_cases hjm : j.val = m
                · have hjeq : j.castSucc = fm := Fin.ext (by simp [fm, hjm])
                  rw [hjeq]
                  simp [sh, shearEquiv, hlast_p w₁, hw₁_last, α]
                · have hne : j.castSucc ≠ fm :=
                    fun h ↦ hjm (by simpa [fm] using congrArg Fin.val h)
                  simp [sh, shearEquiv, Pi.single_eq_of_ne hne, hzero_p j (by omega)]
              · rw [LinearEquiv.trans_apply, hsnoc_p y]
                ext j
                simp [sh, shearEquiv, snocZero, last]
        obtain ⟨ψ₂, hwt₂, hlast₂, hzero₂, hsnoc₂⟩ := hex_clear s le_rfl
        let φ := ψ₁.trans ψ₂
        have hφ_wt : ∀ x, rowNrtWeight (φ x) = rowNrtWeight x := fun x ↦
          (hwt₂ (ψ₁ x)).trans (hψ₁_wt x)
        have hφ_w₀ : φ w₀ = Pi.single last 1 := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · rw [Pi.single_eq_same]
            change ψ₂ (ψ₁ w₀) last = 1
            rw [hlast₂]
            exact hw₁_last
          · intro i
            rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
            exact hzero₂ i i.isLt
        have hφ_snoc : ∀ y : Fin s → F, φ (snocZero y) = snocZero (φ₀ y) := by
          intro y
          have h1 : ψ₁ (snocZero y) = snocZero (φ₀ y) := by
            ext j; refine Fin.lastCases ?_ ?_ j <;> simp [ψ₁, liftφ₀, scaleCoordEquiv,
              snocZero, initProj, last, (Fin.castSucc_ne_last _)]
          simp [φ, h1, hsnoc₂]
        let c : Fin (Module.finrank F W) → Fin (s + 1) := fun i ↦
          if h : i.val < Module.finrank F W_init then (c₀ ⟨i.val, h⟩).castSucc else last
        have hc_mono : StrictMono c := by
          intro i₁ i₂ hlt
          by_cases h₂ : i₂.val < Module.finrank F W_init
          · have h₁ : i₁.val < Module.finrank F W_init := by omega
            simp only [c, h₁, h₂, ↓reduceDIte]
            exact Fin.castSucc_lt_castSucc_iff.mpr (hc₀_mono hlt)
          · have h₁ : i₁.val < Module.finrank F W_init := by omega
            simp only [c, h₁, h₂, ↓reduceDIte]
            exact Fin.castSucc_lt_last _
        refine ⟨φ, c, hφ_wt, hc_mono, ?_⟩
        apply Submodule.eq_of_le_of_finrank_eq
        · rintro _ ⟨x, hxW, rfl⟩
          let q := x last / w₀ last
          let y_full := x - q • w₀
          have hy_last : y_full last = 0 := by
            simp [y_full, q, div_mul_cancel₀ _ hw₀_last]
          let y : Fin s → F := initProj y_full
          have hy_eq : snocZero y = y_full := by
            ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocZero, y, initProj, last, hy_last]
          have hyW : y ∈ W_init := by
            change snocZero y ∈ W
            rw [hy_eq]
            exact W.sub_mem hxW (W.smul_mem q hw₀W)
          have hx_decomp : x = snocZero y + q • w₀ := by
            rw [hy_eq]
            simp [y_full]
          simp only [hx_decomp, map_add, map_smul, LinearEquiv.coe_coe, hφ_snoc y, hφ_w₀]
          refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ q
            (Submodule.subset_span ⟨⟨Module.finrank F W_init, by omega⟩, by simp [c]⟩))
          have hmem_span :
              φ₀ y ∈ Submodule.span F (Set.range fun i ↦ Pi.single (c₀ i) (1 : F)) := by
            rw [← hW_init]
            exact ⟨y, hyW, rfl⟩
          -- snocZero maps span { Pi.single (c₀ i) 1 } into span { Pi.single (c i) 1 }:
          have hsnoc_mem : ∀ z ∈ Submodule.span F (Set.range fun i ↦ Pi.single (c₀ i) (1 : F)),
              snocZero z ∈ Submodule.span F (Set.range fun i ↦ Pi.single (c i) (1 : F)) := by
            intro z hz
            induction hz using Submodule.span_induction with
            | mem _ h =>
                obtain ⟨i, rfl⟩ := h
                refine Submodule.subset_span ⟨⟨i.val, by omega⟩, ?_⟩
                simp only [c, i.isLt, ↓reduceDIte]
                ext j; refine Fin.lastCases ?_ ?_ j
                · simp [snocZero]
                · intro l
                  by_cases hlc : l = c₀ i <;> simp [snocZero, hlc, Fin.castSucc_inj]
            | zero => simp
            | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
            | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ a ha
          exact hsnoc_mem (φ₀ y) hmem_span
        · have hli_c : LinearIndependent F
              (fun i : Fin (Module.finrank F W) ↦
                (Pi.single (c i) (1 : F) : Fin (s + 1) → F)) := by
            rw [Fintype.linearIndependent_iff]
            intro a ha i
            have := congrFun ha (c i)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
            rw [Finset.sum_eq_single i] at this
            · simpa using this
            · intro j _ hji
              rw [Pi.single_eq_of_ne (fun h ↦ hji (hc_mono.injective h.symm)), mul_zero]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
          rw [finrank_span_eq_card hli_c, Fintype.card_fin,
            (LinearEquiv.finrank_eq (φ.submoduleMap W)).symm]

private def prefixZeroSub {F : Type*} [Field F] {n s : ℕ}
    (C : Submodule F (Matrix (Fin n) (Fin s) F)) (m : ℕ) : Submodule F C where
  carrier := { w : C | ∀ b : Fin n, b.val < m → w.1 b = 0 }
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb b' hbm := by
    ext j
    change (a.1 + b.1) b' j = 0
    simp [Matrix.add_apply, congrFun (ha b' hbm) j, congrFun (hb b' hbm) j]
  smul_mem' c {a} ha b' hbm := by
    ext j
    change (c • a.1) b' j = 0
    simp [Matrix.smul_apply, congrFun (ha b' hbm) j]

private def blockZeroAt {F : Type*} [Field F] {n s : ℕ}
    (C : Submodule F (Matrix (Fin n) (Fin s) F)) (m : ℕ) (b : Fin n) :
    Submodule F (prefixZeroSub C m) :=
  LinearMap.ker
    ({ toFun := fun w : prefixZeroSub C m ↦ w.1.1 b
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : prefixZeroSub C m →ₗ[F] (Fin s → F))

@[simp]
private theorem blockPermEquiv_symm_apply {F : Type*} [Field F] {n s : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : Matrix (Fin n) (Fin s) F) (b : Fin n) (j : Fin s) :
    (blockPermEquiv F σ).symm v b j = v (σ b) j := rfl

private theorem exists_prefix_optimal_perm {F : Type*} [Field F] {n s : ℕ}
    (C : Submodule F (Matrix (Fin n) (Fin s) F)) :
    ∃ σ : Equiv.Perm (Fin n),
      let C' := C.map (blockPermEquiv F σ).toLinearMap
      ∀ (b₁ b : Fin n), b₁.val ≤ b.val →
        Module.finrank F (prefixZeroSub C' (b₁.val + 1)) ≥
          Module.finrank F (blockZeroAt C' b₁.val b) := by
  induction n with
  | zero =>
      refine ⟨1, fun b₁ ↦ Fin.elim0 b₁⟩
  | succ n ihn =>
      classical
      let kerBlk : Fin (n + 1) → Submodule F C := fun b ↦
        { carrier := { w : C | w.1 b = 0 }
          zero_mem' := rfl
          add_mem' := fun {u v} hu hv ↦ by
            ext j; change (u.1 + v.1) b j = 0
            simp [Matrix.add_apply, congrFun hu j, congrFun hv j]
          smul_mem' := fun c {u} hu ↦ by
            ext j; change (c • u.1) b j = 0
            simp [Matrix.smul_apply, congrFun hu j] }
      have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      obtain ⟨b₀, _, hb₀_max⟩ := Finset.exists_max_image Finset.univ
        (fun b : Fin (n + 1) ↦ Module.finrank F (kerBlk b)) hne
      let σ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 b₀
      let C₀ := C.map (blockPermEquiv F σ₀).toLinearMap
      let K₀ : Submodule F C₀ :=
        { carrier := { w : C₀ | w.1 0 = 0 }
          zero_mem' := rfl
          add_mem' := fun {u v} hu hv ↦ by
            ext j; change (u.1 + v.1) 0 j = 0
            simp [Matrix.add_apply, congrFun hu j, congrFun hv j]
          smul_mem' := fun c {u} hu ↦ by
            ext j; change (c • u.1) 0 j = 0
            simp [Matrix.smul_apply, congrFun hu j] }
      let tailProj : K₀ →ₗ[F] Matrix (Fin n) (Fin s) F :=
        { toFun := fun w ↦ Matrix.of fun b j ↦ w.1.1 b.succ j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let C_tail : Submodule F (Matrix (Fin n) (Fin s) F) := LinearMap.range tailProj
      obtain ⟨σ_tail, h_tail⟩ := ihn C_tail
      let σ_lift : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.cases 0 (fun b ↦ (σ_tail b).succ)
          invFun := Fin.cases 0 (fun b ↦ (σ_tail.symm b).succ)
          left_inv := fun b ↦ Fin.cases (by simp) (fun i ↦ by simp) b
          right_inv := fun b ↦ Fin.cases (by simp) (fun i ↦ by simp) b }
      have hσ_lift_symm_0 : σ_lift.symm 0 = 0 := rfl
      have hσ_lift_symm_succ : ∀ b : Fin n, σ_lift.symm b.succ = (σ_tail.symm b).succ :=
        fun _ ↦ rfl
      have htailProj_apply : ∀ (z : K₀) (b : Fin n) (j : Fin s),
          tailProj z b j = z.1.1 b.succ j := fun _ _ _ ↦ rfl
      refine ⟨σ₀.trans σ_lift, ?_⟩
      dsimp only
      let C' := C.map (blockPermEquiv F (σ₀.trans σ_lift)).toLinearMap
      have hC'_eq : C' = C₀.map (blockPermEquiv F σ_lift).toLinearMap := by
        have hcomp : blockPermEquiv F (s := s) (σ₀.trans σ_lift) =
            (blockPermEquiv F (s := s) σ₀).trans (blockPermEquiv F (s := s) σ_lift) := by
          ext v b j
          rfl
        change C.map (blockPermEquiv F (σ₀.trans σ_lift)).toLinearMap =
          C₀.map (blockPermEquiv F σ_lift).toLinearMap
        rw [hcomp, LinearEquiv.coe_trans, Submodule.map_comp]
      let C_tail' := C_tail.map (blockPermEquiv F σ_tail).toLinearMap
      have h_iso : ∀ (m : ℕ),
          Module.finrank F (prefixZeroSub C' (m + 1)) =
            Module.finrank F (prefixZeroSub C_tail' m) := by
        intro m
        let φm : prefixZeroSub C' (m + 1) ≃ₗ[F] prefixZeroSub C_tail' m :=
          { toFun := fun w ↦
              ⟨⟨Matrix.of fun b j ↦ w.1.1 b.succ j, by
                have hw' : w.1.1 ∈ C₀.map (blockPermEquiv F σ_lift).toLinearMap := hC'_eq ▸ w.1.2
                obtain ⟨z, hzC₀, hz_eq⟩ := hw'
                have hz0 : z 0 = 0 := by
                  have h0 := congrFun (congrFun hz_eq 0)
                  have hw0 : w.1.1 0 = 0 := w.2 0 (by simp)
                  ext j
                  simpa [hσ_lift_symm_0, hw0] using h0 j
                refine ⟨tailProj ⟨⟨z, hzC₀⟩, hz0⟩, ⟨⟨⟨z, hzC₀⟩, hz0⟩, rfl⟩, ?_⟩
                ext b j
                have hb := congrFun (congrFun hz_eq b.succ) j
                simpa [hσ_lift_symm_succ, htailProj_apply] using hb⟩, by
                intro b hbm
                ext j
                exact congrFun (w.2 b.succ (by simp only [Fin.val_succ]; omega)) j⟩
            invFun := fun u ↦
              ⟨⟨Matrix.of fun b j ↦ Fin.cases 0 (fun i ↦ u.1.1 i j) b, by
                rw [hC'_eq]
                obtain ⟨y, ⟨z, hz_eq⟩, hy_eq⟩ := u.1.2
                refine ⟨z.1.1, z.1.2, ?_⟩
                ext b j
                refine Fin.cases ?_ ?_ b
                · have hz0 : z.1.1 0 = 0 := z.2
                  simpa [hσ_lift_symm_0] using congrFun hz0 j
                · intro i
                  have hyi := congrFun (congrFun hy_eq i) j
                  have hzi := congrFun (congrFun hz_eq (σ_tail.symm i)) j
                  rw [LinearEquiv.coe_coe, blockPermEquiv_apply] at hyi
                  rw [htailProj_apply] at hzi
                  simp [hσ_lift_symm_succ, hzi, hyi]⟩, by
                intro b
                refine Fin.cases ?_ ?_ b
                · intro _; ext j; simp
                · intro i hbm
                  ext j
                  have hi := congrFun (u.2 i (by simp only [Fin.val_succ] at hbm; omega)) j
                  exact hi⟩
            left_inv := fun w ↦ by
              ext b j
              refine Fin.cases ?_ ?_ b
              · have hw0 := congrFun (w.2 0 (by simp)) j
                simpa using hw0.symm
              · intro i; simp
            right_inv := fun u ↦ by ext b j; simp
            map_add' := fun _ _ ↦ by
              ext b j; simp
            map_smul' := fun _ _ ↦ by
              ext b j; simp }
        exact LinearEquiv.finrank_eq φm
      intro b₁ b
      refine Fin.cases ?_ ?_ b₁
      · intro _
        let b_pre : Fin (n + 1) := σ₀.symm (σ_lift.symm b)
        have h1 : Module.finrank F (prefixZeroSub C' 1) = Module.finrank F (kerBlk b₀) := by
          let ψ1 : prefixZeroSub C' 1 ≃ₗ[F] kerBlk b₀ :=
            { toFun := fun w ↦
                ⟨⟨(blockPermEquiv F (σ₀.trans σ_lift)).symm w.1.1, by
                  obtain ⟨u, huC, hu_eq⟩ := w.1.2
                  simpa [← hu_eq] using huC⟩, by
                  have hw0 : w.1.1 0 = 0 := w.2 0 (by simp)
                  ext j
                  simpa [Equiv.Perm.coe_mul, σ₀, σ_lift] using congrFun hw0 j⟩
              invFun := fun u ↦
                ⟨⟨blockPermEquiv F (σ₀.trans σ_lift) u.1.1, ⟨u.1.1, u.1.2, rfl⟩⟩, by
                  intro b' hb'
                  have hb'0 : b' = 0 := Fin.ext (by simp only [Fin.val_zero] at hb' ⊢; omega)
                  subst hb'0
                  ext j
                  simpa [Equiv.Perm.coe_mul, σ₀, σ_lift] using congrFun u.2 j⟩
              left_inv := fun w ↦ by ext b' j; simp
              right_inv := fun u ↦ by ext b' j; simp
              map_add' := fun _ _ ↦ by ext b' j; simp
              map_smul' := fun _ _ ↦ by ext b' j; simp }
          exact LinearEquiv.finrank_eq ψ1
        have h2 : Module.finrank F (blockZeroAt C' 0 b) = Module.finrank F (kerBlk b_pre) := by
          let ψ2 : blockZeroAt C' 0 b ≃ₗ[F] kerBlk b_pre :=
            { toFun := fun w ↦
                ⟨⟨(blockPermEquiv F (σ₀.trans σ_lift)).symm w.1.1.1, by
                  obtain ⟨u, huC, hu_eq⟩ := w.1.1.2
                  simpa [← hu_eq] using huC⟩, by
                  ext j
                  have hwb : w.1.1.1 b = 0 := w.2
                  simpa [b_pre, Equiv.Perm.coe_mul] using congrFun hwb j⟩
              invFun := fun u ↦
                ⟨⟨⟨blockPermEquiv F (σ₀.trans σ_lift) u.1.1, ⟨u.1.1, u.1.2, rfl⟩⟩,
                  fun _ h ↦ absurd h (by omega)⟩, by
                  change (blockPermEquiv F (σ₀.trans σ_lift) u.1.1) b = 0
                  ext j
                  simpa [b_pre, Equiv.Perm.coe_mul] using congrFun u.2 j⟩
              left_inv := fun w ↦ by ext b' j; simp
              right_inv := fun u ↦ by ext b' j; simp
              map_add' := fun _ _ ↦ by ext b' j; simp
              map_smul' := fun _ _ ↦ by ext b' j; simp }
          exact LinearEquiv.finrank_eq ψ2
        change Module.finrank F (prefixZeroSub C' 1) ≥ Module.finrank F (blockZeroAt C' 0 b)
        rw [h1, h2]
        exact hb₀_max b_pre (Finset.mem_univ b_pre)
      · intro i₁
        refine Fin.cases ?_ ?_ b
        · intro hb₁b
          exact absurd hb₁b (Fin.succ_pos i₁).not_ge
        · intro i hb₁b
          simp only [Fin.val_succ] at hb₁b ⊢
          rw [h_iso (i₁.val + 1)]
          have hsub_iso : Module.finrank F (blockZeroAt C' (i₁.val + 1) i.succ) =
              Module.finrank F (blockZeroAt C_tail' i₁.val i) := by
            let ψ : blockZeroAt C' (i₁.val + 1) i.succ ≃ₗ[F] blockZeroAt C_tail' i₁.val i :=
              { toFun := fun w ↦
                  ⟨⟨⟨Matrix.of fun b' j ↦ w.1.1.1 b'.succ j, by
                    have hw' : w.1.1.1 ∈ C₀.map (blockPermEquiv F σ_lift).toLinearMap :=
                      hC'_eq ▸ w.1.1.2
                    obtain ⟨z, hzC₀, hz_eq⟩ := hw'
                    have hz0 : z 0 = 0 := by
                      have h0 := congrFun (congrFun hz_eq 0)
                      have hw0 : w.1.1.1 0 = 0 := w.1.2 0 (by simp)
                      ext j
                      simpa [hσ_lift_symm_0, hw0] using h0 j
                    refine ⟨tailProj ⟨⟨z, hzC₀⟩, hz0⟩, ⟨⟨⟨z, hzC₀⟩, hz0⟩, rfl⟩, ?_⟩
                    ext b' j
                    have hb' := congrFun (congrFun hz_eq b'.succ) j
                    simpa [hσ_lift_symm_succ, htailProj_apply] using hb'⟩, by
                    intro b' hbm
                    ext j
                    exact congrFun
                      (w.1.2 b'.succ (by simp only [Fin.val_succ]; omega)) j⟩, by
                    ext j
                    exact congrFun w.2 j⟩
                invFun := fun u ↦
                  ⟨⟨⟨Matrix.of fun b' j ↦ Fin.cases 0 (fun l ↦ u.1.1.1 l j) b', by
                    rw [hC'_eq]
                    obtain ⟨y, ⟨z, hz_eq⟩, hy_eq⟩ := u.1.1.2
                    refine ⟨z.1.1, z.1.2, ?_⟩
                    ext b' j
                    refine Fin.cases ?_ ?_ b'
                    · simpa [hσ_lift_symm_0] using congrFun z.2 j
                    · intro l
                      have hyl := congrFun (congrFun hy_eq l) j
                      have hzl := congrFun (congrFun hz_eq (σ_tail.symm l)) j
                      rw [LinearEquiv.coe_coe, blockPermEquiv_apply] at hyl
                      rw [htailProj_apply] at hzl
                      simp [hσ_lift_symm_succ, hzl, hyl]⟩, by
                    intro b'
                    refine Fin.cases ?_ ?_ b'
                    · intro _; ext j; simp
                    · intro l hbm
                      ext j
                      have hl := congrFun (u.1.2 l (by simp only [Fin.val_succ] at hbm; omega)) j
                      exact hl⟩, by
                    ext j
                    exact congrFun u.2 j⟩
                left_inv := fun w ↦ by
                  ext b' j
                  refine Fin.cases ?_ ?_ b'
                  · simpa using (congrFun (w.1.2 0 (by simp)) j).symm
                  · intro l; simp
                right_inv := fun u ↦ by ext b' j; simp
                map_add' := fun _ _ ↦ by ext b' j; simp
                map_smul' := fun _ _ ↦ by ext b' j; simp }
            exact LinearEquiv.finrank_eq ψ
          rw [hsub_iso]
          have hi₁i : i₁.val ≤ i.val := Nat.succ_le_succ_iff.mp hb₁b
          exact h_tail i₁ i hi₁i

/-- **Theorem 1** (`\label{marceloS}`, Muniz 2011 Theorem 3.5): every `[n × s, k]` linear NRT
code `C ≤ Matrix (Fin n) (Fin s) F` is NRT-equivalent to a code `C'` admitting a generator matrix
`G : Matrix (Fin k) (Fin n × Fin s) F` with linearly independent rows in block echelon form. -/
theorem alves_block_echelon_form {F : Type*} [Field F] {n s k : ℕ} [NeZero n]
    (C : Submodule F (Matrix (Fin n) (Fin s) F)) (hk : Module.finrank F C = k) :
    ∃ (G : Matrix (Fin k) (Fin n × Fin s) F) (C' : Submodule F (Matrix (Fin n) (Fin s) F)),
      LinearIndependent F G.row ∧
      IsBlockEchelonForm G ∧
      blockCode G = C' ∧
      IsNRTEquiv C C' := by
  classical
  obtain ⟨σ, hσ⟩ := exists_prefix_optimal_perm C
  let C₁ := C.map (blockPermEquiv F σ).toLinearMap
  have heq₁ : IsNRTEquiv C C₁ := isNRTEquiv_map_blockPerm σ C
  let eval₀₁ : C₁ →ₗ[F] (Fin s → F) :=
    { toFun := fun w ↦ w.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let W₀ := LinearMap.range eval₀₁
  obtain ⟨φ, c, hφ_wt, hc_mono, hW₀⟩ := exists_rowNrtIso_canonical_subspace W₀
  let C₂ := C₁.map (blockZeroEquiv F (n := n) φ).toLinearMap
  have heq₂ : IsNRTEquiv C₁ C₂ := isNRTEquiv_map_blockZero φ hφ_wt C₁
  have hdim_C₂ : Module.finrank F C₂ = k := (heq₁.trans heq₂).finrank_eq.trans hk
  have h_pref_iso : ∀ m : ℕ,
      Module.finrank F (prefixZeroSub C₂ m) = Module.finrank F (prefixZeroSub C₁ m) := by
    intro m
    let ψ : prefixZeroSub C₂ m ≃ₗ[F] prefixZeroSub C₁ m :=
      { toFun := fun w ↦
          ⟨⟨(blockZeroEquiv F (n := n) φ).symm w.1.1, by
            obtain ⟨u, hu, hu_eq⟩ := w.1.2
            simpa [← hu_eq] using hu⟩, by
            intro b hbm
            have hwb := w.2 b hbm
            by_cases hb0 : b = 0
            · subst hb0
              have h0 : φ ((blockZeroEquiv F (n := n) φ).symm w.1.1 0) = 0 := by
                have happ :=
                  congrFun ((blockZeroEquiv F (n := n) φ).apply_symm_apply w.1.1) 0
                ext j
                simpa [blockZeroEquiv, congrFun hwb j] using congrFun happ j
              exact φ.injective (h0.trans (map_zero φ).symm)
            · ext j
              simpa [blockZeroEquiv, hb0] using congrFun hwb j⟩
        invFun := fun u ↦
          ⟨⟨blockZeroEquiv F (n := n) φ u.1, ⟨u.1.1, u.1.2, rfl⟩⟩, by
            intro b hbm
            have hub := u.2 b hbm
            by_cases hb0 : b = 0
            · subst hb0
              ext j
              simp [blockZeroEquiv, hub]
            · ext j
              simpa [blockZeroEquiv, hb0] using congrFun hub j⟩
        left_inv := fun w ↦ by ext b j; simp
        right_inv := fun u ↦ by ext b j; simp
        map_add' := fun _ _ ↦ by ext b j; simp
        map_smul' := fun _ _ ↦ by ext b j; simp }
    exact LinearEquiv.finrank_eq ψ
  let zeroAt₂ (m : ℕ) (b : Fin n) : Submodule F (prefixZeroSub C₂ m) :=
    blockZeroAt C₂ m b
  let zeroAt₁ (m : ℕ) (b : Fin n) : Submodule F (prefixZeroSub C₁ m) :=
    blockZeroAt C₁ m b
  have h_opt₂ : ∀ (b₁ b : Fin n), b₁.val ≤ b.val →
      Module.finrank F (prefixZeroSub C₂ (b₁.val + 1)) ≥
        Module.finrank F (zeroAt₂ b₁.val b) := by
    intro b₁ b hb₁b
    rw [h_pref_iso]
    have hsub : Module.finrank F (zeroAt₂ b₁.val b) = Module.finrank F (zeroAt₁ b₁.val b) := by
      let ψ : zeroAt₂ b₁.val b ≃ₗ[F] zeroAt₁ b₁.val b :=
        { toFun := fun w ↦
            ⟨⟨⟨(blockZeroEquiv F (n := n) φ).symm w.1.1.1, by
              obtain ⟨u, hu, hu_eq⟩ := w.1.1.2
              simpa [← hu_eq] using hu⟩, by
              intro b' hb'
              have hwb' := w.1.2 b' hb'
              by_cases hb0 : b' = 0
              · subst hb0
                have h0 : φ ((blockZeroEquiv F (n := n) φ).symm w.1.1.1 0) = 0 := by
                  ext j
                  simpa [blockZeroEquiv, hwb'] using
                    congrFun (congrFun ((blockZeroEquiv F (n := n) φ).apply_symm_apply w.1.1.1) 0) j
                exact φ.injective (h0.trans (map_zero φ).symm)
              · ext j; simpa [blockZeroEquiv, hb0] using congrFun hwb' j⟩, by
              by_cases hb0 : b = 0
              · subst hb0
                have hw0 : w.1.1.1 0 = 0 := w.2
                have h0 : φ ((blockZeroEquiv F (n := n) φ).symm w.1.1.1 0) = 0 := by
                  ext j
                  simpa [blockZeroEquiv, hw0] using
                    congrFun (congrFun ((blockZeroEquiv F (n := n) φ).apply_symm_apply w.1.1.1) 0) j
                exact φ.injective (h0.trans (map_zero φ).symm)
              · ext j
                change
                  (Matrix.of fun b' ↦ if b' = 0 then φ.symm (w.1.1.1 0) else w.1.1.1 b') b j = 0
                simp only [Matrix.of_apply, hb0, ↓reduceIte]
                exact congrFun w.2 j⟩
          invFun := fun u ↦
            ⟨⟨⟨blockZeroEquiv F (n := n) φ u.1.1, ⟨u.1.1.1, u.1.1.2, rfl⟩⟩, by
              intro b' hb'
              by_cases hb0 : b' = 0
              · subst hb0
                ext j
                have hu0 : u.1.1.1 0 = 0 := u.1.2 0 hb'
                simp [blockZeroEquiv, hu0]
              · ext j; simpa [blockZeroEquiv, hb0] using congrFun (u.1.2 b' hb') j⟩, by
              have hu_b : u.1.1.1 b = 0 := u.2
              by_cases hb0 : b = 0
              · subst hb0
                ext j
                change (Matrix.of fun b ↦ if b = 0 then φ (u.1.1.1 0) else u.1.1.1 b) 0 j = 0
                simp only [Matrix.of_apply, ↓reduceIte, hu_b, map_zero, Pi.zero_apply]
              · ext j
                change (Matrix.of fun b ↦ if b = 0 then φ (u.1.1.1 0) else u.1.1.1 b) b j = 0
                simp only [Matrix.of_apply, hb0, ↓reduceIte]
                exact congrFun hu_b j⟩
          left_inv := fun w ↦ by ext b' j; simp
          right_inv := fun u ↦ by ext b' j; simp
          map_add' := fun _ _ ↦ by ext b' j; simp
          map_smul' := fun _ _ ↦ by ext b' j; simp }
      exact LinearEquiv.finrank_eq ψ
    rw [hsub]
    exact hσ b₁ b hb₁b
  -- Rank-nullity on eval₀₂ : C₂ →ₗ[F] (Fin s → F):
  let eval₀₂ : C₂ →ₗ[F] (Fin s → F) :=
    { toFun := fun w ↦ w.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrange_eq : LinearMap.range eval₀₂ =
      Submodule.span F (Set.range fun i : Fin (Module.finrank F W₀) ↦
        (Pi.single (c i) (1 : F) : Fin s → F)) := by
    rw [← hW₀]
    ext x
    simp only [LinearMap.mem_range, eval₀₂, LinearMap.coe_mk, Submodule.mem_map,
      LinearEquiv.coe_coe, W₀, eval₀₁]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨u, huC₁, hu_eq⟩ := w.2
      refine ⟨u 0, ⟨⟨u, huC₁⟩, rfl⟩, ?_⟩
      ext j
      exact congrFun (congrFun hu_eq 0) j
    · rintro ⟨_, ⟨⟨u, huC₁⟩, rfl⟩, rfl⟩
      refine ⟨⟨blockZeroEquiv F (n := n) φ u, ⟨u, huC₁, rfl⟩⟩, ?_⟩
      ext j
      change (Matrix.of fun b ↦ if b = 0 then φ (u 0) else u b) 0 j = φ (u 0) j
      simp only [Matrix.of_apply, ↓reduceIte]
  have hker_eq : LinearMap.ker eval₀₂ = prefixZeroSub C₂ 1 := by
    ext w
    simp only [LinearMap.mem_ker, eval₀₂, LinearMap.coe_mk, prefixZeroSub, Submodule.mem_mk]
    constructor
    · intro hw0 b hb
      have hb0 : b = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hb0
      exact hw0
    · intro h
      exact h 0 (by simp)
  let r := Module.finrank F W₀
  have hdim_range : Module.finrank F (LinearMap.range eval₀₂) = r := by
    rw [hrange_eq]
    have hli_c : LinearIndependent F (fun i : Fin r ↦ (Pi.single (c i) (1 : F) : Fin s → F)) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have := congrFun ha (c i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this
      · intro j _ hji
        rw [Pi.single_eq_of_ne (fun h ↦ hji (hc_mono.injective h.symm)), mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [finrank_span_eq_card hli_c, Fintype.card_fin]
  have hrk := LinearMap.finrank_range_add_finrank_ker eval₀₂
  rw [hdim_range, hker_eq, hdim_C₂] at hrk
  have hr_le : r ≤ k := by omega
  -- Lift Pi.single (c i) 1 to u_top i : C₂ for i : Fin r:
  have hex_top : ∀ i : Fin r, ∃ u : C₂, u.1 0 = (Pi.single (c i) (1 : F) : Fin s → F) := by
    intro i
    have hmem : (Pi.single (c i) (1 : F) : Fin s → F) ∈ LinearMap.range eval₀₂ := by
      rw [hrange_eq]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact hmem
  let u_top : Fin r → C₂ := fun i ↦ (hex_top i).choose
  have hu_top_spec : ∀ i : Fin r, (u_top i).1 0 = (Pi.single (c i) (1 : F) : Fin s → F) :=
    fun i ↦ (hex_top i).choose_spec
  -- Build a nested basis of prefixZeroSub C₂ m from m = n down to m = 1:
  have buildNested : ∀ (rem m : ℕ), m + rem = n → 1 ≤ m →
      ∃ u : Fin (Module.finrank F (prefixZeroSub C₂ m)) → prefixZeroSub C₂ m,
        LinearIndependent F u ∧
        Submodule.span F (Set.range u) = ⊤ ∧
        ∀ (m' : ℕ) (hm' : m ≤ m'), m' ≤ n →
          ∀ (w : prefixZeroSub C₂ m), w.1 ∈ prefixZeroSub C₂ m' →
            w ∈ Submodule.span F (Set.range fun j : Fin (Module.finrank F (prefixZeroSub C₂ m')) ↦
              u ⟨Module.finrank F (prefixZeroSub C₂ m) -
                Module.finrank F (prefixZeroSub C₂ m') + j.val, by
                have hle : prefixZeroSub C₂ m' ≤ prefixZeroSub C₂ m :=
                  fun z hz b hb ↦ hz b (Nat.lt_of_lt_of_le hb hm')
                have hdim_le := Submodule.finrank_mono hle
                omega⟩) := by
    intro rem
    induction rem with
    | zero =>
        intro m hm _
        have hmn : m = n := by omega
        subst m
        have hbot : prefixZeroSub C₂ n = ⊥ := by
          ext w
          simp only [prefixZeroSub, Submodule.mem_mk, Submodule.mem_bot]
          constructor
          · intro h; ext b j; exact congrFun (h b b.isLt) j
          · rintro rfl _ _; rfl
        have hdim0 : Module.finrank F (prefixZeroSub C₂ n) = 0 := by rw [hbot, finrank_bot]
        refine ⟨fun i ↦ Fin.elim0 (hdim0 ▸ i), ?_, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro _ _ i
          exact Fin.elim0 (hdim0 ▸ i)
        · ext w
          have hw0 : w = 0 := Subtype.ext ((Submodule.mem_bot F).mp (hbot ▸ w.2))
          subst hw0
          simp
        · intro m' hnm' hm'n w _
          have hm'eq : m' = n := by omega
          subst m'
          have hw0 : w = 0 := Subtype.ext ((Submodule.mem_bot F).mp (hbot ▸ w.2))
          subst hw0
          simp
    | succ rem ih =>
        intro m hm hm1
        obtain ⟨u_next, hli_n, hspan_n, hnest_n⟩ := ih (m + 1) (by omega) (by omega)
        have hle_sub : prefixZeroSub C₂ (m + 1) ≤ prefixZeroSub C₂ m :=
          fun w hw b hbm ↦ hw b (by omega)
        let K_in_M : Submodule F (prefixZeroSub C₂ m) :=
          Submodule.comap (Submodule.subtype (prefixZeroSub C₂ m)) (prefixZeroSub C₂ (m + 1))
        have hK_iso : K_in_M ≃ₗ[F] prefixZeroSub C₂ (m + 1) :=
          { toFun := fun w ↦ ⟨w.1.1, w.2⟩
            invFun := fun w ↦ ⟨⟨w.1, hle_sub w.2⟩, w.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        obtain ⟨Q, hcompl⟩ := Submodule.exists_isCompl K_in_M
        let bQ := Module.finBasis F Q
        have hdim_sum : Module.finrank F K_in_M + Module.finrank F Q =
            Module.finrank F (prefixZeroSub C₂ m) :=
          Submodule.finrank_add_eq_of_isCompl hcompl
        have hdim_K : Module.finrank F K_in_M = Module.finrank F (prefixZeroSub C₂ (m + 1)) :=
          LinearEquiv.finrank_eq hK_iso
        let dM := Module.finrank F (prefixZeroSub C₂ m)
        let dK := Module.finrank F (prefixZeroSub C₂ (m + 1))
        let dQ := Module.finrank F Q
        let u_cur : Fin dM → prefixZeroSub C₂ m := fun i ↦
          if h : i.val < dQ then (bQ ⟨i.val, h⟩).1
          else ⟨(u_next ⟨i.val - dQ, by omega⟩).1, hle_sub (u_next ⟨i.val - dQ, by omega⟩).2⟩
        have hli_cur : LinearIndependent F u_cur := by
          rw [Fintype.linearIndependent_iff]
          intro a ha
          have hsplit : ∑ i : Fin dM, a i • u_cur i =
              (∑ j : Fin dQ, a ⟨j.val, by omega⟩ • (bQ j).1) +
              (∑ j : Fin dK, a ⟨dQ + j.val, by omega⟩ •
                (⟨(u_next j).1, hle_sub (u_next j).2⟩ : prefixZeroSub C₂ m)) := by
            have heq_sum := Fin.sum_univ_add (f := fun i : Fin (dQ + dK) ↦
              a ⟨i.val, by omega⟩ • u_cur ⟨i.val, by omega⟩)
            have hcast : ∑ i : Fin dM, a i • u_cur i =
                ∑ i : Fin (dQ + dK), a ⟨i.val, by omega⟩ • u_cur ⟨i.val, by omega⟩ := by
              refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ ?_
              simp
            rw [hcast, heq_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [u_cur, j.isLt]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hge : ¬ (dQ + j.val < dQ) := by omega
              simp only [Fin.val_natAdd, u_cur, hge, ↓reduceDIte]
              congr 2
              ext; simp
          rw [hsplit] at ha
          have hmemQ : (∑ j : Fin dQ, a ⟨j.val, by omega⟩ • (bQ j).1) ∈ Q :=
            Q.sum_mem fun j _ ↦ Q.smul_mem _ (bQ j).2
          have hmemK : (∑ j : Fin dK, a ⟨dQ + j.val, by omega⟩ •
              (⟨(u_next j).1, hle_sub (u_next j).2⟩ : prefixZeroSub C₂ m)) ∈ K_in_M :=
            K_in_M.sum_mem fun j _ ↦ K_in_M.smul_mem _ (u_next j).2
          have hQ0 : (∑ j : Fin dQ, a ⟨j.val, by omega⟩ • (bQ j).1) = 0 := by
            have heq_neg : (∑ j : Fin dQ, a ⟨j.val, by omega⟩ • (bQ j).1) =
                -(∑ j : Fin dK, a ⟨dQ + j.val, by omega⟩ •
                  (⟨(u_next j).1, hle_sub (u_next j).2⟩ : prefixZeroSub C₂ m)) :=
              eq_neg_of_add_eq_zero_left ha
            have hmem_inf : (∑ j : Fin dQ, a ⟨j.val, by omega⟩ • (bQ j).1) ∈ K_in_M ⊓ Q :=
              ⟨heq_neg ▸ K_in_M.neg_mem hmemK, hmemQ⟩
            rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
            exact hmem_inf
          have hK0 : (∑ j : Fin dK, a ⟨dQ + j.val, by omega⟩ •
              (⟨(u_next j).1, hle_sub (u_next j).2⟩ : prefixZeroSub C₂ m)) = 0 := by
            rw [hQ0, zero_add] at ha
            exact ha
          have haQ : ∀ j : Fin dQ, a ⟨j.val, by omega⟩ = 0 := by
            have hQ0' : (∑ j : Fin dQ, a ⟨j.val, by omega⟩ • bQ j) = 0 := by
              ext1; simpa using hQ0
            have hliQ := Fintype.linearIndependent_iff.mp bQ.linearIndependent
            exact hliQ _ hQ0'
          have haK : ∀ j : Fin dK, a ⟨dQ + j.val, by omega⟩ = 0 := by
            have hK0' : (∑ j : Fin dK, a ⟨dQ + j.val, by omega⟩ • u_next j) = 0 := by
              ext1; simpa using congrArg Subtype.val hK0
            have hliK := Fintype.linearIndependent_iff.mp hli_n
            exact hliK _ hK0'
          intro i
          by_cases hi : i.val < dQ
          · exact haQ ⟨i.val, hi⟩
          · have heq_i : (⟨dQ + (i.val - dQ), by omega⟩ : Fin dM) = i := Fin.ext (by simp; omega)
            rw [← heq_i]
            exact haK ⟨i.val - dQ, by omega⟩
        have hspan_cur : Submodule.span F (Set.range u_cur) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card hli_cur, Fintype.card_fin]
        refine ⟨u_cur, hli_cur, hspan_cur, ?_⟩
        intro m' hmm' hm'n w hw_m'
        by_cases hm'eq : m' = m
        · subst hm'eq
          have h1 : w ∈ Submodule.span F (Set.range u_cur) := by rw [hspan_cur]; trivial
          have hrange_eq' : (Set.range fun j : Fin dM ↦
              u_cur ⟨dM - dM + j.val, by omega⟩) = Set.range u_cur := by
            ext z; simp
          rwa [hrange_eq']
        · have hm'1 : m + 1 ≤ m' := by omega
          have hw_next := hnest_n m' hm'1 hm'n
            ⟨w.1, fun b₀ hb₀ ↦ hw_m' b₀ (by omega)⟩ hw_m'
          refine Submodule.span_induction
            (p := fun z _ ↦ (⟨z.1, hle_sub z.2⟩ : prefixZeroSub C₂ m) ∈
              Submodule.span F (Set.range fun j : Fin (Module.finrank F (prefixZeroSub C₂ m')) ↦
                u_cur ⟨dM - Module.finrank F (prefixZeroSub C₂ m') + j.val, by
                  have hle : prefixZeroSub C₂ m' ≤ prefixZeroSub C₂ m :=
                    fun z hz b hb ↦ hz b (Nat.lt_of_lt_of_le hb hmm')
                  have hdim_le := Submodule.finrank_mono hle
                  omega⟩))
            (fun _ h ↦ ?_) (Submodule.zero_mem _)
            (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
            (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hw_next
          obtain ⟨j, rfl⟩ := h
          refine Submodule.subset_span ⟨j, ?_⟩
          have hle_K : prefixZeroSub C₂ m' ≤ prefixZeroSub C₂ (m + 1) :=
            fun z hz b hb ↦ hz b (Nat.lt_of_lt_of_le hb hm'1)
          have hdim_le_K : Module.finrank F (prefixZeroSub C₂ m') ≤ dK :=
            Submodule.finrank_mono hle_K
          have hj_lt := j.isLt
          have hidx_eq : dM - Module.finrank F (prefixZeroSub C₂ m') + j.val =
              dQ + (dK - Module.finrank F (prefixZeroSub C₂ m') + j.val) := by omega
          have hge : ¬ (dM - Module.finrank F (prefixZeroSub C₂ m') + j.val < dQ) := by omega
          simp only [u_cur, hge, ↓reduceDIte]
          ext1
          dsimp only [dK]
          congr 2
          ext; simp [hidx_eq]; rfl
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨u_tail, hli_tail, hspan_tail, hnest_tail⟩ := buildNested (n - 1) 1 (by omega) le_rfl
  let d1 := Module.finrank F (prefixZeroSub C₂ 1)
  have hd1 : d1 = k - r := by omega
  let v : Fin k → Matrix (Fin n) (Fin s) F := fun i ↦
    if h : i.val < r then (u_top ⟨i.val, h⟩).1
    else (u_tail ⟨i.val - r, by omega⟩).1.1
  have hv_mem : ∀ i : Fin k, v i ∈ C₂ := by
    intro i
    by_cases h : i.val < r
    · simp only [v, h, ↓reduceDIte]; exact (u_top ⟨i.val, h⟩).2
    · simp only [v, h, ↓reduceDIte]; exact (u_tail ⟨i.val - r, by omega⟩).1.2
  let G : Matrix (Fin k) (Fin n × Fin s) F := Matrix.of fun i p ↦ v i p.1 p.2
  have hli_v : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha_top : ∀ i : Fin r, a ⟨i.val, by omega⟩ = 0 := by
      intro i
      have h0j := congrFun (congrFun ha 0) (c i)
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h0j
      have hcast : ∑ l : Fin k, a l * v l 0 (c i) =
          ∑ l : Fin (r + (k - r)), a ⟨l.val, by omega⟩ * v ⟨l.val, by omega⟩ 0 (c i) := by
        refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun l ↦ ?_
        simp
      rw [hcast, Fin.sum_univ_add] at h0j
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h0j
      have hzero_tail : ∑ l : Fin (k - r),
          a ⟨r + l.val, by omega⟩ * v ⟨r + l.val, by omega⟩ 0 (c i) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hge : ¬ (r + l.val < r) := by omega
        simp only [v, hge, ↓reduceDIte]
        have htail0 : (u_tail ⟨r + l.val - r, by omega⟩).1.1 0 = 0 :=
          (u_tail ⟨r + l.val - r, by omega⟩).2 0 (by simp)
        rw [htail0, Pi.zero_apply, mul_zero]
      rw [hzero_tail, add_zero] at h0j
      have htop_sum : ∑ l : Fin r,
          a ⟨l.val, by omega⟩ * v ⟨l.val, by omega⟩ 0 (c i) =
          ∑ l : Fin r, a ⟨l.val, by omega⟩ * (Pi.single (c l) (1 : F) : Fin s → F) (c i) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [v, l.isLt, hu_top_spec l]
      rw [htop_sum, Finset.sum_eq_single i] at h0j
      · simpa using h0j
      · intro j _ hji
        rw [Pi.single_eq_of_ne (fun h ↦ hji (hc_mono.injective h.symm)), mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have ha_tail : ∀ i : Fin d1, a ⟨r + i.val, by omega⟩ = 0 := by
      have hsum_t : ∑ i : Fin d1, a ⟨r + i.val, by omega⟩ • u_tail i = 0 := by
        ext1; ext1
        have hcast : ∑ i : Fin k, a i • v i =
            ∑ i : Fin (r + d1), a ⟨i.val, by omega⟩ • v ⟨i.val, by omega⟩ := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ ?_
          simp
        rw [hcast, Fin.sum_univ_add] at ha
        simp only [Fin.val_castAdd, Fin.val_natAdd] at ha
        have htop0 : ∑ i : Fin r, a ⟨i.val, by omega⟩ • v ⟨i.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [ha_top i]
        rw [htop0, zero_add] at ha
        simpa [v, show ∀ i : Fin d1, ¬ (r + i.val < r) from fun i ↦ by omega] using ha
      exact Fintype.linearIndependent_iff.mp hli_tail _ hsum_t
    intro i
    by_cases hi : i.val < r
    · exact ha_top ⟨i.val, hi⟩
    · have heq_i : (⟨r + (i.val - r), by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
      rw [← heq_i]
      exact ha_tail ⟨i.val - r, by omega⟩
  have hli_G : LinearIndependent F G.row := by
    rw [Fintype.linearIndependent_iff] at hli_v ⊢
    intro a ha
    refine hli_v a ?_
    ext b j
    have hbj := congrFun ha (b, j)
    simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
      Pi.zero_apply, smul_eq_mul, G] at hbj ⊢
    exact hbj
  have hcode_G : blockCode G = C₂ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro w hw
      have hw' : (matrixFlattenEquiv F n s) w ∈ G.generatedBy := hw
      rw [Matrix.mem_generatedBy_iff] at hw'
      obtain ⟨a, ha⟩ := hw'
      have hw_eq : w = ∑ i : Fin k, a i • v i := by
        ext b j
        have hbj := congrFun ha (b, j)
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          G, Matrix.vecMul, dotProduct, Matrix.of_apply] at hbj ⊢
        exact hbj.symm
      rw [hw_eq]
      exact C₂.sum_mem fun i _ ↦ C₂.smul_mem _ (hv_mem i)
    · rw [finrank_blockCode hli_G, Fintype.card_fin, hdim_C₂]
  have hech_i : ∃ (r' : ℕ) (hr' : r' ≤ k) (c' : Fin r' → Fin s),
      StrictMono c' ∧
      (∀ (i : Fin r') (j : Fin s),
        G ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr'⟩ (0, j) =
          (Pi.single (c' i) (1 : F) : Fin s → F) j) ∧
      (∀ i : Fin k, r' ≤ i.val → ∀ j : Fin s, G i (0, j) = 0) := by
    refine ⟨r, hr_le, c, hc_mono, ?_, ?_⟩
    · intro i j
      simp [G, v, i.isLt, hu_top_spec i]
    · intro i hi j
      have hnot : ¬ (i.val < r) := by omega
      simp only [G, Matrix.of_apply, v, hnot, ↓reduceDIte]
      exact congrFun ((u_tail ⟨i.val - r, by omega⟩).2 0 (by simp only [Fin.val_zero]; omega)) j
  have hech_ii : ∀ (b : Fin n) (t : ℕ), t ≤ k →
      (∀ i : Fin k, k - t ≤ i.val → ∀ j : Fin s, G i (b, j) = 0) →
      ∀ b' : Fin n, b'.val < b.val →
        ∀ i : Fin k, k - t ≤ i.val → ∀ j : Fin s, G i (b', j) = 0 := by
    intro b t htk hzero b' hb'b
    let idxU : Fin t → Fin k := fun j ↦ ⟨k - t + j.val, by omega⟩
    let U : Submodule F C₂ :=
      Submodule.span F (Set.range fun j : Fin t ↦ (⟨v (idxU j), hv_mem (idxU j)⟩ : C₂))
    have hli_U : LinearIndependent F (fun j : Fin t ↦ (⟨v (idxU j), hv_mem (idxU j)⟩ : C₂)) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      have ha' : ∑ i : Fin k,
          (if h : k - t ≤ i.val then a ⟨i.val - (k - t), by omega⟩ else 0) • v i = 0 := by
        have hsum : ∑ x : Fin t, a x • v (idxU x) = 0 := by
          simpa using congrArg Subtype.val ha
        rw [← hsum]
        have hcast : ∑ i : Fin k,
            (if h : k - t ≤ i.val then a ⟨i.val - (k - t), by omega⟩ else 0) • v i =
            ∑ i : Fin ((k - t) + t),
              (if h : k - t ≤ i.val then a ⟨i.val - (k - t), by omega⟩ else 0) •
                v ⟨i.val, by omega⟩ := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ ?_
          simp
        rw [hcast, Fin.sum_univ_add]
        have hleft0 : ∑ i : Fin (k - t),
            (if h : k - t ≤ (Fin.castAdd t i).val then
              a ⟨(Fin.castAdd t i).val - (k - t), by omega⟩ else 0) •
              v ⟨(Fin.castAdd t i).val, by omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hlt : ¬ (k - t ≤ (Fin.castAdd t i).val) := by
            simp only [Fin.val_castAdd]
            exact Nat.not_le.mpr i.isLt
          simp only [hlt, ↓reduceDIte, zero_smul]
        rw [hleft0, zero_add]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hge : k - t ≤ (Fin.natAdd (k - t) l).val := by simp
        simp only [hge, ↓reduceDIte]
        have hl1 : (⟨(Fin.natAdd (k - t) l).val - (k - t), by omega⟩ : Fin t) = l :=
          Fin.ext (by simp)
        have hl2 : (⟨(Fin.natAdd (k - t) l).val, by omega⟩ : Fin k) = idxU l :=
          Fin.ext (by simp [idxU])
        rw [hl1, hl2]
      have hres := Fintype.linearIndependent_iff.mp hli_v _ ha' (idxU j)
      have hge : k - t ≤ (idxU j).val := by simp [idxU]
      simp only [hge, ↓reduceDIte] at hres
      convert hres using 2
      ext; simp [idxU]
    have hdim_U : Module.finrank F U = t := by
      rw [finrank_span_eq_card hli_U, Fintype.card_fin]
    have hU_zero_b : ∀ w ∈ U, w.1 b = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun x _ ↦ x.1 b = 0) (fun _ h ↦ ?_) rfl
        (fun _ _ _ _ ha hb ↦ by ext l; simp [ha, hb])
        (fun c _ _ ha ↦ by ext l; simp [ha]) hw
      obtain ⟨j, rfl⟩ := h
      ext l
      exact hzero (idxU j) (by simp [idxU]) l
    -- Show U ≤ prefixZeroSub C₂ (b.val + 1) by induction on m ≤ b.val + 1:
    have hU_pref : ∀ (m : ℕ), m ≤ b.val + 1 → U ≤ prefixZeroSub C₂ m := by
      intro m
      induction m with
      | zero =>
          intro _ w _ b₀ hb₀
          omega
      | succ m ihm =>
          intro hm w hwU
          have h_opt_m := h_opt₂ ⟨m, by have := b.isLt; omega⟩ b (by dsimp only; omega)
          simp only at h_opt_m
          let K_b_in_Pm : Submodule F (prefixZeroSub C₂ m) :=
            { carrier := { z : prefixZeroSub C₂ m | z.1.1 b = 0 }
              zero_mem' := rfl
              add_mem' := fun {x y} hx hy ↦ by
                ext j; change (x.1.1 + y.1.1) b j = 0
                simp [Matrix.add_apply, congrFun hx j, congrFun hy j]
              smul_mem' := fun c {x} hx ↦ by
                ext j; change (c • x.1.1) b j = 0
                simp [Matrix.smul_apply, congrFun hx j] }
          let U_in_Pm : Submodule F (prefixZeroSub C₂ m) :=
            U.comap (Submodule.subtype (prefixZeroSub C₂ m))
          have hU_le_Kb : U_in_Pm ≤ K_b_in_Pm := fun z hz ↦ hU_zero_b z.1 hz
          have hdim_U_Pm : Module.finrank F U_in_Pm = t := by
            let ψU : U_in_Pm ≃ₗ[F] U :=
              { toFun := fun z ↦ ⟨z.1.1, z.2⟩
                invFun := fun z ↦ ⟨⟨z.1, ihm (by omega) z.2⟩, z.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            exact (LinearEquiv.finrank_eq ψU).trans hdim_U
          have ht_le_K : t ≤ Module.finrank F (prefixZeroSub C₂ (m + 1)) := by
            have h1 := Submodule.finrank_mono hU_le_Kb
            rw [hdim_U_Pm] at h1
            exact le_trans h1 h_opt_m
          have hle_d1 : t ≤ d1 := by
            have hsub1 : prefixZeroSub C₂ (m + 1) ≤ prefixZeroSub C₂ 1 :=
              fun z hz b₀ hb₀ ↦ hz b₀ (by omega)
            exact le_trans ht_le_K (Submodule.finrank_mono hsub1)
          have hgen_mem : ∀ j : Fin t,
              (⟨v (idxU j), hv_mem (idxU j)⟩ : C₂) ∈ prefixZeroSub C₂ (m + 1) := by
            intro j
            have hge_r : ¬ ((idxU j).val < r) := by simp [idxU]; omega
            have hv_eq : v (idxU j) = (u_tail ⟨(idxU j).val - r, by omega⟩).1.1 := by
              simp [v, hge_r]
            have htail_idx :
                d1 - Module.finrank F (prefixZeroSub C₂ (m + 1)) ≤ (idxU j).val - r := by
              simp [idxU]; omega
            have h_last_mem :
                (u_tail ⟨(idxU j).val - r, by omega⟩).1 ∈ prefixZeroSub C₂ (m + 1) := by
              let d_m1 := Module.finrank F (prefixZeroSub C₂ (m + 1))
              have hd_m1_le : d_m1 ≤ d1 :=
                Submodule.finrank_mono fun z hz b₀ hb₀ ↦ hz b₀ (by omega)
              let lastMap : (Fin d_m1 → F) →ₗ[F] prefixZeroSub C₂ 1 :=
                Fintype.linearCombination F fun l : Fin d_m1 ↦
                  u_tail ⟨d1 - d_m1 + l.val, by omega⟩
              have h_le_range :
                  Submodule.comap (Submodule.subtype (prefixZeroSub C₂ 1))
                    (prefixZeroSub C₂ (m + 1)) ≤ LinearMap.range lastMap := by
                intro z hz
                have hsp := hnest_tail (m + 1) (by omega) (by omega) z hz
                rw [Fintype.range_linearCombination]
                exact hsp
              have h_eq_range :
                  Submodule.comap (Submodule.subtype (prefixZeroSub C₂ 1))
                    (prefixZeroSub C₂ (m + 1)) = LinearMap.range lastMap := by
                apply Submodule.eq_of_le_of_finrank_eq h_le_range
                have hli_last : LinearIndependent F (fun l : Fin d_m1 ↦
                    u_tail ⟨d1 - d_m1 + l.val, by omega⟩) :=
                  hli_tail.comp (fun l : Fin d_m1 ↦ ⟨d1 - d_m1 + l.val, by omega⟩)
                    (fun l₁ l₂ h ↦ Fin.ext (by
                      have := congrArg Fin.val h
                      dsimp only at this
                      omega))
                have hrk_last : Module.finrank F (LinearMap.range lastMap) = d_m1 := by
                  rw [Fintype.range_linearCombination, finrank_span_eq_card hli_last,
                    Fintype.card_fin]
                have h_iso_1 : Submodule.comap (Submodule.subtype (prefixZeroSub C₂ 1))
                    (prefixZeroSub C₂ (m + 1)) ≃ₗ[F] prefixZeroSub C₂ (m + 1) :=
                  { toFun := fun z ↦ ⟨z.1.1, z.2⟩
                    invFun := fun z ↦ ⟨⟨z.1, fun b₀ hb₀ ↦ z.2 b₀ (by omega)⟩, z.2⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl
                    map_add' := fun _ _ ↦ rfl
                    map_smul' := fun _ _ ↦ rfl }
                exact (LinearEquiv.finrank_eq h_iso_1).trans hrk_last.symm
              let l_idx : Fin d_m1 := ⟨((idxU j).val - r) - (d1 - d_m1), by omega⟩
              have hu_eq : u_tail ⟨(idxU j).val - r, by omega⟩ =
                  u_tail ⟨d1 - d_m1 + l_idx.val, by omega⟩ := by
                congr 1; ext; simp [l_idx]; omega
              have hmem_range : u_tail ⟨(idxU j).val - r, by omega⟩ ∈ LinearMap.range lastMap := by
                rw [hu_eq]
                exact ⟨Pi.single l_idx 1, by simp [lastMap]⟩
              rw [← h_eq_range] at hmem_range
              exact hmem_range
            have heq_sub : (⟨v (idxU j), hv_mem (idxU j)⟩ : C₂) =
                (u_tail ⟨(idxU j).val - r, by omega⟩).1 := by
              ext1; exact hv_eq
            rwa [heq_sub]
          refine Submodule.span_induction (p := fun x _ ↦ x ∈ prefixZeroSub C₂ (m + 1))
            (fun _ h ↦ ?_) (prefixZeroSub C₂ (m + 1)).zero_mem
            (fun _ _ _ _ ha hb ↦ (prefixZeroSub C₂ (m + 1)).add_mem ha hb)
            (fun c _ _ ha ↦ (prefixZeroSub C₂ (m + 1)).smul_mem c ha) hwU
          obtain ⟨j, rfl⟩ := h
          exact hgen_mem j
    have hU_b1 : U ≤ prefixZeroSub C₂ (b.val + 1) := hU_pref (b.val + 1) le_rfl
    intro i hi j
    let j_idx : Fin t := ⟨i.val - (k - t), by omega⟩
    have hidx_eq : idxU j_idx = i := Fin.ext (by simp [idxU, j_idx]; omega)
    have hmemU : (⟨v i, hv_mem i⟩ : C₂) ∈ U := by
      rw [← hidx_eq]
      exact Submodule.subset_span ⟨j_idx, rfl⟩
    have h0 := hU_b1 hmemU b' (by omega)
    exact congrFun h0 j
  exact ⟨G, C₂, hli_G, ⟨hech_i, hech_ii⟩, hcode_G, heq₁.trans heq₂⟩

end BlockEchelon

end Papers.arxiv_2302_02037
