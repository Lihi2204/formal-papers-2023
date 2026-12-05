module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Christina M Cole, Chris
   Peterson, Michael Kirby, "ReLU Neural Networks, Polyhedral Decompositions, and Persistent
   Homology", arXiv:2306.17418, https://arxiv.org/abs/2306.17418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Papers.arxiv_2306_17418.VietorisRipsComplex
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Module.GradedModule.Internal

import TauCeti.Algebra.Module.GradedModule.CyclicDecomposition

/-!
# Graded `𝔽[X]` Persistence Modules and PID Barcode Decompositions

Formalizes the finitely generated graded `𝔽[X]` persistence module associated to a finite
filtration of finite-dimensional `𝔽`-vector spaces and the Vietoris–Rips filtration, together
with its PID invariant-factor interval barcode decomposition (`\label{sec:pers-hom}`,
`arXiv:2306.17418v1`, `arXiv.tex`, lines 437–442).

## Main declarations

- **Graded `𝔽[X]` persistence modules**: `PersistenceStage`, `persistenceStepMap`,
  `persistenceShift`, `PersistenceGradedModule`, `persistenceStageLof`,
  `persistenceInternalGrading`, `persistenceStageLof_mem_piece`,
  `X_smul_mem_persistenceInternalGrading_piece`, `moduleFinite_persistenceGradedModule`.
- **PID interval barcode decompositions**: `exists_barcode_persistenceGradedModule`,
  `vietorisRipsPersistenceModule`, `moduleFinite_vietorisRipsPersistenceModule`,
  `exists_barcode_vietorisRipsPersistenceModule`,
  `exists_barcode_vietorisRipsPersistenceModule_of_strictMono`.

## Source correspondence

- Section 4.1 (`\label{sec:pers-hom}`, `arXiv.tex` lines 437–442):
  `PersistenceGradedModule`, `persistenceInternalGrading`, `moduleFinite_persistenceGradedModule`,
  `exists_barcode_persistenceGradedModule`, `vietorisRipsPersistenceModule`,
  `exists_barcode_vietorisRipsPersistenceModule`,
  `exists_barcode_vietorisRipsPersistenceModule_of_strictMono`.

## Formalization notes

None.
-/

public section

noncomputable section
open Polynomial
open scoped DirectSum
universe u v

namespace Papers.arxiv_2306_17418

/-! ### 1. Graded `𝔽[X]` persistence modules and PID interval barcode decomposition -/

section PersistenceGradedModule

/-- Stabilized `ℕ`-indexed vector space family extending `V : Fin k → Type u`. -/
@[expose] def PersistenceStage : {k : ℕ} → (Fin k → Type u) → ℕ → Type u
  | 0, _, _ => PUnit.{u + 1}
  | m + 1, V, n => V ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩

/-- Additive commutative group structure on `PersistenceStage V n`. -/
instance instAddCommGroupPersistenceStage :
    {k : ℕ} → (V : Fin k → Type u) → [∀ a, AddCommGroup (V a)] → (n : ℕ) →
      AddCommGroup (PersistenceStage V n)
  | 0, _, _, _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | m + 1, V, _, n =>
    inferInstanceAs (AddCommGroup (V ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩))

/-- `𝔽`-module structure on `PersistenceStage V n`. -/
instance instModulePersistenceStage {𝔽 : Type v} [Semiring 𝔽] :
    {k : ℕ} → (V : Fin k → Type u) → [∀ a, AddCommGroup (V a)] → [∀ a, Module 𝔽 (V a)] →
      (n : ℕ) → Module 𝔽 (PersistenceStage V n)
  | 0, _, _, _, _ => inferInstanceAs (Module 𝔽 PUnit.{u + 1})
  | m + 1, V, _, _, n =>
    inferInstanceAs (Module 𝔽 (V ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩))

/-- Finite-generation instance on `PersistenceStage V n` when each `V a` is `Module.Finite`. -/
instance instModuleFinitePersistenceStage {𝔽 : Type v} [Semiring 𝔽] :
    {k : ℕ} → (V : Fin k → Type u) → [∀ a, AddCommGroup (V a)] → [∀ a, Module 𝔽 (V a)] →
      [∀ a, Module.Finite 𝔽 (V a)] → (n : ℕ) → Module.Finite 𝔽 (PersistenceStage V n)
  | 0, _, _, _, _, _ => inferInstanceAs (Module.Finite 𝔽 PUnit.{u + 1})
  | m + 1, V, _, _, _, n =>
    inferInstanceAs (Module.Finite 𝔽 (V ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩))

private def stageEquiv {𝔽 : Type v} [Semiring 𝔽] {m : ℕ} (V : Fin (m + 1) → Type u)
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)] (n : ℕ) :
    PersistenceStage V n ≃ₗ[𝔽] V ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩ :=
  LinearEquiv.refl 𝔽 _

/-- One-step transition map `PersistenceStage V n →ₗ[𝔽] PersistenceStage V (n + 1)`. -/
@[expose] def persistenceStepMap {𝔽 : Type v} [Semiring 𝔽] :
    {k : ℕ} → {V : Fin k → Type u} → [∀ a, AddCommGroup (V a)] → [∀ a, Module 𝔽 (V a)] →
      (∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) → (n : ℕ) →
      PersistenceStage V n →ₗ[𝔽] PersistenceStage V (n + 1)
  | 0, _, _, _, _, _ => 0
  | m + 1, _, _, _, φ, n => φ (Fin.mk_le_mk.mpr (min_le_min_right m (Nat.le_succ n)))

private def persistenceMultiStep {𝔽 : Type v} [Semiring 𝔽] :
    {k : ℕ} → {V : Fin k → Type u} → [∀ a, AddCommGroup (V a)] → [∀ a, Module 𝔽 (V a)] →
      (∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) → (n r : ℕ) →
      PersistenceStage V n →ₗ[𝔽] PersistenceStage V (n + r)
  | 0, _, _, _, _, _, _ => 0
  | m + 1, _, _, _, φ, n, r => φ (Fin.mk_le_mk.mpr (min_le_min_right m (Nat.le_add_right n r)))

private def finTransport {𝔽 : Type v} [Semiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)] {a b : Fin k} (h : a = b) : V a ≃ₗ[𝔽] V b :=
  { toFun := fun x ↦ h ▸ x, invFun := fun y ↦ h.symm ▸ y
    left_inv := fun x ↦ by subst h; rfl, right_inv := fun y ↦ by subst h; rfl
    map_add' := fun x y ↦ by subst h; rfl, map_smul' := fun c x ↦ by subst h; rfl }

private lemma apply_finTransport {𝔽 : Type v} [Semiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b)
    (hφ_id : ∀ a : Fin k, φ (le_refl a) = LinearMap.id)
    {a b c : Fin k} (ha : c = a) (hb : c = b) (hab : a ≤ b) (w : V c) :
    φ hab (finTransport (𝔽 := 𝔽) ha w) = finTransport (𝔽 := 𝔽) hb w := by
  subst ha; subst hb; exact LinearMap.congr_fun (hφ_id c) w

private lemma persistenceStepMap_tail {𝔽 : Type v} [Semiring 𝔽] {m : ℕ}
    {V : Fin (m + 1) → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin (m + 1)}, a ≤ b → V a →ₗ[𝔽] V b)
    (hφ_id : ∀ a : Fin (m + 1), φ (le_refl a) = LinearMap.id)
    {n : ℕ} (hmn : m ≤ n) (w : V (Fin.last m)) :
    persistenceStepMap φ n
      ((stageEquiv (𝔽 := 𝔽) V n).symm
        (finTransport (𝔽 := 𝔽) (Fin.ext (Nat.min_eq_right hmn).symm) w)) =
      (stageEquiv (𝔽 := 𝔽) V (n + 1)).symm
        (finTransport (𝔽 := 𝔽) (Fin.ext (Nat.min_eq_right (Nat.le_succ_of_le hmn)).symm) w) :=
  apply_finTransport φ hφ_id _ _ _ w

/-- Forward shift endomorphism on `⨁ n : ℕ, PersistenceStage V n` sending stage `n` to `n + 1`. -/
@[expose] def persistenceShift {𝔽 : Type v} [Semiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) :
    (⨁ n : ℕ, PersistenceStage V n) →ₗ[𝔽] (⨁ n : ℕ, PersistenceStage V n) :=
  DirectSum.toModule 𝔽 ℕ _ fun n ↦
    DirectSum.lof 𝔽 ℕ (PersistenceStage V) (n + 1) ∘ₗ persistenceStepMap φ n

theorem persistenceShift_def {𝔽 : Type v} [Semiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) :
    persistenceShift φ = DirectSum.toModule 𝔽 ℕ _ fun n ↦
      DirectSum.lof 𝔽 ℕ (PersistenceStage V) (n + 1) ∘ₗ persistenceStepMap φ n := rfl

@[simp] theorem persistenceShift_lof {𝔽 : Type v} [Semiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) (n : ℕ) (v : PersistenceStage V n) :
    persistenceShift φ (DirectSum.lof 𝔽 ℕ (PersistenceStage V) n v) =
      DirectSum.lof 𝔽 ℕ (PersistenceStage V) (n + 1) (persistenceStepMap φ n v) := by
  simp [persistenceShift_def]

private theorem persistenceShift_pow_lof_succ {𝔽 : Type v} [Semiring 𝔽] {m : ℕ}
    {V : Fin (m + 1) → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin (m + 1)}, a ≤ b → V a →ₗ[𝔽] V b)
    (hφ_id : ∀ a : Fin (m + 1), φ (le_refl a) = LinearMap.id)
    (hφ_comp : ∀ {a b c : Fin (m + 1)} (hab : a ≤ b) (hbc : b ≤ c),
      φ hbc ∘ₗ φ hab = φ (hab.trans hbc))
    (n r : ℕ) (v : PersistenceStage V n) :
    ((persistenceShift φ) ^ r) (DirectSum.lof 𝔽 ℕ (PersistenceStage V) n v) =
      DirectSum.lof 𝔽 ℕ (PersistenceStage V) (n + r) (persistenceMultiStep φ n r v) := by
  induction r with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id, LinearMap.id_apply]
    have hid := LinearMap.congr_fun
      (hφ_id ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩) v
    exact congrArg (DirectSum.lof 𝔽 ℕ (PersistenceStage V) n) hid.symm
  | succ r ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, persistenceShift_lof]
    let a0 : Fin (m + 1) := ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩
    let a1 : Fin (m + 1) := ⟨min (n + r) m, Nat.lt_succ_of_le (Nat.min_le_right (n + r) m)⟩
    let a2 : Fin (m + 1) :=
      ⟨min (n + r + 1) m, Nat.lt_succ_of_le (Nat.min_le_right (n + r + 1) m)⟩
    have h12 : a0 ≤ a1 := Fin.mk_le_mk.mpr (min_le_min_right m (Nat.le_add_right n r))
    have h23 : a1 ≤ a2 := Fin.mk_le_mk.mpr (min_le_min_right m (Nat.le_succ (n + r)))
    exact congrArg (DirectSum.lof 𝔽 ℕ (PersistenceStage V) (n + r + 1))
      (LinearMap.congr_fun (hφ_comp h12 h23) v)

private theorem persistenceShift_pow_lof {𝔽 : Type v} [Semiring 𝔽] :
    {k : ℕ} → {V : Fin k → Type u} → [∀ a, AddCommGroup (V a)] → [∀ a, Module 𝔽 (V a)] →
      (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) →
      (∀ a : Fin k, φ (le_refl a) = LinearMap.id) →
      (∀ {a b c : Fin k} (hab : a ≤ b) (hbc : b ≤ c), φ hbc ∘ₗ φ hab = φ (hab.trans hbc)) →
      (n r : ℕ) → (v : PersistenceStage V n) →
      ((persistenceShift φ) ^ r) (DirectSum.lof 𝔽 ℕ (PersistenceStage V) n v) =
        DirectSum.lof 𝔽 ℕ (PersistenceStage V) (n + r) (persistenceMultiStep φ n r v)
  | 0, _, _, _, _, _, _, _, _, _ =>
    DirectSum.ext fun _ ↦ @Subsingleton.elim PUnit.{u + 1} inferInstance _ _
  | _ + 1, _, _, _, φ, hφ_id, hφ_comp, n, r, v =>
    persistenceShift_pow_lof_succ φ hφ_id hφ_comp n r v

/-- Stabilized persistence `𝔽[X]`-module `Module.AEval' (persistenceShift φ)` of `φ`. -/
abbrev PersistenceGradedModule {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ}
    {V : Fin k → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) : Type u :=
  Module.AEval' (persistenceShift φ)

/-- Canonical `𝔽`-linear inclusion of stage `n` into `PersistenceGradedModule φ`. -/
@[expose] def persistenceStageLof {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) (n : ℕ) :
    PersistenceStage V n →ₗ[𝔽] PersistenceGradedModule φ :=
  (Module.AEval'.of (persistenceShift φ)).toLinearMap ∘ₗ DirectSum.lof 𝔽 ℕ (PersistenceStage V) n

theorem persistenceStageLof_def {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) (n : ℕ) :
    persistenceStageLof φ n =
      (Module.AEval'.of (persistenceShift φ)).toLinearMap ∘ₗ
        DirectSum.lof 𝔽 ℕ (PersistenceStage V) n := rfl

@[simp] theorem X_smul_persistenceStageLof {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ}
    {V : Fin k → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) (n : ℕ) (v : PersistenceStage V n) :
    (X : 𝔽[X]) • persistenceStageLof φ n v =
      persistenceStageLof φ (n + 1) (persistenceStepMap φ n v) := by
  simp only [persistenceStageLof_def, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Module.AEval'.X_smul_of, persistenceShift_lof]

private theorem X_pow_smul_persistenceStageLof {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ}
    {V : Fin k → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b)
    (hφ_id : ∀ a : Fin k, φ (le_refl a) = LinearMap.id)
    (hφ_comp : ∀ {a b c : Fin k} (hab : a ≤ b) (hbc : b ≤ c), φ hbc ∘ₗ φ hab = φ (hab.trans hbc))
    (n r : ℕ) (v : PersistenceStage V n) :
    (X ^ r : 𝔽[X]) • persistenceStageLof φ n v =
      persistenceStageLof φ (n + r) (persistenceMultiStep φ n r v) := by
  simp only [persistenceStageLof_def, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Module.AEval'.X_pow_smul_of]
  exact congrArg (Module.AEval'.of (persistenceShift φ))
    (persistenceShift_pow_lof φ hφ_id hφ_comp n r v)

/-- Internal `ℤ`-grading on `PersistenceGradedModule φ` placing stage `n` in degree `-(n : ℤ)`. -/
def persistenceInternalGrading {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) :
    TauCeti.InternalGrading 𝔽 (PersistenceGradedModule φ) ℤ :=
  (TauCeti.InternalGrading.mk
    (fun p : ℤ ↦ ⨆ (n : ℕ) (_ : -(n : ℤ) = p), DirectSum.summand 𝔽 (PersistenceStage V) n)
    ((DirectSum.isInternal_summand (R := 𝔽) (M := PersistenceStage V)).iSup_fiber
      (fun n : ℕ ↦ -(n : ℤ)))).map
    (Module.AEval'.of (persistenceShift φ))

private theorem piece_persistenceInternalGrading_neg_nat {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ}
    {V : Fin k → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) (n : ℕ) :
    (persistenceInternalGrading φ).piece (-(n : ℤ)) =
      LinearMap.range (persistenceStageLof φ n) := by
  have hiSup : (⨆ (m : ℕ) (_ : -(m : ℤ) = -(n : ℤ)),
      DirectSum.summand 𝔽 (PersistenceStage V) m) = DirectSum.summand 𝔽 (PersistenceStage V) n := by
    refine le_antisymm (iSup₂_le fun m hm ↦ ?_) (le_iSup₂_of_le n rfl le_rfl)
    obtain rfl : m = n := by omega
    exact le_rfl
  rw [persistenceInternalGrading, TauCeti.InternalGrading.map_piece]; dsimp only
  rw [hiSup, DirectSum.summand_def, ← LinearMap.range_comp, persistenceStageLof_def]

private theorem piece_persistenceInternalGrading_of_pos {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ}
    {V : Fin k → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) {p : ℤ} (hp : 0 < p) :
    (persistenceInternalGrading φ).piece p = ⊥ := by
  have hiSup : (⨆ (m : ℕ) (_ : -(m : ℤ) = p),
      DirectSum.summand 𝔽 (PersistenceStage V) m) = ⊥ := by
    rw [eq_bot_iff]; exact iSup₂_le fun m hm ↦ by omega
  rw [persistenceInternalGrading, TauCeti.InternalGrading.map_piece]; dsimp only
  rw [hiSup, Submodule.map_bot]

/-- Every element of stage `n` lies in homogeneous degree `-(n : ℤ)`. -/
theorem persistenceStageLof_mem_piece {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ} {V : Fin k → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) (n : ℕ) (v : PersistenceStage V n) :
    persistenceStageLof φ n v ∈ (persistenceInternalGrading φ).piece (-(n : ℤ)) := by
  rw [piece_persistenceInternalGrading_neg_nat]; exact LinearMap.mem_range_self _ v

/-- Multiplication by `X : 𝔽[X]` lowers homogeneous degree in `persistenceInternalGrading φ` by
`1`. -/
theorem X_smul_mem_persistenceInternalGrading_piece {𝔽 : Type v} [CommSemiring 𝔽] {k : ℕ}
    {V : Fin k → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) {p : ℤ} {x : PersistenceGradedModule φ}
    (hx : x ∈ (persistenceInternalGrading φ).piece p) :
    (X : 𝔽[X]) • x ∈ (persistenceInternalGrading φ).piece (p - 1) := by
  by_cases hp : 0 < p
  · rw [piece_persistenceInternalGrading_of_pos φ hp, Submodule.mem_bot] at hx
    rw [hx, smul_zero]; exact Submodule.zero_mem _
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -(n : ℤ) := ⟨(-p).toNat, by omega⟩
    rw [piece_persistenceInternalGrading_neg_nat] at hx; obtain ⟨v, rfl⟩ := hx
    rw [X_smul_persistenceStageLof, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring]
    exact persistenceStageLof_mem_piece φ (n + 1) _

private theorem subsingleton_persistenceGradedModule_zero {𝔽 : Type v} [CommSemiring 𝔽]
    {V : Fin 0 → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin 0}, a ≤ b → V a →ₗ[𝔽] V b) :
    Subsingleton (PersistenceGradedModule φ) :=
  ⟨fun _ _ ↦ (Module.AEval'.of (persistenceShift φ)).symm.injective
    (DirectSum.ext fun _ ↦ @Subsingleton.elim PUnit.{u + 1} inferInstance _ _)⟩

/-- When each vector space `V a` is finite-dimensional over `𝔽` and `φ (le_refl a) = id`,
`PersistenceGradedModule φ` is a finitely generated `𝔽[X]`-module. -/
theorem moduleFinite_persistenceGradedModule {𝔽 : Type v} [CommSemiring 𝔽] :
    {k : ℕ} → {V : Fin k → Type u} → [∀ a, AddCommGroup (V a)] → [∀ a, Module 𝔽 (V a)] →
      [∀ a, Module.Finite 𝔽 (V a)] → (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b) →
      (∀ a : Fin k, φ (le_refl a) = LinearMap.id) →
      Module.Finite 𝔽[X] (PersistenceGradedModule φ)
  | 0, _, _, _, _, φ, _ => by
    have : Subsingleton (PersistenceGradedModule φ) := subsingleton_persistenceGradedModule_zero φ
    infer_instance
  | m + 1, V, _, _, _, φ, hφ_id => by
    classical
    choose B hB using fun n : Fin (m + 1) ↦
      (Module.Finite.fg_top : (⊤ : Submodule 𝔽 (PersistenceStage V n.1)).FG)
    let S : Finset (PersistenceGradedModule φ) :=
      Finset.univ.biUnion fun a : Fin (m + 1) ↦ (B a).image (persistenceStageLof φ a.1)
    have hstage_le : ∀ a : Fin (m + 1), ∀ v : PersistenceStage V a.1,
        persistenceStageLof φ a.1 v ∈ Submodule.span 𝔽[X] (S : Set _) := by
      intro a v
      have hv : v ∈ Submodule.span 𝔽 (B a : Set _) := by rw [hB a]; trivial
      refine Submodule.span_induction
        (fun w hw ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem _ hw⟩)))
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun w₁ w₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c w _ hw ↦ by
          rw [map_smul, ← Module.AEval.C_smul (persistenceShift φ) c]
          exact Submodule.smul_mem _ (C c) hw) hv
    have htail : ∀ n : ℕ, ∀ hmn : m ≤ n, ∀ w : V (Fin.last m),
        persistenceStageLof φ n
          ((stageEquiv (𝔽 := 𝔽) V n).symm
            (finTransport (𝔽 := 𝔽) (Fin.ext (Nat.min_eq_right hmn).symm) w)) =
        (X ^ (n - m) : 𝔽[X]) • persistenceStageLof φ m
          ((stageEquiv (𝔽 := 𝔽) V m).symm
            (finTransport (𝔽 := 𝔽) (Fin.ext (Nat.min_self m).symm) w)) := by
      intro n hmn w
      refine Nat.le_induction (by simp) (fun k hk ih ↦ ?_) n hmn
      rw [show k + 1 - m = k - m + 1 by omega, pow_succ', mul_smul, ← ih,
        X_smul_persistenceStageLof, persistenceStepMap_tail φ hφ_id hk w]
    refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
    intro x hx; clear hx
    obtain ⟨y, rfl⟩ := (Module.AEval'.of (persistenceShift φ)).surjective x
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | of n v =>
      rw [← DirectSum.lof_eq_of 𝔽, ← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply,
        ← persistenceStageLof_def]
      by_cases hnm : n ≤ m
      · exact hstage_le ⟨n, Nat.lt_succ_of_le hnm⟩ v
      · have hmn : m ≤ n := by omega
        let heq : Fin.last m = ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩ :=
          Fin.ext (Nat.min_eq_right hmn).symm
        let w : V (Fin.last m) :=
          (finTransport (𝔽 := 𝔽) heq).symm (stageEquiv (𝔽 := 𝔽) V n v)
        have hv_eq : (stageEquiv (𝔽 := 𝔽) V n).symm (finTransport (𝔽 := 𝔽) heq w) = v := by
          dsimp [w]; rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
        rw [← hv_eq, htail n hmn w]
        exact Submodule.smul_mem _ _ (hstage_le ⟨m, Nat.lt_succ_self m⟩ _)

private theorem not_mem_span_X_pow_one_sub_X_mul {𝔽 : Type v} [Field 𝔽] {m : ℕ} (hm : m ≠ 0)
    (p : 𝔽[X]) : 1 - X * p ∉ Ideal.span {(X ^ m : 𝔽[X])} := fun hmem ↦ by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have h0 := congrArg (Polynomial.eval 0) hq; simp [zero_pow hm] at h0

private theorem exists_persistenceStepMap_eq_of_le {𝔽 : Type v} [CommSemiring 𝔽] {m : ℕ}
    {V : Fin (m + 1) → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin (m + 1)}, a ≤ b → V a →ₗ[𝔽] V b)
    (hφ_id : ∀ a : Fin (m + 1), φ (le_refl a) = LinearMap.id)
    {n : ℕ} (hmn : m ≤ n) (v : PersistenceStage V (n + 1)) :
    ∃ u : PersistenceStage V n, persistenceStepMap φ n u = v := by
  let h1 : Fin.last m = ⟨min (n + 1) m, Nat.lt_succ_of_le (Nat.min_le_right (n + 1) m)⟩ :=
    Fin.ext (Nat.min_eq_right (Nat.le_succ_of_le hmn)).symm
  let w : V (Fin.last m) := (finTransport (𝔽 := 𝔽) h1).symm (stageEquiv (𝔽 := 𝔽) V (n + 1) v)
  let h0 : Fin.last m = ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩ :=
    Fin.ext (Nat.min_eq_right hmn).symm
  refine ⟨(stageEquiv (𝔽 := 𝔽) V n).symm (finTransport (𝔽 := 𝔽) h0 w), ?_⟩
  rw [persistenceStepMap_tail φ hφ_id hmn w]
  dsimp [w]; rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

private theorem persistenceStepMap_injective_of_le {𝔽 : Type v} [CommSemiring 𝔽] {m : ℕ}
    {V : Fin (m + 1) → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    (φ : ∀ {a b : Fin (m + 1)}, a ≤ b → V a →ₗ[𝔽] V b)
    (hφ_id : ∀ a : Fin (m + 1), φ (le_refl a) = LinearMap.id)
    {n : ℕ} (hmn : m ≤ n) : Function.Injective (persistenceStepMap φ n) := by
  intro u₁ u₂ heq
  let h0 : Fin.last m = ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩ :=
    Fin.ext (Nat.min_eq_right hmn).symm
  let w₁ := (finTransport (𝔽 := 𝔽) h0).symm (stageEquiv (𝔽 := 𝔽) V n u₁)
  let w₂ := (finTransport (𝔽 := 𝔽) h0).symm (stageEquiv (𝔽 := 𝔽) V n u₂)
  have hu₁ : (stageEquiv (𝔽 := 𝔽) V n).symm (finTransport (𝔽 := 𝔽) h0 w₁) = u₁ := by
    dsimp [w₁]; rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  have hu₂ : (stageEquiv (𝔽 := 𝔽) V n).symm (finTransport (𝔽 := 𝔽) h0 w₂) = u₂ := by
    dsimp [w₂]; rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  rw [← hu₁, ← hu₂, persistenceStepMap_tail φ hφ_id hmn w₁,
    persistenceStepMap_tail φ hφ_id hmn w₂] at heq
  have hw := ((stageEquiv (𝔽 := 𝔽) V (n + 1)).symm.injective.comp
    (finTransport (𝔽 := 𝔽) _).injective) heq
  rw [← hu₁, ← hu₂, hw]

/-- **Graded PID Invariant-Factor / Interval Barcode Decomposition** for a finite filtration of
finite-dimensional `𝔽`-vector spaces `V : Fin k → Type u` (`arXiv:2306.17418v1`, Section 4.1,
`arXiv.tex` lines 441–442). -/
theorem exists_barcode_persistenceGradedModule {𝔽 : Type v} [Field 𝔽] {k : ℕ}
    {V : Fin k → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module 𝔽 (V a)]
    [∀ a, FiniteDimensional 𝔽 (V a)]
    (φ : ∀ {a b : Fin k}, a ≤ b → V a →ₗ[𝔽] V b)
    (hφ_id : ∀ a : Fin k, φ (le_refl a) = LinearMap.id)
    (hφ_comp : ∀ {a b c : Fin k} (hab : a ≤ b) (hbc : b ≤ c),
      φ hbc ∘ₗ φ hab = φ (hab.trans hbc)) :
    ∃ (n_free n_tor : ℕ)
      (g : Fin n_free ⊕ Fin n_tor → PersistenceGradedModule φ)
      (birthFree : Fin n_free → Fin k) (birthTor deathTor : Fin n_tor → Fin k)
      (m : Fin n_tor → ℕ),
      (∀ i, g (.inl i) ∈ (persistenceInternalGrading φ).piece (-(birthFree i : ℤ))) ∧
      (∀ i, Ideal.torsionOf 𝔽[X] (PersistenceGradedModule φ) (g (.inl i)) = ⊥) ∧
      (∀ j, g (.inr j) ∈ (persistenceInternalGrading φ).piece (-(birthTor j : ℤ))) ∧
      (∀ j, m j ≠ 0) ∧
      (∀ j, (birthTor j : ℕ) + m j < k) ∧
      (∀ j, birthTor j < deathTor j) ∧
      (∀ j, (deathTor j : ℕ) = (birthTor j : ℕ) + m j) ∧
      (∀ j, Ideal.torsionOf 𝔽[X] (PersistenceGradedModule φ) (g (.inr j)) =
        Ideal.span {X ^ m j}) ∧
      DirectSum.IsInternal (fun r ↦ 𝔽[X] ∙ g r) := by
  classical
  have : Module.Finite 𝔽[X] (PersistenceGradedModule φ) :=
    moduleFinite_persistenceGradedModule φ hφ_id
  obtain ⟨ι_free, κ_tor, hfin_f, hfin_t, g₀, deg, m₀, hdeg, hfree, hm, htor, hint⟩ :=
    TauCeti.InternalGrading.exists_isInternal_span_singleton
      (G := persistenceInternalGrading φ) (d := 1) (by decide)
      (fun p x hx ↦ by simpa using X_smul_mem_persistenceInternalGrading_piece φ hx)
  have hg_ne_zero : ∀ r : ι_free ⊕ κ_tor, g₀ r ≠ 0 := by
    rintro (i | j) h0
    · have h1 : (1 : 𝔽[X]) ∈ Ideal.torsionOf 𝔽[X] (PersistenceGradedModule φ) (g₀ (.inl i)) := by
        simp [h0]
      rw [hfree i, Ideal.mem_bot] at h1; exact one_ne_zero h1
    · have h1 : (1 : 𝔽[X]) ∈ Ideal.torsionOf 𝔽[X] (PersistenceGradedModule φ) (g₀ (.inr j)) := by
        simp [h0]
      rw [htor j] at h1
      exact not_mem_span_X_pow_one_sub_X_mul (hm j) 0 (by simpa using h1)
  have hdeg_nonpos : ∀ r : ι_free ⊕ κ_tor, deg r ≤ 0 := fun r ↦ by
    by_contra! hpos
    have hmem := hdeg r
    rw [piece_persistenceInternalGrading_of_pos φ hpos, Submodule.mem_bot] at hmem
    exact hg_ne_zero r hmem
  let S : ι_free ⊕ κ_tor → Submodule 𝔽[X] (PersistenceGradedModule φ) := fun r ↦ 𝔽[X] ∙ g₀ r
  let _ : DirectSum.Decomposition S := hint.chooseDecomposition
  have hnot_X_smul : ∀ r : ι_free ⊕ κ_tor, ¬ ∃ y : PersistenceGradedModule φ,
      g₀ r = (X : 𝔽[X]) • y := by
    rintro r ⟨y, hy⟩
    have hcomp := congrArg (fun z ↦ (DirectSum.decompose S z r : PersistenceGradedModule φ)) hy
    rw [DirectSum.decompose_of_mem_same S (Submodule.mem_span_singleton_self (g₀ r)),
      DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul] at hcomp
    obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.mp (DirectSum.decompose S y r).2
    rw [← hp, ← mul_smul] at hcomp
    have hmem : 1 - X * p ∈ Ideal.torsionOf 𝔽[X] (PersistenceGradedModule φ) (g₀ r) := by
      rw [Ideal.mem_torsionOf_iff, sub_smul, one_smul, ← hcomp, sub_self]
    rcases r with i | j
    · rw [hfree i, Ideal.mem_bot] at hmem
      have h0 := congrArg (Polynomial.eval 0) hmem; simp at h0
    · rw [htor j] at hmem; exact not_mem_span_X_pow_one_sub_X_mul (hm j) p hmem
  have hbirth_lt : ∀ r : ι_free ⊕ κ_tor, (-deg r).toNat < k := fun r ↦ by
    set b : ℕ := (-deg r).toNat
    have hb_eq : deg r = -(b : ℤ) := by have := hdeg_nonpos r; omega
    by_contra! hbk
    cases k with
    | zero =>
      have : Subsingleton (PersistenceGradedModule φ) := subsingleton_persistenceGradedModule_zero φ
      exact hg_ne_zero r (Subsingleton.elim _ _)
    | succ k' =>
      obtain ⟨b', hb'⟩ : ∃ b' : ℕ, b = b' + 1 := ⟨b - 1, by omega⟩
      have hmem := hdeg r; rw [hb_eq, hb', piece_persistenceInternalGrading_neg_nat] at hmem
      obtain ⟨v, hv⟩ := hmem
      obtain ⟨u, hu⟩ := exists_persistenceStepMap_eq_of_le φ hφ_id (by omega) v
      refine hnot_X_smul r ⟨persistenceStageLof φ b' u, ?_⟩
      rw [X_smul_persistenceStageLof, hu, hv]
  let bf₀ : ι_free → Fin k := fun i ↦ ⟨(-deg (.inl i)).toNat, hbirth_lt (.inl i)⟩
  let bt₀ : κ_tor → Fin k := fun j ↦ ⟨(-deg (.inr j)).toNat, hbirth_lt (.inr j)⟩
  have htor_bound : ∀ j : κ_tor, (bt₀ j : ℕ) + m₀ j < k := fun j ↦ by
    by_contra! hge
    cases k with
    | zero => exact (bt₀ j).elim0
    | succ k' =>
      have hb_eq : deg (.inr j) = -((bt₀ j : ℕ) : ℤ) := by
        have := hdeg_nonpos (.inr j); dsimp [bt₀]; omega
      have hmem := hdeg (.inr j); rw [hb_eq, piece_persistenceInternalGrading_neg_nat] at hmem
      obtain ⟨v, hv⟩ := hmem
      have hprev_ne : (X ^ (m₀ j - 1) : 𝔽[X]) • g₀ (.inr j) ≠ 0 := fun hprev ↦ by
        have hmem_tor : (X ^ (m₀ j - 1) : 𝔽[X]) ∈
            Ideal.torsionOf 𝔽[X] (PersistenceGradedModule φ) (g₀ (.inr j)) :=
          (Ideal.mem_torsionOf_iff _ _).mpr hprev
        rw [htor j, Ideal.mem_span_singleton] at hmem_tor
        obtain ⟨q, hq⟩ := hmem_tor
        have hq0 : q ≠ 0 := by
          rintro rfl
          have hpow0 : (X ^ (m₀ j - 1) : 𝔽[X]) = 0 := by rw [mul_zero] at hq; exact hq
          exact pow_ne_zero (m₀ j - 1) X_ne_zero hpow0
        have hdeg_eq := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hq0,
          Polynomial.natDegree_X_pow] at hdeg_eq
        have := hm j; omega
      rw [← hv, X_pow_smul_persistenceStageLof φ hφ_id hφ_comp] at hprev_ne
      have hkill : (X ^ m₀ j : 𝔽[X]) • g₀ (.inr j) = 0 :=
        (Ideal.mem_torsionOf_iff _ _).mp (by rw [htor j]; exact Ideal.mem_span_singleton_self _)
      have hstep : (X ^ m₀ j : 𝔽[X]) • g₀ (.inr j) =
          (X : 𝔽[X]) • ((X ^ (m₀ j - 1) : 𝔽[X]) • g₀ (.inr j)) := by
        rw [← mul_smul, ← pow_succ', show m₀ j - 1 + 1 = m₀ j by have := hm j; omega]
      rw [hstep, ← hv, X_pow_smul_persistenceStageLof φ hφ_id hφ_comp,
        X_smul_persistenceStageLof] at hkill
      have hinj1 : Function.Injective (persistenceStageLof φ ((bt₀ j : ℕ) + (m₀ j - 1) + 1)) :=
        (Module.AEval'.of (persistenceShift φ)).injective.comp (DirectSum.of_injective _)
      have hinj2 := persistenceStepMap_injective_of_le φ hφ_id (n := (bt₀ j : ℕ) + (m₀ j - 1))
        (by have := hm j; omega)
      have hu0 : persistenceMultiStep φ (bt₀ j) (m₀ j - 1) v = 0 :=
        hinj2 (hinj1 (hkill.trans (map_zero _).symm) |>.trans (map_zero _).symm)
      exact hprev_ne (by rw [hu0, map_zero])
  let dt₀ : κ_tor → Fin k := fun j ↦ ⟨(bt₀ j : ℕ) + m₀ j, htor_bound j⟩
  obtain ⟨n_free, ⟨ef⟩⟩ := Finite.exists_equiv_fin ι_free
  obtain ⟨n_tor, ⟨et⟩⟩ := Finite.exists_equiv_fin κ_tor
  let e : Fin n_free ⊕ Fin n_tor ≃ ι_free ⊕ κ_tor := ef.symm.sumCongr et.symm
  refine ⟨n_free, n_tor, g₀ ∘ e, bf₀ ∘ ef.symm, bt₀ ∘ et.symm, dt₀ ∘ et.symm, m₀ ∘ et.symm,
    fun i ↦ ?_, fun i ↦ hfree (ef.symm i), fun j ↦ ?_, fun j ↦ hm (et.symm j),
    fun j ↦ htor_bound (et.symm j), fun j ↦ ?_, fun _ ↦ rfl, fun j ↦ htor (et.symm j),
    @DirectSum.IsInternal.comp_equiv _ _ _ _ _ _ _ instDecidableEqSum _ _ hint e⟩
  · have hb : -((bf₀ (ef.symm i) : ℕ) : ℤ) = deg (.inl (ef.symm i)) := by
      have := hdeg_nonpos (.inl (ef.symm i)); dsimp [bf₀]; omega
    simpa [e, hb] using hdeg (.inl (ef.symm i))
  · have hb : -((bt₀ (et.symm j) : ℕ) : ℤ) = deg (.inr (et.symm j)) := by
      have := hdeg_nonpos (.inr (et.symm j)); dsimp [bt₀]; omega
    simpa [e, hb] using hdeg (.inr (et.symm j))
  · rw [Fin.lt_def]; have := hm (et.symm j); dsimp [dt₀]; omega
end PersistenceGradedModule

section VietorisRipsPersistenceBarcode
variable {ι : Type u} [Finite ι] [LinearOrder ι] (𝔽 : Type v) [Field 𝔽]

/-- The `i`-th Vietoris–Rips persistence graded `𝔽[X]`-module associated to `t : Fin k → ℝ`
(`\label{PER}`, `arXiv:2306.17418v1`, `arXiv.tex` lines 437–441). -/
abbrev vietorisRipsPersistenceModule {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (i : ℕ) {k : ℕ}
    {t : Fin k → ℝ} (ht : Monotone t) : Type (max u v) :=
  PersistenceGradedModule
    (V := fun j : Fin k ↦ (vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i)
    (fun {a b : Fin k} (hab : a ≤ b) ↦ vietorisRipsHomologyMap 𝔽 hSymm i (ht hab))

/-- The `i`-th Vietoris–Rips persistence module on a finite vertex set is finitely generated over
`𝔽[X]`. -/
theorem moduleFinite_vietorisRipsPersistenceModule {D : Matrix ι ι ℝ} (hSymm : D.IsSymm) (i : ℕ)
    {k : ℕ} {t : Fin k → ℝ} (ht : Monotone t) :
    Module.Finite 𝔽[X] (vietorisRipsPersistenceModule 𝔽 hSymm i ht) := by
  have : ∀ j : Fin k, FiniteDimensional 𝔽
      ((vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i) := fun j ↦
    finiteDimensional_vietorisRipsComplex_simplicialHomology 𝔽 hSymm (t j) i
  exact moduleFinite_persistenceGradedModule
    (V := fun j : Fin k ↦ (vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i)
    (fun {a b : Fin k} (hab : a ≤ b) ↦ vietorisRipsHomologyMap 𝔽 hSymm i (ht hab))
    (fun a ↦ vietorisRipsHomologyMap_refl 𝔽 hSymm i (t a))

/-- **Vietoris–Rips Persistence Barcode Structure Theorem** (`\label{PER}`, `arXiv:2306.17418v1`,
`arXiv.tex` lines 437–442). -/
theorem exists_barcode_vietorisRipsPersistenceModule {D : Matrix ι ι ℝ} (hSymm : D.IsSymm)
    (i : ℕ) {k : ℕ} {t : Fin k → ℝ} (ht : Monotone t) :
    ∃ (n_free n_tor : ℕ)
      (g : Fin n_free ⊕ Fin n_tor → vietorisRipsPersistenceModule 𝔽 hSymm i ht)
      (birthFree : Fin n_free → Fin k) (birthTor deathTor : Fin n_tor → Fin k)
      (m : Fin n_tor → ℕ),
      (∀ r, g (.inl r) ∈ (persistenceInternalGrading
        (V := fun j : Fin k ↦ (vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i)
        (fun {a b : Fin k} (hab : a ≤ b) ↦ vietorisRipsHomologyMap 𝔽 hSymm i (ht hab))).piece
          (-(birthFree r : ℤ))) ∧
      (∀ r, Ideal.torsionOf 𝔽[X] (vietorisRipsPersistenceModule 𝔽 hSymm i ht) (g (.inl r)) = ⊥) ∧
      (∀ r, g (.inr r) ∈ (persistenceInternalGrading
        (V := fun j : Fin k ↦ (vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i)
        (fun {a b : Fin k} (hab : a ≤ b) ↦ vietorisRipsHomologyMap 𝔽 hSymm i (ht hab))).piece
          (-(birthTor r : ℤ))) ∧
      (∀ r, m r ≠ 0) ∧ (∀ r, (birthTor r : ℕ) + m r < k) ∧
      (∀ r, birthTor r < deathTor r) ∧ (∀ r, t (birthTor r) ≤ t (deathTor r)) ∧
      (∀ r, (deathTor r : ℕ) = (birthTor r : ℕ) + m r) ∧
      (∀ r, Ideal.torsionOf 𝔽[X] (vietorisRipsPersistenceModule 𝔽 hSymm i ht) (g (.inr r)) =
        Ideal.span {X ^ m r}) ∧
      DirectSum.IsInternal (fun r ↦ 𝔽[X] ∙ g r) := by
  have : ∀ j : Fin k, FiniteDimensional 𝔽
      ((vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i) := fun j ↦
    finiteDimensional_vietorisRipsComplex_simplicialHomology 𝔽 hSymm (t j) i
  obtain ⟨nf, nt, g, bf, bt, dt, m, hgf, hfree, hgt, hm, hlt, hlt_bd, hdt, htor, hint⟩ :=
    exists_barcode_persistenceGradedModule
      (V := fun j : Fin k ↦ (vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i)
      (fun {a b : Fin k} (hab : a ≤ b) ↦ vietorisRipsHomologyMap 𝔽 hSymm i (ht hab))
      (fun a ↦ vietorisRipsHomologyMap_refl 𝔽 hSymm i (t a))
      (fun hab hbc ↦ vietorisRipsHomologyMap_comp 𝔽 hSymm i (ht hab) (ht hbc))
  exact ⟨nf, nt, g, bf, bt, dt, m, hgf, hfree, hgt, hm, hlt, hlt_bd, fun r ↦ ht (hlt_bd r).le,
    hdt, htor, hint⟩

/-- Specialization of `exists_barcode_vietorisRipsPersistenceModule` to strictly increasing
threshold sequences `t₁ < ⋯ < t_k`. -/
theorem exists_barcode_vietorisRipsPersistenceModule_of_strictMono {D : Matrix ι ι ℝ}
    (hSymm : D.IsSymm) (i : ℕ) {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t) :
    ∃ (n_free n_tor : ℕ)
      (g : Fin n_free ⊕ Fin n_tor → vietorisRipsPersistenceModule 𝔽 hSymm i ht.monotone)
      (birthFree : Fin n_free → Fin k) (birthTor deathTor : Fin n_tor → Fin k)
      (m : Fin n_tor → ℕ),
      (∀ r, g (.inl r) ∈ (persistenceInternalGrading
        (V := fun j : Fin k ↦ (vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i)
        (fun {a b : Fin k} (hab : a ≤ b) ↦
          vietorisRipsHomologyMap 𝔽 hSymm i (ht.monotone hab))).piece (-(birthFree r : ℤ))) ∧
      (∀ r, Ideal.torsionOf 𝔽[X] (vietorisRipsPersistenceModule 𝔽 hSymm i ht.monotone)
        (g (.inl r)) = ⊥) ∧
      (∀ r, g (.inr r) ∈ (persistenceInternalGrading
        (V := fun j : Fin k ↦ (vietorisRipsComplex D hSymm (t j)).SimplicialHomology 𝔽 i)
        (fun {a b : Fin k} (hab : a ≤ b) ↦
          vietorisRipsHomologyMap 𝔽 hSymm i (ht.monotone hab))).piece (-(birthTor r : ℤ))) ∧
      (∀ r, m r ≠ 0) ∧ (∀ r, (birthTor r : ℕ) + m r < k) ∧
      (∀ r, birthTor r < deathTor r) ∧ (∀ r, t (birthTor r) < t (deathTor r)) ∧
      (∀ r, (deathTor r : ℕ) = (birthTor r : ℕ) + m r) ∧
      (∀ r, Ideal.torsionOf 𝔽[X] (vietorisRipsPersistenceModule 𝔽 hSymm i ht.monotone)
        (g (.inr r)) = Ideal.span {X ^ m r}) ∧
      DirectSum.IsInternal (fun r ↦ 𝔽[X] ∙ g r) := by
  obtain ⟨nf, nt, g, bf, bt, dt, m, hgf, hfree, hgt, hm, hlt, hlt_bd, _, hdt, htor, hint⟩ :=
    exists_barcode_vietorisRipsPersistenceModule 𝔽 hSymm i ht.monotone
  exact ⟨nf, nt, g, bf, bt, dt, m, hgf, hfree, hgt, hm, hlt, hlt_bd, fun r ↦ ht (hlt_bd r),
    hdt, htor, hint⟩
end VietorisRipsPersistenceBarcode

end Papers.arxiv_2306_17418
