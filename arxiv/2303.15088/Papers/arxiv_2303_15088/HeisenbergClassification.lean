module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Classification of Heisenberg Lie Superalgebras (`\label{th3.4}`, `\label{th3.6}`)

Formalization of the even- and odd-center Heisenberg classification theorems in Section 1 of
Ibrahem Yakzan Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of
class two and skew-supersymmetric bilinear maps" (`arXiv:2303.15088`, lines 144–157), together
with a formal counterexample over `ℝ` showing that `\label{th3.4}` requires quadratic closure:

1. `evenHeisenberg_classification` (`\label{th3.4}`): over a quadratically closed field `F` of
   characteristic `≠ 2`, every finite-dimensional even-center Heisenberg Lie superalgebra has
   superdimension `(2 * m + 1 | n)` (`1 ≤ m + n`) and is isomorphic to `evenHeisenbergModel F m n`.
2. `oddHeisenberg_classification` (`\label{th3.6}`): over any field `F`, every finite-dimensional
   odd-center Heisenberg Lie superalgebra has superdimension `(m | m + 1)` (`1 ≤ m`) and is
   isomorphic to `oddHeisenbergModel F m`.
3. `counterexample_evenHeisenberg_classification_real`: `(1 | 2)`-dimensional even-center
   Heisenberg Lie superalgebra over `ℝ` not isomorphic to any `evenHeisenbergModel ℝ m n`.

## Main declarations

- `Papers.«arxiv-2303.15088».evenHeisenberg_classification`
- `Papers.«arxiv-2303.15088».oddHeisenberg_classification`
- `Papers.«arxiv-2303.15088».counterexample_evenHeisenberg_classification_real`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

/-! ### Heisenberg Classification Theorems (`\label{th3.4}`, `\label{th3.6}`) and Counterexample -/

section HeisenbergClassification

/-- **Theorem `\label{th3.4}`** (`main.tex:144–149`, over quadratically closed fields of
characteristic `≠ 2`): every finite-dimensional even-center Heisenberg Lie superalgebra `(L, ℒ)`
has superdimension `(2 * m + 1 | n)` (`1 ≤ m + n`) and is isomorphic to `evenHeisenbergModel F m n`.
(Quadratic closure `hsq : ∀ a : F, ∃ b : F, b * b = a` is required; see
`counterexample_evenHeisenberg_classification_real`.) -/
theorem evenHeisenberg_classification {F L : Type*} [Field F] [NeZero (2 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a) [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (h : IsEvenCenterHeisenberg ℒ) :
    ∃ (m n : ℕ), 1 ≤ m + n ∧ Module.finrank F (ℒ 0) = 2 * m + 1 ∧
      Module.finrank F (ℒ 1) = n ∧
      Nonempty (
        let _ := evenHeisenbergModel F m n
        LieSuperalgebra.Equiv F ℒ (evenHeisenbergGrading F m n)) :=
  exists_iso_evenHeisenbergModel hsq ℒ h

/-- **Theorem `\label{th3.6}`** (`main.tex:154–157`): every finite-dimensional odd-center
Heisenberg Lie superalgebra `(L, ℒ)` over any field `F` has superdimension `(m | m + 1)` (`1 ≤ m`)
and is isomorphic to `oddHeisenbergModel F m`. -/
theorem oddHeisenberg_classification {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (h : IsOddCenterHeisenberg ℒ) :
    ∃ (m : ℕ), 1 ≤ m ∧ Module.finrank F (ℒ 0) = m ∧ Module.finrank F (ℒ 1) = m + 1 ∧
      Nonempty (
        let _ := oddHeisenbergModel F m
        LieSuperalgebra.Equiv F ℒ (oddHeisenbergGrading F m)) :=
  exists_iso_oddHeisenbergModel ℒ h

/-- **Counterexample to un-closed Theorem `\label{th3.4}` (`main.tex:144–149`)**: over `ℝ`, the
`(1 | 2)`-dimensional Lie superalgebra `L = ℝ × (ℝ × ℝ)` with `[y₁, y₁] = z`, `[y₂, y₂] = -z`
(`[(z, (y₁, y₂)), (z', (y₁', y₂'))] = (y₁ * y₁' - y₂ * y₂', (0, 0))`) is an even-center
Heisenberg Lie superalgebra (`IsEvenCenterHeisenberg`), yet is not isomorphic to any model
`evenHeisenbergModel ℝ m n` because `(0, (1, 1)) ∈ ℒ 1` is nonzero and self-isotropic whereas
`evenHeisenbergModel ℝ m n` has anisotropic odd part. -/
theorem counterexample_evenHeisenberg_classification_real :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℝ L) (_ : FiniteDimensional ℝ L)
      (ℒ : ZMod 2 → Submodule ℝ L) (d : DirectSum.Decomposition ℒ)
      (ls : @LieSuperalgebra ℝ L _ _ _ ℒ d),
      let _ := d
      let _ := ls
      IsEvenCenterHeisenberg ℒ ∧
      Module.finrank ℝ ↥(ℒ 0) = 1 ∧
      Module.finrank ℝ ↥(ℒ 1) = 2 ∧
      ¬ ∃ m n : ℕ, 1 ≤ m + n ∧ Nonempty (
        let _ := evenHeisenbergModel ℝ m n
        LieSuperalgebra.Equiv ℝ ℒ (evenHeisenbergGrading ℝ m n)) := by
  let L := ℝ × (ℝ × ℝ)
  let ℒ : ZMod 2 → Submodule ℝ L := Superalgebra.prodGrading ℝ ℝ (ℝ × ℝ)
  let _ : DirectSum.Decomposition ℒ := Superalgebra.instDecompositionProdGrading ℝ ℝ (ℝ × ℝ)
  let br : L →ₗ[ℝ] L →ₗ[ℝ] L :=
    LinearMap.mk₂ ℝ (fun a b ↦ (a.2.1 * b.2.1 - a.2.2 * b.2.2, (0, 0)))
      (fun a₁ a₂ b ↦ Prod.ext
        (by change (a₁.2.1 + a₂.2.1) * b.2.1 - (a₁.2.2 + a₂.2.2) * b.2.2 =
          (a₁.2.1 * b.2.1 - a₁.2.2 * b.2.2) + (a₂.2.1 * b.2.1 - a₂.2.2 * b.2.2); ring)
        (by change (0, 0) = ((0 : ℝ) + 0, (0 : ℝ) + 0); simp))
      (fun c a b ↦ Prod.ext
        (by change (c * a.2.1) * b.2.1 - (c * a.2.2) * b.2.2 =
          c * (a.2.1 * b.2.1 - a.2.2 * b.2.2); ring)
        (by change (0, 0) = (c * 0, c * 0); simp))
      (fun a b₁ b₂ ↦ Prod.ext
        (by change a.2.1 * (b₁.2.1 + b₂.2.1) - a.2.2 * (b₁.2.2 + b₂.2.2) =
          (a.2.1 * b₁.2.1 - a.2.2 * b₁.2.2) + (a.2.1 * b₂.2.1 - a.2.2 * b₂.2.2); ring)
        (by change (0, 0) = ((0 : ℝ) + 0, (0 : ℝ) + 0); simp))
      (fun c a b ↦ Prod.ext
        (by change a.2.1 * (c * b.2.1) - a.2.2 * (c * b.2.2) =
          c * (a.2.1 * b.2.1 - a.2.2 * b.2.2); ring)
        (by change (0, 0) = (c * 0, c * 0); simp))
  let ls : LieSuperalgebra ℝ ℒ :=
    { bracket := br
      bracket_mem_grading := fun {i j a b} ha hb ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [mem_prodGrading_zero_iff] at ha
          rw [zero_add, mem_prodGrading_zero_iff]; rfl
        · rw [mem_prodGrading_zero_iff] at ha
          rw [zero_add, mem_prodGrading_one_iff]
          have ha1 : a.2.1 = 0 := congrArg Prod.fst ha
          have ha2 : a.2.2 = 0 := congrArg Prod.snd ha
          change (br a b).1 = 0
          simp [br, ha1, ha2]
        · rw [mem_prodGrading_zero_iff] at hb
          rw [add_zero, mem_prodGrading_one_iff]
          have hb1 : b.2.1 = 0 := congrArg Prod.fst hb
          have hb2 : b.2.2 = 0 := congrArg Prod.snd hb
          change (br a b).1 = 0
          simp [br, hb1, hb2]
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]; rfl
      bracket_skew := fun {i j a b} ha hb ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [mem_prodGrading_zero_iff] at ha hb
          have ha1 : a.2.1 = 0 := congrArg Prod.fst ha
          have ha2 : a.2.2 = 0 := congrArg Prod.snd ha
          have hb1 : b.2.1 = 0 := congrArg Prod.fst hb
          have hb2 : b.2.2 = 0 := congrArg Prod.snd hb
          have h1 : br a b = 0 := Prod.ext (by simp [br, ha1, ha2, hb1, hb2]) rfl
          have h2 : br b a = 0 := Prod.ext (by simp [br, ha1, ha2, hb1, hb2]) rfl
          rw [h1, h2, smul_zero, neg_zero]
        · rw [mem_prodGrading_zero_iff] at ha
          have ha1 : a.2.1 = 0 := congrArg Prod.fst ha
          have ha2 : a.2.2 = 0 := congrArg Prod.snd ha
          have h1 : br a b = 0 := Prod.ext (by simp [br, ha1, ha2]) rfl
          have h2 : br b a = 0 := Prod.ext (by simp [br, ha1, ha2]) rfl
          rw [h1, h2, smul_zero, neg_zero]
        · rw [mem_prodGrading_zero_iff] at hb
          have hb1 : b.2.1 = 0 := congrArg Prod.fst hb
          have hb2 : b.2.2 = 0 := congrArg Prod.snd hb
          have h1 : br a b = 0 := Prod.ext (by simp [br, hb1, hb2]) rfl
          have h2 : br b a = 0 := Prod.ext (by simp [br, hb1, hb2]) rfl
          rw [h1, h2, smul_zero, neg_zero]
        · rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
          exact Prod.ext (by simp [br, mul_comm]) rfl
      bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by
        have h1 : ∀ a b c : L, br a (br b c) = 0 := fun _ _ _ ↦
          Prod.ext (by simp [br]) rfl
        have h2 : ∀ a b c : L, br (br a b) c = 0 := fun _ _ _ ↦
          Prod.ext (by simp [br]) rfl
        simp only [show bracket ℒ = br from rfl, h1, h2, smul_zero, add_zero] }
  have hD : derivedSubmodule ℒ = ℒ 0 := by
    refine le_antisymm ?_ ?_
    · rw [derivedSubmodule_le_iff]
      intro a b
      change br a b ∈ ℒ 0
      rw [mem_prodGrading_zero_iff]; rfl
    · intro x hx
      rw [mem_prodGrading_zero_iff] at hx
      have heq : bracket ℒ (0, (1, 0)) (0, (x.1, 0)) = x := by
        change br (0, (1, 0)) (0, (x.1, 0)) = x
        exact Prod.ext (by simp [br]) hx.symm
      rw [← heq]
      exact bracket_mem_derivedSubmodule ℒ _ _
  have hZ : centerSubmodule ℒ = ℒ 0 := by
    refine le_antisymm ?_ ?_
    · intro z hz
      rw [mem_prodGrading_zero_iff]
      have h1 := (mem_centerSubmodule_iff ℒ).mp hz (0, (1, 0))
      have h2 := (mem_centerSubmodule_iff ℒ).mp hz (0, (0, 1))
      change br z (0, (1, 0)) = 0 at h1
      change br z (0, (0, 1)) = 0 at h2
      have h1' : z.2.1 = 0 := by simpa [br] using congrArg Prod.fst h1
      have h2' : z.2.2 = 0 := by simpa [br] using congrArg Prod.fst h2
      exact Prod.ext h1' h2'
    · intro z hz
      rw [mem_prodGrading_zero_iff] at hz
      have hz1 : z.2.1 = 0 := congrArg Prod.fst hz
      have hz2 : z.2.2 = 0 := congrArg Prod.snd hz
      refine (mem_centerSubmodule_iff ℒ).mpr fun w ↦ ?_
      change br z w = 0
      exact Prod.ext (by simp [br, hz1, hz2]) rfl
  have hdim0 : Module.finrank ℝ ↥(ℒ 0) = 1 := by
    have e0 : ℝ ≃ₗ[ℝ] ↥(ℒ 0) :=
      { toFun := fun r ↦ ⟨(r, (0, 0)), (mem_prodGrading_zero_iff ℝ _ _).mpr rfl⟩
        invFun := fun x ↦ x.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦
          Subtype.ext (Prod.ext rfl ((mem_prodGrading_zero_iff ℝ _ _).mp x.2).symm)
        map_add' := fun _ _ ↦
          Subtype.ext (Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm))
        map_smul' := fun c _ ↦
          Subtype.ext (Prod.ext rfl (Prod.ext (smul_zero c).symm (smul_zero c).symm)) }
    rw [← e0.finrank_eq, Module.finrank_self]
  have hdim1 : Module.finrank ℝ ↥(ℒ 1) = 2 := by
    have e1 : (ℝ × ℝ) ≃ₗ[ℝ] ↥(ℒ 1) :=
      { toFun := fun p ↦ ⟨(0, p), (mem_prodGrading_one_iff ℝ _ _).mpr rfl⟩
        invFun := fun x ↦ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦
          Subtype.ext (Prod.ext ((mem_prodGrading_one_iff ℝ _ _).mp x.2).symm rfl)
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
        map_smul' := fun c _ ↦ Subtype.ext (Prod.ext (smul_zero c).symm rfl) }
    rw [← e1.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hHeis : IsEvenCenterHeisenberg ℒ := by
    rw [isEvenCenterHeisenberg_iff, isHeisenberg_iff, hZ, hD]
    exact ⟨⟨rfl, hdim0⟩, by rw [inf_idem, hdim0]⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, ℒ, inferInstance, ls, ?_⟩
  dsimp only
  refine ⟨hHeis, hdim0, hdim1, ?_⟩
  rintro ⟨m, n, _, ⟨e⟩⟩
  let _ := evenHeisenbergModel ℝ m n
  let u : L := (0, (1, 1))
  have hu1 : u ∈ ℒ 1 := (mem_prodGrading_one_iff ℝ _ _).mpr rfl
  have heu1 : (e u).1 = 0 := by
    have heu_mem : e u ∈ evenHeisenbergGrading ℝ m n 1 := e.map_mem hu1
    exact (mem_prodGrading_one_iff ℝ _ _).mp heu_mem
  have hbr_u : bracket ℒ u u = 0 := Prod.ext (by change 1 * 1 - 1 * 1 = (0 : ℝ); ring) rfl
  have hbr_eu : (evenHeisenbergModel ℝ m n).bracket (e u) (e u) = 0 := by
    change bracket (evenHeisenbergGrading ℝ m n) (e u) (e u) = 0
    rw [← e.map_bracket, hbr_u, map_zero]
  rw [evenHeisenbergModel_bracket_apply, heu1] at hbr_eu
  have hsum0 : ∑ j : Fin n, (e u).2 j * (e u).2 j = 0 := by
    have hfst := congrArg (fun p ↦ p.1.2.2) hbr_eu
    simpa using hfst
  have hsq0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (e u).2 j * (e u).2 j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg ((e u).2 j)).mp hsum0
  have heu2 : (e u).2 = 0 := funext fun j ↦
    mul_self_eq_zero.mp (hsq0 j (Finset.mem_univ j))
  have heu0 : e u = 0 := Prod.ext heu1 heu2
  have h0 : e 0 = 0 := map_zero e
  have hu0 : u = 0 := e.injective (heu0.trans h0.symm)
  exact one_ne_zero (congrArg (fun p ↦ p.2.1) hu0)

end HeisenbergClassification

end Papers.arxiv_2303_15088
