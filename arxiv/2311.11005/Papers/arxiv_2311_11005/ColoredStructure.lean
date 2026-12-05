module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueliang Li, Yuan Si, "Rainbow and
   Gallai-Rado numbers involving binary function equations", arXiv:2311.11005,
   https://arxiv.org/abs/2311.11005. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11005.LambdaClasses

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Rainbow-Free Coloring Construction and Shift Structure

This module formalizes the second half of Section 2 of Xueliang Li and Yuan Si, *Rainbow and
Gallai--Rado numbers involving binary function equations* (`arXiv:2311.11005v2`,
`main.tex`): the maximal rainbow-free coloring construction
`maxColoring` on `[n]`, exact counting of orbit-head classes for linear equations `y = ax + b`,
and the shift specialization `y = x + b` used throughout Section 4.

## Main declarations

- `Papers.arxiv_2311_11005.IsMaxColorStructure`, `orbitHead`, `orbitHeadsFinset`,
  `maxColorCount`, `maxColoring`, `maxColoring_surjective`, `maxColoring_isMaxColorStructure`,
  `maxColoring_no_rainbowSol`, `card_le_maxColorCount_of_no_rainbowSol`,
  `maxColorCount_linearBinFun`: maximal rainbow-free coloring construction and optimality.
- `Papers.arxiv_2311_11005.mem_lambdaClassInf_shift_iff`, `mem_lambdaClassFin_shift_iff`,
  `exists_mem_lambdaClassInf_shift`, `disjoint_lambdaClassInf_shift`,
  `no_rainbowSol_shiftEq_b_colors_iff`, `injective_of_no_rainbowSol_shiftEq`,
  `same_color_iff_mod_eq_of_no_rainbowSol_shiftEq`, `no_rainbowSolInf_shiftEq_b_colors_iff`,
  `injective_of_no_rainbowSolInf_shiftEq`: shift specialization `y = x + b`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Definition 2.4 (`lines 199–203`): `IsMaxColorStructure`, `maxColoring`,
  `maxColoring_surjective`, `maxColoring_isMaxColorStructure`, `maxColoring_no_rainbowSol`,
  `card_le_maxColorCount_of_no_rainbowSol`.
- Corollary 2.5 (`lines 206–208`): `no_rainbowSol_shiftEq_b_colors_iff`,
  `injective_of_no_rainbowSol_shiftEq`, `no_rainbowSolInf_shiftEq_b_colors_iff`,
  `injective_of_no_rainbowSolInf_shiftEq`.
-/

public section

namespace Papers.arxiv_2311_11005

/-! ### 1. Maximal Coloring Construction -/

section MaximalColoring

/-- Predicate encoding Definition `\label{Def-Colored structure}` for a coloring
`χ : IccOne n → κ`: every $\lambda$-class `lambdaClassFin f n ℓ` is monochromatic, and any two
disjoint $\lambda$-classes receive distinct colors. -/
def IsMaxColorStructure {κ : Type*} (f : ℕ+ → ℕ+) (n : ℕ) (χ : IccOne n → κ) : Prop :=
  (∀ ℓ : IccOne n, IsMonoLambdaClass f n ℓ.val χ) ∧
    ∀ ℓ₁ ℓ₂ : IccOne n,
      Disjoint (lambdaClassFin f n ℓ₁.val) (lambdaClassFin f n ℓ₂.val) → χ ℓ₁ ≠ χ ℓ₂

/-- Definitional unfolding of `IsMaxColorStructure`. -/
theorem isMaxColorStructure_def {κ : Type*} (f : ℕ+ → ℕ+) (n : ℕ) (χ : IccOne n → κ) :
    IsMaxColorStructure f n χ =
      ((∀ ℓ : IccOne n, IsMonoLambdaClass f n ℓ.val χ) ∧
        ∀ ℓ₁ ℓ₂ : IccOne n,
          Disjoint (lambdaClassFin f n ℓ₁.val) (lambdaClassFin f n ℓ₂.val) → χ ℓ₁ ≠ χ ℓ₂) := by
  rfl

@[simp, grind =] theorem isMaxColorStructure_iff {κ : Type*} {f : ℕ+ → ℕ+} {n : ℕ}
    {χ : IccOne n → κ} :
    IsMaxColorStructure f n χ ↔
      (∀ ℓ : IccOne n, IsMonoLambdaClass f n ℓ.val χ) ∧
        ∀ ℓ₁ ℓ₂ : IccOne n,
          Disjoint (lambdaClassFin f n ℓ₁.val) (lambdaClassFin f n ℓ₂.val) → χ ℓ₁ ≠ χ ℓ₂ :=
  by rfl

/-- If `z` lies in both `lambdaClassInf f ℓ₁` and `lambdaClassInf f ℓ₂` with `ℓ₁ ≤ ℓ₂` for a
strictly increasing `f : ℕ+ → ℕ+`, then `ℓ₂ ∈ lambdaClassInf f ℓ₁`. -/
theorem mem_lambdaClassInf_of_common_strictMono {f : ℕ+ → ℕ+} (hf : StrictMono f)
    {ℓ₁ ℓ₂ z : ℕ+} (h₁ : z ∈ lambdaClassInf f ℓ₁) (h₂ : z ∈ lambdaClassInf f ℓ₂)
    (hle : ℓ₁ ≤ ℓ₂) : ℓ₂ ∈ lambdaClassInf f ℓ₁ := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rcases mem_lambdaClassInf_iff.mp h₁ with ⟨i, hi⟩
    rcases mem_lambdaClassInf_iff.mp h₂ with ⟨j, hj⟩
    have hij : j ≤ i := by
      by_contra hlt_ji
      have hij' : i < j := Nat.lt_of_not_ge hlt_ji
      have hle_ij : f^[i] ℓ₁ ≤ f^[j] ℓ₁ := iterate_le_of_strictMono_pnat hf (le_of_lt hij') ℓ₁
      have hlt_j : f^[j] ℓ₁ < f^[j] ℓ₂ := hf.iterate j hlt
      have hlt_all : f^[i] ℓ₁ < f^[j] ℓ₂ := lt_of_le_of_lt hle_ij hlt_j
      rw [← hi, ← hj] at hlt_all
      exact lt_irrefl z hlt_all
    refine mem_lambdaClassInf_iff.mpr ⟨i - j, ?_⟩
    have hadd : j + (i - j) = i := Nat.add_sub_cancel' hij
    have heq : f^[j] (f^[i - j] ℓ₁) = f^[j] ℓ₂ := by
      rw [← Function.iterate_add_apply, hadd, ← hi, ← hj]
    exact ((hf.injective.iterate j) heq).symm
  · exact self_mem_lambdaClassInf f ℓ₁

/-- Canonical orbit-head representative of `x : ℕ+` under `f : ℕ+ → ℕ+`: the smallest `ℓ : ℕ+`
such that `x ∈ lambdaClassInf f ℓ`. -/
noncomputable def orbitHead (f : ℕ+ → ℕ+) (x : ℕ+) : ℕ+ := by
  classical
  exact ⟨Nat.find (⟨(x : ℕ), ⟨x, self_mem_lambdaClassInf f x, rfl⟩⟩ :
    ∃ m : ℕ, ∃ ℓ : ℕ+, x ∈ lambdaClassInf f ℓ ∧ (ℓ : ℕ) = m), by
    rcases Nat.find_spec (⟨(x : ℕ), ⟨x, self_mem_lambdaClassInf f x, rfl⟩⟩ :
      ∃ m : ℕ, ∃ ℓ : ℕ+, x ∈ lambdaClassInf f ℓ ∧ (ℓ : ℕ) = m) with ⟨ℓ, _, hval⟩
    have hpos := ℓ.pos
    omega⟩

private lemma orbitHead_spec (f : ℕ+ → ℕ+) (x : ℕ+) :
    x ∈ lambdaClassInf f (orbitHead f x) ∧ orbitHead f x ≤ x ∧
      ∀ ℓ : ℕ+, x ∈ lambdaClassInf f ℓ → orbitHead f x ≤ ℓ := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ ℓ : ℕ+, x ∈ lambdaClassInf f ℓ ∧ (ℓ : ℕ) = m
  have hex : ∃ m, P m := ⟨(x : ℕ), ⟨x, self_mem_lambdaClassInf f x, rfl⟩⟩
  rcases Nat.find_spec hex with ⟨ℓ₀, hmem₀, hval₀⟩
  have hhead_val : (orbitHead f x : ℕ) = (ℓ₀ : ℕ) := by
    change Nat.find hex = (ℓ₀ : ℕ)
    exact hval₀.symm
  have hhead_eq : orbitHead f x = ℓ₀ := PNat.eq hhead_val
  refine ⟨hhead_eq ▸ hmem₀, ?_, ?_⟩
  · exact (PNat.coe_le_coe _ _).mp (Nat.find_min' hex ⟨x, self_mem_lambdaClassInf f x, rfl⟩)
  · intro ℓ hmem
    exact (PNat.coe_le_coe _ _).mp (Nat.find_min' hex ⟨ℓ, hmem, rfl⟩)

/-- Every `x : ℕ+` belongs to the infinite $\lambda$-class of `orbitHead f x`. -/
theorem mem_lambdaClassInf_orbitHead (f : ℕ+ → ℕ+) (x : ℕ+) :
    x ∈ lambdaClassInf f (orbitHead f x) :=
  (orbitHead_spec f x).1

/-- `orbitHead f x ≤ x` for every `x : ℕ+`. -/
theorem orbitHead_le (f : ℕ+ → ℕ+) (x : ℕ+) : orbitHead f x ≤ x :=
  (orbitHead_spec f x).2.1

/-- `orbitHead f x = orbitHead f (f x)` whenever `f` is strictly increasing. -/
theorem orbitHead_apply {f : ℕ+ → ℕ+} (hf : StrictMono f) (x : ℕ+) :
    orbitHead f (f x) = orbitHead f x := by
  have hx_mem : x ∈ lambdaClassInf f (orbitHead f x) := mem_lambdaClassInf_orbitHead f x
  have hfx_mem : f x ∈ lambdaClassInf f (orbitHead f x) := apply_mem_lambdaClassInf hx_mem
  have hle1 : orbitHead f (f x) ≤ orbitHead f x := (orbitHead_spec f (f x)).2.2 _ hfx_mem
  have hfx_mem2 : f x ∈ lambdaClassInf f (orbitHead f (f x)) := mem_lambdaClassInf_orbitHead f (f x)
  have hhead_in : orbitHead f x ∈ lambdaClassInf f (orbitHead f (f x)) :=
    mem_lambdaClassInf_of_common_strictMono hf hfx_mem2 hfx_mem hle1
  have hx_in2 : x ∈ lambdaClassInf f (orbitHead f (f x)) :=
    lambdaClassInf_subset_of_mem hhead_in hx_mem
  have hle2 : orbitHead f x ≤ orbitHead f (f x) := (orbitHead_spec f x).2.2 _ hx_in2
  exact le_antisymm hle1 hle2

/-- `orbitHead f (f^[k] x) = orbitHead f x` for all `k : ℕ` when `f` is strictly increasing. -/
theorem orbitHead_iterate {f : ℕ+ → ℕ+} (hf : StrictMono f) (k : ℕ) (x : ℕ+) :
    orbitHead f (f^[k] x) = orbitHead f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', orbitHead_apply hf, ih]

/-- Idempotence of `orbitHead`: `orbitHead f (orbitHead f x) = orbitHead f x`. -/
theorem orbitHead_idem {f : ℕ+ → ℕ+} (hf : StrictMono f) (x : ℕ+) :
    orbitHead f (orbitHead f x) = orbitHead f x := by
  rcases mem_lambdaClassInf_iff.mp (mem_lambdaClassInf_orbitHead f x) with ⟨k, hk⟩
  have h1 := orbitHead_iterate hf k (orbitHead f x)
  rw [← hk] at h1
  exact h1.symm

/-- `orbitHead f x = x` iff `x` has no strictly smaller preimage under `f`. -/
theorem orbitHead_eq_self_iff {f : ℕ+ → ℕ+} (hf : StrictMono f) {x : ℕ+} :
    orbitHead f x = x ↔ ∀ z : ℕ+, z < x → f z ≠ x := by
  constructor
  · intro heq z hzx hfz
    have hmem : x ∈ lambdaClassInf f z := mem_lambdaClassInf_iff.mpr ⟨1, by simpa using hfz.symm⟩
    have hle : orbitHead f x ≤ z := (orbitHead_spec f x).2.2 z hmem
    rw [heq] at hle
    exact absurd hzx (not_lt_of_ge hle)
  · intro hno
    rcases mem_lambdaClassInf_iff.mp (mem_lambdaClassInf_orbitHead f x) with ⟨k, hk⟩
    rcases k with _ | k
    · simpa using hk.symm
    · let z := f^[k] (orbitHead f x)
      have hfz : f z = x := by
        dsimp only [z]
        rw [← Function.iterate_succ_apply' f k (orbitHead f x)]
        exact hk.symm
      have hzx_le : z ≤ x := hfz ▸ self_le_of_strictMono_pnat hf z
      rcases lt_or_eq_of_le hzx_le with hlt | heq_z
      · exact False.elim (hno z hlt hfz)
      · have hiter_eq : f^[k] (orbitHead f x) = f^[k] (f (orbitHead f x)) := by
          calc
            f^[k] (orbitHead f x) = z := rfl
            _ = x := heq_z
            _ = f^[k + 1] (orbitHead f x) := hk
            _ = f^[k] (f (orbitHead f x)) := Function.iterate_succ_apply f k _
        have hf0 : orbitHead f x = f (orbitHead f x) := (hf.injective.iterate k) hiter_eq
        have hconst : ∀ m : ℕ, f^[m] (orbitHead f x) = orbitHead f x := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, ← hf0]
        exact (hk.trans (hconst (k + 1))).symm

/-- Two elements `x, y : IccOne n` have the same `orbitHead` iff `lambdaClassFin f n x.val` and
`lambdaClassFin f n y.val` are not disjoint. -/
theorem orbitHead_eq_iff_not_disjoint {f : ℕ+ → ℕ+} (hf : StrictMono f) {n : ℕ}
    {x y : IccOne n} :
    orbitHead f x.val = orbitHead f y.val ↔
      ¬ Disjoint (lambdaClassFin f n x.val) (lambdaClassFin f n y.val) := by
  rw [Set.not_disjoint_iff]
  constructor
  · intro hhead
    rcases mem_lambdaClassInf_iff.mp (mem_lambdaClassInf_orbitHead f x.val) with ⟨i, hi⟩
    rcases mem_lambdaClassInf_iff.mp (mem_lambdaClassInf_orbitHead f y.val) with ⟨j, hj⟩
    rw [← hhead] at hj
    rcases le_total i j with hij | hji
    · refine ⟨y, mem_lambdaClassFin_iff.mpr ⟨j - i, ?_⟩, self_mem_lambdaClassFin f y⟩
      calc
        y.val = f^[j] (orbitHead f x.val) := hj
        _ = f^[j - i + i] (orbitHead f x.val) := by rw [Nat.sub_add_cancel hij]
        _ = f^[j - i] (f^[i] (orbitHead f x.val)) := Function.iterate_add_apply f (j - i) i _
        _ = f^[j - i] x.val := by rw [← hi]
    · refine ⟨x, self_mem_lambdaClassFin f x, mem_lambdaClassFin_iff.mpr ⟨i - j, ?_⟩⟩
      calc
        x.val = f^[i] (orbitHead f x.val) := hi
        _ = f^[i - j + j] (orbitHead f x.val) := by rw [Nat.sub_add_cancel hji]
        _ = f^[i - j] (f^[j] (orbitHead f x.val)) := Function.iterate_add_apply f (i - j) j _
        _ = f^[i - j] y.val := by rw [← hj]
  · rintro ⟨z, hz1, hz2⟩
    rcases mem_lambdaClassFin_iff.mp hz1 with ⟨i, hi⟩
    rcases mem_lambdaClassFin_iff.mp hz2 with ⟨j, hj⟩
    have hzx : orbitHead f z.val = orbitHead f x.val := by rw [hi, orbitHead_iterate hf]
    have hzy : orbitHead f z.val = orbitHead f y.val := by rw [hj, orbitHead_iterate hf]
    exact hzx.symm.trans hzy

/-- Decidable finset of orbit-head elements inside `IccOne n`: elements `y ∈ [n]` with no strictly
smaller preimage under `f`. -/
noncomputable def orbitHeadsFinset (f : ℕ+ → ℕ+) (n : ℕ) : Finset (IccOne n) := by
  classical
  exact Finset.univ.filter (fun y : IccOne n ↦ ∀ z : IccOne n, z.val < y.val → f z.val ≠ y.val)

/-- Maximum number of colors usable on `[n]` without a rainbow solution of `y = f(x)` (when `f` is
strictly increasing): the number of distinct orbit-head representatives in `[n]`. -/
noncomputable def maxColorCount (f : ℕ+ → ℕ+) (n : ℕ) : ℕ :=
  (orbitHeadsFinset f n).card

/-- Definitional unfolding of `maxColorCount`. -/
theorem maxColorCount_def (f : ℕ+ → ℕ+) (n : ℕ) :
    maxColorCount f n = (orbitHeadsFinset f n).card := by rfl

/-- Characterization of membership in `orbitHeadsFinset`. -/
theorem mem_orbitHeadsFinset_iff {f : ℕ+ → ℕ+} (hf : StrictMono f) {n : ℕ} {y : IccOne n} :
    y ∈ orbitHeadsFinset f n ↔ orbitHead f y.val = y.val := by
  classical
  simp only [orbitHeadsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [orbitHead_eq_self_iff hf]
  constructor
  · intro h z hzy
    have hz_le : (z : ℕ) ≤ n := le_trans (le_of_lt ((PNat.coe_lt_coe z y.val).mpr hzy)) y.le
    exact h ⟨z, hz_le⟩ hzy
  · intro h z hzy
    exact h z.val hzy

/-- Characterization of non-membership in `orbitHeadsFinset`:
`y ∉ orbitHeadsFinset f n` iff `∃ z : IccOne n, z.val < y.val ∧ f z.val = y.val`. -/
theorem not_mem_orbitHeadsFinset_iff {f : ℕ+ → ℕ+} {n : ℕ} {y : IccOne n} :
    y ∉ orbitHeadsFinset f n ↔ ∃ z : IccOne n, z.val < y.val ∧ f z.val = y.val := by
  classical
  simp [orbitHeadsFinset]

/-- `maxColorCount f n ≤ n` for every `f` and `n`. -/
theorem maxColorCount_le (f : ℕ+ → ℕ+) (n : ℕ) : maxColorCount f n ≤ n := by
  classical
  rw [maxColorCount_def]
  have hle := Finset.card_le_univ (orbitHeadsFinset f n)
  simpa [card_iccOne] using hle

/-- If `n ≥ 1`, then `1 ≤ maxColorCount f n` (`1` is always an orbit head). -/
theorem one_le_maxColorCount (f : ℕ+ → ℕ+) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ maxColorCount f n := by
  classical
  rw [maxColorCount_def]
  refine Finset.card_pos.mpr ⟨⟨1, hn⟩, ?_⟩
  simp only [orbitHeadsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  intro z hz
  have hz_lt : (z.val : ℕ) < 1 := (PNat.coe_lt_coe z.val 1).mpr hz
  have hz_pos := z.val.pos
  omega

/-- For `x : IccOne n`, the element `orbitHead f x.val` lies in `[n]` and belongs to
`orbitHeadsFinset f n` when `f` is strictly increasing. -/
theorem orbitHead_mem_orbitHeadsFinset {f : ℕ+ → ℕ+} (hf : StrictMono f) {n : ℕ}
    (x : IccOne n) :
    (⟨orbitHead f x.val, le_trans ((PNat.coe_le_coe _ _).mpr (orbitHead_le f x.val)) x.le⟩ :
        IccOne n) ∈ orbitHeadsFinset f n := by
  rw [mem_orbitHeadsFinset_iff hf]
  exact orbitHead_idem hf x.val

private noncomputable def orbitHeadsEquiv (f : ℕ+ → ℕ+) (n : ℕ) :
    orbitHeadsFinset f n ≃ Fin (maxColorCount f n) := by
  rw [maxColorCount_def]
  exact Fintype.equivFinOfCardEq (Fintype.card_coe (orbitHeadsFinset f n))

/-- The canonical extremal coloring mapping each `x ∈ IccOne n`
to the color index of its orbit head `orbitHead f x.val` in `Fin (maxColorCount f n)`. -/
noncomputable def maxColoring (f : ℕ+ → ℕ+) (n : ℕ) : IccOne n → Fin (maxColorCount f n) := by
  classical
  exact fun x ↦
    if hx : ∃ h : (orbitHead f x.val : ℕ) ≤ n,
        (⟨orbitHead f x.val, h⟩ : IccOne n) ∈ orbitHeadsFinset f n then
      orbitHeadsEquiv f n ⟨⟨orbitHead f x.val, hx.1⟩, hx.2⟩
    else
      ⟨0, Nat.zero_lt_of_ne_zero fun hzero ↦ by
        have h1 : 1 ≤ maxColorCount f n := one_le_maxColorCount f (le_trans x.val.pos x.le)
        omega⟩

private lemma maxColoring_apply {f : ℕ+ → ℕ+} (hf : StrictMono f) {n : ℕ} (x : IccOne n) :
    maxColoring f n x =
      orbitHeadsEquiv f n
        ⟨⟨orbitHead f x.val, le_trans ((PNat.coe_le_coe _ _).mpr (orbitHead_le f x.val)) x.le⟩,
          orbitHead_mem_orbitHeadsFinset hf x⟩ := by
  classical
  have hx : ∃ h : (orbitHead f x.val : ℕ) ≤ n,
      (⟨orbitHead f x.val, h⟩ : IccOne n) ∈ orbitHeadsFinset f n :=
    ⟨le_trans ((PNat.coe_le_coe _ _).mpr (orbitHead_le f x.val)) x.le,
      orbitHead_mem_orbitHeadsFinset hf x⟩
  dsimp only [maxColoring]
  simp only [hx, ↓reduceDIte]

/-- Two elements have the same color under `maxColoring` iff they share the same `orbitHead`. -/
theorem maxColoring_eq_iff {f : ℕ+ → ℕ+} (hf : StrictMono f) {n : ℕ} {x y : IccOne n} :
    maxColoring f n x = maxColoring f n y ↔ orbitHead f x.val = orbitHead f y.val := by
  rw [maxColoring_apply hf x, maxColoring_apply hf y, Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    exact congrArg (fun z ↦ z.1.val) h
  · intro h
    ext1
    exact IccOne.ext h

/-- `maxColoring f n` is surjective onto `Fin (maxColorCount f n)` when `f` is strictly
increasing. -/
theorem maxColoring_surjective {f : ℕ+ → ℕ+} (hf : StrictMono f) (n : ℕ) :
    Function.Surjective (maxColoring f n) := by
  intro c
  obtain ⟨⟨y, hy⟩, hcy⟩ := (orbitHeadsEquiv f n).surjective c
  refine ⟨y, ?_⟩
  rw [maxColoring_apply hf y]
  have hy_eq : orbitHead f y.val = y.val := (mem_orbitHeadsFinset_iff hf).mp hy
  have hsub :
      (⟨⟨orbitHead f y.val, le_trans ((PNat.coe_le_coe _ _).mpr (orbitHead_le f y.val)) y.le⟩,
        orbitHead_mem_orbitHeadsFinset hf y⟩ : orbitHeadsFinset f n) = ⟨y, hy⟩ := by
    ext1
    exact IccOne.ext hy_eq
  rw [hsub, hcy]

/-- `maxColoring f n` satisfies `IsMaxColorStructure`. -/
theorem maxColoring_isMaxColorStructure {f : ℕ+ → ℕ+} (hf : StrictMono f) (n : ℕ) :
    IsMaxColorStructure f n (maxColoring f n) := by
  rw [isMaxColorStructure_iff]
  refine ⟨fun ℓ ↦ isMonoLambdaClass_iff.mpr fun y z hy hz ↦ ?_, fun ℓ₁ ℓ₂ hdisj hcol ↦ ?_⟩
  · rw [mem_lambdaClassFin_iff] at hy hz
    rcases hy with ⟨i, hi⟩
    rcases hz with ⟨j, hj⟩
    rw [maxColoring_eq_iff hf, hi, hj, orbitHead_iterate hf, orbitHead_iterate hf]
  · rw [maxColoring_eq_iff hf, orbitHead_eq_iff_not_disjoint hf] at hcol
    exact hcol hdisj

/-- `maxColoring f n` contains no rainbow solution of `y = f(x)`. -/
theorem maxColoring_no_rainbowSol {f : ℕ+ → ℕ+} (hf : StrictMono f) (n : ℕ) :
    ¬ HasRainbowSol n (binFunEq f) (maxColoring f n) := by
  rw [hasRainbowSol_binFunEq_iff]
  push Not
  intro x y hxy
  rw [maxColoring_eq_iff hf, hxy, orbitHead_apply hf]

/-- Optimality of `maxColoring`: any exact `k`-coloring of `[n]`
avoiding rainbow solutions of `y = f(x)` (`f` strictly increasing) satisfies
`k ≤ maxColorCount f n`. -/
theorem card_le_maxColorCount_of_no_rainbowSol {f : ℕ+ → ℕ+} (hf : StrictMono f)
    {n k : ℕ} {χ : IccOne n → Fin k}
    (hχ : Function.Surjective χ) (hno : ¬ HasRainbowSol n (binFunEq f) χ) :
    k ≤ maxColorCount f n := by
  classical
  have hmono := (no_rainbowSol_binFunEq_iff_lambdaClassFin hf n χ).mp hno
  let mapHead : orbitHeadsFinset f n → Fin k := fun ⟨y, _⟩ ↦ χ y
  have hsurj_head : Function.Surjective mapHead := by
    intro c
    obtain ⟨x, rfl⟩ := hχ c
    let hx_head : IccOne n :=
      ⟨orbitHead f x.val, le_trans ((PNat.coe_le_coe _ _).mpr (orbitHead_le f x.val)) x.le⟩
    refine ⟨⟨hx_head, orbitHead_mem_orbitHeadsFinset hf x⟩, ?_⟩
    dsimp only [mapHead]
    have hx_mem : x ∈ lambdaClassFin f n hx_head.val :=
      mem_lambdaClassFin_iff.mpr (mem_lambdaClassInf_iff.mp (mem_lambdaClassInf_orbitHead f x.val))
    exact (isMonoLambdaClass_iff.mp (hmono hx_head))
      hx_head x (self_mem_lambdaClassFin f hx_head) hx_mem
  have hle := Fintype.card_le_of_surjective mapHead hsurj_head
  simpa [maxColorCount, Fintype.card_coe] using hle

/-- Explicit count of `maxColorCount (linearBinFun a b) n` when `(a, b) ≠ (1, 0)` (i.e.
`2 ≤ (a : ℕ) + b`): `maxColorCount (linearBinFun a b) n = n - (n - b) / a`. -/
theorem maxColorCount_linearBinFun {a : ℕ+} {b n : ℕ} (hab : 2 ≤ (a : ℕ) + b) :
    maxColorCount (linearBinFun a b) n = n - (n - b) / (a : ℕ) := by
  classical
  have hf : StrictMono (linearBinFun a b) := strictMono_linearBinFun a b
  have hgt : ∀ z : ℕ+, z < linearBinFun a b z := fun z ↦ by
    rw [← PNat.coe_lt_coe, coe_linearBinFun]
    have ha : 1 ≤ (a : ℕ) := a.pos
    have hz : 1 ≤ (z : ℕ) := z.pos
    nlinarith
  let nonHeads : Finset (IccOne n) :=
    Finset.univ.filter
      (fun y : IccOne n ↦ ∃ z : IccOne n, z.val < y.val ∧ linearBinFun a b z.val = y.val)
  have hcompl : orbitHeadsFinset (linearBinFun a b) n = Finset.univ \ nonHeads := by
    ext y
    simp [orbitHeadsFinset, nonHeads]
  have hcard_sum :
      (orbitHeadsFinset (linearBinFun a b) n).card + nonHeads.card = n := by
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ nonHeads)]
    have hle : nonHeads.card ≤ (Finset.univ : Finset (IccOne n)).card :=
      Finset.card_le_univ nonHeads
    simp only [Finset.card_univ, card_iccOne] at hle ⊢
    omega
  have hnonHeads_eq : nonHeads.card = (n - b) / (a : ℕ) := by
    let g : IccOne ((n - b) / (a : ℕ)) → IccOne n := fun i ↦
      ⟨linearBinFun a b i.val, by
        have hi : (i.val : ℕ) ≤ (n - b) / (a : ℕ) := i.le
        have hmul : (a : ℕ) * (i.val : ℕ) ≤ (a : ℕ) * ((n - b) / (a : ℕ)) :=
          Nat.mul_le_mul_left (a : ℕ) hi
        have hdiv : (a : ℕ) * ((n - b) / (a : ℕ)) ≤ n - b := Nat.mul_div_le (n - b) (a : ℕ)
        have hnb : b ≤ n := by
          by_contra hlt
          have hzero : (n - b) / (a : ℕ) = 0 := by
            rw [Nat.sub_eq_zero_of_le (le_of_not_ge hlt), Nat.zero_div]
          have := i.val.pos
          omega
        rw [coe_linearBinFun]
        omega⟩
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      have hval : linearBinFun a b i.val = linearBinFun a b j.val := congrArg IccOne.val hij
      exact IccOne.ext (hf.injective hval)
    have himg : Finset.univ.image g = nonHeads := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, nonHeads, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        have hlt : i.val < linearBinFun a b i.val := hgt i.val
        have hi_le : (i.val : ℕ) ≤ n := by
          have hlt' : (i.val : ℕ) < (linearBinFun a b i.val : ℕ) :=
            (PNat.coe_lt_coe i.val (linearBinFun a b i.val)).mpr hlt
          have hle_n : (a : ℕ) * (i.val : ℕ) + b ≤ n := by
            have hi2 := i.le
            have hdiv := Nat.mul_div_le (n - b) (a : ℕ)
            have hmul := Nat.mul_le_mul_left (a : ℕ) hi2
            have hnb : b ≤ n := by
              by_contra hltb
              have hzero : (n - b) / (a : ℕ) = 0 := by
                rw [Nat.sub_eq_zero_of_le (le_of_not_ge hltb), Nat.zero_div]
              have := i.val.pos
              omega
            omega
          rw [coe_linearBinFun] at hlt'
          omega
        exact ⟨⟨i.val, hi_le⟩, hlt, rfl⟩
      · rintro ⟨z, _, hfz⟩
        have hy_val : (y.val : ℕ) = (a : ℕ) * (z.val : ℕ) + b := by
          simpa using congrArg PNat.val hfz.symm
        have hz_le : (z.val : ℕ) ≤ (n - b) / (a : ℕ) := by
          rw [Nat.le_div_iff_mul_le a.pos]
          have hy_le := y.le
          rw [mul_comm]
          omega
        refine ⟨⟨z.val, hz_le⟩, IccOne.ext hfz⟩
    rw [← himg, Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, card_iccOne]
  rw [maxColorCount_def]
  omega

end MaximalColoring

/-! ### 2. Shift Specialization `y = x + b` -/

section ShiftStructure

/-- Characterization of `lambdaClassInf (shiftFun b) ℓ`:
`y ∈ lambdaClassInf (shiftFun b) ℓ ↔ ∃ i : ℕ, (y : ℕ) = (ℓ : ℕ) + i * b`. -/
theorem mem_lambdaClassInf_shift_iff {b : ℕ} {ℓ y : ℕ+} :
    y ∈ lambdaClassInf (shiftFun b) ℓ ↔ ∃ i : ℕ, (y : ℕ) = (ℓ : ℕ) + i * b := by
  have hiter : ∀ i : ℕ, (((shiftFun b)^[i] ℓ : ℕ+) : ℕ) = (ℓ : ℕ) + i * b := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', coe_shiftFun, ih]
      ring
  rw [mem_lambdaClassInf_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, hiter i⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, PNat.eq (hi.trans (hiter i).symm)⟩

/-- Characterization of `lambdaClassFin (shiftFun b) n ℓ`. -/
theorem mem_lambdaClassFin_shift_iff {b n : ℕ} {ℓ : ℕ+} {y : IccOne n} :
    y ∈ lambdaClassFin (shiftFun b) n ℓ ↔ ∃ i : ℕ, (y.val : ℕ) = (ℓ : ℕ) + i * b := by
  rw [mem_lambdaClassFin_iff, ← mem_lambdaClassInf_iff, mem_lambdaClassInf_shift_iff]

/-- Every `x : ℕ+` belongs to `lambdaClassInf (shiftFun b) ℓ.val` for a unique `ℓ : IccOne b`
whenever `1 ≤ b`. -/
theorem exists_mem_lambdaClassInf_shift {b : ℕ} (hb : 1 ≤ b) (x : ℕ+) :
    ∃ ℓ : IccOne b, x ∈ lambdaClassInf (shiftFun b) ℓ.val := by
  let r : ℕ := ((x : ℕ) - 1) % b
  let q : ℕ := ((x : ℕ) - 1) / b
  have hr_lt : r < b := Nat.mod_lt _ hb
  let ℓ : IccOne b := ⟨⟨r + 1, Nat.succ_pos r⟩, by change r + 1 ≤ b; omega⟩
  refine ⟨ℓ, mem_lambdaClassInf_shift_iff.mpr ⟨q, ?_⟩⟩
  have hdiv : q * b + r = (x : ℕ) - 1 := by
    simpa [q, r, mul_comm] using Nat.div_add_mod ((x : ℕ) - 1) b
  have hxpos := x.pos
  change (x : ℕ) = r + 1 + q * b
  omega

/-- Distinct `ℓ₁ ≠ ℓ₂` in `IccOne b` have disjoint `lambdaClassInf (shiftFun b)` classes. -/
theorem disjoint_lambdaClassInf_shift {b : ℕ} {ℓ₁ ℓ₂ : IccOne b} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (lambdaClassInf (shiftFun b) ℓ₁.val) (lambdaClassInf (shiftFun b) ℓ₂.val) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_lambdaClassInf_shift_iff] at hy₁ hy₂
  rcases hy₁ with ⟨i₁, h₁⟩
  rcases hy₂ with ⟨i₂, h₂⟩
  have hmod1 : (y : ℕ) % b = (ℓ₁.val : ℕ) % b := by
    rw [h₁, Nat.add_mul_mod_self_right]
  have hmod2 : (y : ℕ) % b = (ℓ₂.val : ℕ) % b := by
    rw [h₂, Nat.add_mul_mod_self_right]
  have hmod : (ℓ₁.val : ℕ) % b = (ℓ₂.val : ℕ) % b := hmod1.symm.trans hmod2
  have hb_pos : 0 < b := lt_of_lt_of_le ℓ₁.val.pos ℓ₁.le
  rcases lt_or_eq_of_le ℓ₁.le with h1lt | h1eq <;> rcases lt_or_eq_of_le ℓ₂.le with h2lt | h2eq
  · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
    exact hne (IccOne.ext (PNat.eq hmod))
  · rw [Nat.mod_eq_of_lt h1lt, h2eq, Nat.mod_self] at hmod
    have := ℓ₁.val.pos
    omega
  · rw [Nat.mod_eq_of_lt h2lt, h1eq, Nat.mod_self] at hmod
    have := ℓ₂.val.pos
    omega
  · exact hne (IccOne.ext (PNat.eq (h1eq.trans h2eq.symm)))

/-- **Corollary `\label{Cor-Colored structure}` on `[n]`** (part 1):
for integers `b ≥ 1` (in particular `b ≥ 2`) and `n ≥ b` (in particular `n ≥ b + 1`), a
colored `[n]` contains no rainbow solution of `y = x + b` iff for each `ℓ ∈ [b]`,
`lambdaClassFin (shiftFun b) n ℓ` is monochromatic. -/
theorem no_rainbowSol_shiftEq_b_colors_iff {κ : Type*} {b n : ℕ} (hb : 1 ≤ b)
    (hbn : b ≤ n) (χ : IccOne n → κ) :
    ¬ HasRainbowSol n (shiftEq b) χ ↔
      ∀ ℓ : IccOne b, IsMonoLambdaClass (shiftFun b) n ℓ.val χ := by
  have heq : shiftEq b = binFunEq (shiftFun b) :=
    funext fun x ↦ propext (shiftEq_iff.trans binFunEq_iff.symm)
  rw [heq, no_rainbowSol_binFunEq_iff_lambdaClassFin (strictMono_shiftFun b) n χ]
  constructor
  · intro h ℓ
    simpa [val_iccOneCastLE] using h (iccOneCastLE hbn ℓ)
  · intro h x
    refine isMonoLambdaClass_iff.mpr fun y z hy hz ↦ ?_
    obtain ⟨ℓ, hxℓ⟩ := exists_mem_lambdaClassInf_shift hb x.val
    have hy' : y.val ∈ lambdaClassInf (shiftFun b) x.val :=
      mem_lambdaClassInf_iff.mpr (mem_lambdaClassFin_iff.mp hy)
    have hz' : z.val ∈ lambdaClassInf (shiftFun b) x.val :=
      mem_lambdaClassInf_iff.mpr (mem_lambdaClassFin_iff.mp hz)
    have hyℓ : y ∈ lambdaClassFin (shiftFun b) n ℓ.val :=
      mem_lambdaClassFin_iff.mpr (mem_lambdaClassInf_iff.mp (lambdaClassInf_subset_of_mem hxℓ hy'))
    have hzℓ : z ∈ lambdaClassFin (shiftFun b) n ℓ.val :=
      mem_lambdaClassFin_iff.mpr (mem_lambdaClassInf_iff.mp (lambdaClassInf_subset_of_mem hxℓ hz'))
    exact (isMonoLambdaClass_iff.mp (h ℓ)) y z hyℓ hzℓ

/-- **Corollary `\label{Cor-Colored structure}` on `[n]`** (part 2):
for `b ≥ 1`, `n ≥ b`, and an exact `b`-coloring `χ : IccOne n → Fin b` with no rainbow solution
of `y = x + b`, distinct `ℓ₁ ≠ ℓ₂` in `[b]` receive distinct colors. -/
theorem injective_of_no_rainbowSol_shiftEq {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {χ : IccOne n → Fin b} (hχ : Function.Surjective χ)
    (hno : ¬ HasRainbowSol n (shiftEq b) χ) :
    Function.Injective (fun ℓ : IccOne b ↦ χ (iccOneCastLE hbn ℓ)) := by
  have hmono := (no_rainbowSol_shiftEq_b_colors_iff hb hbn χ).mp hno
  let g : IccOne b → Fin b := fun ℓ ↦ χ (iccOneCastLE hbn ℓ)
  have hsurj : Function.Surjective g := by
    intro c
    obtain ⟨x, rfl⟩ := hχ c
    obtain ⟨ℓ, hxℓ⟩ := exists_mem_lambdaClassInf_shift hb x.val
    refine ⟨ℓ, ?_⟩
    have hself : iccOneCastLE hbn ℓ ∈ lambdaClassFin (shiftFun b) n ℓ.val := by
      simpa [val_iccOneCastLE] using self_mem_lambdaClassFin (shiftFun b) (iccOneCastLE hbn ℓ)
    exact (isMonoLambdaClass_iff.mp (hmono ℓ)) (iccOneCastLE hbn ℓ) x hself
      (mem_lambdaClassFin_iff.mpr (mem_lambdaClassInf_iff.mp hxℓ))
  have hbij : Function.Bijective g := (Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨hsurj, by simp⟩
  exact hbij.injective

/-- In any exact `b`-coloring of `[n]` (`1 ≤ b ≤ n`) avoiding rainbow solutions of `y = x + b`,
two elements `x, y ∈ [n]` receive the same color iff `x ≡ y (mod b)`. -/
theorem same_color_iff_mod_eq_of_no_rainbowSol_shiftEq {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {χ : IccOne n → Fin b} (hχ : Function.Surjective χ)
    (hno : ¬ HasRainbowSol n (shiftEq b) χ) (x y : IccOne n) :
    χ x = χ y ↔ (x.val : ℕ) % b = (y.val : ℕ) % b := by
  have hmono := (no_rainbowSol_shiftEq_b_colors_iff hb hbn χ).mp hno
  have hinj := injective_of_no_rainbowSol_shiftEq hb hbn hχ hno
  obtain ⟨ℓ₁, hxℓ₁⟩ := exists_mem_lambdaClassInf_shift hb x.val
  obtain ⟨ℓ₂, hyℓ₂⟩ := exists_mem_lambdaClassInf_shift hb y.val
  have hself₁ : iccOneCastLE hbn ℓ₁ ∈ lambdaClassFin (shiftFun b) n ℓ₁.val := by
    simpa [val_iccOneCastLE] using self_mem_lambdaClassFin (shiftFun b) (iccOneCastLE hbn ℓ₁)
  have hself₂ : iccOneCastLE hbn ℓ₂ ∈ lambdaClassFin (shiftFun b) n ℓ₂.val := by
    simpa [val_iccOneCastLE] using self_mem_lambdaClassFin (shiftFun b) (iccOneCastLE hbn ℓ₂)
  have hcol₁ : χ x = χ (iccOneCastLE hbn ℓ₁) :=
    (isMonoLambdaClass_iff.mp (hmono ℓ₁)) x (iccOneCastLE hbn ℓ₁)
      (mem_lambdaClassFin_iff.mpr (mem_lambdaClassInf_iff.mp hxℓ₁)) hself₁
  have hcol₂ : χ y = χ (iccOneCastLE hbn ℓ₂) :=
    (isMonoLambdaClass_iff.mp (hmono ℓ₂)) y (iccOneCastLE hbn ℓ₂)
      (mem_lambdaClassFin_iff.mpr (mem_lambdaClassInf_iff.mp hyℓ₂)) hself₂
  obtain ⟨i₁, hi₁⟩ := mem_lambdaClassInf_shift_iff.mp hxℓ₁
  obtain ⟨i₂, hi₂⟩ := mem_lambdaClassInf_shift_iff.mp hyℓ₂
  have hmod₁ : (x.val : ℕ) % b = (ℓ₁.val : ℕ) % b := by rw [hi₁, Nat.add_mul_mod_self_right]
  have hmod₂ : (y.val : ℕ) % b = (ℓ₂.val : ℕ) % b := by rw [hi₂, Nat.add_mul_mod_self_right]
  rw [hcol₁, hcol₂, hinj.eq_iff, hmod₁, hmod₂]
  constructor
  · rintro rfl; rfl
  · intro hmod
    have hdisj : ¬ Disjoint (lambdaClassInf (shiftFun b) ℓ₁.val)
        (lambdaClassInf (shiftFun b) ℓ₂.val) := by
      rw [Set.not_disjoint_iff]
      rcases lt_or_eq_of_le ℓ₁.le with h1lt | h1eq <;> rcases lt_or_eq_of_le ℓ₂.le with h2lt | h2eq
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
        have heq : ℓ₁ = ℓ₂ := IccOne.ext (PNat.eq hmod)
        exact ⟨ℓ₁.val, self_mem_lambdaClassInf _ _, heq ▸ self_mem_lambdaClassInf _ _⟩
      · rw [Nat.mod_eq_of_lt h1lt, h2eq, Nat.mod_self] at hmod
        have := ℓ₁.val.pos
        omega
      · rw [Nat.mod_eq_of_lt h2lt, h1eq, Nat.mod_self] at hmod
        have := ℓ₂.val.pos
        omega
      · have heq : ℓ₁ = ℓ₂ := IccOne.ext (PNat.eq (h1eq.trans h2eq.symm))
        exact ⟨ℓ₁.val, self_mem_lambdaClassInf _ _, heq ▸ self_mem_lambdaClassInf _ _⟩
    by_contra hne
    exact hdisj (disjoint_lambdaClassInf_shift hne)

/-- **Corollary `\label{Cor-Colored structure}` on `ℕ+`**: a coloring `χ : ℕ+ → κ` (`b ≥ 1`)
avoids rainbow solutions of `y = x + b` iff every `ℓ`-class `lambdaClassInf (shiftFun b) ℓ`
(`ℓ ∈ [b]`) is monochromatic. -/
theorem no_rainbowSolInf_shiftEq_b_colors_iff {κ : Type*} {b : ℕ} (hb : 1 ≤ b)
    (χ : ℕ+ → κ) :
    ¬ HasRainbowSolInf (shiftEq b) χ ↔
      ∀ ℓ : IccOne b, IsMonoLambdaClassInf (shiftFun b) ℓ.val χ := by
  have heq : shiftEq b = binFunEq (shiftFun b) :=
    funext fun x ↦ propext (shiftEq_iff.trans binFunEq_iff.symm)
  rw [heq, no_rainbowSolInf_binFunEq_iff_lambdaClassInf (shiftFun b)]
  constructor
  · intro h ℓ
    exact h ℓ.val
  · intro h x
    obtain ⟨ℓ, hxℓ⟩ := exists_mem_lambdaClassInf_shift hb x
    obtain ⟨c, hc⟩ := isMonoLambdaClassInf_iff.mp (h ℓ)
    exact isMonoLambdaClassInf_iff.mpr ⟨c, fun y hy ↦ hc y (lambdaClassInf_subset_of_mem hxℓ hy)⟩

/-- Exact `b`-coloring uniqueness on `ℕ+`: if `b ≥ 1` and an
exact `b`-coloring `χ : ℕ+ → Fin b` has no rainbow solution of `y = x + b`, then `ℓ ↦ χ ℓ.val`
is injective on `IccOne b`. -/
theorem injective_of_no_rainbowSolInf_shiftEq {b : ℕ} (hb : 1 ≤ b) {χ : ℕ+ → Fin b}
    (hχ : Function.Surjective χ) (hno : ¬ HasRainbowSolInf (shiftEq b) χ) :
    Function.Injective (fun ℓ : IccOne b ↦ χ ℓ.val) := by
  have hmono := (no_rainbowSolInf_shiftEq_b_colors_iff hb χ).mp hno
  let g : IccOne b → Fin b := fun ℓ ↦ χ ℓ.val
  have hsurj : Function.Surjective g := by
    intro c
    obtain ⟨x, rfl⟩ := hχ c
    obtain ⟨ℓ, hxℓ⟩ := exists_mem_lambdaClassInf_shift hb x
    obtain ⟨d, hd⟩ := isMonoLambdaClassInf_iff.mp (hmono ℓ)
    refine ⟨ℓ, ?_⟩
    exact (hd ℓ.val (self_mem_lambdaClassInf (shiftFun b) ℓ.val)).trans (hd x hxℓ).symm
  have hbij : Function.Bijective g := (Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨hsurj, by simp⟩
  exact hbij.injective

end ShiftStructure

end Papers.arxiv_2311_11005
