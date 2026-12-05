module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Simplex Embeddings, Relaxed Radii, and Weighted Average Radii

This module formalizes the simplex embeddings `φ` and `φ_ℓ`, half-`ℓ₁` simplex distances,
relaxed Chebyshev radii `radRelaxed` and `radLRRelaxed`, weighted average radii `avgRad` and
`avgRadLR`, combinatorial average radius `avgOut`, and minimum tuple radii `rhoLD` and `rhoLR`
for `arXiv:2309.01800v1`.

## Main declarations

- `phi`, `phiVec`, `dSimplex`, `dSimplexVec`, `simplexBlockSet`, `radRelaxed`, `avgRad`, `rhoLD`.
- `phiLR`, `phiLRVec`, `dLRSimplex`, `dLRSimplexVec`, `radLRRelaxed`, `avgRadLR`, `avgOut`, `rhoLR`.
- `radRelaxed_le_radH`, `radLRRelaxed_le_radLR`, `avgRad_le_radRelaxed`,
  `avgRadLR_le_radLRRelaxed`, `avgOut_le_radLR`, `avgOut_eq_sum_sub_plurL`.

## Source correspondence

- `prelims.tex`: `\label{eqn:ell1_dist}`,
  `\label{eqn:ell2_dist}`.
- `list-dec-radius.tex`, `list-rec-radius.tex`,
  `list-dec-end.tex`, `list-rec-end.tex`.
- `list-dec-constr.tex`: `\label{eqn:def-avgrad-plur}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

section SimplexEmbeddings

/-- Vertex embedding `φ : [q] → Δ([q])` mapping `x` to the standard basis vector `e_x`. -/
noncomputable def phi {q : ℕ} (x : Fin q) : Fin q → ℝ :=
  fun k ↦ if k = x then 1 else 0

theorem phi_def {q : ℕ} (x : Fin q) : phi x = fun k ↦ if k = x then 1 else 0 := rfl

@[simp, grind =]
theorem phi_apply {q : ℕ} (x k : Fin q) : phi x k = if k = x then 1 else 0 := rfl

theorem phi_mem_stdSimplex {q : ℕ} (x : Fin q) : phi x ∈ Optimization.piStdSimplex (Fin q) := by
  classical
  simpa [phi_def] using ProbabilityTheory.isProbDist_ite_eq x

/-- Coordinatewise vertex embedding `φ : [q]^n → Δ([q])^n`. -/
noncomputable def phiVec {q n : ℕ} (c : Fin n → Fin q) : Fin n → Fin q → ℝ :=
  fun j ↦ phi (c j)

theorem phiVec_def {q n : ℕ} (c : Fin n → Fin q) : phiVec c = fun j ↦ phi (c j) := rfl

@[simp, grind =]
theorem phiVec_apply {q n : ℕ} (c : Fin n → Fin q) (j : Fin n) : phiVec c j = phi (c j) := rfl

/-- Half-`ℓ₁` simplex distance `d(u, v) = (1/2) ∑_k |u k - v k|`. -/
noncomputable def dSimplex {q : ℕ} (u v : Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin q, |u k - v k|

theorem dSimplex_def {q : ℕ} (u v : Fin q → ℝ) :
    dSimplex u v = (1 / 2 : ℝ) * ∑ k : Fin q, |u k - v k| := rfl

/-- Vector sum `d(x, y) = ∑_{j} d(x j, y j)`. -/
noncomputable def dSimplexVec {q n : ℕ} (x y : Fin n → Fin q → ℝ) : ℝ :=
  ∑ j : Fin n, dSimplex (x j) (y j)

theorem dSimplexVec_def {q n : ℕ} (x y : Fin n → Fin q → ℝ) :
    dSimplexVec x y = ∑ j : Fin n, dSimplex (x j) (y j) := rfl

/-- Product of `n` simplices `Δ(ι)^n` in `Fin n → ι → ℝ`. -/
def simplexBlockSet (n : ℕ) (ι : Type*) [Fintype ι] : Set (Fin n → ι → ℝ) :=
  Set.univ.pi fun _ ↦ Optimization.piStdSimplex ι

theorem simplexBlockSet_def (n : ℕ) (ι : Type*) [Fintype ι] :
    simplexBlockSet n ι = Set.univ.pi fun _ ↦ Optimization.piStdSimplex ι := rfl

@[simp, grind =]
theorem mem_simplexBlockSet_iff {n : ℕ} {ι : Type*} [Fintype ι] {y : Fin n → ι → ℝ} :
    y ∈ simplexBlockSet n ι ↔ ∀ j : Fin n, y j ∈ Optimization.piStdSimplex ι := by
  simp [simplexBlockSet]

theorem convex_simplexBlockSet {n : ℕ} {ι : Type*} [Fintype ι] :
    Convex ℝ (simplexBlockSet n ι) :=
  convex_pi fun _ _ ↦ Optimization.convex_piStdSimplex

theorem isCompact_simplexBlockSet {n : ℕ} {ι : Type*} [Fintype ι] :
    IsCompact (simplexBlockSet n ι) :=
  isCompact_univ_pi fun _ ↦ Optimization.isCompact_piStdSimplex

theorem nonempty_simplexBlockSet {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] :
    (simplexBlockSet n ι).Nonempty := by
  obtain ⟨v, hv⟩ := Optimization.nonempty_piStdSimplex (ι := ι)
  exact ⟨fun _ ↦ v, mem_simplexBlockSet_iff.mpr fun _ ↦ hv⟩

theorem dSimplex_phi_eq {q : ℕ} (x : Fin q) {y : Fin q → ℝ}
    (hy : y ∈ Optimization.piStdSimplex (Fin q)) :
    dSimplex (phi x) y = 1 - y x := by
  have hy_nn : ∀ k, 0 ≤ y k := hy.nonneg
  have hy_le : y x ≤ 1 := hy.le_one x
  have hsum := hy.sum_eq_one
  rw [dSimplex, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hx : |phi x x - y x| = 1 - y x := by
    simp [phi, abs_of_nonneg (sub_nonneg.mpr hy_le)]
  have hrest : ∑ k ∈ Finset.univ.erase x, |phi x k - y k| = 1 - y x := by
    have hterm : ∑ k ∈ Finset.univ.erase x, |phi x k - y k| =
        ∑ k ∈ Finset.univ.erase x, y k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkx : k ≠ x := (Finset.mem_erase.mp hk).1
      simp [phi, hkx, abs_neg, abs_of_nonneg (hy_nn k)]
    rw [hterm]
    have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ x)
    linarith
  rw [hx, hrest]
  ring

theorem dSimplex_phi_phi {q : ℕ} (x z : Fin q) :
    dSimplex (phi x) (phi z) = if x = z then 0 else 1 := by
  rw [dSimplex_phi_eq x (phi_mem_stdSimplex z)]
  by_cases hxz : x = z <;> simp [phi, hxz]

theorem dSimplexVec_phiVec_phiVec {q n : ℕ} (c r : Fin n → Fin q) :
    dSimplexVec (phiVec c) (phiVec r) = (hammingDist c r : ℝ) := by
  rw [dSimplexVec, hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [phiVec]
  rw [dSimplex_phi_phi]
  by_cases h : c j = r j <;> simp [h]

theorem dSimplex_phi_nonneg {q : ℕ} (x : Fin q) {y : Fin q → ℝ}
    (hy : y ∈ Optimization.piStdSimplex (Fin q)) : 0 ≤ dSimplex (phi x) y := by
  rw [dSimplex_phi_eq x hy]; linarith [hy.le_one x]

theorem dSimplex_phi_le_one {q : ℕ} (x : Fin q) {y : Fin q → ℝ}
    (hy : y ∈ Optimization.piStdSimplex (Fin q)) : dSimplex (phi x) y ≤ 1 := by
  rw [dSimplex_phi_eq x hy]; linarith [hy.nonneg x]

/-- Relaxed Chebyshev radius `rad(x_1, ..., x_L)`. -/
noncomputable def radRelaxed {q n L : ℕ} (x : Fin L → Fin n → Fin q → ℝ) : ℝ :=
  if hL : 0 < L then
    (n : ℝ)⁻¹ * sInf ((fun y : Fin n → Fin q → ℝ ↦
      Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun i : Fin L ↦ dSimplexVec (x i) y) ''
        simplexBlockSet n (Fin q))
  else 0

theorem radRelaxed_def {q n L : ℕ} (x : Fin L → Fin n → Fin q → ℝ) :
    radRelaxed x =
      if hL : 0 < L then
        (n : ℝ)⁻¹ * sInf ((fun y : Fin n → Fin q → ℝ ↦
          Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun i : Fin L ↦ dSimplexVec (x i) y) ''
            simplexBlockSet n (Fin q))
      else 0 := rfl

/-- Weighted average radius `ol_rad_ω(x_1, ..., x_L)` (`list-dec-radius.tex`). -/
noncomputable def avgRad {q n L : ℕ} (ω : Fin L → ℝ) (x : Fin L → Fin n → Fin q → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * sInf ((fun y : Fin n → Fin q → ℝ ↦
    ∑ i : Fin L, ω i * dSimplexVec (x i) y) '' simplexBlockSet n (Fin q))

theorem avgRad_def {q n L : ℕ} (ω : Fin L → ℝ) (x : Fin L → Fin n → Fin q → ℝ) :
    avgRad ω x =
      (n : ℝ)⁻¹ * sInf ((fun y : Fin n → Fin q → ℝ ↦
        ∑ i : Fin L, ω i * dSimplexVec (x i) y) '' simplexBlockSet n (Fin q)) := rfl

/-- Minimum relaxed radius `ρ_L(C)` over injective `L`-tuples in `C` (`list-dec-end.tex`). -/
noncomputable def rhoLD {q n : ℕ} (C : Finset (Fin n → Fin q)) (L : ℕ) : ℝ :=
  sInf ((fun c : Fin L → Fin n → Fin q ↦ radRelaxed (phiVec ∘ c)) ''
    {c : Fin L → Fin n → Fin q | Function.Injective c ∧ ∀ i, c i ∈ C})

theorem rhoLD_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (L : ℕ) :
    rhoLD C L =
      sInf ((fun c : Fin L → Fin n → Fin q ↦ radRelaxed (phiVec ∘ c)) ''
        {c : Fin L → Fin n → Fin q | Function.Injective c ∧ ∀ i, c i ∈ C}) := rfl

/-- Vertex-superposition embedding `φ_ℓ : [q] → Δ(LSet q ℓ)` (`prelims.tex`). -/
noncomputable def phiLR (q ℓ : ℕ) (x : Fin q) : LSet q ℓ → ℝ :=
  fun A ↦ if x ∈ A.1 then 1 else 0

theorem phiLR_def (q ℓ : ℕ) (x : Fin q) :
    phiLR q ℓ x = fun A ↦ if x ∈ A.1 then 1 else 0 := rfl

@[simp, grind =]
theorem phiLR_apply (q ℓ : ℕ) (x : Fin q) (A : LSet q ℓ) :
    phiLR q ℓ x A = if x ∈ A.1 then 1 else 0 := rfl

/-- Coordinatewise embedding `φ_ℓ : [q]^n → (LSet q ℓ → ℝ)^n`. -/
noncomputable def phiLRVec {q n : ℕ} (ℓ : ℕ) (c : Fin n → Fin q) : Fin n → LSet q ℓ → ℝ :=
  fun j ↦ phiLR q ℓ (c j)

theorem phiLRVec_def {q n : ℕ} (ℓ : ℕ) (c : Fin n → Fin q) :
    phiLRVec ℓ c = fun j ↦ phiLR q ℓ (c j) := rfl

@[simp, grind =]
theorem phiLRVec_apply {q n : ℕ} (ℓ : ℕ) (c : Fin n → Fin q) (j : Fin n) :
    phiLRVec ℓ c j = phiLR q ℓ (c j) := rfl

/-- Shifted half-`ℓ₁` list-recovery simplex distance (`prelims.tex`). -/
noncomputable def dLRSimplex {q ℓ : ℕ} (u v : LSet q ℓ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ A : LSet q ℓ, |u A - v A|) - (Nat.choose (q - 1) (ℓ - 1) : ℝ) + 1)

theorem dLRSimplex_def {q ℓ : ℕ} (u v : LSet q ℓ → ℝ) :
    dLRSimplex u v =
      (1 / 2 : ℝ) * ((∑ A : LSet q ℓ, |u A - v A|) - (Nat.choose (q - 1) (ℓ - 1) : ℝ) + 1) := rfl

/-- Vector sum of shifted half-`ℓ₁` list-recovery distances across coordinates `j : Fin n`. -/
noncomputable def dLRSimplexVec {q n ℓ : ℕ} (x y : Fin n → LSet q ℓ → ℝ) : ℝ :=
  ∑ j : Fin n, dLRSimplex (x j) (y j)

theorem dLRSimplexVec_def {q n ℓ : ℕ} (x y : Fin n → LSet q ℓ → ℝ) :
    dLRSimplexVec x y = ∑ j : Fin n, dLRSimplex (x j) (y j) := rfl

/-- Relaxed `ℓ`-radius `rad_ℓ(x_1, ..., x_L)` (`prelims.tex`, Section 2.2). -/
noncomputable def radLRRelaxed {q n ℓ L : ℕ} (x : Fin L → Fin n → LSet q ℓ → ℝ) : ℝ :=
  if hL : 0 < L then
    (n : ℝ)⁻¹ * sInf ((fun y : Fin n → LSet q ℓ → ℝ ↦
      Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun i : Fin L ↦ dLRSimplexVec (x i) y) ''
        simplexBlockSet n (LSet q ℓ))
  else 0

theorem radLRRelaxed_def {q n ℓ L : ℕ} (x : Fin L → Fin n → LSet q ℓ → ℝ) :
    radLRRelaxed x =
      if hL : 0 < L then
        (n : ℝ)⁻¹ * sInf ((fun y : Fin n → LSet q ℓ → ℝ ↦
          Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun i : Fin L ↦ dLRSimplexVec (x i) y) ''
            simplexBlockSet n (LSet q ℓ))
      else 0 := rfl

/-- Weighted average `ℓ`-radius `ol_rad_{ω,ℓ}(x_1, ..., x_L)` (`list-rec-radius.tex`). -/
noncomputable def avgRadLR {q n ℓ L : ℕ} (ω : Fin L → ℝ)
    (x : Fin L → Fin n → LSet q ℓ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * sInf ((fun y : Fin n → LSet q ℓ → ℝ ↦
    ∑ i : Fin L, ω i * dLRSimplexVec (x i) y) '' simplexBlockSet n (LSet q ℓ))

theorem avgRadLR_def {q n ℓ L : ℕ} (ω : Fin L → ℝ) (x : Fin L → Fin n → LSet q ℓ → ℝ) :
    avgRadLR ω x =
      (n : ℝ)⁻¹ * sInf ((fun y : Fin n → LSet q ℓ → ℝ ↦
        ∑ i : Fin L, ω i * dLRSimplexVec (x i) y) '' simplexBlockSet n (LSet q ℓ)) := rfl

/-- Combinatorial average `ℓ`-radius `ol_rad_ℓ(c_1, ..., c_L)` (`list-dec-constr.tex`). -/
noncomputable def avgOut {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q) : ℝ :=
  (L : ℝ)⁻¹ * (n : ℝ)⁻¹ * sInf ((fun Y : Fin n → LSet q ℓ ↦
    ∑ i : Fin L, (distLR (c i) Y : ℝ)) '' Set.univ)

theorem avgOut_def {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q) :
    avgOut (ℓ := ℓ) c =
      (L : ℝ)⁻¹ * (n : ℝ)⁻¹ * sInf ((fun Y : Fin n → LSet q ℓ ↦
        ∑ i : Fin L, (distLR (c i) Y : ℝ)) '' Set.univ) := rfl

/-- Minimum relaxed `ℓ`-radius `ρ_ℓ(C)` over injective `L`-tuples in `C` (`list-rec-end.tex`). -/
noncomputable def rhoLR {q n : ℕ} (C : Finset (Fin n → Fin q)) (ℓ L : ℕ) : ℝ :=
  sInf ((fun c : Fin L → Fin n → Fin q ↦ radLRRelaxed (phiLRVec ℓ ∘ c)) ''
    {c : Fin L → Fin n → Fin q | Function.Injective c ∧ ∀ i, c i ∈ C})

theorem rhoLR_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (ℓ L : ℕ) :
    rhoLR C ℓ L =
      sInf ((fun c : Fin L → Fin n → Fin q ↦ radLRRelaxed (phiLRVec ℓ ∘ c)) ''
        {c : Fin L → Fin n → Fin q | Function.Injective c ∧ ∀ i, c i ∈ C}) := rfl

private lemma card_lSet_contains {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin q) :
    (Finset.univ.filter fun A : LSet q ℓ ↦ x ∈ A.1).card = Nat.choose (q - 1) (ℓ - 1) := by
  classical
  let s₀ : Finset (Fin q) := Finset.univ.erase x
  have hs₀ : s₀.card = q - 1 := by simp [s₀]
  have heq : (Finset.univ.filter fun A : LSet q ℓ ↦ x ∈ A.1).card =
      (s₀.powersetCard (ℓ - 1)).card := by
    refine Finset.card_bij (fun A _ ↦ A.1.erase x) ?_ ?_ ?_
    · intro A hA
      have hxA : x ∈ A.1 := (Finset.mem_filter.mp hA).2
      rw [Finset.mem_powersetCard]
      exact ⟨fun y hy ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩,
        by rw [Finset.card_erase_of_mem hxA, A.2]⟩
    · intro A hA B hB hab
      have hxA : x ∈ A.1 := (Finset.mem_filter.mp hA).2
      have hxB : x ∈ B.1 := (Finset.mem_filter.mp hB).2
      apply Subtype.ext
      rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, hab]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hxB : x ∉ B := fun hx ↦ (Finset.mem_erase.mp (hB.1 hx)).1 rfl
      have hcard : (insert x B).card = ℓ := by
        rw [Finset.card_insert_of_notMem hxB, hB.2]; omega
      refine ⟨⟨insert x B, hcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x B⟩, ?_⟩
      exact Finset.erase_insert hxB
  rw [heq, Finset.card_powersetCard, hs₀]

theorem dLRSimplex_phiLR_eq {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin q)
    {y : LSet q ℓ → ℝ} (hy : y ∈ Optimization.piStdSimplex (LSet q ℓ)) :
    dLRSimplex (phiLR q ℓ x) y = 1 - ∑ A : LSet q ℓ, if x ∈ A.1 then y A else 0 := by
  have hy_nn : ∀ A, 0 ≤ y A := hy.nonneg
  have hy_le : ∀ A, y A ≤ 1 := hy.le_one
  have hsum := hy.sum_eq_one
  rw [dLRSimplex, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (LSet q ℓ))
    (fun A ↦ x ∈ A.1)]
  have hpart1 : ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∈ A.1),
      |phiLR q ℓ x A - y A| = (Nat.choose (q - 1) (ℓ - 1) : ℝ) -
        ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∈ A.1), y A := by
    have hcongr : ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∈ A.1), |phiLR q ℓ x A - y A| =
        ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∈ A.1), (1 - y A) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hxA : x ∈ A.1 := (Finset.mem_filter.mp hA).2
      simp [phiLR, hxA, abs_of_nonneg (sub_nonneg.mpr (hy_le A))]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_lSet_contains hℓ x]
  have hpart2 : ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∉ A.1),
      |phiLR q ℓ x A - y A| =
      1 - ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∈ A.1), y A := by
    have hcongr : ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∉ A.1), |phiLR q ℓ x A - y A| =
        ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∉ A.1), y A := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hxA : x ∉ A.1 := (Finset.mem_filter.mp hA).2
      simp [phiLR, hxA, abs_neg, abs_of_nonneg (hy_nn A)]
    rw [hcongr]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (LSet q ℓ))
      (fun A ↦ x ∈ A.1) (f := y)
    linarith
  have hite : (∑ A : LSet q ℓ, if x ∈ A.1 then y A else 0) =
      ∑ A ∈ Finset.univ.filter (fun A : LSet q ℓ ↦ x ∈ A.1), y A := by
    rw [← Finset.sum_filter]
  rw [hpart1, hpart2, hite]
  ring

theorem dLRSimplex_phiLR_single {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin q)
    (B : LSet q ℓ) [DecidableEq (LSet q ℓ)] :
    dLRSimplex (phiLR q ℓ x) (Pi.single B (1 : ℝ)) = if x ∈ B.1 then 0 else 1 := by
  rw [dLRSimplex_phiLR_eq hℓ x (Optimization.single_mem_piStdSimplex B)]
  rw [Finset.sum_eq_single B]
  · by_cases hxB : x ∈ B.1 <;> simp [hxB]
  · intro A _ hAB; simp [Pi.single_eq_of_ne hAB]
  · intro hmem; exact (hmem (Finset.mem_univ B)).elim

theorem dLRSimplexVec_phiLRVec_single {q n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : Fin n → Fin q) (Y : Fin n → LSet q ℓ) [DecidableEq (LSet q ℓ)] :
    dLRSimplexVec (phiLRVec ℓ c) (fun j ↦ Pi.single (Y j) (1 : ℝ)) = (distLR c Y : ℝ) := by
  rw [dLRSimplexVec, distLR, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [phiLRVec]
  rw [dLRSimplex_phiLR_single hℓ (c j) (Y j)]
  split_ifs <;> simp

theorem dLRSimplex_phiLR_nonneg {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin q)
    {y : LSet q ℓ → ℝ} (hy : y ∈ Optimization.piStdSimplex (LSet q ℓ)) :
    0 ≤ dLRSimplex (phiLR q ℓ x) y := by
  rw [dLRSimplex_phiLR_eq hℓ x hy]
  have hle : ∑ A : LSet q ℓ, (if x ∈ A.1 then y A else 0) ≤ ∑ A : LSet q ℓ, y A :=
    Finset.sum_le_sum fun A _ ↦ by split_ifs <;> [exact le_rfl; exact hy.nonneg A]
  linarith [hy.sum_eq_one]

theorem dLRSimplex_phiLR_le_one {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin q)
    {y : LSet q ℓ → ℝ} (hy : y ∈ Optimization.piStdSimplex (LSet q ℓ)) :
    dLRSimplex (phiLR q ℓ x) y ≤ 1 := by
  rw [dLRSimplex_phiLR_eq hℓ x hy]
  have hnn : 0 ≤ ∑ A : LSet q ℓ, if x ∈ A.1 then y A else 0 :=
    Finset.sum_nonneg fun A _ ↦ by split_ifs <;> [exact hy.nonneg A; exact le_rfl]
  linarith

theorem radRelaxed_le_radH {q n L : ℕ} [NeZero q] (c : Fin L → Fin n → Fin q) :
    radRelaxed (phiVec ∘ c) ≤ radH c := by
  by_cases hL : 0 < L
  · by_cases hn : n = 0
    · subst hn; simp [radRelaxed, hL, radH_def]
    · obtain ⟨r, hr⟩ := exists_natRadH_center c
      have hy_mem : phiVec r ∈ simplexBlockSet n (Fin q) :=
        mem_simplexBlockSet_iff.mpr fun j ↦ phi_mem_stdSimplex (r j)
      have hsup : Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          (fun i : Fin L ↦ dSimplexVec ((phiVec ∘ c) i) (phiVec r)) ≤ (natRadH c : ℝ) := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [dSimplexVec_phiVec_phiVec]
        exact Nat.cast_le.mpr (hr i)
      rw [radRelaxed, radH_def, div_eq_inv_mul]
      split_ifs
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (csInf_le ?_ ?_).trans hsup
      · refine ⟨0, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        refine le_trans ?_ (Finset.le_sup' (fun i : Fin L ↦ dSimplexVec ((phiVec ∘ c) i) y)
          (Finset.mem_univ ⟨0, hL⟩))
        exact Finset.sum_nonneg fun j _ ↦ dSimplex_phi_nonneg _ (mem_simplexBlockSet_iff.mp hy j)
      · exact ⟨phiVec r, hy_mem, rfl⟩
  · simp [radRelaxed, hL, radH_nonneg]

theorem radLRRelaxed_le_radLR {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (c : Fin L → Fin n → Fin q) :
    radLRRelaxed (phiLRVec ℓ ∘ c) ≤ radLR (ℓ := ℓ) c := by
  classical
  by_cases hL : 0 < L
  · by_cases hn : n = 0
    · subst hn; simp [radLRRelaxed, hL, radLR_def]
    · obtain ⟨Y, hY⟩ := exists_natRadLR_center hℓq c
      let yY : Fin n → LSet q ℓ → ℝ := fun j ↦ Pi.single (Y j) (1 : ℝ)
      have hy_mem : yY ∈ simplexBlockSet n (LSet q ℓ) :=
        mem_simplexBlockSet_iff.mpr fun j ↦ Optimization.single_mem_piStdSimplex (Y j)
      have hsup : Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          (fun i : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) i) yY) ≤
          (natRadLR (ℓ := ℓ) c : ℝ) := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [dLRSimplexVec_phiLRVec_single hℓ]
        exact Nat.cast_le.mpr (hY i)
      rw [radLRRelaxed, radLR_def, div_eq_inv_mul]
      split_ifs
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (csInf_le ?_ ?_).trans hsup
      · refine ⟨0, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        refine le_trans ?_ (Finset.le_sup' (fun i : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y)
          (Finset.mem_univ ⟨0, hL⟩))
        exact Finset.sum_nonneg fun j _ ↦
          dLRSimplex_phiLR_nonneg hℓ _ (mem_simplexBlockSet_iff.mp hy j)
      · exact ⟨yY, hy_mem, rfl⟩
  · simp [radLRRelaxed, hL, radLR_nonneg]

theorem avgRad_le_radRelaxed {q n L : ℕ} [NeZero q] (hL : 0 < L)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) :
    avgRad ω (phiVec ∘ c) ≤ radRelaxed (phiVec ∘ c) := by
  have hbdd : BddBelow ((fun y : Fin n → Fin q → ℝ ↦
      ∑ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) y) '' simplexBlockSet n (Fin q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω.nonneg i)
      (Finset.sum_nonneg fun j _ ↦ dSimplex_phi_nonneg _ (mem_simplexBlockSet_iff.mp hy j))
  rw [avgRad, radRelaxed]
  split_ifs
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_csInf ((nonempty_simplexBlockSet (n := n) (ι := Fin q)).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine (csInf_le hbdd ⟨y, hy, rfl⟩).trans ?_
  have hle_sup : ∑ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) y ≤
      ∑ i : Fin L, ω i * Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun k : Fin L ↦ dSimplexVec ((phiVec ∘ c) k) y) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hω.nonneg i)
    exact Finset.le_sup' (fun k : Fin L ↦ dSimplexVec ((phiVec ∘ c) k) y) (Finset.mem_univ i)
  rwa [← Finset.sum_mul, hω.sum_eq_one, one_mul] at hle_sup

theorem avgRadLR_le_radLRRelaxed {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (hL : 0 < L)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) :
    avgRadLR ω (phiLRVec ℓ ∘ c) ≤ radLRRelaxed (phiLRVec ℓ ∘ c) := by
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
  have hbdd : BddBelow ((fun y : Fin n → LSet q ℓ → ℝ ↦
      ∑ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y) ''
        simplexBlockSet n (LSet q ℓ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω.nonneg i)
      (Finset.sum_nonneg fun j _ ↦
        dLRSimplex_phiLR_nonneg hℓ _ (mem_simplexBlockSet_iff.mp hy j))
  rw [avgRadLR, radLRRelaxed]
  split_ifs
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_csInf ((nonempty_simplexBlockSet (n := n) (ι := LSet q ℓ)).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine (csInf_le hbdd ⟨y, hy, rfl⟩).trans ?_
  have hle_sup : ∑ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y ≤
      ∑ i : Fin L, ω i * Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun k : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) k) y) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hω.nonneg i)
    exact Finset.le_sup' (fun k : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) k) y) (Finset.mem_univ i)
  rwa [← Finset.sum_mul, hω.sum_eq_one, one_mul] at hle_sup

theorem avgOut_le_radLR {q n ℓ L : ℕ} (hℓq : ℓ ≤ q) (hL : 0 < L)
    (c : Fin L → Fin n → Fin q) :
    avgOut (ℓ := ℓ) c ≤ radLR (ℓ := ℓ) c := by
  by_cases hn : n = 0
  · subst hn; simp [avgOut, radLR_def]
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    obtain ⟨Y, hY⟩ := exists_natRadLR_center hℓq c
    rw [avgOut, radLR_def, div_eq_inv_mul]
    have hbdd : BddBelow ((fun Y : Fin n → LSet q ℓ ↦ ∑ i : Fin L, (distLR (c i) Y : ℝ)) ''
        Set.univ) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨Y', -, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
    have hle : (L : ℝ)⁻¹ * (n : ℝ)⁻¹ * sInf ((fun Y : Fin n → LSet q ℓ ↦
        ∑ i : Fin L, (distLR (c i) Y : ℝ)) '' Set.univ) ≤
        (L : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ i : Fin L, (natRadLR (ℓ := ℓ) c : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (csInf_le hbdd ⟨Y, Set.mem_univ _, rfl⟩).trans ?_
      exact Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hY i)
    refine hle.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hLpos.ne']

theorem avgOut_eq_sum_sub_plurL {q n ℓ L : ℕ} (hℓq : ℓ ≤ q) (hL : 0 < L) (hn : 0 < n)
    (c : Fin L → Fin n → Fin q) :
    avgOut (ℓ := ℓ) c =
      1 - (L : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ j : Fin n, (plurL ℓ (fun i ↦ c i j) : ℝ) := by
  classical
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
  have hsum_eq : ∀ Y : Fin n → LSet q ℓ,
      (∑ i : Fin L, (distLR (c i) Y : ℝ)) = (L : ℝ) * n -
        ∑ j : Fin n, ((Finset.univ.filter fun i : Fin L ↦ c i j ∈ (Y j).1).card : ℝ) := by
    intro Y
    have hnat : ∀ i : Fin L, distLR (c i) Y +
        (Finset.univ.filter fun j : Fin n ↦ c i j ∈ (Y j).1).card = n := fun i ↦ by
      rw [distLR_def, add_comm]
      simpa using (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
        (fun j ↦ c i j ∈ (Y j).1)
    have hsplit : ∑ i : Fin L, (distLR (c i) Y : ℝ) +
        ∑ i : Fin L, ((Finset.univ.filter fun j : Fin n ↦ c i j ∈ (Y j).1).card : ℝ) =
        (L : ℝ) * n := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ i : Fin L, (distLR (c i) Y : ℝ) +
          ((Finset.univ.filter fun j : Fin n ↦ c i j ∈ (Y j).1).card : ℝ) = n := fun i ↦ by
        exact_mod_cast hnat i
      simp [Finset.sum_congr rfl fun i _ ↦ hconst i]
    have hswap : ∑ i : Fin L, ((Finset.univ.filter fun j : Fin n ↦ c i j ∈ (Y j).1).card : ℝ) =
        ∑ j : Fin n, ((Finset.univ.filter fun i : Fin L ↦ c i j ∈ (Y j).1).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    linarith
  have hmax : ∀ j : Fin n, ∃ A : LSet q ℓ,
      (Finset.univ.filter fun i : Fin L ↦ c i j ∈ A.1).card = plurL ℓ (fun i ↦ c i j) := by
    intro j
    obtain ⟨A, _, hAeq⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (LSet q ℓ)).Nonempty)
      (fun A : LSet q ℓ ↦ (Finset.univ.filter fun i : Fin L ↦ c i j ∈ A.1).card)
    refine ⟨A, ?_⟩
    rw [← hAeq, plurL_def]
    exact Finset.sup'_eq_sup Finset.univ_nonempty
      (fun A : LSet q ℓ ↦ (Finset.univ.filter fun i : Fin L ↦ c i j ∈ A.1).card)
  choose YStar hYStar using hmax
  have hYStar_val :
      (∑ i : Fin L, (distLR (c i) YStar : ℝ)) =
        (L : ℝ) * n - ∑ j : Fin n, (plurL ℓ (fun i ↦ c i j) : ℝ) := by
    rw [hsum_eq YStar]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ congrArg Nat.cast (hYStar j)
  have hsInf : sInf ((fun Y : Fin n → LSet q ℓ ↦ ∑ i : Fin L, (distLR (c i) Y : ℝ)) '' Set.univ) =
      (L : ℝ) * n - ∑ j : Fin n, (plurL ℓ (fun i ↦ c i j) : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [← hYStar_val]
      refine csInf_le ?_ ⟨YStar, Set.mem_univ _, rfl⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨Y, -, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
    · refine le_csInf (Set.Nonempty.image _ ⟨YStar, Set.mem_univ _⟩) ?_
      rintro _ ⟨Y, -, rfl⟩
      dsimp only
      rw [hsum_eq Y]
      refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) _
      rw [plurL_def]
      exact Nat.cast_le.mpr (Finset.le_sup
        (f := fun A : LSet q ℓ ↦ (Finset.univ.filter fun i : Fin L ↦ c i j ∈ A.1).card)
        (Finset.mem_univ (Y j)))
  rw [avgOut, hsInf]
  field_simp [hLpos.ne', hnpos.ne']

end SimplexEmbeddings

end Papers.arxiv_2309_01800
