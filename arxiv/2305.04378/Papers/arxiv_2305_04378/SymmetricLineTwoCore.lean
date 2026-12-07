module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.CrossDynamics
public import Papers.arxiv_2305_04378.ZeroSets

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_04378.GrowthProperties

/-!
# Symmetric Line Growth ($r = 2$): Deterministic Path and Saturation Core

Deterministic combinatorial foundations for the lower bound and critical-length lower bound for
symmetric
line growth $\mathcal{Z} = [0, 1]^2$ (`lineGrowthZeroSet 2 2`) with range $\rho \ge 2$ under
standard Lean axioms:

1. **Symmetric boxes, locality, and saturated lines**: `symBox`, speed-of-light reduction to
   $0$-boundary dynamics on $[-M, M]^2$, `IsSatHoriz`, `IsSatVert`, `NoCloseParallelSat`, and
   transpose equivariance.
2. **Transmissive paths (Step 1)**: inductive construction of saturated-line paths for newly
   occupied sites when no two distinct parallel saturated lines lie within distance $5\rho$,
   and minimal-length shortcutting yielding unit-step reversal-free paths with pairwise distinct
   black sites (`IsTransmissivePath`).
3. **Deterministic witness encodings (Steps 2–4) and small-box inertness**: finite walk codes
   (`runBackwardsWalk`, `runSuffixWalk`), `BackwardsWitness`, `SuffixWitness`,
   `HorizCloseSatWitness`, the main deterministic dichotomy `origin_mem_crossGrowth_dichotomy`,
   and the close-black-pair certificate for non-inertness and spanning of $B_n$.

## Main declarations

- `Papers.arxiv_2305_04378.symBox`, `Papers.arxiv_2305_04378.IsSatHoriz`,
  `Papers.arxiv_2305_04378.IsSatVert`, `Papers.arxiv_2305_04378.NoCloseParallelSat`.
- `Papers.arxiv_2305_04378.mem_crossGrowthOn_symBox_of_mem_crossGrowth`,
  `Papers.arxiv_2305_04378.crossGrowthOn_symBox_swap_image`.
- `Papers.arxiv_2305_04378.IsTransmissivePath`,
  `Papers.arxiv_2305_04378.exists_isTransmissivePath_of_mem_crossGrowthOn`.
- `Papers.arxiv_2305_04378.BackwardsWitness`, `Papers.arxiv_2305_04378.SuffixWitness`,
  `Papers.arxiv_2305_04378.HorizCloseSatWitness`,
  `Papers.arxiv_2305_04378.origin_mem_crossGrowth_dichotomy`,
  `Papers.arxiv_2305_04378.exists_close_black_pair_of_not_inert_on_latticeBox2D`,
  `Papers.arxiv_2305_04378.exists_close_black_pair_of_isBoxSpanned`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-line-2}`, `\label{lemma-line-lower-2}` (Step 1 and deterministic reductions for
  Steps 2–4, lines 1585–1814), and `\label{thm-liner2}` (small-box inertness, lines 1820–1823).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open scoped Finset

/-! ### 1. Symmetric boxes, speed-of-light locality, and saturated lines -/

section SymBoxAndSaturation

/-- Centered discrete square box $[-M, M]^2 \subseteq \mathbb{Z}^2$. -/
def symBox (M : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)

theorem symBox_def (M : ℕ) :
    symBox M = Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ) := by rfl

@[simp, grind =] theorem mem_symBox {M : ℕ} {x : ℤ × ℤ} :
    x ∈ symBox M ↔ |x.1| ≤ (M : ℤ) ∧ |x.2| ≤ (M : ℤ) := by
  simp [symBox, abs_le]

@[simp] theorem image_swap_symBox (M : ℕ) :
    Prod.swap '' (symBox M : Set (ℤ × ℤ)) = (symBox M : Set (ℤ × ℤ)) := by
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [and_comm] using hy,
    fun hx ↦ ⟨x.swap, by simpa [and_comm] using hx, Prod.swap_swap x⟩⟩

@[simp] theorem preimage_swap_lineGrowthZeroSet_symm (r : ℕ) :
    Prod.swap ⁻¹' lineGrowthZeroSet r r = lineGrowthZeroSet r r := by
  ext ⟨u, v⟩; simp [and_comm]

/-- Transpose equivariance of $0$-boundary growth on any domain `S` for symmetric zero-sets. -/
theorem crossGrowthOn_swap_image {Z : Set (ℕ × ℕ)} (hswap : Prod.swap ⁻¹' Z = Z)
    (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthOn Z ρ (Prod.swap '' S) (Prod.swap '' ξ₀) t =
      Prod.swap '' crossGrowthOn Z ρ S ξ₀ t := by
  have hinj : Function.Injective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_injective
  induction t with
  | zero => rw [crossGrowthOn_zero, crossGrowthOn_zero, Set.image_inter hinj]
  | succ t ih =>
    rw [crossGrowthOn_succ, ih, crossGrowthOn_succ]
    have hstep : crossStep Z ρ (Prod.swap '' crossGrowthOn Z ρ S ξ₀ t) =
        Prod.swap '' crossStep Z ρ (crossGrowthOn Z ρ S ξ₀ t) := by
      have h1 := crossGrowth_swap_image Z ρ (crossGrowthOn Z ρ S ξ₀ t) 1
      simpa [crossGrowth_succ, crossGrowth_zero, hswap] using h1
    rw [hstep, ← Set.image_inter hinj]

/-- Transpose equivariance of $0$-boundary growth on `symBox M` for symmetric zero-sets. -/
theorem crossGrowthOn_symBox_swap_image {Z : Set (ℕ × ℕ)} (hswap : Prod.swap ⁻¹' Z = Z)
    (ρ M : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthOn Z ρ (symBox M : Set (ℤ × ℤ)) (Prod.swap '' ξ₀) t =
      Prod.swap '' crossGrowthOn Z ρ (symBox M : Set (ℤ × ℤ)) ξ₀ t := by
  simpa [image_swap_symBox] using crossGrowthOn_swap_image hswap ρ (symBox M : Set (ℤ × ℤ)) ξ₀ t

/-- Speed-of-light inclusion into `symBox M`: if $t \rho \le M$ and the origin is occupied at
time $t$ in full-lattice growth, it is already occupied in $0$-boundary growth on `symBox M`. -/
theorem mem_crossGrowthOn_symBox_of_mem_crossGrowth {Z : Set (ℕ × ℕ)} {ρ t M : ℕ}
    (hM : t * ρ ≤ M) {ξ₀ : Set (ℤ × ℤ)} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth Z ρ ξ₀ t) :
    ((0 : ℤ), (0 : ℤ)) ∈ crossGrowthOn Z ρ (symBox M : Set (ℤ × ℤ)) ξ₀ t := by
  suffices ∀ s ≤ t, ∀ x : ℤ × ℤ,
      max |x.1| |x.2| ≤ (((t - s) * ρ : ℕ) : ℤ) →
      (x ∈ crossGrowth Z ρ ξ₀ s ↔ x ∈ crossGrowthOn Z ρ (symBox M : Set (ℤ × ℤ)) ξ₀ s) by
    exact (this t le_rfl (0, 0) (by simp)).mp h0
  intro s
  induction s with
  | zero =>
    intro _ x hx
    have hxM : x ∈ (symBox M : Set (ℤ × ℤ)) := by
      rw [Finset.mem_coe, mem_symBox]
      rw [Nat.sub_zero, max_le_iff] at hx
      exact ⟨hx.1.trans (by exact_mod_cast hM), hx.2.trans (by exact_mod_cast hM)⟩
    simp [hxM]
  | succ s ih =>
    intro hst x hx
    have hs : s ≤ t := Nat.le_of_succ_le hst
    have hstep : ∀ y : ℤ × ℤ, |y.1 - x.1| ≤ (ρ : ℤ) → |y.2 - x.2| ≤ (ρ : ℤ) →
        (y ∈ crossGrowth Z ρ ξ₀ s ↔ y ∈ crossGrowthOn Z ρ (symBox M : Set (ℤ × ℤ)) ξ₀ s) := by
      intro y hy1 hy2
      refine ih hs y ?_
      have hsub : t - s = (t - (s + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, one_mul, Nat.cast_add, max_le_iff, abs_le, abs_le]
      rw [max_le_iff, abs_le, abs_le] at hx
      rw [abs_le] at hy1 hy2
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have hxM : x ∈ (symBox M : Set (ℤ × ℤ)) := by
      rw [Finset.mem_coe, mem_symBox]
      rw [max_le_iff] at hx
      have hle : (t - (s + 1)) * ρ ≤ M := (Nat.mul_le_mul_right ρ (Nat.sub_le t _)).trans hM
      exact ⟨hx.1.trans (by exact_mod_cast hle), hx.2.trans (by exact_mod_cast hle)⟩
    have hh := crossHorizCount_congr (ρ := ρ) (x := x) (A := crossGrowth Z ρ ξ₀ s)
      (B := crossGrowthOn Z ρ (symBox M : Set (ℤ × ℤ)) ξ₀ s) fun y hy ↦ by
        rw [mem_crossHorizNhd] at hy; exact hstep y hy.1 (by simp [hy.2])
    have hv := crossVertCount_congr (ρ := ρ) (x := x) (A := crossGrowth Z ρ ξ₀ s)
      (B := crossGrowthOn Z ρ (symBox M : Set (ℤ × ℤ)) ξ₀ s) fun y hy ↦ by
        rw [mem_crossVertNhd] at hy; exact hstep y (by simp [hy.1]) hy.2
    simp only [crossGrowth_succ, crossGrowthOn_succ, Set.mem_inter_iff, hxM, and_true,
      mem_crossStep, hh, hv, hstep x (by simp) (by simp)]

/-- Horizontal line $y = c$ is saturated in box $S$ for $A$ if some site $(x, c) \in S$ has at
least $2$ sites of $A$ in its horizontal $\rho$-neighborhood. -/
def IsSatHoriz (ρ : ℕ) (S A : Set (ℤ × ℤ)) (c : ℤ) : Prop :=
  ∃ x : ℤ, (x, c) ∈ S ∧ 2 ≤ crossHorizCount ρ (x, c) A

theorem isSatHoriz_def (ρ : ℕ) (S A : Set (ℤ × ℤ)) (c : ℤ) :
    IsSatHoriz ρ S A c ↔ ∃ x : ℤ, (x, c) ∈ S ∧ 2 ≤ crossHorizCount ρ (x, c) A := Iff.rfl

/-- Vertical line $x = c$ is saturated in box $S$ for $A$ if some site $(c, y) \in S$ has at
least $2$ sites of $A$ in its vertical $\rho$-neighborhood. -/
def IsSatVert (ρ : ℕ) (S A : Set (ℤ × ℤ)) (c : ℤ) : Prop :=
  ∃ y : ℤ, (c, y) ∈ S ∧ 2 ≤ crossVertCount ρ (c, y) A

theorem isSatVert_def (ρ : ℕ) (S A : Set (ℤ × ℤ)) (c : ℤ) :
    IsSatVert ρ S A c ↔ ∃ y : ℤ, (c, y) ∈ S ∧ 2 ≤ crossVertCount ρ (c, y) A := Iff.rfl

theorem IsSatHoriz.mono {ρ : ℕ} {S A B : Set (ℤ × ℤ)} {c : ℤ} (hAB : A ⊆ B)
    (h : IsSatHoriz ρ S A c) : IsSatHoriz ρ S B c := by
  obtain ⟨x, hxS, hcnt⟩ := h
  exact ⟨x, hxS, hcnt.trans (crossHorizCount_mono ρ (x, c) hAB)⟩

theorem IsSatVert.mono {ρ : ℕ} {S A B : Set (ℤ × ℤ)} {c : ℤ} (hAB : A ⊆ B)
    (h : IsSatVert ρ S A c) : IsSatVert ρ S B c := by
  obtain ⟨y, hyS, hcnt⟩ := h
  exact ⟨y, hyS, hcnt.trans (crossVertCount_mono ρ (c, y) hAB)⟩

/-- No two distinct parallel lines within distance $5\rho$ are both saturated in `(S, A)`. -/
def NoCloseParallelSat (ρ : ℕ) (S A : Set (ℤ × ℤ)) : Prop :=
  (∀ y₁ y₂ : ℤ, IsSatHoriz ρ S A y₁ → IsSatHoriz ρ S A y₂ → y₁ ≠ y₂ → (5 * ρ : ℤ) < |y₁ - y₂|) ∧
    (∀ x₁ x₂ : ℤ, IsSatVert ρ S A x₁ → IsSatVert ρ S A x₂ → x₁ ≠ x₂ → (5 * ρ : ℤ) < |x₁ - x₂|)

theorem noCloseParallelSat_def (ρ : ℕ) (S A : Set (ℤ × ℤ)) :
    NoCloseParallelSat ρ S A ↔
      (∀ y₁ y₂ : ℤ, IsSatHoriz ρ S A y₁ → IsSatHoriz ρ S A y₂ → y₁ ≠ y₂ →
        (5 * ρ : ℤ) < |y₁ - y₂|) ∧
      (∀ x₁ x₂ : ℤ, IsSatVert ρ S A x₁ → IsSatVert ρ S A x₂ → x₁ ≠ x₂ →
        (5 * ρ : ℤ) < |x₁ - x₂|) := Iff.rfl

theorem NoCloseParallelSat.anti {ρ : ℕ} {S A B : Set (ℤ × ℤ)} (hAB : A ⊆ B)
    (hB : NoCloseParallelSat ρ S B) : NoCloseParallelSat ρ S A :=
  ⟨fun y₁ y₂ h₁ h₂ hne ↦ hB.1 y₁ y₂ (h₁.mono hAB) (h₂.mono hAB) hne,
    fun x₁ x₂ h₁ h₂ hne ↦ hB.2 x₁ x₂ (h₁.mono hAB) (h₂.mono hAB) hne⟩

theorem isSatHoriz_swap_image (ρ : ℕ) (S A : Set (ℤ × ℤ)) (c : ℤ) :
    IsSatHoriz ρ (Prod.swap '' S) (Prod.swap '' A) c ↔ IsSatVert ρ S A c := by
  simp only [isSatHoriz_def, isSatVert_def]
  constructor
  · rintro ⟨x, ⟨⟨a, b⟩, habS, hab⟩, hcnt⟩
    have ha : a = c := by injection hab
    have hb : b = x := by injection hab
    subst ha hb
    refine ⟨b, habS, ?_⟩
    have hEq := crossHorizCount_swap_image ρ (a, b) A
    simp only [Prod.swap_prod_mk] at hEq
    rwa [← hEq]
  · rintro ⟨y, hyS, hcnt⟩
    refine ⟨y, ⟨(c, y), hyS, rfl⟩, ?_⟩
    have hEq := crossHorizCount_swap_image ρ (c, y) A
    simp only [Prod.swap_prod_mk] at hEq
    rwa [hEq]

theorem isSatVert_swap_image (ρ : ℕ) (S A : Set (ℤ × ℤ)) (c : ℤ) :
    IsSatVert ρ (Prod.swap '' S) (Prod.swap '' A) c ↔ IsSatHoriz ρ S A c := by
  have h := isSatHoriz_swap_image ρ (Prod.swap '' S) (Prod.swap '' A) c
  simpa [Set.image_image] using h.symm

theorem noCloseParallelSat_swap_image (ρ : ℕ) (S A : Set (ℤ × ℤ)) :
    NoCloseParallelSat ρ (Prod.swap '' S) (Prod.swap '' A) ↔ NoCloseParallelSat ρ S A := by
  simp only [noCloseParallelSat_def, isSatHoriz_swap_image, isSatVert_swap_image, and_comm]

theorem two_le_crossHorizCount_iff {ρ : ℕ} {x : ℤ × ℤ} {A : Set (ℤ × ℤ)} :
    2 ≤ crossHorizCount ρ x A ↔
      ∃ y₁ ∈ A, ∃ y₂ ∈ A, y₁ ≠ y₂ ∧ y₁ ∈ crossHorizNhd ρ x ∧ y₂ ∈ crossHorizNhd ρ x := by
  rw [crossHorizCount_def]
  have hfin : ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ A).Finite :=
    (crossHorizNhd ρ x).finite_toSet.inter_of_left A
  have h2 : 2 ≤ ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard ↔
      1 < ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard := by omega
  rw [h2, Set.one_lt_ncard_iff hfin]
  exact ⟨fun ⟨y₁, y₂, ⟨h1n, h1A⟩, ⟨h2n, h2A⟩, hne⟩ ↦ ⟨y₁, h1A, y₂, h2A, hne, h1n, h2n⟩,
    fun ⟨y₁, h1A, y₂, h2A, hne, h1n, h2n⟩ ↦ ⟨y₁, y₂, ⟨h1n, h1A⟩, ⟨h2n, h2A⟩, hne⟩⟩

theorem two_le_crossVertCount_iff {ρ : ℕ} {x : ℤ × ℤ} {A : Set (ℤ × ℤ)} :
    2 ≤ crossVertCount ρ x A ↔
      ∃ y₁ ∈ A, ∃ y₂ ∈ A, y₁ ≠ y₂ ∧ y₁ ∈ crossVertNhd ρ x ∧ y₂ ∈ crossVertNhd ρ x := by
  rw [crossVertCount_def]
  have hfin : ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ A).Finite :=
    (crossVertNhd ρ x).finite_toSet.inter_of_left A
  have h2 : 2 ≤ ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard ↔
      1 < ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard := by omega
  rw [h2, Set.one_lt_ncard_iff hfin]
  exact ⟨fun ⟨y₁, y₂, ⟨h1n, h1A⟩, ⟨h2n, h2A⟩, hne⟩ ↦ ⟨y₁, h1A, y₂, h2A, hne, h1n, h2n⟩,
    fun ⟨y₁, h1A, y₂, h2A, hne, h1n, h2n⟩ ↦ ⟨y₁, y₂, ⟨h1n, h1A⟩, ⟨h2n, h2A⟩, hne⟩⟩

private lemma notMem_lineGrowthZeroSet_two_iff (u v : ℕ) :
    (u, v) ∉ lineGrowthZeroSet 2 2 ↔ 2 ≤ u ∨ 2 ≤ v := by
  simp only [mem_lineGrowthZeroSet, not_and_or, not_lt]

/-- A site lies on at least one saturated line (horizontal or vertical) in `(S, A)`. -/
def OnSatLine (ρ : ℕ) (S A : Set (ℤ × ℤ)) (b : ℤ × ℤ) : Prop :=
  IsSatHoriz ρ S A b.2 ∨ IsSatVert ρ S A b.1

theorem onSatLine_def (ρ : ℕ) (S A : Set (ℤ × ℤ)) (b : ℤ × ℤ) :
    OnSatLine ρ S A b ↔ IsSatHoriz ρ S A b.2 ∨ IsSatVert ρ S A b.1 := Iff.rfl

end SymBoxAndSaturation

/-! ### 2. Unit-step paths, Step 1 induction, and transmissive paths -/

section TransmissivePaths

/-- Horizontal unit step between lattice sites. -/
def StepHoriz (u v : ℤ × ℤ) : Prop := |v.1 - u.1| = 1 ∧ v.2 = u.2

/-- Vertical unit step between lattice sites. -/
def StepVert (u v : ℤ × ℤ) : Prop := v.1 = u.1 ∧ |v.2 - u.2| = 1

/-- Unit lattice step (horizontal or vertical). -/
def IsUnitStep (u v : ℤ × ℤ) : Prop := StepHoriz u v ∨ StepVert u v

theorem stepHoriz_def (u v : ℤ × ℤ) : StepHoriz u v ↔ |v.1 - u.1| = 1 ∧ v.2 = u.2 := Iff.rfl
theorem stepVert_def (u v : ℤ × ℤ) : StepVert u v ↔ v.1 = u.1 ∧ |v.2 - u.2| = 1 := Iff.rfl
theorem isUnitStep_def (u v : ℤ × ℤ) : IsUnitStep u v ↔ StepHoriz u v ∨ StepVert u v := Iff.rfl

private lemma not_stepHoriz_and_stepVert {u v : ℤ × ℤ} (h1 : StepHoriz u v) (h2 : StepVert u v) :
    False := by
  rw [stepHoriz_def] at h1; rw [stepVert_def] at h2; rw [h2.1, sub_self, abs_zero] at h1; omega

private lemma stepHoriz_swap {u v : ℤ × ℤ} : StepHoriz u.swap v.swap ↔ StepVert u v := by
  simp [StepHoriz, StepVert, and_comm]

private lemma stepVert_swap {u v : ℤ × ℤ} : StepVert u.swap v.swap ↔ StepHoriz u v := by
  simp [StepHoriz, StepVert, and_comm]

/-- A path makes a perpendicular turn at interior index `i`. -/
def IsTurnAt (p : List (ℤ × ℤ)) (i : ℕ) : Prop :=
  ∃ (h1 : 1 ≤ i) (h2 : i + 1 < p.length),
    (StepHoriz (p[i - 1]'(by omega)) (p[i]'(by omega)) ∧
      StepVert (p[i]'(by omega)) (p[i + 1]'h2)) ∨
    (StepVert (p[i - 1]'(by omega)) (p[i]'(by omega)) ∧
      StepHoriz (p[i]'(by omega)) (p[i + 1]'h2))

theorem isTurnAt_def (p : List (ℤ × ℤ)) (i : ℕ) :
    IsTurnAt p i ↔ ∃ (h1 : 1 ≤ i) (h2 : i + 1 < p.length),
      (StepHoriz (p[i - 1]'(by omega)) (p[i]'(by omega)) ∧
        StepVert (p[i]'(by omega)) (p[i + 1]'h2)) ∨
      (StepVert (p[i - 1]'(by omega)) (p[i]'(by omega)) ∧
        StepHoriz (p[i]'(by omega)) (p[i + 1]'h2)) := Iff.rfl

private lemma isTurnAt_map_swap (p : List (ℤ × ℤ)) (i : ℕ) :
    IsTurnAt (p.map Prod.swap) i ↔ IsTurnAt p i := by
  constructor <;> rintro ⟨h1, h2, htr⟩
  · refine ⟨h1, by simpa using h2, ?_⟩
    simp only [List.getElem_map, stepHoriz_swap, stepVert_swap] at htr
    exact htr.symm
  · refine ⟨h1, by simpa using h2, ?_⟩
    simp only [List.getElem_map, stepHoriz_swap, stepVert_swap]
    exact htr.symm

/-- A unit-step path has no $180^\circ$ reversals (`p[i-1] ≠ p[i+1]`). -/
def HasNoReversal (p : List (ℤ × ℤ)) : Prop :=
  ∀ i (h1 : 1 ≤ i) (h2 : i + 1 < p.length), p[i - 1]'(by omega) ≠ p[i + 1]'h2

theorem hasNoReversal_def (p : List (ℤ × ℤ)) :
    HasNoReversal p ↔
      ∀ i (h1 : 1 ≤ i) (h2 : i + 1 < p.length), p[i - 1]'(by omega) ≠ p[i + 1]'h2 :=
  Iff.rfl

private def HasInitBlackOnAxis (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) (x₀ : ℤ × ℤ) (isHoriz : Bool) : Prop :=
  ∃ b₁ ∈ ξ₀, ∃ b₂ ∈ ξ₀, b₁ ≠ b₂ ∧ b₁ ≠ x₀ ∧ b₂ ≠ x₀ ∧
    if isHoriz then b₁ ∈ crossHorizNhd ρ x₀ ∧ b₂ ∈ crossHorizNhd ρ x₀
    else b₁ ∈ crossVertNhd ρ x₀ ∧ b₂ ∈ crossVertNhd ρ x₀

private def HasOutBlack (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) (v w : ℤ × ℤ) : Prop :=
  ∃ b ∈ ξ₀, b ≠ v ∧
    ((StepVert v w ∧ b.1 = v.1 ∧ |b.2 - v.2| ≤ (2 * ρ : ℤ)) ∨
      (StepHoriz v w ∧ b.2 = v.2 ∧ |b.1 - v.1| ≤ (2 * ρ : ℤ)))

/-- Every step of `p` is a unit step lying on a saturated line in `(S, A)`. -/
def IsUnitPathOnSat (ρ : ℕ) (S A : Set (ℤ × ℤ)) (p : List (ℤ × ℤ)) : Prop :=
  ∀ k (hk : k + 1 < p.length),
    (StepHoriz (p[k]'(by omega)) (p[k + 1]'hk) ∧ IsSatHoriz ρ S A (p[k]'(by omega)).2) ∨
    (StepVert (p[k]'(by omega)) (p[k + 1]'hk) ∧ IsSatVert ρ S A (p[k]'(by omega)).1)

theorem isUnitPathOnSat_def (ρ : ℕ) (S A : Set (ℤ × ℤ)) (p : List (ℤ × ℤ)) :
    IsUnitPathOnSat ρ S A p ↔
      ∀ k (hk : k + 1 < p.length),
        (StepHoriz (p[k]'(by omega)) (p[k + 1]'hk) ∧ IsSatHoriz ρ S A (p[k]'(by omega)).2) ∨
        (StepVert (p[k]'(by omega)) (p[k + 1]'hk) ∧ IsSatVert ρ S A (p[k]'(by omega)).1) :=
  Iff.rfl

private lemma IsUnitPathOnSat.mono {ρ : ℕ} {S A B : Set (ℤ × ℤ)} {p : List (ℤ × ℤ)}
    (hAB : A ⊆ B) (h : IsUnitPathOnSat ρ S A p) : IsUnitPathOnSat ρ S B p :=
  fun k hk ↦ (h k hk).imp (fun ⟨hs, ha⟩ ↦ ⟨hs, ha.mono hAB⟩) (fun ⟨hs, ha⟩ ↦ ⟨hs, ha.mono hAB⟩)

private lemma IsUnitPathOnSat.step_unit {ρ : ℕ} {S A : Set (ℤ × ℤ)} {p : List (ℤ × ℤ)}
    (h : IsUnitPathOnSat ρ S A p) {k : ℕ} (hk : k + 1 < p.length) :
    IsUnitStep (p[k]'(by omega)) (p[k + 1]'hk) :=
  (h k hk).imp And.left And.left

private def straightSeg (u v : ℤ × ℤ) : List (ℤ × ℤ) :=
  if u.2 = v.2 then
    let dir : ℤ := if u.1 ≤ v.1 then 1 else -1
    (List.range ((v.1 - u.1).natAbs + 1)).map fun (k : ℕ) ↦ (u.1 + (k : ℤ) * dir, u.2)
  else
    let dir : ℤ := if u.2 ≤ v.2 then 1 else -1
    (List.range ((v.2 - u.2).natAbs + 1)).map fun (k : ℕ) ↦ (u.1, u.2 + (k : ℤ) * dir)

private lemma straightSeg_length {u v : ℤ × ℤ} (h : u.1 = v.1 ∨ u.2 = v.2) :
    (straightSeg u v).length = (v.1 - u.1).natAbs + (v.2 - u.2).natAbs + 1 := by
  by_cases h2 : u.2 = v.2
  · simp [straightSeg, h2]
  · have h1 : u.1 = v.1 := h.resolve_right h2
    simp [straightSeg, h1, h2]

private lemma straightSeg_ne_nil (u v : ℤ × ℤ) : straightSeg u v ≠ [] := by
  by_cases h2 : u.2 = v.2 <;> simp [straightSeg, h2]

private lemma straightSeg_getElem_horiz {u v : ℤ × ℤ} (h2 : u.2 = v.2) {k : ℕ}
    (hk : k < (straightSeg u v).length) :
    (straightSeg u v)[k] = (u.1 + (k : ℤ) * (if u.1 ≤ v.1 then 1 else -1), u.2) := by
  simp only [straightSeg, h2, ↓reduceIte, List.getElem_map, List.getElem_range]

private lemma straightSeg_head (u v : ℤ × ℤ) :
    (straightSeg u v).head (straightSeg_ne_nil u v) = u := by
  rw [List.head_eq_getElem_zero]
  by_cases h2 : u.2 = v.2
  · simp only [straightSeg, h2, ↓reduceIte, List.getElem_map, List.getElem_range,
      Nat.cast_zero, zero_mul, add_zero]
    exact Prod.ext rfl h2.symm
  · simp [straightSeg, h2]

private lemma straightSeg_getLast {u v : ℤ × ℤ} (h : u.1 = v.1 ∨ u.2 = v.2) :
    (straightSeg u v).getLast (straightSeg_ne_nil u v) = v := by
  rw [List.getLast_eq_getElem]
  by_cases h2 : u.2 = v.2
  · simp only [straightSeg, h2, ↓reduceIte, List.length_map, List.length_range, Nat.add_sub_cancel,
      List.getElem_map, List.getElem_range]
    split_ifs <;> ext <;> dsimp <;> omega
  · have h1 : u.1 = v.1 := h.resolve_right h2
    simp only [straightSeg, h2, ↓reduceIte, List.length_map, List.length_range, Nat.add_sub_cancel,
      List.getElem_map, List.getElem_range]
    split_ifs <;> ext <;> dsimp <;> omega

private lemma straightSeg_stepHoriz {u v : ℤ × ℤ} (h2 : u.2 = v.2) {k : ℕ}
    (hk : k + 1 < (straightSeg u v).length) :
    StepHoriz ((straightSeg u v)[k]'(by omega)) ((straightSeg u v)[k + 1]'hk) := by
  rw [stepHoriz_def, straightSeg_getElem_horiz h2 hk, straightSeg_getElem_horiz h2 (by omega)]
  refine ⟨?_, rfl⟩
  dsimp only
  split_ifs
  · have h : u.1 + ((k + 1 : ℕ) : ℤ) * 1 - (u.1 + (k : ℤ) * 1) = 1 := by omega
    rw [h]; simp
  · have h : u.1 + ((k + 1 : ℕ) : ℤ) * (-1) - (u.1 + (k : ℤ) * (-1)) = -1 := by omega
    rw [h]; simp

private structure PreTransPath (ρ : ℕ) (S A ξ₀ : Set (ℤ × ℤ)) (x₀ : ℤ × ℤ) (isHoriz : Bool)
    (p : List (ℤ × ℤ)) : Prop where
  ne_nil : p ≠ []
  head_eq : p.head ne_nil = x₀
  init_black : HasInitBlackOnAxis ρ ξ₀ x₀ isHoriz
  init_sat : if isHoriz then IsSatHoriz ρ S A x₀.2 else IsSatVert ρ S A x₀.1
  unit_sat : IsUnitPathOnSat ρ S A p
  turn_black : ∀ i, 1 ≤ i → ∀ (h2 : i + 1 < p.length),
    IsTurnAt p i → HasOutBlack ρ ξ₀ (p[i]'(by omega)) (p[i + 1]'h2)

private lemma PreTransPath.mono {ρ : ℕ} {S A B ξ₀ : Set (ℤ × ℤ)} {x₀ : ℤ × ℤ} {isHoriz : Bool}
    {p : List (ℤ × ℤ)} (hAB : A ⊆ B) (h : PreTransPath ρ S A ξ₀ x₀ isHoriz p) :
    PreTransPath ρ S B ξ₀ x₀ isHoriz p :=
  ⟨h.ne_nil, h.head_eq, h.init_black,
    by cases isHoriz <;> exact h.init_sat.mono hAB,
    h.unit_sat.mono hAB, h.turn_black⟩

private lemma PreTransPath.swap {ρ : ℕ} {S A ξ₀ : Set (ℤ × ℤ)} {x₀ : ℤ × ℤ} {isHoriz : Bool}
    {p : List (ℤ × ℤ)} (h : PreTransPath ρ S A ξ₀ x₀ isHoriz p) :
    PreTransPath ρ (Prod.swap '' S) (Prod.swap '' A) (Prod.swap '' ξ₀) x₀.swap (!isHoriz)
      (p.map Prod.swap) := by
  have hne : p.map Prod.swap ≠ [] := by simp [h.ne_nil]
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head_map, h.head_eq]
  · obtain ⟨b₁, hb₁, b₂, hb₂, hne12, hne1, hne2, harm⟩ := h.init_black
    refine ⟨b₁.swap, ⟨b₁, hb₁, rfl⟩, b₂.swap, ⟨b₂, hb₂, rfl⟩,
      fun heq ↦ hne12 (Prod.swap_injective heq), fun heq ↦ hne1 (Prod.swap_injective heq),
      fun heq ↦ hne2 (Prod.swap_injective heq), ?_⟩
    cases isHoriz <;> simp_all [mem_crossHorizNhd, mem_crossVertNhd]
  · have hsat := h.init_sat
    cases isHoriz
    · simp_all [isSatHoriz_swap_image]
    · simp_all [isSatVert_swap_image]
  · intro k hk
    have hk' : k + 1 < p.length := by simpa using hk
    simpa [List.getElem_map, stepHoriz_swap, stepVert_swap, isSatHoriz_swap_image,
      isSatVert_swap_image, or_comm] using h.unit_sat k hk'
  · intro i h1 h2 ht
    have h2' : i + 1 < p.length := by simpa using h2
    have ht' : IsTurnAt p i := (isTurnAt_map_swap p i).mp ht
    obtain ⟨b, hbξ, hbv, hbo⟩ := h.turn_black i h1 h2' ht'
    refine ⟨b.swap, ⟨b, hbξ, rfl⟩, by simpa using fun heq ↦ hbv (Prod.swap_injective heq), ?_⟩
    simpa [List.getElem_map, stepHoriz_swap, stepVert_swap, or_comm] using hbo

private def appendSeg (p : List (ℤ × ℤ)) (y x : ℤ × ℤ) : List (ℤ × ℤ) :=
  p ++ (straightSeg y x).tail

private lemma appendSeg_ne_nil {p : List (ℤ × ℤ)} (hp : p ≠ []) (y x : ℤ × ℤ) :
    appendSeg p y x ≠ [] := by simp [appendSeg, hp]

private lemma appendSeg_length {p : List (ℤ × ℤ)} {y x : ℤ × ℤ} (h : y.1 = x.1 ∨ y.2 = x.2) :
    (appendSeg p y x).length = p.length + (x.1 - y.1).natAbs + (x.2 - y.2).natAbs := by
  simp only [appendSeg, List.length_append, List.length_tail, straightSeg_length h]; omega

private lemma appendSeg_head {p : List (ℤ × ℤ)} (hp : p ≠ []) (y x : ℤ × ℤ) :
    (appendSeg p y x).head (appendSeg_ne_nil hp y x) = p.head hp := by
  simp [appendSeg, List.head_append_of_ne_nil hp]

private lemma appendSeg_getElem_left {p : List (ℤ × ℤ)} (y x : ℤ × ℤ) {i : ℕ}
    (hi : i < p.length) :
    (appendSeg p y x)[i]'(by simp [appendSeg]; omega) = p[i] :=
  List.getElem_append_left hi

private lemma appendSeg_getElem_right {p : List (ℤ × ℤ)} (hp : p ≠ []) {y x : ℤ × ℤ}
    (hlast : p.getLast hp = y) {j : ℕ}
    (hj : p.length - 1 + j < (appendSeg p y x).length) (hj' : j < (straightSeg y x).length) :
    (appendSeg p y x)[p.length - 1 + j]'hj = (straightSeg y x)[j]'hj' := by
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
  cases j with
  | zero =>
    have hidx : p.length - 1 + 0 = p.length - 1 := by omega
    have hlt : p.length - 1 < p.length := by omega
    have heq : (appendSeg p y x)[p.length - 1 + 0]'hj =
        (appendSeg p y x)[p.length - 1]'(by simp [appendSeg]; omega) := by congr 1
    rw [heq, appendSeg_getElem_left y x hlt, ← List.getLast_eq_getElem hp, hlast,
      ← List.head_eq_getElem_zero (straightSeg_ne_nil y x), straightSeg_head]
  | succ j =>
    have hge : p.length ≤ p.length - 1 + (j + 1) := by omega
    simp only [appendSeg, List.getElem_append_right hge, List.getElem_tail]
    congr 1; omega

private lemma appendSeg_getLast {p : List (ℤ × ℤ)} (hp : p ≠ []) {y x : ℤ × ℤ}
    (h : y.1 = x.1 ∨ y.2 = x.2) (hlast : p.getLast hp = y) :
    (appendSeg p y x).getLast (appendSeg_ne_nil hp y x) = x := by
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
  have hlen : (appendSeg p y x).length = p.length + (x.1 - y.1).natAbs + (x.2 - y.2).natAbs :=
    appendSeg_length h
  have hslen : (straightSeg y x).length = (x.1 - y.1).natAbs + (x.2 - y.2).natAbs + 1 :=
    straightSeg_length h
  let d := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs
  have hidx1 : (appendSeg p y x).length - 1 = p.length - 1 + d := by omega
  have hlt_a : p.length - 1 + d < (appendSeg p y x).length := by omega
  have hlt_s : d < (straightSeg y x).length := by omega
  rw [List.getLast_eq_getElem]
  have heq1 : (appendSeg p y x)[(appendSeg p y x).length - 1]'(by omega) =
      (appendSeg p y x)[p.length - 1 + d]'hlt_a := by congr 1
  rw [heq1, appendSeg_getElem_right hp hlast hlt_a hlt_s]
  have heq2 : (straightSeg y x)[d]'hlt_s =
      (straightSeg y x)[(straightSeg y x).length - 1]'(by omega) := by congr 1; omega
  rw [heq2, ← List.getLast_eq_getElem (straightSeg_ne_nil y x), straightSeg_getLast h]

private lemma exists_end_sat_axis {ρ : ℕ} {S A ξ₀ : Set (ℤ × ℤ)} {x₀ : ℤ × ℤ} {isHoriz : Bool}
    {p : List (ℤ × ℤ)} (h : PreTransPath ρ S A ξ₀ x₀ isHoriz p) :
    (p.length = 1 ∧ (if isHoriz then IsSatHoriz ρ S A (p.getLast h.ne_nil).2
      else IsSatVert ρ S A (p.getLast h.ne_nil).1)) ∨
    (∃ h2 : 2 ≤ p.length,
      (StepHoriz (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) ∧
        IsSatHoriz ρ S A (p.getLast h.ne_nil).2) ∨
      (StepVert (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) ∧
        IsSatVert ρ S A (p.getLast h.ne_nil).1)) := by
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil h.ne_nil
  by_cases h1 : p.length = 1
  · left; refine ⟨h1, ?_⟩
    have hl : p.getLast h.ne_nil = x₀ := by
      have h0 := h.head_eq
      rw [List.head_eq_getElem_zero] at h0
      rw [List.getLast_eq_getElem]
      exact Eq.trans (by congr 1; omega) h0
    rw [hl]; exact h.init_sat
  · right; have h2 : 2 ≤ p.length := by omega
    refine ⟨h2, ?_⟩
    have hidx : p.length - 2 + 1 = p.length - 1 := by omega
    have hstep := h.unit_sat (p.length - 2) (by omega)
    have hlast_eq : p.getLast h.ne_nil = p[p.length - 1]'(by omega) := List.getLast_eq_getElem _
    rw [hlast_eq]
    rcases hstep with ⟨hh, hsh⟩ | ⟨hv, hsv⟩
    · left
      have hh' : StepHoriz (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) := by
        simpa [hidx] using hh
      exact ⟨hh', hh'.2.symm ▸ hsh⟩
    · right
      have hv' : StepVert (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) := by
        simpa [hidx] using hv
      exact ⟨hv', hv'.1.symm ▸ hsv⟩

private lemma preTransPath_append_horiz {ρ : ℕ} {S A ξ₀ : Set (ℤ × ℤ)} {x₀ y x : ℤ × ℤ}
    {isHoriz : Bool} {p : List (ℤ × ℤ)} (hp : PreTransPath ρ S A ξ₀ x₀ isHoriz p)
    (hlast : p.getLast hp.ne_nil = y) (hyx : y.2 = x.2) (hne : y ≠ x)
    (hsat : IsSatHoriz ρ S A y.2)
    (hjunc : (∃ b ∈ ξ₀, b ≠ y ∧ b.2 = y.2 ∧ |b.1 - y.1| ≤ (2 * ρ : ℤ)) ∨
      (∀ h2 : 2 ≤ p.length, StepHoriz (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)))) :
    PreTransPath ρ S A ξ₀ x₀ isHoriz (appendSeg p y x) := by
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp.ne_nil
  have hdisj : y.1 = x.1 ∨ y.2 = x.2 := Or.inr hyx
  have hlen := appendSeg_length (p := p) hdisj
  have hslen := straightSeg_length hdisj
  have hne_nil := appendSeg_ne_nil hp.ne_nil y x
  refine ⟨hne_nil, (appendSeg_head hp.ne_nil y x).trans hp.head_eq, hp.init_black, hp.init_sat,
    ?_, ?_⟩
  · intro k hk
    by_cases hkp : k + 1 < p.length
    · rw [appendSeg_getElem_left y x (by omega), appendSeg_getElem_left y x hkp]
      exact hp.unit_sat k hkp
    · left
      let j := k - (p.length - 1)
      have hj1 : j + 1 < (straightSeg y x).length := by omega
      have hidx0 : k = p.length - 1 + j := by omega
      have hidx1 : k + 1 = p.length - 1 + (j + 1) := by omega
      have ha0 : (appendSeg p y x)[k]'(by omega) = (straightSeg y x)[j]'(by omega) := by
        have h' : (appendSeg p y x)[k]'(by omega) =
            (appendSeg p y x)[p.length - 1 + j]'(by omega) := by congr 1
        rw [h', appendSeg_getElem_right hp.ne_nil hlast _ (by omega)]
      have ha1 : (appendSeg p y x)[k + 1]'hk = (straightSeg y x)[j + 1]'hj1 := by
        have h' : (appendSeg p y x)[k + 1]'hk =
            (appendSeg p y x)[p.length - 1 + (j + 1)]'(by omega) := by congr 1
        rw [h', appendSeg_getElem_right hp.ne_nil hlast _ hj1]
      rw [ha0, ha1]
      refine ⟨straightSeg_stepHoriz hyx hj1, ?_⟩
      rw [straightSeg_getElem_horiz hyx (by omega)]
      exact hsat
  · intro i h1 h2 hturn
    by_cases hip : i + 1 < p.length
    · have hl0 := appendSeg_getElem_left (p := p) y x (i := i - 1) (by omega)
      have hl1 := appendSeg_getElem_left (p := p) y x (i := i) (by omega)
      have hl2 := appendSeg_getElem_left (p := p) y x (i := i + 1) hip
      have hturn' : IsTurnAt p i := by
        rcases hturn with ⟨_, _, htr⟩
        refine ⟨h1, hip, ?_⟩
        simpa [hl0, hl1, hl2] using htr
      have htb := hp.turn_black i h1 hip hturn'
      simpa [hl1, hl2] using htb
    · by_cases hieq : i = p.length - 1
      · have hp2 : 2 ≤ p.length := by omega
        have hst_len : 1 < (straightSeg y x).length := by
          have : x.1 ≠ y.1 := fun h1' ↦ hne (Prod.ext h1'.symm hyx)
          omega
        have ha0 : (appendSeg p y x)[i]'(by omega) = y := by
          rw [appendSeg_getElem_left y x (by omega)]
          have h' : p[i]'(by omega) = p[p.length - 1]'(by omega) := by congr 1
          rw [h', ← List.getLast_eq_getElem hp.ne_nil, hlast]
        have ha1 : (appendSeg p y x)[i + 1]'h2 = (straightSeg y x)[1]'hst_len := by
          have h' : (appendSeg p y x)[i + 1]'h2 =
              (appendSeg p y x)[p.length - 1 + 1]'(by omega) := by congr 1; omega
          rw [h', appendSeg_getElem_right hp.ne_nil hlast _ hst_len]
        have hout : StepHoriz ((appendSeg p y x)[i]'(by omega)) ((appendSeg p y x)[i + 1]'h2) := by
          rw [ha0, ha1]
          have h0 := straightSeg_head y x
          rw [List.head_eq_getElem_zero] at h0
          simpa [h0] using straightSeg_stepHoriz hyx hst_len
        rcases hjunc with ⟨b, hbξ, hby, hb2, hbd⟩ | hprev_h
        · exact ⟨b, hbξ, ha0.symm ▸ hby, Or.inr ⟨hout, ha0.symm ▸ hb2, ha0.symm ▸ hbd⟩⟩
        · exfalso
          rcases hturn with ⟨_, _, ⟨_, hv⟩ | ⟨hv, _⟩⟩
          · exact not_stepHoriz_and_stepVert hout hv
          · have hprev := hprev_h hp2
            have ha_m : (appendSeg p y x)[i - 1]'(by omega) = p[p.length - 2]'(by omega) := by
              rw [appendSeg_getElem_left y x (by omega)]; congr 1; omega
            have ha_i : (appendSeg p y x)[i]'(by omega) = p[p.length - 1]'(by omega) := by
              rw [appendSeg_getElem_left y x (by omega)]; congr 1
            rw [ha_m, ha_i] at hv
            exact not_stepHoriz_and_stepVert hprev hv
      · exfalso
        let j := i - (p.length - 1)
        have hj1 : j + 1 < (straightSeg y x).length := by omega
        have hget : ∀ m (hm : m < (straightSeg y x).length),
            (appendSeg p y x)[p.length - 1 + m]'(by omega) = (straightSeg y x)[m]'hm :=
          fun m hm ↦ appendSeg_getElem_right hp.ne_nil hlast _ hm
        have hm0 : (appendSeg p y x)[i - 1]'(by omega) = (straightSeg y x)[j - 1]'(by omega) := by
          have h' : (appendSeg p y x)[i - 1]'(by omega) =
              (appendSeg p y x)[p.length - 1 + (j - 1)]'(by omega) := by congr 1; omega
          rw [h', hget (j - 1) (by omega)]
        have hm1 : (appendSeg p y x)[i]'(by omega) = (straightSeg y x)[j]'(by omega) := by
          have h' : (appendSeg p y x)[i]'(by omega) =
              (appendSeg p y x)[p.length - 1 + j]'(by omega) := by congr 1; omega
          rw [h', hget j (by omega)]
        have hm2 : (appendSeg p y x)[i + 1]'h2 = (straightSeg y x)[j + 1]'hj1 := by
          have h' : (appendSeg p y x)[i + 1]'h2 =
              (appendSeg p y x)[p.length - 1 + (j + 1)]'(by omega) := by congr 1; omega
          rw [h', hget (j + 1) hj1]
        have hs1 : StepHoriz ((straightSeg y x)[j - 1]'(by omega))
            ((straightSeg y x)[j]'(by omega)) := by
          have h' := straightSeg_stepHoriz hyx (k := j - 1) (by omega)
          simpa [show j - 1 + 1 = j by omega] using h'
        have hs2 := straightSeg_stepHoriz hyx (k := j) hj1
        rcases hturn with ⟨_, _, ⟨_, hv⟩ | ⟨hv, _⟩⟩
        · rw [hm1, hm2] at hv; exact not_stepHoriz_and_stepVert hs2 hv
        · rw [hm0, hm1] at hv; exact not_stepHoriz_and_stepVert hs1 hv

private lemma appendSeg_horiz_len_le {p : List (ℤ × ℤ)} {y x : ℤ × ℤ} {ρ s : ℕ}
    (hp : p ≠ []) (hlen : p.length - 1 ≤ s * ρ) (hyx : y.2 = x.2) (hdist : |y.1 - x.1| ≤ (ρ : ℤ)) :
    (appendSeg p y x).length - 1 ≤ (s + 1) * ρ := by
  have h1 : (appendSeg p y x).length = p.length + (x.1 - y.1).natAbs := by
    simpa [hyx] using appendSeg_length (p := p) (Or.inr hyx)
  have hstep : (x.1 - y.1).natAbs ≤ ρ := by rw [abs_le] at hdist; omega
  have hp_pos := List.length_pos_of_ne_nil hp
  rw [h1, Nat.add_mul, one_mul]; omega

/-- Horizontal inductive step for Step 1 (`exists_preTransPath_of_mem_crossGrowthOn`). -/
private lemma preTransPath_step_horiz {ρ s : ℕ} {S ξ₀ : Set (ℤ × ℤ)}
    {ξprev ξcur : Set (ℤ × ℤ)} {x : ℤ × ℤ} (hsub : ξprev ⊆ ξcur)
    (hno : NoCloseParallelSat ρ S ξcur)
    (hih : ∀ y ∈ ξcur, y ∉ ξ₀ → ∃ x₀ isHoriz p,
      PreTransPath ρ S ξprev ξ₀ x₀ isHoriz p ∧ (∃ hp : p ≠ [], p.getLast hp = y) ∧
        p.length - 1 ≤ s * ρ)
    (hblack : ∀ y₁ ∈ ξcur, ∀ y₂ ∈ ξcur, y₁ ∈ ξ₀ → y₂ ∈ ξ₀ → y₁ ≠ y₂ →
      y₁ ∈ crossHorizNhd ρ x → y₂ ∈ crossHorizNhd ρ x → False)
    (hxS : x ∈ S) (hprev : x ∉ ξcur) (hh : 2 ≤ crossHorizCount ρ x ξcur) :
    ∃ x₀ isHoriz p,
      PreTransPath ρ S ξcur ξ₀ x₀ isHoriz p ∧ (∃ hp : p ≠ [], p.getLast hp = x) ∧
        p.length - 1 ≤ (s + 1) * ρ := by
  obtain ⟨y₁, hy₁, y₂, hy₂, hyne, hy₁n, hy₂n⟩ := two_le_crossHorizCount_iff.mp hh
  have hsat : IsSatHoriz ρ S ξcur x.2 := ⟨x.1, hxS, hh⟩
  have hy₁x : y₁ ≠ x := fun h ↦ hprev (h ▸ hy₁)
  have hy₂x : y₂ ≠ x := fun h ↦ hprev (h ▸ hy₂)
  have hy₁n' := mem_crossHorizNhd.mp hy₁n
  have hy₂n' := mem_crossHorizNhd.mp hy₂n
  have extend_with_black : ∀ y b, y ∈ ξcur → y ∉ ξ₀ → b ∈ ξ₀ → b ≠ y →
      y.2 = x.2 → b.2 = x.2 → |y.1 - x.1| ≤ (ρ : ℤ) → |b.1 - x.1| ≤ (ρ : ℤ) →
      ∃ x₀ isHoriz p, PreTransPath ρ S ξcur ξ₀ x₀ isHoriz p ∧
        (∃ hp : p ≠ [], p.getLast hp = x) ∧ p.length - 1 ≤ (s + 1) * ρ := by
    intro y b hy hy0 hb hby hy2 hb2 hyd hbd
    obtain ⟨x₀, isHoriz, p, hp, ⟨_, hlast⟩, hlen⟩ := hih y hy hy0
    have hpm := hp.mono hsub
    have hd : |b.1 - y.1| ≤ (2 * ρ : ℤ) := by rw [abs_le] at hyd hbd ⊢; omega
    have hpp := preTransPath_append_horiz hpm hlast hy2 (fun h ↦ hprev (h ▸ hy)) (hy2.symm ▸ hsat)
      (Or.inl ⟨b, hb, hby, hb2.trans hy2.symm, hd⟩)
    exact ⟨x₀, isHoriz, appendSeg p y x, hpp,
      ⟨appendSeg_ne_nil hpm.ne_nil y x, appendSeg_getLast hpm.ne_nil (Or.inr hy2) hlast⟩,
      appendSeg_horiz_len_le hpm.ne_nil hlen hy2 hyd⟩
  by_cases h1b : y₁ ∈ ξ₀
  · by_cases h2b : y₂ ∈ ξ₀
    · exact False.elim (hblack y₁ hy₁ y₂ hy₂ h1b h2b hyne hy₁n hy₂n)
    · exact extend_with_black y₂ y₁ hy₂ h2b h1b hyne hy₂n'.2 hy₁n'.2 hy₂n'.1 hy₁n'.1
  · by_cases h2b : y₂ ∈ ξ₀
    · exact extend_with_black y₁ y₂ hy₁ h1b h2b hyne.symm hy₁n'.2 hy₂n'.2 hy₁n'.1 hy₂n'.1
    · obtain ⟨x₀₁, ih₁, p₁, hp₁, ⟨_, hlast₁⟩, hlen₁⟩ := hih y₁ hy₁ h1b
      obtain ⟨x₀₂, ih₂, p₂, hp₂, ⟨_, hlast₂⟩, hlen₂⟩ := hih y₂ hy₂ h2b
      have hpm₁ := hp₁.mono hsub
      have hpm₂ := hp₂.mono hsub
      have end_case : ∀ x₀ isH p (hpm : PreTransPath ρ S ξcur ξ₀ x₀ isH p) y,
          p.getLast hpm.ne_nil = y → p.length - 1 ≤ s * ρ →
          y.2 = x.2 → y ≠ x → |y.1 - x.1| ≤ (ρ : ℤ) →
          IsSatVert ρ S ξcur y.1 ∨
            (∃ x₀' isH' p', PreTransPath ρ S ξcur ξ₀ x₀' isH' p' ∧
              (∃ hq : p' ≠ [], p'.getLast hq = x) ∧ p'.length - 1 ≤ (s + 1) * ρ) := by
        intro x₀ isH p hpm y hlast hlen hy2 hyx hyd
        rcases exists_end_sat_axis hpm with ⟨hp_len, hsat_e⟩ | ⟨_, hlast_h | hlast_v⟩
        · cases isH with
          | true =>
            right
            have hpp := preTransPath_append_horiz hpm hlast hy2 hyx (hy2.symm ▸ hsat)
              (Or.inr fun h2 ↦ by omega)
            exact ⟨x₀, true, appendSeg p y x, hpp,
              ⟨appendSeg_ne_nil hpm.ne_nil y x, appendSeg_getLast hpm.ne_nil (Or.inr hy2) hlast⟩,
              appendSeg_horiz_len_le hpm.ne_nil hlen hy2 hyd⟩
          | false => left; simpa [hlast] using hsat_e
        · right
          have hpp := preTransPath_append_horiz hpm hlast hy2 hyx (hy2.symm ▸ hsat)
            (Or.inr fun _ ↦ hlast_h.1)
          exact ⟨x₀, isH, appendSeg p y x, hpp,
            ⟨appendSeg_ne_nil hpm.ne_nil y x, appendSeg_getLast hpm.ne_nil (Or.inr hy2) hlast⟩,
            appendSeg_horiz_len_le hpm.ne_nil hlen hy2 hyd⟩
        · left; simpa [hlast] using hlast_v.2
      rcases end_case x₀₁ ih₁ p₁ hpm₁ y₁ hlast₁ hlen₁ hy₁n'.2 hy₁x hy₁n'.1 with hv1 | hres
      · rcases end_case x₀₂ ih₂ p₂ hpm₂ y₂ hlast₂ hlen₂ hy₂n'.2 hy₂x hy₂n'.1 with hv2 | hres
        · exfalso
          have hxne : y₁.1 ≠ y₂.1 := fun h1 ↦ hyne (Prod.ext h1 (hy₁n'.2.trans hy₂n'.2.symm))
          have hgt := lt_abs.mp (hno.2 y₁.1 y₂.1 hv1 hv2 hxne)
          have h1d := abs_le.mp hy₁n'.1
          have h2d := abs_le.mp hy₂n'.1
          omega
        · exact hres
      · exact hres

/-- Step 1 induction: under `NoCloseParallelSat` at time $t - 1$, every red site occupied by time
$s \le t$ in $0$-boundary dynamics on $S$ has a pre-transmissive unit-step path of length
$\le (s - 1) \rho$ lying entirely in lines saturated by time $s - 1$. -/
private lemma exists_preTransPath_of_mem_crossGrowthOn {ρ t : ℕ} :
    ∀ s, 1 ≤ s → s ≤ t → ∀ {S ξ₀ : Set (ℤ × ℤ)},
      NoCloseParallelSat ρ S (crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ (t - 1)) →
      ∀ x ∈ crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ s, x ∉ ξ₀ →
        ∃ x₀ isHoriz p,
          PreTransPath ρ S (crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ (s - 1)) ξ₀ x₀ isHoriz p ∧
            (∃ hp : p ≠ [], p.getLast hp = x) ∧ p.length - 1 ≤ (s - 1) * ρ := by
  let Z := lineGrowthZeroSet 2 2
  intro s hs1 hst
  induction s with
  | zero => omega
  | succ s ih =>
    intro S ξ₀ hno x hx hx0
    let ξ := crossGrowthOn Z ρ S ξ₀
    cases s with
    | zero =>
      rw [crossGrowthOn_succ, crossGrowthOn_zero] at hx
      obtain ⟨hstep, hxS⟩ := hx
      rw [mem_crossStep] at hstep
      have hcnt := hstep.resolve_left (fun h ↦ hx0 h.1)
      rw [notMem_lineGrowthZeroSet_two_iff] at hcnt
      rcases hcnt with hh | hv
      · obtain ⟨b₁, hb₁, b₂, hb₂, hne, hb₁n, hb₂n⟩ := two_le_crossHorizCount_iff.mp hh
        refine ⟨x, true, [x], ⟨by simp, rfl, ?_, ?_, ?_, ?_⟩, ⟨by simp, rfl⟩, by simp⟩
        · exact ⟨b₁, hb₁.1, b₂, hb₂.1, hne, fun h ↦ hx0 (h ▸ hb₁.1),
            fun h ↦ hx0 (h ▸ hb₂.1), by simp [hb₁n, hb₂n]⟩
        · change IsSatHoriz ρ S (crossGrowthOn Z ρ S ξ₀ 0) x.2
          rw [crossGrowthOn_zero]; exact ⟨x.1, hxS, hh⟩
        · intro k hk; simp at hk
        · intro i _ h2; simp at h2
      · obtain ⟨b₁, hb₁, b₂, hb₂, hne, hb₁n, hb₂n⟩ := two_le_crossVertCount_iff.mp hv
        refine ⟨x, false, [x], ⟨by simp, rfl, ?_, ?_, ?_, ?_⟩, ⟨by simp, rfl⟩, by simp⟩
        · exact ⟨b₁, hb₁.1, b₂, hb₂.1, hne, fun h ↦ hx0 (h ▸ hb₁.1),
            fun h ↦ hx0 (h ▸ hb₂.1), by simp [hb₁n, hb₂n]⟩
        · change IsSatVert ρ S (crossGrowthOn Z ρ S ξ₀ 0) x.1
          rw [crossGrowthOn_zero]; exact ⟨x.2, hxS, hv⟩
        · intro k hk; simp at hk
        · intro i _ h2; simp at h2
    | succ s =>
      by_cases hprev : x ∈ ξ (s + 1)
      · obtain ⟨x₀, isHoriz, p, hp, hlast, hlen⟩ := ih (by omega) (by omega) hno x hprev hx0
        exact ⟨x₀, isHoriz, p, hp.mono (crossGrowthOn_mono_time Z ρ S ξ₀ (Nat.le_succ s)), hlast,
          hlen.trans (Nat.mul_le_mul_right ρ (by omega))⟩
      · have hx' := hx
        rw [crossGrowthOn_succ] at hx'
        obtain ⟨hstep, hxS⟩ := hx'
        rw [mem_crossStep] at hstep
        have hcnt := hstep.resolve_left hprev
        rw [notMem_lineGrowthZeroSet_two_iff] at hcnt
        have hno_s : NoCloseParallelSat ρ S (ξ (s + 1)) :=
          hno.anti (crossGrowthOn_mono_time Z ρ S ξ₀ (by omega))
        rcases hcnt with hh | hv
        · refine preTransPath_step_horiz (crossGrowthOn_mono_time Z ρ S ξ₀ (Nat.le_succ s)) hno_s
            (fun y hy hy0 ↦ ih (by omega) (by omega) hno y hy hy0) ?_ hxS hprev hh
          intro y₁ hy₁ y₂ hy₂ h1b h2b hyne hy₁n hy₂n
          have hx1 : x ∈ ξ 1 := by
            rw [show ξ 1 = crossGrowthOn Z ρ S ξ₀ 1 from rfl,
              crossGrowthOn_succ, crossGrowthOn_zero]
            exact ⟨mem_crossStep.mpr (Or.inr ((notMem_lineGrowthZeroSet_two_iff _ _).mpr
              (Or.inl (two_le_crossHorizCount_iff.mpr
                ⟨y₁, ⟨h1b, crossGrowthOn_subset Z ρ S ξ₀ _ hy₁⟩,
                 y₂, ⟨h2b, crossGrowthOn_subset Z ρ S ξ₀ _ hy₂⟩, hyne, hy₁n, hy₂n⟩)))), hxS⟩
          exact hprev (crossGrowthOn_mono_time Z ρ S ξ₀ (by omega : 1 ≤ s + 1) hx1)
        · have hsw := crossGrowthOn_swap_image (preimage_swap_lineGrowthZeroSet_symm 2) ρ S ξ₀
          have hno_sw : NoCloseParallelSat ρ (Prod.swap '' S)
              (crossGrowthOn Z ρ (Prod.swap '' S) (Prod.swap '' ξ₀) (t - 1)) := by
            rw [hsw]; exact (noCloseParallelSat_swap_image ρ S _).mpr hno
          have hh_sw : 2 ≤ crossHorizCount ρ x.swap
              (crossGrowthOn Z ρ (Prod.swap '' S) (Prod.swap '' ξ₀) (s + 1)) := by
            rw [hsw, crossHorizCount_swap_image]; exact hv
          have hprev_sw :
              x.swap ∉ crossGrowthOn Z ρ (Prod.swap '' S) (Prod.swap '' ξ₀) (s + 1) := by
            rw [hsw]; rintro ⟨y, hy, hyx⟩
            have : y = x := Prod.swap_injective hyx
            exact hprev (this ▸ hy)
          obtain ⟨x₀, isH, p, hp, ⟨hpne, hlast⟩, hlen⟩ := preTransPath_step_horiz
            (crossGrowthOn_mono_time Z ρ (Prod.swap '' S) (Prod.swap '' ξ₀) (Nat.le_succ s))
            (hno_sw.anti (crossGrowthOn_mono_time Z ρ _ _ (by omega)))
            (fun y hy hy0 ↦ ih (by omega) (by omega) hno_sw y hy hy0)
            (fun y₁ hy₁ y₂ hy₂ h1b h2b hyne hy₁n hy₂n ↦ by
              have hx1 : x.swap ∈ crossGrowthOn Z ρ (Prod.swap '' S) (Prod.swap '' ξ₀) 1 := by
                rw [crossGrowthOn_succ, crossGrowthOn_zero]
                exact ⟨mem_crossStep.mpr (Or.inr ((notMem_lineGrowthZeroSet_two_iff _ _).mpr
                  (Or.inl (two_le_crossHorizCount_iff.mpr
                    ⟨y₁, ⟨h1b, crossGrowthOn_subset Z ρ _ _ _ hy₁⟩,
                     y₂, ⟨h2b, crossGrowthOn_subset Z ρ _ _ _ hy₂⟩, hyne, hy₁n, hy₂n⟩)))),
                  ⟨x, hxS, rfl⟩⟩
              exact hprev_sw (crossGrowthOn_mono_time Z ρ _ _ (by omega : 1 ≤ s + 1) hx1))
            ⟨x, hxS, rfl⟩ hprev_sw hh_sw
          have hps := hp.swap
          rw [hsw] at hps
          simp only [Set.image_image, Prod.swap_swap, Set.image_id'] at hps
          refine ⟨x₀.swap, !isH, p.map Prod.swap, hps, ⟨by simp [hpne], ?_⟩, by simpa using hlen⟩
          rw [List.getLast_map, hlast, Prod.swap_swap]

/-- A transmissive unit-step path `p` with pairwise distinct black sites (`b₁, b₂` at `p.head`
and `turnB i` at each turn `i`), all lying on saturated lines of `(S, A)`. -/
def IsTransmissivePath (ρ : ℕ) (S A ξ₀ : Set (ℤ × ℤ)) (p : List (ℤ × ℤ))
    (b₁ b₂ : ℤ × ℤ) (turnB : ℕ → ℤ × ℤ) : Prop :=
  ∃ hp : p ≠ [],
    IsUnitPathOnSat ρ S A p ∧
    HasNoReversal p ∧
    b₁ ∈ ξ₀ ∧ b₂ ∈ ξ₀ ∧ b₁ ≠ b₂ ∧
    b₁ ∈ crossNhd ρ (p.head hp) ∧ b₂ ∈ crossNhd ρ (p.head hp) ∧
    OnSatLine ρ S A b₁ ∧ OnSatLine ρ S A b₂ ∧
    (∀ i, IsTurnAt p i →
      turnB i ∈ ξ₀ ∧ (∀ hi : i < p.length, turnB i ∈ crossNhd (2 * ρ) (p[i]'hi)) ∧
        OnSatLine ρ S A (turnB i) ∧ turnB i ≠ b₁ ∧ turnB i ≠ b₂) ∧
    (∀ i j, i < j → IsTurnAt p i → IsTurnAt p j → turnB i ≠ turnB j)

theorem isTransmissivePath_def (ρ : ℕ) (S A ξ₀ : Set (ℤ × ℤ)) (p : List (ℤ × ℤ))
    (b₁ b₂ : ℤ × ℤ) (turnB : ℕ → ℤ × ℤ) :
    IsTransmissivePath ρ S A ξ₀ p b₁ b₂ turnB ↔
      ∃ hp : p ≠ [],
        IsUnitPathOnSat ρ S A p ∧
        HasNoReversal p ∧
        b₁ ∈ ξ₀ ∧ b₂ ∈ ξ₀ ∧ b₁ ≠ b₂ ∧
        b₁ ∈ crossNhd ρ (p.head hp) ∧ b₂ ∈ crossNhd ρ (p.head hp) ∧
        OnSatLine ρ S A b₁ ∧ OnSatLine ρ S A b₂ ∧
        (∀ i, IsTurnAt p i →
          turnB i ∈ ξ₀ ∧ (∀ hi : i < p.length, turnB i ∈ crossNhd (2 * ρ) (p[i]'hi)) ∧
            OnSatLine ρ S A (turnB i) ∧ turnB i ≠ b₁ ∧ turnB i ≠ b₂) ∧
        (∀ i j, i < j → IsTurnAt p i → IsTurnAt p j → turnB i ≠ turnB j) :=
  Iff.rfl

private lemma splice_preTransPath {ρ : ℕ} {S A ξ₀ : Set (ℤ × ℤ)} {x₀ x : ℤ × ℤ} {isHoriz : Bool}
    {p : List (ℤ × ℤ)} (hp : PreTransPath ρ S A ξ₀ x₀ isHoriz p) (hlast : p.getLast hp.ne_nil = x)
    {i j : ℕ} (hij : i < j) (hj : j < p.length) (heq : p[i] = p[j])
    (hallow : i = 0 ∨ IsTurnAt p i ∨ IsTurnAt p j ∨ j = i + 2) :
    ∃ q : List (ℤ × ℤ), PreTransPath ρ S A ξ₀ x₀ isHoriz q ∧
      (∃ hq : q ≠ [], q.getLast hq = x) ∧ q.length < p.length := by
  let q := p.take (i + 1) ++ p.drop (j + 1)
  have hq_len : q.length = p.length - (j - i) := by
    simp only [q, List.length_append, List.length_take, List.length_drop]; omega
  have hq_pos : 0 < q.length := by omega
  have hq_ne : q ≠ [] := List.ne_nil_of_length_pos hq_pos
  have hget_l : ∀ k (hk : k ≤ i) (hkq : k < q.length), q[k] = p[k] := fun k hk _ ↦ by
    have hlt : k < (p.take (i + 1)).length := by simp; omega
    simp only [q, List.getElem_append_left hlt, List.getElem_take]
  have hget_r : ∀ k (hk : i < k) (hkq : k < q.length), q[k] = p[k + (j - i)] := fun k hk _ ↦ by
    have hge : (p.take (i + 1)).length ≤ k := by simp; omega
    have hsub : j + 1 + (k - (p.take (i + 1)).length) = k + (j - i) := by simp; omega
    simp only [q, List.getElem_append_right hge, List.getElem_drop, hsub]
  have hq_head : q.head hq_ne = x₀ := by
    rw [List.head_eq_getElem_zero, hget_l 0 (Nat.zero_le i) hq_pos,
      ← List.head_eq_getElem_zero hp.ne_nil, hp.head_eq]
  have hq_last : q.getLast hq_ne = x := by
    rw [List.getLast_eq_getElem]
    by_cases hjend : j + 1 = p.length
    · have hql : q.length - 1 = i := by omega
      rw [show q[q.length - 1] = q[i] by congr 1, hget_l i le_rfl (by omega), heq,
        ← hlast, List.getLast_eq_getElem]; congr 1; omega
    · rw [hget_r (q.length - 1) (by omega) (by omega), ← hlast, List.getLast_eq_getElem]
      congr 1; omega
  refine ⟨q, ⟨hq_ne, hq_head, hp.init_black, hp.init_sat, ?_, ?_⟩, ⟨hq_ne, hq_last⟩, by omega⟩
  · intro k hk
    by_cases hki : k + 1 ≤ i
    · rw [hget_l k (by omega) (by omega), hget_l (k + 1) hki hk]; exact hp.unit_sat k (by omega)
    · by_cases hkeq : k = i
      · subst hkeq
        rw [hget_l k le_rfl (by omega), hget_r (k + 1) (by omega) hk, heq]
        simpa [show k + 1 + (j - k) = j + 1 by omega] using hp.unit_sat j (by omega)
      · rw [hget_r k (by omega) (by omega), hget_r (k + 1) (by omega) hk]
        simpa [show k + 1 + (j - i) = k + (j - i) + 1 by omega] using
          hp.unit_sat (k + (j - i)) (by omega)
  · intro k h1 h2 hturn
    by_cases hki : k < i
    · have hturn' : IsTurnAt p k := by
        rcases hturn with ⟨_, _, htr⟩
        refine ⟨h1, by omega, ?_⟩
        simpa [hget_l (k - 1) (by omega) (by omega), hget_l k (by omega) (by omega),
          hget_l (k + 1) (by omega) h2] using htr
      simpa [hget_l k (by omega) (by omega), hget_l (k + 1) (by omega) h2] using
        hp.turn_black k h1 (by omega) hturn'
    · by_cases hkeq : k = i
      · subst hkeq
        have hj1 : j + 1 < p.length := by omega
        have hqk : q[k] = p[j] := (hget_l k le_rfl (by omega)).trans heq
        have hqk1 : q[k + 1] = p[j + 1] := by rw [hget_r (k + 1) (by omega) h2]; congr 1; omega
        rw [hqk, hqk1]
        rcases hallow with h0 | hti | htj | hj2
        · omega
        · obtain ⟨b, hbξ, hbv, hbout⟩ := hp.turn_black k h1 (by omega) hti
          rcases hturn with ⟨_, _, ⟨hh_in, hv_out⟩ | ⟨hv_in, hh_out⟩⟩
          · rw [hget_l (k - 1) (by omega) (by omega), hget_l k le_rfl (by omega)] at hh_in
            rw [hqk, hqk1] at hv_out
            have hki_v : StepVert p[k] p[k + 1] := by
              rcases hti with ⟨_, _, ⟨_, hv⟩ | ⟨hv, _⟩⟩
              · exact hv
              · exact False.elim (not_stepHoriz_and_stepVert hh_in hv)
            rcases hbout with ⟨_, hb1, hbd⟩ | ⟨hh, _, _⟩
            · exact ⟨b, hbξ, heq ▸ hbv, Or.inl ⟨hv_out, heq ▸ hb1, heq ▸ hbd⟩⟩
            · exact False.elim (not_stepHoriz_and_stepVert hh hki_v)
          · rw [hget_l (k - 1) (by omega) (by omega), hget_l k le_rfl (by omega)] at hv_in
            rw [hqk, hqk1] at hh_out
            have hki_h : StepHoriz p[k] p[k + 1] := by
              rcases hti with ⟨_, _, ⟨hh, _⟩ | ⟨_, hh⟩⟩
              · exact False.elim (not_stepHoriz_and_stepVert hh hv_in)
              · exact hh
            rcases hbout with ⟨hv, _, _⟩ | ⟨_, hb2, hbd⟩
            · exact False.elim (not_stepHoriz_and_stepVert hki_h hv)
            · exact ⟨b, hbξ, heq ▸ hbv, Or.inr ⟨hh_out, heq ▸ hb2, heq ▸ hbd⟩⟩
        · exact hp.turn_black j (by omega) hj1 htj
        · rcases hp.unit_sat k (by omega) with ⟨hkh, _⟩ | ⟨hkv, _⟩
          · have hrev : StepHoriz p[k + 1] p[j] := by
              rw [stepHoriz_def] at hkh ⊢; rw [← heq, abs_sub_comm]; exact ⟨hkh.1, hkh.2.symm⟩
            rcases hturn with ⟨_, _, ⟨hh_in, hv_out⟩ | ⟨hv_in, hh_out⟩⟩
            · rw [hget_l (k - 1) (by omega) (by omega), hget_l k le_rfl (by omega)] at hh_in
              rw [hqk, hqk1] at hv_out
              exact hp.turn_black j (by omega) hj1
                ⟨by omega, hj1, Or.inl ⟨by simpa [hj2] using hrev, hv_out⟩⟩
            · rw [hget_l (k - 1) (by omega) (by omega), hget_l k le_rfl (by omega)] at hv_in
              rw [hqk, hqk1] at hh_out
              obtain ⟨b, hbξ, hbv, hbout⟩ :=
                hp.turn_black k h1 (by omega) ⟨h1, by omega, Or.inr ⟨hv_in, hkh⟩⟩
              rcases hbout with ⟨hv, _, _⟩ | ⟨_, hb2, hbd⟩
              · exact False.elim (not_stepHoriz_and_stepVert hkh hv)
              · exact ⟨b, hbξ, heq ▸ hbv, Or.inr ⟨hh_out, heq ▸ hb2, heq ▸ hbd⟩⟩
          · have hrev : StepVert p[k + 1] p[j] := by
              rw [stepVert_def] at hkv ⊢; rw [← heq, abs_sub_comm]; exact ⟨hkv.1.symm, hkv.2⟩
            rcases hturn with ⟨_, _, ⟨hh_in, hv_out⟩ | ⟨hv_in, hh_out⟩⟩
            · rw [hget_l (k - 1) (by omega) (by omega), hget_l k le_rfl (by omega)] at hh_in
              rw [hqk, hqk1] at hv_out
              obtain ⟨b, hbξ, hbv, hbout⟩ :=
                hp.turn_black k h1 (by omega) ⟨h1, by omega, Or.inl ⟨hh_in, hkv⟩⟩
              rcases hbout with ⟨_, hb1, hbd⟩ | ⟨hh, _, _⟩
              · exact ⟨b, hbξ, heq ▸ hbv, Or.inl ⟨hv_out, heq ▸ hb1, heq ▸ hbd⟩⟩
              · exact False.elim (not_stepHoriz_and_stepVert hh hkv)
            · rw [hget_l (k - 1) (by omega) (by omega), hget_l k le_rfl (by omega)] at hv_in
              rw [hqk, hqk1] at hh_out
              exact hp.turn_black j (by omega) hj1
                ⟨by omega, hj1, Or.inr ⟨by simpa [hj2] using hrev, hh_out⟩⟩
      · have hkm : q[k - 1] = p[k + (j - i) - 1] := by
          by_cases hkm_eq : k - 1 = i
          · have h1' : q[k - 1]'(by omega) = p[i]'(by omega) := by
              rw [hget_l (k - 1) (by omega) (by omega)]; congr 1
            rw [h1', heq]; congr 1; omega
          · rw [hget_r (k - 1) (by omega) (by omega)]; congr 1; omega
        have hqk := hget_r k (by omega) (by omega)
        have hqk1 : q[k + 1] = p[k + (j - i) + 1] := by
          rw [hget_r (k + 1) (by omega) h2]; congr 1; omega
        have hturn' : IsTurnAt p (k + (j - i)) := by
          rcases hturn with ⟨_, _, htr⟩
          refine ⟨by omega, by omega, ?_⟩
          simpa [hkm, hqk, hqk1] using htr
        simpa [hqk, hqk1] using hp.turn_black (k + (j - i)) (by omega) (by omega) hturn'

private lemma unit_path_dist_le_index {ρ : ℕ} {S A : Set (ℤ × ℤ)} {p : List (ℤ × ℤ)}
    (hu : IsUnitPathOnSat ρ S A p) {k : ℕ} (hk : k < p.length) :
    (p[k].1 - p[0].1).natAbs + (p[k].2 - p[0].2).natAbs ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep := hu.step_unit hk
    rw [isUnitStep_def, stepHoriz_def, stepVert_def] at hstep
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (p[k + 1].1 - p[k].1).natAbs = 1 :=
        Int.natAbs_eq_iff.mpr (eq_or_eq_neg_of_abs_eq h1)
      have htri : (p[k + 1].1 - p[0].1).natAbs ≤
          (p[k + 1].1 - p[k].1).natAbs + (p[k].1 - p[0].1).natAbs := by
        simpa using Int.natAbs_add_le (p[k + 1].1 - p[k].1) (p[k].1 - p[0].1)
      rw [h2]; omega
    · have h2' : (p[k + 1].2 - p[k].2).natAbs = 1 :=
        Int.natAbs_eq_iff.mpr (eq_or_eq_neg_of_abs_eq h2)
      have htri : (p[k + 1].2 - p[0].2).natAbs ≤
          (p[k + 1].2 - p[k].2).natAbs + (p[k].2 - p[0].2).natAbs := by
        simpa using Int.natAbs_add_le (p[k + 1].2 - p[k].2) (p[k].2 - p[0].2)
      rw [h1]; omega

private lemma prefix_replace_horiz {ρ : ℕ} {S A ξ₀ : Set (ℤ × ℤ)} {x₀ x : ℤ × ℤ}
    {p : List (ℤ × ℤ)} (hp : PreTransPath ρ S A ξ₀ x₀ true p) (hlast : p.getLast hp.ne_nil = x)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 < p.length) (hy : p[i].2 = x₀.2)
    (hvin : StepVert (p[i - 1]'(by omega)) (p[i]'(by omega)))
    (hhout : StepHoriz (p[i]'(by omega)) (p[i + 1]'h2)) :
    ∃ q : List (ℤ × ℤ), PreTransPath ρ S A ξ₀ x₀ true q ∧
      (∃ hq : q ≠ [], q.getLast hq = x) ∧ q.length < p.length := by
  have hdist_prev := unit_path_dist_le_index hp.unit_sat (k := i - 1) (by omega)
  have hp0 : p[0]'(by omega) = x₀ := by rw [← List.head_eq_getElem_zero hp.ne_nil, hp.head_eq]
  rw [hp0] at hdist_prev
  rw [stepVert_def] at hvin
  have hdist_i : (p[i].1 - x₀.1).natAbs < i := by
    have h2' : (p[i - 1].2 - x₀.2).natAbs = 1 := by
      have : p[i - 1].2 - x₀.2 = -(p[i].2 - p[i - 1].2) := by omega
      rw [this, Int.natAbs_neg]
      exact Int.natAbs_eq_iff.mpr (eq_or_eq_neg_of_abs_eq hvin.2)
    have h1' : (p[i].1 - x₀.1).natAbs = (p[i - 1].1 - x₀.1).natAbs := by rw [hvin.1]
    omega
  let s := straightSeg x₀ (p[i]'(by omega))
  have hs_len : s.length = (p[i].1 - x₀.1).natAbs + 1 := by
    simpa [hy] using straightSeg_length (u := x₀) (v := p[i]) (Or.inr hy.symm)
  have hs_le_i : s.length ≤ i := by omega
  let q := s ++ p.drop (i + 1)
  have hq_len : q.length = s.length + (p.length - (i + 1)) := by simp [q]
  have hq_lt : q.length < p.length := by omega
  have hq_ne : q ≠ [] := by simp [q, s, straightSeg_ne_nil]
  have hget_s : ∀ k (hk : k < s.length), q[k]'(by omega) = s[k] :=
    fun k hk ↦ List.getElem_append_left hk
  have hget_p : ∀ k (hk : s.length ≤ k) (hkq : k < q.length),
      q[k]'hkq = p[k + (i + 1 - s.length)]'(by omega) := fun k hk _ ↦ by
    simp only [q, List.getElem_append_right hk, List.getElem_drop]; congr 1; omega
  have hs_last : s[s.length - 1]'(by omega) = p[i]'(by omega) := by
    rw [← List.getLast_eq_getElem (straightSeg_ne_nil _ _)]
    exact straightSeg_getLast (Or.inr hy.symm)
  have hq_head : q.head hq_ne = x₀ := by
    rw [List.head_eq_getElem_zero, hget_s 0 (by omega),
      ← List.head_eq_getElem_zero (straightSeg_ne_nil _ _), straightSeg_head]
  have hq_last : q.getLast hq_ne = x := by
    rw [List.getLast_eq_getElem, hget_p (q.length - 1) (by omega) (by omega),
      ← hlast, List.getLast_eq_getElem]; congr 1; omega
  have hsat0 : IsSatHoriz ρ S A x₀.2 := by simpa using hp.init_sat
  refine ⟨q, ⟨hq_ne, hq_head, hp.init_black, hp.init_sat, ?_, ?_⟩, ⟨hq_ne, hq_last⟩, hq_lt⟩
  · intro k hk
    by_cases hks : k + 1 < s.length
    · rw [hget_s k (by omega), hget_s (k + 1) hks]
      left; refine ⟨straightSeg_stepHoriz hy.symm hks, ?_⟩
      rw [straightSeg_getElem_horiz hy.symm (by dsimp only [s] at hks; omega)]; exact hsat0
    · by_cases hkeq : k + 1 = s.length
      · have hqk : q[k]'(by omega) = p[i]'(by omega) := by
          rw [hget_s k (by omega), ← hs_last]; congr 1; omega
        have hqk1 : q[k + 1]'hk = p[i + 1]'h2 := by
          rw [hget_p (k + 1) (by omega) hk]; congr 1; omega
        rw [hqk, hqk1]; exact hp.unit_sat i h2
      · rw [hget_p k (by omega) (by omega), hget_p (k + 1) (by omega) hk]
        simpa [show k + 1 + (i + 1 - s.length) = k + (i + 1 - s.length) + 1 by omega] using
          hp.unit_sat (k + (i + 1 - s.length)) (by omega)
  · intro k hk1 hk2 hturn
    by_cases hks : k + 1 < s.length
    · exfalso
      have hs1 : StepHoriz (s[k - 1]'(by omega)) (s[k]'(by omega)) := by
        simpa [show k - 1 + 1 = k by omega] using
          straightSeg_stepHoriz hy.symm (k := k - 1) (by dsimp only [s] at hks; omega)
      have hs2 := straightSeg_stepHoriz hy.symm (k := k) hks
      rcases hturn with ⟨_, _, ⟨_, hv⟩ | ⟨hv, _⟩⟩
      · rw [hget_s k (by omega), hget_s (k + 1) hks] at hv
        exact not_stepHoriz_and_stepVert hs2 hv
      · rw [hget_s (k - 1) (by omega), hget_s k (by omega)] at hv
        exact not_stepHoriz_and_stepVert hs1 hv
    · by_cases hkeq : k + 1 = s.length
      · exfalso
        have hs1 : StepHoriz (s[k - 1]'(by omega)) (s[k]'(by omega)) := by
          simpa [show k - 1 + 1 = k by omega] using
            straightSeg_stepHoriz hy.symm (k := k - 1) (by dsimp only [s] at hkeq; omega)
        have hqk : q[k]'(by omega) = p[i]'(by omega) := by
          rw [hget_s k (by omega), ← hs_last]; congr 1; omega
        have hqk1 : q[k + 1]'hk2 = p[i + 1]'h2 := by
          rw [hget_p (k + 1) (by omega) hk2]; congr 1; omega
        rcases hturn with ⟨_, _, ⟨_, hv⟩ | ⟨hv, _⟩⟩
        · rw [hqk, hqk1] at hv; exact not_stepHoriz_and_stepVert hhout hv
        · rw [hget_s (k - 1) (by omega), hget_s k (by omega)] at hv
          exact not_stepHoriz_and_stepVert hs1 hv
      · have hkm : q[k - 1]'(by omega) = p[k + (i + 1 - s.length) - 1]'(by omega) := by
          by_cases hkm_eq : k = s.length
          · have h1' : q[k - 1]'(by omega) = s[s.length - 1]'(by omega) := by
              rw [hget_s (k - 1) (by omega)]; congr 1; omega
            rw [h1', hs_last]; congr 1; omega
          · rw [hget_p (k - 1) (by omega) (by omega)]; congr 1; omega
        have hqk := hget_p k (by omega) (by omega)
        have hqk1 : q[k + 1]'hk2 = p[k + (i + 1 - s.length) + 1]'(by omega) := by
          rw [hget_p (k + 1) (by omega) hk2]; congr 1; omega
        have hturn' : IsTurnAt p (k + (i + 1 - s.length)) := by
          rcases hturn with ⟨_, _, htr⟩
          refine ⟨by omega, by omega, ?_⟩
          simpa [hkm, hqk, hqk1] using htr
        simpa [hqk, hqk1] using hp.turn_black (k + (i + 1 - s.length)) (by omega) (by omega) hturn'

private lemma prefix_replace_vert {ρ : ℕ} {S A ξ₀ : Set (ℤ × ℤ)} {x₀ x : ℤ × ℤ}
    {p : List (ℤ × ℤ)} (hp : PreTransPath ρ S A ξ₀ x₀ false p) (hlast : p.getLast hp.ne_nil = x)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 < p.length) (hx : p[i].1 = x₀.1)
    (hhin : StepHoriz (p[i - 1]'(by omega)) (p[i]'(by omega)))
    (hvout : StepVert (p[i]'(by omega)) (p[i + 1]'h2)) :
    ∃ q : List (ℤ × ℤ), PreTransPath ρ S A ξ₀ x₀ false q ∧
      (∃ hq : q ≠ [], q.getLast hq = x) ∧ q.length < p.length := by
  have hps := hp.swap
  have hlasts : (p.map Prod.swap).getLast hps.ne_nil = x.swap := by rw [List.getLast_map, hlast]
  obtain ⟨q, hq, ⟨hqne, hql⟩, hqlt⟩ := prefix_replace_horiz hps hlasts h1 (by simpa using h2)
    (by simpa using hx) (by simpa [stepVert_swap] using hhin)
    (by simpa [stepHoriz_swap] using hvout)
  have hqs := hq.swap
  simp only [Set.image_image, Prod.swap_swap, Set.image_id', Bool.not_true] at hqs
  refine ⟨q.map Prod.swap, hqs, ⟨by simp [hqne], ?_⟩, by simpa using hqlt⟩
  rw [List.getLast_map, hql, Prod.swap_swap]

private lemma exists_isTransmissivePath_of_preTransPath {ρ : ℕ}
    {S A ξ₀ : Set (ℤ × ℤ)} (hno : NoCloseParallelSat ρ S A) {x₀ x : ℤ × ℤ} {isHoriz : Bool}
    {p₀ : List (ℤ × ℤ)} (hp₀ : PreTransPath ρ S A ξ₀ x₀ isHoriz p₀)
    (hlast₀ : p₀.getLast hp₀.ne_nil = x) :
    ∃ p b₁ b₂ turnB, IsTransmissivePath ρ S A ξ₀ p b₁ b₂ turnB ∧
      (∃ hp : p ≠ [], p.getLast hp = x) ∧ p.length ≤ p₀.length := by
  classical
  let P : ℕ → Prop := fun L ↦ ∃ p, p.length = L ∧ PreTransPath ρ S A ξ₀ x₀ isHoriz p ∧
    ∃ hp : p ≠ [], p.getLast hp = x
  have hex : ∃ L, P L := ⟨p₀.length, p₀, rfl, hp₀, ⟨hp₀.ne_nil, hlast₀⟩⟩
  have hmin_le : Nat.find hex ≤ p₀.length := Nat.find_min' hex ⟨p₀, rfl, hp₀, ⟨hp₀.ne_nil, hlast₀⟩⟩
  obtain ⟨p, hp_len, hp, ⟨_, hlast⟩⟩ := Nat.find_spec hex
  have hminimal : ∀ q, PreTransPath ρ S A ξ₀ x₀ isHoriz q → (∃ hq : q ≠ [], q.getLast hq = x) →
      p.length ≤ q.length := fun q hq hql ↦ by
    rw [hp_len]; exact Nat.find_min' hex ⟨q, rfl, hq, hql⟩
  have hnorev : HasNoReversal p := fun i h1 h2 heq ↦ by
    obtain ⟨q, hq, hql, hqlt⟩ := splice_preTransPath hp hlast (i := i - 1) (j := i + 1)
      (by omega) h2 heq (Or.inr (Or.inr (Or.inr (by omega))))
    exact (not_lt_of_ge (hminimal q hq hql)) hqlt
  have hturn_ne : ∀ i j (hij : i < j) (hj : j < p.length),
      (i = 0 ∨ IsTurnAt p i ∨ IsTurnAt p j) → p[i] ≠ p[j] := fun i j hij hj hal heq ↦ by
    obtain ⟨q, hq, hql, hqlt⟩ := splice_preTransPath hp hlast hij hj heq
      (hal.imp id (fun h ↦ h.imp id Or.inl))
    exact (not_lt_of_ge (hminimal q hq hql)) hqlt
  have hturn_both_sat : ∀ i (ht : IsTurnAt p i) (hi : i < p.length),
      IsSatHoriz ρ S A p[i].2 ∧ IsSatVert ρ S A p[i].1 := by
    intro i ⟨h1, h2, htr⟩ _
    have hs1 := hp.unit_sat (i - 1) (by omega)
    have hs2 := hp.unit_sat i h2
    have hidx : i - 1 + 1 = i := by omega
    rcases htr with ⟨hh, hv⟩ | ⟨hv, hh⟩
    · refine ⟨?_, ?_⟩
      · rcases hs1 with ⟨_, hsh⟩ | ⟨hv1, _⟩
        · exact hh.2.symm ▸ hsh
        · exact False.elim (not_stepHoriz_and_stepVert hh (by simpa [hidx] using hv1))
      · rcases hs2 with ⟨hh2, _⟩ | ⟨_, hsv⟩
        · exact False.elim (not_stepHoriz_and_stepVert hh2 hv)
        · exact hsv
    · refine ⟨?_, ?_⟩
      · rcases hs2 with ⟨_, hsh⟩ | ⟨hv2, _⟩
        · exact hsh
        · exact False.elim (not_stepHoriz_and_stepVert hh hv2)
      · rcases hs1 with ⟨hh1, _⟩ | ⟨_, hsv⟩
        · exact False.elim (not_stepHoriz_and_stepVert (by simpa [hidx] using hh1) hv)
        · exact hv.1.symm ▸ hsv
  obtain ⟨b₁, hb₁ξ, b₂, hb₂ξ, hb12, _, _, hb_arm⟩ := hp.init_black
  let turnB : ℕ → ℤ × ℤ := fun i ↦
    if ht : IsTurnAt p i then Classical.choose (hp.turn_black i ht.1 ht.2.1 ht) else (0, 0)
  have hturnB_spec : ∀ i (ht : IsTurnAt p i),
      turnB i ∈ ξ₀ ∧ turnB i ≠ p[i]'(by have := ht.2.1; omega) ∧
        ((StepVert (p[i]'(by have := ht.2.1; omega)) (p[i + 1]'ht.2.1) ∧
          (turnB i).1 = (p[i]'(by have := ht.2.1; omega)).1 ∧
          |(turnB i).2 - (p[i]'(by have := ht.2.1; omega)).2| ≤ (2 * ρ : ℤ)) ∨
        (StepHoriz (p[i]'(by have := ht.2.1; omega)) (p[i + 1]'ht.2.1) ∧
          (turnB i).2 = (p[i]'(by have := ht.2.1; omega)).2 ∧
          |(turnB i).1 - (p[i]'(by have := ht.2.1; omega)).1| ≤ (2 * ρ : ℤ))) := by
    intro i ht; simp only [turnB, ht, ↓reduceDIte]
    exact Classical.choose_spec (hp.turn_black i ht.1 ht.2.1 ht)
  have hb_onSat : OnSatLine ρ S A b₁ ∧ OnSatLine ρ S A b₂ ∧
      b₁ ∈ crossNhd ρ (p.head hp.ne_nil) ∧ b₂ ∈ crossNhd ρ (p.head hp.ne_nil) := by
    rw [hp.head_eq]
    cases isHoriz with
    | true =>
      simp only [↓reduceIte] at hb_arm
      have hsat0 : IsSatHoriz ρ S A x₀.2 := by simpa using hp.init_sat
      exact ⟨Or.inl ((mem_crossHorizNhd.mp hb_arm.1).2.symm ▸ hsat0),
        Or.inl ((mem_crossHorizNhd.mp hb_arm.2).2.symm ▸ hsat0),
        mem_crossNhd_iff_or.mpr (Or.inl hb_arm.1), mem_crossNhd_iff_or.mpr (Or.inl hb_arm.2)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_arm
      have hsat0 : IsSatVert ρ S A x₀.1 := by simpa using hp.init_sat
      exact ⟨Or.inr ((mem_crossVertNhd.mp hb_arm.1).1.symm ▸ hsat0),
        Or.inr ((mem_crossVertNhd.mp hb_arm.2).1.symm ▸ hsat0),
        mem_crossNhd_iff_or.mpr (Or.inr hb_arm.1), mem_crossNhd_iff_or.mpr (Or.inr hb_arm.2)⟩
  have hturn_ne_init : ∀ i (ht : IsTurnAt p i), turnB i ≠ b₁ ∧ turnB i ≠ b₂ := by
    intro i ht
    have ⟨h1, h2, htr⟩ := ht
    obtain ⟨_, hne_pi, hbout⟩ := hturnB_spec i ht
    obtain ⟨hsatH_i, hsatV_i⟩ := hturn_both_sat i ht (by omega)
    cases isHoriz with
    | true =>
      simp only [↓reduceIte] at hb_arm
      have hsat0 : IsSatHoriz ρ S A x₀.2 := by simpa using hp.init_sat
      have hb1_2 := (mem_crossHorizNhd.mp hb_arm.1).2
      have hb2_2 := (mem_crossHorizNhd.mp hb_arm.2).2
      by_cases hy : p[i].2 = x₀.2
      · rcases hbout with ⟨_, hbx, _⟩ | ⟨hhout, _, _⟩
        · have hby_ne : (turnB i).2 ≠ x₀.2 := fun h2eq ↦ hne_pi (Prod.ext hbx (h2eq.trans hy.symm))
          exact ⟨fun h ↦ hby_ne (h ▸ hb1_2), fun h ↦ hby_ne (h ▸ hb2_2)⟩
        · exfalso
          have hvin : StepVert p[i - 1] p[i] := by
            rcases htr with ⟨_, hv⟩ | ⟨hv, _⟩
            · exact False.elim (not_stepHoriz_and_stepVert hhout hv)
            · exact hv
          obtain ⟨q, hq, hql, hqlt⟩ := prefix_replace_horiz hp hlast h1 h2 hy hvin hhout
          exact (not_lt_of_ge (hminimal q hq hql)) hqlt
      · have hgt := lt_abs.mp (hno.1 p[i].2 x₀.2 hsatH_i hsat0 hy)
        have hdist_tb : |(turnB i).2 - p[i].2| ≤ (2 * ρ : ℤ) := by
          rcases hbout with ⟨_, _, hbd⟩ | ⟨_, hb2, _⟩
          · exact hbd
          · rw [hb2, sub_self, abs_zero]; omega
        rw [abs_le] at hdist_tb
        constructor <;> (intro heq; rw [heq] at hdist_tb; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_arm
      have hsat0 : IsSatVert ρ S A x₀.1 := by simpa using hp.init_sat
      have hb1_1 := (mem_crossVertNhd.mp hb_arm.1).1
      have hb2_1 := (mem_crossVertNhd.mp hb_arm.2).1
      by_cases hx : p[i].1 = x₀.1
      · rcases hbout with ⟨hvout, _, _⟩ | ⟨_, hby, _⟩
        · exfalso
          have hhin : StepHoriz p[i - 1] p[i] := by
            rcases htr with ⟨hh, _⟩ | ⟨_, hh⟩
            · exact hh
            · exact False.elim (not_stepHoriz_and_stepVert hh hvout)
          obtain ⟨q, hq, hql, hqlt⟩ := prefix_replace_vert hp hlast h1 h2 hx hhin hvout
          exact (not_lt_of_ge (hminimal q hq hql)) hqlt
        · have hbx_ne : (turnB i).1 ≠ x₀.1 := fun h1eq ↦ hne_pi (Prod.ext (h1eq.trans hx.symm) hby)
          exact ⟨fun h ↦ hbx_ne (h ▸ hb1_1), fun h ↦ hbx_ne (h ▸ hb2_1)⟩
      · have hgt := lt_abs.mp (hno.2 p[i].1 x₀.1 hsatV_i hsat0 hx)
        have hdist_tb : |(turnB i).1 - p[i].1| ≤ (2 * ρ : ℤ) := by
          rcases hbout with ⟨_, hb1, _⟩ | ⟨_, _, hbd⟩
          · rw [hb1, sub_self, abs_zero]; omega
          · exact hbd
        rw [abs_le] at hdist_tb
        constructor <;> (intro heq; rw [heq] at hdist_tb; omega)
  refine ⟨p, b₁, b₂, turnB, ⟨hp.ne_nil, hp.unit_sat, hnorev, hb₁ξ, hb₂ξ, hb12,
    hb_onSat.2.2.1, hb_onSat.2.2.2, hb_onSat.1, hb_onSat.2.1, ?_, ?_⟩,
    ⟨hp.ne_nil, hlast⟩, hp_len ▸ hmin_le⟩
  · intro i ht
    obtain ⟨hbξ, _, hbout⟩ := hturnB_spec i ht
    obtain ⟨hsatH_i, hsatV_i⟩ := hturn_both_sat i ht (by have := ht.2.1; omega)
    obtain ⟨hne1, hne2⟩ := hturn_ne_init i ht
    refine ⟨hbξ, fun hi ↦ ?_, ?_, hne1, hne2⟩
    · rcases hbout with ⟨_, hb1, hbd⟩ | ⟨_, hb2, hbd⟩
      · exact mem_crossNhd.mpr (Or.inr ⟨hb1, hbd⟩)
      · exact mem_crossNhd.mpr (Or.inl ⟨hbd, hb2⟩)
    · rcases hbout with ⟨_, hb1, _⟩ | ⟨_, hb2, _⟩
      · exact Or.inr (hb1.symm ▸ hsatV_i)
      · exact Or.inl (hb2.symm ▸ hsatH_i)
  · intro i j hij hti htj heq
    have hi : i < p.length := by have := hti.2.1; omega
    have hj : j < p.length := by have := htj.2.1; omega
    have hpne : p[i] ≠ p[j] := hturn_ne i j hij hj (Or.inr (Or.inl hti))
    obtain ⟨hHi, hVi⟩ := hturn_both_sat i hti hi
    obtain ⟨hHj, hVj⟩ := hturn_both_sat j htj hj
    obtain ⟨_, _, hbi⟩ := hturnB_spec i hti
    obtain ⟨_, _, hbj⟩ := hturnB_spec j htj
    have hdi1 : |(turnB i).1 - p[i].1| ≤ (2 * ρ : ℤ) := by
      rcases hbi with ⟨_, hb1, _⟩ | ⟨_, _, hbd⟩
      · rw [hb1, sub_self, abs_zero]; omega
      · exact hbd
    have hdi2 : |(turnB i).2 - p[i].2| ≤ (2 * ρ : ℤ) := by
      rcases hbi with ⟨_, _, hbd⟩ | ⟨_, hb2, _⟩
      · exact hbd
      · rw [hb2, sub_self, abs_zero]; omega
    have hdj1 : |(turnB j).1 - p[j].1| ≤ (2 * ρ : ℤ) := by
      rcases hbj with ⟨_, hb1, _⟩ | ⟨_, _, hbd⟩
      · rw [hb1, sub_self, abs_zero]; omega
      · exact hbd
    have hdj2 : |(turnB j).2 - p[j].2| ≤ (2 * ρ : ℤ) := by
      rcases hbj with ⟨_, _, hbd⟩ | ⟨_, hb2, _⟩
      · exact hbd
      · rw [hb2, sub_self, abs_zero]; omega
    rw [heq] at hdi1 hdi2
    rw [abs_le] at hdi1 hdi2 hdj1 hdj2
    by_cases hx : p[i].1 = p[j].1
    · have hy : p[i].2 ≠ p[j].2 := fun hy ↦ hpne (Prod.ext hx hy)
      have hgt := lt_abs.mp (hno.1 p[i].2 p[j].2 hHi hHj hy); omega
    · have hgt := lt_abs.mp (hno.2 p[i].1 p[j].1 hVi hVj hx); omega

/-- **Step 1**: under `NoCloseParallelSat` at time $t - 1$ for $0$-boundary dynamics on $S$, every
red site $x \in \xi_s^S \setminus \xi_0$ with $1 \le s \le t$ is the endpoint of a transmissive
path of length $\le (s - 1)\rho$ using only lines saturated by time $s - 1$. -/
theorem exists_isTransmissivePath_of_mem_crossGrowthOn {ρ t s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t)
    {S ξ₀ : Set (ℤ × ℤ)}
    (hno : NoCloseParallelSat ρ S (crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ (t - 1)))
    {x : ℤ × ℤ} (hx : x ∈ crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ s) (hx0 : x ∉ ξ₀) :
    ∃ p b₁ b₂ turnB,
      IsTransmissivePath ρ S (crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ (s - 1)) ξ₀
        p b₁ b₂ turnB ∧
      (∃ hp : p ≠ [], p.getLast hp = x) ∧ p.length - 1 ≤ (s - 1) * ρ := by
  obtain ⟨x₀, isHoriz, p₀, hp₀, ⟨_, hlast₀⟩, hlen₀⟩ :=
    exists_preTransPath_of_mem_crossGrowthOn s hs1 hst hno x hx hx0
  have hsub : crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ (s - 1) ⊆
      crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ (t - 1) :=
    crossGrowthOn_mono_time (lineGrowthZeroSet 2 2) ρ S ξ₀ (by omega)
  obtain ⟨p, b₁, b₂, turnB, ht, hl, hle⟩ :=
    exists_isTransmissivePath_of_preTransPath (hno.anti hsub) hp₀ hlast₀
  exact ⟨p, b₁, b₂, turnB, ht, hl, by omega⟩

end TransmissivePaths

/-! ### 3. Small-box inertness and spanning close-black-pair certificate -/

section SmallBoxInertness

/-- Predicate stating that `B` contains two distinct black sites of `ξ₀` on a common horizontal
or vertical line within distance $2\rho$. -/
def HasCloseBlackPair (ρ : ℕ) (B : Finset (ℤ × ℤ)) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ∈ ξ₀ ∧ b₂ ∈ ξ₀ ∧ b₁ ≠ b₂ ∧
    ((b₁.2 = b₂.2 ∧ |b₁.1 - b₂.1| ≤ (2 * ρ : ℤ)) ∨
      (b₁.1 = b₂.1 ∧ |b₁.2 - b₂.2| ≤ (2 * ρ : ℤ)))

theorem hasCloseBlackPair_def (ρ : ℕ) (B : Finset (ℤ × ℤ)) (ξ₀ : Set (ℤ × ℤ)) :
    HasCloseBlackPair ρ B ξ₀ ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ∈ ξ₀ ∧ b₂ ∈ ξ₀ ∧ b₁ ≠ b₂ ∧
        ((b₁.2 = b₂.2 ∧ |b₁.1 - b₂.1| ≤ (2 * ρ : ℤ)) ∨
          (b₁.1 = b₂.1 ∧ |b₁.2 - b₂.2| ≤ (2 * ρ : ℤ))) := Iff.rfl

/-- If the $0$-boundary dynamics for `lineGrowthZeroSet 2 2` on `latticeBox2D n` is not inert at
step $1$, then `latticeBox2D n` contains a close black pair within distance $2\rho$. -/
theorem exists_close_black_pair_of_not_inert_on_latticeBox2D {ρ n : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (h : crossGrowthOn (lineGrowthZeroSet 2 2) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 1 ≠
      ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) :
    HasCloseBlackPair ρ (latticeBox2D n) ξ₀ := by
  have hsub : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) ⊆
      crossGrowthOn (lineGrowthZeroSet 2 2) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 1 := by
    rw [← crossGrowthOn_zero (lineGrowthZeroSet 2 2) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀]
    exact crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le 1)
  have hss : ¬ crossGrowthOn (lineGrowthZeroSet 2 2) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 1 ⊆
      ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) := fun h1 ↦ h (Set.Subset.antisymm h1 hsub)
  rw [Set.not_subset] at hss
  obtain ⟨x, hx1, hx0⟩ := hss
  rw [crossGrowthOn_succ, crossGrowthOn_zero] at hx1
  obtain ⟨hstep, hxB⟩ := hx1
  rw [mem_crossStep] at hstep
  have hcnt := hstep.resolve_left hx0
  rw [notMem_lineGrowthZeroSet_two_iff] at hcnt
  rcases hcnt with hh | hv
  · obtain ⟨b₁, hb₁, b₂, hb₂, hne, hb₁n, hb₂n⟩ := two_le_crossHorizCount_iff.mp hh
    have h1 := mem_crossHorizNhd.mp hb₁n
    have h2 := mem_crossHorizNhd.mp hb₂n
    refine ⟨b₁, hb₁.2, b₂, hb₂.2, hb₁.1, hb₂.1, hne, Or.inl ⟨h1.2.trans h2.2.symm, ?_⟩⟩
    rw [abs_le] at h1 h2 ⊢; omega
  · obtain ⟨b₁, hb₁, b₂, hb₂, hne, hb₁n, hb₂n⟩ := two_le_crossVertCount_iff.mp hv
    have h1 := mem_crossVertNhd.mp hb₁n
    have h2 := mem_crossVertNhd.mp hb₂n
    refine ⟨b₁, hb₁.2, b₂, hb₂.2, hb₁.1, hb₂.1, hne, Or.inr ⟨h1.1.trans h2.1.symm, ?_⟩⟩
    rw [abs_le] at h1 h2 ⊢; omega

/-- If `1 ≤ ρ`, `2 ≤ n`, and `latticeBox2D n` is spanned under $0$-boundary dynamics for
`lineGrowthZeroSet 2 2`, then `latticeBox2D n` contains a close black pair within $2\rho$. -/
theorem exists_close_black_pair_of_isBoxSpanned {ρ n : ℕ} (hρ : 1 ≤ ρ) (hn : 2 ≤ n)
    {ξ₀ : Set (ℤ × ℤ)} (hspan : IsBoxSpanned (lineGrowthZeroSet 2 2) ρ n ξ₀) :
    HasCloseBlackPair ρ (latticeBox2D n) ξ₀ := by
  by_cases hinert :
      crossGrowthOn (lineGrowthZeroSet 2 2) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 1 =
        ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))
  · have hconst : ∀ t, crossGrowthOn (lineGrowthZeroSet 2 2) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t =
        ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) := by
      intro t
      induction t with
      | zero => exact crossGrowthOn_zero _ _ _ _
      | succ t ih =>
        rw [crossGrowthOn_succ, ih]
        simpa [crossGrowthOn_succ, crossGrowthOn_zero] using hinert
    rw [isBoxSpanned_def, crossGrowthOnInf_def] at hspan
    have hmem : ∀ x ∈ latticeBox2D n, x ∈ ξ₀ := fun x hx ↦ by
      have hx' : x ∈ ⋃ t, crossGrowthOn (lineGrowthZeroSet 2 2) ρ
          (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t := hspan.symm ▸ Finset.mem_coe.mpr hx
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx'
      rw [hconst t] at ht; exact ht.1
    have h0B : ((0 : ℤ), (0 : ℤ)) ∈ latticeBox2D n := by rw [mem_latticeBox2D]; omega
    have h1B : ((1 : ℤ), (0 : ℤ)) ∈ latticeBox2D n := by rw [mem_latticeBox2D]; omega
    refine ⟨(0, 0), h0B, (1, 0), h1B, hmem _ h0B, hmem _ h1B, by decide, Or.inl ⟨rfl, ?_⟩⟩
    rw [zero_sub, abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ 1)]; omega
  · exact exists_close_black_pair_of_not_inert_on_latticeBox2D hinert

end SmallBoxInertness

end Papers.arxiv_2305_04378

