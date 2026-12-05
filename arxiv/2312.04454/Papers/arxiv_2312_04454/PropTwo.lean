module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.PropTwoKronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic

/-!
# Proposition 2: Uniform Dominance for Shifted Sine Sums (Section 6)

Formalization of repaired Proposition 2 (`prop2`, `main.tex:541-560`) from Section 6 of Benjamin
Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`), proved under
standard Lean axioms via quantitative Fejér-kernel Kronecker approximation over a maximal-rank
relation subsequence (`PropTwoKronecker`) and the discrete Parseval identity
(`prop2ClusterPoly_parseval`).

## Main declarations

- `prop2`: repaired Proposition 2 (`main.tex:541-560`), establishing a uniform constant `κ > 0`
  and infinite subset `𝓝' ⊆ 𝓝` on which `sup_{γ ∈ [0, 2π]} (|a(γ) + s₁(γ)| - |a(γ) - s₂(γ)|) ≥ κ`.

## Source correspondence

- `main.tex:541-560`: statement of Proposition 2.
- `main.tex:680-695`: discrete Parseval pairing at `γ_r = 2πr / D`.

## Formalization Notes

- Discrepancy 2 in `README.md#formalization-notes`: `main.tex:555` writes `γ_N ∈ [0, 1]` instead of
  `γ_N ∈ [0, 2π]`
  and `main.tex:543` omits the modulo-`D` endpoint `ε_0 = 0`; `prop2` states `[0, 2π]` and
  modulo-`D` antisymmetry `ε m = -ε ((D - m) % D)`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Complex Real Set Finset Filter

public section

/-- Repaired Proposition 2 (`main.tex:541-560`): for every infinite set `𝓝 ⊆ ℕ`, even `D ≥ 2`,
`C > 0`, nonzero `ℤ/Dℤ`-antisymmetric sequence `ε : ℕ → ℤ` in `{-1, 0, 1}` satisfying
`ε m = -ε ((D - m) % D)`, and families `s₁, s₂` of sine-difference polynomials of length at most
`C` with positive shifts `p₁, p₂` satisfying `|m| ≥ |m - p_j D|` that do not vanish
simultaneously on `𝓝`, there exist `κ > 0`, an infinite subset `𝓝' ⊆ 𝓝`, and points
`γ_N ∈ [0, 2π]` such that `|a(γ_N) + s₁(γ_N)| ≥ |a(γ_N) - s₂(γ_N)| + κ`. -/
theorem prop2 {𝓝 : Set ℕ} (h𝓝 : 𝓝.Infinite) {D C : ℕ} (hEven : Even D) (hD : 2 ≤ D)
    {ε : ℕ → ℤ} (hmem : ∀ m < D, ε m ∈ ({-1, 0, 1} : Set ℤ))
    (hne : ∃ m < D, ε m ≠ 0) (hsymm : ∀ m < D, ε m = -ε ((D - m) % D))
    {Λ₁ Λ₂ : ℕ → Finset ℕ} {p₁ p₂ : ℕ → ℕ → ℕ}
    (hcard₁ : ∀ N ∈ 𝓝, (Λ₁ N).card ≤ C) (hcard₂ : ∀ N ∈ 𝓝, (Λ₂ N).card ≤ C)
    (hpos₁ : ∀ N ∈ 𝓝, ∀ m ∈ Λ₁ N, 0 < m ∧ 0 < p₁ N m ∧ |(m : ℤ)| ≥ |(m : ℤ) - (p₁ N m : ℤ) * D|)
    (hpos₂ : ∀ N ∈ 𝓝, ∀ m ∈ Λ₂ N, 0 < m ∧ 0 < p₂ N m ∧ |(m : ℤ)| ≥ |(m : ℤ) - (p₂ N m : ℤ) * D|)
    (hnotboth : ∀ N ∈ 𝓝, (∃ t : ℝ, prop2ShiftSine D ε (Λ₁ N) (p₁ N) t ≠ 0) ∨
      (∃ t : ℝ, prop2ShiftSine D ε (Λ₂ N) (p₂ N) t ≠ 0)) :
    ∃ κ > (0 : ℝ), ∃ 𝓝' ⊆ 𝓝, 𝓝'.Infinite ∧ ∀ N ∈ 𝓝', ∃ γ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |prop2BaseSine D ε γ + prop2ShiftSine D ε (Λ₁ N) (p₁ N) γ| ≥
        |prop2BaseSine D ε γ - prop2ShiftSine D ε (Λ₂ N) (p₂ N) γ| + κ := by
  classical
  have hDpos : 0 < D := by omega
  have hε_mod : ∀ m, ε (m % D) ∈ ({-1, 0, 1} : Set ℤ) := fun m ↦ hmem (m % D) (Nat.mod_lt m hDpos)
  have hε_Icc_symm : ∀ m ∈ Finset.Icc 1 (D / 2), ε m = -ε (D - m) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    have hs := hsymm m (by omega)
    rwa [Nat.mod_eq_of_lt (by omega : D - m < D)] at hs
  have hε_zero : ε 0 = 0 := by
    have hs := hsymm 0 hDpos; simp only [Nat.sub_zero, Nat.mod_self] at hs; omega
  have hε_half : ε (D / 2) = 0 := by
    rcases hEven with ⟨M, hDM⟩
    have hs := hsymm M (by omega)
    have hD2 : D - M = M := by omega
    rw [hD2, Nat.mod_eq_of_lt (by omega : M < D)] at hs
    rw [show D / 2 = M by omega]; omega
  by_contra! hcontra
  have happrox : ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N ∈ 𝓝, N₀ ≤ N →
      ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |prop2BaseSine D ε t + prop2ShiftSine D ε (Λ₁ N) (p₁ N) t| <
          |prop2BaseSine D ε t - prop2ShiftSine D ε (Λ₂ N) (p₂ N) t| + 1 / (k : ℝ) := by
    intro k hk
    by_contra! hno
    have hS : {N ∈ 𝓝 | ∃ γ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |prop2BaseSine D ε γ - prop2ShiftSine D ε (Λ₂ N) (p₂ N) γ| + 1 / (k : ℝ) ≤
          |prop2BaseSine D ε γ + prop2ShiftSine D ε (Λ₁ N) (p₁ N) γ|}.Infinite := by
      rw [Set.infinite_iff_exists_gt]; intro M
      rcases hno (M + 1) with ⟨N, hN, hNge, γ, hγ, hγ_ineq⟩
      exact ⟨N, ⟨hN, γ, hγ, hγ_ineq⟩, by omega⟩
    exact (hcontra (1 / (k : ℝ)) (by positivity) _ (Set.sep_subset _ _) hS).elim
      fun N ⟨⟨_, γ, hγ, hγ_ineq⟩, hbad⟩ ↦ by linarith [hbad γ hγ]
  have happrox_all : ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N ∈ 𝓝, N₀ ≤ N → ∀ t : ℝ,
      |prop2BaseSine D ε t + prop2ShiftSine D ε (Λ₁ N) (p₁ N) t| <
        |prop2BaseSine D ε t - prop2ShiftSine D ε (Λ₂ N) (p₂ N) t| + 1 / (k : ℝ) := by
    intro k hk; rcases happrox k hk with ⟨N₀, hN₀⟩; refine ⟨N₀, fun N hN hNge t ↦ ?_⟩
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    let t' : ℝ := t - (m : ℝ) * (2 * Real.pi)
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hm_lo : (m : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
      have hm_hi : t < ((m : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one _)
      exact ⟨by dsimp [t']; linarith, by dsimp [t']; linarith⟩
    have hper_a : prop2BaseSine D ε t = prop2BaseSine D ε t' := by
      simp only [prop2BaseSine_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      rw [show (j : ℝ) * t = (j : ℝ) * t' + ((j * m : ℤ) : ℝ) * (2 * Real.pi) by
        dsimp [t']; push_cast; ring, Real.sin_add_int_mul_two_pi]
    have hper_s : ∀ (Λ : Finset ℕ) (pS : ℕ → ℕ),
        prop2ShiftSine D ε Λ pS t = prop2ShiftSine D ε Λ pS t' := fun Λ pS ↦ by
      simp only [prop2ShiftSine_apply]; refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      have h1 : (j : ℝ) * t = (j : ℝ) * t' + ((j * m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [t']; push_cast; ring
      have h2 : ((j : ℝ) - (pS j : ℝ) * (D : ℝ)) * t =
          ((j : ℝ) - (pS j : ℝ) * (D : ℝ)) * t' +
            ((((j : ℤ) - (pS j : ℤ) * (D : ℤ)) * m : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [t']; push_cast; ring
      have hsin1 : Real.sin ((j : ℝ) * t) = Real.sin ((j : ℝ) * t') := by
        rw [h1, Real.sin_add_int_mul_two_pi]
      have hsin2 : Real.sin (((j : ℝ) - (pS j : ℝ) * (D : ℝ)) * t) =
          Real.sin (((j : ℝ) - (pS j : ℝ) * (D : ℝ)) * t') := by
        rw [h2, Real.sin_add_int_mul_two_pi]
      exact congrArg₂ (· - ·) hsin1 (by simpa using hsin2)
    rw [hper_a, hper_s (Λ₁ N) (p₁ N), hper_s (Λ₂ N) (p₂ N)]
    exact hN₀ N hN hNge t' ht'_mem
  rcases exists_infinite_subset_finset_card_le h𝓝 hcard₁ with
    ⟨𝓝₁, k₁, e₁, h𝓝₁_sub, h𝓝₁_inf, _, he₁⟩
  rcases exists_infinite_subset_finset_card_le h𝓝₁_inf (fun N hN ↦ hcard₂ N (h𝓝₁_sub hN)) with
    ⟨𝓝₂, k₂, e₂, h𝓝₂_sub, h𝓝₂_inf, _, he₂⟩
  have h𝓝₂_sub0 : 𝓝₂ ⊆ 𝓝 := h𝓝₂_sub.trans h𝓝₁_sub
  let sgnOf : ℤ → Fin 3 := fun x ↦ if 0 < x then 0 else if x = 0 then 1 else 2
  let pat : ℕ → (Fin k₁ → Fin D × Fin 3) × (Fin k₂ → Fin D × Fin 3) := fun N ↦
    (fun j ↦ (⟨e₁ N j % D, Nat.mod_lt _ hDpos⟩,
        sgnOf ((e₁ N j : ℤ) - (p₁ N (e₁ N j) : ℤ) * D)),
     fun j ↦ (⟨e₂ N j % D, Nat.mod_lt _ hDpos⟩,
        sgnOf ((e₂ N j : ℤ) - (p₂ N (e₂ N j) : ℤ) * D)))
  rcases exists_infinite_subset_const (F := Finset.univ) h𝓝₂_inf
      (fun _ _ ↦ Finset.mem_univ _) (f := pat) with
    ⟨pFix, _, 𝓝₃, h𝓝₃_sub, h𝓝₃_inf, hpFix⟩
  have h𝓝₃_sub0 : 𝓝₃ ⊆ 𝓝 := h𝓝₃_sub.trans h𝓝₂_sub0
  let r : ℕ := D / 2 + 2 * k₁ + 2 * k₂
  let f1Abs : ℕ → Fin k₁ → ℕ := fun N j ↦
    Int.natAbs ((e₁ N j : ℤ) - (p₁ N (e₁ N j) : ℤ) * D)
  let f2Abs : ℕ → Fin k₂ → ℕ := fun N j ↦
    Int.natAbs ((e₂ N j : ℤ) - (p₂ N (e₂ N j) : ℤ) * D)
  let f : ℕ → Fin r → ℕ := fun N i ↦
    if h1 : i.val < D / 2 then i.val + 1
    else if h2 : i.val < D / 2 + k₁ then e₁ N ⟨i.val - D / 2, by omega⟩
    else if h3 : i.val < D / 2 + 2 * k₁ then f1Abs N ⟨i.val - (D / 2 + k₁), by omega⟩
    else if h4 : i.val < D / 2 + 2 * k₁ + k₂ then e₂ N ⟨i.val - (D / 2 + 2 * k₁), by omega⟩
    else f2Abs N ⟨i.val - (D / 2 + 2 * k₁ + k₂), by omega⟩
  let α : Fin r → ℤ := fun i ↦
    if h1 : i.val < D / 2 then 2 * ε (i.val + 1)
    else if h2 : i.val < D / 2 + k₁ then
      -2 * ε (pFix.1 ⟨i.val - D / 2, by omega⟩).1.val
    else if h3 : i.val < D / 2 + 2 * k₁ then
      let sg := (pFix.1 ⟨i.val - (D / 2 + k₁), by omega⟩).2
      let coeff := -2 * ε (pFix.1 ⟨i.val - (D / 2 + k₁), by omega⟩).1.val
      if sg = 0 then -coeff else if sg = 1 then 0 else coeff
    else 0
  let β : Fin r → ℤ := fun i ↦
    if h1 : i.val < D / 2 then 2 * ε (i.val + 1)
    else if h2 : i.val < D / 2 + k₁ then 0
    else if h3 : i.val < D / 2 + 2 * k₁ then 0
    else if h4 : i.val < D / 2 + 2 * k₁ + k₂ then
      2 * ε (pFix.2 ⟨i.val - (D / 2 + 2 * k₁), by omega⟩).1.val
    else
      let sg := (pFix.2 ⟨i.val - (D / 2 + 2 * k₁ + k₂), by omega⟩).2
      let coeff := -2 * ε (pFix.2 ⟨i.val - (D / 2 + 2 * k₁ + k₂), by omega⟩).1.val
      if sg = 0 then coeff else if sg = 1 then 0 else -coeff
  have hF_eq : ∀ N ∈ 𝓝₃, ∀ t : ℝ,
      prop2BaseSine D ε t + prop2ShiftSine D ε (Λ₁ N) (p₁ N) t =
        ∑ i : Fin r, (α i : ℝ) * Real.sin ((f N i : ℝ) * t) := fun N hN t ↦ by
    have hpat := hpFix N hN
    have hN2 := h𝓝₃_sub hN
    have hN1 := h𝓝₂_sub hN2
    have hΛ1 := (he₁ N hN1)
    have hsubA : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < D / 2),
          (α i : ℝ) * Real.sin ((f N i : ℝ) * t) =
        prop2BaseSine D ε t := by
      rw [prop2BaseSine_apply, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i.val + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          exact ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩)
        (fun i hi ↦ by
          have h1 : i.val < D / 2 := (Finset.mem_filter.mp hi).2
          simp only [α, f, h1, ↓reduceDIte]; push_cast; ring)
    have hsubB : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ D / 2 ≤ i.val ∧ i.val < D / 2 + k₁),
          (α i : ℝ) * Real.sin ((f N i : ℝ) * t) =
        ∑ j : Fin k₁, ((-2 * ε (e₁ N j % D) : ℤ) : ℝ) * Real.sin ((e₁ N j : ℝ) * t) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val - D / 2, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val heq; dsimp at hv; ext; omega)
        (fun j _ ↦ ⟨⟨D / 2 + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          by ext; simp⟩)
        (fun i hi ↦ by
          have h12 := (Finset.mem_filter.mp hi).2
          have hnl : ¬ i.val < D / 2 := by omega
          have hl2 : i.val < D / 2 + k₁ := h12.2
          simp only [α, f, hnl, hl2, ↓reduceDIte]
          have hj := congrArg (fun p ↦ (p.1 ⟨i.val - D / 2, by omega⟩).1.val) hpat
          dsimp [pat] at hj; rw [hj])
    have hsubC : ∑ i ∈ Finset.univ.filter
          (fun i : Fin r ↦ D / 2 + k₁ ≤ i.val ∧ i.val < D / 2 + 2 * k₁),
          (α i : ℝ) * Real.sin ((f N i : ℝ) * t) =
        ∑ j : Fin k₁, -(((-2 * ε (e₁ N j % D) : ℤ) : ℝ) *
          Real.sin ((((e₁ N j : ℤ) - (p₁ N (e₁ N j) : ℤ) * D : ℤ) : ℝ) * t)) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val - (D / 2 + k₁), by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val heq; dsimp at hv; ext; omega)
        (fun j _ ↦ ⟨⟨D / 2 + k₁ + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          by ext; simp⟩)
        (fun i hi ↦ by
          have h23 := (Finset.mem_filter.mp hi).2
          have hnl1 : ¬ i.val < D / 2 := by omega
          have hnl2 : ¬ i.val < D / 2 + k₁ := by omega
          have hl3 : i.val < D / 2 + 2 * k₁ := h23.2
          simp only [α, f, hnl1, hnl2, hl3, ↓reduceDIte]
          let j : Fin k₁ := ⟨i.val - (D / 2 + k₁), by omega⟩
          have hj1 := congrArg (fun p ↦ (p.1 j).1.val) hpat
          have hj2 := congrArg (fun p ↦ (p.1 j).2) hpat
          dsimp only [pat, j] at hj1 hj2
          rw [← hj1, ← hj2]; dsimp only [f1Abs, sgnOf]
          set d₁ : ℤ := (e₁ N ⟨i.val - (D / 2 + k₁), by omega⟩ : ℤ) -
            (p₁ N (e₁ N ⟨i.val - (D / 2 + k₁), by omega⟩) : ℤ) * D
          by_cases hpos : 0 < d₁
          · have hd_eq : (d₁.natAbs : ℝ) = (d₁ : ℝ) := by
              rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hpos.le]
            simp only [hpos, ↓reduceIte]
            rw [hd_eq]; push_cast; ring
          · by_cases hz : d₁ = 0
            · simp [hz]
            · have hneg : d₁ ≤ 0 := by omega
              have hd_eq : (d₁.natAbs : ℝ) = -(d₁ : ℝ) := by
                rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg, Int.cast_neg]
              simp only [hpos, hz, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
                show (2 : Fin 3) ≠ 1 by decide]
              rw [hd_eq, show -(d₁ : ℝ) * t = -((d₁ : ℝ) * t) by ring, Real.sin_neg]
              push_cast; ring)
    have hshift1 : prop2ShiftSine D ε (Λ₁ N) (p₁ N) t =
        (∑ j : Fin k₁, ((-2 * ε (e₁ N j % D) : ℤ) : ℝ) * Real.sin ((e₁ N j : ℝ) * t)) +
        ∑ j : Fin k₁, -(((-2 * ε (e₁ N j % D) : ℤ) : ℝ) *
          Real.sin ((((e₁ N j : ℤ) - (p₁ N (e₁ N j) : ℤ) * D : ℤ) : ℝ) * t)) := by
      rw [prop2ShiftSine_apply, ← hΛ1.1, Finset.sum_image (fun _ _ _ _ h ↦ hΛ1.2 h),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    have hsplit : ∑ i : Fin r, (α i : ℝ) * Real.sin ((f N i : ℝ) * t) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < D / 2),
          (α i : ℝ) * Real.sin ((f N i : ℝ) * t)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ D / 2 ≤ i.val ∧ i.val < D / 2 + k₁),
          (α i : ℝ) * Real.sin ((f N i : ℝ) * t)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ D / 2 + k₁ ≤ i.val ∧ i.val < D / 2 + 2 * k₁),
          (α i : ℝ) * Real.sin ((f N i : ℝ) * t)) := by
      let S1 := Finset.univ.filter (fun i : Fin r ↦ i.val < D / 2)
      let S2 := Finset.univ.filter (fun i : Fin r ↦ D / 2 ≤ i.val ∧ i.val < D / 2 + k₁)
      let S3 := Finset.univ.filter (fun i : Fin r ↦ D / 2 + k₁ ≤ i.val ∧ i.val < D / 2 + 2 * k₁)
      let S4 := Finset.univ.filter (fun i : Fin r ↦ D / 2 + 2 * k₁ ≤ i.val)
      have hsub : S1 ∪ S2 ∪ S3 ∪ S4 = Finset.univ := by
        ext i; simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
      have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun i h12 h3 ↦ by
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h12 h3; omega
      have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun i h123 h4 ↦ by
        simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at h123 h4; omega
      have hS4 : ∑ i ∈ S4, (α i : ℝ) * Real.sin ((f N i : ℝ) * t) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have h4 := (Finset.mem_filter.mp hi).2
          have hn1 : ¬ i.val < D / 2 := by omega
          have hn2 : ¬ i.val < D / 2 + k₁ := by omega
          have hn3 : ¬ i.val < D / 2 + 2 * k₁ := by omega
          simp [α, hn1, hn2, hn3]
      conv_lhs => rw [← hsub, Finset.sum_union hd1234, Finset.sum_union hd123,
        Finset.sum_union hd12, hS4, add_zero]
    rw [hsplit, hsubA, hsubB, hsubC, add_assoc, ← hshift1]
  have hG_eq : ∀ N ∈ 𝓝₃, ∀ t : ℝ,
      prop2BaseSine D ε t - prop2ShiftSine D ε (Λ₂ N) (p₂ N) t =
        ∑ i : Fin r, (β i : ℝ) * Real.sin ((f N i : ℝ) * t) := fun N hN t ↦ by
    have hpat := hpFix N hN
    have hN2 := h𝓝₃_sub hN
    have hΛ2 := (he₂ N hN2)
    have hsubA : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < D / 2),
          (β i : ℝ) * Real.sin ((f N i : ℝ) * t) =
        prop2BaseSine D ε t := by
      rw [prop2BaseSine_apply, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i.val + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          exact ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩)
        (fun i hi ↦ by
          have h1 : i.val < D / 2 := (Finset.mem_filter.mp hi).2
          simp only [β, f, h1, ↓reduceDIte]; push_cast; ring)
    have hsubD : ∑ i ∈ Finset.univ.filter
          (fun i : Fin r ↦ D / 2 + 2 * k₁ ≤ i.val ∧ i.val < D / 2 + 2 * k₁ + k₂),
          (β i : ℝ) * Real.sin ((f N i : ℝ) * t) =
        ∑ j : Fin k₂, -(((-2 * ε (e₂ N j % D) : ℤ) : ℝ) * Real.sin ((e₂ N j : ℝ) * t)) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val - (D / 2 + 2 * k₁), by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val heq; dsimp at hv; ext; omega)
        (fun j _ ↦ ⟨⟨D / 2 + 2 * k₁ + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          by ext; simp⟩)
        (fun i hi ↦ by
          have h45 := (Finset.mem_filter.mp hi).2
          have hn1 : ¬ i.val < D / 2 := by omega
          have hn2 : ¬ i.val < D / 2 + k₁ := by omega
          have hn3 : ¬ i.val < D / 2 + 2 * k₁ := by omega
          have hl4 : i.val < D / 2 + 2 * k₁ + k₂ := h45.2
          simp only [β, f, hn1, hn2, hn3, hl4, ↓reduceDIte]
          have hj := congrArg (fun p ↦ (p.2 ⟨i.val - (D / 2 + 2 * k₁), by omega⟩).1.val) hpat
          dsimp [pat] at hj; rw [hj]; push_cast; ring)
    have hsubE : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ D / 2 + 2 * k₁ + k₂ ≤ i.val),
          (β i : ℝ) * Real.sin ((f N i : ℝ) * t) =
        ∑ j : Fin k₂, ((-2 * ε (e₂ N j % D) : ℤ) : ℝ) *
          Real.sin ((((e₂ N j : ℤ) - (p₂ N (e₂ N j) : ℤ) * D : ℤ) : ℝ) * t) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val - (D / 2 + 2 * k₁ + k₂), by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val heq; dsimp at hv; ext; omega)
        (fun j _ ↦ ⟨⟨D / 2 + 2 * k₁ + k₂ + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; simp⟩)
        (fun i hi ↦ by
          have h5 := (Finset.mem_filter.mp hi).2
          have hn1 : ¬ i.val < D / 2 := by omega
          have hn2 : ¬ i.val < D / 2 + k₁ := by omega
          have hn3 : ¬ i.val < D / 2 + 2 * k₁ := by omega
          have hn4 : ¬ i.val < D / 2 + 2 * k₁ + k₂ := by omega
          simp only [β, f, hn1, hn2, hn3, hn4, ↓reduceDIte]
          let j : Fin k₂ := ⟨i.val - (D / 2 + 2 * k₁ + k₂), by omega⟩
          have hj1 := congrArg (fun p ↦ (p.2 j).1.val) hpat
          have hj2 := congrArg (fun p ↦ (p.2 j).2) hpat
          dsimp only [pat, j] at hj1 hj2
          rw [← hj1, ← hj2]; dsimp only [f2Abs, sgnOf]
          set d₂ : ℤ := (e₂ N ⟨i.val - (D / 2 + 2 * k₁ + k₂), by omega⟩ : ℤ) -
            (p₂ N (e₂ N ⟨i.val - (D / 2 + 2 * k₁ + k₂), by omega⟩) : ℤ) * D
          by_cases hpos : 0 < d₂
          · have hd_eq : (d₂.natAbs : ℝ) = (d₂ : ℝ) := by
              rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hpos.le]
            simp only [hpos, ↓reduceIte]
            rw [hd_eq]
          · by_cases hz : d₂ = 0
            · simp [hz]
            · have hneg : d₂ ≤ 0 := by omega
              have hd_eq : (d₂.natAbs : ℝ) = -(d₂ : ℝ) := by
                rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg, Int.cast_neg]
              simp only [hpos, hz, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
                show (2 : Fin 3) ≠ 1 by decide]
              rw [hd_eq, show -(d₂ : ℝ) * t = -((d₂ : ℝ) * t) by ring, Real.sin_neg]
              push_cast; ring)
    have hshift2 : -prop2ShiftSine D ε (Λ₂ N) (p₂ N) t =
        (∑ j : Fin k₂, -(((-2 * ε (e₂ N j % D) : ℤ) : ℝ) * Real.sin ((e₂ N j : ℝ) * t))) +
        ∑ j : Fin k₂, ((-2 * ε (e₂ N j % D) : ℤ) : ℝ) *
          Real.sin ((((e₂ N j : ℤ) - (p₂ N (e₂ N j) : ℤ) * D : ℤ) : ℝ) * t) := by
      rw [prop2ShiftSine_apply, ← hΛ2.1, Finset.sum_image (fun _ _ _ _ h ↦ hΛ2.2 h),
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    have hsplit : ∑ i : Fin r, (β i : ℝ) * Real.sin ((f N i : ℝ) * t) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < D / 2),
          (β i : ℝ) * Real.sin ((f N i : ℝ) * t)) +
        (∑ i ∈ Finset.univ.filter
          (fun i : Fin r ↦ D / 2 + 2 * k₁ ≤ i.val ∧ i.val < D / 2 + 2 * k₁ + k₂),
          (β i : ℝ) * Real.sin ((f N i : ℝ) * t)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ D / 2 + 2 * k₁ + k₂ ≤ i.val),
          (β i : ℝ) * Real.sin ((f N i : ℝ) * t)) := by
      let S1 := Finset.univ.filter (fun i : Fin r ↦ i.val < D / 2)
      let S23 := Finset.univ.filter (fun i : Fin r ↦ D / 2 ≤ i.val ∧ i.val < D / 2 + 2 * k₁)
      let S4 := Finset.univ.filter
        (fun i : Fin r ↦ D / 2 + 2 * k₁ ≤ i.val ∧ i.val < D / 2 + 2 * k₁ + k₂)
      let S5 := Finset.univ.filter (fun i : Fin r ↦ D / 2 + 2 * k₁ + k₂ ≤ i.val)
      have hsub : S1 ∪ S23 ∪ S4 ∪ S5 = Finset.univ := by
        ext i; simp only [S1, S23, S4, S5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      have hd123 : Disjoint S1 S23 := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [S1, S23, Finset.mem_filter] at h1 h2; omega
      have hd14 : Disjoint (S1 ∪ S23) S4 := Finset.disjoint_left.mpr fun i h1 h4 ↦ by
        simp only [S1, S23, S4, Finset.mem_union, Finset.mem_filter] at h1 h4; omega
      have hd15 : Disjoint (S1 ∪ S23 ∪ S4) S5 := Finset.disjoint_left.mpr fun i h1 h5 ↦ by
        simp only [S1, S23, S4, S5, Finset.mem_union, Finset.mem_filter] at h1 h5; omega
      have hS23 : ∑ i ∈ S23, (β i : ℝ) * Real.sin ((f N i : ℝ) * t) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have h23 := (Finset.mem_filter.mp hi).2
          have hn1 : ¬ i.val < D / 2 := by omega
          by_cases h2 : i.val < D / 2 + k₁
          · simp [β, hn1, h2]
          · simp [β, hn1, h2, h23.2]
      conv_lhs => rw [← hsub, Finset.sum_union hd15, Finset.sum_union hd14,
        Finset.sum_union hd123, hS23, add_zero]
    rw [hsplit, hsubA, hsubD, hsubE, add_assoc, sub_eq_add_neg, hshift2]
  let v : ℕ → Fin (r + 1) → ℤ := fun N i ↦
    Fin.cases (1 : ℤ) (fun j ↦ (f N j : ℤ)) i
  rcases maximal_relation_subseq h𝓝₃_inf v (fun _ _ ↦ rfl) with
    ⟨Sstar, d, idx, Q₀, A, hSstar_sub, hSstar_inf, _, hQ₀_pos, hrel_eq, hno_short⟩
  have hSstar_sub0 : Sstar ⊆ 𝓝 := hSstar_sub.trans h𝓝₃_sub0
  rcases hSstar_inf.nonempty with ⟨N₀, hN₀_mem⟩
  have hN₀_3 : N₀ ∈ 𝓝₃ := hSstar_sub hN₀_mem
  have hN₀_0 : N₀ ∈ 𝓝 := hSstar_sub0 hN₀_mem
  have hN₀_le : ∀ t : ℝ,
      |prop2BaseSine D ε t + prop2ShiftSine D ε (Λ₁ N₀) (p₁ N₀) t| ≤
        |prop2BaseSine D ε t - prop2ShiftSine D ε (Λ₂ N₀) (p₂ N₀) t| := fun t ↦ by
    by_contra! hgt
    let gap : ℝ := |prop2BaseSine D ε t + prop2ShiftSine D ε (Λ₁ N₀) (p₁ N₀) t| -
      |prop2BaseSine D ε t - prop2ShiftSine D ε (Λ₂ N₀) (p₂ N₀) t|
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    let W₁ : ℝ := ∑ i : Fin r, |(α i : ℝ)|
    let W₂ : ℝ := ∑ i : Fin r, |(β i : ℝ)|
    let W : ℝ := W₁ + W₂ + 1
    let rowSum : ℝ := (∑ i : Fin r, ∑ k : Fin d, |(A i.succ k : ℝ)|) + 1
    have hW_pos : 0 < W := by positivity
    have hrow_pos : 0 < rowSum := by positivity
    let δ : ℝ := min Real.pi (gap / (4 * W * rowSum))
    have hδ_pos : 0 < δ := lt_min Real.pi_pos (by positivity)
    have hδ_pi : δ ≤ Real.pi := min_le_left _ _
    have hδ_gap : δ * (rowSum * W) ≤ gap / 4 := by
      have h1 : δ ≤ gap / (4 * W * rowSum) := min_le_right _ _
      have h2 : δ * (4 * W * rowSum) ≤ gap := (le_div_iff₀ (by positivity)).mp h1
      linarith
    let M : ℕ := ⌈(d : ℝ) * Real.pi ^ 2 / δ ^ 2⌉₊ + 1
    have hM_large : (d : ℝ) * Real.pi ^ 2 / δ ^ 2 < (M : ℝ) := by
      have hc := Nat.le_ceil ((d : ℝ) * Real.pi ^ 2 / δ ^ 2)
      dsimp only [M]; push_cast; linarith
    let k_eps : ℕ := ⌈4 / gap⌉₊ + 1
    have hk_eps_ge : 1 ≤ k_eps := by omega
    have hk_eps_gap : 1 / (k_eps : ℝ) < gap / 4 := by
      have hc := Nat.le_ceil (4 / gap)
      have hgt4 : 4 / gap < (k_eps : ℝ) := by dsimp only [k_eps]; push_cast; linarith
      rw [one_div, inv_lt_iff_one_lt_mul₀ (by positivity)]
      have h1 : 1 < (k_eps : ℝ) * (gap / 4) := by
        have := (div_lt_iff₀ hgap_pos).mp hgt4; linarith
      linarith [h1]
    rcases happrox_all k_eps hk_eps_ge with ⟨N_cut, hN_cut⟩
    let g : ℕ → Fin d → ℤ := fun N k ↦ v N (idx k)
    have hev_N : ∀ᶠ N in Filter.atTop ⊓ Filter.principal Sstar,
        N ∈ Sstar ∧ N_cut ≤ N ∧
          ∀ c : Fin d → ℤ, (∀ k, (c k).natAbs < M) →
            (∑ k : Fin d, c k * g N k = 0) → ∀ k, c k = 0 :=
      (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)).and
        ((Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop N_cut)).and
          (hno_short M))
    rcases (neBot_inf_princ hSstar_inf).nonempty_of_mem hev_N with
      ⟨N, hN_star, hN_cut_le, hN_inj⟩
    let θ : Fin d → ℝ := fun k ↦ (g N₀ k : ℝ) * (t / (Q₀ : ℝ))
    rcases kronecker_approx hδ_pos hδ_pi hM_large hN_inj θ with ⟨τ, hτ⟩
    choose m hm using hτ
    let t_approx : ℝ := (Q₀ : ℝ) * τ
    have hsin_bd : ∀ i : Fin r,
        |Real.sin ((f N i : ℝ) * t_approx) - Real.sin ((f N₀ i : ℝ) * t)| ≤ rowSum * δ := by
      intro i
      have hrel_N : (f N i : ℝ) * t_approx =
          ∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ) := by
        have h1 := congrArg (Int.cast (R := ℝ)) (hrel_eq N hN_star i.succ)
        dsimp only [v, Fin.cases_succ] at h1; push_cast at h1
        calc (f N i : ℝ) * ((Q₀ : ℝ) * τ) = ((Q₀ : ℝ) * (f N i : ℝ)) * τ := by ring
          _ = (∑ k : Fin d, (A i.succ k : ℝ) * (g N k : ℝ)) * τ := by rw [h1]
          _ = ∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hrel_N₀ : (f N₀ i : ℝ) * t = ∑ k : Fin d, (A i.succ k : ℝ) * θ k := by
        have h1 := congrArg (Int.cast (R := ℝ)) (hrel_eq N₀ hN₀_mem i.succ)
        dsimp only [v, Fin.cases_succ] at h1; push_cast at h1
        have hQne : (Q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc (f N₀ i : ℝ) * t = ((Q₀ : ℝ) * (f N₀ i : ℝ)) * (t / (Q₀ : ℝ)) := by
              field_simp [hQne]
          _ = (∑ k : Fin d, (A i.succ k : ℝ) * (g N₀ k : ℝ)) * (t / (Q₀ : ℝ)) := by rw [h1]
          _ = ∑ k : Fin d, (A i.succ k : ℝ) * θ k := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by dsimp [θ]; ring
      have hshift_m : Real.sin ((f N₀ i : ℝ) * t) =
          Real.sin (∑ k : Fin d, (A i.succ k : ℝ) * (θ k + (m k : ℝ) * (2 * Real.pi))) := by
        have hsum_m : ∑ k : Fin d, (A i.succ k : ℝ) * (θ k + (m k : ℝ) * (2 * Real.pi)) =
            (f N₀ i : ℝ) * t + ((∑ k : Fin d, A i.succ k * m k : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hrel_N₀]; push_cast
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum_m, Real.sin_add_int_mul_two_pi]
      rw [hshift_m, hrel_N]
      have hsin_lip : |Real.sin (∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ)) -
          Real.sin (∑ k : Fin d, (A i.succ k : ℝ) * (θ k + (m k : ℝ) * (2 * Real.pi)))| ≤
          |(∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ)) -
            ∑ k : Fin d, (A i.succ k : ℝ) * (θ k + (m k : ℝ) * (2 * Real.pi))| := by
        rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
        have hs := Real.abs_sin_le_abs (x :=
          ((∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ)) -
           ∑ k : Fin d, (A i.succ k : ℝ) * (θ k + (m k : ℝ) * (2 * Real.pi))) / 2)
        have h2abs : |(2 : ℝ)| = 2 := by norm_num
        rw [abs_div, h2abs] at hs
        have hsnn : 0 ≤ |Real.sin (((∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ)) -
           ∑ k : Fin d, (A i.succ k : ℝ) * (θ k + (m k : ℝ) * (2 * Real.pi))) / 2)| :=
          abs_nonneg _
        nlinarith [hsnn, Real.abs_cos_le_one
          (((∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ)) +
            ∑ k : Fin d, (A i.succ k : ℝ) * (θ k + (m k : ℝ) * (2 * Real.pi))) / 2)]
      refine hsin_lip.trans ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : Fin d, |(A i.succ k : ℝ) * ((g N k : ℝ) * τ) -
            (A i.succ k : ℝ) * (θ k + (m k : ℝ) * (2 * Real.pi))|
          ≤ ∑ k : Fin d, |(A i.succ k : ℝ)| * δ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [← mul_sub, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa [sub_sub] using (hm k).le
        _ = (∑ k : Fin d, |(A i.succ k : ℝ)|) * δ := (Finset.sum_mul _ _ _).symm
        _ ≤ rowSum * δ := by
            refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
            have hs_nn : ∀ i' : Fin r, i' ∈ Finset.univ →
                0 ≤ ∑ k : Fin d, |(A i'.succ k : ℝ)| := fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            have h1 := Finset.single_le_sum (f := fun i' : Fin r ↦ ∑ k : Fin d, |(A i'.succ k : ℝ)|)
              hs_nn (Finset.mem_univ i)
            dsimp only [rowSum]; linarith
    have hdiff_F : |∑ i : Fin r, (α i : ℝ) * Real.sin ((f N i : ℝ) * t_approx) -
        ∑ i : Fin r, (α i : ℝ) * Real.sin ((f N₀ i : ℝ) * t)| ≤ W₁ * rowSum * δ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin r, |(α i : ℝ) * Real.sin ((f N i : ℝ) * t_approx) -
            (α i : ℝ) * Real.sin ((f N₀ i : ℝ) * t)|
          ≤ ∑ i : Fin r, |(α i : ℝ)| * (rowSum * δ) := Finset.sum_le_sum fun i _ ↦ by
            rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left (hsin_bd i) (abs_nonneg _)
        _ = W₁ * rowSum * δ := by rw [← Finset.sum_mul]; dsimp only [W₁]; ring
    have hdiff_G : |∑ i : Fin r, (β i : ℝ) * Real.sin ((f N i : ℝ) * t_approx) -
        ∑ i : Fin r, (β i : ℝ) * Real.sin ((f N₀ i : ℝ) * t)| ≤ W₂ * rowSum * δ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin r, |(β i : ℝ) * Real.sin ((f N i : ℝ) * t_approx) -
            (β i : ℝ) * Real.sin ((f N₀ i : ℝ) * t)|
          ≤ ∑ i : Fin r, |(β i : ℝ)| * (rowSum * δ) := Finset.sum_le_sum fun i _ ↦ by
            rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left (hsin_bd i) (abs_nonneg _)
        _ = W₂ * rowSum * δ := by rw [← Finset.sum_mul]; dsimp only [W₂]; ring
    have hN_3 : N ∈ 𝓝₃ := hSstar_sub hN_star
    have hN_0 : N ∈ 𝓝 := hSstar_sub0 hN_star
    have hN_ineq := hN_cut N hN_0 hN_cut_le t_approx
    rw [hF_eq N hN_3 t_approx, hG_eq N hN_3 t_approx] at hN_ineq
    rw [hF_eq N₀ hN₀_3 t, hG_eq N₀ hN₀_3 t] at hgt
    have habs1 : |∑ i : Fin r, (α i : ℝ) * Real.sin ((f N₀ i : ℝ) * t)| ≤
        |∑ i : Fin r, (α i : ℝ) * Real.sin ((f N i : ℝ) * t_approx)| + W₁ * rowSum * δ := by
      have h := abs_sub_abs_le_abs_sub
        (∑ i : Fin r, (α i : ℝ) * Real.sin ((f N₀ i : ℝ) * t))
        (∑ i : Fin r, (α i : ℝ) * Real.sin ((f N i : ℝ) * t_approx))
      rw [abs_sub_comm] at h; linarith
    have habs2 : |∑ i : Fin r, (β i : ℝ) * Real.sin ((f N i : ℝ) * t_approx)| ≤
        |∑ i : Fin r, (β i : ℝ) * Real.sin ((f N₀ i : ℝ) * t)| + W₂ * rowSum * δ := by
      have h := abs_sub_abs_le_abs_sub
        (∑ i : Fin r, (β i : ℝ) * Real.sin ((f N i : ℝ) * t_approx))
        (∑ i : Fin r, (β i : ℝ) * Real.sin ((f N₀ i : ℝ) * t))
      linarith
    have hW12 : W₁ * rowSum * δ + W₂ * rowSum * δ ≤ δ * (rowSum * W) := by
      have hnn : 0 ≤ rowSum * δ := by positivity
      dsimp only [W]; nlinarith
    have hgap_eq : |∑ i : Fin r, (α i : ℝ) * Real.sin ((f N₀ i : ℝ) * t)| -
        |∑ i : Fin r, (β i : ℝ) * Real.sin ((f N₀ i : ℝ) * t)| = gap := by
      rw [← hF_eq N₀ hN₀_3 t, ← hG_eq N₀ hN₀_3 t]
    linarith [hδ_gap, hk_eps_gap]
  have hsum_nonpos := prop2_deriv_sum_nonpos hDpos ε (Λ₁ N₀) (Λ₂ N₀) (p₁ N₀) (p₂ N₀) hN₀_le
  let emb0 : ℕ ↪ Fin 2 × ℕ := ⟨fun m ↦ (0, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let emb1 : ℕ ↪ Fin 2 × ℕ := ⟨fun m ↦ (1, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let T : Finset (Fin 2 × ℕ) := (Λ₁ N₀).map emb0 ∪ (Λ₂ N₀).map emb1
  have hTd : Disjoint ((Λ₁ N₀).map emb0) ((Λ₂ N₀).map emb1) := by
    rw [Finset.disjoint_left]; intro _ h0 h1
    rcases Finset.mem_map.mp h0 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h1 with ⟨_, _, h⟩
    exact absurd (Prod.mk.inj h).1 (by decide)
  have hclus_im : (fun t ↦ (prop2ClusterPoly D ε (p₁ N₀) (p₂ N₀) T 0 t).im) =
      fun t ↦ prop2ShiftSine D ε (Λ₁ N₀) (p₁ N₀) t + prop2ShiftSine D ε (Λ₂ N₀) (p₂ N₀) t := by
    ext t
    rw [(cluster_re_im D ε (p₁ N₀) (p₂ N₀) T 0 t).2]
    dsimp only [T]
    rw [Finset.sum_union hTd, Finset.sum_map, Finset.sum_map, prop2ShiftSine_apply,
      prop2ShiftSine_apply]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have he0 : emb0 m = (0, m) := rfl
      rw [he0]; simp
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have he1 : emb1 m = (1, m) := rfl
      rw [he1]; simp
  have hparse := prop2ClusterPoly_parseval hEven hD hε_Icc_symm (p₁ N₀) (p₂ N₀) T
    (nBase := 0) (dvd_zero (D : ℤ))
  have hderiv2_eq : ∀ r : ℕ,
      deriv (deriv (fun t ↦ (prop2ClusterPoly D ε (p₁ N₀) (p₂ N₀) T 0 t).im))
          (2 * Real.pi * r / D) =
        deriv (deriv (fun t ↦ prop2ShiftSine D ε (Λ₁ N₀) (p₁ N₀) t)) (2 * Real.pi * r / D) +
        deriv (deriv (fun t ↦ prop2ShiftSine D ε (Λ₂ N₀) (p₂ N₀) t)) (2 * Real.pi * r / D) := by
    intro r
    rw [hclus_im]
    have hdiff_s : ∀ (Λ : Finset ℕ) (pS : ℕ → ℕ),
        Differentiable ℝ (prop2ShiftSine D ε Λ pS) ∧
        Differentiable ℝ (deriv (prop2ShiftSine D ε Λ pS)) := fun Λ pS ↦ by
      have h1 : ∀ t, HasDerivAt (prop2ShiftSine D ε Λ pS)
          (∑ m ∈ Λ, ((-2 * ε (m % D) : ℤ) : ℝ) *
            ((m : ℝ) * Real.cos ((m : ℝ) * t) -
              ((m : ℝ) - (pS m : ℝ) * (D : ℝ)) *
                Real.cos (((m : ℝ) - (pS m : ℝ) * (D : ℝ)) * t))) t := fun t ↦ by
        rw [prop2ShiftSine_def]
        refine HasDerivAt.fun_sum fun m _ ↦ ?_
        have ha := (Real.hasDerivAt_sin ((m : ℝ) * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul (m : ℝ))
        have hb := (Real.hasDerivAt_sin (((m : ℝ) - (pS m : ℝ) * (D : ℝ)) * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul ((m : ℝ) - (pS m : ℝ) * (D : ℝ)))
        exact ((ha.sub hb).const_mul ((-2 * ε (m % D) : ℤ) : ℝ)).congr_deriv (by ring)
      refine ⟨fun t ↦ (h1 t).differentiableAt, fun t ↦ ?_⟩
      have hfn : deriv (prop2ShiftSine D ε Λ pS) = fun t ↦
          ∑ m ∈ Λ, ((-2 * ε (m % D) : ℤ) : ℝ) *
            ((m : ℝ) * Real.cos ((m : ℝ) * t) -
              ((m : ℝ) - (pS m : ℝ) * (D : ℝ)) *
                Real.cos (((m : ℝ) - (pS m : ℝ) * (D : ℝ)) * t)) :=
        funext fun x ↦ (h1 x).deriv
      rw [hfn]
      exact DifferentiableAt.fun_sum fun m _ ↦ (((Real.differentiableAt_cos.comp _
        (differentiableAt_id.const_mul _)).const_mul _).sub
        ((Real.differentiableAt_cos.comp _
          (differentiableAt_id.const_mul _)).const_mul _)).const_mul _
    rcases hdiff_s (Λ₁ N₀) (p₁ N₀) with ⟨hd1, hdd1⟩
    rcases hdiff_s (Λ₂ N₀) (p₂ N₀) with ⟨hd2, hdd2⟩
    have hd_sum : deriv (fun t ↦ prop2ShiftSine D ε (Λ₁ N₀) (p₁ N₀) t +
        prop2ShiftSine D ε (Λ₂ N₀) (p₂ N₀) t) =
        fun t ↦ deriv (prop2ShiftSine D ε (Λ₁ N₀) (p₁ N₀)) t +
          deriv (prop2ShiftSine D ε (Λ₂ N₀) (p₂ N₀)) t := by
      ext t; exact deriv_add (hd1 t) (hd2 t)
    rw [hd_sum]
    exact deriv_add (hdd1 _) (hdd2 _)
  simp_rw [hderiv2_eq] at hparse
  have hterm_nn : ∀ jm ∈ T,
      (0 : ℝ) ≤ (if jm.2 % D = 0 then 0 else (ε (jm.2 % D) : ℝ) ^ 2) *
        ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) *
        (2 * (jm.2 : ℝ) - 2 * ((0 : ℤ) : ℝ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) * (D : ℝ)) := by
    intro jm hjm
    by_cases hm0 : jm.2 % D = 0
    · simp [hm0]
    · have hpm_ge : (1 : ℕ) ≤ (if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2) ∧
          |(jm.2 : ℤ)| ≥ |(jm.2 : ℤ) -
            ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D| := by
        rcases Finset.mem_union.mp hjm with h | h <;>
          rcases Finset.mem_map.mp h with ⟨m, hm, rfl⟩
        · have hp := hpos₁ N₀ hN₀_0 m hm; exact ⟨hp.2.1, hp.2.2⟩
        · have hp := hpos₂ N₀ hN₀_0 m hm; exact ⟨hp.2.1, hp.2.2⟩
      have h2m_nn : 0 ≤ 2 * (jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D := by
        have hp_pos : (0 : ℤ) <
            ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D := by
          have := hpm_ge.1; positivity
        have habs := hpm_ge.2
        rcases abs_cases ((jm.2 : ℤ) -
            ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, abs_of_nonneg (Int.natCast_nonneg _)] at habs; omega
        · rw [h, abs_of_nonneg (Int.natCast_nonneg _)] at habs; omega
      have h2m_real : (0 : ℝ) ≤ 2 * (jm.2 : ℝ) - 2 * ((0 : ℤ) : ℝ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) * (D : ℝ) := by
        have : (0 : ℝ) ≤ (2 * (jm.2 : ℤ) -
            ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D : ℝ) := by
          exact_mod_cast h2m_nn
        simpa using this
      rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hm0]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) h2m_real
  have hex_active : ∃ jm ∈ T,
      (1 : ℝ) ≤ (if jm.2 % D = 0 then 0 else (ε (jm.2 % D) : ℝ) ^ 2) *
        ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) *
        (2 * (jm.2 : ℝ) - 2 * ((0 : ℤ) : ℝ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) * (D : ℝ)) := by
    have hex_nz : (∃ m ∈ Λ₁ N₀, ε (m % D) ≠ 0) ∨ (∃ m ∈ Λ₂ N₀, ε (m % D) ≠ 0) := by
      rcases hnotboth N₀ hN₀_0 with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; by_contra! hall; apply ht
        rw [prop2ShiftSine_apply]; exact Finset.sum_eq_zero fun m hm ↦ by simp [hall m hm]
      · right; by_contra! hall; apply ht
        rw [prop2ShiftSine_apply]; exact Finset.sum_eq_zero fun m hm ↦ by simp [hall m hm]
    obtain ⟨jm, hjm_mem, hε_nz, hp1, habs⟩ : ∃ jm ∈ T, ε (jm.2 % D) ≠ 0 ∧
        1 ≤ (if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2) ∧
        |(jm.2 : ℤ)| ≥ |(jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D| := by
      rcases hex_nz with ⟨m, hm, hε⟩ | ⟨m, hm, hε⟩
      · exact ⟨(0, m), Finset.mem_union_left _ (Finset.mem_map.mpr ⟨m, hm, rfl⟩), hε,
          (hpos₁ N₀ hN₀_0 m hm).2.1, (hpos₁ N₀ hN₀_0 m hm).2.2⟩
      · exact ⟨(1, m), Finset.mem_union_right _ (Finset.mem_map.mpr ⟨m, hm, rfl⟩), hε,
          (hpos₂ N₀ hN₀_0 m hm).2.1, (hpos₂ N₀ hN₀_0 m hm).2.2⟩
    refine ⟨jm, hjm_mem, ?_⟩
    have hm0 : jm.2 % D ≠ 0 := fun h ↦ hε_nz (by rw [h, hε_zero])
    have hm_half : jm.2 % D ≠ D / 2 := fun h ↦ hε_nz (by rw [h, hε_half])
    have hε_sq : (ε (jm.2 % D) : ℝ) ^ 2 = 1 := by
      have hm' := hε_mod jm.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm'
      rcases hm' with h | h | h <;> [simp [h]; exact absurd h hε_nz; simp [h]]
    have h2m_ne0 : 2 * (jm.2 : ℤ) -
        ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D ≠ 0 := fun h ↦ by
      rcases hEven with ⟨M, hDM⟩
      have hMD : D = 2 * M := by omega
      have hMDZ : (D : ℤ) = 2 * (M : ℤ) := by omega
      have h2jm : 2 * (jm.2 : ℤ) =
          2 * (((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * M) := by
        rw [hMDZ] at h; linarith
      have hjm_eq : (jm.2 : ℤ) =
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * M :=
        mul_left_cancel₀ two_ne_zero h2jm
      have hmod0 : (M : ℤ) ∣ (jm.2 : ℤ) := ⟨_, by rw [hjm_eq]; ring⟩
      have hmodD : jm.2 % D = 0 ∨ jm.2 % D = M := by
        have hd : M ∣ jm.2 := Int.ofNat_dvd.mp hmod0
        rcases hd with ⟨q, hq⟩
        rw [hq, hMD]
        rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; rw [show M * (k + k) = 2 * M * k by ring, Nat.mul_mod_right]
        · right; rw [show M * (2 * k + 1) = 2 * M * k + M by ring, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : M < 2 * M)]
      rcases hmodD with h | h
      · exact hm0 h
      · exact hm_half (by rw [h]; omega)
    have h2m_nn : 0 ≤ 2 * (jm.2 : ℤ) -
        ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D := by
      have hp_pos : (0 : ℤ) <
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D := by
        have := hp1; positivity
      rcases abs_cases ((jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, abs_of_nonneg (Int.natCast_nonneg _)] at habs; omega
      · rw [h, abs_of_nonneg (Int.natCast_nonneg _)] at habs; omega
    have h2m_ge1 : (1 : ℝ) ≤ 2 * (jm.2 : ℝ) - 2 * ((0 : ℤ) : ℝ) -
        ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) * (D : ℝ) := by
      have h1 : (1 : ℤ) ≤ 2 * (jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D := by omega
      have h1' : (1 : ℝ) ≤ ((2 * (jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℤ) * D : ℤ) : ℝ) := by
        exact_mod_cast h1
      simpa using h1'
    have hp1' : (1 : ℝ) ≤ ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) := by
      exact_mod_cast hp1
    rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hm0, hε_sq, one_mul]
    nlinarith
  rcases hex_active with ⟨jm₀, hjm₀, hge1⟩
  have hsum_ge1 : (1 : ℝ) ≤ ∑ jm ∈ T,
      (if jm.2 % D = 0 then 0 else (ε (jm.2 % D) : ℝ) ^ 2) *
        ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) *
        (2 * (jm.2 : ℝ) - 2 * ((0 : ℤ) : ℝ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) * (D : ℝ)) :=
    hge1.trans (Finset.single_le_sum hterm_nn hjm₀)
  have hparse_pos : 0 < 2 * (D : ℝ) ^ 2 := by positivity
  have hprod_pos : 0 < 2 * (D : ℝ) ^ 2 * ∑ jm ∈ T,
      (if jm.2 % D = 0 then 0 else (ε (jm.2 % D) : ℝ) ^ 2) *
        ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) *
        (2 * (jm.2 : ℝ) - 2 * ((0 : ℤ) : ℝ) -
          ((if jm.1 = 0 then p₁ N₀ jm.2 else p₂ N₀ jm.2 : ℕ) : ℝ) * (D : ℝ)) := by
    nlinarith
  have hsum_le0 : ∑ x ∈ Finset.range D, prop2BaseSine D ε (2 * Real.pi * (x : ℝ) / D) *
      (deriv (deriv fun t ↦ prop2ShiftSine D ε (Λ₁ N₀) (p₁ N₀) t) (2 * Real.pi * (x : ℝ) / D) +
       deriv (deriv fun t ↦ prop2ShiftSine D ε (Λ₂ N₀) (p₂ N₀) t)
         (2 * Real.pi * (x : ℝ) / D)) ≤ 0 :=
    hsum_nonpos
  rw [hparse] at hsum_le0
  linarith [hsum_le0, hprod_pos]

end

end Papers.arxiv_2312_04454
