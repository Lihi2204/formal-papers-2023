module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Online Combinatorial Linear Optimization via a Frank-Wolfe-based Metarounding
   Algorithm", arXiv:2310.12629, https://arxiv.org/abs/2310.12629. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2310_12629.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations

/-!
# Fenchel Conjugacy, Smoothness Duality, and Fenchel Duality (`arXiv:2310.12629`)

Formalizes the convex analysis foundations from Section 2 (`main.tex:485–560`) of Mitsuboshi,
Hatano, and Takimoto (`arXiv:2310.12629`) under standard Lean axioms, building directly on
`TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, and Mathlib's Hahn–Banach separation.

## Main results

- `fenchelConj_maxFunc_eq_barrier_probSimplex`: conjugate of `maxFunc` is `barrierFn (probSimplex)`
  (`main.tex:495–507`).
- `fenchelConj_barrier_probSimplex_eq_maxFunc`: conjugate of `barrierFn (probSimplex)` is `maxFunc`.
- `fenchelConj_isSmoothWrt_of_quadraticGrowth`, `fenchelConj_hasFDerivAt_of_quadraticGrowth`,
  `quadraticGrowth_of_isStronglyConvexWrt`, `quadraticGrowth_of_midpointStrongConvex`:
  conjugate duality between $(1/\eta)$-strong convexity and $\eta$-smoothness, together with
  $\nabla f^\star(\theta) = \arg\sup_\mu (\mu \cdot \theta - f(\mu))$ (`main.tex:508–520`).
- `algInterior_eq_interior_of_convex`: algebraic interior equals topological interior for convex
  sets in `Fin n → ℝ` (Footnote 1, `main.tex:537–544`).
- `fenchel_weak_duality`, `fenchel_strong_duality`, `fenchel_optimality_iff`:
  Theorem 1 (`thm:strong_duality`, `main.tex:522–560`), Fenchel duality theorem.
-/

public section

namespace Papers.arxiv_2310_12629

open scoped Matrix

/-! ### Conjugate of the Coordinate Maximum and Simplex Barrier (`main.tex:495–507`) -/

/-- The Fenchel conjugate of `maxFunc` ($x \mapsto \max_i x_i$) is the indicator function
`barrierFn (probSimplex ι)` (`main.tex:495–507`). -/
public theorem fenchelConj_maxFunc_eq_barrier_probSimplex {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → ℝ) :
    fenchelConj (maxFunc (ι := ι)) y = barrierFn (probSimplex ι) y := by
  classical
  by_cases hy : y ∈ probSimplex ι
  · rw [barrierFn_of_mem hy]
    apply le_antisymm
    · apply TauCeti.fenchelConjugate_le
      intro x
      rw [dotProductBilin_apply, maxFunc_eq_coe_sup']
      have hdot : x ⬝ᵥ y ≤ Finset.univ.sup' Finset.univ_nonempty x := by
        calc
          x ⬝ᵥ y = ∑ i : ι, x i * y i := rfl
          _ ≤ ∑ i : ι, Finset.univ.sup' Finset.univ_nonempty x * y i :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (Finset.le_sup' (f := x) (Finset.mem_univ i)) (hy.1 i)
          _ = Finset.univ.sup' Finset.univ_nonempty x * ∑ i : ι, y i :=
            (Finset.mul_sum _ _ _).symm
          _ = Finset.univ.sup' Finset.univ_nonempty x := by rw [hy.2, mul_one]
      have hsub : ((x ⬝ᵥ y : ℝ) : EReal) - ((Finset.univ.sup' Finset.univ_nonempty x : ℝ) : EReal)
          = ((x ⬝ᵥ y - Finset.univ.sup' Finset.univ_nonempty x : ℝ) : EReal) := rfl
      rw [hsub]
      exact_mod_cast sub_nonpos.mpr hdot
    · have h0 := TauCeti.sub_le_fenchelConjugate (dotProductBilin ι) (maxFunc (ι := ι)) 0 y
      have hmax0 : maxFunc (0 : ι → ℝ) = (0 : EReal) := by
        rw [maxFunc_eq_coe_sup']
        have : Finset.univ.sup' Finset.univ_nonempty (0 : ι → ℝ) = 0 := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]; intro i _; exact le_rfl
          · obtain ⟨i₀⟩ := ‹Nonempty ι›
            exact Finset.le_sup' (f := (0 : ι → ℝ)) (Finset.mem_univ i₀)
        rw [this]
        rfl
      simpa [dotProductBilin_apply, hmax0] using h0
  · rw [barrierFn_of_notMem hy, EReal.eq_top_iff_forall_lt]
    intro r
    by_cases hnn : ∀ i : ι, 0 ≤ y i
    · have hsum : ∑ i : ι, y i ≠ 1 := fun hs => hy ⟨hnn, hs⟩
      set s : ℝ := ∑ i : ι, y i - 1
      have hs : s ≠ 0 := sub_ne_zero.mpr hsum
      let c : ℝ := (r + 1) / s
      let x : ι → ℝ := fun _ => c
      have hsup : Finset.univ.sup' Finset.univ_nonempty x = c := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro _ _; exact le_rfl
        · obtain ⟨i₀⟩ := ‹Nonempty ι›
          exact Finset.le_sup' (f := x) (Finset.mem_univ i₀)
      have hval : x ⬝ᵥ y - Finset.univ.sup' Finset.univ_nonempty x = r + 1 := by
        rw [hsup]
        have hdot : x ⬝ᵥ y = c * ∑ i : ι, y i := by
          simp only [dotProduct, x, Finset.mul_sum]
        rw [hdot]
        have : c * (∑ i : ι, y i) - c = c * s := by simp [s]; ring
        rw [this, div_mul_cancel₀ _ hs]
      have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin ι) (maxFunc (ι := ι)) x y
      rw [dotProductBilin_apply, maxFunc_eq_coe_sup'] at hle
      have hlt :
          (r : EReal) < ((x ⬝ᵥ y - Finset.univ.sup' Finset.univ_nonempty x : ℝ) : EReal) := by
        rw [hval]
        exact_mod_cast lt_add_one r
      exact lt_of_lt_of_le hlt hle
    · push Not at hnn
      obtain ⟨i₀, hi₀⟩ := hnn
      let t : ℝ := max 0 ((r + 1) / (-y i₀))
      have ht : 0 ≤ t := le_max_left _ _
      let x : ι → ℝ := fun j => if j = i₀ then -t else 0
      have hsup : Finset.univ.sup' Finset.univ_nonempty x ≤ 0 := by
        rw [Finset.sup'_le_iff]
        intro j _
        by_cases hj : j = i₀
        · simp [x, hj, ht]
        · simp [x, hj]
      have hdot : x ⬝ᵥ y = t * (-y i₀) := by
        simp only [dotProduct, x, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        ring
      have hge : r + 1 ≤ x ⬝ᵥ y - Finset.univ.sup' Finset.univ_nonempty x := by
        have hpos : 0 < -y i₀ := neg_pos.mpr hi₀
        have ht2 : (r + 1) / (-y i₀) ≤ t := le_max_right _ _
        have hmul : r + 1 ≤ t * (-y i₀) := (div_le_iff₀ hpos).1 ht2
        linarith
      have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin ι) (maxFunc (ι := ι)) x y
      rw [dotProductBilin_apply, maxFunc_eq_coe_sup'] at hle
      have hlt :
          (r : EReal) < ((x ⬝ᵥ y - Finset.univ.sup' Finset.univ_nonempty x : ℝ) : EReal) := by
        exact_mod_cast (show r < x ⬝ᵥ y - Finset.univ.sup' Finset.univ_nonempty x by linarith)
      exact lt_of_lt_of_le hlt hle

/-- The Fenchel conjugate of the simplex indicator `barrierFn (probSimplex ι)` is `maxFunc`. -/
public theorem fenchelConj_barrier_probSimplex_eq_maxFunc {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : ι → ℝ) :
    fenchelConj (barrierFn (probSimplex ι)) θ = maxFunc θ := by
  classical
  apply le_antisymm
  · apply TauCeti.fenchelConjugate_le
    intro p
    by_cases hp : p ∈ probSimplex ι
    · rw [dotProductBilin_apply, barrierFn_of_mem hp, sub_zero, maxFunc_eq_coe_sup']
      have hdot : p ⬝ᵥ θ ≤ Finset.univ.sup' Finset.univ_nonempty θ := by
        calc
          p ⬝ᵥ θ = ∑ i : ι, p i * θ i := rfl
          _ ≤ ∑ i : ι, p i * Finset.univ.sup' Finset.univ_nonempty θ :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (f := θ) (Finset.mem_univ i)) (hp.1 i)
          _ = (∑ i : ι, p i) * Finset.univ.sup' Finset.univ_nonempty θ :=
            (Finset.sum_mul _ _ _).symm
          _ = Finset.univ.sup' Finset.univ_nonempty θ := by rw [hp.2, one_mul]
      exact_mod_cast hdot
    · simp [barrierFn_of_notMem hp]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty θ
    have hp : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ∈ probSimplex ι := single_mem_probSimplex i₀
    have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin ι)
      (barrierFn (probSimplex ι)) (Pi.single i₀ (1 : ℝ)) θ
    have hdot : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ⬝ᵥ θ = θ i₀ := by
      simp [dotProduct, Pi.single_apply]
    simp only [dotProductBilin_apply, hdot, barrierFn_of_mem hp, sub_zero] at hle
    rw [maxFunc_eq_coe_sup', hi₀]
    exact hle

/-! ### Strong Convexity / Smoothness Conjugate Duality (`main.tex:508–520`) -/

/-- When `f x = barrierFn S x + (f₀ x : EReal)` and `μStar ∈ S` maximizes `μ ↦ μ ⬝ᵥ θ - f₀ μ`
over `S`, the Fenchel conjugate evaluates to `(μStar ⬝ᵥ θ - f₀ μStar : EReal)`. -/
public theorem fenchelConj_eq_of_isMaxOn {n : ℕ} {S : Set (Fin n → ℝ)} {f₀ : (Fin n → ℝ) → ℝ}
    {θ μStar : Fin n → ℝ} (hμ : μStar ∈ S)
    (hmax : ∀ y ∈ S, y ⬝ᵥ θ - f₀ y ≤ μStar ⬝ᵥ θ - f₀ μStar) :
    fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) θ =
      ((μStar ⬝ᵥ θ - f₀ μStar : ℝ) : EReal) := by
  apply le_antisymm
  · apply TauCeti.fenchelConjugate_le
    intro y
    by_cases hy : y ∈ S
    · simp only [dotProductBilin_apply, barrierFn_of_mem hy, zero_add]
      exact_mod_cast hmax y hy
    · simp [barrierFn_of_notMem hy]
  · have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin (Fin n))
      (fun x => barrierFn S x + (f₀ x : EReal)) μStar θ
    simpa [dotProductBilin_apply, barrierFn_of_mem hμ] using hle

/-- First-order $(1/\eta)$-strong convexity together with first-order optimality at `μ ∈ S`
implies $(1/\eta)$-quadratic growth of `y ↦ f₀ y - y ⬝ᵥ θ` around `μ`. -/
public theorem quadraticGrowth_of_isStronglyConvexWrt {n : ℕ} {S : Set (Fin n → ℝ)}
    {N : (Fin n → ℝ) → ℝ} {η : ℝ} {f₀ : (Fin n → ℝ) → ℝ}
    {gradf : (Fin n → ℝ) → (Fin n → ℝ)} {θ μ : Fin n → ℝ}
    (hsc : IsStronglyConvexWrt S N (1 / η) f₀ gradf) (hμ : μ ∈ S)
    (hopt : ∀ y ∈ S, 0 ≤ (y - μ) ⬝ᵥ (gradf μ - θ)) :
    ∀ y ∈ S, (f₀ μ - μ ⬝ᵥ θ) + (1 / (2 * η)) * N (y - μ) ^ 2 ≤ f₀ y - y ⬝ᵥ θ := by
  intro y hy
  have h1 := hsc μ hμ y hy
  have h2 := hopt y hy
  have hlin : (y - μ) ⬝ᵥ (gradf μ - θ) = (y - μ) ⬝ᵥ gradf μ - (y ⬝ᵥ θ - μ ⬝ᵥ θ) := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
  have hcoeff : (1 / η) / 2 = 1 / (2 * η) := by ring
  rw [hcoeff] at h1
  linarith

/-- Midpoint $(1/\eta)$-strong convexity on a convex set `S` implies quadratic growth at any
minimizer `μ ∈ S` of `y ↦ f₀ y - y ⬝ᵥ θ`. -/
public theorem quadraticGrowth_of_midpointStrongConvex {n : ℕ} {S : Set (Fin n → ℝ)}
    {N : (Fin n → ℝ) → ℝ} {η : ℝ} {f₀ : (Fin n → ℝ) → ℝ} {θ μ : Fin n → ℝ}
    (hS : Convex ℝ S) (hμ : μ ∈ S)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f₀ ((1 - t) • x + t • y) ≤
        (1 - t) * f₀ x + t * f₀ y - (1 / (2 * η)) * t * (1 - t) * N (y - x) ^ 2)
    (hmin : ∀ y ∈ S, f₀ μ - μ ⬝ᵥ θ ≤ f₀ y - y ⬝ᵥ θ) :
    ∀ y ∈ S, (f₀ μ - μ ⬝ᵥ θ) + (1 / (2 * η)) * N (y - μ) ^ 2 ≤ f₀ y - y ⬝ᵥ θ := by
  intro y hy
  set q : ℝ := (1 / (2 * η)) * N (y - μ) ^ 2
  have hstep : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 - t) * q ≤ (f₀ y - y ⬝ᵥ θ) - (f₀ μ - μ ⬝ᵥ θ) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hmem : (1 - t) • μ + t • y ∈ S := hS hμ hy ht1 (le_of_lt ht0) (by ring)
    have hopt := hmin ((1 - t) • μ + t • y) hmem
    have hconv := hmid μ hμ y hy t ⟨le_of_lt ht0, le_of_lt ht.2⟩
    have hdot : ((1 - t) • μ + t • y) ⬝ᵥ θ = (1 - t) * (μ ⬝ᵥ θ) + t * (y ⬝ᵥ θ) := by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
      simp [smul_eq_mul]
    have hqeq : (1 / (2 * η)) * t * (1 - t) * N (y - μ) ^ 2 = t * ((1 - t) * q) := by
      simp [q]; ring
    have hmul : t * ((1 - t) * q) ≤ t * ((f₀ y - y ⬝ᵥ θ) - (f₀ μ - μ ⬝ᵥ θ)) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ((f₀ μ - μ ⬝ᵥ θ) + q) - (f₀ y - y ⬝ᵥ θ)
  have hgap : 0 < gap := sub_pos.mpr hlt
  by_cases hq : q ≤ 0
  · have hmin' := hmin y hy
    linarith
  · push Not at hq
    let t : ℝ := min (1 / 2) (gap / (2 * q))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hgap (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_le : t * q ≤ gap / 2 := by
      have h1 : t ≤ gap / (2 * q) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hq)
      have hqne : q ≠ 0 := ne_of_gt hq
      have h3 : gap / (2 * q) * q = gap / 2 := by field_simp [hqne]
      linarith
    have hcontra := hstep t ⟨ht0, ht1⟩
    linarith

/-- Conjugate smoothness duality (`main.tex:508–511`): if `f = barrierFn S + f₀` has
`(1 / η)`-quadratic growth around `μStar θ ∈ S` with respect to `N` and `u ⬝ᵥ v ≤ N u * NStar v`,
then `(fenchelConj f).toReal` is `η`-smooth with respect to `NStar` with gradient `μStar`. -/
public theorem fenchelConj_isSmoothWrt_of_quadraticGrowth {n : ℕ} {S : Set (Fin n → ℝ)}
    {N NStar : (Fin n → ℝ) → ℝ} {η : ℝ} {f₀ : (Fin n → ℝ) → ℝ}
    {μStar : (Fin n → ℝ) → (Fin n → ℝ)}
    (hη : 0 < η)
    (hpair : ∀ u v : Fin n → ℝ, u ⬝ᵥ v ≤ N u * NStar v)
    (hμ : ∀ θ, μStar θ ∈ S)
    (hqg : ∀ θ, ∀ y ∈ S,
      (f₀ (μStar θ) - μStar θ ⬝ᵥ θ) + (1 / (2 * η)) * N (y - μStar θ) ^ 2 ≤ f₀ y - y ⬝ᵥ θ) :
    IsSmoothWrt Set.univ NStar η
      (fun θ => (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) θ).toReal) μStar := by
  intro θ _ θ' _
  have hmax : ∀ τ, ∀ y ∈ S, y ⬝ᵥ τ - f₀ y ≤ μStar τ ⬝ᵥ τ - f₀ (μStar τ) := by
    intro τ y hy
    have hq := hqg τ y hy
    have hnn : 0 ≤ (1 / (2 * η)) * N (y - μStar τ) ^ 2 := by positivity
    linarith
  have hval : ∀ τ,
      (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) τ).toReal =
        μStar τ ⬝ᵥ τ - f₀ (μStar τ) := by
    intro τ
    rw [fenchelConj_eq_of_isMaxOn (hμ τ) (hmax τ)]
    rfl
  dsimp only
  rw [hval θ', hval θ]
  have hq := hqg θ (μStar θ') (hμ θ')
  have hp := hpair (μStar θ' - μStar θ) (θ' - θ)
  have hdot : (μStar θ' - μStar θ) ⬝ᵥ (θ' - θ) =
      μStar θ' ⬝ᵥ θ' - μStar θ' ⬝ᵥ θ - (θ' - θ) ⬝ᵥ μStar θ := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (θ' - θ) (μStar θ),
      dotProduct_sub]
  set a : ℝ := N (μStar θ' - μStar θ)
  set b : ℝ := NStar (θ' - θ)
  have hsq : a * b - (1 / (2 * η)) * a ^ 2 ≤ (η / 2) * b ^ 2 := by
    have hnn : 0 ≤ (a - η * b) ^ 2 / (2 * η) := by positivity
    have hid : (η / 2) * b ^ 2 - (a * b - (1 / (2 * η)) * a ^ 2) = (a - η * b) ^ 2 / (2 * η) := by
      have hη0 : η ≠ 0 := ne_of_gt hη
      field_simp [hη0]
      ring
    linarith
  linarith

/-- Fréchet differentiability of the smooth conjugate (`main.tex:512–518`): under the assumptions
of `fenchelConj_isSmoothWrt_of_quadraticGrowth` plus `NStar v ≤ C * ‖v‖`, the Fréchet derivative
of `θ ↦ (fenchelConj f θ).toReal` at `θ` is `v ↦ v ⬝ᵥ μStar θ`. -/
public theorem fenchelConj_hasFDerivAt_of_quadraticGrowth {n : ℕ} {S : Set (Fin n → ℝ)}
    {N NStar : (Fin n → ℝ) → ℝ} {η C : ℝ} {f₀ : (Fin n → ℝ) → ℝ}
    {μStar : (Fin n → ℝ) → (Fin n → ℝ)}
    (hη : 0 < η)
    (hNStar_nn : ∀ v, 0 ≤ NStar v)
    (hNStar_le : ∀ v, NStar v ≤ C * ‖v‖)
    (hpair : ∀ u v : Fin n → ℝ, u ⬝ᵥ v ≤ N u * NStar v)
    (hμ : ∀ θ, μStar θ ∈ S)
    (hqg : ∀ θ, ∀ y ∈ S,
      (f₀ (μStar θ) - μStar θ ⬝ᵥ θ) + (1 / (2 * η)) * N (y - μStar θ) ^ 2 ≤ f₀ y - y ⬝ᵥ θ)
    (θ : Fin n → ℝ) :
    HasFDerivAt
      (fun τ => (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) τ).toReal)
      ((dotProductBilin (Fin n) (μStar θ)).toContinuousLinearMap) θ := by
  have hsmooth := fenchelConj_isSmoothWrt_of_quadraticGrowth hη hpair hμ hqg
  have hmax : ∀ τ, ∀ y ∈ S, y ⬝ᵥ τ - f₀ y ≤ μStar τ ⬝ᵥ τ - f₀ (μStar τ) := by
    intro τ y hy
    have hq := hqg τ y hy
    have hnn : 0 ≤ (1 / (2 * η)) * N (y - μStar τ) ^ 2 := by positivity
    linarith
  have hval : ∀ τ,
      (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) τ).toReal =
        μStar τ ⬝ᵥ τ - f₀ (μStar τ) := by
    intro τ
    rw [fenchelConj_eq_of_isMaxOn (hμ τ) (hmax τ)]
    rfl
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := (η / 2) * C ^ 2
  have hK : 0 ≤ K := by positivity
  have hδ : 0 < c / (K + 1) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hup := hsmooth θ (Set.mem_univ θ) (θ + h) (Set.mem_univ _)
  have hclm : (dotProductBilin (Fin n) (μStar θ)).toContinuousLinearMap h = μStar θ ⬝ᵥ h := by
    simp
  have hlow : (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) θ).toReal +
      h ⬝ᵥ μStar θ ≤
      (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) (θ + h)).toReal := by
    rw [hval θ, hval (θ + h)]
    have hm := hmax (θ + h) (μStar θ) (hμ θ)
    rw [dotProduct_add] at hm
    rw [dotProduct_comm h (μStar θ)]
    linarith
  have hdiff_nn : 0 ≤
      (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) (θ + h)).toReal -
      (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) θ).toReal -
      (dotProductBilin (Fin n) (μStar θ)).toContinuousLinearMap h := by
    rw [hclm, dotProduct_comm (μStar θ) h]
    linarith
  have hdiff_le :
      (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) (θ + h)).toReal -
      (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) θ).toReal -
      (dotProductBilin (Fin n) (μStar θ)).toContinuousLinearMap h ≤
        K * ‖h‖ ^ 2 := by
    rw [hclm, dotProduct_comm (μStar θ) h]
    dsimp only at hup
    have hsub : (θ + h) - θ = h := add_sub_cancel_left θ h
    rw [hsub] at hup
    have hsq : NStar h ^ 2 ≤ (C * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (hNStar_nn h) (hNStar_le h) 2
    have hKeq : (η / 2) * (C * ‖h‖) ^ 2 = K * ‖h‖ ^ 2 := by simp [K]; ring
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
  have hbound : K * ‖h‖ ≤ c := by
    have h1 : K * ‖h‖ ≤ (K + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
    have h2 : (K + 1) * ‖h‖ ≤ c := by
      have := (lt_div_iff₀' (show (0 : ℝ) < K + 1 by linarith)).1 hh
      linarith
    linarith
  calc
    (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) (θ + h)).toReal -
        (fenchelConj (fun x => barrierFn S x + (f₀ x : EReal)) θ).toReal -
        (dotProductBilin (Fin n) (μStar θ)).toContinuousLinearMap h
      ≤ K * ‖h‖ ^ 2 := hdiff_le
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg h)

/-! ### Algebraic Interior vs. Topological Interior in Finite Dimensions (Footnote 1) -/

/-- Auxiliary simplex-ball lemma: if `w ∈ S` and `w ± δ • e_i ∈ S` for all `i : Fin n` with
`0 < δ` and `S` convex, then `Metric.ball w (δ / max n 1) ⊆ S`. -/
private lemma ball_subset_of_axis_mem {n : ℕ} {S : Set (Fin n → ℝ)} (hS : Convex ℝ S)
    {w : Fin n → ℝ} (hw : w ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ i : Fin n, w + δ • Pi.single i (1 : ℝ) ∈ S)
    (hneg : ∀ i : Fin n, w + (-δ) • Pi.single i (1 : ℝ) ∈ S) :
    Metric.ball w (δ / max (n : ℝ) 1) ⊆ S := by
  classical
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let a : Fin n → ℝ := fun i => |y i - w i| / δ
  let p : Fin n → (Fin n → ℝ) := fun i =>
    if 0 ≤ y i - w i then w + δ • Pi.single i (1 : ℝ) else w + (-δ) • Pi.single i (1 : ℝ)
  have ha_nn : ∀ i, 0 ≤ a i := fun i => div_nonneg (abs_nonneg _) (le_of_lt hδ)
  have hp_mem : ∀ i, p i ∈ S := fun i => by
    dsimp [p]
    split_ifs
    · exact hpos i
    · exact hneg i
  have hsum_le : ∑ i : Fin n, a i ≤ 1 := by
    have hm : 0 < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc
      ∑ i : Fin n, a i ≤ ∑ _i : Fin n, (δ / max (n : ℝ) 1) / δ := by
        refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (le_of_lt hδ)
        exact le_of_lt (lt_of_le_of_lt (norm_le_pi_norm (y - w) i) hy)
      _ = (n : ℝ) * ((δ / max (n : ℝ) 1) / δ) := by simp
      _ = (n : ℝ) / max (n : ℝ) 1 := by
        have hδ0 : δ ≠ 0 := ne_of_gt hδ
        field_simp [hδ0]
      _ ≤ 1 := (div_le_one hm).mpr (le_max_left _ _)
  let a₀ : ℝ := 1 - ∑ i : Fin n, a i
  have ha₀_nn : 0 ≤ a₀ := sub_nonneg.mpr hsum_le
  have hy_eq : y = a₀ • w + ∑ i : Fin n, a i • p i := by
    ext j
    have hsum_eq :
        (∑ i : Fin n, a i • p i) j = (∑ i : Fin n, a i) * w j + (y j - w j) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : Fin n,
          a i * p i j = a i * w j + if j = i then (y i - w i) else 0 := by
        intro i
        have hδ0 : δ ≠ 0 := ne_of_gt hδ
        by_cases hji : j = i
        · subst hji
          by_cases hsign : 0 ≤ y j - w j
          · simp only [p, a, hsign, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
              smul_eq_mul, mul_one, abs_of_nonneg hsign]
            field_simp [hδ0]
          · simp only [p, a, hsign, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
              smul_eq_mul, mul_one, abs_of_neg (lt_of_not_ge hsign)]
            field_simp [hδ0]
            ring
        · by_cases hsign : 0 ≤ y i - w i
          · simp only [p, hsign, ↓reduceIte, hji, Pi.add_apply, Pi.smul_apply,
              Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero, add_zero]
          · simp only [p, hsign, ↓reduceIte, hji, Pi.add_apply, Pi.smul_apply,
              Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero, add_zero]
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum_eq, a₀]
    ring
  rw [hy_eq]
  let wt : Option (Fin n) → ℝ := fun o => Option.elim o a₀ a
  let pt : Option (Fin n) → (Fin n → ℝ) := fun o => Option.elim o w p
  have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ wt o := by
    rintro (_ | i) _
    · exact ha₀_nn
    · exact ha_nn i
  have hwt_sum : ∑ o : Option (Fin n), wt o = 1 := by
    rw [Fintype.sum_option]
    dsimp [wt, a₀]
    ring
  have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), pt o ∈ S := by
    rintro (_ | i) _
    · exact hw
    · exact hp_mem i
  have hcomb : a₀ • w + ∑ i : Fin n, a i • p i = ∑ o : Option (Fin n), wt o • pt o := by
    rw [Fintype.sum_option]
    rfl
  rw [hcomb]
  exact hS.sum_mem hwt_nn hwt_sum hpt_mem

/-- For any convex set `S ⊆ Fin n → ℝ`, the algebraic interior (`algInterior S`, Footnote 1 of
`main.tex:537–544`) coincides with the topological interior `interior S`. -/
public theorem algInterior_eq_interior_of_convex {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : Convex ℝ S) : algInterior S = interior S := by
  classical
  ext w
  constructor
  · intro hw
    by_cases hn : n = 0
    · subst hn
      have hS_univ : S = Set.univ := by
        ext z
        simp only [Set.mem_univ, iff_true]
        have : z = w := Subsingleton.elim z w
        exact this ▸ hw.1
      rw [hS_univ, interior_univ]
      exact Set.mem_univ w
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn))
      have hex_pos : ∀ i : Fin n, ∃ t : ℝ, 0 < t ∧
          ∀ τ ∈ Set.Icc (0 : ℝ) t, w + τ • Pi.single i (1 : ℝ) ∈ S :=
        fun i => hw.2 (Pi.single i (1 : ℝ))
      have hex_neg : ∀ i : Fin n, ∃ t : ℝ, 0 < t ∧
          ∀ τ ∈ Set.Icc (0 : ℝ) t, w + τ • (-Pi.single i (1 : ℝ)) ∈ S :=
        fun i => hw.2 (-Pi.single i (1 : ℝ))
      choose tpos htpos_gt htpos_mem using hex_pos
      choose tneg htneg_gt htneg_mem using hex_neg
      let δ : ℝ := Finset.univ.inf' hne (fun i => min (tpos i) (tneg i))
      have hδ : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro i _
        exact lt_min (htpos_gt i) (htneg_gt i)
      have hδ_pos : ∀ i, w + δ • Pi.single i (1 : ℝ) ∈ S := fun i => by
        have hle : δ ≤ tpos i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
        exact htpos_mem i δ ⟨le_of_lt hδ, hle⟩
      have hδ_neg : ∀ i, w + (-δ) • Pi.single i (1 : ℝ) ∈ S := fun i => by
        have hle : δ ≤ tneg i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_right _ _)
        have hm := htneg_mem i δ ⟨le_of_lt hδ, hle⟩
        simpa [smul_neg, neg_smul] using hm
      have hball := ball_subset_of_axis_mem hS hw.1 hδ hδ_pos hδ_neg
      have hrad : 0 < δ / max (n : ℝ) 1 :=
        div_pos hδ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      exact mem_interior.mpr ⟨Metric.ball w (δ / max (n : ℝ) 1), hball, Metric.isOpen_ball,
        Metric.mem_ball_self hrad⟩
  · intro hw
    refine ⟨interior_subset hw, fun v => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
    let t : ℝ := ε / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hε (by positivity)
    refine ⟨t, ht, fun τ hτ => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
    have h1 : τ * ‖v‖ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg v)
    have h2 : t * ‖v‖ < ε := by
      have hden : 0 < 2 * (‖v‖ + 1) := by positivity
      calc
        t * ‖v‖ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by simp [t]; ring
        _ < ε * 1 := by
          apply mul_lt_mul_of_pos_left _ hε
          rw [div_lt_one hden]
          linarith [norm_nonneg v]
        _ = ε := mul_one ε
    linarith

/-! ### Theorem 1: Fenchel Duality Theorem (`thm:strong_duality`, `main.tex:522–560`) -/

/-- Primal optimal value $\gamma = \inf_d (f(d) + g(A^\top d))$ of the Fenchel problem
(`eq:strong_duality`, `main.tex:530`). -/
public noncomputable def fenchelPrimalVal {k n : ℕ} (f : (Fin k → ℝ) → EReal)
    (g : (Fin n → ℝ) → EReal) (A : Matrix (Fin k) (Fin n) ℝ) : EReal :=
  ⨅ d : Fin k → ℝ, (f d + g (Aᵀ *ᵥ d))

/-- Dual optimal value $\rho = \sup_w (-f^\star(-A w) - g^\star(w))$ of the Fenchel problem
(`eq:strong_duality`, `main.tex:532`). -/
public noncomputable def fenchelDualVal {k n : ℕ} (f : (Fin k → ℝ) → EReal)
    (g : (Fin n → ℝ) → EReal) (A : Matrix (Fin k) (Fin n) ℝ) : EReal :=
  ⨆ w : Fin n → ℝ, (-fenchelConj f (-(A *ᵥ w)) - fenchelConj g w)

/-- Infimum characterization of `fenchelPrimalVal`. -/
public theorem fenchelPrimalVal_eq {k n : ℕ} (f : (Fin k → ℝ) → EReal)
    (g : (Fin n → ℝ) → EReal) (A : Matrix (Fin k) (Fin n) ℝ) :
    fenchelPrimalVal f g A = ⨅ d : Fin k → ℝ, (f d + g (Aᵀ *ᵥ d)) := by
  rfl

/-- Supremum characterization of `fenchelDualVal`. -/
public theorem fenchelDualVal_eq {k n : ℕ} (f : (Fin k → ℝ) → EReal)
    (g : (Fin n → ℝ) → EReal) (A : Matrix (Fin k) (Fin n) ℝ) :
    fenchelDualVal f g A = ⨆ w : Fin n → ℝ, (-fenchelConj f (-(A *ᵥ w)) - fenchelConj g w) := by
  rfl

/-- Helper: Fenchel-Young inequality in the form `-f^*(−A w) - g^*(w) ≤ f d + g (Aᵀ d)` for
functions `f, g : ℝ^d → (-∞, +∞]` with nonempty effective domains. -/
private lemma dual_term_le_primal_term {k n : ℕ} {f : (Fin k → ℝ) → EReal}
    {g : (Fin n → ℝ) → EReal} {A : Matrix (Fin k) (Fin n) ℝ}
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_dom : (effectiveDomain f).Nonempty) (hg_dom : (effectiveDomain g).Nonempty)
    (d : Fin k → ℝ) (w : Fin n → ℝ) :
    -fenchelConj f (-(A *ᵥ w)) - fenchelConj g w ≤ f d + g (Aᵀ *ᵥ d) := by
  obtain ⟨d₀, hd₀⟩ := hf_dom
  obtain ⟨y₀, hy₀⟩ := hg_dom
  have hfstar_nb : fenchelConj f (-(A *ᵥ w)) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (dotProductBilin (Fin k)) (ne_of_lt hd₀) _
  have hgstar_nb : fenchelConj g w ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (dotProductBilin (Fin n)) (ne_of_lt hy₀) _
  by_cases hfd : f d = ⊤
  · rw [hfd, EReal.top_add_of_ne_bot (hg_bot _)]
    exact le_top
  · by_cases hgd : g (Aᵀ *ᵥ d) = ⊤
    · rw [hgd, EReal.add_top_of_ne_bot (hf_bot _)]
      exact le_top
    · by_cases hfs : fenchelConj f (-(A *ᵥ w)) = ⊤
      · rw [hfs]
        have : -(⊤ : EReal) - fenchelConj g w = ⊥ := by
          change (⊥ : EReal) + (-fenchelConj g w) = ⊥
          exact EReal.bot_add _
        rw [this]
        exact bot_le
      · by_cases hgs : fenchelConj g w = ⊤
        · rw [hgs]
          have : -fenchelConj f (-(A *ᵥ w)) - (⊤ : EReal) = ⊥ := by
            change -fenchelConj f (-(A *ᵥ w)) + (⊥ : EReal) = ⊥
            exact EReal.add_bot _
          rw [this]
          exact bot_le
        · have h1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (dotProductBilin (Fin k))
            (f := f) (x := d) (y := -(A *ᵥ w)) hfd hfs
          have h2 := TauCeti.le_toReal_add_toReal_fenchelConjugate (dotProductBilin (Fin n))
            (f := g) (x := Aᵀ *ᵥ d) (y := w) hgd hgs
          simp only [dotProductBilin_apply, dotProduct_neg] at h1 h2
          have hadj : (Aᵀ *ᵥ d) ⬝ᵥ w = d ⬝ᵥ (A *ᵥ w) := transpose_mulVec_dotProduct A d w
          have hreal : -(fenchelConj f (-(A *ᵥ w))).toReal - (fenchelConj g w).toReal ≤
              (f d).toReal + (g (Aᵀ *ᵥ d)).toReal := by linarith
          rw [← EReal.coe_toReal hfd (hf_bot d), ← EReal.coe_toReal hgd (hg_bot _),
            ← EReal.coe_toReal hfs hfstar_nb, ← EReal.coe_toReal hgs hgstar_nb]
          exact_mod_cast hreal

/-- Theorem 1 (Weak Fenchel Duality, `thm:strong_duality`, `main.tex:534`): $\gamma \ge \rho$. -/
public theorem fenchel_weak_duality {k n : ℕ} {f : (Fin k → ℝ) → EReal}
    {g : (Fin n → ℝ) → EReal} (A : Matrix (Fin k) (Fin n) ℝ)
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_dom : (effectiveDomain f).Nonempty) (hg_dom : (effectiveDomain g).Nonempty) :
    fenchelDualVal f g A ≤ fenchelPrimalVal f g A := by
  unfold fenchelDualVal fenchelPrimalVal
  exact iSup_le fun w => le_iInf fun d => dual_term_le_primal_term hf_bot hg_bot hf_dom hg_dom d w

/-- Helper: the perturbed primal epigraph `E` used to prove Fenchel strong duality is convex. -/
private lemma convex_perturbed_epigraph {k n : ℕ} {f : (Fin k → ℝ) → EReal}
    {g : (Fin n → ℝ) → EReal} (A : Matrix (Fin k) (Fin n) ℝ)
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_conv : Convex ℝ {p : (Fin k → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : (Fin n → ℝ) × ℝ | ∃ d : Fin k → ℝ, f d + g (Aᵀ *ᵥ d + p.1) ≤ (p.2 : EReal)} := by
  rintro ⟨u₁, r₁⟩ ⟨d₁, h₁⟩ ⟨u₂, r₂⟩ ⟨d₂, h₂⟩ a b ha hb hab
  have hfd₁ : f d₁ ≠ ⊤ := by
    intro ht; rw [ht, EReal.top_add_of_ne_bot (hg_bot _)] at h₁
    exact not_lt_of_ge h₁ (EReal.coe_lt_top r₁)
  have hgd₁ : g (Aᵀ *ᵥ d₁ + u₁) ≠ ⊤ := by
    intro ht; rw [ht, EReal.add_top_of_ne_bot (hf_bot _)] at h₁
    exact not_lt_of_ge h₁ (EReal.coe_lt_top r₁)
  have hfd₂ : f d₂ ≠ ⊤ := by
    intro ht; rw [ht, EReal.top_add_of_ne_bot (hg_bot _)] at h₂
    exact not_lt_of_ge h₂ (EReal.coe_lt_top r₂)
  have hgd₂ : g (Aᵀ *ᵥ d₂ + u₂) ≠ ⊤ := by
    intro ht; rw [ht, EReal.add_top_of_ne_bot (hf_bot _)] at h₂
    exact not_lt_of_ge h₂ (EReal.coe_lt_top r₂)
  have hsum₁ : (f d₁).toReal + (g (Aᵀ *ᵥ d₁ + u₁)).toReal ≤ r₁ := by
    rw [← EReal.coe_toReal hfd₁ (hf_bot _), ← EReal.coe_toReal hgd₁ (hg_bot _)] at h₁
    exact_mod_cast h₁
  have hsum₂ : (f d₂).toReal + (g (Aᵀ *ᵥ d₂ + u₂)).toReal ≤ r₂ := by
    rw [← EReal.coe_toReal hfd₂ (hf_bot _), ← EReal.coe_toReal hgd₂ (hg_bot _)] at h₂
    exact_mod_cast h₂
  have hf1_epi : (d₁, (f d₁).toReal) ∈ {p : (Fin k → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    change f d₁ ≤ ((f d₁).toReal : EReal); rw [EReal.coe_toReal hfd₁ (hf_bot _)]
  have hf2_epi : (d₂, (f d₂).toReal) ∈ {p : (Fin k → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    change f d₂ ≤ ((f d₂).toReal : EReal); rw [EReal.coe_toReal hfd₂ (hf_bot _)]
  have hg1_epi :
      (Aᵀ *ᵥ d₁ + u₁, (g (Aᵀ *ᵥ d₁ + u₁)).toReal) ∈
        {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    change g (Aᵀ *ᵥ d₁ + u₁) ≤ ((g (Aᵀ *ᵥ d₁ + u₁)).toReal : EReal)
    rw [EReal.coe_toReal hgd₁ (hg_bot _)]
  have hg2_epi :
      (Aᵀ *ᵥ d₂ + u₂, (g (Aᵀ *ᵥ d₂ + u₂)).toReal) ∈
        {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    change g (Aᵀ *ᵥ d₂ + u₂) ≤ ((g (Aᵀ *ᵥ d₂ + u₂)).toReal : EReal)
    rw [EReal.coe_toReal hgd₂ (hg_bot _)]
  have hf_le : f (a • d₁ + b • d₂) ≤ ((a * (f d₁).toReal + b * (f d₂).toReal : ℝ) : EReal) :=
    hf_conv hf1_epi hf2_epi ha hb hab
  have hg_le : g (a • (Aᵀ *ᵥ d₁ + u₁) + b • (Aᵀ *ᵥ d₂ + u₂)) ≤
      ((a * (g (Aᵀ *ᵥ d₁ + u₁)).toReal + b * (g (Aᵀ *ᵥ d₂ + u₂)).toReal : ℝ) : EReal) :=
    hg_conv hg1_epi hg2_epi ha hb hab
  refine ⟨a • d₁ + b • d₂, ?_⟩
  have hlin : Aᵀ *ᵥ (a • d₁ + b • d₂) + (a • u₁ + b • u₂) =
      a • (Aᵀ *ᵥ d₁ + u₁) + b • (Aᵀ *ᵥ d₂ + u₂) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_add]
    abel
  change f (a • d₁ + b • d₂) + g (Aᵀ *ᵥ (a • d₁ + b • d₂) + (a • u₁ + b • u₂)) ≤
    ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [hlin]
  calc
    f (a • d₁ + b • d₂) + g (a • (Aᵀ *ᵥ d₁ + u₁) + b • (Aᵀ *ᵥ d₂ + u₂))
      ≤ ((a * (f d₁).toReal + b * (f d₂).toReal : ℝ) : EReal) +
          ((a * (g (Aᵀ *ᵥ d₁ + u₁)).toReal + b * (g (Aᵀ *ᵥ d₂ + u₂)).toReal : ℝ) : EReal) :=
        add_le_add hf_le hg_le
    _ = ((a * ((f d₁).toReal + (g (Aᵀ *ᵥ d₁ + u₁)).toReal) +
          b * ((f d₂).toReal + (g (Aᵀ *ᵥ d₂ + u₂)).toReal) : ℝ) : EReal) := by
        norm_cast; ring
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
        exact_mod_cast add_le_add (mul_le_mul_of_nonneg_left hsum₁ ha)
          (mul_le_mul_of_nonneg_left hsum₂ hb)

/-- Theorem 1 (Strong Fenchel Duality, `thm:strong_duality`, `main.tex:534–554`): if `f` and `g`
are convex functions into `(-∞, +∞]` and `0 ∈ algInterior (dom g - Aᵀ '' dom f)`, then
`fenchelPrimalVal f g A = fenchelDualVal f g A`, and when the common value is not `⊥`, the dual
supremum is attained. -/
public theorem fenchel_strong_duality {k n : ℕ} {f : (Fin k → ℝ) → EReal}
    {g : (Fin n → ℝ) → EReal} (A : Matrix (Fin k) (Fin n) ℝ)
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_conv : Convex ℝ {p : (Fin k → ℝ) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hqual : (0 : Fin n → ℝ) ∈ algInterior
      ((fun p : (Fin n → ℝ) × (Fin k → ℝ) => p.1 - Aᵀ *ᵥ p.2) ''
        (effectiveDomain g ×ˢ effectiveDomain f))) :
    fenchelPrimalVal f g A = fenchelDualVal f g A ∧
      (fenchelPrimalVal f g A ≠ ⊥ →
        ∃ w : Fin n → ℝ,
          -fenchelConj f (-(A *ᵥ w)) - fenchelConj g w = fenchelPrimalVal f g A) := by
  classical
  -- Step 1: Extract nonempty effective domains and finiteness upper bound at 0.
  obtain ⟨⟨y₀, d₀⟩, ⟨hy₀, hd₀⟩, h0eq⟩ := hqual.1
  have hf_dom : (effectiveDomain f).Nonempty := ⟨d₀, hd₀⟩
  have hg_dom : (effectiveDomain g).Nonempty := ⟨y₀, hy₀⟩
  have hweak := fenchel_weak_duality A hf_bot hg_bot hf_dom hg_dom
  by_cases hbot : fenchelPrimalVal f g A = ⊥
  · refine ⟨le_antisymm (hbot ▸ bot_le) hweak, fun h => (h hbot).elim⟩
  · have htop : fenchelPrimalVal f g A ≠ ⊤ := by
      have hy₀_eq : y₀ = Aᵀ *ᵥ d₀ := sub_eq_zero.mp h0eq
      have hle : fenchelPrimalVal f g A ≤ f d₀ + g (Aᵀ *ᵥ d₀) := iInf_le _ d₀
      have hlt : f d₀ + g (Aᵀ *ᵥ d₀) < ⊤ := by
        rw [← hy₀_eq]
        exact EReal.add_lt_top (ne_of_lt hd₀) (ne_of_lt hy₀)
      exact ne_of_lt (lt_of_le_of_lt hle hlt)
    set γ : ℝ := (fenchelPrimalVal f g A).toReal
    have hγ_eq : (γ : EReal) = fenchelPrimalVal f g A := EReal.coe_toReal htop hbot
    -- Step 2: Construct the convex perturbed epigraph `E` and show `interior E` is nonempty.
    let E : Set ((Fin n → ℝ) × ℝ) :=
      {p | ∃ d : Fin k → ℝ, f d + g (Aᵀ *ᵥ d + p.1) ≤ (p.2 : EReal)}
    have hE_conv : Convex ℝ E := convex_perturbed_epigraph A hf_bot hg_bot hf_conv hg_conv
    have hdom_mem : ∀ u, u ∈ (fun p : (Fin n → ℝ) × (Fin k → ℝ) => p.1 - Aᵀ *ᵥ p.2) ''
        (effectiveDomain g ×ˢ effectiveDomain f) → ∃ r : ℝ, (u, r) ∈ E := by
      rintro u ⟨⟨y, d⟩, ⟨hy, hd⟩, rfl⟩
      refine ⟨(f d).toReal + (g y).toReal, d, ?_⟩
      have heq : Aᵀ *ᵥ d + (y - Aᵀ *ᵥ d) = y := by abel
      rw [heq, ← EReal.coe_toReal (ne_of_lt hd) (hf_bot d),
        ← EReal.coe_toReal (ne_of_lt hy) (hg_bot y)]
      exact le_rfl
    have hball_E : ∃ (ρ M : ℝ), 0 < ρ ∧
        Metric.ball (0 : Fin n → ℝ) ρ ×ˢ Set.Ioi M ⊆ E := by
      obtain ⟨r₀, hr₀⟩ := hdom_mem 0 hqual.1
      by_cases hn : n = 0
      · refine ⟨1, r₀, zero_lt_one, ?_⟩
        rintro ⟨u, r⟩ ⟨_, hr⟩
        have hu : u = 0 := by ext i; exact Fin.elim0 (hn ▸ i)
        rw [hu]
        obtain ⟨d, hd⟩ := hr₀
        exact ⟨d, le_trans hd (by exact_mod_cast le_of_lt hr)⟩
      · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn))
        have hex_pos : ∀ i : Fin n, ∃ t : ℝ, 0 < t ∧
            ∀ τ ∈ Set.Icc (0 : ℝ) t, (0 : Fin n → ℝ) + τ • Pi.single i (1 : ℝ) ∈
              (fun p : (Fin n → ℝ) × (Fin k → ℝ) => p.1 - Aᵀ *ᵥ p.2) ''
                (effectiveDomain g ×ˢ effectiveDomain f) :=
          fun i => hqual.2 (Pi.single i (1 : ℝ))
        have hex_neg : ∀ i : Fin n, ∃ t : ℝ, 0 < t ∧
            ∀ τ ∈ Set.Icc (0 : ℝ) t, (0 : Fin n → ℝ) + τ • (-Pi.single i (1 : ℝ)) ∈
              (fun p : (Fin n → ℝ) × (Fin k → ℝ) => p.1 - Aᵀ *ᵥ p.2) ''
                (effectiveDomain g ×ˢ effectiveDomain f) :=
          fun i => hqual.2 (-Pi.single i (1 : ℝ))
        choose tpos htpos_gt htpos_mem using hex_pos
        choose tneg htneg_gt htneg_mem using hex_neg
        let δ : ℝ := Finset.univ.inf' hne (fun i => min (tpos i) (tneg i))
        have hδ : 0 < δ := by
          rw [Finset.lt_inf'_iff]; intro i _; exact lt_min (htpos_gt i) (htneg_gt i)
        have hpos_r : ∀ i : Fin n, ∃ r : ℝ, (δ • Pi.single i (1 : ℝ), r) ∈ E := fun i => by
          have hle : δ ≤ tpos i :=
            le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
          have hm := htpos_mem i δ ⟨le_of_lt hδ, hle⟩
          rw [zero_add] at hm
          exact hdom_mem _ hm
        have hneg_r : ∀ i : Fin n, ∃ r : ℝ, ((-δ) • Pi.single i (1 : ℝ), r) ∈ E := fun i => by
          have hle : δ ≤ tneg i :=
            le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_right _ _)
          have hm := htneg_mem i δ ⟨le_of_lt hδ, hle⟩
          rw [zero_add, smul_neg, ← neg_smul] at hm
          exact hdom_mem _ hm
        choose rpos hrpos using hpos_r
        choose rneg hrneg using hneg_r
        let M : ℝ := max r₀ (Finset.univ.sup' hne (fun i => max (rpos i) (rneg i)))
        have hslice_conv : Convex ℝ {u : Fin n → ℝ | (u, M) ∈ E} := by
          intro u₁ hu₁ u₂ hu₂ a b ha hb hab
          have h := hE_conv hu₁ hu₂ ha hb hab
          have hM : a * M + b * M = M := by linear_combination M * hab
          simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hM] using h
        have h0M : (0, M) ∈ E := by
          obtain ⟨d, hd⟩ := hr₀
          exact ⟨d, le_trans hd (by exact_mod_cast le_max_left r₀ _)⟩
        have hposM : ∀ i : Fin n, (0 : Fin n → ℝ) + δ • Pi.single i (1 : ℝ) ∈
            {u : Fin n → ℝ | (u, M) ∈ E} := fun i => by
          rw [zero_add]
          obtain ⟨d, hd⟩ := hrpos i
          have hle : rpos i ≤ M :=
            le_trans (le_max_left _ _)
              (le_trans (Finset.le_sup' (f := fun j => max (rpos j) (rneg j)) (Finset.mem_univ i))
                (le_max_right _ _))
          exact ⟨d, le_trans hd (by exact_mod_cast hle)⟩
        have hnegM : ∀ i : Fin n, (0 : Fin n → ℝ) + (-δ) • Pi.single i (1 : ℝ) ∈
            {u : Fin n → ℝ | (u, M) ∈ E} := fun i => by
          rw [zero_add]
          obtain ⟨d, hd⟩ := hrneg i
          have hle : rneg i ≤ M :=
            le_trans (le_max_right _ _)
              (le_trans (Finset.le_sup' (f := fun j => max (rpos j) (rneg j)) (Finset.mem_univ i))
                (le_max_right _ _))
          exact ⟨d, le_trans hd (by exact_mod_cast hle)⟩
        have hball := ball_subset_of_axis_mem hslice_conv h0M hδ hposM hnegM
        refine ⟨δ / max (n : ℝ) 1, M,
          div_pos hδ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), ?_⟩
        rintro ⟨u, r⟩ ⟨hu, hr⟩
        obtain ⟨d, hd⟩ := hball hu
        exact ⟨d, le_trans hd (by exact_mod_cast le_of_lt hr)⟩
    obtain ⟨ρ, M, hρ, hprod_sub⟩ := hball_E
    have hE_int : (interior E).Nonempty := by
      refine ⟨(0, M + 1), mem_interior.mpr ⟨Metric.ball (0 : Fin n → ℝ) ρ ×ˢ Set.Ioi M,
        hprod_sub, Metric.isOpen_ball.prod isOpen_Ioi, ⟨Metric.mem_ball_self hρ, lt_add_one M⟩⟩⟩
    have hnot_int : ((0 : Fin n → ℝ), γ) ∉ interior E := by
      intro hmem
      obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_interior.mp hmem
      have hnhds : U ∈ nhds ((0 : Fin n → ℝ), γ) := hU_open.mem_nhds hU_mem
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨V, hV, W, hW, hVW⟩ := hnhds
      obtain ⟨ε, hε, hballW⟩ := Metric.mem_nhds_iff.mp hW
      have h0V : (0 : Fin n → ℝ) ∈ V := mem_of_mem_nhds hV
      have hγW : γ - ε / 2 ∈ W := hballW (by
        rw [Metric.mem_ball, Real.dist_eq]
        have : γ - ε / 2 - γ = -(ε / 2) := by ring
        rw [this, abs_neg, abs_of_pos (half_pos hε)]
        linarith)
      have hpair_mem : ((0 : Fin n → ℝ), γ - ε / 2) ∈ V ×ˢ W := ⟨h0V, hγW⟩
      obtain ⟨d, hd⟩ := hU_sub (hVW hpair_mem)
      rw [add_zero] at hd
      have hle : (γ : EReal) ≤ ((γ - ε / 2 : ℝ) : EReal) := by
        rw [hγ_eq]
        exact le_trans (iInf_le _ d) hd
      have hreal : γ ≤ γ - ε / 2 := by exact_mod_cast hle
      linarith
    -- Step 3: Apply Hahn–Banach separation to obtain a supporting functional for `E` at `(0, γ)`.
    obtain ⟨L, hL_ne, hL_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hE_conv hnot_int hE_int
    set α : ℝ := L (0, 1)
    have hL0 : L (0, 0) = 0 := map_zero L
    have hL_split : ∀ (u : Fin n → ℝ) (r : ℝ), L (u, r) = L (u, 0) + α * r := by
      intro u r
      have hdecomp : (u, r) = (u, 0) + r • ((0 : Fin n → ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm]
    have hα_le : α ≤ 0 := by
      by_contra hα_pos
      push Not at hα_pos
      let r : ℝ := max (M + 1) (γ + 1)
      have hrE : ((0 : Fin n → ℝ), r) ∈ E :=
        hprod_sub (show ((0 : Fin n → ℝ), r) ∈ Metric.ball 0 ρ ×ˢ Set.Ioi M from
          ⟨Metric.mem_ball_self hρ, lt_of_lt_of_le (lt_add_one M) (le_max_left _ _)⟩)
      have hle := hL_le _ hrE
      rw [hL_split 0 r, hL_split 0 γ] at hle
      have hlt : γ < r := lt_of_lt_of_le (lt_add_one γ) (le_max_right _ _)
      nlinarith
    have hα_neg : α < 0 := by
      apply lt_of_le_of_ne hα_le
      intro hα0
      have hLu_zero : ∀ u : Fin n → ℝ, L (u, 0) = 0 := by
        intro u
        by_cases hu0 : u = 0
        · rw [hu0]; exact hL0
        · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          let s : ℝ := ρ / (2 * ‖u‖)
          have hs : 0 < s := div_pos hρ (by positivity)
          have hball_p : s • u ∈ Metric.ball (0 : Fin n → ℝ) ρ := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
            have hne : ‖u‖ ≠ 0 := ne_of_gt hu_pos
            have : ρ / (2 * ‖u‖) * ‖u‖ = ρ / 2 := by field_simp [hne]
            linarith
          have hball_m : (-s) • u ∈ Metric.ball (0 : Fin n → ℝ) ρ := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos hs]
            have hne : ‖u‖ ≠ 0 := ne_of_gt hu_pos
            have : ρ / (2 * ‖u‖) * ‖u‖ = ρ / 2 := by field_simp [hne]
            linarith
          have h1 := hL_le _ (hprod_sub (show (s • u, M + 1) ∈ Metric.ball 0 ρ ×ˢ Set.Ioi M from
            ⟨hball_p, lt_add_one M⟩))
          have h2 := hL_le _ (hprod_sub (show ((-s) • u, M + 1) ∈ Metric.ball 0 ρ ×ˢ Set.Ioi M from
            ⟨hball_m, lt_add_one M⟩))
          rw [hL_split (s • u) (M + 1), hL_split 0 γ, hα0, hL0] at h1
          rw [hL_split ((-s) • u) (M + 1), hL_split 0 γ, hα0, hL0] at h2
          simp only [zero_mul, add_zero] at h1 h2
          have h1' : s * L (u, 0) ≤ 0 := by
            have : (s • u, (0 : ℝ)) = s • (u, (0 : ℝ)) := by ext <;> simp
            rwa [this, map_smul, smul_eq_mul] at h1
          have h2' : (-s) * L (u, 0) ≤ 0 := by
            have : ((-s) • u, (0 : ℝ)) = (-s) • (u, (0 : ℝ)) := by ext <;> simp
            rwa [this, map_smul, smul_eq_mul] at h2
          nlinarith
      apply hL_ne
      apply ContinuousLinearMap.ext
      rintro ⟨u, r⟩
      rw [hL_split u r, hLu_zero u, hα0]
      simp
    -- Step 4: Construct dual maximizer `w` and conclude strong duality.
    let w : Fin n → ℝ := fun i => L (Pi.single i (1 : ℝ), 0) / (-α)
    have hw_dot : ∀ u : Fin n → ℝ, w ⬝ᵥ u = L (u, 0) / (-α) := by
      intro u
      have hu_decomp : (u, (0 : ℝ)) = ∑ i : Fin n, u i • (Pi.single i (1 : ℝ), (0 : ℝ)) := by
        apply Prod.ext
        · rw [Prod.fst_sum]
          ext j
          simp only [Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · rw [Prod.snd_sum]
          simp
      rw [hu_decomp, map_sum]
      simp only [dotProduct, w, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hE_ineq : ∀ u r, (u, r) ∈ E → γ ≤ r - w ⬝ᵥ u := by
      intro u r hur
      have hle := hL_le (u, r) hur
      rw [hL_split u r, hL_split 0 γ, hL0, zero_add] at hle
      have hneg_pos : 0 < -α := neg_pos.mpr hα_neg
      rw [hw_dot u]
      have hmul : L (u, 0) ≤ (r - γ) * (-α) := by linarith
      have hdiv : L (u, 0) / (-α) ≤ r - γ := (div_le_iff₀ hneg_pos).2 hmul
      linarith
    have hconj_bound : ∀ d y, d ∈ effectiveDomain f → y ∈ effectiveDomain g →
        (d ⬝ᵥ (-(A *ᵥ w)) - (f d).toReal) + (y ⬝ᵥ w - (g y).toReal) ≤ -γ := by
      intro d y hd hy
      have hu_mem : (y - Aᵀ *ᵥ d, (f d).toReal + (g y).toReal) ∈ E := by
        refine ⟨d, ?_⟩
        have heq : Aᵀ *ᵥ d + (y - Aᵀ *ᵥ d) = y := by abel
        rw [heq, ← EReal.coe_toReal (ne_of_lt hd) (hf_bot d),
          ← EReal.coe_toReal (ne_of_lt hy) (hg_bot y)]
        exact le_rfl
      have h1 := hE_ineq (y - Aᵀ *ᵥ d) ((f d).toReal + (g y).toReal) hu_mem
      have h2 : w ⬝ᵥ (y - Aᵀ *ᵥ d) = y ⬝ᵥ w + d ⬝ᵥ (-(A *ᵥ w)) := by
        rw [dotProduct_sub, dotProduct_comm w y, dotProduct_comm w (Aᵀ *ᵥ d),
          transpose_mulVec_dotProduct, dotProduct_neg]
        ring
      linarith
    have hfs_le : ∀ d, ((d ⬝ᵥ (-(A *ᵥ w)) : ℝ) : EReal) - f d ≤
        ((-γ - (y₀ ⬝ᵥ w - (g y₀).toReal) : ℝ) : EReal) := by
      intro d
      by_cases hd : f d = ⊤
      · simp [hd]
      · have hd_dom : d ∈ effectiveDomain f := lt_top_iff_ne_top.mpr hd
        have hb := hconj_bound d y₀ hd_dom hy₀
        rw [← EReal.coe_toReal hd (hf_bot d)]
        exact_mod_cast (show d ⬝ᵥ (-(A *ᵥ w)) - (f d).toReal ≤
          -γ - (y₀ ⬝ᵥ w - (g y₀).toReal) by linarith)
    have hfs_ne_top : fenchelConj f (-(A *ᵥ w)) ≠ ⊤ := by
      have hle : fenchelConj f (-(A *ᵥ w)) ≤
          ((-γ - (y₀ ⬝ᵥ w - (g y₀).toReal) : ℝ) : EReal) :=
        TauCeti.fenchelConjugate_le (dotProductBilin (Fin k)) (fun d => by
          simpa [dotProductBilin_apply] using hfs_le d)
      exact ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top _))
    have hfs_ne_bot : fenchelConj f (-(A *ᵥ w)) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (dotProductBilin (Fin k)) (ne_of_lt hd₀) _
    have hgs_le : ∀ y, ((y ⬝ᵥ w : ℝ) : EReal) - g y ≤
        ((-γ - (fenchelConj f (-(A *ᵥ w))).toReal : ℝ) : EReal) := by
      intro y
      by_cases hy : g y = ⊤
      · simp [hy]
      · have hy_dom : y ∈ effectiveDomain g := lt_top_iff_ne_top.mpr hy
        have hf_upper : fenchelConj f (-(A *ᵥ w)) ≤
            ((-γ - (y ⬝ᵥ w - (g y).toReal) : ℝ) : EReal) := by
          apply TauCeti.fenchelConjugate_le
          intro d
          by_cases hd : f d = ⊤
          · simp [hd]
          · have hb := hconj_bound d y (lt_top_iff_ne_top.mpr hd) hy_dom
            simp only [dotProductBilin_apply]
            rw [← EReal.coe_toReal hd (hf_bot d)]
            exact_mod_cast (show d ⬝ᵥ (-(A *ᵥ w)) - (f d).toReal ≤
              -γ - (y ⬝ᵥ w - (g y).toReal) by linarith)
        have hfr : (fenchelConj f (-(A *ᵥ w))).toReal ≤ -γ - (y ⬝ᵥ w - (g y).toReal) := by
          rw [← EReal.coe_toReal hfs_ne_top hfs_ne_bot] at hf_upper
          exact_mod_cast hf_upper
        rw [← EReal.coe_toReal hy (hg_bot y)]
        exact_mod_cast (show y ⬝ᵥ w - (g y).toReal ≤
          -γ - (fenchelConj f (-(A *ᵥ w))).toReal by linarith)
    have hgs_upper : fenchelConj g w ≤ ((-γ - (fenchelConj f (-(A *ᵥ w))).toReal : ℝ) : EReal) :=
      TauCeti.fenchelConjugate_le (dotProductBilin (Fin n)) (fun y => by
        simpa [dotProductBilin_apply] using hgs_le y)
    have hgs_ne_top : fenchelConj g w ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hgs_upper (EReal.coe_lt_top _))
    have hgs_ne_bot : fenchelConj g w ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (dotProductBilin (Fin n)) (ne_of_lt hy₀) _
    have hsum_conj : (fenchelConj f (-(A *ᵥ w))).toReal + (fenchelConj g w).toReal ≤ -γ := by
      rw [← EReal.coe_toReal hgs_ne_top hgs_ne_bot] at hgs_upper
      have : (fenchelConj g w).toReal ≤ -γ - (fenchelConj f (-(A *ᵥ w))).toReal := by
        exact_mod_cast hgs_upper
      linarith
    have hw_ge : fenchelPrimalVal f g A ≤ -fenchelConj f (-(A *ᵥ w)) - fenchelConj g w := by
      rw [← hγ_eq, ← EReal.coe_toReal hfs_ne_top hfs_ne_bot,
        ← EReal.coe_toReal hgs_ne_top hgs_ne_bot]
      exact_mod_cast (show γ ≤ -(fenchelConj f (-(A *ᵥ w))).toReal - (fenchelConj g w).toReal by
        linarith)
    have hw_le_dual : -fenchelConj f (-(A *ᵥ w)) - fenchelConj g w ≤ fenchelDualVal f g A :=
      le_iSup (fun u : Fin n → ℝ => -fenchelConj f (-(A *ᵥ u)) - fenchelConj g u) w
    have hw_eq : -fenchelConj f (-(A *ᵥ w)) - fenchelConj g w = fenchelPrimalVal f g A :=
      le_antisymm (le_trans hw_le_dual hweak) hw_ge
    refine ⟨le_antisymm (le_trans hw_ge hw_le_dual) hweak, fun _ => ⟨w, hw_eq⟩⟩

/-- Theorem 1 (Optimality Characterization, `thm:strong_duality`, `main.tex:555–559`): under
strong duality with finite common optimal value, `(dBar, wBar)` are primal and dual optimal
solutions if and only if `-A wBar ∈ ∂f(dBar)` and `wBar ∈ ∂g(Aᵀ dBar)`. -/
public theorem fenchel_optimality_iff {k n : ℕ} {f : (Fin k → ℝ) → EReal}
    {g : (Fin n → ℝ) → EReal} (A : Matrix (Fin k) (Fin n) ℝ)
    (hf_bot : ∀ d, f d ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_dom : (effectiveDomain f).Nonempty) (hg_dom : (effectiveDomain g).Nonempty)
    (hstrong : fenchelPrimalVal f g A = fenchelDualVal f g A)
    (hfin_bot : fenchelPrimalVal f g A ≠ ⊥) (hfin_top : fenchelPrimalVal f g A ≠ ⊤)
    (dBar : Fin k → ℝ) (wBar : Fin n → ℝ) :
    (f dBar + g (Aᵀ *ᵥ dBar) = fenchelPrimalVal f g A ∧
        -fenchelConj f (-(A *ᵥ wBar)) - fenchelConj g wBar = fenchelDualVal f g A) ↔
      -(A *ᵥ wBar) ∈ fenchelSubdiff f dBar ∧ wBar ∈ fenchelSubdiff g (Aᵀ *ᵥ dBar) := by
  obtain ⟨d₀, hd₀⟩ := hf_dom
  obtain ⟨y₀, hy₀⟩ := hg_dom
  have hfs_nb : fenchelConj f (-(A *ᵥ wBar)) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (dotProductBilin (Fin k)) (ne_of_lt hd₀) _
  have hgs_nb : fenchelConj g wBar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (dotProductBilin (Fin n)) (ne_of_lt hy₀) _
  constructor
  · rintro ⟨hp_opt, hd_opt⟩
    have heq : f dBar + g (Aᵀ *ᵥ dBar) = -fenchelConj f (-(A *ᵥ wBar)) - fenchelConj g wBar := by
      rw [hp_opt, hd_opt, hstrong]
    have hfd_nt : f dBar ≠ ⊤ := by
      intro ht; rw [ht, EReal.top_add_of_ne_bot (hg_bot _)] at hp_opt
      exact hfin_top hp_opt.symm
    have hgd_nt : g (Aᵀ *ᵥ dBar) ≠ ⊤ := by
      intro ht; rw [ht, EReal.add_top_of_ne_bot (hf_bot _)] at hp_opt
      exact hfin_top hp_opt.symm
    have hfs_nt : fenchelConj f (-(A *ᵥ wBar)) ≠ ⊤ := by
      intro ht
      rw [ht] at hd_opt
      have : -(⊤ : EReal) - fenchelConj g wBar = ⊥ := by
        change (⊥ : EReal) + (-fenchelConj g wBar) = ⊥
        exact EReal.bot_add _
      rw [this, ← hstrong] at hd_opt
      exact hfin_bot hd_opt.symm
    have hgs_nt : fenchelConj g wBar ≠ ⊤ := by
      intro ht
      rw [ht] at hd_opt
      have : -fenchelConj f (-(A *ᵥ wBar)) - (⊤ : EReal) = ⊥ := by
        change -fenchelConj f (-(A *ᵥ wBar)) + (⊥ : EReal) = ⊥
        exact EReal.add_bot _
      rw [this, ← hstrong] at hd_opt
      exact hfin_bot hd_opt.symm
    have h1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (dotProductBilin (Fin k))
      (f := f) (x := dBar) (y := -(A *ᵥ wBar)) hfd_nt hfs_nt
    have h2 := TauCeti.le_toReal_add_toReal_fenchelConjugate (dotProductBilin (Fin n))
      (f := g) (x := Aᵀ *ᵥ dBar) (y := wBar) hgd_nt hgs_nt
    simp only [dotProductBilin_apply, dotProduct_neg] at h1 h2
    have hadj : (Aᵀ *ᵥ dBar) ⬝ᵥ wBar = dBar ⬝ᵥ (A *ᵥ wBar) :=
      transpose_mulVec_dotProduct A dBar wBar
    have hsum_eq : (f dBar).toReal + (g (Aᵀ *ᵥ dBar)).toReal =
        -(fenchelConj f (-(A *ᵥ wBar))).toReal - (fenchelConj g wBar).toReal := by
      rw [← EReal.coe_toReal hfd_nt (hf_bot _), ← EReal.coe_toReal hgd_nt (hg_bot _),
        ← EReal.coe_toReal hfs_nt hfs_nb, ← EReal.coe_toReal hgs_nt hgs_nb] at heq
      exact_mod_cast heq
    have hf_eq : (f dBar).toReal + (fenchelConj f (-(A *ᵥ wBar))).toReal =
        dBar ⬝ᵥ (-(A *ᵥ wBar)) := by
      rw [dotProduct_neg]; linarith
    have hg_eq : (g (Aᵀ *ᵥ dBar)).toReal + (fenchelConj g wBar).toReal =
        (Aᵀ *ᵥ dBar) ⬝ᵥ wBar := by linarith
    constructor
    · rw [mem_fenchelSubdiff_iff_add_fenchelConj_eq]
      rw [← EReal.coe_toReal hfd_nt (hf_bot _), ← EReal.coe_toReal hfs_nt hfs_nb]
      exact_mod_cast hf_eq
    · rw [mem_fenchelSubdiff_iff_add_fenchelConj_eq]
      rw [← EReal.coe_toReal hgd_nt (hg_bot _), ← EReal.coe_toReal hgs_nt hgs_nb]
      exact_mod_cast hg_eq
  · rintro ⟨hf_sub, hg_sub⟩
    have hfd_nt : f dBar ≠ ⊤ :=
      TauCeti.ne_top_of_mem_subdifferential (dotProductBilin (Fin k)) hf_sub
    have hgd_nt : g (Aᵀ *ᵥ dBar) ≠ ⊤ :=
      TauCeti.ne_top_of_mem_subdifferential (dotProductBilin (Fin n)) hg_sub
    have hfs_nt : fenchelConj f (-(A *ᵥ wBar)) ≠ ⊤ :=
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (dotProductBilin (Fin k)) hf_sub
    have hgs_nt : fenchelConj g wBar ≠ ⊤ :=
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (dotProductBilin (Fin n)) hg_sub
    have hf_eq :=
      TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
        (dotProductBilin (Fin k)) hf_sub
    have hg_eq :=
      TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
        (dotProductBilin (Fin n)) hg_sub
    simp only [dotProductBilin_apply, dotProduct_neg] at hf_eq hg_eq
    have hadj : (Aᵀ *ᵥ dBar) ⬝ᵥ wBar = dBar ⬝ᵥ (A *ᵥ wBar) :=
      transpose_mulVec_dotProduct A dBar wBar
    have heq : f dBar + g (Aᵀ *ᵥ dBar) = -fenchelConj f (-(A *ᵥ wBar)) - fenchelConj g wBar := by
      rw [← EReal.coe_toReal hfd_nt (hf_bot _), ← EReal.coe_toReal hgd_nt (hg_bot _),
        ← EReal.coe_toReal hfs_nt hfs_nb, ← EReal.coe_toReal hgs_nt hgs_nb]
      exact_mod_cast (show (f dBar).toReal + (g (Aᵀ *ᵥ dBar)).toReal =
        -(fenchelConj f (-(A *ᵥ wBar))).toReal - (fenchelConj g wBar).toReal by linarith)
    have hge : fenchelPrimalVal f g A ≤ f dBar + g (Aᵀ *ᵥ dBar) := iInf_le _ dBar
    have hle : -fenchelConj f (-(A *ᵥ wBar)) - fenchelConj g wBar ≤ fenchelDualVal f g A :=
      le_iSup (fun u : Fin n → ℝ => -fenchelConj f (-(A *ᵥ u)) - fenchelConj g u) wBar
    constructor
    · exact le_antisymm (by rw [heq, hstrong]; exact hle) hge
    · exact le_antisymm hle (by rw [← heq, ← hstrong]; exact hge)

end Papers.arxiv_2310_12629
