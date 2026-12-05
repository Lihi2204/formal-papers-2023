module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Osipov, "Miura-like transformations between Bogoyavlensky lattices and inverse spectral
problems for band operators", arXiv:2307.00288, https://arxiv.org/abs/2307.00288. Original paper
copyright (c) 2023 Andrey Osipov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_00288.FiniteIntegrals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite Miura Transformations, Diagonal-Transpose Similarity, and Moment Identities

Direct and inverse finite Miura-like transformations between the finite multiplicative
Bogoyavlensky lattice `\eqref{probf}` and the finite additive Bogoyavlensky lattice
`\eqref{sumbf}`, diagonal-transpose similarity of $L1_{n_0 + p - 1}$ and $L2_{n_0}$,
characteristic-polynomial equality, finite moment identities `\eqref{miuS12}`–`\eqref{miuS21}`,
and conservation-law transfer (`arXiv:2307.00288`, Section 4, lines 1216–1228).

## Main declarations

- **Finite Direct and Inverse Miura Transformations**: `miuraForwardFin`,
  `miuraForwardFin_def`, `miuraForwardFin_apply`, `isSumbFinSol_miuraForwardFin`,
  `miuraInverseFin`, `miuraInverseFin_of_lt`, `miuraInverseFin_of_ge`,
  `miuraInverseFin_zero_of_lt`, `miuraInverseFin_ne_zero`, `miuraForwardFin_miuraInverseFin`,
  `isProbFinSol_miuraInverseFin`.
- **Spectral Similarity, Moment Identities, and First-Integral Transfer**:
  `diag_conj_transpose_matL1Fin_matL2Fin`, `charpoly_matL1Fin_eq_matL2Fin`,
  `finite_miura_moment_eq`, `finite_miura_converse_moment_eq`, `frcCTilde_eq_frcC_miura`.

## Source correspondence

Corresponds to `main.tex` (`lines 1216–1228`):
- Direct finite Miura map `\eqref{miuab}`: `miuraForwardFin`, `isSumbFinSol_miuraForwardFin`.
- Inverse finite Miura map `\eqref{invm211}`–`\eqref{invm212}`: `miuraInverseFin`,
  `miuraInverseFin_of_lt`, `miuraInverseFin_of_ge`, `miuraInverseFin_zero_of_lt`,
  `miuraInverseFin_ne_zero`, `miuraForwardFin_miuraInverseFin`, `isProbFinSol_miuraInverseFin`.
- Finite analog of Theorem 3 (`\eqref{miuS12}`, `\eqref{miuS21}`, characteristic polynomials, and
  `C = \tilde C`): `diag_conj_transpose_matL1Fin_matL2Fin`, `charpoly_matL1Fin_eq_matL2Fin`,
  `finite_miura_moment_eq`, `finite_miura_converse_moment_eq`, `frcCTilde_eq_frcC_miura`.
-/

namespace Papers.arxiv_2307_00288

public section

noncomputable section

open scoped BigOperators Matrix Topology

section FiniteMiura

private def extFin (N : ℕ) (x : Fin (N + 1) → ℂ) (k : ℕ) : ℂ :=
  if h : k ≤ N then x ⟨k, Nat.lt_succ_of_le h⟩ else 0

private lemma sum_fin_extFin_right (p n₀ : ℕ) (b : Fin (n₀ + 1) → ℂ) (i : Fin (n₀ + 1)) :
    ∑ u : Fin p, extFin n₀ b (i.1 + u.1 + 1) =
      ∑ j : Fin (min p (n₀ - i.1)), b ⟨i.1 + j.1 + 1, by omega⟩ := by
  have h1 : ∑ u : Fin p, extFin n₀ b (i.1 + u.1 + 1) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin p ↦ u.1 < min p (n₀ - i.1)),
        extFin n₀ b (i.1 + u.1 + 1) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    simp [extFin, show ¬(i.1 + u.1 + 1 ≤ n₀) by omega]
  rw [h1]
  exact Finset.sum_bij
    (fun u hu ↦ (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Fin (min p (n₀ - i.1))))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    (fun u hu ↦ by
      have := (Finset.mem_filter.mp hu).2
      simp only [extFin, show i.1 + u.1 + 1 ≤ n₀ by omega, ↓reduceDIte])

private lemma sum_fin_extFin_left (p n₀ : ℕ) (b : Fin (n₀ + 1) → ℂ) (i : Fin (n₀ + 1)) :
    ∑ u : Fin p, (if p ≤ i.1 + u.1 then extFin n₀ b (i.1 + u.1 - p) else 0) =
      ∑ j : Fin (min p i.1), b ⟨i.1 - (j.1 + 1), by omega⟩ := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij
    (fun u hu ↦
      (⟨p - 1 - u.1, by
        have hpu := (Finset.mem_filter.mp hu).2
        have hu_lt := u.isLt
        exact lt_min_iff.mpr ⟨by omega, by omega⟩⟩ : Fin (min p i.1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ _ u₂ _ h ↦ by
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨p - 1 - j.1, by
        have hlt := j.isLt; simp only [lt_min_iff] at hlt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hlt := j.isLt; simp only [lt_min_iff] at hlt; dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun u hu ↦ by
      have hpu := (Finset.mem_filter.mp hu).2
      simp only [extFin, show i.1 + u.1 - p ≤ n₀ by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega)

/-- Finite forward Miura transformation `b_i = a_i * a_{i+1} * ... * a_{i+p-1}` mapping a vector
`a : Fin (n₀ + p) → ℂ` (corresponding to `N = n₀ + p - 1`) to `b : Fin (n₀ + 1) → ℂ`. -/
def miuraForwardFin (p n₀ : ℕ) (a : Fin (n₀ + p) → ℂ) (i : Fin (n₀ + 1)) : ℂ :=
  ∏ s : Fin p, a ⟨i.1 + s.1, by omega⟩

theorem miuraForwardFin_def (p n₀ : ℕ) (a : Fin (n₀ + p) → ℂ) (i : Fin (n₀ + 1)) :
    miuraForwardFin p n₀ a i = ∏ s : Fin p, a ⟨i.1 + s.1, by omega⟩ := by rfl

@[simp, grind =] theorem miuraForwardFin_apply (p n₀ : ℕ) (a : Fin (n₀ + p) → ℂ)
    (i : Fin (n₀ + 1)) :
    miuraForwardFin p n₀ a i = ∏ s : Fin p, a ⟨i.1 + s.1, by omega⟩ := by rfl

/-- The finite Miura transformation maps any solution of the multiplicative finite Bogoyavlensky
lattice on `N = n₀ + p - 1` to a solution of the additive finite Bogoyavlensky lattice on `n₀`. -/
theorem isSumbFinSol_miuraForwardFin {p n₀ : ℕ} (hp : 1 ≤ p)
    {a : ℝ → Fin (n₀ + p) → ℂ} {s : Set ℝ}
    (ha : IsProbFinSol p (n₀ + p - 1) (fun t i ↦ a t (i.cast (by omega))) s) :
    IsSumbFinSol p n₀ (fun t ↦ miuraForwardFin p n₀ (a t)) s := by
  rw [isSumbFinSol_iff]
  refine ⟨fun t ht i ↦ Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_, fun t ht i ↦ ?_⟩
  · exact ha.ne_zero ht ⟨i.1 + u.1, by omega⟩
  · let a' : ℝ → Fin (n₀ + p - 1 + 1) → ℂ := fun τ j ↦ a τ (j.cast (by omega))
    let b : Fin (n₀ + 1) → ℂ := miuraForwardFin p n₀ (a t)
    have hprod : HasDerivWithinAt (fun τ ↦ ∏ u : Fin p, a τ ⟨i.1 + u.1, by omega⟩)
        (∑ u : Fin p, (∏ v ∈ Finset.univ.erase u, a t ⟨i.1 + v.1, by omega⟩) *
          probFinRhs p (n₀ + p - 1) (a' t) ⟨i.1 + u.1, by omega⟩) s t := by
      have h1 := HasDerivWithinAt.fun_finsetProd (u := (Finset.univ : Finset (Fin p)))
        fun u _ ↦ ha.hasDerivWithinAt ht ⟨i.1 + u.1, by omega⟩
      simp only [smul_eq_mul] at h1
      exact h1
    convert hprod using 1
    · rfl
    · have hterm : ∀ u : Fin p,
          (∏ v ∈ Finset.univ.erase u, a t ⟨i.1 + v.1, by omega⟩) *
            probFinRhs p (n₀ + p - 1) (a' t) ⟨i.1 + u.1, by omega⟩ =
          b i * (extFin n₀ b (i.1 + u.1 + 1) -
            if p ≤ i.1 + u.1 then extFin n₀ b (i.1 + u.1 - p) else 0) := fun u ↦ by
        rw [probFinRhs_apply, ← mul_assoc]
        have hmul : (∏ v ∈ Finset.univ.erase u, a t ⟨i.1 + v.1, by omega⟩) *
            a' t ⟨i.1 + u.1, by omega⟩ = b i := by
          change (∏ v ∈ Finset.univ.erase u, a t ⟨i.1 + v.1, by omega⟩) *
            a t ⟨i.1 + u.1, by omega⟩ = b i
          rw [mul_comm, Finset.mul_prod_erase Finset.univ
            (fun v : Fin p ↦ a t ⟨i.1 + v.1, by omega⟩) (Finset.mem_univ u)]
          rfl
        rw [hmul]; congr 1; congr 1
        · by_cases hR : i.1 + u.1 + p ≤ n₀ + p - 1
          · simp only [hR, ↓reduceDIte, extFin, show i.1 + u.1 + 1 ≤ n₀ by omega,
              b, miuraForwardFin_apply]
            refine Finset.prod_congr rfl fun j _ ↦ ?_; simp only [a']; congr 1; ext; dsimp; omega
          · simp [hR, extFin, show ¬(i.1 + u.1 + 1 ≤ n₀) by omega]
        · by_cases hL : p ≤ i.1 + u.1
          · simp only [hL, ↓reduceDIte, ↓reduceIte, extFin, show i.1 + u.1 - p ≤ n₀ by omega,
              b, miuraForwardFin_apply]
            refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
            simp only [a']; congr 1; ext; simp [Fin.revPerm]; omega
          · rw [dite_eq_right hL, ite_eq_right (fun h ↦ absurd h hL)]
      rw [sumbFinRhs_apply, ← sum_fin_extFin_right, ← sum_fin_extFin_left]
      simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]; rfl

/-- Finite inverse Miura transformation of order `p` (`2 ≤ p`, `2 * p - 1 ≤ n₀`), mapping a
trajectory `b : ℝ → Fin (n₀ + 1) → ℂ` and initial values `a₀ : Fin (p - 1) → ℂ` to
`a : ℝ → Fin (n₀ + p) → ℂ` via `a_i(t) = a_i(0) exp(∫_0^t b_{i+1}(τ) dτ)` for `i < p - 1` and
`a_i(t) = b_{i - p + 1}(t) / (a_{i - p + 1}(t) ... a_{i - 1}(t))` for `p - 1 ≤ i < n₀ + p`. -/
def miuraInverseFin (p n₀ : ℕ) (b : ℝ → Fin (n₀ + 1) → ℂ) (a₀ : Fin (p - 1) → ℂ)
    (t : ℝ) (i : Fin (n₀ + p)) : ℂ :=
  if h : i.1 < p - 1 then
    a₀ ⟨i.1, h⟩ * Complex.exp (∫ τ in (0 : ℝ)..t, extFin n₀ (b τ) (i.1 + 1))
  else
    extFin n₀ (b t) (i.1 - (p - 1)) /
      ∏ s : Fin (p - 1), miuraInverseFin p n₀ b a₀ t ⟨i.1 - (p - 1) + s.1, by omega⟩
termination_by i.1
decreasing_by
  have := s.isLt
  omega

/-- Value of `miuraInverseFin` on the initial indices `i.1 < p - 1`. -/
theorem miuraInverseFin_of_lt {p n₀ : ℕ} (hn₀ : p - 1 ≤ n₀) (b : ℝ → Fin (n₀ + 1) → ℂ)
    (a₀ : Fin (p - 1) → ℂ) (t : ℝ) {i : Fin (n₀ + p)} (hi : i.1 < p - 1) :
    miuraInverseFin p n₀ b a₀ t i =
      a₀ ⟨i.1, hi⟩ * Complex.exp (∫ τ in (0 : ℝ)..t, b τ ⟨i.1 + 1, by omega⟩) := by
  rw [miuraInverseFin, dite_eq_left hi]
  congr 2
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    simp only [extFin, show i.1 + 1 ≤ n₀ by omega, ↓reduceDIte]

/-- Forward recurrence of `miuraInverseFin` for `p - 1 ≤ i.1`. -/
theorem miuraInverseFin_of_ge {p n₀ : ℕ} (hp : 2 ≤ p) (b : ℝ → Fin (n₀ + 1) → ℂ)
    (a₀ : Fin (p - 1) → ℂ) (t : ℝ) {i : Fin (n₀ + p)} (hi : p - 1 ≤ i.1) :
    miuraInverseFin p n₀ b a₀ t i =
      b t ⟨i.1 - (p - 1), by omega⟩ /
        ∏ s : Fin (p - 1), miuraInverseFin p n₀ b a₀ t ⟨i.1 - (p - 1) + s.1, by omega⟩ := by
  rw [miuraInverseFin, dite_eq_right (not_lt.mpr hi)]
  simp only [extFin, show i.1 - (p - 1) ≤ n₀ by omega, ↓reduceDIte]

/-- At `t = 0`, `miuraInverseFin` recovers `a₀` on the initial indices `i.1 < p - 1`. -/
theorem miuraInverseFin_zero_of_lt {p n₀ : ℕ} (hn₀ : p - 1 ≤ n₀) (b : ℝ → Fin (n₀ + 1) → ℂ)
    (a₀ : Fin (p - 1) → ℂ) {i : Fin (n₀ + p)} (hi : i.1 < p - 1) :
    miuraInverseFin p n₀ b a₀ 0 i = a₀ ⟨i.1, hi⟩ := by
  rw [miuraInverseFin_of_lt hn₀ b a₀ 0 hi, intervalIntegral.integral_same,
    Complex.exp_zero, mul_one]

/-- Nowhere-vanishing of `miuraInverseFin` whenever `a₀` and `b t` are nowhere-vanishing. -/
theorem miuraInverseFin_ne_zero {p n₀ : ℕ} (hp : 2 ≤ p) (hn₀ : 2 * p - 1 ≤ n₀)
    {b : ℝ → Fin (n₀ + 1) → ℂ} {a₀ : Fin (p - 1) → ℂ} {t : ℝ}
    (ha₀ : ∀ j : Fin (p - 1), a₀ j ≠ 0) (hb : ∀ k : Fin (n₀ + 1), b t k ≠ 0)
    (i : Fin (n₀ + p)) :
    miuraInverseFin p n₀ b a₀ t i ≠ 0 := by
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hlt : m < p - 1
    · rw [miuraInverseFin_of_lt (by omega) b a₀ t hlt]
      exact mul_ne_zero (ha₀ ⟨m, hlt⟩) (Complex.exp_ne_zero _)
    · rw [miuraInverseFin_of_ge hp b a₀ t (not_lt.mp hlt)]
      refine div_ne_zero (hb _) (Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_)
      exact ih (m - (p - 1) + s.1) (by have := s.isLt; omega) (by omega)

/-- Right-inverse property: applying `miuraForwardFin` after `miuraInverseFin` recovers `b t`. -/
theorem miuraForwardFin_miuraInverseFin {p n₀ : ℕ} (hp : 2 ≤ p) (hn₀ : 2 * p - 1 ≤ n₀)
    {b : ℝ → Fin (n₀ + 1) → ℂ} {a₀ : Fin (p - 1) → ℂ} {t : ℝ}
    (ha₀ : ∀ j : Fin (p - 1), a₀ j ≠ 0) (hb : ∀ k : Fin (n₀ + 1), b t k ≠ 0) :
    miuraForwardFin p n₀ (miuraInverseFin p n₀ b a₀ t) = b t := by
  funext i
  let e : Fin p ≃ Fin ((p - 1) + 1) := finCongr (by omega)
  rw [miuraForwardFin_apply]
  have hprod : ∏ s : Fin p, miuraInverseFin p n₀ b a₀ t ⟨i.1 + s.1, by omega⟩ =
      ∏ u : Fin ((p - 1) + 1), miuraInverseFin p n₀ b a₀ t ⟨i.1 + u.1, by omega⟩ :=
    Fintype.prod_equiv e _ _ fun s ↦ rfl
  rw [hprod, Fin.prod_univ_castSucc,
    miuraInverseFin_of_ge hp b a₀ t (by dsimp; omega)]
  have hbi : (⟨i.1 + (Fin.last (p - 1)).1 - (p - 1), by dsimp; omega⟩ : Fin (n₀ + 1)) = i :=
    Fin.ext (by dsimp; omega)
  have hsub : (∏ s : Fin (p - 1),
      miuraInverseFin p n₀ b a₀ t ⟨i.1 + (Fin.castSucc s).1, by omega⟩) =
      ∏ s : Fin (p - 1),
        miuraInverseFin p n₀ b a₀ t ⟨i.1 + (Fin.last (p - 1)).1 - (p - 1) + s.1, by omega⟩ :=
    Finset.prod_congr rfl fun s _ ↦ by congr 1; ext; dsimp; omega
  have hne : (∏ s : Fin (p - 1),
      miuraInverseFin p n₀ b a₀ t ⟨i.1 + (Fin.last (p - 1)).1 - (p - 1) + s.1, by omega⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ miuraInverseFin_ne_zero hp hn₀ ha₀ hb _
  rw [hbi, hsub, mul_div_cancel₀ _ hne]

private lemma hasDerivWithinAt_intervalIntegral_Icc {a b t : ℝ} (ht : t ∈ Set.Icc a b)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc a b))
    (hint : IntervalIntegrable f MeasureTheory.volume 0 t) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, f u) (f t) (Set.Icc a b) t := by
  have : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hf.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume) measurableSet_Icc t)
    (hf t ht)

private lemma hasDerivWithinAt_intervalIntegral_fin {s : Set ℝ} (hs : Convex ℝ s)
    (h0 : (0 : ℝ) ∈ s) {f : ℝ → ℂ} (hf : ContinuousOn f s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, f u) (f t) s t := by
  have hint : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (hf.mono (hs.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  by_cases hlt : ∃ a ∈ s, a < t
  · by_cases hgt : ∃ c ∈ s, t < c
    · obtain ⟨a, ha, hat⟩ := hlt
      obtain ⟨c, hc, htc⟩ := hgt
      have hfoo := hf.mono (Set.Ioo_subset_Icc_self.trans (hs.ordConnected.out ha hc))
      exact (intervalIntegral.integral_hasDerivAt_right hint
        (hfoo.stronglyMeasurableAtFilter isOpen_Ioo t ⟨hat, htc⟩)
        (hfoo.continuousAt (isOpen_Ioo.mem_nhds ⟨hat, htc⟩))).hasDerivWithinAt
    · push Not at hgt
      obtain ⟨a, ha, hat⟩ := hlt
      refine (hasDerivWithinAt_intervalIntegral_Icc
        (Set.mem_Icc.mpr ⟨hat.le, le_rfl⟩ : t ∈ Set.Icc a t)
        (hf.mono (hs.ordConnected.out ha ht)) hint).mono_of_mem_nhdsWithin ?_
      refine Filter.mem_of_superset (inter_mem_nhdsWithin s (isOpen_Ioi.mem_nhds hat)) ?_
      exact fun x hx ↦ Set.mem_Icc.mpr ⟨le_of_lt hx.2, hgt x hx.1⟩
  · push Not at hlt
    by_cases hgt : ∃ c ∈ s, t < c
    · obtain ⟨c, hc, htc⟩ := hgt
      refine (hasDerivWithinAt_intervalIntegral_Icc
        (Set.mem_Icc.mpr ⟨le_rfl, htc.le⟩ : t ∈ Set.Icc t c)
        (hf.mono (hs.ordConnected.out ht hc)) hint).mono_of_mem_nhdsWithin ?_
      refine Filter.mem_of_superset (inter_mem_nhdsWithin s (isOpen_Iio.mem_nhds htc)) ?_
      exact fun x hx ↦ Set.mem_Icc.mpr ⟨hlt x hx.1, le_of_lt hx.2⟩
    · push Not at hgt
      have hs_eq : s = {t} := Set.Subset.antisymm
        (fun x hx ↦ Set.mem_singleton_iff.mpr (le_antisymm (hgt x hx) (hlt x hx)))
        (Set.singleton_subset_iff.mpr ht)
      rw [hs_eq, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
      simpa using (tendsto_pure_nhds
        (fun x' ↦ ‖x' - t‖⁻¹ * ‖((∫ u in (0 : ℝ)..x', f u) - ∫ u in (0 : ℝ)..t, f u) -
          (x' - t) • f t‖) t)

/-- The finite inverse Miura transformation produces a genuine solution of the multiplicative
finite Bogoyavlensky lattice `\eqref{probf}` on `N = n₀ + p - 1` whenever `b` solves
`\eqref{sumbf}` on a convex time interval `s` containing `0`. -/
theorem isProbFinSol_miuraInverseFin {p n₀ : ℕ} (hp : 2 ≤ p) (hn₀ : 2 * p - 1 ≤ n₀)
    {b : ℝ → Fin (n₀ + 1) → ℂ} {a₀ : Fin (p - 1) → ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hb : IsSumbFinSol p n₀ b s)
    (ha₀ : ∀ j : Fin (p - 1), a₀ j ≠ 0) :
    IsProbFinSol p (n₀ + p - 1)
      (fun t i ↦ miuraInverseFin p n₀ b a₀ t (i.cast (by omega))) s := by
  have hb_cont : ∀ j : Fin (n₀ + 1), ContinuousOn (fun τ ↦ b τ j) s := fun j t ht ↦
    (hb.hasDerivWithinAt ht j).continuousWithinAt
  have hmain : ∀ m : ℕ, ∀ (hm : m < n₀ + p) {t : ℝ} (ht : t ∈ s),
      HasDerivWithinAt (fun τ ↦ miuraInverseFin p n₀ b a₀ τ ⟨m, hm⟩)
        (probFinRhs p (n₀ + p - 1)
          (fun j ↦ miuraInverseFin p n₀ b a₀ t (j.cast (by omega))) ⟨m, by omega⟩) s t := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm t ht
      by_cases hlt : m < p - 1
      · have hcongr : ∀ τ ∈ s, miuraInverseFin p n₀ b a₀ τ ⟨m, hm⟩ =
            a₀ ⟨m, hlt⟩ * Complex.exp (∫ u in (0 : ℝ)..τ, b u ⟨m + 1, by omega⟩) :=
          fun τ _ ↦ miuraInverseFin_of_lt (by omega) b a₀ τ hlt
        have hint : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, b u ⟨m + 1, by omega⟩)
            (b t ⟨m + 1, by omega⟩) s t :=
          hasDerivWithinAt_intervalIntegral_fin hs h0 (hb_cont _) ht
        have hexp : HasDerivWithinAt
            (fun τ ↦ a₀ ⟨m, hlt⟩ * Complex.exp (∫ u in (0 : ℝ)..τ, b u ⟨m + 1, by omega⟩))
            (a₀ ⟨m, hlt⟩ *
              (Complex.exp (∫ u in (0 : ℝ)..t, b u ⟨m + 1, by omega⟩) *
                b t ⟨m + 1, by omega⟩)) s t :=
          (hint.cexp).const_mul _
        refine (hexp.congr hcongr (hcongr t ht)).congr_deriv ?_
        rw [probFinRhs_apply]
        simp only [Fin.cast_mk]
        rw [dite_eq_left (show m + p ≤ n₀ + p - 1 by omega),
          dite_eq_right (by omega), sub_zero]
        have hfwd := congrFun (miuraForwardFin_miuraInverseFin hp hn₀ ha₀ (hb.ne_zero ht))
          ⟨m + 1, by omega⟩
        rw [miuraForwardFin_apply] at hfwd
        rw [← hfwd, ← mul_assoc, ← hcongr t ht]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; ext; dsimp; omega
      · have hge : p - 1 ≤ m := not_lt.mp hlt
        let k : Fin (n₀ + 1) := ⟨m - (p - 1), by omega⟩
        have hk : k.1 = m - (p - 1) := rfl
        let P : ℝ → ℂ := fun τ ↦
          ∏ u : Fin (p - 1), miuraInverseFin p n₀ b a₀ τ ⟨m - (p - 1) + u.1, by omega⟩
        have hcongr : ∀ τ ∈ s, miuraInverseFin p n₀ b a₀ τ ⟨m, hm⟩ = b τ k / P τ :=
          fun τ _ ↦ miuraInverseFin_of_ge hp b a₀ τ hge
        have hP_ne : P t ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun u _ ↦
            miuraInverseFin_ne_zero hp hn₀ ha₀ (hb.ne_zero ht) _
        have hP_deriv : HasDerivWithinAt P
            (∑ u : Fin (p - 1),
              (∏ v ∈ Finset.univ.erase u,
                miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + v.1, by omega⟩) *
              probFinRhs p (n₀ + p - 1)
                (fun j ↦ miuraInverseFin p n₀ b a₀ t (j.cast (by omega)))
                ⟨m - (p - 1) + u.1, by omega⟩) s t := by
          have h1 := HasDerivWithinAt.fun_finsetProd (u := (Finset.univ : Finset (Fin (p - 1))))
            fun u _ ↦ ih (m - (p - 1) + u.1) (by have := u.isLt; omega) (by omega) ht
          simp only [smul_eq_mul] at h1
          exact h1
        have hP_simp : (∑ u : Fin (p - 1),
              (∏ v ∈ Finset.univ.erase u,
                miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + v.1, by omega⟩) *
              probFinRhs p (n₀ + p - 1)
                (fun j ↦ miuraInverseFin p n₀ b a₀ t (j.cast (by omega)))
                ⟨m - (p - 1) + u.1, by omega⟩) =
            P t * (∑ u : Fin (p - 1),
              ((if hR : m - (p - 1) + u.1 + p ≤ n₀ + p - 1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1 + j.1 + 1, by omega⟩
              else 0) -
              (if hL : p ≤ m - (p - 1) + u.1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1 - (j.1 + 1), by omega⟩
              else 0))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [probFinRhs_apply]
          simp only [Fin.cast_mk]
          rw [← mul_assoc]
          have hmul : (∏ v ∈ Finset.univ.erase u,
              miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + v.1, by omega⟩) *
              miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1, by omega⟩ = P t := by
            rw [mul_comm, Finset.mul_prod_erase Finset.univ
              (fun v : Fin (p - 1) ↦ miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + v.1, by omega⟩)
              (Finset.mem_univ u)]
          rw [hmul]
        have hdiv : HasDerivWithinAt (fun τ ↦ b τ k / P τ)
            ((sumbFinRhs p n₀ (b t) k * P t - b t k *
              (P t * (∑ u : Fin (p - 1),
                ((if hR : m - (p - 1) + u.1 + p ≤ n₀ + p - 1 then
                  ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1 + j.1 + 1, by omega⟩
                else 0) -
                (if hL : p ≤ m - (p - 1) + u.1 then
                  ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1 - (j.1 + 1), by omega⟩
                else 0))))) / (P t) ^ 2) s t :=
          (hb.hasDerivWithinAt ht k).div (hP_deriv.congr_deriv hP_simp) hP_ne
        refine (hdiv.congr hcongr (hcongr t ht)).congr_deriv ?_
        have hfwd : ∀ idx : Fin (n₀ + 1), b t idx =
            ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨idx.1 + j.1, by omega⟩ := fun idx ↦ by
          have := congrFun (miuraForwardFin_miuraInverseFin hp hn₀ ha₀ (hb.ne_zero ht)) idx
          simpa [miuraForwardFin_apply] using this.symm
        have hsum_b : sumbFinRhs p n₀ (b t) k =
            b t k * ((∑ u : Fin (p - 1),
              ((if hR : m - (p - 1) + u.1 + p ≤ n₀ + p - 1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1 + j.1 + 1, by omega⟩
              else 0) -
              (if hL : p ≤ m - (p - 1) + u.1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1 - (j.1 + 1), by omega⟩
              else 0))) +
            ((if hR : m + p ≤ n₀ + p - 1 then
              ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m + j.1 + 1, by omega⟩
            else 0) -
            (if hL : p ≤ m then
              ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (j.1 + 1), by omega⟩
            else 0))) := by
          rw [sumbFinRhs_apply]
          congr 1
          have hR_tot : (∑ u : Fin p,
              if hR : m - (p - 1) + u.1 + p ≤ n₀ + p - 1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t
                  ⟨m - (p - 1) + u.1 + j.1 + 1, by have := u.isLt; have := j.isLt; omega⟩
              else 0) =
              ∑ j : Fin (min p (n₀ - k.1)), b t ⟨k.1 + j.1 + 1, by omega⟩ := by
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun u : Fin p ↦ m - (p - 1) + u.1 + p ≤ n₀ + p - 1) Finset.univ)]
            · refine Finset.sum_bij
                (fun u hu ↦ (⟨u.1, by
                  have := (Finset.mem_filter.mp hu).2
                  exact lt_min_iff.mpr ⟨u.isLt, by omega⟩⟩ : Fin (min p (n₀ - k.1))))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun j _ ↦ ⟨⟨j.1, by have hlt := j.isLt; simp only [lt_min_iff] at hlt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have hlt := j.isLt; simp only [lt_min_iff] at hlt
                    have hj1 := hlt.1; have hj2 := hlt.2; dsimp; omega⟩,
                  Fin.ext rfl⟩)
                (fun u hu ↦ by
                  have hR := (Finset.mem_filter.mp hu).2
                  rw [dite_eq_left hR, hfwd]
                  refine Finset.prod_congr rfl fun j _ ↦ ?_
                  congr 1; ext; dsimp; omega)
            · intro u _ hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              exact dite_eq_right hnot
          have hL_tot : (∑ u : Fin p,
              if hL : p ≤ m - (p - 1) + u.1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t
                  ⟨m - (p - 1) + u.1 - (j.1 + 1), by have := u.isLt; omega⟩
              else 0) =
              ∑ j : Fin (min p k.1), b t ⟨k.1 - (j.1 + 1), by omega⟩ := by
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun u : Fin p ↦ p ≤ m - (p - 1) + u.1) Finset.univ)]
            · refine Finset.sum_bij
                (fun u hu ↦ (⟨p - 1 - u.1, by
                  have := (Finset.mem_filter.mp hu).2
                  exact lt_min_iff.mpr ⟨by omega, by omega⟩⟩ : Fin (min p k.1)))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun u₁ _ u₂ _ h ↦ by
                  have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
                (fun j _ ↦ ⟨⟨p - 1 - j.1, by
                    have hlt := j.isLt; simp only [lt_min_iff] at hlt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have hlt := j.isLt; simp only [lt_min_iff] at hlt
                    have hj1 := hlt.1; have hj2 := hlt.2; dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩)
                (fun u hu ↦ by
                  have hL := (Finset.mem_filter.mp hu).2
                  rw [dite_eq_left hL, hfwd]
                  refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
                  congr 1; ext; simp [Fin.revPerm]; omega)
            · intro u _ hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              exact dite_eq_right hnot
          let e : Fin p ≃ Fin ((p - 1) + 1) := finCongr (by omega)
          have hR_split : (∑ u : Fin p,
              if hR : m - (p - 1) + u.1 + p ≤ n₀ + p - 1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t
                  ⟨m - (p - 1) + u.1 + j.1 + 1, by have := u.isLt; have := j.isLt; omega⟩
              else 0) =
              (∑ u : Fin (p - 1),
                if hR : m - (p - 1) + u.1 + p ≤ n₀ + p - 1 then
                  ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1 + j.1 + 1, by omega⟩
                else 0) +
              (if hR : m + p ≤ n₀ + p - 1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m + j.1 + 1, by omega⟩
              else 0) := by
            refine (Fintype.sum_equiv e _
              (fun u : Fin ((p - 1) + 1) ↦
                if hR : m - (p - 1) + u.1 + p ≤ n₀ + p - 1 then
                  ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t
                    ⟨m - (p - 1) + u.1 + j.1 + 1, by have := u.isLt; have := j.isLt; omega⟩
                else 0) (fun _ ↦ rfl)).trans ?_
            rw [Fin.sum_univ_castSucc]
            congr 1
            have hlast : m - (p - 1) + (Fin.last (p - 1)).1 + p = m + p := by dsimp; omega
            by_cases hR : m + p ≤ n₀ + p - 1
            · rw [dite_eq_left (by omega), dite_eq_left hR]
              refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; ext; dsimp; omega
            · rw [dite_eq_right (by omega), dite_eq_right hR]
          have hL_split : (∑ u : Fin p,
              if hL : p ≤ m - (p - 1) + u.1 then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t
                  ⟨m - (p - 1) + u.1 - (j.1 + 1), by have := u.isLt; omega⟩
              else 0) =
              (∑ u : Fin (p - 1),
                if hL : p ≤ m - (p - 1) + u.1 then
                  ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (p - 1) + u.1 - (j.1 + 1), by omega⟩
                else 0) +
              (if hL : p ≤ m then
                ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t ⟨m - (j.1 + 1), by omega⟩
              else 0) := by
            refine (Fintype.sum_equiv e _
              (fun u : Fin ((p - 1) + 1) ↦
                if hL : p ≤ m - (p - 1) + u.1 then
                  ∏ j : Fin p, miuraInverseFin p n₀ b a₀ t
                    ⟨m - (p - 1) + u.1 - (j.1 + 1), by have := u.isLt; omega⟩
                else 0) (fun _ ↦ rfl)).trans ?_
            rw [Fin.sum_univ_castSucc]
            congr 1
            have hlast : m - (p - 1) + (Fin.last (p - 1)).1 = m := by dsimp; omega
            by_cases hL : p ≤ m
            · rw [dite_eq_left (by omega), dite_eq_left hL]
              refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; ext; dsimp; omega
            · rw [dite_eq_right (by omega), dite_eq_right hL]
          rw [← hR_tot, ← hL_tot, hR_split, hL_split, Finset.sum_sub_distrib]
          ring
        rw [hsum_b, probFinRhs_apply]
        simp only [Fin.cast_mk]
        have hval : miuraInverseFin p n₀ b a₀ t ⟨m, hm⟩ = b t k / P t :=
          miuraInverseFin_of_ge hp b a₀ t hge
        change _ = miuraInverseFin p n₀ b a₀ t ⟨m, hm⟩ * _
        rw [hval]
        field_simp [hP_ne]
        ring
  rw [isProbFinSol_iff]
  refine ⟨fun t ht i ↦ miuraInverseFin_ne_zero hp hn₀ ha₀ (hb.ne_zero ht) _, fun t ht i ↦ ?_⟩
  exact hmain i.1 (by omega) ht

/-- Diagonal-transpose similarity between `L1_{n₀ + p - 1}` and `L2_{n₀}` under the finite
Miura map: `D⁻¹ * L1_{n₀ + p - 1} * D = L2_{n₀}ᵀ` where `D_m = ∏_{s < m} a_s`. -/
theorem diag_conj_transpose_matL1Fin_matL2Fin {p n₀ : ℕ} (hp : 1 ≤ p)
    {a : Fin (n₀ + p) → ℂ} (ha : ∀ i, a i ≠ 0) :
    let e : Fin (n₀ + p + 1) ≃ Fin (n₀ + p - 1 + 2) := finCongr (by omega)
    let a' : Fin (n₀ + p - 1 + 1) → ℂ := fun i ↦ a (i.cast (by omega))
    let d : Fin (n₀ + p + 1) → ℂ := fun m ↦ ∏ s : Fin m.1, a ⟨s.1, by omega⟩
    (∀ i, d i ≠ 0) ∧
      ∀ i j : Fin (n₀ + p + 1),
        (d i)⁻¹ * ((matL1Fin p (n₀ + p - 1) a').submatrix e e i j) * d j =
          matL2Fin p n₀ (miuraForwardFin p n₀ a) j i := by
  intro e a' d
  have hd : ∀ i, d i ≠ 0 := fun i ↦ Finset.prod_ne_zero_iff.mpr fun s _ ↦ ha ⟨s.1, by omega⟩
  refine ⟨hd, fun i j ↦ ?_⟩
  simp only [Matrix.submatrix_apply, matL1Fin_apply, matL2Fin_apply, e, finCongr_apply,
    Fin.val_cast]
  by_cases h1 : j.1 = i.1 + p
  · simp only [h1, ↓reduceIte, show i.1 ≠ i.1 + p + 1 by omega, ↓reduceDIte, mul_one]
    have hdj : d j = d i * miuraForwardFin p n₀ a ⟨i.1, by omega⟩ := by
      have hprod : ∏ s : Fin (i.1 + p), a ⟨s.1, by omega⟩ =
          (∏ s : Fin i.1, a ⟨s.1, by omega⟩) * ∏ s : Fin p, a ⟨i.1 + s.1, by omega⟩ :=
        (Fintype.prod_equiv finSumFinEquiv.symm
          (fun s : Fin (i.1 + p) ↦ a ⟨s.1, by omega⟩)
          (fun x : Fin i.1 ⊕ Fin p ↦ a ⟨(finSumFinEquiv x).1, by omega⟩)
          fun s ↦ by simp).trans
          (Fintype.prod_sum_type
            (fun x : Fin i.1 ⊕ Fin p ↦ a ⟨(finSumFinEquiv x).1, by omega⟩))
      have hj : d j = ∏ s : Fin (i.1 + p), a ⟨s.1, by omega⟩ :=
        Fintype.prod_equiv (finCongr h1) _ _ fun s ↦ by simp
      exact hj.trans hprod
    rw [hdj, ← mul_assoc, inv_mul_cancel₀ (hd i), one_mul]
  · by_cases h2 : i.1 = j.1 + 1
    · simp only [h2, ↓reduceIte, ↓reduceDIte]
      rw [ite_eq_right (show j.1 ≠ j.1 + 1 + p by omega)]
      have hdi : d i = d j * a ⟨j.1, by omega⟩ := by
        have hprod : ∏ s : Fin (j.1 + 1), a ⟨s.1, by omega⟩ =
            (∏ s : Fin j.1, a ⟨s.1, by omega⟩) * a ⟨j.1, by omega⟩ :=
          Fin.prod_univ_castSucc _
        change ∏ s : Fin i.1, a ⟨s.1, by omega⟩ = _
        have hi : ∏ s : Fin i.1, a ⟨s.1, by omega⟩ = ∏ s : Fin (j.1 + 1), a ⟨s.1, by omega⟩ :=
          Fintype.prod_equiv (finCongr h2) _ _ fun s ↦ by simp
        rw [hi, hprod]
      have ha' : a' ⟨j.1, by omega⟩ = a ⟨j.1, by omega⟩ := rfl
      rw [ha', hdi]
      field_simp [hd j, ha ⟨j.1, by omega⟩]
    · simp [h1, h2]

/-- Equality of characteristic polynomials of `L1_{n₀ + p - 1}` and `L2_{n₀}` under the finite
Miura transformation. -/
theorem charpoly_matL1Fin_eq_matL2Fin {p n₀ : ℕ} (hp : 1 ≤ p)
    {a : Fin (n₀ + p) → ℂ} (ha : ∀ i, a i ≠ 0) :
    (matL1Fin p (n₀ + p - 1) (fun i ↦ a (i.cast (by omega)))).charpoly =
      (matL2Fin p n₀ (miuraForwardFin p n₀ a)).charpoly := by
  let e : Fin (n₀ + p + 1) ≃ Fin (n₀ + p - 1 + 2) := finCongr (by omega)
  obtain ⟨hd, hAB⟩ := diag_conj_transpose_matL1Fin_matL2Fin hp ha
  have hcp := BandOperator.charpoly_eq_of_diag_conj_transpose hd hAB
  have hre : ((matL1Fin p (n₀ + p - 1) (fun i ↦ a (i.cast (by omega)))).submatrix e e).charpoly =
      (matL1Fin p (n₀ + p - 1) (fun i ↦ a (i.cast (by omega)))).charpoly := by
    simpa [Matrix.reindex_apply] using
      Matrix.charpoly_reindex e.symm (matL1Fin p (n₀ + p - 1) (fun i ↦ a (i.cast (by omega))))
  exact hre.symm.trans hcp

/-- Finite moment transformation `\eqref{miuS12}` under the Miura map: for `l < p`,
`S_k^{l+1} / S_l^{l+1} = \tilde S_k^{l+1}`. -/
theorem finite_miura_moment_eq {p n₀ : ℕ} (hp : 1 ≤ p) (hn₀ : 2 * p - 1 ≤ n₀)
    {a : Fin (n₀ + p) → ℂ} (ha : ∀ i, a i ≠ 0) (k : ℕ) {l : ℕ} (hl : l < p) :
    momentL1Fin p (n₀ + p - 1) (fun i ↦ a (i.cast (by omega))) k l /
        momentL1Fin p (n₀ + p - 1) (fun i ↦ a (i.cast (by omega))) l l =
      momentL2Fin p n₀ (miuraForwardFin p n₀ a) k l := by
  let e : Fin (n₀ + p + 1) ≃ Fin (n₀ + p - 1 + 2) := finCongr (by omega)
  let a' : Fin (n₀ + p - 1 + 1) → ℂ := fun i ↦ a (i.cast (by omega))
  obtain ⟨hd, hAB⟩ := diag_conj_transpose_matL1Fin_matL2Fin hp ha
  have hpow := BandOperator.pow_apply_of_diag_conj_transpose hd hAB k
    ⟨l, by omega⟩ ⟨0, by omega⟩
  have hsubpow : ∀ m, (((matL1Fin p (n₀ + p - 1) a').submatrix e e) ^ m) =
      ((matL1Fin p (n₀ + p - 1) a') ^ m).submatrix e e := fun m ↦ by
    induction m with
    | zero => ext i j; simp [Matrix.one_apply, e]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]; ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv e _ _ fun s ↦ rfl
  rw [hsubpow k, Matrix.submatrix_apply] at hpow
  rw [momentL1Fin_of_lt p (n₀ + p - 1) a' k (by omega),
    momentL1Fin_self hp (by omega) a' hl, momentL2Fin_of_lt p n₀ _ k (by omega), hpow]
  have hd0 : (∏ s : Fin 0, a ⟨s.1, by omega⟩) = 1 := by simp
  have hsub : e ⟨l, by omega⟩ = ⟨l, by omega⟩ := Fin.ext rfl
  have hsub0 : e ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hd0, mul_one, hsub, hsub0, div_eq_inv_mul]
  rfl

/-- Finite converse moment transformation `\eqref{miuS21}` under `miuraInverseFin`: for `l < p`,
`S_k^{l+1}(t) = (∏_{j < l} a_j(0)) exp(∫_0^t (\tilde S_{l+p+1}^{l+1}(τ) - \tilde S_{p+1}^1(τ)) dτ)
\tilde S_k^{l+1}(t)`. -/
theorem finite_miura_converse_moment_eq {p n₀ : ℕ} (hp : 2 ≤ p) (hn₀ : 2 * p - 1 ≤ n₀)
    {b : ℝ → Fin (n₀ + 1) → ℂ} {a₀ : Fin (p - 1) → ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hb : IsSumbFinSol p n₀ b s)
    (ha₀ : ∀ j : Fin (p - 1), a₀ j ≠ 0) {t : ℝ} (ht : t ∈ s)
    {l : ℕ} (hl : l < p) (k : ℕ) :
    momentL1Fin p (n₀ + p - 1)
        (fun i ↦ miuraInverseFin p n₀ b a₀ t (i.cast (by omega))) k l =
      (∏ j : Fin l, a₀ ⟨j.1, by omega⟩) *
        Complex.exp (∫ τ in (0 : ℝ)..t,
          (momentL2Fin p n₀ (b τ) (l + p + 1) l -
            momentL2Fin p n₀ (b τ) (p + 1) 0)) *
        momentL2Fin p n₀ (b t) k l := by
  let a' : Fin (n₀ + p - 1 + 1) → ℂ :=
    fun i ↦ miuraInverseFin p n₀ b a₀ t (i.cast (by omega))
  have ha'_ne : ∀ i, a' i ≠ 0 := fun i ↦
    miuraInverseFin_ne_zero hp hn₀ ha₀ (hb.ne_zero ht) _
  have hself : momentL1Fin p (n₀ + p - 1) a' l l ≠ 0 := by
    rw [momentL1Fin_self (by omega) (by omega) a' hl]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha'_ne _
  have hdir := finite_miura_moment_eq (by omega) hn₀
    (fun i ↦ miuraInverseFin_ne_zero hp hn₀ ha₀ (hb.ne_zero ht) i) k hl
  have hfwd : miuraForwardFin p n₀ (miuraInverseFin p n₀ b a₀ t) = b t :=
    miuraForwardFin_miuraInverseFin hp hn₀ ha₀ (hb.ne_zero ht)
  rw [hfwd] at hdir
  change momentL1Fin p (n₀ + p - 1) a' k l / momentL1Fin p (n₀ + p - 1) a' l l =
    momentL2Fin p n₀ (b t) k l at hdir
  have hmul : momentL1Fin p (n₀ + p - 1) a' k l =
      momentL1Fin p (n₀ + p - 1) a' l l * momentL2Fin p n₀ (b t) k l := by
    rw [mul_comm]; exact (div_eq_iff hself).mp hdir
  rw [hmul, momentL1Fin_self (by omega) (by omega) a' hl]
  congr 1
  have hprod : ∏ j : Fin l, a' ⟨j.1, by omega⟩ =
      ∏ j : Fin l,
        (a₀ ⟨j.1, by omega⟩ *
          Complex.exp (∫ τ in (0 : ℝ)..t, b τ ⟨j.1 + 1, by have := j.isLt; omega⟩)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      have hj : j.1 < p - 1 := by have := j.isLt; omega
      exact miuraInverseFin_of_lt (by omega) b a₀ t (i := ⟨j.1, by omega⟩) hj
  have hb_cont : ∀ idx : Fin (n₀ + 1), ContinuousOn (fun τ ↦ b τ idx) s := fun idx τ hτ ↦
    (hb.hasDerivWithinAt hτ idx).continuousWithinAt
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin l)),
      IntervalIntegrable (fun τ ↦ b τ ⟨j.1 + 1, by have := j.isLt; omega⟩)
        MeasureTheory.volume 0 t :=
    fun j _ ↦ ((hb_cont ⟨j.1 + 1, by have := j.isLt; omega⟩).mono
      (hs.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  have hsum : ∀ τ : ℝ, (∑ j : Fin l, b τ ⟨j.1 + 1, by have := j.isLt; omega⟩) =
      momentL2Fin p n₀ (b τ) (l + p + 1) l - momentL2Fin p n₀ (b τ) (p + 1) 0 := fun τ ↦ by
    rw [momentL2Fin_add_p_add_one (by omega) hn₀ (b τ) hl,
      show p + 1 = 0 + p + 1 by omega,
      momentL2Fin_add_p_add_one (by omega) hn₀ (b τ) (by omega),
      Fin.sum_univ_succ, Fin.sum_univ_one]
    simp
  rw [hprod, Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← intervalIntegral.integral_finsetSum hint]
  simp_rw [hsum]

/-- Equality of finite-rank coefficients `\tilde C` and `C` under the finite Miura transformation.
-/
theorem frcCTilde_eq_frcC_miura {p n₀ : ℕ} (hp : 1 ≤ p) (hn₀ : 2 * p - 1 ≤ n₀)
    {a : Fin (n₀ + p) → ℂ} (ha : ∀ i, a i ≠ 0) (v : Fin (n₀ + p + 1)) :
    frcCTilde p n₀ (miuraForwardFin p n₀ a) v =
      frcC p (n₀ + p - 1) (fun i ↦ a (i.cast (by omega))) (v.cast (by omega)) := by
  have hb : ∀ i, miuraForwardFin p n₀ a i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ ha ⟨i.1 + s.1, by omega⟩
  have ha' : ∀ i : Fin (n₀ + p - 1 + 1), a (i.cast (by omega)) ≠ 0 := fun i ↦ ha _
  rw [proposition_frcCTilde_eq_neg_charpoly_coeff hp hb v,
    proposition_frcC_eq_neg_charpoly_coeff hp (by omega) ha' (v.cast (by omega)),
    charpoly_matL1Fin_eq_matL2Fin hp ha]
  congr 2; simp only [Fin.val_cast]; omega

end FiniteMiura

end

end

end Papers.arxiv_2307_00288
