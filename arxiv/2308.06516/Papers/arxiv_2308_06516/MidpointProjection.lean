module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert I McLachlan, "Runge--Kutta methods
   determined from extended phase space methods for Hamiltonian systems", arXiv:2308.06516,
   https://arxiv.org/abs/2308.06516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Dynamics.Flow.OfLipschitz
public import Papers.arxiv_2308_06516.DuplicatedHamiltonian

/-!
# The Midpoint Projection Method and Explicit Runge–Kutta Equivalence

Formalization of Section 2 (Proposition 1 part 1, explicit $(2s + 1)$-stage Runge–Kutta
equivalence, explicit $3 \times 3$ ($s = 1$) and $7 \times 7$ ($s = 3$) Butcher tableaus,
classical orders $2, 4, 4$, and the planar harmonic oscillator order-$5$ sharpness witness,
`extendedrk.tex` lines 92–184) of Robert I McLachlan, *"Runge--Kutta methods determined from
extended phase space methods for Hamiltonian systems"*, `arXiv:2308.06516v1`. Pseudosymplecticity
and pseudosymmetry of orders $2p + 1$ ($k = 5, 9, 9$) are formalized in `MidpointPseudosymplectic`.

For an $s$-stage symmetric leapfrog composition $\Psi_h = \prod_{i=1}^s \Phi_{\alpha_i h}$ on the
duplicated phase space $Z \times Z$, composing with the midpoint projection
$\pi(z, \hat{z}) = \frac{1}{2}(z + \hat{z})$ along the diagonal $z_0 \mapsto (z_0, z_0)$ defines
an explicit integrator $\varphi_h(z_0) = \pi(\Psi_h(z_0, z_0))$ on $Z$. We prove:
1. Exact equivalence of $\varphi_h$ with an explicit $(2s + 1)$-stage Runge–Kutta method
   `midpointProjectedTableau α`, together with the explicit $3 \times 3$ ($s = 1$) and $7 \times 7$
   ($s = 3$) Butcher tableaus from `extendedrk.tex` lines 139–148 and 162–178;
2. Preservation of classical order $2$ for $s = 1$ ($\alpha_1 = 1$) and classical order $4$ for
   Yoshida's $3$-stage and Suzuki's $5$-stage symmetric compositions;
3. A planar harmonic oscillator sharpness witness at $s = 1$ showing
   $\varphi_h^* \Omega - \Omega = \frac{1}{64} h^6 e_1^* \wedge e_2^*$.

## Main declarations

- `Papers.arxiv_2308_06516.midpointProj`,
  `Papers.arxiv_2308_06516.extendedPhaseMidpointProj`,
  `Papers.arxiv_2308_06516.extendedPhaseMidpointProj_eq_midpointProj`,
  `Papers.arxiv_2308_06516.midpointProjectedStep`,
  `Papers.arxiv_2308_06516.midpointRemainderStep`: midpoint projection on duplicated and extended
  phase spaces and symmetric/antisymmetric splitting of $\Psi_h(z_0, z_0)$.
- `Papers.arxiv_2308_06516.midpointProjectedTableau`,
  `Papers.arxiv_2308_06516.isNodeConsistent_midpointProjectedTableau`,
  `Papers.arxiv_2308_06516.isExplicit_midpointProjectedTableau`,
  `Papers.arxiv_2308_06516.midpointProjectedStep_eq_rkStep`,
  `Papers.arxiv_2308_06516.midpointProjectedTableau_one_entries`,
  `Papers.arxiv_2308_06516.midpointProjectedTableau_three_entries`: explicit $(2s+1)$-stage
  Runge–Kutta equivalence and explicit $s = 1, 3$ Butcher tableaus.
- `Papers.arxiv_2308_06516.hasSmoothLocalOrderFor_midpointProjectedStep`,
  `Papers.arxiv_2308_06516.hasSmoothLocalOrderFor_midpointProjectedStep_one`,
  `Papers.arxiv_2308_06516.hasSmoothLocalOrderFor_midpointProjectedStep_yoshidaTriple`,
  `Papers.arxiv_2308_06516.hasSmoothLocalOrderFor_midpointProjectedStep_suzukiFive`: classical
  orders $2, 4, 4$ (Proposition 1 part 1).
- `Papers.arxiv_2308_06516.harmonicOscillator_midpointProjectedStep_one_symplectic_defect`:
  order-$5$ pseudosymplecticity sharpness witness on the planar harmonic oscillator.

## Source correspondence

- `arXiv:2308.06516v1` (`extendedrk.tex`, Section 2):
  - Midpoint projection $\pi$ (lines 94, 126): `midpointProj`, `extendedPhaseMidpointProj`,
    `extendedPhaseMidpointProj_eq_midpointProj`.
  - Proposition 1 part 1 (lines 99–106): `midpointProjectedTableau`,
    `isExplicit_midpointProjectedTableau`, `midpointProjectedStep_eq_rkStep`,
    `hasSmoothLocalOrderFor_midpointProjectedStep_one`,
    `hasSmoothLocalOrderFor_midpointProjectedStep_yoshidaTriple`,
    `hasSmoothLocalOrderFor_midpointProjectedStep_suzukiFive`.
  - Explicit $s = 1$ and $s = 3$ Butcher tableaus and sharpness (lines 139–178):
    `midpointProjectedTableau_one_entries`, `midpointProjectedTableau_three_entries`,
    `harmonicOscillator_midpointProjectedStep_one_symplectic_defect`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Topology

namespace Papers.arxiv_2308_06516

/-! ### Midpoint Projection and Symmetric/Antisymmetric Splitting -/

section MidpointDefs
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- Midpoint projection `\pi(z, \hat{z}) = \frac{1}{2}(z + \hat{z})` on duplicated phase space
`Z × Z` (`extendedrk.tex` line 126). -/
noncomputable def midpointProj (w : Z × Z) : Z :=
  (1 / 2 : ℝ) • (w.1 + w.2)

/-- Definitional unfolding of `midpointProj`. -/
lemma midpointProj_def (w : Z × Z) :
    midpointProj w = (1 / 2 : ℝ) • (w.1 + w.2) := rfl

/-- Evaluation of `midpointProj` on pairs. -/
@[simp, grind =] lemma midpointProj_apply (z zHat : Z) :
    midpointProj (z, zHat) = (1 / 2 : ℝ) • (z + zHat) := rfl

/-- `midpointProj` fixes diagonal points `(z, z)`. -/
lemma midpointProj_diag (z : Z) :
    midpointProj (z, z) = z := by
  simp only [midpointProj_apply, ← two_smul ℝ, smul_smul]
  norm_num

/-- `midpointProj` annihilates anti-diagonal points `(z, -z)`. -/
lemma midpointProj_anti_diag (z : Z) :
    midpointProj (z, -z) = 0 := by
  simp

/-- Extended phase space midpoint projection `(q, x, p, y) ↦ (\frac{q+x}{2}, \frac{p+y}{2})` of
Luo et al. (`extendedrk.tex` line 94). -/
noncomputable def extendedPhaseMidpointProj (E : Type*) [AddCommGroup E] [Module ℝ E]
    (ζ : (E × E) × (E × E)) : E × E :=
  ((1 / 2 : ℝ) • (ζ.1.1 + ζ.1.2), (1 / 2 : ℝ) • (ζ.2.1 + ζ.2.2))

/-- Under `phaseToDuplicated`, `extendedPhaseMidpointProj` agrees with `midpointProj`. -/
theorem extendedPhaseMidpointProj_eq_midpointProj
    {E : Type*} [AddCommGroup E] [Module ℝ E] (ζ : (E × E) × (E × E)) :
    extendedPhaseMidpointProj E ζ = midpointProj (phaseToDuplicated E ζ) := by
  rcases ζ with ⟨⟨q, x⟩, ⟨p, y⟩⟩
  ext <;> simp [extendedPhaseMidpointProj, phaseToDuplicated_apply, midpointProj, add_comm]

/-- Midpoint-projected multi-stage extended leapfrog integrator
`\varphi_h(z₀) = \pi(\Psi_h(z₀, z₀))` (`extendedrk.tex` line 101). -/
noncomputable def midpointProjectedStep (f : Z → Z) (α : List ℝ) (h : ℝ) (z₀ : Z) : Z :=
  midpointProj (SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀))

/-- Definitional unfolding of `midpointProjectedStep`. -/
lemma midpointProjectedStep_def (f : Z → Z) (α : List ℝ) (h : ℝ) (z₀ : Z) :
    midpointProjectedStep f α h z₀ =
      midpointProj (SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀)) := rfl

/-- Anti-diagonal half-difference `\delta_h(z₀) = \frac{1}{2}(z₁ - \hat{z}₁)` measuring the
departure of `\Psi_h(z₀, z₀)` from the diagonal. -/
noncomputable def midpointRemainderStep (f : Z → Z) (α : List ℝ) (h : ℝ) (z₀ : Z) : Z :=
  (1 / 2 : ℝ) •
    ((SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀)).1 -
      (SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀)).2)

/-- Definitional unfolding of `midpointRemainderStep`. -/
lemma midpointRemainderStep_def (f : Z → Z) (α : List ℝ) (h : ℝ) (z₀ : Z) :
    midpointRemainderStep f α h z₀ =
      (1 / 2 : ℝ) •
        ((SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀)).1 -
          (SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀)).2) := rfl

/-- Decomposition `\Psi_h(z₀, z₀) = (\varphi_h(z₀) + \delta_h(z₀), \varphi_h(z₀) - \delta_h(z₀))`
into diagonal midpoint and anti-diagonal remainder. -/
theorem composeStep_diag_eq_add_sub (f : Z → Z) (α : List ℝ) (h : ℝ) (z₀ : Z) :
    SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀) =
      (midpointProjectedStep f α h z₀ + midpointRemainderStep f α h z₀,
        midpointProjectedStep f α h z₀ - midpointRemainderStep f α h z₀) := by
  rcases hcomp : SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀) with ⟨u, v⟩
  have hu : (2 : ℤ) • ((1 / 2 : ℝ) • u) = u := by rw [two_zsmul, ← add_smul]; norm_num
  have hv : (2 : ℤ) • ((1 / 2 : ℝ) • v) = v := by rw [two_zsmul, ← add_smul]; norm_num
  ext <;> simp only [midpointProjectedStep, midpointRemainderStep, hcomp, midpointProj,
    smul_add, smul_sub]
  · abel_nf; rw [hu]
  · abel_nf; rw [hv]

end MidpointDefs

/-! ### Explicit (2s + 1)-Stage Runge–Kutta Equivalence -/

section ExplicitButcherTableau

private lemma sum_fin_two_mul_add_one {M : Type*} [AddCommMonoid M] (s : ℕ)
    (g : Fin (2 * s + 1) → M) :
    (∑ j : Fin (2 * s + 1), g j) =
      (∑ m : Fin s, g ⟨2 * m.1 + 1, by omega⟩) +
      (∑ m : Fin s, g ⟨2 * m.1, by omega⟩) +
      g ⟨2 * s, by omega⟩ := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hcast : ∀ (n m : ℕ) (hnm : n = m) (f : Fin n → M),
        (∑ j, f j) = ∑ j : Fin m, f ⟨j.1, by omega⟩ := by
      rintro n m rfl f; rfl
    have hsplit2 : (∑ j : Fin (2 * (s + 1) + 1), g j) =
        (∑ j : Fin (2 * s + 1), g ⟨j.1, by omega⟩) +
          g ⟨2 * s + 1, by omega⟩ + g ⟨2 * (s + 1), by omega⟩ := by
      rw [hcast (2 * (s + 1) + 1) (((2 * s + 1) + 1) + 1) (by omega) g,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsplit2, ih (fun j ↦ g ⟨j.1, by omega⟩), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    dsimp only
    ac_rfl

/-- Stage coefficient matrix `A` of the `(2 * s + 1)`-stage explicit Runge–Kutta method equivalent
to the `s`-stage midpoint-projected leapfrog composition with weights `α : Fin s → ℝ`
(`extendedrk.tex` Proposition 1, lines 128–178). -/
noncomputable def midpointProjectedMatrix {s : ℕ} (α : Fin s → ℝ) :
    Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ :=
  Matrix.of fun i j ↦
    if hr : i.1 % 2 = 1 then
      if hm : j.1 % 2 = 0 ∧ j.1 < i.1 then
        let m : ℕ := j.1 / 2
        have hms : m < s := by omega
        (1 / 2 : ℝ) *
          ((if hm0 : 0 < m then α ⟨m - 1, by omega⟩ else 0) + α ⟨m, hms⟩)
      else 0
    else
      if hm : 0 < i.1 ∧ j.1 % 2 = 1 ∧ j.1 < i.1 then
        let m : ℕ := j.1 / 2
        have hms : m < s := by omega
        α ⟨m, hms⟩
      else 0

/-- Quadrature weights `b` of the `(2 * s + 1)`-stage explicit midpoint-projected Runge–Kutta
method (`extendedrk.tex` lines 146, 174). -/
noncomputable def midpointProjectedWeights {s : ℕ} (α : Fin s → ℝ) : Fin (2 * s + 1) → ℝ :=
  fun i ↦
    if hm : i.1 % 2 = 1 then
      let m : ℕ := i.1 / 2
      have hms : m < s := by omega
      (1 / 2 : ℝ) * α ⟨m, hms⟩
    else
      let m : ℕ := i.1 / 2
      (1 / 4 : ℝ) *
        ((if hm0 : 0 < m then α ⟨m - 1, by omega⟩ else 0) +
          (if hms : m < s then α ⟨m, hms⟩ else 0))

/-- Stage abscissae `c` of the `(2 * s + 1)`-stage explicit midpoint-projected Runge–Kutta
method (`extendedrk.tex` lines 142–144, 165–171). -/
noncomputable def midpointProjectedNodes {s : ℕ} (α : Fin s → ℝ) : Fin (2 * s + 1) → ℝ :=
  fun i ↦
    let r : ℕ := i.1 / 2
    (∑ m ∈ Finset.range r, if hms : m < s then α ⟨m, hms⟩ else 0) +
      if hr : i.1 % 2 = 1 then
        have hrs : r < s := by omega
        (1 / 2 : ℝ) * α ⟨r, hrs⟩
      else 0

/-- The `(2 * s + 1)`-stage explicit `ButcherTableau` corresponding to the `s`-stage midpoint
projected leapfrog composition with weights `α : Fin s → ℝ`. -/
noncomputable def midpointProjectedTableau {s : ℕ} (α : Fin s → ℝ) :
    ButcherTableau (2 * s + 1) where
  matrix := midpointProjectedMatrix α
  weights := midpointProjectedWeights α
  nodes := midpointProjectedNodes α

/-- `midpointProjectedTableau α` is strictly lower triangular (`ButcherTableau.IsExplicit`). -/
theorem isExplicit_midpointProjectedTableau {s : ℕ} (α : Fin s → ℝ) :
    (midpointProjectedTableau α).IsExplicit := by
  intro i j hij
  simp only [midpointProjectedTableau, midpointProjectedMatrix, Matrix.of_apply]
  have hnot : ¬ j < i := not_lt.mpr hij
  by_cases hr : i.1 % 2 = 1
  · simp [hr, hnot]
  · simp [hr, hnot]

private lemma sum_fin_lt_eq_sum_range {M : Type*} [AddCommMonoid M] {s r : ℕ}
    (hrs : r ≤ s) (g : ℕ → M) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin s ↦ m.1 < r), g m.1) =
      ∑ k ∈ Finset.range r, g k := by
  have hset : (Finset.univ.filter (fun m : Fin s ↦ m.1 < r)) =
      Finset.univ.map ⟨Fin.castLE hrs, Fin.castLE_injective hrs⟩ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hm ↦ ⟨⟨m.1, hm⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
  rw [hset]
  simp [Finset.sum_map, Fin.sum_univ_eq_sum_range]

/-- `midpointProjectedTableau α` satisfies node consistency `c_i = ∑_j a_{ij}`. -/
theorem isNodeConsistent_midpointProjectedTableau {s : ℕ} (α : Fin s → ℝ) :
    (midpointProjectedTableau α).IsNodeConsistent := by
  intro i
  have hi_lt : i.1 < 2 * s + 1 := i.2
  simp only [midpointProjectedTableau, midpointProjectedNodes, midpointProjectedMatrix,
    Matrix.of_apply]
  rcases Nat.even_or_odd' i.1 with ⟨r, hr_even | hr_odd⟩
  · have hmod : i.1 % 2 = 0 := by omega
    have hdiv : i.1 / 2 = r := by omega
    simp only [hmod, zero_ne_one, ↓reduceDIte, hdiv, add_zero]
    rw [sum_fin_two_mul_add_one]
    have h2 : (∑ m : Fin s,
        if hm : 0 < i.1 ∧ (2 * m.1) % 2 = 1 ∧ 2 * m.1 < i.1 then
          α ⟨(2 * m.1) / 2, by omega⟩
        else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hnot : ¬ (2 * m.1) % 2 = 1 := by omega
        simp
    have h3 : (if hm : 0 < i.1 ∧ (2 * s) % 2 = 1 ∧ 2 * s < i.1 then
        α ⟨(2 * s) / 2, by omega⟩ else 0) = 0 := by
      have hnot : ¬ (2 * s) % 2 = 1 := by omega
      simp
    rw [h2, add_zero, h3, add_zero]
    have hfilt : (∑ m : Fin s,
        if hm : 0 < i.1 ∧ (2 * m.1 + 1) % 2 = 1 ∧ 2 * m.1 + 1 < i.1 then
          α ⟨(2 * m.1 + 1) / 2, by omega⟩
        else 0) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin s ↦ m.1 < r),
          if hms : m.1 < s then α ⟨m.1, hms⟩ else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun m : Fin s ↦ m.1 < r))]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hcond : 0 < i.1 ∧ (2 * m.1 + 1) % 2 = 1 ∧ 2 * m.1 + 1 < i.1 := by omega
        have hdiv_m : (2 * m.1 + 1) / 2 = m.1 := by omega
        simp [hcond, hdiv_m, m.2]
      · intro m _ hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hnot : ¬ 2 * m.1 + 1 < i.1 := by omega
        simp [hnot]
    rw [hfilt, sum_fin_lt_eq_sum_range (by omega) (fun k ↦ if hms : k < s then α ⟨k, hms⟩ else 0)]
  · have hmod : i.1 % 2 = 1 := by omega
    have hdiv : i.1 / 2 = r := by omega
    simp only [hmod, ↓reduceDIte, hdiv]
    rw [sum_fin_two_mul_add_one]
    have h1 : (∑ m : Fin s,
        if hm : (2 * m.1 + 1) % 2 = 0 ∧ 2 * m.1 + 1 < i.1 then
          (1 / 2 : ℝ) * ((if hm0 : 0 < (2 * m.1 + 1) / 2 then
            α ⟨(2 * m.1 + 1) / 2 - 1, by omega⟩ else 0) +
            α ⟨(2 * m.1 + 1) / 2, by omega⟩)
        else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hnot : ¬ (2 * m.1 + 1) % 2 = 0 := by omega
        simp
    have h3 : (if hm : (2 * s) % 2 = 0 ∧ 2 * s < i.1 then
        (1 / 2 : ℝ) * ((if hm0 : 0 < (2 * s) / 2 then
          α ⟨(2 * s) / 2 - 1, by omega⟩ else 0) +
          α ⟨(2 * s) / 2, by omega⟩)
        else 0) = 0 := by
      have hnot : ¬ 2 * s < i.1 := by omega
      simp [hnot]
    rw [h1, zero_add, h3, add_zero]
    have hsum : (∑ m : Fin s,
        if hm : (2 * m.1) % 2 = 0 ∧ 2 * m.1 < i.1 then
          (1 / 2 : ℝ) * ((if hm0 : 0 < (2 * m.1) / 2 then
            α ⟨(2 * m.1) / 2 - 1, by omega⟩ else 0) +
            α ⟨(2 * m.1) / 2, by omega⟩)
        else 0) =
        ∑ k ∈ Finset.range (r + 1),
          (1 / 2 : ℝ) * ((if hm0 : 0 < k then
            (if hkm : k - 1 < s then α ⟨k - 1, hkm⟩ else 0) else 0) +
            (if hks' : k < s then α ⟨k, hks'⟩ else 0)) := by
      have hfilt : (∑ m : Fin s,
          if hm : (2 * m.1) % 2 = 0 ∧ 2 * m.1 < i.1 then
            (1 / 2 : ℝ) * ((if hm0 : 0 < (2 * m.1) / 2 then
              α ⟨(2 * m.1) / 2 - 1, by omega⟩ else 0) +
              α ⟨(2 * m.1) / 2, by omega⟩)
          else 0) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin s ↦ m.1 < r + 1),
            (1 / 2 : ℝ) * ((if hm0 : 0 < m.1 then
              (if hkm : m.1 - 1 < s then α ⟨m.1 - 1, hkm⟩ else 0) else 0) +
              (if hks' : m.1 < s then α ⟨m.1, hks'⟩ else 0)) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun m : Fin s ↦ m.1 < r + 1))]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hcond : (2 * m.1) % 2 = 0 ∧ 2 * m.1 < i.1 := by omega
          have hdiv_m : (2 * m.1) / 2 = m.1 := by omega
          have hm_prev : m.1 - 1 < s := by omega
          simp [hcond, hdiv_m, m.2, hm_prev]
          split_ifs <;> rfl
        · intro m _ hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hnot : ¬ 2 * m.1 < i.1 := by omega
          simp [hnot]
      rw [hfilt, sum_fin_lt_eq_sum_range (by omega)
        (fun k ↦ (1 / 2 : ℝ) * ((if hm0 : 0 < k then
          (if hkm : k - 1 < s then α ⟨k - 1, hkm⟩ else 0) else 0) +
          (if hks' : k < s then α ⟨k, hks'⟩ else 0)))]
    rw [hsum]
    have h_identity : ∀ (r : ℕ) (hr_lt : r < s),
        (∑ x ∈ Finset.range r, if hms : x < s then α ⟨x, hms⟩ else 0) +
          (1 / 2 : ℝ) * α ⟨r, hr_lt⟩ =
        ∑ k ∈ Finset.range (r + 1),
          (1 / 2 : ℝ) * ((if hm0 : 0 < k then
            (if hkm : k - 1 < s then α ⟨k - 1, hkm⟩ else 0) else 0) +
            (if hks' : k < s then α ⟨k, hks'⟩ else 0)) := by
      intro r
      induction r with
      | zero =>
        intro hr_lt
        simp [hr_lt]
      | succ r ihr =>
        intro hr_lt
        have hrs' : r < s := by omega
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [hrs', hr_lt, ↓reduceDIte, Nat.zero_lt_succ, Nat.add_sub_cancel]
        have hsplit : α ⟨r, hrs'⟩ = (1 / 2 : ℝ) * α ⟨r, hrs'⟩ + (1 / 2 : ℝ) * α ⟨r, hrs'⟩ := by
          ring
        rw [hsplit, ← add_assoc, add_right_comm _ ((1 / 2 : ℝ) * α ⟨r, hrs'⟩), ← ihr hrs']
        ring
    exact h_identity r (by omega)

private lemma composeStep_take_succ {Z : Type*} (Φ : ℝ → Z → Z) (α : List ℝ)
    (h : ℝ) (w : Z) {r : ℕ} (hr : r < α.length) :
    SymmetricComposition.composeStep Φ (α.take (r + 1)) h w =
      Φ (α[r] * h) (SymmetricComposition.composeStep Φ (α.take r) h w) := by
  induction α generalizing r w with
  | nil => simp at hr
  | cons a α ih =>
    cases r with
    | zero =>
      simp [SymmetricComposition.composeStep_cons, SymmetricComposition.composeStep_nil]
    | succ r =>
      simp only [List.take_succ_cons, SymmetricComposition.composeStep_cons,
        List.getElem_cons_succ]
      exact ih (Φ (a * h) w) (Nat.succ_lt_succ_iff.mp hr)

/-- Uniqueness of stage solutions for any explicit `ButcherTableau`: two stage vectors solving
`T.IsStageSolution f h z₀` coincide identically. -/
theorem eq_of_isStageSolution_of_isExplicit {Z : Type*} [AddCommMonoid Z] [Module ℝ Z]
    {n : ℕ} {T : ButcherTableau n} (hT : T.IsExplicit) (f : Z → Z) (h : ℝ) (z₀ : Z)
    {Y₁ Y₂ : Fin n → Z} (hY₁ : T.IsStageSolution f h z₀ Y₁)
    (hY₂ : T.IsStageSolution f h z₀ Y₂) : Y₁ = Y₂ := by
  ext i
  rcases i with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h1 := congrFun hY₁ ⟨k, hk⟩
    have h2 := congrFun hY₂ ⟨k, hk⟩
    rw [← h1, ← h2]
    simp only [ButcherTableau.stageMap_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j.1 < k
    · rw [ih j.1 hjk j.2]
    · have hle : (⟨k, hk⟩ : Fin n) ≤ j := Fin.mk_le_mk.mpr (Nat.not_lt.mp hjk)
      simp [hT ⟨k, hk⟩ j hle]

/-- **Butcher Tableau Equivalence (`extendedrk.tex` lines 130–137)**: for any weight vector
`α : Fin s → ℝ`, any `f : Z → Z`, any step size `h : ℝ`, and any stage vector
`Y : Fin (2 * s + 1) → Z` solving `(midpointProjectedTableau α).IsStageSolution f h z₀ Y`,
the `s`-stage midpoint-projected leapfrog composition `midpointProjectedStep f (List.ofFn α) h z₀`
equals `(midpointProjectedTableau α).stageOut f h z₀ Y`. -/
theorem midpointProjectedStep_eq_stageOut {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {s : ℕ} (α : Fin s → ℝ) (f : Z → Z) (h : ℝ) (z₀ : Z)
    {Y : Fin (2 * s + 1) → Z}
    (hY : (midpointProjectedTableau α).IsStageSolution f h z₀ Y) :
    midpointProjectedStep f (List.ofFn α) h z₀ =
      (midpointProjectedTableau α).stageOut f h z₀ Y := by
  let T := midpointProjectedTableau α
  have hY_eq : ∀ i : Fin (2 * s + 1),
      Y i = z₀ + h • ∑ j : Fin (2 * s + 1), T.matrix i j • f (Y j) := fun i ↦
    (congrFun hY i).symm
  have hZ0 : Y ⟨0, by omega⟩ = z₀ := by
    rw [hY_eq]
    simp [T, midpointProjectedTableau, midpointProjectedMatrix]
  have hodd_row_sum : ∀ (k : ℕ) (hks : k < s),
      (∑ j : Fin (2 * s + 1), T.matrix ⟨2 * k + 1, by omega⟩ j • f (Y j)) =
        ∑ m ∈ Finset.range (k + 1),
          if hms : m < s then
            ((1 / 2 : ℝ) * ((if hm0 : 0 < m then α ⟨m - 1, by omega⟩ else 0) +
              α ⟨m, hms⟩)) • f (Y ⟨2 * m, by omega⟩)
          else 0 := by
    intro k hks
    rw [sum_fin_two_mul_add_one]
    have h1 : (∑ m : Fin s, T.matrix ⟨2 * k + 1, by omega⟩ ⟨2 * m.1 + 1, by omega⟩ •
        f (Y ⟨2 * m.1 + 1, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        simp [T, midpointProjectedTableau, midpointProjectedMatrix]
    have h3 : T.matrix ⟨2 * k + 1, by omega⟩ ⟨2 * s, by omega⟩ • f (Y ⟨2 * s, by omega⟩) = 0 := by
      have hnot : ¬ (⟨2 * s, by omega⟩ : Fin (2 * s + 1)) < ⟨2 * k + 1, by omega⟩ := by
        change ¬ 2 * s < 2 * k + 1; omega
      simp [T, midpointProjectedTableau, midpointProjectedMatrix, hnot]
    rw [h1, zero_add, h3, add_zero]
    have hfilt : (∑ m : Fin s, T.matrix ⟨2 * k + 1, by omega⟩ ⟨2 * m.1, by omega⟩ •
        f (Y ⟨2 * m.1, by omega⟩)) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin s ↦ m.1 < k + 1),
          if hms : m.1 < s then
            ((1 / 2 : ℝ) * ((if hm0 : 0 < m.1 then α ⟨m.1 - 1, by omega⟩ else 0) +
              α ⟨m.1, hms⟩)) • f (Y ⟨2 * m.1, by omega⟩)
          else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun m : Fin s ↦ m.1 < k + 1))]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hev : (2 * m.1) % 2 = 0 := by omega
        have hlt : 2 * m.1 < 2 * k + 1 := by omega
        have hdiv : (2 * m.1) / 2 = m.1 := by omega
        have hiff : (1 ≤ m.1) ↔ (0 < m.1) := Nat.succ_le_iff
        simp [T, midpointProjectedTableau, midpointProjectedMatrix, hev, hlt, hdiv, m.2, hiff]
      · intro m _ hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hnot : ¬ (⟨2 * m.1, by omega⟩ : Fin (2 * s + 1)) < ⟨2 * k + 1, by omega⟩ := by
          change ¬ 2 * m.1 < 2 * k + 1; omega
        simp [T, midpointProjectedTableau, midpointProjectedMatrix, hnot]
    rw [hfilt, sum_fin_lt_eq_sum_range (by omega)
      (fun m ↦ if hms : m < s then
        ((1 / 2 : ℝ) * ((if hm0 : 0 < m then α ⟨m - 1, by omega⟩ else 0) +
          α ⟨m, hms⟩)) • f (Y ⟨2 * m, by omega⟩)
      else 0)]
  have heven_row_sum : ∀ (k : ℕ) (hks : k ≤ s),
      (∑ j : Fin (2 * s + 1), T.matrix ⟨2 * k, by omega⟩ j • f (Y j)) =
        ∑ m ∈ Finset.range k,
          if hms : m < s then α ⟨m, hms⟩ • f (Y ⟨2 * m + 1, by omega⟩) else 0 := by
    intro k hks
    rw [sum_fin_two_mul_add_one]
    have h2 : (∑ m : Fin s, T.matrix ⟨2 * k, by omega⟩ ⟨2 * m.1, by omega⟩ •
        f (Y ⟨2 * m.1, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        simp [T, midpointProjectedTableau, midpointProjectedMatrix]
    have h3 : T.matrix ⟨2 * k, by omega⟩ ⟨2 * s, by omega⟩ • f (Y ⟨2 * s, by omega⟩) = 0 := by
      simp [T, midpointProjectedTableau, midpointProjectedMatrix]
    rw [h2, add_zero, h3, add_zero]
    have hfilt : (∑ m : Fin s, T.matrix ⟨2 * k, by omega⟩ ⟨2 * m.1 + 1, by omega⟩ •
        f (Y ⟨2 * m.1 + 1, by omega⟩)) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin s ↦ m.1 < k),
          if hms : m.1 < s then α ⟨m.1, hms⟩ • f (Y ⟨2 * m.1 + 1, by omega⟩) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun m : Fin s ↦ m.1 < k))]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hpos : (0 : Fin (2 * s + 1)) < ⟨2 * k, by omega⟩ := by change 0 < 2 * k; omega
        have hodd : (2 * m.1 + 1) % 2 = 1 := by omega
        have hlt : (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * s + 1)) < ⟨2 * k, by omega⟩ := by
          change 2 * m.1 + 1 < 2 * k; omega
        have hdiv : (2 * m.1 + 1) / 2 = m.1 := by omega
        simp [T, midpointProjectedTableau, midpointProjectedMatrix, hpos, hodd, hlt, hdiv, m.2]
      · intro m _ hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hnot : ¬ (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * s + 1)) < ⟨2 * k, by omega⟩ := by
          change ¬ 2 * m.1 + 1 < 2 * k; omega
        simp [T, midpointProjectedTableau, midpointProjectedMatrix, hnot]
    rw [hfilt, sum_fin_lt_eq_sum_range hks
      (fun m ↦ if hms : m < s then α ⟨m, hms⟩ • f (Y ⟨2 * m + 1, by omega⟩) else 0)]
  have hZ_odd : ∀ (r : ℕ) (hrs : r < s),
      Y ⟨2 * r + 1, by omega⟩ =
        (if hr0 : 0 < r then Y ⟨2 * (r - 1) + 1, by omega⟩ +
          ((1 / 2 : ℝ) * α ⟨r - 1, by omega⟩ * h) • f (Y ⟨2 * r, by omega⟩) else z₀) +
        ((1 / 2 : ℝ) * α ⟨r, hrs⟩ * h) • f (Y ⟨2 * r, by omega⟩) := by
    intro r hrs
    rw [hY_eq ⟨2 * r + 1, by omega⟩, hodd_row_sum r hrs]
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp only [lt_irrefl, ↓reduceDIte, Finset.range_one, Finset.sum_singleton, hrs, zero_add,
        hZ0, smul_smul]
      congr 2; ring
    · have hprev := hY_eq ⟨2 * (r - 1) + 1, by omega⟩
      rw [hodd_row_sum (r - 1) (by omega), Nat.sub_add_cancel hr_pos] at hprev
      simp only [hr_pos, ↓reduceDIte, Finset.sum_range_succ, hrs, smul_add, ← add_assoc, ← hprev]
      rw [add_assoc]
      congr 1
      simp only [mul_add, add_smul, smul_add, smul_smul]
      refine congrArg₂ (· + ·) ?_ ?_ <;> (apply congrArg (fun c : ℝ ↦ c • _); ring)
  have hZ_even : ∀ (r : ℕ) (hrs : r < s),
      Y ⟨2 * (r + 1), by omega⟩ =
        Y ⟨2 * r, by omega⟩ + (α ⟨r, hrs⟩ * h) • f (Y ⟨2 * r + 1, by omega⟩) := by
    intro r hrs
    rw [hY_eq ⟨2 * (r + 1), by omega⟩, heven_row_sum (r + 1) (by omega), Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp only [Finset.range_zero, Finset.sum_empty, hrs, ↓reduceDIte, zero_add, Nat.mul_zero,
        hZ0, smul_smul]
      rw [mul_comm h]
    · have hprev := hY_eq ⟨2 * r, by omega⟩
      rw [heven_row_sum r (Nat.le_of_lt hrs)] at hprev
      simp only [hrs, ↓reduceDIte, smul_add, ← add_assoc, ← hprev]
      congr 1
      simp only [smul_smul]
      exact congrArg (· • _) (by ring)
  have hprefix : ∀ (r : ℕ) (hrs : r ≤ s),
      SymmetricComposition.composeStep (duplicatedLeapfrog f)
          ((List.ofFn α).take r) h (z₀, z₀) =
        (if hr0 : 0 < r then Y ⟨2 * (r - 1) + 1, by omega⟩ +
          ((1 / 2 : ℝ) * α ⟨r - 1, by omega⟩ * h) • f (Y ⟨2 * r, by omega⟩) else z₀,
          Y ⟨2 * r, by omega⟩) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [List.take_zero, lt_irrefl, ↓reduceDIte, Nat.mul_zero]
      rw [SymmetricComposition.composeStep_nil, hZ0]
    | succ r ihr =>
      intro hrs
      rw [composeStep_take_succ (duplicatedLeapfrog f) (List.ofFn α) h (z₀, z₀) (by simp; omega),
        ihr (Nat.le_of_succ_le hrs)]
      simp only [List.getElem_ofFn, duplicatedLeapfrog_def, duplicatedFlowA_apply,
        duplicatedFlowB_apply, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      have h1 : (if hr0 : 0 < r then Y ⟨2 * (r - 1) + 1, by omega⟩ +
          ((1 / 2 : ℝ) * α ⟨r - 1, by omega⟩ * h) • f (Y ⟨2 * r, by omega⟩) else z₀) +
          ((1 / 2 : ℝ) * (α ⟨r, hrs⟩ * h)) • f (Y ⟨2 * r, by omega⟩) =
          Y ⟨2 * r + 1, by omega⟩ := by
        rw [hZ_odd r hrs]
        exact congrArg (_ + ·) (congrArg (· • _) (by ring))
      rw [h1]
      have h2 : Y ⟨2 * r, by omega⟩ + (α ⟨r, hrs⟩ * h) • f (Y ⟨2 * r + 1, by omega⟩) =
          Y ⟨2 * (r + 1), by omega⟩ := (hZ_even r hrs).symm
      rw [h2]
      ext <;> dsimp only
      · exact congrArg (_ + ·) (congrArg (· • _) (by ring))
  have hfull := hprefix s (le_refl s)
  rw [List.take_of_length_le (by simp)] at hfull
  simp only [midpointProjectedStep, hfull, midpointProj_apply, ButcherTableau.stageOut_apply,
    midpointProjectedTableau, midpointProjectedWeights]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp only [lt_irrefl, ↓reduceDIte, Nat.mul_zero, mul_zero]
    rw [hZ0, ← two_smul ℝ z₀, smul_smul]
    norm_num
  · simp only [hs_pos, ↓reduceDIte]
    rw [sum_fin_two_mul_add_one]
    have hsum_odd_w :
        (∑ m : Fin s,
          (if hm : (2 * m.1 + 1) % 2 = 1 then ((1 / 2 : ℝ) * α ⟨(2 * m.1 + 1) / 2, by omega⟩)
           else (1 / 4 : ℝ) * ((if hm0 : 0 < (2 * m.1 + 1) / 2 then
             α ⟨(2 * m.1 + 1) / 2 - 1, by omega⟩ else 0) +
             (if hms : (2 * m.1 + 1) / 2 < s then α ⟨(2 * m.1 + 1) / 2, hms⟩ else 0))) •
            f (Y ⟨2 * m.1 + 1, by omega⟩)) =
        ∑ m : Fin s, ((1 / 2 : ℝ) * α m) • f (Y ⟨2 * m.1 + 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmod : (2 * m.1 + 1) % 2 = 1 := by omega
      have hdiv : (2 * m.1 + 1) / 2 = m.1 := by omega
      simp [hmod, hdiv]
    have hsum_even_w :
        (∑ m : Fin s,
          (if hm : (2 * m.1) % 2 = 1 then ((1 / 2 : ℝ) * α ⟨(2 * m.1) / 2, by omega⟩)
           else (1 / 4 : ℝ) * ((if hm0 : 0 < (2 * m.1) / 2 then
             α ⟨(2 * m.1) / 2 - 1, by omega⟩ else 0) +
             (if hms : (2 * m.1) / 2 < s then α ⟨(2 * m.1) / 2, hms⟩ else 0))) •
            f (Y ⟨2 * m.1, by omega⟩)) =
        ∑ m : Fin s,
          ((1 / 4 : ℝ) * ((if hm0 : 0 < m.1 then α ⟨m.1 - 1, by omega⟩ else 0) + α m)) •
            f (Y ⟨2 * m.1, by omega⟩) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmod : ¬ (2 * m.1) % 2 = 1 := by omega
      have hdiv : (2 * m.1) / 2 = m.1 := by omega
      simp [hdiv, m.2]
    have hlast_w :
        (if hm : (2 * s) % 2 = 1 then ((1 / 2 : ℝ) * α ⟨(2 * s) / 2, by omega⟩)
         else (1 / 4 : ℝ) * ((if hm0 : 0 < (2 * s) / 2 then
           α ⟨(2 * s) / 2 - 1, by omega⟩ else 0) +
           (if hms : (2 * s) / 2 < s then α ⟨(2 * s) / 2, hms⟩ else 0))) •
          f (Y ⟨2 * s, by omega⟩) =
        ((1 / 4 : ℝ) * α ⟨s - 1, by omega⟩) • f (Y ⟨2 * s, by omega⟩) := by
      have hmod : ¬ (2 * s) % 2 = 1 := by omega
      have hdiv : (2 * s) / 2 = s := by omega
      simp [hdiv, hs_pos]
    have hY_last : Y ⟨2 * (s - 1) + 1, by omega⟩ =
        z₀ + h • ∑ m : Fin s,
          ((1 / 2 : ℝ) * ((if hm0 : 0 < m.1 then α ⟨m.1 - 1, by omega⟩ else 0) +
            α m)) • f (Y ⟨2 * m.1, by omega⟩) := by
      rw [hY_eq ⟨2 * (s - 1) + 1, by omega⟩, hodd_row_sum (s - 1) (by omega),
        Nat.sub_add_cancel hs_pos, ← Fin.sum_univ_eq_sum_range]
      refine congrArg (z₀ + h • ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      simp [m.2]
    have hY_2s : Y ⟨2 * s, by omega⟩ =
        z₀ + h • ∑ m : Fin s, α m • f (Y ⟨2 * m.1 + 1, by omega⟩) := by
      rw [hY_eq ⟨2 * s, by omega⟩, heven_row_sum s (le_refl s), ← Fin.sum_univ_eq_sum_range]
      refine congrArg (z₀ + h • ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      simp [m.2]
    have hhalf : (2 : ℤ) • ((2 : ℝ)⁻¹ • z₀) = z₀ := by
      rw [two_zsmul, ← add_smul]; norm_num
    rw [hsum_odd_w, hsum_even_w, hlast_w, hY_last, hY_2s]
    simp only [smul_add, Finset.smul_sum, smul_smul, one_div]
    have hcoeff1 : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * α ⟨s - 1, by omega⟩ * h) =
        h * ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * α ⟨s - 1, by omega⟩)) := by ring
    have hcoeff2 : ∀ m : Fin s, (2 : ℝ)⁻¹ * (h * α m) = h * ((2 : ℝ)⁻¹ * α m) := fun m ↦ by ring
    have hcoeff3 : ∀ m : Fin s,
        (2 : ℝ)⁻¹ * (h * ((2 : ℝ)⁻¹ *
          ((if hm0 : 0 < m.1 then α ⟨m.1 - 1, by omega⟩ else 0) + α m))) =
        h * ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ *
          ((if hm0 : 0 < m.1 then α ⟨m.1 - 1, by omega⟩ else 0) + α m))) := fun m ↦ by ring
    rw [hcoeff1]
    simp_rw [hcoeff2, hcoeff3]
    abel_nf
    rw [hhalf]
    have hquarter : ∀ c : ℝ, (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * c) = (4 : ℝ)⁻¹ * c := fun c ↦ by
      norm_num; ring
    have hidx : ∀ m : Fin s, (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * s + 1)) =
        ⟨1 + 2 * m.1, by omega⟩ := fun m ↦ Fin.ext (Nat.add_comm _ 1)
    simp_rw [hquarter, hidx]
    ac_rfl

/-- Explicit `3 × 3` Butcher tableau entries for `s = 1`, `α = ![1]` (`extendedrk.tex` lines
139–148). -/
theorem midpointProjectedTableau_one_entries :
    let T := midpointProjectedTableau (![1] : Fin 1 → ℝ)
    T.nodes = ![0, 1 / 2, 1] ∧
    T.weights = ![1 / 4, 1 / 2, 1 / 4] ∧
    T.matrix = !![0, 0, 0; 1 / 2, 0, 0; 0, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      norm_num [midpointProjectedTableau, midpointProjectedNodes, Finset.sum_range_one]
  · ext i; fin_cases i <;>
      norm_num [midpointProjectedTableau, midpointProjectedWeights]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [midpointProjectedTableau, midpointProjectedMatrix]

/-- Explicit `7 × 7` Butcher tableau entries for `s = 3`, `α = ![α₁, α₂, α₃]`
(`extendedrk.tex` lines 162–178). -/
theorem midpointProjectedTableau_three_entries (α₁ α₂ α₃ : ℝ) :
    let T := midpointProjectedTableau (![α₁, α₂, α₃] : Fin 3 → ℝ)
    T.nodes = ![0, (1 / 2) * α₁, α₁, α₁ + (1 / 2) * α₂, α₁ + α₂,
      α₁ + α₂ + (1 / 2) * α₃, α₁ + α₂ + α₃] ∧
    T.weights = ![(1 / 4) * α₁, (1 / 2) * α₁, (1 / 4) * (α₁ + α₂), (1 / 2) * α₂,
      (1 / 4) * (α₂ + α₃), (1 / 2) * α₃, (1 / 4) * α₃] ∧
    T.matrix = !![
      0, 0, 0, 0, 0, 0, 0;
      (1 / 2) * α₁, 0, 0, 0, 0, 0, 0;
      0, α₁, 0, 0, 0, 0, 0;
      (1 / 2) * α₁, 0, (1 / 2) * α₁ + (1 / 2) * α₂, 0, 0, 0, 0;
      0, α₁, 0, α₂, 0, 0, 0;
      (1 / 2) * α₁, 0, (1 / 2) * α₁ + (1 / 2) * α₂, 0, (1 / 2) * α₂ + (1 / 2) * α₃, 0, 0;
      0, α₁, 0, α₂, 0, α₃, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [midpointProjectedTableau, midpointProjectedNodes, Finset.sum_range_succ]
  · ext i; fin_cases i <;>
      simp [midpointProjectedTableau, midpointProjectedWeights]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [midpointProjectedTableau, midpointProjectedMatrix] <;> ring

end ExplicitButcherTableau

/-! ### Classical Order of Midpoint-Projected Compositions -/

section ClassicalOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Joint $C^\infty$ smoothness of `SymmetricComposition.composeStep (duplicatedLeapfrog f) α`
whenever `f : Z → Z` is $C^\infty$. -/
theorem contDiff_composeStep_duplicatedLeapfrog {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    (α : List ℝ) :
    ContDiff ℝ ∞
      (Function.uncurry (SymmetricComposition.composeStep (duplicatedLeapfrog f) α)) := by
  induction α with
  | nil =>
    convert contDiff_snd using 1
    funext ⟨h, w⟩; exact SymmetricComposition.composeStep_nil _ _ _
  | cons c α ih =>
    have hstep : ContDiff ℝ ∞ (fun p : ℝ × (Z × Z) ↦ duplicatedLeapfrog f (c * p.1) p.2) :=
      (contDiff_duplicatedLeapfrog hf).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
    convert ih.comp (contDiff_fst.prodMk hstep) using 1
    funext ⟨h, w⟩; exact SymmetricComposition.composeStep_cons _ _ _ _ _

/-- Joint $C^\infty$ smoothness of `midpointProjectedStep f α` and `midpointRemainderStep f α`
whenever `f : Z → Z` is $C^\infty$. -/
theorem contDiff_midpointProjectedAndRemainder {f : Z → Z} (hf : ContDiff ℝ ∞ f)
    (α : List ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (midpointProjectedStep f α)) ∧
      ContDiff ℝ ∞ (Function.uncurry (midpointRemainderStep f α)) := by
  have hΨ_cd := contDiff_composeStep_duplicatedLeapfrog hf α
  have hdiag : ContDiff ℝ ∞ (fun p : ℝ × Z ↦
      SymmetricComposition.composeStep (duplicatedLeapfrog f) α p.1 (p.2, p.2)) :=
    hΨ_cd.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_snd))
  exact ⟨contDiff_const.smul (hdiag.fst.add hdiag.snd),
    contDiff_const.smul (hdiag.fst.sub hdiag.snd)⟩

/-- Local truncation error `\mathcal{O}(h^{p+1})` for both the midpoint projection `\varphi_h`
and the anti-diagonal remainder `\delta_h` along any smooth local ODE curve. -/
theorem isBigO_midpointProjectedAndRemainder_of_order {f : Z → Z} {p : ℕ} {α : List ℝ}
    (hΨ_ord : SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) p
      (SymmetricComposition.composeStep (duplicatedLeapfrog f) α))
    {z₀ : Z} {z : ℝ → Z} (hz_cd : ∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ z u) (hz0 : z 0 = z₀)
    (hz_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv z t = f (z t)) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ midpointProjectedStep f α h z₀ - z h)
        (fun h ↦ h ^ (p + 1)) ∧
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ midpointRemainderStep f α h z₀)
        (fun h ↦ h ^ (p + 1)) := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hz_cd
  let w : ℝ → Z × Z := fun t ↦ (z t, z t)
  have hw_cd : ∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ w u := ⟨u, hu_nhds, hu_cd.prodMk hu_cd⟩
  have hw0 : w 0 = (z₀, z₀) := by simp [w, hz0]
  have hw_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv w t = duplicatedVectorField f (w t) := by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem hu_nhds hz_ode)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    obtain ⟨ht_u, ht_ode⟩ := hr_sub ht
    have hdiff : DifferentiableAt ℝ z t :=
      ((hu_cd.mono fun s hs ↦ (hr_sub hs).1).contDiffAt
        (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
    have hdw : HasDerivAt w (deriv z t, deriv z t) t :=
      hdiff.hasDerivAt.prodMk hdiff.hasDerivAt
    rw [hdw.deriv, ht_ode]
    rfl
  have hΨ_big := hΨ_ord (z₀, z₀) w hw_cd hw0 hw_ode
  have hfst : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h ↦ (SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀)).1 - z h)
      (fun h ↦ h ^ (p + 1)) :=
    ((ContinuousLinearMap.fst ℝ Z Z).isBigO_comp _ _).trans hΨ_big
  have hsnd : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h ↦ (SymmetricComposition.composeStep (duplicatedLeapfrog f) α h (z₀, z₀)).2 - z h)
      (fun h ↦ h ^ (p + 1)) :=
    ((ContinuousLinearMap.snd ℝ Z Z).isBigO_comp _ _).trans hΨ_big
  refine ⟨?_, ?_⟩
  · have hcomb := (hfst.add hsnd).const_smul_left (1 / 2 : ℝ)
    refine hcomb.congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
    have hhalf : (-2 : ℤ) • ((1 / 2 : ℝ) • z h) = (-1 : ℤ) • z h := by
      rw [neg_zsmul, neg_zsmul]
      congr 1
      rw [two_zsmul, one_zsmul, ← add_smul]
      norm_num
    simp only [midpointProjectedStep, midpointProj, Pi.smul_apply, smul_add, smul_sub]
    abel_nf
    rw [hhalf]
    abel
  · have hcomb := (hfst.sub hsnd).const_smul_left (1 / 2 : ℝ)
    refine hcomb.congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
    simp only [midpointRemainderStep, Pi.smul_apply, smul_sub]
    abel

/-- **Classical Order Preservation (`extendedrk.tex` Proposition 1 part 1)**: if the `s`-stage
duplicated leapfrog composition with weights `α` has global smooth local order `p` for
`duplicatedVectorField f`, then `midpointProjectedStep f α` has global smooth local order `p`
for `f`. -/
theorem hasSmoothLocalOrderFor_midpointProjectedStep {f : Z → Z} {p : ℕ} {α : List ℝ}
    (hΨ_ord : SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) p
      (SymmetricComposition.composeStep (duplicatedLeapfrog f) α)) :
    SymmetricComposition.HasSmoothLocalOrderFor f p (midpointProjectedStep f α) :=
  fun _ _ hz_cd hz0 hz_ode ↦
    (isBigO_midpointProjectedAndRemainder_of_order hΨ_ord hz_cd hz0 hz_ode).1

/-- Classical order `2` of the single-stage (`s = 1`, `α = [1]`) midpoint-projected leapfrog
method (`extendedrk.tex` line 104). -/
theorem hasSmoothLocalOrderFor_midpointProjectedStep_one {f : Z → Z} (hf : ContDiff ℝ ∞ f) :
    SymmetricComposition.HasSmoothLocalOrderFor f 2 (midpointProjectedStep f [1]) := by
  refine hasSmoothLocalOrderFor_midpointProjectedStep ?_
  intro w₀ w hw_cd hw0 hw_ode
  have h1 : SymmetricComposition.composeStep (duplicatedLeapfrog f) [1] = duplicatedLeapfrog f := by
    funext h z
    exact (SymmetricComposition.composeStep_cons _ _ _ _ _).trans
      (by simp [SymmetricComposition.composeStep_nil])
  rw [h1]
  exact hasSmoothLocalOrderFor_duplicatedLeapfrog hf w₀ w hw_cd hw0 hw_ode

/-- Classical order `4` of the `3`-stage Yoshida triple-jump midpoint-projected leapfrog method
(`extendedrk.tex` line 105). -/
theorem hasSmoothLocalOrderFor_midpointProjectedStep_yoshidaTriple {f : Z → Z}
    (hf : ContDiff ℝ ∞ f) :
    SymmetricComposition.HasSmoothLocalOrderFor f 4
      (midpointProjectedStep f (SymmetricComposition.yoshidaTripleWeights 1)) :=
  hasSmoothLocalOrderFor_midpointProjectedStep
    ((hasSmoothLocalOrderFor_duplicatedLeapfrog hf).composeStep_of_yoshidaSuzuki (n := 1)
      (le_refl (1 : ℕ)) (contDiff_duplicatedLeapfrog hf) (duplicatedLeapfrog_zero f)
      (duplicatedLeapfrog_neg_self f)
      (SymmetricComposition.isYoshidaSuzukiWeights_yoshidaTripleWeights (le_refl 1)))

/-- Classical order `4` of the `5`-stage Suzuki midpoint-projected leapfrog method
(`extendedrk.tex` line 106). -/
theorem hasSmoothLocalOrderFor_midpointProjectedStep_suzukiFive {f : Z → Z}
    (hf : ContDiff ℝ ∞ f) :
    SymmetricComposition.HasSmoothLocalOrderFor f 4
      (midpointProjectedStep f (SymmetricComposition.suzukiFiveWeights 1)) :=
  hasSmoothLocalOrderFor_midpointProjectedStep
    ((hasSmoothLocalOrderFor_duplicatedLeapfrog hf).composeStep_of_yoshidaSuzuki (n := 1)
      (le_refl (1 : ℕ)) (contDiff_duplicatedLeapfrog hf) (duplicatedLeapfrog_zero f)
      (duplicatedLeapfrog_neg_self f)
      (SymmetricComposition.isYoshidaSuzukiWeights_suzukiFiveWeights (le_refl 1)))

end ClassicalOrder

/-! ### Planar Harmonic Oscillator Sharpness Witness (Order 5 vs Order 6) -/

section SharpnessWitness

/-- **Pseudosymplecticity Order-5 Sharpness Witness (`extendedrk.tex` line 158)**: on the planar
harmonic oscillator `f(q, p) = (p, -q)` with canonical symplectic form
`\Omega((u₁, u₂), (v₁, v₂)) = u₁ v₂ - u₂ v₁`, the `s = 1` midpoint-projected leapfrog method
`midpointProjectedStep f [1] h` has exact symplectic defect
`\Omega(D\varphi_h(0) e₁, D\varphi_h(0) e₂) - \Omega(e₁, e₂) = \frac{1}{64} h^6`, confirming
that pseudosymplecticity order `5` is sharp. -/
theorem harmonicOscillator_midpointProjectedStep_one_symplectic_defect (h : ℝ) :
    let f : ℝ × ℝ → ℝ × ℝ := fun qp ↦ (qp.2, -qp.1)
    let Ω : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun u v ↦ u.1 * v.2 - u.2 * v.1
    Ω (midpointProjectedStep f [1] h (1, 0)) (midpointProjectedStep f [1] h (0, 1)) -
      Ω (1, 0) (0, 1) = (1 / 64 : ℝ) * h ^ 6 := by
  dsimp only
  simp only [midpointProjectedStep, SymmetricComposition.composeStep_cons,
    SymmetricComposition.composeStep_nil, duplicatedLeapfrog_def, duplicatedFlowA_apply,
    duplicatedFlowB_apply, midpointProj_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]
  ring

end SharpnessWitness

end Papers.arxiv_2308_06516
