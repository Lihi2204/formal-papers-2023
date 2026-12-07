module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayan Banerjee, Rimika Jaiswal, Madhusudan
   Manjunath, Awadhesh Narayan, "A Tropical Geometric Approach To Exceptional Points",
   arXiv:2301.13485 (v3), https://arxiv.org/abs/2301.13485v3, DOI:
   https://doi.org/10.1073/pnas.2302572120. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2301_13485.AmoebaVacuole
public import Papers.arxiv_2301_13485.TropicalCharacterization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two-Site and Three-Site Gain-and-Loss Non-Hermitian Models

This module formalizes the two-site dimer and three-site trimer gain-and-loss Hamiltonians of
`arXiv:2301.13485v3` under standard Lean axioms:

1. **Two-site dimer (`twoSiteHamiltonian`)**: characteristic polynomial, balanced tropicalization
   `min 1 (2 * ω)`, bend locus `ω₀ = 1 / 2`, valuation-`1 / 2` Puiseux root, `EP-2` order,
   coalescence at `α = 0` (`twoSiteMatrixAtZero_coalescence`), and off-EP `IsDegeneratePoint`.
2. **Three-site trimer (`threeSiteHamiltonian`, `threeSiteAtBalanced`)**: characteristic
   polynomial, `EP-2` and boundary Newton carrier at `φ = -π / 4`, `EP-3` for all `tan φ ≠ -1`
   (including `φ = -π / 6` and `φ = π / 4`), the `EP-2` to `EP-3` transition, the interior
   lattice point `![1, 1] ∈ interior Δ`, and the bounded complex amoeba vacuole at `φ = -π / 6`.

## Main declarations

* `Papers.arxiv_2301_13485.twoSiteHamiltonian`, `Papers.arxiv_2301_13485.twoSiteMatrixAtZero`,
  `Papers.arxiv_2301_13485.exceptionalPointOrder_twoSiteHamiltonian_at_ep`,
  `Papers.arxiv_2301_13485.twoSiteMatrixAtZero_coalescence`,
  `Papers.arxiv_2301_13485.isDegeneratePoint_twoSiteHamiltonian_off_ep`
* `Papers.arxiv_2301_13485.threeSiteHamiltonian`,
  `Papers.arxiv_2301_13485.threeSiteAtBalanced`,
  `Papers.arxiv_2301_13485.exceptionalPointOrder_threeSite_of_tan_ne_neg_one`,
  `Papers.arxiv_2301_13485.threeSite_ep_order_transition`,
  `Papers.arxiv_2301_13485.interior_lattice_point_threeSite_neg_pi_div_six`,
  `Papers.arxiv_2301_13485.amoeba_vacuole_threeSite_neg_pi_div_six`

## Source correspondence

* `main.tex` (`arXiv:2301.13485v3`), lines 75–79 (Fig. 1) and
  138–156 (Eqs. (3)–(5)): two-site dimer declarations (`twoSiteHamiltonian` section).
* `main.tex` (`arXiv:2301.13485v3`), lines 158–163 (Fig. 2) and
  183–194 (Eq. (6)): three-site trimer declarations (`threeSiteHamiltonian` section).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_13485

open scoped Polynomial Matrix

/-! ### Internal helpers for polynomial coefficients, tropical evaluation, and bend loci -/

private theorem poly_C_I_sq : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private theorem coeff_X_sq_add_C {R : Type*} [CommRing R] (a₀ : R) :
    (Polynomial.X ^ 2 + Polynomial.C a₀).coeff 0 = a₀ ∧
      (Polynomial.X ^ 2 + Polynomial.C a₀).coeff 1 = 0 ∧
      (Polynomial.X ^ 2 + Polynomial.C a₀).coeff 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_X_pow]

private theorem coeff_cubic_poly {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) :
    let p := Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
    p.coeff 0 = a₀ ∧ p.coeff 1 = a₁ ∧ p.coeff 2 = a₂ ∧ p.coeff 3 = 1 ∧
      ∀ k : ℕ, p.coeff (k + 4) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun _ ↦ ?_⟩ <;> simp [Polynomial.coeff_X_pow]

private theorem coeff_C_mul_X {R : Type*} [Semiring R] (c : R) :
    (Polynomial.C c * Polynomial.X).coeff 0 = 0 ∧ (Polynomial.C c * Polynomial.X).coeff 1 = c ∧
      ∀ k : ℕ, (Polynomial.C c * Polynomial.X).coeff (k + 2) = 0 := by
  refine ⟨?_, ?_, fun _ ↦ ?_⟩ <;> simp [Polynomial.coeff_X]

private theorem coeff_C_X_sq_add_C_X {R : Type*} [Semiring R] (a b : R) :
    let p := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X
    p.coeff 0 = 0 ∧ p.coeff 1 = b ∧ p.coeff 2 = a ∧ ∀ k : ℕ, p.coeff (k + 3) = 0 := by
  refine ⟨?_, ?_, ?_, fun _ ↦ ?_⟩ <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

private theorem addVal_polyToPuiseux_C_mul_X {c : ℂ} (hc : c ≠ 0) :
    TauCeti.puiseuxField.addVal ℂ (polyToPuiseux (Polynomial.C c * Polynomial.X)) =
      ((1 : ℚ) : WithTop ℚ) := by
  rw [WithTop.coe_one]
  exact addVal_polyToPuiseux_eq_one_of_coeff (coeff_C_mul_X c).1 (by rwa [(coeff_C_mul_X c).2.1])

private theorem addVal_polyToPuiseux_quad_eq_one {a b : ℂ} (hb : b ≠ 0) :
    TauCeti.puiseuxField.addVal ℂ
      (polyToPuiseux (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X)) =
      ((1 : ℚ) : WithTop ℚ) := by
  rw [WithTop.coe_one]
  exact addVal_polyToPuiseux_eq_one_of_coeff (coeff_C_X_sq_add_C_X a b).1
    (by rwa [(coeff_C_X_sq_add_C_X a b).2.1])

private theorem addVal_polyToPuiseux_one :
    TauCeti.puiseuxField.addVal ℂ (polyToPuiseux 1) = ((0 : ℚ) : WithTop ℚ) := by
  rw [map_one, AddValuation.map_one, ← WithTop.coe_zero]

private theorem sqrt_two_coe_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)

private theorem puiseuxCharpoly_tropicalTerm_of_addVal {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X])
    (ω : ℝ) (i : ℕ) (q : ℚ)
    (hv : TauCeti.puiseuxField.addVal ℂ (polyToPuiseux (H.charpoly.coeff i)) = (q : WithTop ℚ)) :
    Polynomial.tropicalTerm (TauCeti.puiseuxField.addVal ℂ).castReal (puiseuxCharpoly H) ω i =
      (((q : ℝ) + (i : ℝ) * ω : ℝ) : WithTop ℝ) := by
  rw [Polynomial.tropicalTerm_apply, coeff_puiseuxCharpoly, AddValuation.castReal_apply, hv,
    WithTop.map_coe, nsmul_eq_mul, ← WithTop.coe_add]

private theorem puiseuxCharpoly_tropicalTerm_eq_top {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X])
    (ω : ℝ) (i : ℕ) (hc : H.charpoly.coeff i = 0) :
    Polynomial.tropicalTerm (TauCeti.puiseuxField.addVal ℂ).castReal (puiseuxCharpoly H) ω i =
      ⊤ := by
  rw [Polynomial.tropicalTerm_apply, coeff_puiseuxCharpoly, hc, map_zero, AddValuation.map_zero,
    WithTop.top_add]

private theorem puiseuxTropicalEval_eq_of_topEval {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X])
    (ω r : ℝ) (h1 : Polynomial.tropicalTopEval (TauCeti.puiseuxField.addVal ℂ).castReal
      (puiseuxCharpoly H) ω ≤ (r : WithTop ℝ))
    (h2 : ∀ i : ℕ, (r : WithTop ℝ) ≤ Polynomial.tropicalTerm
      (TauCeti.puiseuxField.addVal ℂ).castReal (puiseuxCharpoly H) ω i) :
    puiseuxTropicalEval (puiseuxCharpoly H) ω = r := by
  rw [puiseuxTropicalEval_apply]; exact WithTop.coe_injective <| by
    rw [← Polynomial.tropicalTopEval_eq_coe_tropicalEval _ (puiseuxCharpoly_ne_zero H) ω]
    exact le_antisymm h1 ((Polynomial.le_tropicalTopEval_iff_forall _ _ _ _).mpr h2)

private theorem puiseuxTropicalEval_of_quad {H : Matrix (Fin 2) (Fin 2) ℂ[X]} {q : ℚ}
    (hc0 : TauCeti.puiseuxField.addVal ℂ (polyToPuiseux (H.charpoly.coeff 0)) = (q : WithTop ℚ))
    (hc1 : H.charpoly.coeff 1 = 0) (hc2 : H.charpoly.coeff 2 = 1) (ω : ℝ) :
    puiseuxTropicalEval (puiseuxCharpoly H) ω = min (q : ℝ) (2 * ω) := by
  have ht0 := puiseuxCharpoly_tropicalTerm_of_addVal H ω 0 q hc0
  have ht2 := puiseuxCharpoly_tropicalTerm_of_addVal H ω 2 0
    (by rw [hc2, addVal_polyToPuiseux_one])
  refine puiseuxTropicalEval_eq_of_topEval H ω (min (q : ℝ) (2 * ω)) ?_ fun i ↦ ?_
  · rcases min_cases (q : ℝ) (2 * ω) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · exact (Polynomial.tropicalTopEval_le _ _ ω 0).trans_eq (by simpa using ht0)
    · exact (Polynomial.tropicalTopEval_le _ _ ω 2).trans_eq (by simpa using ht2)
  · rcases i with _ | _ | _ | i
    · rw [ht0]; simp
    · rw [puiseuxCharpoly_tropicalTerm_eq_top H ω 1 hc1]; exact le_top
    · rw [ht2]; simp
    · rw [puiseuxCharpoly_tropicalTerm_eq_top _ ω (i + 3) <|
        Polynomial.coeff_eq_zero_of_natDegree_lt <| by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega]; exact le_top

private theorem puiseuxTropicalEval_of_cubic {H : Matrix (Fin 3) (Fin 3) ℂ[X]} {j : ℕ} {r : ℝ}
    (ω : ℝ) (hj : Polynomial.tropicalTerm (TauCeti.puiseuxField.addVal ℂ).castReal
      (puiseuxCharpoly H) ω j = (r : WithTop ℝ))
    (hc3 : H.charpoly.coeff 3 = 1) (hc_ge : ∀ k : ℕ, H.charpoly.coeff (k + 4) = 0)
    (hb : ∀ i < 3, ((min r (3 * ω) : ℝ) : WithTop ℝ) ≤ Polynomial.tropicalTerm
      (TauCeti.puiseuxField.addVal ℂ).castReal (puiseuxCharpoly H) ω i) :
    puiseuxTropicalEval (puiseuxCharpoly H) ω = min r (3 * ω) := by
  have ht3 := puiseuxCharpoly_tropicalTerm_of_addVal H ω 3 0
    (by rw [hc3, addVal_polyToPuiseux_one])
  refine puiseuxTropicalEval_eq_of_topEval H ω (min r (3 * ω)) ?_ fun i ↦ ?_
  · rcases min_cases r (3 * ω) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · exact (Polynomial.tropicalTopEval_le _ _ ω j).trans_eq hj
    · exact (Polynomial.tropicalTopEval_le _ _ ω 3).trans_eq (by simpa using ht3)
  · rcases i with _ | _ | _ | _ | i
    · exact hb 0 (by decide)
    · exact hb 1 (by decide)
    · exact hb 2 (by decide)
    · rw [ht3]; simp
    · rw [puiseuxCharpoly_tropicalTerm_eq_top _ ω (i + 4) (hc_ge i)]; exact le_top

private theorem min_one_three_mul_le_linear (ω : ℝ) {a c : ℝ} (ha : 1 ≤ a) (hc₀ : 0 ≤ c)
    (hc₃ : c ≤ 3) : min 1 (3 * ω) ≤ a + c * ω := by
  rcases le_or_gt 0 ω with hω | hω <;>
    [exact (min_le_left _ _).trans (by nlinarith); exact (min_le_right _ _).trans (by nlinarith)]

private theorem deriv_eq_of_eventuallyEq_side {f : ℝ → ℝ} {s : Set ℝ} {ω₀ a c : ℝ}
    (hs : UniqueDiffWithinAt ℝ s ω₀) (hf : DifferentiableAt ℝ f ω₀)
    (hev : Filter.EventuallyEq (nhdsWithin ω₀ s) f (fun ω ↦ a + c * ω))
    (h0 : f ω₀ = a + c * ω₀) : deriv f ω₀ = c := by
  have hg : HasDerivAt (fun ω : ℝ ↦ a + c * ω) c ω₀ := by
    simpa using ((hasDerivAt_id ω₀).const_mul c).const_add a
  simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    (hs.eq (hf.hasDerivAt.hasDerivWithinAt (s := s))
      (hg.hasDerivWithinAt.congr_of_eventuallyEq hev h0))

private theorem diffAt_min_of_lt {g₁ g₂ : ℝ → ℝ} {ω₀ : ℝ} (hg₁ : DifferentiableAt ℝ g₁ ω₀)
    (hg₂ : DifferentiableAt ℝ g₂ ω₀) (hlt : g₁ ω₀ < g₂ ω₀) :
    DifferentiableAt ℝ (fun ω ↦ min (g₁ ω) (g₂ ω)) ω₀ :=
  hg₁.congr_of_eventuallyEq <| (hg₁.continuousAt.eventually_lt hg₂.continuousAt hlt).mono
    fun _ hω ↦ min_eq_left hω.le

private theorem isPuiseuxTropicalRoot_iff_of_tropicalEval_eq_min
    {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0) {a c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (heval : ∀ ω : ℝ, puiseuxTropicalEval p ω = min (a + c₁ * ω) (c₂ * ω)) (ω₀ : ℝ) :
    IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = a / (c₂ - c₁) := by
  rw [isPuiseuxTropicalRoot_iff_not_differentiableAt hp ω₀, funext heval]
  let g₁ : ℝ → ℝ := fun ω ↦ a + c₁ * ω; let g₂ : ℝ → ℝ := fun ω ↦ 0 + c₂ * ω
  rw [show (fun ω : ℝ ↦ min (a + c₁ * ω) (c₂ * ω)) = fun ω ↦ min (g₁ ω) (g₂ ω) by
    ext; simp [g₁, g₂]]
  have hg₁ : DifferentiableAt ℝ g₁ ω₀ := by
    simpa [g₁] using (((hasDerivAt_id ω₀).const_mul c₁).const_add a).differentiableAt
  have hg₂ : DifferentiableAt ℝ g₂ ω₀ := by
    simpa [g₂] using (((hasDerivAt_id ω₀).const_mul c₂).const_add 0).differentiableAt
  refine ⟨fun hndiff ↦ ?_, ?_⟩
  · rcases lt_trichotomy (g₁ ω₀) (g₂ ω₀) with hlt | heq | hgt
    · exact absurd (diffAt_min_of_lt hg₁ hg₂ hlt) hndiff
    · simp only [g₁, g₂, zero_add] at heq; rw [eq_div_iff (sub_ne_zero.mpr hc.ne')]; linarith
    · exact absurd (by simpa only [min_comm] using diffAt_min_of_lt hg₂ hg₁ hgt) hndiff
  · rintro rfl hdiff
    have heq0 : g₁ (a / (c₂ - c₁)) = g₂ (a / (c₂ - c₁)) := by
      dsimp only [g₁, g₂]; field_simp [sub_ne_zero.mpr hc.ne']; ring
    have hright : ∀ᶠ ω in nhdsWithin (a / (c₂ - c₁)) (Set.Ioi (a / (c₂ - c₁))),
        min (g₁ ω) (g₂ ω) = g₁ ω := by
      filter_upwards [self_mem_nhdsWithin] with ω (hω : _ < ω)
      have hsub : g₂ ω - g₁ ω = (c₂ - c₁) * (ω - a / (c₂ - c₁)) := by
        dsimp only [g₁, g₂]; linear_combination -heq0
      exact min_eq_left (by nlinarith)
    have hleft : ∀ᶠ ω in nhdsWithin (a / (c₂ - c₁)) (Set.Iio (a / (c₂ - c₁))),
        min (g₁ ω) (g₂ ω) = g₂ ω := by
      filter_upwards [self_mem_nhdsWithin] with ω (hω : ω < _)
      have hsub : g₁ ω - g₂ ω = (c₂ - c₁) * (a / (c₂ - c₁) - ω) := by
        dsimp only [g₁, g₂]; linear_combination heq0
      exact min_eq_right (by nlinarith)
    exact hc.ne ((deriv_eq_of_eventuallyEq_side (uniqueDiffWithinAt_Ioi _) hdiff hright
      (by rw [heq0, min_self, ← heq0])).symm.trans (deriv_eq_of_eventuallyEq_side
      (uniqueDiffWithinAt_Iio _) hdiff hleft (by rw [heq0, min_self])))

private theorem epOrder_of_unique_root {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) {q : ℚ}
    (hq : q ≠ 0) (hiff : ∀ ω₀ : ℝ, IsPuiseuxTropicalRoot (puiseuxCharpoly H) ω₀ ↔ ω₀ = (q : ℝ)) :
    nonzeroTropicalRootFinset (puiseuxCharpoly H) = {q} ∧
      exceptionalPointOrder (puiseuxCharpoly H) = q.den :=
  exceptionalPointOrder_of_unique_nonzero_tropicalRoot (puiseuxCharpoly_ne_zero H) hq
    (fun ω₀ _ ↦ hiff ω₀)

private theorem mem_newtonCarrierSet_mvCharpoly_iff {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X])
    (η ζ : ℕ) : (η, ζ) ∈ newtonCarrierSet (mvCharpoly H) ↔ (H.charpoly.coeff ζ).coeff η ≠ 0 := by
  rw [mem_newtonCarrierSet_iff, mvCharpoly_def, coeff_bivarToMvPoly]; simp

private theorem three_combo_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {v₁ v₂ v₃ : E} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hv₃ : v₃ ∈ S)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    w₁ • v₁ + w₂ • v₂ + w₃ • v₃ ∈ S := by
  have h23 : 0 < w₂ + w₃ := by linarith
  have hu : (w₂ / (w₂ + w₃)) • v₂ + (w₃ / (w₂ + w₃)) • v₃ ∈ S :=
    hS hv₂ hv₃ (by positivity) (by positivity) (by rw [← add_div, div_self h23.ne'])
  simpa [smul_add, smul_smul, mul_div_cancel₀ _ h23.ne', add_assoc] using
    hS hv₁ hu hw₁ h23.le (by linarith)

/-! ### Two-site gain-and-loss Hamiltonian -/

/-- Two-site non-Hermitian dimer Hamiltonian `H_2(α)` with onsite detuning `α` (`Polynomial.X`),
gain/loss coefficient `γ`, and inter-site coupling `κ`. -/
noncomputable def twoSiteHamiltonian (κ γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Matrix.of ![![Polynomial.X + Polynomial.C (Complex.I * γ), Polynomial.C κ],
    ![Polynomial.C κ, -Polynomial.X - Polynomial.C (Complex.I * γ)]]

theorem twoSiteHamiltonian_def (κ γ : ℂ) :
    twoSiteHamiltonian κ γ = Matrix.of
      ![![Polynomial.X + Polynomial.C (Complex.I * γ), Polynomial.C κ],
        ![Polynomial.C κ, -Polynomial.X - Polynomial.C (Complex.I * γ)]] := by rfl

@[simp] theorem twoSiteHamiltonian_zero_zero (κ γ : ℂ) :
    twoSiteHamiltonian κ γ 0 0 = Polynomial.X + Polynomial.C (Complex.I * γ) := by rfl
@[simp] theorem twoSiteHamiltonian_zero_one (κ γ : ℂ) :
    twoSiteHamiltonian κ γ 0 1 = Polynomial.C κ := by rfl
@[simp] theorem twoSiteHamiltonian_one_zero (κ γ : ℂ) :
    twoSiteHamiltonian κ γ 1 0 = Polynomial.C κ := by rfl
@[simp] theorem twoSiteHamiltonian_one_one (κ γ : ℂ) :
    twoSiteHamiltonian κ γ 1 1 = -Polynomial.X - Polynomial.C (Complex.I * γ) := by rfl

/-- Exact characteristic polynomial of `twoSiteHamiltonian κ γ` in `(ℂ[α])[λ]`. -/
theorem charpoly_twoSiteHamiltonian (κ γ : ℂ) :
    (twoSiteHamiltonian κ γ).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (Polynomial.C (γ ^ 2 - κ ^ 2) -
        Polynomial.C (2 * Complex.I * γ) * Polynomial.X - Polynomial.X ^ 2) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two,
    twoSiteHamiltonian_zero_zero, twoSiteHamiltonian_zero_one, twoSiteHamiltonian_one_zero,
    twoSiteHamiltonian_one_one, show Polynomial.X + Polynomial.C (Complex.I * γ) +
      (-Polynomial.X - Polynomial.C (Complex.I * γ)) = 0 by ring, map_zero, zero_mul, sub_zero]
  congr 2; simp only [map_sub, map_mul, map_pow, map_ofNat]
  linear_combination -(Polynomial.C γ ^ 2) * poly_C_I_sq

/-- At balanced gain and loss `γ = κ`, the characteristic polynomial of `twoSiteHamiltonian κ κ`
is `-2 i κ α - α^2 + λ^2`. -/
theorem charpoly_twoSiteHamiltonian_at_ep (κ : ℂ) :
    (twoSiteHamiltonian κ κ).charpoly =
      Polynomial.C (-Polynomial.C (2 * Complex.I * κ) * Polynomial.X - Polynomial.X ^ 2) +
        Polynomial.X ^ 2 := by
  rw [charpoly_twoSiteHamiltonian, sub_self, map_zero, zero_sub, neg_mul, add_comm]

/-- For `κ ≠ 0`, the tropicalization of `twoSiteHamiltonian κ κ` is `ω ↦ min 1 (2 * ω)`. -/
theorem tropicalEval_twoSiteHamiltonian_at_ep {κ : ℂ} (hκ : κ ≠ 0) (ω : ℝ) :
    puiseuxTropicalEval (puiseuxCharpoly (twoSiteHamiltonian κ κ)) ω = min 1 (2 * ω) := by
  have hcoeff := coeff_X_sq_add_C (Polynomial.C (κ ^ 2 - κ ^ 2) -
    Polynomial.C (2 * Complex.I * κ) * Polynomial.X - Polynomial.X ^ 2)
  rw [← charpoly_twoSiteHamiltonian κ κ] at hcoeff
  have hc0 : TauCeti.puiseuxField.addVal ℂ
      (polyToPuiseux ((twoSiteHamiltonian κ κ).charpoly.coeff 0)) = ((1 : ℚ) : WithTop ℚ) := by
    rw [hcoeff.1, sub_self, map_zero, zero_sub,
      show -(Polynomial.C (2 * Complex.I * κ) * Polynomial.X) - Polynomial.X ^ 2 =
        Polynomial.C (-1 : ℂ) * Polynomial.X ^ 2 +
          Polynomial.C (-(2 * Complex.I * κ)) * Polynomial.X by simp; ring]
    exact addVal_polyToPuiseux_quad_eq_one (by simp [Complex.I_ne_zero, hκ])
  simpa using puiseuxTropicalEval_of_quad hc0 hcoeff.2.1 hcoeff.2.2 ω

/-- For `κ ≠ 0`, `ω₀` is a tropical root of `puiseuxCharpoly (twoSiteHamiltonian κ κ)` iff
`ω₀ = 1 / 2`. -/
theorem isPuiseuxTropicalRoot_twoSiteHamiltonian_iff {κ : ℂ} (hκ : κ ≠ 0) (ω₀ : ℝ) :
    IsPuiseuxTropicalRoot (puiseuxCharpoly (twoSiteHamiltonian κ κ)) ω₀ ↔ ω₀ = 1 / 2 := by
  rw [isPuiseuxTropicalRoot_iff_of_tropicalEval_eq_min (puiseuxCharpoly_ne_zero _)
    (a := 1) (c₁ := 0) (c₂ := 2) (by norm_num)
    (fun ω ↦ by simpa using tropicalEval_twoSiteHamiltonian_at_ep hκ ω) ω₀]; norm_num

/-- For `κ ≠ 0`, `puiseuxCharpoly (twoSiteHamiltonian κ κ)` admits a nonzero Puiseux series
eigenvalue root of valuation `1 / 2` (`λ ∼ α^{1/2}` near `α = 0`). -/
theorem exists_puiseuxRoot_val_half_twoSiteHamiltonian_at_ep {κ : ℂ} (hκ : κ ≠ 0) :
    ∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ (puiseuxCharpoly (twoSiteHamiltonian κ κ)).IsRoot s ∧
      TauCeti.puiseuxField.addVal ℂ s = ((1 / 2 : ℚ) : WithTop ℚ) := by
  have htr : Polynomial.IsTropicalRoot (TauCeti.puiseuxField.addVal ℂ)
      (puiseuxCharpoly (twoSiteHamiltonian κ κ)) (1 / 2 : ℚ) := by
    rw [← Polynomial.isTropicalRoot_castReal_iff, ← isPuiseuxTropicalRoot_iff]
    exact (isPuiseuxTropicalRoot_twoSiteHamiltonian_iff hκ ((1 / 2 : ℚ) : ℝ)).mpr (by norm_num)
  obtain ⟨s, hsroot, hsval⟩ := (Polynomial.isTropicalRoot_puiseux_iff_exists_isRoot
    (puiseuxCharpoly_ne_zero (twoSiteHamiltonian κ κ)) (1 / 2)).mp htr
  exact ⟨s, by rintro rfl; simp at hsval, hsroot, hsval⟩

/-- For `κ ≠ 0`, `twoSiteHamiltonian κ κ` has unique nonzero tropical root `1 / 2` and a
second-order exceptional point (`exceptionalPointOrder = 2`) at `α = 0`. -/
theorem exceptionalPointOrder_twoSiteHamiltonian_at_ep {κ : ℂ} (hκ : κ ≠ 0) :
    nonzeroTropicalRootFinset (puiseuxCharpoly (twoSiteHamiltonian κ κ)) = {1 / 2} ∧
      exceptionalPointOrder (puiseuxCharpoly (twoSiteHamiltonian κ κ)) = 2 := by
  simpa using epOrder_of_unique_root (twoSiteHamiltonian κ κ) (q := 1 / 2) (by norm_num)
    (fun ω₀ ↦ by rw [isPuiseuxTropicalRoot_twoSiteHamiltonian_iff hκ ω₀]; norm_num)

/-- Specialization of `twoSiteHamiltonian κ γ` at `α = 0` (`Matrix (Fin 2) (Fin 2) ℂ`). -/
noncomputable def twoSiteMatrixAtZero (κ γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (twoSiteHamiltonian κ γ).map (Polynomial.eval 0)

theorem twoSiteMatrixAtZero_def (κ γ : ℂ) :
    twoSiteMatrixAtZero κ γ = (twoSiteHamiltonian κ γ).map (Polynomial.eval 0) := by rfl

@[simp] theorem twoSiteMatrixAtZero_apply (κ γ : ℂ) (i j : Fin 2) :
    twoSiteMatrixAtZero κ γ i j = (twoSiteHamiltonian κ γ i j).eval 0 := by rfl

/-- Eigenvalue and eigenvector coalescence of `twoSiteMatrixAtZero κ κ` at `α = 0` for `κ ≠ 0`:
the characteristic polynomial is `λ^2`, `H_0 ≠ 0` while `H_0 ^ 2 = 0` (size-`2` Jordan block), and
the eigenspace at `0` collapses to the one-dimensional line spanned by `![Complex.I, 1]`. -/
theorem twoSiteMatrixAtZero_coalescence {κ : ℂ} (hκ : κ ≠ 0) :
    (twoSiteMatrixAtZero κ κ).charpoly = Polynomial.X ^ 2 ∧
      twoSiteMatrixAtZero κ κ ≠ 0 ∧ (twoSiteMatrixAtZero κ κ) ^ 2 = 0 ∧
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ∀ w : Fin 2 → ℂ, (twoSiteMatrixAtZero κ κ).mulVec w = 0 ↔ ∃ c : ℂ, w = c • v := by
  have e00 : twoSiteMatrixAtZero κ κ 0 0 = Complex.I * κ := by simp
  have e01 : twoSiteMatrixAtZero κ κ 0 1 = κ := by simp
  have e10 : twoSiteMatrixAtZero κ κ 1 0 = κ := by simp
  have e11 : twoSiteMatrixAtZero κ κ 1 1 = -(Complex.I * κ) := by simp
  have hsqI : Complex.I * κ * (Complex.I * κ) + κ * κ = 0 := by
    linear_combination (κ ^ 2) * Complex.I_sq
  refine ⟨?_, fun h0 ↦ hκ (by simpa [e01] using congrArg (fun M ↦ M 0 1) h0), ?_,
    ![Complex.I, (1 : ℂ)], fun hv ↦ by simpa using congrFun hv 1, fun w ↦ ?_⟩
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, e00, e01, e10, e11,
      show Complex.I * κ + -(Complex.I * κ) = 0 by ring,
      show Complex.I * κ * -(Complex.I * κ) - κ * κ = 0 by linear_combination -hsqI]; simp
  · rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, sq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      e00, e01, e10, e11, Matrix.zero_apply]
    exact ⟨⟨hsqI, by ring⟩, ⟨by ring, by linear_combination hsqI⟩⟩
  · rw [funext_iff, Fin.forall_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, e00, e01, e10, e11,
      Pi.zero_apply]
    refine ⟨fun ⟨_, h1⟩ ↦ ⟨w 1, ?_⟩, fun ⟨c, hw⟩ ↦ ?_⟩
    · have hw0 : w 0 = w 1 * Complex.I := mul_left_cancel₀ hκ (by linear_combination h1)
      ext i; fin_cases i <;> simp [hw0, mul_comm]
    · subst hw; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one]
      exact ⟨by linear_combination κ * c * Complex.I_sq, by ring⟩

/-- Away from the exceptional locus (`γ ^ 2 ≠ κ ^ 2`), the tropicalization of
`puiseuxCharpoly (twoSiteHamiltonian κ γ)` is `ω ↦ min 0 (2 * ω)`. -/
theorem tropicalEval_twoSiteHamiltonian_off_ep {κ γ : ℂ} (hγκ : γ ^ 2 ≠ κ ^ 2) (ω : ℝ) :
    puiseuxTropicalEval (puiseuxCharpoly (twoSiteHamiltonian κ γ)) ω = min 0 (2 * ω) := by
  have hcoeff := coeff_X_sq_add_C (Polynomial.C (γ ^ 2 - κ ^ 2) -
    Polynomial.C (2 * Complex.I * γ) * Polynomial.X - Polynomial.X ^ 2)
  rw [← charpoly_twoSiteHamiltonian κ γ] at hcoeff
  have hc0 : TauCeti.puiseuxField.addVal ℂ
      (polyToPuiseux ((twoSiteHamiltonian κ γ).charpoly.coeff 0)) = ((0 : ℚ) : WithTop ℚ) := by
    rw [hcoeff.1, WithTop.coe_zero]
    refine addVal_polyToPuiseux_eq_zero_of_coeff_zero_ne_zero ?_
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, mul_zero, sub_zero, Polynomial.coeff_X_pow]
    simpa using sub_ne_zero.mpr hγκ
  simpa using puiseuxTropicalEval_of_quad hc0 hcoeff.2.1 hcoeff.2.2 ω

/-- Away from the exceptional locus (`γ ^ 2 ≠ κ ^ 2`), the unique tropical root of
`puiseuxCharpoly (twoSiteHamiltonian κ γ)` is `ω₀ = 0`, no nonzero tropical root exists, and
`α = 0` is a degenerate point (`IsDegeneratePoint`). -/
theorem isDegeneratePoint_twoSiteHamiltonian_off_ep {κ γ : ℂ} (hγκ : γ ^ 2 ≠ κ ^ 2) :
    (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot (puiseuxCharpoly (twoSiteHamiltonian κ γ)) ω₀ ↔ ω₀ = 0) ∧
      (¬ ∃ ω₀ : ℝ, ω₀ ≠ 0 ∧
        IsPuiseuxTropicalRoot (puiseuxCharpoly (twoSiteHamiltonian κ γ)) ω₀) ∧
      IsDegeneratePoint (puiseuxCharpoly (twoSiteHamiltonian κ γ)) := by
  have hiff : ∀ ω₀ : ℝ,
      IsPuiseuxTropicalRoot (puiseuxCharpoly (twoSiteHamiltonian κ γ)) ω₀ ↔ ω₀ = 0 := fun ω₀ ↦ by
    rw [isPuiseuxTropicalRoot_iff_of_tropicalEval_eq_min (puiseuxCharpoly_ne_zero _)
      (a := 0) (c₁ := 0) (c₂ := 2) (by norm_num)
      (fun ω ↦ by simpa using tropicalEval_twoSiteHamiltonian_off_ep hγκ ω) ω₀]; norm_num
  have hnone : ¬ ∃ ω₀ : ℝ, ω₀ ≠ 0 ∧
      IsPuiseuxTropicalRoot (puiseuxCharpoly (twoSiteHamiltonian κ γ)) ω₀ :=
    fun ⟨ω₀, hω0, htr⟩ ↦ hω0 ((hiff ω₀).mp htr)
  obtain ⟨s, hsroot, hsval⟩ := (Polynomial.isTropicalRoot_puiseux_real_iff_exists_isRoot
    (puiseuxCharpoly_ne_zero (twoSiteHamiltonian κ γ)) 0).mp
      (isPuiseuxTropicalRoot_iff.mp ((hiff 0).mpr rfl))
  exact ⟨hiff, hnone, isDegeneratePoint_of_no_nonzero_tropicalRoot
    (puiseuxCharpoly_ne_zero (twoSiteHamiltonian κ γ))
    ⟨s, by rintro rfl; simp at hsval, hsroot⟩ hnone⟩

/-! ### Three-site trimer gain-and-loss Hamiltonian -/

/-- Three-site non-Hermitian trimer Hamiltonian `H_3(α)` with coupling `κ`, gain/loss `γ`, and
asymmetric onsite potential ray `β = (Real.tan φ) α`. -/
noncomputable def threeSiteHamiltonian (κ γ : ℂ) (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ[X] :=
  Matrix.of ![![Polynomial.X + Polynomial.C (Complex.I * γ), Polynomial.C κ, 0],
    ![Polynomial.C κ, 0, Polynomial.C κ],
    ![0, Polynomial.C κ,
      Polynomial.C (Real.tan φ : ℂ) * Polynomial.X - Polynomial.C (Complex.I * γ)]]

theorem threeSiteHamiltonian_def (κ γ : ℂ) (φ : ℝ) :
    threeSiteHamiltonian κ γ φ = Matrix.of
      ![![Polynomial.X + Polynomial.C (Complex.I * γ), Polynomial.C κ, 0],
        ![Polynomial.C κ, 0, Polynomial.C κ],
        ![0, Polynomial.C κ,
          Polynomial.C (Real.tan φ : ℂ) * Polynomial.X - Polynomial.C (Complex.I * γ)]] := by rfl

/-- Balanced gain-and-loss specialization `γ = √2 κ` of `threeSiteHamiltonian`. -/
noncomputable def threeSiteAtBalanced (κ : ℂ) (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ[X] :=
  threeSiteHamiltonian κ ((Real.sqrt 2 : ℂ) * κ) φ

theorem threeSiteAtBalanced_def (κ : ℂ) (φ : ℝ) :
    threeSiteAtBalanced κ φ = threeSiteHamiltonian κ ((Real.sqrt 2 : ℂ) * κ) φ := by rfl

/-- Exact characteristic polynomial of `threeSiteHamiltonian κ γ φ` in `(ℂ[α])[λ]`. -/
theorem charpoly_threeSiteHamiltonian (κ γ : ℂ) (φ : ℝ) :
    (threeSiteHamiltonian κ γ φ).charpoly =
      Polynomial.X ^ 3 +
        Polynomial.C (-Polynomial.C (1 + (Real.tan φ : ℂ)) * Polynomial.X) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.C (Real.tan φ : ℂ) * Polynomial.X ^ 2 +
          Polynomial.C (Complex.I * γ * ((Real.tan φ : ℂ) - 1)) * Polynomial.X +
          Polynomial.C (γ ^ 2 - 2 * κ ^ 2)) * Polynomial.X +
        Polynomial.C (Polynomial.C (κ ^ 2 * (1 + (Real.tan φ : ℂ))) * Polynomial.X) := by
  let u : ℂ[X] := Polynomial.X + Polynomial.C (Complex.I * γ)
  let v : ℂ[X] := Polynomial.C (Real.tan φ : ℂ) * Polynomial.X - Polynomial.C (Complex.I * γ)
  let k : ℂ[X] := Polynomial.C κ
  have hne := Matrix.charmatrix_apply_ne (threeSiteHamiltonian κ γ φ)
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, hne 0 1 (by decide),
    hne 1 0 (by decide), hne 1 2 (by decide), hne 2 1 (by decide), hne 0 2 (by decide),
    hne 2 0 (by decide)]
  change (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C 0) *
        (Polynomial.X - Polynomial.C v) -
      (Polynomial.X - Polynomial.C u) * (-Polynomial.C k) * (-Polynomial.C k) -
      (-Polynomial.C k) * (-Polynomial.C k) * (Polynomial.X - Polynomial.C v) +
      (-Polynomial.C k) * (-Polynomial.C k) * (-Polynomial.C 0) +
      (-Polynomial.C 0) * (-Polynomial.C k) * (-Polynomial.C k) -
      (-Polynomial.C 0) * (Polynomial.X - Polynomial.C 0) * (-Polynomial.C 0) = _
  have hII : (Polynomial.C (Polynomial.C Complex.I) : (ℂ[X])[X]) ^ 2 = -1 := by
    rw [← map_pow, poly_C_I_sq, map_neg, map_one]
  simp only [u, v, k, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_zero, map_ofNat]
  linear_combination -(Polynomial.C (Polynomial.C γ) ^ 2 * Polynomial.X) * hII

/-- At balanced gain and loss `γ = √2 κ`, the constant-in-`α` part `γ^2 - 2 κ^2` of the `λ`-linear
coefficient vanishes identically. -/
theorem charpoly_threeSiteAtBalanced (κ : ℂ) (φ : ℝ) :
    (threeSiteAtBalanced κ φ).charpoly =
      Polynomial.X ^ 3 +
        Polynomial.C (-Polynomial.C (1 + (Real.tan φ : ℂ)) * Polynomial.X) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.C (Real.tan φ : ℂ) * Polynomial.X ^ 2 +
          Polynomial.C (Complex.I * ((Real.sqrt 2 : ℂ) * κ) * ((Real.tan φ : ℂ) - 1)) *
            Polynomial.X) * Polynomial.X +
        Polynomial.C (Polynomial.C (κ ^ 2 * (1 + (Real.tan φ : ℂ))) * Polynomial.X) := by
  rw [threeSiteAtBalanced_def, charpoly_threeSiteHamiltonian]
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  rw [show ((Real.sqrt 2 : ℂ) * κ) ^ 2 - 2 * κ ^ 2 = 0 by linear_combination κ ^ 2 * h2,
    map_zero, add_zero]

private theorem coeffs_threeSiteAtBalanced (κ : ℂ) (φ : ℝ) :
    let p := (threeSiteAtBalanced κ φ).charpoly
    p.coeff 0 = Polynomial.C (κ ^ 2 * (1 + (Real.tan φ : ℂ))) * Polynomial.X ∧
      p.coeff 1 = Polynomial.C (Real.tan φ : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (Complex.I * ((Real.sqrt 2 : ℂ) * κ) * ((Real.tan φ : ℂ) - 1)) *
          Polynomial.X ∧
      p.coeff 2 = Polynomial.C (-(1 + (Real.tan φ : ℂ))) * Polynomial.X ∧
      p.coeff 3 = 1 ∧ ∀ k : ℕ, p.coeff (k + 4) = 0 := by
  dsimp only; rw [charpoly_threeSiteAtBalanced]
  have hc := coeff_cubic_poly (-Polynomial.C (1 + (Real.tan φ : ℂ)) * Polynomial.X)
    (Polynomial.C (Real.tan φ : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (Complex.I * ((Real.sqrt 2 : ℂ) * κ) * ((Real.tan φ : ℂ) - 1)) * Polynomial.X)
    (Polynomial.C (κ ^ 2 * (1 + (Real.tan φ : ℂ))) * Polynomial.X)
  exact ⟨hc.1, hc.2.1, by rw [hc.2.2.1, map_neg], hc.2.2.2.1, hc.2.2.2.2⟩

private theorem mem_newtonCarrierSet_threeSiteAtBalanced_iff (κ : ℂ) (φ : ℝ) (η ζ : ℕ) :
    (η, ζ) ∈ newtonCarrierSet (mvCharpoly (threeSiteAtBalanced κ φ)) ↔
      (ζ = 0 ∧ η = 1 ∧ κ ^ 2 * (1 + (Real.tan φ : ℂ)) ≠ 0) ∨
        (ζ = 1 ∧ η = 1 ∧
          Complex.I * ((Real.sqrt 2 : ℂ) * κ) * ((Real.tan φ : ℂ) - 1) ≠ 0) ∨
        (ζ = 1 ∧ η = 2 ∧ (Real.tan φ : ℂ) ≠ 0) ∨
        (ζ = 2 ∧ η = 1 ∧ -(1 + (Real.tan φ : ℂ)) ≠ 0) ∨ (ζ = 3 ∧ η = 0) := by
  obtain ⟨hc0_eq, hc1_eq, hc2_eq, hc3_eq, hc_ge⟩ := coeffs_threeSiteAtBalanced κ φ
  have hl0 := coeff_C_mul_X (κ ^ 2 * (1 + (Real.tan φ : ℂ)))
  have hl2 := coeff_C_mul_X (-(1 + (Real.tan φ : ℂ)))
  have hq1 := coeff_C_X_sq_add_C_X (Real.tan φ : ℂ)
    (Complex.I * ((Real.sqrt 2 : ℂ) * κ) * ((Real.tan φ : ℂ) - 1))
  rw [mem_newtonCarrierSet_mvCharpoly_iff]
  rcases ζ with _ | _ | _ | _ | ζ
  · rw [hc0_eq]; rcases η with _ | _ | η <;> [rw [hl0.1]; rw [hl0.2.1]; rw [hl0.2.2 η]] <;> simp
  · rw [hc1_eq]; rcases η with _ | _ | _ | η <;>
      [rw [hq1.1]; rw [hq1.2.1]; rw [hq1.2.2.1]; rw [hq1.2.2.2 η]] <;> simp
  · rw [hc2_eq]; rcases η with _ | _ | η <;> [rw [hl2.1]; rw [hl2.2.1]; rw [hl2.2.2 η]] <;> simp
  · rw [hc3_eq]; rcases η with _ | η <;> simp [Polynomial.coeff_one]
  · rw [hc_ge ζ]; simp

private theorem tan_neg_pi_div_four : Real.tan (-Real.pi / 4) = -1 := by
  simp [neg_div, Real.tan_pi_div_four]

private theorem tan_neg_pi_div_six : Real.tan (-Real.pi / 6) = -(1 / Real.sqrt 3) := by
  simp [neg_div, Real.tan_pi_div_six]

/-! ### Second-order exceptional point of `H_3` at `φ = -π / 4` -/

/-- For `κ ≠ 0` and `φ = -π / 4`, the tropicalization of
`puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))` is `ω ↦ min (1 + ω) (3 * ω)`. -/
theorem tropicalEval_threeSite_neg_pi_div_four {κ : ℂ} (hκ : κ ≠ 0) (ω : ℝ) :
    puiseuxTropicalEval (puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))) ω =
      min (1 + ω) (3 * ω) := by
  obtain ⟨hc0_eq, hc1_eq, hc2_eq, hc3_eq, hc_ge⟩ := coeffs_threeSiteAtBalanced κ (-Real.pi / 4)
  have ht1 := puiseuxCharpoly_tropicalTerm_of_addVal (threeSiteAtBalanced κ (-Real.pi / 4))
    ω 1 1 <| by
      rw [hc1_eq, tan_neg_pi_div_four]; exact addVal_polyToPuiseux_quad_eq_one (mul_ne_zero
        (mul_ne_zero Complex.I_ne_zero (mul_ne_zero sqrt_two_coe_ne_zero hκ)) (by norm_num))
  refine puiseuxTropicalEval_of_cubic (j := 1) ω (by simpa using ht1) hc3_eq hc_ge fun i hi ↦ ?_
  rcases i with _ | _ | _ | i
  · rw [puiseuxCharpoly_tropicalTerm_eq_top _ ω 0 (by rw [hc0_eq, tan_neg_pi_div_four]; simp)]
    exact le_top
  · rw [ht1]; simp
  · rw [puiseuxCharpoly_tropicalTerm_eq_top _ ω 2 (by rw [hc2_eq, tan_neg_pi_div_four]; simp)]
    exact le_top
  · omega

/-- For `κ ≠ 0` and `φ = -π / 4`, `ω₀` is a tropical root of
`puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))` iff `ω₀ = 1 / 2`. -/
theorem isPuiseuxTropicalRoot_threeSite_neg_pi_div_four_iff {κ : ℂ} (hκ : κ ≠ 0) (ω₀ : ℝ) :
    IsPuiseuxTropicalRoot (puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))) ω₀ ↔
      ω₀ = 1 / 2 := by
  rw [isPuiseuxTropicalRoot_iff_of_tropicalEval_eq_min (puiseuxCharpoly_ne_zero _)
    (a := 1) (c₁ := 1) (c₂ := 3) (by norm_num)
    (fun ω ↦ by simpa using tropicalEval_threeSite_neg_pi_div_four hκ ω) ω₀]; norm_num

/-- For `κ ≠ 0` and `φ = -π / 4`, `threeSiteAtBalanced κ (-Real.pi / 4)` has unique nonzero
tropical root `1 / 2` and a second-order exceptional point (`exceptionalPointOrder = 2`). -/
theorem exceptionalPointOrder_threeSite_neg_pi_div_four {κ : ℂ} (hκ : κ ≠ 0) :
    nonzeroTropicalRootFinset (puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))) =
        {1 / 2} ∧
      exceptionalPointOrder (puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))) = 2 := by
  simpa using epOrder_of_unique_root _ (q := 1 / 2) (by norm_num)
    (fun ω₀ ↦ by rw [isPuiseuxTropicalRoot_threeSite_neg_pi_div_four_iff hκ ω₀]; norm_num)

/-- For `κ ≠ 0` and `φ = -π / 4`, the bivariate Newton carrier of `threeSiteAtBalanced` is
`{(1, 1), (2, 1), (0, 3)}`. -/
theorem newtonCarrierSet_threeSite_neg_pi_div_four {κ : ℂ} (hκ : κ ≠ 0) :
    newtonCarrierSet (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))) =
      {(1, 1), (2, 1), (0, 3)} := by
  have hb_ne : Complex.I * ((Real.sqrt 2 : ℂ) * κ) * (((-1 : ℝ) : ℂ) - 1) ≠ 0 := mul_ne_zero
    (mul_ne_zero Complex.I_ne_zero (mul_ne_zero sqrt_two_coe_ne_zero hκ)) (by norm_num)
  ext ⟨η, ζ⟩
  rw [mem_newtonCarrierSet_threeSiteAtBalanced_iff, tan_neg_pi_div_four, iff_true_intro hb_ne]
  norm_num; tauto

/-- At `φ = -π / 4` (`κ ≠ 0`), the lattice point `![1, 1]` lies on the boundary `2 x_0 + x_1 = 3`
and not in the topological interior of the Newton polygon. -/
theorem not_mem_interior_newtonPolytope_threeSite_neg_pi_div_four {κ : ℂ} (hκ : κ ≠ 0) :
    ![(1 : ℝ), 1] ∉
      interior (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))).newtonPolytope := by
  intro hint
  let Hspace : Set (Fin 2 → ℝ) := {x | 3 ≤ 2 * x 0 + x 1}
  have hsub : (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))).newtonPolytope ⊆ Hspace := by
    rw [newtonPolytope_eq_convexHull_newtonCarrierSet,
      newtonCarrierSet_threeSite_neg_pi_div_four hκ]
    refine convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_
    · rintro _ ⟨p, hp, rfl⟩; rcases hp with rfl | rfl | rfl <;> simp [Hspace] <;> norm_num
    · simp only [Hspace, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hy_H : 3 ≤ 2 * (![1 - ε / 2, (1 : ℝ)] : Fin 2 → ℝ) 0 + (![1 - ε / 2, (1 : ℝ)]) 1 :=
    hsub (hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hε, Fin.forall_fin_two]
      simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, by simp [hε]⟩
      rw [show 1 - ε / 2 - 1 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy_H; linarith

/-! ### Third-order exceptional points for `Real.tan φ ≠ -1` and phase transition -/

/-- For `κ ≠ 0` and any angle `φ` with `Real.tan φ ≠ -1`, the tropicalization of
`puiseuxCharpoly (threeSiteAtBalanced κ φ)` is `ω ↦ min 1 (3 * ω)`. -/
theorem tropicalEval_threeSite_of_tan_ne_neg_one {κ : ℂ} (hκ : κ ≠ 0) {φ : ℝ}
    (hφ : Real.tan φ ≠ -1) (ω : ℝ) :
    puiseuxTropicalEval (puiseuxCharpoly (threeSiteAtBalanced κ φ)) ω = min 1 (3 * ω) := by
  obtain ⟨hc0_eq, hc1_eq, hc2_eq, hc3_eq, hc_ge⟩ := coeffs_threeSiteAtBalanced κ φ
  have h1tan : (1 : ℂ) + (Real.tan φ : ℂ) ≠ 0 := by
    exact_mod_cast (fun h : 1 + Real.tan φ = 0 ↦ hφ (by linarith))
  have ht0 := puiseuxCharpoly_tropicalTerm_of_addVal (threeSiteAtBalanced κ φ) ω 0 1 (by
    rw [hc0_eq]; exact addVal_polyToPuiseux_C_mul_X (mul_ne_zero (pow_ne_zero 2 hκ) h1tan))
  have ht2 := puiseuxCharpoly_tropicalTerm_of_addVal (threeSiteAtBalanced κ φ) ω 2 1 (by
    rw [hc2_eq]; exact addVal_polyToPuiseux_C_mul_X (neg_ne_zero.mpr h1tan))
  refine puiseuxTropicalEval_of_cubic (j := 0) ω (by simpa using ht0) hc3_eq hc_ge fun i hi ↦ ?_
  rcases i with _ | _ | _ | i
  · rw [ht0]; simp
  · by_cases htan1 : Real.tan φ = 1
    · have hq := coeff_C_X_sq_add_C_X ((1 : ℝ) : ℂ)
        (Complex.I * ((Real.sqrt 2 : ℂ) * κ) * (((1 : ℝ) : ℂ) - 1))
      rw [puiseuxCharpoly_tropicalTerm_of_addVal _ ω 1 2 (by
        rw [hc1_eq, htan1, WithTop.coe_ofNat]
        exact addVal_polyToPuiseux_eq_two_of_coeff hq.1 (by rw [hq.2.1]; norm_num)
          (by rw [hq.2.2.1]; norm_num)), WithTop.coe_le_coe]
      exact min_one_three_mul_le_linear ω (by norm_num) (by norm_num) (by norm_num)
    · rw [puiseuxCharpoly_tropicalTerm_of_addVal _ ω 1 1 (by
        rw [hc1_eq]
        exact addVal_polyToPuiseux_quad_eq_one (mul_ne_zero
          (mul_ne_zero Complex.I_ne_zero (mul_ne_zero sqrt_two_coe_ne_zero hκ))
          (sub_ne_zero.mpr (by exact_mod_cast htan1)))), WithTop.coe_le_coe]
      exact min_one_three_mul_le_linear ω (by norm_num) (by norm_num) (by norm_num)
  · rw [ht2, WithTop.coe_le_coe]
    exact min_one_three_mul_le_linear ω (by norm_num) (by norm_num) (by norm_num)
  · omega

/-- For `κ ≠ 0` and `Real.tan φ ≠ -1`, `ω₀` is a tropical root of
`puiseuxCharpoly (threeSiteAtBalanced κ φ)` iff `ω₀ = 1 / 3`. -/
theorem isPuiseuxTropicalRoot_threeSite_of_tan_ne_neg_one_iff {κ : ℂ} (hκ : κ ≠ 0) {φ : ℝ}
    (hφ : Real.tan φ ≠ -1) (ω₀ : ℝ) :
    IsPuiseuxTropicalRoot (puiseuxCharpoly (threeSiteAtBalanced κ φ)) ω₀ ↔ ω₀ = 1 / 3 := by
  rw [isPuiseuxTropicalRoot_iff_of_tropicalEval_eq_min (puiseuxCharpoly_ne_zero _)
    (a := 1) (c₁ := 0) (c₂ := 3) (by norm_num)
    (fun ω ↦ by simpa using tropicalEval_threeSite_of_tan_ne_neg_one hκ hφ ω) ω₀]; norm_num

/-- For `κ ≠ 0` and `Real.tan φ ≠ -1`, `threeSiteAtBalanced κ φ` has unique nonzero tropical root
`1 / 3` and a third-order exceptional point (`exceptionalPointOrder = 3`). -/
theorem exceptionalPointOrder_threeSite_of_tan_ne_neg_one {κ : ℂ} (hκ : κ ≠ 0) {φ : ℝ}
    (hφ : Real.tan φ ≠ -1) :
    nonzeroTropicalRootFinset (puiseuxCharpoly (threeSiteAtBalanced κ φ)) = {1 / 3} ∧
      exceptionalPointOrder (puiseuxCharpoly (threeSiteAtBalanced κ φ)) = 3 := by
  simpa using epOrder_of_unique_root _ (q := 1 / 3) (by norm_num)
    (fun ω₀ ↦ by rw [isPuiseuxTropicalRoot_threeSite_of_tan_ne_neg_one_iff hκ hφ ω₀]; norm_num)

private theorem tan_neg_pi_div_six_ne_neg_one : Real.tan (-Real.pi / 6) ≠ -1 := by
  rw [tan_neg_pi_div_six]; intro h
  have hsqrt : Real.sqrt 3 = 1 := (div_eq_one_iff_eq
    (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))).mp (by linarith) |>.symm
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hsqrt] at hsq; norm_num at hsq

/-- Specialization at `φ = -π / 6` (`κ ≠ 0`): unique nonzero tropical root `1 / 3` and third-order
exceptional point (`exceptionalPointOrder = 3`). -/
theorem exceptionalPointOrder_threeSite_neg_pi_div_six {κ : ℂ} (hκ : κ ≠ 0) :
    nonzeroTropicalRootFinset (puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))) =
        {1 / 3} ∧
      exceptionalPointOrder (puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))) = 3 :=
  exceptionalPointOrder_threeSite_of_tan_ne_neg_one hκ tan_neg_pi_div_six_ne_neg_one

/-- Specialization at `φ = π / 4` (`κ ≠ 0`): unique nonzero tropical root `1 / 3` and third-order
exceptional point (`exceptionalPointOrder = 3`). -/
theorem exceptionalPointOrder_threeSite_pi_div_four {κ : ℂ} (hκ : κ ≠ 0) :
    nonzeroTropicalRootFinset (puiseuxCharpoly (threeSiteAtBalanced κ (Real.pi / 4))) =
        {1 / 3} ∧
      exceptionalPointOrder (puiseuxCharpoly (threeSiteAtBalanced κ (Real.pi / 4))) = 3 :=
  exceptionalPointOrder_threeSite_of_tan_ne_neg_one hκ (by norm_num [Real.tan_pi_div_four])

/-- Exceptional-point order transition in the balanced three-site trimer (`κ ≠ 0`): rotating `φ`
from `-π / 4` to `π / 4` or `-π / 6` transitions `exceptionalPointOrder` from `2` to `3`. -/
theorem threeSite_ep_order_transition {κ : ℂ} (hκ : κ ≠ 0) :
    exceptionalPointOrder (puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 4))) = 2 ∧
      exceptionalPointOrder (puiseuxCharpoly (threeSiteAtBalanced κ (Real.pi / 4))) = 3 ∧
      exceptionalPointOrder (puiseuxCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))) = 3 :=
  ⟨(exceptionalPointOrder_threeSite_neg_pi_div_four hκ).2,
    (exceptionalPointOrder_threeSite_pi_div_four hκ).2,
    (exceptionalPointOrder_threeSite_neg_pi_div_six hκ).2⟩

/-- For `κ ≠ 0` and `φ = -π / 6`, the bivariate Newton carrier of `threeSiteAtBalanced` is
`{(1, 0), (1, 1), (2, 1), (1, 2), (0, 3)}`. -/
theorem newtonCarrierSet_threeSite_neg_pi_div_six {κ : ℂ} (hκ : κ ≠ 0) :
    newtonCarrierSet (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))) =
      {(1, 0), (1, 1), (2, 1), (1, 2), (0, 3)} := by
  have h1tan : (1 : ℂ) + (Real.tan (-Real.pi / 6) : ℂ) ≠ 0 := by
    exact_mod_cast (fun h : 1 + Real.tan (-Real.pi / 6) = 0 ↦
      tan_neg_pi_div_six_ne_neg_one (by linarith))
  have htan_neg : Real.tan (-Real.pi / 6) < 0 := by
    rw [tan_neg_pi_div_six]
    linarith [div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  have htan0 : (Real.tan (-Real.pi / 6) : ℂ) ≠ 0 := by exact_mod_cast htan_neg.ne
  have htan1 : (Real.tan (-Real.pi / 6) : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by linarith : Real.tan (-Real.pi / 6) ≠ 1))
  ext ⟨η, ζ⟩
  rw [mem_newtonCarrierSet_threeSiteAtBalanced_iff,
    iff_true_intro (mul_ne_zero (pow_ne_zero 2 hκ) h1tan),
    iff_true_intro (mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (mul_ne_zero sqrt_two_coe_ne_zero hκ)) htan1),
    iff_true_intro htan0, iff_true_intro (neg_ne_zero.mpr h1tan)]
  simp only [and_true, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; tauto

/-- At `φ = -π / 6` (`κ ≠ 0`), `(1, 1)` belongs to the Newton carrier, equals the strict
barycentric combination `(1 / 2) • ![1, 0] + (1 / 4) • ![2, 1] + (1 / 4) • ![0, 3]` of the three
outer vertices, and lies in the topological interior of the Newton polygon. -/
theorem interior_lattice_point_threeSite_neg_pi_div_six {κ : ℂ} (hκ : κ ≠ 0) :
    (1, 1) ∈ newtonCarrierSet (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))) ∧
      (1 / 2 : ℝ) • ![(1 : ℝ), 0] + (1 / 4 : ℝ) • ![(2 : ℝ), 1] +
        (1 / 4 : ℝ) • ![(0 : ℝ), 3] = ![(1 : ℝ), 1] ∧
      ![(1 : ℝ), 1] ∈
        interior (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))).newtonPolytope := by
  have hcarrier := newtonCarrierSet_threeSite_neg_pi_div_six hκ
  have hmem : ∀ η ζ : ℕ, (η, ζ) ∈ newtonCarrierSet
      (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))) →
      ![(η : ℝ), (ζ : ℝ)] ∈ (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))).newtonPolytope :=
    fun η ζ h ↦ newtonPolytope_eq_convexHull_newtonCarrierSet _ ▸
      subset_convexHull ℝ _ ⟨_, h, rfl⟩
  refine ⟨by rw [hcarrier]; simp, by ext i; fin_cases i <;> simp <;> norm_num, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset
    (Metric.ball_mem_nhds ![(1 : ℝ), 1] (by norm_num : (0 : ℝ) < 1 / 5)) fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 5), Fin.forall_fin_two] at hx
  simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
  rcases abs_lt.mp hx.1 with ⟨hx0_lo, hx0_hi⟩
  rcases abs_lt.mp hx.2 with ⟨hx1_lo, hx1_hi⟩
  rw [show x = ((-x 0 - x 1 + 3) / 2) • ![(1 : ℝ), 0] +
      ((3 * x 0 + x 1 - 3) / 4) • ![(2 : ℝ), 1] + ((-x 0 + x 1 + 1) / 4) • ![(0 : ℝ), 3] by
    ext i; fin_cases i <;> simp <;> ring]
  exact three_combo_mem_convex
    (MvPolynomial.convex_newtonPolytope (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))))
    (by simpa using hmem 1 0 (by rw [hcarrier]; simp))
    (by simpa using hmem 2 1 (by rw [hcarrier]; simp))
    (by simpa using hmem 0 3 (by rw [hcarrier]; simp)) (by linarith) (by linarith) (by linarith)
    (by ring)

/-- **Fig. 2a Amoeba Vacuole (`φ = -π / 6`, `κ ≠ 0`)**: the complementary component `C` of
`Complex.amoeba (mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))).polyZeroLocus` containing the
shifted basepoint `p₀ := ![Real.log ‖κ‖, Real.log ‖κ‖ - Real.log 2]` is nonempty, open,
connected, and bounded (a genuine bounded amoeba vacuole). -/
theorem amoeba_vacuole_threeSite_neg_pi_div_six {κ : ℂ} (hκ : κ ≠ 0) :
    let F := mvCharpoly (threeSiteAtBalanced κ (-Real.pi / 6))
    let p₀ : Fin 2 → ℝ := ![Real.log ‖κ‖, Real.log ‖κ‖ - Real.log 2]
    let C := connectedComponentIn (Complex.amoeba F.polyZeroLocus)ᶜ p₀
    p₀ ∈ C ∧ IsOpen C ∧ IsConnected C ∧ Bornology.IsBounded C ∧
      C ⊆ (Complex.amoeba F.polyZeroLocus)ᶜ := by
  intro F p₀ C
  have hF_scale : ∀ α lam : ℂ, F.eval ![κ * α, κ * lam] = κ ^ 3 * trimerF1.eval ![α, lam] := by
    intro α lam
    dsimp only [F]
    rw [mvCharpoly_def, charpoly_threeSiteAtBalanced, tan_neg_pi_div_six,
      ← sTrimer_def, trimerF1_def]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, bivarToMvPoly_X, bivarToMvPoly_C,
      Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  let v₀ : Fin 2 → ℝ := ![Real.log ‖κ‖, Real.log ‖κ‖]
  let e : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) := Homeomorph.addRight v₀
  have hp₀_eq : p₀ = e ![0, -Real.log 2] := by
    ext i; fin_cases i <;> simp [p₀, e, v₀]; ring
  have hamoeba_iff : ∀ y : Fin 2 → ℝ,
      e y ∈ Complex.amoeba F.polyZeroLocus ↔ y ∈ Complex.amoeba trimerF1.polyZeroLocus := by
    intro y
    constructor
    · intro hy
      rcases Complex.mem_amoeba_iff.mp hy with ⟨w, hw_loc, hw_tor, hw_log⟩
      let z : Fin 2 → ℂ := ![w 0 / κ, w 1 / κ]
      refine Complex.mem_amoeba_iff.mpr ⟨z, ?_, ?_, ?_⟩
      · rw [MvPolynomial.mem_polyZeroLocus_iff] at hw_loc ⊢
        have hw_eq : ![κ * z 0, κ * z 1] = w := by
          ext i; fin_cases i <;> simp [z, mul_div_cancel₀ _ hκ]
        have hmul : κ ^ 3 * MvPolynomial.eval z trimerF1 = 0 := by
          have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
          rw [← hz_eq, ← hF_scale, hw_eq, hw_loc]
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hκ)
      · intro i; fin_cases i <;> exact div_ne_zero (hw_tor _) hκ
      · ext i
        have hi := congrFun hw_log i
        rw [Complex.torusLog_apply] at hi ⊢
        have hv₀ : v₀ i = Real.log ‖κ‖ := by fin_cases i <;> rfl
        have hwi : ‖w i‖ / ‖κ‖ = Real.exp (y i) := by
          have hlog : Real.log ‖w i‖ = y i + Real.log ‖κ‖ := by
            simpa [e, hv₀] using hi
          rw [← Real.exp_log (norm_pos_iff.mpr (hw_tor i)), hlog, Real.exp_add, Real.exp_log
            (norm_pos_iff.mpr hκ), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hκ)]
        have hzi : z i = w i / κ := by fin_cases i <;> rfl
        rw [hzi, norm_div, hwi, Real.log_exp]
    · intro hy
      rcases Complex.mem_amoeba_iff.mp hy with ⟨z, hz_loc, hz_tor, hz_log⟩
      let w : Fin 2 → ℂ := ![κ * z 0, κ * z 1]
      refine Complex.mem_amoeba_iff.mpr ⟨w, ?_, ?_, ?_⟩
      · rw [MvPolynomial.mem_polyZeroLocus_iff] at hz_loc ⊢
        have hw_eq : w = ![κ * z 0, κ * z 1] := rfl
        have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
        rw [hw_eq, hF_scale, hz_eq, hz_loc, mul_zero]
      · intro i; fin_cases i <;> exact mul_ne_zero hκ (hz_tor _)
      · ext i
        have hi := congrFun hz_log i
        rw [Complex.torusLog_apply] at hi ⊢
        have hv₀ : v₀ i = Real.log ‖κ‖ := by fin_cases i <;> rfl
        have hwi : w i = κ * z i := by fin_cases i <;> rfl
        rw [hwi, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hκ)
          (norm_ne_zero_iff.mpr (hz_tor i)), hi]
        simp [e, hv₀, add_comm]
  obtain ⟨h1_mem, _, h1_conn, h1_bdd, h1_sub⟩ := trimerF1_vacuole_bounded
  let C₁ := connectedComponentIn (Complex.amoeba trimerF1.polyZeroLocus)ᶜ ![0, -Real.log 2]
  have hp₀_not : p₀ ∈ (Complex.amoeba F.polyZeroLocus)ᶜ := by
    rw [Set.mem_compl_iff, hp₀_eq, hamoeba_iff]
    exact h1_sub h1_mem
  have hmem0 : p₀ ∈ C := mem_connectedComponentIn hp₀_not
  have hopen : IsOpen C := (isClosed_amoeba_polyZeroLocus F).isOpen_compl.connectedComponentIn
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hp₀_not
  have hC_eq : C = e '' C₁ := by
    refine le_antisymm ?_ ?_
    · have himg : e.symm '' C ⊆ C₁ := by
        refine (hconn.isPreconnected.image e.symm
          e.symm.continuous.continuousOn).subset_connectedComponentIn
          ⟨p₀, hmem0, by simp [hp₀_eq]⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [Set.mem_compl_iff, ← hamoeba_iff, e.apply_symm_apply]
        exact connectedComponentIn_subset _ _ hx
      intro x hx
      refine ⟨e.symm x, himg ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    · refine (h1_conn.isPreconnected.image e e.continuous.continuousOn).subset_connectedComponentIn
        ⟨![0, -Real.log 2], h1_mem, hp₀_eq.symm⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [Set.mem_compl_iff, hamoeba_iff]
      exact h1_sub hy
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)).mp h1_bdd
  have hC_sub : C ⊆ Metric.closedBall (0 : Fin 2 → ℝ) (R + dist v₀ 0) := by
    rw [hC_eq]
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall]
    calc dist (e y) 0 ≤ dist (e y) (e 0) + dist (e 0) 0 := dist_triangle _ _ _
      _ = dist y 0 + dist v₀ 0 := by simp [e]
      _ ≤ R + dist v₀ 0 := add_le_add (Metric.mem_closedBall.mp (hR hy)) le_rfl
  exact ⟨hmem0, hopen, hconn, Metric.isBounded_closedBall.subset hC_sub,
    connectedComponentIn_subset _ _⟩

end Papers.arxiv_2301_13485

