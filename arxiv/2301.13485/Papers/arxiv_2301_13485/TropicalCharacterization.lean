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

public import PaperLib.Algebra.Tropical.AmoebaTentacles
public import Papers.arxiv_2301_13485.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tropical Characterization of Exceptional Points, Amoeba Tentacles, and Non-Archimedean Amoebas

This module proves the main propositions and Methods-section dualities of `arXiv:2301.13485v3`
under standard Lean axioms:

1. **Tropical characterization of exceptional point order and degenerate points**:
   - `puiseuxTropicalEval`, `IsPuiseuxTropicalRoot`, bend-locus equivalence
     `isPuiseuxTropicalRoot_iff_not_differentiableAt`, and `nonzeroTropicalRootFinset`.
   - `exceptionalPointOrder_eq_max_tropicalRoot_den`,
     `isDegeneratePoint_of_no_nonzero_tropicalRoot`, and `matrix_exceptionalPointOrder_dichotomy`.
2. **Amoeba tentacle directions and Newton polygon outer normals**:
   - `amoeba_tentacleDirections_eq_newtonPolygon_outerNormals`,
     `amoeba_unitTentacleDirections_eq_newtonPolygon_unitOuterNormals`, and
     `amoeba_tentacleDirections_mvCharpoly`.
3. **Methods: Newton polygon carrier and non-archimedean amoeba**:
   - `newtonCarrierSet`, `newtonPolytope_eq_convexHull_newtonCarrierSet`, and
     `newtonLineConstraint_iff_dotProduct`.
   - `puiseuxAbsVal`, `puiseuxAbsVal_mul_and_ultrametric`, `puiseuxTorusLog`, and
     `nonArchimedeanAmoeba_univariate_eq_tropicalRoots`.

## Main declarations

* `Papers.arxiv_2301_13485.puiseuxTropicalEval`,
  `Papers.arxiv_2301_13485.IsPuiseuxTropicalRoot`,
  `Papers.arxiv_2301_13485.nonzeroTropicalRootFinset`
* `Papers.arxiv_2301_13485.exceptionalPointOrder_eq_max_tropicalRoot_den`,
  `Papers.arxiv_2301_13485.isDegeneratePoint_of_no_nonzero_tropicalRoot`,
  `Papers.arxiv_2301_13485.matrix_exceptionalPointOrder_dichotomy`,
  `Papers.arxiv_2301_13485.exceptionalPointOrder_of_unique_nonzero_tropicalRoot`
* `Papers.arxiv_2301_13485.amoeba_tentacleDirections_eq_newtonPolygon_outerNormals`,
  `Papers.arxiv_2301_13485.amoeba_unitTentacleDirections_eq_newtonPolygon_unitOuterNormals`,
  `Papers.arxiv_2301_13485.amoeba_tentacleDirections_mvCharpoly`
* `Papers.arxiv_2301_13485.newtonCarrierSet`,
  `Papers.arxiv_2301_13485.newtonPolytope_eq_convexHull_newtonCarrierSet`,
  `Papers.arxiv_2301_13485.newtonLineConstraint_iff_dotProduct`
* `Papers.arxiv_2301_13485.puiseuxAbsVal`,
  `Papers.arxiv_2301_13485.puiseuxTorusLog`,
  `Papers.arxiv_2301_13485.nonArchimedeanAmoeba_univariate_eq_tropicalRoots`

## Source correspondence

* `main.tex` (`arXiv:2301.13485v3`):
  * Lines 120–134 (Tropicalization, bend locus, and exceptional point order proposition):
    `puiseuxTropicalEval`, `IsPuiseuxTropicalRoot`,
    `isPuiseuxTropicalRoot_iff_not_differentiableAt`,
    `exceptionalPointOrder_eq_max_tropicalRoot_den`,
    `isDegeneratePoint_of_no_nonzero_tropicalRoot`,
    `matrix_exceptionalPointOrder_dichotomy`.
  * Lines 166–181 (Amoeba tentacles and Newton polygon outer normals proposition):
    `amoeba_tentacleDirections_eq_newtonPolygon_outerNormals`,
    `amoeba_unitTentacleDirections_eq_newtonPolygon_unitOuterNormals`,
    `amoeba_tentacleDirections_mvCharpoly`.
  * Lines 319–344 (Methods: Newton polygon formalism and non-archimedean amoeba):
    `newtonCarrierSet`, `newtonPolytope_eq_convexHull_newtonCarrierSet`,
    `newtonLineConstraint_iff_dotProduct`, `puiseuxAbsVal`, `puiseuxTorusLog`,
    `nonArchimedeanAmoeba_univariate_eq_tropicalRoots`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_13485

open scoped Polynomial Matrix

/-! ### Tropicalization `trop(p)`, tropical roots, and bend-locus equivalence -/

/-- Real-valued tropicalization `trop(p) : ℝ → ℝ` of `p ∈ ℂ{{ν}}[λ]`, defined as
`ω ↦ min_i (val(a_i) + i · ω)`. -/
noncomputable def puiseuxTropicalEval (p : (TauCeti.puiseuxField ℂ)[X]) : ℝ → ℝ :=
  Polynomial.tropicalEval (TauCeti.puiseuxField.addVal ℂ).castReal p

theorem puiseuxTropicalEval_def (p : (TauCeti.puiseuxField ℂ)[X]) :
    puiseuxTropicalEval p =
      Polynomial.tropicalEval (TauCeti.puiseuxField.addVal ℂ).castReal p := by rfl

@[simp]
theorem puiseuxTropicalEval_apply (p : (TauCeti.puiseuxField ℂ)[X]) (ω : ℝ) :
    puiseuxTropicalEval p ω =
      Polynomial.tropicalEval (TauCeti.puiseuxField.addVal ℂ).castReal p ω := by rfl

/-- A real number `ω₀ ∈ ℝ` is a tropical root of `trop(p)` if the minimum defining `trop(p)(ω₀)` is
attained by at least two distinct indices in the support of `p`. -/
def IsPuiseuxTropicalRoot (p : (TauCeti.puiseuxField ℂ)[X]) (ω₀ : ℝ) : Prop :=
  Polynomial.IsTropicalRoot (TauCeti.puiseuxField.addVal ℂ).castReal p ω₀

theorem isPuiseuxTropicalRoot_def (p : (TauCeti.puiseuxField ℂ)[X]) (ω₀ : ℝ) :
    IsPuiseuxTropicalRoot p ω₀ =
      Polynomial.IsTropicalRoot (TauCeti.puiseuxField.addVal ℂ).castReal p ω₀ := by rfl

@[simp]
theorem isPuiseuxTropicalRoot_iff {p : (TauCeti.puiseuxField ℂ)[X]} {ω₀ : ℝ} :
    IsPuiseuxTropicalRoot p ω₀ ↔
      Polynomial.IsTropicalRoot (TauCeti.puiseuxField.addVal ℂ).castReal p ω₀ := by rfl

/-- Bend-locus equivalence: for any nonzero `p ∈ ℂ{{ν}}[λ]`, `ω₀ ∈ ℝ` is a tropical root of
`trop(p)` if and only if `trop(p)` is not differentiable at `ω₀`. -/
theorem isPuiseuxTropicalRoot_iff_not_differentiableAt {p : (TauCeti.puiseuxField ℂ)[X]}
    (hp : p ≠ 0) (ω₀ : ℝ) :
    IsPuiseuxTropicalRoot p ω₀ ↔ ¬ DifferentiableAt ℝ (puiseuxTropicalEval p) ω₀ := by
  rw [isPuiseuxTropicalRoot_def, puiseuxTropicalEval_def]
  exact Polynomial.isTropicalRoot_iff_not_differentiableAt _ hp ω₀

/-- Every real tropical root of `trop(p)` is rational (`ω₀ = m / n ∈ ℚ`). -/
theorem exists_rat_of_isPuiseuxTropicalRoot {p : (TauCeti.puiseuxField ℂ)[X]} {ω₀ : ℝ}
    (h : IsPuiseuxTropicalRoot p ω₀) :
    ∃ q : ℚ, (q : ℝ) = ω₀ :=
  Polynomial.exists_rat_eq_of_isTropicalRoot_castReal _ (isPuiseuxTropicalRoot_iff.mp h)

/-- Finite set of nonzero rational tropical roots of `trop(p)`. -/
noncomputable def nonzeroTropicalRootFinset (p : (TauCeti.puiseuxField ℂ)[X]) : Finset ℚ :=
  (Polynomial.tropicalRootFinset (TauCeti.puiseuxField.addVal ℂ) p).erase 0

theorem nonzeroTropicalRootFinset_def (p : (TauCeti.puiseuxField ℂ)[X]) :
    nonzeroTropicalRootFinset p =
      (Polynomial.tropicalRootFinset (TauCeti.puiseuxField.addVal ℂ) p).erase 0 := by rfl

@[simp]
theorem mem_nonzeroTropicalRootFinset_iff (p : (TauCeti.puiseuxField ℂ)[X]) (q : ℚ) :
    q ∈ nonzeroTropicalRootFinset p ↔
      q ≠ 0 ∧ IsPuiseuxTropicalRoot p (q : ℝ) := by
  rw [nonzeroTropicalRootFinset_def, Finset.mem_erase, Polynomial.mem_tropicalRootFinset_iff,
    isPuiseuxTropicalRoot_iff, Polynomial.isTropicalRoot_castReal_iff]

/-- Every nonzero real tropical root of `trop(p)` lies in `nonzeroTropicalRootFinset p` via
`ℚ ↪ ℝ`, and vice versa. -/
theorem exists_nonzero_isPuiseuxTropicalRoot_iff (p : (TauCeti.puiseuxField ℂ)[X]) :
    (∃ ω₀ : ℝ, ω₀ ≠ 0 ∧ IsPuiseuxTropicalRoot p ω₀) ↔
      (nonzeroTropicalRootFinset p).Nonempty := by
  constructor
  · rintro ⟨ω₀, hω0, htr⟩
    obtain ⟨q, rfl⟩ := exists_rat_of_isPuiseuxTropicalRoot htr
    exact ⟨q, (mem_nonzeroTropicalRootFinset_iff p q).mpr ⟨by exact_mod_cast hω0, htr⟩⟩
  · rintro ⟨q, hq⟩
    rcases (mem_nonzeroTropicalRootFinset_iff p q).mp hq with ⟨hq0, htr⟩
    exact ⟨(q : ℝ), by exact_mod_cast hq0, htr⟩

/-- `trop(p)` has a nonzero tropical root if and only if `p` has a nontrivial Puiseux series
root. -/
theorem exists_nonzero_tropicalRoot_iff_hasNontrivialPuiseuxRoot
    {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0) :
    (∃ ω₀ : ℝ, ω₀ ≠ 0 ∧ IsPuiseuxTropicalRoot p ω₀) ↔ HasNontrivialPuiseuxRoot p := by
  rw [exists_nonzero_isPuiseuxTropicalRoot_iff, ← nontrivialRootValFinset_nonempty_iff hp,
    nonzeroTropicalRootFinset_def, nontrivialRootValFinset_def,
    Polynomial.tropicalRootFinset_eq_rootValuationFinset hp]

/-- **Tropical Characterization of Exceptional Point Order**: if `trop(p)` has a nonzero tropical
root (`p ≠ 0`), then `p` has a nontrivial Puiseux root and the exceptional point order at `ν = 0`
equals the maximum reduced denominator `q.den` over all nonzero tropical roots `q = m / n` of
`trop(p)`. -/
theorem exceptionalPointOrder_eq_max_tropicalRoot_den {p : (TauCeti.puiseuxField ℂ)[X]}
    (hp : p ≠ 0) (htrop : ∃ ω₀ : ℝ, ω₀ ≠ 0 ∧ IsPuiseuxTropicalRoot p ω₀) :
    HasNontrivialPuiseuxRoot p ∧
      exceptionalPointOrder p =
        (nonzeroTropicalRootFinset p).sup'
          ((exists_nonzero_isPuiseuxTropicalRoot_iff p).mp htrop) Rat.den := by
  refine ⟨(exists_nonzero_tropicalRoot_iff_hasNontrivialPuiseuxRoot hp).mp htrop, ?_⟩
  rw [exceptionalPointOrder_def, Finset.sup'_eq_sup, nonzeroTropicalRootFinset_def,
    nontrivialRootValFinset_def, Polynomial.tropicalRootFinset_eq_rootValuationFinset hp]

/-- **Tropical Characterization of Degenerate Points**: if `p ≠ 0` has at least one nonzero root
and `trop(p)` has no nonzero tropical roots, then `ν = 0` is a degenerate point of `p`. -/
theorem isDegeneratePoint_of_no_nonzero_tropicalRoot {p : (TauCeti.puiseuxField ℂ)[X]}
    (hp : p ≠ 0) (hroot : ∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ p.IsRoot s)
    (htrop : ¬ ∃ ω₀ : ℝ, ω₀ ≠ 0 ∧ IsPuiseuxTropicalRoot p ω₀) :
    IsDegeneratePoint p := by
  rw [isDegeneratePoint_iff]
  refine ⟨hroot, fun s hs0 hsroot ↦ ?_⟩
  by_contra hval0
  exact htrop ((exists_nonzero_tropicalRoot_iff_hasNontrivialPuiseuxRoot hp).mpr
    (hasNontrivialPuiseuxRoot_iff.mpr ⟨s, hs0, hsroot, hval0⟩))

/-- **Full Tropical Dichotomy for Matrix Hamiltonians `H(ν)`**: for any `H : Matrix (Fin N) (Fin N)
ℂ[X]` whose characteristic polynomial `p = puiseuxCharpoly H` has at least one nonzero Puiseux
root, either `trop(p)` has a nonzero tropical root and the exceptional point order of `H(ν)` at
`ν = 0` is the maximum reduced denominator over all nonzero tropical roots of `trop(p)`, or
`trop(p)` has no nonzero tropical roots and `ν = 0` is a degenerate point. -/
theorem matrix_exceptionalPointOrder_dichotomy {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X])
    (hroot : ∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ (puiseuxCharpoly H).IsRoot s) :
    (∀ htrop : (∃ ω₀ : ℝ, ω₀ ≠ 0 ∧ IsPuiseuxTropicalRoot (puiseuxCharpoly H) ω₀),
      HasNontrivialPuiseuxRoot (puiseuxCharpoly H) ∧
        exceptionalPointOrder (puiseuxCharpoly H) =
          (nonzeroTropicalRootFinset (puiseuxCharpoly H)).sup'
            ((exists_nonzero_isPuiseuxTropicalRoot_iff (puiseuxCharpoly H)).mp htrop) Rat.den) ∧
    ((¬ ∃ ω₀ : ℝ, ω₀ ≠ 0 ∧ IsPuiseuxTropicalRoot (puiseuxCharpoly H) ω₀) →
      IsDegeneratePoint (puiseuxCharpoly H)) :=
  ⟨fun htrop ↦ exceptionalPointOrder_eq_max_tropicalRoot_den (puiseuxCharpoly_ne_zero H) htrop,
    isDegeneratePoint_of_no_nonzero_tropicalRoot (puiseuxCharpoly_ne_zero H) hroot⟩

/-- Helper lemma: if `trop(p)` has a unique nonzero tropical root `q : ℚ` (`q ≠ 0`), then
`nonzeroTropicalRootFinset p = {q}` and `exceptionalPointOrder p = q.den`. -/
theorem exceptionalPointOrder_of_unique_nonzero_tropicalRoot
    {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0) {q : ℚ} (hq0 : q ≠ 0)
    (huniq : ∀ ω₀ : ℝ, ω₀ ≠ 0 → (IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = (q : ℝ))) :
    nonzeroTropicalRootFinset p = {q} ∧ exceptionalPointOrder p = q.den := by
  have hfin : nonzeroTropicalRootFinset p = {q} := by
    ext r
    rw [mem_nonzeroTropicalRootFinset_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hr0, htr⟩
      have hcast := (huniq (r : ℝ) (by exact_mod_cast hr0)).mp htr
      exact_mod_cast hcast
    · intro hr
      rw [hr]
      exact ⟨hq0, (huniq (q : ℝ) (by exact_mod_cast hq0)).mpr rfl⟩
  have htrop : ∃ ω₀ : ℝ, ω₀ ≠ 0 ∧ IsPuiseuxTropicalRoot p ω₀ :=
    ⟨(q : ℝ), by exact_mod_cast hq0, (huniq (q : ℝ) (by exact_mod_cast hq0)).mpr rfl⟩
  obtain ⟨_, hord⟩ := exceptionalPointOrder_eq_max_tropicalRoot_den hp htrop
  refine ⟨hfin, ?_⟩
  rw [hord, Finset.sup'_eq_sup, hfin, Finset.sup_singleton]

/-! ### Amoeba tentacles and Newton polygon outer normals -/

/-- **Characterization of Amoeba Tentacles via Newton Polygon Outer Normals**: for every nonzero
bivariate complex polynomial `p ∈ ℂ[X_0, X_1]`, the set of tentacle (recession) directions of the
amoeba associated to `p` is precisely the set of outer normals of the edges of the Newton polygon
of `p`. -/
theorem amoeba_tentacleDirections_eq_newtonPolygon_outerNormals
    {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
    Complex.recessionDir p.polyZeroLocus = {w | p.IsEdgeOuterNormal w} :=
  MvPolynomial.recessionDir_polyZeroLocus_eq_edgeOuterNormals hp

/-- Unit-vector formulation of the amoeba tentacle characterization for nonzero
`p ∈ ℂ[X_0, X_1]`. -/
theorem amoeba_unitTentacleDirections_eq_newtonPolygon_unitOuterNormals
    {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
    Complex.unitTentacleDirections p.polyZeroLocus = {w | p.IsUnitEdgeOuterNormal w} :=
  MvPolynomial.unitTentacleDirections_polyZeroLocus_eq_unitEdgeOuterNormals hp

/-- Matrix specialization: for every polynomial matrix `H : Matrix (Fin N) (Fin N) ℂ[X]`, the
tentacle directions of the amoeba of `mvCharpoly H` equal the edge outer normals of its Newton
polygon. -/
theorem amoeba_tentacleDirections_mvCharpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ[X]) :
    Complex.recessionDir (mvCharpoly H).polyZeroLocus =
      {w | (mvCharpoly H).IsEdgeOuterNormal w} :=
  MvPolynomial.recessionDir_polyZeroLocus_eq_edgeOuterNormals (mvCharpoly_ne_zero H)

/-! ### Methods: Newton polygon carrier and non-archimedean amoeba -/

/-- The lattice carrier `Δ(f) = {(η, ζ) ∈ ℕ² | a_{η,ζ} ≠ 0}` of a bivariate polynomial `f`. -/
def newtonCarrierSet (f : MvPolynomial (Fin 2) ℂ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | ∃ u ∈ f.support, u 0 = p.1 ∧ u 1 = p.2}

theorem newtonCarrierSet_def (f : MvPolynomial (Fin 2) ℂ) :
    newtonCarrierSet f = {p : ℕ × ℕ | ∃ u ∈ f.support, u 0 = p.1 ∧ u 1 = p.2} := by rfl

@[simp]
theorem mem_newtonCarrierSet_iff {f : MvPolynomial (Fin 2) ℂ} {η ζ : ℕ} :
    (η, ζ) ∈ newtonCarrierSet f ↔
      f.coeff (Finsupp.single 0 η + Finsupp.single 1 ζ) ≠ 0 := by
  rw [newtonCarrierSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩
    have hu_eq : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single (1 : Fin 2) (u 1) = u := by
      ext i; fin_cases i <;> simp
    rw [hu_eq]
    exact MvPolynomial.mem_support_iff.mp hu
  · intro hc
    refine ⟨Finsupp.single 0 η + Finsupp.single 1 ζ,
      MvPolynomial.mem_support_iff.mpr hc, ?_, ?_⟩ <;> simp

/-- The Newton polygon of `f` is the convex hull in `ℝ²` of the embedded carrier `Δ(f)`. -/
theorem newtonPolytope_eq_convexHull_newtonCarrierSet (f : MvPolynomial (Fin 2) ℂ) :
    f.newtonPolytope =
      convexHull ℝ ((fun p : ℕ × ℕ ↦ ![(p.1 : ℝ), (p.2 : ℝ)]) '' newtonCarrierSet f) := by
  rw [MvPolynomial.newtonPolytope_def]
  congr 1
  ext x
  simp only [MvPolynomial.mem_exponentSupport_iff, Set.mem_image, Prod.exists,
    mem_newtonCarrierSet_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u 0, u 1, ?_, ?_⟩
    · have hu_eq : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single (1 : Fin 2) (u 1) = u := by
        ext i; fin_cases i <;> simp
      rw [hu_eq]
      exact MvPolynomial.mem_support_iff.mp hu
    · ext i; fin_cases i <;> simp [MvPolynomial.exponentCast_apply]
  · rintro ⟨η, ζ, hc, rfl⟩
    refine ⟨Finsupp.single 0 η + Finsupp.single 1 ζ, MvPolynomial.mem_support_iff.mpr hc, ?_⟩
    ext i; fin_cases i <;> simp [MvPolynomial.exponentCast_apply]

/-- Substituting `y = t x^μ` gives exponent `η + μ ζ`, which equals `dotProduct ![1, μ] ![η, ζ]`
corresponding to a line of slope `-1 / μ` (`μ ≠ 0`) meeting the `η`-axis at `η = ξ`. -/
theorem newtonLineConstraint_iff_dotProduct (η ζ : ℕ) (μ ξ : ℝ) :
    (η : ℝ) + μ * (ζ : ℝ) = ξ ↔ dotProduct ![(1 : ℝ), μ] ![(η : ℝ), (ζ : ℝ)] = ξ := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Standard non-archimedean absolute value `|s|_K = e^{-val(s)}` on `ℂ{{ν}}` (`|0|_K = 0`). -/
noncomputable def puiseuxAbsVal (s : TauCeti.puiseuxField ℂ) : ℝ :=
  by classical exact
    if s = 0 then 0 else Real.exp (-(((TauCeti.puiseuxField.addVal ℂ s).untop₀ : ℚ) : ℝ))

theorem puiseuxAbsVal_def (s : TauCeti.puiseuxField ℂ) :
    puiseuxAbsVal s = by classical exact
      if s = 0 then 0 else Real.exp (-(((TauCeti.puiseuxField.addVal ℂ s).untop₀ : ℚ) : ℝ)) := by
  rfl

@[simp]
theorem puiseuxAbsVal_zero : puiseuxAbsVal 0 = 0 := by
  simp [puiseuxAbsVal_def]

theorem puiseuxAbsVal_of_ne_zero {s : TauCeti.puiseuxField ℂ} (hs : s ≠ 0) :
    puiseuxAbsVal s = Real.exp (-(((TauCeti.puiseuxField.addVal ℂ s).untop₀ : ℚ) : ℝ)) := by
  classical
  rw [puiseuxAbsVal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]

theorem puiseuxAbsVal_pos_of_ne_zero {s : TauCeti.puiseuxField ℂ} (hs : s ≠ 0) :
    0 < puiseuxAbsVal s := by
  rw [puiseuxAbsVal_of_ne_zero hs]
  exact Real.exp_pos _

theorem puiseuxAbsVal_nonneg (s : TauCeti.puiseuxField ℂ) : 0 ≤ puiseuxAbsVal s := by
  by_cases hs : s = 0
  · simp [hs]
  · exact (puiseuxAbsVal_pos_of_ne_zero hs).le

/-- Multiplicativity and ultrametric inequality for `puiseuxAbsVal` on `ℂ{{ν}}`. -/
theorem puiseuxAbsVal_mul_and_ultrametric (a b : TauCeti.puiseuxField ℂ) :
    puiseuxAbsVal (a * b) = puiseuxAbsVal a * puiseuxAbsVal b ∧
      puiseuxAbsVal (a + b) ≤ max (puiseuxAbsVal a) (puiseuxAbsVal b) := by
  constructor
  · by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        have hva : TauCeti.puiseuxField.addVal ℂ a ≠ ⊤ :=
          (AddValuation.ne_top_iff _).mpr ha
        have hvb : TauCeti.puiseuxField.addVal ℂ b ≠ ⊤ :=
          (AddValuation.ne_top_iff _).mpr hb
        lift TauCeti.puiseuxField.addVal ℂ a to ℚ using hva with qa hqa
        lift TauCeti.puiseuxField.addVal ℂ b to ℚ using hvb with qb hqb
        have hvab : TauCeti.puiseuxField.addVal ℂ (a * b) = ((qa + qb : ℚ) : WithTop ℚ) := by
          rw [(TauCeti.puiseuxField.addVal ℂ).map_mul, ← hqa, ← hqb, WithTop.coe_add]
        rw [puiseuxAbsVal_of_ne_zero hab, puiseuxAbsVal_of_ne_zero ha,
          puiseuxAbsVal_of_ne_zero hb, hvab, ← hqa, ← hqb]
        simp only [WithTop.untop₀_coe, Rat.cast_add, neg_add, Real.exp_add]
  · by_cases hab : a + b = 0
    · simp [hab, puiseuxAbsVal_nonneg]
    · have hmin := (TauCeti.puiseuxField.addVal ℂ).map_add a b
      rw [min_le_iff] at hmin
      rcases hmin with hle | hle
      · refine le_trans ?_ (le_max_left _ _)
        have ha : a ≠ 0 := by
          rintro rfl
          rw [AddValuation.map_zero, top_le_iff] at hle
          exact hab ((AddValuation.top_iff (TauCeti.puiseuxField.addVal ℂ)).mp hle)
        have hva : TauCeti.puiseuxField.addVal ℂ a ≠ ⊤ := (AddValuation.ne_top_iff _).mpr ha
        have hvab : TauCeti.puiseuxField.addVal ℂ (a + b) ≠ ⊤ :=
          (AddValuation.ne_top_iff _).mpr hab
        lift TauCeti.puiseuxField.addVal ℂ a to ℚ using hva with qa hqa
        lift TauCeti.puiseuxField.addVal ℂ (a + b) to ℚ using hvab with qab hqab
        rw [WithTop.coe_le_coe] at hle
        rw [puiseuxAbsVal_of_ne_zero hab, puiseuxAbsVal_of_ne_zero ha, ← hqab, ← hqa]
        simp only [WithTop.untop₀_coe]
        exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hle))
      · refine le_trans ?_ (le_max_right _ _)
        have hb : b ≠ 0 := by
          rintro rfl
          rw [AddValuation.map_zero, top_le_iff] at hle
          exact hab ((AddValuation.top_iff (TauCeti.puiseuxField.addVal ℂ)).mp hle)
        have hvb : TauCeti.puiseuxField.addVal ℂ b ≠ ⊤ := (AddValuation.ne_top_iff _).mpr hb
        have hvab : TauCeti.puiseuxField.addVal ℂ (a + b) ≠ ⊤ :=
          (AddValuation.ne_top_iff _).mpr hab
        lift TauCeti.puiseuxField.addVal ℂ b to ℚ using hvb with qb hqb
        lift TauCeti.puiseuxField.addVal ℂ (a + b) to ℚ using hvab with qab hqab
        rw [WithTop.coe_le_coe] at hle
        rw [puiseuxAbsVal_of_ne_zero hab, puiseuxAbsVal_of_ne_zero hb, ← hqab, ← hqb]
        simp only [WithTop.untop₀_coe]
        exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hle))

/-- Non-archimedean logarithmic map `Log_K : (K^*)^n → ℝ^n` sending `s` to `i ↦ -log |s_i|_K`. -/
noncomputable def puiseuxTorusLog {n : ℕ} (s : Fin n → TauCeti.puiseuxField ℂ) : Fin n → ℝ :=
  fun i ↦ -Real.log (puiseuxAbsVal (s i))

theorem puiseuxTorusLog_def {n : ℕ} (s : Fin n → TauCeti.puiseuxField ℂ) :
    puiseuxTorusLog s = fun i ↦ -Real.log (puiseuxAbsVal (s i)) := by rfl

@[simp]
theorem puiseuxTorusLog_apply {n : ℕ} (s : Fin n → TauCeti.puiseuxField ℂ) (i : Fin n) :
    puiseuxTorusLog s i = -Real.log (puiseuxAbsVal (s i)) := by rfl

/-- On any nonzero coordinate `s_i ≠ 0`, `Log_K(s)_i = -log |s_i|_K` recovers the standard Puiseux
valuation `val(s_i)`. -/
theorem puiseuxTorusLog_eq_addVal {n : ℕ} {s : Fin n → TauCeti.puiseuxField ℂ} {i : Fin n}
    (hs : s i ≠ 0) :
    puiseuxTorusLog s i = (((TauCeti.puiseuxField.addVal ℂ (s i)).untop₀ : ℚ) : ℝ) := by
  rw [puiseuxTorusLog_apply, puiseuxAbsVal_of_ne_zero hs, Real.log_exp, neg_neg]

/-- Non-archimedean amoeba identity in one variable: for any nonzero `p ∈ ℂ{{ν}}[λ]`, the image of
the nonzero zero locus `{s ∈ ℂ{{ν}}^\times | p(s) = 0}` under `Log_K` equals the tropical root set
of `trop(p)`. -/
theorem nonArchimedeanAmoeba_univariate_eq_tropicalRoots
    {p : (TauCeti.puiseuxField ℂ)[X]} (hp : p ≠ 0) :
    {ω₀ : ℝ | ∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ p.IsRoot s ∧
      puiseuxTorusLog ![s] 0 = ω₀} =
      {ω₀ : ℝ | IsPuiseuxTropicalRoot p ω₀} := by
  ext ω₀
  simp only [Set.mem_ofPred_eq, isPuiseuxTropicalRoot_iff,
    Polynomial.isTropicalRoot_puiseux_real_iff_exists_isRoot hp]
  constructor
  · rintro ⟨s, hs0, hroot, hlog⟩
    refine ⟨s, hroot, ?_⟩
    have hlog' : puiseuxTorusLog ![s] 0 =
        (((TauCeti.puiseuxField.addVal ℂ s).untop₀ : ℚ) : ℝ) := by
      simpa using puiseuxTorusLog_eq_addVal (s := ![s]) (i := 0) (by simpa using hs0)
    rw [hlog'] at hlog
    have htop : TauCeti.puiseuxField.addVal ℂ s ≠ ⊤ := (AddValuation.ne_top_iff _).mpr hs0
    lift TauCeti.puiseuxField.addVal ℂ s to ℚ using htop with q hq
    rw [AddValuation.castReal_apply, ← hq, WithTop.map_coe, ← hlog]
    simp
  · rintro ⟨s, hroot, hval⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hval
    refine ⟨s, hs0, hroot, ?_⟩
    have hlog' : puiseuxTorusLog ![s] 0 =
        (((TauCeti.puiseuxField.addVal ℂ s).untop₀ : ℚ) : ℝ) := by
      simpa using puiseuxTorusLog_eq_addVal (s := ![s]) (i := 0) (by simpa using hs0)
    rw [hlog']
    have htop : TauCeti.puiseuxField.addVal ℂ s ≠ ⊤ := (AddValuation.ne_top_iff _).mpr hs0
    lift TauCeti.puiseuxField.addVal ℂ s to ℚ using htop with q hq
    rw [AddValuation.castReal_apply, ← hq, WithTop.map_coe, WithTop.coe_inj] at hval
    simpa using hval

end Papers.arxiv_2301_13485
