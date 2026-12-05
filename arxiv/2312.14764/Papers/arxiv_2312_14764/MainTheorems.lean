module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Scantamburlo, Giovanni F. Gronchi,
   Giulio Baù, "Orbit determination from one position vector and a very short arc of optical
   observations", arXiv:2312.14764 (v1), https://arxiv.org/abs/2312.14764. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2312_14764.Defs
public import Papers.arxiv_2312_14764.Elimination
public import Papers.arxiv_2312_14764.GroebnerAlgebra

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected

/-!
# Main Theorems: Consistency, Gröbner Basis, Minimal Degree, and Generic Locus

Theorems 1 and 2 and Corollary 1 of Erica Scantamburlo, Giovanni F. Gronchi, and Giulio Baù,
*Orbit determination from one position vector and a very short arc of optical observations*
(`arXiv:2312.14764v1`), together with an explicit physical witness valid for every `\mu > 0`
and a proof that the generic non-vanishing locus is open and dense in the physical observation
domain.

## Main declarations

- `IsGenericObservation`, `isGenericObservation_iff`: explicit algebraic non-degeneracy predicate.
- `odIdeal_eq_triangular_linQuad`, `exists_groebnerBasis_of_isGeneric`,
  `exists_isMinimalGroebnerBasis_of_isGeneric`, `odIdeal_comap_rho2_eq_span_univariatePoly`,
  `mem_isReducedGroebnerBasis_of_isGeneric`, `existsUnique_isReducedGroebnerBasis_of_isGeneric`,
  `univariatePoly_min_degree_of_isGeneric`: triangular decomposition, finite
  leading-monomial-minimal and monic minimal/reduced lex Gröbner bases containing
  `\mathfrak{v}(\rho_2)` (resp. its monic normalization), and minimal degree `8`.
- `complex_solution_iff_root_univariatePoly`, `existsUnique_complex_solution_of_root`,
  `exists_complex_solution_of_isGeneric`: complex solution lifting and consistency.
- `canonicalGenericObs`, `canonicalGenericObs_isPhysical`, `canonicalGenericObs_isGeneric`:
  explicit non-degenerate physical witness valid for every `\mu > 0`.
- `ofObsVec`, `physicalObsDomain`, `openPhysicalObsDomain`, `nonCollisionSet`,
  `genericDiscriminant`, `genericParamSet`, `isOpen_genericLocus`,
  `dense_genericLocus_in_physical`: real-analytic discriminant and open-dense generic locus.
- `theorem_1_generic_consistency`, `theorem_2_generic_groebnerBasis`,
  `corollary_1_minimal_degree`: open-dense paper-level statements of Theorems 1–2 and Corollary 1.

## Source correspondence

- `OD_mixed.tex:232, 237` (Sec. 3): 19-parameter physical observation domain (`physicalObsDomain`).
- `OD_mixed.tex:337-343, 687-694` (Sec. 4, Theorem 1, `teo:consist`): complex consistency and
  root lifting (`complex_solution_iff_root_univariatePoly`, `existsUnique_complex_solution_of_root`,
  `exists_complex_solution_of_isGeneric`, `theorem_1_generic_consistency`).
- `OD_mixed.tex:721-781` (Sec. 5, Theorem 2, `s:groebner`): finite minimal and reduced lex Gröbner
  bases containing `\mathfrak{v}(\rho_2)` (`exists_groebnerBasis_of_isGeneric`,
  `exists_isMinimalGroebnerBasis_of_isGeneric`, `mem_isReducedGroebnerBasis_of_isGeneric`,
  `existsUnique_isReducedGroebnerBasis_of_isGeneric`, `theorem_2_generic_groebnerBasis`).
- `OD_mixed.tex:785-788` (Sec. 5, Corollary 1): univariate elimination ideal and minimal degree `8`
  (`odIdeal_comap_rho2_eq_span_univariatePoly`, `univariatePoly_min_degree_of_isGeneric`,
  `corollary_1_minimal_degree`).

-/

namespace Papers.arxiv_2312_14764
open scoped Matrix MonomialOrder Topology
public section

/-! ### 1. Explicit Genericity Predicate -/
/-- Explicit algebraic non-degeneracy conditions for a mixed observation. -/
def IsGenericObservation (obs : MixedObservation) : Prop :=
  obs.r₁ ≠ 0 ∧ obs.r₁ ⬝ᵥ obs.D₂ ≠ 0 ∧ obs.D₁ ⬝ᵥ obs.erho₂ ≠ 0 ∧ obs.r₁ ⬝ᵥ obs.edelta₁ ≠ 0 ∧
  P6_20 obs ≠ 0 ∧ IsCoprime (a1Poly obs) (a0Poly obs) ∧ (univariatePoly obs).coeff 8 ≠ 0
lemma isGenericObservation_iff (obs : MixedObservation) : IsGenericObservation obs ↔
    obs.r₁ ≠ 0 ∧ obs.r₁ ⬝ᵥ obs.D₂ ≠ 0 ∧ obs.D₁ ⬝ᵥ obs.erho₂ ≠ 0 ∧ obs.r₁ ⬝ᵥ obs.edelta₁ ≠ 0 ∧
    P6_20 obs ≠ 0 ∧ IsCoprime (a1Poly obs) (a0Poly obs) ∧ (univariatePoly obs).coeff 8 ≠ 0 := by rfl
namespace IsGenericObservation
variable {obs : MixedObservation} (h : IsGenericObservation obs)
include h
lemma r₁_ne_zero : obs.r₁ ≠ 0 := h.1
lemma r₁_dot_D₂_ne_zero : obs.r₁ ⬝ᵥ obs.D₂ ≠ 0 := h.2.1
lemma D₁_dot_erho₂_ne_zero : obs.D₁ ⬝ᵥ obs.erho₂ ≠ 0 := h.2.2.1
lemma r₁_dot_edelta₁_ne_zero : obs.r₁ ⬝ᵥ obs.edelta₁ ≠ 0 := h.2.2.2.1
lemma P6_20_ne_zero : P6_20 obs ≠ 0 := h.2.2.2.2.1
lemma isCoprime_a1_a0 : IsCoprime (a1Poly obs) (a0Poly obs) := h.2.2.2.2.2.1
lemma univariatePoly_coeff_eight_ne_zero : (univariatePoly obs).coeff 8 ≠ 0 := h.2.2.2.2.2.2
lemma Q1_100_ne_zero : obs.Q1_100 ≠ 0 := by
  rw [obs.Q1_100_eq]; exact mul_ne_zero (neg_ne_zero.mpr h.2.2.2.1) h.2.1
lemma W₁₂_ne_zero : obs.W₁₂ ≠ 0 := W₁₂_ne_zero_of_proj_ne_zero obs h.2.1 h.2.2.1
lemma natDegree_univariatePoly : (univariatePoly obs).natDegree = 8 :=
  natDegree_univariatePoly_eq_eight obs h.2.2.2.2.2.2
end IsGenericObservation

/-! ### 2. Algebraic Main Theorems -/
section AlgebraicMain
open MvPolynomial
/-- Bivariate elimination polynomials `(h_3, h_2, h_1, h_7)`. -/
noncomputable def elimVec (obs : MixedObservation) : Fin 4 → MvPolynomial (Fin 2) ℝ :=
  ![h3Poly obs, h2Poly obs, h1Poly obs, h7Poly obs]
lemma elimVec_def (obs : MixedObservation) :
    elimVec obs = ![h3Poly obs, h2Poly obs, h1Poly obs, h7Poly obs] := by rfl
private lemma q5Tilde_eq_lq (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) :
    q5Tilde obs = embedPolyFin2 (a1Poly obs) * X 0 + embedPolyFin2 (a0Poly obs) := by
  rw [q5Tilde_eq obs hQ, embedPolyFin2_def]
private lemma p6Poly_eq_lq (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) : p6Poly obs =
    C (P6_20 obs) * X 0 ^ 2 + embedPolyFin2 (b1Poly obs) * X 0 + embedPolyFin2 (b0Poly obs) := by
  rw [p6Poly_eq obs hQ, embedPolyFin2_def]
private lemma linQuad_span_ne_top (obs : MixedObservation) (hgen : IsGenericObservation obs) :
    Ideal.span ({q5Tilde obs, p6Poly obs} : Set (MvPolynomial (Fin 2) ℝ)) ≠ ⊤ := by
  intro htop
  have hcomap : (Ideal.span ({q5Tilde obs, p6Poly obs} :
      Set (MvPolynomial (Fin 2) ℝ))).comap embedPolyFin2.toRingHom =
      Ideal.span {univariatePoly obs} := by
    rw [q5Tilde_eq_lq obs hgen.Q1_100_ne_zero, p6Poly_eq_lq obs hgen.Q1_100_ne_zero,
      univariatePoly_def]
    exact linQuad_comap_eq_span_v (b1Poly obs) (b0Poly obs) hgen.P6_20_ne_zero hgen.isCoprime_a1_a0
  have h1 : (1 : Polynomial ℝ) ∈ Ideal.span {univariatePoly obs} := by
    rw [← hcomap, Ideal.mem_comap, htop]; trivial
  have h0 : (univariatePoly obs).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.1 h1))
  rw [hgen.natDegree_univariatePoly] at h0
  exact absurd h0 (by decide)
/-- Triangular linear-quadratic decomposition of `odIdeal obs`. -/
theorem odIdeal_eq_triangular_linQuad (obs : MixedObservation) (hgen : IsGenericObservation obs) :
    odIdeal obs = Ideal.span (Set.range fun i : Fin 4 ↦
        (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) ℝ) + rename embed26 (elimVec obs i)) ⊔
      (Ideal.span ({q5Tilde obs, p6Poly obs} : Set (MvPolynomial (Fin 2) ℝ))).map
        (rename embed26) := by
  rw [odIdeal_eq_span_elim obs hgen.r₁_dot_D₂_ne_zero hgen.D₁_dot_erho₂_ne_zero hgen.Q1_100_ne_zero]
  refine congrArg₂ (· ⊔ ·) (congrArg Ideal.span <| Set.ext fun p ↦ ?_) (by rw [embed26_def]; rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, elimVec_def, embed26_def,
    q1Tilde_def, q2Tilde_def, q3Tilde_def, q7Tilde_def]
  exact ⟨by rintro (rfl | rfl | rfl | rfl); exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩],
    by rintro ⟨i, rfl⟩; fin_cases i
       exacts [Or.inr <| Or.inr <| Or.inl rfl, Or.inr <| Or.inl rfl, Or.inl rfl,
         Or.inr <| Or.inr <| Or.inr rfl]⟩
/-- Existence of a finite, nonzero, leading-monomial-minimal lexicographic Gröbner basis of
`odIdeal obs` containing `embedPolyFin6 (univariatePoly obs)` for any generic observation. -/
theorem exists_groebnerBasis_of_isGeneric (obs : MixedObservation)
    (hgen : IsGenericObservation obs) : ∃ G : Set (MvPolynomial (Fin 6) ℝ),
      MonomialOrder.lex.IsGroebnerBasis G (odIdeal obs) ∧
      G.Finite ∧
      (∀ g ∈ G, g ≠ 0) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ →
        ¬ MonomialOrder.lex.degree g₁ ≤ MonomialOrder.lex.degree g₂) ∧
      embedPolyFin6 (univariatePoly obs) ∈ G := by
  have hv_pos : 0 < (a1Poly obs * a0Poly obs * b1Poly obs -
      Polynomial.C (P6_20 obs) * a0Poly obs ^ 2 - b0Poly obs * a1Poly obs ^ 2).natDegree := by
    rw [← univariatePoly_def, hgen.natDegree_univariatePoly]; decide
  obtain ⟨G', hG', hG'fin, hG'ne, hG'min, hvG'⟩ := linQuad_exists_groebnerBasis (b1Poly obs)
    (b0Poly obs) hgen.P6_20_ne_zero hgen.isCoprime_a1_a0 hv_pos
  have hI'_ne : Ideal.span ({embedPolyFin2 (a1Poly obs) * X 0 + embedPolyFin2 (a0Poly obs),
      C (P6_20 obs) * X 0 ^ 2 + embedPolyFin2 (b1Poly obs) * X 0 +
        embedPolyFin2 (b0Poly obs)} : Set (MvPolynomial (Fin 2) ℝ)) ≠ ⊤ := by
    rw [← q5Tilde_eq_lq obs hgen.Q1_100_ne_zero, ← p6Poly_eq_lq obs hgen.Q1_100_ne_zero]
    exact linQuad_span_ne_top obs hgen
  obtain ⟨hgb, hfin, hne, hmin⟩ := triangular_isGroebnerBasis_minimal (elimVec obs) hI'_ne hG'
    hG'fin hG'ne hG'min
  refine ⟨Set.range (fun i : Fin 4 ↦ (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) ℝ) +
      rename embed26 (elimVec obs i)) ∪ rename embed26 '' G', ?_, hfin, hne, hmin,
    Or.inr ⟨embedPolyFin2 (univariatePoly obs), by rwa [univariatePoly_def],
      rename_embed26_embedPolyFin2 _⟩⟩
  rw [odIdeal_eq_triangular_linQuad obs hgen, q5Tilde_eq_lq obs hgen.Q1_100_ne_zero,
    p6Poly_eq_lq obs hgen.Q1_100_ne_zero]
  exact hgb
/-- Existence of a monic minimal lexicographic Gröbner basis
(`MonomialOrder.IsMinimalGroebnerBasis`) of `odIdeal obs` containing the monic normalization of
`embedPolyFin6 (univariatePoly obs)` for any generic observation. -/
theorem exists_isMinimalGroebnerBasis_of_isGeneric (obs : MixedObservation)
    (hgen : IsGenericObservation obs) : ∃ G : Set (MvPolynomial (Fin 6) ℝ),
      MonomialOrder.lex.IsMinimalGroebnerBasis G (odIdeal obs) ∧
      embedPolyFin6 (Polynomial.C (univariatePoly obs).leadingCoeff⁻¹ *
        univariatePoly obs) ∈ G := by
  have hv_pos : 0 < (a1Poly obs * a0Poly obs * b1Poly obs -
      Polynomial.C (P6_20 obs) * a0Poly obs ^ 2 - b0Poly obs * a1Poly obs ^ 2).natDegree := by
    rw [← univariatePoly_def, hgen.natDegree_univariatePoly]; decide
  obtain ⟨G', hG', hvG'⟩ := linQuad_exists_isMinimalGroebnerBasis (b1Poly obs)
    (b0Poly obs) hgen.P6_20_ne_zero hgen.isCoprime_a1_a0 hv_pos
  have hI'_ne : Ideal.span ({embedPolyFin2 (a1Poly obs) * X 0 + embedPolyFin2 (a0Poly obs),
      C (P6_20 obs) * X 0 ^ 2 + embedPolyFin2 (b1Poly obs) * X 0 +
        embedPolyFin2 (b0Poly obs)} : Set (MvPolynomial (Fin 2) ℝ)) ≠ ⊤ := by
    rw [← q5Tilde_eq_lq obs hgen.Q1_100_ne_zero, ← p6Poly_eq_lq obs hgen.Q1_100_ne_zero]
    exact linQuad_span_ne_top obs hgen
  refine ⟨Set.range (fun i : Fin 4 ↦ (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) ℝ) +
      rename embed26 (elimVec obs i)) ∪ rename embed26 '' G', ?_,
    Or.inr ⟨embedPolyFin2 (Polynomial.C (univariatePoly obs).leadingCoeff⁻¹ *
      univariatePoly obs), by simpa only [univariatePoly_def] using hvG',
      rename_embed26_embedPolyFin2 _⟩⟩
  rw [odIdeal_eq_triangular_linQuad obs hgen, q5Tilde_eq_lq obs hgen.Q1_100_ne_zero,
    p6Poly_eq_lq obs hgen.Q1_100_ne_zero]
  exact triangular_isMinimalGroebnerBasis (elimVec obs) hI'_ne hG'
/-- Univariate elimination ideal `I \cap \mathbb{R}[\rho_2] = \langle \mathfrak{v}(\rho_2) \rangle`
for any generic observation. -/
theorem odIdeal_comap_rho2_eq_span_univariatePoly (obs : MixedObservation)
    (hgen : IsGenericObservation obs) :
    (odIdeal obs).comap (embedPolyFin6 (K := ℝ)).toRingHom = Ideal.span {univariatePoly obs} := by
  rw [odIdeal_eq_triangular_linQuad obs hgen, triangular_comap_rho2_eq,
    q5Tilde_eq_lq obs hgen.Q1_100_ne_zero, p6Poly_eq_lq obs hgen.Q1_100_ne_zero, univariatePoly_def]
  exact linQuad_comap_eq_span_v (b1Poly obs) (b0Poly obs) hgen.P6_20_ne_zero hgen.isCoprime_a1_a0
/-- For any generic observation, the monic normalization of `embedPolyFin6 (univariatePoly obs)`
belongs to any reduced monic lexicographic Gröbner basis of `odIdeal obs`. -/
theorem mem_isReducedGroebnerBasis_of_isGeneric (obs : MixedObservation)
    (hgen : IsGenericObservation obs) {G : Set (MvPolynomial (Fin 6) ℝ)}
    (hG : MonomialOrder.lex.IsReducedGroebnerBasis G (odIdeal obs)) :
    embedPolyFin6 (Polynomial.C (univariatePoly obs).leadingCoeff⁻¹ *
      univariatePoly obs) ∈ G :=
  mem_isReducedGroebnerBasis_univariate_of_comap_eq hG
    (by rw [hgen.natDegree_univariatePoly]; decide)
    (odIdeal_comap_rho2_eq_span_univariatePoly obs hgen)
/-- For any generic observation, `odIdeal obs` admits a unique reduced monic lexicographic Gröbner
basis, and it contains the monic normalization of `embedPolyFin6 (univariatePoly obs)`. -/
theorem existsUnique_isReducedGroebnerBasis_of_isGeneric (obs : MixedObservation)
    (hgen : IsGenericObservation obs) :
    ∃! G : Set (MvPolynomial (Fin 6) ℝ),
      MonomialOrder.lex.IsReducedGroebnerBasis G (odIdeal obs) ∧
      embedPolyFin6 (Polynomial.C (univariatePoly obs).leadingCoeff⁻¹ *
        univariatePoly obs) ∈ G := by
  obtain ⟨G, hG, huniq⟩ := MonomialOrder.existsUnique_isReducedGroebnerBasis
    (MonomialOrder.lex (σ := Fin 6)) (odIdeal obs)
  exact ⟨G, ⟨hG, mem_isReducedGroebnerBasis_of_isGeneric obs hgen hG⟩,
    fun H ⟨hH, _⟩ ↦ huniq H hH⟩
/-- Minimal degree `8` and divisibility property of `univariatePoly obs` among nonzero univariate
polynomials in `\rho_2` belonging to `odIdeal obs`. -/
theorem univariatePoly_min_degree_of_isGeneric (obs : MixedObservation)
    (hgen : IsGenericObservation obs) :
    embedPolyFin6 (univariatePoly obs) ∈ odIdeal obs ∧ (univariatePoly obs).natDegree = 8 ∧
      ∀ u : Polynomial ℝ, u ≠ 0 → embedPolyFin6 u ∈ odIdeal obs →
        univariatePoly obs ∣ u ∧ (univariatePoly obs).natDegree ≤ u.natDegree := by
  have hcomap := odIdeal_comap_rho2_eq_span_univariatePoly obs hgen
  refine ⟨by change univariatePoly obs ∈ (odIdeal obs).comap (embedPolyFin6 (K := ℝ)).toRingHom
             rw [hcomap]; exact Ideal.subset_span rfl,
    hgen.natDegree_univariatePoly, fun u hu0 hu ↦ ?_⟩
  have hdvd : univariatePoly obs ∣ u := by
    change u ∈ (odIdeal obs).comap (embedPolyFin6 (K := ℝ)).toRingHom at hu
    rwa [hcomap, Ideal.mem_span_singleton] at hu
  exact ⟨hdvd, Polynomial.natDegree_le_of_dvd hdvd hu0⟩
/-- Characterization of complex solutions of the full 8-equation system via roots of
`\mathfrak{v}(\rho_2)`. -/
theorem complex_solution_iff_root_univariatePoly (obs : MixedObservation)
    (hgen : IsGenericObservation obs) (x : Fin 6 → ℂ) :
    SatisfiesFullSystem obs x ↔ Polynomial.aeval (x varRho2) (univariatePoly obs) = 0 ∧
      x varZeta1 = -(Polynomial.aeval (x varRho2) (a0Poly obs)) /
        (Polynomial.aeval (x varRho2) (a1Poly obs)) ∧
      x varZ2 = -aeval ![x varZeta1, x varRho2] (h7Poly obs) ∧
      x varXi1 = -aeval ![x varZeta1, x varRho2] (h1Poly obs) ∧
      x varRhoDot2 = -aeval ![x varZeta1, x varRho2] (h2Poly obs) ∧
      x varRhoDot1 = -aeval ![x varZeta1, x varRho2] (h3Poly obs) := by
  have hcomp : x ∘ embed26 = ![x varZeta1, x varRho2] := by
    ext i; fin_cases i <;> simp [embed26_zero, embed26_one]
  rw [satisfiesFullSystem_iff_satisfiesReducedSystem obs hgen.r₁_ne_zero x,
    satisfiesReducedSystem_iff_forall_aeval_odIdeal, odIdeal_eq_triangular_linQuad obs hgen]
  change (_ ≤ RingHom.ker (aeval x).toRingHom) ↔ _
  rw [sup_le_iff, Ideal.span_le, Ideal.map_le_iff_le_comap, Ideal.span_le]
  simp only [Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_add, aeval_X, aeval_rename, hcomp, Set.insert_subset_iff,
    Set.singleton_subset_iff, Ideal.mem_comap, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    elimVec_def, add_eq_zero_iff_eq_neg, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [q5Tilde_eq_lq obs hgen.Q1_100_ne_zero, p6Poly_eq_lq obs hgen.Q1_100_ne_zero,
    linQuad_complex_solution_iff (b1Poly obs) (b0Poly obs) hgen.P6_20_ne_zero hgen.isCoprime_a1_a0,
    ← univariatePoly_def]
  change ((x varRhoDot1 = _ ∧ x varRhoDot2 = _ ∧ x varXi1 = _ ∧ x varZ2 = _) ∧
    Polynomial.aeval (x varRho2) (univariatePoly obs) = 0 ∧ _) ↔ _; tauto
/-- Unique lift of each complex root `\rho_2` of `\mathfrak{v}` to a complex solution of the full
8-equation system. -/
theorem existsUnique_complex_solution_of_root (obs : MixedObservation)
    (hgen : IsGenericObservation obs) {ρ₂ : ℂ} (hρ : Polynomial.aeval ρ₂ (univariatePoly obs) = 0) :
    ∃! x : Fin 6 → ℂ, SatisfiesFullSystem obs x ∧ x varRho2 = ρ₂ := by
  let ζ₁ : ℂ := -(Polynomial.aeval ρ₂ (a0Poly obs)) / Polynomial.aeval ρ₂ (a1Poly obs)
  let x₀ : Fin 6 → ℂ := ![-aeval ![ζ₁, ρ₂] (h3Poly obs), -aeval ![ζ₁, ρ₂] (h2Poly obs),
    -aeval ![ζ₁, ρ₂] (h1Poly obs), -aeval ![ζ₁, ρ₂] (h7Poly obs), ζ₁, ρ₂]
  refine ⟨x₀, ⟨(complex_solution_iff_root_univariatePoly obs hgen x₀).mpr
    ⟨hρ, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, fun y ⟨hy, hyρ⟩ ↦ ?_⟩
  rcases (complex_solution_iff_root_univariatePoly obs hgen y).mp hy with ⟨_, hyζ, h1, h2, h3, h4⟩
  have hζ : y varZeta1 = ζ₁ := by rw [hyζ, hyρ]
  ext i; fin_cases i <;> simp [x₀, hζ, hyρ, h1, h2, h3, h4]
/-- Algebraic consistency of the full 8-equation system over `\mathbb{C}` for any generic
observation. -/
theorem exists_complex_solution_of_isGeneric (obs : MixedObservation)
    (hgen : IsGenericObservation obs) : ∃ x : Fin 6 → ℂ, SatisfiesFullSystem obs x := by
  have hd : 0 < (a1Poly obs * a0Poly obs * b1Poly obs -
      Polynomial.C (P6_20 obs) * a0Poly obs ^ 2 - b0Poly obs * a1Poly obs ^ 2).natDegree := by
    rw [← univariatePoly_def, hgen.natDegree_univariatePoly]; decide
  obtain ⟨ρ₂, hρ, _⟩ := linQuad_exists_complex_solution hgen.P6_20_ne_zero hgen.isCoprime_a1_a0 hd
  rw [← univariatePoly_def] at hρ
  exact let ⟨x, ⟨hx, _⟩, _⟩ := existsUnique_complex_solution_of_root obs hgen hρ; ⟨x, hx⟩
end AlgebraicMain

/-! ### 3. Concrete Physical Non-Degenerate Witness (Valid for All `\mu > 0`) -/
section WitnessAndGenericLocus
open Polynomial
private noncomputable def quadPoly (a b c : ℝ) : Polynomial ℝ := C a * X ^ 2 + C b * X + C c
/-- Explicit physical mixed observation valid for every `\mu > 0`. -/
noncomputable def canonicalGenericObs (μ : ℝ) : MixedObservation :=
  ⟨μ, ⟨0, 0, 1⟩, ⟨Real.pi / 2, 0, 1, 1⟩, ![1, 1, 2], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0]⟩
lemma canonicalGenericObs_def (μ : ℝ) : canonicalGenericObs μ =
    ⟨μ, ⟨0, 0, 1⟩, ⟨Real.pi / 2, 0, 1, 1⟩, ![1, 1, 2], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0]⟩ := by rfl
private lemma cg_triad (μ : ℝ) :
    (canonicalGenericObs μ).erho₁ = ![1, 0, 0] ∧ (canonicalGenericObs μ).ealpha₁ = ![0, 1, 0] ∧
    (canonicalGenericObs μ).edelta₁ = ![0, 0, 1] ∧ (canonicalGenericObs μ).erho₂ = ![0, 1, 0] ∧
    (canonicalGenericObs μ).ealpha₂ = ![-1, 0, 0] ∧ (canonicalGenericObs μ).edelta₂ = ![0, 0, 1] ∧
    (canonicalGenericObs μ).eperp₂ = ![-1, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [MixedObservation.erho₁_def,
    MixedObservation.ealpha₁_def, MixedObservation.edelta₁_def, MixedObservation.erho₂_def,
    MixedObservation.ealpha₂_def, MixedObservation.edelta₂_def, MixedObservation.eperp₂_def,
    perpRate_def, canonicalGenericObs_def]; ext i; fin_cases i <;> simp)
lemma canonicalGenericObs_r₁ (μ : ℝ) : (canonicalGenericObs μ).r₁ = ![2, 1, 2] := by
  rw [MixedObservation.r₁_def, (cg_triad μ).1, canonicalGenericObs_def]
  ext i; fin_cases i <;> simp; norm_num
lemma canonicalGenericObs_euclidNorm_r₁ (μ : ℝ) : euclidNorm (canonicalGenericObs μ).r₁ = 3 := by
  rw [euclidNorm_eq_sqrt, canonicalGenericObs_r₁, show (![(2 : ℝ), 1, 2] ⬝ᵥ ![2, 1, 2]) = 3 ^ 2 by
    simp [dotProduct, Fin.sum_univ_three]; norm_num, Real.sqrt_sq (by norm_num)]
lemma canonicalGenericObs_D₁ (μ : ℝ) : (canonicalGenericObs μ).D₁ = ![0, 2, -1] := by
  rw [MixedObservation.D₁_def, (cg_triad μ).1, canonicalGenericObs_def]
  ext i; fin_cases i <;> simp [cross_apply]
lemma canonicalGenericObs_D₂ (μ : ℝ) : (canonicalGenericObs μ).D₂ = ![-1, 0, 0] := by
  rw [MixedObservation.D₂_def, (cg_triad μ).2.2.2.1, canonicalGenericObs_def]
  ext i; fin_cases i <;> simp [cross_apply]
lemma canonicalGenericObs_W₁₂ (μ : ℝ) : (canonicalGenericObs μ).W₁₂ = ![0, 1, 2] := by
  rw [MixedObservation.W₁₂_def, canonicalGenericObs_D₁, canonicalGenericObs_D₂]
  ext i; fin_cases i <;> simp [cross_apply]
lemma canonicalGenericObs_isPhysical {μ : ℝ} (hμ : 0 < μ) : (canonicalGenericObs μ).IsPhysical := by
  rw [MixedObservation.isPhysical_iff, TopocentricPosition.isPhysical_iff,
    OpticalAttributable.isPhysical_iff, canonicalGenericObs_r₁, canonicalGenericObs_def]
  have hpi := Real.pi_pos
  exact ⟨hμ, ⟨by linarith, hpi, by linarith, by linarith, by norm_num⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun h ↦ by have h0 := congr_fun h 0; norm_num at h0⟩
lemma canonicalGenericObs_r₁_dot_D₂ (μ : ℝ) :
    (canonicalGenericObs μ).r₁ ⬝ᵥ (canonicalGenericObs μ).D₂ = -2 := by
  rw [canonicalGenericObs_r₁, canonicalGenericObs_D₂]; simp [dotProduct, Fin.sum_univ_three]
lemma canonicalGenericObs_D₁_dot_erho₂ (μ : ℝ) :
    (canonicalGenericObs μ).D₁ ⬝ᵥ (canonicalGenericObs μ).erho₂ = 2 := by
  rw [canonicalGenericObs_D₁, (cg_triad μ).2.2.2.1]; simp [dotProduct, Fin.sum_univ_three]
lemma canonicalGenericObs_r₁_dot_edelta₁ (μ : ℝ) :
    (canonicalGenericObs μ).r₁ ⬝ᵥ (canonicalGenericObs μ).edelta₁ = 2 := by
  rw [canonicalGenericObs_r₁, (cg_triad μ).2.2.1]; simp [dotProduct, Fin.sum_univ_three]
lemma canonicalGenericObs_Q1_100 (μ : ℝ) : (canonicalGenericObs μ).Q1_100 = 4 := by
  rw [MixedObservation.Q1_100_eq, canonicalGenericObs_r₁_dot_edelta₁, canonicalGenericObs_r₁_dot_D₂]
  norm_num
private lemma cg_vZeta_vRho (μ : ℝ) :
    v₁ZetaVec (canonicalGenericObs μ) = ![1, 1 / 2, 1] ∧
    v₂ZetaVec (canonicalGenericObs μ) = ![0, 0, 0] ∧
    v₁RhoVec (canonicalGenericObs μ) =
      ![C (-1 / 2) * X + C (1 / 2), quadPoly (1 / 2) (-3 / 4) (1 / 4), 0] ∧
    v₂RhoVec (canonicalGenericObs μ) = ![C 1 - X, quadPoly 2 (-3 / 2) (1 / 2), X] ∧
    c2DotErho2Poly (canonicalGenericObs μ) = C (-1) * X + C 1 := by
  rcases cg_triad μ with ⟨hr1e, ha1e, hd1e, hr2e, ha2e, hd2e, hp2e⟩
  have hr₁ := canonicalGenericObs_r₁ μ; have hD₁ := canonicalGenericObs_D₁ μ
  have hD₂ := canonicalGenericObs_D₂ μ; have hW₁₂ := canonicalGenericObs_W₁₂ μ
  set obs := canonicalGenericObs μ with hobs
  have hvecs : obs.N₁ = ![-2, 0, 2] ∧ obs.O₁ = ![1, -2, 0] ∧ obs.P₁ = ![-2, 0, 2] ∧
      obs.E₂ = ![1, 0, 1] ∧ obs.F₂ = ![0, -1, -1] ∧ obs.G₂ = ![0, 1, 0] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      simp only [MixedObservation.N₁_def, MixedObservation.O₁_def, MixedObservation.P₁_def,
        MixedObservation.E₂_def, MixedObservation.F₂_def, MixedObservation.G₂_def, hr₁, ha1e, hd1e,
        hr2e, ha2e, hd2e]; (try simp only [hobs, canonicalGenericObs_def]); ext i
      fin_cases i <;> simp [cross_apply])
  rcases hvecs with ⟨hN1, hO1, hP1, hE2, hF2, hG2⟩
  have hh : h1ZetaCoeff obs = -1 / 2 ∧ h2ZetaCoeff obs = 0 ∧ h3ZetaCoeff obs = -1 ∧
      h1RhoPoly obs = quadPoly (-1 / 2) (3 / 4) (3 / 4) ∧
      h2RhoPoly obs = quadPoly (-2) (3 / 2) (-1 / 2) ∧
      h3RhoPoly obs = quadPoly 0 (1 / 2) (-1 / 2) := by
    rw [h1ZetaCoeff_def, h2ZetaCoeff_def, h3ZetaCoeff_def, h1RhoPoly_def, h2RhoPoly_def,
      h3RhoPoly_def, MixedObservation.Q1_100_def, MixedObservation.Q1_010_def,
      MixedObservation.Q1_002_def, MixedObservation.Q1_001_def, MixedObservation.Q1_000_def,
      MixedObservation.Q2_100_def, MixedObservation.Q2_010_def, MixedObservation.Q2_002_def,
      MixedObservation.Q2_001_def, MixedObservation.Q2_000_def, MixedObservation.Q3_100_def,
      MixedObservation.Q3_010_def, MixedObservation.Q3_002_def, MixedObservation.Q3_001_def,
      MixedObservation.Q3_000_def]
    simp only [quadPoly, hN1, hO1, hP1, hE2, hF2, hG2, hD₁, hD₂, hW₁₂, dotProduct,
      Fin.sum_univ_three, Pi.sub_apply, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  rcases hh with ⟨hz1, hz2, hz3, hr1, hr2, hr3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [v₁ZetaVec_def]
    ext i; fin_cases i <;> simp [hz1, hz3, hr1e, ha1e, hd1e]; norm_num
  · rw [v₂ZetaVec_def]; ext i; fin_cases i <;> simp [hz2]
  · rw [v₁RhoVec_def, hr1, hr3, hr1e, ha1e, hobs, canonicalGenericObs_def]
    ext i n; fin_cases i <;> rcases n with _ | _ | _ | n <;>
      simp [quadPoly, coeff_C, coeff_X, coeff_one] <;> norm_num
  · rw [v₂RhoVec_def, hr2, hr2e, hp2e, hobs, canonicalGenericObs_def]
    ext i n; fin_cases i <;> rcases n with _ | _ | _ | n <;>
      simp [quadPoly, coeff_C, coeff_X, coeff_one] <;> norm_num
  · rw [c2DotErho2Poly_def, hF2, hG2, hr2e]; simp [dotProduct, Fin.sum_univ_three]
lemma canonicalGenericObs_P6_20 (μ : ℝ) : P6_20 (canonicalGenericObs μ) = -9 / 4 := by
  rcases cg_vZeta_vRho μ with ⟨hv1, hv2, _⟩; set obs := canonicalGenericObs μ
  rw [P6_20_def, canonicalGenericObs_r₁_dot_D₂, hv1, hv2]
  simp [dotProduct, Fin.sum_univ_three]; norm_num
lemma canonicalGenericObs_a1Poly (μ : ℝ) :
    a1Poly (canonicalGenericObs μ) = C 1 + C (-1 / 2) * X + C (-1 / 2) * X ^ 2 := by
  rcases cg_vZeta_vRho μ with ⟨hv1, hv2, _, _, hc2⟩; set obs := canonicalGenericObs μ with hobs
  rw [a1Poly_def, r₂RhoVec_def, hc2, hv1, hv2, (cg_triad μ).2.2.2.1, hobs, canonicalGenericObs_def]
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    liftVec_apply, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_zero, map_zero, map_one, mul_zero, mul_one, zero_add, add_zero]
  ext n; rcases n with _ | _ | _ | n <;>
    simp [mul_add, add_mul, coeff_mul_X, coeff_C, coeff_X, coeff_one, coeff_X_pow] <;> norm_num
lemma canonicalGenericObs_a1Poly_factored (μ : ℝ) :
    a1Poly (canonicalGenericObs μ) = C (-1 / 2) * (X - C 1) * (X + C 2) := by
  rw [canonicalGenericObs_a1Poly]; ext n
  rcases n with _ | _ | _ | n <;>
    simp [mul_add, sub_mul, mul_sub, coeff_C, coeff_X, coeff_one, coeff_X_pow, coeff_mul_X]
  norm_num
lemma canonicalGenericObs_a0Poly (μ : ℝ) : a0Poly (canonicalGenericObs μ) =
    C (2 * μ / 3) + C (-5 / 4) * X + C 2 * X ^ 2 + C (-9 / 4) * X ^ 3 + C (3 / 2) * X ^ 4 := by
  rcases cg_vZeta_vRho μ with ⟨_, _, hv1r, hv2r, hc2⟩; set obs := canonicalGenericObs μ with hobs
  rw [a0Poly_def, r₂RhoVec_def, hc2, canonicalGenericObs_r₁_dot_D₂,
    MixedObservation.muDivNormR₁_def, canonicalGenericObs_euclidNorm_r₁, hv1r, hv2r,
    (cg_triad μ).2.2.2.1, hobs, canonicalGenericObs_def]
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    liftVec_apply, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    quadPoly, map_zero, map_one, zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero, zero_sub]
  ext n; rcases n with _ | _ | _ | _ | _ | n <;>
    simp [mul_add, add_mul, mul_sub, pow_succ, coeff_C, coeff_X, coeff_X_mul, coeff_mul_X] <;> ring
lemma canonicalGenericObs_eval_one_a0Poly (μ : ℝ) :
    eval 1 (a0Poly (canonicalGenericObs μ)) = 2 * μ / 3 := by
  rw [canonicalGenericObs_a0Poly]; simp; ring
lemma canonicalGenericObs_eval_neg_two_a0Poly (μ : ℝ) :
    eval (-2) (a0Poly (canonicalGenericObs μ)) = 2 * μ / 3 + 105 / 2 := by
  rw [canonicalGenericObs_a0Poly]; simp; ring
private lemma isCoprime_X_sub_C_of_eval_ne_zero {p : Polynomial ℝ} {r : ℝ} (hr : eval r p ≠ 0) :
    IsCoprime (X - C r) p := by
  obtain ⟨q, hq⟩ : X - C r ∣ p - C (eval r p) := by simp [dvd_iff_isRoot, IsRoot]
  refine ⟨-C (eval r p)⁻¹ * q, C (eval r p)⁻¹, ?_⟩
  have hinv : C (eval r p)⁻¹ * C (eval r p) = 1 := by rw [← map_mul, inv_mul_cancel₀ hr, map_one]
  linear_combination C (eval r p)⁻¹ * hq + hinv
lemma canonicalGenericObs_isCoprime_a1_a0 {μ : ℝ} (hμ : 0 < μ) :
    IsCoprime (a1Poly (canonicalGenericObs μ)) (a0Poly (canonicalGenericObs μ)) := by
  rw [canonicalGenericObs_a1Poly_factored,
    show X + C (2 : ℝ) = X - C (-2) by rw [map_neg, sub_neg_eq_add]]
  exact (IsCoprime.mul_left ⟨C (-2), 0, by rw [← map_mul]; norm_num⟩
    (isCoprime_X_sub_C_of_eval_ne_zero (by rw [canonicalGenericObs_eval_one_a0Poly]; linarith)))
    |>.mul_left (isCoprime_X_sub_C_of_eval_ne_zero
      (by rw [canonicalGenericObs_eval_neg_two_a0Poly]; linarith))
private lemma coeff_mul_of_natDegree_le {p q : Polynomial ℝ} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) : (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n) _ fun h ↦ absurd (Finset.mem_antidiagonal.mpr rfl) h]
  rintro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
  have : a ≠ m ∨ b ≠ n := by rwa [ne_eq, Prod.ext_iff, not_and_or] at hne
  by_cases hlt : m < a
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hlt), zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega)), mul_zero]
lemma canonicalGenericObs_univariatePoly_coeff_eight (μ : ℝ) :
    (univariatePoly (canonicalGenericObs μ)).coeff 8 = 9 / 2 := by
  rcases cg_vZeta_vRho μ with ⟨hv1z, hv2z, hv1r, hv2r, hc2⟩; set obs := canonicalGenericObs μ
  have ha1_d := natDegree_a1Poly_le obs; have ha0_d := natDegree_a0Poly_le obs
  have ha1 : (a1Poly obs).coeff 2 = -1 / 2 := by rw [canonicalGenericObs_a1Poly]; simp [coeff_one]
  have ha0 : (a0Poly obs).coeff 4 = 3 / 2 := by rw [canonicalGenericObs_a0Poly]; simp
  have hb1 : (b1Poly obs).coeff 2 = -1 / 2 := by
    rw [b1Poly_def, hc2, canonicalGenericObs_r₁_dot_D₂, hv1z, hv2z, hv1r, hv2r]
    simp only [dotProduct, Fin.sum_univ_three, liftVec_apply, algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, quadPoly, map_zero, zero_mul, add_zero, sub_zero,
      coeff_add, coeff_C_mul, coeff_mul_C, coeff_C, coeff_X, coeff_X_pow]; norm_num
  have hb0 : (b0Poly obs).coeff 4 = 15 / 4 := by
    rw [b0Poly_def, hc2, canonicalGenericObs_r₁_dot_D₂, canonicalGenericObs_r₁, hv1r, hv2r]
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, liftVec_apply, algebraMap_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, quadPoly, pow_succ, pow_zero,
      one_mul, mul_zero, add_zero, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, coeff_add,
      coeff_sub, coeff_C_mul, coeff_mul_C, coeff_X_mul, coeff_mul_X, coeff_C, coeff_X, coeff_zero]
    norm_num
  have hA := coeff_mul_of_natDegree_le (natDegree_mul_le.trans (Nat.add_le_add ha1_d ha0_d))
    (natDegree_b1Poly_le obs)
  have hC := coeff_mul_of_natDegree_le (natDegree_b0Poly_le obs)
    (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ha1_d))
  rw [univariatePoly_def, coeff_sub, coeff_sub, coeff_C_mul, hA,
    coeff_mul_of_natDegree_le ha1_d ha0_d, hC, sq, sq,
    coeff_mul_of_natDegree_le ha0_d ha0_d, coeff_mul_of_natDegree_le ha1_d ha1_d,
    ha1, ha0, hb1, hb0, canonicalGenericObs_P6_20]; norm_num
/-- For every `\mu > 0`, `canonicalGenericObs μ` satisfies `IsGenericObservation`. -/
theorem canonicalGenericObs_isGeneric {μ : ℝ} (hμ : 0 < μ) :
    IsGenericObservation (canonicalGenericObs μ) :=
  ⟨((MixedObservation.isPhysical_iff _).mp (canonicalGenericObs_isPhysical hμ)).2.2.2,
    by simp [canonicalGenericObs_r₁_dot_D₂], by simp [canonicalGenericObs_D₁_dot_erho₂],
    by simp [canonicalGenericObs_r₁_dot_edelta₁], by rw [canonicalGenericObs_P6_20]; norm_num,
    canonicalGenericObs_isCoprime_a1_a0 hμ,
    by rw [canonicalGenericObs_univariatePoly_coeff_eight]; norm_num⟩
private lemma cg_natDegree_a1_a0 (μ : ℝ) : (a1Poly (canonicalGenericObs μ)).natDegree = 2 ∧
    (a0Poly (canonicalGenericObs μ)).natDegree = 4 :=
  ⟨le_antisymm (natDegree_a1Poly_le _)
      (le_natDegree_of_ne_zero (by rw [canonicalGenericObs_a1Poly]; simp [coeff_one])),
    le_antisymm (natDegree_a0Poly_le _)
      (le_natDegree_of_ne_zero (by rw [canonicalGenericObs_a0Poly]; simp))⟩
/-- Nonvanishing of the `(2, 4)` Sylvester resultant of `(a_1, a_0)` on `canonicalGenericObs μ`. -/
theorem canonicalGenericObs_resultant_a1_a0_ne_zero {μ : ℝ} (hμ : 0 < μ) :
    resultant (a1Poly (canonicalGenericObs μ)) (a0Poly (canonicalGenericObs μ)) 2 4 ≠ 0 := by
  rw [← (cg_natDegree_a1_a0 μ).1, ← (cg_natDegree_a1_a0 μ).2]
  exact resultant_ne_zero _ _ (canonicalGenericObs_isCoprime_a1_a0 hμ)

/-! ### 4. Topological Genericity (Open Dense Locus in Physical Observation Space) -/
/-- Parameterization of `MixedObservation` by `p : Fin 19 → ℝ` for fixed `\mu`. -/
def ofObsVec (μ : ℝ) (p : Fin 19 → ℝ) : MixedObservation :=
  ⟨μ, ⟨p 0, p 1, p 2⟩, ⟨p 3, p 4, p 5, p 6⟩, ![p 7, p 8, p 9], ![p 10, p 11, p 12],
    ![p 13, p 14, p 15], ![p 16, p 17, p 18]⟩
lemma ofObsVec_def (μ : ℝ) (p : Fin 19 → ℝ) : ofObsVec μ p =
    ⟨μ, ⟨p 0, p 1, p 2⟩, ⟨p 3, p 4, p 5, p 6⟩, ![p 7, p 8, p 9], ![p 10, p 11, p 12],
      ![p 13, p 14, p 15], ![p 16, p 17, p 18]⟩ := by rfl
/-- The 19-vector parameter corresponding to `canonicalGenericObs μ`. -/
noncomputable def canonicalGenericVec : Fin 19 → ℝ :=
  ![0, 0, 1, Real.pi / 2, 0, 1, 1, 1, 1, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0]
lemma canonicalGenericVec_def : canonicalGenericVec =
    ![0, 0, 1, Real.pi / 2, 0, 1, 1, 1, 1, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0] := by rfl
lemma ofObsVec_canonicalGenericVec (μ : ℝ) :
    ofObsVec μ canonicalGenericVec = canonicalGenericObs μ := by
  ext i <;> simp only [ofObsVec_def, canonicalGenericObs_def, canonicalGenericVec_def] <;> rfl
/-- Physical observation domain in `\mathbb{R}^{19}`. -/
def physicalObsDomain : Set (Fin 19 → ℝ) :=
  {p | -Real.pi ≤ p 0 ∧ p 0 < Real.pi ∧ -Real.pi / 2 < p 1 ∧ p 1 < Real.pi / 2 ∧
    0 < p 2 ∧ -Real.pi ≤ p 3 ∧ p 3 < Real.pi ∧ -Real.pi / 2 < p 4 ∧ p 4 < Real.pi / 2}
/-- Open interior of `physicalObsDomain` in `\mathbb{R}^{19}`. -/
def openPhysicalObsDomain : Set (Fin 19 → ℝ) :=
  {p | -Real.pi < p 0 ∧ p 0 < Real.pi ∧ -Real.pi / 2 < p 1 ∧ p 1 < Real.pi / 2 ∧
    0 < p 2 ∧ -Real.pi < p 3 ∧ p 3 < Real.pi ∧ -Real.pi / 2 < p 4 ∧ p 4 < Real.pi / 2}
/-- Non-collision locus `\{\mathbf{r}_1 \neq \mathbf{0}\}` in `\mathbb{R}^{19}`. -/
def nonCollisionSet (μ : ℝ) : Set (Fin 19 → ℝ) := {p | (ofObsVec μ p).r₁ ≠ 0}
lemma physicalObsDomain_def : physicalObsDomain =
    {p | -Real.pi ≤ p 0 ∧ p 0 < Real.pi ∧ -Real.pi / 2 < p 1 ∧ p 1 < Real.pi / 2 ∧
      0 < p 2 ∧ -Real.pi ≤ p 3 ∧ p 3 < Real.pi ∧ -Real.pi / 2 < p 4 ∧ p 4 < Real.pi / 2} := by rfl
lemma openPhysicalObsDomain_def : openPhysicalObsDomain =
    {p | -Real.pi < p 0 ∧ p 0 < Real.pi ∧ -Real.pi / 2 < p 1 ∧ p 1 < Real.pi / 2 ∧
      0 < p 2 ∧ -Real.pi < p 3 ∧ p 3 < Real.pi ∧ -Real.pi / 2 < p 4 ∧ p 4 < Real.pi / 2} := by rfl
lemma nonCollisionSet_def (μ : ℝ) : nonCollisionSet μ = {p | (ofObsVec μ p).r₁ ≠ 0} := by rfl
private lemma cgVec_mem (μ : ℝ) :
    canonicalGenericVec ∈ openPhysicalObsDomain ∩ nonCollisionSet μ := by
  have hpi := Real.pi_pos
  refine ⟨by rw [openPhysicalObsDomain_def]; change -Real.pi < 0 ∧ 0 < Real.pi ∧ -Real.pi / 2 < 0 ∧
      0 < Real.pi / 2 ∧ 0 < (1 : ℝ) ∧ -Real.pi < Real.pi / 2 ∧ Real.pi / 2 < Real.pi ∧
      -Real.pi / 2 < 0 ∧ 0 < Real.pi / 2; exact ⟨by linarith, hpi, by linarith, by linarith,
      by norm_num, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rw [nonCollisionSet_def, Set.mem_ofPred_eq, ofObsVec_canonicalGenericVec, canonicalGenericObs_r₁]
  exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
/-! #### Cleared-Denominator Real-Analytic Discriminant -/
/-- Common algebraic elimination denominator `D = |\mathbf{W}_{12}|^2 Q^{(1)}_{100}`. -/
noncomputable def denomD (obs : MixedObservation) : ℝ := (obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100
private noncomputable def numH23Z (obs : MixedObservation) (w : Fin 3 → ℝ) : ℝ :=
  obs.O₁ ⬝ᵥ w * obs.Q1_100 - obs.Q1_010 * (obs.N₁ ⬝ᵥ w)
private noncomputable def numH23R (obs : MixedObservation) (w : Fin 3 → ℝ) : Polynomial ℝ :=
  let q := obs.Q1_100; let n := obs.N₁ ⬝ᵥ w
  quadPoly (-(obs.E₂ ⬝ᵥ w) * q - obs.Q1_002 * n) (-(obs.F₂ ⬝ᵥ w) * q - obs.Q1_001 * n)
    ((obs.P₁ - obs.G₂) ⬝ᵥ w * q - obs.Q1_000 * n)
private noncomputable def numV1Z (obs : MixedObservation) : Fin 3 → ℝ :=
  (-numH23Z obs (obs.D₂ ⨯₃ obs.W₁₂)) • obs.erho₁ +
    (-((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_010)) • obs.ealpha₁ + (denomD obs) • obs.edelta₁
private noncomputable def numV2Z (obs : MixedObservation) : Fin 3 → ℝ :=
  (-numH23Z obs (obs.D₁ ⨯₃ obs.W₁₂)) • obs.erho₂
private noncomputable def numV1R (obs : MixedObservation) : Fin 3 → Polynomial ℝ :=
  let w := obs.W₁₂ ⬝ᵥ obs.W₁₂
  C (denomD obs) • liftVec obs.qdot₁ + (-numH23R obs (obs.D₂ ⨯₃ obs.W₁₂)) • liftVec obs.erho₁ +
    (-quadPoly (w * obs.Q1_002) (w * obs.Q1_001) (w * obs.Q1_000)) • liftVec obs.ealpha₁
private noncomputable def numV2R (obs : MixedObservation) : Fin 3 → Polynomial ℝ :=
  C (denomD obs) • liftVec obs.qdot₂ + (-numH23R obs (obs.D₁ ⨯₃ obs.W₁₂)) • liftVec obs.erho₂ +
    (C (denomD obs) * X) • liftVec obs.eperp₂
/-- Division-free numerator `D \cdot a_1(\rho_2)`. -/
noncomputable def numA1 (obs : MixedObservation) : Polynomial ℝ :=
  c2DotErho2Poly obs * (r₂RhoVec obs ⬝ᵥ liftVec (numV1Z obs - numV2Z obs))
/-- Division-free numerator `D \cdot a_0(\rho_2)`. -/
noncomputable def numA0 (obs : MixedObservation) : Polynomial ℝ :=
  c2DotErho2Poly obs * (r₂RhoVec obs ⬝ᵥ (numV1R obs - numV2R obs)) -
    C (denomD obs * (obs.r₁ ⬝ᵥ obs.D₂) * obs.muDivNormR₁)
/-- Division-free numerator `D^2 \cdot P^{(6)}_{20}`. -/
noncomputable def numP6_20 (obs : MixedObservation) : ℝ :=
  (obs.r₁ ⬝ᵥ obs.D₂) * ((1 / 2) * (numV1Z obs ⬝ᵥ numV1Z obs - numV2Z obs ⬝ᵥ numV2Z obs))
private noncomputable def numB1 (obs : MixedObservation) : Polynomial ℝ :=
  C (denomD obs) * c2DotErho2Poly obs * C (obs.r₁ ⬝ᵥ (numV1Z obs - numV2Z obs)) +
  C (obs.r₁ ⬝ᵥ obs.D₂) * (liftVec (numV1Z obs) ⬝ᵥ numV1R obs - liftVec (numV2Z obs) ⬝ᵥ numV2R obs)
private noncomputable def numB0 (obs : MixedObservation) : Polynomial ℝ :=
  C (denomD obs) * c2DotErho2Poly obs * (liftVec obs.r₁ ⬝ᵥ (numV1R obs - numV2R obs)) +
  C (obs.r₁ ⬝ᵥ obs.D₂) * (C (1 / 2) * (numV1R obs ⬝ᵥ numV1R obs - numV2R obs ⬝ᵥ numV2R obs) -
    C (denomD obs ^ 2 * obs.muDivNormR₁))
/-- Division-free numerator `D^4 \cdot \mathrm{coeff}_8(\mathfrak{v})`. -/
noncomputable def numV8 (obs : MixedObservation) : ℝ :=
  (numA1 obs * numA0 obs * numB1 obs - C (numP6_20 obs) * numA0 obs ^ 2 -
    numB0 obs * numA1 obs ^ 2).coeff 8
/-- Division-free real-analytic discriminant on `nonCollisionSet μ`. -/
noncomputable def genericDiscriminant (μ : ℝ) (p : Fin 19 → ℝ) : ℝ :=
  let obs := ofObsVec μ p; (obs.r₁ ⬝ᵥ obs.D₂) * (obs.D₁ ⬝ᵥ obs.erho₂) * (obs.r₁ ⬝ᵥ obs.edelta₁) *
    numP6_20 obs * numV8 obs * resultant (numA1 obs) (numA0 obs) 2 4
lemma genericDiscriminant_def (μ : ℝ) (p : Fin 19 → ℝ) : genericDiscriminant μ p =
    let obs := ofObsVec μ p; (obs.r₁ ⬝ᵥ obs.D₂) * (obs.D₁ ⬝ᵥ obs.erho₂) *
      (obs.r₁ ⬝ᵥ obs.edelta₁) * numP6_20 obs * numV8 obs *
      resultant (numA1 obs) (numA0 obs) 2 4 := by rfl
private lemma num_eq_of_denomD_ne_zero {obs : MixedObservation} (hD : denomD obs ≠ 0) :
    numA1 obs = C (denomD obs) * a1Poly obs ∧ numA0 obs = C (denomD obs) * a0Poly obs ∧
    numP6_20 obs = denomD obs ^ 2 * P6_20 obs ∧
    numV8 obs = denomD obs ^ 4 * (univariatePoly obs).coeff 8 := by
  let d := denomD obs; have hD' : d ≠ 0 := hD; have hQ := right_ne_zero_of_mul hD
  have h1 a : (obs.W₁₂ ⬝ᵥ obs.W₁₂) * a = d * (a / obs.Q1_100) := by
    dsimp [d, denomD]; field_simp [hQ]
  have h2 a : a = d * (a / d) := by field_simp [hD']
  have hqm {a b c a' b' c' : ℝ} (ha : a = d * a') (hb : b = d * b') (hc : c = d * c') :
      quadPoly a b c = C d * quadPoly a' b' c' := by rw [quadPoly, quadPoly, ha, hb, hc]; simp; ring
  have h1z : (obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_010 = d * h1ZetaCoeff obs := by
    rw [h1ZetaCoeff_def]; exact h1 _
  have h2z : numH23Z obs (obs.D₁ ⨯₃ obs.W₁₂) = d * h2ZetaCoeff obs := by
    rw [h2ZetaCoeff_def, numH23Z, MixedObservation.Q2_010_def, MixedObservation.Q2_100_def]
    exact h2 _
  have h3z : numH23Z obs (obs.D₂ ⨯₃ obs.W₁₂) = d * h3ZetaCoeff obs := by
    rw [h3ZetaCoeff_def, numH23Z, MixedObservation.Q3_010_def, MixedObservation.Q3_100_def]
    exact h2 _
  have h1r : quadPoly ((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_002) ((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_001)
      ((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_000) = C d * h1RhoPoly obs := by
    rw [h1RhoPoly_def]; exact hqm (h1 _) (h1 _) (h1 _)
  have h2r : numH23R obs (obs.D₁ ⨯₃ obs.W₁₂) = C d * h2RhoPoly obs := by
    rw [h2RhoPoly_def, numH23R, MixedObservation.Q2_002_def, MixedObservation.Q2_001_def,
      MixedObservation.Q2_000_def, MixedObservation.Q2_100_def]
    exact hqm (h2 _) (h2 _) (h2 _)
  have h3r : numH23R obs (obs.D₂ ⨯₃ obs.W₁₂) = C d * h3RhoPoly obs := by
    rw [h3RhoPoly_def, numH23R, MixedObservation.Q3_002_def, MixedObservation.Q3_001_def,
      MixedObservation.Q3_000_def, MixedObservation.Q3_100_def]
    exact hqm (h2 _) (h2 _) (h2 _)
  let z1 := v₁ZetaVec obs; let z2 := v₂ZetaVec obs; let r1 := v₁RhoVec obs; let r2 := v₂RhoVec obs
  have hv1z : numV1Z obs = d • z1 := by
    rw [numV1Z, show z1 = (-h3ZetaCoeff obs) • obs.erho₁ + (-h1ZetaCoeff obs) • obs.ealpha₁ +
      obs.edelta₁ from v₁ZetaVec_def obs, h3z, h1z]
    simp only [smul_add, smul_smul, mul_neg]; rfl
  have hv2z : numV2Z obs = d • z2 := by
    rw [numV2Z, show z2 = (-h2ZetaCoeff obs) • obs.erho₂ from v₂ZetaVec_def obs,
      h2z, smul_smul, mul_neg]
  have hv1r : numV1R obs = C d • r1 := by
    rw [numV1R, show r1 = liftVec obs.qdot₁ + (-h3RhoPoly obs) • liftVec obs.erho₁ +
      (-h1RhoPoly obs) • liftVec obs.ealpha₁ from v₁RhoVec_def obs, h3r, h1r]
    simp only [smul_add, smul_smul, mul_neg]; rfl
  have hv2r : numV2R obs = C d • r2 := by
    rw [numV2R, show r2 = liftVec obs.qdot₂ + (-h2RhoPoly obs) • liftVec obs.erho₂ +
      (X : Polynomial ℝ) • liftVec obs.eperp₂ from v₂RhoVec_def obs, h2r]
    simp only [smul_add, smul_smul, mul_neg]; rfl
  have hA1 : numA1 obs = C d * a1Poly obs := by
    rw [numA1, a1Poly_def, hv1z, hv2z, ← smul_sub, liftVec_smul, dotProduct_smul, algebraMap_eq,
      smul_eq_mul]; ring
  have hA0 : numA0 obs = C d * a0Poly obs := by
    rw [numA0, a0Poly_def, hv1r, hv2r, ← smul_sub, dotProduct_smul, smul_eq_mul, mul_sub,
      ← map_mul, mul_assoc]; ring
  have hP6 : numP6_20 obs = d ^ 2 * P6_20 obs := by
    rw [numP6_20, P6_20_def, hv1z, hv2z]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hB1 : numB1 obs = C (d ^ 2) * b1Poly obs := by
    rw [numB1, b1Poly_def, hv1z, hv2z, hv1r, hv2r, ← smul_sub]
    simp only [liftVec_smul, algebraMap_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      map_pow, map_mul]; ring
  have hB0 : numB0 obs = C (d ^ 2) * b0Poly obs := by
    rw [numB0, b0Poly_def, hv1r, hv2r, ← smul_sub]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, map_pow, map_mul]; ring
  refine ⟨hA1, hA0, hP6, ?_⟩
  rw [numV8, show numA1 obs * numA0 obs * numB1 obs - C (numP6_20 obs) * numA0 obs ^ 2 -
      numB0 obs * numA1 obs ^ 2 = C (d ^ 4) * univariatePoly obs by
    rw [univariatePoly_def, hA1, hA0, hP6, hB1, hB0, map_mul, map_pow, map_pow]; ring,
    coeff_C_mul]
/-- Nonvanishing of `genericDiscriminant μ p` on `nonCollisionSet μ` implies
`IsGenericObservation (ofObsVec μ p)`. -/
theorem isGenericObservation_of_genericDiscriminant_ne_zero {μ : ℝ} {p : Fin 19 → ℝ}
    (hr₁ : p ∈ nonCollisionSet μ) (hdisc : genericDiscriminant μ p ≠ 0) :
    IsGenericObservation (ofObsVec μ p) := by
  set obs := ofObsVec μ p
  rw [nonCollisionSet_def, Set.mem_ofPred_eq] at hr₁; rw [genericDiscriminant_def] at hdisc
  rcases (by simpa only [mul_ne_zero_iff, and_assoc] using hdisc) with
    ⟨hr1D2, hD1e2, hr1ed, hnumP6, hnumV8, hres⟩
  have hD : denomD obs ≠ 0 := mul_ne_zero
    ((dotProduct_self_eq_zero_iff obs.W₁₂).not.mpr (W₁₂_ne_zero_of_proj_ne_zero obs hr1D2 hD1e2))
    (by rw [obs.Q1_100_eq]; exact mul_ne_zero (neg_ne_zero.mpr hr1ed) hr1D2)
  obtain ⟨hA1, hA0, hP6, hV8⟩ := num_eq_of_denomD_ne_zero hD
  have hcop : IsCoprime (a1Poly obs) (a0Poly obs) := by
    obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant (numA1 obs) (numA0 obs)
      (hA1 ▸ (natDegree_C_mul_le _ _).trans (natDegree_a1Poly_le obs))
      (hA0 ▸ (natDegree_C_mul_le _ _).trans (natDegree_a0Poly_le obs)) (Or.inl (by decide))
    set r := resultant (numA1 obs) (numA0 obs) 2 4
    refine ⟨C (r⁻¹ * denomD obs) * u, C (r⁻¹ * denomD obs) * v, ?_⟩
    rw [hA1, hA0] at huv; have hmul := congrArg (C r⁻¹ * ·) huv
    rw [← map_mul, inv_mul_cancel₀ hres, map_one] at hmul; rw [← hmul, map_mul]; ring
  exact ⟨hr₁, hr1D2, hD1e2, hr1ed, right_ne_zero_of_mul (hP6 ▸ hnumP6), hcop,
    right_ne_zero_of_mul (hV8 ▸ hnumV8)⟩
/-- The real-analytic discriminant is nonzero at the canonical witness for every `\mu > 0`. -/
theorem genericDiscriminant_canonicalWitness_ne_zero {μ : ℝ} (hμ : 0 < μ) :
    genericDiscriminant μ canonicalGenericVec ≠ 0 := by
  rw [genericDiscriminant_def]; dsimp only; rw [ofObsVec_canonicalGenericVec]
  set obs := canonicalGenericObs μ; have hgen := canonicalGenericObs_isGeneric hμ
  have hD : denomD obs ≠ 0 := mul_ne_zero
    ((dotProduct_self_eq_zero_iff obs.W₁₂).not.mpr hgen.W₁₂_ne_zero) hgen.Q1_100_ne_zero
  obtain ⟨hA1, hA0, hP6, hV8⟩ := num_eq_of_denomD_ne_zero hD
  have hres : resultant (numA1 obs) (numA0 obs) 2 4 ≠ 0 := by
    obtain ⟨s, t, hst⟩ := hgen.isCoprime_a1_a0
    have hcop : IsCoprime (numA1 obs) (numA0 obs) := ⟨C (denomD obs)⁻¹ * s, C (denomD obs)⁻¹ * t, by
      rw [hA1, hA0]; linear_combination hst + (s * a1Poly obs + t * a0Poly obs) *
        (by rw [← map_mul, inv_mul_cancel₀ hD, map_one] : C (denomD obs)⁻¹ * C (denomD obs) = 1)⟩
    rw [← show (numA1 obs).natDegree = 2 by rw [hA1, natDegree_C_mul hD, (cg_natDegree_a1_a0 μ).1],
      ← show (numA0 obs).natDegree = 4 by rw [hA0, natDegree_C_mul hD, (cg_natDegree_a1_a0 μ).2]]
    exact resultant_ne_zero _ _ hcop
  simpa only [mul_ne_zero_iff, and_assoc] using ⟨hgen.r₁_dot_D₂_ne_zero, hgen.D₁_dot_erho₂_ne_zero,
    hgen.r₁_dot_edelta₁_ne_zero, hP6.symm ▸ mul_ne_zero (pow_ne_zero 2 hD) hgen.P6_20_ne_zero,
    hV8.symm ▸ mul_ne_zero (pow_ne_zero 4 hD) hgen.univariatePoly_coeff_eight_ne_zero, hres⟩
/-! #### Openness, Path-Connectedness, and Analyticity of the Discriminant -/
section AnalyticHelpers
variable {u v : (Fin 19 → ℝ) → Fin 3 → ℝ} {f g : (Fin 19 → ℝ) → Polynomial ℝ}
  {c : (Fin 19 → ℝ) → ℝ} {p : Fin 19 → ℝ}
private lemma analyticAt_coord (k : Fin 19) (p : Fin 19 → ℝ) : AnalyticAt ℝ (· k) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 19 ↦ ℝ) k).analyticAt p
private lemma analyticAt_dot (hu : AnalyticAt ℝ u p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun q ↦ u q ⬝ᵥ v q) p := Finset.analyticAt_fun_sum _ fun i _ ↦
  (analyticAt_pi_iff.mp hu i).fun_mul (analyticAt_pi_iff.mp hv i)
private lemma analyticAt_cross (hu : AnalyticAt ℝ u p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun q ↦ u q ⨯₃ v q) p := analyticAt_pi_iff.mpr fun i ↦ by
  have hu' := analyticAt_pi_iff.mp hu; have hv' := analyticAt_pi_iff.mp hv
  fin_cases i <;> simp only [cross_apply]
  exacts [((hu' 1).fun_mul (hv' 2)).fun_sub ((hu' 2).fun_mul (hv' 1)),
    ((hu' 2).fun_mul (hv' 0)).fun_sub ((hu' 0).fun_mul (hv' 2)),
    ((hu' 0).fun_mul (hv' 1)).fun_sub ((hu' 1).fun_mul (hv' 0))]
private lemma analyticAt_triad (kα kδ : Fin 19) (p : Fin 19 → ℝ) :
    AnalyticAt ℝ (fun q ↦ lineOfSight (q kα) (q kδ)) p ∧ AnalyticAt ℝ (fun q ↦ eastUnit (q kα)) p ∧
    AnalyticAt ℝ (fun q ↦ northUnit (q kα) (q kδ)) p := by
  have cα := Real.analyticAt_cos.fun_comp (analyticAt_coord kα p)
  have sα := Real.analyticAt_sin.fun_comp (analyticAt_coord kα p)
  have cδ := Real.analyticAt_cos.fun_comp (analyticAt_coord kδ p)
  have sδ := Real.analyticAt_sin.fun_comp (analyticAt_coord kδ p)
  refine ⟨analyticAt_pi_iff.mpr fun i ↦ ?_, analyticAt_pi_iff.mpr fun i ↦ ?_,
    analyticAt_pi_iff.mpr fun i ↦ ?_⟩
  · simp only [lineOfSight_def]; fin_cases i; exacts [cδ.fun_mul cα, cδ.fun_mul sα, sδ]
  · simp only [eastUnit_def]; fin_cases i; exacts [sα.fun_neg, cα, analyticAt_const]
  · simp only [northUnit_def]; fin_cases i
    exacts [sδ.fun_neg.fun_mul cα, sδ.fun_neg.fun_mul sα, cδ]
private lemma analyticAt_r₁ (μ : ℝ) (p : Fin 19 → ℝ) :
    AnalyticAt ℝ (fun q ↦ (ofObsVec μ q).r₁) p := by
  have hq₁ : AnalyticAt ℝ (fun q ↦ (ofObsVec μ q).q₁) p :=
    analyticAt_pi_iff.mpr fun i ↦ by fin_cases i <;> exact analyticAt_coord _ p
  rw [show (fun q ↦ (ofObsVec μ q).r₁) = fun q ↦ (ofObsVec μ q).q₁ + q 2 • lineOfSight (q 0) (q 1)
    from _root_.funext fun q ↦ by rw [MixedObservation.r₁_def, MixedObservation.erho₁_def]; rfl]
  exact hq₁.fun_add ((analyticAt_coord 2 p).fun_smul (analyticAt_triad 0 1 p).1)
private def PolyAnalyticAt (f : (Fin 19 → ℝ) → Polynomial ℝ) (p : Fin 19 → ℝ) : Prop :=
  ∀ k : ℕ, AnalyticAt ℝ (fun q ↦ (f q).coeff k) p
private lemma PolyAnalyticAt.C (hc : AnalyticAt ℝ c p) : PolyAnalyticAt (fun q ↦ C (c q)) p :=
  fun k ↦ by cases k <;> simpa [coeff_C] using (by first | exact hc | exact analyticAt_const)
private lemma PolyAnalyticAt.X (p : Fin 19 → ℝ) : PolyAnalyticAt (fun _ ↦ (X : Polynomial ℝ)) p :=
  fun _ ↦ analyticAt_const
private lemma PolyAnalyticAt.add (hf : PolyAnalyticAt f p) (hg : PolyAnalyticAt g p) :
    PolyAnalyticAt (fun q ↦ f q + g q) p := fun k ↦ by simpa [coeff_add] using (hf k).fun_add (hg k)
private lemma PolyAnalyticAt.sub (hf : PolyAnalyticAt f p) (hg : PolyAnalyticAt g p) :
    PolyAnalyticAt (fun q ↦ f q - g q) p := fun k ↦ by simpa [coeff_sub] using (hf k).fun_sub (hg k)
private lemma PolyAnalyticAt.neg (hf : PolyAnalyticAt f p) : PolyAnalyticAt (fun q ↦ -f q) p :=
  fun k ↦ by simpa [coeff_neg] using (hf k).fun_neg
private lemma PolyAnalyticAt.mul (hf : PolyAnalyticAt f p) (hg : PolyAnalyticAt g p) :
    PolyAnalyticAt (fun q ↦ f q * g q) p := fun k ↦ by
  rw [show (fun q ↦ (f q * g q).coeff k) = fun q ↦ ∑ ab ∈ Finset.antidiagonal k,
    (f q).coeff ab.1 * (g q).coeff ab.2 from _root_.funext fun q ↦ coeff_mul (f q) (g q) k]
  exact Finset.analyticAt_fun_sum _ fun ab _ ↦ (hf ab.1).fun_mul (hg ab.2)
private lemma PolyAnalyticAt.sq (hf : PolyAnalyticAt f p) : PolyAnalyticAt (fun q ↦ f q ^ 2) p :=
  (_root_.funext fun q ↦ (_root_.sq (f q)).symm : (fun q ↦ f q * f q) = _) ▸ hf.mul hf
private lemma PolyAnalyticAt.res (hf : PolyAnalyticAt f p) (hg : PolyAnalyticAt g p) (m n : ℕ) :
    AnalyticAt ℝ (fun q ↦ resultant (f q) (g q) m n) p := by
  rw [show (fun q ↦ resultant (f q) (g q) m n) = fun q ↦ ∑ σ : Equiv.Perm (Fin (m + n)),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (m + n), sylvester (f q) (g q) m n (σ i) i from
    _root_.funext fun q ↦ by simp [resultant, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.fun_mul <|
    Finset.analyticAt_fun_prod _ fun i _ ↦ ?_
  induction i using Fin.addCases with
  | left _ => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
              split_ifs <;> [exact hg _; exact analyticAt_const]
  | right _ => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
               split_ifs <;> [exact hf _; exact analyticAt_const]
end AnalyticHelpers
/-- `openPhysicalObsDomain ∩ nonCollisionSet μ` is open in `\mathbb{R}^{19}`. -/
theorem isOpen_openPhysicalObsDomain_inter_nonCollision (μ : ℝ) :
    IsOpen (openPhysicalObsDomain ∩ nonCollisionSet μ) := by
  have o1 k a : IsOpen {p : Fin 19 → ℝ | a < p k} := isOpen_Ioi.preimage (continuous_apply k)
  have o2 k a : IsOpen {p : Fin 19 → ℝ | p k < a} := isOpen_Iio.preimage (continuous_apply k)
  refine ((o1 0 _).inter ((o2 0 _).inter ((o1 1 _).inter ((o2 1 _).inter ((o1 2 _).inter
    ((o1 3 _).inter ((o2 3 _).inter ((o1 4 _).inter (o2 4 _))))))))).inter ?_
  rw [show nonCollisionSet μ = (fun q ↦ (ofObsVec μ q).r₁ ⬝ᵥ (ofObsVec μ q).r₁) ⁻¹' {0}ᶜ by
    ext q; simp [nonCollisionSet_def]]
  exact isOpen_compl_singleton.preimage (continuous_iff_continuousAt.mpr fun p ↦
    (analyticAt_dot (analyticAt_r₁ μ p) (analyticAt_r₁ μ p)).continuousAt)
private lemma exists_nonzero_path_fin3 {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ ρ : ℝ → Fin 3 → ℝ, Continuous ρ ∧ ρ 0 = u ∧ ρ 1 = v ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ρ s ≠ 0 := by
  by_cases hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • u + s • v ≠ 0
  · exact ⟨fun s ↦ (1 - s) • u + s • v, by fun_prop, by simp, by simp, hseg⟩
  · push Not at hseg; obtain ⟨t, _, htv⟩ := hseg
    have ht0 : t ≠ 0 := fun h ↦ hu (by simpa [h] using htv)
    have hv_eq : v = -((1 - t) / t) • u := _root_.funext fun i ↦ by
      have hi := congr_fun htv i; simp at hi ⊢; field_simp [ht0]; linarith
    obtain ⟨w, hw0, huw⟩ : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ u ⬝ᵥ w = 0 := by
      by_cases h0 : u 0 ≠ 0
      · exact ⟨![-u 1, u 0, 0], fun h ↦ h0 (by simpa using congr_fun h 1),
          by simp [dotProduct, Fin.sum_univ_three]; ring⟩
      · exact ⟨![1, 0, 0], fun h ↦ by simpa using congr_fun h 0,
          by simp [dotProduct, Fin.sum_univ_three, not_not.mp h0]⟩
    have hvw : v ⬝ᵥ w = 0 := by rw [hv_eq, smul_dotProduct, huw, smul_zero]
    refine ⟨fun s ↦ (1 - s) • u + s • v + (s * (1 - s)) • w, by fun_prop, by simp, by simp,
      fun s hs hz ↦ ?_⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs0; · exact hu (by simpa using hz)
    rcases eq_or_lt_of_le hs.2 with rfl | hs1; · exact hv (by simpa using hz)
    have hdot : s * (1 - s) * (w ⬝ᵥ w) = 0 := by
      simpa [add_dotProduct, smul_dotProduct, huw, hvw] using congrArg (· ⬝ᵥ w) hz
    exact mul_ne_zero (mul_ne_zero hs0.ne' (sub_pos.mpr hs1).ne')
      ((dotProduct_self_eq_zero_iff w).not.mpr hw0) hdot
/-- `openPhysicalObsDomain ∩ nonCollisionSet μ` is preconnected (in fact path-connected). -/
theorem isPreconnected_openPhysicalObsDomain_inter_nonCollision (μ : ℝ) :
    IsPreconnected (openPhysicalObsDomain ∩ nonCollisionSet μ) := by
  refine (IsPathConnected.isConnected
    ⟨canonicalGenericVec, cgVec_mem μ, fun p hp ↦ ?_⟩).isPreconnected
  set p₀ := canonicalGenericVec; have hp₀ := cgVec_mem μ
  obtain ⟨ρ, hρ_cont, hρ0, hρ1, hρ_ne⟩ := exists_nonzero_path_fin3 hp₀.2 hp.2
  let lin (i : Fin 19) (s : ℝ) : ℝ := (1 - s) * p₀ i + s * p i
  let γ (s : ℝ) (i : Fin 19) : ℝ :=
    if i = 7 then ρ s 0 - lin 2 s * lineOfSight (lin 0 s) (lin 1 s) 0
    else if i = 8 then ρ s 1 - lin 2 s * lineOfSight (lin 0 s) (lin 1 s) 1
    else if i = 9 then ρ s 2 - lin 2 s * lineOfSight (lin 0 s) (lin 1 s) 2 else lin i s
  have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
    dsimp only [γ]; split_ifs <;>
      ((try simp only [lineOfSight_zero, lineOfSight_one, lineOfSight_two]); fun_prop)
  have hend {s : ℝ} {q : Fin 19 → ℝ} (hls : ∀ i, lin i s = q i) (hρs : ρ s = (ofObsVec μ q).r₁) :
      γ s = q := _root_.funext fun i ↦ by
    dsimp only [γ]; split_ifs with h7 h8 h9
    all_goals first | ((first | subst h7 | subst h8 | subst h9); rw [hρs, hls 0, hls 1, hls 2,
      MixedObservation.r₁_def, MixedObservation.erho₁_def, ofObsVec_def]; simp) | exact hls i
  refine ⟨⟨⟨fun t : unitInterval ↦ γ t.1, hγ_cont.comp continuous_subtype_val⟩,
    hend (fun i ↦ by simp [lin]) hρ0, hend (fun i ↦ by simp [lin]) hρ1⟩, fun ⟨s, hs0, hs1⟩ ↦ ?_⟩
  rcases hp₀.1 with ⟨a0, b0, c0, d0, e0, f0, g0, h0, k0⟩
  rcases hp.1 with ⟨a1, b1, c1, d1, e1, f1, g1, h1, k1⟩
  have hlt {a b c : ℝ} (_ : a < b) (_ : a < c) : a < (1 - s) * b + s * c := by
    rcases eq_or_lt_of_le hs0 with rfl | _ <;> nlinarith
  have hgt {a b c : ℝ} (_ : b < a) (_ : c < a) : (1 - s) * b + s * c < a := by
    rcases eq_or_lt_of_le hs0 with rfl | _ <;> nlinarith
  refine ⟨⟨hlt a0 a1, hgt b0 b1, hlt c0 c1, hgt d0 d1, hlt e0 e1, hlt f0 f1, hgt g0 g1, hlt h0 h1,
    hgt k0 k1⟩, ?_⟩
  change (ofObsVec μ (γ s)).r₁ ≠ 0; rw [show (ofObsVec μ (γ s)).r₁ = ρ s by
    ext k; fin_cases k <;> simp [MixedObservation.r₁_def, MixedObservation.erho₁_def,
      ofObsVec_def, γ]]; exact hρ_ne s ⟨hs0, hs1⟩
/-- `genericDiscriminant μ` is real-analytic on `openPhysicalObsDomain ∩ nonCollisionSet μ`. -/
theorem analyticOnNhd_genericDiscriminant (μ : ℝ) :
    AnalyticOnNhd ℝ (genericDiscriminant μ) (openPhysicalObsDomain ∩ nonCollisionSet μ) := by
  intro p hp; let F := ofObsVec μ; have hr₁_ne : (F p).r₁ ≠ 0 := hp.2
  have hc k := analyticAt_coord k p
  have dot {u v} := @analyticAt_dot u v p; have cr {u v} := @analyticAt_cross u v p
  have M {g v : MixedObservation → Fin 3 → ℝ} (h : ∀ o, g o = v o)
      (hv : AnalyticAt ℝ (v ∘ F) p) : AnalyticAt ℝ (g ∘ F) p := (_root_.funext h).symm ▸ hv
  have Mℝ {g v : MixedObservation → ℝ} (h : ∀ o, g o = v o)
      (hv : AnalyticAt ℝ (v ∘ F) p) : AnalyticAt ℝ (g ∘ F) p := (_root_.funext h).symm ▸ hv
  have v3 (a b c : Fin 19) : AnalyticAt ℝ (fun q ↦ ![q a, q b, q c]) p :=
    analyticAt_pi_iff.mpr fun i ↦ by fin_cases i <;> exact hc _
  have q₁ := v3 7 8 9; have qd₁ := v3 10 11 12; have q₂ := v3 13 14 15; have qd₂ := v3 16 17 18
  rcases analyticAt_triad 0 1 p with ⟨l1, e1, n1⟩; rcases analyticAt_triad 3 4 p with ⟨l2, e2, n2⟩
  have r1e := M (·.erho₁_def) l1; have a1e := M (·.ealpha₁_def) e1; have d1e := M (·.edelta₁_def) n1
  have r2e := M (·.erho₂_def) l2; have a2e := M (·.ealpha₂_def) e2; have d2e := M (·.edelta₂_def) n2
  have a2c := (hc 5).fun_mul (Real.analyticAt_cos.fun_comp (hc 4))
  have p2e := M (fun o ↦ o.eperp₂_def.trans (perpRate_def _ _ _ _))
    ((a2c.fun_smul e2).fun_add ((hc 6).fun_smul n2))
  have r₁ := analyticAt_r₁ μ p; have D₁ := M (·.D₁_def) (cr q₁ r1e)
  have D₂ := M (·.D₂_def) (cr q₂ r2e); have W := M (·.W₁₂_def) (cr D₁ D₂)
  have N₁ := M (·.N₁_def) (cr r₁ a1e); have O₁ := M (·.O₁_def) (cr r₁ d1e)
  have P₁ := M (·.P₁_def) (cr r₁ qd₁); have G₂ := M (·.G₂_def) (cr q₂ qd₂)
  have E₂ := M (·.E₂_eq_erho₂_cross_eperp₂) (cr r2e p2e)
  have F₂ := M (·.F₂_def) (((a2c.fun_smul (cr q₂ a2e)).fun_add
    ((hc 6).fun_smul (cr q₂ d2e))).fun_add (cr r2e qd₂))
  have hmu : AnalyticAt ℝ (fun q ↦ (F q).muDivNormR₁) p := by
    have hpos : 0 < (F p).r₁ ⬝ᵥ (F p).r₁ := by
      rw [← euclidNorm_sq]; exact pow_pos ((euclidNorm_pos_iff _).mpr hr₁_ne) 2
    have hd := dot r₁ r₁
    rw [show (fun q ↦ (F q).muDivNormR₁) = fun q ↦ μ / euclidNorm (F q).r₁ from
      _root_.funext fun q ↦ MixedObservation.muDivNormR₁_def (F q)]
    refine analyticAt_const.fun_div ((analyticAt_rexp.fun_comp ((analyticAt_const
      (v := (1 / 2 : ℝ))).fun_mul ((analyticAt_log hpos).fun_comp (f := fun q ↦ (F q).r₁ ⬝ᵥ
        (F q).r₁) hd))).congr ?_) ((euclidNorm_ne_zero_iff _).mpr hr₁_ne)
    filter_upwards [hd.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)] with q hq
    rw [euclidNorm_eq_sqrt, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq, mul_comm]
  have PG := P₁.fun_sub G₂; have w := dot W W
  have q100 := Mℝ (·.Q1_100_def) (dot N₁ W); have q010 := Mℝ (·.Q1_010_def) (dot O₁ W)
  have q002 := Mℝ (·.Q1_002_def) (dot E₂ W).fun_neg
  have q001 := Mℝ (·.Q1_001_def) (dot F₂ W).fun_neg
  have q000 := Mℝ (·.Q1_000_def) (dot PG W)
  let AA (f : (Fin 19 → ℝ) → ℝ) := AnalyticAt ℝ f p; let PA f := PolyAnalyticAt f p
  have hD : AA (denomD ∘ F) := w.fun_mul q100; have rD := dot r₁ D₂
  have C0 : AA (fun _ ↦ (1 / 2 : ℝ)) := analyticAt_const; have hX := PolyAnalyticAt.X p
  have PC {c} (h : AA c) : PA (fun q ↦ C (c q)) := PolyAnalyticAt.C h
  have Q {a b c} (ha : AA a) (hb : AA b) (hc : AA c) : PA (fun q ↦ quadPoly (a q) (b q) (c q)) :=
    (((PC ha).mul hX.sq).add ((PC hb).mul hX)).add (PC hc)
  have mkH {v} (hv : AnalyticAt ℝ v p) :
      AA (fun q ↦ numH23Z (F q) (v q)) ∧ PA (fun q ↦ numH23R (F q) (v q)) :=
    ⟨((dot O₁ hv).fun_mul q100).fun_sub (q010.fun_mul (dot N₁ hv)),
      Q (((dot E₂ hv).fun_neg.fun_mul q100).fun_sub (q002.fun_mul (dot N₁ hv)))
        (((dot F₂ hv).fun_neg.fun_mul q100).fun_sub (q001.fun_mul (dot N₁ hv)))
        (((dot PG hv).fun_mul q100).fun_sub (q000.fun_mul (dot N₁ hv)))⟩
  obtain ⟨n2z, n2r⟩ := mkH (cr D₁ W); obtain ⟨n3z, n3r⟩ := mkH (cr D₂ W)
  have v1z : AnalyticAt ℝ (numV1Z ∘ F) p := ((n3z.fun_neg.fun_smul r1e).fun_add
    ((w.fun_mul q010).fun_neg.fun_smul a1e)).fun_add (hD.fun_smul d1e)
  have v2z : AnalyticAt ℝ (numV2Z ∘ F) p := n2z.fun_neg.fun_smul r2e
  have plift {v : (Fin 19 → ℝ) → Fin 3 → ℝ} (hv : AnalyticAt ℝ v p) (i : Fin 3) :
      PA (fun q ↦ liftVec (v q) i) := fun k ↦ by
    simp only [liftVec_apply, algebraMap_eq]; exact PC (analyticAt_pi_iff.mp hv i) k
  have v1r i : PA (fun q ↦ numV1R (F q) i) :=
    (((PC hD).mul (plift qd₁ i)).add (n3r.neg.mul (plift r1e i))).add
      ((Q (w.fun_mul q002) (w.fun_mul q001) (w.fun_mul q000)).neg.mul (plift a1e i))
  have v2r i : PA (fun q ↦ numV2R (F q) i) := (((PC hD).mul (plift qd₂ i)).add
    (n2r.neg.mul (plift r2e i))).add (((PC hD).mul hX).mul (plift p2e i))
  have r2r i : PA (fun q ↦ r₂RhoVec (F q) i) := fun k ↦ by
    have heq : (fun q ↦ (r₂RhoVec (F q) i).coeff k) =
        fun q ↦ (liftVec (F q).q₂ i + (X : Polynomial ℝ) * liftVec (F q).erho₂ i).coeff k :=
      _root_.funext fun q ↦ by simp [r₂RhoVec_def]
    rw [heq]; exact ((plift q₂ i).add (hX.mul (plift r2e i))) k
  have hc2 : PA (c2DotErho2Poly ∘ F) := fun k ↦ by
    have heq : (fun q ↦ (c2DotErho2Poly (F q)).coeff k) =
        fun q ↦ (C ((F q).F₂ ⬝ᵥ (F q).erho₂) * X + C ((F q).G₂ ⬝ᵥ (F q).erho₂)).coeff k :=
      _root_.funext fun q ↦ by simp [c2DotErho2Poly_def]
    dsimp only [Function.comp_apply]; rw [heq]
    exact (((PC (dot F₂ r2e)).mul hX).add (PC (dot G₂ r2e))) k
  have pdot {u v : (Fin 19 → ℝ) → Fin 3 → Polynomial ℝ} (hu : ∀ i, PA (fun q ↦ u q i))
      (hv : ∀ i, PA (fun q ↦ v q i)) : PA (fun q ↦ u q ⬝ᵥ v q) := fun k ↦ by
    convert ((((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))) k using 1
    ext q; simp [dotProduct, Fin.sum_univ_three]
  have vZ := v1z.fun_sub v2z; have vR i := (v1r i).sub (v2r i); have Dc2 := (PC hD).mul hc2
  have hA1 : PA (numA1 ∘ F) := hc2.mul (pdot r2r (plift vZ))
  have hA0 : PA (numA0 ∘ F) := (hc2.mul (pdot r2r vR)).sub (PC ((hD.fun_mul rD).fun_mul hmu))
  have hP6 : AA (numP6_20 ∘ F) := rD.fun_mul (C0.fun_mul ((dot v1z v1z).fun_sub (dot v2z v2z)))
  have hB1 : PA (numB1 ∘ F) := (Dc2.mul (PC (dot r₁ vZ))).add
    ((PC rD).mul ((pdot (plift v1z) v1r).sub (pdot (plift v2z) v2r)))
  have hB0 : PA (numB0 ∘ F) := (Dc2.mul (pdot (plift r₁) vR)).add
    ((PC rD).mul (((PC C0).mul ((pdot v1r v1r).sub (pdot v2r v2r))).sub
      (PC ((hD.fun_pow 2).fun_mul hmu))))
  have hV8 : AA (numV8 ∘ F) :=
    ((((hA1.mul hA0).mul hB1).sub ((PC hP6).mul hA0.sq)).sub (hB0.mul hA1.sq)) 8
  exact ((((rD.fun_mul (dot D₁ r2e)).fun_mul (dot r₁ d1e)).fun_mul hP6).fun_mul hV8).fun_mul
    (hA1.res hA0 2 4)
/-! #### Open-Dense Generic Locus and Main Theorems -/
/-- Open dense generic parameter locus in `\mathbb{R}^{19}` for fixed `\mu`. -/
def genericParamSet (μ : ℝ) : Set (Fin 19 → ℝ) :=
  {p ∈ openPhysicalObsDomain ∩ nonCollisionSet μ | genericDiscriminant μ p ≠ 0}
lemma genericParamSet_def (μ : ℝ) : genericParamSet μ =
    {p ∈ openPhysicalObsDomain ∩ nonCollisionSet μ | genericDiscriminant μ p ≠ 0} := by rfl
/-- `genericParamSet μ` is open in `\mathbb{R}^{19}`. -/
theorem isOpen_genericLocus (μ : ℝ) : IsOpen (genericParamSet μ) :=
  (analyticOnNhd_genericDiscriminant μ).continuousOn.isOpen_inter_preimage
    (isOpen_openPhysicalObsDomain_inter_nonCollision μ) isOpen_compl_singleton
/-- `genericParamSet μ` is contained in `physicalObsDomain`. -/
theorem genericParamSet_subset_physicalObsDomain (μ : ℝ) :
    genericParamSet μ ⊆ physicalObsDomain := fun _ ⟨⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩, _⟩, _⟩ ↦
  ⟨le_of_lt h0, h1, h2, h3, h4, le_of_lt h5, h6, h7, h8⟩
/-- Every point of `genericParamSet μ` (for `\mu > 0`) yields a physical, generic observation. -/
theorem isPhysical_and_isGeneric_of_mem_genericParamSet {μ : ℝ} (hμ : 0 < μ) {p : Fin 19 → ℝ}
    (hp : p ∈ genericParamSet μ) :
    (ofObsVec μ p).IsPhysical ∧ IsGenericObservation (ofObsVec μ p) := by
  rcases genericParamSet_subset_physicalObsDomain μ hp with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, isGenericObservation_of_genericDiscriminant_ne_zero hp.1.2 hp.2⟩
  rw [MixedObservation.isPhysical_iff, TopocentricPosition.isPhysical_iff,
    OpticalAttributable.isPhysical_iff]; exact ⟨hμ, ⟨h0, h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, hp.1.2⟩
private lemma physicalObsDomain_subset_closure_open_inter_nonCollision (μ : ℝ) :
    physicalObsDomain ⊆ closure (openPhysicalObsDomain ∩ nonCollisionSet μ) := by
  intro p hp; rw [Metric.mem_closure_iff]; intro ε hε; set p₀ := canonicalGenericVec
  have hp₀ := (cgVec_mem μ).1; set t : ℝ := min (1 / 2) (ε / (4 * (dist p₀ p + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let q : Fin 19 → ℝ := (1 - t) • p + t • p₀
  have hq_open : q ∈ openPhysicalObsDomain := by
    rcases hp with ⟨a0, b0, c0, d0, e0, f0, g0, h0, k0⟩
    rcases hp₀ with ⟨a1, b1, c1, d1, e1, f1, g1, h1, k1⟩
    rw [openPhysicalObsDomain_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  have hd_qp : dist p q < ε / 2 := by
    rw [dist_eq_norm, show p - q = t • (p - p₀) by ext i; simp [q]; ring, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm, dist_comm]
    nlinarith [div_mul_cancel₀ ε (show 4 * (dist p₀ p + 1) ≠ 0 by positivity),
      min_le_right (1 / 2) (ε / (4 * (dist p₀ p + 1))), dist_nonneg (x := p₀) (y := p)]
  by_cases hnc : q ∈ nonCollisionSet μ
  · exact ⟨q, ⟨hq_open, hnc⟩, lt_trans hd_qp (by linarith)⟩
  · have hq0 : (ofObsVec μ q).r₁ = 0 := not_not.mp hnc
    let q' : Fin 19 → ℝ := Function.update q 7 (q 7 + ε / 4)
    have hq'_nc : q' ∈ nonCollisionSet μ := by
      rw [nonCollisionSet_def, Set.mem_ofPred_eq]; intro h0
      have h1 := congr_fun h0 0; have h2 := congr_fun hq0 0
      simp only [MixedObservation.r₁_def, MixedObservation.erho₁_def, ofObsVec_def, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero, q', Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 19) ≠ 7), Function.update_of_ne (by decide :
        (1 : Fin 19) ≠ 7), Function.update_of_ne (by decide : (2 : Fin 19) ≠ 7)] at h1 h2; linarith
    have hd_qq' : dist q q' ≤ ε / 4 := (dist_pi_le_iff (by linarith)).mpr fun i ↦ by
      by_cases hi : i = 7 <;> simp [q', hi, abs_of_pos hε, le_of_lt (show 0 < ε / 4 by linarith)]
    exact ⟨q', ⟨by simpa [openPhysicalObsDomain_def, q'] using hq_open, hq'_nc⟩,
      lt_of_le_of_lt (dist_triangle p q q') (by linarith)⟩
/-- For every `\mu > 0`, `genericParamSet μ` is dense in the entire physical observation domain. -/
theorem dense_genericLocus_in_physical {μ : ℝ} (hμ : 0 < μ) :
    physicalObsDomain ⊆ closure (genericParamSet μ) := by
  refine (physicalObsDomain_subset_closure_open_inter_nonCollision μ).trans
    (closure_minimal (fun x hx ↦ ?_) isClosed_closure)
  by_contra h; rw [mem_closure_iff_nhds] at h; push Not at h; obtain ⟨V, hV, hVd⟩ := h
  have hzero : genericDiscriminant μ =ᶠ[𝓝 x] 0 := by
    filter_upwards [Filter.inter_mem hV
      ((isOpen_openPhysicalObsDomain_inter_nonCollision μ).mem_nhds hx)] with y ⟨hyV, hyU⟩
    by_contra hne; exact (Set.ext_iff.mp hVd y).mp ⟨hyV, hyU, hne⟩
  exact genericDiscriminant_canonicalWitness_ne_zero hμ
    ((analyticOnNhd_genericDiscriminant μ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_openPhysicalObsDomain_inter_nonCollision μ) hx hzero (cgVec_mem μ))
/-- Open-dense generic consistency of the full 8-equation polynomial system over `\mathbb{C}`
with `\deg \mathfrak{v} = 8` for every `\mu > 0`. -/
theorem theorem_1_generic_consistency (μ : ℝ) (hμ : 0 < μ) :
    ∃ U : Set (Fin 19 → ℝ), IsOpen U ∧ U ⊆ physicalObsDomain ∧ physicalObsDomain ⊆ closure U ∧
      ∀ p ∈ U, (ofObsVec μ p).IsPhysical ∧ (univariatePoly (ofObsVec μ p)).natDegree = 8 ∧
        ∃ x : Fin 6 → ℂ, SatisfiesFullSystem (ofObsVec μ p) x :=
  ⟨genericParamSet μ, isOpen_genericLocus μ, genericParamSet_subset_physicalObsDomain μ,
    dense_genericLocus_in_physical hμ, fun _ hp ↦ let ⟨hp', hg⟩ :=
      isPhysical_and_isGeneric_of_mem_genericParamSet hμ hp
      ⟨hp', hg.natDegree_univariatePoly, exists_complex_solution_of_isGeneric _ hg⟩⟩
/-- Open-dense existence of a finite, nonzero, leading-monomial-minimal lexicographic Gröbner
basis of `odIdeal` containing `embedPolyFin6 (univariatePoly obs)` for every `\mu > 0`. -/
theorem theorem_2_generic_groebnerBasis (μ : ℝ) (hμ : 0 < μ) :
    ∃ U : Set (Fin 19 → ℝ), IsOpen U ∧ U ⊆ physicalObsDomain ∧ physicalObsDomain ⊆ closure U ∧
      ∀ p ∈ U, (ofObsVec μ p).IsPhysical ∧ ∃ G : Set (MvPolynomial (Fin 6) ℝ),
        MonomialOrder.lex.IsGroebnerBasis G (odIdeal (ofObsVec μ p)) ∧
        G.Finite ∧
        (∀ g ∈ G, g ≠ 0) ∧
        (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ →
          ¬ MonomialOrder.lex.degree g₁ ≤ MonomialOrder.lex.degree g₂) ∧
        embedPolyFin6 (univariatePoly (ofObsVec μ p)) ∈ G :=
  ⟨genericParamSet μ, isOpen_genericLocus μ, genericParamSet_subset_physicalObsDomain μ,
    dense_genericLocus_in_physical hμ, fun _ hp ↦ let ⟨hp', hg⟩ :=
      isPhysical_and_isGeneric_of_mem_genericParamSet hμ hp
      ⟨hp', exists_groebnerBasis_of_isGeneric _ hg⟩⟩
/-- Minimal degree `8` and divisibility of `\mathfrak{v}(\rho_2)` among nonzero univariate
polynomials in `\rho_2` belonging to `odIdeal` on the open-dense generic locus `genericParamSet μ`.
-/
theorem corollary_1_minimal_degree (μ : ℝ) (hμ : 0 < μ) {p : Fin 19 → ℝ}
    (hp : p ∈ genericParamSet μ) : (ofObsVec μ p).IsPhysical ∧
      embedPolyFin6 (univariatePoly (ofObsVec μ p)) ∈ odIdeal (ofObsVec μ p) ∧
      (univariatePoly (ofObsVec μ p)).natDegree = 8 ∧
      ∀ u : Polynomial ℝ, u ≠ 0 → embedPolyFin6 u ∈ odIdeal (ofObsVec μ p) →
        univariatePoly (ofObsVec μ p) ∣ u ∧
          (univariatePoly (ofObsVec μ p)).natDegree ≤ u.natDegree :=
  let ⟨hp', hg⟩ := isPhysical_and_isGeneric_of_mem_genericParamSet hμ hp
  ⟨hp', univariatePoly_min_degree_of_isGeneric _ hg⟩
end WitnessAndGenericLocus
end
end Papers.arxiv_2312_14764
