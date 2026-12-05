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

public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Papers.arxiv_2312_14764.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.Elimination
public import TauCeti.RingTheory.MvPolynomial.MonomialOrder

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic Elimination and Gröbner Basis Engine

Bivariate linear-quadratic elimination, 6-variable triangular linear lifting for minimal and
reduced lexicographic Gröbner bases, and complex root lifting supporting the orbit determination
theory of Scantamburlo, Gronchi, and Baù (`arXiv:2312.14764v1`).

## Main declarations

- `embed26`, `embedPolyFin2`, `embedPolyFin6`: embeddings between `Polynomial K`,
  `MvPolynomial (Fin 2) K` (`\zeta_1 \succ \rho_2`), and `MvPolynomial (Fin 6) K`.
- `degree_embedPolyFin2`, `degree_embedPolyFin6`, `degree_X_zero_add_embedPolyFin2`,
  `exists_embedPolyFin2_of_degree_zero_eq_zero`: lex degree helpers on `Fin 2` and `Fin 6`.
- `linQuad_v_mem_span`, `linQuad_isCoprime_a1_v`, `linQuad_v_dvd_of_mem_span`,
  `linQuad_comap_eq_span_v`, `linQuad_exists_groebnerBasis`,
  `linQuad_exists_isMinimalGroebnerBasis`, `linQuad_min_degree`.
- `triangular_degree_L`, `triangular_leadingCoeff_L`, `triangular_comap_eq`,
  `triangular_isGroebnerBasis`, `triangular_isGroebnerBasis_minimal`,
  `triangular_isMinimalGroebnerBasis`, `triangular_comap_rho2_eq`,
  `mem_isReducedGroebnerBasis_univariate_of_comap_eq`,
  `natDegree_le_of_mem_minimal_groebnerBasis`.
- `linQuad_root_a1_ne_zero`, `linQuad_solution_iff`, `linQuad_complex_root_a1_ne_zero`,
  `linQuad_complex_solution_iff`, `linQuad_exists_complex_solution`.

## Source correspondence

Corresponds to `OD_mixed.tex` (`arXiv:2312.14764v1`):
- Sec. 4.4 (`OD_mixed.tex:670-694`, Theorem 1): `linQuad_v_mem_span`, `linQuad_root_a1_ne_zero`,
  `linQuad_solution_iff`, `linQuad_complex_root_a1_ne_zero`, `linQuad_complex_solution_iff`,
  `linQuad_exists_complex_solution`.
- Sec. 5 (`s:groebner`, `OD_mixed.tex:721-788`, Theorem 2 and Corollary 1):
  `linQuad_comap_eq_span_v`, `linQuad_exists_groebnerBasis`,
  `linQuad_exists_isMinimalGroebnerBasis`, `linQuad_min_degree`, `triangular_comap_eq`,
  `triangular_isGroebnerBasis`, `triangular_isGroebnerBasis_minimal`,
  `triangular_isMinimalGroebnerBasis`, `triangular_comap_rho2_eq`,
  `mem_isReducedGroebnerBasis_univariate_of_comap_eq`,
  `natDegree_le_of_mem_minimal_groebnerBasis`.

-/

namespace Papers.arxiv_2312_14764

open MvPolynomial
open scoped MonomialOrder

public section

/-! ### Part 1: Variable Embeddings and Lexicographic Degree Helpers -/

/-- Embedding of `(\zeta_1, \rho_2)` (`Fin 2`) into the six unknowns (`Fin 6`). -/
def embed26 : Fin 2 → Fin 6 := ![varZeta1, varRho2]

lemma embed26_def : embed26 = ![varZeta1, varRho2] := by rfl
@[simp] lemma embed26_zero : embed26 0 = varZeta1 := by rfl
@[simp] lemma embed26_one : embed26 1 = varRho2 := by rfl

lemma strictMono_embed26 : StrictMono embed26 := by rw [embed26_def]; decide
lemma injective_embed26 : Function.Injective embed26 := strictMono_embed26.injective

lemma range_embed26 : Set.range embed26 = {varZeta1, varRho2} := by
  ext j; rw [embed26_def]
  refine ⟨?_, by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  rintro ⟨i, rfl⟩; fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma isUpperSet_range_embed26 : IsUpperSet (Set.range embed26) := by
  rw [range_embed26]
  rintro a b hab (rfl | rfl) <;> fin_cases b <;>
    first | exact absurd hab (by decide) | exact Or.inl rfl | exact Or.inr rfl

/-- Embedding `K[\rho_2] →ₐ[K] K[\zeta_1, \rho_2]` mapping `X` to `X 1`. -/
noncomputable def embedPolyFin2 {K : Type*} [CommSemiring K] :
    Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
  Polynomial.aeval (X 1)

lemma embedPolyFin2_def {K : Type*} [CommSemiring K] :
    embedPolyFin2 (K := K) = Polynomial.aeval (X 1) := by rfl
@[simp] lemma embedPolyFin2_X {K : Type*} [CommSemiring K] :
    embedPolyFin2 (K := K) Polynomial.X = X 1 := by simp [embedPolyFin2_def]
@[simp] lemma embedPolyFin2_C {K : Type*} [CommSemiring K] (c : K) :
    embedPolyFin2 (Polynomial.C c) = C c := by simp [embedPolyFin2_def]

lemma embedPolyFin2_injective {K : Type*} [CommSemiring K] :
    Function.Injective (embedPolyFin2 (K := K)) := by
  let ret : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval (fun _ : Fin 2 ↦ Polynomial.X)
  have hc : ret.comp (embedPolyFin2 (K := K)) = AlgHom.id K (Polynomial K) :=
    Polynomial.algHom_ext (by simp [ret, embedPolyFin2_def])
  exact Function.LeftInverse.injective (g := ret) fun p ↦ AlgHom.congr_fun hc p

@[simp] lemma aeval_embedPolyFin2 {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
    (x : Fin 2 → L) (p : Polynomial K) :
    aeval x (embedPolyFin2 p) = Polynomial.aeval (x 1) p :=
  have h : (aeval x).comp (embedPolyFin2 (K := K)) = Polynomial.aeval (x 1) :=
    Polynomial.algHom_ext (by simp [embedPolyFin2_def])
  AlgHom.congr_fun h p

/-- Embedding `K[\rho_2] →ₐ[K] K[x_0, \dots, x_5]` mapping `X` to `X varRho2`. -/
noncomputable def embedPolyFin6 {K : Type*} [CommSemiring K] :
    Polynomial K →ₐ[K] MvPolynomial (Fin 6) K :=
  Polynomial.aeval (X varRho2)

lemma embedPolyFin6_def {K : Type*} [CommSemiring K] :
    embedPolyFin6 (K := K) = Polynomial.aeval (X varRho2) := by rfl
@[simp] lemma embedPolyFin6_X {K : Type*} [CommSemiring K] :
    embedPolyFin6 (K := K) Polynomial.X = X varRho2 := by simp [embedPolyFin6_def]
@[simp] lemma embedPolyFin6_C {K : Type*} [CommSemiring K] (c : K) :
    embedPolyFin6 (Polynomial.C c) = C c := by simp [embedPolyFin6_def]

lemma rename_embed26_comp_embedPolyFin2 {K : Type*} [CommSemiring K] :
    (rename embed26).comp (embedPolyFin2 (K := K)) = embedPolyFin6 :=
  Polynomial.algHom_ext (by simp [embedPolyFin2_def, embedPolyFin6_def, embed26_def])

@[simp] lemma rename_embed26_embedPolyFin2 {K : Type*} [CommSemiring K] (p : Polynomial K) :
    rename embed26 (embedPolyFin2 p) = embedPolyFin6 p :=
  AlgHom.congr_fun rename_embed26_comp_embedPolyFin2 p

lemma embedPolyFin6_injective {K : Type*} [CommSemiring K] :
    Function.Injective (embedPolyFin6 (K := K)) := by
  have h : (embedPolyFin6 (K := K) : Polynomial K → MvPolynomial (Fin 6) K) =
      rename embed26 ∘ embedPolyFin2 := funext fun p ↦ (rename_embed26_embedPolyFin2 p).symm
  exact h ▸ (rename_injective embed26 injective_embed26).comp embedPolyFin2_injective

@[simp] lemma aeval_embedPolyFin6 {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
    (x : Fin 6 → L) (p : Polynomial K) :
    aeval x (embedPolyFin6 p) = Polynomial.aeval (x varRho2) p :=
  have h : (aeval x).comp (embedPolyFin6 (K := K)) = Polynomial.aeval (x varRho2) :=
    Polynomial.algHom_ext (by simp [embedPolyFin6_def])
  AlgHom.congr_fun h p

private lemma embedPolyFin2_monomial {K : Type*} [CommSemiring K] (n : ℕ) (c : K) :
    embedPolyFin2 (Polynomial.monomial n c) = monomial (Finsupp.single 1 n) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, embedPolyFin2_C, embedPolyFin2_X,
    X_pow_eq_monomial, C_mul_monomial, mul_one]

/-- Coefficient formula for `embedPolyFin2 p`: supported on exponents with `d 0 = 0`. -/
lemma coeff_embedPolyFin2 {K : Type*} [CommSemiring K] (p : Polynomial K) (d : Fin 2 →₀ ℕ) :
    (embedPolyFin2 p).coeff d = if d 0 = 0 then p.coeff (d 1) else 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n c =>
    rw [embedPolyFin2_monomial, coeff_monomial, Polynomial.coeff_monomial]
    by_cases h0 : d 0 = 0
    · have hd : Finsupp.single (1 : Fin 2) n = d ↔ n = d 1 :=
        ⟨fun h ↦ by simp [← h], fun h ↦ by ext i; fin_cases i <;> simp [h0, h]⟩
      simp [h0, hd, Finsupp.single_apply]
    · have hne : Finsupp.single (1 : Fin 2) n ≠ d := fun h ↦ h0 (by simp [← h])
      simp [h0, hne]

/-- The lexicographic leading exponent of `embedPolyFin2 p` is `Finsupp.single 1 p.natDegree`. -/
lemma degree_embedPolyFin2 {K : Type*} [CommSemiring K] (p : Polynomial K) :
    MonomialOrder.lex.degree (embedPolyFin2 p) = Finsupp.single 1 p.natDegree := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine MonomialOrder.lex.toSyn.injective (le_antisymm ?_ ?_)
  · refine MonomialOrder.lex.degree_le_iff.2 fun d hd ↦ ?_
    rw [mem_support_iff, coeff_embedPolyFin2] at hd
    split_ifs at hd with h0
    · refine MonomialOrder.lex.toSyn_monotone fun i ↦ ?_
      fin_cases i
      · simp [h0]
      · simpa using Polynomial.le_natDegree_of_ne_zero hd
    · exact absurd rfl hd
  · refine MonomialOrder.lex.le_degree ?_
    rw [mem_support_iff, coeff_embedPolyFin2]; simp [Polynomial.leadingCoeff_ne_zero.2 hp]

/-- The lexicographic leading coefficient of `embedPolyFin2 p` is `p.leadingCoeff`. -/
lemma leadingCoeff_embedPolyFin2 {K : Type*} [CommSemiring K] (p : Polynomial K) :
    MonomialOrder.lex.leadingCoeff (embedPolyFin2 p) = p.leadingCoeff := by
  rw [MonomialOrder.leadingCoeff, degree_embedPolyFin2, coeff_embedPolyFin2]
  have h0 : (Finsupp.single (1 : Fin 2) p.natDegree) 0 = 0 := by simp
  have h1 : (Finsupp.single (1 : Fin 2) p.natDegree) 1 = p.natDegree := by simp
  simp only [h0, ↓reduceIte, h1]; rfl

private lemma degree_embedPolyFin2_lt_X_zero {K : Type*} [CommSemiring K] [Nontrivial K]
    (r : Polynomial K) :
    MonomialOrder.lex.degree (embedPolyFin2 r) ≺[MonomialOrder.lex]
      MonomialOrder.lex.degree (X 0 : MvPolynomial (Fin 2) K) := by
  rw [degree_embedPolyFin2, MonomialOrder.degree_X, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩

/-- In `Fin 2` lex order (`0 ≻ 1`), `X 0 + embedPolyFin2 r` has leading exponent `X 0`. -/
lemma degree_X_zero_add_embedPolyFin2 {K : Type*} [CommSemiring K] [Nontrivial K]
    (r : Polynomial K) :
    MonomialOrder.lex.degree ((X 0 : MvPolynomial (Fin 2) K) + embedPolyFin2 r) =
      Finsupp.single 0 1 := by
  rw [MonomialOrder.degree_add_of_lt (degree_embedPolyFin2_lt_X_zero r), MonomialOrder.degree_X]

/-- In `Fin 2` lex order (`0 ≻ 1`), `X 0 + embedPolyFin2 r` has leading coefficient `1`. -/
lemma leadingCoeff_X_zero_add_embedPolyFin2 {K : Type*} [CommSemiring K] [Nontrivial K]
    (r : Polynomial K) :
    MonomialOrder.lex.leadingCoeff ((X 0 : MvPolynomial (Fin 2) K) + embedPolyFin2 r) = 1 := by
  rw [MonomialOrder.leadingCoeff_add_of_lt (degree_embedPolyFin2_lt_X_zero r),
    MonomialOrder.leadingCoeff_X]

/-- A bivariate polynomial whose lex leading exponent has zero `X 0`-component lies in the
range of `embedPolyFin2`, with `natDegree` equal to `(lex.degree p) 1`. -/
lemma exists_embedPolyFin2_of_degree_zero_eq_zero {K : Type*} [CommSemiring K]
    {p : MvPolynomial (Fin 2) K} (hp : (MonomialOrder.lex.degree p) 0 = 0) :
    ∃ u : Polynomial K, p = embedPolyFin2 u ∧ u.natDegree = (MonomialOrder.lex.degree p) 1 := by
  classical
  have hup : IsUpperSet ({(1 : Fin 2)} : Set (Fin 2)) := fun a b hab ha ↦ by
    fin_cases a <;> fin_cases b <;> simp at ha hab ⊢
  have hdeg_supp : ↑(MonomialOrder.lex.degree p).support ⊆ ({(1 : Fin 2)} : Set (Fin 2)) := by
    intro i hi; fin_cases i
    · exact absurd hp (Finsupp.mem_support_iff.1 hi)
    · rfl
  have hsupp0 : ∀ d ∈ p.support, d 0 = 0 := fun d hd ↦ by
    have hsub := MonomialOrder.coe_support_subset_of_lex_le hup (MonomialOrder.lex.le_degree hd)
      hdeg_supp
    by_contra hne; simpa using hsub (Finsupp.mem_support_iff.2 hne)
  let u : Polynomial K := aeval ![0, Polynomial.X] p
  have hterm : ∀ d ∈ p.support,
      embedPolyFin2 (aeval ![0, Polynomial.X] (monomial d (p.coeff d))) =
        monomial d (p.coeff d) := fun d hd ↦ by
    have hd_eq : d = Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp [hsupp0 d hd]
    rw [hd_eq, aeval_monomial]
    simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.algebraMap_eq]
    rw [Polynomial.C_mul_X_pow_eq_monomial, embedPolyFin2_monomial]
  have hu : embedPolyFin2 u = p := by
    dsimp only [u]; conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, Finset.sum_congr rfl hterm, ← p.as_sum]
  exact ⟨u, hu.symm, by
    simpa [hu] using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) (degree_embedPolyFin2 u)).symm⟩

/-! ### Part 2: Bivariate Linear-Quadratic Elimination Ideal & Gröbner Basis -/

section BivariateLinQuad

variable {K : Type*}

/-- The resultant `\mathfrak{v} = a_1 a_0 b_1 - c a_0^2 - b_0 a_1^2` lies in
`\langle a_1 \zeta_1 + a_0, c \zeta_1^2 + b_1 \zeta_1 + b_0 \rangle`. -/
theorem linQuad_v_mem_span [CommRing K] (a₁ a₀ b₁ b₀ : Polynomial K) (c : K) :
    embedPolyFin2 (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) ∈
      Ideal.span ({embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀,
        C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀} :
        Set (MvPolynomial (Fin 2) K)) := by
  set f₁ : MvPolynomial (Fin 2) K := embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀
  set f₂ : MvPolynomial (Fin 2) K := C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀
  have hid : embedPolyFin2 (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) =
      (C c * embedPolyFin2 a₁ * X 0 + embedPolyFin2 (a₁ * b₁ - Polynomial.C c * a₀)) * f₁ -
        embedPolyFin2 (a₁ ^ 2) * f₂ := by
    simp only [f₁, f₂, map_sub, map_mul, map_pow, embedPolyFin2_C]; ring
  rw [hid]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- When `c ≠ 0` and `IsCoprime a₁ a₀`, `a₁` is coprime to `\mathfrak{v}`. -/
theorem linQuad_isCoprime_a1_v [Field K] {a₁ a₀ : Polynomial K} (b₁ b₀ : Polynomial K) {c : K}
    (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀) :
    IsCoprime a₁ (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) := by
  obtain ⟨u, w, huw⟩ := hcop.pow_right (n := 2)
  refine ⟨u + w * Polynomial.C c⁻¹ * (a₀ * b₁ - b₀ * a₁), -w * Polynomial.C c⁻¹, ?_⟩
  have hcinv : Polynomial.C c⁻¹ * Polynomial.C c = (1 : Polynomial K) := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  linear_combination huw + w * a₀ ^ 2 * hcinv

/-- Every univariate polynomial in `\rho_2` in the bivariate linear-quadratic ideal is
divisible by `\mathfrak{v} = a_1 a_0 b_1 - c a_0^2 - b_0 a_1^2`. -/
theorem linQuad_v_dvd_of_mem_span [Field K] {a₁ a₀ b₁ b₀ g : Polynomial K} {c : K}
    (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀)
    (hg : embedPolyFin2 g ∈
      Ideal.span ({embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀,
        C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀} :
        Set (MvPolynomial (Fin 2) K))) :
    a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2 ∣ g := by
  set v : Polynomial K := a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · have huc : IsUnit (-Polynomial.C c) := by
      rw [← map_neg]; exact (neg_ne_zero.2 hc).isUnit.map Polynomial.C
    simpa [v] using (huc.mul ((isCoprime_zero_left.1 hcop).pow 2)).dvd
  · let F := FractionRing (Polynomial K)
    let ι : Polynomial K →+* F := algebraMap (Polynomial K) F
    have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial K) F
    have hιa₁ : ι a₁ ≠ 0 := fun h ↦ ha₁ (hι_inj (h.trans (map_zero ι).symm))
    let φ : MvPolynomial (Fin 2) K →+* F :=
      eval₂Hom (ι.comp Polynomial.C) ![-(ι a₀) / ι a₁, ι Polynomial.X]
    have hcomp : φ.comp (embedPolyFin2 (K := K)).toRingHom = ι :=
      Polynomial.ringHom_ext' (by ext k; simp [φ, embedPolyFin2_def])
        (by simp [φ, embedPolyFin2_def])
    have hφ_embed : ∀ p : Polynomial K, φ (embedPolyFin2 p) = ι p := RingHom.congr_fun hcomp
    have hφX0 : φ (X 0) = -(ι a₀) / ι a₁ := by simp [φ]
    have hφX1 : φ (X 1) = ι Polynomial.X := by simp [φ]
    have hφ_f₁ : φ (embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀) = 0 := by
      rw [map_add, map_mul, hφ_embed, hφ_embed, hφX0]; field_simp [hιa₁]; ring
    have hφ_f₂ : φ (C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀) =
        -(ι v) / (ι a₁) ^ 2 := by
      rw [map_add, map_add, map_mul, map_pow, map_mul, hφ_embed, hφ_embed, hφX0]
      simp only [φ, eval₂Hom_C, RingHom.comp_apply, v, map_sub, map_mul, map_pow]
      field_simp [hιa₁]; ring
    have hdenom : ∀ P : MvPolynomial (Fin 2) K,
        ∃ (n : ℕ) (q : Polynomial K), (ι a₁) ^ n * φ P = ι q := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C k => exact ⟨0, Polynomial.C k, by simp [φ]⟩
      | add P₁ P₂ h₁ h₂ =>
        rcases h₁ with ⟨n₁, q₁, hq₁⟩; rcases h₂ with ⟨n₂, q₂, hq₂⟩
        refine ⟨n₁ + n₂, a₁ ^ n₂ * q₁ + a₁ ^ n₁ * q₂, ?_⟩
        rw [map_add, pow_add]; simp only [map_add, map_mul, map_pow]
        linear_combination (ι a₁) ^ n₂ * hq₁ + (ι a₁) ^ n₁ * hq₂
      | mul_X P i hP =>
        rcases hP with ⟨n, q, hq⟩; fin_cases i
        · refine ⟨n + 1, -(q * a₀), ?_⟩
          rw [map_mul, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hφX0]
          have h1 : (ι a₁) ^ (n + 1) * (φ P * (-(ι a₀) / ι a₁)) =
              ((ι a₁) ^ n * φ P) * -(ι a₀) := by rw [pow_succ]; field_simp [hιa₁]
          rw [h1, hq, map_neg, map_mul]; ring
        · refine ⟨n, q * Polynomial.X, ?_⟩
          rw [map_mul, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hφX1, ← mul_assoc, hq, map_mul]
    obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 hg
    obtain ⟨n, q, hq⟩ := hdenom B
    have hφ_eq : ι g = φ B * (-(ι v) / (ι a₁) ^ 2) := by
      have h := congrArg φ hAB.symm
      rwa [hφ_embed, map_add, map_mul, map_mul, hφ_f₁, hφ_f₂, mul_zero, zero_add] at h
    have hmul : ι (a₁ ^ (n + 2) * g) = ι (-q * v) := by
      rw [map_mul, map_pow, hφ_eq]
      have h1 : (ι a₁) ^ (n + 2) * (φ B * (-(ι v) / (ι a₁) ^ 2)) =
          ((ι a₁) ^ n * φ B) * -(ι v) := by rw [pow_add]; field_simp [hιa₁]
      rw [h1, hq]; simp
    exact ((linQuad_isCoprime_a1_v b₁ b₀ hc hcop).pow_left (m := n + 2)).symm.dvd_of_dvd_mul_left
      ⟨-q, by rw [hι_inj hmul, mul_comm]⟩

/-- The univariate elimination ideal of `\langle f_1, f_2 \rangle` in `K[\rho_2]` is
`\langle \mathfrak{v} \rangle`. -/
theorem linQuad_comap_eq_span_v [Field K] {a₁ a₀ : Polynomial K} (b₁ b₀ : Polynomial K) {c : K}
    (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀) :
    (Ideal.span ({embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀,
      C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀} :
      Set (MvPolynomial (Fin 2) K))).comap embedPolyFin2.toRingHom =
      Ideal.span {a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2} := by
  ext g
  simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton]
  refine ⟨fun hg ↦ linQuad_v_dvd_of_mem_span hc hcop hg, fun ⟨q, hq⟩ ↦ ?_⟩
  rw [hq, map_mul]
  exact Ideal.mul_mem_right _ _ (linQuad_v_mem_span a₁ a₀ b₁ b₀ c)

/-- Under `c ≠ 0`, `IsCoprime a₁ a₀`, and `0 < \deg \mathfrak{v}`, the bivariate linear-quadratic
ideal admits a finite, nonzero, leading-monomial-minimal lex Gröbner basis (`\zeta_1 \succ \rho_2`)
containing `\mathfrak{v}(\rho_2)`. -/
theorem linQuad_exists_groebnerBasis [Field K] {a₁ a₀ : Polynomial K} (b₁ b₀ : Polynomial K)
    {c : K} (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀)
    (hv : 0 < (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2).natDegree) :
    ∃ G' : Set (MvPolynomial (Fin 2) K),
      MonomialOrder.lex.IsGroebnerBasis G'
        (Ideal.span ({embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀,
          C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀} :
          Set (MvPolynomial (Fin 2) K))) ∧
      G'.Finite ∧
      (∀ g ∈ G', g ≠ 0) ∧
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ →
        ¬ MonomialOrder.lex.degree g₁ ≤ MonomialOrder.lex.degree g₂) ∧
      embedPolyFin2 (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) ∈ G' := by
  set f₁ : MvPolynomial (Fin 2) K := embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀
  set f₂ : MvPolynomial (Fin 2) K := C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀
  set v : Polynomial K := a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2
  set I' : Ideal (MvPolynomial (Fin 2) K) := Ideal.span ({f₁, f₂} : Set (MvPolynomial (Fin 2) K))
  have hv0 : v ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hv
  obtain ⟨s, t, hst⟩ := linQuad_isCoprime_a1_v b₁ b₀ hc hcop
  let g₁ : MvPolynomial (Fin 2) K := X 0 + embedPolyFin2 (s * a₀)
  have hg₁0 : g₁ ≠ 0 := fun h ↦ zero_ne_one <| by
    have hlc := leadingCoeff_X_zero_add_embedPolyFin2 (s * a₀)
    change MonomialOrder.lex.leadingCoeff g₁ = 1 at hlc
    rwa [h, MonomialOrder.leadingCoeff_zero] at hlc
  have hv_emb0 : embedPolyFin2 v ≠ 0 :=
    fun h ↦ hv0 (embedPolyFin2_injective (h.trans (map_zero _).symm))
  have hv_mem : embedPolyFin2 v ∈ I' := linQuad_v_mem_span a₁ a₀ b₁ b₀ c
  have hg₁_mem : g₁ ∈ I' := by
    have h1 : embedPolyFin2 s * embedPolyFin2 a₁ + embedPolyFin2 t * embedPolyFin2 v = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hst, map_one]
    have heq : g₁ = embedPolyFin2 s * f₁ + (embedPolyFin2 t * X 0) * embedPolyFin2 v := by
      simp only [g₁, f₁, map_mul]; linear_combination -X 0 * h1
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ hv_mem)
  have hgb : MonomialOrder.lex.IsGroebnerBasis ({g₁, embedPolyFin2 v} : Set _) I' := by
    rw [MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun g _ hg0 ↦ (MonomialOrder.lex.leadingCoeff_ne_zero_iff.2 hg0).isUnit)]
    refine ⟨by rintro p (rfl | rfl); exacts [hg₁_mem, hv_mem], fun p hp hp0 ↦ ?_⟩
    by_cases h0 : (MonomialOrder.lex.degree p) 0 = 0
    · obtain ⟨u, rfl, _⟩ := exists_embedPolyFin2_of_degree_zero_eq_zero h0
      have hu0 : u ≠ 0 := fun h ↦ hp0 (by simp [h])
      have hvdvd : v ∣ u := linQuad_v_dvd_of_mem_span hc hcop hp
      refine ⟨embedPolyFin2 v, Set.mem_insert_of_mem _ rfl, hv_emb0, ?_⟩
      rw [degree_embedPolyFin2, degree_embedPolyFin2]; intro i; fin_cases i
      · simp
      · simpa using Polynomial.natDegree_le_of_dvd hvdvd hu0
    · refine ⟨g₁, Set.mem_insert _ _, hg₁0, ?_⟩
      rw [degree_X_zero_add_embedPolyFin2]
      exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
  have hdeg_g₁ : MonomialOrder.lex.degree g₁ = Finsupp.single 0 1 :=
    degree_X_zero_add_embedPolyFin2 (s * a₀)
  have hdeg_v : MonomialOrder.lex.degree (embedPolyFin2 v) = Finsupp.single 1 v.natDegree :=
    degree_embedPolyFin2 v
  refine ⟨{g₁, embedPolyFin2 v}, hgb, Set.toFinite _, ?_, ?_, Set.mem_insert_of_mem _ rfl⟩
  · rintro g (rfl | rfl); exacts [hg₁0, hv_emb0]
  · rintro a (rfl | rfl) b (rfl | rfl) hne hle
    · exact hne rfl
    · have := hle 0; rw [hdeg_g₁, hdeg_v] at this; simp at this
    · have h1 := hle 1
      rw [hdeg_v, hdeg_g₁, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
      exact absurd (Nat.le_zero.1 h1) hv.ne'
    · exact hne rfl

/-- Under `c ≠ 0`, `IsCoprime a₁ a₀`, and `0 < \deg \mathfrak{v}`, the bivariate linear-quadratic
ideal admits a monic minimal lex Gröbner basis (`MonomialOrder.IsMinimalGroebnerBasis`) containing
the monic normalization of `\mathfrak{v}(\rho_2)`. -/
theorem linQuad_exists_isMinimalGroebnerBasis [Field K] {a₁ a₀ : Polynomial K}
    (b₁ b₀ : Polynomial K) {c : K} (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀)
    (hv : 0 < (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2).natDegree) :
    let v : Polynomial K := a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2
    ∃ G' : Set (MvPolynomial (Fin 2) K),
      MonomialOrder.lex.IsMinimalGroebnerBasis G'
        (Ideal.span ({embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀,
          C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀} :
          Set (MvPolynomial (Fin 2) K))) ∧
      embedPolyFin2 (Polynomial.C v.leadingCoeff⁻¹ * v) ∈ G' := by
  intro v
  set f₁ : MvPolynomial (Fin 2) K := embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀
  set f₂ : MvPolynomial (Fin 2) K := C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀
  set I' : Ideal (MvPolynomial (Fin 2) K) := Ideal.span ({f₁, f₂} : Set (MvPolynomial (Fin 2) K))
  set vm : Polynomial K := Polynomial.C v.leadingCoeff⁻¹ * v
  have hv0 : v ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hv
  have hlc0 : v.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hv0
  have hvm_deg : vm.natDegree = v.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc0)]
  have hvm_lc : vm.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc0]
  have hvm0 : vm ≠ 0 := fun h ↦ hv0 (by
    have h0 := congrArg (Polynomial.C v.leadingCoeff * ·) h
    simp only [vm, mul_zero, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc0, map_one, one_mul] at h0
    exact h0)
  obtain ⟨s, t, hst⟩ := linQuad_isCoprime_a1_v b₁ b₀ hc hcop
  let g₁ : MvPolynomial (Fin 2) K := X 0 + embedPolyFin2 (s * a₀)
  have hg₁_lc : MonomialOrder.lex.leadingCoeff g₁ = 1 := leadingCoeff_X_zero_add_embedPolyFin2 _
  have hg₁0 : g₁ ≠ 0 := fun h ↦ zero_ne_one <| by
    rwa [h, MonomialOrder.leadingCoeff_zero] at hg₁_lc
  have hvm_emb0 : embedPolyFin2 vm ≠ 0 :=
    fun h ↦ hvm0 (embedPolyFin2_injective (h.trans (map_zero _).symm))
  have hv_mem : embedPolyFin2 v ∈ I' := linQuad_v_mem_span a₁ a₀ b₁ b₀ c
  have hvm_mem : embedPolyFin2 vm ∈ I' := by
    rw [show embedPolyFin2 vm = C v.leadingCoeff⁻¹ * embedPolyFin2 v by simp [vm]]
    exact Ideal.mul_mem_left _ _ hv_mem
  have hg₁_mem : g₁ ∈ I' := by
    have h1 : embedPolyFin2 s * embedPolyFin2 a₁ + embedPolyFin2 t * embedPolyFin2 v = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hst, map_one]
    have heq : g₁ = embedPolyFin2 s * f₁ + (embedPolyFin2 t * X 0) * embedPolyFin2 v := by
      simp only [g₁, f₁, map_mul]; linear_combination -X 0 * h1
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ hv_mem)
  have hdeg_g₁ : MonomialOrder.lex.degree g₁ = Finsupp.single 0 1 :=
    degree_X_zero_add_embedPolyFin2 (s * a₀)
  have hdeg_vm : MonomialOrder.lex.degree (embedPolyFin2 vm) = Finsupp.single 1 v.natDegree := by
    rw [degree_embedPolyFin2, hvm_deg]
  refine ⟨{g₁, embedPolyFin2 vm}, ⟨?_, ?_, ?_⟩, Set.mem_insert_of_mem _ rfl⟩
  · rw [MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun g _ hg0 ↦ (MonomialOrder.lex.leadingCoeff_ne_zero_iff.2 hg0).isUnit)]
    refine ⟨by rintro p (rfl | rfl); exacts [hg₁_mem, hvm_mem], fun p hp hp0 ↦ ?_⟩
    by_cases h0 : (MonomialOrder.lex.degree p) 0 = 0
    · obtain ⟨u, rfl, _⟩ := exists_embedPolyFin2_of_degree_zero_eq_zero h0
      have hu0 : u ≠ 0 := fun h ↦ hp0 (by simp [h])
      have hvdvd : v ∣ u := linQuad_v_dvd_of_mem_span hc hcop hp
      refine ⟨embedPolyFin2 vm, Set.mem_insert_of_mem _ rfl, hvm_emb0, ?_⟩
      rw [hdeg_vm, degree_embedPolyFin2]; intro i; fin_cases i
      · simp
      · simpa using Polynomial.natDegree_le_of_dvd hvdvd hu0
    · refine ⟨g₁, Set.mem_insert _ _, hg₁0, ?_⟩
      rw [hdeg_g₁]
      exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
  · rintro g (rfl | rfl)
    · exact ⟨hg₁0, hg₁_lc⟩
    · exact ⟨hvm_emb0, by rw [leadingCoeff_embedPolyFin2, hvm_lc]⟩
  · rintro a (rfl | rfl) b (rfl | rfl) hne hle
    · exact hne rfl
    · have h1 := hle 1
      rw [hdeg_vm, hdeg_g₁, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
      exact absurd (Nat.le_zero.1 h1) hv.ne'
    · have h0 := hle 0; rw [hdeg_g₁, hdeg_vm] at h0; simp at h0
    · exact hne rfl

/-- Every nonzero univariate polynomial in `\rho_2` in the bivariate linear-quadratic ideal
has degree at least `\deg \mathfrak{v}`. -/
theorem linQuad_min_degree [Field K] {a₁ a₀ b₁ b₀ g : Polynomial K} {c : K}
    (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀) (hg0 : g ≠ 0)
    (hg : embedPolyFin2 g ∈
      Ideal.span ({embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀,
        C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀} :
        Set (MvPolynomial (Fin 2) K))) :
    (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2).natDegree ≤ g.natDegree :=
  Polynomial.natDegree_le_of_dvd (linQuad_v_dvd_of_mem_span hc hcop hg) hg0

end BivariateLinQuad

/-! ### Part 3: Triangular Linear Elimination Lifting on `Fin 6` -/

section TriangularLifting

variable {K : Type*}

private lemma lex_le_iff_mapDomain_embed26 (a b : Fin 2 →₀ ℕ) :
    a ≼[MonomialOrder.lex] b ↔
      a.mapDomain embed26 ≼[MonomialOrder.lex] b.mapDomain embed26 := by
  simp only [MonomialOrder.lex_le_iff,
    Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff strictMono_embed26]

/-- The lexicographic leading exponent of `embedPolyFin6 p` is
`Finsupp.single varRho2 p.natDegree`. -/
lemma degree_embedPolyFin6 [CommSemiring K] (p : Polynomial K) :
    MonomialOrder.lex.degree (embedPolyFin6 p) = Finsupp.single varRho2 p.natDegree := by
  rw [← rename_embed26_embedPolyFin2, MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26,
    degree_embedPolyFin2, Finsupp.mapDomain_single, embed26_one]

/-- The lexicographic leading coefficient of `embedPolyFin6 p` is `p.leadingCoeff`. -/
lemma leadingCoeff_embedPolyFin6 [CommSemiring K] (p : Polynomial K) :
    MonomialOrder.lex.leadingCoeff (embedPolyFin6 p) = p.leadingCoeff := by
  rw [← rename_embed26_embedPolyFin2,
    MonomialOrder.leadingCoeff_rename lex_le_iff_mapDomain_embed26, leadingCoeff_embedPolyFin2]

private lemma degree_rename_embed26_lt_X [CommSemiring K] [Nontrivial K]
    (q : MvPolynomial (Fin 2) K) (i : Fin 4) :
    MonomialOrder.lex.degree (rename embed26 q) ≺[MonomialOrder.lex]
      MonomialOrder.lex.degree (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) := by
  rw [MonomialOrder.degree_X, MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26,
    MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  simp only [ofLex_toLex]
  have hnotmem : ∀ j : Fin 6, j.1 < 4 → j ∉ Set.range embed26 := fun j hj ↦ by
    rw [range_embed26]; rintro (rfl | rfl) <;> exact absurd hj (by decide)
  refine ⟨⟨i.1, by omega⟩, fun j hj ↦ ?_, ?_⟩
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (hnotmem j (lt_trans hj i.2)),
      Finsupp.single_eq_of_ne (ne_of_lt hj)]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (hnotmem ⟨i.1, by omega⟩ i.2),
      Finsupp.single_eq_same]; exact Nat.zero_lt_one

/-- Each triangular generator `x_i + h_i(\zeta_1, \rho_2)` (`i < 4`) has lex degree `X_i`. -/
theorem triangular_degree_L [CommSemiring K] [Nontrivial K]
    (h : Fin 4 → MvPolynomial (Fin 2) K) (i : Fin 4) :
    MonomialOrder.lex.degree
      ((X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) =
      Finsupp.single ⟨i.1, by omega⟩ 1 := by
  rw [MonomialOrder.degree_add_of_lt (degree_rename_embed26_lt_X (h i) i), MonomialOrder.degree_X]

/-- Each triangular generator `x_i + h_i(\zeta_1, \rho_2)` (`i < 4`) has lex leading coeff `1`. -/
theorem triangular_leadingCoeff_L [CommSemiring K] [Nontrivial K]
    (h : Fin 4 → MvPolynomial (Fin 2) K) (i : Fin 4) :
    MonomialOrder.lex.leadingCoeff
      ((X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) = 1 := by
  rw [MonomialOrder.leadingCoeff_add_of_lt (degree_rename_embed26_lt_X (h i) i),
    MonomialOrder.leadingCoeff_X]

/-- Eliminating `x_0, \dots, x_3` from `\langle x_i + h_i(\zeta_1, \rho_2) \rangle +
I' \cdot K[x_0, \dots, x_5]` recovers `I'`. -/
theorem triangular_comap_eq [CommRing K] (h : Fin 4 → MvPolynomial (Fin 2) K)
    (I' : Ideal (MvPolynomial (Fin 2) K)) :
    (Ideal.span (Set.range fun i : Fin 4 ↦
      (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) ⊔
      I'.map (rename embed26)).comap (rename embed26) = I' := by
  let L : Fin 4 → MvPolynomial (Fin 6) K := fun i ↦ X ⟨i.1, by omega⟩ + rename embed26 (h i)
  let π : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (fun j : Fin 6 ↦
      if hj : j.1 < 4 then -(h ⟨j.1, hj⟩) else if j.1 = 4 then X 0 else X 1)
  have hcomp : π.comp (rename embed26) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · simp only [AlgHom.comp_apply, rename_X, AlgHom.id_apply, π, aeval_X]
      change (if hj : (4 : ℕ) < 4 then _ else if (4 : ℕ) = 4 then X 0 else X 1) = X 0; simp
    · simp only [AlgHom.comp_apply, rename_X, AlgHom.id_apply, π, aeval_X]
      change (if hj : (5 : ℕ) < 4 then _ else if (5 : ℕ) = 4 then X 0 else X 1) = X 1; simp
  have hπ_rename : ∀ p : MvPolynomial (Fin 2) K, π (rename embed26 p) = p := AlgHom.congr_fun hcomp
  have hπ_L : ∀ i : Fin 4, π (L i) = 0 := fun i ↦ by
    dsimp only [L]; rw [map_add, hπ_rename]; simp [π]
  refine le_antisymm (fun p hp ↦ ?_) (fun p hp ↦ Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hp))
  have hle : Ideal.span (Set.range L) ⊔ I'.map (rename embed26) ≤ I'.comap π :=
    sup_le (Ideal.span_le.2 <| by rintro _ ⟨i, rfl⟩; change π (L i) ∈ I'; simp [hπ_L])
      (Ideal.map_le_iff_le_comap.2 fun q hq ↦ by change π (rename embed26 q) ∈ I'; rwa [hπ_rename])
  have hmem : π (rename embed26 p) ∈ I' := hle hp
  rwa [hπ_rename p] at hmem

/-- Lifting a 2-variable lex Gröbner basis `G'` of `I'` by four triangular linear generators
`x_i + h_i(\zeta_1, \rho_2)` yields a 6-variable lex Gröbner basis. -/
theorem triangular_isGroebnerBasis [Field K] (h : Fin 4 → MvPolynomial (Fin 2) K)
    {G' : Set (MvPolynomial (Fin 2) K)} {I' : Ideal (MvPolynomial (Fin 2) K)}
    (hG' : MonomialOrder.lex.IsGroebnerBasis G' I') :
    MonomialOrder.lex.IsGroebnerBasis
      (Set.range (fun i : Fin 4 ↦
        (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) ∪
        rename embed26 '' G')
      (Ideal.span (Set.range fun i : Fin 4 ↦
        (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) ⊔
        I'.map (rename embed26)) := by
  let L : Fin 4 → MvPolynomial (Fin 6) K := fun i ↦ X ⟨i.1, by omega⟩ + rename embed26 (h i)
  rw [MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
    (fun g _ hg0 ↦ (MonomialOrder.lex.leadingCoeff_ne_zero_iff.2 hg0).isUnit)]
  refine ⟨?_, fun p hp hp0 ↦ ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨g', hg', rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    · exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (hG'.subset hg'))
  · by_cases hex : ∃ i : Fin 4, (MonomialOrder.lex.degree p) ⟨i.1, by omega⟩ ≠ 0
    · obtain ⟨i, hi⟩ := hex
      have hLi0 : L i ≠ 0 := fun h0 ↦ zero_ne_one <| by
        have hlc := triangular_leadingCoeff_L h i
        change MonomialOrder.lex.leadingCoeff (L i) = 1 at hlc
        rwa [h0, MonomialOrder.leadingCoeff_zero] at hlc
      refine ⟨L i, Or.inl ⟨i, rfl⟩, hLi0, ?_⟩
      rw [triangular_degree_L h i]
      exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
    · push Not at hex
      have hsupp : ↑(MonomialOrder.lex.degree p).support ⊆ Set.range embed26 := by
        intro j hj; rw [range_embed26]
        by_cases hj4 : j.1 < 4
        · exact absurd (hex ⟨j.1, hj4⟩) (Finsupp.mem_support_iff.1 hj)
        · fin_cases j <;>
            first | exact absurd (by decide : _ < 4) hj4 | exact Or.inl rfl | exact Or.inr rfl
      obtain ⟨p', rfl⟩ := MonomialOrder.exists_rename_eq_of_coe_support_degree_subset
        (fun _ _ hab hb ↦ MonomialOrder.coe_support_subset_of_lex_le isUpperSet_range_embed26
          hab hb) hsupp
      have hp' : p' ∈ I' := by rw [← triangular_comap_eq h I']; exact hp
      obtain ⟨g', hg'G, hg'0, hdeg⟩ := hG'.exists_degree_le_degree hp' (fun h0 ↦ hp0 (by simp [h0]))
      refine ⟨rename embed26 g', Or.inr ⟨g', hg'G, rfl⟩,
        fun h0 ↦ hg'0 (rename_injective embed26 injective_embed26 (h0.trans (map_zero _).symm)),
        ?_⟩
      rw [MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26,
        MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26]
      intro j
      by_cases hj : j ∈ Set.range embed26
      · obtain ⟨k, rfl⟩ := hj; simpa [injective_embed26] using hdeg k
      · simp [Finsupp.mapDomain_of_notMem_range _ _ hj]

private lemma degree_ne_zero_of_mem_ne_top [Field K] {I' : Ideal (MvPolynomial (Fin 2) K)}
    (hI' : I' ≠ ⊤) {g : MvPolynomial (Fin 2) K} (hg : g ∈ I') (hg0 : g ≠ 0) :
    MonomialOrder.lex.degree g ≠ 0 := by
  intro hdeg
  have hsupp : ∀ c ∈ g.support, c = 0 := fun c hc ↦ by
    have hle := MonomialOrder.lex.le_degree hc
    rw [hdeg] at hle
    by_contra hne
    have hlt : MonomialOrder.lex.toSyn (0 : Fin 2 →₀ ℕ) < MonomialOrder.lex.toSyn c :=
      MonomialOrder.lex_lt_iff.2 (Finsupp.Lex.lt_iff.2 <| by
        by_cases h0 : c 0 ≠ 0
        · exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp; omega⟩
        · push Not at h0
          refine ⟨1, fun j hj ↦ ?_, ?_⟩
          · fin_cases j
            · simp [h0]
            · exact absurd hj (by decide)
          · have h1 : c 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> simp [h0, h1])
            simp; omega)
    exact not_lt_of_ge hle hlt
  have hgC : g = C (g.coeff 0) := by
    ext d; by_cases hd : d = 0
    · subst hd; simp
    · simp only [coeff_C, Ne.symm hd, ↓reduceIte]
      by_contra hc
      exact hd (hsupp d (mem_support_iff.2 hc))
  have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦ hg0 (by rw [hgC, h0, map_zero])
  have h1eq : C (g.coeff 0)⁻¹ * g = 1 := by
    conv_lhs => rhs; rw [hgC]
    rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
  have h1 : (1 : MvPolynomial (Fin 2) K) ∈ I' := h1eq ▸ Ideal.mul_mem_left I' (C (g.coeff 0)⁻¹) hg
  exact hI' (Ideal.eq_top_of_isUnit_mem I' h1 isUnit_one)

private lemma triangular_antichain_aux [Field K] (h : Fin 4 → MvPolynomial (Fin 2) K)
    {G' : Set (MvPolynomial (Fin 2) K)}
    (hG'deg : ∀ g' ∈ G', MonomialOrder.lex.degree g' ≠ 0)
    (hG'min : ∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ →
      ¬ MonomialOrder.lex.degree g₁ ≤ MonomialOrder.lex.degree g₂) :
    let L : Fin 4 → MvPolynomial (Fin 6) K := fun i ↦ X ⟨i.1, by omega⟩ + rename embed26 (h i)
    ∀ a ∈ Set.range L ∪ rename embed26 '' G', ∀ b ∈ Set.range L ∪ rename embed26 '' G',
      a ≠ b → ¬ MonomialOrder.lex.degree a ≤ MonomialOrder.lex.degree b := by
  intro L
  have hnotmem : ∀ i : Fin 4, (⟨i.1, by omega⟩ : Fin 6) ∉ Set.range embed26 := fun i hi ↦ by
    rw [range_embed26] at hi
    rcases hi with hi | hi <;> fin_cases i <;> exact absurd hi (by decide)
  rintro a (⟨i, rfl⟩ | ⟨g₁, hg₁, rfl⟩) b (⟨j, rfl⟩ | ⟨g₂, hg₂, rfl⟩) hne hle
  · have hij : i ≠ j := fun hij ↦ hne (congrArg L hij)
    have hval := hle ⟨i.1, by omega⟩
    have hneij : (⟨i.1, by omega⟩ : Fin 6) ≠ ⟨j.1, by omega⟩ :=
      fun heq ↦ hij (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq))
    rw [triangular_degree_L h i, triangular_degree_L h j, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hneij] at hval
    exact absurd hval (by decide)
  · have hval := hle ⟨i.1, by omega⟩
    rw [triangular_degree_L h i, MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26,
      Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range _ _ (hnotmem i)] at hval
    exact absurd hval (by decide)
  · obtain ⟨k, hk⟩ : ∃ k : Fin 2, (MonomialOrder.lex.degree g₁) k ≠ 0 := by
      by_contra hall; push Not at hall
      exact hG'deg g₁ hg₁ (Finsupp.ext fun k ↦ hall k)
    have hval := hle (embed26 k)
    have hnekj : embed26 k ≠ (⟨j.1, by omega⟩ : Fin 6) := fun heq ↦ hnotmem j ⟨k, heq⟩
    rw [MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26, triangular_degree_L h j,
      Finsupp.single_eq_of_ne hnekj] at hval
    have hval' : (MonomialOrder.lex.degree g₁) k ≤ 0 := by simpa [injective_embed26] using hval
    exact hk (Nat.le_zero.1 hval')
  · have hne' : g₁ ≠ g₂ := fun heq ↦ hne (congrArg (rename embed26) heq)
    refine hG'min g₁ hg₁ g₂ hg₂ hne' fun k ↦ ?_
    have hval := hle (embed26 k)
    rw [MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26,
      MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26] at hval
    simpa [injective_embed26] using hval

/-- Lifting a finite, nonzero, leading-monomial-minimal 2-variable lex Gröbner basis of a proper
ideal `I'` by four triangular linear generators yields a finite, nonzero, leading-monomial-minimal
6-variable lex Gröbner basis. -/
theorem triangular_isGroebnerBasis_minimal [Field K] (h : Fin 4 → MvPolynomial (Fin 2) K)
    {G' : Set (MvPolynomial (Fin 2) K)} {I' : Ideal (MvPolynomial (Fin 2) K)}
    (hI' : I' ≠ ⊤)
    (hG' : MonomialOrder.lex.IsGroebnerBasis G' I')
    (hG'fin : G'.Finite)
    (hG'ne : ∀ g' ∈ G', g' ≠ 0)
    (hG'min : ∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ →
      ¬ MonomialOrder.lex.degree g₁ ≤ MonomialOrder.lex.degree g₂) :
    let G : Set (MvPolynomial (Fin 6) K) :=
      Set.range (fun i : Fin 4 ↦
        (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) ∪
        rename embed26 '' G'
    MonomialOrder.lex.IsGroebnerBasis G
      (Ideal.span (Set.range fun i : Fin 4 ↦
        (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) ⊔
        I'.map (rename embed26)) ∧
    G.Finite ∧
    (∀ g ∈ G, g ≠ 0) ∧
    (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ →
      ¬ MonomialOrder.lex.degree g₁ ≤ MonomialOrder.lex.degree g₂) := by
  intro G
  refine ⟨triangular_isGroebnerBasis h hG', (Set.finite_range _).union (hG'fin.image _), ?_, ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨g', hg', rfl⟩)
    · intro h0
      dsimp only at h0
      have hlc := triangular_leadingCoeff_L h i
      rw [h0, MonomialOrder.leadingCoeff_zero] at hlc
      exact zero_ne_one hlc
    · exact fun h0 ↦ hG'ne g' hg'
        (rename_injective embed26 injective_embed26 (h0.trans (map_zero _).symm))
  · exact triangular_antichain_aux h
      (fun g' hg' ↦ degree_ne_zero_of_mem_ne_top hI' (hG'.subset hg') (hG'ne g' hg')) hG'min

/-- Lifting a monic minimal 2-variable lex Gröbner basis (`MonomialOrder.IsMinimalGroebnerBasis`)
of a proper ideal `I'` by four triangular linear generators yields a monic minimal 6-variable lex
Gröbner basis. -/
theorem triangular_isMinimalGroebnerBasis [Field K] (h : Fin 4 → MvPolynomial (Fin 2) K)
    {G' : Set (MvPolynomial (Fin 2) K)} {I' : Ideal (MvPolynomial (Fin 2) K)}
    (hI' : I' ≠ ⊤) (hG' : MonomialOrder.lex.IsMinimalGroebnerBasis G' I') :
    MonomialOrder.lex.IsMinimalGroebnerBasis
      (Set.range (fun i : Fin 4 ↦
        (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) ∪
        rename embed26 '' G')
      (Ideal.span (Set.range fun i : Fin 4 ↦
        (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) ⊔
        I'.map (rename embed26)) := by
  refine ⟨triangular_isGroebnerBasis h hG'.isGroebnerBasis, ?_, ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨g', hg', rfl⟩)
    · have hlc := triangular_leadingCoeff_L h i
      exact ⟨fun h0 ↦ by
        dsimp only at h0; rw [h0, MonomialOrder.leadingCoeff_zero] at hlc; exact zero_ne_one hlc,
        hlc⟩
    · refine ⟨fun h0 ↦ hG'.ne_zero_of_mem hg'
        (rename_injective embed26 injective_embed26 (h0.trans (map_zero _).symm)), ?_⟩
      rw [MonomialOrder.leadingCoeff_rename lex_le_iff_mapDomain_embed26]
      exact hG'.leadingCoeff_eq_one hg'
  · intro g₁ hg₁ g₂ hg₂ hne hle
    exact triangular_antichain_aux h
      (fun g' hg' ↦ degree_ne_zero_of_mem_ne_top hI'
        (hG'.isGroebnerBasis.subset hg') (hG'.ne_zero_of_mem hg'))
      (fun a ha b hb hab ↦ hG'.not_degree_le hb ha hab.symm)
      g₂ hg₂ g₁ hg₁ hne.symm hle

/-- In any leading-monomial-minimal lex Gröbner basis `G` of an ideal `I` in
`MvPolynomial (Fin 6) K` containing `embedPolyFin6 v`, every nonzero univariate polynomial
`u(\rho_2) ∈ I` has degree at least `v.natDegree`. -/
theorem natDegree_le_of_mem_minimal_groebnerBasis [Field K]
    {G : Set (MvPolynomial (Fin 6) K)} {I : Ideal (MvPolynomial (Fin 6) K)}
    (hG : MonomialOrder.lex.IsGroebnerBasis G I)
    (hGmin : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ →
      ¬ MonomialOrder.lex.degree g₁ ≤ MonomialOrder.lex.degree g₂)
    {v u : Polynomial K} (hvG : embedPolyFin6 v ∈ G)
    (hu0 : u ≠ 0) (huI : embedPolyFin6 u ∈ I) :
    v.natDegree ≤ u.natDegree := by
  have hu_emb0 : embedPolyFin6 u ≠ 0 :=
    fun h ↦ hu0 (embedPolyFin6_injective (h.trans (map_zero _).symm))
  obtain ⟨g, hgG, _, hdeg⟩ := hG.exists_degree_le_degree huI hu_emb0
  rw [degree_embedPolyFin6] at hdeg
  have hg_eq : g = embedPolyFin6 v := by
    by_contra hne
    have hsupp0 : ∀ j : Fin 6, j ≠ varRho2 → (MonomialOrder.lex.degree g) j = 0 := fun j hj ↦ by
      have hj' := hdeg j
      rw [Finsupp.single_eq_of_ne hj] at hj'
      exact Nat.le_zero.1 hj'
    rcases le_total ((MonomialOrder.lex.degree g) varRho2) v.natDegree with hle | hle
    · refine hGmin g hgG (embedPolyFin6 v) hvG hne fun j ↦ ?_
      rw [degree_embedPolyFin6]
      by_cases hj : j = varRho2
      · subst hj; simpa using hle
      · rw [hsupp0 j hj, Finsupp.single_eq_of_ne hj]
    · refine hGmin (embedPolyFin6 v) hvG g hgG (Ne.symm hne) fun j ↦ ?_
      rw [degree_embedPolyFin6]
      by_cases hj : j = varRho2
      · subst hj; simpa using hle
      · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
  subst hg_eq
  have h5 := hdeg varRho2
  rw [degree_embedPolyFin6, Finsupp.single_eq_same, Finsupp.single_eq_same] at h5
  exact h5

/-- If `I ∩ K[\rho_2] = \langle v \rangle` with `0 < v.natDegree`, then the monic normalization of
`embedPolyFin6 v` belongs to any reduced monic lex Gröbner basis of `I`. -/
theorem mem_isReducedGroebnerBasis_univariate_of_comap_eq [Field K]
    {G : Set (MvPolynomial (Fin 6) K)} {I : Ideal (MvPolynomial (Fin 6) K)}
    {v : Polynomial K} (hG : MonomialOrder.lex.IsReducedGroebnerBasis G I)
    (hv : 0 < v.natDegree) (hcomap : I.comap embedPolyFin6.toRingHom = Ideal.span {v}) :
    embedPolyFin6 (Polynomial.C v.leadingCoeff⁻¹ * v) ∈ G := by
  have hv0 : v ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hv
  have hvI : embedPolyFin6 v ∈ I := by
    change v ∈ I.comap embedPolyFin6.toRingHom; rw [hcomap]; exact Ideal.subset_span rfl
  have hv_emb0 : embedPolyFin6 v ≠ 0 :=
    fun h ↦ hv0 (embedPolyFin6_injective (h.trans (map_zero _).symm))
  obtain ⟨g, hgG, hg0, hdeg⟩ := hG.isGroebnerBasis.exists_degree_le_degree hvI hv_emb0
  rw [degree_embedPolyFin6] at hdeg
  have hsupp : ↑(MonomialOrder.lex.degree g).support ⊆ Set.range embed26 := fun j hj ↦ by
    have hj_eq : j = varRho2 := by
      by_contra hne
      have hj' := hdeg j
      rw [Finsupp.single_eq_of_ne hne] at hj'
      exact Finsupp.mem_support_iff.1 hj (Nat.le_zero.1 hj')
    subst hj_eq; exact ⟨1, rfl⟩
  obtain ⟨p', rfl⟩ := MonomialOrder.exists_rename_eq_of_coe_support_degree_subset
    (fun _ _ hab hb ↦ MonomialOrder.coe_support_subset_of_lex_le isUpperSet_range_embed26 hab hb)
    hsupp
  have hp'0 : (MonomialOrder.lex.degree p') 0 = 0 := by
    have h4 := hdeg varZeta1
    rw [MonomialOrder.degree_rename lex_le_iff_mapDomain_embed26] at h4
    have h4' : (MonomialOrder.lex.degree p') 0 ≤ (Finsupp.single varRho2 v.natDegree) varZeta1 := by
      simpa [← embed26_zero, injective_embed26] using h4
    rw [Finsupp.single_eq_of_ne (by decide : varZeta1 ≠ varRho2)] at h4'
    exact Nat.le_zero.1 h4'
  obtain ⟨u, rfl, _⟩ := exists_embedPolyFin2_of_degree_zero_eq_zero hp'0
  rw [rename_embed26_embedPolyFin2] at hgG hg0 hdeg
  have hu0 : u ≠ 0 := fun h ↦ hg0 (by simp [h])
  have hu_dvd : v ∣ u := by
    have huI : u ∈ I.comap embedPolyFin6.toRingHom := hG.isGroebnerBasis.subset hgG
    rwa [hcomap, Ideal.mem_span_singleton] at huI
  obtain ⟨q, hq⟩ := hu_dvd
  have hu_le : u.natDegree ≤ v.natDegree := by
    have h5 := hdeg varRho2
    rw [degree_embedPolyFin6, Finsupp.single_eq_same, Finsupp.single_eq_same] at h5
    exact h5
  have hq0 : q ≠ 0 := fun h0 ↦ hu0 (by simp [hq, h0])
  have hq_deg : q.natDegree = 0 := by
    have hadd := Polynomial.natDegree_mul hv0 hq0
    rw [← hq] at hadd; omega
  have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hu_monic : u.leadingCoeff = 1 := by
    have hmon := (hG.monic _ hgG).leadingCoeff_eq_one
    rwa [leadingCoeff_embedPolyFin6] at hmon
  have hqc : q.coeff 0 = v.leadingCoeff⁻¹ := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hu_monic, hq_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlc
    exact eq_inv_of_mul_eq_one_right hlc.symm
  have hu_eq : u = Polynomial.C v.leadingCoeff⁻¹ * v := by
    rw [hq, hq_eq, hqc, mul_comm]
  rwa [← hu_eq]

/-- The univariate elimination ideal in `\rho_2` of the 6-variable triangularly lifted ideal
equals the univariate elimination ideal of `I'`. -/
theorem triangular_comap_rho2_eq [CommRing K] (h : Fin 4 → MvPolynomial (Fin 2) K)
    (I' : Ideal (MvPolynomial (Fin 2) K)) :
    (Ideal.span (Set.range fun i : Fin 4 ↦
      (X ⟨i.1, by omega⟩ : MvPolynomial (Fin 6) K) + rename embed26 (h i)) ⊔
      I'.map (rename embed26)).comap embedPolyFin6.toRingHom =
      I'.comap embedPolyFin2.toRingHom := by
  have hring : embedPolyFin6.toRingHom =
      (rename embed26).toRingHom.comp (embedPolyFin2 (K := K)).toRingHom := by
    rw [← rename_embed26_comp_embedPolyFin2]; rfl
  rw [hring, ← Ideal.comap_comap]
  exact congrArg (Ideal.comap embedPolyFin2.toRingHom) (triangular_comap_eq h I')

end TriangularLifting

/-! ### Part 4: Root Lifting for Bivariate Linear-Quadratic Systems -/

section RootLifting

/-- Over any field extension `L / K` with `c ≠ 0` and `IsCoprime a₁ a₀`, no root of
`\mathfrak{v} = a_1 a_0 b_1 - c a_0^2 - b_0 a_1^2` vanishes on `a₁`. -/
theorem linQuad_root_a1_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a₁ a₀ b₁ b₀ : Polynomial K} {c : K} (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀) {ρ : L}
    (hv : Polynomial.aeval ρ (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) = 0) :
    Polynomial.aeval ρ a₁ ≠ 0 := by
  intro ha₁
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, ha₁, zero_mul, mul_zero,
    zero_pow (by decide : 2 ≠ 0), zero_sub, sub_zero, neg_eq_zero, mul_eq_zero,
    pow_eq_zero_iff (by decide : 2 ≠ 0)] at hv
  have ha₀ : Polynomial.aeval ρ a₀ = 0 :=
    hv.resolve_left (by simpa [map_zero] using (algebraMap K L).injective.ne hc)
  obtain ⟨s, t, hst⟩ := hcop
  have h1 := congrArg (Polynomial.aeval ρ) hst; simp [ha₁, ha₀] at h1

/-- Over any field extension `L / K` with `c ≠ 0` and `IsCoprime a₁ a₀`, the bivariate system
is equivalent to `\mathfrak{v}(\rho) = 0` and `\zeta = -a_0(\rho) / a_1(\rho)`. -/
theorem linQuad_solution_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a₁ a₀ : Polynomial K} (b₁ b₀ : Polynomial K) {c : K} (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀)
    (ζ ρ : L) :
    (aeval ![ζ, ρ] (embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀) = 0 ∧
      aeval ![ζ, ρ] (C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀) = 0) ↔
      (Polynomial.aeval ρ (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) = 0 ∧
        ζ = -(Polynomial.aeval ρ a₀) / Polynomial.aeval ρ a₁) := by
  simp only [map_add, map_mul, map_pow, map_sub, aeval_embedPolyFin2, aeval_X, aeval_C,
    Polynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set A₁ : L := Polynomial.aeval ρ a₁; set A₀ : L := Polynomial.aeval ρ a₀
  set B₁ : L := Polynomial.aeval ρ b₁; set B₀ : L := Polynomial.aeval ρ b₀
  set cL : L := algebraMap K L c
  constructor
  · rintro ⟨h1, h2⟩
    have hv : A₁ * A₀ * B₁ - cL * A₀ ^ 2 - B₀ * A₁ ^ 2 = 0 := by
      linear_combination (cL * A₁ * ζ + A₁ * B₁ - cL * A₀) * h1 - A₁ ^ 2 * h2
    have hA₁ : A₁ ≠ 0 := linQuad_root_a1_ne_zero hc hcop (b₁ := b₁) (b₀ := b₀)
      (by simpa [A₁, A₀, B₁, B₀, cL] using hv)
    exact ⟨hv, by rw [eq_div_iff hA₁]; linear_combination h1⟩
  · rintro ⟨hv, hζ⟩
    have hA₁ : A₁ ≠ 0 := linQuad_root_a1_ne_zero hc hcop (b₁ := b₁) (b₀ := b₀)
      (by simpa [A₁, A₀, B₁, B₀, cL] using hv)
    refine ⟨by rw [hζ]; field_simp [hA₁]; ring,
      by rw [hζ]; field_simp [hA₁]; linear_combination -hv⟩

/-- Complex specialization of `linQuad_root_a1_ne_zero`. -/
theorem linQuad_complex_root_a1_ne_zero {a₁ a₀ b₁ b₀ : Polynomial ℝ} {c : ℝ}
    (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀) {ρ : ℂ}
    (hv : Polynomial.aeval ρ (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) = 0) :
    Polynomial.aeval ρ a₁ ≠ 0 :=
  linQuad_root_a1_ne_zero hc hcop hv

/-- Complex solution characterization of the bivariate linear-quadratic system. -/
theorem linQuad_complex_solution_iff {a₁ a₀ : Polynomial ℝ} (b₁ b₀ : Polynomial ℝ) {c : ℝ}
    (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀) (ζ ρ : ℂ) :
    (aeval ![ζ, ρ] (embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀) = 0 ∧
      aeval ![ζ, ρ] (C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀) = 0) ↔
      (Polynomial.aeval ρ (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) = 0 ∧
        ζ = -(Polynomial.aeval ρ a₀) / Polynomial.aeval ρ a₁) :=
  linQuad_solution_iff b₁ b₀ hc hcop ζ ρ

/-- Existence of a complex root `\rho ∈ ℂ` of `\mathfrak{v}` and its unique lifted `\zeta ∈ ℂ`
solution whenever `0 < \deg \mathfrak{v}`. -/
theorem linQuad_exists_complex_solution {a₁ a₀ b₁ b₀ : Polynomial ℝ} {c : ℝ}
    (hc : c ≠ 0) (hcop : IsCoprime a₁ a₀)
    (hdeg : 0 < (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2).natDegree) :
    ∃ ρ : ℂ, Polynomial.aeval ρ (a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2) = 0 ∧
      ∃! ζ : ℂ,
        aeval ![ζ, ρ] (embedPolyFin2 a₁ * X 0 + embedPolyFin2 a₀) = 0 ∧
        aeval ![ζ, ρ] (C c * X 0 ^ 2 + embedPolyFin2 b₁ * X 0 + embedPolyFin2 b₀) = 0 := by
  set v : Polynomial ℝ := a₁ * a₀ * b₁ - Polynomial.C c * a₀ ^ 2 - b₀ * a₁ ^ 2
  have hdegC : 0 < (v.map (algebraMap ℝ ℂ)).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact hdeg
  obtain ⟨ρ, hρ⟩ := Complex.exists_root hdegC
  have hv : Polynomial.aeval ρ v = 0 := by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  refine ⟨ρ, hv, -(Polynomial.aeval ρ a₀) / Polynomial.aeval ρ a₁,
    (linQuad_complex_solution_iff b₁ b₀ hc hcop _ ρ).2 ⟨hv, rfl⟩,
    fun ζ hζ ↦ ((linQuad_complex_solution_iff b₁ b₀ hc hcop ζ ρ).1 hζ).2⟩

end RootLifting

end

end Papers.arxiv_2312_14764
