module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear system of hypersurfaces passing through a Galois orbit",
   arXiv:2310.10361v3, https://arxiv.org/abs/2310.10361v3, DOI:
   https://doi.org/10.1007/s40993-024-00573-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.SpecificDegree
import Papers.arxiv_2310_10361.ExceptionalCases
import Papers.arxiv_2310_10361.FiniteCount
import Papers.arxiv_2310_10361.InfiniteCase

/-!
# Main Theorem: Hypersurface Avoidance Over Finite and Infinite Fields (`arXiv:2310.10361`)

Unified formalization of the main theorem (`\label{thm:main}`), its monomial
linear-independence restatement, the `n = 1` Primitive Element specialization, and joint
intended-domain non-vacuity witnesses for Shamil Asgarli, Dragos Ghioca, and Zinovy Reichstein,
*Linear system of hypersurfaces passing through a Galois orbit* (`arXiv:2310.10361`,
`hypersurfaces-v8.tex`, lines 83–90).

## Main declarations

- `Papers.«arxiv-2310.10361».exists_point_not_mem_projectiveZeroSet`: unified `\label{thm:main}`
  over all fields `F` with `2 < ENat.card F` (combining `InfiniteCase`, `FiniteCount`, and
  `ExceptionalCases`).
- `exists_point_not_mem_projectiveZeroSet_iff_exists_linearIndependent_monomial_pow`:
  equivalence between projective hypersurface avoidance and existence of `(a₀, …, aₙ) ∈ E^{n+1}`
  with `F`-linearly independent degree-`d` monomials.
- `Papers.«arxiv-2310.10361».exists_linearIndependent_monomial_pow`: monomial linear-independence
  restatement of `\label{thm:main}`.
- `Papers.«arxiv-2310.10361».adjoin_div_eq_top_of_linearIndependent_monomial_pow`,
  `Papers.«arxiv-2310.10361».exists_primitive_element_of_finrank_eq_succ`: `n = 1` Primitive
  Element specialization.
- `Papers.«arxiv-2310.10361».instFactIrreducibleCubicRat`,
  `Papers.«arxiv-2310.10361».exists_point_not_mem_projectiveZeroSet_rat_cubic_witness`,
  `Papers.«arxiv-2310.10361».exists_point_not_mem_projectiveZeroSet_zmodThree_witness`: joint
  intended-domain non-vacuity witnesses in the infinite-field and finite-field regimes.

## Source correspondence

`hypersurfaces-v8.tex` (Section 1, lines 83–90):
- `\label{thm:main}` (lines 83–86):
  `Papers.«arxiv-2310.10361».exists_point_not_mem_projectiveZeroSet`.
- Monomial linear-independence restatement (lines 88–89):
  `exists_point_not_mem_projectiveZeroSet_iff_exists_linearIndependent_monomial_pow`,
  `Papers.«arxiv-2310.10361».exists_linearIndependent_monomial_pow`.
- Primitive Element observation for `n = 1` (lines 89–90):
  `Papers.«arxiv-2310.10361».adjoin_div_eq_top_of_linearIndependent_monomial_pow`,
  `Papers.«arxiv-2310.10361».exists_primitive_element_of_finrank_eq_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2310_10361

open MvPolynomial

/-! ### 1. Unified Main Theorem and Monomial Restatement -/

section MainTheorem

/-- **Main theorem (`\label{thm:main}`, unified over finite and infinite fields).** For any
separable field extension `E / F` of degree `m = (n + d).choose n` with `2 < ENat.card F`, there
exists a point `P ∈ ℙⁿ(E)` not lying on any nonzero degree-`d` hypersurface defined over `F`. -/
theorem exists_point_not_mem_projectiveZeroSet {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra.IsSeparable F E] {d n : ℕ} (hcard : 2 < ENat.card F)
    (hm : Module.finrank F E = (n + d).choose n) :
    ∃ P : Projectivization E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  by_cases hinf : Infinite F
  · exact thm_main_infinite hm
  · have hfinF : Finite F := not_infinite_iff_finite.mp hinf
    let instFintypeF : Fintype F := Fintype.ofFinite F
    have hq3 : 3 ≤ Fintype.card F := by
      rw [ENat.card_eq_coe_fintype_card] at hcard
      have h2lt : (2 : ℕ) < Fintype.card F := by exact_mod_cast hcard
      omega
    have hm_pos : 0 < (n + d).choose n := Nat.choose_pos (Nat.le_add_right n d)
    have hmodFin : Module.Finite F E := Module.finite_of_finrank_pos (hm ▸ hm_pos)
    have hfinE : Finite E := Module.finite_of_finite F
    by_cases hexc : (n, Fintype.card F, d) ∈
        ({(2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5), (2, 5, 5)} :
          Set (ℕ × ℕ × ℕ))
    · exact exists_point_not_mem_projectiveZeroSet_exceptional hexc rfl hm
    · exact thm_main_finite_non_exceptional rfl hq3 hm hexc

/-- **Avoidance vs. monomial linear independence.** Over any field extension `E / F` and for any
`d, n : ℕ`, there exists `P ∈ ℙⁿ(E)` avoiding every nonzero degree-`d` hypersurface over `F` if
and only if there exist `a₀, …, aₙ ∈ E` whose degree-`d` monomials `∏ i, a i ^ s i` are linearly
independent over `F`. -/
theorem exists_point_not_mem_projectiveZeroSet_iff_exists_linearIndependent_monomial_pow
    {F E : Type*} [Field F] [Field E] [Algebra F E] {d n : ℕ} :
    (∃ P : Projectivization E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E) ↔
    ∃ a : Fin (n + 1) → E,
      LinearIndependent F (fun s : {s : Fin (n + 1) →₀ ℕ // s.degree = d} ↦ ∏ i, a i ^ s.1 i) := by
  constructor
  · rintro ⟨P, hP⟩
    let instFintypeDeg : Fintype {s : Fin (n + 1) →₀ ℕ // s.degree = d} :=
      Fintype.ofEquiv _ (homogeneousMonomialEquivFin n d)
    refine ⟨P.rep, Fintype.linearIndependent_iff.mpr fun c hc s₀ ↦ ?_⟩
    let f : MvPolynomial (Fin (n + 1)) F :=
      ∑ s : {s : Fin (n + 1) →₀ ℕ // s.degree = d}, c s • monomial s.1 (1 : F)
    have hf : f.IsHomogeneous d := by
      refine IsHomogeneous.sum Finset.univ _ d fun s _ ↦ ?_
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C _ (c s)).mul (isHomogeneous_monomial _ s.2)
    have haf : MvPolynomial.aeval P.rep f = 0 := by
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) hc
      rw [map_smul, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    have hf0 : f = 0 := by
      by_contra hfne
      exact hP f hf hfne ((hf.mem_projectiveZeroSet_iff_aeval_rep P).mpr haf)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (n + 1)) F ↦ p.coeff s₀.1) hf0
    simp only [f, coeff_sum] at hcoeff
    rw [Finset.sum_eq_single s₀] at hcoeff
    · simpa using hcoeff
    · intro s _ hs
      have hne : s.1 ≠ s₀.1 := fun h ↦ hs (Subtype.ext h)
      simp [coeff_monomial, hne]
    · intro h
      exact False.elim (h (Finset.mem_univ s₀))
  · rintro ⟨a, hlin⟩
    by_cases hd0 : d = 0
    · subst hd0
      let v₀ : Fin (n + 1) → E := fun _ ↦ 1
      have hv₀ : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 0)
      refine ⟨Projectivization.mk E v₀ hv₀, fun f hf hf0 hmem ↦ ?_⟩
      have hfc : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hf.totalDegree hf0)
      have hc0 : f.coeff 0 ≠ 0 := fun h0 ↦ hf0 (by rw [hfc, h0, map_zero])
      rw [hfc, projectiveZeroSet_C_of_ne_zero E ((map_ne_zero _).mpr hc0)] at hmem
      exact hmem
    · have ha : a ≠ 0 := by
        intro ha0
        let s₀ : Fin (n + 1) →₀ ℕ := Finsupp.single 0 d
        have hs₀ : s₀.degree = d := by simp [s₀, Finsupp.degree_single]
        have hne0 := hlin.ne_zero ⟨s₀, hs₀⟩
        apply hne0
        have hzero : (∏ i : Fin (n + 1), a i ^ s₀ i) = a 0 ^ d := by
          rw [Finset.prod_eq_single 0]
          · simp [s₀]
          · intro i _ hi
            simp [s₀, hi.symm]
          · intro h0
            exact False.elim (h0 (Finset.mem_univ 0))
        rw [hzero, ha0, Pi.zero_apply, zero_pow hd0]
      classical
      refine ⟨Projectivization.mk E a ha, fun f hf hf0 hmem ↦ ?_⟩
      have haev : MvPolynomial.aeval a f = 0 := (hf.mem_projectiveZeroSet_mk_iff ha).mp hmem
      rw [hf.aeval_eq_sum_finsuppAntidiag a] at haev
      let eSub : {s : Fin (n + 1) →₀ ℕ // s ∈ Finset.univ.finsuppAntidiag d} ≃
          {s : Fin (n + 1) →₀ ℕ // s.degree = d} :=
        Equiv.subtypeEquivRight fun s ↦ by
          rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.subset_univ _⟩⟩
      have hlin' := hlin.comp eSub eSub.injective
      have hsum : ∑ s : {s : Fin (n + 1) →₀ ℕ // s ∈ Finset.univ.finsuppAntidiag d},
          f.coeff s.1 • ∏ i, a i ^ s.1 i = 0 := by
        rw [← haev, ← Finset.sum_coe_sort (Finset.univ.finsuppAntidiag d)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Algebra.smul_def]
      have hcoeff := Fintype.linearIndependent_iff.mp hlin' (fun s ↦ f.coeff s.1) hsum
      apply hf0
      ext s
      by_cases hs : s.degree = d
      · exact hcoeff (eSub.symm ⟨s, hs⟩)
      · exact hf.coeff_eq_zero hs

/-- **Monomial restatement of `\label{thm:main}`.** For any separable field extension `E / F` of
degree `m = (n + d).choose n` with `2 < ENat.card F`, there exist `a₀, …, aₙ ∈ E` whose degree-`d`
monomials `∏ i, a i ^ s i` are `F`-linearly independent. -/
theorem exists_linearIndependent_monomial_pow {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra.IsSeparable F E] {d n : ℕ} (hcard : 2 < ENat.card F)
    (hm : Module.finrank F E = (n + d).choose n) :
    ∃ a : Fin (n + 1) → E,
      LinearIndependent F (fun s : {s : Fin (n + 1) →₀ ℕ // s.degree = d} ↦ ∏ i, a i ^ s.1 i) :=
  exists_point_not_mem_projectiveZeroSet_iff_exists_linearIndependent_monomial_pow.mp
    (exists_point_not_mem_projectiveZeroSet hcard hm)

end MainTheorem

/-! ### 2. Primitive Element Specialization (`n = 1`) -/

section PrimitiveElement

/-- **Primitive Element specialization (`n = 1`).** If `1 ≤ d`, `Module.finrank F E = d + 1`, and
`a : Fin 2 → E` has `F`-linearly independent degree-`d` monomials `∏ i, a i ^ s i`, then
`a 1 ≠ 0` and `a 0 / a 1` generates `E` over `F`. -/
theorem adjoin_div_eq_top_of_linearIndependent_monomial_pow {F E : Type*} [Field F] [Field E]
    [Algebra F E] {d : ℕ} (hd : 1 ≤ d) (hm : Module.finrank F E = d + 1)
    {a : Fin 2 → E}
    (hlin : LinearIndependent F
      (fun s : {s : Fin 2 →₀ ℕ // s.degree = d} ↦ ∏ i, a i ^ s.1 i)) :
    a 1 ≠ 0 ∧ IntermediateField.adjoin F {a 0 / a 1} = ⊤ := by
  have ha1 : a 1 ≠ 0 := by
    intro h1
    let sLast : Fin 2 →₀ ℕ := Finsupp.single 1 d
    have hsLast : sLast.degree = d := by simp [sLast, Finsupp.degree_single]
    have hne := hlin.ne_zero ⟨sLast, hsLast⟩
    apply hne
    have hprod : (∏ i : Fin 2, a i ^ sLast i) = a 1 ^ d := by
      rw [Fin.prod_univ_two]
      simp [sLast]
    rw [hprod, h1, zero_pow (by omega)]
  refine ⟨ha1, ?_⟩
  let expVec : Fin (d + 1) → {s : Fin 2 →₀ ℕ // s.degree = d} := fun k ↦
    ⟨Finsupp.single 0 k.1 + Finsupp.single 1 (d - k.1), by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
      exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)⟩
  have hexp_inj : Function.Injective expVec := fun k₁ k₂ h ↦ by
    have h0 := DFunLike.congr_fun (congrArg Subtype.val h) 0
    exact Fin.ext (by simpa [expVec] using h0)
  have hlin_vec := hlin.comp expVec hexp_inj
  let c : E := (a 1 ^ d)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero d ha1)
  have hL_ker : LinearMap.ker (LinearMap.mulLeft F c) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    exact mul_left_cancel₀ hc hxy
  have hlin_pow := hlin_vec.map' (LinearMap.mulLeft F c) hL_ker
  have hpow_eq : (⇑(LinearMap.mulLeft F c) ∘
      (fun s : {s : Fin 2 →₀ ℕ // s.degree = d} ↦ ∏ i, a i ^ s.1 i) ∘ expVec) =
      (fun k : Fin (d + 1) ↦ (a 0 / a 1) ^ k.1) := by
    ext k
    simp only [Function.comp_apply, LinearMap.mulLeft_apply, c, expVec, Fin.prod_univ_two,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    have hk_le : k.1 ≤ d := Nat.lt_succ_iff.mp k.2
    have hpow_split : a 1 ^ d = a 1 ^ k.1 * a 1 ^ (d - k.1) := by
      rw [← pow_add, Nat.add_sub_cancel' hk_le]
    rw [hpow_split, div_pow]
    have ha1_k : a 1 ^ k.1 ≠ 0 := pow_ne_zero k.1 ha1
    have ha1_sub : a 1 ^ (d - k.1) ≠ 0 := pow_ne_zero (d - k.1) ha1
    field_simp
  rw [hpow_eq] at hlin_pow
  have hfin : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span F (Set.range fun k : Fin (d + 1) ↦ (a 0 / a 1) ^ k.1) = ⊤ :=
    hlin_pow.span_eq_top_of_card_eq_finrank' (by simp [hm])
  rw [eq_top_iff]
  intro x _
  have hx_span : x ∈ Submodule.span F
      (Set.range fun k : Fin (d + 1) ↦ (a 0 / a 1) ^ k.1) := by
    rw [hspan]
    exact Submodule.mem_top
  have hsub : Submodule.span F (Set.range fun k : Fin (d + 1) ↦ (a 0 / a 1) ^ k.1) ≤
      (IntermediateField.adjoin F ({a 0 / a 1} : Set E)).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact pow_mem (IntermediateField.subset_adjoin F _ (Set.mem_singleton _)) k.1
  exact hsub hx_span

/-- **Primitive Element corollary from `\label{thm:main}` (`n = 1`).** Every separable field
extension `E / F` of degree `d + 1` with `2 < ENat.card F` admits a primitive element
`α : E` with `IntermediateField.adjoin F {α} = ⊤`. -/
theorem exists_primitive_element_of_finrank_eq_succ {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Algebra.IsSeparable F E] {d : ℕ} (hcard : 2 < ENat.card F)
    (hm : Module.finrank F E = d + 1) :
    ∃ α : E, IntermediateField.adjoin F {α} = ⊤ := by
  by_cases hd0 : d = 0
  · subst hd0
    have hfin : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
    have hbot : (⊥ : IntermediateField F E) = ⊤ := by
      refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
      rw [IntermediateField.finrank_bot,
        LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv, hm]
    exact ⟨0, top_le_iff.mp (hbot.symm.le.trans bot_le)⟩
  · have hm' : Module.finrank F E = (1 + d).choose 1 := by
      simpa [Nat.add_comm, Nat.choose_one_right] using hm
    obtain ⟨a, ha⟩ := exists_linearIndependent_monomial_pow hcard hm'
    exact ⟨a 0 / a 1, (adjoin_div_eq_top_of_linearIndependent_monomial_pow (by omega) hm ha).2⟩

end PrimitiveElement

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma irreducible_X_pow_three_sub_two_rat :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)) := by
  have hp_deg : (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)).natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hp_deg]) fun x hx ↦ ?_
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hx
  have hrat : (x.num : ℚ) ^ 3 = 2 * (x.den : ℚ) ^ 3 := by
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    rw [hx_eq, div_pow, div_eq_iff (pow_ne_zero 3 hden)] at hx
    simpa [mul_comm] using hx
  have hint : x.num ^ 3 = 2 * (x.den : ℤ) ^ 3 := by exact_mod_cast hrat
  have hnat : x.num.natAbs ^ 3 = 2 * x.den ^ 3 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  have hdvd_nat_num : 2 ∣ x.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨x.den ^ 3, hnat⟩
  obtain ⟨k, hk⟩ := hdvd_nat_num
  have hden3 : 4 * k ^ 3 = x.den ^ 3 := by
    have : 2 * (4 * k ^ 3) = 2 * x.den ^ 3 := by
      calc 2 * (4 * k ^ 3) = (2 * k) ^ 3 := by ring
        _ = x.num.natAbs ^ 3 := by rw [← hk]
        _ = 2 * x.den ^ 3 := hnat
    omega
  have hdvd_den3 : 2 ∣ x.den ^ 3 := ⟨2 * k ^ 3, by linarith⟩
  have hdvd_nat_den : 2 ∣ x.den := Nat.prime_two.dvd_of_dvd_pow hdvd_den3
  have hcop := Nat.dvd_gcd ⟨k, hk⟩ hdvd_nat_den
  rw [x.reduced] at hcop
  omega

/-- Scoped irreducibility fact for `X ^ 3 - C 2` over `ℚ`, supporting the cubic non-vacuity
witness `AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C 2)`. -/
scoped instance instFactIrreducibleCubicRat :
    Fact (Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ))) :=
  ⟨irreducible_X_pow_three_sub_two_rat⟩

/-- Joint intended-domain non-vacuity witness in the infinite-field regime: `(n, d) = (1, 2)`
over `ℚ` with the cubic separable extension `E = AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C 2)`.
All hypotheses of `exists_point_not_mem_projectiveZeroSet` hold simultaneously, yielding a point
in `ℙ¹(E)` avoiding every nonzero homogeneous quadratic over `ℚ`. -/
theorem exists_point_not_mem_projectiveZeroSet_rat_cubic_witness :
    Algebra.IsSeparable ℚ (AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ))) ∧
    2 < ENat.card ℚ ∧
    Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ))) =
      (1 + 2).choose 1 ∧
    ∃ P : Projectivization (AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)))
        (Fin 2 → AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ))),
      ∀ f : MvPolynomial (Fin 2) ℚ, f.IsHomogeneous 2 → f ≠ 0 →
        P ∉ f.projectiveZeroSet (AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ))) := by
  let p : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C 2
  let E := AdjoinRoot p
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C 2 (by decide)
  have hint : Algebra.IsIntegral ℚ E := AdjoinRoot.isIntegral_of_monic hp_monic
  have hsep : Algebra.IsSeparable ℚ E := Algebra.IsSeparable.of_integral ℚ E
  have hcard : 2 < ENat.card ℚ := by
    rw [ENat.card_eq_top_of_infinite]
    exact WithTop.coe_lt_top 2
  have hp_deg : p.natDegree = 3 := by
    dsimp only [p]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have hfin : Module.finrank ℚ E = (1 + 2).choose 1 := by
    have hpb := (AdjoinRoot.powerBasis (Fact.out : Irreducible p).ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim, hp_deg] at hpb
    simpa using hpb
  exact ⟨hsep, hcard, hfin, exists_point_not_mem_projectiveZeroSet hcard hfin⟩

/-- Joint intended-domain non-vacuity witness in the finite-field regime: `(n, d) = (2, 2)` over
`ZMod 3` with the degree-`6` separable extension `GaloisField 3 6`. All hypotheses of
`exists_point_not_mem_projectiveZeroSet` hold simultaneously, yielding a point in
`ℙ²(GaloisField 3 6)` avoiding every nonzero homogeneous quadratic over `ZMod 3`. -/
theorem exists_point_not_mem_projectiveZeroSet_zmodThree_witness :
    Algebra.IsSeparable (ZMod 3) (GaloisField 3 6) ∧
    2 < ENat.card (ZMod 3) ∧
    Module.finrank (ZMod 3) (GaloisField 3 6) = (2 + 2).choose 2 ∧
    ∃ P : Projectivization (GaloisField 3 6) (Fin 3 → GaloisField 3 6),
      ∀ f : MvPolynomial (Fin 3) (ZMod 3), f.IsHomogeneous 2 → f ≠ 0 →
        P ∉ f.projectiveZeroSet (GaloisField 3 6) := by
  have hsep : Algebra.IsSeparable (ZMod 3) (GaloisField 3 6) := inferInstance
  have hcard : 2 < ENat.card (ZMod 3) := by
    rw [ENat.card_eq_coe_fintype_card, ZMod.card]
    norm_num
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 6) = (2 + 2).choose 2 := by
    rw [GaloisField.finrank 3 (by decide)]
    decide
  exact ⟨hsep, hcard, hfin, exists_point_not_mem_projectiveZeroSet hcard hfin⟩

end Witnesses

end Papers.arxiv_2310_10361

