module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg,
"Hilbert coefficients of quadratic algebras", arXiv:2311.02860 (v1),
https://arxiv.org/abs/2311.02860. Original paper copyright (c) 2023
Ralf Fröberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_02860.GenericQuadrics
public import Papers.arxiv_2311_02860.GenericThreeFive
public import Papers.arxiv_2311_02860.GenericThreeFourKernel
public import Papers.arxiv_2311_02860.ThreeVarMonomial
public import Papers.arxiv_2311_02860.VeroneseSquare

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Hilbert Series, Hilbert Coefficients, and Stabilization for `R_{3, 4, s}`

Formalization of Theorem 9, Corollary 10 (including the errata repair `e_3 = 1 ≠ 4`), the lower
bound `φ(3) > 4` (`¬ VeroneseStabilizesAt k 3 r` for `r ≤ 4`), exact threshold `φ(3) = 5`, and
conditional threshold `φ(4) = 7` from Section 2 (`main.tex` lines 171–180 and 199) of Ralf
Fröberg, *Hilbert coefficients of quadratic algebras* (`arXiv:2311.02860v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2311.02860».quotientHilbertFun_genericQuadricIdeal_three_four_of_lt`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_genericQuadricIdeal_three_four_of_gt`,
  `Papers.«arxiv-2311.02860».quotientHilbertFun_genericQuadricIdeal_three_four_two_mul`,
  `Papers.«arxiv-2311.02860».hilbertSeriesTail_genericQuadricIdeal_three_four`,
  `Papers.«arxiv-2311.02860».hilbertSeriesPoly_genericQuadricIdeal_three_four`: Theorem 9, giving
  the exact graded Hilbert function, single-term tail `(3 * s - 1) * X ^ (2 * s)`, and Hilbert
  series polynomial of `R_{3, 4, s} = K[x, y, z] ⧸ (f_1, f_2, f_3, f_4)^s` for `1 ≤ s`.
* `Papers.«arxiv-2311.02860».finrank_quotient_genericQuadricIdeal_three_four_pow`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_genericQuadricIdeal_three_four`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_genericQuadricIdeal_three_four_nonneg`,
  `Papers.«arxiv-2311.02860».idealHilbertCoeff_genericQuadricIdeal_three_four_three_ne_four`:
  Corollary 10, proving `dim_K(R_{3, 4, s}) = C(2s + 2, 3) + (3s - 1)`, the repaired Hilbert
  coefficients `(8, 4, 3, 1)`, nonnegativity, and `e_3 = 1 ≠ 4` over `ℚ`.
* `Papers.«arxiv-2311.02860».not_veroneseStabilizesAt_three_of_le_four`,
  `Papers.«arxiv-2311.02860».minVeroneseQuadricCount_three_eq_five`,
  `Papers.«arxiv-2311.02860».minVeroneseQuadricCount_four_eq_seven_of_conjTwo`: non-stabilization
  lower bound `φ(3) > 4`, unconditional exact threshold `minVeroneseQuadricCount k 3 = 5`, and
  conditional `minVeroneseQuadricCount k 4 = 7` under Conjecture 2 Parts 2 and 3.

## Source correspondence

* `arXiv:2311.02860v1`, Section 2, Theorem 9 (lines 171–174):
  `quotientHilbertFun_genericQuadricIdeal_three_four_of_lt`,
  `quotientHilbertFun_genericQuadricIdeal_three_four_of_gt`,
  `quotientHilbertFun_genericQuadricIdeal_three_four_two_mul`,
  `hilbertSeriesTail_genericQuadricIdeal_three_four`,
  `hilbertSeriesPoly_genericQuadricIdeal_three_four`.
* `arXiv:2311.02860v1`, Section 2, Corollary 10 (lines 176–179):
  `finrank_quotient_genericQuadricIdeal_three_four_pow`,
  `idealHilbertCoeff_genericQuadricIdeal_three_four`,
  `idealHilbertCoeff_genericQuadricIdeal_three_four_nonneg`,
  `idealHilbertCoeff_genericQuadricIdeal_three_four_three_ne_four`.
* `arXiv:2311.02860v1`, Section 2, Question 2.1 (line 199):
  `not_veroneseStabilizesAt_three_of_le_four`, `minVeroneseQuadricCount_three_eq_five`,
  `minVeroneseQuadricCount_four_eq_seven_of_conjTwo`.
-/

public section

namespace Papers.arxiv_2311_02860

open Finset MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Low-degree and vanishing ranges for `R_{3, 4, s}` -/

section ThreeFourRanges

/-- In every degree `i < 2 * s`, the Hilbert function of `genericQuadricIdeal k 3 4 ^ s` equals
`Nat.choose (i + 2) 2`. -/
theorem quotientHilbertFun_genericQuadricIdeal_three_four_of_lt (k : Type*) [Field k]
    {s i : ℕ} (hi : i < 2 * s) :
    quotientHilbertFun (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4 ^ s) i =
      Nat.choose (i + 2) 2 := by
  rw [quotientHilbertFun_pow_of_le_idealOfVars_sq
      (isQuadraticIdeal_genericQuadricIdeal k 3 4).le_idealOfVars_sq hi,
    three_multichoose_eq_choose]

/-- In every degree `i ≥ 2 * s + 1`, the Hilbert function of `genericQuadricIdeal k 3 4 ^ s`
vanishes. -/
theorem quotientHilbertFun_genericQuadricIdeal_three_four_of_gt (k : Type*) [Field k] (s : ℕ)
    {i : ℕ} (hi : 2 * s + 1 ≤ i) :
    quotientHilbertFun (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4 ^ s) i = 0 := by
  let f : Fin 4 → MvPolynomial (Fin 3) k := ![X 0 ^ 2, X 1 ^ 2, X 2 ^ 2, X 0 * X 1]
  have hf : ∀ j, (f j).IsHomogeneous 2 := fun j ↦ by
    fin_cases j <;> dsimp only [f]
    · simpa using (isHomogeneous_X k (0 : Fin 3)).pow 2
    · simpa using (isHomogeneous_X k (1 : Fin 3)).pow 2
    · simpa using (isHomogeneous_X k (2 : Fin 3)).pow 2
    · simpa using (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k (1 : Fin 3))
  have hspan : Ideal.span (Set.range f) = squarefreeQuadMonomialIdeal k 3 {X 0 * X 1} := by
    rw [squarefreeQuadMonomialIdeal_def]
    congr 1
    ext p
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨j, rfl⟩ | rfl)
      · fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hle := quotientHilbertFun_genericQuadricIdeal_pow_le hf s i
  rw [hspan, quotientHilbertFun_three_single_edge_of_gt k s hi] at hle
  omega

end ThreeFourRanges

/-! ### 2. Degree-`2s` syzygy kernel analysis and exact Hilbert function `3s - 1` -/

section DegreeTwoMul

private lemma aeval_homogeneousComponent_eq_zero_of_aeval_eq_zero {K : Type*} [Field K]
    {n r : ℕ} {f : Fin r → MvPolynomial (Fin n) K} (hf : ∀ j, (f j).IsHomogeneous 2)
    {p : MvPolynomial (Fin r) K} (hp : MvPolynomial.aeval f p = 0) (d : ℕ) :
    MvPolynomial.aeval f (homogeneousComponent d p) = 0 := by
  ext α
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hα : α.degree = 2 * d
  · by_cases hdt : d ≤ p.totalDegree
    · have hsum_coeff : (MvPolynomial.aeval f p).coeff α =
          ∑ m ∈ Finset.range (p.totalDegree + 1),
            (MvPolynomial.aeval f (homogeneousComponent m p)).coeff α := by
        conv_lhs => rw [← sum_homogeneousComponent p, map_sum, coeff_sum]
      have hmem : d ∈ Finset.range (p.totalDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hdt)
      rw [Finset.sum_eq_single d
        (fun m _ hm ↦ by
          have hm_hom :
              (MvPolynomial.aeval f (homogeneousComponent m p)).IsHomogeneous (2 * m) :=
            (homogeneousComponent_isHomogeneous m p).aeval f hf
          exact hm_hom.coeff_eq_zero (by omega))
        (fun hnot ↦ absurd hmem hnot)] at hsum_coeff
      rw [← hsum_coeff, hp, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · rw [homogeneousComponent_eq_zero (n := d) (φ := p) (Nat.lt_of_not_le hdt), map_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · have hd_hom : (MvPolynomial.aeval f (homogeneousComponent d p)).IsHomogeneous (2 * d) :=
      (homogeneousComponent_isHomogeneous d p).aeval f hf
    exact hd_hom.coeff_eq_zero (by omega)

private lemma isUnit_of_isHomogeneous_zero {K : Type*} [Field K] {σ : Type*}
    {v : MvPolynomial σ K} (hv0 : v ≠ 0) (hv_hom : v.IsHomogeneous 0) : IsUnit v := by
  classical
  have hv_eq : v = C (v.coeff 0) := by
    ext α
    by_cases hα : α = 0
    · subst hα; simp
    · have hdeg : α.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff α).mp hα
      rw [hv_hom.coeff_eq_zero hdeg, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hα]
  have hc0 : v.coeff 0 ≠ 0 := fun hc ↦ hv0 <| by rw [hv_eq, hc, map_zero]
  rw [hv_eq]
  exact (Ne.isUnit hc0).map C

private noncomputable def mulHomogeneousMap {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) {d s : ℕ} (hP : P.IsHomogeneous d) (hds : d ≤ s) :
    homogeneousSubmodule (Fin n) K (s - d) →ₗ[K] homogeneousSubmodule (Fin n) K s where
  toFun q := ⟨P * q.1, (mem_homogeneousSubmodule s _).mpr <| by
    have hmul := hP.mul ((mem_homogeneousSubmodule (s - d) _).mp q.2)
    rwa [show d + (s - d) = s by omega] at hmul⟩
  map_add' q₁ q₂ := Subtype.ext (mul_add P q₁.1 q₂.1)
  map_smul' c q := Subtype.ext (mul_smul_comm c P q.1)

private lemma mulHomogeneousMap_injective {K : Type*} [Field K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} (hP_ne : P ≠ 0) {d s : ℕ} (hP : P.IsHomogeneous d)
    (hds : d ≤ s) :
    Function.Injective (mulHomogeneousMap P hP hds) := fun _ _ heq ↦
  Subtype.ext (mul_left_cancel₀ hP_ne (congrArg Subtype.val heq))

private lemma finrank_range_mulHomogeneousMap {K : Type*} [Field K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} (hP_ne : P ≠ 0) {d s : ℕ} (hP : P.IsHomogeneous d)
    (hds : d ≤ s) :
    Module.finrank K (LinearMap.range (mulHomogeneousMap P hP hds)) =
      n.multichoose (s - d) := by
  rw [← (LinearEquiv.ofInjective (mulHomogeneousMap P hP hds)
      (mulHomogeneousMap_injective hP_ne hP hds)).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]

private lemma range_mulHomogeneousMap_inf_eq {K : Type*} [Field K] {n : ℕ}
    {H G : MvPolynomial (Fin n) K} (hH_ne : H ≠ 0) (hG_ne : G ≠ 0)
    (hH_prime : Prime H) (hndvd : ¬ H ∣ G) {d e s : ℕ}
    (hH_hom : H.IsHomogeneous d) (hG_hom : G.IsHomogeneous e) (hde : d + e ≤ s) :
    LinearMap.range (mulHomogeneousMap H hH_hom (by omega : d ≤ s)) ⊓
        LinearMap.range (mulHomogeneousMap G hG_hom (by omega : e ≤ s)) =
      LinearMap.range (mulHomogeneousMap (H * G) (hH_hom.mul hG_hom) hde) := by
  apply le_antisymm
  · rintro v ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hHa : H * a.1 = v.1 := congrArg Subtype.val ha
    have hGb : G * b.1 = v.1 := congrArg Subtype.val hb
    have hdvd_Gb : H ∣ G * b.1 := ⟨a.1, hGb.trans hHa.symm⟩
    obtain ⟨c, hc⟩ := (hH_prime.dvd_or_dvd hdvd_Gb).resolve_left hndvd
    have hv_eq : (H * G) * c = v.1 := by
      calc (H * G) * c = G * (H * c) := by ring
        _ = G * b.1 := by rw [← hc]
        _ = v.1 := hGb
    have hHG_ne : H * G ≠ 0 := mul_ne_zero hH_ne hG_ne
    have hc_mem : c ∈ homogeneousSubmodule (Fin n) K (s - (d + e)) := by
      rw [mem_homogeneousSubmodule]
      by_cases hv0 : v.1 = 0
      · have hc0 : c = 0 := (mul_eq_zero.mp (hv_eq.trans hv0)).resolve_left hHG_ne
        rw [hc0]; exact isHomogeneous_zero _ _ _
      · have hc0 : c ≠ 0 := fun h ↦ hv0 <| by rw [← hv_eq, h, mul_zero]
        have hv_hom := (mem_homogeneousSubmodule s _).mp v.2
        have hc_hom := (hv_eq ▸ hv_hom).of_mul_right hHG_ne
        have hdeg := congrArg totalDegree hv_eq
        rw [hv_hom.totalDegree hv0, totalDegree_mul_of_isDomain hHG_ne hc0,
          (hH_hom.mul hG_hom).totalDegree hHG_ne] at hdeg
        rwa [show c.totalDegree = s - (d + e) by omega] at hc_hom
    exact ⟨⟨c, hc_mem⟩, Subtype.ext hv_eq⟩
  · rintro _ ⟨c, rfl⟩
    refine ⟨⟨⟨G * c.1, (mem_homogeneousSubmodule (s - d) _).mpr ?_⟩, Subtype.ext ?_⟩,
      ⟨⟨H * c.1, (mem_homogeneousSubmodule (s - e) _).mpr ?_⟩, Subtype.ext ?_⟩⟩
    · have hmul := hG_hom.mul ((mem_homogeneousSubmodule (s - (d + e)) _).mp c.2)
      rwa [show e + (s - (d + e)) = s - d by omega] at hmul
    · change H * (G * c.1) = H * G * c.1
      rw [mul_assoc]
    · have hmul := hH_hom.mul ((mem_homogeneousSubmodule (s - (d + e)) _).mp c.2)
      rwa [show d + (s - (d + e)) = s - e by omega] at hmul
    · change G * (H * c.1) = H * G * c.1
      rw [← mul_assoc, mul_comm G H]

private lemma finrank_ker_gradedQuadAevalMap_of_ker_eq_span {K : Type*} [Field K]
    {F : Fin 4 → MvPolynomial (Fin 3) K} (hF : ∀ j, (F j).IsHomogeneous 2)
    {H : MvPolynomial (Fin 4) K} (hH_ne : H ≠ 0) {d : ℕ} (hH_hom : H.IsHomogeneous d)
    (hker_eq : RingHom.ker (MvPolynomial.aeval F).toRingHom = Ideal.span {H}) (s : ℕ) :
    Module.finrank K (LinearMap.ker (gradedQuadAevalMap hF s)) =
      if s < d then 0 else Nat.choose (s - d + 3) 3 := by
  by_cases hsd : s < d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsd h]
    have hbot : LinearMap.ker (gradedQuadAevalMap hF s) = ⊥ := by
      rw [eq_bot_iff]
      rintro p hp
      rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
        gradedQuadAevalMap_apply] at hp
      have hmem : p.1 ∈ Ideal.span {H} := by
        rw [← hker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        exact hp
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      rw [Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
      by_contra hp0
      have hq0 : q ≠ 0 := fun h ↦ hp0 <| by rw [hq, h, mul_zero]
      have hp_deg : p.1.totalDegree = s := ((mem_homogeneousSubmodule s _).mp p.2).totalDegree hp0
      have hd := congrArg totalDegree hq
      rw [hp_deg, totalDegree_mul_of_isDomain hH_ne hq0, hH_hom.totalDegree hH_ne] at hd
      omega
    rw [hbot, finrank_bot]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsd]
    have hds : d ≤ s := Nat.le_of_not_lt hsd
    have hH_ker : MvPolynomial.aeval F H = 0 := by
      have hmem : H ∈ RingHom.ker (MvPolynomial.aeval F).toRingHom := by
        rw [hker_eq]; exact Ideal.subset_span (Set.mem_singleton H)
      simpa [RingHom.mem_ker] using hmem
    let mulH : homogeneousSubmodule (Fin 4) K (s - d) →ₗ[K]
        LinearMap.ker (gradedQuadAevalMap hF s) :=
      { toFun := fun q ↦ ⟨mulHomogeneousMap H hH_hom hds q, by
          rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
            gradedQuadAevalMap_apply]
          change MvPolynomial.aeval F (H * q.1) = 0
          rw [map_mul, hH_ker, zero_mul]⟩
        map_add' := fun q₁ q₂ ↦ Subtype.ext (map_add (mulHomogeneousMap H hH_hom hds) q₁ q₂)
        map_smul' := fun c q ↦ Subtype.ext (map_smul (mulHomogeneousMap H hH_hom hds) c q) }
    have hbij : Function.Bijective mulH := by
      refine ⟨fun q₁ q₂ heq ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
      · exact mulHomogeneousMap_injective hH_ne hH_hom hds (congrArg Subtype.val heq)
      · rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
          gradedQuadAevalMap_apply] at hp
        have hmem : p.1 ∈ Ideal.span {H} := by
          rw [← hker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
          exact hp
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
        have hq_mem : q ∈ homogeneousSubmodule (Fin 4) K (s - d) := by
          rw [mem_homogeneousSubmodule]
          by_cases hp0 : p.1 = 0
          · have hq0 : q = 0 := (mul_eq_zero.mp (hq.symm.trans hp0)).resolve_left hH_ne
            rw [hq0]; exact isHomogeneous_zero _ _ _
          · have hq0 : q ≠ 0 := fun h ↦ hp0 <| by rw [hq, h, mul_zero]
            have hp_hom := (mem_homogeneousSubmodule s _).mp p.2
            have hq_hom := (hq ▸ hp_hom).of_mul_right hH_ne
            have hd := congrArg totalDegree hq
            rw [hp_hom.totalDegree hp0, totalDegree_mul_of_isDomain hH_ne hq0,
              hH_hom.totalDegree hH_ne] at hd
            rwa [show q.totalDegree = s - d by omega] at hq_hom
        exact ⟨⟨q, hq_mem⟩, Subtype.ext <| Subtype.ext hq.symm⟩
    rw [← (LinearEquiv.ofBijective mulH hbij).finrank_eq,
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
      four_multichoose_eq_choose]

/-- **Theorem 9 (degree-`2 * s` value)**: over `GenericQuadricField k 3 4`, for every `1 ≤ s`,
the degree-`(2 * s)` Hilbert function of `genericQuadricIdeal k 3 4 ^ s` equals `3 * s - 1`. -/
theorem quotientHilbertFun_genericQuadricIdeal_three_four_two_mul (k : Type*) [Field k]
    {s : ℕ} (hs : 1 ≤ s) :
    quotientHilbertFun (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4 ^ s) (2 * s) =
      3 * s - 1 := by
  let K := GenericQuadricField k 3 4
  let F := genericQuadric k 3 4
  have hF : ∀ j, (F j).IsHomogeneous 2 := isHomogeneous_genericQuadric k 3 4
  have hrange_lb : ∀ t : ℕ, 1 ≤ t →
      2 * t ^ 2 + 2 ≤ Module.finrank K (LinearMap.range (gradedQuadAevalMap hF t)) := by
    intro t ht
    have hle := quotientHilbertFun_genericQuadricIdeal_pow_le
      (isHomogeneous_specialThreeFourQuadrics k) t (2 * t)
    rw [quotientHilbertFun_specialThreeFour_two_mul k ht] at hle
    have hcomp := quotientHilbertFun_pow_add_finrank_range_gradedQuadAevalMap hF t
    rw [← genericQuadricIdeal_def, three_multichoose_eq_choose, choose_two_mul_add_two_eq] at hcomp
    dsimp only [K]
    omega
  have hker3_zero : Module.finrank K (LinearMap.ker (gradedQuadAevalMap hF 3)) = 0 := by
    have h1 := hrange_lb 3 (by decide)
    have h2 := finrank_range_add_finrank_ker_gradedQuadAevalMap hF 3
    rw [four_multichoose_eq_choose] at h2
    have hc6 : Nat.choose (3 + 3) 3 = 20 := by decide
    dsimp only [K] at h1 ⊢
    omega
  have hker3_bot : LinearMap.ker (gradedQuadAevalMap hF 3) = ⊥ :=
    Submodule.finrank_eq_zero.mp hker3_zero
  have hker11_pos : 88 ≤ Module.finrank K (LinearMap.ker (gradedQuadAevalMap hF 11)) := by
    have h1 := finrank_range_add_finrank_ker_gradedQuadAevalMap hF 11
    rw [four_multichoose_eq_choose] at h1
    have hle_codom : Module.finrank K (LinearMap.range (gradedQuadAevalMap hF 11)) ≤
        Nat.choose 24 2 := by
      have hsub := Submodule.finrank_le (LinearMap.range (gradedQuadAevalMap hF 11))
      rwa [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
        three_multichoose_eq_choose] at hsub
    have hc14 : Nat.choose (11 + 3) 3 = 364 := by decide
    have hc24 : Nat.choose 24 2 = 276 := by decide
    dsimp only [K] at hle_codom ⊢
    omega
  have hex_hom_ker : ∃ d : ℕ, ∃ h : MvPolynomial (Fin 4) K,
      h ≠ 0 ∧ h.IsHomogeneous d ∧ MvPolynomial.aeval F h = 0 := by
    have hne_bot : LinearMap.ker (gradedQuadAevalMap hF 11) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker11_pos
      omega
    obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    refine ⟨11, p.1, Subtype.coe_ne_coe.mpr hp_ne, (mem_homogeneousSubmodule 11 _).mp p.2, ?_⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, gradedQuadAevalMap_apply]
      at hp_mem
    exact hp_mem
  classical
  set d := Nat.find hex_hom_ker with hd_def
  have hfind := Nat.find_spec hex_hom_ker
  rw [← hd_def] at hfind
  obtain ⟨H, hH_ne, hH_hom, hH_ker⟩ := hfind
  have hd_ge4 : 4 ≤ d := by
    by_contra hlt3
    have hd3 : d ≤ 3 := by omega
    let H' : MvPolynomial (Fin 4) K := (X 0 : MvPolynomial (Fin 4) K) ^ (3 - d) * H
    have hX_ne : (X 0 : MvPolynomial (Fin 4) K) ^ (3 - d) ≠ 0 := pow_ne_zero _ (X_ne_zero 0)
    have hH'_ne : H' ≠ 0 := mul_ne_zero hX_ne hH_ne
    have hH'_hom : H'.IsHomogeneous 3 := by
      have hm := ((isHomogeneous_X K (0 : Fin 4)).pow (3 - d)).mul hH_hom
      simpa only [one_mul, show 3 - d + d = 3 by omega] using hm
    have hH'_ker : MvPolynomial.aeval F H' = 0 := by
      rw [map_mul, hH_ker, mul_zero]
    have hmem3 : (⟨H', (mem_homogeneousSubmodule 3 _).mpr hH'_hom⟩ :
        homogeneousSubmodule (Fin 4) K 3) ∈ LinearMap.ker (gradedQuadAevalMap hF 3) := by
      rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, gradedQuadAevalMap_apply]
      exact hH'_ker
    rw [hker3_bot, Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero] at hmem3
    exact hH'_ne hmem3
  let p : Ideal (MvPolynomial (Fin 4) K) := RingHom.ker (MvPolynomial.aeval F).toRingHom
  have hp_prime : p.IsPrime := RingHom.ker_isPrime (MvPolynomial.aeval F).toRingHom
  have hH_mem_p : H ∈ p := by simpa [p, RingHom.mem_ker] using hH_ker
  have hH_not_unit : ¬ IsUnit H := by
    rintro ⟨u, hu⟩
    have hmul1 : H * ((u⁻¹ : (MvPolynomial (Fin 4) K)ˣ) : MvPolynomial (Fin 4) K) = 1 :=
      hu ▸ Units.mul_inv u
    have hdeg := congrArg totalDegree hmul1
    have hu_ne : ((u⁻¹ : (MvPolynomial (Fin 4) K)ˣ) : MvPolynomial (Fin 4) K) ≠ 0 :=
      Units.ne_zero _
    rw [totalDegree_mul_of_isDomain hH_ne hu_ne, hH_hom.totalDegree hH_ne, totalDegree_one] at hdeg
    omega
  have hH_irr : Irreducible H := by
    refine ⟨hH_not_unit, fun {u v} huv ↦ ?_⟩
    have hu_ne : u ≠ 0 := fun h ↦ hH_ne (by rw [huv, h, zero_mul])
    have hv_ne : v ≠ 0 := fun h ↦ hH_ne (by rw [huv, h, mul_zero])
    have hu_hom : u.IsHomogeneous u.totalDegree := (huv ▸ hH_hom).of_mul_left hv_ne
    have hv_hom : v.IsHomogeneous v.totalDegree := (huv ▸ hH_hom).of_mul_right hu_ne
    have hdeg_uv : u.totalDegree + v.totalDegree = d := by
      have hdeg := congrArg totalDegree huv
      rw [hH_hom.totalDegree hH_ne, totalDegree_mul_of_isDomain hu_ne hv_ne] at hdeg
      exact hdeg.symm
    have huv_mem : u * v ∈ p := huv ▸ hH_mem_p
    rcases hp_prime.mem_or_mem huv_mem with hu_p | hv_p
    · have hdu : d ≤ u.totalDegree :=
        Nat.find_min' hex_hom_ker ⟨u, hu_ne, hu_hom, by simpa [p, RingHom.mem_ker] using hu_p⟩
      have hv0 : v.totalDegree = 0 := by omega
      exact Or.inr (isUnit_of_isHomogeneous_zero hv_ne (hv0 ▸ hv_hom))
    · have hdv : d ≤ v.totalDegree :=
        Nat.find_min' hex_hom_ker ⟨v, hv_ne, hv_hom, by simpa [p, RingHom.mem_ker] using hv_p⟩
      have hu0 : u.totalDegree = 0 := by omega
      exact Or.inl (isUnit_of_isHomogeneous_zero hu_ne (hu0 ▸ hu_hom))
  have hH_prime : Prime H := irreducible_iff_prime.mp hH_irr
  have hp_eq : p = Ideal.span {H} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hH_mem_p))
    by_contra hnot
    obtain ⟨g₀, hg₀_p, hg₀_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hex_comp : ∃ e : ℕ, homogeneousComponent e g₀ ∉ Ideal.span {H} := by
      by_contra hall
      push Not at hall
      refine hg₀_not ?_
      rw [← sum_homogeneousComponent g₀]
      exact Ideal.sum_mem _ fun e _ ↦ hall e
    obtain ⟨e, he_not⟩ := hex_comp
    let G := homogeneousComponent e g₀
    have hG_ne : G ≠ 0 := fun h ↦ he_not <| by
      change G ∈ Ideal.span {H}; rw [h]; exact Ideal.zero_mem _
    have hG_hom : G.IsHomogeneous e := homogeneousComponent_isHomogeneous e g₀
    have hG_ker : MvPolynomial.aeval F G = 0 :=
      aeval_homogeneousComponent_eq_zero_of_aeval_eq_zero hF
        (by simpa [p, RingHom.mem_ker] using hg₀_p) e
    have he_ge : d ≤ e := Nat.find_min' hex_hom_ker ⟨G, hG_ne, hG_hom, hG_ker⟩
    have hndvd : ¬ H ∣ G := fun hdvd ↦ he_not (Ideal.mem_span_singleton.mpr hdvd)
    let t := d * e + d + e
    have ht_ge1 : 1 ≤ t := by omega
    have hde_le : d + e ≤ t := by omega
    let KH := LinearMap.range (mulHomogeneousMap H hH_hom (by omega : d ≤ t))
    let KG := LinearMap.range (mulHomogeneousMap G hG_hom (by omega : e ≤ t))
    have hKH_le : KH ≤ LinearMap.ker (gradedQuadAevalMap hF t) := by
      rintro _ ⟨q, rfl⟩
      rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, gradedQuadAevalMap_apply]
      change MvPolynomial.aeval F (H * q.1) = 0
      rw [map_mul, hH_ker, zero_mul]
    have hKG_le : KG ≤ LinearMap.ker (gradedQuadAevalMap hF t) := by
      rintro _ ⟨q, rfl⟩
      rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, gradedQuadAevalMap_apply]
      change MvPolynomial.aeval F (G * q.1) = 0
      rw [map_mul, hG_ker, zero_mul]
    have hsup_le : Module.finrank K ↥(KH ⊔ KG) ≤
        Module.finrank K ↥(LinearMap.ker (gradedQuadAevalMap hF t)) :=
      Submodule.finrank_mono (sup_le hKH_le hKG_le)
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq KH KG
    have hinf_eq : KH ⊓ KG =
        LinearMap.range (mulHomogeneousMap (H * G) (hH_hom.mul hG_hom) hde_le) :=
      range_mulHomogeneousMap_inf_eq hH_ne hG_ne hH_prime hndvd hH_hom hG_hom hde_le
    rw [hinf_eq, finrank_range_mulHomogeneousMap (mul_ne_zero hH_ne hG_ne)
        (hH_hom.mul hG_hom) hde_le,
      finrank_range_mulHomogeneousMap hH_ne hH_hom (by omega : d ≤ t),
      finrank_range_mulHomogeneousMap hG_ne hG_hom (by omega : e ≤ t),
      four_multichoose_eq_choose, four_multichoose_eq_choose,
      four_multichoose_eq_choose] at hsup_eq
    have hrk_t := finrank_range_add_finrank_ker_gradedQuadAevalMap hF t
    rw [four_multichoose_eq_choose] at hrk_t
    have hlb_t := hrange_lb t ht_ge1
    dsimp only [K] at hsup_eq hsup_le hlb_t
    have hch_t := six_mul_choose_add_three t
    have hch_d := six_mul_choose_add_three (t - d)
    have hch_e := six_mul_choose_add_three (t - e)
    have hch_de := six_mul_choose_add_three (t - (d + e))
    zify [show d ≤ t by omega, show e ≤ t by omega, hde_le] at hch_t hch_d hch_e hch_de
    zify at hsup_eq hsup_le hrk_t hlb_t
    have hdiff : 6 * (2 * (t : ℤ) ^ 2 + 2) ≤ 3 * (d : ℤ) * (e : ℤ) *
        (2 * (t : ℤ) + 4 - (d : ℤ) - (e : ℤ)) := by
      nlinarith
    have hcontrad : 3 * (d : ℤ) * (e : ℤ) * (2 * (t : ℤ) + 4 - (d : ℤ) - (e : ℤ)) <
        6 * (2 * (t : ℤ) ^ 2 + 2) := by
      have hd4z : (4 : ℤ) ≤ d := by exact_mod_cast hd_ge4
      have he4z : (4 : ℤ) ≤ e := by exact_mod_cast (show 4 ≤ e by omega)
      have htz : (t : ℤ) = (d : ℤ) * (e : ℤ) + (d : ℤ) + (e : ℤ) := by
        dsimp only [t]; push_cast; ring
      nlinarith
    omega
  have hd_eq4 : d = 4 := by
    have hker11 := finrank_ker_gradedQuadAevalMap_of_ker_eq_span hF hH_ne hH_hom hp_eq 11
    dsimp only [K] at hker11_pos
    by_cases h11 : 11 < d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h11 h] at hker11
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h11] at hker11
      by_contra hne4
      have hd5 : 5 ≤ d := by omega
      have hle84 : Nat.choose (11 - d + 3) 3 ≤ Nat.choose 9 3 :=
        Nat.choose_le_choose 3 (by omega)
      have hc9 : Nat.choose 9 3 = 84 := by decide
      omega
  have hker_s := finrank_ker_gradedQuadAevalMap_of_ker_eq_span hF hH_ne (hd_eq4 ▸ hH_hom) hp_eq s
  have hker_s' : Module.finrank (GenericQuadricField k 3 4)
      (LinearMap.ker (gradedQuadAevalMap hF s)) =
      if s < 4 then 0 else Nat.choose (s - 1) 3 := by
    change Module.finrank K (LinearMap.ker (gradedQuadAevalMap hF s)) = _
    rw [hker_s]
    split_ifs with hs4
    · rfl
    · rw [show s - 4 + 3 = s - 1 by omega]
  have h1 := quotientHilbertFun_pow_add_finrank_range_gradedQuadAevalMap hF s
  have h2 := finrank_range_add_finrank_ker_gradedQuadAevalMap hF s
  rw [← genericQuadricIdeal_def, three_multichoose_eq_choose] at h1
  rw [four_multichoose_eq_choose, hker_s'] at h2
  have hdiff := choose_two_mul_add_two_sub_three_four hs
  omega

end DegreeTwoMul

/-! ### 3. Theorem 9, Corollary 10, and stabilization lower bound `φ(3) > 4` -/

section TheoremNineCorollaryTen

/-- **Theorem 9 (high-degree tail)**: for every field `k` and `1 ≤ s`, the high-degree Hilbert
series tail `H_s` of `genericQuadricIdeal k 3 4` equals `(3 * s - 1) * X ^ (2 * s)`. -/
theorem hilbertSeriesTail_genericQuadricIdeal_three_four (k : Type*) [Field k] {s : ℕ}
    (hs : 1 ≤ s) :
    hilbertSeriesTail (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4) s =
      Polynomial.C (3 * (s : ℤ) - 1) * Polynomial.X ^ (2 * s) := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (n := 3) (r := 4) (by decide)
  have htail := hilbertSeriesTail_eq_C_mul_X_pow_two_mul (isHomogeneous_genericQuadricIdeal k 3 4)
    (quotientHilbertFun_genericQuadricIdeal_three_four_two_mul k hs)
    (fun _ hi ↦ quotientHilbertFun_genericQuadricIdeal_three_four_of_gt k s hi)
  rwa [Int.ofNat_sub (by omega : 1 ≤ 3 * s), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at htail

/-- **Theorem 9 (full Hilbert series polynomial)**: for every field `k` and `1 ≤ s`,
`hilbertSeriesPoly` of `MvPolynomial (Fin 3) (GenericQuadricField k 3 4) ⧸
genericQuadricIdeal k 3 4 ^ s` equals `∑ i < 2s, C(i + 2, 2) t^i + (3s - 1) t^{2s}`. -/
theorem hilbertSeriesPoly_genericQuadricIdeal_three_four (k : Type*) [Field k] {s : ℕ}
    (hs : 1 ≤ s) :
    hilbertSeriesPoly (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4 ^ s) =
      (∑ i ∈ Finset.range (2 * s),
        Polynomial.C (Nat.choose (i + 2) 2 : ℤ) * Polynomial.X ^ i) +
        Polynomial.C (3 * (s : ℤ) - 1) * Polynomial.X ^ (2 * s) := by
  rw [hilbertSeriesPoly_pow_eq_add_hilbertSeriesTail,
    hilbertSeriesTail_genericQuadricIdeal_three_four k hs]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Polynomial.C_mul_X_pow_eq_monomial,
    quotientHilbertFun_genericQuadricIdeal_three_four_of_lt k (Finset.mem_range.mp hi)]

/-- For every field `k` and `1 ≤ s`, the dimension of
`MvPolynomial (Fin 3) (GenericQuadricField k 3 4) ⧸ genericQuadricIdeal k 3 4 ^ s` equals
`Nat.choose (2 * s + 2) 3 + (3 * s - 1)`. -/
theorem finrank_quotient_genericQuadricIdeal_three_four_pow (k : Type*) [Field k] {s : ℕ}
    (hs : 1 ≤ s) :
    Module.finrank (GenericQuadricField k 3 4)
      (MvPolynomial (Fin 3) (GenericQuadricField k 3 4) ⧸ genericQuadricIdeal k 3 4 ^ s) =
      Nat.choose (2 * s + 2) 3 + (3 * s - 1) := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (n := 3) (r := 4) (by decide)
  have hcast := finrank_quotient_pow_eq_choose_add_eval_one_tail
    (isHomogeneous_genericQuadricIdeal k 3 4)
    (isQuadraticIdeal_genericQuadricIdeal k 3 4).le_idealOfVars_sq hs
  rw [hilbertSeriesTail_genericQuadricIdeal_three_four k hs,
    show 2 * s - 1 + 3 = 2 * s + 2 by omega] at hcast
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one] at hcast
  have hcast' : ((Module.finrank (GenericQuadricField k 3 4)
      (MvPolynomial (Fin 3) (GenericQuadricField k 3 4) ⧸ genericQuadricIdeal k 3 4 ^ s) : ℕ) :
      ℤ) =
      ((Nat.choose (2 * s + 2) 3 + (3 * s - 1) : ℕ) : ℤ) := by
    rw [hcast, Nat.cast_add, Int.ofNat_sub (by omega : 1 ≤ 3 * s)]
    push_cast
    rfl
  exact Nat.cast_injective hcast'

/-- **Corollary 10 (repaired Hilbert coefficients)**: over every field `k`, the Hilbert
coefficients `(e_0, e_1, e_2, e_3)` of `genericQuadricIdeal k 3 4` equal `(8, 4, 3, 1)`. -/
theorem idealHilbertCoeff_genericQuadricIdeal_three_four (k : Type*) [Field k] :
    idealHilbertCoeff (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4) 0 = 8 ∧
      idealHilbertCoeff (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4) 1 = 4 ∧
      idealHilbertCoeff (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4) 2 = 3 ∧
      idealHilbertCoeff (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4) 3 = 1 := by
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (n := 3) (r := 4) (by decide)
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 8 | 1 => 4 | 2 => 3 | 3 => 1 | _ => 0
  have hev : ∃ s₀ ≥ 1, ∀ s ≥ s₀,
      (Module.finrank (GenericQuadricField k 3 4)
        (MvPolynomial (Fin 3) (GenericQuadricField k 3 4) ⧸
          genericQuadricIdeal k 3 4 ^ s) : ℤ) =
        ∑ i ∈ Finset.range (3 + 1),
          (-1 : ℤ) ^ i * e i * (Nat.choose (s + 3 - i - 1) (3 - i) : ℤ) := by
    refine ⟨1, le_rfl, fun s hs ↦ ?_⟩
    rw [finrank_quotient_genericQuadricIdeal_three_four_pow k hs, Nat.cast_add,
      Int.ofNat_sub (by omega : 1 ≤ 3 * s), show 2 * s + 2 = 2 * s - 1 + 3 by omega,
      choose_two_mul_sub_one_add_three hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, e]
    rw [show s + 3 - 0 - 1 = s + 2 by omega, show s + 3 - 1 - 1 = s + 1 by omega,
      show s + 3 - 2 - 1 = s by omega, show s + 3 - 3 - 1 = s - 1 by omega,
      show (3 - 2 : ℕ) = 1 from rfl, show (3 - 3 : ℕ) = 0 from rfl,
      Nat.choose_one_right, Nat.choose_zero_right]
    push_cast
    ring
  have hcoeff := fun {i : ℕ} (hi : i ≤ 3) ↦
    idealHilbertCoeff_eq_of_eventually_finrank_eq (isHomogeneous_genericQuadricIdeal k 3 4) hev hi
  exact ⟨hcoeff (by decide), hcoeff (by decide), hcoeff (by decide), hcoeff (by decide)⟩

/-- All Hilbert coefficients `e_i` (`i ≤ 3`) of `genericQuadricIdeal k 3 4` are nonnegative. -/
theorem idealHilbertCoeff_genericQuadricIdeal_three_four_nonneg (k : Type*) [Field k] {i : ℕ}
    (hi : i ≤ 3) :
    0 ≤ idealHilbertCoeff (GenericQuadricField k 3 4) 3 (genericQuadricIdeal k 3 4) i := by
  obtain ⟨h0, h1, h2, h3⟩ := idealHilbertCoeff_genericQuadricIdeal_three_four k
  interval_cases i <;> omega

/-- Over `ℚ`, the third Hilbert coefficient `e_3` of `genericQuadricIdeal ℚ 3 4` equals `1`,
refuting the printed value `4` in Corollary 10 (`main.tex` line 178). -/
theorem idealHilbertCoeff_genericQuadricIdeal_three_four_three_ne_four :
    idealHilbertCoeff (GenericQuadricField ℚ 3 4) 3 (genericQuadricIdeal ℚ 3 4) 3 ≠ 4 := by
  rw [(idealHilbertCoeff_genericQuadricIdeal_three_four ℚ).2.2.2]
  decide

/-- **Stabilization lower bound `φ(3) > 4`**: for every field `k` and every `r ≤ 4`, `r` generic
quadratic forms in `3` variables do not stabilize at the Veronese powers `(x_0, x_1, x_2)^{2s}`. -/
theorem not_veroneseStabilizesAt_three_of_le_four (k : Type*) [Field k] {r : ℕ} (hr : r ≤ 4) :
    ¬ VeroneseStabilizesAt k 3 r := by
  rw [veroneseStabilizesAt_iff]
  rintro ⟨s₀, hs₀, hs_eq⟩
  have hmono := genericQuadricIdeal_mono (k := k) (n := 3) hr s₀ (2 * s₀)
  rw [hs_eq s₀ le_rfl,
    quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl le_rfl,
    quotientHilbertFun_genericQuadricIdeal_three_four_two_mul k hs₀] at hmono
  omega

/-- **Exact stabilization threshold `φ(3) = 5`**: over every field `k`, the minimal number of
generic quadratic forms in `3` variables stabilizing to `(x_0, x_1, x_2)^{2s}` is `5`. -/
theorem minVeroneseQuadricCount_three_eq_five (k : Type*) [Field k] :
    minVeroneseQuadricCount k 3 = 5 :=
  minVeroneseQuadricCount_three_eq_of_forall_lt k fun _ hr ↦
    not_veroneseStabilizesAt_three_of_le_four k (Nat.lt_succ_iff.mp hr)

/-- **Conditional stabilization threshold `φ(4) = 7`**: assuming `ConjTwoPart2 k` (`R_{4, 6, s}`)
and `ConjTwoPart3 k` (`R_{4, 7, s}`), `minVeroneseQuadricCount k 4 = 7`. -/
theorem minVeroneseQuadricCount_four_eq_seven_of_conjTwo (k : Type*) [Field k]
    (h2 : ConjTwoPart2 k) (h3 : ConjTwoPart3 k) :
    minVeroneseQuadricCount k 4 = 7 := by
  refine minVeroneseQuadricCount_eq_iff.mpr
    ⟨veroneseStabilizesAt_four_seven_of_conjTwoPart3 k h3, fun r hr hstab ↦ ?_⟩
  rw [veroneseStabilizesAt_iff] at hstab
  obtain ⟨s₀, _, hs_eq⟩ := hstab
  let s := max s₀ 4
  have hs4 : 4 ≤ s := le_max_right s₀ 4
  have hmono := genericQuadricIdeal_mono (k := k) (n := 4) (Nat.le_of_lt_succ hr) s (2 * s)
  rw [hs_eq s (le_max_left s₀ 4),
    quotientHilbertFun_eq_zero_of_pow_idealOfVars_le le_rfl le_rfl] at hmono
  have hzero : quotientHilbertFun (GenericQuadricField k 4 6) 4
      (genericQuadricIdeal k 4 6 ^ s) (2 * s) = 0 := Nat.eq_zero_of_le_zero hmono
  have := isArtinianRing_quotient_genericQuadricIdeal_of_le (k := k) (by decide : 4 ≤ 6)
  have htail := (conjTwoPart2_iff_tail k).mp h2 s hs4
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff (2 * s)) htail
  rw [coeff_hilbertSeriesTail_of_ge (isHomogeneous_genericQuadricIdeal k 4 6) s le_rfl, hzero,
    Nat.cast_zero, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    at hcoeff
  omega

end TheoremNineCorollaryTen

end Papers.arxiv_2311_02860
