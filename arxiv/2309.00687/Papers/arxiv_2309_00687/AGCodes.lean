module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Erdélyi, Pál Hegedűs, Sándor Z.
   Kiss, Gábor P. Nagy, "On Linear Codes with Random Multiplier Vectors and the Maximum Trace
   Dimension Property", arXiv:2309.00687 (v1), https://arxiv.org/abs/2309.00687v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2309_00687.DefectBound
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Differential.LocalOrder
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

import Mathlib.FieldTheory.Finite.Basic

/-!
# Algebraic Geometry Codes and Maximum Trace Dimension Probability Bound

This module formalizes Section 6 and Theorem 2 from Section 1 of M. Erdélyi, P. Hegedűs,
S. Z. Kiss, and G. P. Nagy,
*On Linear Codes with Random Multiplier Vectors and the Maximum Trace Dimension Property*
(`arXiv:2309.00687v1`).

Using `TauCeti`'s algebraic function field, divisor, Riemann–Roch space, and Weil differential
infrastructure, we formalize:
* `E`-linear evaluation of sections $f \in \mathscr{L}(G)$ at rational places $P$ outside the
  support of $G$ (`evalAtRationalPlace`), together with its vanishing criterion
  `evalAtRationalPlace_eq_zero_iff`;
* the place-sum divisor $D = P_1 + \dots + P_n$ (`placeSumDivisor`), its coefficients, degree
  $\deg(D) = n$ (`degree_placeSumDivisor`), and support disjointness criterion
  (`disjoint_support_placeSumDivisor_iff`);
* the functional algebraic geometry evaluation map (`functionalAGEvalMap`) and functional AG code
  $C_L(D, G)$ (`functionalAGCode`), its kernel $\mathscr{L}(G - D)$ (`ker_functionalAGEvalMap`),
  and the exact dimension identity $\dim_E(C_L(D, G)) + \ell(G - D) = \ell(G)$
  (`finrank_functionalAGCode_add_dim_sub`);
* the differential algebraic geometry evaluation map (`differentialAGEvalMap`) and differential AG
  code $C_\Omega(D, G)$ (`differentialAGCode`) defined via local components of Weil differentials in
  $\Omega_K(G - D)$, its kernel $\Omega_K(G)$ (`ker_differentialAGEvalMap`), the Euclidean duality
  $C_\Omega(D, G) = C_L(D, G)^\perp$ (`differentialAGCode_eq_euclideanDual_functionalAGCode`), and
  the canonical-divisor representation $C_\Omega(D, G) = C_L(D, K + D - G)$
  (`exists_canonicalDivisor_differentialAGCode_eq_functionalAGCode`);
* the Riemann–Roch dimension lower bound, exact dimension formula, and dimension upper bound for
  $C_L(D, G)$, the designed minimum distance $\delta_L = n - \deg(G)$ (`designedMinDist`), the
  minimum distance lower bound $d(C_L(D, G)) \ge n - \deg(G)$
  (`designedMinDist_le_hammingMinDist_functionalAGCode`), and the Singleton defect bound
  $k + h \le \deg(G) + 1$ (`finrank_add_singletonDefect_functionalAGCode_le`);
* antitonicity of the Singleton defect probability lower bound (`one_sub_div_antitone`),
  Theorem 2 (`maxTraceDimProb_functionalAGCode_ge`,
  `maxTraceDimProb_functionalAGCode_ge_of_neg_one_le`, and `maxTraceDimProb_functionalAGCode_pos`),
  and concrete non-vacuity instantiations over $\mathbb{F}_4(X) / \mathbb{F}_2$.

## Main declarations

* `Papers.arxiv_2309_00687.evalAtRationalPlace`,
  `Papers.arxiv_2309_00687.evalAtRationalPlace_eq_zero_iff`:
  evaluation of $f \in \mathscr{L}(G)$ at a rational place $P \notin \mathrm{supp}(G)$ and its
  order-of-vanishing characterization.
* `Papers.arxiv_2309_00687.placeSumDivisor`,
  `Papers.arxiv_2309_00687.coeff_placeSumDivisor_of_injective`,
  `Papers.arxiv_2309_00687.degree_placeSumDivisor`,
  `Papers.arxiv_2309_00687.disjoint_support_placeSumDivisor_iff`:
  the sum divisor $D = P_1 + \dots + P_n$ of rational places and its degree and support properties.
* `Papers.arxiv_2309_00687.functionalAGEvalMap`,
  `Papers.arxiv_2309_00687.functionalAGCode`,
  `Papers.arxiv_2309_00687.ker_functionalAGEvalMap`,
  `Papers.arxiv_2309_00687.finrank_functionalAGCode_add_dim_sub`:
  functional AG codes $C_L(D, G)$ and their dimension identity.
* `Papers.arxiv_2309_00687.differentialAGEvalMap`,
  `Papers.arxiv_2309_00687.differentialAGCode`,
  `Papers.arxiv_2309_00687.differentialAGCode_eq_euclideanDual_functionalAGCode`,
  `Papers.arxiv_2309_00687.exists_canonicalDivisor_differentialAGCode_eq_functionalAGCode`:
  differential AG codes $C_\Omega(D, G)$, duality $C_\Omega(D, G) = C_L(D, G)^\perp$, and canonical
  divisor representation $C_\Omega(D, G) = C_L(D, K + D - G)$.
* `Papers.arxiv_2309_00687.finrank_functionalAGCode_eq_dim`,
  `Papers.arxiv_2309_00687.degree_sub_genus_add_one_le_finrank_functionalAGCode`,
  `Papers.arxiv_2309_00687.finrank_functionalAGCode_eq_degree_sub_genus_add_one`,
  `Papers.arxiv_2309_00687.finrank_functionalAGCode_le_degree_sub_genus_add_one`:
  Riemann–Roch dimension estimates for $C_L(D, G)$.
* `Papers.arxiv_2309_00687.designedMinDist`,
  `Papers.arxiv_2309_00687.sub_degree_le_hammingNorm_functionalAGCode`,
  `Papers.arxiv_2309_00687.designedMinDist_le_hammingMinDist_functionalAGCode`,
  `Papers.arxiv_2309_00687.finrank_add_singletonDefect_functionalAGCode_le`:
  designed minimum distance $\delta_L = n - \deg(G)$, minimum distance lower bound, and Singleton
  defect bound $k + h \le \deg(G) + 1$.
* `Papers.arxiv_2309_00687.one_sub_div_antitone`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_functionalAGCode_ge`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_functionalAGCode_ge_of_neg_one_le`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_functionalAGCode_pos`:
  Theorem 2 lower bound and positivity for the maximum trace dimension probability of $C_L(D, G)$.

## Source correspondence

* Section 1 (`max_trace_dim_0809.tex`, lines 116–127):
  `functionalAGCode`, `maxTraceDimProb_functionalAGCode_ge` (Theorem 2).
* Section 6 (`max_trace_dim_0809.tex`, lines 498–528):
  `evalAtRationalPlace`, `placeSumDivisor`, `functionalAGEvalMap`, `functionalAGCode`,
  `differentialAGEvalMap`, `differentialAGCode`,
  `differentialAGCode_eq_euclideanDual_functionalAGCode`,
  `exists_canonicalDivisor_differentialAGCode_eq_functionalAGCode`,
  `degree_sub_genus_add_one_le_finrank_functionalAGCode`,
  `finrank_functionalAGCode_eq_degree_sub_genus_add_one`,
  `finrank_functionalAGCode_le_degree_sub_genus_add_one`,
  `designedMinDist`, `designedMinDist_le_hammingMinDist_functionalAGCode`,
  `finrank_add_singletonDefect_functionalAGCode_le`, `one_sub_div_antitone`,
  `maxTraceDimProb_functionalAGCode_ge`, `maxTraceDimProb_functionalAGCode_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Submodule TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators WithZero

namespace Papers.arxiv_2309_00687

/-! ### Evaluation at rational places and the place-sum divisor $D = P_1 + \dots + P_n$ -/

section RationalPlaceEvaluation

/-- For a normalized place $P$, $v_P(x) < 1$ if and only if $v_P(x) \le \exp(-1)$. -/
theorem valuation_lt_one_iff_le_exp_neg_one {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) (x : K) :
    P.valuation x < 1 ↔ P.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [P.valuation_eq_exp_neg_ord hx, ← WithZero.exp_zero, WithZero.exp_lt_exp,
      WithZero.exp_le_exp]
    omega

/-- Every function $f \in \mathscr{L}(G)$ is regular at any place $P$ with $G(P) = 0$. -/
theorem mem_integers_of_mem_riemannRochSpace {E K : Type*} [Field E] [Field K] [Algebra E K]
    {P : Place E K} {G : Divisor E K} (hGP : G.coeff P = 0) {f : K}
    (hf : f ∈ riemannRochSpace G) : f ∈ P.integers := by
  have hval := mem_riemannRochSpace_iff.mp hf P
  rw [hGP, WithZero.exp_zero] at hval
  exact P.mem_integers_iff.mpr hval

/-- **$E$-linear evaluation at a rational place** $P$ ($\deg(P) = 1$) outside the support of $G$
($G(P) = 0$), sending $f \in \mathscr{L}(G)$ to $f(P) \in E$ via the canonical isomorphism
`P.residueFieldEquivOfDegreeEqOne hP : E ≃ₐ[E] P.ResidueField`. -/
def evalAtRationalPlace {E K : Type*} [Field E] [Field K] [Algebra E K]
    {P : Place E K} (hP : P.degree = 1) {G : Divisor E K} (hGP : G.coeff P = 0) :
    riemannRochSpace G →ₗ[E] E where
  toFun f :=
    (P.residueFieldEquivOfDegreeEqOne hP).symm
      (IsLocalRing.residue P.integers ⟨f.1, mem_integers_of_mem_riemannRochSpace hGP f.2⟩)
  map_add' f g := by
    have hadd :
        (⟨(f + g).1, mem_integers_of_mem_riemannRochSpace hGP (f + g).2⟩ : P.integers) =
          ⟨f.1, mem_integers_of_mem_riemannRochSpace hGP f.2⟩ +
            ⟨g.1, mem_integers_of_mem_riemannRochSpace hGP g.2⟩ := rfl
    rw [hadd, map_add, map_add]
  map_smul' c f := by
    have hsmul :
        (⟨(c • f).1, mem_integers_of_mem_riemannRochSpace hGP (c • f).2⟩ : P.integers) =
          algebraMap E P.integers c * ⟨f.1, mem_integers_of_mem_riemannRochSpace hGP f.2⟩ := by
      ext
      simp [Algebra.smul_def]
    rw [hsmul, map_mul, ← P.algebraMap_residueField c, ← Algebra.smul_def,
      map_smul, RingHom.id_apply]

/-- Defining equation for `evalAtRationalPlace`. -/
theorem evalAtRationalPlace_def {E K : Type*} [Field E] [Field K] [Algebra E K]
    {P : Place E K} (hP : P.degree = 1) {G : Divisor E K} (hGP : G.coeff P = 0)
    (f : riemannRochSpace G) :
    evalAtRationalPlace hP hGP f =
      (P.residueFieldEquivOfDegreeEqOne hP).symm
        (IsLocalRing.residue P.integers ⟨f.1, mem_integers_of_mem_riemannRochSpace hGP f.2⟩) :=
  (rfl)

/-- The image of `evalAtRationalPlace hP hGP f` in the residue field of $P$ is the residue class of
$f$ in $\mathcal{O}_P / \mathfrak{m}_P$. -/
@[simp, grind =]
theorem algebraMap_evalAtRationalPlace {E K : Type*} [Field E] [Field K] [Algebra E K]
    {P : Place E K} (hP : P.degree = 1) {G : Divisor E K} (hGP : G.coeff P = 0)
    (f : riemannRochSpace G) :
    algebraMap E P.ResidueField (evalAtRationalPlace hP hGP f) =
      IsLocalRing.residue P.integers ⟨f.1, mem_integers_of_mem_riemannRochSpace hGP f.2⟩ := by
  rw [← P.residueFieldEquivOfDegreeEqOne_apply hP, evalAtRationalPlace_def,
    AlgEquiv.apply_symm_apply]

/-- A section $f \in \mathscr{L}(G)$ agrees with its evaluation `evalAtRationalPlace hP hGP f` to
first order at $P$: $v_P(f - f(P)) < 1$. -/
theorem valuation_sub_evalAtRationalPlace_lt_one {E K : Type*} [Field E] [Field K] [Algebra E K]
    {P : Place E K} (hP : P.degree = 1) {G : Divisor E K} (hGP : G.coeff P = 0)
    (f : riemannRochSpace G) :
    P.valuation (f.1 - algebraMap E K (evalAtRationalPlace hP hGP f)) < 1 := by
  let x : P.integers :=
    ⟨f.1, mem_integers_of_mem_riemannRochSpace hGP f.2⟩ -
      algebraMap E P.integers (evalAtRationalPlace hP hGP f)
  have hx_coe : (x : K) = f.1 - algebraMap E K (evalAtRationalPlace hP hGP f) := by
    simp [x]
  rw [← hx_coe, ← P.residue_eq_zero_iff_valuation_lt_one]
  simp [x, map_sub, ← P.algebraMap_residueField]

/-- First-order approximation at a rational place in multiplicative form:
$v_P(f - f(P)) \le \exp(-1)$. -/
theorem valuation_sub_evalAtRationalPlace_le_exp_neg_one {E K : Type*}
    [Field E] [Field K] [Algebra E K]
    {P : Place E K} (hP : P.degree = 1) {G : Divisor E K} (hGP : G.coeff P = 0)
    (f : riemannRochSpace G) :
    P.valuation (f.1 - algebraMap E K (evalAtRationalPlace hP hGP f)) ≤
      WithZero.exp (-1 : ℤ) :=
  (valuation_lt_one_iff_le_exp_neg_one P _).mp (valuation_sub_evalAtRationalPlace_lt_one hP hGP f)

/-- Vanishing of `evalAtRationalPlace` in terms of $v_P(f) < 1$. -/
theorem evalAtRationalPlace_eq_zero_iff_lt_one {E K : Type*} [Field E] [Field K] [Algebra E K]
    {P : Place E K} (hP : P.degree = 1) {G : Divisor E K} (hGP : G.coeff P = 0)
    (f : riemannRochSpace G) :
    evalAtRationalPlace hP hGP f = 0 ↔ P.valuation f.1 < 1 := by
  rw [evalAtRationalPlace_def,
    map_eq_zero_iff _ (P.residueFieldEquivOfDegreeEqOne hP).symm.injective,
    P.residue_eq_zero_iff_valuation_lt_one]

/-- Vanishing characterization for `evalAtRationalPlace`: $f(P) = 0$ if and only if
$v_P(f) \le \exp(-1)$. -/
@[simp, grind =]
theorem evalAtRationalPlace_eq_zero_iff {E K : Type*} [Field E] [Field K] [Algebra E K]
    {P : Place E K} (hP : P.degree = 1) {G : Divisor E K} (hGP : G.coeff P = 0)
    (f : riemannRochSpace G) :
    evalAtRationalPlace hP hGP f = 0 ↔ P.valuation f.1 ≤ WithZero.exp (-1 : ℤ) := by
  rw [evalAtRationalPlace_eq_zero_iff_lt_one, valuation_lt_one_iff_le_exp_neg_one]

/-- Additive vanishing characterization for `evalAtRationalPlace` on a nonzero section $f \ne 0$:
$f(P) = 0 \iff 1 \le \mathrm{ord}_P(f)$. -/
theorem evalAtRationalPlace_eq_zero_iff_one_le_ord {E K : Type*} [Field E] [Field K] [Algebra E K]
    {P : Place E K} (hP : P.degree = 1) {G : Divisor E K} (hGP : G.coeff P = 0)
    {f : riemannRochSpace G} (hf : f.1 ≠ 0) :
    evalAtRationalPlace hP hGP f = 0 ↔ 1 ≤ P.ord f.1 := by
  rw [evalAtRationalPlace_eq_zero_iff, P.valuation_eq_exp_neg_ord hf, WithZero.exp_le_exp]
  omega

/-- The **place-sum divisor** $D = \sum_{i \in \iota} P_i$ associated to a finite family of places
$P : \iota \to \mathrm{Place}(E, K)$. -/
def placeSumDivisor {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) : Divisor E K :=
  ∑ i : ι, WeilDivisor.ofPoint (P i)

/-- Defining equation for `placeSumDivisor`. -/
theorem placeSumDivisor_def {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) :
    placeSumDivisor P = ∑ i : ι, WeilDivisor.ofPoint (P i) := (rfl)

/-- The place-sum divisor $D = \sum_{i \in \iota} P_i$ is effective ($0 \le D$). -/
theorem placeSumDivisor_nonneg {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) : 0 ≤ placeSumDivisor P :=
  Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)

/-- Coefficient expansion for `placeSumDivisor`. -/
theorem coeff_placeSumDivisor {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) (Q : Place E K) :
    (placeSumDivisor P).coeff Q = ∑ i : ι, (WeilDivisor.ofPoint (P i)).coeff Q := by
  simp [placeSumDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]

/-- For an injective family of places $P : \iota \to \mathrm{Place}(E, K)$, the coefficient of
$D = \sum_{i \in \iota} P_i$ at each $P_i$ equals $1$. -/
@[simp]
theorem coeff_placeSumDivisor_of_injective {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    [Fintype ι] {P : ι → Place E K} (hP_inj : Function.Injective P) (i : ι) :
    (placeSumDivisor P).coeff (P i) = 1 := by
  rw [coeff_placeSumDivisor, Finset.sum_eq_single i]
  · exact WeilDivisor.coeff_ofPoint_self (P i)
  · intro j _ hji
    exact WeilDivisor.coeff_ofPoint_of_ne (hP_inj.ne hji.symm)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- At any place $Q \notin \mathrm{range}(P)$, the coefficient of $D = \sum_{i \in \iota} P_i$
vanishes. -/
theorem coeff_placeSumDivisor_of_notMem_range {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    [Fintype ι] (P : ι → Place E K) {Q : Place E K} (hQ : Q ∉ Set.range P) :
    (placeSumDivisor P).coeff Q = 0 := by
  rw [coeff_placeSumDivisor]
  refine Finset.sum_eq_zero fun i _ ↦ WeilDivisor.coeff_ofPoint_of_ne ?_
  rintro rfl
  exact hQ ⟨i, rfl⟩

/-- When every $P_i$ is a rational place ($\deg(P_i) = 1$), the degree of
$D = \sum_{i \in \iota} P_i$ equals $|\iota|$ ($n = \deg(D)$). -/
@[simp, grind =]
theorem degree_placeSumDivisor {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1) :
    Divisor.degree (placeSumDivisor P) = Fintype.card ι := by
  rw [placeSumDivisor_def, map_sum]
  simp [hP_deg]

/-- For an injective family of places $P$, a place $Q$ lies in the support of `placeSumDivisor P`
if and only if $Q \in \mathrm{range}(P)$. -/
theorem mem_support_placeSumDivisor_iff {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    [Fintype ι] {P : ι → Place E K} (hP_inj : Function.Injective P) {Q : Place E K} :
    Q ∈ (placeSumDivisor P).support ↔ Q ∈ Set.range P := by
  rw [WeilDivisor.mem_support_iff]
  constructor
  · intro hne
    by_contra hnot
    exact hne (coeff_placeSumDivisor_of_notMem_range P hnot)
  · rintro ⟨i, rfl⟩
    rw [coeff_placeSumDivisor_of_injective hP_inj i]
    exact one_ne_zero

/-- The support of a divisor $G$ is disjoint from the support of $D = \sum_{i \in \iota} P_i$
(for injective $P$) if and only if $G(P_i) = 0$ for all $i \in \iota$. -/
theorem disjoint_support_placeSumDivisor_iff {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    [Fintype ι] {P : ι → Place E K} (hP_inj : Function.Injective P) (G : Divisor E K) :
    Disjoint G.support (placeSumDivisor P).support ↔ ∀ i : ι, G.coeff (P i) = 0 := by
  rw [Finset.disjoint_left]
  simp_rw [mem_support_placeSumDivisor_iff hP_inj, WeilDivisor.mem_support_iff, Set.mem_range]
  constructor
  · intro h i
    by_contra hne
    exact h hne ⟨i, rfl⟩
  · rintro h _ hne ⟨i, rfl⟩
    exact hne (h i)

end RationalPlaceEvaluation

/-! ### Functional AG codes $C_L(D, G)$ and differential AG codes $C_\Omega(D, G)$ -/

section FunctionalAndDifferentialAGCodes

/-- The **functional algebraic geometry evaluation map**
$\mathrm{ev}_{D, G} : \mathscr{L}(G) \to_E (\iota \to E)$ sending $f \in \mathscr{L}(G)$ to
$(f(P_i))_{i \in \iota}$. -/
def functionalAGEvalMap {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    riemannRochSpace G →ₗ[E] (ι → E) :=
  LinearMap.pi fun i : ι ↦ evalAtRationalPlace (hP_deg i) (hG i)

/-- Defining equation for `functionalAGEvalMap`. -/
theorem functionalAGEvalMap_def {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    functionalAGEvalMap hP_deg hG =
      LinearMap.pi fun i : ι ↦ evalAtRationalPlace (hP_deg i) (hG i) := (rfl)

/-- Coordinate evaluation of `functionalAGEvalMap`. -/
@[simp, grind =]
theorem functionalAGEvalMap_apply {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (f : riemannRochSpace G) (i : ι) :
    functionalAGEvalMap hP_deg hG f i = evalAtRationalPlace (hP_deg i) (hG i) f := (rfl)

/-- The **functional algebraic geometry code**
$$C_L(D, G) = \{(f(P_1), \dots, f(P_n)) \mid f \in \mathscr{L}(G)\} \le (\iota \to E)$$
associated to a family of rational places $P : \iota \to \mathrm{Place}(E, K)$ and a divisor $G$
with $G(P_i) = 0$ for all $i \in \iota$. -/
def functionalAGCode {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) : LinearCode E ι :=
  LinearMap.range (functionalAGEvalMap hP_deg hG)

/-- Defining equation for `functionalAGCode`. -/
theorem functionalAGCode_def {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    functionalAGCode hP_deg hG = LinearMap.range (functionalAGEvalMap hP_deg hG) := (rfl)

/-- Membership in `functionalAGCode hP_deg hG`. -/
@[simp, grind =]
theorem mem_functionalAGCode {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) {c : ι → E} :
    c ∈ functionalAGCode hP_deg hG ↔
      ∃ f : riemannRochSpace G, functionalAGEvalMap hP_deg hG f = c :=
  Iff.rfl

/-- For an injective family of rational places $P$, a section $f \in \mathscr{L}(G)$ lies in the
kernel of `functionalAGEvalMap hP_deg hG` if and only if $f \in \mathscr{L}(G - D)$. -/
theorem mem_ker_functionalAGEvalMap_iff {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    [Fintype ι] {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) (f : riemannRochSpace G) :
    f ∈ LinearMap.ker (functionalAGEvalMap hP_deg hG) ↔
      f.1 ∈ riemannRochSpace (G - placeSumDivisor P) := by
  rw [LinearMap.mem_ker, funext_iff, mem_riemannRochSpace_iff]
  simp_rw [functionalAGEvalMap_apply, Pi.zero_apply, evalAtRationalPlace_eq_zero_iff]
  constructor
  · intro h Q
    by_cases hQ : Q ∈ Set.range P
    · rcases hQ with ⟨i, rfl⟩
      rw [WeilDivisor.coeff_sub, hG i, coeff_placeSumDivisor_of_injective hP_inj i, zero_sub]
      exact h i
    · rw [WeilDivisor.coeff_sub, coeff_placeSumDivisor_of_notMem_range P hQ, sub_zero]
      exact mem_riemannRochSpace_iff.mp f.2 Q
  · intro h i
    have hi := h (P i)
    rwa [WeilDivisor.coeff_sub, hG i, coeff_placeSumDivisor_of_injective hP_inj i, zero_sub] at hi

/-- The kernel of `functionalAGEvalMap hP_deg hG` is the subspace
$\mathscr{L}(G - D) \le \mathscr{L}(G)$. -/
theorem ker_functionalAGEvalMap {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    [Fintype ι] {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    LinearMap.ker (functionalAGEvalMap hP_deg hG) =
      (riemannRochSpace (G - placeSumDivisor P)).submoduleOf (riemannRochSpace G) := by
  ext f
  exact mem_ker_functionalAGEvalMap_iff hP_inj hP_deg hG f

/-- **Exact dimension identity for $C_L(D, G)$**:
$$\dim_E(C_L(D, G)) + \ell(G - D) = \ell(G).$$ -/
theorem finrank_functionalAGCode_add_dim_sub {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    [Fintype ι] (hK : IsFunctionField E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    Module.finrank E (functionalAGCode hP_deg hG) +
      Divisor.dim (G - placeSumDivisor P) = Divisor.dim G := by
  have _ : FiniteDimensional E (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  have hrn := LinearMap.finrank_range_add_finrank_ker (functionalAGEvalMap hP_deg hG)
  have hle : riemannRochSpace (G - placeSumDivisor P) ≤ riemannRochSpace G :=
    riemannRochSpace_mono (sub_le_self G (placeSumDivisor_nonneg P))
  have hker :
      Module.finrank E (LinearMap.ker (functionalAGEvalMap hP_deg hG)) =
        Divisor.dim (G - placeSumDivisor P) := by
    rw [ker_functionalAGEvalMap hP_inj hP_deg hG,
      (Submodule.submoduleOfEquivOfLe hle).finrank_eq, Divisor.dim_def]
  rw [← functionalAGCode_def, hker, ← Divisor.dim_def] at hrn
  exact hrn

/-- The **differential algebraic geometry evaluation map**
$\mathrm{res}_{D, G} : \Omega_K(G - D) \to_E (\iota \to E)$ sending a Weil differential
$\omega \in \Omega_K(G - D)$ to the vector of its local residues
$(\omega_{P_i}(1))_{i \in \iota}$. -/
def differentialAGEvalMap {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) (G : Divisor E K) :
    weilDifferentialFiltration (G - placeSumDivisor P) →ₗ[E] (ι → E) where
  toFun ω i := repartitionDualComponent ω.1 (P i) 1
  map_add' ω η := by ext i; simp
  map_smul' c ω := by ext i; simp

/-- Defining equation for `differentialAGEvalMap`. -/
theorem differentialAGEvalMap_def {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) (G : Divisor E K)
    (ω : weilDifferentialFiltration (G - placeSumDivisor P)) :
    differentialAGEvalMap P G ω = fun i ↦ repartitionDualComponent ω.1 (P i) 1 := (rfl)

/-- Coordinate evaluation of `differentialAGEvalMap`. -/
@[simp, grind =]
theorem differentialAGEvalMap_apply {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) (G : Divisor E K)
    (ω : weilDifferentialFiltration (G - placeSumDivisor P)) (i : ι) :
    differentialAGEvalMap P G ω i = repartitionDualComponent ω.1 (P i) 1 := (rfl)

/-- The **differential algebraic geometry code**
$$C_\Omega(D, G) = \{(\mathrm{res}_{P_1}(\omega), \dots, \mathrm{res}_{P_n}(\omega)) \mid
  \omega \in \Omega_K(G - D)\} \le (\iota \to E)$$
associated to a finite family of places $P : \iota \to \mathrm{Place}(E, K)$ and a divisor $G$. -/
def differentialAGCode {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) (G : Divisor E K) : LinearCode E ι :=
  LinearMap.range (differentialAGEvalMap P G)

/-- Defining equation for `differentialAGCode`. -/
theorem differentialAGCode_def {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) (G : Divisor E K) :
    differentialAGCode P G = LinearMap.range (differentialAGEvalMap P G) := (rfl)

/-- Membership in `differentialAGCode P G`. -/
@[simp, grind =]
theorem mem_differentialAGCode {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (P : ι → Place E K) (G : Divisor E K) {c : ι → E} :
    c ∈ differentialAGCode P G ↔
      ∃ ω : weilDifferentialFiltration (G - placeSumDivisor P),
        differentialAGEvalMap P G ω = c :=
  Iff.rfl

/-- At each rational place $P_i$, the local component of $\omega \in \Omega_K(G - D)$ evaluated on
$f \in \mathscr{L}(G)$ equals $f(P_i) \cdot \omega_{P_i}(1)$. -/
theorem repartitionDualComponent_apply_eq_evalAtRationalPlace_mul
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (ω : weilDifferentialFiltration (G - placeSumDivisor P)) (f : riemannRochSpace G) (i : ι) :
    repartitionDualComponent ω.1 (P i) f.1 =
      evalAtRationalPlace (hP_deg i) (hG i) f * repartitionDualComponent ω.1 (P i) 1 := by
  let c : E := evalAtRationalPlace (hP_deg i) (hG i) f
  have hbound :
      (P i).valuation (f.1 - algebraMap E K c) ≤
        WithZero.exp ((G - placeSumDivisor P).coeff (P i)) := by
    rw [WeilDivisor.coeff_sub, hG i, coeff_placeSumDivisor_of_injective hP_inj i, zero_sub]
    exact valuation_sub_evalAtRationalPlace_le_exp_neg_one (hP_deg i) (hG i) f
  have hvanish := repartitionDualComponent_apply_eq_zero_of_le ω.2 (P i) hbound
  have hsmul : algebraMap E K c = c • (1 : K) := by rw [Algebra.smul_def, mul_one]
  rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hvanish
  exact hvanish

/-- **Residue theorem orthogonality between $C_L(D, G)$ and $C_\Omega(D, G)$**:
for every $f \in \mathscr{L}(G)$ and every $\omega \in \Omega_K(G - D)$,
$$\sum_{i \in \iota} f(P_i) \omega_{P_i}(1) = 0.$$ -/
theorem functionalAGEvalMap_dotProduct_differentialAGEvalMap_eq_zero
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (f : riemannRochSpace G) (ω : weilDifferentialFiltration (G - placeSumDivisor P)) :
    functionalAGEvalMap hP_deg hG f ⬝ᵥ differentialAGEvalMap P G ω = 0 := by
  classical
  have hω_space : ω.1 ∈ weilDifferentialSpace E K :=
    weilDifferentialFiltration_le_weilDifferentialSpace _ ω.2
  have hres := finsum_repartitionDualComponent_eq_zero hK hω_space f.1
  have hsupp :
      Function.support (fun Q : Place E K ↦ repartitionDualComponent ω.1 Q f.1) ⊆
        Finset.univ.image P := by
    intro Q hQ
    rw [Function.mem_support] at hQ
    rw [Finset.mem_coe, Finset.mem_image]
    by_contra hnot
    have hnot_range : Q ∉ Set.range P := fun ⟨i, hi⟩ ↦ hnot ⟨i, Finset.mem_univ i, hi⟩
    have hval : Q.valuation f.1 ≤ WithZero.exp ((G - placeSumDivisor P).coeff Q) := by
      rw [WeilDivisor.coeff_sub, coeff_placeSumDivisor_of_notMem_range P hnot_range, sub_zero]
      exact mem_riemannRochSpace_iff.mp f.2 Q
    exact hQ (repartitionDualComponent_apply_eq_zero_of_le ω.2 Q hval)
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image ( fun i _ j _ hij ↦ hP_inj hij)]
    at hres
  rw [dotProduct]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hres
  exact (repartitionDualComponent_apply_eq_evalAtRationalPlace_mul hP_inj hP_deg hG ω f i).symm

/-- Every differential AG codeword in $C_\Omega(D, G)$ is orthogonal to $C_L(D, G)$:
$C_\Omega(D, G) \le C_L(D, G)^\perp$. -/
theorem differentialAGCode_le_euclideanDual_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    differentialAGCode P G ≤ (functionalAGCode hP_deg hG).euclideanDual := by
  rintro _ ⟨ω, rfl⟩
  rw [Submodule.mem_euclideanDual]
  rintro _ ⟨f, rfl⟩
  exact functionalAGEvalMap_dotProduct_differentialAGEvalMap_eq_zero hK hP_inj hP_deg hG f ω

/-- A Weil differential $\omega \in \Omega_K(G - D)$ lies in the kernel of
`differentialAGEvalMap P G` if and only if $\omega \in \Omega_K(G)$. -/
theorem mem_ker_differentialAGEvalMap_iff
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (ω : weilDifferentialFiltration (G - placeSumDivisor P)) :
    ω ∈ LinearMap.ker (differentialAGEvalMap P G) ↔ ω.1 ∈ weilDifferentialFiltration G := by
  have hω_space : ω.1 ∈ weilDifferentialSpace E K :=
    weilDifferentialFiltration_le_weilDifferentialSpace _ ω.2
  rw [LinearMap.mem_ker, funext_iff,
    mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hω_space]
  simp_rw [differentialAGEvalMap_apply, Pi.zero_apply]
  constructor
  · intro h Q x hx
    by_cases hQ : Q ∈ Set.range P
    · rcases hQ with ⟨i, rfl⟩
      rw [hG i, WithZero.exp_zero] at hx
      have hint : x ∈ (P i).integers := (P i).mem_integers_iff.mpr hx
      obtain ⟨c, hc⟩ :=
        ((P i).degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp (hP_deg i)) x hint
      have hle :
          (P i).valuation (x - algebraMap E K c) ≤
            WithZero.exp ((G - placeSumDivisor P).coeff (P i)) := by
        rw [WeilDivisor.coeff_sub, hG i, coeff_placeSumDivisor_of_injective hP_inj i, zero_sub]
        exact (valuation_lt_one_iff_le_exp_neg_one (P i) _).mp hc
      have hsub0 := repartitionDualComponent_apply_eq_zero_of_le ω.2 (P i) hle
      have hsmul : algebraMap E K c = c • (1 : K) := by rw [Algebra.smul_def, mul_one]
      rw [map_sub, hsmul, map_smul, h i, smul_zero, sub_zero] at hsub0
      exact hsub0
    · refine repartitionDualComponent_apply_eq_zero_of_le ω.2 Q ?_
      rwa [WeilDivisor.coeff_sub, coeff_placeSumDivisor_of_notMem_range P hQ, sub_zero]
  · intro h i
    refine h (P i) 1 ?_
    rw [hG i, WithZero.exp_zero, map_one]

/-- The kernel of `differentialAGEvalMap P G` is the subspace
$\Omega_K(G) \le \Omega_K(G - D)$. -/
theorem ker_differentialAGEvalMap
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    LinearMap.ker (differentialAGEvalMap P G) =
      (weilDifferentialFiltration G).submoduleOf
        (weilDifferentialFiltration (G - placeSumDivisor P)) := by
  ext ω
  exact mem_ker_differentialAGEvalMap_iff hP_inj hP_deg hG ω

/-- Complementary dimension identity for $C_\Omega(D, G)$ and $C_L(D, G)$:
$$\dim_E(C_\Omega(D, G)) + \dim_E(C_L(D, G)) = |\iota|.$$ -/
theorem finrank_differentialAGCode_add_finrank_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    Module.finrank E (differentialAGCode P G) + Module.finrank E (functionalAGCode hP_deg hG) =
      Fintype.card ι := by
  have _ : FiniteDimensional E (weilDifferentialFiltration (G - placeSumDivisor P)) :=
    finiteDimensional_weilDifferentialFiltration hK (G - placeSumDivisor P)
  have hrn := LinearMap.finrank_range_add_finrank_ker (differentialAGEvalMap P G)
  have hle : weilDifferentialFiltration G ≤ weilDifferentialFiltration (G - placeSumDivisor P) :=
    weilDifferentialFiltration_antitone (sub_le_self G (placeSumDivisor_nonneg P))
  have hker :
      Module.finrank E (LinearMap.ker (differentialAGEvalMap P G)) =
        Module.finrank E (weilDifferentialFiltration G) := by
    rw [ker_differentialAGEvalMap hP_inj hP_deg hG,
      (Submodule.submoduleOfEquivOfLe hle).finrank_eq]
  rw [← differentialAGCode_def, hker] at hrn
  have hΩ_sub := finrank_weilDifferentialFiltration hK hex (G - placeSumDivisor P)
  have hΩ_G := finrank_weilDifferentialFiltration hK hex G
  rw [Divisor.indexOfSpecialty_def, Divisor.degree_sub, degree_placeSumDivisor hP_deg] at hΩ_sub
  rw [Divisor.indexOfSpecialty_def] at hΩ_G
  have hCL := finrank_functionalAGCode_add_dim_sub hK hP_inj hP_deg hG
  omega

/-- **Duality of functional and differential AG codes**:
$$C_\Omega(D, G) = C_L(D, G)^\perp.$$ -/
theorem differentialAGCode_eq_euclideanDual_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    differentialAGCode P G = (functionalAGCode hP_deg hG).euclideanDual := by
  refine Submodule.eq_of_le_of_finrank_eq
    (differentialAGCode_le_euclideanDual_functionalAGCode hK hP_inj hP_deg hG) ?_
  have hsum1 := finrank_differentialAGCode_add_finrank_functionalAGCode hK hex hP_inj hP_deg hG
  have hsum2 := Submodule.finrank_add_finrank_euclideanDual (functionalAGCode hP_deg hG)
  omega

/-- Symmetric form of AG code duality: $C_L(D, G)^\perp = C_\Omega(D, G)$. -/
theorem euclideanDual_functionalAGCode_eq_differentialAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    (functionalAGCode hP_deg hG).euclideanDual = differentialAGCode P G :=
  (differentialAGCode_eq_euclideanDual_functionalAGCode hK hex hP_inj hP_deg hG).symm

/-- For a nonzero Weil differential $\eta$ with $v_P(\eta) = -1$ at a rational place $P$, the local
residue $\eta_P(1)$ is nonzero. -/
theorem repartitionDualComponent_one_ne_zero_of_order_eq_neg_one
    {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {η : Module.Dual E ↥(repartitionSpace E K)} (hη_mem : η ∈ weilDifferentialSpace E K)
    (hη0 : η ≠ 0) {P : Place E K} (hP : P.degree = 1)
    (hord : (weilDifferentialDivisor hK hex hη_mem hη0).coeff P = -1) :
    repartitionDualComponent η P 1 ≠ 0 := by
  rw [coeff_weilDifferentialDivisor] at hord
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have hne := repartitionDualComponent_uniformizer_zpow_ne_zero hK hex hη_mem hη0 hP ht
  rwa [hord, neg_neg, sub_self, zpow_zero] at hne

/-- For any nonzero Weil differential $\eta$ whose canonical divisor $W = (\eta)$ has coefficient
$-1$ at every $P_i$, the differential code $C_\Omega(D, G)$ equals the multiplier code of
$C_L(D, W + D - G)$ with multiplier vector $a_i = \eta_{P_i}(1) \in E^\times$. -/
theorem differentialAGCode_eq_multiplierCode_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K}
    {η : Module.Dual E ↥(repartitionSpace E K)} (hη_mem : η ∈ weilDifferentialSpace E K)
    (hη0 : η ≠ 0)
    (hord : ∀ i : ι, (weilDifferentialDivisor hK hex hη_mem hη0).coeff (P i) = -1)
    (hWG :
      ∀ i : ι,
        (weilDifferentialDivisor hK hex hη_mem hη0 + placeSumDivisor P - G).coeff (P i) = 0) :
    differentialAGCode P G =
      multiplierCode (functionalAGCode hP_deg hWG) fun i : ι ↦
        Units.mk0 (repartitionDualComponent η (P i) 1)
          (repartitionDualComponent_one_ne_zero_of_order_eq_neg_one hK hex hη_mem hη0 (hP_deg i)
            (hord i)) := by
  let W := weilDifferentialDivisor hK hex hη_mem hη0
  have hW_great : IsGreatest {D : Divisor E K | η ∈ weilDifferentialFiltration D} W :=
    isGreatest_weilDifferentialDivisor hK hex hη_mem hη0
  have hW_sub : W - (G - placeSumDivisor P) = W + placeSumDivisor P - G := by abel
  let e : ↥(riemannRochSpace (W + placeSumDivisor P - G)) ≃ₗ[E]
      ↥(weilDifferentialFiltration (G - placeSumDivisor P)) :=
    (LinearEquiv.ofEq _ _ (congrArg riemannRochSpace hW_sub.symm)).trans
      (riemannRochSpaceEquivWeilDifferentialFiltration hK hex hW_great (G - placeSumDivisor P))
  have hpt : ∀ (f : riemannRochSpace (W + placeSumDivisor P - G)) (i : ι),
      differentialAGEvalMap P G (e f) i =
        repartitionDualComponent η (P i) 1 * evalAtRationalPlace (hP_deg i) (hWG i) f := by
    intro f i
    have hef : ((e f : weilDifferentialFiltration (G - placeSumDivisor P)) :
        Module.Dual E ↥(repartitionSpace E K)) = repartitionDualMul hK f.1 η := by
      simp [e]
    rw [differentialAGEvalMap_apply, hef, repartitionDualComponent_repartitionDualMul, mul_one]
    let c : E := evalAtRationalPlace (hP_deg i) (hWG i) f
    have hbound : (P i).valuation (f.1 - algebraMap E K c) ≤ WithZero.exp (W.coeff (P i)) := by
      rw [hord i]
      exact valuation_sub_evalAtRationalPlace_le_exp_neg_one (hP_deg i) (hWG i) f
    have hvanish := repartitionDualComponent_apply_eq_zero_of_le hW_great.1 (P i) hbound
    have hsmul : algebraMap E K c = c • (1 : K) := by rw [Algebra.smul_def, mul_one]
    rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hvanish
    rw [hvanish, mul_comm]
  ext y
  rw [mem_differentialAGCode, mem_multiplierCode]
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨functionalAGEvalMap hP_deg hWG (e.symm ω), ⟨e.symm ω, rfl⟩, ?_⟩
    ext i
    simpa [hpt (e.symm ω) i] using (hpt (e.symm ω) i).symm
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨e f, ?_⟩
    ext i
    exact hpt f i

/-- **Canonical divisor representation of $C_\Omega(D, G)$**: there exists a canonical divisor $W$
of the function field (representing the canonical class and satisfying the Riemann–Roch identity)
with support of $W + D - G$ disjoint from $D$ such that
$$C_\Omega(D, G) = C_L(D, W + D - G).$$ -/
theorem exists_canonicalDivisor_differentialAGCode_eq_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0) :
    ∃ (W : Divisor E K) (hW : ∀ i : ι, (W + placeSumDivisor P - G).coeff (P i) = 0),
      W.IsRiemannRochDivisor (genus E K) ∧
        (Place.orderSystem hK).divisorClass W = canonicalClass hK hex ∧
        differentialAGCode P G = functionalAGCode hP_deg hW := by
  classical
  obtain ⟨ω, hω_mem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hK)
  let r : ι → ℤ := fun i ↦ weilDifferentialOrder hK hex hω_mem hω0 (P i)
  choose t ht using fun i : ι ↦ (P i).exists_isUniformizer
  have hci_ne : ∀ i : ι, repartitionDualComponent ω (P i) (t i ^ (-r i - 1)) ≠ 0 := fun i ↦
    repartitionDualComponent_uniformizer_zpow_ne_zero hK hex hω_mem hω0 (hP_deg i) (ht i)
  let z : ι → K := fun i ↦
    algebraMap E K (repartitionDualComponent ω (P i) (t i ^ (-r i - 1)))⁻¹ * t i ^ (-r i - 1)
  have ht_ord : ∀ i : ι, (P i).ord (t i) = 1 := fun i ↦
    ((P i).isUniformizer_iff_ord_eq_one).mp (ht i)
  have ht0 : ∀ i : ι, t i ≠ 0 := by
    intro i h0
    have h := ht_ord i
    rw [h0, Place.ord_zero] at h
    norm_num at h
  have hc0 : ∀ i : ι,
      algebraMap E K (repartitionDualComponent ω (P i) (t i ^ (-r i - 1)))⁻¹ ≠ 0 := by
    intro i
    simpa using inv_ne_zero (hci_ne i)
  have hz_ne : ∀ i : ι, z i ≠ 0 := fun i ↦ mul_ne_zero (hc0 i) (zpow_ne_zero _ (ht0 i))
  have hz_ord : ∀ i : ι, (P i).ord (z i) = -r i - 1 := fun i ↦ by
    rw [(P i).ord_mul (hc0 i) (zpow_ne_zero _ (ht0 i)), (P i).ord_algebraMap, zero_add,
      (P i).ord_zpow, ht_ord i, mul_one]
  have hz_res : ∀ i : ι, repartitionDualComponent ω (P i) (z i) = 1 := by
    intro i
    dsimp [z]
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, inv_mul_cancel₀ (hci_ne i)]
  have hex_g :
      ∃ g : K, g ≠ 0 ∧
        (∀ i : ι, (P i).ord g = -r i - 1) ∧
        (∀ i : ι, repartitionDualComponent ω (P i) g = 1) := by
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      let s : ι → ℤ := fun i ↦ max 1 (-r i)
      have hs1 : ∀ i : ι, 1 ≤ s i := fun i ↦ le_max_left 1 (-r i)
      have hsr : ∀ i : ι, -r i ≤ s i := fun i ↦ le_max_right 1 (-r i)
      obtain ⟨g, hg⟩ := Place.exists_forall_ord_sub_eq hP_inj z s
      have hsub_ne : ∀ i : ι, g - z i ≠ 0 := by
        intro i h0
        have h := hg i
        rw [h0, Place.ord_zero] at h
        linarith [hs1 i]
      have hg_ord : ∀ i : ι, (P i).ord g = -r i - 1 := by
        intro i
        have hsum : g = (g - z i) + z i := by ring
        have hne_ord : (P i).ord (g - z i) ≠ (P i).ord (z i) := by
          rw [hg i, hz_ord i]
          linarith [hsr i]
        rw [hsum, (P i).ord_add_eq_min_of_ord_ne (hsub_ne i) (hz_ne i) hne_ord, hg i, hz_ord i]
        exact min_eq_right (by linarith [hsr i])
      have hg0 : g ≠ 0 := by
        intro h0
        have h2 := hg i₀
        rw [h0, zero_sub, Place.ord_neg, hz_ord i₀] at h2
        linarith [hsr i₀]
      refine ⟨g, hg0, hg_ord, fun i ↦ ?_⟩
      have hval : (P i).valuation (g - z i) ≤ WithZero.exp (r i) := by
        rw [(P i).valuation_eq_exp_neg_ord (hsub_ne i), hg i, WithZero.exp_le_exp]
        linarith [hsr i]
      have hvanish := (isGreatest_weilDifferentialOrder hK hex hω_mem hω0 (P i)).1 _ hval
      rw [map_sub, sub_eq_zero] at hvanish
      rw [hvanish, hz_res i]
    · rw [not_nonempty_iff] at hι
      exact ⟨1, one_ne_zero, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  obtain ⟨g, hg0, hg_ord, hg_res⟩ := hex_g
  let η : Module.Dual E ↥(repartitionSpace E K) := repartitionDualMul hK g ω
  have hη_mem : η ∈ weilDifferentialSpace E K :=
    repartitionDualMul_mem_weilDifferentialSpace hK g hω_mem
  have hη0 : η ≠ 0 := repartitionDualMul_ne_zero hK hg0 hω0
  let W : Divisor E K := weilDifferentialDivisor hK hex hη_mem hη0
  have hW_coeff : ∀ i : ι, W.coeff (P i) = -1 := by
    intro i
    dsimp [W]
    rw [coeff_weilDifferentialDivisor,
      weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul hK hex hη_mem hη0 hω_mem hω0
        rfl (P i), hg_ord i]
    change -r i - 1 + r i = -1
    ring
  have hWG : ∀ i : ι, (W + placeSumDivisor P - G).coeff (P i) = 0 := by
    intro i
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, hW_coeff i,
      coeff_placeSumDivisor_of_injective hP_inj i, hG i]
    ring
  refine ⟨W, hWG, isRiemannRochDivisor_weilDifferentialDivisor hK hex hη_mem hη0,
    divisorClass_weilDifferentialDivisor hK hex hη_mem hη0, ?_⟩
  rw [differentialAGCode_eq_multiplierCode_functionalAGCode hK hex hP_deg
    hη_mem hη0 hW_coeff hWG]
  have ha1 :
      (fun i : ι ↦
        Units.mk0 (repartitionDualComponent η (P i) 1)
          (repartitionDualComponent_one_ne_zero_of_order_eq_neg_one hK hex hη_mem hη0 (hP_deg i)
            (hW_coeff i))) = 1 := by
    ext i
    rw [Units.val_mk0, Pi.one_apply, Units.val_one]
    change repartitionDualComponent (repartitionDualMul hK g ω) (P i) 1 = 1
    rw [repartitionDualComponent_repartitionDualMul, mul_one, hg_res i]
  rw [ha1, multiplierCode_one]

end FunctionalAndDifferentialAGCodes

/-! ### Riemann–Roch dimension bounds and designed minimum distance $\delta_L = n - \deg(G)$ -/

section DimensionAndMinimumDistance

/-- When $\deg(G) < |\iota|$, the divisor $G - D$ has negative degree, so $\ell(G - D) = 0$. -/
theorem dim_sub_placeSumDivisor_eq_zero_of_degree_lt
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hdeg : Divisor.degree G < Fintype.card ι) :
    Divisor.dim (G - placeSumDivisor P) = 0 := by
  refine Divisor.dim_eq_zero_of_degree_neg hK ?_
  rw [Divisor.degree_sub, degree_placeSumDivisor hP_deg]
  omega

/-- When $\deg(G) < |\iota|$, the functional evaluation map `functionalAGEvalMap hP_deg hG` is
injective. -/
theorem functionalAGEvalMap_injective_of_degree_lt
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hdeg : Divisor.degree G < Fintype.card ι) :
    Function.Injective (functionalAGEvalMap hP_deg hG) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [mem_ker_functionalAGEvalMap_iff hP_inj hP_deg hG] at hf
  have hbot : riemannRochSpace (G - placeSumDivisor P) = ⊥ :=
    (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hK _).mp
      (dim_sub_placeSumDivisor_eq_zero_of_degree_lt hK hP_deg hdeg)
  rw [hbot, Submodule.mem_bot] at hf
  exact Subtype.ext hf

/-- When $\deg(G) < |\iota|$, the dimension of $C_L(D, G)$ equals $\ell(G)$. -/
theorem finrank_functionalAGCode_eq_dim
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hdeg : Divisor.degree G < Fintype.card ι) :
    Module.finrank E (functionalAGCode hP_deg hG) = Divisor.dim G := by
  have hsum := finrank_functionalAGCode_add_dim_sub hK hP_inj hP_deg hG
  rw [dim_sub_placeSumDivisor_eq_zero_of_degree_lt hK hP_deg hdeg, add_zero] at hsum
  exact hsum

/-- **Riemann–Roch dimension lower bound for $C_L(D, G)$**:
when $\deg(G) < |\iota|$,
$$\dim_E(C_L(D, G)) \ge \deg(G) - g + 1.$$ -/
theorem degree_sub_genus_add_one_le_finrank_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hdeg : Divisor.degree G < Fintype.card ι) :
    Divisor.degree G - (genus E K : ℤ) + 1 ≤
      (Module.finrank E (functionalAGCode hP_deg hG) : ℤ) := by
  rw [finrank_functionalAGCode_eq_dim hK hP_inj hP_deg hG hdeg]
  have hrr := Divisor.degree_add_one_sub_genus_le_dim hK G
  linarith

/-- For any divisor $G$ with $\deg(G) > 2g - 2$ over an exact constant field,
$\ell(G) = \deg(G) - g + 1$. -/
theorem dim_eq_degree_sub_genus_add_one_of_two_mul_genus_sub_two_lt
    {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {G : Divisor E K} (hG_deg : 2 * (genus E K : ℤ) - 2 < Divisor.degree G) :
    (Divisor.dim G : ℤ) = Divisor.degree G - (genus E K : ℤ) + 1 := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hK hex
  have hWG_neg : Divisor.degree (W - G) < 0 := by
    rw [Divisor.degree_sub, hW.degree_eq hK hex]
    omega
  have hWG_dim : Divisor.dim (W - G) = 0 := Divisor.dim_eq_zero_of_degree_neg hK hWG_neg
  have hrr := Divisor.isRiemannRochDivisor_iff.mp hW G
  rw [hWG_dim] at hrr
  omega

/-- **Exact Riemann–Roch dimension formula for $C_L(D, G)$**:
when $2g - 2 < \deg(G) < |\iota|$,
$$\dim_E(C_L(D, G)) = \deg(G) - g + 1.$$ -/
theorem finrank_functionalAGCode_eq_degree_sub_genus_add_one
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hlow : 2 * (genus E K : ℤ) - 2 < Divisor.degree G)
    (hhigh : Divisor.degree G < Fintype.card ι) :
    (Module.finrank E (functionalAGCode hP_deg hG) : ℤ) =
      Divisor.degree G - (genus E K : ℤ) + 1 := by
  rw [finrank_functionalAGCode_eq_dim hK hP_inj hP_deg hG hhigh]
  exact dim_eq_degree_sub_genus_add_one_of_two_mul_genus_sub_two_lt hK hex hlow

/-- **Riemann–Roch dimension upper bound for $C_L(D, G)$**:
whenever $2g - 2 < \deg(G)$,
$$\dim_E(C_L(D, G)) \le \deg(G) - g + 1.$$ -/
theorem finrank_functionalAGCode_le_degree_sub_genus_add_one
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Finite ι]
    (hK : IsFunctionField E K) (hex : IsIntegrallyClosedIn E K)
    {P : ι → Place E K} (hP_inj : Function.Injective P) (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hlow : 2 * (genus E K : ℤ) - 2 < Divisor.degree G) :
    (Module.finrank E (functionalAGCode hP_deg hG) : ℤ) ≤
      Divisor.degree G - (genus E K : ℤ) + 1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum := finrank_functionalAGCode_add_dim_sub hK hP_inj hP_deg hG
  have hle : (Module.finrank E (functionalAGCode hP_deg hG) : ℤ) ≤ (Divisor.dim G : ℤ) := by
    omega
  exact hle.trans (dim_eq_degree_sub_genus_add_one_of_two_mul_genus_sub_two_lt hK hex hlow).le

/-- The **designed minimum distance** $\delta_L = n - \deg(G)$ of a functional AG code $C_L(D, G)$
of length $n$. -/
def designedMinDist {E K : Type*} [Field E] [Field K] [Algebra E K]
    (n : ℕ) (G : Divisor E K) : ℤ :=
  (n : ℤ) - Divisor.degree G

/-- Defining equation for `designedMinDist`. -/
theorem designedMinDist_def {E K : Type*} [Field E] [Field K] [Algebra E K]
    (n : ℕ) (G : Divisor E K) :
    designedMinDist n G = (n : ℤ) - Divisor.degree G := (rfl)

/-- **Hamming weight lower bound for functional AG codewords**: every nonzero codeword
$c \in C_L(D, G)$ has Hamming weight at least $n - \deg(G)$. -/
theorem sub_degree_le_hammingNorm_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [DecidableEq E] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    {c : ι → E} (hc : c ∈ functionalAGCode hP_deg hG) (hc0 : c ≠ 0) :
    (Fintype.card ι : ℤ) - Divisor.degree G ≤ (hammingNorm c : ℤ) := by
  classical
  obtain ⟨f, rfl⟩ := mem_functionalAGCode hP_deg hG |>.mp hc
  let Z : Finset ι := Finset.univ.filter fun i : ι ↦ functionalAGEvalMap hP_deg hG f i = 0
  let DZ : Divisor E K := ∑ i ∈ Z, WeilDivisor.ofPoint (P i)
  have hf_mem : f.1 ∈ riemannRochSpace (G - DZ) := by
    rw [mem_riemannRochSpace_iff]
    intro Q
    by_cases hQ : ∃ i ∈ Z, P i = Q
    · rcases hQ with ⟨i, hiZ, rfl⟩
      have hcoeff :
          (G - DZ).coeff (P i) = -1 := by
        have hDZ : DZ.coeff (P i) = 1 := by
          simp only [DZ, WeilDivisor.coeff, Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single i]
          · exact WeilDivisor.coeff_ofPoint_self (P i)
          · intro j _ hji
            exact WeilDivisor.coeff_ofPoint_of_ne (hP_inj.ne hji.symm)
          · intro hnot
            exact absurd hiZ hnot
        rw [WeilDivisor.coeff_sub, hG i, hDZ, zero_sub]
      rw [hcoeff]
      have hi0 : evalAtRationalPlace (hP_deg i) (hG i) f = 0 := (Finset.mem_filter.mp hiZ).2
      exact (evalAtRationalPlace_eq_zero_iff (hP_deg i) (hG i) f).mp hi0
    · push Not at hQ
      have hDZ0 : DZ.coeff Q = 0 := by
        simp only [DZ, WeilDivisor.coeff, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun i hiZ ↦
          WeilDivisor.coeff_ofPoint_of_ne (Ne.symm (hQ i hiZ))
      rw [WeilDivisor.coeff_sub, hDZ0, sub_zero]
      exact mem_riemannRochSpace_iff.mp f.2 Q
  have hf0 : f.1 ≠ 0 := by
    intro h0
    have hf_zero : f = 0 := Subtype.ext h0
    rw [hf_zero, map_zero] at hc0
    exact hc0 rfl
  have hdeg_nonneg : 0 ≤ Divisor.degree (G - DZ) := by
    by_contra hneg
    push Not at hneg
    have hbot := riemannRochSpace_eq_bot_of_degree_neg hK hneg
    rw [hbot, Submodule.mem_bot] at hf_mem
    exact hf0 hf_mem
  have hdeg_DZ : Divisor.degree DZ = Z.card := by
    dsimp [DZ]
    rw [map_sum]
    simp [hP_deg]
  have hcard_Z : Z.card + hammingNorm (functionalAGEvalMap hP_deg hG f) = Fintype.card ι := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i : ι ↦ functionalAGEvalMap hP_deg hG f i = 0)
    rw [Finset.card_univ] at hpart
    exact hpart
  rw [Divisor.degree_sub, hdeg_DZ] at hdeg_nonneg
  omega

/-- Restated in terms of `designedMinDist`: for every nonzero codeword $c \in C_L(D, G)$,
$\delta_L \le \mathrm{wt}(c)$. -/
theorem designedMinDist_le_hammingNorm_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [DecidableEq E] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    {c : ι → E} (hc : c ∈ functionalAGCode hP_deg hG) (hc0 : c ≠ 0) :
    designedMinDist (Fintype.card ι) G ≤ (hammingNorm c : ℤ) :=
  sub_degree_le_hammingNorm_functionalAGCode hK hP_inj hP_deg hG hc hc0

/-- **Designed minimum distance lower bound for $C_L(D, G)$**:
for every nonzero functional AG code $C_L(D, G) \ne \perp$,
$$\delta_L = n - \deg(G) \le d(C_L(D, G)).$$ -/
theorem designedMinDist_le_hammingMinDist_functionalAGCode
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [DecidableEq E] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hC : functionalAGCode hP_deg hG ≠ ⊥) :
    designedMinDist (Fintype.card ι) G ≤
      ((functionalAGCode hP_deg hG : Set (ι → E)).hammingMinDist : ℤ) := by
  have hadd : (functionalAGCode hP_deg hG).toAddSubgroup ≠ ⊥ :=
    fun hbot ↦ hC (Submodule.toAddSubgroup_injective hbot)
  obtain ⟨c, hc, hc0, hdist⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist
      (E := (functionalAGCode hP_deg hG).toAddSubgroup) hadd
  change hammingNorm c = (functionalAGCode hP_deg hG : Set (ι → E)).hammingMinDist at hdist
  rw [← hdist]
  exact designedMinDist_le_hammingNorm_functionalAGCode hK hP_inj hP_deg hG hc hc0

/-- If $C_L(D, G) \ne \perp$, then $\deg(G) \ge 0$. -/
theorem degree_nonneg_of_functionalAGCode_ne_bot
    {E K ι : Type*} [Field E] [Field K] [Algebra E K]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hC : functionalAGCode hP_deg hG ≠ ⊥) :
    0 ≤ Divisor.degree G := by
  by_contra hneg
  push Not at hneg
  have hbot : riemannRochSpace G = ⊥ := riemannRochSpace_eq_bot_of_degree_neg hK hneg
  apply hC
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨f, rfl⟩
  have hf0 : f = 0 := Subtype.ext (by simpa [hbot] using f.2)
  rw [hf0, map_zero]

/-- **Singleton defect bound for $C_L(D, G)$**:
for any nonzero functional AG code $C = C_L(D, G) \ne \perp$,
$$k + h = n + 1 - d(C) \le n + 1 - \delta_L = \deg(G) + 1.$$ -/
theorem finrank_add_singletonDefect_functionalAGCode_le
    {E K ι : Type*} [Field E] [Field K] [Algebra E K] [DecidableEq E] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hC : functionalAGCode hP_deg hG ≠ ⊥) :
    ((Module.finrank E (functionalAGCode hP_deg hG) +
        singletonDefect (functionalAGCode hP_deg hG) : ℕ) : ℤ) ≤
      Divisor.degree G + 1 := by
  have hsum := finrank_add_singletonDefect_add_hammingMinDist_eq hC
  have hd := designedMinDist_le_hammingMinDist_functionalAGCode hK hP_inj hP_deg hG hC
  rw [designedMinDist_def] at hd
  omega

end DimensionAndMinimumDistance

/-! ### Maximum trace dimension probability bound for functional AG codes -/

section MaxTraceDimBound

/-- Algebraic simplification of the probability error term:
$$\frac{1 - q^{-m t}}{(q - 1) q^{n - m t}} = \frac{q^{m t} - 1}{(q - 1) q^n}.$$ -/
theorem div_one_sub_zpow_neg_eq {q : ℝ} (hq : 0 < q) (n m t : ℤ) :
    (1 - q ^ (-(m * t))) / ((q - 1) * q ^ (n - m * t)) =
      (q ^ (m * t) - 1) / ((q - 1) * q ^ n) := by
  have hpow_ne : q ^ (m * t) ≠ 0 := (zpow_pos hq _).ne'
  have hnum : (1 - q ^ (-(m * t))) * q ^ (m * t) = q ^ (m * t) - 1 := by
    rw [sub_mul, one_mul, ← zpow_add₀ hq.ne', neg_add_cancel, zpow_zero]
  have hden : ((q - 1) * q ^ (n - m * t)) * q ^ (m * t) = (q - 1) * q ^ n := by
    rw [mul_assoc, ← zpow_add₀ hq.ne', sub_add_cancel]
  rw [← mul_div_mul_right _ _ hpow_ne, hnum, hden]

/-- **Monotonicity of the Singleton defect probability lower bound**: for $1 < q$, $0 \le m$,
and $s \le t$,
$$1 - \frac{1 - q^{-m t}}{(q - 1) q^{n - m t}} \le
  1 - \frac{1 - q^{-m s}}{(q - 1) q^{n - m s}}.$$ -/
theorem one_sub_div_antitone {q : ℝ} (hq : 1 < q) {m : ℤ} (hm : 0 ≤ m) (n : ℤ)
    {s t : ℤ} (hst : s ≤ t) :
    1 - (1 - q ^ (-(m * t))) / ((q - 1) * q ^ (n - m * t)) ≤
      1 - (1 - q ^ (-(m * s))) / ((q - 1) * q ^ (n - m * s)) := by
  have hq_pos : 0 < q := by linarith
  rw [div_one_sub_zpow_neg_eq hq_pos n m t, div_one_sub_zpow_neg_eq hq_pos n m s]
  have hden_pos : 0 < (q - 1) * q ^ n := mul_pos (by linarith) (zpow_pos hq_pos n)
  have hpow_le : q ^ (m * s) ≤ q ^ (m * t) :=
    zpow_le_zpow_right₀ hq.le (mul_le_mul_of_nonneg_left hst hm)
  have hdiv_le :
      (q ^ (m * s) - 1) / ((q - 1) * q ^ n) ≤ (q ^ (m * t) - 1) / ((q - 1) * q ^ n) :=
    div_le_div_of_nonneg_right (by linarith) hden_pos.le
  linarith

/-- Equivalence between the real degree bound $\deg(G) \le n / m - 1$ and the integer bound
$m (\deg(G) + 1) \le n$. -/
theorem degree_le_card_div_finrank_sub_one_iff (F : Type*) {E K ι : Type*}
    [Field F] [Field E] [Field K] [Algebra F E] [FiniteDimensional F E] [Algebra E K] [Fintype ι]
    (G : Divisor E K) :
    (Divisor.degree G : ℝ) ≤ (Fintype.card ι : ℝ) / (Module.finrank F E : ℝ) - 1 ↔
      (Module.finrank F E : ℤ) * (Divisor.degree G + 1) ≤ (Fintype.card ι : ℤ) := by
  have hm_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := E))
  have hiff1 :
      (Divisor.degree G : ℝ) ≤ (Fintype.card ι : ℝ) / (Module.finrank F E : ℝ) - 1 ↔
        (Divisor.degree G : ℝ) + 1 ≤ (Fintype.card ι : ℝ) / (Module.finrank F E : ℝ) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff1, le_div_iff₀ hm_pos, mul_comm]
  exact_mod_cast Iff.rfl

/-- **Maximum trace dimension probability lower bound for a nonzero functional AG code
$C_L(D, G) \ne \perp$**:
$$P_{C_L(D, G)} \ge 1 - \frac{1 - |F|^{- [E : F] (\deg(G) + 1)}}{(|F| - 1)
  |F|^{|\iota| - [E : F] (\deg(G) + 1)}}.$$ -/
theorem maxTraceDimProb_functionalAGCode_ge (F : Type*) {E K ι : Type*}
    [Field F] [Field E] [Field K] [Fintype F] [Fintype E]
    [Algebra F E] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hC : functionalAGCode hP_deg hG ≠ ⊥) :
    1 - (1 - (Fintype.card F : ℝ) ^
          (- ((Module.finrank F E : ℤ) * (Divisor.degree G + 1)))) /
        (((Fintype.card F : ℝ) - 1) *
          (Fintype.card F : ℝ) ^
            ((Fintype.card ι : ℤ) - (Module.finrank F E : ℤ) * (Divisor.degree G + 1))) ≤
      maxTraceDimProb F (functionalAGCode hP_deg hG) := by
  classical
  have hthm1 := maxTraceDimProb_ge_one_sub_of_singletonDefect F hC
  refine le_trans ?_ hthm1
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hm : (0 : ℤ) ≤ (Module.finrank F E : ℤ) := Int.natCast_nonneg _
  have hkh := finrank_add_singletonDefect_functionalAGCode_le hK hP_inj hP_deg hG hC
  rw [add_comm (Module.finrank E (functionalAGCode hP_deg hG))] at hkh
  simpa using one_sub_div_antitone hq hm (Fintype.card ι : ℤ) hkh

/-- **Maximum trace dimension probability lower bound for $C_L(D, G)$ assuming only
$-1 \le \deg(G)$**:
for any functional AG code $C = C_L(D, G)$ with $-1 \le \deg(G)$,
$$P_C \ge 1 - \frac{1 - |F|^{- [E : F] (\deg(G) + 1)}}{(|F| - 1)
  |F|^{|\iota| - [E : F] (\deg(G) + 1)}}.$$ -/
theorem maxTraceDimProb_functionalAGCode_ge_of_neg_one_le (F : Type*) {E K ι : Type*}
    [Field F] [Field E] [Field K] [Fintype F] [Fintype E]
    [Algebra F E] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hdeg_ge : -1 ≤ Divisor.degree G) :
    1 - (1 - (Fintype.card F : ℝ) ^
          (- ((Module.finrank F E : ℤ) * (Divisor.degree G + 1)))) /
        (((Fintype.card F : ℝ) - 1) *
          (Fintype.card F : ℝ) ^
            ((Fintype.card ι : ℤ) - (Module.finrank F E : ℤ) * (Divisor.degree G + 1))) ≤
      maxTraceDimProb F (functionalAGCode hP_deg hG) := by
  by_cases hC : functionalAGCode hP_deg hG = ⊥
  · have hprob1 : maxTraceDimProb F (functionalAGCode hP_deg hG) = 1 := by
      rw [hC, maxTraceDimProb_def]
      have hfilter : maxTraceDimMultipliers F (⊥ : LinearCode E ι) = Finset.univ := by
        rw [maxTraceDimMultipliers_def, Finset.filter_eq_self]
        intro a _
        rw [multiplierCode_bot]
        exact hasMaxTraceDim_bot F E ι
      have hpos : (Fintype.card (ι → Eˣ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [hfilter, Finset.card_univ, div_self hpos]
    rw [hprob1]
    let q : ℝ := Fintype.card F
    have hq_gt : 1 < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α := F))
    have hq_pos : 0 < q := by linarith
    have hnonpos : - ((Module.finrank F E : ℤ) * (Divisor.degree G + 1)) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) (by omega))
    have hpow_le : q ^ (- ((Module.finrank F E : ℤ) * (Divisor.degree G + 1))) ≤ 1 := by
      rw [← zpow_zero q]
      exact zpow_le_zpow_right₀ hq_gt.le hnonpos
    have hden_pos :
        0 < (q - 1) *
          q ^ ((Fintype.card ι : ℤ) - (Module.finrank F E : ℤ) * (Divisor.degree G + 1)) :=
      mul_pos (by linarith) (zpow_pos hq_pos _)
    have hdiv_nonneg :
        0 ≤ (1 - q ^ (- ((Module.finrank F E : ℤ) * (Divisor.degree G + 1)))) /
          ((q - 1) *
            q ^ ((Fintype.card ι : ℤ) - (Module.finrank F E : ℤ) * (Divisor.degree G + 1))) :=
      div_nonneg (by linarith) hden_pos.le
    dsimp [q] at hdiv_nonneg
    linarith
  · exact maxTraceDimProb_functionalAGCode_ge F hK hP_inj hP_deg hG hC

/-- **Strict positivity of the maximum trace dimension probability for $C_L(D, G)$**:
if $0 \le \deg(G)$ and $\deg(G) \le |\iota| / [E : F] - 1$ (equivalently
$[E : F] (\deg(G) + 1) \le |\iota|$), then $P_{C_L(D, G)} > 0$. -/
theorem maxTraceDimProb_functionalAGCode_pos (F : Type*) {E K ι : Type*}
    [Field F] [Field E] [Field K] [Finite F] [Fintype E]
    [Algebra F E] [Algebra E K] [Fintype ι]
    (hK : IsFunctionField E K) {P : ι → Place E K} (hP_inj : Function.Injective P)
    (hP_deg : ∀ i : ι, (P i).degree = 1)
    {G : Divisor E K} (hG : ∀ i : ι, G.coeff (P i) = 0)
    (hdeg_nonneg : 0 ≤ Divisor.degree G)
    (hdeg_le : (Divisor.degree G : ℝ) ≤ (Fintype.card ι : ℝ) / (Module.finrank F E : ℝ) - 1) :
    0 < maxTraceDimProb F (functionalAGCode hP_deg hG) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hmain :=
    maxTraceDimProb_functionalAGCode_ge_of_neg_one_le F hK hP_inj hP_deg hG (by omega)
  refine lt_of_lt_of_le ?_ hmain
  have hmul_le : (Module.finrank F E : ℤ) * (Divisor.degree G + 1) ≤ (Fintype.card ι : ℤ) :=
    (degree_le_card_div_finrank_sub_one_iff F G).mp hdeg_le
  let q : ℝ := Fintype.card F
  let M : ℤ := (Module.finrank F E : ℤ) * (Divisor.degree G + 1)
  have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq1 : (1 : ℝ) < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hm_pos : (0 : ℤ) < (Module.finrank F E : ℤ) := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := E))
  have hM_pos : 0 < M := mul_pos hm_pos (by omega)
  have hpow_pos : 0 < q ^ (-M) := zpow_pos hq_pos _
  have hpow_lt_one : q ^ (-M) < 1 := by
    rw [← zpow_zero q]
    exact zpow_lt_zpow_right₀ hq1 (by omega)
  have hden_ge_one : 1 ≤ (q - 1) * q ^ ((Fintype.card ι : ℤ) - M) := by
    have h1 : 1 ≤ q - 1 := by linarith
    have h2 : 1 ≤ q ^ ((Fintype.card ι : ℤ) - M) := by
      rw [← zpow_zero q]
      exact zpow_le_zpow_right₀ hq1.le (by omega)
    nlinarith
  have hden_pos : 0 < (q - 1) * q ^ ((Fintype.card ι : ℤ) - M) := by linarith
  have hfrac_lt_one :
      (1 - q ^ (-M)) / ((q - 1) * q ^ ((Fintype.card ι : ℤ) - M)) < 1 :=
    (div_lt_iff₀ hden_pos).mpr (by linarith)
  change 0 < 1 - (1 - q ^ (-M)) / ((q - 1) * q ^ ((Fintype.card ι : ℤ) - M))
  linarith

end MaxTraceDimBound

/-! ### Concrete intended-domain non-vacuity witnesses on $\mathbb{F}_4(X) / \mathbb{F}_2$ -/

section ConcreteWitnesses

/-- Concrete rational-place family on the rational function field $E(X)$ attaching to each
$x \in E$ the finite degree-one place $P_{X - x}$ of `Polynomial.irreducible_X_sub_C x`. -/
def ratFuncAffinePlaces (E : Type*) [Field E] (x : E) : Place E (RatFunc E) :=
  Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C x)

/-- Defining equation for `ratFuncAffinePlaces`. -/
theorem ratFuncAffinePlaces_def (E : Type*) [Field E] (x : E) :
    ratFuncAffinePlaces E x = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C x) := (rfl)

/-- The finite rational places $P_{X - x}$ ($x \in E$) are pairwise distinct. -/
theorem ratFuncAffinePlaces_injective (E : Type*) [Field E] :
    Function.Injective (ratFuncAffinePlaces E) :=
  Place.adicOfIrreducible_X_sub_C_injective

/-- Every place $P_{X - x}$ has degree $1$. -/
@[simp, grind =]
theorem degree_ratFuncAffinePlaces (E : Type*) [Field E] (x : E) :
    (ratFuncAffinePlaces E x).degree = 1 :=
  Place.degree_adicOfIrreducible_X_sub_C x

/-- For any integer multiple $G = r P_\infty$ of the place at infinity $P_\infty$ of $E(X)$, the
coefficient of $G$ at every finite rational place $P_{X - x}$ vanishes. -/
theorem coeff_zsmul_infty_ratFuncAffinePlaces (E : Type*) [Field E] (r : ℤ) (x : E) :
    (r • WeilDivisor.ofPoint (Place.infty E)).coeff (ratFuncAffinePlaces E x) = 0 := by
  rw [WeilDivisor.coeff_zsmul, ratFuncAffinePlaces_def,
    WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty _), mul_zero]

/-- `Fintype` instance on `GaloisField 2 2` for finite-field code probability computations. -/
instance instFintypeGaloisFieldTwoTwo : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)

/-- The concrete degree-$1$ divisor $G = 1 \cdot P_\infty$ on $\mathbb{F}_4(X)$. -/
abbrev f4RatFuncDivisorOne : Divisor (GaloisField 2 2) (RatFunc (GaloisField 2 2)) :=
  (1 : ℤ) • WeilDivisor.ofPoint (Place.infty (GaloisField 2 2))

/-- The concrete functional AG code $C_L(D, P_\infty)$ of length $4$ over $\mathbb{F}_4$ evaluated
at the $4$ finite rational places of $\mathbb{F}_4(X)$. -/
abbrev f4RatFuncFunctionalAGCode : LinearCode (GaloisField 2 2) (GaloisField 2 2) :=
  functionalAGCode (degree_ratFuncAffinePlaces (GaloisField 2 2))
    (coeff_zsmul_infty_ratFuncAffinePlaces (GaloisField 2 2) 1)

/-- **Concrete intended-domain non-vacuity witness for functional AG code maximum trace dimension
bounds**:
Over $F = \mathbb{F}_2$ (`ZMod 2`), $E = \mathbb{F}_4$ (`GaloisField 2 2`, $m = [E : F] = 2 > 1$),
and the rational function field $K = \mathbb{F}_4(X)$ (`RatFunc (GaloisField 2 2)`), with the
$n = 4$ finite rational places $P_{X - x}$ ($x \in \mathbb{F}_4$) and the degree-$1$ divisor
$G = 1 \cdot P_\infty$ (`f4RatFuncDivisorOne`):
1. $1 < [E : F]$ and $\deg(G) = 1 \le n / m - 1 = 1$;
2. $C = C_L(D, G)$ (`f4RatFuncFunctionalAGCode`) is a genuine $2$-dimensional linear code over
   $\mathbb{F}_4$ ($C \ne \perp$, $\dim_{\mathbb{F}_4}(C) = 2$);
3. all hypotheses of the functional AG code probability lower bound hold jointly on $C$, yielding
   $P_C \ge 1 / 16 > 0$ and the existence of a multiplier vector
   $\bm{a} \in (\mathbb{F}_4^\times)^4$ for which $C_{\bm{a}}$ has maximum trace dimension
   $2 \cdot 2 = 4$ over $\mathbb{F}_2$. -/
theorem exists_f4_ratFunc_functionalAGCode_maxTraceDim :
    1 < Module.finrank (ZMod 2) (GaloisField 2 2) ∧
      Divisor.degree f4RatFuncDivisorOne = 1 ∧
      (Divisor.degree f4RatFuncDivisorOne : ℝ) ≤
        (Fintype.card (GaloisField 2 2) : ℝ) /
          (Module.finrank (ZMod 2) (GaloisField 2 2) : ℝ) - 1 ∧
      Module.finrank (GaloisField 2 2) f4RatFuncFunctionalAGCode = 2 ∧
      f4RatFuncFunctionalAGCode ≠ ⊥ ∧
      (1 : ℝ) / 16 ≤ maxTraceDimProb (ZMod 2) f4RatFuncFunctionalAGCode ∧
      0 < maxTraceDimProb (ZMod 2) f4RatFuncFunctionalAGCode ∧
      ∃ a : GaloisField 2 2 → (GaloisField 2 2)ˣ,
        HasMaxTraceDim (ZMod 2) (multiplierCode f4RatFuncFunctionalAGCode a) := by
  have hK : IsFunctionField (GaloisField 2 2) (RatFunc (GaloisField 2 2)) :=
    IsFunctionField.ratFunc (GaloisField 2 2)
  have hcardF : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hfinFE : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide : 2 ≠ 0)
  have hcardE : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2), hcardF, hfinFE]
    norm_num
  have hdegG : Divisor.degree f4RatFuncDivisorOne = 1 := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]
  have hdeg_le :
      (Divisor.degree f4RatFuncDivisorOne : ℝ) ≤
        (Fintype.card (GaloisField 2 2) : ℝ) /
          (Module.finrank (ZMod 2) (GaloisField 2 2) : ℝ) - 1 := by
    rw [hdegG, hcardE, hfinFE]
    norm_num
  have hdimC : Module.finrank (GaloisField 2 2) f4RatFuncFunctionalAGCode = 2 := by
    rw [finrank_functionalAGCode_eq_dim hK (ratFuncAffinePlaces_injective (GaloisField 2 2))
      (degree_ratFuncAffinePlaces (GaloisField 2 2))
      (coeff_zsmul_infty_ratFuncAffinePlaces (GaloisField 2 2) 1)
      (by rw [hdegG, hcardE]; norm_num)]
    simpa using Divisor.dim_natCast_zsmul_ofPoint_infty (GaloisField 2 2) 1
  have hC_ne : f4RatFuncFunctionalAGCode ≠ ⊥ := by
    intro hbot
    have : Module.finrank (GaloisField 2 2) f4RatFuncFunctionalAGCode = 0 := by
      rw [hbot, finrank_bot]
    omega
  have hthm2 :=
    maxTraceDimProb_functionalAGCode_ge (ZMod 2) hK
      (ratFuncAffinePlaces_injective (GaloisField 2 2))
      (degree_ratFuncAffinePlaces (GaloisField 2 2))
      (coeff_zsmul_infty_ratFuncAffinePlaces (GaloisField 2 2) 1) hC_ne
  have hprob_ge : (1 : ℝ) / 16 ≤ maxTraceDimProb (ZMod 2) f4RatFuncFunctionalAGCode := by
    refine le_trans ?_ hthm2
    rw [hdegG, hcardF, hfinFE, hcardE]
    norm_num
  have hprob_pos : 0 < maxTraceDimProb (ZMod 2) f4RatFuncFunctionalAGCode :=
    lt_of_lt_of_le (by norm_num) hprob_ge
  exact ⟨by omega, hdegG, hdeg_le, hdimC, hC_ne, hprob_ge, hprob_pos,
    (maxTraceDimProb_pos_iff (ZMod 2) f4RatFuncFunctionalAGCode).mp hprob_pos⟩

/-- `DecidableEq` instance on `GaloisField 2 2` for Hamming distance computations. -/
instance instDecidableEqGaloisFieldTwoTwo : DecidableEq (GaloisField 2 2) :=
  Classical.decEq (GaloisField 2 2)

/-- **Concrete intended-domain witness for AG code duality, canonical divisor representation,
and exact Riemann–Roch dimension/distance formulas** on $K = \mathbb{F}_4(X)$:
for the $4$ finite rational places $P_{X - x}$ ($x \in \mathbb{F}_4$) and $G = 1 \cdot P_\infty$,
all hypotheses of `differentialAGCode_eq_euclideanDual_functionalAGCode`,
`exists_canonicalDivisor_differentialAGCode_eq_functionalAGCode`,
`finrank_functionalAGCode_eq_degree_sub_genus_add_one`, and
`designedMinDist_le_hammingMinDist_functionalAGCode` are jointly satisfied. -/
theorem exists_f4_ratFunc_agCode_duality_and_canonical :
    differentialAGCode (ratFuncAffinePlaces (GaloisField 2 2)) f4RatFuncDivisorOne =
        f4RatFuncFunctionalAGCode.euclideanDual ∧
      (3 : ℤ) ≤
        ((f4RatFuncFunctionalAGCode : Set (GaloisField 2 2 → GaloisField 2 2)).hammingMinDist :
          ℤ) ∧
      ∃ (W : Divisor (GaloisField 2 2) (RatFunc (GaloisField 2 2)))
        (hW :
          ∀ x : GaloisField 2 2,
            (W + placeSumDivisor (ratFuncAffinePlaces (GaloisField 2 2)) -
                f4RatFuncDivisorOne).coeff
              (ratFuncAffinePlaces (GaloisField 2 2) x) = 0),
        W.IsRiemannRochDivisor (genus (GaloisField 2 2) (RatFunc (GaloisField 2 2))) ∧
          differentialAGCode (ratFuncAffinePlaces (GaloisField 2 2)) f4RatFuncDivisorOne =
            functionalAGCode (degree_ratFuncAffinePlaces (GaloisField 2 2)) hW := by
  have hK : IsFunctionField (GaloisField 2 2) (RatFunc (GaloisField 2 2)) :=
    IsFunctionField.ratFunc (GaloisField 2 2)
  have hex : IsIntegrallyClosedIn (GaloisField 2 2) (RatFunc (GaloisField 2 2)) := inferInstance
  have hcardF : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hfinFE : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide : 2 ≠ 0)
  have hcardE : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2), hcardF, hfinFE]
    norm_num
  have hdegG : Divisor.degree f4RatFuncDivisorOne = 1 := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty, Nat.cast_one, mul_one]
  obtain ⟨_, _, _, _, hC_ne, _, _, _⟩ := exists_f4_ratFunc_functionalAGCode_maxTraceDim
  have hdual :=
    differentialAGCode_eq_euclideanDual_functionalAGCode hK hex
      (ratFuncAffinePlaces_injective (GaloisField 2 2))
      (degree_ratFuncAffinePlaces (GaloisField 2 2))
      (coeff_zsmul_infty_ratFuncAffinePlaces (GaloisField 2 2) 1)
  have hdist :=
    designedMinDist_le_hammingMinDist_functionalAGCode hK
      (ratFuncAffinePlaces_injective (GaloisField 2 2))
      (degree_ratFuncAffinePlaces (GaloisField 2 2))
      (coeff_zsmul_infty_ratFuncAffinePlaces (GaloisField 2 2) 1) hC_ne
  rw [designedMinDist_def, hcardE, hdegG] at hdist
  change (4 : ℤ) - 1 ≤
    ((f4RatFuncFunctionalAGCode : Set (GaloisField 2 2 → GaloisField 2 2)).hammingMinDist : ℤ)
      at hdist
  obtain ⟨W, hW, hW_rr, _, hW_code⟩ :=
    exists_canonicalDivisor_differentialAGCode_eq_functionalAGCode hK hex
      (ratFuncAffinePlaces_injective (GaloisField 2 2))
      (degree_ratFuncAffinePlaces (GaloisField 2 2))
      (coeff_zsmul_infty_ratFuncAffinePlaces (GaloisField 2 2) 1)
  exact ⟨hdual, by omega, W, hW, hW_rr, hW_code⟩

end ConcreteWitnesses

end Papers.arxiv_2309_00687

end
