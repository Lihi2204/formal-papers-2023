module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prativa Biswas, Mousumi Mandal, "A study of
   $v$-number for some monomial ideals", arXiv:2308.08604 (v1),
   https://arxiv.org/abs/2308.08604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import PaperLib.RingTheory.MvPolynomial.VNumber
import Mathlib.Order.OrderIsoNat
public import Papers.arxiv_2308_08604.MPrimaryIdeals

/-!
# $v$-Number of Powers of Monomial Ideals

Formalization of the first half of Section 4.2 (lines 980–1071) of Biswas and Mandal
(`arXiv:2308.08604v1`), establishing asymptotic linear bounds and exact formulas for the
$v$-number of powers of monomial ideals, $\mathfrak{m}$-primary monomial ideals, and
pure-power ideals (Remark 4.14 and edge ideal powers continue in
`Papers.arxiv_2308_08604.EdgeIdealPowers`):

- **Proposition 4.6** (`\label{4.6}`, `vNumber_pow_eq_vNumber_colon_add_deg`): attainment of
  `v(I^n) = v(I^n : X^γ) + deg(X^γ)` along divisors `γ ≤ α` of an optimal colon witness `α`.
- **Theorem 4.7** (`\label{main}`, `exists_vNumber_pow_le_linear`): eventual linear upper bound
  `v(I^{n+1}) ≤ n * α(I) + d` via Noetherian stabilization of `(I^{n+1} : f^n)`.
- **Corollary 4.9** (`vNumber_le_vNumber_colon_homogeneous_add_deg`,
  `vNumber_pow_eq_linear_of_colon`): homogeneous colon upper bound and asymptotic linearity
  `v(I^{n+1}) = (n + 1) * α(I) - 1` for any `f ∈ I` of degree `α(I)` with
  `v(I^{n+1} : f^n) = α(I) - 1` for `n ≫ 0`.
- **Proposition 4.10** (`\label{4.8}`, `vNumber_pow_eq_of_vNumber_eq_minGenDegree_sub_one`):
  exact formula `v(I^{n+1}) = v(I) + n * α(I)` for $\mathfrak{m}$-primary monomial ideals with
  `v(I) = α(I) - 1`.
- **Example 4.11** (`bivariateMidIdeal`, `vNumber_bivariateMidIdeal_pow`): explicit bivariate
  family with `v(I) = α(I) - 1 = c - 1`.
- **Lemma 4.12** (`\label{6.14}`, `colon_purePowerIdeal_pow`): colon power identity
  `(I^{n+1} : X_v^{a_v}) = I^n` for pure variable-power ideals.
- **Proposition 4.13** (`\label{4.10}`, `vNumber_purePowerIdeal_pow`): exact formula
  `v(I^{n+1}) = v(I) + n * α(I)` for $\mathfrak{m}$-primary pure-power ideals.

## Source correspondence

- `main.tex` Proposition 4.6 (`\label{4.6}`, lines 982–990):
  `vNumber_pow_eq_vNumber_colon_add_deg`.
- `main.tex` Theorem 4.7 (`\label{main}`, lines 992–998):
  `exists_vNumber_pow_le_linear`.
- `main.tex` Corollary 4.9 (lines 1006–1011):
  `vNumber_pow_eq_linear_of_colon`.
- `main.tex` Proposition 4.10 (`\label{4.8}`, lines 1013–1025):
  `vNumber_pow_eq_of_vNumber_eq_minGenDegree_sub_one`.
- `main.tex` Example 4.11 (lines 1028–1032):
  `bivariateMidIdeal`, `bivariateMidIdeal_def`, `vNumber_bivariateMidIdeal_pow`.
- `main.tex` Lemma 4.12 (`\label{6.14}`, lines 1037–1048):
  `colon_purePowerIdeal_pow`.
- `main.tex` Proposition 4.13 (`\label{4.10}`, lines 1049–1071):
  `vNumber_purePowerIdeal_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2308_08604

/-! ### 1. General monomial ideal powers: Proposition 4.6, Theorem 4.7, Corollary 4.9, Prop 4.10 -/

section MonomialIdealPowers

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Any nonzero proper monomial ideal over a field has initial degree `α(I) ≥ 1`. -/
lemma one_le_minGenDegree {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) :
    1 ≤ minGenDegree I := by
  obtain ⟨β, hβ_deg, hβ_mem⟩ := exists_monomial_mem_of_minGenDegree hI hI0
  by_contra! hlt
  have hdeg0 : expDeg β = 0 := by omega
  have hβ0 : β = 0 := expDeg_eq_zero_iff.mp hdeg0
  subst hβ0
  rw [MvPolynomial.monomial_zero'] at hβ_mem
  exact hItop (Ideal.eq_top_of_isUnit_mem I hβ_mem isUnit_one)

private lemma monomial_nsmul_notMem_pow_succ {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) {β : V →₀ ℕ}
    (hβ_deg : expDeg β = minGenDegree I) (n : ℕ) :
    MvPolynomial.monomial (n • β) (1 : K) ∉ I ^ (n + 1) := by
  intro hmem
  have hle := minGenDegree_le_of_monomial_mem (hI.pow (n + 1)) hmem
  rw [minGenDegree_pow hI hI0 (n + 1), expDeg_nsmul, hβ_deg] at hle
  have hpos := one_le_minGenDegree hI hI0 hItop
  have hmul : (n + 1) * minGenDegree I = n * minGenDegree I + minGenDegree I := by ring
  omega

/-- Colon attainment along divisors: for a nonzero proper monomial ideal `I` and `n ≥ 1`,
if `α` realizes `v(I^n)` with `(I^n : X^α) = P ∈ Ass(I^n)` and `γ ≤ α`, then
`v(I^n) = v(I^n : X^γ) + deg(X^γ)`. -/
theorem vNumber_pow_eq_vNumber_colon_add_deg {V K : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) {α γ : V →₀ ℕ}
    (hα : ∃ P ∈ (I ^ n).associatedPrimes, expDeg α = vNumber (I ^ n) ∧
      (I ^ n).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P)
    (hγα : γ ≤ α) :
    vNumber (I ^ n) =
      vNumber ((I ^ n).colon ({MvPolynomial.monomial γ (1 : K)} : Set (MvPolynomial V K))) +
        expDeg γ := by
  have _ := hI0; have _ := hItop; have _ := hn
  obtain ⟨P, hP_ass, hα_deg, hα_col⟩ := hα
  obtain ⟨δ, rfl⟩ := exists_add_of_le hγα
  set J := (I ^ n).colon ({MvPolynomial.monomial γ (1 : K)} : Set (MvPolynomial V K))
  have hIn_mon : MvPolynomial.IsMonomialIdeal (I ^ n) := hI.pow n
  have hγδ_not : MvPolynomial.monomial (γ + δ) (1 : K) ∉ I ^ n := by
    intro hmem
    apply hP_ass.1.ne_top
    rw [← hα_col, eq_top_iff]
    intro r _
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact (I ^ n).mul_mem_left r hmem
  have hγ_not : MvPolynomial.monomial γ (1 : K) ∉ I ^ n := fun hmem ↦
    hγδ_not (MvPolynomial.monomial_one_mem_of_le le_self_add hmem)
  apply le_antisymm (vNumber_le_vNumber_colon_add_deg hIn_mon hγ_not)
  have hJ_mon : MvPolynomial.IsMonomialIdeal J :=
    hIn_mon.isMonomialIdeal_colon_singleton_monomial γ
  have hJ_col : J.colon ({MvPolynomial.monomial δ (1 : K)} : Set (MvPolynomial V K)) = P := by
    rw [colon_singleton_monomial_colon_singleton_monomial (I ^ n) γ δ]
    exact hα_col
  have hP_J : P ∈ J.associatedPrimes := by
    rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    exact ⟨hP_ass.1, MvPolynomial.monomial δ 1, hJ_col.symm⟩
  have hvJ_le : vNumber J ≤ expDeg δ := by
    rw [vNumber_eq_sInf_monomial hJ_mon]
    exact Nat.sInf_le ⟨P, hP_J, δ, rfl, hJ_col⟩
  dsimp only [J] at hvJ_le
  rw [← hα_deg, expDeg_add]
  omega

/-- Eventual linear upper bound on powers of a monomial ideal: for any nonzero proper monomial
ideal `I` over `[Field K] [Finite V]`, there exist positive integers `n₀` and `d` such that
`v(I^{n+1}) ≤ n * α(I) + d` for all `n ≥ n₀`. -/
theorem exists_vNumber_pow_le_linear {V K : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ d : ℕ, 0 < d ∧
      ∀ n ≥ n₀, vNumber (I ^ (n + 1)) ≤ n * minGenDegree I + d := by
  obtain ⟨β, hβ_deg, hβ_mem⟩ := exists_monomial_mem_of_minGenDegree hI hI0
  let f : MvPolynomial V K := MvPolynomial.monomial β (1 : K)
  have hf_pow : ∀ n : ℕ, f ^ n = MvPolynomial.monomial (n • β) (1 : K) := fun n ↦ by
    simp [f, MvPolynomial.monomial_pow]
  let C : ℕ → Ideal (MvPolynomial V K) := fun n ↦
    (I ^ (n + 1)).colon ({f ^ n} : Set (MvPolynomial V K))
  have hC_mono : Monotone C := by
    refine monotone_nat_of_le_succ fun n r hr ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
    have hmul : r * f ^ (n + 1) = (r * f ^ n) * f := by rw [pow_succ, mul_assoc]
    rw [hmul, show n + 1 + 1 = (n + 1) + 1 from rfl, pow_succ]
    exact Ideal.mul_mem_mul hr hβ_mem
  obtain ⟨m₀, hm₀⟩ := wellFoundedGT_iff_monotone_chain_condition.mp inferInstance ⟨C, hC_mono⟩
  let n₀ : ℕ := max m₀ 1
  have hstab : ∀ n ≥ n₀, C n = C n₀ := fun n hn ↦
    (hm₀ n (le_trans (le_max_left m₀ 1) hn)).symm.trans (hm₀ n₀ (le_max_left m₀ 1))
  refine ⟨n₀, by omega, vNumber (C n₀) + 1, Nat.succ_pos _, fun n hn ↦ ?_⟩
  have hnot_mem : MvPolynomial.monomial (n • β) (1 : K) ∉ I ^ (n + 1) :=
    monomial_nsmul_notMem_pow_succ hI hI0 hItop hβ_deg n
  have hbound := vNumber_le_vNumber_colon_add_deg (hI.pow (n + 1)) hnot_mem
  rw [← hf_pow n, expDeg_nsmul, hβ_deg] at hbound
  change vNumber (I ^ (n + 1)) ≤ vNumber (C n) + n * minGenDegree I at hbound
  rw [hstab n hn] at hbound
  omega

/-- Homogeneous colon upper bound on the $v$-number: for any homogeneous ideal `J` in
`MvPolynomial V K` and any homogeneous polynomial `f ∉ J` of degree `k`,
`v(J) ≤ v(J : f) + k`. -/
theorem vNumber_le_vNumber_colon_homogeneous_add_deg {V K : Type*} [Field K] [Finite V]
    {J : Ideal (MvPolynomial V K)}
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule V K))
    {k : ℕ} {f : MvPolynomial V K}
    (hf_hom : f ∈ MvPolynomial.homogeneousSubmodule V K k)
    (hf_notMem : f ∉ J) :
    vNumber J ≤ vNumber (J.colon ({f} : Set (MvPolynomial V K))) + k := by
  set L := J.colon ({f} : Set (MvPolynomial V K))
  have hL_hom : L.IsHomogeneous (MvPolynomial.homogeneousSubmodule V K) :=
    hJ.colon_singleton ⟨k, hf_hom⟩
  have hL_ne_top : L ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial V K) ∈ L := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
    exact hf_notMem h1
  have hL_ass_ne : L.associatedPrimes.Nonempty := by
    rw [Ideal.ideal_associatedPrimes_eq_quotient]
    have : IsNoetherian (MvPolynomial V K) (MvPolynomial V K ⧸ L) := isNoetherian_quotient L
    have : Nontrivial (MvPolynomial V K ⧸ L) := Ideal.Quotient.nontrivial_iff.mpr hL_ne_top
    exact associatedPrimes.nonempty (MvPolynomial V K) (MvPolynomial V K ⧸ L)
  obtain ⟨P₀, hP₀⟩ := hL_ass_ne
  obtain ⟨d₀, g₀, hg₀_hom, hg₀_col⟩ :=
    MvPolynomial.exists_isHomogeneous_colon_eq_of_mem_associatedPrimes hL_hom hP₀
  have hset_ne : {d : ℕ | ∃ P ∈ L.associatedPrimes,
      ∃ g ∈ MvPolynomial.homogeneousSubmodule V K d,
        L.colon ({g} : Set (MvPolynomial V K)) = P}.Nonempty :=
    ⟨d₀, P₀, hP₀, g₀, (MvPolynomial.mem_homogeneousSubmodule d₀ g₀).mpr hg₀_hom, hg₀_col⟩
  have hvL_mem := Nat.sInf_mem hset_ne
  rw [← vNumber_def L] at hvL_mem
  obtain ⟨P, hPL, g, hg_hom, hg_col⟩ := hvL_mem
  have hP_prime : P.IsPrime := (Ideal.ideal_associatedPrimes_eq_quotient L ▸ hPL).1
  have hcol_prod : J.colon ({f * g} : Set (MvPolynomial V K)) = P := by
    rw [← hg_col]
    ext r
    simp only [L, Submodule.mem_colon_singleton, smul_eq_mul]
    rw [← mul_assoc, mul_right_comm r f g]
  have hP_ass : P ∈ J.associatedPrimes := by
    rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    exact ⟨hP_prime, f * g, hcol_prod.symm⟩
  have hfg_hom : f * g ∈ MvPolynomial.homogeneousSubmodule V K (vNumber L + k) := by
    rw [Nat.add_comm, MvPolynomial.mem_homogeneousSubmodule]
    exact ((MvPolynomial.mem_homogeneousSubmodule k f).mp hf_hom).mul
      ((MvPolynomial.mem_homogeneousSubmodule (vNumber L) g).mp hg_hom)
  rw [vNumber_def J]
  exact Nat.sInf_le ⟨P, hP_ass, f * g, hfg_hom, hcol_prod⟩

private lemma isHomogeneous_of_mem_and_totalDegree_eq_minGenDegree {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    {f : MvPolynomial V K} (hf_mem : f ∈ I) (hf_deg : f.totalDegree = minGenDegree I) :
    f ∈ MvPolynomial.homogeneousSubmodule V K (minGenDegree I) := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  intro d hd
  have hd_supp : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hd
  have hmon_mem : MvPolynomial.monomial d (1 : K) ∈ I := hI.mem_iff.mp hf_mem d hd_supp
  have hlow : minGenDegree I ≤ expDeg d := minGenDegree_le_of_monomial_mem hI hmon_mem
  have hup : expDeg d ≤ minGenDegree I := by
    rw [← hf_deg, expDeg_def]
    exact MvPolynomial.le_totalDegree hd_supp
  have heq : expDeg d = minGenDegree I := le_antisymm hup hlow
  simpa [Finsupp.weight, Finsupp.linearCombination, expDeg_def, Finsupp.sum] using heq

private lemma homogeneousSubmodule_pow_mem {V K : Type*} [CommSemiring K]
    {d : ℕ} {f : MvPolynomial V K} (hf : f ∈ MvPolynomial.homogeneousSubmodule V K d) (n : ℕ) :
    f ^ n ∈ MvPolynomial.homogeneousSubmodule V K (n * d) := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf ⊢
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    exact MvPolynomial.isHomogeneous_one V K
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

/-- Asymptotic linearity from stabilized colon ideals: if `I` is a nonzero proper monomial ideal,
`f ∈ I` has `f.totalDegree = minGenDegree I`, and `v(I^{n+1} : f^n) = α(I) - 1` for `n ≫ 0`, then
`v(I^{n+1}) = (n + 1) * α(I) - 1` for `n ≫ 0`. -/
theorem vNumber_pow_eq_linear_of_colon {V K : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) {f : MvPolynomial V K}
    (hf_mem : f ∈ I) (hf_deg : f.totalDegree = minGenDegree I)
    (hcolon : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      vNumber ((I ^ (n + 1)).colon ({f ^ n} : Set (MvPolynomial V K))) =
        minGenDegree I - 1) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, vNumber (I ^ (n + 1)) = (n + 1) * minGenDegree I - 1 := by
  obtain ⟨n₀, hn₀⟩ := hcolon
  have hpos := one_le_minGenDegree hI hI0 hItop
  have hf_ne : f ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.totalDegree_zero] at hf_deg
    omega
  have hf_hom : f ∈ MvPolynomial.homogeneousSubmodule V K (minGenDegree I) :=
    isHomogeneous_of_mem_and_totalDegree_eq_minGenDegree hI hf_mem hf_deg
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hfn_hom : f ^ n ∈ MvPolynomial.homogeneousSubmodule V K (n * minGenDegree I) :=
    homogeneousSubmodule_pow_mem hf_hom n
  have hfn_not_mem : f ^ n ∉ I ^ (n + 1) := by
    intro hmem
    have hle : minGenDegree (I ^ (n + 1)) ≤ n * minGenDegree I := by
      rw [minGenDegree_def]
      exact Nat.sInf_le ⟨f ^ n, hfn_hom, pow_ne_zero n hf_ne, hmem⟩
    rw [minGenDegree_pow hI hI0 (n + 1)] at hle
    have hmul : (n + 1) * minGenDegree I = n * minGenDegree I + minGenDegree I := by ring
    omega
  have hup := vNumber_le_vNumber_colon_homogeneous_add_deg (hI.pow (n + 1)).isHomogeneous
    hfn_hom hfn_not_mem
  rw [hn₀ n hn] at hup
  have hlow := minGenDegree_sub_one_le_vNumber (hI.pow (n + 1))
    (pow_ne_zero (n + 1) hI0) (by
      intro htop
      exact hItop (top_le_iff.mp (htop ▸ Ideal.pow_le_self (by omega))))
  rw [minGenDegree_pow hI hI0 (n + 1)] at hlow
  have hmul : (n + 1) * minGenDegree I = n * minGenDegree I + minGenDegree I := by ring
  omega

/-- Exact power linearity at the initial-degree lower bound: for an $\mathfrak{m}$-primary
monomial ideal `I` with `v(I) = α(I) - 1`, `v(I^{n+1}) = v(I) + n * α(I)` for all `n ≥ 1`. -/
theorem vNumber_pow_eq_of_vNumber_eq_minGenDegree_sub_one {V K : Type*} [Field K] [Finite V]
    [Nonempty V] {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I)
    (hv : vNumber I = minGenDegree I - 1) :
    ∀ n ≥ 1, vNumber (I ^ (n + 1)) = vNumber I + n * minGenDegree I := by
  obtain ⟨P, hP_ass, a, ha_deg, ha_col⟩ := exists_monomial_colon_eq_of_vNumber hI.1 hI.ne_top
  have hP_eq : P = MvPolynomial.idealOfVars V K := by
    rw [hI.associatedPrimes_eq] at hP_ass
    exact Set.mem_singleton_iff.mp hP_ass
  rw [hP_eq] at ha_col
  obtain ⟨b, hb_deg, hb_mem⟩ := exists_monomial_mem_of_minGenDegree hI.1 hI.ne_bot
  have hpos := one_le_minGenDegree hI.1 hI.ne_bot hI.ne_top
  intro n hn
  have hIpow : IsMPrimaryMonomialIdeal (I ^ (n + 1)) := hI.pow (by omega)
  have hnot_mem : MvPolynomial.monomial (a + n • b) (1 : K) ∉ I ^ (n + 1) := by
    intro hmem
    have hle := minGenDegree_le_of_monomial_mem hIpow.1 hmem
    rw [minGenDegree_pow hI.1 hI.ne_bot (n + 1), expDeg_add, expDeg_nsmul,
      ha_deg, hv, hb_deg] at hle
    have hmul : (n + 1) * minGenDegree I = n * minGenDegree I + minGenDegree I := by ring
    omega
  set J := (I ^ (n + 1)).colon ({MvPolynomial.monomial (a + n • b) (1 : K)} : Set _)
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial V K) ∈ J := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
    exact hnot_mem h1
  have hm_le_J : MvPolynomial.idealOfVars V K ≤ J := by
    intro r hr
    rw [← ha_col, Submodule.mem_colon_singleton, smul_eq_mul] at hr
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have hmul : r * MvPolynomial.monomial (a + n • b) (1 : K) =
        (r * MvPolynomial.monomial a 1) * (MvPolynomial.monomial b 1) ^ n := by
      rw [MvPolynomial.monomial_pow, one_pow, mul_assoc, MvPolynomial.monomial_mul_monomial,
        one_mul]
    rw [hmul, pow_succ']
    exact Ideal.mul_mem_mul hr (Ideal.pow_mem_pow hb_mem n)
  have hJ_eq : J = MvPolynomial.idealOfVars V K :=
    ((isMaximal_idealOfVars V K).eq_of_le hJ_ne_top hm_le_J).symm
  have hm_ass : MvPolynomial.idealOfVars V K ∈ (I ^ (n + 1)).associatedPrimes := by
    rw [hIpow.associatedPrimes_eq]
    exact Set.mem_singleton _
  have hup : vNumber (I ^ (n + 1)) ≤ vNumber I + n * minGenDegree I := by
    rw [vNumber_eq_sInf_monomial hIpow.1]
    have hmem : expDeg (a + n • b) ∈ {k : ℕ | ∃ Q ∈ (I ^ (n + 1)).associatedPrimes,
        ∃ γ : V →₀ ℕ, expDeg γ = k ∧
          (I ^ (n + 1)).colon ({MvPolynomial.monomial γ (1 : K)} : Set _) = Q} :=
      ⟨MvPolynomial.idealOfVars V K, hm_ass, a + n • b, rfl, hJ_eq⟩
    exact (Nat.sInf_le hmem).trans_eq (by rw [expDeg_add, expDeg_nsmul, ha_deg, hb_deg])
  have hlow := minGenDegree_sub_one_le_vNumber hIpow.1 hIpow.ne_bot hIpow.ne_top
  rw [minGenDegree_pow hI.1 hI.ne_bot (n + 1)] at hlow
  have hmul : (n + 1) * minGenDegree I = n * minGenDegree I + minGenDegree I := by ring
  omega

end MonomialIdealPowers

/-! ### 2. Bivariate family (Example 4.11) and pure-power ideals (Lemma 4.12, Proposition 4.13) -/

section BivariateAndPurePowers

/-- Bivariate monomial ideal `⟨x^c, y^c⟩ + ⟨x^{c-i} y^i | a ≤ i ≤ b⟩` in `K[x, y]`. -/
noncomputable def bivariateMidIdeal (K : Type*) [CommSemiring K] (a b c : ℕ) :
    Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span
      ({(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ c,
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ c} :
        Set (MvPolynomial (Fin 2) K)) +
    Ideal.span
      ((fun i : ℕ ↦
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (c - i) *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ i) '' Set.Icc a b)

/-- Definitional formula for `bivariateMidIdeal`. -/
lemma bivariateMidIdeal_def (K : Type*) [CommSemiring K] (a b c : ℕ) :
    bivariateMidIdeal K a b c =
      Ideal.span
          ({(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ c,
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ c} :
            Set (MvPolynomial (Fin 2) K)) +
        Ideal.span
          ((fun i : ℕ ↦
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (c - i) *
                (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ i) '' Set.Icc a b) :=
  rfl

private def bivariateMidSeqU (a b c : ℕ) (k : Fin (b - a + 3)) : ℕ :=
  if k.val = 0 then c else if k.val ≤ b - a + 1 then c - (a + (k.val - 1)) else 0

private def bivariateMidSeqV (a b c : ℕ) (k : Fin (b - a + 3)) : ℕ :=
  if k.val = 0 then 0 else if k.val ≤ b - a + 1 then a + (k.val - 1) else c

private lemma bivariateMidSeqU_strictAnti {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b < c) :
    StrictAnti (bivariateMidSeqU a b c) := by
  intro i j hij
  have hij_val : i.val < j.val := hij
  have hi_lt : i.val < b - a + 3 := i.isLt
  have hj_lt : j.val < b - a + 3 := j.isLt
  dsimp only [bivariateMidSeqU]
  split_ifs <;> omega

private lemma bivariateMidSeqV_strictMono {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b < c) :
    StrictMono (bivariateMidSeqV a b c) := by
  intro i j hij
  have hij_val : i.val < j.val := hij
  have hi_lt : i.val < b - a + 3 := i.isLt
  have hj_lt : j.val < b - a + 3 := j.isLt
  dsimp only [bivariateMidSeqV]
  split_ifs <;> omega

private lemma bivariateMidIdeal_eq_span_range (K : Type*) [CommSemiring K] {a b c : ℕ}
    (hab : a < b) :
    bivariateMidIdeal K a b c =
      Ideal.span (Set.range fun k : Fin (b - a + 3) ↦
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ bivariateMidSeqU a b c k *
          MvPolynomial.X 1 ^ bivariateMidSeqV a b c k) := by
  rw [bivariateMidIdeal_def, Submodule.add_eq_sup, ← Ideal.span_union]
  congr 1
  ext p
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_Icc, Set.mem_range]
  constructor
  · rintro ((rfl | rfl) | ⟨i, ⟨hai, hib⟩, rfl⟩)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [bivariateMidSeqU, bivariateMidSeqV]
    · refine ⟨⟨b - a + 2, by omega⟩, ?_⟩
      simp [bivariateMidSeqU, bivariateMidSeqV]
    · refine ⟨⟨i - a + 1, by omega⟩, ?_⟩
      have hidx1 : (i - a + 1 : ℕ) ≠ 0 := by omega
      have hidx2 : i - a + 1 ≤ b - a + 1 := by omega
      have hadd : a + (i - a + 1 - 1) = i := by omega
      dsimp only [bivariateMidSeqU, bivariateMidSeqV]
      rw [ite_eq_right hidx1, ite_eq_left hidx2, ite_eq_right hidx1, ite_eq_left hidx2, hadd]
  · rintro ⟨k, rfl⟩
    have hk_lt : k.val < b - a + 3 := k.isLt
    by_cases hk0 : k.val = 0
    · exact Or.inl (Or.inl (by simp [bivariateMidSeqU, bivariateMidSeqV, hk0]))
    · by_cases hkle : k.val ≤ b - a + 1
      · refine Or.inr ⟨a + (k.val - 1), ⟨by omega, by omega⟩, ?_⟩
        simp [bivariateMidSeqU, bivariateMidSeqV, hk0, hkle]
      · exact Or.inl (Or.inr (by simp [bivariateMidSeqU, bivariateMidSeqV, hk0, hkle]))

/-- For `0 < a < b < c`, the bivariate monomial ideal
`I = ⟨x^c, y^c⟩ + ⟨x^{c-i} y^i | a ≤ i ≤ b⟩` is $\mathfrak{m}$-primary with `α(I) = c`,
`v(I) = c - 1`, and `v(I^{n+1}) = v(I) + n * α(I)` for all `n ≥ 1`. -/
theorem vNumber_bivariateMidIdeal_pow (K : Type*) [Field K] {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    let I := bivariateMidIdeal K a b c
    IsMPrimaryMonomialIdeal I ∧
      minGenDegree I = c ∧
      vNumber I = c - 1 ∧
      ∀ n ≥ 1, vNumber (I ^ (n + 1)) = vNumber I + n * minGenDegree I := by
  dsimp only
  set m : ℕ := b - a + 2
  have hm_pos : 1 ≤ m := by omega
  have hspan := bivariateMidIdeal_eq_span_range K (c := c) hab
  have hu_anti := bivariateMidSeqU_strictAnti (c := c) ha hab.le hbc
  have hv_mono := bivariateMidSeqV_strictMono (c := c) ha hab.le hbc
  have hu_last : bivariateMidSeqU a b c ⟨m, Nat.lt_succ_self m⟩ = 0 := by
    simp [m, bivariateMidSeqU]
  have hv_zero : bivariateMidSeqV a b c 0 = 0 := by
    simp [bivariateMidSeqV]
  have hI_mprim : IsMPrimaryMonomialIdeal (bivariateMidIdeal K a b c) := by
    rw [hspan]
    exact isMPrimaryMonomialIdeal_bivariate hm_pos hu_anti hu_last hv_mono hv_zero
  have hmin_deg : minGenDegree (bivariateMidIdeal K a b c) = c := by
    apply le_antisymm
    · have hxc : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) c) (1 : K) ∈
          bivariateMidIdeal K a b c := by
        rw [← MvPolynomial.X_pow_eq_monomial, bivariateMidIdeal_def]
        exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
      refine (minGenDegree_le_of_monomial_mem hI_mprim.1 hxc).trans_eq ?_
      simp
    · obtain ⟨γ, hγ_deg, hγ_mem⟩ :=
        exists_monomial_mem_of_minGenDegree hI_mprim.1 hI_mprim.ne_bot
      rw [← hγ_deg]
      rw [bivariateMidIdeal_def, Submodule.add_eq_sup, ← Ideal.span_union] at hγ_mem
      have hspan_mon :
          Ideal.span
              (({(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ c,
                 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ c} :
                 Set (MvPolynomial (Fin 2) K)) ∪
               ((fun i : ℕ ↦
                   (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (c - i) *
                     (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ i) ''
                 Set.Icc a b)) =
            Ideal.span
              ((fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
                ({Finsupp.single (0 : Fin 2) c, Finsupp.single (1 : Fin 2) c} ∪
                 ((fun i : ℕ ↦ Finsupp.single (0 : Fin 2) (c - i) + Finsupp.single (1 : Fin 2) i) ''
                   Set.Icc a b))) := by
        congr 1
        ext p
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · rintro ((rfl | rfl) | ⟨i, hi, rfl⟩)
          · exact ⟨_, Or.inl (Or.inl rfl), MvPolynomial.X_pow_eq_monomial.symm⟩
          · exact ⟨_, Or.inl (Or.inr rfl), MvPolynomial.X_pow_eq_monomial.symm⟩
          · refine ⟨_, Or.inr ⟨i, hi, rfl⟩, ?_⟩
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul]
        · rintro ⟨_, (rfl | rfl) | ⟨i, hi, rfl⟩, rfl⟩
          · exact Or.inl (Or.inl MvPolynomial.X_pow_eq_monomial.symm)
          · exact Or.inl (Or.inr MvPolynomial.X_pow_eq_monomial.symm)
          · refine Or.inr ⟨i, hi, ?_⟩
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hspan_mon, MvPolynomial.mem_ideal_span_monomial_image] at hγ_mem
      obtain ⟨α, hα_mem, hα_le⟩ := hγ_mem γ (by simp)
      refine le_trans ?_ (expDeg_le_expDeg_of_le hα_le)
      rcases hα_mem with (rfl | rfl) | ⟨i, ⟨_, hib⟩, rfl⟩
      · simp
      · simp
      · simp only [expDeg_add, expDeg_single]
        omega
  have hv_eq : vNumber (bivariateMidIdeal K a b c) = c - 1 := by
    apply le_antisymm
    · rw [hspan, vNumber_bivariate_mPrimary hm_pos hu_anti hu_last hv_mono hv_zero]
      let k' : Fin m := ⟨1, by omega⟩
      have hmem : (c - 1) ∈
          {k : ℕ | ∃ i : Fin m,
            bivariateMidSeqU a b c i.castSucc + bivariateMidSeqV a b c i.succ - 2 = k} := by
        refine ⟨k', ?_⟩
        have h1 : k'.castSucc.val = 1 := rfl
        have h2 : k'.succ.val = 2 := rfl
        have hle1 : (1 : ℕ) ≤ b - a + 1 := by omega
        have hle2 : (2 : ℕ) ≤ b - a + 1 := by omega
        simp only [bivariateMidSeqU, bivariateMidSeqV, h1, h2, one_ne_zero,
          Nat.succ_ne_zero, ↓reduceIte, hle1, hle2]
        omega
      exact Nat.sInf_le hmem
    · have hlow := minGenDegree_sub_one_le_vNumber hI_mprim.1 hI_mprim.ne_bot hI_mprim.ne_top
      rwa [hmin_deg] at hlow
  refine ⟨hI_mprim, hmin_deg, hv_eq, ?_⟩
  exact vNumber_pow_eq_of_vNumber_eq_minGenDegree_sub_one hI_mprim (hv_eq.trans (by rw [hmin_deg]))

/-- Colon power identity for pure variable-power ideals: for `I = ⟨x_v^{a_v}⟩` with `a_v > 0`
for all `v` and any `n ≥ 1`, `(I^{n+1} : x_v^{a_v}) = I^n`. -/
theorem colon_purePowerIdeal_pow {V K : Type*} [Field K] (a : V →₀ ℕ) (ha : ∀ v : V, 0 < a v)
    (v : V) {n : ℕ} (hn : 1 ≤ n) :
    let I := MvPolynomial.purePowerIdeal K a
    (I ^ (n + 1)).colon ({(MvPolynomial.X v : MvPolynomial V K) ^ a v} :
      Set (MvPolynomial V K)) = I ^ n := by
  classical
  have _ := hn
  dsimp only
  set I := MvPolynomial.purePowerIdeal K a
  have hI_mon : MvPolynomial.IsMonomialIdeal I := MvPolynomial.isMonomialIdeal_purePowerIdeal K a
  have hv_supp : v ∈ a.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (ha v))
  have hxv_mem : (MvPolynomial.X v : MvPolynomial V K) ^ a v ∈ I := by
    dsimp only [I]
    rw [MvPolynomial.purePowerIdeal_def]
    exact Ideal.subset_span ⟨v, hv_supp, rfl⟩
  apply le_antisymm
  · have hcol_mon : MvPolynomial.IsMonomialIdeal
        ((I ^ (n + 1)).colon ({(MvPolynomial.X v : MvPolynomial V K) ^ a v} : Set _)) := by
      rw [MvPolynomial.X_pow_eq_monomial]
      exact (hI_mon.pow (n + 1)).isMonomialIdeal_colon_singleton_monomial _
    intro p hp
    rw [MvPolynomial.as_sum p]
    refine (I ^ n).sum_mem fun m hm ↦ ?_
    have hm_col : MvPolynomial.monomial m (1 : K) ∈
        (I ^ (n + 1)).colon ({(MvPolynomial.X v : MvPolynomial V K) ^ a v} : Set _) :=
      hcol_mon.mem_iff.mp hp m hm
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, ← MvPolynomial.mem_monomialUpperSet_iff]
      at hm_col
    obtain ⟨f, hf_mem, hsum_le⟩ :=
      (hI_mon.mem_monomialUpperSet_pow_iff (t := n + 1)).mp hm_col
    have hex_w : ∀ j : Fin (n + 1), ∃ w ∈ a.support, a w ≤ f j w := fun j ↦
      MvPolynomial.monomial_one_mem_purePowerIdeal_iff.mp (hf_mem j)
    choose w hw_supp hw_le using hex_w
    have hm_in : MvPolynomial.monomial m (1 : K) ∈ I ^ n := by
      by_cases hex_v : ∃ j₀ : Fin (n + 1), w j₀ = v
      · obtain ⟨j₀, hj₀⟩ := hex_v
        rw [← MvPolynomial.mem_monomialUpperSet_iff,
          hI_mon.mem_monomialUpperSet_pow_iff (t := n)]
        refine ⟨fun k : Fin n ↦ f (j₀.succAbove k), fun k ↦ hf_mem (j₀.succAbove k), fun u ↦ ?_⟩
        have hsum_u : (∑ k : Fin n, f (j₀.succAbove k)) u =
            ∑ k : Fin n, f (j₀.succAbove k) u :=
          map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
        have htot_u : (∑ j : Fin (n + 1), f j) u =
            (∑ k : Fin n, f (j₀.succAbove k) u) + f j₀ u := by
          have h1 : (∑ j : Fin (n + 1), f j) u = ∑ j : Fin (n + 1), f j u :=
            map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
          rw [h1, Fin.sum_univ_succAbove _ j₀, add_comm]
        have hle_u := hsum_le u
        rw [htot_u, Finsupp.add_apply] at hle_u
        rw [hsum_u]
        by_cases huv : u = v
        · subst huv
          have hfv : a u ≤ f j₀ u := hj₀ ▸ hw_le j₀
          simp only [Finsupp.single_eq_same] at hle_u
          omega
        · simp only [Finsupp.single_eq_of_ne huv, add_zero] at hle_u
          omega
      · push Not at hex_v
        let g : Fin (n + 1) → (V →₀ ℕ) := fun j ↦ Finsupp.single (w j) (a (w j))
        have hg_mem : ∀ j : Fin (n + 1), MvPolynomial.monomial (g j) (1 : K) ∈ I := fun j ↦
          MvPolynomial.monomial_one_mem_purePowerIdeal_iff.mpr ⟨w j, hw_supp j, by simp [g]⟩
        have hg_le_f : ∀ j : Fin (n + 1), g j ≤ f j := fun j ↦
          Finsupp.single_le_iff.mpr (hw_le j)
        have hgle_m : (∑ j : Fin (n + 1), g j) ≤ m := fun u ↦ by
          have hsum_g : (∑ j : Fin (n + 1), g j) u = ∑ j : Fin (n + 1), g j u :=
            map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
          rw [hsum_g]
          by_cases huv : u = v
          · subst huv
            have h0 : ∑ j : Fin (n + 1), g j u = 0 :=
              Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (Ne.symm (hex_v j))
            rw [h0]
            exact Nat.zero_le _
          · have hpart : ∑ j : Fin (n + 1), g j u ≤ (∑ j : Fin (n + 1), f j) u := by
              have hsum_f : (∑ j : Fin (n + 1), f j) u = ∑ j : Fin (n + 1), f j u :=
                map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
              rw [hsum_f]
              exact Finset.sum_le_sum fun j _ ↦ hg_le_f j u
            have hle_u := hsum_le u
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne huv, add_zero] at hle_u
            exact hpart.trans hle_u
        have hm_pow : MvPolynomial.monomial m (1 : K) ∈ I ^ (n + 1) :=
          MvPolynomial.monomial_one_mem_of_le hgle_m
            ((hI_mon.mem_monomialUpperSet_pow_iff (t := n + 1)).mpr ⟨g, hg_mem, le_rfl⟩)
        exact Ideal.pow_le_pow_right (Nat.le_succ n) hm_pow
    have heq : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.C (p.coeff m) * MvPolynomial.monomial m (1 : K) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [heq]
    exact (I ^ n).mul_mem_left _ hm_in
  · intro r hr
    rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_succ]
    exact Ideal.mul_mem_mul hr hxv_mem

private lemma colon_purePowerIdeal_pow_sum_single {V K : Type*} [Field K] (a : V →₀ ℕ)
    (ha : ∀ v : V, 0 < a v) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → V) :
    ((MvPolynomial.purePowerIdeal K a) ^ (n + 1)).colon
        ({MvPolynomial.monomial (∑ k : Fin n, Finsupp.single (w k) (a (w k))) (1 : K)} :
          Set (MvPolynomial V K)) = MvPolynomial.purePowerIdeal K a := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · rw [Fin.sum_univ_one, ← MvPolynomial.X_pow_eq_monomial (R := K)]
      exact (colon_purePowerIdeal_pow (K := K) a ha (w 0) le_rfl).trans (pow_one _)
    · rw [Fin.sum_univ_castSucc, add_comm (∑ i : Fin (k + 1), _),
        ← colon_singleton_monomial_colon_singleton_monomial
          ((MvPolynomial.purePowerIdeal K a) ^ (k + 1 + 1 + 1)),
        ← MvPolynomial.X_pow_eq_monomial (R := K)]
      have hstep := colon_purePowerIdeal_pow (K := K) a ha (w (Fin.last (k + 1))) (by omega)
      dsimp only at hstep
      rw [hstep]
      exact ih (by omega) (fun i ↦ w i.castSucc)

/-- Exact power linearity for $\mathfrak{m}$-primary pure variable-power ideals: for
`I = ⟨x_v^{a_v}⟩` (`a_v > 0` for all `v`) and all `n ≥ 1`,
`v(I^{n+1}) = v(I) + n * α(I)`. -/
theorem vNumber_purePowerIdeal_pow {V K : Type*} [Field K] [Finite V] [Nonempty V]
    (a : V →₀ ℕ) (ha : ∀ v : V, 0 < a v) {n : ℕ} (hn : 1 ≤ n) :
    let I := MvPolynomial.purePowerIdeal K a
    vNumber (I ^ (n + 1)) = vNumber I + n * minGenDegree I := by
  let _ : Fintype V := Fintype.ofFinite V
  dsimp only
  set I := MvPolynomial.purePowerIdeal K a
  have hI_mon : MvPolynomial.IsMonomialIdeal I := MvPolynomial.isMonomialIdeal_purePowerIdeal K a
  have ha_supp : a.support = Finset.univ := by
    ext v
    simp only [Finsupp.mem_support_iff, Finset.mem_univ, iff_true]
    exact Nat.ne_of_gt (ha v)
  have hI_mprim : IsMPrimaryMonomialIdeal I := by
    rw [isMPrimaryMonomialIdeal_iff_purePowers]
    refine ⟨hI_mon, MvPolynomial.purePowerIdeal_ne_top K a, fun v ↦ ⟨a v, ha v, ?_⟩⟩
    dsimp only [I]
    rw [MvPolynomial.purePowerIdeal_def]
    exact Ideal.subset_span ⟨v, ha_supp ▸ Finset.mem_univ v, rfl⟩
  obtain ⟨v₀, _, hv₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset V) (fun v ↦ a v) Finset.univ_nonempty
  have hmin_deg : minGenDegree I = a v₀ := by
    apply le_antisymm
    · have hmem : MvPolynomial.monomial (Finsupp.single v₀ (a v₀)) (1 : K) ∈ I := by
        dsimp only [I]
        rw [← MvPolynomial.X_pow_eq_monomial, MvPolynomial.purePowerIdeal_def]
        exact Ideal.subset_span ⟨v₀, ha_supp ▸ Finset.mem_univ v₀, rfl⟩
      exact (minGenDegree_le_of_monomial_mem hI_mon hmem).trans_eq (expDeg_single v₀ (a v₀))
    · obtain ⟨β, hβ_deg, hβ_mem⟩ :=
        exists_monomial_mem_of_minGenDegree hI_mon hI_mprim.ne_bot
      rw [← hβ_deg]
      rw [MvPolynomial.monomial_one_mem_purePowerIdeal_iff] at hβ_mem
      obtain ⟨w, _, hw_le⟩ := hβ_mem
      have h1 : a v₀ ≤ a w := hv₀_min w (Finset.mem_univ w)
      have h2 : β w ≤ expDeg β := by
        rw [expDeg_def]
        by_cases hw_supp : w ∈ β.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw_supp
        · rw [Finsupp.notMem_support_iff.mp hw_supp]
          exact Nat.zero_le _
      omega
  have hup : vNumber (I ^ (n + 1)) ≤ vNumber I + n * minGenDegree I := by
    let δ₀ : V →₀ ℕ := ∑ _k : Fin n, Finsupp.single v₀ (a v₀)
    have hδ₀_eq : δ₀ = n • Finsupp.single v₀ (a v₀) := by simp [δ₀]
    have hδ₀_not : MvPolynomial.monomial δ₀ (1 : K) ∉ I ^ (n + 1) := by
      rw [hδ₀_eq]
      exact monomial_nsmul_notMem_pow_succ hI_mon hI_mprim.ne_bot hI_mprim.ne_top
        (by rw [expDeg_single, hmin_deg]) n
    have hbound := vNumber_le_vNumber_colon_add_deg (hI_mon.pow (n + 1)) hδ₀_not
    have hcol₀ : (I ^ (n + 1)).colon ({MvPolynomial.monomial δ₀ (1 : K)} : Set _) = I :=
      colon_purePowerIdeal_pow_sum_single a ha hn (fun _ : Fin n ↦ v₀)
    rw [hcol₀, hδ₀_eq, expDeg_nsmul, expDeg_single] at hbound
    rwa [← hmin_deg] at hbound
  have hlow : vNumber I + n * minGenDegree I ≤ vNumber (I ^ (n + 1)) := by
    have hIpow : IsMPrimaryMonomialIdeal (I ^ (n + 1)) := hI_mprim.pow (by omega)
    obtain ⟨P, hP_ass, γ, hγ_deg, hγ_col⟩ :=
      exists_monomial_colon_eq_of_vNumber hIpow.1 hIpow.ne_top
    have hP_eq : P = MvPolynomial.idealOfVars V K := by
      rw [hIpow.associatedPrimes_eq] at hP_ass
      exact Set.mem_singleton_iff.mp hP_ass
    rw [hP_eq] at hγ_col
    have hγ_not : MvPolynomial.monomial γ (1 : K) ∉ I ^ (n + 1) := by
      intro hmem
      apply (isMaximal_idealOfVars V K).ne_top
      rw [← hγ_col, eq_top_iff]
      intro r _
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact (I ^ (n + 1)).mul_mem_left r hmem
    obtain ⟨v₁⟩ := ‹Nonempty V›
    have hv₁_mem : MvPolynomial.monomial (Finsupp.single v₁ 1 + γ) (1 : K) ∈ I ^ (n + 1) := by
      have hxv₁ : (MvPolynomial.X v₁ : MvPolynomial V K) ∈
          (I ^ (n + 1)).colon ({MvPolynomial.monomial γ (1 : K)} : Set _) := by
        rw [hγ_col, MvPolynomial.idealOfVars]
        exact Ideal.subset_span (Set.mem_range_self v₁)
      rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul] at hxv₁
      exact hxv₁
    rw [← MvPolynomial.mem_monomialUpperSet_iff] at hv₁_mem
    obtain ⟨f, hf_mem, hsum_le⟩ :=
      (hI_mon.mem_monomialUpperSet_pow_iff (t := n + 1)).mp hv₁_mem
    have hex_w : ∀ j : Fin (n + 1), ∃ w ∈ a.support, a w ≤ f j w := fun j ↦
      MvPolynomial.monomial_one_mem_purePowerIdeal_iff.mp (hf_mem j)
    choose w hw_supp hw_le using hex_w
    have hex_v₁ : ∃ j₀ : Fin (n + 1), w j₀ = v₁ := by
      by_contra! hne_all
      let g : Fin (n + 1) → (V →₀ ℕ) := fun j ↦ Finsupp.single (w j) (a (w j))
      have hg_mem : ∀ j : Fin (n + 1), MvPolynomial.monomial (g j) (1 : K) ∈ I := fun j ↦
        MvPolynomial.monomial_one_mem_purePowerIdeal_iff.mpr ⟨w j, hw_supp j, by simp [g]⟩
      have hg_le_f : ∀ j : Fin (n + 1), g j ≤ f j := fun j ↦
        Finsupp.single_le_iff.mpr (hw_le j)
      have hgle_γ : (∑ j : Fin (n + 1), g j) ≤ γ := fun u ↦ by
        have hsum_g : (∑ j : Fin (n + 1), g j) u = ∑ j : Fin (n + 1), g j u :=
          map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
        rw [hsum_g]
        by_cases huv₁ : u = v₁
        · subst huv₁
          have h0 : ∑ j : Fin (n + 1), g j u = 0 :=
            Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (Ne.symm (hne_all j))
          rw [h0]
          exact Nat.zero_le _
        · have hpart : ∑ j : Fin (n + 1), g j u ≤ (∑ j : Fin (n + 1), f j) u := by
            have hsum_f : (∑ j : Fin (n + 1), f j) u = ∑ j : Fin (n + 1), f j u :=
              map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
            rw [hsum_f]
            exact Finset.sum_le_sum fun j _ ↦ hg_le_f j u
          have hle_u := hsum_le u
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne huv₁, zero_add] at hle_u
          exact hpart.trans hle_u
      exact hγ_not (MvPolynomial.monomial_one_mem_of_le hgle_γ
        ((hI_mon.mem_monomialUpperSet_pow_iff (t := n + 1)).mpr ⟨g, hg_mem, le_rfl⟩))
    obtain ⟨j₀, hj₀⟩ := hex_v₁
    let δ : V →₀ ℕ := ∑ k : Fin n, Finsupp.single (w (j₀.succAbove k)) (a (w (j₀.succAbove k)))
    have hδ_le_γ : δ ≤ γ := fun u ↦ by
      have hsum_δ : δ u = ∑ k : Fin n, (Finsupp.single (w (j₀.succAbove k))
          (a (w (j₀.succAbove k)))) u :=
        map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
      have hsum_f : (∑ j : Fin (n + 1), f j) u =
          (∑ k : Fin n, f (j₀.succAbove k) u) + f j₀ u := by
        have h1 : (∑ j : Fin (n + 1), f j) u = ∑ j : Fin (n + 1), f j u :=
          map_sum (Finsupp.lapply u : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
        rw [h1, Fin.sum_univ_succAbove _ j₀, add_comm]
      have hpart : ∑ k : Fin n, (Finsupp.single (w (j₀.succAbove k))
          (a (w (j₀.succAbove k)))) u ≤ ∑ k : Fin n, f (j₀.succAbove k) u := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases huw : u = w (j₀.succAbove k)
        · subst huw
          simpa using hw_le (j₀.succAbove k)
        · simp [Finsupp.single_eq_of_ne huw]
      have hle_u := hsum_le u
      rw [hsum_f, Finsupp.add_apply] at hle_u
      rw [hsum_δ]
      by_cases huv₁ : u = v₁
      · subst huv₁
        have hfv : a u ≤ f j₀ u := hj₀ ▸ hw_le j₀
        have hau : 1 ≤ a u := ha u
        simp only [Finsupp.single_eq_same] at hle_u
        omega
      · simp only [Finsupp.single_eq_of_ne huv₁, zero_add] at hle_u
        omega
    have heq_pow := vNumber_pow_eq_vNumber_colon_add_deg hI_mon hI_mprim.ne_bot hI_mprim.ne_top
      (by omega : 1 ≤ n + 1) ⟨P, hP_eq ▸ hP_ass, hγ_deg, hP_eq ▸ hγ_col⟩ hδ_le_γ
    have hcol_δ : (I ^ (n + 1)).colon ({MvPolynomial.monomial δ (1 : K)} : Set _) = I :=
      colon_purePowerIdeal_pow_sum_single a ha hn (fun k : Fin n ↦ w (j₀.succAbove k))
    rw [hcol_δ] at heq_pow
    have hδ_deg : n * minGenDegree I ≤ expDeg δ := by
      have hexp : expDeg δ = ∑ k : Fin n, a (w (j₀.succAbove k)) := by
        dsimp only [δ]
        refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun k s hks ih ↦ ?_
        rw [Finset.sum_insert hks, expDeg_add, expDeg_single, Finset.sum_insert hks, ih]
      rw [hexp, hmin_deg]
      calc n * a v₀ = ∑ _k : Fin n, a v₀ := by simp
        _ ≤ ∑ k : Fin n, a (w (j₀.succAbove k)) :=
          Finset.sum_le_sum fun k _ ↦ hv₀_min _ (Finset.mem_univ _)
    omega
  exact le_antisymm hup hlow

end BivariateAndPurePowers

end Papers.arxiv_2308_08604
