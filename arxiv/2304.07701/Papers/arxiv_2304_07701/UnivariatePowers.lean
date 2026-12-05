module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2304_07701.GroebnerChar

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

/-!
# Univariate Powers and Dominant-Monic Gröbner Bases (`arXiv:2304.07701`, Section 2 & App. B, D)

This module formalizes univariate dominant-monic polynomial helpers, the coprime-exponent
divisibility lemmas (`Lemma B.1` and `Lemma 2.4`), the dominant-monic S-polynomial `sPolyDom`
(`(D.1)`), Buchberger's criterion in lower-closure form (`Lemma D.1`), and the Gröbner basis
property of power-product families `∏ k, g k ^ α k` (`Lemma D.2` and `Lemma 2.7`) from Yang Xu,
Haibin Kan, and Guangyue Han, *A Gröbner Basis Approach to Combinatorial Nullstellensatz*.

## Main declarations

* `Papers.arxiv_2304_07701.support_subset_single_of_vars_subset_singleton`,
  `Papers.arxiv_2304_07701.domLeadingExp_eq_single_totalDegree`,
  `Papers.arxiv_2304_07701.domLeadingExp_apply_of_vars_subset_singleton`,
  `Papers.arxiv_2304_07701.monomial_one_eq_prod_X_pow`: univariate `IsDomMonic` and monomial
  helpers.
* `Papers.arxiv_2304_07701.dvd_mul_of_dvd_of_dvd_of_inf_eq_zero`: `Lemma B.1`.
* `Papers.arxiv_2304_07701.prod_dvd_of_forall_dvd`: `Lemma 2.4`.
* `Papers.arxiv_2304_07701.sPolyDom`,
  `Papers.arxiv_2304_07701.sPolynomial_eq_sPolyDom`: dominant-monic S-polynomial `(D.1)`.
* `Papers.arxiv_2304_07701.isDomGrobnerBasis_of_sPolyDom_decomp`: `Lemma D.1`.
* `Papers.arxiv_2304_07701.isDomMonic_prod_pow`,
  `Papers.arxiv_2304_07701.domLeadingExp_prod_pow`: `Lemma 2.7 (1)`.
* `Papers.arxiv_2304_07701.sPolyDom_prod_pow_decomp`: `Lemma D.2`.
* `Papers.arxiv_2304_07701.isDomGrobnerBasis_prod_pow`: `Lemma 2.7 (2)`.

## Source correspondence

Corresponds to Lemma 2.4 (lines 260–262), Lemma 2.7 (lines 292–298), Appendix B (lines
1092–1112), and Appendix D (lines 1162–1203) of `main.tex`
(`arXiv:2304.07701`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set
open scoped Pointwise

/-! ### Univariate `IsDomMonic` and monomial helpers -/

section UnivariateHelpers

/-- If `(g.vars : Set σ) ⊆ {k}`, then every support exponent of `g` vanishes off `k`. -/
theorem support_subset_single_of_vars_subset_singleton {σ R : Type*} [CommSemiring R]
    {g : MvPolynomial σ R} {k : σ} (hgv : (g.vars : Set σ) ⊆ {k}) :
    ∀ γ ∈ g.support, ∀ j ≠ k, γ j = 0 :=
  fun _ hγ j hjk ↦
    mem_support_notMem_vars_zero hγ (v := j) (fun hjv ↦ hjk (Set.mem_singleton_iff.mp (hgv hjv)))

/-- If `g` is dominant-monic and `(g.vars : Set σ) ⊆ {k}`, then `domLeadingExp g` is
`Finsupp.single k g.totalDegree`. -/
theorem domLeadingExp_eq_single_totalDegree {σ R : Type*} [CommSemiring R]
    {g : MvPolynomial σ R} {k : σ} (hg : IsDomMonic g) (hgv : (g.vars : Set σ) ⊆ {k}) :
    domLeadingExp g = Finsupp.single k g.totalDegree := by
  classical
  have hsingle : domLeadingExp g = Finsupp.single k (domLeadingExp g k) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, support_subset_single_of_vars_subset_singleton hgv _
        (domLeadingExp_mem_support hg) j hjk]
  have hdeg : g.totalDegree = domLeadingExp g k := by
    rw [hg.totalDegree_eq]
    conv_lhs => rw [hsingle]
    exact Finsupp.sum_single_index rfl
  rw [hdeg]
  exact hsingle

/-- If `g` is dominant-monic and `(g.vars : Set σ) ⊆ {k}`, then
`(domLeadingExp g) k = g.totalDegree`. -/
theorem domLeadingExp_apply_of_vars_subset_singleton {σ R : Type*} [CommSemiring R]
    {g : MvPolynomial σ R} {k : σ} (hg : IsDomMonic g) (hgv : (g.vars : Set σ) ⊆ {k}) :
    domLeadingExp g k = g.totalDegree := by
  rw [domLeadingExp_eq_single_totalDegree hg hgv, Finsupp.single_eq_same]

/-- Over a finite variable type, `monomial d (1 : R) = ∏ k, X k ^ d k`. -/
theorem monomial_one_eq_prod_X_pow {σ R : Type*} [Fintype σ] [CommSemiring R] (d : σ →₀ ℕ) :
    (monomial d (1 : R) : MvPolynomial σ R) = ∏ k, X k ^ d k := by
  rw [monic_monomial_eq,
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

end UnivariateHelpers

/-! ### Lemma B.1 and Lemma 2.4: Coprime-exponent divisibility -/

section LemmaB1And24

/-- Let `g` be dominant-monic and let `ρ` satisfy `γ ⊓ domLeadingExp g = 0` for all
`γ ∈ ρ.support`. If `ρ ∣ ψ` and `g ∣ ψ`, then `(ρ * g) ∣ ψ`. -/
theorem dvd_mul_of_dvd_of_dvd_of_inf_eq_zero {σ R : Type*} [CommRing R]
    {g ρ ψ : MvPolynomial σ R} (hg : IsDomMonic g)
    (hρg : ∀ γ ∈ ρ.support, γ ⊓ domLeadingExp g = 0)
    (hρψ : ρ ∣ ψ) (hgψ : g ∣ ψ) :
    ρ * g ∣ ψ := by
  classical
  obtain ⟨f, hψ⟩ := hρψ
  have hψf : ψ = f * ρ := by rw [hψ, mul_comm]
  obtain ⟨p, τ, hfdecomp, -, hτrem, -⟩ :=
    exists_linearCombination_remainder_of_isDomMonic (Λ := Unit) (fun _ ↦ hg) f
  have hsub_f : f - τ = p () * g := by
    rw [Fintype.sum_unique] at hfdecomp
    rw [hfdecomp]
    ring
  have hdvd_diff : ρ * g ∣ ψ - ρ * τ := by
    refine ⟨p (), ?_⟩
    rw [hψf]
    calc
      f * ρ - ρ * τ = ρ * (f - τ) := by ring
      _ = ρ * (p () * g) := by rw [hsub_f]
      _ = ρ * g * p () := by ring
  have hnotle : ∀ β ∈ (ρ * τ).support, ¬ domLeadingExp g ≤ β := by
    intro β hβ hle
    obtain ⟨γ, hγ, α, hα, rfl⟩ := Finset.mem_add.mp (support_mul ρ τ hβ)
    refine hτrem () α hα fun i ↦ ?_
    have hmin : min (γ i) (domLeadingExp g i) = 0 := by
      have h0 := DFunLike.congr_fun (hρg γ hγ) i
      simpa using h0
    have hlei := hle i
    change domLeadingExp g i ≤ γ i + α i at hlei
    omega
  have hg_prod : g ∣ ρ * τ := by
    have hg_diff : g ∣ ψ - ρ * τ := dvd_trans (dvd_mul_left g ρ) hdvd_diff
    simpa using dvd_sub hgψ hg_diff
  obtain ⟨q, hq⟩ := hg_prod
  have hq0 : q = 0 := by
    by_contra hne
    obtain ⟨α, hα⟩ := support_nonempty.mpr hne
    obtain ⟨δ, hδmax, -⟩ := finset_exists_le_maximalExponents q.support hα
    have hδmem : δ + domLeadingExp g ∈
        maximalExponents ((g * q).support : Set (σ →₀ ℕ)) := by
      rw [mul_comm, hg.maximal_support_mul]
      exact Set.add_mem_add hδmax rfl
    have hsupp : δ + domLeadingExp g ∈ (ρ * τ).support := by
      rw [hq]
      exact maximalExponents_subset _ hδmem
    exact hnotle _ hsupp le_add_self
  have hρτ0 : ρ * τ = 0 := by rw [hq, hq0, mul_zero]
  rw [hρτ0, sub_zero] at hdvd_diff
  exact hdvd_diff

/-- If `(g k | k : σ)` are dominant-monic polynomials with `(g k).vars ⊆ {k}` and `g k ∣ f` for
all `k`, then `(∏ k ∈ s, g k) ∣ f` for every `s : Finset σ`. -/
theorem prod_finset_dvd_of_forall_dvd {σ R : Type*} [CommRing R]
    {g : σ → MvPolynomial σ R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set σ) ⊆ {k}) {f : MvPolynomial σ R}
    (hdvd : ∀ k, g k ∣ f) (s : Finset σ) :
    (∏ k ∈ s, g k) ∣ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, mul_comm]
    refine dvd_mul_of_dvd_of_dvd_of_inf_eq_zero (hg k) (fun γ hγ ↦ ?_) ih (hdvd k)
    have hk_not_vars : k ∉ (∏ j ∈ s, g j).vars := by
      intro hmem
      have hsub := vars_prod (s := s) g hmem
      obtain ⟨j, hjs, hkj⟩ := Finset.mem_biUnion.mp hsub
      have hjk : k = j := Set.mem_singleton_iff.mp (hgv j (Finset.mem_coe.mpr hkj))
      exact hks (hjk ▸ hjs)
    ext j
    simp only [Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [mem_support_notMem_vars_zero hγ hk_not_vars, Nat.zero_min]
    · rw [support_subset_single_of_vars_subset_singleton (hgv k) _
        (domLeadingExp_mem_support (hg k)) j hjk, Nat.min_zero]

/-- If `(g k | k : Fin n)` are dominant-monic polynomials with `(g k).vars ⊆ {k}` and `g k ∣ f`
for all `k`, then `(∏ k, g k) ∣ f`. -/
theorem prod_dvd_of_forall_dvd {n : ℕ} {R : Type*} [CommRing R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) {f : MvPolynomial (Fin n) R}
    (hdvd : ∀ k, g k ∣ f) :
    (∏ k, g k) ∣ f :=
  prod_finset_dvd_of_forall_dvd hg hgv hdvd Finset.univ

end LemmaB1And24

/-! ### Dominant-monic S-polynomial `sPolyDom` and Lemma D.1 -/

section SPolyDomAndLemmaD1

/-- The S-polynomial of dominant-monic polynomials `f` and `g`,
`monomial (domLeadingExp g - (domLeadingExp f ⊓ domLeadingExp g)) 1 * f -
monomial (domLeadingExp f - (domLeadingExp f ⊓ domLeadingExp g)) 1 * g`. -/
noncomputable def sPolyDom {σ R : Type*} [CommRing R]
    (f g : MvPolynomial σ R) : MvPolynomial σ R :=
  monomial (domLeadingExp g - (domLeadingExp f ⊓ domLeadingExp g)) (1 : R) * f -
    monomial (domLeadingExp f - (domLeadingExp f ⊓ domLeadingExp g)) (1 : R) * g

/-- Definitional unfolding of `sPolyDom`. -/
theorem sPolyDom_def {σ R : Type*} [CommRing R] (f g : MvPolynomial σ R) :
    sPolyDom f g =
      monomial (domLeadingExp g - (domLeadingExp f ⊓ domLeadingExp g)) (1 : R) * f -
        monomial (domLeadingExp f - (domLeadingExp f ⊓ domLeadingExp g)) (1 : R) * g := by
  rw [sPolyDom]

@[simp]
theorem sPolyDom_self {σ R : Type*} [CommRing R] (f : MvPolynomial σ R) : sPolyDom f f = 0 := by
  rw [sPolyDom_def, sub_self]

/-- Antisymmetry of `sPolyDom`. -/
theorem sPolyDom_antisymm {σ R : Type*} [CommRing R] (f g : MvPolynomial σ R) :
    sPolyDom f g = -sPolyDom g f := by
  rw [sPolyDom_def, sPolyDom_def, inf_comm, neg_sub]

/-- For dominant-monic polynomials `f` and `g` and any monomial order `m`,
`m.sPolynomial f g = sPolyDom f g`. -/
theorem sPolynomial_eq_sPolyDom {σ R : Type*} [CommRing R] (m : MonomialOrder σ)
    {f g : MvPolynomial σ R} (hf : IsDomMonic f) (hg : IsDomMonic g) :
    m.sPolynomial f g = sPolyDom f g := by
  rw [MonomialOrder.sPolynomial_def, sPolyDom_def, hf.monomialOrder_degree m,
    hg.monomialOrder_degree m, hf.monomialOrder_leadingCoeff m,
    hg.monomialOrder_leadingCoeff m]
  have h1 : domLeadingExp f ⊔ domLeadingExp g - domLeadingExp f =
      domLeadingExp g - (domLeadingExp f ⊓ domLeadingExp g) := by
    ext i
    simp only [Finsupp.tsub_apply, Finsupp.sup_apply, Finsupp.inf_apply]
    omega
  have h2 : domLeadingExp f ⊔ domLeadingExp g - domLeadingExp g =
      domLeadingExp f - (domLeadingExp f ⊓ domLeadingExp g) := by
    ext i
    simp only [Finsupp.tsub_apply, Finsupp.sup_apply, Finsupp.inf_apply]
    omega
  rw [h1, h2]

/-- A finite dominant-monic family `(g r | r : Λ)` is a dominant-monic Gröbner basis of
`Ideal.span (Set.range g)` if every S-polynomial `sPolyDom (g ξ) (g μ)` admits a representation
`∑ r, p r * g r` with `(p r).support + (g r).support ⊆ lowerClosure (supp S)`. -/
theorem isDomGrobnerBasis_of_sPolyDom_decomp {σ : Type*} {R Λ : Type*}
    [Finite σ] [CommRing R] [Fintype Λ] {g : Λ → MvPolynomial σ R}
    (hg : ∀ r, IsDomMonic (g r))
    (hS : ∀ ξ μ : Λ, ∃ p : Λ → MvPolynomial σ R,
      sPolyDom (g ξ) (g μ) = ∑ r, p r * g r ∧
      ∀ r, ((p r).support : Set (σ →₀ ℕ)) + ((g r).support : Set (σ →₀ ℕ)) ⊆
        (lowerClosure ((sPolyDom (g ξ) (g μ)).support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ))) :
    IsDomGrobnerBasis g (Ideal.span (Set.range g)) := by
  classical
  obtain ⟨m⟩ := MonomialOrder.instNonemptyOfFinite (σ := σ)
  refine (isDomGrobnerBasis_iff_isGroebnerBasis hg m).2
    (MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero ?_ ?_)
  · rintro _ ⟨r, rfl⟩ _
    rw [(hg r).monomialOrder_leadingCoeff m]
    exact isUnit_one
  · rintro _ ⟨ξ, rfl⟩ _ ⟨μ, rfl⟩
    rw [sPolynomial_eq_sPolyDom m (hg ξ) (hg μ)]
    obtain ⟨p, hpdecomp, hpsupp⟩ := hS ξ μ
    let G : Set (MvPolynomial σ R) := Set.range g
    have : Finite G := (Set.finite_range g).to_subtype
    let _ : Fintype G := Fintype.ofFinite G
    let q : G →₀ MvPolynomial σ R :=
      Finsupp.equivFunOnFinite.symm fun b : G ↦ ∑ r : Λ with g r = b.1, p r
    rw [MonomialOrder.isRemainder_iff]
    refine ⟨⟨q, ?_, ?_⟩, by simp⟩
    · rw [add_zero, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hlin : (∑ b : G, q b • (b : MvPolynomial σ R)) = ∑ r : Λ, p r * g r := by
        calc
          ∑ b : G, q b • (b : MvPolynomial σ R)
              = ∑ b : G, (∑ r : Λ with g r = b.1, p r) * b.1 := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                simp [q, smul_eq_mul]
          _ = ∑ b : G, ∑ r : Λ with (⟨g r, r, rfl⟩ : G) = b, p r * g r := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr (by ext r; simp [Subtype.ext_iff]) fun r hr ↦ ?_
                rw [← congrArg Subtype.val (Finset.mem_filter.mp hr).2]
          _ = ∑ r : Λ, p r * g r :=
                Finset.sum_fiberwise Finset.univ (fun r : Λ ↦ (⟨g r, r, rfl⟩ : G))
                  (fun r ↦ p r * g r)
      rw [hlin, hpdecomp]
    · intro b
      by_cases hqb : q b = 0
      · simp [hqb]
      obtain ⟨r₀, hr₀⟩ := b.2
      have hb0 : (b : MvPolynomial σ R) ≠ 0 := hr₀ ▸ (hg r₀).ne_zero
      have hqb_sum : (∑ r : Λ with g r = b.1, p r) ≠ 0 := by
        simpa [q] using hqb
      have hdeg_mem : m.degree (q b) ∈ (∑ r : Λ with g r = b.1, p r).support := by
        have hmem := m.degree_mem_support hqb
        simpa [q] using hmem
      obtain ⟨r₁, hr₁, hr₁deg⟩ := Finset.mem_biUnion.mp (support_sum hdeg_mem)
      rw [Finset.mem_filter] at hr₁
      have hgr₁ : g r₁ = (b : MvPolynomial σ R) := hr₁.2
      have hb_supp : m.degree (b : MvPolynomial σ R) ∈ (g r₁).support := by
        rw [← hgr₁, (hg r₁).monomialOrder_degree m]
        exact domLeadingExp_mem_support (hg r₁)
      have hlc : m.degree (q b) + m.degree (b : MvPolynomial σ R) ∈
          (lowerClosure ((sPolyDom (g ξ) (g μ)).support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) :=
        hpsupp r₁ (Set.add_mem_add hr₁deg hb_supp)
      rw [SetLike.mem_coe, mem_lowerClosure] at hlc
      obtain ⟨γ, hγ, hleγ⟩ := hlc
      have hS0 : sPolyDom (g ξ) (g μ) ≠ 0 := by
        intro h0
        simp [h0] at hγ
      rw [MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hb0 hqb hS0, ← map_add,
        add_comm (m.degree (b : MvPolynomial σ R))]
      exact (m.toSyn_monotone hleγ).trans (m.le_degree hγ)

end SPolyDomAndLemmaD1

/-! ### Lemma 2.7 and Lemma D.2: Power products of univariate monics -/

section UnivariatePowers

/-- A power product `∏ k, g k ^ α k` of dominant-monic polynomials over a nontrivial commutative
semiring is dominant-monic. -/
theorem isDomMonic_prod_pow {n : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k)) (α : Fin n →₀ ℕ) :
    IsDomMonic (∏ k, g k ^ α k) :=
  isDomMonic_prod Finset.univ (fun k ↦ g k ^ α k) fun k _ ↦ isDomMonic_pow (hg k) (α k)

/-- For `[NeZero n]`, a power product `∏ k, g k ^ α k` of dominant-monic polynomials is
dominant-monic without an explicit `[Nontrivial R]` assumption. -/
theorem isDomMonic_prod_pow_of_neZero {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k)) (α : Fin n →₀ ℕ) :
    IsDomMonic (∏ k, g k ^ α k) := by
  have : Nontrivial R := (hg ⟨0, NeZero.pos n⟩).nontrivial
  exact isDomMonic_prod_pow hg α

/-- The greatest exponent of `∏ k, g k ^ α k` for univariate dominant-monic `g k` is
`k ↦ (g k).totalDegree * α k`. -/
theorem domLeadingExp_prod_pow {n : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α : Fin n →₀ ℕ) :
    domLeadingExp (∏ k, g k ^ α k) =
      Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * α k := by
  rw [domLeadingExp_prod Finset.univ (fun k ↦ g k ^ α k) fun k _ ↦ isDomMonic_pow (hg k) (α k)]
  simp_rw [domLeadingExp_pow (hg _), domLeadingExp_eq_single_totalDegree (hg _) (hgv _),
    Finsupp.smul_single, smul_eq_mul, mul_comm (α _)]
  rw [← Finsupp.equivFunOnFinite_symm_eq_sum]

/-- For `[NeZero n]`, the greatest exponent of `∏ k, g k ^ α k` for univariate dominant-monic
`g k` is `k ↦ (g k).totalDegree * α k` without an explicit `[Nontrivial R]` assumption. -/
theorem domLeadingExp_prod_pow_of_neZero {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α : Fin n →₀ ℕ) :
    domLeadingExp (∏ k, g k ^ α k) =
      Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * α k := by
  have : Nontrivial R := (hg ⟨0, NeZero.pos n⟩).nontrivial
  exact domLeadingExp_prod_pow hg hgv α

/-- Coordinate form of `domLeadingExp_prod_pow`. -/
theorem domLeadingExp_prod_pow_apply {n : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α : Fin n →₀ ℕ) (k : Fin n) :
    domLeadingExp (∏ j, g j ^ α j) k = (g k).totalDegree * α k := by
  rw [domLeadingExp_prod_pow hg hgv α, Finsupp.coe_equivFunOnFinite_symm]

/-- Coordinate form of `domLeadingExp_prod_pow_of_neZero`. -/
theorem domLeadingExp_prod_pow_apply_of_neZero {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α : Fin n →₀ ℕ) (k : Fin n) :
    domLeadingExp (∏ j, g j ^ α j) k = (g k).totalDegree * α k := by
  have : Nontrivial R := (hg ⟨0, NeZero.pos n⟩).nontrivial
  exact domLeadingExp_prod_pow_apply hg hgv α k

private lemma prod_X_pow_totalDegree_mul_eq_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin n → MvPolynomial (Fin n) R) (u : Fin n → ℕ) :
    (∏ k, (X k : MvPolynomial (Fin n) R) ^ ((g k).totalDegree * u k)) =
      monomial (Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * u k) (1 : R) := by
  rw [monomial_one_eq_prod_X_pow]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finsupp.coe_equivFunOnFinite_symm]

private lemma prod_pow_eq_prod_pow_inf_mul {n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin n → MvPolynomial (Fin n) R) (α β : Fin n →₀ ℕ) :
    (∏ k, g k ^ α k) = (∏ k, g k ^ (α ⊓ β) k) * ∏ k, g k ^ (α k - (α ⊓ β) k) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_add, Finsupp.inf_apply, add_tsub_cancel_of_le (min_le_left (α k) (β k))]

private lemma sPolyDom_prod_pow_eq_sub {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α β : Fin n →₀ ℕ) :
    let θ := Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * (β k - (α ⊓ β) k)
    let ρ := Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * (α k - (α ⊓ β) k)
    sPolyDom (∏ k, g k ^ α k) (∏ k, g k ^ β k) =
      monomial θ (1 : R) * (∏ k, g k ^ α k) - monomial ρ (1 : R) * (∏ k, g k ^ β k) := by
  intro θ ρ
  rw [sPolyDom_def, domLeadingExp_prod_pow hg hgv α, domLeadingExp_prod_pow hg hgv β]
  have h1 : (Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * β k) -
      ((Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * α k) ⊓
        (Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * β k)) = θ := by
    ext k
    simp only [θ, Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.coe_equivFunOnFinite_symm]
    rcases le_total (α k) (β k) with h | h
    · simp [h, Nat.mul_le_mul_left, Nat.mul_sub_left_distrib]
    · simp [h, Nat.mul_le_mul_left]
  have h2 : (Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * α k) -
      ((Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * α k) ⊓
        (Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * β k)) = ρ := by
    ext k
    simp only [ρ, Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.coe_equivFunOnFinite_symm]
    rcases le_total (α k) (β k) with h | h
    · simp [h, Nat.mul_le_mul_left]
    · simp [h, Nat.mul_le_mul_left, Nat.mul_sub_left_distrib]
  rw [h1, h2]

private lemma sPolyDom_reduced_inf_eq_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (g : Fin n → MvPolynomial (Fin n) R) (α β : Fin n →₀ ℕ) :
    (Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * (β k - (α ⊓ β) k)) ⊓
      (Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * (α k - (α ⊓ β) k)) = 0 := by
  ext k
  simp only [Finsupp.inf_apply, Finsupp.coe_equivFunOnFinite_symm,
    Finsupp.coe_zero, Pi.zero_apply]
  rcases le_total (α k) (β k) with h | h <;> simp [h]

private lemma sPolyDom_reduced_eq_sub {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α β : Fin n →₀ ℕ) :
    let lam := β - (α ⊓ β)
    let μ := α - (α ⊓ β)
    let θ := Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * lam k
    let ρ := Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * μ k
    sPolyDom (∏ k, g k ^ μ k) (∏ k, g k ^ lam k) =
      monomial θ (1 : R) * (∏ k, g k ^ μ k) - monomial ρ (1 : R) * (∏ k, g k ^ lam k) := by
  intro lam μ θ ρ
  rw [sPolyDom_def, domLeadingExp_prod_pow hg hgv lam, domLeadingExp_prod_pow hg hgv μ,
    inf_comm, show θ ⊓ ρ = 0 from sPolyDom_reduced_inf_eq_zero g α β, tsub_zero, tsub_zero]

private lemma support_sPolyDom_reduced_left {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α β : Fin n →₀ ℕ) :
    let lam := β - (α ⊓ β)
    let μ := α - (α ⊓ β)
    let h₁ : MvPolynomial (Fin n) R :=
      (∏ k, X k ^ ((g k).totalDegree * lam k)) - ∏ k, g k ^ lam k
    ((h₁.support : Set (Fin n →₀ ℕ)) + ((∏ k, g k ^ μ k).support : Set (Fin n →₀ ℕ)) ⊆
      (lowerClosure ((sPolyDom (∏ k, g k ^ μ k) (∏ k, g k ^ lam k)).support :
        Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) := by
  classical
  intro lam μ h₁
  let θ := Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * lam k
  let ρ := Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * μ k
  let Gμ : MvPolynomial (Fin n) R := ∏ k, g k ^ μ k
  let Glam : MvPolynomial (Fin n) R := ∏ k, g k ^ lam k
  have hθ : domLeadingExp Glam = θ := domLeadingExp_prod_pow hg hgv lam
  have hρ : domLeadingExp Gμ = ρ := domLeadingExp_prod_pow hg hgv μ
  have hGlam : IsDomMonic Glam := isDomMonic_prod_pow hg lam
  have hGμ : IsDomMonic Gμ := isDomMonic_prod_pow hg μ
  have hdisj : θ ⊓ ρ = 0 := sPolyDom_reduced_inf_eq_zero g α β
  have hf_eq : sPolyDom Gμ Glam = monomial θ (1 : R) * Gμ - monomial ρ (1 : R) * Glam :=
    sPolyDom_reduced_eq_sub hg hgv α β
  have hh₁_eq : h₁ = monomial θ (1 : R) - Glam := by
    dsimp [h₁]
    rw [prod_X_pow_totalDegree_mul_eq_monomial]
  rintro x ⟨ε, hε, δ, hδ, rfl⟩
  rw [Finset.mem_coe] at hε hδ
  have hεθ_ne : ε ≠ θ := by
    intro hEq
    subst hEq
    rw [mem_support_iff, hh₁_eq, coeff_sub, coeff_monomial] at hε
    simp [hθ ▸ coeff_domLeadingExp hGlam] at hε
  have hεGlam : ε ∈ Glam.support := by
    rw [hh₁_eq, sub_eq_add_neg] at hε
    rcases Finset.mem_union.mp (support_add hε) with hmon | hneg
    · exact absurd (Finset.mem_singleton.mp (support_monomial_subset hmon)) hεθ_ne
    · simpa using hneg
  have hε_le : ε ≤ θ := hθ ▸ le_domLeadingExp hGlam hεGlam
  have hnot_le : ¬ θ ≤ ε + ρ := by
    have hex : ∃ k, ε k < θ k := by
      by_contra! hge
      exact hεθ_ne (le_antisymm hε_le hge)
    obtain ⟨k, hk⟩ := hex
    have hθpos : 0 < θ k := lt_of_le_of_lt (Nat.zero_le _) hk
    have hρk : ρ k = 0 := by
      have hk0 := DFunLike.congr_fun hdisj k
      simp only [Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply] at hk0
      omega
    intro hle
    have hlek := hle k
    change θ k ≤ ε k + ρ k at hlek
    omega
  have hcoeff1 : (monomial θ (1 : R) * Gμ).coeff (ε + ρ) = 0 := by
    rw [← notMem_support_iff]
    intro hmem
    obtain ⟨a, ha, b, _, hab⟩ := Finset.mem_add.mp (support_mul _ _ hmem)
    have haθ : a = θ := Finset.mem_singleton.mp (support_monomial_subset ha)
    subst haθ
    exact hnot_le (hab ▸ le_self_add)
  have hcoeff2 : (monomial ρ (1 : R) * Glam).coeff (ε + ρ) = Glam.coeff ε := by
    rw [add_comm ε ρ, coeff_monomial_mul, one_mul]
  have hf_mem : ε + ρ ∈ (sPolyDom Gμ Glam).support := by
    rw [mem_support_iff, hf_eq, coeff_sub, hcoeff1, hcoeff2, zero_sub, neg_ne_zero]
    exact mem_support_iff.mp hεGlam
  rw [SetLike.mem_coe, mem_lowerClosure]
  exact ⟨ε + ρ, hf_mem, add_le_add_right (hρ ▸ le_domLeadingExp hGμ hδ) ε⟩

/-- Explicit S-polynomial decomposition with support lower-closure bounds for two power products
of univariate dominant-monic polynomials. -/
theorem sPolyDom_prod_pow_decomp {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α β : Fin n →₀ ℕ) :
    let φ := sPolyDom (∏ k, g k ^ α k) (∏ k, g k ^ β k)
    let h₁ : MvPolynomial (Fin n) R :=
      (∏ k, X k ^ ((g k).totalDegree * (β k - (α ⊓ β) k))) -
        (∏ k, g k ^ (β k - (α ⊓ β) k))
    let h₂ : MvPolynomial (Fin n) R :=
      (∏ k, g k ^ (α k - (α ⊓ β) k)) -
        (∏ k, X k ^ ((g k).totalDegree * (α k - (α ⊓ β) k)))
    φ = h₁ * (∏ k, g k ^ α k) + h₂ * (∏ k, g k ^ β k) ∧
      ((h₁.support : Set (Fin n →₀ ℕ)) +
        ((∏ k, g k ^ α k).support : Set (Fin n →₀ ℕ)) ⊆
          (lowerClosure (φ.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) ∧
      ((h₂.support : Set (Fin n →₀ ℕ)) +
        ((∏ k, g k ^ β k).support : Set (Fin n →₀ ℕ)) ⊆
          (lowerClosure (φ.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) := by
  intro φ h₁ h₂
  let lam := β - (α ⊓ β)
  let μ := α - (α ⊓ β)
  let θ := Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * lam k
  let ρ := Finsupp.equivFunOnFinite.symm fun k ↦ (g k).totalDegree * μ k
  let Gα : MvPolynomial (Fin n) R := ∏ k, g k ^ α k
  let Gβ : MvPolynomial (Fin n) R := ∏ k, g k ^ β k
  let Gμ : MvPolynomial (Fin n) R := ∏ k, g k ^ μ k
  let Glam : MvPolynomial (Fin n) R := ∏ k, g k ^ lam k
  let Ginf : MvPolynomial (Fin n) R := ∏ k, g k ^ (α ⊓ β) k
  let f : MvPolynomial (Fin n) R := sPolyDom Gμ Glam
  have hGinf : IsDomMonic Ginf := isDomMonic_prod_pow hg (α ⊓ β)
  have hGα_fac : Gα = Ginf * Gμ := prod_pow_eq_prod_pow_inf_mul g α β
  have hGβ_fac : Gβ = Ginf * Glam := by
    dsimp [Gβ, Ginf, Glam, lam]
    rw [prod_pow_eq_prod_pow_inf_mul g β α, inf_comm]
    rfl
  have hf_eq : f = monomial θ (1 : R) * Gμ - monomial ρ (1 : R) * Glam :=
    sPolyDom_reduced_eq_sub hg hgv α β
  have hφ_eq : φ = monomial θ (1 : R) * Gα - monomial ρ (1 : R) * Gβ :=
    sPolyDom_prod_pow_eq_sub hg hgv α β
  have hφ_f : φ = f * Ginf := by
    rw [hφ_eq, hf_eq, hGα_fac, hGβ_fac]
    ring
  have hh₁_eq : h₁ = monomial θ (1 : R) - Glam := by
    dsimp [h₁]
    rw [prod_X_pow_totalDegree_mul_eq_monomial]
    rfl
  have hh₂_eq : h₂ = Gμ - monomial ρ (1 : R) := by
    dsimp [h₂]
    rw [prod_X_pow_totalDegree_mul_eq_monomial]
    rfl
  have hD4 : φ = h₁ * Gα + h₂ * Gβ := by
    rw [hφ_eq, hh₁_eq, hh₂_eq, hGα_fac, hGβ_fac]
    ring
  have hD9 : (h₁.support : Set (Fin n →₀ ℕ)) + (Gμ.support : Set (Fin n →₀ ℕ)) ⊆
      (lowerClosure (f.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) :=
    support_sPolyDom_reduced_left hg hgv α β
  have hD10 : (h₂.support : Set (Fin n →₀ ℕ)) + (Glam.support : Set (Fin n →₀ ℕ)) ⊆
      (lowerClosure (f.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) := by
    have hswap := support_sPolyDom_reduced_left hg hgv β α
    have hh₂_supp : h₂.support =
        ((∏ k, X k ^ ((g k).totalDegree * (α k - (β ⊓ α) k))) -
           ∏ k, g k ^ (α k - (β ⊓ α) k)).support := by
      rw [← support_neg]
      simp [h₂, inf_comm, neg_sub]
    have hf_supp : f.support = (sPolyDom Glam Gμ).support := by
      rw [← support_neg, ← sPolyDom_antisymm]
    have hGlam_eq : Glam = ∏ k, g k ^ (β - (β ⊓ α)) k := by
      simp [Glam, lam, inf_comm]
    have hGμ_eq : Gμ = ∏ k, g k ^ (α - (β ⊓ α)) k := by
      simp [Gμ, μ, inf_comm]
    rw [hh₂_supp, hf_supp, hGlam_eq, hGμ_eq]
    exact hswap
  have hD5 : (h₁.support : Set (Fin n →₀ ℕ)) + (Gα.support : Set (Fin n →₀ ℕ)) ⊆
      (lowerClosure (φ.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) := by
    rw [hφ_f, hGα_fac, mul_comm Ginf Gμ]
    exact hGinf.add_support_mul_subset hD9
  have hD6 : (h₂.support : Set (Fin n →₀ ℕ)) + (Gβ.support : Set (Fin n →₀ ℕ)) ⊆
      (lowerClosure (φ.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) := by
    rw [hφ_f, hGβ_fac, mul_comm Ginf Glam]
    exact hGinf.add_support_mul_subset hD10
  exact ⟨hD4, hD5, hD6⟩

/-- For `[NeZero n]`, explicit S-polynomial decomposition with support lower-closure bounds for
two power products of univariate dominant-monic polynomials without an explicit `[Nontrivial R]`
assumption. -/
theorem sPolyDom_prod_pow_decomp_of_neZero {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (α β : Fin n →₀ ℕ) :
    let φ := sPolyDom (∏ k, g k ^ α k) (∏ k, g k ^ β k)
    let h₁ : MvPolynomial (Fin n) R :=
      (∏ k, X k ^ ((g k).totalDegree * (β k - (α ⊓ β) k))) -
        (∏ k, g k ^ (β k - (α ⊓ β) k))
    let h₂ : MvPolynomial (Fin n) R :=
      (∏ k, g k ^ (α k - (α ⊓ β) k)) -
        (∏ k, X k ^ ((g k).totalDegree * (α k - (α ⊓ β) k)))
    φ = h₁ * (∏ k, g k ^ α k) + h₂ * (∏ k, g k ^ β k) ∧
      ((h₁.support : Set (Fin n →₀ ℕ)) +
        ((∏ k, g k ^ α k).support : Set (Fin n →₀ ℕ)) ⊆
          (lowerClosure (φ.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) ∧
      ((h₂.support : Set (Fin n →₀ ℕ)) +
        ((∏ k, g k ^ β k).support : Set (Fin n →₀ ℕ)) ⊆
          (lowerClosure (φ.support : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))) := by
  have : Nontrivial R := (hg ⟨0, NeZero.pos n⟩).nontrivial
  exact sPolyDom_prod_pow_decomp hg hgv α β

/-- For a finite subset `A : Finset (Fin n →₀ ℕ)` and univariate dominant-monic polynomials
`(g k | k : Fin n)`, the family `(∏ k, g k ^ α k | α ∈ A)` is a dominant-monic Gröbner basis of
the ideal it generates. -/
theorem isDomGrobnerBasis_prod_pow {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (A : Finset (Fin n →₀ ℕ)) :
    IsDomGrobnerBasis (fun α : A ↦ ∏ k, g k ^ (α.1 k))
      (Ideal.span (Set.range fun α : A ↦ ∏ k, g k ^ (α.1 k))) := by
  classical
  refine isDomGrobnerBasis_of_sPolyDom_decomp (fun α ↦ isDomMonic_prod_pow hg α.1) fun ξ μ ↦ ?_
  obtain ⟨hD4, hD5, hD6⟩ := sPolyDom_prod_pow_decomp hg hgv ξ.1 μ.1
  let h₁ : MvPolynomial (Fin n) R :=
    (∏ k, X k ^ ((g k).totalDegree * (μ.1 k - (ξ.1 ⊓ μ.1) k))) -
      (∏ k, g k ^ (μ.1 k - (ξ.1 ⊓ μ.1) k))
  let h₂ : MvPolynomial (Fin n) R :=
    (∏ k, g k ^ (ξ.1 k - (ξ.1 ⊓ μ.1) k)) -
      (∏ k, X k ^ ((g k).totalDegree * (ξ.1 k - (ξ.1 ⊓ μ.1) k)))
  let p : A → MvPolynomial (Fin n) R :=
    fun r ↦ (if r = ξ then h₁ else 0) + (if r = μ then h₂ else 0)
  refine ⟨p, ?_, fun r x hx ↦ ?_⟩
  · calc
      sPolyDom (∏ k, g k ^ ξ.1 k) (∏ k, g k ^ μ.1 k)
          = h₁ * (∏ k, g k ^ ξ.1 k) + h₂ * (∏ k, g k ^ μ.1 k) := hD4
      _ = (∑ r : A, (if r = ξ then h₁ else 0) * (∏ k, g k ^ r.1 k)) +
            (∑ r : A, (if r = μ then h₂ else 0) * (∏ k, g k ^ r.1 k)) := by
            simp [ite_mul, zero_mul]
      _ = ∑ r : A, p r * (∏ k, g k ^ r.1 k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [p, add_mul]
  · obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_union.mp (support_add ha) with ha1 | ha2
    · by_cases hr : r = ξ
      · subst hr
        simp only [↓reduceIte] at ha1
        exact hD5 (Set.add_mem_add ha1 hb)
      · simp [hr] at ha1
    · by_cases hr : r = μ
      · subst hr
        simp only [↓reduceIte] at ha2
        exact hD6 (Set.add_mem_add ha2 hb)
      · simp [hr] at ha2

/-- For `[NeZero n]`, `(∏ k, g k ^ α k | α ∈ A)` is a dominant-monic Gröbner basis of the ideal
it generates without an explicit `[Nontrivial R]` assumption. -/
theorem isDomGrobnerBasis_prod_pow_of_neZero {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) (A : Finset (Fin n →₀ ℕ)) :
    IsDomGrobnerBasis (fun α : A ↦ ∏ k, g k ^ (α.1 k))
      (Ideal.span (Set.range fun α : A ↦ ∏ k, g k ^ (α.1 k))) := by
  have : Nontrivial R := (hg ⟨0, NeZero.pos n⟩).nontrivial
  exact isDomGrobnerBasis_prod_pow hg hgv A

/-- For a finite set `A : Set (Fin n →₀ ℕ)` and univariate dominant-monic polynomials `g k`,
`(∏ k, g k ^ α k | α ∈ A)` is a dominant-monic Gröbner basis of the ideal it generates. -/
theorem isDomGrobnerBasis_prod_pow_of_finite {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) {A : Set (Fin n →₀ ℕ)} (hA : A.Finite) :
    IsDomGrobnerBasis (fun α : A ↦ ∏ k, g k ^ (α.1 k))
      (Ideal.span (Set.range fun α : A ↦ ∏ k, g k ^ (α.1 k))) := by
  have hgb := isDomGrobnerBasis_prod_pow hg hgv hA.toFinset
  have hrange : (Set.range fun α : hA.toFinset ↦ ∏ k, g k ^ (α.1 k)) =
      (Set.range fun α : A ↦ ∏ k, g k ^ (α.1 k)) := by
    ext p
    simp [Set.Finite.mem_toFinset]
  rw [hrange] at hgb
  refine isDomGrobnerBasis_iff.mpr ⟨fun α ↦ isDomMonic_prod_pow hg α.1, ?_, fun τ hτ hτ0 ↦ ?_⟩
  · exact Ideal.subset_span
  · obtain ⟨γ, hγ, ⟨α, hα⟩, hle⟩ := hgb.exists_domLeadingExp_le hτ hτ0
    exact ⟨γ, hγ, ⟨α, hA.mem_toFinset.mp hα⟩, hle⟩

/-- For `[NeZero n]` and a finite set `A : Set (Fin n →₀ ℕ)`, `(∏ k, g k ^ α k | α ∈ A)` is a
dominant-monic Gröbner basis of the ideal it generates without an explicit `[Nontrivial R]`
assumption. -/
theorem isDomGrobnerBasis_prod_pow_of_finite_of_neZero {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ k, IsDomMonic (g k))
    (hgv : ∀ k, ((g k).vars : Set (Fin n)) ⊆ {k}) {A : Set (Fin n →₀ ℕ)} (hA : A.Finite) :
    IsDomGrobnerBasis (fun α : A ↦ ∏ k, g k ^ (α.1 k))
      (Ideal.span (Set.range fun α : A ↦ ∏ k, g k ^ (α.1 k))) := by
  have : Nontrivial R := (hg ⟨0, NeZero.pos n⟩).nontrivial
  exact isDomGrobnerBasis_prod_pow_of_finite hg hgv hA

end UnivariatePowers

end Papers.arxiv_2304_07701
