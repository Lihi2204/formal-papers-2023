module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Leonid Makar-Limanov,
   Ualbai Umirbaev, "Automorphisms of Veronese subalgebras of polynomial algebras and free
   Poisson algebras", arXiv:2307.07823, https://arxiv.org/abs/2307.07823, DOI:
   https://doi.org/10.1142/s0219498825500951. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07823.WeightedVeroneseAut
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Coprimality and Homogeneity of Weighted Veronese Fraction Ratios

This module establishes the polynomial divisibility and `ZMod d`-homogeneity lemmas needed
in Section 4 of Bakhyt Aitzhanova, Leonid Makar-Limanov, and Ualbai Umirbaev,
*Automorphisms of Veronese subalgebras of polynomial algebras and free Poisson algebras*
(`arXiv:2307.07823v1`).

## Main declarations

- `isRelPrime_map_of_isRelPrime`: coprime multivariate polynomials over a field `K` remain
  coprime after base change to any field extension `L`.
- `mem_weightedVeroneseSubalgebra_of_mul_mem_left`: if `f ≠ 0`, `f ∈ P₀`, and `v * f ∈ P₀`,
  then `v ∈ P₀`.
- `pow_mem_weightedVeroneseSubalgebra_of_relPrime_veronese_ratio`: if `1 ≤ d`, `f₁` and `f₂`
  are coprime (`f₁ ≠ 0`), and `a₁ * f₂ ^ d = a₂ * f₁ ^ d` with `a₁, a₂ ∈ P₀`, `a₁ ≠ 0`, then
  `f₁ ^ d ∈ P₀` over any field `K` (including `char K ∣ d`).
- `isWeightedHomogeneous_of_relPrime_veronese_mul`: if `f₁` and `f₂` are coprime (`f₁ ≠ 0`) and
  `f₂ * g₁ = f₁ * g₂` with `g₁, g₂ ∈ P₀`, `g₁ ≠ 0`, then `f₁` is `ZMod d`-homogeneous.
- `eq_C_of_dvd_X_pow_of_ne`: common divisors of `X i₁ ^ m₁` and `X i₂ ^ m₂` for `i₁ ≠ i₂`
  are nonzero constants.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07823

open MvPolynomial

/-- Coprime multivariate polynomials over a field `K` remain coprime after scalar extension
`map (algebraMap K L)` to any field extension `L`. -/
theorem isRelPrime_map_of_isRelPrime {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} {f₁ f₂ : MvPolynomial ι K} (hrel : IsRelPrime f₁ f₂) (hf₁ : f₁ ≠ 0) :
    IsRelPrime (map (algebraMap K L) f₁) (map (algebraMap K L) f₂) := by
  classical
  have hinj : Function.Injective (algebraMap K L) := RingHom.injective _
  by_cases hf₂ : f₂ = 0
  · subst hf₂
    rw [isRelPrime_zero_right] at hrel
    exact fun d hd₁ _ ↦ isUnit_of_dvd_unit hd₁ (hrel.map (map (algebraMap K L)))
  let B := Module.Basis.ofVectorSpace K L
  let proj : Module.Basis.ofVectorSpaceIndex K L → MvPolynomial ι L → MvPolynomial ι K :=
    fun b g ↦ ∑ m ∈ g.support, monomial m (B.repr (g.coeff m) b)
  have hproj_coeff : ∀ (b : Module.Basis.ofVectorSpaceIndex K L) (g : MvPolynomial ι L)
      (m : ι →₀ ℕ), (proj b g).coeff m = B.repr (g.coeff m) b := by
    intro b g m
    simp only [proj, coeff_sum]
    by_cases hm : m ∈ g.support
    · rw [Finset.sum_eq_single m]
      · rw [coeff_monomial]; simp only [↓reduceIte]
      · intro n _ hnm
        rw [coeff_monomial, ite_eq_right (fun h ↦ absurd h hnm)]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · simp [notMem_support_iff.mp hm]
      · intro n hn
        have hnm : n ≠ m := fun h ↦ hm (h ▸ hn)
        rw [coeff_monomial, ite_eq_right (fun h ↦ absurd h hnm)]
  have hproj_deg : ∀ (b : Module.Basis.ofVectorSpaceIndex K L) (g : MvPolynomial ι L),
      (proj b g).totalDegree ≤ g.totalDegree := by
    intro b g
    rw [totalDegree, totalDegree]
    refine Finset.sup_mono fun m hm ↦ ?_
    rw [mem_support_iff, hproj_coeff] at hm
    rw [mem_support_iff]
    intro h0
    rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hm
    exact hm rfl
  have hproj_mul : ∀ (b : Module.Basis.ofVectorSpaceIndex K L) (g : MvPolynomial ι L)
      (f : MvPolynomial ι K), proj b (g * map (algebraMap K L) f) = proj b g * f := by
    intro b g f
    ext m
    rw [hproj_coeff, coeff_mul, coeff_mul]
    have hterm : ∀ p ∈ Finset.antidiagonal m,
        B.repr (g.coeff p.1 * (map (algebraMap K L) f).coeff p.2) b =
          B.repr (g.coeff p.1) b * f.coeff p.2 := by
      intro p _
      rw [coeff_map, mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]
    change (B.coord b) (∑ p ∈ Finset.antidiagonal m,
        g.coeff p.1 * (map (algebraMap K L) f).coeff p.2) =
      ∑ p ∈ Finset.antidiagonal m, (proj b g).coeff p.1 * f.coeff p.2
    rw [map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    change B.repr (g.coeff p.1 * (map (algebraMap K L) f).coeff p.2) b =
      (proj b g).coeff p.1 * f.coeff p.2
    rw [hterm p hp, hproj_coeff]
  intro d hd₁ hd₂
  by_contra hnot_unit
  rcases hd₁ with ⟨B_poly, hB_eq⟩
  rcases hd₂ with ⟨A_poly, hA_eq⟩
  have hmap_ne : ∀ {p : MvPolynomial ι K}, p ≠ 0 → map (algebraMap K L) p ≠ 0 := by
    intro p hp h0
    exact hp (map_injective _ hinj (h0.trans (map_zero _).symm))
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hB_eq; exact hmap_ne hf₁ hB_eq
  have hB_ne : B_poly ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hB_eq; exact hmap_ne hf₁ hB_eq
  have hA_ne : A_poly ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hA_eq; exact hmap_ne hf₂ hA_eq
  have hd_deg : 1 ≤ d.totalDegree := by
    by_contra hlt
    have hd0 : d.totalDegree = 0 := by omega
    have hdC : d = C (d.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C, ite_eq_right (fun h ↦ absurd h.symm hm), notMem_support_iff.mp]
        intro hmem
        have hle := Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
        rw [← totalDegree, hd0] at hle
        have hsum0 : m.sum (fun _ e ↦ e) = 0 := by omega
        exact hm (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          have hpos : 0 < m x := (Finsupp.mem_support_iff.mp hx).bot_lt
          have hle2 : m x ≤ m.sum fun _ e ↦ e :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
          omega))
    have hc0 : d.coeff 0 ≠ 0 := by
      intro h0; rw [hdC, h0, map_zero] at hd_ne; exact hd_ne rfl
    exact hnot_unit (hdC ▸ (IsUnit.mk0 (d.coeff 0) hc0).map C)
  have hA_deg : A_poly.totalDegree < f₂.totalDegree := by
    have hdeg_le : (map (algebraMap K L) f₂).totalDegree ≤ f₂.totalDegree := by
      rw [totalDegree, totalDegree]
      refine Finset.sup_mono fun m hm ↦ ?_
      rw [mem_support_iff, coeff_map] at hm
      rw [mem_support_iff]
      exact fun h0 ↦ hm (by rw [h0, map_zero])
    have hlt2 : A_poly.totalDegree < (map (algebraMap K L) f₂).totalDegree := by
      rw [hA_eq, totalDegree_mul_of_isDomain hd_ne hA_ne]
      omega
    exact lt_of_lt_of_le hlt2 hdeg_le
  have hcross : A_poly * map (algebraMap K L) f₁ = B_poly * map (algebraMap K L) f₂ := by
    rw [hB_eq, hA_eq]; ring
  have hA_zero : ∀ b : Module.Basis.ofVectorSpaceIndex K L, proj b A_poly = 0 := by
    intro b
    have hproj_eq : proj b A_poly * f₁ = f₂ * proj b B_poly := by
      rw [← hproj_mul b A_poly f₁, mul_comm f₂, ← hproj_mul b B_poly f₂, hcross]
    have hdvd : f₂ ∣ proj b A_poly :=
      hrel.symm.dvd_of_dvd_mul_right ⟨proj b B_poly, hproj_eq⟩
    by_contra hne
    have hle := totalDegree_le_of_dvd_of_isDomain hdvd hne
    exact not_lt_of_ge (le_trans hle (hproj_deg b A_poly)) hA_deg
  apply hA_ne
  ext m
  have hzero_coeff : (0 : MvPolynomial ι L).coeff m = 0 := rfl
  rw [hzero_coeff]
  apply B.repr.injective
  ext b
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, ← hproj_coeff, hA_zero b]
  rfl

/-- If `f ≠ 0`, `f ∈ weightedVeroneseSubalgebra K w d`,
and `v * f ∈ weightedVeroneseSubalgebra K w d`, then `v ∈ weightedVeroneseSubalgebra K w d`. -/
theorem mem_weightedVeroneseSubalgebra_of_mul_mem_left {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) (d : ℕ) {v f : MvPolynomial ι K} (hf : f ≠ 0)
    (hf0 : f ∈ weightedVeroneseSubalgebra K w d)
    (hvf : v * f ∈ weightedVeroneseSubalgebra K w d) :
    v ∈ weightedVeroneseSubalgebra K w d := by
  classical
  rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero] at hf0 hvf ⊢
  let wm : ι → ZMod d := fun j ↦ (w j : ZMod d)
  have hfin : (fun r ↦ weightedHomogeneousComponent wm r v).HasFiniteSupport :=
    weightedHomogeneousComponent_finsupp v
  have hnotmem : ∀ r, r ∉ hfin.toFinset → weightedHomogeneousComponent wm r v = 0 := fun r hr ↦ by
    contrapose! hr; exact hfin.mem_toFinset.mpr hr
  have hv_sum : ∑ r ∈ hfin.toFinset, weightedHomogeneousComponent wm r v = v := by
    rw [← finsum_eq_sum _ hfin]; exact sum_weightedHomogeneousComponent wm v
  have hv_zero : ∀ r ∈ hfin.toFinset, r ≠ 0 → weightedHomogeneousComponent wm r v = 0 := by
    intro r _ hr0
    have hcomp : weightedHomogeneousComponent wm r (v * f) = 0 :=
      IsWeightedHomogeneous.weightedHomogeneousComponent_ne r hvf hr0
    rw [← hv_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single r] at hcomp
    · have hmem : weightedHomogeneousComponent wm r v * f ∈ weightedModSubmodule K w d r := by
        rw [mem_weightedHomogeneousSubmodule]
        simpa only [add_zero] using (weightedHomogeneousComponent_mem wm v r).mul hf0
      rw [hmem.weightedHomogeneousComponent_same] at hcomp
      exact mul_right_cancel₀ hf (hcomp.trans (zero_mul f).symm)
    · intro s _ hsr
      have hmem : weightedHomogeneousComponent wm s v * f ∈ weightedModSubmodule K w d s := by
        rw [mem_weightedHomogeneousSubmodule]
        simpa only [add_zero] using (weightedHomogeneousComponent_mem wm v s).mul hf0
      exact hmem.weightedHomogeneousComponent_ne r hsr.symm
    · intro hr_not; rw [hnotmem r hr_not, zero_mul, map_zero]
  have hv_eq : v = weightedHomogeneousComponent wm 0 v :=
    hv_sum.symm.trans (Finset.sum_eq_single 0 (fun r hr hr0 ↦ hv_zero r hr hr0) (hnotmem 0))
  change v ∈ weightedModSubmodule K w d 0
  rw [hv_eq]
  exact weightedHomogeneousComponent_mem wm v 0

/-- If `f₁` and `f₂` are coprime polynomials (`f₁ ≠ 0`) over any field `K` and `f₂ * g₁ = f₁ * g₂`
for `g₁, g₂ ∈ weightedVeroneseSubalgebra K w d` with `g₁ ≠ 0`, then `f₁` is `ZMod d`-homogeneous
(`f₁ ∈ weightedModSubmodule K w d r` for some `r : ZMod d`). -/
theorem isWeightedHomogeneous_of_relPrime_veronese_mul {K : Type*} [Field K] {ι : Type*}
    (w : ι → ℕ) (d : ℕ) {f₁ f₂ g₁ g₂ : MvPolynomial ι K}
    (hf₁ : f₁ ≠ 0) (hg₁0 : g₁ ≠ 0) (hrel : IsRelPrime f₁ f₂)
    (hg₁ : g₁ ∈ weightedVeroneseSubalgebra K w d)
    (hg₂ : g₂ ∈ weightedVeroneseSubalgebra K w d)
    (heq : f₂ * g₁ = f₁ * g₂) :
    ∃ r : ZMod d, f₁ ∈ weightedModSubmodule K w d r := by
  classical
  rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero] at hg₁ hg₂
  let wm : ι → ZMod d := fun j ↦ (w j : ZMod d)
  have hfin₁ : (fun r ↦ weightedHomogeneousComponent wm r f₁).HasFiniteSupport :=
    weightedHomogeneousComponent_finsupp f₁
  have hfin₂ : (fun r ↦ weightedHomogeneousComponent wm r f₂).HasFiniteSupport :=
    weightedHomogeneousComponent_finsupp f₂
  have hnotmem₁ : ∀ r, r ∉ hfin₁.toFinset → weightedHomogeneousComponent wm r f₁ = 0 :=
    fun r hr ↦ by contrapose! hr; exact hfin₁.mem_toFinset.mpr hr
  have hnotmem₂ : ∀ r, r ∉ hfin₂.toFinset → weightedHomogeneousComponent wm r f₂ = 0 :=
    fun r hr ↦ by contrapose! hr; exact hfin₂.mem_toFinset.mpr hr
  have hf₁_sum : ∑ r ∈ hfin₁.toFinset, weightedHomogeneousComponent wm r f₁ = f₁ := by
    rw [← finsum_eq_sum _ hfin₁]; exact sum_weightedHomogeneousComponent wm f₁
  have hf₂_sum : ∑ r ∈ hfin₂.toFinset, weightedHomogeneousComponent wm r f₂ = f₂ := by
    rw [← finsum_eq_sum _ hfin₂]; exact sum_weightedHomogeneousComponent wm f₂
  have hcomp_rel : ∀ r : ZMod d,
      weightedHomogeneousComponent wm r f₂ * f₁ = weightedHomogeneousComponent wm r f₁ * f₂ := by
    intro r
    have hcomp_eq := congrArg (weightedHomogeneousComponent wm r) heq
    have hlhs : weightedHomogeneousComponent wm r (f₂ * g₁) =
        weightedHomogeneousComponent wm r f₂ * g₁ := by
      conv_lhs => rw [← hf₂_sum, Finset.sum_mul, map_sum]
      rw [Finset.sum_eq_single r]
      · have hmem : weightedHomogeneousComponent wm r f₂ * g₁ ∈ weightedModSubmodule K w d r := by
          rw [mem_weightedHomogeneousSubmodule]
          simpa only [add_zero] using (weightedHomogeneousComponent_mem wm f₂ r).mul hg₁
        exact hmem.weightedHomogeneousComponent_same
      · intro s _ hsr
        have hmem : weightedHomogeneousComponent wm s f₂ * g₁ ∈ weightedModSubmodule K w d s := by
          rw [mem_weightedHomogeneousSubmodule]
          simpa only [add_zero] using (weightedHomogeneousComponent_mem wm f₂ s).mul hg₁
        exact hmem.weightedHomogeneousComponent_ne r hsr.symm
      · intro hr_not; rw [hnotmem₂ r hr_not, zero_mul, map_zero]
    have hrhs : weightedHomogeneousComponent wm r (f₁ * g₂) =
        weightedHomogeneousComponent wm r f₁ * g₂ := by
      conv_lhs => rw [← hf₁_sum, Finset.sum_mul, map_sum]
      rw [Finset.sum_eq_single r]
      · have hmem : weightedHomogeneousComponent wm r f₁ * g₂ ∈ weightedModSubmodule K w d r := by
          rw [mem_weightedHomogeneousSubmodule]
          simpa only [add_zero] using (weightedHomogeneousComponent_mem wm f₁ r).mul hg₂
        exact hmem.weightedHomogeneousComponent_same
      · intro s _ hsr
        have hmem : weightedHomogeneousComponent wm s f₁ * g₂ ∈ weightedModSubmodule K w d s := by
          rw [mem_weightedHomogeneousSubmodule]
          simpa only [add_zero] using (weightedHomogeneousComponent_mem wm f₁ s).mul hg₂
        exact hmem.weightedHomogeneousComponent_ne r hsr.symm
      · intro hr_not; rw [hnotmem₁ r hr_not, zero_mul, map_zero]
    rw [hlhs, hrhs] at hcomp_eq
    have hmul : (weightedHomogeneousComponent wm r f₂ * f₁) * g₁ =
        (weightedHomogeneousComponent wm r f₁ * f₂) * g₁ := by
      calc (weightedHomogeneousComponent wm r f₂ * f₁) * g₁
          = (weightedHomogeneousComponent wm r f₂ * g₁) * f₁ := by ring
        _ = (weightedHomogeneousComponent wm r f₁ * g₂) * f₁ := by rw [hcomp_eq]
        _ = weightedHomogeneousComponent wm r f₁ * (f₁ * g₂) := by ring
        _ = weightedHomogeneousComponent wm r f₁ * (f₂ * g₁) := by rw [heq]
        _ = (weightedHomogeneousComponent wm r f₁ * f₂) * g₁ := by ring
    exact mul_right_cancel₀ hg₁0 hmul
  obtain ⟨r₀, _, hp₁0⟩ : ∃ r₀ ∈ hfin₁.toFinset, weightedHomogeneousComponent wm r₀ f₁ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hf₁ (hf₁_sum.symm.trans (Finset.sum_eq_zero hnone))
  let p₁ := weightedHomogeneousComponent wm r₀ f₁
  have hdvd : f₁ ∣ p₁ :=
    hrel.dvd_of_dvd_mul_right ⟨weightedHomogeneousComponent wm r₀ f₂, by
      dsimp only [p₁]
      rw [← hcomp_rel r₀, mul_comm _ f₁]⟩
  have hdeg_ge : f₁.totalDegree ≤ p₁.totalDegree :=
    totalDegree_le_of_dvd_of_isDomain hdvd hp₁0
  have hdeg_le : p₁.totalDegree ≤ f₁.totalDegree := by
    rw [totalDegree, totalDegree]
    refine Finset.sup_mono fun m hm ↦ ?_
    rw [mem_support_iff] at hm ⊢
    dsimp only [p₁] at hm
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hwt
    · exact hm
    · exact absurd rfl hm
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (by rw [← hq]; exact hp₁0)
  have hdeg_q : q.totalDegree = 0 := by
    have hmul_deg := totalDegree_mul_of_isDomain hf₁ hq0
    rw [← hq] at hmul_deg
    omega
  have hqC : q = C (q.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [coeff_C, ite_eq_right (fun h ↦ absurd h.symm hm), notMem_support_iff.mp]
      intro hmem
      have hle := Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
      rw [← totalDegree, hdeg_q] at hle
      have hsum0 : m.sum (fun _ e ↦ e) = 0 := by omega
      exact hm (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        have hpos : 0 < m x := (Finsupp.mem_support_iff.mp hx).bot_lt
        have hle2 : m x ≤ m.sum fun _ e ↦ e :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
        omega))
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0; rw [hqC, h0, map_zero, mul_zero] at hq; exact hp₁0 hq
  have hp₁_comp : weightedHomogeneousComponent wm r₀ p₁ = C (q.coeff 0) * p₁ := by
    have hq_smul : p₁ = q.coeff 0 • f₁ := by
      calc p₁ = f₁ * q := hq
        _ = f₁ * C (q.coeff 0) := by conv_lhs => rw [hqC]
        _ = C (q.coeff 0) * f₁ := mul_comm _ _
        _ = q.coeff 0 • f₁ := (smul_eq_C_mul _ _).symm
    calc weightedHomogeneousComponent wm r₀ p₁
        = weightedHomogeneousComponent wm r₀ (q.coeff 0 • f₁) := by rw [← hq_smul]
      _ = q.coeff 0 • p₁ := map_smul _ _ _
      _ = C (q.coeff 0) * p₁ := smul_eq_C_mul _ _
  rw [(weightedHomogeneousComponent_mem wm f₁ r₀).weightedHomogeneousComponent_same] at hp₁_comp
  have hone : C (1 : K) * p₁ = p₁ := by rw [map_one, one_mul]
  have hc1 : q.coeff 0 = 1 :=
    MvPolynomial.C_injective (R := K) (σ := ι)
      (mul_right_cancel₀ hp₁0 (hp₁_comp.symm.trans hone.symm))
  have hp₁_eq : p₁ = f₁ := by
    rw [hq, hqC, hc1, map_one, mul_one]
  refine ⟨r₀, ?_⟩
  rw [← hp₁_eq]
  exact weightedHomogeneousComponent_mem wm f₁ r₀

/-- When `1 ≤ d`, if `f₁` and `f₂` are coprime polynomials (`f₁ ≠ 0`) and
`a₁ * f₂ ^ d = a₂ * f₁ ^ d` for `a₁, a₂ ∈ weightedVeroneseSubalgebra K w d` with `a₁ ≠ 0`, then
`f₁ ^ d ∈ weightedVeroneseSubalgebra K w d` over any field `K` (including when `char K ∣ d`). -/
theorem pow_mem_weightedVeroneseSubalgebra_of_relPrime_veronese_ratio {K : Type*} [Field K]
    {ι : Type*} (w : ι → ℕ) {d : ℕ} (_hd : 1 ≤ d)
    {f₁ f₂ a₁ a₂ : MvPolynomial ι K} (ha₁0 : a₁ ≠ 0) (hf₁ : f₁ ≠ 0)
    (hrel : IsRelPrime f₁ f₂)
    (ha₁ : a₁ ∈ weightedVeroneseSubalgebra K w d)
    (ha₂ : a₂ ∈ weightedVeroneseSubalgebra K w d)
    (heq : a₁ * f₂ ^ d = a₂ * f₁ ^ d) :
    f₁ ^ d ∈ weightedVeroneseSubalgebra K w d := by
  classical
  have heq' : f₂ ^ d * a₁ = f₁ ^ d * a₂ := by
    rw [mul_comm (f₂ ^ d) a₁, mul_comm (f₁ ^ d) a₂, heq]
  obtain ⟨r₀, hr₀⟩ := isWeightedHomogeneous_of_relPrime_veronese_mul w d
    (pow_ne_zero d hf₁) ha₁0 (hrel.pow : IsRelPrime (f₁ ^ d) (f₂ ^ d)) ha₁ ha₂ heq'
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hne_supp : (f₁.support.image toLex).Nonempty :=
    (f₁.support_nonempty.mpr hf₁).image toLex
  let m₀ : ι →₀ ℕ := ofLex ((f₁.support.image toLex).max' hne_supp)
  have hm₀_mem : m₀ ∈ f₁.support := by
    have hmem := Finset.max'_mem (f₁.support.image toLex) hne_supp
    rcases Finset.mem_image.mp hmem with ⟨m, hm, hmeq⟩
    have : m = m₀ := by dsimp only [m₀]; rw [← hmeq]; rfl
    rwa [← this]
  have hm₀_max : ∀ m ∈ f₁.support, toLex m ≤ toLex m₀ := by
    intro m hm
    have hle := Finset.le_max' (f₁.support.image toLex) (toLex m) (Finset.mem_image_of_mem _ hm)
    dsimp only [m₀]
    simpa only [toLex_ofLex] using hle
  have hpow_lead : ∀ k : ℕ,
      (f₁ ^ k).coeff (k • m₀) = (f₁.coeff m₀) ^ k ∧
        ∀ n : ι →₀ ℕ, toLex (k • m₀) < toLex n → (f₁ ^ k).coeff n = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, fun n hn ↦ ?_⟩
      rw [zero_smul] at hn
      rw [pow_zero, coeff_one, ite_eq_right]
      intro h0
      subst h0
      exact lt_irrefl _ hn
    | succ k ih =>
      obtain ⟨ih_eq, ih_gt⟩ := ih
      have h_above : ∀ n : ι →₀ ℕ, toLex ((k + 1) • m₀) < toLex n → (f₁ ^ (k + 1)).coeff n = 0 := by
        intro n hn
        rw [pow_succ, coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        by_cases ha : (f₁ ^ k).coeff p.1 = 0
        · simp [ha]
        by_cases hb : f₁.coeff p.2 = 0
        · simp [hb]
        exfalso
        have ha_le : toLex p.1 ≤ toLex (k • m₀) :=
          not_lt.mp fun hlt ↦ ha (ih_gt p.1 hlt)
        have hb_le : toLex p.2 ≤ toLex m₀ :=
          hm₀_max p.2 (mem_support_iff.mpr hb)
        have hsum_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        have hlex_le : toLex n ≤ toLex ((k + 1) • m₀) := by
          rw [← hsum_eq, add_nsmul, one_nsmul]
          exact add_le_add ha_le hb_le
        exact not_lt_of_ge hlex_le hn
      refine ⟨?_, h_above⟩
      rw [pow_succ, coeff_mul, Finset.sum_eq_single (k • m₀, m₀)]
      · rw [ih_eq, pow_succ]
      · intro p hp hpne
        by_cases ha : (f₁ ^ k).coeff p.1 = 0
        · simp [ha]
        by_cases hb : f₁.coeff p.2 = 0
        · simp [hb]
        exfalso
        have ha_le : toLex p.1 ≤ toLex (k • m₀) :=
          not_lt.mp fun hlt ↦ ha (ih_gt p.1 hlt)
        have hb_le : toLex p.2 ≤ toLex m₀ :=
          hm₀_max p.2 (mem_support_iff.mpr hb)
        have hsum_eq : p.1 + p.2 = (k + 1) • m₀ := Finset.mem_antidiagonal.mp hp
        have hlex_eq : toLex p.1 + toLex p.2 = toLex (k • m₀) + toLex m₀ := by
          change toLex (p.1 + p.2) = toLex (k • m₀ + m₀)
          rw [hsum_eq, add_nsmul, one_nsmul]
        have ha_eq : p.1 = k • m₀ := by
          refine toLex.injective (le_antisymm ha_le (not_lt.mp fun hlt ↦ ?_))
          exact ne_of_lt (add_lt_add_of_lt_of_le hlt hb_le) hlex_eq
        have hb_eq : p.2 = m₀ := by
          refine toLex.injective (le_antisymm hb_le (not_lt.mp fun hlt ↦ ?_))
          exact ne_of_lt (add_lt_add_of_le_of_lt ha_le hlt) hlex_eq
        exact hpne (Prod.ext ha_eq hb_eq)
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_antidiagonal, add_nsmul, one_nsmul]
  have hlead_mem : d • m₀ ∈ (f₁ ^ d).support := by
    rw [mem_support_iff, (hpow_lead d).1]
    exact pow_ne_zero d (mem_support_iff.mp hm₀_mem)
  rw [mem_weightedHomogeneousSubmodule] at hr₀
  have hr₀_eq : r₀ = 0 := by
    have hwt := hr₀ (mem_support_iff.mp hlead_mem)
    rw [← hwt]
    simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_mul]
  rw [mem_weightedVeroneseSubalgebra_iff_mem_weightedModSubmodule_zero, ← hr₀_eq,
    mem_weightedHomogeneousSubmodule]
  exact hr₀

/-- Common divisors of `X i₁ ^ m₁` and `X i₂ ^ m₂` in `MvPolynomial ι K` for `i₁ ≠ i₂` are
nonzero constants `C c` (`c ≠ 0`). -/
theorem eq_C_of_dvd_X_pow_of_ne {K : Type*} [Field K] {ι : Type*}
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) {m₁ m₂ : ℕ} {q : MvPolynomial ι K}
    (hq₁ : q ∣ X i₁ ^ m₁) (hq₂ : q ∣ X i₂ ^ m₂) :
    ∃ c : K, c ≠ 0 ∧ q = C c := by
  classical
  obtain ⟨k₁, c₁, _, hc₁, hq_eq₁⟩ := dvd_X_pow_iff.mp hq₁
  obtain ⟨k₂, c₂, _, _, hq_eq₂⟩ := dvd_X_pow_iff.mp hq₂
  by_cases hk₁ : k₁ = 0
  · subst hk₁; rw [pow_zero, mul_one] at hq_eq₁; exact ⟨c₁, hc₁, hq_eq₁⟩
  · exfalso
    have hcoeff := congrArg (fun f : MvPolynomial ι K ↦ f.coeff (Finsupp.single i₁ k₁))
      (hq_eq₁.symm.trans hq_eq₂)
    rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial] at hcoeff
    simp only [↓reduceIte] at hcoeff
    have hneq : Finsupp.single i₂ k₂ ≠ Finsupp.single i₁ k₁ := by
      intro heq
      have hval := DFunLike.congr_fun heq i₁
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at hval
      exact hk₁ hval.symm
    rw [ite_eq_right (fun h ↦ absurd h hneq)] at hcoeff
    exact hc₁ hcoeff

end Papers.arxiv_2307_07823
