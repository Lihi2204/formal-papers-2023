module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099v1, https://arxiv.org/abs/2311.18099v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.BruhatMonk
public import Papers.arxiv_2311_18099.CauchyKernel

/-!
# Differential Inner Product, Cauchy Identity, and Truncation Counterexample

This module formalizes the differential pairing characterization and Cauchy identity theorem of
`arXiv:2311.18099` (*Dual Schubert polynomials via a Cauchy identity*), together with a
counterexample showing that the finite-variable truncation hypothesis does not apply to Schubert
polynomials, and a basis-level formulation:

1. **Differential pairing** (`eq_inner_product`, Equation (1.1)):
   $\langle f, g \rangle = f(\partial/\partial x) g(x)|_{x = 0}$ agrees with
   `MvPolynomial.fischerBilin ℕ R f g`.
2. **Cauchy identity characterization** (`cauchy_identity_iff`, Theorem 1.1, Equation (1.2)):
   for a `Module.Basis` `{bf_w}` of `MvPolynomial ℕ A` and a family `{g_w}` with finite
   coefficient support, biorthogonality $\langle \mathrm{bf}_u, g_v \rangle = \delta_{u,v}$ holds
   iff $e^{\sum x_i y_i} = \sum_w \mathrm{bf}_w(x) g_w(y)$, plus the automatic finite-support
   forward version `cauchy_identity_of_fischer_dual`.
3. **Truncation counterexample** (`truncProj`, `not_linearIndependent_proj_schubertPoly`):
   the finite-variable projection $P_n(x_i) = 0$ ($i \ge n$) fails linear independence for
   `{P_n(\mathfrak{S}_w)} \setminus \{0\}` already at $n = 2$.

## Main declarations

* `eq_inner_product`, `cauchy_identity_iff`, `cauchy_identity_of_fischer_dual`.
* `truncProj`, `truncProj_X`, `not_linearIndependent_proj_schubertPoly`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099v1`):
  * Section 1 (Equation (1.1), Theorem 1.1, Equation (1.2))

## Formalization notes

* Theorem 1.1 (`DualSchubNote.tex`): the source assumes that $\{P_n(f_w)\} \setminus \{0\}$ and
  $\{P_n(g_w)\} \setminus \{0\}$ are bases of $\mathbb{C}[x_1,\dots,x_n]$ for every $n$ under
  $P_n(x_i) = 0$ ($i > n$). For $f_w = \mathfrak{S}_w$ and $n = 2$,
  $P_2(\mathfrak{S}_{s_1}) = P_2(\mathfrak{S}_{s_2}) = x_0 + x_1$ and three distinct nonzero
  degree-$2$ projections satisfy a linear dependence (`not_linearIndependent_proj_schubertPoly`).
  Replacing the finite-truncation hypothesis with a `Module.Basis` for `{f_w}` and finite
  coefficient support for `{g_w}` (without requiring homogeneity) gives `cauchy_identity_iff`.
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section CauchyIdentity

/-- **Differential inner product** (Equation (1.1)):
$\langle f, g \rangle = f(\partial / \partial x) g(x)|_{x = 0}$ agrees with
`MvPolynomial.fischerBilin`. -/
theorem eq_inner_product (R : Type*) [CommSemiring R] (f g : MvPolynomial ℕ R) :
    MvPolynomial.fischerBilin ℕ R f g = MvPolynomial.constantCoeff (MvPolynomial.diffOp f g) :=
  (MvPolynomial.constantCoeff_diffOp_eq_fischerBilin f g).symm

private lemma fischerBilin_monomial_left {R : Type*} [CommSemiring R] (α : ℕ →₀ ℕ)
    (g : MvPolynomial ℕ R) :
    MvPolynomial.fischerBilin ℕ R (MvPolynomial.monomial α 1) g =
      (MvPolynomial.multiFactorial α : R) * g.coeff α := by
  classical
  rw [MvPolynomial.fischerBilin_def]
  have hsub : (MvPolynomial.monomial α (1 : R)).support ⊆ {α} :=
    MvPolynomial.support_monomial_subset
  rw [Finset.sum_subset hsub (fun β _ hβ ↦ by simp [MvPolynomial.notMem_support_iff.mp hβ])]
  simp

/-- **Cauchy identity equivalence** (Theorem 1.1, Equation (1.2)):
for a `Module.Basis` `{bf_w}` of `MvPolynomial ℕ A` and a family `{g_w}` with finite coefficient
support, biorthogonality $\langle \mathrm{bf}_u, g_v \rangle = \delta_{u,v}$ holds if and only
if $e^{\sum x_i y_i} = \sum_w \mathrm{bf}_w(x) g_w(y)$. -/
theorem cauchy_identity_iff {ι A : Type*} [CommRing A] [Algebra ℚ A]
    (bf : Module.Basis ι A (MvPolynomial ℕ A)) (g : ι → MvPolynomial ℕ A)
    (hg_fin : ∀ β : ℕ →₀ ℕ, {w : ι | (g w).coeff β ≠ 0}.Finite) [DecidableEq ι] :
    (∀ u v : ι, MvPolynomial.fischerBilin ℕ A (bf u) (g v) = if u = v then 1 else 0) ↔
      cauchyKernel A = cauchyProdSeries bf g := by
  classical
  constructor
  · intro hdual
    ext γ
    rw [eq_splitFinsupp γ]
    set α := γ.comapDomain Sum.inl Sum.inl_injective.injOn
    set β := γ.comapDomain Sum.inr Sum.inr_injective.injOn
    rw [coeff_cauchyKernel, coeff_cauchyProdSeries]
    set s := (bf.repr (MvPolynomial.monomial β (1 : A))).support
    have hexp : MvPolynomial.monomial β (1 : A) =
        ∑ u ∈ s, bf.repr (MvPolynomial.monomial β 1) u • bf u := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, s] using
        (bf.linearCombination_repr (MvPolynomial.monomial β 1)).symm
    have hcoeff_repr : ∀ v : ι,
        bf.repr (MvPolynomial.monomial β (1 : A)) v =
          (MvPolynomial.multiFactorial β : A) * (g v).coeff β := fun v ↦ by
      have hp := congrArg (fun p ↦ MvPolynomial.fischerBilin ℕ A p (g v)) hexp
      rw [fischerBilin_monomial_left, map_sum] at hp
      have hp' : (MvPolynomial.multiFactorial β : A) * (g v).coeff β =
          if v ∈ s then bf.repr (MvPolynomial.monomial β (1 : A)) v else 0 := by
        simpa [map_smul, hdual] using hp
      by_cases hv : v ∈ s
      · simpa [hv] using hp'.symm
      · have hv0 : bf.repr (MvPolynomial.monomial β (1 : A)) v = 0 :=
          Finsupp.notMem_support_iff.mp hv
        simp only [hv, ↓reduceIte] at hp'
        exact hv0.trans hp'.symm
    have hfin_supp : (Function.support fun u : ι ↦ (bf u).coeff α * (g u).coeff β).Finite :=
      (hg_fin β).subset fun u hu h0 ↦ hu (by simp [h0])
    have hsub : hfin_supp.toFinset ⊆ s := fun u hu ↦ by
      rw [Set.Finite.mem_toFinset] at hu
      show u ∈ s
      rw [Finsupp.mem_support_iff, hcoeff_repr u]
      intro h0
      have hunit : IsUnit (algebraMap ℚ A (MvPolynomial.multiFactorial β : ℚ)) :=
        (IsUnit.mk0 (MvPolynomial.multiFactorial β : ℚ)
          (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero β))).map (algebraMap ℚ A)
      rw [← map_natCast (algebraMap ℚ A)] at h0
      have hg0 := hunit.mul_right_eq_zero.mp h0
      exact hu (by simp [hg0])
    have hcoeff_mon := congrArg (fun p : MvPolynomial ℕ A ↦ p.coeff α) hexp
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_sum] at hcoeff_mon
    simp_rw [MvPolynomial.coeff_smul, smul_eq_mul, hcoeff_repr] at hcoeff_mon
    have hsum_eq : (∑ u ∈ s, (MvPolynomial.multiFactorial β : A) * (g u).coeff β *
        (bf u).coeff α) =
        (MvPolynomial.multiFactorial β : A) * ∑ᶠ u : ι, (bf u).coeff α * (g u).coeff β := by
      rw [finsum_eq_sum _ hfin_supp, Finset.mul_sum]
      symm
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun u _ ↦ by ring
      · intro u _ hu_not
        rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu_not
        rw [hu_not, mul_zero]
    rw [hsum_eq] at hcoeff_mon
    have hm_cast : (MvPolynomial.multiFactorial β : A) =
        algebraMap ℚ A (MvPolynomial.multiFactorial β : ℚ) := by
      rw [map_natCast]
    have hmul_inv : algebraMap ℚ A (1 / (MvPolynomial.multiFactorial β : ℚ)) *
        (MvPolynomial.multiFactorial β : A) = 1 := by
      rw [hm_cast, ← map_mul, one_div_mul_cancel
        (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero β)), map_one]
    by_cases hαβ : α = β
    · rw [hαβ] at hcoeff_mon ⊢
      simp only [↓reduceIte] at hcoeff_mon ⊢
      have h2 := congrArg (algebraMap ℚ A (1 / (MvPolynomial.multiFactorial β : ℚ)) * ·)
        hcoeff_mon
      rw [mul_one, ← mul_assoc, hmul_inv, one_mul] at h2
      exact h2
    · have hβα : β ≠ α := Ne.symm hαβ
      simp only [hαβ, hβα, ↓reduceIte] at hcoeff_mon ⊢
      have h2 := congrArg (algebraMap ℚ A (1 / (MvPolynomial.multiFactorial β : ℚ)) * ·)
        hcoeff_mon
      rw [mul_zero, ← mul_assoc, hmul_inv, one_mul] at h2
      exact h2
  · intro heq u v
    have hmon : ∀ α : ℕ →₀ ℕ,
        MvPolynomial.monomial α (1 : A) =
          ∑ w ∈ (hg_fin α).toFinset,
            ((MvPolynomial.multiFactorial α : A) * (g w).coeff α) • bf w :=
      fun α ↦ by
        ext β
        have hc := congrArg (MvPowerSeries.coeff (splitFinsupp β α)) heq
        rw [coeff_cauchyKernel, coeff_cauchyProdSeries] at hc
        have hfin_supp : (Function.support fun w : ι ↦ (bf w).coeff β * (g w).coeff α).Finite :=
          (hg_fin α).subset fun w hw h0 ↦ hw (by simp [h0])
        rw [finsum_eq_sum _ hfin_supp] at hc
        have hsub_fin : hfin_supp.toFinset ⊆ (hg_fin α).toFinset := fun w hw ↦ by
          rw [Set.Finite.mem_toFinset, Function.mem_support] at hw
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          intro h0
          exact hw (by simp [h0])
        have hc' : (∑ w ∈ (hg_fin α).toFinset, (g w).coeff α * (bf w).coeff β) =
            if α = β then algebraMap ℚ A (1 / (MvPolynomial.multiFactorial α : ℚ)) else 0 := by
          rw [← Finset.sum_subset hsub_fin (fun w _ hnot ↦ by
            rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hnot
            rw [mul_comm, hnot])]
          by_cases hαβ : α = β
          · subst hαβ
            simp only [↓reduceIte] at hc ⊢
            rw [Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _), ← hc]
          · have hβα : β ≠ α := Ne.symm hαβ
            simp only [hαβ, hβα, ↓reduceIte] at hc ⊢
            rw [Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _), ← hc]
        have hmul := congrArg ((MvPolynomial.multiFactorial α : A) * ·) hc'
        rw [Finset.mul_sum] at hmul
        rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]
        rw [hmul]
        split_ifs with hαβ
        · rw [← map_natCast (algebraMap ℚ A), ← map_mul,
            mul_one_div_cancel (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero α)),
            map_one]
        · rw [mul_zero]
    have hbu : bf u = ∑ α ∈ (bf u).support, (bf u).coeff α • MvPolynomial.monomial α 1 := by
      conv_lhs => rw [(bf u).as_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hmon] at hbu
    let T := (bf u).support.biUnion fun α ↦ (hg_fin α).toFinset
    have hbu2 : bf u = ∑ w ∈ T, MvPolynomial.fischerBilin ℕ A (bf u) (g w) • bf w := by
      conv_lhs => rw [hbu]
      have h1 : (∑ α ∈ (bf u).support, (bf u).coeff α • ∑ w ∈ (hg_fin α).toFinset,
          ((MvPolynomial.multiFactorial α : A) * (g w).coeff α) • bf w) =
          ∑ α ∈ (bf u).support, ∑ w ∈ T,
            ((MvPolynomial.multiFactorial α : A) * (bf u).coeff α * (g w).coeff α) • bf w := by
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hα)]
        · refine Finset.sum_congr rfl fun w _ ↦ by
            rw [smul_smul]; congr 1; ring
        · intro w _ hw_not
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hw_not
          simp [hw_not]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.sum_smul, MvPolynomial.fischerBilin_def]
    have hrepr := congrArg (fun p ↦ (Finsupp.lapply v : (ι →₀ A) →ₗ[A] A) (bf.repr p)) hbu2
    simp only [map_sum, map_smul, bf.repr_self, Finsupp.lapply_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hrepr
    by_cases hv : v ∈ T
    · simp only [hv, ↓reduceIte] at hrepr
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte] at hrepr ⊢
        exact hrepr.symm
      · simp only [huv, ↓reduceIte] at hrepr ⊢
        exact hrepr.symm
    · have h0 : MvPolynomial.fischerBilin ℕ A (bf u) (g v) = 0 := by
        rw [MvPolynomial.fischerBilin_def]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hgv0 : (g v).coeff α = 0 := by
          by_contra hne
          exact hv (Finset.mem_biUnion.mpr ⟨α, hα, (hg_fin α).mem_toFinset.mpr hne⟩)
        rw [hgv0, mul_zero]
      simp only [hv, ↓reduceIte] at hrepr
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte] at hrepr ⊢
        rw [h0]
        exact hrepr.symm
      · simp only [huv, ↓reduceIte]
        exact h0

/-- Forward direction of the Cauchy identity without assuming finite support of `{g_w}`:
if `{bf_w}` is a `Module.Basis` and $\langle \mathrm{bf}_u, g_v \rangle = \delta_{u,v}$,
then `{g_w}` automatically has finite coefficient support and the Cauchy identity holds. -/
theorem cauchy_identity_of_fischer_dual {ι A : Type*} [CommRing A] [Algebra ℚ A]
    [DecidableEq ι] (bf : Module.Basis ι A (MvPolynomial ℕ A)) (g : ι → MvPolynomial ℕ A)
    (hdual : ∀ u v : ι, MvPolynomial.fischerBilin ℕ A (bf u) (g v) = if u = v then 1 else 0) :
    (∀ β : ℕ →₀ ℕ, {w : ι | (g w).coeff β ≠ 0}.Finite) ∧
      cauchyKernel A = cauchyProdSeries bf g := by
  have hg_fin : ∀ β : ℕ →₀ ℕ, {w : ι | (g w).coeff β ≠ 0}.Finite := fun β ↦ by
    classical
    set s := (bf.repr (MvPolynomial.monomial β (1 : A))).support
    refine s.finite_toSet.subset fun w hw ↦ ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    have hexp := (bf.linearCombination_repr (MvPolynomial.monomial β (1 : A))).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hexp
    have hp := congrArg (fun p ↦ MvPolynomial.fischerBilin ℕ A p (g w)) hexp
    rw [fischerBilin_monomial_left, map_sum] at hp
    have hp' : (MvPolynomial.multiFactorial β : A) * (g w).coeff β =
        bf.repr (MvPolynomial.monomial β (1 : A)) w := by
      have h1 : (MvPolynomial.multiFactorial β : A) * (g w).coeff β =
          if bf.repr (MvPolynomial.monomial β (1 : A)) w = 0 then 0
          else bf.repr (MvPolynomial.monomial β (1 : A)) w := by
        simpa [map_smul, hdual] using hp
      rw [h1]
      split_ifs with h0
      · exact h0.symm
      · rfl
    intro hrepr0
    have hzero : (MvPolynomial.multiFactorial β : A) * (g w).coeff β = 0 := hp'.trans hrepr0
    have hunit : IsUnit (algebraMap ℚ A (MvPolynomial.multiFactorial β : ℚ)) :=
      (IsUnit.mk0 (MvPolynomial.multiFactorial β : ℚ)
        (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero β))).map (algebraMap ℚ A)
    rw [← map_natCast (algebraMap ℚ A)] at hzero
    exact hw (hunit.mul_right_eq_zero.mp hzero)
  exact ⟨hg_fin, (cauchy_identity_iff bf g hg_fin).mp hdual⟩

/-- Standard truncation projection $P_n : R[x_0, x_1, \dots] \to R[x_0, x_1, \dots]$
setting $x_i \mapsto 0$ for $i \ge n$. -/
noncomputable def truncProj (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun i ↦ if i < n then MvPolynomial.X i else 0

/-- Definitional unfolding of `truncProj`. -/
lemma truncProj_def (R : Type*) [CommRing R] (n : ℕ) :
    truncProj R n = MvPolynomial.aeval fun i ↦ if i < n then MvPolynomial.X i else 0 :=
  (rfl)

@[simp] theorem truncProj_X (R : Type*) [CommRing R] (n i : ℕ) :
    truncProj R n (MvPolynomial.X i) = if i < n then MvPolynomial.X i else 0 := by
  simp [truncProj_def]

private lemma kBruhatCovers_zero_simpleReflection_zero :
    kBruhatCovers 0 (simpleReflection 0) = {simpleReflection 0 * swapPerm 0 2} := by
  ext w
  rw [mem_kBruhatCovers_iff, kBruhatCover_def, Finset.mem_singleton]
  constructor
  · rintro ⟨a, b, hak, hkb, rfl, hlen⟩
    have ha0 : a = 0 := by omega
    subst ha0
    have hcov := (coxeterLength_mul_swapPerm_eq_add_one_iff hkb (simpleReflection 0)).mp hlen
    have hb2 : b = 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hb1 : b = 1 := by omega
        subst hb1
        have hlt1 := hcov.1
        simp [coe_simpleReflection] at hlt1
      · have hbad := hcov.2 2 (by omega) hgt
        rw [simpleReflection_apply_self,
          simpleReflection_apply_of_ne (by omega) (by omega),
          simpleReflection_apply_of_ne (by omega) (by omega)] at hbad
        exact hbad ⟨by omega, hgt⟩
    subst hb2; rfl
  · rintro rfl
    refine ⟨0, 2, le_rfl, by omega, rfl, ?_⟩
    rw [coxeterLength_mul_swapPerm_eq_add_one_iff (by omega)]
    refine ⟨by simp [coe_simpleReflection, Equiv.swap_apply_def], fun k hk0 hk2 ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    simp [coe_simpleReflection, Equiv.swap_apply_def]

private lemma mem_kBruhatCovers_zero_simpleReflection_one (w : SymmInf) :
    w ∈ kBruhatCovers 0 (simpleReflection 1) ↔
      w = simpleReflection 1 * simpleReflection 0 ∨
        w = simpleReflection 0 * simpleReflection 1 := by
  rw [mem_kBruhatCovers_iff, kBruhatCover_def]
  have h10 : simpleReflection 1 * swapPerm 0 1 = simpleReflection 1 * simpleReflection 0 := by
    rw [simpleReflection_def 0]
  have h01 : simpleReflection 1 * swapPerm 0 2 = simpleReflection 0 * simpleReflection 1 := by
    ext i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
    · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def, h0, h1, h2]
  constructor
  · rintro ⟨a, b, hak, hkb, rfl, hlen⟩
    have ha0 : a = 0 := by omega
    subst ha0
    have hcov := (coxeterLength_mul_swapPerm_eq_add_one_iff hkb (simpleReflection 1)).mp hlen
    by_cases hb1 : b = 1
    · left; subst hb1; exact h10
    · by_cases hb2 : b = 2
      · right; subst hb2; exact h01
      · exfalso
        have hbad := hcov.2 2 (by omega) (by omega)
        rw [simpleReflection_apply_of_ne (by omega) (by omega),
          simpleReflection_apply_succ,
          simpleReflection_apply_of_ne (by omega) (by omega)] at hbad
        exact hbad ⟨by omega, by omega⟩
  · rintro (rfl | rfl)
    · refine ⟨0, 1, le_rfl, by omega, h10.symm, ?_⟩
      rw [← h10, coxeterLength_mul_swapPerm_eq_add_one_iff (by omega)]
      refine ⟨by simp [coe_simpleReflection, Equiv.swap_apply_def], fun k hk0 hk1 ↦ by omega⟩
    · refine ⟨0, 2, le_rfl, by omega, h01.symm, ?_⟩
      rw [← h01, coxeterLength_mul_swapPerm_eq_add_one_iff (by omega)]
      refine ⟨by simp [coe_simpleReflection, Equiv.swap_apply_def], fun k hk0 hk2 ↦ ?_⟩
      have hk1 : k = 1 := by omega
      subst hk1
      simp [coe_simpleReflection, Equiv.swap_apply_def]

private lemma kBruhatCovers_zero_simpleReflection_two :
    kBruhatCovers 0 (simpleReflection 2) = {simpleReflection 0 * simpleReflection 2} := by
  ext w
  rw [mem_kBruhatCovers_iff, kBruhatCover_def, Finset.mem_singleton]
  have hcomm : simpleReflection 2 * swapPerm 0 1 = simpleReflection 0 * simpleReflection 2 := by
    rw [← simpleReflection_def 0, simpleReflection_comm (by omega)]
  constructor
  · rintro ⟨a, b, hak, hkb, rfl, hlen⟩
    have ha0 : a = 0 := by omega
    subst ha0
    have hcov := (coxeterLength_mul_swapPerm_eq_add_one_iff hkb (simpleReflection 2)).mp hlen
    by_cases hb1 : b = 1
    · subst hb1; exact hcomm
    · exfalso
      have hbad := hcov.2 1 (by omega) (by omega)
      rw [simpleReflection_apply_of_ne (by omega) (by omega),
        simpleReflection_apply_of_ne (by omega) (by omega)] at hbad
      by_cases hb2 : b = 2
      · subst hb2; rw [simpleReflection_apply_self] at hbad; exact hbad ⟨by omega, by omega⟩
      · by_cases hb3 : b = 3
        · subst hb3; rw [simpleReflection_apply_succ] at hbad; exact hbad ⟨by omega, by omega⟩
        · rw [simpleReflection_apply_of_ne hb2 hb3] at hbad; exact hbad ⟨by omega, by omega⟩
  · rintro rfl
    refine ⟨0, 1, le_rfl, by omega, hcomm.symm, ?_⟩
    rw [← hcomm, coxeterLength_mul_swapPerm_eq_add_one_iff (by omega)]
    refine ⟨by simp [coe_simpleReflection, Equiv.swap_apply_def], fun k hk0 hk1 ↦ by omega⟩

/-- **Counterexample for the truncation-basis hypothesis of Theorem 1.1**: under the standard
truncation $P_n(x_i) = 0$ ($i \ge n$), the degree-$1$ projections $P_2(\mathfrak{S}_{s_1})$ and
$P_2(\mathfrak{S}_{s_2})$ collide (both equal $x_0 + x_1$), and the degree-$2$ projections
of $\mathfrak{S}_{s_1 s_0}$, $\mathfrak{S}_{s_0 s_1}$, and $\mathfrak{S}_{s_0 s_2}$ are
three pairwise distinct nonzero polynomials in $\{P_2(\mathfrak{S}_w)\} \setminus \{0\}$
satisfying $P_2(\mathfrak{S}_{s_0 s_2}) = P_2(\mathfrak{S}_{s_1 s_0}) +
P_2(\mathfrak{S}_{s_0 s_1})$, so $\{P_2(\mathfrak{S}_w)\} \setminus \{0\}$ is not linearly
independent over $\mathbb{Q}$. -/
theorem not_linearIndependent_proj_schubertPoly :
    truncProj ℚ 2 (schubertPoly ℚ (simpleReflection 1)) =
        truncProj ℚ 2 (schubertPoly ℚ (simpleReflection 2)) ∧
      ∃ S : Finset (MvPolynomial ℕ ℚ),
        (∀ p ∈ S, p ≠ 0 ∧ ∃ w : SymmInf, p = truncProj ℚ 2 (schubertPoly ℚ w)) ∧
        ¬ LinearIndependent ℚ (fun p : S ↦ (p : MvPolynomial ℕ ℚ)) := by
  classical
  have hdeg1 : truncProj ℚ 2 (schubertPoly ℚ (simpleReflection 1)) =
      truncProj ℚ 2 (schubertPoly ℚ (simpleReflection 2)) := by
    simp [schubertPoly_simpleReflection, Finset.sum_range_succ]
  refine ⟨hdeg1, ?_⟩
  have hm00 := monk_formula ℚ (simpleReflection 0) 0
  rw [kBruhatCovers_zero_simpleReflection_zero, Finset.sum_singleton] at hm00
  have h10_eq : simpleReflection 0 * swapPerm 0 2 = simpleReflection 1 * simpleReflection 0 := by
    ext i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
    · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def]
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection, coe_swapPerm,
        Equiv.swap_apply_def, h0, h1, h2]
  rw [h10_eq] at hm00
  have hs10 : schubertPoly ℚ (simpleReflection 1 * simpleReflection 0) =
      MvPolynomial.X 0 * MvPolynomial.X 0 := by
    simpa [schubertPoly_simpleReflection_zero] using hm00.symm
  have hk01 : kBruhatCovers 0 (simpleReflection 1) =
      {simpleReflection 1 * simpleReflection 0, simpleReflection 0 * simpleReflection 1} := by
    ext w
    rw [mem_kBruhatCovers_zero_simpleReflection_one, Finset.mem_insert, Finset.mem_singleton]
  have hm01 := monk_formula ℚ (simpleReflection 1) 0
  rw [hk01, Finset.sum_pair (by
    intro heq
    have h0 := congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) 0) heq
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, coe_simpleReflection,
      Equiv.swap_apply_def] at h0)] at hm01
  have hs01 : schubertPoly ℚ (simpleReflection 0 * simpleReflection 1) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [schubertPoly_simpleReflection_zero, schubertPoly_simpleReflection, Finset.sum_range_succ,
      Finset.sum_range_one] at hm01
    have hsub := eq_sub_of_add_eq' hm01.symm
    rw [hsub, hs10]
    ring
  have hm02 := monk_formula ℚ (simpleReflection 2) 0
  rw [kBruhatCovers_zero_simpleReflection_two, Finset.sum_singleton] at hm02
  have hs02 : schubertPoly ℚ (simpleReflection 0 * simpleReflection 2) =
      MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) := by
    rw [← hm02, schubertPoly_simpleReflection_zero, schubertPoly_simpleReflection,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  set p₁ : MvPolynomial ℕ ℚ :=
    truncProj ℚ 2 (schubertPoly ℚ (simpleReflection 1 * simpleReflection 0))
  set p₂ : MvPolynomial ℕ ℚ :=
    truncProj ℚ 2 (schubertPoly ℚ (simpleReflection 0 * simpleReflection 1))
  set p₃ : MvPolynomial ℕ ℚ :=
    truncProj ℚ 2 (schubertPoly ℚ (simpleReflection 0 * simpleReflection 2))
  have hp1_val : p₁ = MvPolynomial.X 0 ^ 2 := by
    simp [p₁, hs10, sq]
  have hp2_val : p₂ = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    simp [p₂, hs01]
  have hp3_val : p₃ = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
    simp only [p₃, hs02, map_mul, map_add, truncProj_X]
    norm_num
    ring
  have hp1_ne : p₁ ≠ 0 := fun h ↦ by
    have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℚ))) h
    simp [hp1_val] at this
  have hp2_ne : p₂ ≠ 0 := fun h ↦ by
    have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℚ))) h
    simp [hp2_val] at this
  have hp3_ne : p₃ ≠ 0 := fun h ↦ by
    have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℚ))) h
    simp [hp3_val] at this
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (MvPolynomial.eval (fun i ↦ if i = 0 then (1 : ℚ) else 0)) h
    simp [hp1_val, hp2_val] at this
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℚ))) h
    simp [hp1_val, hp3_val] at this
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have := congrArg (MvPolynomial.eval (fun i ↦ if i = 0 then (1 : ℚ) else 0)) h
    simp [hp2_val, hp3_val] at this
  refine ⟨{p₁, p₂, p₃}, fun p hp ↦ ?_, fun hli ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨hp1_ne, _, rfl⟩
    · exact ⟨hp2_ne, _, rfl⟩
    · exact ⟨hp3_ne, _, rfl⟩
  · rw [linearIndependent_iff] at hli
    let f : ↥({p₁, p₂, p₃} : Finset (MvPolynomial ℕ ℚ)) →₀ ℚ :=
      Finsupp.single ⟨p₁, by simp⟩ 1 + Finsupp.single ⟨p₂, by simp⟩ 1 -
        Finsupp.single ⟨p₃, by simp⟩ 1
    have hf0 : f = 0 := hli f (by
      simp only [f, map_sub, map_add, Finsupp.linearCombination_single, one_smul]
      rw [hp1_val, hp2_val, hp3_val]
      ring)
    have hf1 := congrArg (fun g : ↥({p₁, p₂, p₃} : Finset _) →₀ ℚ ↦ g ⟨p₁, by simp⟩) hf0
    simp [f, h12.symm, h13.symm] at hf1

end CauchyIdentity

end Papers.arxiv_2311_18099
