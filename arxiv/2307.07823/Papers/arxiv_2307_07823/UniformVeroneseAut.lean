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

public import Papers.arxiv_2307_07823.WeightedVeroneseLift

/-!
# Automorphism Groups of Uniform-Weight Polynomial Veronese Subalgebras

This module proves Corollaries 4 and 5 of Bakhyt Aitzhanova,
Leonid Makar-Limanov, and Ualbai Umirbaev, *Automorphisms of Veronese subalgebras of polynomial
algebras and free Poisson algebras* (`arXiv:2307.07823v1`), showing that for `w = fun _ : ι ↦ 1`
the unit twist `r : (ZMod d)ˣ` from `exists_weightedVeronese_algEquiv_extension` is trivial
(`r = 1`), so every automorphism of the `d`-th Veronese subalgebra is induced by a `d`-graded
polynomial automorphism (`IsModGradedAlgEquiv`), yielding the quotient group isomorphism
`(weightedVeroneseSubalgebra K (fun _ ↦ 1) d ≃ₐ[K] weightedVeroneseSubalgebra K (fun _ ↦ 1) d)
  ≃* modGradedAlgEquivSubgroup K (fun _ ↦ 1) d ⧸ (scalarAlgEquivHom K ι d).range`.

## Main declarations

- `exists_isModGradedAlgEquiv_veronese_extension`: uniform-weight `d`-graded extension
  (Corollary 4).
- `normal_range_scalarAlgEquivHom`: normality of the scalar `d`-th-root-of-unity subgroup inside
  `modGradedAlgEquivSubgroup K (fun _ ↦ 1) d`.
- `veroneseAlgEquivQuotientEquiv`: group isomorphism
  `(weightedVeroneseSubalgebra K (fun _ ↦ 1) d ≃ₐ[K] weightedVeroneseSubalgebra K (fun _ ↦ 1) d)
    ≃* modGradedAlgEquivSubgroup K (fun _ ↦ 1) d ⧸ (scalarAlgEquivHom K ι d).range`
  (Corollary 5).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07823

open MvPolynomial

/-- **Corollary 4** of `arXiv:2307.07823v1`: over a field `K` closed under taking
all `d`-th roots, when `1 ≤ d` and `ι` has at least two distinct elements `i₁ ≠ i₂`, every
`K`-algebra automorphism of the `d`-th Veronese subalgebra
`weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d` is induced by a `d`-graded `K`-algebra
automorphism of `MvPolynomial ι K`. -/
theorem exists_isModGradedAlgEquiv_veronese_extension {K : Type*} [Field K] {ι : Type*}
    {d : ℕ} (hd : 1 ≤ d)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c)
    {i₁ i₂ : ι} (hi_ne : i₁ ≠ i₂)
    (α : weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d ≃ₐ[K]
      weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d) :
    ∃ β : modGradedAlgEquivSubgroup K (fun _ : ι ↦ 1) d,
      veroneseRestrictAlgEquivHom K (fun _ : ι ↦ 1) d β = α := by
  classical
  obtain ⟨β, r, hβ_graded, hβ_restrict⟩ :=
    exists_weightedVeronese_algEquiv_extension (fun _ : ι ↦ 1) hd hroot hi_ne rfl rfl α
  have hr1 : r = 1 := by
    by_cases hd1 : d = 1
    · subst hd1; exact Subsingleton.elim r 1
    · have hd2 : 2 ≤ d := by omega
      have : NeZero d := ⟨by omega⟩
      have : Fact (1 < d) := ⟨by omega⟩
      refine Units.ext (ZMod.val_injective d ?_)
      rw [Units.val_one, ZMod.val_one]
      by_cases hd_eq2 : d = 2
      · subst hd_eq2
        have hr_ne0 : r.1 ≠ 0 := Units.ne_zero r
        have hlt : r.1.val < 2 := ZMod.val_lt r.1
        have hne0 : r.1.val ≠ 0 := fun h ↦ hr_ne0 ((ZMod.val_eq_zero r.1).mp h)
        omega
      · let aug : Ideal (MvPolynomial ι K) := RingHom.ker (aeval (fun _ : ι ↦ (0 : K)))
        have hmem_aug : ∀ p : MvPolynomial ι K, p ∈ aug ↔ p.coeff 0 = 0 := by
          intro p
          change aeval (fun _ : ι ↦ (0 : K)) p = 0 ↔ p.coeff 0 = 0
          rw [aeval_def, eval₂_eq, Algebra.algebraMap_self]
          simp only [RingHom.id_apply]
          have hzero_term : ∀ m ∈ p.support,
              p.coeff m * (∏ j ∈ m.support, (0 : K) ^ m j) =
                if m = 0 then p.coeff 0 else 0 := by
            intro m _
            by_cases hm : m = 0
            · subst hm; simp
            · rw [ite_eq_right (fun h ↦ absurd h hm)]
              obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm
              have hmj : m j ≠ 0 := Finsupp.mem_support_iff.mp hj
              rw [Finset.prod_eq_zero hj (zero_pow hmj), mul_zero]
          rw [Finset.sum_congr rfl hzero_term, Finset.sum_ite_eq']
          by_cases h0 : (0 : ι →₀ ℕ) ∈ p.support
          · simp [h0]
          · simp [h0, notMem_support_iff.mp h0]
        have hr_ne0 : r.1 ≠ 0 := Units.ne_zero r
        have hβ_aug : ∀ j : ι, β (X j) ∈ aug := by
          intro j
          rw [hmem_aug]
          have hXj := hβ_graded ((1 : ℕ) : ZMod d) (X j)
            (isWeightedHomogeneous_X K (fun _ : ι ↦ ((1 : ℕ) : ZMod d)) j)
          rw [Nat.cast_one, mul_one, mem_weightedHomogeneousSubmodule] at hXj
          by_contra hc0
          have hwt0 := hXj (d := 0) hc0
          simp [Finsupp.weight_apply] at hwt0
          exact hr_ne0 hwt0.symm
        have hβ_maps_aug : ∀ p ∈ aug, β p ∈ aug := by
          intro p hp
          have hcomp : (aeval (fun _ : ι ↦ (0 : K))).comp (β : MvPolynomial ι K →ₐ[K]
              MvPolynomial ι K) = aeval (fun _ : ι ↦ (0 : K)) := by
            refine algHom_ext fun j ↦ ?_
            simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X]
            exact hβ_aug j
          change (aeval (fun _ : ι ↦ (0 : K))) ((β : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) p) = 0
          rw [← AlgHom.comp_apply, hcomp]
          exact hp
        have hβ_symm_aug : ∀ p ∈ aug, β.symm p ∈ aug := by
          intro p hp
          have hcomp : (aeval (fun _ : ι ↦ (0 : K))).comp (β.symm : MvPolynomial ι K →ₐ[K]
              MvPolynomial ι K) = aeval (fun _ : ι ↦ (0 : K)) := by
            refine algHom_ext fun j ↦ ?_
            simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X]
            by_contra hnot
            have hc0 : (β.symm (X j)).coeff 0 ≠ 0 := fun h ↦ hnot ((hmem_aug _).mpr h)
            have hdecomp : β.symm (X j) = C ((β.symm (X j)).coeff 0) +
                (β.symm (X j) - C ((β.symm (X j)).coeff 0)) := by ring
            have hsub_aug : β.symm (X j) - C ((β.symm (X j)).coeff 0) ∈ aug := by
              rw [hmem_aug]; simp
            have hβ_eq := congrArg β hdecomp
            rw [AlgEquiv.apply_symm_apply, map_add, ← algebraMap_eq, AlgEquiv.commutes,
              algebraMap_eq] at hβ_eq
            have hcoeff0 := congrArg (fun q : MvPolynomial ι K ↦ q.coeff 0) hβ_eq
            rw [coeff_X, ite_eq_right (fun h ↦ absurd (Finsupp.single_eq_zero.mp h) one_ne_zero),
              AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_eq_left rfl,
              (hmem_aug _).mp (hβ_maps_aug _ hsub_aug), add_zero] at hcoeff0
            exact hc0 hcoeff0.symm
          change (aeval (fun _ : ι ↦ (0 : K)))
            ((β.symm : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) p) = 0
          rw [← AlgHom.comp_apply, hcomp]
          exact hp
        have haug2_lin : ∀ q ∈ aug ^ 2, q.coeff (Finsupp.single i₁ 1) = 0 := by
          intro q hq
          rw [sq] at hq
          refine Submodule.mul_induction_on hq ?_ ?_
          · intro a ha b hb
            rw [coeff_mul]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hp_sum := Finset.mem_antidiagonal.mp hp
            by_cases hp1 : p.1 = 0
            · rw [hp1, (hmem_aug a).mp ha, zero_mul]
            · have hp2 : p.2 = 0 := by
                ext l
                rw [Finsupp.zero_apply]
                have hl : p.1 l + p.2 l = (Finsupp.single i₁ 1) l :=
                  Finsupp.ext_iff.mp hp_sum l
                by_cases hli₁ : l = i₁
                · subst hli₁
                  rw [Finsupp.single_eq_same] at hl
                  by_cases hp1i : p.1 l = 0
                  · exfalso; apply hp1; ext j
                    rw [Finsupp.zero_apply]
                    by_cases hji : j = l
                    · subst hji; exact hp1i
                    · have hj : p.1 j + p.2 j = (Finsupp.single l 1) j :=
                        Finsupp.ext_iff.mp hp_sum j
                      rw [Finsupp.single_eq_of_ne hji] at hj
                      omega
                  · omega
                · rw [Finsupp.single_eq_of_ne hli₁] at hl
                  omega
              rw [hp2, (hmem_aug b).mp hb, mul_zero]
          · intro x y hx hy
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
        have hr_pos : 1 ≤ r.1.val :=
          Nat.pos_of_ne_zero fun h ↦ hr_ne0 ((ZMod.val_eq_zero r.1).mp h)
        by_contra hne1
        have hr_ge2 : 2 ≤ r.1.val := by omega
        have hf₁_hom := hβ_graded ((1 : ℕ) : ZMod d) (X i₁)
          (isWeightedHomogeneous_X K (fun _ : ι ↦ ((1 : ℕ) : ZMod d)) i₁)
        rw [Nat.cast_one, mul_one, mem_weightedHomogeneousSubmodule] at hf₁_hom
        have hf₁_aug2 : β (X i₁) ∈ aug ^ 2 := by
          rw [as_sum (β (X i₁))]
          refine (aug ^ 2).sum_mem fun m hm ↦ ?_
          have hwt := hf₁_hom (mem_support_iff.mp hm)
          have hdeg_mod : m.sum (fun _ e ↦ e) ≡ r.1.val [MOD d] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            simpa [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum,
              ZMod.natCast_zmod_val] using hwt
          have hdeg_ge2 : 2 ≤ m.sum (fun _ e ↦ e) := by
            by_contra hlt2
            have hlt_d : m.sum (fun _ e ↦ e) < d := by omega
            have hrem := Nat.ModEq.eq_of_lt_of_lt hdeg_mod hlt_d (ZMod.val_lt r.1)
            omega
          rw [monomial_eq]
          refine Ideal.mul_mem_left _ _ ?_
          have hex_factor : ∃ (a b : ι), a ∈ m.support ∧ b ∈ m.support ∧
              (a ≠ b ∨ 2 ≤ m a) := by
            by_cases hcard : 2 ≤ m.support.card
            · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
              exact ⟨a, b, ha, hb, Or.inl hab⟩
            · have hcard1 : m.support.card = 1 := by
                have hne_empty : m.support.Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro hemp; rw [Finsupp.sum, hemp, Finset.sum_empty] at hdeg_ge2; omega
                have hpos := Finset.Nonempty.card_pos hne_empty
                omega
              obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
              have ha : a ∈ m.support := ha_eq ▸ Finset.mem_singleton_self a
              have hma : m a = m.sum (fun _ e ↦ e) := by
                rw [Finsupp.sum, ha_eq, Finset.sum_singleton]
              exact ⟨a, a, ha, ha, Or.inr (hma ▸ hdeg_ge2)⟩
          rcases hex_factor with ⟨a, b, ha, hb, hab | hma2⟩
          · have hsplit : Finsupp.prod m (fun j e ↦ (X j : MvPolynomial ι K) ^ e) =
                (X a * X b) *
                  (X a ^ (m a - 1) * X b ^ (m b - 1) *
                    ∏ j ∈ (m.support.erase a).erase b, X j ^ m j) := by
              rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ ha,
                ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)]
              have hma1 : 1 ≤ m a := (Finsupp.mem_support_iff.mp ha).bot_lt
              have hmb1 : 1 ≤ m b := (Finsupp.mem_support_iff.mp hb).bot_lt
              calc X a ^ m a * (X b ^ m b * ∏ j ∈ (m.support.erase a).erase b, X j ^ m j)
                  = (X a * X a ^ (m a - 1)) *
                      ((X b * X b ^ (m b - 1)) * ∏ j ∈ (m.support.erase a).erase b, X j ^ m j) := by
                    rw [← pow_succ', Nat.sub_add_cancel hma1, ← pow_succ', Nat.sub_add_cancel hmb1]
                _ = (X a * X b) * (X a ^ (m a - 1) * X b ^ (m b - 1) *
                      ∏ j ∈ (m.support.erase a).erase b, X j ^ m j) := by ring
            rw [hsplit, sq]
            refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_ ?_)
            · rw [hmem_aug]; exact coeff_zero_X a
            · rw [hmem_aug]; exact coeff_zero_X b
          · have hsplit : Finsupp.prod m (fun j e ↦ (X j : MvPolynomial ι K) ^ e) =
                (X a * X a) * (X a ^ (m a - 2) * ∏ j ∈ m.support.erase a, X j ^ m j) := by
              rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ ha]
              have hpow : (X a : MvPolynomial ι K) ^ m a = (X a * X a) * X a ^ (m a - 2) := by
                calc (X a : MvPolynomial ι K) ^ m a = X a ^ (2 + (m a - 2)) := by
                      rw [Nat.add_sub_of_le hma2]
                  _ = X a ^ 2 * X a ^ (m a - 2) := pow_add _ 2 _
                  _ = (X a * X a) * X a ^ (m a - 2) := by rw [sq]
              rw [hpow, mul_assoc]
            rw [hsplit, sq]
            refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_ ?_)
            · rw [hmem_aug]; exact coeff_zero_X a
            · rw [hmem_aug]; exact coeff_zero_X a
        have hXi₁_aug2 : (X i₁ : MvPolynomial ι K) ∈ aug ^ 2 := by
          have h1 : β.symm (β (X i₁)) ∈ aug ^ 2 := by
            rw [sq] at hf₁_aug2 ⊢
            refine Submodule.mul_induction_on hf₁_aug2 ?_ ?_
            · intro a ha b hb
              rw [map_mul]
              exact Ideal.mul_mem_mul (hβ_symm_aug a ha) (hβ_symm_aug b hb)
            · intro x y hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
          rwa [β.symm_apply_apply] at h1
        have h10 := haug2_lin (X i₁) hXi₁_aug2
        rw [coeff_X, ite_eq_left rfl] at h10
        exact one_ne_zero h10
  have hβ_graded' : IsModGradedAlgEquiv (fun _ : ι ↦ 1) d β := by
    intro s p hp
    have h := hβ_graded s p hp
    rwa [hr1, Units.val_one, one_mul] at h
  refine ⟨⟨β, hβ_graded'⟩, AlgEquiv.ext fun a ↦ Subtype.ext ?_⟩
  exact hβ_restrict a

/-- The image of `scalarAlgEquivHom K ι d` is normal in
`modGradedAlgEquivSubgroup K (fun _ : ι ↦ 1) d`. -/
instance normal_range_scalarAlgEquivHom (K : Type*) [Field K] {ι : Type*}
    (d : ℕ) :
    (scalarAlgEquivHom K ι d).range.Normal where
  conj_mem n hn g := by
    rcases hn with ⟨u, rfl⟩
    refine ⟨u, Subtype.ext (AlgEquiv.ext fun p ↦ ?_)⟩
    have hud : u.1.1 ^ d = 1 := Units.ext_iff.mp u.2
    have hpow_u : ∀ k : ℕ, (k : ZMod d) = (1 : ZMod d) → u.1.1 ^ k = u.1.1 := by
      intro k hk
      by_cases hd0 : d = 0
      · subst hd0
        have hk1 : k = 1 := Int.ofNat.inj hk
        rw [hk1, pow_one]
      · have hmod : k % d = 1 % d :=
          (ZMod.natCast_eq_natCast_iff' k 1 d).mp (hk.trans Nat.cast_one.symm)
        calc u.1.1 ^ k
            = u.1.1 ^ (d * (k / d) + k % d) := by rw [Nat.div_add_mod]
          _ = (u.1.1 ^ d) ^ (k / d) * u.1.1 ^ (k % d) := by rw [pow_add, pow_mul]
          _ = (u.1.1 ^ d) ^ (1 / d) * u.1.1 ^ (1 % d) := by rw [hud, one_pow, one_pow, hmod]
          _ = u.1.1 ^ (d * (1 / d) + 1 % d) := by rw [pow_add, pow_mul]
          _ = u.1.1 := by rw [Nat.div_add_mod, pow_one]
    have hmon_scale : ∀ (m : ι →₀ ℕ) (c : K),
        scalarMvAlgEquiv K ι u.1 (monomial m c) =
          C (u.1.1 ^ Finsupp.weight (fun _ : ι ↦ 1) m) * monomial m c := by
      intro m c
      induction m using Finsupp.induction with
      | zero =>
        simp only [monomial_zero', Finsupp.weight_apply, Finsupp.sum_zero_index, pow_zero,
          ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, map_one, one_mul]
      | single_add j k m' _ _ ih =>
        rw [monomial_single_add, map_mul, map_pow, scalarMvAlgEquiv_X, ih]
        have hwt : Finsupp.weight (fun _ : ι ↦ 1) (Finsupp.single j k + m') =
            k + Finsupp.weight (fun _ : ι ↦ 1) m' := by
          rw [map_add (Finsupp.weight _)]
          simp [Finsupp.weight_apply]
        rw [hwt, pow_add, C_mul, mul_pow, ← C_pow]
        ring
    have hscale_mod1 : ∀ q ∈ weightedModSubmodule K (fun _ : ι ↦ 1) d 1,
        scalarMvAlgEquiv K ι u.1 q = u.1.1 • q := by
      intro q hq
      rw [mem_weightedHomogeneousSubmodule] at hq
      induction hq using IsWeightedHomogeneous.induction_on with
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, smul_add, ha, hb]
      | monomial m c hm =>
        have hwt_eq : ((Finsupp.weight (fun _ : ι ↦ 1) m : ℕ) : ZMod d) = (1 : ZMod d) := by
          simpa [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum] using hm
        rw [hmon_scale m c, hpow_u _ hwt_eq, smul_eq_C_mul]
    have hcomm : (g.1.toAlgHom.comp (scalarMvAlgEquiv K ι u.1).toAlgHom) =
        ((scalarMvAlgEquiv K ι u.1).toAlgHom.comp g.1.toAlgHom) := by
      refine algHom_ext fun j ↦ ?_
      have hXj : X j ∈ weightedModSubmodule K (fun _ : ι ↦ 1) d 1 := by
        rw [mem_weightedHomogeneousSubmodule]
        simpa only [Nat.cast_one] using isWeightedHomogeneous_X K (fun _ : ι ↦ (1 : ZMod d)) j
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
        scalarMvAlgEquiv_X, ← smul_eq_C_mul, map_smul, hscale_mod1 _ (g.2 1 (X j) hXj)]
    have hcomm_p := AlgHom.congr_fun hcomm (g.1.symm p)
    have hinv_p : (g⁻¹).1 p = g.1.symm p := rfl
    change scalarMvAlgEquiv K ι u.1 p = g.1 (scalarMvAlgEquiv K ι u.1 ((g⁻¹).1 p))
    rw [hinv_p]
    simpa only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply] using hcomm_p.symm

/-- **Corollary 5** of `arXiv:2307.07823v1`: over a field `K` closed under taking
all `d`-th roots, when `1 ≤ d` and `ι` has at least two distinct elements `i₁ ≠ i₂`, the
automorphism group of the `d`-th Veronese subalgebra is isomorphic to the quotient of the group of
`d`-graded polynomial automorphisms by scalar `d`-th roots of unity:
`(weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d ≃ₐ[K]
    weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d) ≃*
  modGradedAlgEquivSubgroup K (fun _ : ι ↦ 1) d ⧸ (scalarAlgEquivHom K ι d).range`. -/
noncomputable def veroneseAlgEquivQuotientEquiv {K : Type*} [Field K] {ι : Type*}
    {d : ℕ} (hd : 1 ≤ d)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c)
    {i₁ i₂ : ι} (hi_ne : i₁ ≠ i₂) :
    (weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d ≃ₐ[K]
        weightedVeroneseSubalgebra K (fun _ : ι ↦ 1) d) ≃*
      modGradedAlgEquivSubgroup K (fun _ : ι ↦ 1) d ⧸ (scalarAlgEquivHom K ι d).range := by
  have : Nonempty ι := ⟨i₁⟩
  have hker : (veroneseRestrictAlgEquivHom K (fun _ : ι ↦ 1) d).ker =
      (scalarAlgEquivHom K ι d).range :=
    ker_veroneseRestrictAlgEquivHom_eq_range K hd
  have hsurj : Function.Surjective (veroneseRestrictAlgEquivHom K (fun _ : ι ↦ 1) d) :=
    fun α ↦ exists_isModGradedAlgEquiv_veronese_extension hd hroot hi_ne α
  exact ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (veroneseRestrictAlgEquivHom K (fun _ : ι ↦ 1) d) hsurj)).symm

end Papers.arxiv_2307_07823
