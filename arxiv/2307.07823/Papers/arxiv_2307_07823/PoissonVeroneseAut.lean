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

public import Papers.arxiv_2307_07823.PoissonAutomorphisms

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Automorphism Lifting and Quotient Isomorphism for Free Poisson Veronese Subalgebras

This module proves Theorem 1 and Corollary 1 of Section 4 of
Bakhyt Aitzhanova, Leonid Makar-Limanov, and Ualbai Umirbaev, *Automorphisms of Veronese
subalgebras of polynomial algebras and free Poisson algebras* (`arXiv:2307.07823v1`), building on
the groups and kernel characterization in `Papers.arxiv_2307_07823.PoissonAutomorphisms`:

1. **Extension theorem**:
   Over a field `K` closed under taking all `d`-th roots with `(d : K) ≠ 0`, when `1 ≤ d` and
   `[Nontrivial σ]` (`n ≥ 2`), every Poisson `K`-algebra automorphism `α` of the `d`-th Veronese
   subalgebra `P_0` is induced by a `d`-graded Poisson `K`-algebra automorphism `β` of
   `FreePoissonAlgebra K σ` (`exists_modGraded_poissonAlgEquiv_veronese_extension`, and its
   concrete `Fin n` specialization `exists_modGraded_poissonAlgEquiv_veronese_extension_fin`).
2. **Quotient group isomorphism**:
   Normality of the scalar `d`-th-root-of-unity subgroup `(poissonScalarAutHom K σ d).range`
   (`normal_range_poissonScalarAutHom`) and the canonical group isomorphism
   `poissonVeroneseAutSubgroup K σ d ≃* modGradedPoissonAlgEquivSubgroup K σ d ⧸
   (poissonScalarAutHom K σ d).range` (`veronesePoissonAlgEquivQuotientEquiv`).
3. **Necessity of `(d : K) ≠ 0` (`exists_not_veronese_poissonAlgEquiv_extension_char_two`)**:
   Over `K = AlgebraicClosure (ZMod 2)` with `σ = Fin 2` and `d = 2`, there exists an explicit
   Poisson automorphism of `P_0` not induced by any `2`-graded Poisson automorphism of
   `FreePoissonAlgebra K (Fin 2)`.

## Source correspondence

Cites `main.tex` (`arXiv:2307.07823v1`):

- Theorem 1 (`main.tex:435`) and equations (11)–(15) (`main.tex:439,467,489,530`):
  `exists_modGraded_poissonAlgEquiv_veronese_extension`,
  `exists_modGraded_poissonAlgEquiv_veronese_extension_fin`, and counterexample
  `exists_not_veronese_poissonAlgEquiv_extension_char_two`.
- Corollary 1 (`main.tex:560`): `normal_range_poissonScalarAutHom`,
  `veronesePoissonAlgEquivQuotientEquiv`.

## Formalization Notes

- Theorem 1 (`main.tex:435`) and Corollary 1 (`main.tex:560`) in `arXiv:2307.07823v1` omit the
  hypothesis `char K ∤ d` (`(d : K) ≠ 0`), which is used in the proof of equation (15)
  (`main.tex:535–543`) when cancelling `d^2` from `{e_i^d, e_j^d}` and fails when `char K = 2`
  and `d = 2` (see `exists_not_veronese_poissonAlgEquiv_extension_char_two` and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2307_07823

/-- Step 1 of Theorem 1: if a `K`-algebra automorphism `β_alg` of
`FreePoissonAlgebra K σ` restricts on the `d`-th Veronese subalgebra (`1 ≤ d`, `(d : K) ≠ 0`) to a
Poisson automorphism `α`, then `β_alg` preserves the Poisson bracket everywhere on
`FreePoissonAlgebra K σ`. -/
private lemma isPoissonAlgEquiv_of_veronese_restrict {K σ : Type*} [Field K]
    {d : ℕ} (hd0 : (d : K) ≠ 0)
    (α : poissonVeroneseAutSubgroup K σ d)
    (β_alg : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ)
    (hβ_restrict : ∀ a : GradedAlgebra.veroneseSubalgebra
      (FreePoissonAlgebra.homogeneousSubmodule K σ) d, β_alg a.1 = (α.1 a).1) :
    IsPoissonAlgEquiv K σ β_alg := by
  classical
  let w := FreeLieAlgebra.homogeneousBasisWeight K σ
  let φ := FreePoissonAlgebra.equivMvPolynomial K σ
  rw [isPoissonAlgEquiv_iff]
  let B' : FreePoissonAlgebra K σ →ₗ[K] FreePoissonAlgebra K σ →ₗ[K]
      FreePoissonAlgebra K σ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg a) (β_alg b))
          map_add' := fun b₁ b₂ ↦ by simp [map_add]
          map_smul' := fun c b ↦ by simp [map_smul] }
      map_add' := fun a₁ a₂ ↦ by
        ext b; simp [map_add]
      map_smul' := fun c a ↦ by
        ext b; simp [map_smul] }
  have hB' : B'.IsPoissonBracket := by
    have hbr := FreePoissonAlgebra.isPoissonBracket_bracket K σ
    rw [LinearMap.isPoissonBracket_iff]
    refine ⟨fun a ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · change β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg a) (β_alg a)) = 0
      rw [hbr.apply_self, map_zero]
    · change β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg a)
          (β_alg (β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg b) (β_alg c))))) +
        β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg b)
          (β_alg (β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg c) (β_alg a))))) +
        β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg c)
          (β_alg (β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg a) (β_alg b))))) = 0
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        ← map_add, ← map_add, hbr.jacobi, map_zero]
    · change β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg a) (β_alg (b * c))) =
        β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg a) (β_alg b)) * c +
          b * β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg a) (β_alg c))
      rw [map_mul β_alg, hbr.leibniz_right, map_add, map_mul, map_mul,
        AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  have hbasis_eq : ∀ idx₁ idx₂ : FreeLieAlgebra.HomogeneousBasisIndex K σ,
      β_alg (FreePoissonAlgebra.bracket K σ
        (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (FreeLieAlgebra.homogeneousBasis K σ idx₁))
        (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (FreeLieAlgebra.homogeneousBasis K σ idx₂))) =
      FreePoissonAlgebra.bracket K σ
        (β_alg (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
          (FreeLieAlgebra.homogeneousBasis K σ idx₁)))
        (β_alg (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
          (FreeLieAlgebra.homogeneousBasis K σ idx₂))) := by
    intro idx₁ idx₂
    let e₁ := SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
      (FreeLieAlgebra.homogeneousBasis K σ idx₁)
    let e₂ := SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
      (FreeLieAlgebra.homogeneousBasis K σ idx₂)
    have he₁_mem : e₁ ^ d ∈ GradedAlgebra.veroneseSubalgebra
        (FreePoissonAlgebra.homogeneousSubmodule K σ) d :=
      GradedAlgebra.mem_veroneseSubalgebra_of_mem (dvd_mul_right d (w idx₁)) <| by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded d
          (FreePoissonAlgebra.ι_mem_homogeneousSubmodule
            (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ idx₁))
    have he₂_mem : e₂ ^ d ∈ GradedAlgebra.veroneseSubalgebra
        (FreePoissonAlgebra.homogeneousSubmodule K σ) d :=
      GradedAlgebra.mem_veroneseSubalgebra_of_mem (dvd_mul_right d (w idx₂)) <| by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded d
          (FreePoissonAlgebra.ι_mem_homogeneousSubmodule
            (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ idx₂))
    have hbr_d := congrArg Subtype.val
      ((isVeronesePoissonAlgEquiv_iff K σ d α.1).mp α.2 ⟨e₁ ^ d, he₁_mem⟩ ⟨e₂ ^ d, he₂_mem⟩)
    have hbr_mem : FreePoissonAlgebra.bracket K σ (e₁ ^ d) (e₂ ^ d) ∈
        GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d :=
      (LinearMap.isPoissonSubalgebra_iff _ _).mp
        (FreePoissonAlgebra.isPoissonSubalgebra_veroneseSubalgebra K σ d) _ he₁_mem _ he₂_mem
    have hbr_sub : FreePoissonAlgebra.veroneseBracket K σ d ⟨e₁ ^ d, he₁_mem⟩ ⟨e₂ ^ d, he₂_mem⟩ =
        ⟨FreePoissonAlgebra.bracket K σ (e₁ ^ d) (e₂ ^ d), hbr_mem⟩ :=
      Subtype.ext (FreePoissonAlgebra.coe_veroneseBracket_apply K σ d _ _)
    rw [hbr_sub] at hbr_d
    have h1 : (α.1 ⟨e₁ ^ d, he₁_mem⟩).1 = β_alg (e₁ ^ d) :=
      (hβ_restrict ⟨e₁ ^ d, he₁_mem⟩).symm
    have h2 : (α.1 ⟨e₂ ^ d, he₂_mem⟩).1 = β_alg (e₂ ^ d) :=
      (hβ_restrict ⟨e₂ ^ d, he₂_mem⟩).symm
    have h0 : (α.1 ⟨FreePoissonAlgebra.bracket K σ (e₁ ^ d) (e₂ ^ d), hbr_mem⟩).1 =
        β_alg (FreePoissonAlgebra.bracket K σ (e₁ ^ d) (e₂ ^ d)) :=
      (hβ_restrict ⟨FreePoissonAlgebra.bracket K σ (e₁ ^ d) (e₂ ^ d), hbr_mem⟩).symm
    have hbr_eq : β_alg (FreePoissonAlgebra.bracket K σ (e₁ ^ d) (e₂ ^ d)) =
        FreePoissonAlgebra.bracket K σ (β_alg (e₁ ^ d)) (β_alg (e₂ ^ d)) := by
      calc β_alg (FreePoissonAlgebra.bracket K σ (e₁ ^ d) (e₂ ^ d))
        _ = (α.1 ⟨FreePoissonAlgebra.bracket K σ (e₁ ^ d) (e₂ ^ d), hbr_mem⟩).1 := h0.symm
        _ = ((FreePoissonAlgebra.veroneseBracket K σ d)
              (α.1 ⟨e₁ ^ d, he₁_mem⟩) (α.1 ⟨e₂ ^ d, he₂_mem⟩)).1 := hbr_d
        _ = FreePoissonAlgebra.bracket K σ
              (α.1 ⟨e₁ ^ d, he₁_mem⟩).1 (α.1 ⟨e₂ ^ d, he₂_mem⟩).1 :=
            FreePoissonAlgebra.coe_veroneseBracket_apply K σ d _ _
        _ = FreePoissonAlgebra.bracket K σ (β_alg (e₁ ^ d)) (β_alg (e₂ ^ d)) := by
            rw [h1, h2]
    have hbr := FreePoissonAlgebra.isPoissonBracket_bracket K σ
    have hpow₁ : β_alg (e₁ ^ d) = (β_alg e₁) ^ d := map_pow β_alg e₁ d
    have hpow₂ : β_alg (e₂ ^ d) = (β_alg e₂) ^ d := map_pow β_alg e₂ d
    rw [bracket_pow_pow hbr d e₁ e₂, map_smul, map_mul, map_mul, hpow₁, hpow₂,
      bracket_pow_pow hbr d (β_alg e₁) (β_alg e₂),
      map_pow β_alg e₁ (d - 1), map_pow β_alg e₂ (d - 1)] at hbr_eq
    have hd2 : (d : K) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
    have hcancel1 : (β_alg e₁) ^ (d - 1) * (β_alg e₂) ^ (d - 1) *
        β_alg (FreePoissonAlgebra.bracket K σ e₁ e₂) =
        (β_alg e₁) ^ (d - 1) * (β_alg e₂) ^ (d - 1) *
          FreePoissonAlgebra.bracket K σ (β_alg e₁) (β_alg e₂) :=
      smul_right_injective _ hd2 hbr_eq
    have hdom : NoZeroDivisors (FreePoissonAlgebra K σ) :=
      φ.injective.noZeroDivisors φ (map_zero φ) (map_mul φ)
    have he₁_ne0 : β_alg e₁ ≠ 0 := by
      intro h0
      have hX := congrArg φ (β_alg.injective (h0.trans (map_zero β_alg).symm))
      rw [FreePoissonAlgebra.equivMvPolynomial_ι_homogeneousBasis, map_zero] at hX
      exact MvPolynomial.X_ne_zero idx₁ hX
    have he₂_ne0 : β_alg e₂ ≠ 0 := by
      intro h0
      have hX := congrArg φ (β_alg.injective (h0.trans (map_zero β_alg).symm))
      rw [FreePoissonAlgebra.equivMvPolynomial_ι_homogeneousBasis, map_zero] at hX
      exact MvPolynomial.X_ne_zero idx₂ hX
    exact mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero (d - 1) he₁_ne0) (pow_ne_zero (d - 1) he₂_ne0)) hcancel1
  have hgen_eq : ∀ x y : FreeLieAlgebra K σ,
      B' (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) x)
        (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) y) =
      FreePoissonAlgebra.bracket K σ
        (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) x)
        (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) y) := by
    intro x y
    let b := FreeLieAlgebra.homogeneousBasis K σ
    have hx_repr : ∑ idx ∈ (b.repr x).support, (b.repr x idx) • b idx = x := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
    have hy_repr : ∑ idx ∈ (b.repr y).support, (b.repr y idx) • b idx = y := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr y
    conv_lhs => rw [← hx_repr, ← hy_repr]
    conv_rhs => rw [← hx_repr, ← hy_repr]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun idx₂ _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply]
    congr 2
    dsimp only [b]
    change β_alg.symm (FreePoissonAlgebra.bracket K σ _ _) = _
    rw [← hbasis_eq idx₂ idx₁, AlgEquiv.symm_apply_apply]
  have hB_eq : FreePoissonAlgebra.bracket K σ = B' :=
    (FreePoissonAlgebra.isPoissonBracket_bracket K σ).eq_of_eq_on_generators hB'
      (SymmetricAlgebra.adjoin_range_ι K (FreeLieAlgebra K σ)) <| by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        exact (hgen_eq x y).symm
  intro a b
  have h := LinearMap.congr_fun (LinearMap.congr_fun hB_eq a) b
  have h2 := congrArg β_alg h
  change β_alg (FreePoissonAlgebra.bracket K σ a b) =
    β_alg (β_alg.symm (FreePoissonAlgebra.bracket K σ (β_alg a) (β_alg b))) at h2
  rwa [AlgEquiv.apply_symm_apply] at h2

/-- Step 2 of Theorem 1: when `[Nontrivial σ]` and `1 ≤ d`, if a `K`-algebra automorphism
`β_mv` of `MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K` twists the mod-`d` weighted
grading by a unit `r : (ZMod d)ˣ` while inducing a Poisson automorphism of `FreePoissonAlgebra K σ`,
then `r = 1`. -/
private lemma units_twist_eq_one_of_isPoissonAlgEquiv {K σ : Type*} [Field K]
    {d : ℕ} (hd : 1 ≤ d) [Nontrivial σ]
    (β_mv : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K ≃ₐ[K]
      MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K)
    (r : (ZMod d)ˣ)
    (hβ_mv_gr : ∀ (s : ZMod d), ∀ p ∈ weightedModSubmodule K
      (FreeLieAlgebra.homogeneousBasisWeight K σ) d s,
      β_mv p ∈ weightedModSubmodule K (FreeLieAlgebra.homogeneousBasisWeight K σ) d (r.1 * s))
    (hβ_poisson : IsPoissonAlgEquiv K σ
      ((FreePoissonAlgebra.equivMvPolynomial K σ).trans
        (β_mv.trans (FreePoissonAlgebra.equivMvPolynomial K σ).symm))) :
    r = 1 := by
  classical
  let w := FreeLieAlgebra.homogeneousBasisWeight K σ
  let φ := FreePoissonAlgebra.equivMvPolynomial K σ
  let β_alg : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ :=
    φ.trans (β_mv.trans φ.symm)
  obtain ⟨i₁, i₂, hi_ne⟩ := exists_pair_ne σ
  by_cases hd1 : d = 1
  · subst hd1; exact Subsingleton.elim r 1
  · have hd2 : 2 ≤ d := by omega
    have : Fact (1 < d) := ⟨by omega⟩
    refine Units.ext (ZMod.val_injective d ?_)
    rw [Units.val_one, ZMod.val_one]
    by_cases hd_eq2 : d = 2
    · subst hd_eq2
      have hr_ne0 : r.1 ≠ 0 := Units.ne_zero r
      have hlt : r.1.val < 2 := ZMod.val_lt r.1
      have hne0 : r.1.val ≠ 0 := fun h ↦ hr_ne0 ((ZMod.val_eq_zero r.1).mp h)
      omega
    · have hd3 : 3 ≤ d := by omega
      have hr_ne0 : r.1 ≠ 0 := Units.ne_zero r
      have hr_pos : 1 ≤ r.1.val :=
        Nat.pos_of_ne_zero fun h ↦ hr_ne0 ((ZMod.val_eq_zero r.1).mp h)
      by_contra hne1
      have hr_ge2 : 2 ≤ r.1.val := by omega
      have hcontra : False := by
        -- Consider the augmentation ideal `aug` and quadratic/bracket ideal `I₂`.
        let aug : Ideal (FreePoissonAlgebra K σ) :=
          RingHom.ker ((MvPolynomial.aeval
            (fun _ : FreeLieAlgebra.HomogeneousBasisIndex K σ ↦ (0 : K))).comp φ.toAlgHom)
        have hmem_aug : ∀ p : FreePoissonAlgebra K σ, p ∈ aug ↔ (φ p).coeff 0 = 0 := by
          intro p
          change MvPolynomial.aeval (fun _ ↦ (0 : K)) (φ p) = 0 ↔ (φ p).coeff 0 = 0
          simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Algebra.algebraMap_self,
            RingHom.id_apply]
          have hzero_term : ∀ m ∈ (φ p).support,
              (φ p).coeff m * (∏ j ∈ m.support, (0 : K) ^ m j) =
                if m = 0 then (φ p).coeff 0 else 0 := by
            intro m _
            by_cases hm : m = 0
            · subst hm; simp
            · rw [ite_eq_right (fun h ↦ absurd h hm)]
              obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm
              have hmj : m j ≠ 0 := Finsupp.mem_support_iff.mp hj
              rw [Finset.prod_eq_zero hj (zero_pow hmj), mul_zero]
          rw [Finset.sum_congr rfl hzero_term, Finset.sum_ite_eq']
          by_cases h0 : (0 : FreeLieAlgebra.HomogeneousBasisIndex K σ →₀ ℕ) ∈ (φ p).support
          · simp [h0]
          · simp [h0, MvPolynomial.notMem_support_iff.mp h0]
        have hcoeff0_add : ∀ f g : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K,
            (f + g).coeff 0 = f.coeff 0 + g.coeff 0 := fun f g ↦ by
          have h := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) 0
          rwa [Finsupp.add_apply] at h
        have hfinsupp_add_zero : ∀ u v : FreeLieAlgebra.HomogeneousBasisIndex K σ →₀ ℕ,
            u + v = 0 → u = 0 ∧ v = 0 := by
          intro u v huv
          have huv' : ∀ l, u l + v l = 0 := by
            intro l
            have hl := DFunLike.congr_fun huv l
            rw [Finsupp.add_apply, Finsupp.zero_apply] at hl
            exact hl
          exact ⟨Finsupp.ext fun l ↦ by rw [Finsupp.zero_apply]; have := huv' l; omega,
            Finsupp.ext fun l ↦ by rw [Finsupp.zero_apply]; have := huv' l; omega⟩
        have hβ_of_aug : ∀ i : σ, β_alg (FreePoissonAlgebra.of K i) ∈ aug := by
          intro i
          rw [hmem_aug]
          have hXi_mem : MvPolynomial.X (Sum.inl i) ∈ weightedModSubmodule K w d (1 : ZMod d) := by
            have h := MvPolynomial.isWeightedHomogeneous_X K
              (fun idx ↦ (w idx : ZMod d)) (Sum.inl i)
            dsimp only [w] at h
            rwa [FreeLieAlgebra.homogeneousBasisWeight_inl, Nat.cast_one] at h
          have hXi := hβ_mv_gr (1 : ZMod d) (MvPolynomial.X (Sum.inl i)) hXi_mem
          rw [mul_one, MvPolynomial.mem_weightedHomogeneousSubmodule] at hXi
          have hβ_of : φ (β_alg (FreePoissonAlgebra.of K i)) =
              β_mv (MvPolynomial.X (Sum.inl i)) := by
            simp only [β_alg, φ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
              FreePoissonAlgebra.equivMvPolynomial_of]
          rw [hβ_of]
          by_contra hc0
          have hwt0 := hXi (d := 0) hc0
          simp [Finsupp.weight_apply] at hwt0
          exact hr_ne0 hwt0.symm
        have hι_mem_aug : ∀ x : FreeLieAlgebra K σ,
            SymmetricAlgebra.ι K (FreeLieAlgebra K σ) x ∈ aug := by
          intro x
          let b := FreeLieAlgebra.homogeneousBasis K σ
          have hx_repr : ∑ idx ∈ (b.repr x).support, (b.repr x idx) • b idx = x := by
            simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
              b.linearCombination_repr x
          rw [hmem_aug, ← hx_repr, map_sum, map_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun idx _ ↦ ?_
          rw [map_smul, map_smul, FreePoissonAlgebra.equivMvPolynomial_ι_homogeneousBasis,
            MvPolynomial.coeff_smul, MvPolynomial.coeff_zero_X, smul_eq_mul, mul_zero]
        have hderiv_aug : ∀ (D : FreePoissonAlgebra K σ →ₗ[K] FreePoissonAlgebra K σ),
            (∀ a b, D (a * b) = D a * b + a * D b) →
            (∀ x : FreeLieAlgebra K σ, D (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) x) ∈ aug) →
            ∀ p : FreePoissonAlgebra K σ, D p ∈ aug := by
          intro D hD_leib hD_ι p
          have hD1 : D 1 = 0 := by
            have h := hD_leib 1 1
            simp only [mul_one, one_mul] at h
            exact (add_right_cancel ((zero_add (D 1)).trans h)).symm
          induction p using SymmetricAlgebra.induction with
          | algebraMap c =>
            rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
            exact aug.zero_mem
          | ι y => exact hD_ι y
          | add p₁ p₂ ih₁ ih₂ =>
            rw [hmem_aug, map_add, map_add, hcoeff0_add,
              (hmem_aug _).mp ih₁, (hmem_aug _).mp ih₂, add_zero]
          | mul p₁ p₂ ih₁ ih₂ =>
            rw [hmem_aug, hD_leib, map_add, map_mul, map_mul, hcoeff0_add,
              MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
              Finset.sum_eq_zero (fun q hq ↦ ?_), Finset.sum_eq_zero (fun q hq ↦ ?_), add_zero]
            · obtain ⟨_, hq2⟩ := hfinsupp_add_zero q.1 q.2 (Finset.mem_antidiagonal.mp hq)
              rw [hq2, (hmem_aug _).mp ih₂, mul_zero]
            · obtain ⟨hq1, _⟩ := hfinsupp_add_zero q.1 q.2 (Finset.mem_antidiagonal.mp hq)
              rw [hq1, (hmem_aug _).mp ih₁, zero_mul]
        have hbr_aug : ∀ a b : FreePoissonAlgebra K σ,
            FreePoissonAlgebra.bracket K σ a b ∈ aug := by
          have hbr := FreePoissonAlgebra.isPoissonBracket_bracket K σ
          have hι_right : ∀ (x : FreeLieAlgebra K σ) (b : FreePoissonAlgebra K σ),
              FreePoissonAlgebra.bracket K σ (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) x) b ∈
                aug := fun x b ↦
            hderiv_aug
              (FreePoissonAlgebra.bracket K σ (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) x))
              (fun b₁ b₂ ↦ hbr.leibniz_right _ b₁ b₂)
              (fun y ↦ by rw [SymmetricAlgebra.liePoissonBracket_ι_ι]; exact hι_mem_aug ⁅x, y⁆) b
          intro a b
          exact hderiv_aug
            { toFun := fun u ↦ FreePoissonAlgebra.bracket K σ u b
              map_add' := fun u₁ u₂ ↦ by simp [map_add]
              map_smul' := fun c u ↦ by simp [map_smul] }
            (fun u₁ u₂ ↦ (hbr.leibniz_left u₁ u₂ b).trans (add_comm _ _))
            (fun x ↦ hι_right x b) a
        have hβ_ι_word_aug : ∀ w_mag : FreeMagma σ,
            β_alg (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
              (TauCeti.FreeLieAlgebra.word K w_mag)) ∈ aug := by
          intro w_mag
          induction w_mag with
          | ih1 i =>
            rw [TauCeti.FreeLieAlgebra.word_of, ← FreePoissonAlgebra.of_def]
            exact hβ_of_aug i
          | ih2 u v _ _ =>
            rw [TauCeti.FreeLieAlgebra.word_mul, ← SymmetricAlgebra.liePoissonBracket_ι_ι]
            have hbr_map :
                β_alg (SymmetricAlgebra.liePoissonBracket K (FreeLieAlgebra K σ)
                  (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (TauCeti.FreeLieAlgebra.word K u))
                  (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (TauCeti.FreeLieAlgebra.word K v))) =
                FreePoissonAlgebra.bracket K σ
                  (β_alg (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
                    (TauCeti.FreeLieAlgebra.word K u)))
                  (β_alg (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
                    (TauCeti.FreeLieAlgebra.word K v))) :=
              (isPoissonAlgEquiv_iff K σ β_alg).mp hβ_poisson _ _
            rw [hbr_map]
            exact hbr_aug _ _
        have hβ_basis_aug : ∀ idx : FreeLieAlgebra.HomogeneousBasisIndex K σ,
            β_alg (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
              (FreeLieAlgebra.homogeneousBasis K σ idx)) ∈ aug := by
          intro idx
          have hmem := FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ idx
          rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hmem
          have hspan : ∀ y ∈ Submodule.span K
              (TauCeti.FreeLieAlgebra.word K '' {u : FreeMagma σ | u.length = w idx}),
              β_alg (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) y) ∈ aug := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem _ hy =>
              obtain ⟨w_mag, _, rfl⟩ := hy
              exact hβ_ι_word_aug w_mag
            | zero => simp
            | add y₁ y₂ _ _ hy₁ hy₂ =>
              rw [hmem_aug, map_add, map_add, map_add, hcoeff0_add,
                (hmem_aug _).mp hy₁, (hmem_aug _).mp hy₂, add_zero]
            | smul c y₁ _ hy₁ =>
              rw [hmem_aug, map_smul, map_smul, map_smul, MvPolynomial.coeff_smul,
                (hmem_aug _).mp hy₁, smul_zero]
          exact hspan _ hmem
        have hε_mv :
            (MvPolynomial.aeval (fun _ : FreeLieAlgebra.HomogeneousBasisIndex K σ ↦ (0 : K))).comp
              β_mv.toAlgHom =
            MvPolynomial.aeval (fun _ : FreeLieAlgebra.HomogeneousBasisIndex K σ ↦ (0 : K)) := by
          refine MvPolynomial.algHom_ext fun idx ↦ ?_
          simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
            MvPolynomial.aeval_X]
          have hX : β_mv (MvPolynomial.X idx) =
              φ (β_alg (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
                (FreeLieAlgebra.homogeneousBasis K σ idx))) := by
            simp only [β_alg, φ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
              FreePoissonAlgebra.equivMvPolynomial_ι_homogeneousBasis]
          rw [hX]
          exact hβ_basis_aug idx
        have hβ_maps_aug : ∀ p ∈ aug, β_alg p ∈ aug := by
          intro p hp
          change (MvPolynomial.aeval (fun _ ↦ (0 : K))) (φ (β_alg p)) = 0
          have hφβ : φ (β_alg p) = β_mv (φ p) := by
            simp only [β_alg, φ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
          rw [hφβ]
          exact (AlgHom.congr_fun hε_mv (φ p)).trans hp
        have hβ_symm_maps_aug : ∀ p ∈ aug, β_alg.symm p ∈ aug := by
          intro p hp
          change (MvPolynomial.aeval (fun _ ↦ (0 : K))) (φ (β_alg.symm p)) = 0
          have hφβ : φ (β_alg.symm p) = β_mv.symm (φ p) := by
            simp only [β_alg, φ, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
              AlgEquiv.apply_symm_apply]
          rw [hφβ]
          have h1 := AlgHom.congr_fun hε_mv (β_mv.symm (φ p))
          simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
            AlgEquiv.apply_symm_apply] at h1
          exact h1.symm.trans hp
        let I₂ : Ideal (FreePoissonAlgebra K σ) :=
          aug ^ 2 + Ideal.span {q : FreePoissonAlgebra K σ |
            ∃ a b : FreePoissonAlgebra K σ, a ∈ aug ∧ b ∈ aug ∧
              q = FreePoissonAlgebra.bracket K σ a b}
        have hβ_maps_I₂ : ∀ p ∈ I₂, β_alg p ∈ I₂ := by
          intro p hp
          rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
          rw [map_add]
          refine Submodule.add_mem_sup ?_ ?_
          · rw [sq] at hp₁ ⊢
            refine Submodule.mul_induction_on hp₁ ?_ ?_
            · intro a ha b hb
              rw [map_mul]
              exact Ideal.mul_mem_mul (hβ_maps_aug a ha) (hβ_maps_aug b hb)
            · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
          · refine Submodule.span_induction (p := fun q _ ↦ β_alg q ∈ _) ?_ ?_ ?_ ?_ hp₂
            · rintro _ ⟨a, b, ha, hb, rfl⟩
              rw [(isPoissonAlgEquiv_iff K σ β_alg).mp hβ_poisson]
              exact Ideal.subset_span ⟨β_alg a, β_alg b, hβ_maps_aug a ha, hβ_maps_aug b hb, rfl⟩
            · rw [map_zero]; exact zero_mem _
            · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
            · intro c x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
        have hβ_symm_maps_I₂ : ∀ p ∈ I₂, β_alg.symm p ∈ I₂ := by
          intro p hp
          rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
          rw [map_add]
          refine Submodule.add_mem_sup ?_ ?_
          · rw [sq] at hp₁ ⊢
            refine Submodule.mul_induction_on hp₁ ?_ ?_
            · intro a ha b hb
              rw [map_mul]
              exact Ideal.mul_mem_mul (hβ_symm_maps_aug a ha) (hβ_symm_maps_aug b hb)
            · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
          · refine Submodule.span_induction (p := fun q _ ↦ β_alg.symm q ∈ _) ?_ ?_ ?_ ?_ hp₂
            · rintro _ ⟨a, b, ha, hb, rfl⟩
              have hbr_symm : β_alg.symm (FreePoissonAlgebra.bracket K σ a b) =
                  FreePoissonAlgebra.bracket K σ (β_alg.symm a) (β_alg.symm b) := by
                apply β_alg.injective
                rw [AlgEquiv.apply_symm_apply,
                  (isPoissonAlgEquiv_iff K σ β_alg).mp hβ_poisson,
                  AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
              rw [hbr_symm]
              exact Ideal.subset_span
                ⟨β_alg.symm a, β_alg.symm b, hβ_symm_maps_aug a ha, hβ_symm_maps_aug b hb, rfl⟩
            · rw [map_zero]; exact zero_mem _
            · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
            · intro c x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
        -- Every Lie basis element of weight `≥ 2` belongs to `I₂`.
        have hword_I₂ : ∀ w_mag : FreeMagma σ, 2 ≤ w_mag.length →
            SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
              (TauCeti.FreeLieAlgebra.word K w_mag) ∈ I₂ := by
          intro w_mag hw_len
          cases w_mag with
          | of i => simp [FreeMagma.length] at hw_len
          | mul u v =>
            change SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
              (TauCeti.FreeLieAlgebra.word K (u * v)) ∈ I₂
            rw [TauCeti.FreeLieAlgebra.word_mul, ← SymmetricAlgebra.liePoissonBracket_ι_ι]
            refine Submodule.mem_sup_right (Ideal.subset_span ⟨_, _, ?_, ?_, rfl⟩)
            · rw [hmem_aug]
              have hmem := FreePoissonAlgebra.ι_mem_homogeneousSubmodule
                (TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule K u)
              have hw_hom :=
                (FreePoissonAlgebra.equivMvPolynomial_mem_weightedHomogeneousSubmodule_iff
                  K σ u.length _).mpr hmem
              rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hw_hom
              by_contra hc0
              have hwt0 := hw_hom (d := 0) hc0
              have hupos := u.length_pos
              simp [Finsupp.weight_apply] at hwt0
              omega
            · rw [hmem_aug]
              have hmem := FreePoissonAlgebra.ι_mem_homogeneousSubmodule
                (TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule K v)
              have hw_hom :=
                (FreePoissonAlgebra.equivMvPolynomial_mem_weightedHomogeneousSubmodule_iff
                  K σ v.length _).mpr hmem
              rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hw_hom
              by_contra hc0
              have hwt0 := hw_hom (d := 0) hc0
              have hvpos := v.length_pos
              simp [Finsupp.weight_apply] at hwt0
              omega
        have hbasis_inr_I₂ : ∀ (m : {k : ℕ // 2 ≤ k})
            (j : Module.Basis.ofVectorSpaceIndex K
              (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.1)),
            SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
              (FreeLieAlgebra.homogeneousBasis K σ (Sum.inr ⟨m, j⟩)) ∈ I₂ := by
          intro m j
          have hmem := FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ (Sum.inr ⟨m, j⟩)
          rw [FreeLieAlgebra.homogeneousBasisWeight_inr,
            TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hmem
          have hspan : ∀ y ∈ Submodule.span K
              (TauCeti.FreeLieAlgebra.word K '' {u : FreeMagma σ | u.length = m.1}),
              SymmetricAlgebra.ι K (FreeLieAlgebra K σ) y ∈ I₂ := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem _ hy =>
              obtain ⟨w_mag, hw_len, rfl⟩ := hy
              exact hword_I₂ w_mag (hw_len ▸ m.2)
            | zero => simp
            | add x y _ _ hx hy => rw [map_add]; exact I₂.add_mem hx hy
            | smul c x _ hx =>
              rw [map_smul]
              exact (I₂.restrictScalars K).smul_mem c hx
          exact hspan _ hmem
        -- Show `β_alg (of K i₁) ∈ I₂`.
        have hXi₁_mem : MvPolynomial.X (Sum.inl i₁) ∈ weightedModSubmodule K w d (1 : ZMod d) := by
          have h := MvPolynomial.isWeightedHomogeneous_X K
            (fun idx ↦ (w idx : ZMod d)) (Sum.inl i₁)
          dsimp only [w] at h
          rwa [FreeLieAlgebra.homogeneousBasisWeight_inl, Nat.cast_one] at h
        have hfi₁_hom := hβ_mv_gr (1 : ZMod d) (MvPolynomial.X (Sum.inl i₁)) hXi₁_mem
        rw [mul_one, MvPolynomial.mem_weightedHomogeneousSubmodule] at hfi₁_hom
        have hβi₁_I₂ : β_alg (FreePoissonAlgebra.of K i₁) ∈ I₂ := by
          have hφ_eq : β_alg (FreePoissonAlgebra.of K i₁) =
              φ.symm (β_mv (MvPolynomial.X (Sum.inl i₁))) := by
            simp [β_alg, φ]
          rw [hφ_eq, MvPolynomial.as_sum (β_mv (MvPolynomial.X (Sum.inl i₁))), map_sum]
          refine I₂.sum_mem fun m hm ↦ ?_
          have hwt := hfi₁_hom (MvPolynomial.mem_support_iff.mp hm)
          have hdeg_mod : Finsupp.weight w m ≡ r.1.val [MOD d] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            simpa [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum,
              ZMod.natCast_zmod_val] using hwt
          have hdeg_ge2 : 2 ≤ Finsupp.weight w m := by
            by_contra hlt2
            have hlt_d : Finsupp.weight w m < d := by omega
            have hrem := Nat.ModEq.eq_of_lt_of_lt hdeg_mod hlt_d (ZMod.val_lt r.1)
            omega
          rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul, map_smul]
          refine (I₂.restrictScalars K).smul_mem _ ?_
          by_cases hcard : 2 ≤ m.support.card
          · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
            have hsplit : Finsupp.prod m (fun idx e ↦
                  (MvPolynomial.X idx :
                    MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) ^ e) =
                (MvPolynomial.X a * MvPolynomial.X b) *
                  (MvPolynomial.X a ^ (m a - 1) * MvPolynomial.X b ^ (m b - 1) *
                    ∏ idx ∈ (m.support.erase a).erase b, MvPolynomial.X idx ^ m idx) := by
              rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ ha,
                ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)]
              have hma1 : 1 ≤ m a := (Finsupp.mem_support_iff.mp ha).bot_lt
              have hmb1 : 1 ≤ m b := (Finsupp.mem_support_iff.mp hb).bot_lt
              calc MvPolynomial.X a ^ m a * (MvPolynomial.X b ^ m b *
                    ∏ idx ∈ (m.support.erase a).erase b, MvPolynomial.X idx ^ m idx)
                  = (MvPolynomial.X a * MvPolynomial.X a ^ (m a - 1)) *
                      ((MvPolynomial.X b * MvPolynomial.X b ^ (m b - 1)) *
                        ∏ idx ∈ (m.support.erase a).erase b, MvPolynomial.X idx ^ m idx) := by
                    rw [← pow_succ', Nat.sub_add_cancel hma1, ← pow_succ', Nat.sub_add_cancel hmb1]
                _ = (MvPolynomial.X a * MvPolynomial.X b) *
                      (MvPolynomial.X a ^ (m a - 1) * MvPolynomial.X b ^ (m b - 1) *
                        ∏ idx ∈ (m.support.erase a).erase b, MvPolynomial.X idx ^ m idx) := by ring
            rw [hsplit, map_mul, map_mul]
            refine Ideal.mul_mem_right _ I₂ (Submodule.mem_sup_left ?_)
            rw [sq]
            refine Ideal.mul_mem_mul ?_ ?_
            · rw [hmem_aug, AlgEquiv.apply_symm_apply]; exact MvPolynomial.coeff_zero_X a
            · rw [hmem_aug, AlgEquiv.apply_symm_apply]; exact MvPolynomial.coeff_zero_X b
          · have hcard1 : m.support.card = 1 := by
              have hne_empty : m.support.Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                rw [Finsupp.weight_apply, Finsupp.sum, hemp, Finset.sum_empty] at hdeg_ge2
                omega
              have hpos := Finset.Nonempty.card_pos hne_empty
              omega
            obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
            have ha : a ∈ m.support := ha_eq ▸ Finset.mem_singleton_self a
            have hwt_a : m a * w a = Finsupp.weight w m := by
              rw [Finsupp.weight_apply, Finsupp.sum, ha_eq, Finset.sum_singleton, smul_eq_mul]
            by_cases hma2 : 2 ≤ m a
            · have hsplit : Finsupp.prod m (fun idx e ↦
                    (MvPolynomial.X idx :
                      MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) ^ e) =
                  (MvPolynomial.X a * MvPolynomial.X a) *
                    (MvPolynomial.X a ^ (m a - 2) *
                      ∏ idx ∈ m.support.erase a, MvPolynomial.X idx ^ m idx) := by
                rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ ha]
                have hpow : (MvPolynomial.X a :
                      MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) ^ m a =
                    (MvPolynomial.X a * MvPolynomial.X a) * MvPolynomial.X a ^ (m a - 2) := by
                  calc MvPolynomial.X a ^ m a = MvPolynomial.X a ^ (2 + (m a - 2)) := by
                        rw [Nat.add_sub_of_le hma2]
                    _ = MvPolynomial.X a ^ 2 * MvPolynomial.X a ^ (m a - 2) := pow_add _ 2 _
                    _ = (MvPolynomial.X a * MvPolynomial.X a) * MvPolynomial.X a ^ (m a - 2) := by
                        rw [sq]
                rw [hpow, mul_assoc]
              rw [hsplit, map_mul, map_mul]
              refine Ideal.mul_mem_right _ I₂ (Submodule.mem_sup_left ?_)
              rw [sq]
              refine Ideal.mul_mem_mul ?_ ?_
              · rw [hmem_aug, AlgEquiv.apply_symm_apply]; exact MvPolynomial.coeff_zero_X a
              · rw [hmem_aug, AlgEquiv.apply_symm_apply]; exact MvPolynomial.coeff_zero_X a
            · have hma1 : m a = 1 := by
                have hpos := (Finsupp.mem_support_iff.mp ha).bot_lt
                omega
              rw [hma1, one_mul] at hwt_a
              have hwa2 : 2 ≤ w a := by omega
              rcases a with j | ⟨m_lie, j⟩
              · simp [w, FreeLieAlgebra.homogeneousBasisWeight_inl] at hwa2
              · have hprod_eq : Finsupp.prod m (fun idx e ↦
                      (MvPolynomial.X idx :
                        MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) ^ e) =
                    MvPolynomial.X (Sum.inr ⟨m_lie, j⟩) := by
                  rw [Finsupp.prod, ha_eq, Finset.prod_singleton, hma1, pow_one]
                rw [hprod_eq, FreePoissonAlgebra.equivMvPolynomial_symm_X]
                exact hbasis_inr_I₂ m_lie j
        have hofi₁_I₂ : FreePoissonAlgebra.of K i₁ ∈ I₂ := by
          rw [← β_alg.symm_apply_apply (FreePoissonAlgebra.of K i₁)]
          exact hβ_symm_maps_I₂ _ hβi₁_I₂
        -- Every element of `I₂` has zero coefficient at `Finsupp.single (Sum.inl i₁) 1`.
        have hI₂_lin : ∀ q ∈ I₂,
            (φ q).coeff (Finsupp.single (Sum.inl i₁) 1) = 0 := by
          intro q hq
          let linIdx : FreeLieAlgebra.HomogeneousBasisIndex K σ →₀ ℕ :=
            Finsupp.single (Sum.inl i₁) 1
          have haug_both : ∀ p ∈ aug, (φ p).coeff 0 = 0 := fun p hp ↦ (hmem_aug p).mp hp
          have haug2_both : ∀ q ∈ aug ^ 2,
              (φ q).coeff 0 = 0 ∧ (φ q).coeff linIdx = 0 := by
            intro q hq
            rw [sq] at hq
            refine Submodule.mul_induction_on hq ?_ ?_
            · intro a ha b hb
              rw [map_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
              refine ⟨Finset.sum_eq_zero fun p hp ↦ ?_, Finset.sum_eq_zero fun p hp ↦ ?_⟩
              · obtain ⟨hp10, _⟩ := hfinsupp_add_zero p.1 p.2 (Finset.mem_antidiagonal.mp hp)
                rw [hp10, haug_both a ha, zero_mul]
              · have hp_sum := Finset.mem_antidiagonal.mp hp
                by_cases hp1 : p.1 = 0
                · rw [hp1, haug_both a ha, zero_mul]
                · have hp2 : p.2 = 0 := by
                    ext l
                    rw [Finsupp.zero_apply]
                    have hl := Finsupp.ext_iff.mp hp_sum l
                    rw [Finsupp.add_apply] at hl
                    by_cases hli₁ : l = Sum.inl i₁
                    · subst hli₁
                      dsimp only [linIdx] at hl
                      rw [Finsupp.single_eq_same] at hl
                      by_cases hp1i : p.1 (Sum.inl i₁) = 0
                      · exfalso; apply hp1; ext j
                        rw [Finsupp.zero_apply]
                        by_cases hji : j = Sum.inl i₁
                        · subst hji; exact hp1i
                        · have hj := Finsupp.ext_iff.mp hp_sum j
                          rw [Finsupp.add_apply] at hj
                          dsimp only [linIdx] at hj
                          rw [Finsupp.single_apply,
                            ite_eq_right (fun h ↦ absurd h (Ne.symm hji))] at hj
                          omega
                      · omega
                    · dsimp only [linIdx] at hl
                      rw [Finsupp.single_apply,
                        ite_eq_right (fun h ↦ absurd h (Ne.symm hli₁))] at hl
                      omega
                  rw [hp2, haug_both b hb, mul_zero]
            · intro x y hx hy
              simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx.1, hy.1,
                hx.2, hy.2, add_zero, and_self]
          -- Ideal of `MvPolynomial` generated by variables `X (Sum.inr _)`
          let highIdeal : Ideal (MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) :=
            Ideal.span (Set.range fun p : Σ (m : {k : ℕ // 2 ≤ k}),
              Module.Basis.ofVectorSpaceIndex K
                (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m.1) ↦
              MvPolynomial.X (Sum.inr ⟨p.1, p.2⟩))
          have hhigh_vanish : ∀ f ∈ highIdeal,
              f.coeff 0 = 0 ∧ f.coeff linIdx = 0 := by
            intro f hf
            refine Submodule.span_induction (p := fun g _ ↦ g.coeff 0 = 0 ∧ g.coeff linIdx = 0)
              ?_ ?_ ?_ ?_ hf
            · rintro _ ⟨⟨m_lie, j⟩, rfl⟩
              refine ⟨MvPolynomial.coeff_zero_X _, ?_⟩
              rw [MvPolynomial.coeff_X]
              refine ite_eq_right fun h ↦ ?_
              have h0 := DFunLike.congr_fun h (Sum.inl i₁)
              dsimp only [linIdx] at h0
              rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp)] at h0
              exact zero_ne_one h0
            · exact ⟨rfl, rfl⟩
            · intro x y _ _ hx hy
              simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx.1, hy.1,
                hx.2, hy.2, add_zero, and_self]
            · intro c x _ hx
              rw [smul_eq_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
              refine ⟨Finset.sum_eq_zero fun p hp ↦ ?_, Finset.sum_eq_zero fun p hp ↦ ?_⟩
              · obtain ⟨_, hp2⟩ := hfinsupp_add_zero p.1 p.2 (Finset.mem_antidiagonal.mp hp)
                rw [hp2, hx.1, mul_zero]
              · have hp_sum := Finset.mem_antidiagonal.mp hp
                by_cases hp20 : p.2 = 0
                · rw [hp20, hx.1, mul_zero]
                · have hp2_lin : p.2 = linIdx := by
                    ext l
                    have hl := Finsupp.ext_iff.mp hp_sum l
                    rw [Finsupp.add_apply] at hl
                    by_cases hli₁ : l = Sum.inl i₁
                    · subst hli₁
                      dsimp only [linIdx] at hl ⊢
                      rw [Finsupp.single_eq_same] at hl ⊢
                      by_cases hp2i : p.2 (Sum.inl i₁) = 0
                      · exfalso; apply hp20; ext j
                        rw [Finsupp.zero_apply]
                        by_cases hji : j = Sum.inl i₁
                        · subst hji; exact hp2i
                        · have hj := Finsupp.ext_iff.mp hp_sum j
                          rw [Finsupp.add_apply] at hj
                          dsimp only [linIdx] at hj
                          rw [Finsupp.single_apply,
                            ite_eq_right (fun h ↦ absurd h (Ne.symm hji))] at hj
                          omega
                      · omega
                    · dsimp only [linIdx] at hl ⊢
                      rw [Finsupp.single_apply,
                        ite_eq_right (fun h ↦ absurd h (Ne.symm hli₁))] at hl ⊢
                      omega
                  rw [hp2_lin, hx.2, mul_zero]
          have hbracket_high : ∀ a b : FreePoissonAlgebra K σ,
              φ (FreePoissonAlgebra.bracket K σ a b) ∈ highIdeal := by
            let B_mv : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K →ₗ[K]
                MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K →ₗ[K]
                MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K :=
              { toFun := fun f ↦
                  { toFun := fun g ↦ φ (FreePoissonAlgebra.bracket K σ (φ.symm f) (φ.symm g))
                    map_add' := fun g₁ g₂ ↦ by simp [map_add]
                    map_smul' := fun c g ↦ by simp [map_smul] }
                map_add' := fun f₁ f₂ ↦ by ext g; simp [map_add]
                map_smul' := fun c f ↦ by ext g; simp [map_smul] }
            have hB_mv : B_mv.IsPoissonBracket := by
              have hbr := FreePoissonAlgebra.isPoissonBracket_bracket K σ
              rw [LinearMap.isPoissonBracket_iff]
              refine ⟨fun f ↦ ?_, fun f g h ↦ ?_, fun f g h ↦ ?_⟩
              · change φ (FreePoissonAlgebra.bracket K σ (φ.symm f) (φ.symm f)) = 0
                rw [hbr.apply_self, map_zero]
              · change φ (FreePoissonAlgebra.bracket K σ (φ.symm f)
                    (φ.symm (φ (FreePoissonAlgebra.bracket K σ (φ.symm g) (φ.symm h))))) +
                  φ (FreePoissonAlgebra.bracket K σ (φ.symm g)
                    (φ.symm (φ (FreePoissonAlgebra.bracket K σ (φ.symm h) (φ.symm f))))) +
                  φ (FreePoissonAlgebra.bracket K σ (φ.symm h)
                    (φ.symm (φ (FreePoissonAlgebra.bracket K σ (φ.symm f) (φ.symm g))))) = 0
                rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
                  AlgEquiv.symm_apply_apply, ← map_add, ← map_add, hbr.jacobi, map_zero]
              · change φ (FreePoissonAlgebra.bracket K σ (φ.symm f) (φ.symm (g * h))) =
                  φ (FreePoissonAlgebra.bracket K σ (φ.symm f) (φ.symm g)) * h +
                    g * φ (FreePoissonAlgebra.bracket K σ (φ.symm f) (φ.symm h))
                rw [map_mul φ.symm, hbr.leibniz_right, map_add, map_mul, map_mul,
                  AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
            have hlie_br : ∀ {m n : ℕ} {x y : FreeLieAlgebra K σ},
                x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ m →
                y ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ n →
                ⁅x, y⁆ ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (m + n) := by
              intro m n x y hx hy
              rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hx hy
              induction hx using Submodule.span_induction with
              | mem _ hu =>
                obtain ⟨u, hlen_u, rfl⟩ := hu
                induction hy using Submodule.span_induction with
                | mem _ hv =>
                  obtain ⟨v, hlen_v, rfl⟩ := hv
                  rw [← TauCeti.FreeLieAlgebra.word_mul, ← hlen_u, ← hlen_v]
                  exact TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule K (u * v)
                | zero => simp
                | add y₁ y₂ _ _ ihy₁ ihy₂ =>
                  rw [lie_add]
                  exact (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (m + n)).add_mem ihy₁ ihy₂
                | smul c y₁ _ ihy₁ =>
                  rw [lie_smul]
                  exact (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (m + n)).smul_mem c ihy₁
              | zero => simp
              | add x₁ x₂ _ _ ihx₁ ihx₂ =>
                rw [add_lie]
                exact (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (m + n)).add_mem ihx₁ ihx₂
              | smul c x₁ _ ihx₁ =>
                rw [smul_lie]
                exact (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (m + n)).smul_mem c ihx₁
            have hX_high : ∀ idx₁ idx₂ : FreeLieAlgebra.HomogeneousBasisIndex K σ,
                B_mv (MvPolynomial.X idx₁) (MvPolynomial.X idx₂) ∈ highIdeal := by
              intro idx₁ idx₂
              let b := FreeLieAlgebra.homogeneousBasis K σ
              let br_lie : FreeLieAlgebra K σ := ⁅b idx₁, b idx₂⁆
              change φ (FreePoissonAlgebra.bracket K σ
                (φ.symm (MvPolynomial.X idx₁)) (φ.symm (MvPolynomial.X idx₂))) ∈ highIdeal
              rw [FreePoissonAlgebra.equivMvPolynomial_symm_X,
                FreePoissonAlgebra.equivMvPolynomial_symm_X,
                SymmetricAlgebra.liePoissonBracket_ι_ι]
              change φ (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) br_lie) ∈ highIdeal
              have hlie_mem :
                  br_lie ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (w idx₁ + w idx₂) :=
                hlie_br
                  (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ idx₁)
                  (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ idx₂)
              have hw_ge2 : 2 ≤ w idx₁ + w idx₂ :=
                Nat.add_le_add (FreeLieAlgebra.one_le_homogeneousBasisWeight K σ idx₁)
                  (FreeLieAlgebra.one_le_homogeneousBasisWeight K σ idx₂)
              have hbr_repr : ∑ idx ∈ (b.repr br_lie).support, (b.repr br_lie idx) • b idx =
                  br_lie := by
                simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
                  b.linearCombination_repr br_lie
              have hbr_map : φ (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) br_lie) =
                  ∑ idx ∈ (b.repr br_lie).support,
                    (b.repr br_lie idx) • MvPolynomial.X idx := by
                calc φ (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) br_lie)
                  _ = φ (SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
                        (∑ idx ∈ (b.repr br_lie).support, (b.repr br_lie idx) • b idx)) := by
                      rw [hbr_repr]
                  _ = ∑ idx ∈ (b.repr br_lie).support,
                        (b.repr br_lie idx) • MvPolynomial.X idx := by
                      rw [map_sum, map_sum]
                      refine Finset.sum_congr rfl fun idx _ ↦ ?_
                      rw [map_smul, map_smul,
                        FreePoissonAlgebra.equivMvPolynomial_ι_homogeneousBasis]
              rw [hbr_map]
              refine highIdeal.sum_mem fun idx hidx ↦ ?_
              refine (highIdeal.restrictScalars K).smul_mem _ ?_
              have hwt_idx : w idx = w idx₁ + w idx₂ := by
                by_contra hne
                let decompL := (DirectSum.decomposeLinearEquiv
                  (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ)).toLinearMap
                have h0 : (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ)
                    br_lie (w idx) : FreeLieAlgebra K σ) = 0 :=
                  DirectSum.decompose_of_mem_ne _ hlie_mem (Ne.symm hne)
                have hsum_d : decompL br_lie =
                    ∑ k ∈ (b.repr br_lie).support,
                      decompL ((b.repr br_lie k) • b k) := by
                  conv_lhs => rw [← hbr_repr]
                  exact map_sum decompL _ _
                have hval : (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ)
                    br_lie (w idx) : FreeLieAlgebra K σ) =
                    ∑ k ∈ (b.repr br_lie).support with w k = w idx,
                      (b.repr br_lie k) • b k := by
                  have hval0 : (DirectSum.decompose
                      (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ)
                      br_lie (w idx) : FreeLieAlgebra K σ) =
                      ∑ k ∈ (b.repr br_lie).support,
                        (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ)
                          ((b.repr br_lie k) • b k) (w idx) : FreeLieAlgebra K σ) := by
                    change (decompL br_lie (w idx) : FreeLieAlgebra K σ) = _
                    rw [hsum_d, DirectSum.sum_apply, Submodule.coe_sum]; rfl
                  rw [hval0, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  split_ifs with hwk
                  · have hk_mem : (b.repr br_lie k) • b k ∈
                        TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (w idx) :=
                      hwk ▸ (TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (w k)).smul_mem _
                        (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ k)
                    exact DirectSum.decompose_of_mem_same _ hk_mem
                  · exact DirectSum.decompose_of_mem_ne _
                      ((TauCeti.FreeLieAlgebra.homogeneousSubmodule K σ (w k)).smul_mem _
                        (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ k)) hwk
                rw [h0] at hval
                have hc0 := linearIndependent_iff'.mp b.linearIndependent
                  ((b.repr br_lie).support.filter (fun k ↦ w k = w idx))
                  (fun k ↦ b.repr br_lie k)
                  hval.symm idx (Finset.mem_filter.mpr ⟨hidx, rfl⟩)
                exact Finsupp.mem_support_iff.mp hidx hc0
              rcases idx with j | ⟨m_lie, j⟩
              · dsimp only [w] at hw_ge2 hwt_idx
                simp [FreeLieAlgebra.homogeneousBasisWeight_inl] at hwt_idx
                omega
              · exact Ideal.subset_span ⟨⟨m_lie, j⟩, rfl⟩
            have hfg_high : ∀ f g : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K,
                B_mv f g ∈ highIdeal := by
              intro f g
              induction f using MvPolynomial.induction_on' with
              | add f₁ f₂ hf₁ hf₂ =>
                rw [map_add, LinearMap.add_apply]; exact highIdeal.add_mem hf₁ hf₂
              | monomial m₁ c₁ =>
                induction g using MvPolynomial.induction_on' with
                | add g₁ g₂ hg₁ hg₂ =>
                  rw [map_add]; exact highIdeal.add_mem hg₁ hg₂
                | monomial m₂ c₂ =>
                  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
                    ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
                    map_smul, map_smul, LinearMap.smul_apply]
                  refine (highIdeal.restrictScalars K).smul_mem _
                    ((highIdeal.restrictScalars K).smul_mem _ ?_)
                  have hprod_right : ∀ (f' : MvPolynomial
                        (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) (s : Finset _)
                      (e : FreeLieAlgebra.HomogeneousBasisIndex K σ → ℕ),
                      (∀ idx ∈ s, B_mv f' (MvPolynomial.X idx) ∈ highIdeal) →
                      B_mv f' (∏ idx ∈ s, MvPolynomial.X idx ^ e idx) ∈ highIdeal := by
                    intro f' s e hstep
                    induction s using Finset.induction_on with
                    | empty => simp [bracket_one_right hB_mv]
                    | insert idx s hidx ih =>
                      have hpow_step : ∀ k : ℕ, B_mv f' (MvPolynomial.X idx ^ k) ∈ highIdeal := by
                        intro k
                        induction k with
                        | zero => simp [bracket_one_right hB_mv]
                        | succ k ihk =>
                          rw [pow_succ', hB_mv.leibniz_right]
                          exact highIdeal.add_mem
                            (Ideal.mul_mem_right _ highIdeal
                              (hstep idx (Finset.mem_insert_self idx s)))
                            (Ideal.mul_mem_left highIdeal _ ihk)
                      rw [Finset.prod_insert hidx, hB_mv.leibniz_right]
                      exact highIdeal.add_mem
                        (Ideal.mul_mem_right _ highIdeal (hpow_step (e idx)))
                        (Ideal.mul_mem_left highIdeal _
                          (ih fun idx' hidx' ↦ hstep idx' (Finset.mem_insert_of_mem hidx')))
                  refine hprod_right _ _ _ fun idx₂ _ ↦ ?_
                  have hprod_left : ∀ (s : Finset _)
                      (e : FreeLieAlgebra.HomogeneousBasisIndex K σ → ℕ),
                      (∀ idx ∈ s, B_mv (MvPolynomial.X idx) (MvPolynomial.X idx₂) ∈ highIdeal) →
                      B_mv (∏ idx ∈ s, MvPolynomial.X idx ^ e idx) (MvPolynomial.X idx₂) ∈
                        highIdeal := by
                    intro s e hstep
                    induction s using Finset.induction_on with
                    | empty => simp [bracket_one_left hB_mv]
                    | insert idx s hidx ih =>
                      have hpow_step : ∀ k : ℕ,
                          B_mv (MvPolynomial.X idx ^ k) (MvPolynomial.X idx₂) ∈ highIdeal := by
                        intro k
                        induction k with
                        | zero => simp [bracket_one_left hB_mv]
                        | succ k ihk =>
                          rw [pow_succ', hB_mv.leibniz_left]
                          exact highIdeal.add_mem
                            (Ideal.mul_mem_left highIdeal _ ihk)
                            (Ideal.mul_mem_right _ highIdeal
                              (hstep idx (Finset.mem_insert_self idx s)))
                      rw [Finset.prod_insert hidx, hB_mv.leibniz_left]
                      exact highIdeal.add_mem
                        (Ideal.mul_mem_left highIdeal _
                          (ih fun idx' hidx' ↦ hstep idx' (Finset.mem_insert_of_mem hidx')))
                        (Ideal.mul_mem_right _ highIdeal (hpow_step (e idx)))
                  exact hprod_left _ _ fun idx₁ _ ↦ hX_high idx₁ idx₂
            intro a b
            have h := hfg_high (φ a) (φ b)
            dsimp only [B_mv, LinearMap.coe_mk, AddHom.coe_mk] at h
            rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h
          rcases Submodule.mem_sup.mp hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
          rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, (haug2_both q₁ hq₁).2,
            zero_add]
          have hq₂_high : φ q₂ ∈ highIdeal := by
            refine Submodule.span_induction (p := fun g _ ↦ φ g ∈ highIdeal) ?_ ?_ ?_ ?_ hq₂
            · rintro _ ⟨a, b, _, _, rfl⟩
              exact hbracket_high a b
            · simp
            · intro x y _ _ hx hy
              rw [map_add]
              exact highIdeal.add_mem hx hy
            · intro c x _ hx
              rw [smul_eq_mul, map_mul]
              exact Ideal.mul_mem_left highIdeal (φ c) hx
          exact (hhigh_vanish (φ q₂) hq₂_high).2
        have h10 := hI₂_lin (FreePoissonAlgebra.of K i₁) hofi₁_I₂
        rw [FreePoissonAlgebra.equivMvPolynomial_of, MvPolynomial.coeff_X] at h10
        exact one_ne_zero (ite_eq_left rfl ▸ h10)
      exact hcontra

/-- **Theorem 1** of `arXiv:2307.07823v1`: over a field `K` closed under taking all
`d`-th roots with `(d : K) ≠ 0`, when `1 ≤ d` and `[Nontrivial σ]` (`n ≥ 2`), every Poisson
`K`-algebra automorphism `α` of the `d`-th Veronese subalgebra `P_0` is induced by a `d`-graded
Poisson `K`-algebra automorphism `β` of `FreePoissonAlgebra K σ`. -/
theorem exists_modGraded_poissonAlgEquiv_veronese_extension {K σ : Type*} [Field K]
    {d : ℕ} (hd : 1 ≤ d) (hd0 : (d : K) ≠ 0)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c) [Nontrivial σ]
    (α : poissonVeroneseAutSubgroup K σ d) :
    ∃ β : modGradedPoissonAlgEquivSubgroup K σ d,
      poissonVeroneseRestrictHom K σ d β = α := by
  classical
  let w := FreeLieAlgebra.homogeneousBasisWeight K σ
  let φ := FreePoissonAlgebra.equivMvPolynomial K σ
  let φ₀ := FreePoissonAlgebra.veroneseEquivMvPolynomial K σ d
  let α_mv : weightedVeroneseSubalgebra K w d ≃ₐ[K] weightedVeroneseSubalgebra K w d :=
    φ₀.symm.trans (α.1.trans φ₀)
  obtain ⟨i₁, i₂, hi_ne⟩ := exists_pair_ne σ
  obtain ⟨β_mv, r, hβ_mv_gr, hβ_mv_res⟩ :=
    exists_weightedVeronese_algEquiv_extension w hd hroot
      (Sum.inl_injective.ne hi_ne)
      (FreeLieAlgebra.homogeneousBasisWeight_inl K σ i₁)
      (FreeLieAlgebra.homogeneousBasisWeight_inl K σ i₂) α_mv
  let β_alg : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ :=
    φ.trans (β_mv.trans φ.symm)
  have hβ_restrict : ∀ a : GradedAlgebra.veroneseSubalgebra
      (FreePoissonAlgebra.homogeneousSubmodule K σ) d, β_alg a.1 = (α.1 a).1 := by
    intro a
    apply φ.injective
    have hβ_apply : φ (β_alg a.1) = β_mv (φ a.1) := by
      simp only [β_alg, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    rw [hβ_apply]
    have h : β_mv (φ₀ a).1 = (α_mv (φ₀ a)).1 := hβ_mv_res (φ₀ a)
    dsimp only [φ₀, α_mv, φ, AlgEquiv.trans_apply] at h ⊢
    rw [AlgEquiv.symm_apply_apply,
      FreePoissonAlgebra.coe_veroneseEquivMvPolynomial_apply K σ d a] at h
    exact h.trans (FreePoissonAlgebra.coe_veroneseEquivMvPolynomial_apply K σ d (α.1 a))
  have hβ_poisson : IsPoissonAlgEquiv K σ β_alg :=
    isPoissonAlgEquiv_of_veronese_restrict hd0 α β_alg hβ_restrict
  have hr1 : r = 1 :=
    units_twist_eq_one_of_isPoissonAlgEquiv hd β_mv r hβ_mv_gr hβ_poisson
  have hβ_graded : IsModGradedPoissonAlgEquiv K σ d β_alg := by
    refine ⟨hβ_poisson, fun i ↦ ?_⟩
    rw [← FreePoissonAlgebra.equivMvPolynomial_mem_weightedModSubmodule_iff K σ d 1]
    have hX_mem : MvPolynomial.X (Sum.inl i) ∈ weightedModSubmodule K w d (1 : ZMod d) := by
      have h : (MvPolynomial.X (Sum.inl i) :
          MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K).IsWeightedHomogeneous
          (fun idx ↦ (w idx : ZMod d)) (w (Sum.inl i) : ZMod d) :=
        MvPolynomial.isWeightedHomogeneous_X K (fun idx ↦ (w idx : ZMod d)) (Sum.inl i)
      dsimp only [w] at h
      rwa [FreeLieAlgebra.homogeneousBasisWeight_inl, Nat.cast_one] at h
    have h := hβ_mv_gr (1 : ZMod d) (MvPolynomial.X (Sum.inl i)) hX_mem
    rw [hr1, Units.val_one, one_mul] at h
    have hβ_of : φ (β_alg (FreePoissonAlgebra.of K i)) = β_mv (MvPolynomial.X (Sum.inl i)) := by
      simp only [β_alg, φ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
        FreePoissonAlgebra.equivMvPolynomial_of]
    rw [hβ_of]
    exact h
  refine ⟨⟨β_alg, hβ_graded⟩, Subtype.ext (AlgEquiv.ext fun a ↦ Subtype.ext ?_)⟩
  rw [coe_poissonVeroneseRestrictHom_apply]
  exact hβ_restrict a

/-- Concrete `n`-variable specialization of Theorem 1 for
`P⟨x_1, ..., x_n⟩` (`σ = Fin n`) with `2 ≤ n` and `2 ≤ d`. -/
theorem exists_modGraded_poissonAlgEquiv_veronese_extension_fin {K : Type*} [Field K]
    {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d) (hd0 : (d : K) ≠ 0)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c)
    (α : poissonVeroneseAutSubgroup K (Fin n) d) :
    ∃ β : modGradedPoissonAlgEquivSubgroup K (Fin n) d,
      poissonVeroneseRestrictHom K (Fin n) d β = α := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact exists_modGraded_poissonAlgEquiv_veronese_extension (by omega : 1 ≤ d) hd0 hroot α

/-- The image of `poissonScalarAutHom K σ d` is normal in
`modGradedPoissonAlgEquivSubgroup K σ d`. -/
instance normal_range_poissonScalarAutHom (K σ : Type*) [Field K] (d : ℕ) :
    (poissonScalarAutHom K σ d).range.Normal where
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
    have hscale_word : ∀ w : FreeMagma σ,
        poissonScalarAlgEquiv K σ d u
            (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (TauCeti.FreeLieAlgebra.word K w)) =
          u.1.1 ^ w.length •
            SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (TauCeti.FreeLieAlgebra.word K w) := by
      intro w
      induction w with
      | ih1 i =>
        rw [TauCeti.FreeLieAlgebra.word_of, ← FreePoissonAlgebra.of_def, FreeMagma.length.eq_def,
          pow_one, poissonScalarAlgEquiv_of]
      | ih2 w₁ w₂ ih₁ ih₂ =>
        rw [TauCeti.FreeLieAlgebra.word_mul, ← SymmetricAlgebra.liePoissonBracket_ι_ι]
        change poissonScalarAlgEquiv K σ d u (FreePoissonAlgebra.bracket K σ _ _) =
          u.1.1 ^ (w₁.length + w₂.length) • _
        rw [(isPoissonAlgEquiv_iff K σ _).mp
          (poissonScalarAlgEquiv_isModGraded K σ d u).1, ih₁, ih₂,
          map_smul, map_smul, LinearMap.smul_apply, smul_smul, pow_add,
          mul_comm (u.1.1 ^ w₁.length)]
    have hscale_hom : ∀ (k : ℕ) (y : FreePoissonAlgebra K σ),
        y ∈ FreePoissonAlgebra.homogeneousSubmodule K σ k →
        poissonScalarAlgEquiv K σ d u y = u.1.1 ^ k • y := by
      intro k y hy
      rw [FreePoissonAlgebra.homogeneousSubmodule_def] at hy
      induction hy using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨l, hl, rfl⟩ := hq
        rw [← hl]
        induction l generalizing k with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons, pow_add]
          rw [hscale_word w, ih _ rfl, smul_mul_smul_comm]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, smul_add, ha, hb]
      | smul c a _ ha => rw [map_smul, ha, smul_comm]
    have hscale_mod1 : ∀ x ∈ FreePoissonAlgebra.modSubmodule K σ d 1,
        poissonScalarAlgEquiv K σ d u x = u.1.1 • x := by
      intro x hx
      refine TauCeti.coarsenGrading_induction hx
        (fun k hk y hy ↦ ?_) (by simp) fun a b ha hb ↦ by rw [map_add, smul_add, ha, hb]
      have hk' : (k : ZMod d) = 1 := by simpa only [Nat.coe_castAddMonoidHom] using hk
      rw [hscale_hom k y hy, hpow_u k hk']
    have hcomm : g.1.toAlgHom.comp (poissonScalarAlgEquiv K σ d u).toAlgHom =
        (poissonScalarAlgEquiv K σ d u).toAlgHom.comp g.1.toAlgHom := by
      refine FreePoissonAlgebra.poissonAlgHom_ext
        (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
        (g.2.1.comp (poissonScalarAlgEquiv_isModGraded K σ d u).1)
        ((poissonScalarAlgEquiv_isModGraded K σ d u).1.comp g.2.1) fun i ↦ ?_
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
        poissonScalarAlgEquiv_of, map_smul, hscale_mod1 _ (g.2.2 i)]
    have hcomm_p := AlgHom.congr_fun hcomm (g.1.symm p)
    have hinv_p : (g⁻¹).1 p = g.1.symm p := rfl
    change poissonScalarAlgEquiv K σ d u p = g.1 (poissonScalarAlgEquiv K σ d u ((g⁻¹).1 p))
    rw [hinv_p]
    simpa only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply] using hcomm_p.symm

/-- **Corollary 1** of `arXiv:2307.07823v1`: over a field `K` closed under taking
all `d`-th roots with `(d : K) ≠ 0`, when `1 ≤ d` and `[Nontrivial σ]` (`n ≥ 2`), the Poisson
automorphism group `\mathrm{Aut}\,P_0` is canonically isomorphic to the quotient
`\mathrm{Aut}_d P / E`. -/
noncomputable def veronesePoissonAlgEquivQuotientEquiv (K σ : Type*) [Field K]
    {d : ℕ} (hd : 1 ≤ d) (hd0 : (d : K) ≠ 0)
    (hroot : ∀ c : K, ∃ r : K, r ^ d = c) [Nontrivial σ] :
    poissonVeroneseAutSubgroup K σ d ≃*
      modGradedPoissonAlgEquivSubgroup K σ d ⧸ (poissonScalarAutHom K σ d).range := by
  have hker : (poissonVeroneseRestrictHom K σ d).ker = (poissonScalarAutHom K σ d).range :=
    ker_poissonVeroneseRestrictHom_eq_range K σ hd
  have hsurj : Function.Surjective (poissonVeroneseRestrictHom K σ d) :=
    exists_modGraded_poissonAlgEquiv_veronese_extension hd hd0 hroot
  exact ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (poissonVeroneseRestrictHom K σ d) hsurj)).symm

end Papers.arxiv_2307_07823
