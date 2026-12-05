module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_12771.SigmaVariety

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Affine Line $\Sigma_3 \cong \mathbb{A}^1_k$

This module formalizes Section 2.3 ("$\Sigma_3$ is a line") of Riccardo Camerlo and Carla
Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`, lines 693–738).

## Main declarations

- **Coordinate algebra $\Gamma(\Sigma_3) \simeq_k k[T]$**: `sigmaFinThreeCoord`,
  `aeval_sigmaFinThreeCoord_surjective`, `aeval_sigmaFinThreeCoord_injective`,
  `gammaSigmaFinThreeAlgEquiv`.
- **Affine line Zariski topology and homeomorphism $\Sigma_3 \simeqₜ \mathbb{A}^1_k$**:
  `affineLineZariskiTopology`, `affineLineZariskiTopology_eq_cofinite`,
  `evalGammaSigmaFin_sigmaFinThreeCoord_surjective`,
  `evalGammaSigmaFin_sigmaFinThreeCoord_injective`, `sigmaFinThreeEquiv`,
  `isClosed_preimage_sigmaFinThreeEquiv_iff`, `continuous_sigmaFinThreeEquiv`,
  `continuous_sigmaFinThreeEquiv_symm`, `sigmaFinThreeHomeomorph`,
  `continuous_sigmaFinThreeEquiv_cofinite`, `continuous_sigmaFinThreeEquiv_cofinite_symm`,
  `sigmaFinThreeHomeomorphCofinite`, `evalGammaSigmaFin_eq_eval_gammaSigmaFinThreeAlgEquiv`.

## Source correspondence

- `\label{170920221621}`, `\label{linethree}` (lines 693–738):
  `sigmaFinThreeCoord`, `aeval_sigmaFinThreeCoord_surjective`,
  `aeval_sigmaFinThreeCoord_injective`, `gammaSigmaFinThreeAlgEquiv`,
  `affineLineZariskiTopology`, `affineLineZariskiTopology_eq_cofinite`,
  `evalGammaSigmaFin_sigmaFinThreeCoord_surjective`,
  `evalGammaSigmaFin_sigmaFinThreeCoord_injective`, `sigmaFinThreeEquiv`,
  `isClosed_preimage_sigmaFinThreeEquiv_iff`, `sigmaFinThreeHomeomorph`,
  `sigmaFinThreeHomeomorphCofinite`, `evalGammaSigmaFin_eq_eval_gammaSigmaFinThreeAlgEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Set TopologicalSpace

/-! ### $\Sigma_3$ is isomorphic to an affine line (Section 2.3, Theorem `\label{linethree}`) -/

section SigmaThreeIsLine

/-- The generator $u = W_3^2 / f_3 \in \Gamma(\Sigma_3)$ of the coordinate algebra of $\Sigma_3$. -/
noncomputable def sigmaFinThreeCoord (k : Type*) [Field k] [CharZero k] : GammaSigmaFin k 3 :=
  ⟨mkGammaDfn (MvPolynomial.centeredPsum (Fin 3) k 3 ^ 2) 1, by
    rw [mkGammaDfn_mem_gammaSigmaFin_iff]
    exact ⟨(MvPolynomial.symmetricSubalgebra (Fin 3) k).pow_mem
        (MvPolynomial.isSymmetric_centeredPsum 3) 2,
      (MvPolynomial.isHomogeneous_centeredPsum 3).pow 2,
      (MvPolynomial.isTranslationInvariant_centeredPsum 3).pow 2⟩⟩

theorem sigmaFinThreeCoord_def (k : Type*) [Field k] [CharZero k] :
    (sigmaFinThreeCoord k).1 = mkGammaDfn (MvPolynomial.centeredPsum (Fin 3) k 3 ^ 2) 1 := rfl
@[simp, grind =] theorem coe_sigmaFinThreeCoord {k : Type*} [Field k] [CharZero k] :
    ((sigmaFinThreeCoord k : GammaSigmaFin k 3) : GammaDfn k 3) =
      mkGammaDfn (MvPolynomial.centeredPsum (Fin 3) k 3 ^ 2) 1 := rfl

private theorem centeredPsum_two_cube_eq {k : Type*} [Field k] [CharZero k] :
    (MvPolynomial.centeredPsum (Fin 3) k 2) ^ 3 =
      (6 : k) • (MvPolynomial.centeredPsum (Fin 3) k 3) ^ 2 -
        (2 : k) • MvPolynomial.diffProdPoly 3 k := by
  have hf3 := MvPolynomial.diffProdPoly_fin_three_eq (k := k)
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul] at hf3
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, hf3]
  have hc1 : (MvPolynomial.C (2 : k) : MvPolynomial (Fin 3) k) * MvPolynomial.C (-(2 : k)⁻¹) =
      -1 := by
    rw [← MvPolynomial.C_mul, mul_neg, mul_inv_cancel₀ two_ne_zero, map_neg, map_one]
  have hc6 : (MvPolynomial.C (2 : k) : MvPolynomial (Fin 3) k) * MvPolynomial.C 3 =
      MvPolynomial.C 6 := by rw [← MvPolynomial.C_mul]; congr 1; norm_num
  calc
    (MvPolynomial.centeredPsum (Fin 3) k 2) ^ 3
        = MvPolynomial.C 6 * (MvPolynomial.centeredPsum (Fin 3) k 3) ^ 2 -
            ((-1) * (MvPolynomial.centeredPsum (Fin 3) k 2) ^ 3 +
              MvPolynomial.C 6 * (MvPolynomial.centeredPsum (Fin 3) k 3) ^ 2) := by ring
    _ = MvPolynomial.C 6 * (MvPolynomial.centeredPsum (Fin 3) k 3) ^ 2 -
          (MvPolynomial.C 2 * MvPolynomial.C (-(2 : k)⁻¹) *
              (MvPolynomial.centeredPsum (Fin 3) k 2) ^ 3 +
            MvPolynomial.C 2 * MvPolynomial.C 3 *
              (MvPolynomial.centeredPsum (Fin 3) k 3) ^ 2) := by rw [hc1, hc6]
    _ = MvPolynomial.C 6 * (MvPolynomial.centeredPsum (Fin 3) k 3) ^ 2 -
          MvPolynomial.C 2 *
            (MvPolynomial.C (-(2 : k)⁻¹) * (MvPolynomial.centeredPsum (Fin 3) k 2) ^ 3 +
              MvPolynomial.C 3 * (MvPolynomial.centeredPsum (Fin 3) k 3) ^ 2) := by ring

private theorem mkGammaDfn_centeredPsum_two_cube {k : Type*} [Field k] [CharZero k] :
    mkGammaDfn (MvPolynomial.centeredPsum (Fin 3) k 2 ^ 3) 1 =
      (6 : k) • (sigmaFinThreeCoord k).1 - algebraMap k (GammaDfn k 3) 2 := by
  rw [centeredPsum_two_cube_eq, sub_eq_add_neg, mkGammaDfn_add, ← neg_smul,
    mkGammaDfn_smul, mkGammaDfn_smul, coe_sigmaFinThreeCoord]
  have hf1 : mkGammaDfn (MvPolynomial.diffProdPoly 3 k) 1 = 1 := by
    rw [mkGammaDfn_def, pow_one, IsLocalization.Away.mul_invSelf]
  rw [hf1, ← Algebra.algebraMap_eq_smul_one, map_neg, ← sub_eq_add_neg]

/-- `Polynomial.aeval (sigmaFinThreeCoord k)` is surjective onto `GammaSigmaFin k 3`. -/
theorem aeval_sigmaFinThreeCoord_surjective (k : Type*) [Field k] [CharZero k] :
    Function.Surjective
      (Polynomial.aeval (sigmaFinThreeCoord k) : Polynomial k →ₐ[k] GammaSigmaFin k 3) := by
  intro F
  obtain ⟨g, r, hg_sym, hg_hom, hg_trans, hFg⟩ := mem_gammaSigmaFin_iff_exists.mp F.2
  have hg_mem : g ∈ MvPolynomial.symmTranslationInvariantHomogeneousSubmodule (Fin 3) k (6 * r) :=
    (MvPolynomial.mem_symmTranslationInvariantHomogeneousSubmodule (Fin 3) k (6 * r) g).mpr
      ⟨hg_sym, hg_hom, hg_trans⟩
  let u : GammaSigmaFin k 3 := sigmaFinThreeCoord k
  let R_u : Subalgebra k (GammaSigmaFin k 3) := (Polynomial.aeval u).range
  have hspan := MvPolynomial.top_le_span_centeredPsumMonomial (σ := Fin 3) (R := k) (6 * r)
    (Submodule.mem_top : (⟨g, hg_mem⟩ :
      MvPolynomial.symmTranslationInvariantHomogeneousSubmodule (Fin 3) k (6 * r)) ∈ ⊤)
  have hmon_in : ∀ p : MvPolynomial.symmTranslationInvariantHomogeneousSubmodule (Fin 3) k (6 * r),
      p ∈ Submodule.span k (Set.range
        (fun e : MvPolynomial.centeredExponents (Fintype.card (Fin 3)) (6 * r) ↦
          (⟨MvPolynomial.centeredPsumMonomial (σ := Fin 3) (R := k) e.1,
            MvPolynomial.centeredPsumMonomial_mem_symmTranslationInvariantHomogeneousSubmodule e⟩ :
            MvPolynomial.symmTranslationInvariantHomogeneousSubmodule (Fin 3) k (6 * r)))) →
      ∃ H : GammaSigmaFin k 3, H ∈ R_u ∧ H.1 = mkGammaDfn p.1 r := fun p hp ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) ?_ ?_ ?_ hp
    · obtain ⟨e, rfl⟩ := hx
      let e' : Fin 2 → ℕ := e.1
      have he : ∑ i : Fin 2, ((i : ℕ) + 2) * e' i = 6 * r :=
        MvPolynomial.mem_centeredExponents_iff.mp e.2
      rw [Fin.sum_univ_two] at he
      change 2 * e' 0 + 3 * e' 1 = 6 * r at he
      let j : ℕ := e' 1 / 2
      have hj_le : j ≤ r := by omega
      have he1 : e' 1 = 2 * j := by omega
      have he0 : e' 0 = 3 * (r - j) := by omega
      have hmon_eq : MvPolynomial.centeredPsumMonomial (σ := Fin 3) (R := k) e.1 =
          (MvPolynomial.centeredPsum (Fin 3) k 2 ^ 3) ^ (r - j) *
            (MvPolynomial.centeredPsum (Fin 3) k 3 ^ 2) ^ j := by
        rw [MvPolynomial.centeredPsumMonomial_def]
        change (∏ i : Fin 2, MvPolynomial.centeredPsum (Fin 3) k ((i : ℕ) + 2) ^ e' i) = _
        rw [Fin.prod_univ_two]
        change MvPolynomial.centeredPsum (Fin 3) k 2 ^ e' 0 *
            MvPolynomial.centeredPsum (Fin 3) k 3 ^ e' 1 = _
        rw [he0, he1, pow_mul, pow_mul]
      let u₂ : GammaSigmaFin k 3 := (6 : k) • u - algebraMap k (GammaSigmaFin k 3) 2
      have hu_mem : u ∈ R_u := ⟨Polynomial.X, Polynomial.aeval_X u⟩
      have hu₂_mem : u₂ ∈ R_u := R_u.sub_mem (R_u.smul_mem hu_mem 6) (R_u.algebraMap_mem 2)
      refine ⟨u₂ ^ (r - j) * u ^ j, R_u.mul_mem (R_u.pow_mem hu₂_mem _) (R_u.pow_mem hu_mem _), ?_⟩
      have hmk_eq : mkGammaDfn (MvPolynomial.centeredPsumMonomial (σ := Fin 3) (R := k) e.1) r =
          (mkGammaDfn (MvPolynomial.centeredPsum (Fin 3) k 2 ^ 3) 1) ^ (r - j) *
            (mkGammaDfn (MvPolynomial.centeredPsum (Fin 3) k 3 ^ 2) 1) ^ j := by
        rw [hmon_eq, mkGammaDfn_pow, mkGammaDfn_pow, one_mul, one_mul, ← mkGammaDfn_mul,
          Nat.sub_add_cancel hj_le]
      rw [hmk_eq, mkGammaDfn_centeredPsum_two_cube]; rfl
    · exact ⟨0, R_u.zero_mem, (mkGammaDfn_zero_left r).symm⟩
    · rintro x y _ _ ⟨Hx, hHx, hHx_eq⟩ ⟨Hy, hHy, hHy_eq⟩
      refine ⟨Hx + Hy, R_u.add_mem hHx hHy, ?_⟩
      change Hx.1 + Hy.1 = mkGammaDfn (x.1 + y.1) r; rw [hHx_eq, hHy_eq, mkGammaDfn_add]
    · rintro c x _ ⟨Hx, hHx, hHx_eq⟩
      refine ⟨c • Hx, R_u.smul_mem hHx c, ?_⟩
      change c • Hx.1 = mkGammaDfn (c • x.1) r; rw [hHx_eq, mkGammaDfn_smul]
  obtain ⟨H, hH_mem, hH_eq⟩ := hmon_in ⟨g, hg_mem⟩ hspan
  exact Subtype.ext (hH_eq.trans hFg.symm) ▸ hH_mem

private theorem aeval_pow_three_two_injective (k : Type*) [Field k] :
    Function.Injective
      (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) ^ 3, MvPolynomial.X (1 : Fin 2) ^ 2] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) := by
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 2]
  let idxMap : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) :=
    fun m ↦ Finsupp.single 0 (3 * m 0) + Finsupp.single 1 (2 * m 1)
  have hidx_inj : Function.Injective idxMap := fun m₁ m₂ hm ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hm
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hm
    have hs10 : (Finsupp.single (1 : Fin 2) (2 * m₁ 1)) 0 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    have hs20 : (Finsupp.single (1 : Fin 2) (2 * m₂ 1)) 0 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    have hs11 : (Finsupp.single (0 : Fin 2) (3 * m₁ 0)) 1 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    have hs21 : (Finsupp.single (0 : Fin 2) (3 * m₂ 0)) 1 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    simp only [idxMap, Finsupp.add_apply, Finsupp.single_eq_same, hs10, hs20, add_zero] at h0
    simp only [idxMap, Finsupp.add_apply, Finsupp.single_eq_same, hs11, hs21, zero_add] at h1
    ext i; fin_cases i
    · change m₁ 0 = m₂ 0; omega
    · change m₁ 1 = m₂ 1; omega
  have hmon : ∀ (m : Fin 2 →₀ ℕ) (c : k),
      ψ (MvPolynomial.monomial m c) = MvPolynomial.monomial (idxMap m) c := fun m c ↦ by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, one_mul, mul_one]
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hp_sum : ψ p = ∑ m ∈ p.support, MvPolynomial.monomial (idxMap m) (p.coeff m) := by
    conv_lhs => rw [p.as_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ hmon m (p.coeff m)
  rw [hp_sum] at hp
  ext m; change p.coeff m = 0
  by_cases hm : m ∈ p.support
  · have hc := congrArg (fun q : MvPolynomial (Fin 2) k ↦ q.coeff (idxMap m)) hp
    rw [MvPolynomial.coeff_sum] at hc
    change (∑ x ∈ p.support, (MvPolynomial.monomial (idxMap x) (p.coeff x)).coeff (idxMap m)) = 0
      at hc
    rw [Finset.sum_eq_single m] at hc
    · simpa only [MvPolynomial.coeff_monomial, ite_true] using hc
    · intro b _ hbm
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun heq ↦ hbm (hidx_inj heq))]
    · exact fun hnot ↦ (hnot hm).elim
  · exact Finsupp.notMem_support_iff.mp hm

/-- `Polynomial.aeval (sigmaFinThreeCoord k)` is injective: $u = W_3^2 / f_3$ is transcendental
over `k` inside `GammaSigmaFin k 3`. -/
theorem aeval_sigmaFinThreeCoord_injective (k : Type*) [Field k] [CharZero k] :
    Function.Injective
      (Polynomial.aeval (sigmaFinThreeCoord k) : Polynomial k →ₐ[k] GammaSigmaFin k 3) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  let d : ℕ := P.natDegree
  let W₂ : MvPolynomial (Fin 3) k := MvPolynomial.centeredPsum (Fin 3) k 2
  let W₃ : MvPolynomial (Fin 3) k := MvPolynomial.centeredPsum (Fin 3) k 3
  let f₃ : MvPolynomial (Fin 3) k := MvPolynomial.diffProdPoly 3 k
  have hu_val : (Polynomial.aeval (sigmaFinThreeCoord k).1 P : GammaDfn k 3) = 0 := by
    have hcomp : (GammaSigmaFin k 3).val.comp (Polynomial.aeval (sigmaFinThreeCoord k)) =
        Polynomial.aeval (sigmaFinThreeCoord k).1 := by ext; simp
    exact (AlgHom.congr_fun hcomp P).symm.trans (congrArg Subtype.val hP)
  have hmul : Polynomial.aeval (sigmaFinThreeCoord k).1 P *
      algebraMap (MvPolynomial (Fin 3) k) (GammaDfn k 3) (f₃ ^ d) = 0 := by rw [hu_val, zero_mul]
  have hP_sum : P = ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
    P.as_sum_range_C_mul_X_pow
  conv_lhs at hmul => rw [hP_sum]
  rw [map_sum, Finset.sum_mul] at hmul
  have hterm : ∀ j ∈ Finset.range (d + 1),
      Polynomial.aeval (sigmaFinThreeCoord k).1 (Polynomial.C (P.coeff j) * Polynomial.X ^ j) *
        algebraMap (MvPolynomial (Fin 3) k) (GammaDfn k 3) (f₃ ^ d) =
        algebraMap (MvPolynomial (Fin 3) k) (GammaDfn k 3)
          (MvPolynomial.C (P.coeff j) * ((W₃ ^ 2) ^ j * f₃ ^ (d - j))) := fun j hj ↦ by
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfd : f₃ ^ d = f₃ ^ j * f₃ ^ (d - j) := by rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 3) k) (GammaDfn k 3),
      MvPolynomial.algebraMap_eq, coe_sigmaFinThreeCoord, mkGammaDfn_pow, one_mul, hfd,
      map_mul, mul_assoc, ← mul_assoc (mkGammaDfn _ _), mkGammaDfn_mul_algebraMap_pow,
      ← map_mul, ← map_mul]
  rw [Finset.sum_congr rfl hterm, ← map_sum] at hmul
  have hpoly3 : (∑ j ∈ Finset.range (d + 1),
      MvPolynomial.C (P.coeff j) * ((W₃ ^ 2) ^ j * f₃ ^ (d - j))) = 0 :=
    algebraMap_gammaDfn_injective k 3 (hmul.trans (map_zero _).symm)
  let R : MvPolynomial (Fin 2) k :=
    ∑ j ∈ Finset.range (d + 1), MvPolynomial.C (P.coeff j) * (MvPolynomial.X 1 ^ j *
      (MvPolynomial.C (-(2 : k)⁻¹) * MvPolynomial.X 0 + MvPolynomial.C 3 * MvPolynomial.X 1) ^
        (d - j))
  let Φ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ MvPolynomial.centeredPsum (Fin 3) k ((i : ℕ) + 2))
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 2]
  have hΦ_inj : Function.Injective Φ :=
    algebraicIndependent_iff_injective_aeval.mp
      (MvPolynomial.algebraicIndependent_centeredPsum (σ := Fin 3) (R := k))
  have hΦψ_R : Φ (ψ R) = 0 := by
    have hcomp : (Φ.comp ψ) R = ∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C (P.coeff j) * ((W₃ ^ 2) ^ j * f₃ ^ (d - j)) := by
      simp only [R, map_sum, map_mul, map_pow, map_add, AlgHom.comp_apply, MvPolynomial.aeval_C,
        ψ, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, MvPolynomial.algebraMap_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw2 : Φ (MvPolynomial.X 0) = W₂ := MvPolynomial.aeval_X _ 0
      have hw3 : Φ (MvPolynomial.X 1) = W₃ := MvPolynomial.aeval_X _ 1
      have hΦC : ∀ c : k, Φ (MvPolynomial.C c) = MvPolynomial.C c :=
        fun c ↦ MvPolynomial.aeval_C _ c
      have hf3_eq : MvPolynomial.C (-(2 : k)⁻¹) * W₂ ^ 3 + MvPolynomial.C 3 * W₃ ^ 2 = f₃ := by
        simpa only [MvPolynomial.smul_eq_C_mul] using
          (MvPolynomial.diffProdPoly_fin_three_eq (k := k)).symm
      rw [hΦC, hΦC, hΦC, hw2, hw3, hf3_eq]
    exact hcomp.trans hpoly3
  have hR0 : R = 0 := aeval_pow_three_two_injective k (hΦ_inj (hΦψ_R.trans (map_zero Φ).symm))
  let evLine : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval ![Polynomial.C 6 * Polynomial.X - Polynomial.C 2, Polynomial.X]
  have hev_lin : evLine (MvPolynomial.C (-(2 : k)⁻¹) * MvPolynomial.X 0 +
      MvPolynomial.C 3 * MvPolynomial.X 1) = 1 := by
    simp only [evLine, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.algebraMap_eq]
    have h1 : -(2 : k)⁻¹ * 6 + 3 = 0 := by
      have h2ne : (2 : k) ≠ 0 := two_ne_zero; field_simp [h2ne]; norm_num
    have h2 : -(2 : k)⁻¹ * (-2) = 1 := by
      have h2ne : (2 : k) ≠ 0 := two_ne_zero; field_simp [h2ne]
    calc
      Polynomial.C (-(2 : k)⁻¹) * (Polynomial.C 6 * Polynomial.X - Polynomial.C 2) +
          Polynomial.C 3 * Polynomial.X
          = (Polynomial.C (-(2 : k)⁻¹) * Polynomial.C 6 + Polynomial.C 3) * Polynomial.X +
              Polynomial.C (-(2 : k)⁻¹) * (-Polynomial.C 2) := by ring
      _ = Polynomial.C (-(2 : k)⁻¹ * 6 + 3) * Polynomial.X +
            Polynomial.C (-(2 : k)⁻¹ * (-2)) := by
            rw [← Polynomial.C_neg, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add]
      _ = 1 := by rw [h1, h2, Polynomial.C_0, zero_mul, zero_add, Polynomial.C_1]
  have hev_R : evLine R = P := by
    rw [hP_sum]
    simp only [R, map_sum, map_mul, map_pow, hev_lin, one_pow, mul_one]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [evLine, Polynomial.algebraMap_eq]
  rw [← hev_R, hR0, map_zero]

/-- **Theorem `\label{linethree}` (algebraic form)**: explicit `k`-algebra isomorphism
$\Gamma(\Sigma_3) \simeq_k k[T]$ inverse to `Polynomial.aeval (sigmaFinThreeCoord k)`. -/
noncomputable def gammaSigmaFinThreeAlgEquiv (k : Type*) [Field k] [CharZero k] :
    GammaSigmaFin k 3 ≃ₐ[k] Polynomial k :=
  (AlgEquiv.ofBijective (Polynomial.aeval (sigmaFinThreeCoord k))
    ⟨aeval_sigmaFinThreeCoord_injective k, aeval_sigmaFinThreeCoord_surjective k⟩).symm

@[simp, grind =] theorem gammaSigmaFinThreeAlgEquiv_symm_apply {k : Type*} [Field k] [CharZero k]
    (P : Polynomial k) :
    (gammaSigmaFinThreeAlgEquiv k).symm P = Polynomial.aeval (sigmaFinThreeCoord k) P := rfl

@[simp, grind =] theorem gammaSigmaFinThreeAlgEquiv_sigmaFinThreeCoord (k : Type*) [Field k]
    [CharZero k] : gammaSigmaFinThreeAlgEquiv k (sigmaFinThreeCoord k) = Polynomial.X :=
  (gammaSigmaFinThreeAlgEquiv k).symm.injective (by simp)

/-- The classical affine Zariski topology on the affine line `k`, induced from
`AlgebraicGeometry.affineZariskiTopology k Unit` along `x ↦ fun _ : Unit ↦ x`. -/
@[instance_reducible]
def affineLineZariskiTopology (k : Type*) [Field k] : TopologicalSpace k :=
  TopologicalSpace.induced (fun x : k ↦ fun _ : Unit ↦ x) (affineZariskiTopology k Unit)

theorem affineLineZariskiTopology_def (k : Type*) [Field k] :
    affineLineZariskiTopology k =
      TopologicalSpace.induced (fun x : k ↦ fun _ : Unit ↦ x) (affineZariskiTopology k Unit) := rfl

private theorem isClosed_cofinite_eq_iff {X : Type*} {s : Set X} :
    @IsClosed X TopologicalSpace.cofinite s ↔ s = Set.univ ∨ s.Finite := by
  rw [← @isOpen_compl_iff X s TopologicalSpace.cofinite]
  change (sᶜ.Nonempty → sᶜᶜ.Finite) ↔ _
  rw [compl_compl, Set.nonempty_compl, or_iff_not_imp_left]

private noncomputable def mvUnitAlgEquivPoly (k : Type*) [CommSemiring k] :
    MvPolynomial Unit k ≃ₐ[k] Polynomial k :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ : Unit ↦ Polynomial.X)
    (Polynomial.aeval (MvPolynomial.X ()))
    (Polynomial.algHom_ext (by simp))
    (MvPolynomial.algHom_ext fun u ↦ by cases u; simp)

private theorem eval_mvUnitAlgEquivPoly {k : Type*} [CommSemiring k]
    (p : MvPolynomial Unit k) (x : k) :
    (mvUnitAlgEquivPoly k p).eval x = MvPolynomial.aeval (fun _ : Unit ↦ x) p := by
  have hcomp : ((Polynomial.aeval x).restrictScalars k).comp
      (MvPolynomial.aeval fun _ : Unit ↦ (Polynomial.X : Polynomial k)) =
      MvPolynomial.aeval (fun _ : Unit ↦ x) :=
    MvPolynomial.algHom_ext fun _ ↦ by simp
  simpa [mvUnitAlgEquivPoly] using AlgHom.congr_fun hcomp p

private theorem mem_zeroLocus_singleton_iff {k σ : Type*} [Field k]
    {p : MvPolynomial σ k} {x : σ → k} :
    x ∈ MvPolynomial.zeroLocus k (Ideal.span {p}) ↔ MvPolynomial.aeval x p = 0 := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  refine ⟨fun hx ↦ hx p (Ideal.subset_span rfl), fun hx q hq ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq
  rw [map_mul, hx, zero_mul]

/-- On any field `k`, `affineLineZariskiTopology k = TopologicalSpace.cofinite`. -/
theorem affineLineZariskiTopology_eq_cofinite (k : Type*) [Field k] :
    affineLineZariskiTopology k = TopologicalSpace.cofinite := by
  ext U
  rw [← @isClosed_compl_iff k (affineLineZariskiTopology k) U,
    ← @isClosed_compl_iff k TopologicalSpace.cofinite U, isClosed_cofinite_eq_iff,
    affineLineZariskiTopology_def,
    @isClosed_induced_iff k (Unit → k) (affineZariskiTopology k Unit)]
  refine ⟨?_, ?_⟩
  · rintro ⟨Z, hZ, hSZ⟩
    obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.mp hZ
    by_cases hI : ∀ p ∈ I, mvUnitAlgEquivPoly k p = 0
    · left; rw [← hSZ]; ext x
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, MvPolynomial.mem_zeroLocus_iff]
      intro p hp
      rw [(mvUnitAlgEquivPoly k).injective ((hI p hp).trans (map_zero _).symm), map_zero]
    · push Not at hI
      obtain ⟨p, hpI, hp0⟩ := hI; right
      refine (Polynomial.finite_setOfPred_isRoot hp0).subset fun x hx ↦ ?_
      rw [← hSZ, Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff] at hx
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_mvUnitAlgEquivPoly, hx p hpI]
  · rintro (hSu | hSfin)
    · exact ⟨Set.univ, @isClosed_univ _ (affineZariskiTopology k Unit), by simp [hSu]⟩
    · classical
      let P : Polynomial k := ∏ a ∈ hSfin.toFinset, (Polynomial.X - Polynomial.C a)
      let p : MvPolynomial Unit k := (mvUnitAlgEquivPoly k).symm P
      refine ⟨MvPolynomial.zeroLocus k (Ideal.span {p}), isClosed_affineZariski_zeroLocus _, ?_⟩
      ext x
      rw [Set.mem_preimage, mem_zeroLocus_singleton_iff,
        ← eval_mvUnitAlgEquivPoly, (mvUnitAlgEquivPoly k).apply_symm_apply]
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Finset.prod_eq_zero_iff, Set.Finite.mem_toFinset, sub_eq_zero]
      exact ⟨fun ⟨a, ha, hxa⟩ ↦ hxa ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- `evalGammaSigmaFin (sigmaFinThreeCoord k)` is surjective onto `k`. -/
theorem evalGammaSigmaFin_sigmaFinThreeCoord_surjective (k : Type*) [Field k]
    [IsAlgClosed k] [CharZero k] :
    Function.Surjective (evalGammaSigmaFin (sigmaFinThreeCoord k)) := by
  intro t
  have heval_zero_mean : ∀ (x y : k),
      let a : Fin 3 → k := ![x, y, -(x + y)]
      MvPolynomial.eval a (MvPolynomial.centeredPsum (Fin 3) k 2) = 2 * (x ^ 2 + x * y + y ^ 2) ∧
        MvPolynomial.eval a (MvPolynomial.centeredPsum (Fin 3) k 3) = -3 * x * y * (x + y) := by
    intro x y a
    have ha2 : a 2 = -(x + y) := rfl
    have hmean : MvPolynomial.eval a (MvPolynomial.meanVar (Fin 3) k) = 0 := by
      rw [MvPolynomial.meanVar_def, map_mul, MvPolynomial.eval_C, map_sum, Fin.sum_univ_three]
      simp only [MvPolynomial.eval_X, a, Matrix.cons_val_zero, Matrix.cons_val_one, ha2]; ring
    refine ⟨?_, ?_⟩ <;>
      · rw [MvPolynomial.centeredPsum_eq_sum, map_sum, Fin.sum_univ_three]
        simp only [map_pow, map_sub, MvPolynomial.eval_X, hmean, sub_zero, a,
          Matrix.cons_val_zero, Matrix.cons_val_one, ha2]; ring
  by_cases ht : t = 0
  · subst ht
    let a : Fin 3 → k := ![1, 0, -(1 + 0)]
    have ha_inj : Function.Injective a := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢ <;> norm_num at hij
    refine ⟨thetaCompMap k 3 (DistinctTuple.mk a (DistinctTupleSet.mem_iff_injective.mpr ha_inj)),
      ?_⟩
    rw [evalGammaSigmaFin_thetaCompMap, coe_sigmaFinThreeCoord, evalGammaDfn_mkGammaDfn,
      DistinctTuple.val_mk, pow_one, map_pow, (heval_zero_mean 1 0).2]; ring
  · let c : k := 2 * (t⁻¹ - 3)
    let Q₁ : Polynomial k := Polynomial.X ^ 2 + Polynomial.X + 1
    let Q₂ : Polynomial k := Polynomial.X ^ 2 + Polynomial.X
    let P : Polynomial k := (Polynomial.C 2 * Q₁) ^ 3 +
      Polynomial.C c * (Polynomial.C (-3) * Q₂) ^ 2
    have hQ₂_deg : Q₂.natDegree = 2 := by
      change (Polynomial.X ^ 2 + Polynomial.X : Polynomial k).natDegree = 2
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
    have hQ₁_deg : Q₁.natDegree = 2 := by
      change (Q₂ + Polynomial.C 1).natDegree = 2; rw [Polynomial.natDegree_add_C, hQ₂_deg]
    have hQ₁_monic : Q₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ₁_deg]
      change (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 : k)).coeff 2 = 1
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    have hdeg1 : ((Polynomial.C 2 * Q₁) ^ 3).natDegree = 6 := by
      rw [mul_pow, ← Polynomial.C_pow,
        Polynomial.natDegree_C_mul (pow_ne_zero 3 (two_ne_zero : (2 : k) ≠ 0)),
        hQ₁_monic.natDegree_pow, hQ₁_deg]
    have hdeg2 : (Polynomial.C c * (Polynomial.C (-3) * Q₂) ^ 2).natDegree ≤ 4 := by
      refine (Polynomial.natDegree_C_mul_le c _).trans (Polynomial.natDegree_pow_le.trans ?_)
      have hmul3 : (Polynomial.C (-3 : k) * Q₂).natDegree ≤ 2 :=
        (Polynomial.natDegree_C_mul_le (-3) Q₂).trans hQ₂_deg.le
      omega
    have hP_deg : P.natDegree = 6 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]; exact hdeg1
    obtain ⟨y, hy⟩ := surjective_eval_of_natDegree_ne_zero (by omega : P.natDegree ≠ 0) 0
    change P.eval y = 0 at hy
    let a : Fin 3 → k := ![1, y, -(1 + y)]
    obtain ⟨hw2, hw3⟩ := heval_zero_mean 1 y
    set v₂ : k := MvPolynomial.eval a (MvPolynomial.centeredPsum (Fin 3) k 2)
    set v₃ : k := MvPolynomial.eval a (MvPolynomial.centeredPsum (Fin 3) k 3)
    set vf : k := MvPolynomial.eval a (MvPolynomial.diffProdPoly 3 k)
    have hPy : v₂ ^ 3 + c * v₃ ^ 2 = 0 := by
      have hevP : P.eval y = (2 * (y ^ 2 + y + 1)) ^ 3 + c * (-3 * (y ^ 2 + y)) ^ 2 := by
        simp [P, Q₁, Q₂]
      calc
        v₂ ^ 3 + c * v₃ ^ 2 = (2 * (1 ^ 2 + 1 * y + y ^ 2)) ^ 3 +
            c * (-3 * 1 * y * (1 + y)) ^ 2 := by rw [hw2, hw3]
        _ = (2 * (y ^ 2 + y + 1)) ^ 3 + c * (-3 * (y ^ 2 + y)) ^ 2 := by ring
        _ = P.eval y := hevP.symm
        _ = 0 := hy
    have hv₃_ne : v₃ ≠ 0 := fun hv₃_0 ↦ by
      have hy2 : y ^ 2 + y = 0 :=
        (mul_eq_zero.mp (by linear_combination hw3.symm.trans hv₃_0 : (-3 : k) * (y ^ 2 + y) = 0)
          |>.resolve_left (by norm_num))
      have hv₂_2 : v₂ = 2 := by linear_combination hw2 + 2 * hy2
      rw [hv₂_2, hv₃_0] at hPy
      exact (by norm_num : (8 : k) ≠ 0) (by linear_combination hPy)
    have hf3_val : vf = t⁻¹ * v₃ ^ 2 := by
      have hf3_id :=
        congrArg (MvPolynomial.eval a) (MvPolynomial.diffProdPoly_fin_three_eq (k := k))
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_C, map_pow, map_pow] at hf3_id
      change vf = -(2 : k)⁻¹ * v₂ ^ 3 + 3 * v₃ ^ 2 at hf3_id
      have h2inv : (2 : k)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
      calc
        vf = -(2 : k)⁻¹ * (v₂ ^ 3 + 2 * (t⁻¹ - 3) * v₃ ^ 2) +
              ((2 : k)⁻¹ * 2 * (t⁻¹ - 3) + 3) * v₃ ^ 2 := by rw [hf3_id]; ring
        _ = t⁻¹ * v₃ ^ 2 := by rw [hPy, h2inv]; ring
    have hf3_ne : a ∈ DistinctTupleSet k 3 := by
      rw [DistinctTupleSet.mem_iff]; change vf ≠ 0
      rw [hf3_val]; exact mul_ne_zero (inv_ne_zero ht) (pow_ne_zero 2 hv₃_ne)
    refine ⟨thetaCompMap k 3 (DistinctTuple.mk a hf3_ne), ?_⟩
    rw [evalGammaSigmaFin_thetaCompMap, coe_sigmaFinThreeCoord, evalGammaDfn_mkGammaDfn,
      DistinctTuple.val_mk, pow_one, map_pow]
    change v₃ ^ 2 / vf = t
    have hv₃_sq : v₃ ^ 2 ≠ 0 := pow_ne_zero 2 hv₃_ne
    rw [hf3_val]; field_simp [ht, hv₃_sq]

private theorem evalGammaSigmaFin_aeval_sigmaFinThreeCoord {k : Type*} [Field k]
    [CharZero k] (P : Polynomial k) (Θ : SigmaFin k 3) :
    evalGammaSigmaFin (Polynomial.aeval (sigmaFinThreeCoord k) P) Θ =
      P.eval (evalGammaSigmaFin (sigmaFinThreeCoord k) Θ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m c =>
    simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]

/-- `evalGammaSigmaFin (sigmaFinThreeCoord k)` is injective on `SigmaFin k 3`. -/
theorem evalGammaSigmaFin_sigmaFinThreeCoord_injective (k : Type*) [Field k]
    [IsAlgClosed k] [CharZero k] :
    Function.Injective (evalGammaSigmaFin (sigmaFinThreeCoord k)) := by
  intro Θ₁ Θ₂ hΘ
  obtain ⟨B, hB⟩ := exists_zeroSet_eq_of_isClosed_sigmaFin (isClosed_singleton (x := Θ₁))
  have hmem₁ : Θ₁ ∈ {Θ : SigmaFin k 3 | ∀ F ∈ B, evalGammaSigmaFin F Θ = 0} :=
    hB ▸ Set.mem_singleton Θ₁
  have hmem₂ : Θ₂ ∈ {Θ : SigmaFin k 3 | ∀ F ∈ B, evalGammaSigmaFin F Θ = 0} := fun F hF ↦ by
    obtain ⟨P, rfl⟩ := aeval_sigmaFinThreeCoord_surjective k F
    rw [evalGammaSigmaFin_aeval_sigmaFinThreeCoord, ← hΘ,
      ← evalGammaSigmaFin_aeval_sigmaFinThreeCoord]
    exact hmem₁ _ hF
  rw [← hB, Set.mem_singleton_iff] at hmem₂
  exact hmem₂.symm

/-- Bijection `SigmaFin k 3 ≃ k` induced by `evalGammaSigmaFin (sigmaFinThreeCoord k)`. -/
noncomputable def sigmaFinThreeEquiv (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    SigmaFin k 3 ≃ k :=
  Equiv.ofBijective (evalGammaSigmaFin (sigmaFinThreeCoord k))
    ⟨evalGammaSigmaFin_sigmaFinThreeCoord_injective k,
      evalGammaSigmaFin_sigmaFinThreeCoord_surjective k⟩

@[simp, grind =] theorem sigmaFinThreeEquiv_apply {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (Θ : SigmaFin k 3) :
    sigmaFinThreeEquiv k Θ = evalGammaSigmaFin (sigmaFinThreeCoord k) Θ := rfl

/-- A subset of `k` has closed preimage under `sigmaFinThreeEquiv k` in `SigmaFin k 3` iff it is
closed in `TopologicalSpace.cofinite`. -/
theorem isClosed_preimage_sigmaFinThreeEquiv_iff {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] (t : Set k) :
    IsClosed ((sigmaFinThreeEquiv k) ⁻¹' t) ↔ @IsClosed k TopologicalSpace.cofinite t := by
  rw [isClosed_cofinite_eq_iff]
  refine ⟨fun hcl ↦ ?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_zeroSet_eq_of_isClosed_sigmaFin hcl
    by_cases hall : ∀ F ∈ B, gammaSigmaFinThreeAlgEquiv k F = 0
    · left; ext x; simp only [Set.mem_univ, iff_true]
      have hx_mem : (sigmaFinThreeEquiv k).symm x ∈ (sigmaFinThreeEquiv k) ⁻¹' t := by
        rw [hB, Set.mem_ofPred_eq]; intro F hF
        rw [(gammaSigmaFinThreeAlgEquiv k).injective ((hall F hF).trans (map_zero _).symm),
          map_zero, Pi.zero_apply]
      rw [Set.mem_preimage, (sigmaFinThreeEquiv k).apply_symm_apply] at hx_mem
      exact hx_mem
    · push Not at hall
      obtain ⟨F₀, hF₀B, hP₀_ne⟩ := hall
      let P₀ : Polynomial k := gammaSigmaFinThreeAlgEquiv k F₀
      have hF₀_eq : Polynomial.aeval (sigmaFinThreeCoord k) P₀ = F₀ :=
        (gammaSigmaFinThreeAlgEquiv k).symm_apply_apply F₀
      right
      refine (Polynomial.finite_setOfPred_isRoot hP₀_ne).subset fun x hx ↦ ?_
      have hx_pre : (sigmaFinThreeEquiv k).symm x ∈ (sigmaFinThreeEquiv k) ⁻¹' t := by
        rw [Set.mem_preimage, (sigmaFinThreeEquiv k).apply_symm_apply]; exact hx
      rw [hB, Set.mem_ofPred_eq] at hx_pre
      have hzero := hx_pre F₀ hF₀B
      rw [← hF₀_eq, evalGammaSigmaFin_aeval_sigmaFinThreeCoord, ← sigmaFinThreeEquiv_apply,
        (sigmaFinThreeEquiv k).apply_symm_apply] at hzero
      exact hzero
  · rintro (rfl | htfin)
    · simp
    · classical
      let P : Polynomial k := ∏ a ∈ htfin.toFinset, (Polynomial.X - Polynomial.C a)
      let F : GammaSigmaFin k 3 := Polynomial.aeval (sigmaFinThreeCoord k) P
      have hpre : (sigmaFinThreeEquiv k) ⁻¹' t =
          {Θ : SigmaFin k 3 | evalGammaSigmaFin F Θ = 0} := by
        ext Θ
        simp only [Set.mem_preimage, sigmaFinThreeEquiv_apply, Set.mem_ofPred_eq, F,
          evalGammaSigmaFin_aeval_sigmaFinThreeCoord, P, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
          Set.Finite.mem_toFinset, sub_eq_zero]
        exact ⟨fun hΘ ↦ ⟨_, hΘ, rfl⟩, fun ⟨a, ha, hΘa⟩ ↦ hΘa ▸ ha⟩
      rw [hpre]; exact isClosed_sigmaFin_zeroSet F

/-- `sigmaFinThreeEquiv k` is continuous onto `(k, affineLineZariskiTopology k)`. -/
theorem continuous_sigmaFinThreeEquiv (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    @Continuous (SigmaFin k 3) k (sigmaFinTopology k 3) (affineLineZariskiTopology k)
      (sigmaFinThreeEquiv k) := by
  let _ : TopologicalSpace k := affineLineZariskiTopology k
  refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
  rw [affineLineZariskiTopology_eq_cofinite k] at hs
  exact (isClosed_preimage_sigmaFinThreeEquiv_iff s).mpr hs

/-- `(sigmaFinThreeEquiv k).symm` is continuous from `(k, affineLineZariskiTopology k)`. -/
theorem continuous_sigmaFinThreeEquiv_symm (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    @Continuous k (SigmaFin k 3) (affineLineZariskiTopology k) (sigmaFinTopology k 3)
      (sigmaFinThreeEquiv k).symm := by
  let _ : TopologicalSpace k := affineLineZariskiTopology k
  refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
  rw [affineLineZariskiTopology_eq_cofinite k]
  have himg : (sigmaFinThreeEquiv k).symm ⁻¹' s = (sigmaFinThreeEquiv k) '' s := by
    ext x; refine ⟨fun hx ↦ ⟨(sigmaFinThreeEquiv k).symm x, hx,
        (sigmaFinThreeEquiv k).apply_symm_apply x⟩, fun ⟨Θ, hΘ, hΘx⟩ ↦ ?_⟩
    rw [Set.mem_preimage, ← hΘx, (sigmaFinThreeEquiv k).symm_apply_apply]; exact hΘ
  rw [himg, ← isClosed_preimage_sigmaFinThreeEquiv_iff,
    Set.preimage_image_eq s (sigmaFinThreeEquiv k).injective]
  exact hs

/-- **Theorem `\label{linethree}` (geometric homeomorphism onto $(k, \text{Zariski})$)**:
homeomorphism `SigmaFin k 3 ≃ₜ k` where `k` carries `affineLineZariskiTopology k`. -/
noncomputable def sigmaFinThreeHomeomorph (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    @Homeomorph (SigmaFin k 3) k (sigmaFinTopology k 3) (affineLineZariskiTopology k) :=
  let _ : TopologicalSpace k := affineLineZariskiTopology k
  { toEquiv := sigmaFinThreeEquiv k
    continuous_toFun := continuous_sigmaFinThreeEquiv k
    continuous_invFun := continuous_sigmaFinThreeEquiv_symm k }

@[simp, grind =] theorem sigmaFinThreeHomeomorph_apply {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] (Θ : SigmaFin k 3) :
    sigmaFinThreeHomeomorph k Θ = evalGammaSigmaFin (sigmaFinThreeCoord k) Θ := rfl

/-- `sigmaFinThreeEquiv k` composed with `CofiniteTopology.of` is continuous. -/
theorem continuous_sigmaFinThreeEquiv_cofinite (k : Type*) [Field k] [IsAlgClosed k]
    [CharZero k] :
    Continuous ((sigmaFinThreeEquiv k).trans CofiniteTopology.of) :=
  continuous_iff_isClosed.mpr fun s hs ↦ by
    rw [CofiniteTopology.isClosed_iff] at hs
    have hcof : @IsClosed k TopologicalSpace.cofinite (CofiniteTopology.of ⁻¹' s) :=
      isClosed_cofinite_eq_iff.mpr <| hs.imp (fun h ↦ by simp [h])
        fun h ↦ h.preimage CofiniteTopology.of.injective.injOn
    exact (isClosed_preimage_sigmaFinThreeEquiv_iff (CofiniteTopology.of ⁻¹' s)).mpr hcof

/-- `((sigmaFinThreeEquiv k).trans CofiniteTopology.of).symm` is continuous. -/
theorem continuous_sigmaFinThreeEquiv_cofinite_symm (k : Type*) [Field k] [IsAlgClosed k]
    [CharZero k] :
    Continuous ((sigmaFinThreeEquiv k).trans CofiniteTopology.of).symm :=
  continuous_iff_isClosed.mpr fun s hs ↦ by
    rw [CofiniteTopology.isClosed_iff]
    have hcof : @IsClosed k TopologicalSpace.cofinite ((sigmaFinThreeEquiv k) '' s) := by
      rw [← isClosed_preimage_sigmaFinThreeEquiv_iff,
        Set.preimage_image_eq s (sigmaFinThreeEquiv k).injective]
      exact hs
    have hpre : ((sigmaFinThreeEquiv k).trans CofiniteTopology.of).symm ⁻¹' s =
        CofiniteTopology.of '' ((sigmaFinThreeEquiv k) '' s) := by
      ext x; simp only [Equiv.symm_trans_apply, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨CofiniteTopology.of.symm x,
          ⟨(sigmaFinThreeEquiv k).symm (CofiniteTopology.of.symm x), hx,
            (sigmaFinThreeEquiv k).apply_symm_apply _⟩,
          CofiniteTopology.of.apply_symm_apply x⟩,
        fun ⟨y, ⟨Θ, hΘ, hΘy⟩, hyx⟩ ↦ by
          rw [← hyx, CofiniteTopology.of.symm_apply_apply, ← hΘy,
            (sigmaFinThreeEquiv k).symm_apply_apply]
          exact hΘ⟩
    rw [hpre]
    exact (isClosed_cofinite_eq_iff.mp hcof).imp
      (fun hu ↦ by rw [hu, Set.image_univ_of_surjective CofiniteTopology.of.surjective])
      fun hf ↦ hf.image _

/-- Homeomorphism `SigmaFin k 3 ≃ₜ CofiniteTopology k` onto Mathlib's `CofiniteTopology k`. -/
noncomputable def sigmaFinThreeHomeomorphCofinite (k : Type*) [Field k] [IsAlgClosed k]
    [CharZero k] :
    SigmaFin k 3 ≃ₜ CofiniteTopology k where
  toEquiv := (sigmaFinThreeEquiv k).trans CofiniteTopology.of
  continuous_toFun := continuous_sigmaFinThreeEquiv_cofinite k
  continuous_invFun := continuous_sigmaFinThreeEquiv_cofinite_symm k

@[simp, grind =] theorem sigmaFinThreeHomeomorphCofinite_apply {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] (Θ : SigmaFin k 3) :
    sigmaFinThreeHomeomorphCofinite k Θ =
      CofiniteTopology.of (evalGammaSigmaFin (sigmaFinThreeCoord k) Θ) := rfl

/-- Pullback compatibility between `gammaSigmaFinThreeAlgEquiv` and `sigmaFinThreeHomeomorph`. -/
theorem evalGammaSigmaFin_eq_eval_gammaSigmaFinThreeAlgEquiv {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] (F : GammaSigmaFin k 3) (Θ : SigmaFin k 3) :
    evalGammaSigmaFin F Θ =
      (gammaSigmaFinThreeAlgEquiv k F).eval (sigmaFinThreeHomeomorph k Θ) := by
  have hsymm := (gammaSigmaFinThreeAlgEquiv k).symm_apply_apply F
  conv_lhs => rw [← hsymm]
  exact evalGammaSigmaFin_aeval_sigmaFinThreeCoord (gammaSigmaFinThreeAlgEquiv k F) Θ

end SigmaThreeIsLine

end Papers.arxiv_2301_12771
