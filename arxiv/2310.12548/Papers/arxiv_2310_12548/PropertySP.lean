module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Preservation of Property $\mathrm{SP}$ under Generalized Tracial Approximation

Formalizes **Theorem 3.5** from Section 3 of George A. Elliott, Qingzhai Fan,
and Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras*
(`arXiv:2310.12548`):

- `hasPropertySP_of_inGTA`: if $\Omega$ is a class of $C^*$-algebras having property $\mathrm{SP}$
  and $A \in \mathrm{gTA}\Omega$ is any simple $C^*$-algebra (not necessarily unital), then $A$
  has property $\mathrm{SP}$.
- `hasPropertySP_of_inGTA_unital`: specialization to simple unital
  $C^*$-algebras $A \in \mathrm{gTA}\Omega$.

## Main declarations

- `Papers.arxiv_2310_12548.hasPropertySP_of_inGTA`
- `Papers.arxiv_2310_12548.hasPropertySP_of_inGTA_unital`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{thm:3.5}`: `hasPropertySP_of_inGTA`, `hasPropertySP_of_inGTA_unital`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder NNReal

namespace Papers.arxiv_2310_12548

universe u

/-! ### Auxiliary Functional Calculus and Near-Projection Lifting Helpers -/

section Helpers

private def spCutoff (ε t : ℝ) : ℝ :=
  CStarAlgebra.plateauFun (ε / 2) (CStarAlgebra.cutFun (ε / 2) t)

private lemma continuous_spCutoff (ε : ℝ) : Continuous (spCutoff ε) :=
  (CStarAlgebra.continuous_plateauFun (ε / 2)).comp (CStarAlgebra.continuous_cutFun (ε / 2))

private lemma spCutoff_zero {ε : ℝ} (hε : 0 < ε) : spCutoff ε 0 = 0 := by
  dsimp [spCutoff]
  rw [CStarAlgebra.cutFun_zero_of_nonneg (by positivity), CStarAlgebra.plateauFun_zero]

private lemma spCutoff_nonneg (ε t : ℝ) : 0 ≤ spCutoff ε t :=
  CStarAlgebra.plateauFun_nonneg (ε / 2) (CStarAlgebra.cutFun (ε / 2) t)

private lemma spCutoff_le_one (ε t : ℝ) : spCutoff ε t ≤ 1 :=
  CStarAlgebra.plateauFun_le_one (ε / 2) (CStarAlgebra.cutFun (ε / 2) t)

private lemma spCutoff_mul_cutFun {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    spCutoff ε t * CStarAlgebra.cutFun (2 * (ε / 2)) t =
      CStarAlgebra.cutFun (2 * (ε / 2)) t := by
  dsimp [spCutoff]
  rw [CStarAlgebra.plateauFun_apply, CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
  by_cases hle : t ≤ 2 * (ε / 2)
  · have h0 : max (t - 2 * (ε / 2)) 0 = 0 := max_eq_right (by linarith)
    rw [h0, mul_zero]
  · push Not at hle
    have hpos : 0 < ε / 2 := by linarith
    have hdiv : 1 ≤ max (t - ε / 2) 0 / (ε / 2) := by
      rw [one_le_div hpos]
      exact le_max_of_le_left (by linarith)
    rw [max_eq_left (zero_le_one.trans hdiv), min_eq_right hdiv, one_mul]

private lemma cfcₙ_spCutoff_mul_cutDown {D : Type*} [NonUnitalCStarAlgebra D]
    {ε : ℝ} (hε : 0 < ε) (a : D) :
    cfcₙ (spCutoff ε) a * CStarAlgebra.cutDown (2 * (ε / 2)) a =
      CStarAlgebra.cutDown (2 * (ε / 2)) a := by
  rw [CStarAlgebra.cutDown_def,
    ← cfcₙ_mul (spCutoff ε) (CStarAlgebra.cutFun (2 * (ε / 2))) a
      (continuous_spCutoff ε).continuousOn (spCutoff_zero hε)
      (CStarAlgebra.continuous_cutFun (2 * (ε / 2))).continuousOn
      (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))]
  congr 1
  ext t
  exact spCutoff_mul_cutFun hε t

private lemma spCutoff_mul_eq_self_of_mem_hereditaryGen {D : Type*} [NonUnitalCStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] {ε : ℝ} (hε : 0 < ε) (a : D) {q : D}
    (hq : q ∈ CStarAlgebra.hereditaryGen (CStarAlgebra.cutDown_nonneg (2 * (ε / 2)) a)) :
    cfcₙ (spCutoff ε) a * q = q ∧ q * cfcₙ (spCutoff ε) a = q := by
  let f : D := cfcₙ (spCutoff ε) a
  have hf_sa : IsSelfAdjoint f := IsSelfAdjoint.cfcₙ
  have hf_cut : f * CStarAlgebra.cutDown (2 * (ε / 2)) a =
      CStarAlgebra.cutDown (2 * (ε / 2)) a := cfcₙ_spCutoff_mul_cutDown hε a
  have hcut_f : CStarAlgebra.cutDown (2 * (ε / 2)) a * f =
      CStarAlgebra.cutDown (2 * (ε / 2)) a := by
    have h := congrArg star hf_cut
    rw [star_mul, hf_sa.star_eq,
      (CStarAlgebra.cutDown_nonneg (2 * (ε / 2)) a).isSelfAdjoint.star_eq] at h
    exact h
  let S : NonUnitalStarSubalgebra ℂ D :=
    { carrier := {x : D | f * x = x ∧ x * f = x}
      mul_mem' := fun {x y} hx hy ↦ ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩
      add_mem' := fun {x y} hx hy ↦ ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
      zero_mem' := ⟨mul_zero f, zero_mul f⟩
      smul_mem' := fun c {x} hx ↦ ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩
      star_mem' := fun {x} hx ↦
        ⟨by have h := congrArg star hx.2; rwa [star_mul, hf_sa.star_eq] at h,
         by have h := congrArg star hx.1; rwa [star_mul, hf_sa.star_eq] at h⟩ }
  have hS_closed : IsClosed (S : Set D) :=
    (isClosed_eq (continuous_const_mul f) continuous_id).inter
      (isClosed_eq (continuous_mul_const f) continuous_id)
  have hgen_le : CStarAlgebra.hereditaryGen (CStarAlgebra.cutDown_nonneg (2 * (ε / 2)) a) ≤ S := by
    refine NonUnitalStarSubalgebra.topologicalClosure_minimal _ ?_ hS_closed
    rintro _ ⟨y, rfl⟩
    exact ⟨by rw [← mul_assoc, ← mul_assoc, hf_cut], by rw [mul_assoc, hcut_f]⟩
  exact hgen_le hq

private def npowSuccSP {R : Type*} [Mul R] (r : R) : ℕ → R
  | 0 => r
  | m + 1 => npowSuccSP r m * r

private lemma norm_npowSuccSP_le {A : Type*} [NonUnitalSeminormedRing A] (r : A) (m : ℕ) :
    ‖npowSuccSP r m‖ ≤ ‖r‖ ^ (m + 1) := by
  induction m with
  | zero => simp [npowSuccSP]
  | succ m ih =>
    rw [npowSuccSP, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg r))

private lemma cfcₙ_pow_succ_sp {A : Type*} [NonUnitalCStarAlgebra A]
    (r : A) (hr : IsSelfAdjoint r) (m : ℕ) :
    cfcₙ (fun t : ℝ ↦ t ^ (m + 1)) r = npowSuccSP r m := by
  induction m with
  | zero =>
    simpa [npowSuccSP, pow_one] using cfcₙ_id' ℝ r hr
  | succ m ih =>
    have hmul : cfcₙ (fun t : ℝ ↦ t ^ (m + 1) * t) r =
        cfcₙ (fun t : ℝ ↦ t ^ (m + 1)) r * cfcₙ (fun t : ℝ ↦ t) r :=
      cfcₙ_mul (fun t : ℝ ↦ t ^ (m + 1)) (fun t : ℝ ↦ t) r
        (continuous_pow (m + 1)).continuousOn (by simp) continuousOn_id rfl
    have hpow : (fun t : ℝ ↦ t ^ (m + 1 + 1)) = (fun t : ℝ ↦ t ^ (m + 1) * t) := by
      ext t; rw [pow_succ]
    rw [hpow, hmul, ih, cfcₙ_id' ℝ r hr, npowSuccSP]

private lemma coe_npowSuccSP {A : Type*} [NonUnitalCStarAlgebra A]
    (D : NonUnitalStarSubalgebra ℂ A) (r : D) (m : ℕ) :
    ((npowSuccSP r m : D) : A) = npowSuccSP (r : A) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [npowSuccSP, D.coe_mul, ih]

private lemma coe_cfcₙ_poly_sub_zero {A : Type*} [NonUnitalCStarAlgebra A]
    (D : NonUnitalStarSubalgebra ℂ A) [IsClosed (D : Set A)]
    (p : Polynomial ℝ) (a : D) (ha : IsSelfAdjoint a) :
    ((cfcₙ (fun t : ℝ ↦ p.eval t - p.eval 0) a : D) : A) =
      cfcₙ (fun t : ℝ ↦ p.eval t - p.eval 0) (a : A) := by
  have haA : IsSelfAdjoint (a : A) := congrArg Subtype.val ha.star_eq
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hfun : (fun t : ℝ ↦ (p₁ + p₂).eval t - (p₁ + p₂).eval 0) =
        fun t : ℝ ↦ (p₁.eval t - p₁.eval 0) + (p₂.eval t - p₂.eval 0) := by
      ext t; simp only [Polynomial.eval_add]; ring
    rw [hfun,
      cfcₙ_add (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) (fun t : ℝ ↦ p₂.eval t - p₂.eval 0) a
        (p₁.continuous.sub continuous_const).continuousOn (sub_self _)
        (p₂.continuous.sub continuous_const).continuousOn (sub_self _),
      cfcₙ_add (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) (fun t : ℝ ↦ p₂.eval t - p₂.eval 0) (a : A)
        (p₁.continuous.sub continuous_const).continuousOn (sub_self _)
        (p₂.continuous.sub continuous_const).continuousOn (sub_self _),
      D.coe_add, ih₁, ih₂]
  | monomial k c =>
    cases k with
    | zero =>
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial 0 c).eval t -
          (Polynomial.monomial 0 c).eval 0) = (0 : ℝ → ℝ) := by
        ext t; simp
      rw [hfun, cfcₙ_zero, cfcₙ_zero, ZeroMemClass.coe_zero]
    | succ m =>
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial (m + 1) c).eval t -
          (Polynomial.monomial (m + 1) c).eval 0) = fun t : ℝ ↦ c * t ^ (m + 1) := by
        ext t; simp [zero_pow (Nat.succ_ne_zero m)]
      rw [hfun,
        cfcₙ_const_mul c (fun t : ℝ ↦ t ^ (m + 1)) a
          (continuous_pow (m + 1)).continuousOn (by simp),
        cfcₙ_const_mul c (fun t : ℝ ↦ t ^ (m + 1)) (a : A)
          (continuous_pow (m + 1)).continuousOn (by simp),
        cfcₙ_pow_succ_sp a ha m, cfcₙ_pow_succ_sp (a : A) haA m,
        D.coe_smul, coe_npowSuccSP]

private lemma coe_cfcₙ_continuous_subalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (D : NonUnitalStarSubalgebra ℂ A) [IsClosed (D : Set A)]
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) (a : D) (ha : IsSelfAdjoint a) :
    ((cfcₙ f a : D) : A) = cfcₙ f (a : A) := by
  have haA : IsSelfAdjoint (a : A) := congrArg Subtype.val ha.star_eq
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (norm_nonneg (((cfcₙ f a : D) : A) - cfcₙ f (a : A)))))
  rw [zero_add]
  let M : ℝ := ‖(a : A)‖ + 1
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn
    (ε / 6) (by positivity)
  let g : ℝ → ℝ := fun t ↦ p.eval t - p.eval 0
  have hg_cont : Continuous g := p.continuous.sub continuous_const
  have hg0 : g 0 = 0 := sub_self _
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-M) M := ⟨by dsimp [M]; linarith [norm_nonneg (a : A)],
    by dsimp [M]; linarith [norm_nonneg (a : A)]⟩
  have hfg : ∀ t ∈ Set.Icc (-M) M, ‖f t - g t‖ ≤ ε / 3 := fun t ht ↦ by
    have h1 := hp t ht
    have h2 := hp 0 h0_mem
    rw [hf0, sub_zero] at h2
    rw [abs_sub_comm (p.eval t) (f t)] at h1
    have hsplit : f t - g t = (f t - p.eval t) + p.eval 0 := by dsimp [g]; ring
    rw [Real.norm_eq_abs, hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have h1 : ‖((cfcₙ f a : D) : A) - ((cfcₙ g a : D) : A)‖ ≤ ε / 3 := by
    rw [← D.coe_sub]
    change ‖cfcₙ f a - cfcₙ g a‖ ≤ ε / 3
    rw [← cfcₙ_sub f g a hf.continuousOn hf0 hg_cont.continuousOn hg0]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht_norm :=
      NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht ha
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    have hna : ‖a‖ = ‖(a : A)‖ := rfl
    exact hfg t ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
  have h2 : ‖cfcₙ g (a : A) - cfcₙ f (a : A)‖ ≤ ε / 3 := by
    rw [← cfcₙ_sub g f (a : A) hg_cont.continuousOn hg0 hf.continuousOn hf0]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht_norm :=
      NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le (a : A) ht haA
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    rw [norm_sub_rev]
    exact hfg t ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
  have hsplit : ((cfcₙ f a : D) : A) - cfcₙ f (a : A) =
      (((cfcₙ f a : D) : A) - ((cfcₙ g a : D) : A)) + (cfcₙ g (a : A) - cfcₙ f (a : A)) := by
    rw [coe_cfcₙ_poly_sub_zero D p a ha]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma norm_npowSuccSP_sub_le {A : Type*} [NonUnitalCStarAlgebra A]
    {u v : A} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ∀ k : ℕ, ‖npowSuccSP u k - npowSuccSP v k‖ ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * ‖u - v‖
  | 0 => by simp [npowSuccSP]
  | k + 1 => by
    have hM_nn : 0 ≤ M := (norm_nonneg u).trans hu
    have hsplit : npowSuccSP u (k + 1) - npowSuccSP v (k + 1) =
        (npowSuccSP u k - npowSuccSP v k) * u + npowSuccSP v k * (u - v) := by
      simp only [npowSuccSP]; noncomm_ring
    have hv_pow : ‖npowSuccSP v k‖ ≤ M ^ (k + 1) :=
      (norm_npowSuccSP_le v k).trans (pow_le_pow_left₀ (norm_nonneg v) hv _)
    calc ‖npowSuccSP u (k + 1) - npowSuccSP v (k + 1)‖
        ≤ ‖(npowSuccSP u k - npowSuccSP v k) * u‖ + ‖npowSuccSP v k * (u - v)‖ :=
          hsplit ▸ norm_add_le _ _
      _ ≤ ‖npowSuccSP u k - npowSuccSP v k‖ * ‖u‖ + ‖npowSuccSP v k‖ * ‖u - v‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (((k + 1 : ℕ) : ℝ) * M ^ k * ‖u - v‖) * M + M ^ (k + 1) * ‖u - v‖ := by
          gcongr
          exact norm_npowSuccSP_sub_le hu hv k
      _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖u - v‖ := by
          push_cast; ring

private lemma poly_sub_zero_lip {p : Polynomial ℝ} {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ {A : Type*} [NonUnitalCStarAlgebra A] {u v : A},
      IsSelfAdjoint u → IsSelfAdjoint v → ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖cfcₙ (fun t : ℝ ↦ p.eval t - p.eval 0) u -
        cfcₙ (fun t : ℝ ↦ p.eval t - p.eval 0) v‖ ≤ L * ‖u - v‖ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨L₁, hL₁, h1⟩ := ih₁
    obtain ⟨L₂, hL₂, h2⟩ := ih₂
    refine ⟨L₁ + L₂, add_pos hL₁ hL₂, fun {A} _ {u v} hu_sa hv_sa huM hvM ↦ ?_⟩
    have hfun : (fun t : ℝ ↦ (p₁ + p₂).eval t - (p₁ + p₂).eval 0) =
        fun t : ℝ ↦ (p₁.eval t - p₁.eval 0) + (p₂.eval t - p₂.eval 0) := by
      ext t; simp only [Polynomial.eval_add]; ring
    rw [hfun,
      cfcₙ_add (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) (fun t : ℝ ↦ p₂.eval t - p₂.eval 0) u
        (p₁.continuous.sub continuous_const).continuousOn (sub_self _)
        (p₂.continuous.sub continuous_const).continuousOn (sub_self _),
      cfcₙ_add (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) (fun t : ℝ ↦ p₂.eval t - p₂.eval 0) v
        (p₁.continuous.sub continuous_const).continuousOn (sub_self _)
        (p₂.continuous.sub continuous_const).continuousOn (sub_self _),
      add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 hu_sa hv_sa huM hvM) (h2 hu_sa hv_sa huM hvM))
  | monomial k a =>
    cases k with
    | zero =>
      refine ⟨1, zero_lt_one, fun {A} _ {u v} _ _ _ _ ↦ ?_⟩
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial 0 a).eval t -
          (Polynomial.monomial 0 a).eval 0) = (0 : ℝ → ℝ) := by
        ext t; simp
      rw [hfun, cfcₙ_zero, cfcₙ_zero, sub_self, norm_zero, one_mul]
      exact norm_nonneg _
    | succ m =>
      refine ⟨|a| * ((m + 1 : ℕ) : ℝ) * M ^ m + 1, by positivity,
        fun {A} _ {u v} hu_sa hv_sa huM hvM ↦ ?_⟩
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial (m + 1) a).eval t -
          (Polynomial.monomial (m + 1) a).eval 0) = fun t : ℝ ↦ a * t ^ (m + 1) := by
        ext t; simp [zero_pow (Nat.succ_ne_zero m)]
      rw [hfun,
        cfcₙ_const_mul a (fun t : ℝ ↦ t ^ (m + 1)) u
          (continuous_pow (m + 1)).continuousOn (by simp),
        cfcₙ_const_mul a (fun t : ℝ ↦ t ^ (m + 1)) v
          (continuous_pow (m + 1)).continuousOn (by simp),
        cfcₙ_pow_succ_sp u hu_sa m, cfcₙ_pow_succ_sp v hv_sa m,
        ← smul_sub, norm_smul, Real.norm_eq_abs]
      calc |a| * ‖npowSuccSP u m - npowSuccSP v m‖
          ≤ |a| * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (norm_npowSuccSP_sub_le huM hvM m) (abs_nonneg a)
        _ ≤ (|a| * ((m + 1 : ℕ) : ℝ) * M ^ m + 1) * ‖u - v‖ := by
            nlinarith [norm_nonneg (u - v)]

private lemma exists_delta_cfcₙ_spCutoff_sub_lt :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ {A : Type*} [NonUnitalCStarAlgebra A] {u v : A},
        IsSelfAdjoint u → IsSelfAdjoint v → ‖u‖ ≤ 2 → ‖v‖ ≤ 2 → ‖u - v‖ < δ →
        ‖cfcₙ (spCutoff (1 / 8)) u - cfcₙ (spCutoff (1 / 8)) v‖ < 1 / 32 := by
  let f : ℝ → ℝ := spCutoff (1 / 8)
  have hf_cont : Continuous f := continuous_spCutoff (1 / 8)
  have hf0 : f 0 = 0 := spCutoff_zero (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-2) 2 f hf_cont.continuousOn
    (1 / 256) (by norm_num)
  let g : ℝ → ℝ := fun t ↦ p.eval t - p.eval 0
  have hg_cont : Continuous g := p.continuous.sub continuous_const
  have hg0 : g 0 = 0 := sub_self _
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hfg : ∀ t ∈ Set.Icc (-2 : ℝ) 2, |f t - g t| ≤ 1 / 128 := fun t ht ↦ by
    have h1 := hp t ht
    have h2 := hp 0 h0_mem
    rw [hf0, sub_zero] at h2
    have hsplit : f t - g t = (f t - p.eval t) + p.eval 0 := by dsimp [g]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith [abs_sub_comm (p.eval t) (f t)])
  obtain ⟨L, hL, hlip⟩ := poly_sub_zero_lip (p := p) (M := 2) (by norm_num)
  refine ⟨min (1 / 2) (1 / (64 * L)), by positivity, min_le_left _ _, ?_⟩
  intro A _ u v hu_sa hv_sa hu2 hv2 huv
  have happrox (x : A) (hx_sa : IsSelfAdjoint x) (hx2 : ‖x‖ ≤ 2) :
      ‖cfcₙ f x - cfcₙ g x‖ ≤ 1 / 128 := by
    rw [← cfcₙ_sub f g x hf_cont.continuousOn hf0 hg_cont.continuousOn hg0]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht_norm :=
      NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le x ht hx_sa
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    rw [Real.norm_eq_abs]
    exact hfg t ⟨by linarith, by linarith⟩
  have h1 := happrox u hu_sa hu2
  have h2 : ‖cfcₙ g v - cfcₙ f v‖ ≤ 1 / 128 := by
    rw [norm_sub_rev]; exact happrox v hv_sa hv2
  have h3 := hlip hu_sa hv_sa hu2 hv2
  have hlt : ‖u - v‖ < 1 / (64 * L) := lt_of_lt_of_le huv (min_le_right _ _)
  have h3' : L * ‖u - v‖ < 1 / 64 := by
    calc L * ‖u - v‖ < L * (1 / (64 * L)) := mul_lt_mul_of_pos_left hlt hL
      _ = 1 / 64 := by field_simp
  have hsplit : cfcₙ f u - cfcₙ f v =
      (cfcₙ f u - cfcₙ g u) + (cfcₙ g u - cfcₙ g v) + (cfcₙ g v - cfcₙ f v) := by abel
  rw [hsplit]
  calc ‖(cfcₙ f u - cfcₙ g u) + (cfcₙ g u - cfcₙ g v) + (cfcₙ g v - cfcₙ f v)‖
      ≤ ‖cfcₙ f u - cfcₙ g u‖ + ‖cfcₙ g u - cfcₙ g v‖ + ‖cfcₙ g v - cfcₙ f v‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < 1 / 128 + 1 / 64 + 1 / 128 := by linarith
    _ = 1 / 32 := by norm_num

private lemma norm_proj_eq_one_of_ne_zero {A : Type*} [NonUnitalCStarAlgebra A]
    {p : A} (hp : IsStarProjection p) (hp_ne : p ≠ 0) : ‖p‖ = 1 := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hsq : ‖p‖ * ‖p‖ = ‖p‖ := by
    rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  exact mul_left_cancel₀ hpos.ne' (hsq.trans (mul_one _).symm)

private lemma exists_nonzero_proj_of_near_proj_in_subalgebra {A : Type*}
    [NonUnitalCStarAlgebra A] (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
    {h p : A} (hhB : h ∈ B) (hh_sa : IsSelfAdjoint h) (hp : IsStarProjection p)
    (hp_ne : p ≠ 0) (hhp : ‖h - p‖ < 1 / 16) (hh_norm : ‖h‖ ≤ 17 / 16) :
    ∃ q ∈ B, IsStarProjection q ∧ q ≠ 0 := by
  have hp_norm : ‖p‖ = 1 := norm_proj_eq_one_of_ne_zero hp hp_ne
  have hsq_sub : ‖h * h - h‖ < 1 / 4 := by
    have hp2 : p * p = p := hp.isIdempotentElem.eq
    have hsplit : h * h - h = (h - p) * h + p * (h - p) + (p - h) := by
      calc h * h - h = (h - p) * h + p * (h - p) + (p * p - p) + (p - h) := by noncomm_ring
        _ = (h - p) * h + p * (h - p) + (p - h) := by rw [hp2, sub_self, add_zero]
    calc ‖h * h - h‖
        ≤ ‖(h - p) * h‖ + ‖p * (h - p)‖ + ‖p - h‖ :=
          (hsplit ▸ norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖h - p‖ * ‖h‖ + ‖p‖ * ‖h - p‖ + ‖h - p‖ := by
          rw [norm_sub_rev p h]; gcongr <;> exact norm_mul_le _ _
      _ < (1 / 16) * (17 / 16) + 1 * (1 / 16) + 1 / 16 := by
          rw [hp_norm]; nlinarith [norm_nonneg h, norm_nonneg (h - p)]
      _ < 1 / 4 := by norm_num
  have hsq_inr : ‖((h : Unitization ℂ A)) ^ 2 - (h : Unitization ℂ A)‖ < 1 / 4 := by
    rw [sq, ← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]
    exact hsq_sub
  let ind : ℝ → ℝ := (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)
  have hind0 : ind 0 = 0 := by simp [ind]
  have hnotMem : (1 / 2 : ℝ) ∉ spectrum ℝ (h : Unitization ℂ A) :=
    CStarAlgebra.one_half_notMem_spectrum_of_norm_sq_sub_lt (hh_sa.inr ℂ) hsq_inr
  have hcont_ind : ContinuousOn ind (quasispectrum ℝ h) := by
    classical
    have hnotMem_q : (1 / 2 : ℝ) ∉ quasispectrum ℝ h := by
      intro hmem
      have hmap : ((fun t : ℝ ↦ t ^ 2 - t) (1 / 2 : ℝ)) ∈
          quasispectrum ℝ (cfcₙ (fun t : ℝ ↦ t ^ 2 - t) h) := by
        rw [cfcₙ_map_quasispectrum (fun t : ℝ ↦ t ^ 2 - t) h (by fun_prop) (by simp) hh_sa]
        exact ⟨1 / 2, hmem, rfl⟩
      have heq : cfcₙ (fun t : ℝ ↦ t ^ 2 - t) h = h * h - h := by
        rw [cfcₙ_sub (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ t) h
            (continuous_pow 2).continuousOn (by simp) continuousOn_id rfl,
          cfcₙ_pow_succ_sp h hh_sa 1, npowSuccSP, npowSuccSP, cfcₙ_id' ℝ h hh_sa]
      rw [heq] at hmap
      have hh2_sa : IsSelfAdjoint (h * h) := by
        have h1 := IsSelfAdjoint.mul_star_self h
        rwa [hh_sa.star_eq] at h1
      have hle := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le
        (h * h - h) hmap (hh2_sa.sub hh_sa)
      norm_num at hle
      linarith
    dsimp [ind]
    rw [← Set.piecewise_eq_indicator]
    refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
    have hx2 : x = 1 / 2 := by
      have hfr : frontier (Set.Ioi (1 / 2 : ℝ)) = {1 / 2} := frontier_Ioi
      exact Set.mem_singleton_iff.mp (hfr ▸ hx.2)
    exact absurd (hx2 ▸ hx.1) hnotMem_q
  let q : A := cfcₙ ind h
  have hqB : q ∈ B := cfcₙ_mem ind hhB
  have hq_inr : (q : Unitization ℂ A) = CStarAlgebra.nearProjection (h : Unitization ℂ A) := by
    rw [Unitization.real_cfcₙ_eq_cfc_inr h ind hind0, CStarAlgebra.nearProjection_def]
  have hq_proj : IsStarProjection q := by
    have hp_inr : IsStarProjection (q : Unitization ℂ A) :=
      hq_inr ▸ CStarAlgebra.isStarProjection_nearProjection (h : Unitization ℂ A)
    exact ⟨Unitization.inr_injective (R := ℂ) (A := A)
      (by rw [Unitization.inr_mul]; exact hp_inr.isIdempotentElem.eq),
      Unitization.inr_injective (R := ℂ) (A := A)
      (by rw [Unitization.inr_star]; exact hp_inr.isSelfAdjoint.star_eq)⟩
  have hqh : ‖q - h‖ ≤ 2 * ‖h * h - h‖ := by
    rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, hq_inr]
    have hsq_eq : ‖((h : Unitization ℂ A)) ^ 2 - (h : Unitization ℂ A)‖ = ‖h * h - h‖ := by
      rw [sq, ← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]
    rw [← hsq_eq]
    exact CStarAlgebra.norm_nearProjection_sub_le (hh_sa.inr ℂ) hsq_inr
  have hqp : ‖q - p‖ < 1 := by
    calc ‖q - p‖ ≤ ‖q - h‖ + ‖h - p‖ := norm_sub_le_norm_sub_add_norm_sub q h p
      _ < 2 * (1 / 4) + 1 / 16 := by linarith
      _ < 1 := by norm_num
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    rw [hq0, zero_sub, norm_neg, hp_norm] at hqp
    linarith
  exact ⟨q, hqB, hq_proj, hq_ne⟩

end Helpers

/-! ### Preservation of Property $\mathrm{SP}$ under $\mathrm{gTA}\Omega$ (Theorem 3.5) -/

section MainTheorem

/-- **Theorem 3.5 (`\label{thm:3.5}`, general non-unital form)**: Let $\Omega$ be a class of
$C^*$-algebras having property $\mathrm{SP}$, and let $A \in \mathrm{gTA}\Omega$ be a simple
$C^*$-algebra. Then $A$ has property $\mathrm{SP}$. -/
theorem hasPropertySP_of_inGTA (Ω : NonUnitalCStarClass.{u})
    (hΩ_sp : ∀ (D : Type u) [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D],
      Ω D → HasPropertySP D)
    (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InGTA Ω A) :
    HasPropertySP A := by
  classical
  intro B hB_her hB_ne
  have : IsClosed (B : Set A) := hB_her.isClosed
  obtain ⟨x, hxB, hx_ne⟩ : ∃ x ∈ B, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hB_ne
    rw [← le_bot_iff]
    intro z hz
    rw [hall z hz]
    exact (⊥ : NonUnitalStarSubalgebra ℂ A).zero_mem
  let y : A := star x * x
  have hyB : y ∈ B := B.mul_mem (star_mem (s := B) hxB) hxB
  have hy_nn : 0 ≤ y := star_mul_self_nonneg x
  have hy_norm_pos : 0 < ‖y‖ := by
    rw [CStarRing.norm_star_mul_self, ← sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  let a : A := (‖y‖⁻¹ : ℝ) • y
  have haB : a ∈ B := by
    have hsmul : ((‖y‖⁻¹ : ℝ) : ℂ) • y = a := algebraMap_smul ℂ (‖y‖⁻¹ : ℝ) y
    exact hsmul ▸ B.smul_mem ((‖y‖⁻¹ : ℝ) : ℂ) hyB
  have ha_nn : 0 ≤ a := smul_nonneg (inv_nonneg.mpr hy_norm_pos.le) hy_nn
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm_pos.le),
      inv_mul_cancel₀ hy_norm_pos.ne']
  have ha_ne : a ≠ 0 := fun ha0 ↦ by rw [ha0, norm_zero] at ha_norm; norm_num at ha_norm
  let s : A := CFC.sqrt a
  have hs_nn : 0 ≤ s := CFC.sqrt_nonneg a
  have hsB : s ∈ B := cfcₙ_nnreal_mem NNReal.sqrt haB
  have hs_sq : s * s = a := (CFC.sqrt_eq_iff a s ha_nn hs_nn).mp rfl
  have hs_norm : ‖s‖ ≤ 1 := by
    have hsq : ‖s‖ ^ 2 = ‖a‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hs_nn.isSelfAdjoint.star_eq, hs_sq]
    nlinarith [norm_nonneg s]
  obtain ⟨δ_poly, hδ_poly, hδ_poly_le, hpoly_lip⟩ := exists_delta_cfcₙ_spCutoff_sub_lt
  let sqrtFun : ℝ → ℝ := fun t ↦ Real.sqrt (max t 0)
  have hsqrt_cont : Continuous sqrtFun :=
    Real.continuous_sqrt.comp (continuous_id.max continuous_const)
  have hsqrt0 : sqrtFun 0 = 0 := by simp [sqrtFun]
  obtain ⟨δ_comm, hδ_comm, hcomm_sqrt⟩ :=
    exists_delta_norm_cfcₙ_comm_lt (M := 2) zero_lt_two hsqrt_cont.continuousOn hsqrt0
      (ε := min (δ_poly / 8) (1 / 32)) (by positivity)
  let ε' : ℝ := min (1 / 32) (min (δ_poly / 8) δ_comm)
  have hε' : 0 < ε' := by positivity
  obtain ⟨D, hD_closed, g, hD_Ω, hgD, hg_nn, hg_norm, hcomm_g, hmem_g, _, hnorm_gag⟩ :=
    hA.2 ε' hε' ({a, s} : Finset A) a a ha_nn ha_ne ha_nn
  have ha_mem_F : a ∈ ({a, s} : Finset A) := by simp
  have hs_mem_F : s ∈ ({a, s} : Finset A) := by simp
  obtain ⟨w, hwD, hgw⟩ := (hmem_g s hs_mem_F).1
  have hw_norm : ‖w‖ ≤ 33 / 32 := by
    have hgs : ‖g * s‖ ≤ 1 := (norm_mul_le g s).trans (by nlinarith [norm_nonneg g, norm_nonneg s])
    have h1 : ‖w‖ ≤ ‖w - g * s‖ + ‖g * s‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub w (g * s) 0
    rw [norm_sub_rev] at hgw
    have hε'_le : ε' ≤ 1 / 32 := min_le_left _ _
    linarith
  let a'A : A := star w * w
  have ha'D_mem : a'A ∈ D := D.mul_mem (star_mem (s := D) hwD) hwD
  let a' : D := ⟨a'A, ha'D_mem⟩
  have ha'_nn : (0 : D) ≤ a' := star_mul_self_nonneg (⟨w, hwD⟩ : D)
  have ha'_norm : ‖a'‖ ≤ 2 := by
    change ‖star w * w‖ ≤ 2
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg w]
  let mA : A := s * (g * g) * s
  have hmA_nn : 0 ≤ mA := by
    have h1 : mA = star (g * s) * (g * s) := by
      rw [star_mul, hg_nn.isSelfAdjoint.star_eq, hs_nn.isSelfAdjoint.star_eq]
      simp only [mA, mul_assoc]
    rw [h1]
    exact star_mul_self_nonneg (g * s)
  have hmA_norm : ‖mA‖ ≤ 1 := by
    have h1 : mA = star (g * s) * (g * s) := by
      rw [star_mul, hg_nn.isSelfAdjoint.star_eq, hs_nn.isSelfAdjoint.star_eq]
      simp only [mA, mul_assoc]
    rw [h1, CStarRing.norm_star_mul_self]
    have hgs : ‖g * s‖ ≤ 1 := (norm_mul_le g s).trans (by nlinarith [norm_nonneg g, norm_nonneg s])
    nlinarith [norm_nonneg (g * s)]
  have hmA_sub_a' : ‖mA - a'A‖ < δ_poly := by
    have h1 : mA - a'A = star (g * s) * (g * s - w) + star (g * s - w) * w := by
      have h2 : mA = star (g * s) * (g * s) := by
        rw [star_mul, hg_nn.isSelfAdjoint.star_eq, hs_nn.isSelfAdjoint.star_eq]
        simp only [mA, mul_assoc]
      rw [h2]; dsimp [a'A]; rw [star_sub]; noncomm_ring
    have hgs : ‖g * s‖ ≤ 1 := (norm_mul_le g s).trans (by nlinarith [norm_nonneg g, norm_nonneg s])
    have hε'_poly : ε' ≤ δ_poly / 8 := (min_le_right _ _).trans (min_le_left _ _)
    calc ‖mA - a'A‖
        ≤ ‖star (g * s) * (g * s - w)‖ + ‖star (g * s - w) * w‖ := h1 ▸ norm_add_le _ _
      _ ≤ ‖star (g * s)‖ * ‖g * s - w‖ + ‖star (g * s - w)‖ * ‖w‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖g * s‖ * ‖g * s - w‖ + ‖g * s - w‖ * ‖w‖ := by rw [norm_star, norm_star]
      _ < 1 * (δ_poly / 8) + (δ_poly / 8) * (33 / 32) := by
          have hlt : ‖g * s - w‖ < δ_poly / 8 := lt_of_lt_of_le hgw hε'_poly
          nlinarith [norm_nonneg (g * s), norm_nonneg (g * s - w), norm_nonneg w]
      _ < δ_poly := by linarith
  have hmA_sub_gag : ‖mA - g * a * g‖ < 1 / 8 := by
    have hgs_comm : ‖g * s - s * g‖ < min (δ_poly / 8) (1 / 32) := by
      have hcomm_a : ‖a * g - g * a‖ < δ_comm :=
        lt_of_lt_of_le (hcomm_g a ha_mem_F) ((min_le_right _ _).trans (min_le_right _ _))
      have hsqrt_eq : cfcₙ sqrtFun a = s := by
        refine ((CFC.sqrt_eq_iff a (cfcₙ sqrtFun a) ha_nn
          (cfcₙ_nonneg fun t _ ↦ Real.sqrt_nonneg _)).mpr ?_).symm
        rw [← cfcₙ_mul sqrtFun sqrtFun a hsqrt_cont.continuousOn hsqrt0
          hsqrt_cont.continuousOn hsqrt0]
        have hcongr : cfcₙ (fun t ↦ sqrtFun t * sqrtFun t) a = cfcₙ (fun t : ℝ ↦ t) a := by
          refine cfcₙ_congr fun t ht ↦ ?_
          have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha_nn t ht
          dsimp [sqrtFun]
          rw [max_eq_left ht0, Real.mul_self_sqrt ht0]
        rw [hcongr, cfcₙ_id' ℝ a ha_nn.isSelfAdjoint]
      rw [← hsqrt_eq, norm_sub_rev]
      exact hcomm_sqrt ha_nn.isSelfAdjoint (ha_norm.le.trans one_le_two)
        (hg_norm.trans one_le_two) hcomm_a
    have hsplit : mA - g * a * g =
        (s * g - g * s) * (g * s) + (g * s) * (g * s - s * g) := by
      dsimp [mA]; rw [← hs_sq]; noncomm_ring
    have hgs : ‖g * s‖ ≤ 1 := (norm_mul_le g s).trans (by nlinarith [norm_nonneg g, norm_nonneg s])
    have hgs_lt : ‖g * s - s * g‖ < 1 / 32 := lt_of_lt_of_le hgs_comm (min_le_right _ _)
    calc ‖mA - g * a * g‖
        ≤ ‖(s * g - g * s) * (g * s)‖ + ‖(g * s) * (g * s - s * g)‖ := hsplit ▸ norm_add_le _ _
      _ ≤ ‖s * g - g * s‖ * ‖g * s‖ + ‖g * s‖ * ‖g * s - s * g‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ < (1 / 32) * 1 + 1 * (1 / 32) := by
          rw [norm_sub_rev (s * g) (g * s)]
          nlinarith [norm_nonneg (g * s), norm_nonneg (g * s - s * g)]
      _ < 1 / 8 := by norm_num
  have ha'_norm_ge : 5 / 16 < ‖a'A‖ := by
    have hgag : 31 / 32 ≤ ‖g * a * g‖ := by
      have hε'_le : ε' ≤ 1 / 32 := min_le_left _ _
      linarith
    have htri : ‖g * a * g‖ ≤ ‖g * a * g - mA‖ + ‖mA - a'A‖ + ‖a'A‖ := by
      have h1 : g * a * g = (g * a * g - mA) + (mA - a'A) + a'A := by abel
      calc ‖g * a * g‖
          = ‖(g * a * g - mA) + (mA - a'A) + a'A‖ := by rw [← h1]
        _ ≤ ‖(g * a * g - mA) + (mA - a'A)‖ + ‖a'A‖ := norm_add_le _ _
        _ ≤ ‖g * a * g - mA‖ + ‖mA - a'A‖ + ‖a'A‖ := add_le_add (norm_add_le _ _) le_rfl
    rw [norm_sub_rev (g * a * g) mA] at htri
    linarith
  let c : D := CStarAlgebra.cutDown (2 * ((1 / 8 : ℝ) / 2)) a'
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hcut_norm : ‖c - a'‖ ≤ 2 * ((1 / 8 : ℝ) / 2) :=
      CStarAlgebra.norm_cutDown_sub_self_le (ε := 2 * ((1 / 8 : ℝ) / 2)) ha'_nn (by positivity)
    rw [hc0, zero_sub, norm_neg] at hcut_norm
    change ‖a'A‖ ≤ 2 * ((1 / 8 : ℝ) / 2) at hcut_norm
    norm_num at hcut_norm ha'_norm_ge
    linarith
  have hgen_ne : CStarAlgebra.hereditaryGen (CStarAlgebra.cutDown_nonneg
      (2 * ((1 / 8 : ℝ) / 2)) a') ≠ ⊥ := by
    intro hbot
    have hc_mem : c ∈ CStarAlgebra.hereditaryGen (CStarAlgebra.cutDown_nonneg
        (2 * ((1 / 8 : ℝ) / 2)) a') :=
      CStarAlgebra.self_mem_hereditaryGen _
    rw [hbot] at hc_mem
    have hbot_le : (⊥ : NonUnitalStarSubalgebra ℂ ↥D) ≤
        { carrier := {(0 : ↥D)}
          mul_mem' := by simp
          add_mem' := by simp
          zero_mem' := rfl
          smul_mem' := by simp
          star_mem' := by simp } := bot_le
    exact hc_ne (hbot_le hc_mem)
  obtain ⟨pD, hpD_mem, hpD_proj, hpD_ne⟩ := hΩ_sp D hD_Ω
    (CStarAlgebra.hereditaryGen (CStarAlgebra.cutDown_nonneg (2 * ((1 / 8 : ℝ) / 2)) a'))
    (CStarAlgebra.isHereditary_hereditaryGen _) hgen_ne
  have hfpD : cfcₙ (spCutoff (1 / 8)) a' * pD = pD ∧ pD * cfcₙ (spCutoff (1 / 8)) a' = pD :=
    spCutoff_mul_eq_self_of_mem_hereditaryGen (by norm_num) a' hpD_mem
  let p : A := (pD : A)
  have hp_proj : IsStarProjection p :=
    ⟨congrArg Subtype.val hpD_proj.isIdempotentElem.eq,
     congrArg Subtype.val hpD_proj.isSelfAdjoint.star_eq⟩
  have hp_ne : p ≠ 0 := fun hp0 ↦ hpD_ne (Subtype.ext hp0)
  have hp_norm : ‖p‖ = 1 := norm_proj_eq_one_of_ne_zero hp_proj hp_ne
  have hfpA : cfcₙ (spCutoff (1 / 8)) a'A * p = p ∧ p * cfcₙ (spCutoff (1 / 8)) a'A = p := by
    have h1 := congrArg Subtype.val hfpD.1
    have h2 := congrArg Subtype.val hfpD.2
    rw [D.coe_mul, coe_cfcₙ_continuous_subalgebra D (continuous_spCutoff (1 / 8))
      (spCutoff_zero (by norm_num)) a' ha'_nn.isSelfAdjoint] at h1 h2
    exact ⟨h1, h2⟩
  let H : NonUnitalStarSubalgebra ℂ A := CStarAlgebra.hereditaryGen ha_nn
  have hH_her : H.IsHereditary := CStarAlgebra.isHereditary_hereditaryGen ha_nn
  have hH_le_B : H ≤ B := (CStarAlgebra.hereditaryGen_le_iff ha_nn hB_her).mpr haB
  have hsH : s ∈ H := cfcₙ_nnreal_mem NNReal.sqrt (CStarAlgebra.self_mem_hereditaryGen ha_nn)
  let yA : A := cfcₙ (spCutoff (1 / 8)) mA
  have hyA_sa : IsSelfAdjoint yA := IsSelfAdjoint.cfcₙ
  have hyA_norm : ‖yA‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (spCutoff_nonneg (1 / 8) t)]
    exact spCutoff_le_one (1 / 8) t
  have hmAH : mA ∈ H := hH_her.mul_mem_sandwich hsH hsH (g * g)
  have hyAH : yA ∈ H := cfcₙ_mem (spCutoff (1 / 8)) hmAH
  have ha'A_sa : IsSelfAdjoint a'A := congrArg Subtype.val ha'_nn.isSelfAdjoint.star_eq
  have hyA_sub_fa' : ‖yA - cfcₙ (spCutoff (1 / 8)) a'A‖ < 1 / 32 :=
    hpoly_lip hmA_nn.isSelfAdjoint ha'A_sa
      (hmA_norm.trans one_le_two) ha'_norm hmA_sub_a'
  let h : A := yA * p * yA
  have hhH : h ∈ H := hH_her.mul_mem_sandwich hyAH hyAH p
  have hh_sa : IsSelfAdjoint h := by
    dsimp [h]
    rw [IsSelfAdjoint, star_mul, star_mul, hyA_sa.star_eq, hp_proj.isSelfAdjoint.star_eq,
      mul_assoc]
  have hhp : ‖h - p‖ < 1 / 16 := by
    let fa' : A := cfcₙ (spCutoff (1 / 8)) a'A
    have hp_eq : p = fa' * p * fa' := by
      rw [hfpA.1, hfpA.2]
    have hsplit : h - p = (yA - fa') * (p * yA) + (fa' * p) * (yA - fa') := by
      dsimp [h]; nth_rw 2 [hp_eq]; noncomm_ring
    have hpy : ‖p * yA‖ ≤ 1 := (norm_mul_le p yA).trans (by nlinarith [norm_nonneg yA])
    have hfap : ‖fa' * p‖ = 1 := by rw [hfpA.1, hp_norm]
    calc ‖h - p‖
        ≤ ‖(yA - fa') * (p * yA)‖ + ‖(fa' * p) * (yA - fa')‖ := hsplit ▸ norm_add_le _ _
      _ ≤ ‖yA - fa'‖ * ‖p * yA‖ + ‖fa' * p‖ * ‖yA - fa'‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ < (1 / 32) * 1 + 1 * (1 / 32) := by
          rw [hfap]
          nlinarith [norm_nonneg (yA - fa'), norm_nonneg (p * yA)]
      _ = 1 / 16 := by norm_num
  have hh_norm : ‖h‖ ≤ 17 / 16 := by
    have h1 : ‖h‖ ≤ ‖h - p‖ + ‖p‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub h p 0
    linarith
  obtain ⟨q, hqH, hq_proj, hq_ne⟩ :=
    exists_nonzero_proj_of_near_proj_in_subalgebra H hhH hh_sa hp_proj hp_ne hhp hh_norm
  exact ⟨q, hH_le_B hqH, hq_proj, hq_ne⟩

/-- **Theorem 3.5 (`\label{thm:3.5}`, unital specialization)**: Let $\Omega$ be a class of
$C^*$-algebras having property $\mathrm{SP}$, and let $A \in \mathrm{gTA}\Omega$ be a simple
unital $C^*$-algebra. Then $A$ has property $\mathrm{SP}$. -/
theorem hasPropertySP_of_inGTA_unital (Ω : NonUnitalCStarClass.{u})
    (hΩ_sp : ∀ (D : Type u) [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D],
      Ω D → HasPropertySP D)
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InGTA Ω A) :
    HasPropertySP A :=
  hasPropertySP_of_inGTA Ω hΩ_sp A hA

end MainTheorem

end Papers.arxiv_2310_12548
