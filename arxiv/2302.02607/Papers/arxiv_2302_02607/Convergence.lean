module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Wilder Lavington, Sharan Vaswani,
   Reza Babanezhad, Mark Schmidt, Nicolas Le Roux, "Target-based Surrogates for Stochastic
   Optimization", arXiv:2302.02607 (v1), https://arxiv.org/abs/2302.02607v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02607.Defs
public import Papers.arxiv_2302_02607.HelperLemmas
public import Papers.arxiv_2302_02607.TargetEquivalence
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Target-based Surrogates for Stochastic Optimization: Convergence Analysis

Formalizes the stochastic surrogate optimization (SSO) target-space trajectory and the general,
constant, and exponential step-size convergence bounds (`Sections/Stochastic.tex`,
`prop:gd_sc_bnd`) for `arXiv:2302.02607v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_02607.zSeq`, `zBarSeq`, `ssoAlg1ParamSeq`, `ssoAlg1TargetSeq`,
  `ssoAlg1TargetSeq_eq_zSeq`: adapted inexact target-space trajectory, exact Euclidean projected
  trajectory, and concrete inner-GD trajectory.
- `Papers.arxiv_2302_02607.sso_general_convergence_bound`: general step-size convergence bound
  with square-root contraction factor on the projection-error sum.
- `Papers.arxiv_2302_02607.sso_constant_stepsize_bound`: constant step-size convergence bound
  (`η_t = 1 / (2 L n)`).
- `Papers.arxiv_2302_02607.sso_exponential_stepsize_bound`: repaired exponential step-size
  convergence bounds (`η_t = α ^ t / (2 L n)`).

## Source correspondence

- `Sections/Stochastic.tex` (`sec:convergence`, `prop:gd_sc_bnd`) and `Appendix/Proofs.tex`
  (`app:scpro`, lines 151-290): general, constant, and exponential step-size convergence bounds.

## Formalization Notes

Two compiled statement displays in `Sections/Stochastic.tex` (`prop:gd_sc_bnd`, lines 43 and 54)
are repaired here; genuine-carrier counterexamples and the two-sample intended-domain witness live
in `Papers.arxiv_2302_02607.ConvergenceWitnesses` and `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02607

open Filter Set Topology TauCeti PaperLib
open scoped BigOperators InnerProductSpace

section Trajectory
variable {Z : Type*} {n : ℕ} (z₁ : Z) (approxStep : ∀ t : ℕ, (Fin t → Fin n) → Fin n → Z)

/-- Adapted `t`-step inexact target-space SSO trajectory over sample histories `Fin t → Fin n`. -/
def zSeq : ∀ t : ℕ, (Fin t → Fin n) → Z
  | 0, _ => z₁
  | t + 1, ω => approxStep t (Fin.init ω) (ω (Fin.last t))

@[simp] theorem zSeq_zero (ω : Fin 0 → Fin n) : zSeq z₁ approxStep 0 ω = z₁ := by rfl
@[simp] theorem zSeq_succ (t : ℕ) (ω : Fin (t + 1) → Fin n) :
    zSeq z₁ approxStep (t + 1) ω = approxStep t (Fin.init ω) (ω (Fin.last t)) := by rfl
theorem zSeq_snoc (t : ℕ) (ω₀ : Fin t → Fin n) (i : Fin n) :
    zSeq z₁ approxStep (t + 1) (Fin.snoc ω₀ i) = approxStep t ω₀ i := by
  rw [zSeq_succ, Fin.init_snoc, Fin.snoc_last]

end Trajectory

section ExactProjTrajectory
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {n : ℕ}
  (ZSet : Set Z) (gradLi : Fin n → Z → Z) (ηPrime : ℕ → ℝ) (z₁ : Z)
  (approxStep : ∀ t : ℕ, (Fin t → Fin n) → Fin n → Z)

/-- Exact Euclidean projected target-space SGD iterate `z̄_{t+1}` at outer step `t + 1`. -/
def zBarSeq (t : ℕ) (ω : Fin (t + 1) → Fin n) : Z :=
  let zt := zSeq z₁ approxStep t (Fin.init ω)
  Optimization.convexProj ZSet (zt - ηPrime (t + 1) • gradLi (ω (Fin.last t)) zt)

lemma zBarSeq_def (t : ℕ) (ω : Fin (t + 1) → Fin n) :
    zBarSeq ZSet gradLi ηPrime z₁ approxStep t ω =
      Optimization.convexProj ZSet (zSeq z₁ approxStep t (Fin.init ω) -
        ηPrime (t + 1) • gradLi (ω (Fin.last t)) (zSeq z₁ approxStep t (Fin.init ω))) := by rfl

@[simp] theorem zBarSeq_snoc (t : ℕ) (ω₀ : Fin t → Fin n) (i : Fin n) :
    zBarSeq ZSet gradLi ηPrime z₁ approxStep t (Fin.snoc ω₀ i) = Optimization.convexProj ZSet
      (zSeq z₁ approxStep t ω₀ - ηPrime (t + 1) • gradLi i (zSeq z₁ approxStep t ω₀)) := by
  rw [zBarSeq_def, Fin.init_snoc, Fin.snoc_last]

end ExactProjTrajectory

section Alg1Trajectory
variable {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] {n : ℕ} (f : Θ → EuclideanSpace ℝ (Fin n))
  (gradSurr : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → Θ → Θ) (η αInner : ℕ → ℝ) (m : ℕ → ℕ)
  (θ₁ : Θ)

/-- Concrete stochastic target-surrogate parameter-space trajectory via `innerGDLoop`. -/
def ssoAlg1ParamSeq : ∀ t : ℕ, (Fin t → Fin n) → Θ
  | 0, _ => θ₁
  | t + 1, ω => let θt := ssoAlg1ParamSeq t (Fin.init ω)
      innerGDLoop (gradSurr (η (t + 1)) (f θt) (ω (Fin.last t))) (αInner (t + 1)) (m (t + 1)) θt

@[simp] theorem ssoAlg1ParamSeq_zero (ω : Fin 0 → Fin n) :
    ssoAlg1ParamSeq f gradSurr η αInner m θ₁ 0 ω = θ₁ := by rfl
@[simp] theorem ssoAlg1ParamSeq_succ (t : ℕ) (ω : Fin (t + 1) → Fin n) :
    ssoAlg1ParamSeq f gradSurr η αInner m θ₁ (t + 1) ω =
      let θt := ssoAlg1ParamSeq f gradSurr η αInner m θ₁ t (Fin.init ω)
      innerGDLoop (gradSurr (η (t + 1)) (f θt) (ω (Fin.last t)))
        (αInner (t + 1)) (m (t + 1)) θt := by rfl

/-- Target-space trajectory `z_{t+1} = f(θ_{t+1})` induced by `ssoAlg1ParamSeq`. -/
def ssoAlg1TargetSeq (t : ℕ) (ω : Fin t → Fin n) : EuclideanSpace ℝ (Fin n) :=
  f (ssoAlg1ParamSeq f gradSurr η αInner m θ₁ t ω)

lemma ssoAlg1TargetSeq_def (t : ℕ) (ω : Fin t → Fin n) :
    ssoAlg1TargetSeq f gradSurr η αInner m θ₁ t ω =
      f (ssoAlg1ParamSeq f gradSurr η αInner m θ₁ t ω) := by rfl

/-- `ssoAlg1TargetSeq` is an instance of the general adapted target-space trajectory `zSeq`. -/
theorem ssoAlg1TargetSeq_eq_zSeq (t : ℕ) (ω : Fin t → Fin n) :
    ssoAlg1TargetSeq f gradSurr η αInner m θ₁ t ω = zSeq (f θ₁) (fun s ω₀ i ↦
      let θs := ssoAlg1ParamSeq f gradSurr η αInner m θ₁ s ω₀
      f (innerGDLoop (gradSurr (η (s + 1)) (f θs) i) (αInner (s + 1)) (m (s + 1)) θs)) t ω := by
  cases t <;> rfl

end Alg1Trajectory

private lemma expect_snoc {n t : ℕ} (φ : (Fin (t + 1) → Fin n) → ℝ) :
    (𝔼 ω : Fin (t + 1) → Fin n, φ ω) =
      𝔼 ω₀ : Fin t → Fin n, 𝔼 i : Fin n, φ (Fin.snoc ω₀ i) := by
  let e : (Fin n × (Fin t → Fin n)) ≃ (Fin (t + 1) → Fin n) := Fin.snocEquiv fun _ ↦ Fin n
  have hsum : (∑ ω, φ ω) = ∑ ω₀ : Fin t → Fin n, ∑ i : Fin n, φ (Fin.snoc ω₀ i) := by
    rw [← Equiv.sum_comp e φ]; exact Fintype.sum_prod_type_right _
  have hcard : (Fintype.card (Fin (t + 1) → Fin n) : ℝ) =
      (Fintype.card (Fin t → Fin n) : ℝ) * (Fintype.card (Fin n) : ℝ) := by
    rw [← Nat.cast_mul, mul_comm, ← Fintype.card_prod, Fintype.card_congr e]
  simp only [expect_univ_eq_inv_card_mul, ← Finset.mul_sum, hsum, hcard, mul_inv_rev]
  rw [mul_comm ((Fintype.card (Fin n) : ℝ)⁻¹), mul_assoc]

private lemma mu_le_L_of_nontrivial {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [Nontrivial Z] {n : ℕ} [NeZero n] {L μ : ℝ} {ℓ : Z → ℝ} {gradL : Z → Z}
    {ℓi : Fin n → Z → ℝ} {gradLi : Fin n → Z → Z} (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i))
    (hsc : StrongConvexOn univ μ ℓ) : μ ≤ L := by
  have havg : HasLipschitzGrad L ℓ gradL := by
    have h := hasLipschitzGrad_expect (hsmooth 0).nonneg hsmooth (fun _ ↦ le_rfl)
    rwa [funext fun z ↦ (hℓ z).symm, funext fun z ↦ (hgradL z).symm] at h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  have hlow := mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hsc havg.hasFDerivAt x y
  have hup : ⟪gradL x - gradL y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (havg.lipschitz x y) (norm_nonneg _)).trans_eq (by ring))
  exact le_of_mul_le_mul_right (hlow.trans hup) (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy))

private lemma Icc_succ_right_eq_insert {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma prod_Icc_split {f : ℕ → ℝ} {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    (∏ i ∈ Finset.Icc a b, f i) * (∏ i ∈ Finset.Icc (b + 1) c, f i) =
      ∏ i ∈ Finset.Icc a c, f i := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_Icc] at h1 h2; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma unroll_linear_rec {E a b : ℕ → ℝ} {T : ℕ} (ha : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t)
    (hstep : ∀ t, 1 ≤ t → t ≤ T → E t ≤ a t * E (t - 1) + b t) :
    ∀ τ ≤ T, E τ ≤ (∏ i ∈ Finset.Icc 1 τ, a i) * E 0 +
      ∑ t ∈ Finset.Icc 1 τ, (∏ i ∈ Finset.Icc (t + 1) τ, a i) * b t := by
  intro τ hτT; induction τ with
  | zero => simp
  | succ τ ih =>
    have hrec := hstep (τ + 1) (by omega) hτT; simp only [Nat.add_sub_cancel] at hrec
    have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hτT))
      (ha (τ + 1) (Finset.mem_Icc.mpr ⟨by omega, hτT⟩))
    have hni : τ + 1 ∉ Finset.Icc 1 τ := by simp only [Finset.mem_Icc]; omega
    rw [Icc_succ_right_eq_insert (by omega), Finset.prod_insert hni, Finset.sum_insert hni,
      show Finset.Icc (τ + 2) (τ + 1) = ∅ by ext; simp, Finset.prod_empty, one_mul,
      show ∑ t ∈ Finset.Icc 1 τ, (∏ i ∈ Finset.Icc (t + 1) (τ + 1), a i) * b t =
        a (τ + 1) * ∑ t ∈ Finset.Icc 1 τ, (∏ i ∈ Finset.Icc (t + 1) τ, a i) * b t by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
          have := (Finset.mem_Icc.mp ht).2; rw [Icc_succ_right_eq_insert (by omega),
            Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring]
    linarith

private lemma unroll_and_schmidt_bound {u E a c : ℕ → ℝ} {ε : ℝ} {T : ℕ}
    (hu0 : ∀ τ, 0 ≤ u τ) (hE0 : E 0 = u 0 ^ 2) (husq : ∀ τ, 1 ≤ τ → τ ≤ T → u τ ^ 2 ≤ E τ)
    (ha : ∀ t ∈ Finset.Icc 1 T, 0 < a t) (hc : ∀ t ∈ Finset.Icc 1 T, 0 ≤ c t) (hε : 0 ≤ ε)
    (hstep : ∀ t, 1 ≤ t → t ≤ T → E t ≤ a t * E (t - 1) + c t + 2 * ε * u t) :
    u T ≤ Real.sqrt ((∏ i ∈ Finset.Icc 1 T, a i) * u 0 ^ 2 +
        ∑ t ∈ Finset.Icc 1 T, (∏ i ∈ Finset.Icc (t + 1) T, a i) * c t) +
      2 * ε * ∑ t ∈ Finset.Icc 1 T, ∏ i ∈ Finset.Icc (t + 1) T, Real.sqrt (a i) := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp [Real.sqrt_sq (hu0 0)]
  · let P : ℕ → ℝ := fun τ ↦ ∏ i ∈ Finset.Icc 1 (min τ T), a i
    have hP_pos : ∀ τ, 0 < P τ := fun τ ↦ Finset.prod_pos fun i hi ↦ ha i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (min_le_right τ T)⟩)
    have hP_mul : ∀ {t τ}, 1 ≤ t → t ≤ τ → τ ≤ T →
        P t * (∏ i ∈ Finset.Icc (t + 1) τ, a i) = P τ := fun {t τ} ht1 htτ hτT ↦ by
      simp only [P, min_eq_left (htτ.trans hτT), min_eq_left hτT]
      exact prod_Icc_split (by omega) htτ
    let v : ℕ → ℝ := fun τ ↦ if τ ≤ T then (Real.sqrt (P τ))⁻¹ * u τ else 0
    let S : ℕ → ℝ := fun τ ↦ u 0 ^ 2 + ∑ t ∈ Finset.Icc 1 (min τ T), c t / P t
    let lam : ℕ → ℝ := fun t ↦ if t ≤ T then 2 * ε * (Real.sqrt (P t))⁻¹ else 0
    have hv0 : ∀ τ, 0 ≤ v τ := fun τ ↦ by
      dsimp only [v]; split_ifs
      · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hu0 τ)
      · exact le_rfl
    have hS_mono : Monotone S := fun m n hmn ↦ add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_min_right T hmn))
        fun t ht _ ↦ div_nonneg (hc t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
          (Finset.mem_Icc.mp ht).2.trans (min_le_right n T)⟩)) (hP_pos t).le)
    have hS0 : v 0 ^ 2 ≤ S 0 := by dsimp only [v, S, P]; simp
    have hlam0 : ∀ t, 1 ≤ t → 0 ≤ lam t := fun t _ ↦ by
      dsimp only [lam]; split_ifs
      · exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      · exact le_rfl
    have hunroll := unroll_linear_rec (E := E) (a := a) (b := fun t ↦ c t + 2 * ε * u t)
      (fun t ht ↦ (ha t ht).le) (fun t ht1 htT ↦ by linarith [hstep t ht1 htT])
    have hrec : ∀ τ, 1 ≤ τ → v τ ^ 2 ≤ S τ + ∑ t ∈ Finset.Icc 1 τ, lam t * v t := by
      intro τ hτ1; by_cases hτT : τ ≤ T
      · have hub := (husq τ hτ1 hτT).trans (hunroll τ hτT)
        rw [hE0, ← show P τ = ∏ i ∈ Finset.Icc 1 τ, a i by simp [P, min_eq_left hτT]] at hub
        rw [show v τ = (Real.sqrt (P τ))⁻¹ * u τ from ite_eq_left_iff.mpr (absurd hτT),
          mul_pow, inv_pow, Real.sq_sqrt (hP_pos τ).le, ← div_eq_inv_mul]
        refine (div_le_div_of_nonneg_right hub (hP_pos τ).le).trans_eq ?_
        dsimp only [S]; rw [min_eq_left hτT, add_div, mul_div_cancel_left₀ _ (hP_pos τ).ne',
          Finset.sum_div, add_assoc]; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        obtain ⟨ht1, htτ⟩ := Finset.mem_Icc.mp ht; have htT := htτ.trans hτT
        have htail : 0 < ∏ i ∈ Finset.Icc (t + 1) τ, a i := Finset.prod_pos fun i hi ↦ ha i
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
            (Finset.mem_Icc.mp hi).2.trans hτT⟩)
        have hssq : (Real.sqrt (P t))⁻¹ * (Real.sqrt (P t))⁻¹ = (P t)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (hP_pos t).le]
        rw [show lam t = 2 * ε * (Real.sqrt (P t))⁻¹ from ite_eq_left_iff.mpr (absurd htT),
          show v t = (Real.sqrt (P t))⁻¹ * u t from ite_eq_left_iff.mpr (absurd htT),
          ← hP_mul ht1 htτ hτT, mul_comm (P t), mul_div_mul_left _ _ htail.ne', add_div,
          div_eq_mul_inv, div_eq_mul_inv]; linear_combination 2 * ε * u t * hssq.symm
      · dsimp only [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτT, sq, zero_mul]
        exact add_nonneg ((sq_nonneg (v 0)).trans (hS0.trans (hS_mono (Nat.zero_le τ))))
          (Finset.sum_nonneg fun t ht ↦ mul_nonneg (hlam0 t (Finset.mem_Icc.mp ht).1) (hv0 t))
    have hmul := mul_le_mul_of_nonneg_left
      (schmidt_quadratic_recursion_bound_add_sqrt hv0 hS_mono hS0 hlam0 hrec hTpos)
      (Real.sqrt_nonneg (P T))
    have hPT : P T = ∏ i ∈ Finset.Icc 1 T, a i := by simp [P]
    have hlhs : Real.sqrt (P T) * v T = u T := by
      dsimp only [v]; rw [ite_eq_left_iff.mpr (absurd le_rfl), ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hP_pos T)).ne', one_mul]
    have herr_sum : Real.sqrt (P T) * (∑ t ∈ Finset.Icc 1 T, lam t) =
        2 * ε * ∑ t ∈ Finset.Icc 1 T, ∏ i ∈ Finset.Icc (t + 1) T, Real.sqrt (a i) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
      have hps : Real.sqrt (P T) =
          Real.sqrt (P t) * ∏ i ∈ Finset.Icc (t + 1) T, Real.sqrt (a i) := by
        rw [← hP_mul ht1 htT le_rfl, Real.sqrt_mul (hP_pos t).le, Real.sqrt_prod _ fun i hi ↦
          (ha i (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
            (Finset.mem_Icc.mp hi).2⟩)).le]
      dsimp only [lam]; rw [ite_eq_left_iff.mpr (absurd htT), hps]
      field_simp [(Real.sqrt_pos.mpr (hP_pos t)).ne']
    have hS_sqrt : Real.sqrt (P T) * Real.sqrt (S T) = Real.sqrt ((∏ i ∈ Finset.Icc 1 T, a i) *
        u 0 ^ 2 + ∑ t ∈ Finset.Icc 1 T, (∏ i ∈ Finset.Icc (t + 1) T, a i) * c t) := by
      rw [← Real.sqrt_mul (hP_pos T).le]; congr 1; dsimp only [S]
      rw [min_self, mul_add, hPT, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_; obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
      rw [← hPT, ← hP_mul ht1 htT le_rfl]; field_simp [(hP_pos t).ne']
    linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_; rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sum_prod_const_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, ∏ _i ∈ Finset.Icc (t + 1) T, r) ≤ 1 / (1 - r) := by
  have htel := prod_one_sub_add_sum_mul_prod (fun _ ↦ 1 - r) T
  simp only [sub_sub_cancel, ← Finset.mul_sum] at htel
  have hprod0 : 0 ≤ ∏ _i ∈ Finset.Icc 1 T, r := Finset.prod_nonneg fun _ _ ↦ hr0
  exact (le_div_iff₀ (sub_pos.mpr hr1)).mpr (by linarith)

section ConvergenceBounds
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} [NeZero n] {ZSet : Set Z} {L μ ε : ℝ} {ℓ : Z → ℝ} {gradL : Z → Z}
  {ℓi : Fin n → Z → ℝ} {gradLi : Fin n → Z → Z} {zStar : Z}

/-- General step-size convergence bound for stochastic surrogate optimization (inexact projected
target-space SGD), proved with `∏ i ∈ Finset.Icc (t + 1) T, Real.sqrt (1 - μ * ηPrime i)`. -/
theorem sso_general_convergence_bound (hZcl : IsClosed ZSet) (hZconv : Convex ℝ ZSet)
    (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hL : 0 < L) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ℓi i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i)) (hsc : StrongConvexOn univ μ ℓ)
    (hzStar : zStar ∈ ZSet) (hmin : IsMinOn ℓ ZSet zStar)
    (z₁ : Z) (approxStep : ∀ t : ℕ, (Fin t → Fin n) → Fin n → Z) {ηPrime : ℕ → ℝ} {T : ℕ}
    (hη0 : ∀ t ∈ Finset.Icc 1 T, 0 ≤ ηPrime t) (hηL : ∀ t ∈ Finset.Icc 1 T, ηPrime t ≤ 1 / (2 * L))
    (hε : 0 ≤ ε) (herr : ∀ t : ℕ, t < T → ∀ ω : Fin (t + 1) → Fin n,
      projError (zSeq z₁ approxStep (t + 1) ω) (zBarSeq ZSet gradLi ηPrime z₁ approxStep t ω) ≤ ε) :
    (𝔼 ω : Fin T → Fin n, ‖zSeq z₁ approxStep T ω - zStar‖) ≤
      Real.sqrt ((∏ i ∈ Finset.Icc 1 T, (1 - μ * ηPrime i)) * ‖z₁ - zStar‖ ^ 2 +
          2 * targetGradNoiseSq gradL gradLi zStar *
            ∑ t ∈ Finset.Icc 1 T, (∏ i ∈ Finset.Icc (t + 1) T, (1 - μ * ηPrime i)) *
              (ηPrime t) ^ 2) +
        2 * ε * ∑ t ∈ Finset.Icc 1 T, ∏ i ∈ Finset.Icc (t + 1) T, Real.sqrt (1 - μ * ηPrime i) := by
  rcases subsingleton_or_nontrivial Z with hsub | hnontriv
  · have h0 : ∀ x y : Z, ‖x - y‖ = 0 := fun x y ↦ by rw [Subsingleton.elim x y, sub_self, norm_zero]
    have hσ0 : targetGradNoiseSq gradL gradLi zStar = 0 := by rw [targetGradNoiseSq_def]; simp [h0]
    simp only [h0, Finset.expect_const Finset.univ_nonempty, hσ0, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, Real.sqrt_zero, zero_add]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  · let u : ℕ → ℝ := fun τ ↦ 𝔼 ω : Fin τ → Fin n, ‖zSeq z₁ approxStep τ ω - zStar‖
    let E : ℕ → ℝ := fun τ ↦ 𝔼 ω : Fin τ → Fin n, ‖zSeq z₁ approxStep τ ω - zStar‖ ^ 2
    let ρ : ℕ → ℝ := fun t ↦ 1 - μ * ηPrime t; let σSq : ℝ := targetGradNoiseSq gradL gradLi zStar
    have hσ0 : 0 ≤ σSq := by
      dsimp only [σSq]; rw [targetGradNoiseSq_def]; exact expect_univ_nonneg fun _ ↦ sq_nonneg _
    have hμL : μ ≤ L := mu_le_L_of_nontrivial hℓ hgradL hsmooth hsc
    have hρ_pos : ∀ t ∈ Finset.Icc 1 T, 0 < ρ t := fun t ht ↦ by
      dsimp only [ρ]; have h0 := hη0 t ht
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp (hηL t ht)
      rcases le_or_gt μ 0 with hμ0 | hμ0 <;> nlinarith
    have hu0 : ∀ τ, 0 ≤ u τ := fun τ ↦ expect_univ_nonneg fun _ ↦ norm_nonneg _
    have hu0_eq : u 0 = ‖z₁ - zStar‖ := by dsimp only [u]; simp
    have hstep : ∀ t, 1 ≤ t → t ≤ T →
        E t ≤ ρ t * E (t - 1) + 2 * σSq * (ηPrime t) ^ 2 + 2 * ε * u t := by
      intro t ht1 htT; obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
      simp only [Nat.add_sub_cancel]
      have htm : s + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ht1, htT⟩
      have hinex := expect_norm_sub_sq_le_bar_add_two_mul_err zStar (εNext := fun _ ↦ ε)
        (herr s (by omega))
      have hp : 2 * (𝔼 ω : Fin (s + 1) → Fin n, ε * ‖zSeq z₁ approxStep (s + 1) ω - zStar‖) =
          2 * ε * u (s + 1) := by dsimp only [u]; rw [← Finset.mul_expect, mul_assoc]
      have hbar : (𝔼 ω : Fin (s + 1) → Fin n,
          ‖zBarSeq ZSet gradLi ηPrime z₁ approxStep s ω - zStar‖ ^ 2) ≤
          ρ (s + 1) * E s + 2 * (ηPrime (s + 1)) ^ 2 * σSq := by
        rw [expect_snoc]; simp only [zBarSeq_snoc]
        exact expect_iterated_exact_proj_sgd_sub_sq_le hZcl hZconv hℓ hgradL hL hconv hsmooth
          hsc hzStar hmin (hη0 (s + 1) htm) (hηL (s + 1) htm) (zSeq z₁ approxStep s)
      dsimp only [E]; linarith
    have hbd := unroll_and_schmidt_bound (E := E) hu0 (by dsimp only [E]; rw [hu0_eq]; simp)
      (fun _ _ _ ↦ sq_expect_univ_le_expect_univ_sq _) hρ_pos (fun _ _ ↦ by positivity) hε hstep
    rw [hu0_eq] at hbd; refine hbd.trans_eq ?_; dsimp only [ρ, σSq]; congr 2; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant step-size convergence bound (`η_t = 1 / (2 L n)`, `ηPrime t = 1 / (2 L)`). -/
theorem sso_constant_stepsize_bound (hZcl : IsClosed ZSet) (hZconv : Convex ℝ ZSet)
    (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hL : 0 < L) (hμ : 0 < μ) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ℓi i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i)) (hsc : StrongConvexOn univ μ ℓ)
    (hzStar : zStar ∈ ZSet) (hmin : IsMinOn ℓ ZSet zStar)
    (z₁ : Z) (approxStep : ∀ t : ℕ, (Fin t → Fin n) → Fin n → Z) (T : ℕ) (hε : 0 ≤ ε)
    (herr : ∀ t : ℕ, t < T → ∀ ω : Fin (t + 1) → Fin n,
      projError (zSeq z₁ approxStep (t + 1) ω)
        (zBarSeq ZSet gradLi (fun _ ↦ 1 / (2 * L)) z₁ approxStep t ω) ≤ ε) :
    let κ := L / μ
    (𝔼 ω : Fin T → Fin n, ‖zSeq z₁ approxStep T ω - zStar‖) ≤
      ‖z₁ - zStar‖ * (1 - 1 / (2 * κ)) ^ ((T : ℝ) / 2) +
        Real.sqrt (targetGradNoiseSq gradL gradLi zStar) / Real.sqrt (μ * L) +
        2 * ε / (1 - Real.sqrt (1 - 1 / (2 * κ))) := by
  intro κ
  rcases subsingleton_or_nontrivial Z with hsub | hnontriv
  · have h0 : ∀ x y : Z, ‖x - y‖ = 0 := fun x y ↦ by rw [Subsingleton.elim x y, sub_self, norm_zero]
    have hκ_pos : 0 < κ := div_pos hL hμ
    have hρ_lt1 : 1 - 1 / (2 * κ) < 1 := by linarith [show 0 < 1 / (2 * κ) by positivity]
    have hsqrt_lt1 : Real.sqrt (1 - 1 / (2 * κ)) < 1 := by
      rcases le_or_gt (1 - 1 / (2 * κ)) 0 with hle | hpos
      · rw [Real.sqrt_eq_zero_of_nonpos hle]; exact zero_lt_one
      · exact (Real.sqrt_lt_sqrt hpos.le hρ_lt1).trans_eq Real.sqrt_one
    have hσ0 : targetGradNoiseSq gradL gradLi zStar = 0 := by rw [targetGradNoiseSq_def]; simp [h0]
    simp only [h0, Finset.expect_const Finset.univ_nonempty, zero_mul, hσ0, Real.sqrt_zero,
      zero_div, zero_add]
    exact div_nonneg (by positivity) (sub_pos.mpr hsqrt_lt1).le
  · have hκ1 : 1 ≤ κ := (one_le_div hμ).mpr (mu_le_L_of_nontrivial hℓ hgradL hsmooth hsc)
    set ρ : ℝ := 1 - 1 / (2 * κ)
    have hρ_eq : 1 - μ * (1 / (2 * L)) = ρ := by dsimp only [ρ, κ]; field_simp [hL.ne', hμ.ne']
    have hρ_pos : 0 < ρ := by
      have := one_div_le_one_div_of_le two_pos (by linarith : (2 : ℝ) ≤ 2 * κ)
      dsimp only [ρ]; linarith
    have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith [show 0 < 1 / (2 * κ) by positivity]
    have hgen := sso_general_convergence_bound hZcl hZconv hℓ hgradL hL hconv hsmooth hsc
      hzStar hmin z₁ approxStep (ηPrime := fun _ ↦ 1 / (2 * L)) (T := T)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl) hε herr
    simp only [hρ_eq] at hgen; set σSq := targetGradNoiseSq gradL gradLi zStar
    have hσ0 : 0 ≤ σSq := by
      dsimp only [σSq]; rw [targetGradNoiseSq_def]; exact expect_univ_nonneg fun _ ↦ sq_nonneg _
    have hnoise_le : 2 * σSq *
        (∑ t ∈ Finset.Icc 1 T, (∏ _i ∈ Finset.Icc (t + 1) T, ρ) * (1 / (2 * L)) ^ 2) ≤
        σSq / (μ * L) := by
      rw [← Finset.sum_mul]
      have hsum := mul_le_mul_of_nonneg_right (sum_prod_const_le_inv_one_sub hρ_pos.le hρ_lt1 T)
        (sq_nonneg (1 / (2 * L)))
      have hsub : 1 - ρ = μ / (2 * L) := by dsimp only [ρ, κ]; field_simp [hL.ne', hμ.ne']; ring
      have h1 : 2 * σSq * ((1 / (1 - ρ)) * (1 / (2 * L)) ^ 2) = σSq / (μ * L) := by
        rw [hsub]; field_simp [hL.ne', hμ.ne']
      linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * σSq)]
    have hsqrt_part : Real.sqrt ((∏ _i ∈ Finset.Icc 1 T, ρ) * ‖z₁ - zStar‖ ^ 2 +
        2 * σSq * ∑ t ∈ Finset.Icc 1 T, (∏ _i ∈ Finset.Icc (t + 1) T, ρ) * (1 / (2 * L)) ^ 2) ≤
        ‖z₁ - zStar‖ * ρ ^ ((T : ℝ) / 2) + Real.sqrt σSq / Real.sqrt (μ * L) := by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      refine (Real.sqrt_le_sqrt (add_le_add le_rfl hnoise_le)).trans
        ((sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans_eq ?_)
      rw [Real.sqrt_div hσ0, Real.sqrt_mul (pow_nonneg hρ_pos.le T), Real.sqrt_sq (norm_nonneg _),
        mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_natCast ρ T, ← Real.rpow_mul hρ_pos.le]; ring_nf
    have herr_part : 2 * ε * (∑ t ∈ Finset.Icc 1 T, ∏ _i ∈ Finset.Icc (t + 1) T, Real.sqrt ρ) ≤
        2 * ε / (1 - Real.sqrt ρ) := by
      have hlt1 : Real.sqrt ρ < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ_pos.le hρ_lt1
      have h := mul_le_mul_of_nonneg_left
        (sum_prod_const_le_inv_one_sub (Real.sqrt_nonneg ρ) hlt1 T) (by positivity : 0 ≤ 2 * ε)
      rwa [mul_one_div] at h
    linarith

/-- Repaired exponential step-size convergence bounds (`ηPrime t = α^t / (2 L)` with
`α = expStepFactor β T`, `1 ≤ T`, `0 < β < T`, and `κ = L / μ`), establishing both `2 * ε * T`
and `2 * ε * T * exp(β / (2 κ ln(T / β)))`. -/
theorem sso_exponential_stepsize_bound (hZcl : IsClosed ZSet) (hZconv : Convex ℝ ZSet)
    {β : ℝ} (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hL : 0 < L) (hμ : 0 < μ) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ℓi i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i)) (hsc : StrongConvexOn univ μ ℓ)
    (hzStar : zStar ∈ ZSet) (hmin : IsMinOn ℓ ZSet zStar)
    (z₁ : Z) (approxStep : ∀ t : ℕ, (Fin t → Fin n) → Fin n → Z)
    {T : ℕ} (hT : 1 ≤ T) (hβ0 : 0 < β) (hβT : β < (T : ℝ)) (hε : 0 ≤ ε)
    (herr : ∀ t : ℕ, t < T → ∀ ω : Fin (t + 1) → Fin n,
      projError (zSeq z₁ approxStep (t + 1) ω)
        (zBarSeq ZSet gradLi (fun s ↦ (expStepFactor β T) ^ s / (2 * L)) z₁ approxStep t ω) ≤ ε) :
    let κ := L / μ; let α := expStepFactor β T
    let c₁ := Real.exp (1 / (4 * κ) * (2 * β / Real.log ((T : ℝ) / β)))
    let head := c₁ * Real.exp (-(T : ℝ) / (4 * κ) * (α / Real.log ((T : ℝ) / β))) * ‖z₁ - zStar‖ +
      4 * κ * c₁ * Real.log ((T : ℝ) / β) / (L * Real.exp 1 * α * Real.sqrt (T : ℝ)) *
        Real.sqrt (targetGradNoiseSq gradL gradLi zStar)
    (𝔼 ω : Fin T → Fin n, ‖zSeq z₁ approxStep T ω - zStar‖) ≤ head + 2 * ε * (T : ℝ) ∧
      (𝔼 ω : Fin T → Fin n, ‖zSeq z₁ approxStep T ω - zStar‖) ≤
        head + 2 * ε * (T : ℝ) * Real.exp (β / (2 * κ * Real.log ((T : ℝ) / β))) := by
  intro κ α c₁ head; have hκ : 0 < κ := div_pos hL hμ
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hα0 : 0 < α := expStepFactor_pos hT hβ0
  have hα1 : α < 1 := expStepFactor_lt_one hT hβ0 hβT
  have hlogTβ : 0 < Real.log ((T : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβT)
  let ηPrime : ℕ → ℝ := fun s ↦ α ^ s / (2 * L)
  have hgen := sso_general_convergence_bound hZcl hZconv hℓ hgradL hL hconv hsmooth hsc hzStar
    hmin z₁ approxStep (ηPrime := ηPrime) (T := T) (fun _ _ ↦ by dsimp only [ηPrime]; positivity)
    (fun s _ ↦ div_le_div_of_nonneg_right (pow_le_one₀ hα0.le hα1.le) (by positivity)) hε herr
  let a : ℕ → ℝ := fun t ↦ Real.exp (-(1 / (2 * κ)) * α ^ t)
  set σSq := targetGradNoiseSq gradL gradLi zStar
  have hσ0 : 0 ≤ σSq := by
    dsimp only [σSq]; rw [targetGradNoiseSq_def]; exact expect_univ_nonneg fun _ ↦ sq_nonneg _
  have hfirst : (𝔼 ω : Fin T → Fin n, ‖zSeq z₁ approxStep T ω - zStar‖) ≤
      head + 2 * ε * (T : ℝ) := by
    rcases subsingleton_or_nontrivial Z with hsub | hnontriv
    · have h0 : ∀ x y : Z, ‖x - y‖ = 0 := fun x y ↦ by
        rw [Subsingleton.elim x y, sub_self, norm_zero]
      simp only [h0, Finset.expect_const Finset.univ_nonempty]
      have hhead0 : 0 ≤ head := by dsimp only [head, c₁]; positivity
      linarith [mul_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hε) hT0.le]
    · have hμL : μ ≤ L := mu_le_L_of_nontrivial hℓ hgradL hsmooth hsc
      have hρ0 : ∀ s, 0 ≤ 1 - μ * ηPrime s := fun s ↦ by
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp
          (div_le_div_of_nonneg_right (pow_le_one₀ hα0.le hα1.le (n := s)) (by positivity))
        have h0 : 0 ≤ ηPrime s := by dsimp only [ηPrime]; positivity
        nlinarith
      have hρ_le_a : ∀ s, 1 - μ * ηPrime s ≤ a s := fun s ↦ by
        rw [show 1 - μ * ηPrime s = -(1 / (2 * κ)) * α ^ s + 1 by
          dsimp only [ηPrime, κ]; field_simp [hL.ne', hμ.ne']; ring]; exact Real.add_one_le_exp _
      have hprod_le : ∀ k, (∏ i ∈ Finset.Icc k T, (1 - μ * ηPrime i)) ≤
          Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc k T, α ^ i) := fun k ↦
        (Finset.prod_le_prod₀ (fun i _ ↦ hρ0 i) (fun i _ ↦ hρ_le_a i)).trans_eq
          (by dsimp only [a]; rw [← Real.exp_sum, Finset.mul_sum])
      let tA := c₁ * Real.exp (-(T : ℝ) / (4 * κ) * (α / Real.log ((T : ℝ) / β))) * ‖z₁ - zStar‖
      let tB := 4 * κ * c₁ * Real.log ((T : ℝ) / β) /
        (L * Real.exp 1 * α * Real.sqrt (T : ℝ)) * Real.sqrt σSq
      have hA_bd : (∏ i ∈ Finset.Icc 1 T, (1 - μ * ηPrime i)) * ‖z₁ - zStar‖ ^ 2 ≤ tA ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (sum_expStepFactor_pow_ge hT hβ0 hβT)
          (by positivity : 0 ≤ 1 / (2 * κ))
        have hexp_le : Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc 1 T, α ^ i) ≤
            c₁ ^ 2 * Real.exp (-(T : ℝ) / (2 * κ) * (α / Real.log ((T : ℝ) / β))) := by
          dsimp only [c₁, α]; rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hrew : (2 : ℕ) * (1 / (4 * κ) * (2 * β / Real.log ((T : ℝ) / β))) +
              -(T : ℝ) / (2 * κ) * (expStepFactor β T / Real.log ((T : ℝ) / β)) =
              -(1 / (2 * κ)) * (expStepFactor β T * (T : ℝ) / Real.log ((T : ℝ) / β) -
                2 * β / Real.log ((T : ℝ) / β)) := by push_cast; ring
          linarith
        have hsq : Real.exp (-(T : ℝ) / (2 * κ) * (α / Real.log ((T : ℝ) / β))) =
            (Real.exp (-(T : ℝ) / (4 * κ) * (α / Real.log ((T : ℝ) / β)))) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        exact (mul_le_mul_of_nonneg_right ((hprod_le 1).trans hexp_le) (sq_nonneg _)).trans_eq
          (by dsimp only [tA]; rw [hsq, mul_pow, mul_pow])
      have hB_bd : 2 * σSq * (∑ t ∈ Finset.Icc 1 T,
          (∏ i ∈ Finset.Icc (t + 1) T, (1 - μ * ηPrime i)) * (ηPrime t) ^ 2) ≤ tB ^ 2 := by
        have hsl : (∑ t ∈ Finset.Icc 1 T,
              (∏ i ∈ Finset.Icc (t + 1) T, (1 - μ * ηPrime i)) * (ηPrime t) ^ 2) ≤
            ∑ t ∈ Finset.Icc 1 T, Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, α ^ i) *
              (α ^ (2 * t) / (4 * L ^ 2)) := Finset.sum_le_sum fun t _ ↦ by
          rw [show (ηPrime t) ^ 2 = α ^ (2 * t) / (4 * L ^ 2) by
            dsimp only [ηPrime]; rw [div_pow, ← pow_mul, mul_comm t 2]; ring]
          exact mul_le_mul_of_nonneg_right (hprod_le (t + 1)) (by positivity)
        have hstep_B : 2 * σSq * (∑ t ∈ Finset.Icc 1 T,
              (∏ i ∈ Finset.Icc (t + 1) T, (1 - μ * ηPrime i)) * (ηPrime t) ^ 2) ≤
            σSq / (2 * L ^ 2) * ∑ t ∈ Finset.Icc 1 T,
              α ^ (2 * t) * Real.exp (-(1 / (2 * κ)) * ∑ i ∈ Finset.Icc (t + 1) T, α ^ i) := by
          refine (mul_le_mul_of_nonneg_left hsl (by positivity)).trans_eq ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hL.ne']; ring
        refine hstep_B.trans ((mul_le_mul_of_nonneg_left (sum_sq_mul_exp_neg_tail_le hT hβ0 hβT hκ)
          (div_nonneg hσ0 (by positivity : 0 ≤ 2 * L ^ 2))).trans ?_)
        have hc1_sq : Real.exp (1 / (2 * κ) * (2 * β / Real.log ((T : ℝ) / β))) = c₁ ^ 2 := by
          dsimp only [c₁]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have heq : σSq / (2 * L ^ 2) * (16 * κ ^ 2 * c₁ ^ 2 * (Real.log ((T : ℝ) / β)) ^ 2 /
            ((Real.exp 1) ^ 2 * (expStepFactor β T) ^ 2 * (T : ℝ))) = (1 / 2 : ℝ) * tB ^ 2 := by
          simp only [tB, α, mul_pow, div_pow, Real.sq_sqrt hT0.le, Real.sq_sqrt hσ0]
          field_simp [hL.ne', (Real.exp_pos 1).ne', (expStepFactor_pos hT hβ0).ne', hT0.ne']; ring
        rw [hc1_sq, heq]; nlinarith [sq_nonneg tB]
      have hC_bd : (∑ t ∈ Finset.Icc 1 T,
          ∏ i ∈ Finset.Icc (t + 1) T, Real.sqrt (1 - μ * ηPrime i)) ≤ (T : ℝ) := by
        refine (Finset.sum_le_sum fun t _ ↦ (Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
          (fun i _ ↦ Real.sqrt_le_sqrt (hρ_le_a i))).trans_eq ?_).trans
            (sum_exp_neg_strict_tail_le_card (ζ := 4 * κ) hT hβ0 (by positivity))
        have hsqrt : ∀ i, Real.sqrt (a i) = Real.exp (-(1 / (4 * κ)) * α ^ i) := fun i ↦ by
          dsimp only [a]; rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
        simp_rw [hsqrt, ← Real.exp_sum, Finset.mul_sum]; rfl
      have hsqrt_tot : Real.sqrt ((∏ i ∈ Finset.Icc 1 T, (1 - μ * ηPrime i)) * ‖z₁ - zStar‖ ^ 2 +
          2 * σSq * ∑ t ∈ Finset.Icc 1 T,
            (∏ i ∈ Finset.Icc (t + 1) T, (1 - μ * ηPrime i)) * (ηPrime t) ^ 2) ≤ head := by
        refine (Real.sqrt_le_sqrt (add_le_add hA_bd hB_bd)).trans
          ((sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) (sq_nonneg _)).trans_eq ?_)
        rw [Real.sqrt_sq (by dsimp only [tA, c₁]; positivity),
          Real.sqrt_sq (by dsimp only [tB, c₁]; positivity)]
      linarith [mul_le_mul_of_nonneg_left hC_bd (by positivity : 0 ≤ 2 * ε)]
  exact ⟨hfirst, hfirst.trans (add_le_add le_rfl
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))⟩

end ConvergenceBounds

end Papers.arxiv_2302_02607
