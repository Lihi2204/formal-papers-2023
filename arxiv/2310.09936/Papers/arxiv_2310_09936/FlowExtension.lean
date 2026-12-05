module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.OrderClosed

/-!
# Whole-Line Flow Extensions

This module formalizes the whole-line continuous extensions `extA` and `extF` matching `(A, f)` on
`ℝ⁺` and equal to `(-α I, 0)` on `(-∞, -ε]`, along with the global extended linear and nonlinear
flows `xFlow`, `phiExt`, and `yFlow`, establishing cocycle laws, derivatives, and exponential
estimates for Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence
involving contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`). (The shift reduction
to `f(t, 0) = 0` lives in `ShiftReduction.lean`.)

## Main declarations

* `Papers.arxiv_2310_09936.pos_dim_of_isUniformlyBoundedMatrix`,
  `Papers.arxiv_2310_09936.one_le_K_of_satisfiesP1`: non-degeneracy from standing hypotheses.
* `Papers.arxiv_2310_09936.cutoffRho`, `Papers.arxiv_2310_09936.extA`,
  `Papers.arxiv_2310_09936.extF`: continuous whole-line extensions of `A` and `f`.
* `Papers.arxiv_2310_09936.xFlow`, `Papers.arxiv_2310_09936.phiExt`,
  `Papers.arxiv_2310_09936.yFlow`: global linear and nonlinear flows and exponential bounds.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Non-Degeneracy from Standing Hypotheses -/

/-- Under the uniform bound condition (2.3) (`M > 1`), the ambient dimension `n` is positive. -/
theorem pos_dim_of_isUniformlyBoundedMatrix {n : ℕ} {A : ℝ → LinOp n} {M : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  have hzero : ∀ s : ℝ, ‖A s‖ = 0 := fun s ↦ le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ by
      have hsub : A s v = 0 := by ext i; exact i.elim0
      simp [hsub])
    (norm_nonneg _)
  have hub : (0 : ℝ) ∈ upperBounds ((fun s : ℝ ↦ ‖A s‖) '' Ici (0 : ℝ)) := by
    rintro _ ⟨s, _, rfl⟩; exact (hzero s).le
  linarith [hA.one_lt_M, hA.isLUB_norm_A.2 hub]

/-- Under (2.3) and **(P1)**, the dichotomy constant satisfies `1 ≤ K`. -/
theorem one_le_K_of_satisfiesP1 {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {K α M : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) : 1 ≤ K := by
  have hn : 0 < n := pos_dim_of_isUniformlyBoundedMatrix hA
  let v : Vec n := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
  have hle := (satisfiesP1_iff Φ K α).mp hP1 |>.2.2 0 0 le_rfl le_rfl
  rw [hΦ.phi_self 0 le_rfl, sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have h1 : (1 : ℝ) ≤ ‖ContinuousLinearMap.id ℝ (Vec n)‖ := by
    calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ (Vec n) v‖ := by simp [hv]
      _ ≤ ‖ContinuousLinearMap.id ℝ (Vec n)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖ContinuousLinearMap.id ℝ (Vec n)‖ := by rw [hv, mul_one]
  exact h1.trans hle

/-! ### 2. Whole-Line Continuous Extensions `(extA, extF)` -/

/-- Piecewise linear cutoff `ρ_ε(t) = max 0 (min 1 (1 + t / ε))`, `1` on `[0, ∞)` and `0` on
`(-∞, -ε]` for `ε > 0`. -/
def cutoffRho (ε t : ℝ) : ℝ := max 0 (min 1 (1 + t / ε))

theorem cutoffRho_def (ε t : ℝ) : cutoffRho ε t = max 0 (min 1 (1 + t / ε)) := by rfl

theorem cutoffRho_nonneg (ε t : ℝ) : 0 ≤ cutoffRho ε t := le_max_left 0 _

theorem cutoffRho_le_one (ε t : ℝ) : cutoffRho ε t ≤ 1 := max_le zero_le_one (min_le_left 1 _)

theorem cutoffRho_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : cutoffRho ε t = 1 := by
  have h1 : 1 ≤ 1 + t / ε := by linarith [div_nonneg ht hε.le]
  simp [cutoffRho, min_eq_left h1]

@[simp]
theorem cutoffRho_zero {ε : ℝ} (hε : 0 < ε) : cutoffRho ε 0 = 1 :=
  cutoffRho_eq_one hε le_rfl

theorem cutoffRho_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε) : cutoffRho ε t = 0 := by
  have h1 : 1 + t / ε ≤ 0 := by
    have hdiv : t / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
    linarith
  simp [cutoffRho, max_eq_left ((min_le_right 1 _).trans h1)]

theorem continuous_cutoffRho (ε : ℝ) : Continuous (cutoffRho ε) := by
  unfold cutoffRho; fun_prop

/-- Whole-line continuous extension of `A`, equal to `A(t)` for `t ≥ 0` and `-α • I` for
`t ≤ -ε`. -/
def extA {n : ℕ} (A : ℝ → LinOp n) (α ε t : ℝ) : LinOp n :=
  if 0 ≤ t then A t else
    cutoffRho ε t • A 0 + (1 - cutoffRho ε t) • ((-α) • ContinuousLinearMap.id ℝ (Vec n))

theorem extA_def {n : ℕ} (A : ℝ → LinOp n) (α ε t : ℝ) :
    extA A α ε t = if 0 ≤ t then A t else
      cutoffRho ε t • A 0 + (1 - cutoffRho ε t) • ((-α) • ContinuousLinearMap.id ℝ (Vec n)) := by
  rfl

theorem extA_of_nonneg {n : ℕ} (A : ℝ → LinOp n) (α ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extA A α ε t = A t := by simp [extA, ht]

theorem extA_of_neg {n : ℕ} (A : ℝ → LinOp n) (α ε : ℝ) {t : ℝ} (ht : t < 0) :
    extA A α ε t =
      cutoffRho ε t • A 0 + (1 - cutoffRho ε t) • ((-α) • ContinuousLinearMap.id ℝ (Vec n)) := by
  simp [extA, not_le.mpr ht]

theorem extA_eq_of_le_neg_eps {n : ℕ} (A : ℝ → LinOp n) (α : ℝ) {ε t : ℝ}
    (hε : 0 < ε) (ht : t ≤ -ε) :
    extA A α ε t = (-α) • ContinuousLinearMap.id ℝ (Vec n) := by
  rw [extA_of_neg A α ε (by linarith), cutoffRho_eq_zero hε ht]
  refine ContinuousLinearMap.ext fun v ↦ by simp

theorem continuous_extA {n : ℕ} {A : ℝ → LinOp n} (hA : ContinuousOn A (Ici (0 : ℝ)))
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (extA A α ε) := by
  have hneg : Continuous (fun t : ℝ ↦
      cutoffRho ε t • A 0 +
        (1 - cutoffRho ε t) • ((-α) • ContinuousLinearMap.id ℝ (Vec n))) :=
    ((continuous_cutoffRho ε).smul continuous_const).add
      ((continuous_const.sub (continuous_cutoffRho ε)).smul continuous_const)
  refine continuous_if_le continuous_const continuous_id hA hneg.continuousOn fun t ht ↦ ?_
  rw [← ht, cutoffRho_zero hε]
  refine ContinuousLinearMap.ext fun v ↦ by simp

theorem norm_extA_le {n : ℕ} {A : ℝ → LinOp n} {M α ε : ℝ}
    (hA : ∀ t : ℝ, 0 ≤ t → ‖A t‖ ≤ M) (hα : 0 ≤ α) (t : ℝ) :
    ‖extA A α ε t‖ ≤ max M α := by
  by_cases ht : 0 ≤ t
  · rw [extA_of_nonneg A α ε ht]; exact (hA t ht).trans (le_max_left M α)
  · rw [extA_of_neg A α ε (not_le.mp ht)]
    set ρ := cutoffRho ε t
    have hρ0 : 0 ≤ ρ := cutoffRho_nonneg ε t
    have hρ1 : ρ ≤ 1 := cutoffRho_le_one ε t
    have hid : ‖(-α) • ContinuousLinearMap.id ℝ (Vec n)‖ ≤ α := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hα]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hα).trans_eq (mul_one α)
    calc ‖ρ • A 0 + (1 - ρ) • ((-α) • ContinuousLinearMap.id ℝ (Vec n))‖
        ≤ ‖ρ • A 0‖ + ‖(1 - ρ) • ((-α) • ContinuousLinearMap.id ℝ (Vec n))‖ := norm_add_le _ _
      _ = ρ * ‖A 0‖ + (1 - ρ) * ‖(-α) • ContinuousLinearMap.id ℝ (Vec n)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ0,
            Real.norm_of_nonneg (sub_nonneg.mpr hρ1)]
      _ ≤ ρ * M + (1 - ρ) * α := by gcongr; exact hA 0 le_rfl
      _ ≤ ρ * max M α + (1 - ρ) * max M α :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left M α) hρ0)
            (mul_le_mul_of_nonneg_left (le_max_right M α) (sub_nonneg.mpr hρ1))
      _ = max M α := by ring

/-- Whole-line continuous extension of `f`, equal to `f(t, y)` for `t ≥ 0` and `0` for
`t ≤ -ε`. -/
def extF {n : ℕ} (f : ℝ → Vec n → Vec n) (ε t : ℝ) (y : Vec n) : Vec n :=
  if 0 ≤ t then f t y else cutoffRho ε t • f 0 y

theorem extF_def {n : ℕ} (f : ℝ → Vec n → Vec n) (ε t : ℝ) (y : Vec n) :
    extF f ε t y = if 0 ≤ t then f t y else cutoffRho ε t • f 0 y := by rfl

theorem extF_of_nonneg {n : ℕ} (f : ℝ → Vec n → Vec n) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (y : Vec n) : extF f ε t y = f t y := by simp [extF, ht]

theorem extF_of_neg {n : ℕ} (f : ℝ → Vec n → Vec n) (ε : ℝ) {t : ℝ} (ht : t < 0)
    (y : Vec n) : extF f ε t y = cutoffRho ε t • f 0 y := by simp [extF, not_le.mpr ht]

theorem extF_eq_zero_of_le_neg_eps {n : ℕ} (f : ℝ → Vec n → Vec n) {ε t : ℝ}
    (hε : 0 < ε) (ht : t ≤ -ε) (y : Vec n) : extF f ε t y = 0 := by
  rw [extF_of_neg f ε (by linarith) y, cutoffRho_eq_zero hε ht, zero_smul]

@[simp]
theorem extF_zero {n : ℕ} {f : ℝ → Vec n → Vec n}
    (hf0 : ∀ t : ℝ, 0 ≤ t → f t 0 = 0) (ε t : ℝ) : extF f ε t 0 = 0 := by
  by_cases ht : 0 ≤ t <;> simp [extF, ht, hf0]

theorem continuous_extF {n : ℕ} {f : ℝ → Vec n → Vec n}
    (hf : ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (Function.uncurry (extF f ε)) := by
  have hf_zero : Continuous (fun y : Vec n ↦ f 0 y) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨le_rfl, mem_univ y⟩
  have hneg : Continuous (fun p : ℝ × Vec n ↦ cutoffRho ε p.1 • f 0 p.2) :=
    ((continuous_cutoffRho ε).comp continuous_fst).smul (hf_zero.comp continuous_snd)
  have h_pos : {p : ℝ × Vec n | (0 : ℝ) ≤ p.1} = Ici (0 : ℝ) ×ˢ univ := by ext p; simp
  refine continuous_if_le continuous_const continuous_fst
    (by simpa [h_pos, Function.uncurry_def] using hf)
    hneg.continuousOn fun p hp ↦ ?_
  have hp0 : p.1 = 0 := hp.symm
  simp [hp0, cutoffRho_zero hε]

theorem norm_extF_sub_le {n : ℕ} {f : ℝ → Vec n → Vec n} {γ : ℝ}
    (_hγ : 0 ≤ γ) (hf_lip : ∀ t : ℝ, 0 ≤ t → ∀ y₁ y₂ : Vec n, ‖f t y₁ - f t y₂‖ ≤ γ * ‖y₁ - y₂‖)
    (ε t : ℝ) (y₁ y₂ : Vec n) :
    ‖extF f ε t y₁ - extF f ε t y₂‖ ≤ γ * ‖y₁ - y₂‖ := by
  by_cases ht : 0 ≤ t
  · rw [extF_of_nonneg f ε ht, extF_of_nonneg f ε ht]; exact hf_lip t ht y₁ y₂
  · rw [extF_of_neg f ε (not_le.mp ht), extF_of_neg f ε (not_le.mp ht), ← smul_sub, norm_smul,
      Real.norm_of_nonneg (cutoffRho_nonneg ε t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffRho_le_one ε t)).trans
      (hf_lip 0 le_rfl y₁ y₂)

theorem contDiff_extF {n : ℕ} {f : ℝ → Vec n → Vec n} {r : ℕ}
    (hP5 : SatisfiesP5 f r) (ε t : ℝ) : ContDiff ℝ r (extF f ε t) := by
  obtain ⟨_, _, hf_cd, _⟩ := (satisfiesP5_iff f r).mp hP5
  by_cases ht : 0 ≤ t
  · rw [show extF f ε t = f t from funext (extF_of_nonneg f ε ht)]
    exact hf_cd t ht
  · have heq : extF f ε t = fun y ↦ cutoffRho ε t • f 0 y := by
      funext y; exact extF_of_neg f ε (not_le.mp ht) y
    rw [heq]; exact (contDiff_const (c := cutoffRho ε t)).smul (hf_cd 0 le_rfl)

theorem continuous_iteratedFDeriv_extF {n : ℕ} {f : ℝ → Vec n → Vec n} {r : ℕ}
    (hP5 : SatisfiesP5 f r) {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : k ≤ r) :
    Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (extF f ε p.1) p.2) := by
  obtain ⟨_, _, hf_cd, hf_iter⟩ := (satisfiesP5_iff f r).mp hP5
  have hneg : Continuous (fun p : ℝ × Vec n ↦ cutoffRho ε p.1 • iteratedFDeriv ℝ k (f 0) p.2) :=
    ((continuous_cutoffRho ε).comp continuous_fst).smul
      (((hf_iter k hk).comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨le_rfl, mem_univ y⟩).comp continuous_snd)
  have hpos_set : {p : ℝ × Vec n | (0 : ℝ) ≤ p.1} = Ici (0 : ℝ) ×ˢ univ := by ext p; simp
  have hneg_set : {p : ℝ × Vec n | p.1 ≤ (0 : ℝ)} = Iic (0 : ℝ) ×ˢ univ := by ext p; simp
  have hfun : (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (extF f ε p.1) p.2) =
      fun p : ℝ × Vec n ↦ if 0 ≤ p.1 then iteratedFDeriv ℝ k (f p.1) p.2 else
        cutoffRho ε p.1 • iteratedFDeriv ℝ k (f 0) p.2 := by
    ext p v
    by_cases hp : 0 ≤ p.1
    · have heq : extF f ε p.1 = f p.1 := funext (extF_of_nonneg f ε hp)
      simp [hp, heq]
    · have heq : extF f ε p.1 = fun y ↦ cutoffRho ε p.1 • f 0 y :=
        funext (extF_of_neg f ε (not_le.mp hp))
      have hcd0 : ContDiffAt ℝ k (f 0) p.2 :=
        ((hf_cd 0 le_rfl).of_le (by exact_mod_cast hk)).contDiffAt
      simp [hp, heq, iteratedFDeriv_const_smul_apply' hcd0]
  rw [hfun]
  refine continuous_if_le continuous_const continuous_fst (by simpa [hpos_set] using hf_iter k hk)
    (by simpa [hneg_set] using hneg.continuousOn) fun p hp ↦ ?_
  have hp0 : p.1 = 0 := hp.symm
  simp [hp0, cutoffRho_zero hε]

theorem satisfiesP5_extF {n : ℕ} {f : ℝ → Vec n → Vec n} {r : ℕ}
    (hP5 : SatisfiesP5 f r) {ε : ℝ} (hε : 0 < ε) : SatisfiesP5 (extF f ε) r := by
  obtain ⟨hr1, hf_cont, _, _⟩ := (satisfiesP5_iff f r).mp hP5
  exact (satisfiesP5_iff _ _).mpr ⟨hr1, continuous_extF hf_cont.continuousOn hε,
    fun t _ ↦ contDiff_extF hP5 ε t,
    fun k hk ↦ (continuous_iteratedFDeriv_extF hP5 hε k hk).continuousOn⟩

/-! ### 4. Global Extended Linear Flow `xFlow` and `phiExt` -/

/-- Global linear extended flow `x_ext(t, s, ξ)` for `x' = extA(r) x` with `x(s) = ξ`. -/
def xFlow {n : ℕ} (A : ℝ → LinOp n) (α ε t s : ℝ) (ξ : Vec n) : Vec n :=
  ODE.nonautFlowGlobal (fun r x ↦ extA A α ε r x) s ξ t

theorem xFlow_def {n : ℕ} (A : ℝ → LinOp n) (α ε t s : ℝ) (ξ : Vec n) :
    xFlow A α ε t s ξ = ODE.nonautFlowGlobal (fun r x ↦ extA A α ε r x) s ξ t := by rfl

theorem xFlow_apply {n : ℕ} (A : ℝ → LinOp n) (α ε t s : ℝ) (ξ : Vec n) :
    xFlow A α ε t s ξ = ODE.nonautFlowGlobal (fun r x ↦ extA A α ε r x) s ξ t := by rfl

@[simp]
theorem xFlow_self {n : ℕ} (A : ℝ → LinOp n) (α ε s : ℝ) (ξ : Vec n) :
    xFlow A α ε s s ξ = ξ :=
  ODE.nonautFlowGlobal_init _ s ξ

private lemma extA_lip_on_Icc {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hcont : Continuous (extA A α ε)) (a b : ℝ) :
    ∃ K_ab : ℝ, 0 ≤ K_ab ∧
      ∀ τ ∈ Icc a b, ∀ x y : Vec n, ‖extA A α ε τ x - extA A α ε τ y‖ ≤ K_ab * ‖x - y‖ := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨0, le_rfl, fun τ hτ ↦ absurd (hτ.1.trans hτ.2) (not_le.mpr hab)⟩
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Icc a b)
  refine ⟨max K0 0, le_max_right _ _, fun τ hτ x y ↦ ?_⟩
  rw [← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hK0 τ hτ).trans (le_max_left _ _)) (norm_nonneg _))

private lemma continuous_uncurry_extA {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hcont : Continuous (extA A α ε)) :
    Continuous (Function.uncurry (fun r (x : Vec n) ↦ extA A α ε r x)) :=
  (hcont.comp continuous_fst).clm_apply continuous_snd

private lemma xFlow_eq_nonautFlow {n : ℕ} {A : ℝ → LinOp n} {α ε K_ab a b t s : ℝ}
    (hcont : Continuous (extA A α ε))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y : Vec n, ‖extA A α ε τ x - extA A α ε τ y‖ ≤ K_ab * ‖x - y‖)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (ξ : Vec n) :
    xFlow A α ε t s ξ = ODE.nonautFlow (fun r x ↦ extA A α ε r x) a b s ξ t :=
  ODE.nonautFlowGlobal_eq_nonautFlow hs ht (continuous_uncurry_extA hcont).continuousOn hF_lip ξ

theorem xFlow_comp {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s r : ℝ) (ξ : Vec n) :
    xFlow A α ε t s (xFlow A α ε s r ξ) = xFlow A α ε t r ξ := by
  have hcont := continuous_extA hA α hε
  let a := min (min t s) r - 1; let b := max (max t s) r + 1
  obtain ⟨K_ab, _, hF_lip⟩ := extA_lip_on_Icc hcont a b
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_left (min t s) r, min_le_left t s],
    by linarith [le_max_left (max t s) r, le_max_left t s]⟩
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_left (min t s) r, min_le_right t s],
    by linarith [le_max_left (max t s) r, le_max_right t s]⟩
  have hr : r ∈ Icc a b :=
    ⟨by linarith [min_le_right (min t s) r], by linarith [le_max_right (max t s) r]⟩
  rw [xFlow_eq_nonautFlow hcont hF_lip hs hr ξ, xFlow_eq_nonautFlow hcont hF_lip ht hs _,
    xFlow_eq_nonautFlow hcont hF_lip ht hr ξ]
  exact ODE.nonautFlow_comp hr hs ht (continuous_uncurry_extA hcont).continuousOn hF_lip ξ

theorem hasDerivAt_xFlow {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s : ℝ) (ξ : Vec n) :
    HasDerivAt (fun τ ↦ xFlow A α ε τ s ξ) (extA A α ε t (xFlow A α ε t s ξ)) t := by
  have hcont := continuous_extA hA α hε
  let a := min t s - 1; let b := max t s + 1
  obtain ⟨K_ab, _, hF_lip⟩ := extA_lip_on_Icc hcont a b
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_right t s], by linarith [le_max_right t s]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_left t s], by linarith [le_max_left t s]⟩
  have hd := ODE.hasDerivAt_nonautFlow hs (continuous_uncurry_extA hcont).continuousOn hF_lip ξ ht
  rw [← xFlow_eq_nonautFlow hcont hF_lip (Ioo_subset_Icc_self ht) hs ξ] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
  exact xFlow_eq_nonautFlow hcont hF_lip hτ hs ξ

private lemma xFlow_add {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hcont : Continuous (extA A α ε)) (t s : ℝ) (ξ₁ ξ₂ : Vec n) :
    xFlow A α ε t s (ξ₁ + ξ₂) = xFlow A α ε t s ξ₁ + xFlow A α ε t s ξ₂ := by
  let a := min t s - 1; let b := max t s + 1
  obtain ⟨K_ab, _, hF_lip⟩ := extA_lip_on_Icc hcont a b
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_right t s], by linarith [le_max_right t s]⟩
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_left t s], by linarith [le_max_left t s]⟩
  let γ : ℝ → Vec n := fun u ↦ ODE.nonautFlow (fun r x ↦ extA A α ε r x) a b s ξ₁ u +
    ODE.nonautFlow (fun r x ↦ extA A α ε r x) a b s ξ₂ u
  have hc : ContinuousOn (Function.uncurry (fun r (x : Vec n) ↦ extA A α ε r x))
      (Icc a b ×ˢ univ) := (continuous_uncurry_extA hcont).continuousOn
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := ξ₁ + ξ₂) (γ := γ) hs hc hF_lip
    ((ODE.continuousOn_nonautFlow hs hc hF_lip ξ₁).add
      (ODE.continuousOn_nonautFlow hs hc hF_lip ξ₂))
    (by simp only [γ, ODE.nonautFlow_init _ hs])
    (fun u hu ↦ ((ODE.hasDerivAt_nonautFlow hs hc hF_lip ξ₁ hu).add
      (ODE.hasDerivAt_nonautFlow hs hc hF_lip ξ₂ hu)).congr_deriv (by simp only [γ, map_add])) ht
  rw [xFlow_eq_nonautFlow hcont hF_lip ht hs (ξ₁ + ξ₂), xFlow_eq_nonautFlow hcont hF_lip ht hs ξ₁,
    xFlow_eq_nonautFlow hcont hF_lip ht hs ξ₂]
  exact heq.symm

private lemma xFlow_smul {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hcont : Continuous (extA A α ε)) (t s c : ℝ) (ξ : Vec n) :
    xFlow A α ε t s (c • ξ) = c • xFlow A α ε t s ξ := by
  let a := min t s - 1; let b := max t s + 1
  obtain ⟨K_ab, _, hF_lip⟩ := extA_lip_on_Icc hcont a b
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_right t s], by linarith [le_max_right t s]⟩
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_left t s], by linarith [le_max_left t s]⟩
  let γ : ℝ → Vec n := fun u ↦ c • ODE.nonautFlow (fun r x ↦ extA A α ε r x) a b s ξ u
  have hc : ContinuousOn (Function.uncurry (fun r (x : Vec n) ↦ extA A α ε r x))
      (Icc a b ×ˢ univ) := (continuous_uncurry_extA hcont).continuousOn
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := c • ξ) (γ := γ) hs hc hF_lip
    (by
      dsimp [γ]
      exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c) (Icc a b)).smul
        (ODE.continuousOn_nonautFlow hs hc hF_lip ξ))
    (by simp only [γ, ODE.nonautFlow_init _ hs])
    (fun u hu ↦ ((ODE.hasDerivAt_nonautFlow hs hc hF_lip ξ hu).const_smul c).congr_deriv
      (by simp only [γ, map_smul])) ht
  rw [xFlow_eq_nonautFlow hcont hF_lip ht hs (c • ξ), xFlow_eq_nonautFlow hcont hF_lip ht hs ξ]
  exact heq.symm

/-- Extended transition matrix `Φ_ext(t, s) : Vec n →L[ℝ] Vec n` associated to `extA`. -/
def phiExt {n : ℕ} (A : ℝ → LinOp n) (α ε t s : ℝ) : LinOp n :=
  @dite _ (Continuous (extA A α ε)) (Classical.propDecidable _)
    (fun h ↦ LinearMap.toContinuousLinearMap
      { toFun := xFlow A α ε t s
        map_add' := fun ξ₁ ξ₂ ↦ xFlow_add h t s ξ₁ ξ₂
        map_smul' := fun c ξ ↦ xFlow_smul h t s c ξ })
    (fun _ ↦ 0)

theorem phiExt_apply {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s : ℝ) (ξ : Vec n) :
    phiExt A α ε t s ξ = xFlow A α ε t s ξ := by
  rw [phiExt, dite_eq_left (continuous_extA hA α hε)]
  rfl

theorem phiExt_self {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t : ℝ) :
    phiExt A α ε t t = ContinuousLinearMap.id ℝ (Vec n) := by
  ext ξ; simp [phiExt_apply hA hε]

theorem phiExt_comp {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s r : ℝ) :
    (phiExt A α ε t s).comp (phiExt A α ε s r) = phiExt A α ε t r := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, phiExt_apply hA hε]
  exact xFlow_comp (α := α) hA hε t s r ξ

theorem hasDerivAt_phiExt_left {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s : ℝ) (ξ : Vec n) :
    HasDerivAt (fun τ ↦ phiExt A α ε τ s ξ) (extA A α ε t (phiExt A α ε t s ξ)) t := by
  simpa only [phiExt_apply hA hε] using hasDerivAt_xFlow hA hε t s ξ

theorem hasDerivAt_phiExt_right {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s : ℝ) (ξ : Vec n) :
    HasDerivAt (fun σ ↦ phiExt A α ε t σ ξ) (-(phiExt A α ε t s (extA A α ε s ξ))) s := by
  have hcont := continuous_extA hA α hε
  let a := min t s - 1; let b := max t s + 1
  obtain ⟨K_ab, _, hF_lip⟩ := extA_lip_on_Icc hcont a b
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_left t s], by linarith [le_max_left t s]⟩
  have hs : s ∈ Ioo a b := ⟨by linarith [min_le_right t s], by linarith [le_max_right t s]⟩
  have hfun_eq : (fun y : Vec n ↦ ODE.nonautFlow (fun r x ↦ extA A α ε r x) a b s y t) =
      fun y : Vec n ↦ phiExt A α ε t s y := by
    ext y; rw [← xFlow_eq_nonautFlow hcont hF_lip ht (Ioo_subset_Icc_self hs) y, phiExt_apply hA hε]
  have hdiff : DifferentiableAt ℝ
      (fun y : Vec n ↦ ODE.nonautFlow (fun r x ↦ extA A α ε r x) a b s y t) ξ := by
    rw [hfun_eq]; exact (phiExt A α ε t s).differentiableAt
  have hd := ODE.hasDerivWithinAt_nonautFlow_initTime (Ioo_subset_Icc_self hs) ht
    (continuous_uncurry_extA hcont).continuousOn hF_lip hdiff
  have hfderiv : fderiv ℝ (fun y : Vec n ↦ ODE.nonautFlow (fun r x ↦ extA A α ε r x) a b s y t) ξ =
      phiExt A α ε t s := by rw [hfun_eq]; exact (phiExt A α ε t s).hasFDerivAt.fderiv
  rw [hfderiv, map_neg] at hd
  refine (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with σ hσ
  rw [phiExt_apply hA hε, xFlow_eq_nonautFlow hcont hF_lip ht hσ ξ]

private lemma opNorm_le_sum_basis_ext {n : ℕ} (L : LinOp n) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun v ↦ ?_
  have hv : v = ∑ i : Fin n, (v i) • b i := by
    simpa [b, EuclideanSpace.inner_single_left] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v).symm
  calc ‖L v‖ = ‖∑ i : Fin n, (v i) • L (b i)‖ := by
        conv_lhs => rw [hv]; simp [map_sum, map_smul]
    _ ≤ ∑ i : Fin n, ‖(v i) • L (b i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖v i‖ * ‖L (b i)‖ := by simp [norm_smul]
    _ ≤ ∑ i : Fin n, ‖v‖ * ‖L (b i)‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i)
          (norm_nonneg _)
    _ = (∑ i : Fin n, ‖L (b i)‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma continuous_linOp_of_coord {n : ℕ} (F : ℝ → LinOp n)
    (hcoord : ∀ i : Fin n, Continuous fun t ↦ F t (EuclideanSpace.basisFun (Fin n) ℝ i)) :
    Continuous F := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  by_cases hn : n = 0
  · refine ⟨1, zero_lt_one, fun {t'} _ ↦ ?_⟩
    have h0 : F t' - F t = 0 := by
      ext v; have : v = 0 := by ext i; exact (hn ▸ i).elim0
      simp [this]
    simpa [dist_eq_norm, h0] using hδ
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    have hi : ∀ i : Fin n, ∃ η > 0, ∀ t' : ℝ, dist t' t < η →
        ‖F t' (b i) - F t (b i)‖ < δ / (n + 1 : ℝ) := fun i ↦
      Metric.continuousAt_iff.mp (hcoord i).continuousAt (δ / (n + 1 : ℝ)) (by positivity)
    choose η hη_pos hη_bound using hi
    let η_min := (Finset.univ : Finset (Fin n)).inf' hne η
    refine ⟨η_min, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hη_pos i, fun {t'} ht' ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖F t' - F t‖ ≤ ∑ i : Fin n, ‖(F t' - F t) (b i)‖ := opNorm_le_sum_basis_ext _
      _ < ∑ _i : Fin n, (δ / (n + 1 : ℝ)) := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
          hη_bound i t' (ht'.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
      _ = (n : ℝ) * (δ / (n + 1 : ℝ)) := by simp
      _ < (n + 1 : ℝ) * (δ / (n + 1 : ℝ)) := by gcongr; linarith
      _ = δ := by
          have hne' : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp

theorem continuous_phiExt {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) :
    Continuous (fun p : ℝ × ℝ ↦ phiExt A α ε p.1 p.2) := by
  have hL : Continuous (fun t : ℝ ↦ phiExt A α ε t 0) := continuous_linOp_of_coord _ fun i ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phiExt_left hA hε t 0 _).continuousAt
  have hR : Continuous (fun s : ℝ ↦ phiExt A α ε 0 s) := continuous_linOp_of_coord _ fun i ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_phiExt_right hA hε 0 s _).continuousAt
  have hcomp : (fun p : ℝ × ℝ ↦ phiExt A α ε p.1 p.2) =
      fun p : ℝ × ℝ ↦ (phiExt A α ε p.1 0).comp (phiExt A α ε 0 p.2) := by
    ext p ξ; rw [phiExt_comp hA hε p.1 0 p.2]
  rw [hcomp]
  exact (hL.comp continuous_fst).clm_comp (hR.comp continuous_snd)

theorem phiExt_eq_phi_of_nonneg {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    (hΦ : IsTransitionMatrix A Φ) (hA : ContinuousOn A (Ici (0 : ℝ)))
    {α ε : ℝ} (hε : 0 < ε) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    phiExt A α ε t s = Φ t s := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [phiExt_apply hA hε]
  have hcont := continuous_extA hA α hε
  let a := min t s; let b := max t s
  obtain ⟨K_ab, _, hF_lip⟩ := extA_lip_on_Icc hcont a b
  have ht_mem : t ∈ Icc a b := ⟨min_le_left t s, le_max_left t s⟩
  have hs_mem : s ∈ Icc a b := ⟨min_le_right t s, le_max_right t s⟩
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := ξ) (γ := fun τ ↦ Φ τ s ξ) hs_mem
    (continuous_uncurry_extA hcont).continuousOn hF_lip
    ((hΦ.continuous_phi.comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).continuousOn
    (by simp only [hΦ.phi_self s hs, ContinuousLinearMap.id_apply])
    (fun u hu ↦ by
      have hu0 : 0 ≤ u := (le_min ht hs).trans hu.1.le
      rw [extA_of_nonneg A α ε hu0]
      exact hΦ.hasDerivAt_left u s hu0 hs ξ) ht_mem
  rw [xFlow_eq_nonautFlow hcont hF_lip ht_mem hs_mem ξ]
  exact heq.symm

theorem phiExt_eq_exp_of_le_neg_eps {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) {α ε t s : ℝ} (hε : 0 < ε)
    (ht : t ≤ -ε) (hs : s ≤ -ε) :
    phiExt A α ε t s = Real.exp (-α * (t - s)) • ContinuousLinearMap.id ℝ (Vec n) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [phiExt_apply hA hε]
  have hcont := continuous_extA hA α hε
  let a := min t s; let b := max t s
  obtain ⟨K_ab, _, hF_lip⟩ := extA_lip_on_Icc hcont a b
  have ht_mem : t ∈ Icc a b := ⟨min_le_left t s, le_max_left t s⟩
  have hs_mem : s ∈ Icc a b := ⟨min_le_right t s, le_max_right t s⟩
  let γ : ℝ → Vec n := fun r ↦ Real.exp (-α * (r - s)) • ξ
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
      continuous_const).continuousOn
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := ξ) (γ := γ) hs_mem
    (continuous_uncurry_extA hcont).continuousOn hF_lip hγ_cont
    (by simp only [γ, sub_self, mul_zero, Real.exp_zero, one_smul])
    (fun r hr ↦ by
      rw [extA_eq_of_le_neg_eps A α hε (hr.2.le.trans (max_le ht hs))]
      have hlin : HasDerivAt (fun x : ℝ ↦ -α * (x - s)) (-α) r := by
        simpa using ((hasDerivAt_id r).sub_const s).const_mul (-α)
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * (x - s)))
          (Real.exp (-α * (r - s)) * (-α)) r := hlin.exp
      refine (hexp.smul_const ξ).congr_deriv ?_
      dsimp [γ]
      simp [mul_comm, smul_smul]) ht_mem
  rw [xFlow_eq_nonautFlow hcont hF_lip ht_mem hs_mem ξ]
  simpa [γ] using heq.symm

private lemma norm_phiExt_le_of_le {n : ℕ} {A : ℝ → LinOp n} {M α ε : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 ≤ α) (hε : 0 < ε)
    {s t : ℝ} (hts : t ≤ s) :
    ‖phiExt A α ε s t‖ ≤ Real.exp (max M α * (s - t)) := by
  have hcont := continuous_extA hA.continuous_A.continuousOn α hε
  have hlip : ∀ τ ∈ Icc t s, ∀ x y : Vec n,
      ‖extA A α ε τ x - extA A α ε τ y‖ ≤ max M α * ‖x - y‖ := fun τ _ x y ↦ by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_extA_le (fun u hu ↦ hA.norm_le hu) hα τ) (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun ξ ↦ ?_
  rw [phiExt_apply hA.continuous_A.continuousOn hε,
    xFlow_eq_nonautFlow hcont hlip ⟨hts, le_rfl⟩ ⟨le_rfl, hts⟩ ξ]
  have h0 : ODE.nonautFlow (fun r x ↦ extA A α ε r x) t s t 0 s = 0 := by
    rw [← xFlow_eq_nonautFlow hcont hlip ⟨hts, le_rfl⟩ ⟨le_rfl, hts⟩ 0,
      ← phiExt_apply hA.continuous_A.continuousOn hε]
    simp
  have hd := ODE.dist_nonautFlow_self_le (a := t) (b := s) (t₀ := t) (t := s)
    ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ (continuous_uncurry_extA hcont).continuousOn hlip ξ 0
  rw [h0, dist_zero_right, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hts), mul_comm] at hd
  exact hd

/-- Explicit exponential upper bound for `phiExt`: for `t ≤ s`,
`‖phiExt A α ε s t‖ ≤ K * exp ((max M α + α) * ε) * exp (-α * (s - t))`. -/
theorem norm_phiExt_le_explicit {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {K α M : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) {ε : ℝ} (hε : 0 < ε) {s t : ℝ} (hts : t ≤ s) :
    ‖phiExt A α ε s t‖ ≤ K * Real.exp ((max M α + α) * ε) * Real.exp (-α * (s - t)) := by
  obtain ⟨_, hα, hΦb⟩ := (satisfiesP1_iff Φ K α).mp hP1
  have hK1 : 1 ≤ K := one_le_K_of_satisfiesP1 hΦ hA hP1
  have hA_cont : ContinuousOn A (Ici (0 : ℝ)) := hA.continuous_A.continuousOn
  let N : ℝ := max M α
  let C_neg : ℝ := Real.exp ((N + α) * ε)
  have hC_ge1 : 1 ≤ C_neg := Real.one_le_exp (by positivity)
  have hstep_mid : ∀ v u : ℝ, -ε ≤ u → u ≤ v → v ≤ 0 →
      ‖phiExt A α ε v u‖ ≤ C_neg * Real.exp (-α * (v - u)) := fun v u hu huv hv0 ↦ by
    have hdiff : v - u ≤ ε := by linarith
    have hexp : Real.exp (N * ε) = C_neg * Real.exp (-α * ε) := by
      dsimp [C_neg]; rw [← Real.exp_add]; congr 1; ring
    have h1 := norm_phiExt_le_of_le hA hα.le hε huv
    have h2 : Real.exp (N * (v - u)) ≤ Real.exp (N * ε) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff (by positivity))
    have h3 : C_neg * Real.exp (-α * ε) ≤ C_neg * Real.exp (-α * (v - u)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdiff (neg_nonpos.mpr hα.le)))
        (Real.exp_pos _).le
    exact h1.trans (h2.trans (hexp ▸ h3))
  have hstep_neg : ∀ v u : ℝ, u ≤ v → v ≤ 0 →
      ‖phiExt A α ε v u‖ ≤ C_neg * Real.exp (-α * (v - u)) := fun v u huv hv0 ↦ by
    by_cases hv_eps : v ≤ -ε
    · rw [phiExt_eq_exp_of_le_neg_eps hA_cont hε hv_eps (huv.trans hv_eps), norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := mul_le_of_le_one_right (Real.exp_pos (-α * (v - u))).le
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Vec n))
      exact h1.trans ((le_mul_of_one_le_left (Real.exp_pos _).le hC_ge1))
    · have hv_gt : -ε < v := not_le.mp hv_eps
      by_cases hu_eps : -ε ≤ u
      · exact hstep_mid v u hu_eps huv hv0
      · have hu_lt : u < -ε := not_le.mp hu_eps
        have hnorm : ‖phiExt A α ε v u‖ ≤ ‖phiExt A α ε v (-ε)‖ * ‖phiExt A α ε (-ε) u‖ := by
          rw [← phiExt_comp hA_cont hε v (-ε) u]; exact ContinuousLinearMap.opNorm_comp_le _ _
        have hL := hstep_mid v (-ε) le_rfl hv_gt.le hv0
        have hR : ‖phiExt A α ε (-ε) u‖ ≤ Real.exp (-α * ((-ε) - u)) := by
          rw [phiExt_eq_exp_of_le_neg_eps hA_cont hε le_rfl hu_lt.le, norm_smul,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le
        calc ‖phiExt A α ε v u‖ ≤ ‖phiExt A α ε v (-ε)‖ * ‖phiExt A α ε (-ε) u‖ := hnorm
          _ ≤ (C_neg * Real.exp (-α * (v - (-ε)))) * Real.exp (-α * ((-ε) - u)) :=
              mul_le_mul hL hR (norm_nonneg _) (by positivity)
          _ = C_neg * Real.exp (-α * (v - u)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  change ‖phiExt A α ε s t‖ ≤ (K * C_neg) * Real.exp (-α * (s - t))
  by_cases ht0 : 0 ≤ t
  · rw [phiExt_eq_phi_of_nonneg hΦ hA_cont hε (ht0.trans hts) ht0]
    exact (hΦb s t ht0 hts).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by linarith) hC_ge1) (Real.exp_pos _).le)
  · have ht_neg : t < 0 := not_le.mp ht0
    by_cases hs0 : s ≤ 0
    · exact (hstep_neg s t hts hs0).trans
        (by gcongr; exact le_mul_of_one_le_left (by positivity) hK1)
    · have hs_pos : 0 < s := not_le.mp hs0
      have hnorm : ‖phiExt A α ε s t‖ ≤ ‖phiExt A α ε s 0‖ * ‖phiExt A α ε 0 t‖ := by
        rw [← phiExt_comp hA_cont hε s 0 t]; exact ContinuousLinearMap.opNorm_comp_le _ _
      have hL : ‖phiExt A α ε s 0‖ ≤ K * Real.exp (-α * (s - 0)) := by
        rw [phiExt_eq_phi_of_nonneg hΦ hA_cont hε hs_pos.le le_rfl]; exact hΦb s 0 le_rfl hs_pos.le
      have hR := hstep_neg 0 t ht_neg.le le_rfl
      calc ‖phiExt A α ε s t‖ ≤ ‖phiExt A α ε s 0‖ * ‖phiExt A α ε 0 t‖ := hnorm
        _ ≤ (K * Real.exp (-α * (s - 0))) * (C_neg * Real.exp (-α * (0 - t))) :=
            mul_le_mul hL hR (norm_nonneg _) (by positivity)
        _ = (K * C_neg) * Real.exp (-α * (s - t)) := by
            have he : Real.exp (-α * (s - 0)) * Real.exp (-α * (0 - t)) =
                Real.exp (-α * (s - t)) := by rw [← Real.exp_add]; congr 1; ring
            calc (K * Real.exp (-α * (s - 0))) * (C_neg * Real.exp (-α * (0 - t)))
                = (K * C_neg) * (Real.exp (-α * (s - 0)) * Real.exp (-α * (0 - t))) := by ring
              _ = (K * C_neg) * Real.exp (-α * (s - t)) := by rw [he]

/-- Exponential upper bound for `phiExt`:
`∃ K_ext ≥ 1, ∀ s t, t ≤ s → ‖phiExt s t‖ ≤ K_ext e^{-α(s-t)}`. -/
theorem norm_phiExt_le_exp {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {K α M : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) {ε : ℝ} (hε : 0 < ε) :
    ∃ K_ext : ℝ, 1 ≤ K_ext ∧
      ∀ s t : ℝ, t ≤ s → ‖phiExt A α ε s t‖ ≤ K_ext * Real.exp (-α * (s - t)) := by
  have hK1 : 1 ≤ K := one_le_K_of_satisfiesP1 hΦ hA hP1
  obtain ⟨_, hα, _⟩ := (satisfiesP1_iff Φ K α).mp hP1
  have hC1 : 1 ≤ Real.exp ((max M α + α) * ε) := Real.one_le_exp (by positivity)
  exact ⟨K * Real.exp ((max M α + α) * ε), by nlinarith,
    fun s t hts ↦ norm_phiExt_le_explicit hΦ hA hP1 hε hts⟩

/-- Exponential lower bound for `phiExt` for all `s, t : ℝ`. -/
theorem norm_phiExt_ge_exp {n : ℕ} {A : ℝ → LinOp n} {M α ε : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (s t : ℝ) (ξ : Vec n) :
    ‖ξ‖ * Real.exp (-(max M α) * |s - t|) ≤ ‖phiExt A α ε s t ξ‖ := by
  have hcont := continuous_extA hA.continuous_A.continuousOn α hε
  let a := min t s; let b := max t s
  have hlip : ∀ τ ∈ Icc a b, ∀ x y : Vec n,
      ‖extA A α ε τ x - extA A α ε τ y‖ ≤ max M α * ‖x - y‖ := fun τ _ x y ↦ by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_extA_le (fun u hu ↦ hA.norm_le hu) hα.le τ) (norm_nonneg _))
  have ht_mem : t ∈ Icc a b := ⟨min_le_left t s, le_max_left t s⟩
  have hs_mem : s ∈ Icc a b := ⟨min_le_right t s, le_max_right t s⟩
  have hlow := ODE.exp_neg_mul_norm_sub_le_nonautFlow ht_mem hs_mem
    (continuous_uncurry_extA hcont).continuousOn hlip ξ 0
  have h0 : ODE.nonautFlow (fun r x ↦ extA A α ε r x) a b t 0 s = 0 := by
    rw [← xFlow_eq_nonautFlow hcont hlip hs_mem ht_mem 0,
      ← phiExt_apply hA.continuous_A.continuousOn hε]
    simp
  rw [← xFlow_eq_nonautFlow hcont hlip hs_mem ht_mem ξ,
    ← phiExt_apply hA.continuous_A.continuousOn hε, h0, sub_zero, sub_zero, mul_comm] at hlow
  exact hlow

/-! ### 5. Global Extended Nonlinear Flow `yFlow` -/

/-- Global nonlinear extended flow `y_ext(t, s, η)` for `y' = extA(r) y + extF(r, y)` with
`y(s) = η`. -/
def yFlow {n : ℕ} (A : ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (α ε t s : ℝ) (η : Vec n) : Vec n :=
  ODE.nonautFlowGlobal (fun r y ↦ extA A α ε r y + extF f ε r y) s η t

theorem yFlow_def {n : ℕ} (A : ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (α ε t s : ℝ) (η : Vec n) :
    yFlow A f α ε t s η =
      ODE.nonautFlowGlobal (fun r y ↦ extA A α ε r y + extF f ε r y) s η t := by rfl

theorem yFlow_apply {n : ℕ} (A : ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (α ε t s : ℝ) (η : Vec n) :
    yFlow A f α ε t s η =
      ODE.nonautFlowGlobal (fun r y ↦ extA A α ε r y + extF f ε r y) s η t := by rfl

@[simp]
theorem yFlow_self {n : ℕ} (A : ℝ → LinOp n) (f : ℝ → Vec n → Vec n)
    (α ε s : ℝ) (η : Vec n) :
    yFlow A f α ε s s η = η :=
  ODE.nonautFlowGlobal_init _ s η

private lemma continuous_uncurry_extAF {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ)))
    (hf : ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ univ)) (hε : 0 < ε) :
    Continuous (Function.uncurry (fun r y ↦ extA A α ε r y + extF f ε r y)) :=
  (continuous_uncurry_extA (continuous_extA hA α hε)).add (continuous_extF hf hε)

private lemma extAF_lip_on_Icc {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε γ : ℝ} (hA_cont : Continuous (extA A α ε)) (hγ : 0 ≤ γ)
    (hf_lip : ∀ t : ℝ, 0 ≤ t → ∀ y₁ y₂ : Vec n, ‖f t y₁ - f t y₂‖ ≤ γ * ‖y₁ - y₂‖) (a b : ℝ) :
    ∃ K_ab : ℝ, 0 ≤ K_ab ∧ ∀ τ ∈ Icc a b, ∀ y₁ y₂ : Vec n,
      ‖(extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂)‖ ≤
        K_ab * ‖y₁ - y₂‖ := by
  obtain ⟨K_A, hK_A0, hK_A⟩ := extA_lip_on_Icc hA_cont a b
  refine ⟨K_A + γ, add_nonneg hK_A0 hγ, fun τ hτ y₁ y₂ ↦ ?_⟩
  have hrew : (extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂) =
      (extA A α ε τ y₁ - extA A α ε τ y₂) + (extF f ε τ y₁ - extF f ε τ y₂) := by abel
  rw [hrew]
  exact (norm_add_le _ _).trans (add_le_add (hK_A τ hτ y₁ y₂)
    (norm_extF_sub_le hγ hf_lip ε τ y₁ y₂) |>.trans_eq (by ring))

private lemma extAF_lip_global {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {M α ε γ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f γ)
    (hα : 0 < α) (τ : ℝ) (y₁ y₂ : Vec n) :
    ‖(extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂)‖ ≤
      (max M α + γ) * ‖y₁ - y₂‖ := by
  obtain ⟨_, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hrew : (extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂) =
      extA A α ε τ (y₁ - y₂) + (extF f ε τ y₁ - extF f ε τ y₂) := by
    simp only [map_sub]; abel
  rw [hrew]
  calc ‖extA A α ε τ (y₁ - y₂) + (extF f ε τ y₁ - extF f ε τ y₂)‖
      ≤ ‖extA A α ε τ (y₁ - y₂)‖ + ‖extF f ε τ y₁ - extF f ε τ y₂‖ := norm_add_le _ _
    _ ≤ ‖extA A α ε τ‖ * ‖y₁ - y₂‖ + γ * ‖y₁ - y₂‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (norm_extF_sub_le hγ hf_lip ε τ y₁ y₂)
    _ ≤ max M α * ‖y₁ - y₂‖ + γ * ‖y₁ - y₂‖ := by
        gcongr; exact norm_extA_le (fun u hu ↦ hA.norm_le hu) hα.le τ
    _ = (max M α + γ) * ‖y₁ - y₂‖ := by ring

private lemma yFlow_eq_nonautFlow {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε K_ab a b t s : ℝ}
    (hAF_cont : Continuous (Function.uncurry (fun r y ↦ extA A α ε r y + extF f ε r y)))
    (hAF_lip : ∀ τ ∈ Icc a b, ∀ y₁ y₂ : Vec n,
      ‖(extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂)‖ ≤ K_ab * ‖y₁ - y₂‖)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (η : Vec n) :
    yFlow A f α ε t s η =
      ODE.nonautFlow (fun r y ↦ extA A α ε r y + extF f ε r y) a b s η t :=
  ODE.nonautFlowGlobal_eq_nonautFlow hs ht hAF_cont.continuousOn hAF_lip η

theorem yFlow_comp {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n} {α ε γ : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ) (hε : 0 < ε)
    (t s r : ℝ) (η : Vec n) :
    yFlow A f α ε t s (yFlow A f α ε s r η) = yFlow A f α ε t r η := by
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hAF_cont := continuous_uncurry_extAF (α := α) hA hf_cont.continuousOn hε
  let a := min (min t s) r - 1; let b := max (max t s) r + 1
  obtain ⟨K_ab, _, hAF_lip⟩ := extAF_lip_on_Icc (continuous_extA hA α hε) hγ hf_lip a b
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_left (min t s) r, min_le_left t s],
    by linarith [le_max_left (max t s) r, le_max_left t s]⟩
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_left (min t s) r, min_le_right t s],
    by linarith [le_max_left (max t s) r, le_max_right t s]⟩
  have hr : r ∈ Icc a b :=
    ⟨by linarith [min_le_right (min t s) r], by linarith [le_max_right (max t s) r]⟩
  rw [yFlow_eq_nonautFlow hAF_cont hAF_lip hs hr η, yFlow_eq_nonautFlow hAF_cont hAF_lip ht hs _,
    yFlow_eq_nonautFlow hAF_cont hAF_lip ht hr η]
  exact ODE.nonautFlow_comp hr hs ht hAF_cont.continuousOn hAF_lip η

theorem hasDerivAt_yFlow {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n} {α ε γ : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ) (hε : 0 < ε)
    (t s : ℝ) (η : Vec n) :
    HasDerivAt (fun τ ↦ yFlow A f α ε τ s η)
      (extA A α ε t (yFlow A f α ε t s η) + extF f ε t (yFlow A f α ε t s η)) t := by
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hAF_cont := continuous_uncurry_extAF (α := α) hA hf_cont.continuousOn hε
  let a := min t s - 1; let b := max t s + 1
  obtain ⟨K_ab, _, hAF_lip⟩ := extAF_lip_on_Icc (continuous_extA hA α hε) hγ hf_lip a b
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_right t s], by linarith [le_max_right t s]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_left t s], by linarith [le_max_left t s]⟩
  have hd := ODE.hasDerivAt_nonautFlow hs hAF_cont.continuousOn hAF_lip η ht
  rw [← yFlow_eq_nonautFlow hAF_cont hAF_lip (Ioo_subset_Icc_self ht) hs η] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
  exact yFlow_eq_nonautFlow hAF_cont hAF_lip hτ hs η

theorem continuous_yFlow {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n} {α ε γ : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ) (hε : 0 < ε) :
    Continuous (fun p : ℝ × ℝ × Vec n ↦ yFlow A f α ε p.1 p.2.1 p.2.2) := by
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hAF_cont := continuous_uncurry_extAF (α := α) hA hf_cont.continuousOn hε
  refine continuous_iff_continuousAt.mpr fun ⟨t₀, s₀, η₀⟩ ↦
    Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  let a := min t₀ s₀ - 1; let b := max t₀ s₀ + 1
  obtain ⟨K_ab, hK_ab, hAF_lip⟩ := extAF_lip_on_Icc (continuous_extA hA α hε) hγ hf_lip a b
  let C : ℝ := Real.exp (K_ab * (b - a))
  have hC_pos : 0 < C := Real.exp_pos _
  have hIcc_t : ∀ᶠ t in 𝓝 t₀, t ∈ Icc a b :=
    Icc_mem_nhds (by linarith [min_le_left t₀ s₀]) (by linarith [le_max_left t₀ s₀])
  have hnear_t : ∀ᶠ t in 𝓝 t₀,
      t ∈ Icc a b ∧ dist (yFlow A f α ε t s₀ η₀) (yFlow A f α ε t₀ s₀ η₀) < δ / 3 :=
    hIcc_t.and (Metric.tendsto_nhds.mp
      (hasDerivAt_yFlow (α := α) hA hP2 hε t₀ s₀ η₀).continuousAt (δ / 3) (by positivity))
  have hIcc_s : ∀ᶠ s in 𝓝 s₀, s ∈ Icc a b :=
    Icc_mem_nhds (by linarith [min_le_right t₀ s₀]) (by linarith [le_max_right t₀ s₀])
  have hnear_s : ∀ᶠ s in 𝓝 s₀,
      s ∈ Icc a b ∧ dist (yFlow A f α ε s s₀ η₀) η₀ < δ / (3 * C) :=
    hIcc_s.and (by
      simpa [yFlow_self] using Metric.tendsto_nhds.mp
        (hasDerivAt_yFlow (α := α) hA hP2 hε s₀ s₀ η₀).continuousAt (δ / (3 * C))
        (by positivity))
  have hprod : ∀ᶠ p : ℝ × ℝ × Vec n in 𝓝 (t₀, s₀, η₀),
      (p.1 ∈ Icc a b ∧ dist (yFlow A f α ε p.1 s₀ η₀) (yFlow A f α ε t₀ s₀ η₀) < δ / 3) ∧
      (p.2.1 ∈ Icc a b ∧ dist (yFlow A f α ε p.2.1 s₀ η₀) η₀ < δ / (3 * C)) ∧
      dist p.2.2 η₀ < δ / (3 * C) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact hnear_t.prod_mk (hnear_s.prod_mk (Metric.ball_mem_nhds η₀ (by positivity)))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hprod
  refine ⟨r, hr_pos, fun {p} hp ↦ ?_⟩
  rcases hr hp with ⟨⟨ht, hdt⟩, ⟨hs, hds⟩, hdη⟩
  have h1 : dist (yFlow A f α ε p.1 p.2.1 p.2.2) (yFlow A f α ε p.1 s₀ η₀) ≤
      C * dist p.2.2 (yFlow A f α ε p.2.1 s₀ η₀) := by
    rw [← yFlow_comp hA hP2 hε p.1 p.2.1 s₀ η₀,
      yFlow_eq_nonautFlow hAF_cont hAF_lip ht hs p.2.2,
      yFlow_eq_nonautFlow hAF_cont hAF_lip ht hs (yFlow A f α ε p.2.1 s₀ η₀)]
    have hexp : Real.exp (K_ab * |p.1 - p.2.1|) ≤ C := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩) hK_ab)
    exact (ODE.dist_nonautFlow_self_le hs ht hAF_cont.continuousOn hAF_lip _ _).trans
      ((mul_le_mul_of_nonneg_left hexp dist_nonneg).trans_eq (mul_comm _ _))
  have h2 : dist p.2.2 (yFlow A f α ε p.2.1 s₀ η₀) < 2 * (δ / (3 * C)) :=
    (dist_triangle _ η₀ _).trans_lt (by rw [dist_comm η₀]; linarith)
  have h1' : dist (yFlow A f α ε p.1 p.2.1 p.2.2) (yFlow A f α ε p.1 s₀ η₀) < 2 * δ / 3 :=
    h1.trans_lt ((mul_lt_mul_of_pos_left h2 hC_pos).trans_eq (by field_simp))
  exact (dist_triangle _ (yFlow A f α ε p.1 s₀ η₀) _).trans_lt (by linarith)

theorem yFlow_eq_of_isNonlinearFlow {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {y : ℝ → ℝ → Vec n → Vec n} {α ε γ : ℝ}
    (hy : IsNonlinearFlow A f y) (hA : ContinuousOn A (Ici (0 : ℝ)))
    (hP2 : SatisfiesP2 f γ) (hε : 0 < ε) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (η : Vec n) :
    yFlow A f α ε t s η = y t s η := by
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hAF_cont := continuous_uncurry_extAF (α := α) hA hf_cont.continuousOn hε
  let a := min t s; let b := max t s
  obtain ⟨K_ab, _, hAF_lip⟩ := extAF_lip_on_Icc (continuous_extA hA α hε) hγ hf_lip a b
  have ht_mem : t ∈ Icc a b := ⟨min_le_left t s, le_max_left t s⟩
  have hs_mem : s ∈ Icc a b := ⟨min_le_right t s, le_max_right t s⟩
  have hγ_cont : ContinuousOn (fun τ ↦ y τ s η) (Icc a b) :=
    (hy.continuous_y.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (s, η)))).continuousOn
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := η) (γ := fun τ ↦ y τ s η) hs_mem
    hAF_cont.continuousOn hAF_lip hγ_cont (hy.y_self s hs η)
    (fun u hu ↦ by
      have hu0 : 0 ≤ u := (le_min ht hs).trans hu.1.le
      rw [extA_of_nonneg A α ε hu0, extF_of_nonneg f ε hu0]
      exact hy.hasDerivAt_y u s hu0 hs η) ht_mem
  rw [yFlow_eq_nonautFlow hAF_cont hAF_lip ht_mem hs_mem η]
  exact heq.symm

theorem yFlow_eq_exp_of_le_neg_eps {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε γ t s : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ)
    (hε : 0 < ε) (ht : t ≤ -ε) (hs : s ≤ -ε) (η : Vec n) :
    yFlow A f α ε t s η = Real.exp (-α * (t - s)) • η := by
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hAF_cont := continuous_uncurry_extAF (α := α) hA hf_cont.continuousOn hε
  let a := min t s; let b := max t s
  obtain ⟨K_ab, _, hAF_lip⟩ := extAF_lip_on_Icc (continuous_extA hA α hε) hγ hf_lip a b
  have ht_mem : t ∈ Icc a b := ⟨min_le_left t s, le_max_left t s⟩
  have hs_mem : s ∈ Icc a b := ⟨min_le_right t s, le_max_right t s⟩
  let γ_sol : ℝ → Vec n := fun r ↦ Real.exp (-α * (r - s)) • η
  have hγ_cont : ContinuousOn γ_sol (Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
      continuous_const).continuousOn
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := η) (γ := γ_sol) hs_mem
    hAF_cont.continuousOn hAF_lip hγ_cont
    (by simp only [γ_sol, sub_self, mul_zero, Real.exp_zero, one_smul])
    (fun r hr ↦ by
      have hr_le : r ≤ -ε := hr.2.le.trans (max_le ht hs)
      rw [extA_eq_of_le_neg_eps A α hε hr_le, extF_eq_zero_of_le_neg_eps f hε hr_le, add_zero]
      have hlin : HasDerivAt (fun x : ℝ ↦ -α * (x - s)) (-α) r := by
        simpa using ((hasDerivAt_id r).sub_const s).const_mul (-α)
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * (x - s)))
          (Real.exp (-α * (r - s)) * (-α)) r := hlin.exp
      refine (hexp.smul_const η).congr_deriv ?_
      dsimp [γ_sol]
      simp [mul_comm, smul_smul]) ht_mem
  rw [yFlow_eq_nonautFlow hAF_cont hAF_lip ht_mem hs_mem η]
  exact heq.symm

theorem yFlow_eq_phiExt_of_le_neg_eps {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε γ t s : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ)
    (hε : 0 < ε) (ht : t ≤ -ε) (hs : s ≤ -ε) (η : Vec n) :
    yFlow A f α ε t s η = phiExt A α ε t s η := by
  rw [yFlow_eq_exp_of_le_neg_eps hA hP2 hε ht hs η, phiExt_eq_exp_of_le_neg_eps hA hε ht hs]
  simp

theorem dist_yFlow_le_exp {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {M α ε γ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f γ)
    (hα : 0 < α) (hε : 0 < ε) (t s : ℝ) (η₁ η₂ : Vec n) :
    ‖yFlow A f α ε t s η₁ - yFlow A f α ε t s η₂‖ ≤
      ‖η₁ - η₂‖ * Real.exp ((max M α + γ) * |t - s|) := by
  have hAF_cont := continuous_uncurry_extAF (α := α) hA.continuous_A.continuousOn
    ((satisfiesP2_iff f γ).mp hP2).1.continuousOn hε
  let a := min s t; let b := max s t
  have hs_mem : s ∈ Icc a b := ⟨min_le_left s t, le_max_left s t⟩
  have ht_mem : t ∈ Icc a b := ⟨min_le_right s t, le_max_right s t⟩
  have hlip : ∀ τ ∈ Icc a b, ∀ y₁ y₂ : Vec n,
      ‖(extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂)‖ ≤
        (max M α + γ) * ‖y₁ - y₂‖ := fun τ _ ↦ extAF_lip_global hA hP2 hα τ
  rw [yFlow_eq_nonautFlow hAF_cont hlip ht_mem hs_mem η₁,
    yFlow_eq_nonautFlow hAF_cont hlip ht_mem hs_mem η₂]
  simpa only [dist_eq_norm] using
    ODE.dist_nonautFlow_self_le hs_mem ht_mem hAF_cont.continuousOn hlip η₁ η₂

theorem norm_yFlow_ge_exp {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {M α ε γ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f γ)
    (hf0 : ∀ t : ℝ, 0 ≤ t → f t 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (t s : ℝ) (η : Vec n) :
    ‖η‖ * Real.exp (-(max M α + γ) * |t - s|) ≤ ‖yFlow A f α ε t s η‖ := by
  have hAF_cont := continuous_uncurry_extAF (α := α) hA.continuous_A.continuousOn
    ((satisfiesP2_iff f γ).mp hP2).1.continuousOn hε
  let a := min s t; let b := max s t
  have hs_mem : s ∈ Icc a b := ⟨min_le_left s t, le_max_left s t⟩
  have ht_mem : t ∈ Icc a b := ⟨min_le_right s t, le_max_right s t⟩
  have hlip : ∀ τ ∈ Icc a b, ∀ y₁ y₂ : Vec n,
      ‖(extA A α ε τ y₁ + extF f ε τ y₁) - (extA A α ε τ y₂ + extF f ε τ y₂)‖ ≤
        (max M α + γ) * ‖y₁ - y₂‖ := fun τ _ ↦ extAF_lip_global hA hP2 hα τ
  have h0_flow : ODE.nonautFlow (fun r y ↦ extA A α ε r y + extF f ε r y) a b s 0 t = 0 :=
    (ODE.eq_nonautFlow_of_hasDerivAt (γ := fun _ : ℝ ↦ (0 : Vec n)) hs_mem
      hAF_cont.continuousOn hlip continuousOn_const rfl (fun r _ ↦ by
        simp only [map_zero, extF_zero hf0, add_zero]
        exact hasDerivAt_const r (0 : Vec n)) ht_mem).symm
  have hlow := ODE.exp_neg_mul_norm_sub_le_nonautFlow hs_mem ht_mem hAF_cont.continuousOn hlip η 0
  rw [← yFlow_eq_nonautFlow hAF_cont hlip ht_mem hs_mem η, h0_flow, sub_zero, sub_zero,
    mul_comm] at hlow
  exact hlow

end Papers.arxiv_2310_09936

end
