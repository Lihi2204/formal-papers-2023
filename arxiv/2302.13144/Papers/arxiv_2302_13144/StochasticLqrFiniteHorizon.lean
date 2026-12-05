module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2302_13144.DynamicProgrammingBias
public import Papers.arxiv_2302_13144.FiniteHorizonFormulation

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Section 5.2 Finite-Horizon Additive-Noise Stochastic LQR

Formalization of the finite-horizon additive-noise stochastic LQR trajectory and cost
decomposition in Section 5.2 (`discussion.tex` `\label{sec:extension}`) of Xiangyuan Zhang and
Tamer Başar, *"Revisiting LQR Control from the Perspective of Receding-Horizon Policy Gradient"*
(`arXiv:2302.13144`, Jan. 2024):
1. **Noisy closed-loop linear dynamics**: `noisyClosedLoopStateTV` evolving via
   $x_{t+1} = (A - B K_t) x_t + w_t$.
2. **Expected finite-horizon stochastic LQR cost**: `stochasticLqrFiniteHorizonCost`.
3. **Additive-noise trace decomposition**:
   `stochasticLqrFiniteHorizonCost_eq_finiteLqrCost_add_trace` and optimal-gain specialization
   `stochasticLqrFiniteHorizonCost_opt_eq_finiteLqrCost_add_trace`.

## Main declarations

- `Papers.arxiv_2302_13144.noisyClosedLoopStateTV`
- `Papers.arxiv_2302_13144.stochasticLqrFiniteHorizonCost`
- `Papers.arxiv_2302_13144.stochasticLqrFiniteHorizonCost_eq_finiteLqrCost_add_trace`
- `Papers.arxiv_2302_13144.stochasticLqrFiniteHorizonCost_opt_eq_finiteLqrCost_add_trace`

## Source correspondence

In `discussion.tex` (`arXiv:2302.13144`, Section 5.2): additive-noise dynamics $x_{t+1} = A x_t
+ B u_t + w_t$ and
finite-horizon expected quadratic cost decomposition.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2302_13144

section NoisyDynamicsAndCost

variable {n m Ω : Type*} [Fintype n] [Fintype m]

/-- Closed-loop state trajectory under time-varying linear state-feedback gains
`K : ℕ → Matrix m n ℝ` and additive disturbances `w : ℕ → Ω → n → ℝ`:
$x_{t+1}(\omega) = (A - B K_t) x_t(\omega) + w_t(\omega)$. -/
def noisyClosedLoopStateTV (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) : ℕ → Ω → n → ℝ
  | 0 => x₀
  | t + 1 => fun ω ↦ (A - B * K t) *ᵥ noisyClosedLoopStateTV A B K x₀ w t ω + w t ω

/-- Definitional recursion for `noisyClosedLoopStateTV`. -/
theorem noisyClosedLoopStateTV_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    noisyClosedLoopStateTV A B K x₀ w =
      Nat.rec x₀ (fun t xt ω ↦ (A - B * K t) *ᵥ xt ω + w t ω) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [noisyClosedLoopStateTV, ih]

/-- Initial condition `noisyClosedLoopStateTV A B K x₀ w 0 ω = x₀ ω`. -/
@[simp, grind =]
lemma noisyClosedLoopStateTV_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω) :
    noisyClosedLoopStateTV A B K x₀ w 0 ω = x₀ ω := rfl

/-- One-step transition `noisyClosedLoopStateTV A B K x₀ w (t + 1) ω`. -/
@[simp, grind =]
lemma noisyClosedLoopStateTV_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) :
    noisyClosedLoopStateTV A B K x₀ w (t + 1) ω =
      (A - B * K t) *ᵥ noisyClosedLoopStateTV A B K x₀ w t ω + w t ω := rfl

/-- Expected finite-$N$-horizon LQR objective under additive disturbances `w` and time-varying
state-feedback policy `K`. -/
noncomputable def stochasticLqrFiniteHorizonCost [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) : ℝ :=
  (∑ t ∈ Finset.range N,
      ∫ ω, noisyClosedLoopStateTV A B K x₀ w t ω ⬝ᵥ
        ((Q + (K t)ᵀ * R * K t) *ᵥ noisyClosedLoopStateTV A B K x₀ w t ω) ∂μ) +
    ∫ ω, noisyClosedLoopStateTV A B K x₀ w N ω ⬝ᵥ
      (QN *ᵥ noisyClosedLoopStateTV A B K x₀ w N ω) ∂μ

/-- Definitional formula for `stochasticLqrFiniteHorizonCost`. -/
theorem stochasticLqrFiniteHorizonCost_def [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    stochasticLqrFiniteHorizonCost μ A B Q R QN N K x₀ w =
      (∑ t ∈ Finset.range N,
          ∫ ω, noisyClosedLoopStateTV A B K x₀ w t ω ⬝ᵥ
            ((Q + (K t)ᵀ * R * K t) *ᵥ noisyClosedLoopStateTV A B K x₀ w t ω) ∂μ) +
        ∫ ω, noisyClosedLoopStateTV A B K x₀ w N ω ⬝ᵥ
          (QN *ᵥ noisyClosedLoopStateTV A B K x₀ w N ω) ∂μ := rfl

end NoisyDynamicsAndCost

section PrivateDecompositionHelpers

variable {n m Ω : Type*} [Fintype n] [Fintype m] [MeasurableSpace Ω]

private lemma memLp_finset_sum_real {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_noisyClosedLoopStateTV (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) (t : ℕ) :
    Measurable (noisyClosedLoopStateTV A B K x₀ w t) := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    refine Measurable.of_eval fun i ↦ ?_
    simp only [noisyClosedLoopStateTV_succ, Matrix.mulVec, dotProduct, Pi.add_apply]
    exact (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp ih)).add
      ((measurable_pi_apply i).comp (hw t))

private lemma noisyClosedLoopStateTV_memLp {μ : Measure Ω} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    (hx₀ : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ) (t : ℕ) (i : n) :
    MemLp (fun ω ↦ noisyClosedLoopStateTV A B K x₀ w t ω i) 2 μ := by
  induction t generalizing i with
  | zero => exact hx₀ i
  | succ t ih =>
    have hsum : MemLp (fun ω ↦ ∑ j : n,
        (A - B * K t) i j * noisyClosedLoopStateTV A B K x₀ w t ω j) 2 μ :=
      memLp_finset_sum_real Finset.univ fun j _ ↦ (ih j).const_mul ((A - B * K t) i j)
    have heq : (fun ω ↦ noisyClosedLoopStateTV A B K x₀ w (t + 1) ω i) =
        (fun ω ↦ ∑ j : n, (A - B * K t) i j * noisyClosedLoopStateTV A B K x₀ w t ω j) +
          (fun ω ↦ w t ω i) := by
      funext ω; simp [noisyClosedLoopStateTV_succ, Matrix.mulVec, dotProduct]
    rw [heq]
    exact hsum.add (hw t i)

private lemma integrable_dotProduct_mulVec_of_memLp {μ : Measure Ω} {X Y : Ω → n → ℝ}
    (hX : ∀ i : n, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ i : n, MemLp (fun ω ↦ Y ω i) 2 μ)
    (M : Matrix n n ℝ) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ Y ω)) μ := by
  have heq : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ Y ω)) =
      fun ω ↦ ∑ i : n, ∑ j : n, M i j * (X ω i * Y ω j) := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((hX i).integrable_mul (hY j)).const_mul (M i j)

private def evalNoisyHistory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ)
    (N : ℕ) : (t : ℕ) → t ≤ N →
    ((insert (none : Option ℕ) ((Finset.range N).image some) : Finset (Option ℕ)) → n → ℝ) →
      n → ℝ
  | 0, _, h => h ⟨none, Finset.mem_insert_self _ _⟩
  | t + 1, ht, h =>
      (A - B * K t) *ᵥ evalNoisyHistory A B K N t (Nat.le_of_succ_le ht) h +
        h ⟨some t, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (Finset.mem_range.mpr (Nat.lt_of_succ_le ht)))⟩

private lemma measurable_evalNoisyHistory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (N : ℕ) (t : ℕ) (ht : t ≤ N) :
    Measurable (evalNoisyHistory A B K N t ht) := by
  induction t with
  | zero => exact measurable_pi_apply _
  | succ t ih =>
    refine Measurable.of_eval fun i ↦ ?_
    simp only [evalNoisyHistory, Matrix.mulVec, dotProduct, Pi.add_apply]
    exact (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp (ih (Nat.le_of_succ_le ht)))).add
      ((measurable_pi_apply i).comp (measurable_pi_apply _))

omit [MeasurableSpace Ω] in
private lemma noisyClosedLoopStateTV_eq_evalNoisyHistory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (N : ℕ) (t : ℕ) (ht : t ≤ N) (ω : Ω) :
    noisyClosedLoopStateTV A B K x₀ w t ω =
      evalNoisyHistory A B K N t ht
        (fun i : (insert (none : Option ℕ) ((Finset.range N).image some) : Finset (Option ℕ)) ↦
          i.1.elim x₀ w ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [noisyClosedLoopStateTV_succ, ih (Nat.le_of_succ_le ht)]
    rfl

private lemma indepFun_noisyClosedLoopStateTV_noise {μ : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) (N : ℕ) :
    IndepFun (noisyClosedLoopStateTV A B K x₀ w N) (w N) μ := by
  let S : Finset (Option ℕ) := insert none ((Finset.range N).image some)
  let T : Finset (Option ℕ) := {some N}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S]
  have hf_meas : ∀ i : Option ℕ, Measurable (i.elim x₀ w) := fun i ↦ by
    cases i with
    | none => exact hx₀_meas
    | some t => exact hw_meas t
  have hind := (hindep.indepFun_finset S T hST hf_meas).comp
    (measurable_evalNoisyHistory A B K N N le_rfl)
    (measurable_pi_apply (⟨some N, Finset.mem_singleton_self _⟩ : T))
  have hL : (evalNoisyHistory A B K N N le_rfl ∘
      fun a (i : S) ↦ i.1.elim x₀ w a) = noisyClosedLoopStateTV A B K x₀ w N :=
    funext fun ω ↦ (noisyClosedLoopStateTV_eq_evalNoisyHistory A B K x₀ w N N le_rfl ω).symm
  have hR : ((fun g : T → n → ℝ ↦ g ⟨some N, Finset.mem_singleton_self _⟩) ∘
      fun a (i : T) ↦ i.1.elim x₀ w a) = w N := rfl
  rwa [hL, hR] at hind

private lemma integral_dotProduct_mulVec_cross_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → n → ℝ} (hXY : IndepFun X Y μ)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_lp : ∀ i : n, MemLp (fun ω ↦ X ω i) 2 μ) (hY_lp : ∀ i : n, MemLp (fun ω ↦ Y ω i) 2 μ)
    (hY_zero : ∫ ω, Y ω ∂μ = 0) (M : Matrix n n ℝ) :
    ∫ ω, X ω ⬝ᵥ (M *ᵥ Y ω) ∂μ = 0 := by
  have heq : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ Y ω)) =
      fun ω ↦ ∑ i : n, ∑ j : n, M i j * (X ω i * Y ω j) := by
    funext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j : n, Integrable (fun ω ↦ M i j * (X ω i * Y ω j)) μ := fun i j ↦
    ((hX_lp i).integrable_mul (hY_lp j)).const_mul (M i j)
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul]
  have hij : IndepFun (fun ω ↦ X ω i) (fun ω ↦ Y ω j) μ :=
    hXY.comp (measurable_pi_apply i) (measurable_pi_apply j)
  have hmul := hij.integral_fun_mul_eq_mul_integral
    ((measurable_pi_apply i).comp hX_meas).aestronglyMeasurable
    ((measurable_pi_apply j).comp hY_meas).aestronglyMeasurable
  have hYj_zero : ∫ ω, Y ω j ∂μ = 0 :=
    (eval_integral (fun k ↦ (hY_lp k).integrable one_le_two) j).symm.trans (congrFun hY_zero j)
  rw [hmul, hYj_zero, mul_zero, mul_zero]

private lemma integral_noisy_step_quad {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ) (QN : Matrix n n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) (N : ℕ) :
    ∫ ω, noisyClosedLoopStateTV A B K x₀ w (N + 1) ω ⬝ᵥ
        (QN *ᵥ noisyClosedLoopStateTV A B K x₀ w (N + 1) ω) ∂μ =
      (∫ ω, noisyClosedLoopStateTV A B K x₀ w N ω ⬝ᵥ
          (((A - B * K N)ᵀ * QN * (A - B * K N)) *ᵥ
            noisyClosedLoopStateTV A B K x₀ w N ω) ∂μ) +
        (QN * vecSecondMoment μ (w N)).trace := by
  let xN := noisyClosedLoopStateTV A B K x₀ w N
  let M := A - B * K N
  have hxN_meas : Measurable xN := measurable_noisyClosedLoopStateTV A B K hx₀_meas hw_meas N
  have hxN_lp : ∀ i : n, MemLp (fun ω ↦ xN ω i) 2 μ :=
    noisyClosedLoopStateTV_memLp A B K hx₀_lp hw_lp N
  have hMxN_lp : ∀ i : n, MemLp (fun ω ↦ (M *ᵥ xN ω) i) 2 μ := fun i ↦ by
    have hsum : MemLp (fun ω ↦ ∑ j : n, M i j * xN ω j) 2 μ :=
      memLp_finset_sum_real Finset.univ fun j _ ↦ (hxN_lp j).const_mul (M i j)
    simpa only [Matrix.mulVec, dotProduct] using hsum
  have hMxN_meas : Measurable (fun ω ↦ M *ᵥ xN ω) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp hxN_meas)
  have hmulVec_meas : Measurable (fun v : n → ℝ ↦ M *ᵥ v) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hind_N := indepFun_noisyClosedLoopStateTV_noise A B K x₀ w hx₀_meas hw_meas hindep N
  have hind_M : IndepFun (fun ω ↦ M *ᵥ xN ω) (w N) μ :=
    hind_N.comp hmulVec_meas measurable_id
  have hsplit_pt : ∀ ω : Ω,
      noisyClosedLoopStateTV A B K x₀ w (N + 1) ω ⬝ᵥ
          (QN *ᵥ noisyClosedLoopStateTV A B K x₀ w (N + 1) ω) =
        (xN ω ⬝ᵥ ((Mᵀ * QN * M) *ᵥ xN ω) + w N ω ⬝ᵥ (QN *ᵥ w N ω)) +
          ((M *ᵥ xN ω) ⬝ᵥ (QN *ᵥ w N ω) + (M *ᵥ xN ω) ⬝ᵥ (QNᵀ *ᵥ w N ω)) := fun ω ↦ by
    rw [noisyClosedLoopStateTV_succ]
    change (M *ᵥ xN ω + w N ω) ⬝ᵥ (QN *ᵥ (M *ᵥ xN ω + w N ω)) = _
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : (M *ᵥ xN ω) ⬝ᵥ (QN *ᵥ (M *ᵥ xN ω)) = xN ω ⬝ᵥ ((Mᵀ * QN * M) *ᵥ xN ω) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (xN ω) Mᵀ, Matrix.vecMul_transpose]
    have h2 : w N ω ⬝ᵥ (QN *ᵥ (M *ᵥ xN ω)) = (M *ᵥ xN ω) ⬝ᵥ (QNᵀ *ᵥ w N ω) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]
    ring
  have h_int1 := integrable_dotProduct_mulVec_of_memLp hxN_lp hxN_lp (Mᵀ * QN * M)
  have h_int2 := integrable_dotProduct_mulVec_of_memLp (hw_lp N) (hw_lp N) QN
  have h_int3 := integrable_dotProduct_mulVec_of_memLp hMxN_lp (hw_lp N) QN
  have h_int4 := integrable_dotProduct_mulVec_of_memLp hMxN_lp (hw_lp N) QNᵀ
  have h_int12 : Integrable
      (fun ω ↦ xN ω ⬝ᵥ ((Mᵀ * QN * M) *ᵥ xN ω) + w N ω ⬝ᵥ (QN *ᵥ w N ω)) μ := h_int1.add h_int2
  have h_int34 : Integrable
      (fun ω ↦ (M *ᵥ xN ω) ⬝ᵥ (QN *ᵥ w N ω) + (M *ᵥ xN ω) ⬝ᵥ (QNᵀ *ᵥ w N ω)) μ := h_int3.add h_int4
  have hcross1 : ∫ ω, (M *ᵥ xN ω) ⬝ᵥ (QN *ᵥ w N ω) ∂μ = 0 :=
    integral_dotProduct_mulVec_cross_eq_zero hind_M hMxN_meas (hw_meas N) hMxN_lp (hw_lp N)
      (hw_zero N) QN
  have hcross2 : ∫ ω, (M *ᵥ xN ω) ⬝ᵥ (QNᵀ *ᵥ w N ω) ∂μ = 0 :=
    integral_dotProduct_mulVec_cross_eq_zero hind_M hMxN_meas (hw_meas N) hMxN_lp (hw_lp N)
      (hw_zero N) QNᵀ
  simp_rw [hsplit_pt]
  rw [integral_add h_int12 h_int34, integral_add h_int1 h_int2, integral_add h_int3 h_int4,
    hcross1, hcross2, add_zero, add_zero,
    ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment QN (hw_lp N)]

private lemma finiteLqrCost_succ_step (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) :
    finiteLqrCost A B Q R QN S₀ (N + 1) K =
      finiteLqrCost A B Q R (Matrix.lyapunovStep A B Q R (K N) QN) S₀ N K := by
  rw [finiteLqrCost_def, finiteLqrCost_def, Finset.sum_range_succ, closedLoopGramianTV_succ,
    Matrix.lyapunovStep_def, add_assoc]
  congr 1
  have hcyc :
      (QN * ((A - B * K N) * closedLoopGramianTV A B K S₀ N * (A - B * K N)ᵀ)).trace =
        (((A - B * K N)ᵀ * QN * (A - B * K N)) * closedLoopGramianTV A B K S₀ N).trace := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
  rw [hcyc, ← Matrix.trace_add]
  congr 1
  rw [← Matrix.add_mul]
  congr 1
  abel

private lemma rhpgLyapBack_succ_step (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) (k : ℕ) :
    rhpgLyapBack A B Q R QN (N + 1) K (k + 1) =
      rhpgLyapBack A B Q R (Matrix.lyapunovStep A B Q R (K N) QN) N K k := by
  induction k with
  | zero => simp [rhpgLyapBack_zero, rhpgLyapBack_succ]
  | succ k ih =>
    change Matrix.lyapunovStep A B Q R (K (N + 1 - (k + 1 + 1)))
        (rhpgLyapBack A B Q R QN (N + 1) K (k + 1)) =
      Matrix.lyapunovStep A B Q R (K (N - (k + 1)))
        (rhpgLyapBack A B Q R (Matrix.lyapunovStep A B Q R (K N) QN) N K k)
    rw [ih, show N + 1 - (k + 1 + 1) = N - (k + 1) by omega]

private lemma rhpgLyap_succ_step (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) {s : ℕ} (hs : s < N) :
    rhpgLyap A B Q R QN (N + 1) K (s + 1) =
      rhpgLyap A B Q R (Matrix.lyapunovStep A B Q R (K N) QN) N K (s + 1) := by
  rw [rhpgLyap_apply, rhpgLyap_apply]
  have h1 : N + 1 - (s + 1) = (N - (s + 1)) + 1 := by omega
  rw [h1, rhpgLyapBack_succ_step]

private lemma rhpgLyap_finiteOptGain_eq_rdeMatrix [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (N t : ℕ) :
    rhpgLyap A B Q R QN N (finiteOptGain A B Q R QN N) t = rdeMatrix A B Q R QN N t := by
  suffices h : ∀ k t, N - t = k →
      rhpgLyap A B Q R QN N (finiteOptGain A B Q R QN N) t = rdeMatrix A B Q R QN N t from
    h (N - t) t rfl
  intro k; induction k with
  | zero =>
    intro t ht
    have hle := Nat.sub_eq_zero_iff_le.mp ht
    rw [rhpgLyap_of_le A B Q R QN hle, rdeMatrix_of_le A B Q R QN hle]
  | succ k ih =>
    intro t ht
    have htN : t < N := by omega
    have hnext : rhpgLyap A B Q R QN N (finiteOptGain A B Q R QN N) (t + 1) =
        rdeMatrix A B Q R QN N (t + 1) := ih (t + 1) (by omega)
    have hK : finiteOptGain A B Q R QN N t =
        Matrix.lqrGain A B R (rhpgLyap A B Q R QN N (finiteOptGain A B Q R QN N) (t + 1)) := by
      rw [finiteOptGain_apply, hnext]
    have hsub := Matrix.lyapunovStep_sub_riccatiStep A B hQ hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N (finiteOptGain A B Q R QN N) (t + 1))
      (Matrix.lqrGain A B R (rhpgLyap A B Q R QN N (finiteOptGain A B Q R QN N) (t + 1)))
    rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_eq_zero] at hsub
    rw [rhpgLyap_step A B Q R QN htN, hK, hsub, hnext, rdeMatrix_step A B Q R QN htN]

end PrivateDecompositionHelpers

section FiniteHorizonStochasticDecomposition

variable {n m Ω : Type*} [Fintype n] [Fintype m] [MeasurableSpace Ω]

/-- **Additive-noise finite-horizon LQR cost decomposition (`discussion.tex` §5.2)**:
for independent zero-mean disturbances $\{w_t\}_{t < N}$ independent of $x_0$, the expected
finite-horizon stochastic LQR cost equals the deterministic finite-horizon LQR cost with initial
covariance $\Sigma_0 = \mathbb{E}[x_0 x_0^\top]$ plus the trace sum
$\sum_{s=0}^{N-1} \mathrm{tr}(\tilde{P}_{s+1} \mathbb{E}[w_s w_s^\top])$. -/
theorem stochasticLqrFiniteHorizonCost_eq_finiteLqrCost_add_trace (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (K : ℕ → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrFiniteHorizonCost μ A B Q R QN N K x₀ w =
      finiteLqrCost A B Q R QN (vecSecondMoment μ x₀) N K +
        ∑ s ∈ Finset.range N,
          (rhpgLyap A B Q R QN N K (s + 1) * vecSecondMoment μ (w s)).trace := by
  induction N generalizing QN with
  | zero =>
    rw [stochasticLqrFiniteHorizonCost_def, finiteLqrCost_zero]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
    exact ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment QN hx₀_lp
  | succ N ih =>
    let QN' := Matrix.lyapunovStep A B Q R (K N) QN
    have hstep_cost :
        stochasticLqrFiniteHorizonCost μ A B Q R QN (N + 1) K x₀ w =
          stochasticLqrFiniteHorizonCost μ A B Q R QN' N K x₀ w +
            (QN * vecSecondMoment μ (w N)).trace := by
      rw [stochasticLqrFiniteHorizonCost_def, stochasticLqrFiniteHorizonCost_def,
        Finset.sum_range_succ,
        integral_noisy_step_quad A B K QN x₀ w hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep N]
      have hxN_lp := noisyClosedLoopStateTV_memLp A B K hx₀_lp hw_lp N
      have h_int_stage := integrable_dotProduct_mulVec_of_memLp hxN_lp hxN_lp
        (Q + (K N)ᵀ * R * K N)
      have h_int_quad := integrable_dotProduct_mulVec_of_memLp hxN_lp hxN_lp
        ((A - B * K N)ᵀ * QN * (A - B * K N))
      have hcombine :
          (∫ ω, noisyClosedLoopStateTV A B K x₀ w N ω ⬝ᵥ
              ((Q + (K N)ᵀ * R * K N) *ᵥ noisyClosedLoopStateTV A B K x₀ w N ω) ∂μ) +
            ∫ ω, noisyClosedLoopStateTV A B K x₀ w N ω ⬝ᵥ
              (((A - B * K N)ᵀ * QN * (A - B * K N)) *ᵥ
                noisyClosedLoopStateTV A B K x₀ w N ω) ∂μ =
          ∫ ω, noisyClosedLoopStateTV A B K x₀ w N ω ⬝ᵥ
            (QN' *ᵥ noisyClosedLoopStateTV A B K x₀ w N ω) ∂μ := by
        rw [← integral_add h_int_stage h_int_quad]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only [QN']
        simp only [Matrix.lyapunovStep_def, Matrix.add_mulVec, dotProduct_add]
        ring
      linarith
    have hsum_lyap :
        ∑ s ∈ Finset.range (N + 1),
            (rhpgLyap A B Q R QN (N + 1) K (s + 1) * vecSecondMoment μ (w s)).trace =
          (∑ s ∈ Finset.range N,
              (rhpgLyap A B Q R QN' N K (s + 1) * vecSecondMoment μ (w s)).trace) +
            (QN * vecSecondMoment μ (w N)).trace := by
      rw [Finset.sum_range_succ, rhpgLyap_self]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [rhpgLyap_succ_step A B Q R QN N K (Finset.mem_range.mp hs)]
    rw [hstep_cost, ih QN', finiteLqrCost_succ_step, hsum_lyap]
    ring

/-- **Optimal finite-horizon stochastic LQR cost decomposition (`discussion.tex` §5.2)**:
at the RDE optimal gain sequence `finiteOptGain A B Q R QN N`, the expected stochastic cost
equals the optimal deterministic cost plus
$\sum_{s=0}^{N-1} \mathrm{tr}(P_{s+1}^* \mathbb{E}[w_s w_s^\top])$. -/
theorem stochasticLqrFiniteHorizonCost_opt_eq_finiteLqrCost_add_trace [DecidableEq m]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (N : ℕ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrFiniteHorizonCost μ A B Q R QN N (finiteOptGain A B Q R QN N) x₀ w =
      finiteLqrCost A B Q R QN (vecSecondMoment μ x₀) N (finiteOptGain A B Q R QN N) +
        ∑ s ∈ Finset.range N,
          (rdeMatrix A B Q R QN N (s + 1) * vecSecondMoment μ (w s)).trace := by
  rw [stochasticLqrFiniteHorizonCost_eq_finiteLqrCost_add_trace μ A B Q R QN N _ x₀ w
    hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [rhpgLyap_finiteOptGain_eq_rdeMatrix A B hQ hR hQN N (s + 1)]

end FiniteHorizonStochasticDecomposition

end Papers.arxiv_2302_13144
