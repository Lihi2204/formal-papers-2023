module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2305_18471.SeriesAndProb

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stage I Epoch Descent for Randomly-Reshuffled AdaGrad (`arXiv:2305.18471v2`)

Pathwise conditioner monotonicity, epoch geometry, and Stage I epoch descent bounds for
Randomly-Reshuffled AdaGrad (Algorithm 3, `Appendix.tex:150–399`), forming the foundation for
`Papers/arxiv_2305_18471/RandomReshuffling.lean`.
-/

public section

namespace Papers.arxiv_2305_18471

open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology

/-! ## Section 1: Objective Smoothness, Conditioner Monotonicity, and Epoch Geometry -/

/-- Exact gradient of the finite-sum objective `rrObjective f_comp`. -/
theorem rrObjective_gradient {n d : ℕ}
    {f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : ∀ i : Fin n, Differentiable ℝ (f_comp i))
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (rrObjective f_comp) w = (1 / (n : ℝ)) • ∑ i : Fin n, gradient (f_comp i) w := by
  have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin n, f_comp i x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∑ i : Fin n, gradient (f_comp i) w)) w := by
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun i _ ↦ (hf_diff i w).hasGradientAt.hasFDerivAt
  have hobj : HasFDerivAt (rrObjective f_comp)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((1 / (n : ℝ)) • ∑ i : Fin n, gradient (f_comp i) w)) w := by
    rw [show rrObjective f_comp = fun x ↦ (1 / (n : ℝ)) • ∑ i : Fin n, f_comp i x from
      funext fun x ↦ by simp [rrObjective_apply, smul_eq_mul]]
    rw [map_smul]
    exact hsum.const_smul (1 / (n : ℝ))
  rw [(hasFDerivAt_iff_hasGradientAt.mp hobj).gradient, LinearIsometryEquiv.symm_apply_apply]

/-- Componentwise `L`-smoothness implies `L`-smoothness of `rrObjective f_comp` when `1 ≤ n`
(`Appendix.tex:155`). -/
theorem rrObjective_isLSmooth {n d : ℕ} (hn : 1 ≤ n) {L : ℝ}
    {f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : IsStochasticLSmooth L f_comp) :
    IsLSmooth L (rrObjective f_comp) := by
  rcases isStochasticLSmooth_iff.mp hsmooth with ⟨hL, hcomp⟩
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f_comp i) :=
    fun i ↦ (isLSmooth_iff.mp (hcomp i)).2.1
  have hlip : ∀ i : Fin n, ∀ w₁ w₂,
      ‖gradient (f_comp i) w₁ - gradient (f_comp i) w₂‖ ≤ L * ‖w₁ - w₂‖ :=
    fun i ↦ (isLSmooth_iff.mp (hcomp i)).2.2
  rw [isLSmooth_iff, show rrObjective f_comp = fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, f_comp i x
    from funext (rrObjective_apply f_comp)]
  refine ⟨hL, Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦ hdiff i) _, ?_⟩
  intro w₁ w₂
  rw [show (fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, f_comp i x) = rrObjective f_comp from
    (funext (rrObjective_apply f_comp)).symm]
  rw [rrObjective_gradient hdiff w₁, rrObjective_gradient hdiff w₂, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (1 / (n : ℝ)) * ‖∑ i : Fin n, (gradient (f_comp i) w₁ - gradient (f_comp i) w₂)‖
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖gradient (f_comp i) w₁ - gradient (f_comp i) w₂‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, L * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlip i w₁ w₂) (by positivity)
    _ = L * ‖w₁ - w₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private theorem rrGlobalState_snd_ofLp_succ {n d : ℕ} (hn : 0 < n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n)) (s : ℕ) (l : Fin d) :
    ((rrGlobalState f_comp η w₁₁ ν₁₀ τ (s + 1)).2).ofLp l =
      ((rrGlobalState f_comp η w₁₁ ν₁₀ τ s).2).ofLp l +
        ((rrGrad f_comp η w₁₁ ν₁₀ τ (s / n + 1) ⟨s % n, Nat.mod_lt s hn⟩).ofLp l) ^ 2 := by
  rw [rrGlobalState_succ_of_pos _ _ _ _ _ hn]
  dsimp only
  rw [PiLp.add_apply, hadamardSq_ofLp]
  have hs_eq : (s / n + 1 - 1) * n + (s % n + 1 - 1) = s := by
    calc (s / n + 1 - 1) * n + (s % n + 1 - 1) = n * (s / n) + s % n := by
          simp [Nat.mul_comm]
      _ = s := Nat.div_add_mod s n
  simp only [rrGrad_def, rrIter_def, hs_eq]

private theorem rrGlobalState_snd_ofLp_mono {n d : ℕ} (hn : 0 < n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (l : Fin d) :
    ((rrGlobalState f_comp η w₁₁ ν₁₀ τ s₁).2).ofLp l ≤
      ((rrGlobalState f_comp η w₁₁ ν₁₀ τ s₂).2).ofLp l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, rrGlobalState_snd_ofLp_succ hn]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem rrCond_ofLp_ge_init {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    (k i : ℕ) (l : Fin d) :
    ν₁₀.ofLp l ≤ (rrCond f_comp η w₁₁ ν₁₀ τ k i).ofLp l := by
  rw [rrCond_def]
  simpa using rrGlobalState_snd_ofLp_mono hn f_comp η w₁₁ ν₁₀ τ (Nat.zero_le _) l

theorem rrCond_ofLp_pos {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (τ : ℕ → Equiv.Perm (Fin n)) (k i : ℕ) (l : Fin d) :
    0 < (rrCond f_comp η w₁₁ ν₁₀ τ k i).ofLp l :=
  (hν l).trans_le (rrCond_ofLp_ge_init hn f_comp η w₁₁ ν₁₀ τ k i l)

theorem rrCond_ofLp_mono {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {k₁ k₂ i₁ i₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hi₁ : i₁ ≤ n)
    (hi : k₁ = k₂ → i₁ ≤ i₂) (l : Fin d) :
    (rrCond f_comp η w₁₁ ν₁₀ τ k₁ i₁).ofLp l ≤ (rrCond f_comp η w₁₁ ν₁₀ τ k₂ i₂).ofLp l := by
  rw [rrCond_def, rrCond_def]
  apply rrGlobalState_snd_ofLp_mono hn
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact Nat.add_le_add_left (hi rfl) _
  · calc (k₁ - 1) * n + i₁ ≤ (k₁ - 1) * n + n := Nat.add_le_add_left hi₁ _
      _ = (k₁ - 1 + 1) * n := by ring
      _ = k₁ * n := by rw [Nat.sub_add_cancel hk₁]
      _ ≤ (k₂ - 1) * n := Nat.mul_le_mul_right n (by omega)
      _ ≤ (k₂ - 1) * n + i₂ := Nat.le_add_right _ _

theorem rrIter_inner_sub_sum {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    (k m : ℕ) :
    rrIter f_comp η w₁₁ ν₁₀ τ k (m + 1) - rrIter f_comp η w₁₁ ν₁₀ τ k 1 =
      ∑ r ∈ Finset.range m,
        (rrIter f_comp η w₁₁ ν₁₀ τ k (r + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    abel

theorem rrIter_epoch_sub {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    rrIter f_comp η w₁₁ ν₁₀ τ (k + 1) 1 - rrIter f_comp η w₁₁ ν₁₀ τ k 1 =
      -η • ∑ j : Fin n,
        hadamardMul (hadamardInvSqrt (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)))
          (rrGrad f_comp η w₁₁ ν₁₀ τ k j) := by
  rw [rrIter_epoch_wrap _ _ _ _ _ hk, rrIter_inner_sub_sum,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ rrIter f_comp η w₁₁ ν₁₀ τ k (r + 2) -
      rrIter f_comp η w₁₁ ν₁₀ τ k (r + 1)) n]
  have hterm : ∀ j : Fin n,
      rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1) =
        -(η • hadamardMul (hadamardInvSqrt (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)))
          (rrGrad f_comp η w₁₁ ν₁₀ τ k j)) := fun j ↦ by
    rw [rrIter_step _ _ _ _ _ hk j, sub_sub_cancel_left]
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.smul_sum, neg_smul]

theorem rrIter_inner_sub_norm_le {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    (k : ℕ) {m : ℕ} (hm : m ≤ n) :
    ‖rrIter f_comp η w₁₁ ν₁₀ τ k (m + 1) - rrIter f_comp η w₁₁ ν₁₀ τ k 1‖ ≤
      ∑ j : Fin n,
        ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ := by
  rw [rrIter_inner_sub_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ ‖rrIter f_comp η w₁₁ ν₁₀ τ k (r + 2) -
    rrIter f_comp η w₁₁ ν₁₀ τ k (r + 1)‖) n]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ norm_nonneg _

theorem rrIter_epoch_sub_norm_sq_le {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖rrIter f_comp η w₁₁ ν₁₀ τ (k + 1) 1 - rrIter f_comp η w₁₁ ν₁₀ τ k 1‖ ^ 2 ≤
      (n : ℝ) * ∑ j : Fin n,
        ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 := by
  rw [rrIter_epoch_wrap _ _ _ _ _ hk]
  have h1 := rrIter_inner_sub_norm_le f_comp η w₁₁ ν₁₀ τ k (le_refl n)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun j ↦
      ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖)
  simpa using h2.trans hcs

theorem rrIter_inner_sub_norm_sq_le {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    (k : ℕ) {m : ℕ} (hm : m ≤ n) :
    ‖rrIter f_comp η w₁₁ ν₁₀ τ k (m + 1) - rrIter f_comp η w₁₁ ν₁₀ τ k 1‖ ^ 2 ≤
      (n : ℝ) * ∑ j : Fin n,
        ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 := by
  have h1 := rrIter_inner_sub_norm_le f_comp η w₁₁ ν₁₀ τ k hm
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun j ↦
      ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖)
  simpa using h2.trans hcs

theorem rrIter_prev_sub_norm_sq_le {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (hk : 2 ≤ k) (a b : Fin n) :
    ‖rrIter f_comp η w₁₁ ν₁₀ τ k (a.1 + 1) - rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (b.1 + 1)‖ ^ 2 ≤
      2 * (n : ℝ) * ∑ j : Fin n,
          ‖rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (j.1 + 2) -
            rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (j.1 + 1)‖ ^ 2 +
        2 * (n : ℝ) * ∑ j : Fin n,
          ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 := by
  let Sprev := ∑ j : Fin n,
    ‖rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (j.1 + 1)‖
  let Scur := ∑ j : Fin n,
    ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖
  have hwrap : rrIter f_comp η w₁₁ ν₁₀ τ k 1 = rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (n + 1) := by
    have hk1 : 1 ≤ k - 1 := by omega
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
      rrIter_epoch_wrap f_comp η w₁₁ ν₁₀ τ hk1
  have hsplit : rrIter f_comp η w₁₁ ν₁₀ τ k (a.1 + 1) -
      rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (b.1 + 1) =
      (rrIter f_comp η w₁₁ ν₁₀ τ k (a.1 + 1) - rrIter f_comp η w₁₁ ν₁₀ τ k 1) +
        (rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (n + 1) -
          rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (b.1 + 1)) := by
    rw [hwrap]; abel
  have h1 : ‖rrIter f_comp η w₁₁ ν₁₀ τ k (a.1 + 1) - rrIter f_comp η w₁₁ ν₁₀ τ k 1‖ ≤ Scur :=
    rrIter_inner_sub_norm_le f_comp η w₁₁ ν₁₀ τ k a.2.le
  have h2_eq : rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (n + 1) -
      rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (b.1 + 1) =
      ∑ r ∈ Finset.Ico b.1 n,
        (rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 2) -
          rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 1)) := by
    have hsub := congrArg₂ (· - ·)
      (rrIter_inner_sub_sum f_comp η w₁₁ ν₁₀ τ (k - 1) n)
      (rrIter_inner_sub_sum f_comp η w₁₁ ν₁₀ τ (k - 1) b.1)
    have hsum_split : ∑ r ∈ Finset.range n,
        (rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 2) -
          rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 1)) -
        ∑ r ∈ Finset.range b.1,
        (rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 2) -
          rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 1)) =
        ∑ r ∈ Finset.Ico b.1 n,
          (rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 2) -
            rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 1)) := by
      rw [← Finset.sum_range_add_sum_Ico _ b.2.le, add_sub_cancel_left]
    simpa [sub_sub_sub_cancel_right] using hsub.trans hsum_split
  have h2 : ‖rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (n + 1) -
      rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (b.1 + 1)‖ ≤ Sprev := by
    rw [h2_eq]
    refine (norm_sum_le _ _).trans ?_
    rw [show Sprev = ∑ r ∈ Finset.range n,
        ‖rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 2) -
          rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 1)‖ from
      Fin.sum_univ_eq_sum_range (fun r ↦ ‖rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 2) -
        rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (r + 1)‖) n]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ ↦ norm_nonneg _
  have hnorm : ‖rrIter f_comp η w₁₁ ν₁₀ τ k (a.1 + 1) -
      rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (b.1 + 1)‖ ≤ Scur + Sprev := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hsq : ‖rrIter f_comp η w₁₁ ν₁₀ τ k (a.1 + 1) -
      rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (b.1 + 1)‖ ^ 2 ≤ 2 * Sprev ^ 2 + 2 * Scur ^ 2 := by
    have h0 : 0 ≤ Scur := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h0' : 0 ≤ Sprev := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2, sq_nonneg (Scur - Sprev)]
  have hcs1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun j ↦ ‖rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (j.1 + 2) -
      rrIter f_comp η w₁₁ ν₁₀ τ (k - 1) (j.1 + 1)‖)
  have hcs2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun j ↦ ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs1 hcs2
  nlinarith

theorem rrIter_step_norm_sq_eq {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (τ : ℕ → Equiv.Perm (Fin n)) {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 =
      η ^ 2 * ∑ l : Fin d,
        ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 /
          (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)).ofLp l := by
  have hn : 1 ≤ n := j.pos
  rw [rrIter_step _ _ _ _ _ hk j, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_hadamardMul_sq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpos := rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k (j.1 + 1) l
  rw [hadamardInvSqrt_ofLp, div_pow, one_pow, Real.sq_sqrt hpos.le, one_div_mul_eq_div]

private theorem sum_Icc_mul_eq_sum_Icc_sum_fin {n : ℕ} (hn : 0 < n) (φ : ℕ → ℝ) (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (T * n), φ r =
      ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n, φ ((k - 1) * n + j.1 + 1) := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hunion : Finset.Icc 1 ((m + 1) * n) =
        Finset.Icc 1 (m * n) ∪ Finset.Icc (m * n + 1) ((m + 1) * n) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hle : m * n ≤ (m + 1) * n := by nlinarith
      omega
    have hdisj : Disjoint (Finset.Icc 1 (m * n)) (Finset.Icc (m * n + 1) ((m + 1) * n)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_Icc] at hr1 hr2
      omega
    rw [hunion, Finset.sum_union hdisj, Nat.add_sub_cancel]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ ↦ m * n + j.1 + 1) ?_ ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_Icc, Nat.succ_mul]; omega
    · intro j₁ _ j₂ _ heq; ext; omega
    · intro r hr
      simp only [Finset.mem_Icc, Nat.succ_mul] at hr
      exact ⟨⟨r - (m * n + 1), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _; rfl

theorem rrIter_sum_step_norm_sq_le_log {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (τ : ℕ → Equiv.Perm (Fin n)) {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n,
        ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 ≤
      η ^ 2 * ∑ l : Fin d,
        (Real.log ((rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l) - Real.log (ν₁₀.ofLp l)) := by
  have hrew :
      ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n,
          ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 =
        η ^ 2 * ∑ l : Fin d, ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n,
          ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 /
            (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)).ofLp l := by
    have h1 : ∀ k ∈ Finset.Icc 1 T, ∑ j : Fin n,
        ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 =
        η ^ 2 * ∑ l : Fin d, ∑ j : Fin n,
          ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 /
            (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)).ofLp l := fun k hk ↦ by
      simp_rw [rrIter_step_norm_sq_eq f_comp η w₁₁ ν₁₀ hν τ (Finset.mem_Icc.mp hk).1]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  rw [hrew]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (sq_nonneg _)
  let a : ℕ → ℝ := fun r ↦ match r with
    | 0 => ν₁₀.ofLp l
    | s + 1 => ((rrGrad f_comp η w₁₁ ν₁₀ τ (s / n + 1) ⟨s % n, Nat.mod_lt s hn⟩).ofLp l) ^ 2
  have ha0 : 0 < a 0 := hν l
  have ha : ∀ r, 0 ≤ a r := fun r ↦ by
    cases r with | zero => exact (hν l).le | succ _ => exact sq_nonneg _
  have hsum_a : ∀ s,
      ∑ q ∈ Finset.Icc 0 s, a q = ((rrGlobalState f_comp η w₁₁ ν₁₀ τ s).2).ofLp l := by
    intro s
    induction s with
    | zero => simp [a]
    | succ s ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, rrGlobalState_snd_ofLp_succ hn]
  have hbi : ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n,
      ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 /
        (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)).ofLp l =
      ∑ r ∈ Finset.Icc 1 (T * n), a r / ∑ q ∈ Finset.Icc 0 r, a q := by
    rw [sum_Icc_mul_eq_sum_Icc_sum_fin hn]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have _hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdm : ((k - 1) * n + j.1) / n + 1 = k ∧ ((k - 1) * n + j.1) % n = j.1 := by
      have heq : (k - 1) * n + j.1 = j.1 + (k - 1) * n := Nat.add_comm _ _
      exact ⟨by rw [heq, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2]; omega,
        by rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]⟩
    have ha_eq : a ((k - 1) * n + j.1 + 1) = ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 := by
      dsimp only [a]
      rw [hdm.1, show (⟨((k - 1) * n + j.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j from Fin.ext hdm.2]
    have hs_eq : ∑ q ∈ Finset.Icc 0 ((k - 1) * n + j.1 + 1), a q =
        (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)).ofLp l := by
      rw [hsum_a, rrCond_def, Nat.add_assoc]
    rw [ha_eq, hs_eq]
  have hT_cond : ∑ q ∈ Finset.Icc 0 (T * n), a q =
      (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l := by
    rw [hsum_a, rrCond_def, show (T - 1) * n + n = T * n by
      calc (T - 1) * n + n = (T - 1 + 1) * n := by ring
        _ = T * n := by rw [Nat.sub_add_cancel hT]]
  rw [hbi, ← hT_cond]
  exact sum_div_sum_le_log ha0 ha (T * n)

theorem sum_rrCond_sub_init_eq {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {T : ℕ} (hT : 1 ≤ T) :
    ∑ l : Fin d, (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l - ∑ l : Fin d, ν₁₀.ofLp l =
      ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n, ‖rrGrad f_comp η w₁₁ ν₁₀ τ k j‖ ^ 2 := by
  have hnorm_sq : ∀ k j, ‖rrGrad f_comp η w₁₁ ν₁₀ τ k j‖ ^ 2 =
      ∑ l : Fin d, ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 := fun k j ↦ by
    rw [rrGrad_def, ← sum_partialDeriv_sq]
    simp_rw [partialDeriv_def]
  simp_rw [hnorm_sq, ← Finset.sum_sub_distrib]
  have hcomm :
      ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n, ∑ l : Fin d,
        ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 =
      ∑ l : Fin d, ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n,
        ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 := by
    rw [Finset.sum_congr rfl (fun k _ ↦ Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin d)))), Finset.sum_comm]
  rw [hcomm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have htel : ∀ s,
      (rrGlobalState f_comp η w₁₁ ν₁₀ τ s).2.ofLp l - ν₁₀.ofLp l =
        ∑ r ∈ Finset.Icc 1 s,
          ((rrGrad f_comp η w₁₁ ν₁₀ τ ((r - 1) / n + 1)
            ⟨(r - 1) % n, Nat.mod_lt _ hn⟩).ofLp l) ^ 2 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih, rrGlobalState_snd_ofLp_succ hn]
      simp only [Nat.add_sub_cancel]
      ring
  have hT_eq : (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l - ν₁₀.ofLp l =
      (rrGlobalState f_comp η w₁₁ ν₁₀ τ (T * n)).2.ofLp l - ν₁₀.ofLp l := by
    rw [rrCond_def, show (T - 1) * n + n = T * n by
      calc (T - 1) * n + n = (T - 1 + 1) * n := by ring
        _ = T * n := by rw [Nat.sub_add_cancel hT]]
  rw [hT_eq, htel (T * n), sum_Icc_mul_eq_sum_Icc_sum_fin hn]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have heq : (k - 1) * n + j.1 = j.1 + (k - 1) * n := Nat.add_comm _ _
  have hdiv : ((k - 1) * n + j.1) / n + 1 = k := by
    rw [heq, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2]; omega
  have hmod : ((k - 1) * n + j.1) % n = j.1 := by
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  simp only [Nat.add_sub_cancel, hdiv]
  rw [show (⟨((k - 1) * n + j.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j from Fin.ext hmod]

/-! ## Section 2: Stage I Epoch Descent (`Appendix.tex:155–398`) -/

/-- Minimum square root of initial conditioner coordinates (returning `1` when `d = 0`). -/
noncomputable def initCondSqrtMin {d : ℕ} (ν₁₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 0 < d then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun l ↦ Real.sqrt (ν₁₀.ofLp l))
  else 1

theorem initCondSqrtMin_def {d : ℕ} (ν₁₀ : EuclideanSpace ℝ (Fin d)) :
    initCondSqrtMin ν₁₀ =
      if h : 0 < d then
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun l ↦ Real.sqrt (ν₁₀.ofLp l))
      else 1 := by
  rfl

theorem initCondSqrtMin_pos {d : ℕ} {ν₁₀ : EuclideanSpace ℝ (Fin d)}
    (hν : ∀ l, 0 < ν₁₀.ofLp l) : 0 < initCondSqrtMin ν₁₀ := by
  rw [initCondSqrtMin_def]
  split_ifs with hd
  · exact (Finset.lt_inf'_iff _).mpr fun l _ ↦ Real.sqrt_pos.mpr (hν l)
  · exact one_pos

theorem initCondSqrtMin_le {d : ℕ} (ν₁₀ : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    initCondSqrtMin ν₁₀ ≤ Real.sqrt (ν₁₀.ofLp l) := by
  rw [initCondSqrtMin_def]
  split_ifs with h
  · exact Finset.inf'_le _ (Finset.mem_univ l)
  · exact absurd l.pos h

private theorem abs_ofLp_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    |v.ofLp l| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i : Fin d ↦ ‖v.ofLp i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l) |>.trans_eq' ?_)
  simp [Real.norm_eq_abs, sq_abs]

private theorem sum_ofLp_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (∑ l : Fin d, (v.ofLp l) ^ 2) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private theorem rrAux_nonneg {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) :
    0 ≤ rrAux f_comp η w₁₁ ν₁₀ τ k := by
  rw [rrAux_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem rrAux_eq_invPerm {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) :
    rrAux f_comp η w₁₁ ν₁₀ τ k =
      ∑ l : Fin d, ∑ i : Fin n,
        |partialDeriv (rrObjective f_comp) l (rrIter f_comp η w₁₁ ν₁₀ τ k 1)| *
          |partialDeriv (f_comp i) l
            (rrIter f_comp η w₁₁ ν₁₀ τ k (((τ k).symm i).1 + 1))| /
            Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ k (((τ k).symm i).1 + 1)).ofLp l) := by
  rw [rrAux_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Equiv.sum_comp (τ k).symm]
  simp

theorem rrIter_step_norm_le {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (τ : ℕ → Equiv.Perm (Fin n)) {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ≤
      |η| * Real.sqrt (d : ℝ) := by
  have hsq : ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) -
      rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 ≤ η ^ 2 * (d : ℝ) := by
    rw [rrIter_step_norm_sq_eq f_comp η w₁₁ ν₁₀ hν τ hk j]
    refine mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun l _ ↦ ?_).trans_eq (by simp))
      (sq_nonneg _)
    have hpos := rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k (j.1 + 1) l
    have hprev : 0 ≤ (rrCond f_comp η w₁₁ ν₁₀ τ k j.1).ofLp l :=
      (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k j.1 l).le
    rw [div_le_one hpos]
    have hstep : (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)).ofLp l =
        (rrCond f_comp η w₁₁ ν₁₀ τ k j.1).ofLp l +
          ((rrGrad f_comp η w₁₁ ν₁₀ τ k j).ofLp l) ^ 2 := by
      rw [rrCond_step f_comp η w₁₁ ν₁₀ τ hk j, PiLp.add_apply, hadamardSq_ofLp]
    linarith
  calc ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) - rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖
      = Real.sqrt (‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) -
          rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (η ^ 2 * (d : ℝ)) := Real.sqrt_le_sqrt hsq
    _ = |η| * Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Uniform-in-`τ` epoch-1 boundary bound on `rrAux` at `k = 1`. -/
noncomputable def rrInitBoundaryBound {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ) * (‖gradient (rrObjective f_comp) w₁₁‖ / initCondSqrtMin ν₁₀) *
    ∑ i : Fin n, (‖gradient (f_comp i) w₁₁‖ + L * (n : ℝ) * η * Real.sqrt (d : ℝ))

theorem rrInitBoundaryBound_def {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) :
    rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ =
      (d : ℝ) * (‖gradient (rrObjective f_comp) w₁₁‖ / initCondSqrtMin ν₁₀) *
        ∑ i : Fin n, (‖gradient (f_comp i) w₁₁‖ + L * (n : ℝ) * η * Real.sqrt (d : ℝ)) := by
  rfl

theorem rrInitBoundaryBound_nonneg {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l) :
    0 ≤ rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ := by
  have hc₀ := initCondSqrtMin_pos hν
  rw [rrInitBoundaryBound_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)

/-- Uniform-in-`τ` Stage I boundary bound at `k = 1`. -/
private theorem rrAux_one_boundary_le {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {L η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hsmooth : IsStochasticLSmooth L f_comp) (τ : ℕ → Equiv.Perm (Fin n)) :
    ∑ l : Fin d, ∑ i : Fin n,
        |partialDeriv (rrObjective f_comp) l w₁₁| *
          |partialDeriv (f_comp i) l (rrIter f_comp η w₁₁ ν₁₀ τ 1 (((τ 1).symm i).1 + 1))| /
            Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ 1 1).ofLp l) ≤
      rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ := by
  have hc₀ := initCondSqrtMin_pos hν
  rcases isStochasticLSmooth_iff.mp hsmooth with ⟨_, hcomp⟩
  have hgrad_le : ∀ i : Fin n, ∀ m : Fin n,
      ‖gradient (f_comp i) (rrIter f_comp η w₁₁ ν₁₀ τ 1 (m.1 + 1))‖ ≤
        ‖gradient (f_comp i) w₁₁‖ + L * (n : ℝ) * η * Real.sqrt (d : ℝ) := fun i m ↦ by
    have hlip := (isLSmooth_iff.mp (hcomp i)).2.2
      (rrIter f_comp η w₁₁ ν₁₀ τ 1 (m.1 + 1)) w₁₁
    have hdist : ‖rrIter f_comp η w₁₁ ν₁₀ τ 1 (m.1 + 1) - w₁₁‖ ≤
        (n : ℝ) * η * Real.sqrt (d : ℝ) := by
      have h1 := rrIter_inner_sub_norm_le f_comp η w₁₁ ν₁₀ τ 1 m.2.le
      rw [rrIter_one_one] at h1
      refine h1.trans
        ((Finset.sum_le_sum (g := fun _ ↦ η * Real.sqrt (d : ℝ)) fun j _ ↦ ?_).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
      simpa [abs_of_pos hη] using
        rrIter_step_norm_le hn f_comp η w₁₁ ν₁₀ hν τ (le_refl 1) j
    have hL : 0 ≤ L := (isLSmooth_iff.mp (hcomp i)).1
    have htri := norm_le_norm_add_norm_sub'
      (gradient (f_comp i) (rrIter f_comp η w₁₁ ν₁₀ τ 1 (m.1 + 1))) (gradient (f_comp i) w₁₁)
    nlinarith [mul_le_mul_of_nonneg_left hdist hL]
  have hterm : ∀ l : Fin d, ∑ i : Fin n,
      |partialDeriv (rrObjective f_comp) l w₁₁| *
        |partialDeriv (f_comp i) l (rrIter f_comp η w₁₁ ν₁₀ τ 1 (((τ 1).symm i).1 + 1))| /
          Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ 1 1).ofLp l) ≤
      (‖gradient (rrObjective f_comp) w₁₁‖ / initCondSqrtMin ν₁₀) *
        ∑ i : Fin n, (‖gradient (f_comp i) w₁₁‖ + L * (n : ℝ) * η * Real.sqrt (d : ℝ)) := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hden : initCondSqrtMin ν₁₀ ≤ Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ 1 1).ofLp l) :=
      (initCondSqrtMin_le ν₁₀ l).trans (Real.sqrt_le_sqrt
        (rrCond_ofLp_ge_init hn f_comp η w₁₁ ν₁₀ τ 1 1 l))
    have hnum1 : |partialDeriv (rrObjective f_comp) l w₁₁| ≤
        ‖gradient (rrObjective f_comp) w₁₁‖ := by
      rw [partialDeriv_def]; exact abs_ofLp_le_norm _ l
    have hnum2 : |partialDeriv (f_comp i) l
        (rrIter f_comp η w₁₁ ν₁₀ τ 1 (((τ 1).symm i).1 + 1))| ≤
        ‖gradient (f_comp i) w₁₁‖ + L * (n : ℝ) * η * Real.sqrt (d : ℝ) := by
      rw [partialDeriv_def]
      exact (abs_ofLp_le_norm _ l).trans (hgrad_le i ((τ 1).symm i))
    have hdiv1 : |partialDeriv (rrObjective f_comp) l w₁₁| /
        Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ 1 1).ofLp l) ≤
        ‖gradient (rrObjective f_comp) w₁₁‖ / initCondSqrtMin ν₁₀ :=
      div_le_div₀ (norm_nonneg _) hnum1 hc₀ hden
    have hmul := mul_le_mul hdiv1 hnum2 (abs_nonneg _) (by positivity)
    rwa [mul_div_right_comm]
  calc ∑ l : Fin d, ∑ i : Fin n,
        |partialDeriv (rrObjective f_comp) l w₁₁| *
          |partialDeriv (f_comp i) l (rrIter f_comp η w₁₁ ν₁₀ τ 1 (((τ 1).symm i).1 + 1))| /
            Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ 1 1).ofLp l)
      ≤ ∑ _l : Fin d, (‖gradient (rrObjective f_comp) w₁₁‖ / initCondSqrtMin ν₁₀) *
          ∑ i : Fin n, (‖gradient (f_comp i) w₁₁‖ + L * (n : ℝ) * η * Real.sqrt (d : ℝ)) :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ := by
        simp [rrInitBoundaryBound_def, mul_assoc]

/-- First-order epoch inner-product splitting `⟨∇f(w_{k,1}), w_{k+1,1} - w_{k,1}⟩ = F₁ + F₂ + F₃`
(`Appendix.tex:180–191`). -/
private theorem rrEpoch_inner_split {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f_comp i)) {k : ℕ} (hk : 1 ≤ k) :
    let f := rrObjective f_comp
    let w := rrIter f_comp η w₁₁ ν₁₀ τ
    let ν := rrCond f_comp η w₁₁ ν₁₀ τ
    ⟪gradient f (w k 1), w (k + 1) 1 - w k 1⟫ =
      -(n : ℝ) * η * ∑ l : Fin d, (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) +
        η * ∑ l : Fin d, ∑ j : Fin n, partialDeriv f l (w k 1) *
          (1 / Real.sqrt ((ν k 1).ofLp l) - 1 / Real.sqrt ((ν k (j.1 + 1)).ofLp l)) *
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)) +
        η * ∑ l : Fin d, ∑ j : Fin n,
          (partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
            (partialDeriv (f_comp (τ k j)) l (w k 1) -
              partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) := by
  intro f w ν
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum_grad : ∀ l : Fin d,
      (n : ℝ) * partialDeriv f l (w k 1) =
        ∑ j : Fin n, partialDeriv (f_comp (τ k j)) l (w k 1) := fun l ↦ by
    rw [partialDeriv_def, rrObjective_gradient hdiff, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply]
    have hmul : (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (gradient (f_comp i) (w k 1)).ofLp l) =
        ∑ i : Fin n, (gradient (f_comp i) (w k 1)).ofLp l := by
      field_simp [hn_pos.ne']
    rw [hmul, ← Equiv.sum_comp (τ k)]
    simp_rw [partialDeriv_def]
  have h_eq : ⟪gradient f (w k 1), w (k + 1) 1 - w k 1⟫ =
      ∑ l : Fin d, ∑ j : Fin n,
        -(η * (partialDeriv f l (w k 1) *
          (partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)) /
            Real.sqrt ((ν k (j.1 + 1)).ofLp l)))) := by
    rw [rrIter_epoch_sub f_comp η w₁₁ ν₁₀ τ hk, inner_smul_right, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sum, Finset.sum_apply, hadamardMul_ofLp,
      hadamardInvSqrt_ofLp, rrGrad_def, partialDeriv_def, one_div_mul_eq_div]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_eq]
  have hF1 : -(n : ℝ) * η * ∑ l : Fin d,
      (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) =
      ∑ l : Fin d, ∑ j : Fin n, -(η * (partialDeriv f l (w k 1) *
        (partialDeriv (f_comp (τ k j)) l (w k 1) / Real.sqrt ((ν k 1).ofLp l)))) := by
    calc -(n : ℝ) * η * ∑ l : Fin d, (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)
        = ∑ l : Fin d, -(η * (partialDeriv f l (w k 1) *
            (((n : ℝ) * partialDeriv f l (w k 1)) / Real.sqrt ((ν k 1).ofLp l)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l : Fin d, ∑ j : Fin n, -(η * (partialDeriv f l (w k 1) *
            (partialDeriv (f_comp (τ k j)) l (w k 1) / Real.sqrt ((ν k 1).ofLp l)))) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hsum_grad l, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hF1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem rrEpoch_F3_abs_le {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {L η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hsmooth : IsStochasticLSmooth L f_comp) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (_hk : 1 ≤ k) :
    let f := rrObjective f_comp
    let w := rrIter f_comp η w₁₁ ν₁₀ τ
    let ν := rrCond f_comp η w₁₁ ν₁₀ τ
    |η * ∑ l : Fin d, ∑ j : Fin n,
        (partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
          (partialDeriv (f_comp (τ k j)) l (w k 1) -
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)))| ≤
      (1 / 4) * ((n : ℝ) * η * ∑ l : Fin d,
          (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)) +
        (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) *
          ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 := by
  intro f w ν
  have hc₀ := initCondSqrtMin_pos hν
  rcases isStochasticLSmooth_iff.mp hsmooth with ⟨_, hcomp⟩
  have h1 : |η * ∑ l : Fin d, ∑ j : Fin n,
      (partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
        (partialDeriv (f_comp (τ k j)) l (w k 1) -
          partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)))| ≤
      ∑ l : Fin d, ∑ j : Fin n, η *
        (|partialDeriv f l (w k 1)| / Real.sqrt (Real.sqrt ((ν k 1).ofLp l))) *
          (|partialDeriv (f_comp (τ k j)) l (w k 1) -
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))| /
              Real.sqrt (Real.sqrt ((ν k 1).ofLp l))) := by
    have hpt_eq : ∀ l : Fin d, ∀ j : Fin n,
        |(partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
          (partialDeriv (f_comp (τ k j)) l (w k 1) -
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)))| =
        (|partialDeriv f l (w k 1)| / Real.sqrt (Real.sqrt ((ν k 1).ofLp l))) *
          (|partialDeriv (f_comp (τ k j)) l (w k 1) -
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))| /
              Real.sqrt (Real.sqrt ((ν k 1).ofLp l))) := by
      intro l j
      have hνpos := rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k 1 l
      have hrt : Real.sqrt (Real.sqrt ((ν k 1).ofLp l)) ^ 2 = Real.sqrt ((ν k 1).ofLp l) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hνpos)]
      conv_lhs => rw [← hrt]
      ring
    rw [abs_mul, abs_of_pos hη]
    calc η * |∑ l : Fin d, ∑ j : Fin n,
          (partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
            (partialDeriv (f_comp (τ k j)) l (w k 1) -
              partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)))|
        ≤ η * ∑ l : Fin d, |∑ j : Fin n,
            (partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
              (partialDeriv (f_comp (τ k j)) l (w k 1) -
                partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hη.le
      _ ≤ η * ∑ l : Fin d, ∑ j : Fin n,
            |(partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
              (partialDeriv (f_comp (τ k j)) l (w k 1) -
                partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)))| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _) hη.le
      _ = ∑ l : Fin d, ∑ j : Fin n, η *
            (|partialDeriv f l (w k 1)| / Real.sqrt (Real.sqrt ((ν k 1).ofLp l))) *
              (|partialDeriv (f_comp (τ k j)) l (w k 1) -
                partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))| /
                  Real.sqrt (Real.sqrt ((ν k 1).ofLp l))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hpt_eq l j, mul_assoc]
  have hyoung : ∀ l : Fin d, ∀ j : Fin n,
      η * (|partialDeriv f l (w k 1)| / Real.sqrt (Real.sqrt ((ν k 1).ofLp l))) *
        (|partialDeriv (f_comp (τ k j)) l (w k 1) -
          partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))| /
            Real.sqrt (Real.sqrt ((ν k 1).ofLp l))) ≤
      (η / 4) * ((partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)) +
        η * ((partialDeriv (f_comp (τ k j)) l (w k 1) -
          partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) ^ 2 / Real.sqrt ((ν k 1).ofLp l)) := by
    intro l j
    let a := |partialDeriv f l (w k 1)| / Real.sqrt (Real.sqrt ((ν k 1).ofLp l))
    let b := |partialDeriv (f_comp (τ k j)) l (w k 1) -
      partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))| /
        Real.sqrt (Real.sqrt ((ν k 1).ofLp l))
    have ha2 : a ^ 2 = (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) := by
      dsimp only [a]
      rw [div_pow, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hb2 : b ^ 2 = (partialDeriv (f_comp (τ k j)) l (w k 1) -
        partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) ^ 2 /
          Real.sqrt ((ν k 1).ofLp l) := by
      dsimp only [b]
      rw [div_pow, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [← ha2, ← hb2]
    nlinarith [sq_nonneg (a / 2 - b), hη]
  have hsum2 : ∑ l : Fin d, ∑ j : Fin n,
      ((η / 4) * ((partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)) +
        η * ((partialDeriv (f_comp (τ k j)) l (w k 1) -
          partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) ^ 2 /
            Real.sqrt ((ν k 1).ofLp l))) ≤
      (1 / 4) * ((n : ℝ) * η * ∑ l : Fin d,
          (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)) +
        (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) *
          ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact le_of_eq (by ring)
    · rw [Finset.sum_comm]
      have hcoord : ∀ j : Fin n, ∑ l : Fin d,
          (partialDeriv (f_comp (τ k j)) l (w k 1) -
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) ^ 2 /
              Real.sqrt ((ν k 1).ofLp l) ≤
          ((n : ℝ) * L ^ 2 / initCondSqrtMin ν₁₀) *
            ∑ m : Fin n, ‖w k (m.1 + 2) - w k (m.1 + 1)‖ ^ 2 := fun j ↦ by
        have hden : ∀ l : Fin d,
            (partialDeriv (f_comp (τ k j)) l (w k 1) -
              partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) ^ 2 /
                Real.sqrt ((ν k 1).ofLp l) ≤
            (1 / initCondSqrtMin ν₁₀) *
              ((gradient (f_comp (τ k j)) (w k 1) -
                gradient (f_comp (τ k j)) (w k (j.1 + 1))).ofLp l) ^ 2 := fun l ↦ by
          rw [partialDeriv_def, partialDeriv_def, ← PiLp.sub_apply, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hc₀
            ((initCondSqrtMin_le ν₁₀ l).trans (Real.sqrt_le_sqrt
              (rrCond_ofLp_ge_init hn f_comp η w₁₁ ν₁₀ τ k 1 l)))
        refine (Finset.sum_le_sum fun l _ ↦ hden l).trans ?_
        rw [← Finset.mul_sum, sum_ofLp_sq]
        have hlip := (isLSmooth_iff.mp (hcomp (τ k j))).2.2 (w k 1) (w k (j.1 + 1))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rw [mul_pow, norm_sub_rev (w k 1)] at hsq
        have hiter := rrIter_inner_sub_norm_sq_le f_comp η w₁₁ ν₁₀ τ k j.2.le
        have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
        calc (1 / initCondSqrtMin ν₁₀) *
              ‖gradient (f_comp (τ k j)) (w k 1) -
                gradient (f_comp (τ k j)) (w k (j.1 + 1))‖ ^ 2
            ≤ (1 / initCondSqrtMin ν₁₀) *
                (L ^ 2 * ((n : ℝ) * ∑ m : Fin n, ‖w k (m.1 + 2) - w k (m.1 + 1)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hiter hL2))
                (by positivity)
          _ = ((n : ℝ) * L ^ 2 / initCondSqrtMin ν₁₀) *
                ∑ m : Fin n, ‖w k (m.1 + 2) - w k (m.1 + 1)‖ ^ 2 := by ring
      have hsum_j : ∑ j : Fin n, ∑ l : Fin d,
          (partialDeriv (f_comp (τ k j)) l (w k 1) -
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) ^ 2 /
              Real.sqrt ((ν k 1).ofLp l) ≤
          (n : ℝ) * (((n : ℝ) * L ^ 2 / initCondSqrtMin ν₁₀) *
            ∑ m : Fin n, ‖w k (m.1 + 2) - w k (m.1 + 1)‖ ^ 2) :=
        (Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      simp_rw [← Finset.mul_sum]
      calc η * ∑ j : Fin n, ∑ l : Fin d,
            (partialDeriv (f_comp (τ k j)) l (w k 1) -
              partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) ^ 2 /
                Real.sqrt ((ν k 1).ofLp l)
          ≤ η * ((n : ℝ) * (((n : ℝ) * L ^ 2 / initCondSqrtMin ν₁₀) *
              ∑ m : Fin n, ‖w k (m.1 + 2) - w k (m.1 + 1)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_j hη.le
        _ = (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) *
              ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 := by ring
  exact h1.trans
    ((Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ hyoung l j).trans hsum2)

private theorem rrEpoch_F2_abs_le_one {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (τ : ℕ → Equiv.Perm (Fin n)) :
    let f := rrObjective f_comp
    let w := rrIter f_comp η w₁₁ ν₁₀ τ
    let ν := rrCond f_comp η w₁₁ ν₁₀ τ
    |η * ∑ l : Fin d, ∑ j : Fin n, partialDeriv f l (w 1 1) *
        (1 / Real.sqrt ((ν 1 1).ofLp l) - 1 / Real.sqrt ((ν 1 (j.1 + 1)).ofLp l)) *
          partialDeriv (f_comp (τ 1 j)) l (w 1 (j.1 + 1))| ≤
      η * ∑ l : Fin d, ∑ i : Fin n, |partialDeriv f l w₁₁| *
          |partialDeriv (f_comp i) l (w 1 (((τ 1).symm i).1 + 1))| /
            Real.sqrt ((ν 1 1).ofLp l) -
        η * rrAux f_comp η w₁₁ ν₁₀ τ 1 := by
  intro f w ν
  rw [abs_mul, abs_of_pos hη]
  have hle : |∑ l : Fin d, ∑ j : Fin n, partialDeriv f l (w 1 1) *
      (1 / Real.sqrt ((ν 1 1).ofLp l) - 1 / Real.sqrt ((ν 1 (j.1 + 1)).ofLp l)) *
        partialDeriv (f_comp (τ 1 j)) l (w 1 (j.1 + 1))| ≤
      ∑ l : Fin d, ∑ j : Fin n,
        (1 / Real.sqrt ((ν 1 1).ofLp l) - 1 / Real.sqrt ((ν 1 (j.1 + 1)).ofLp l)) *
          |partialDeriv f l (w 1 1)| * |partialDeriv (f_comp (τ 1 j)) l (w 1 (j.1 + 1))| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hdiff_nn : 0 ≤ 1 / Real.sqrt ((ν 1 1).ofLp l) - 1 / Real.sqrt ((ν 1 (j.1 + 1)).ofLp l) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ 1 1 l))
        (Real.sqrt_le_sqrt (rrCond_ofLp_mono hn f_comp η w₁₁ ν₁₀ τ (le_refl 1) (le_refl 1)
          (by omega) (fun _ ↦ by omega) l)))
    rw [abs_mul, abs_mul, abs_of_nonneg hdiff_nn]
    exact le_of_eq (by ring)
  have hre : ∑ l : Fin d, ∑ j : Fin n,
      (1 / Real.sqrt ((ν 1 1).ofLp l) - 1 / Real.sqrt ((ν 1 (j.1 + 1)).ofLp l)) *
        |partialDeriv f l (w 1 1)| * |partialDeriv (f_comp (τ 1 j)) l (w 1 (j.1 + 1))| =
      ∑ l : Fin d, ∑ i : Fin n, |partialDeriv f l w₁₁| *
          |partialDeriv (f_comp i) l (w 1 (((τ 1).symm i).1 + 1))| /
            Real.sqrt ((ν 1 1).ofLp l) -
        rrAux f_comp η w₁₁ ν₁₀ τ 1 := by
    rw [rrAux_eq_invPerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    conv_lhs => rw [← Equiv.sum_comp (τ 1).symm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.apply_symm_apply, w, rrIter_one_one]
    ring
  rw [hre] at hle
  linarith [mul_le_mul_of_nonneg_left hle hη.le]

private theorem rrEpoch_F2_abs_le_succ {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {L η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hsmooth : IsStochasticLSmooth L f_comp) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (hk : 2 ≤ k) :
    let f := rrObjective f_comp
    let w := rrIter f_comp η w₁₁ ν₁₀ τ
    let ν := rrCond f_comp η w₁₁ ν₁₀ τ
    |η * ∑ l : Fin d, ∑ j : Fin n, partialDeriv f l (w k 1) *
        (1 / Real.sqrt ((ν k 1).ofLp l) - 1 / Real.sqrt ((ν k (j.1 + 1)).ofLp l)) *
          partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))| ≤
      η * rrAux f_comp η w₁₁ ν₁₀ τ (k - 1) - η * rrAux f_comp η w₁₁ ν₁₀ τ k +
        (1 / 2) * ((n : ℝ) * η * ∑ l : Fin d,
          (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)) +
        (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) *
          (∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 +
            ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2) +
        ((n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2) *
          ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 := by
  intro f w ν
  have hc₀ := initCondSqrtMin_pos hν
  have hf_smooth := rrObjective_isLSmooth hn hsmooth
  rcases isStochasticLSmooth_iff.mp hsmooth with ⟨_, hcomp⟩
  let jInv (m : ℕ) (i : Fin n) : Fin n := (τ m).symm i
  have h1 : |η * ∑ l : Fin d, ∑ j : Fin n, partialDeriv f l (w k 1) *
      (1 / Real.sqrt ((ν k 1).ofLp l) - 1 / Real.sqrt ((ν k (j.1 + 1)).ofLp l)) *
        partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))| ≤
      η * ∑ l : Fin d, ∑ i : Fin n,
        (|partialDeriv f l (w k 1)| * |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1))| /
            Real.sqrt ((ν k 1).ofLp l) -
          |partialDeriv f l (w k 1)| * |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1))| /
            Real.sqrt ((ν k ((jInv k i).1 + 1)).ofLp l)) := by
    rw [abs_mul, abs_of_pos hη]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [← Equiv.sum_comp (τ k).symm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hdiff_nn : 0 ≤ 1 / Real.sqrt ((ν k 1).ofLp l) -
        1 / Real.sqrt ((ν k ((jInv k i).1 + 1)).ofLp l) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k 1 l))
        (Real.sqrt_le_sqrt (rrCond_ofLp_mono hn f_comp η w₁₁ ν₁₀ τ (by omega) (le_refl k)
          (by omega) (fun _ ↦ Nat.succ_le_succ (Nat.zero_le _)) l)))
    simp only [Equiv.apply_symm_apply, jInv, abs_mul, abs_of_nonneg hdiff_nn]
    exact le_of_eq (by ring)
  have htel : ∑ l : Fin d, ∑ i : Fin n,
      (|partialDeriv f l (w k 1)| * |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1))| /
          Real.sqrt ((ν k 1).ofLp l) -
        |partialDeriv f l (w k 1)| * |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1))| /
          Real.sqrt ((ν k ((jInv k i).1 + 1)).ofLp l)) ≤
      (rrAux f_comp η w₁₁ ν₁₀ τ (k - 1) - rrAux f_comp η w₁₁ ν₁₀ τ k) +
        ∑ l : Fin d, ∑ i : Fin n,
          |partialDeriv f l (w k 1)| *
            |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
              partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
            Real.sqrt ((ν k 1).ofLp l) +
        ∑ l : Fin d, ∑ i : Fin n,
          |partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)| *
            |partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
            Real.sqrt ((ν k 1).ofLp l) := by
    rw [rrAux_eq_invPerm (k := k - 1), rrAux_eq_invPerm (k := k)]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    have hprev_den : Real.sqrt ((ν (k - 1) ((jInv (k - 1) i).1 + 1)).ofLp l) ≤
        Real.sqrt ((ν k 1).ofLp l) :=
      Real.sqrt_le_sqrt (rrCond_ofLp_mono hn f_comp η w₁₁ ν₁₀ τ (by omega) (by omega)
        (Nat.succ_le_of_lt (Fin.is_lt _)) (fun h ↦ by omega) l)
    have hprev_pos : 0 < Real.sqrt ((ν (k - 1) ((jInv (k - 1) i).1 + 1)).ofLp l) :=
      Real.sqrt_pos.mpr (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ (k - 1) _ l)
    have hk_pos : 0 < Real.sqrt ((ν k 1).ofLp l) :=
      Real.sqrt_pos.mpr (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k 1 l)
    let ak := |partialDeriv f l (w k 1)|
    let ap := |partialDeriv f l (w (k - 1) 1)|
    let bk := |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1))|
    let bp := |partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))|
    have hb : bk - bp ≤ |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
        partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| :=
      abs_sub_abs_le_abs_sub _ _
    have ha : ak - ap ≤ |partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)| :=
      abs_sub_abs_le_abs_sub _ _
    have hnum : ak * bk ≤ ap * bp +
        ak * |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
          partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| +
        |partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)| * bp := by
      have h1' : ak * (bk - bp) ≤ ak * |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
          partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      have h2' : (ak - ap) * bp ≤
          |partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)| * bp :=
        mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      linarith
    have hdiv1 := div_le_div_of_nonneg_right hnum hk_pos.le
    have hdiv2 : ap * bp / Real.sqrt ((ν k 1).ofLp l) ≤
        ap * bp / Real.sqrt ((ν (k - 1) ((jInv (k - 1) i).1 + 1)).ofLp l) :=
      div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprev_pos hprev_den
    dsimp only [jInv] at hdiv1 hdiv2 ⊢
    linarith [add_div (ap * bp)
      (ak * |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
        partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))|)
      (Real.sqrt ((ν k 1).ofLp l)),
      add_div (ap * bp + ak * |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
        partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))|)
      (|partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)| * bp)
      (Real.sqrt ((ν k 1).ofLp l))]
  have htermA : η * ∑ l : Fin d, ∑ i : Fin n,
      |partialDeriv f l (w k 1)| *
        |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
          partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
        Real.sqrt ((ν k 1).ofLp l) ≤
      (1 / 2) * ((n : ℝ) * η * ∑ l : Fin d,
          (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)) +
        (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) *
          (∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 +
            ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2) := by
    have hpt : ∀ l : Fin d, ∀ i : Fin n,
        η * (|partialDeriv f l (w k 1)| *
          |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
            partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
          Real.sqrt ((ν k 1).ofLp l)) ≤
        (η / 2) * ((partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)) +
          (η / 2) * ((partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
            partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
              Real.sqrt ((ν k 1).ofLp l)) := fun l i ↦ by
      let a := |partialDeriv f l (w k 1)| / Real.sqrt (Real.sqrt ((ν k 1).ofLp l))
      let b := |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
        partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
          Real.sqrt (Real.sqrt ((ν k 1).ofLp l))
      have ha2 : a ^ 2 = (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) := by
        dsimp only [a]
        rw [div_pow, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hb2 : b ^ 2 = (partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
          partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
            Real.sqrt ((ν k 1).ofLp l) := by
        dsimp only [b]
        rw [div_pow, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hrt : Real.sqrt (Real.sqrt ((ν k 1).ofLp l)) *
          Real.sqrt (Real.sqrt ((ν k 1).ofLp l)) = Real.sqrt ((ν k 1).ofLp l) :=
        Real.mul_self_sqrt (Real.sqrt_nonneg _)
      have hab : η * (|partialDeriv f l (w k 1)| *
          |partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
            partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
          Real.sqrt ((ν k 1).ofLp l)) = η * (a * b) := by
        dsimp only [a, b]
        rw [div_mul_div_comm, hrt]
      rw [hab, ← ha2, ← hb2]
      nlinarith [sq_nonneg (a - b), hη]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ hpt l i).trans ?_
    simp_rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact le_of_eq (by ring)
    · rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin n, ∑ l : Fin d,
          (η / 2) * ((partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
            partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
              Real.sqrt ((ν k 1).ofLp l)) ≤
          (η * (n : ℝ) * L ^ 2 / initCondSqrtMin ν₁₀) *
            (∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 +
              ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2) := fun i ↦ by
        rw [← Finset.mul_sum]
        have hden : ∀ l : Fin d,
            (partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
              partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
                Real.sqrt ((ν k 1).ofLp l) ≤
            (1 / initCondSqrtMin ν₁₀) *
              ((gradient (f_comp i) (w k ((jInv k i).1 + 1)) -
                gradient (f_comp i) (w (k - 1) ((jInv (k - 1) i).1 + 1))).ofLp l) ^ 2 := fun l ↦ by
          rw [partialDeriv_def, partialDeriv_def, ← PiLp.sub_apply, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hc₀
            ((initCondSqrtMin_le ν₁₀ l).trans (Real.sqrt_le_sqrt
              (rrCond_ofLp_ge_init hn f_comp η w₁₁ ν₁₀ τ k 1 l)))
        have hsum_l : ∑ l : Fin d,
            (partialDeriv (f_comp i) l (w k ((jInv k i).1 + 1)) -
              partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
                Real.sqrt ((ν k 1).ofLp l) ≤
            (1 / initCondSqrtMin ν₁₀) *
              (L ^ 2 * (2 * (n : ℝ) *
                ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 +
                2 * (n : ℝ) * ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2)) := by
          refine (Finset.sum_le_sum fun l _ ↦ hden l).trans ?_
          rw [← Finset.mul_sum, sum_ofLp_sq]
          have hlip := (isLSmooth_iff.mp (hcomp i)).2.2
            (w k ((jInv k i).1 + 1)) (w (k - 1) ((jInv (k - 1) i).1 + 1))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
          rw [mul_pow] at hsq
          have hiter := rrIter_prev_sub_norm_sq_le f_comp η w₁₁ ν₁₀ τ hk (jInv k i) (jInv (k - 1) i)
          exact mul_le_mul_of_nonneg_left
            (hsq.trans (mul_le_mul_of_nonneg_left hiter (sq_nonneg L))) (by positivity)
        exact (mul_le_mul_of_nonneg_left hsum_l (by positivity)).trans_eq (by ring)
      exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by
        simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have htermB : η * ∑ l : Fin d, ∑ i : Fin n,
      |partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)| *
        |partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
        Real.sqrt ((ν k 1).ofLp l) ≤
      ((n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2) *
        ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 := by
    have hpt : ∀ l : Fin d, ∀ i : Fin n,
        η * (|partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)| *
          |partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
          Real.sqrt ((ν k 1).ofLp l)) ≤
        (1 / 2) * (partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)) ^ 2 +
          (η ^ 2 / 2) * ((partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
            (ν k 1).ofLp l) := fun l i ↦ by
      have hνpos := rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k 1 l
      let a := |partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)|
      let b := η * |partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
        Real.sqrt ((ν k 1).ofLp l)
      have ha2 : a ^ 2 = (partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)) ^ 2 := by
        dsimp only [a]; exact sq_abs _
      have hb2 : b ^ 2 = η ^ 2 *
          ((partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
            (ν k 1).ofLp l) := by
        dsimp only [b]; rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hνpos.le]; ring
      have hab : η * (|partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)| *
          |partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))| /
          Real.sqrt ((ν k 1).ofLp l)) = a * b := by
        dsimp only [a, b]; ring
      rw [hab]
      nlinarith [sq_nonneg (a - b), ha2, hb2]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ hpt l i).trans ?_
    simp_rw [Finset.sum_add_distrib]
    have hB1 : ∑ l : Fin d, ∑ _i : Fin n,
        (1 / 2) * (partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)) ^ 2 ≤
        ((n : ℝ) ^ 2 * L ^ 2 / 2) *
          ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hsum_l : ∑ l : Fin d, (partialDeriv f l (w k 1) - partialDeriv f l (w (k - 1) 1)) ^ 2 =
          ‖gradient f (w k 1) - gradient f (w (k - 1) 1)‖ ^ 2 := by
        simp_rw [partialDeriv_def, ← PiLp.sub_apply]
        exact sum_ofLp_sq _
      rw [hsum_l]
      have hlip := (isLSmooth_iff.mp hf_smooth).2.2 (w k 1) (w (k - 1) 1)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      rw [mul_pow] at hsq
      have hiter : ‖w k 1 - w (k - 1) 1‖ ^ 2 ≤
          (n : ℝ) * ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
          rrIter_epoch_sub_norm_sq_le f_comp η w₁₁ ν₁₀ τ (by omega : 1 ≤ k - 1)
      calc (n : ℝ) * ((1 / 2) * ‖gradient f (w k 1) - gradient f (w (k - 1) 1)‖ ^ 2)
          ≤ (n : ℝ) * ((1 / 2) * (L ^ 2 * ((n : ℝ) *
              ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hiter (sq_nonneg L)))
                (by norm_num))
              (Nat.cast_nonneg _)
        _ = ((n : ℝ) ^ 2 * L ^ 2 / 2) *
              ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 := by ring
    have hB2 : ∑ l : Fin d, ∑ i : Fin n, (η ^ 2 / 2) *
        ((partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 / (ν k 1).ofLp l) ≤
        (1 / 2) * ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 := by
      have hmono : ∀ l : Fin d, ∀ i : Fin n,
          (partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 / (ν k 1).ofLp l ≤
          (partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
            (ν (k - 1) ((jInv (k - 1) i).1 + 1)).ofLp l := fun l i ↦
        div_le_div_of_nonneg_left (sq_nonneg _)
          (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ (k - 1) _ l)
          (rrCond_ofLp_mono hn f_comp η w₁₁ ν₁₀ τ (by omega) (by omega)
            (Nat.succ_le_of_lt (Fin.is_lt _)) (fun h ↦ by omega) l)
      refine (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hmono l i) (by positivity)).trans_eq ?_
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hre : ∑ i : Fin n, ∑ l : Fin d,
          (partialDeriv (f_comp i) l (w (k - 1) ((jInv (k - 1) i).1 + 1))) ^ 2 /
            (ν (k - 1) ((jInv (k - 1) i).1 + 1)).ofLp l =
          ∑ j : Fin n, ∑ l : Fin d,
            ((rrGrad f_comp η w₁₁ ν₁₀ τ (k - 1) j).ofLp l) ^ 2 /
              (ν (k - 1) (j.1 + 1)).ofLp l := by
        rw [← Equiv.sum_comp (τ (k - 1))]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [jInv, Equiv.symm_apply_apply, partialDeriv_def, rrGrad_def, w]
      rw [hre]
      calc (η ^ 2 / 2) * ∑ j : Fin n, ∑ l : Fin d,
            ((rrGrad f_comp η w₁₁ ν₁₀ τ (k - 1) j).ofLp l) ^ 2 /
              (ν (k - 1) (j.1 + 1)).ofLp l
          = (1 / 2) * ∑ j : Fin n,
              η ^ 2 * ∑ l : Fin d,
                ((rrGrad f_comp η w₁₁ ν₁₀ τ (k - 1) j).ofLp l) ^ 2 /
                  (ν (k - 1) (j.1 + 1)).ofLp l := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1 / 2) * ∑ j : Fin n, ‖w (k - 1) (j.1 + 2) - w (k - 1) (j.1 + 1)‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact (rrIter_step_norm_sq_eq f_comp η w₁₁ ν₁₀ hν τ (by omega : 1 ≤ k - 1) j).symm
    rw [← Finset.mul_sum, add_mul]
    linarith
  have h2 := (mul_le_mul_of_nonneg_left htel hη.le)
  rw [mul_add, mul_add, mul_sub] at h2
  linarith [h1, h2, htermA, htermB]

/-- Constant `C₁` in Stage I (`Appendix.tex:392`, uniform across `L ≥ 0`, no `1/L` division). -/
noncomputable def rrStage1ConstC1 (L η : ℝ) {d : ℕ}
    (ν₁₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  (3 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ +
    (n : ℝ) ^ 2 * L ^ 2 / 2 + (n : ℝ) * L / 2 + 1 / 2) * η ^ 2

theorem rrStage1ConstC1_def (L η : ℝ) {d : ℕ} (ν₁₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    rrStage1ConstC1 L η ν₁₀ n =
      (3 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ +
        (n : ℝ) ^ 2 * L ^ 2 / 2 + (n : ℝ) * L / 2 + 1 / 2) * η ^ 2 := by
  rfl

theorem rrStage1ConstC1_nonneg {L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) {d : ℕ}
    (ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l) (n : ℕ) :
    0 ≤ rrStage1ConstC1 L η ν₁₀ n := by
  have hc₀ := initCondSqrtMin_pos hν
  rw [rrStage1ConstC1_def]
  positivity

/-- Uniform-in-`τ` and uniform-in-`T` Stage I constant `C₀` (`Appendix.tex:389`). -/
noncomputable def rrStage1ConstC0 {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar L η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rrObjective f_comp w₁₁ - fStar + η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ -
    rrStage1ConstC1 L η ν₁₀ n * ∑ l : Fin d, Real.log (ν₁₀.ofLp l)

theorem rrStage1ConstC0_def {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar L η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) :
    rrStage1ConstC0 f_comp fStar L η w₁₁ ν₁₀ =
      rrObjective f_comp w₁₁ - fStar + η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ -
        rrStage1ConstC1 L η ν₁₀ n * ∑ l : Fin d, Real.log (ν₁₀.ofLp l) := by
  rfl

theorem rrAdaGrad_stage1_sum_diff_le {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {fStar L η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hfStar : IsLowerBoundedBy fStar (rrObjective f_comp))
    (hsmooth : IsStochasticLSmooth L f_comp)
    (τ : ℕ → Equiv.Perm (Fin n)) {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, (n : ℝ) * η * ∑ l : Fin d,
        (partialDeriv (rrObjective f_comp) l (rrIter f_comp η w₁₁ ν₁₀ τ k 1)) ^ 2 /
          Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ k 1).ofLp l) ≤
      4 * (rrObjective f_comp w₁₁ - fStar + η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀) +
        4 * rrStage1ConstC1 L η ν₁₀ n *
          ∑ l : Fin d,
            (Real.log ((rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l) - Real.log (ν₁₀.ofLp l)) := by
  let f := rrObjective f_comp
  let w := rrIter f_comp η w₁₁ ν₁₀ τ
  let ν := rrCond f_comp η w₁₁ ν₁₀ τ
  let M : ℕ → ℝ := fun k ↦ (n : ℝ) * η * ∑ l : Fin d,
    (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l)
  let D : ℕ → ℝ := fun k ↦ ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun l _ ↦ div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  have hD_nn : ∀ k, 0 ≤ D k := fun k ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hf_smooth := rrObjective_isLSmooth hn hsmooth
  have hL : 0 ≤ L := (isStochasticLSmooth_iff.mp hsmooth).1
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f_comp i) :=
    fun i ↦ (isLSmooth_iff.mp ((isStochasticLSmooth_iff.mp hsmooth).2 i)).2.1
  have hc₀ := initCondSqrtMin_pos hν
  have hepoch : ∀ k ∈ Finset.Icc 1 T,
      (1 / 4) * M k ≤ f (w k 1) - f (w (k + 1) 1) +
        (if k = 1 then η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ -
            η * rrAux f_comp η w₁₁ ν₁₀ τ 1
          else η * rrAux f_comp η w₁₁ ν₁₀ τ (k - 1) - η * rrAux f_comp η w₁₁ ν₁₀ τ k) +
        (2 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ + (n : ℝ) * L / 2) * D k +
        (if k = 1 then 0 else
          (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ +
            (n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2) * D (k - 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdesc := ((isLSmooth_def L f).mp hf_smooth).apply_le_add_inner_add_div_norm_sq
      (w k 1) (w (k + 1) 1)
    have h2nd : (L / 2) * ‖w (k + 1) 1 - w k 1‖ ^ 2 ≤ ((n : ℝ) * L / 2) * D k := by
      have hsq := rrIter_epoch_sub_norm_sq_le f_comp η w₁₁ ν₁₀ τ hk1
      calc (L / 2) * ‖w (k + 1) 1 - w k 1‖ ^ 2 ≤ (L / 2) * ((n : ℝ) * D k) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ((n : ℝ) * L / 2) * D k := by ring
    have hsplit : ⟪gradient f (w k 1), w (k + 1) 1 - w k 1⟫ = -M k +
        η * ∑ l : Fin d, ∑ j : Fin n, partialDeriv f l (w k 1) *
          (1 / Real.sqrt ((ν k 1).ofLp l) - 1 / Real.sqrt ((ν k (j.1 + 1)).ofLp l)) *
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)) +
        η * ∑ l : Fin d, ∑ j : Fin n,
          (partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
            (partialDeriv (f_comp (τ k j)) l (w k 1) -
              partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) := by
      have hs := rrEpoch_inner_split hn f_comp η w₁₁ ν₁₀ τ hdiff hk1
      dsimp only at hs
      rw [hs, neg_mul, neg_mul]
    have hF3' : η * ∑ l : Fin d, ∑ j : Fin n,
        (partialDeriv f l (w k 1) / Real.sqrt ((ν k 1).ofLp l)) *
          (partialDeriv (f_comp (τ k j)) l (w k 1) -
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1))) ≤
        (1 / 4) * M k + (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D k :=
      (le_abs_self _).trans (rrEpoch_F3_abs_le hn f_comp hη w₁₁ ν₁₀ hν hsmooth τ hk1)
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · simp only [↓reduceIte, add_zero]
      have hF2' : η * ∑ l : Fin d, ∑ j : Fin n, partialDeriv f l (w 1 1) *
          (1 / Real.sqrt ((ν 1 1).ofLp l) - 1 / Real.sqrt ((ν 1 (j.1 + 1)).ofLp l)) *
            partialDeriv (f_comp (τ 1 j)) l (w 1 (j.1 + 1)) ≤
          η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ - η * rrAux f_comp η w₁₁ ν₁₀ τ 1 := by
        have hF2 := rrEpoch_F2_abs_le_one hn f_comp hη w₁₁ ν₁₀ hν τ
        have hbd := rrAux_one_boundary_le hn f_comp hη w₁₁ ν₁₀ hν hsmooth τ
        linarith [(le_abs_self _).trans hF2, mul_le_mul_of_nonneg_left hbd hη.le]
      have hM_le : (1 / 4) * M 1 ≤ (3 / 4) * M 1 := by linarith [hM_nn 1]
      have hD_le : (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D 1 ≤
          (2 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D 1 := by
        rw [show (2 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D 1 =
            2 * ((η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D 1) by ring]
        have : 0 ≤ (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D 1 :=
          mul_nonneg (by positivity) (hD_nn 1)
        linarith
      simp only [add_mul]
      rw [show (2 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D 1 =
          2 * ((η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D 1) by ring] at hD_le ⊢
      linarith
    · have hk2 : 2 ≤ k := hgt
      have hne : k ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      have hF2' : η * ∑ l : Fin d, ∑ j : Fin n, partialDeriv f l (w k 1) *
          (1 / Real.sqrt ((ν k 1).ofLp l) - 1 / Real.sqrt ((ν k (j.1 + 1)).ofLp l)) *
            partialDeriv (f_comp (τ k j)) l (w k (j.1 + 1)) ≤
          η * rrAux f_comp η w₁₁ ν₁₀ τ (k - 1) - η * rrAux f_comp η w₁₁ ν₁₀ τ k +
            (1 / 2) * M k + (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * (D (k - 1) + D k) +
            ((n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2) * D (k - 1) := by
        simpa only [f, w, ν, M, D] using
          (le_abs_self _).trans (rrEpoch_F2_abs_le_succ hn f_comp hη w₁₁ ν₁₀ hν hsmooth τ hk2)
      simp only [add_mul]
      simp only [mul_add, add_mul] at hF2'
      rw [show (2 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D k =
          2 * ((η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀) * D k) by ring]
      linarith
  have hsum := Finset.sum_le_sum hepoch
  rw [← Finset.mul_sum] at hsum
  have htel_f : ∀ T' : ℕ, ∑ k ∈ Finset.Icc 1 T', (f (w k 1) - f (w (k + 1) 1)) =
      f (w 1 1) - f (w (T' + 1) 1) := by
    intro T'
    induction T' with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  have htel_aux : ∀ T' : ℕ, 1 ≤ T' → ∑ k ∈ Finset.Icc 1 T',
      (if k = 1 then η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ -
          η * rrAux f_comp η w₁₁ ν₁₀ τ 1
        else η * rrAux f_comp η w₁₁ ν₁₀ τ (k - 1) - η * rrAux f_comp η w₁₁ ν₁₀ τ k) =
      η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ - η * rrAux f_comp η w₁₁ ν₁₀ τ T' := by
    intro T' hT'
    induction T' with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ r =>
        rw [Finset.sum_Icc_succ_top (by omega), ih (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Nat.add_sub_cancel]
        ring
  have hD_prev : ∑ k ∈ Finset.Icc 1 T,
      (if k = 1 then 0 else
        (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ +
          (n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2) * D (k - 1)) ≤
      (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ +
        (n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2) * ∑ k ∈ Finset.Icc 1 T, D k := by
    let c := η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ + (n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2
    have hc : 0 ≤ c := by positivity
    have hsplit : ∀ T' : ℕ, 1 ≤ T' →
        ∑ k ∈ Finset.Icc 1 T', (if k = 1 then (0 : ℝ) else c * D (k - 1)) =
          c * ∑ m ∈ Finset.Icc 1 (T' - 1), D m := by
      intro T' hT'
      rw [Finset.mul_sum]
      induction T' with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ r =>
          have hr2 : r + 1 + 1 - 1 = r + 1 := by omega
          rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Nat.add_sub_cancel, hr2,
            Finset.sum_Icc_succ_top (by omega),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rw [hsplit T hT]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun _ _ _ ↦ hD_nn _) hc
  have hsum_D : ∑ k ∈ Finset.Icc 1 T, D k ≤
      η ^ 2 * ∑ l : Fin d,
        (Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l)) :=
    rrIter_sum_step_norm_sq_le_log hn f_comp η w₁₁ ν₁₀ hν τ hT
  have hsum_rhs : (1 / 4) * ∑ k ∈ Finset.Icc 1 T, M k ≤
      (f (w 1 1) - fStar) + η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀ +
        rrStage1ConstC1 L η ν₁₀ n *
          ∑ l : Fin d, (Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have haux_nn : 0 ≤ η * rrAux f_comp η w₁₁ ν₁₀ τ T :=
      mul_nonneg hη.le (rrAux_nonneg _ _ _ _ _ _)
    have hf_lb : fStar ≤ f (w (T + 1) 1) := (isLowerBoundedBy_iff.mp hfStar) (w (T + 1) 1)
    have hD_tot : (2 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ + (n : ℝ) * L / 2) *
          ∑ k ∈ Finset.Icc 1 T, D k +
        (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ + (n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2) *
          ∑ k ∈ Finset.Icc 1 T, D k ≤
        rrStage1ConstC1 L η ν₁₀ n *
          ∑ l : Fin d, (Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l)) := by
      have hcoef : 0 ≤ 3 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ +
          (n : ℝ) ^ 2 * L ^ 2 / 2 + (n : ℝ) * L / 2 + 1 / 2 := by positivity
      calc (2 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ + (n : ℝ) * L / 2) *
            ∑ k ∈ Finset.Icc 1 T, D k +
          (η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ + (n : ℝ) ^ 2 * L ^ 2 / 2 + 1 / 2) *
            ∑ k ∈ Finset.Icc 1 T, D k
          = (3 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ +
              (n : ℝ) ^ 2 * L ^ 2 / 2 + (n : ℝ) * L / 2 + 1 / 2) *
              ∑ k ∈ Finset.Icc 1 T, D k := by ring
        _ ≤ (3 * η * (n : ℝ) ^ 2 * L ^ 2 / initCondSqrtMin ν₁₀ +
              (n : ℝ) ^ 2 * L ^ 2 / 2 + (n : ℝ) * L / 2 + 1 / 2) *
              (η ^ 2 * ∑ l : Fin d, (Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l))) :=
            mul_le_mul_of_nonneg_left hsum_D hcoef
        _ = rrStage1ConstC1 L η ν₁₀ n *
              ∑ l : Fin d, (Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l)) := by
            rw [rrStage1ConstC1_def L η ν₁₀ n]; ring
    linarith [htel_f T, htel_aux T hT, hD_prev, hD_tot]
  have h4 := mul_le_mul_of_nonneg_left hsum_rhs (by norm_num : (0 : ℝ) ≤ 4)
  dsimp only [M, f, w, ν] at h4
  rw [rrIter_one_one] at h4
  linarith

/-- **Stage I Epoch Descent (`Appendix.tex:398`):** uniform-in-`τ` weighted gradient-norm sum
bound over `T` epochs. -/
theorem rrAdaGrad_stage1_sum_le {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {fStar L η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hfStar : IsLowerBoundedBy fStar (rrObjective f_comp))
    (hsmooth : IsStochasticLSmooth L f_comp)
    (τ : ℕ → Equiv.Perm (Fin n)) {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, (n : ℝ) * η * ∑ l : Fin d,
        (partialDeriv (rrObjective f_comp) l (rrIter f_comp η w₁₁ ν₁₀ τ k 1)) ^ 2 /
          Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ k 1).ofLp l) ≤
      4 * rrStage1ConstC0 f_comp fStar L η w₁₁ ν₁₀ +
        4 * rrStage1ConstC1 L η ν₁₀ n *
          ∑ l : Fin d, Real.log ((rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l) := by
  have h := rrAdaGrad_stage1_sum_diff_le hn f_comp hη w₁₁ ν₁₀ hν hfStar hsmooth τ hT
  rw [rrStage1ConstC0_def]
  simp_rw [Finset.sum_sub_distrib] at h
  linarith

end Papers.arxiv_2305_18471
