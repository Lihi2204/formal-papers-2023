
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Michael Persiianov,
   Pavel Dvurechensky, Alexander Gasnikov, "Algorithms for Euclidean-regularised Optimal
   Transport", arXiv:2307.00321 (v2), https://arxiv.org/abs/2307.00321. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00321.AcceleratedGradient
public import Papers.arxiv_2307_00321.SinkhornOps

/-!
# Primal-Dual Accelerated Alternating Minimisation (PDAAM)

Formalizes Section 3.4 of Pasechnyuk–Persiianov–Dvurechensky–Gasnikov
(`arXiv:2307.00321v2`): repaired Algorithm 5 (`main.tex:436-467`, Primal-Dual Accelerated
Alternating Minimisation), a direct proof of Theorem 3.5 (`main.tex:429-434`, Theorem 3 of
Guminov et al. 2021 for `b = 2` blocks) under standard Lean axioms, and Theorem 3.6
(`main.tex:471-476`) for rounded `ε`-optimal unregularised optimal transport.

## Main declarations

* `Papers.arxiv_2307_00321.AamState`, `Papers.arxiv_2307_00321.aamStep`,
  `Papers.arxiv_2307_00321.aamIter`, `Papers.arxiv_2307_00321.aamPlan`:
  repaired Algorithm 5 state, alternating-block adaptive backtracking step, iterate sequence, and
  primal plan.
* `Papers.arxiv_2307_00321.exists_aamTrial_descent`,
  `Papers.arxiv_2307_00321.aamIter_L_le`,
  `Papers.arxiv_2307_00321.aamIter_X_nonneg`:
  finite termination of the two-block exact-minimization line search, global adaptive smoothness
  cap `L_k ≤ max L_0 (4 * (card ι + card κ) / γ)`, and entrywise nonnegativity of `X_k`.
* `Papers.arxiv_2307_00321.aam_lyapunov_invariant`,
  `Papers.arxiv_2307_00321.aam_beta_ge`:
  master primal-dual Lyapunov invariant and quadratic weight growth `β_k ≥ γ k^2 / (16 (n + m))`.
* `Papers.arxiv_2307_00321.aam_convergence`,
  `Papers.arxiv_2307_00321.aam_convergence_bounded`:
  direct proof of Theorem 3.5 (`main.tex:429-434`, Guminov et al. 2021 Theorem 3 for `b = 2`)
  giving `O(1/k^2)` primal-dual gap, `O(1/k^2)` marginal violation, and `O(1/k)` primal
  distance bounds.
* `Papers.arxiv_2307_00321.approxOTAam`,
  `Papers.arxiv_2307_00321.approxOT_aam_mem_transportPolytope`,
  `Papers.arxiv_2307_00321.isEpsOTOptimal_approxOT_aam`,
  `Papers.arxiv_2307_00321.isEpsOTOptimal_approxOT_aam_min`:
  Algorithm 4 instantiated with Algorithm 5 and Theorem 3.6 (`main.tex:471-476`) yielding an
  `eps`-optimal feasible transport plan in `O((n + m) (‖C‖_∞ + eps) / eps)` and
  `O(min((n + m)^(3/2) ‖C‖_∞^2 / eps^2, (n + m) ‖C‖_∞ / eps))` iterations.

## Source correspondence

* Section 3.4 (`main.tex:436-467`): `AamState`, `aamStep`, `aamIter`, `aamPlan`,
  `exists_aamTrial_descent`, `aamIter_L_le`, `aamIter_X_nonneg`.
* Section 3.4 (`main.tex:429-434`): `aam_lyapunov_invariant`, `aam_beta_ge`,
  `aam_convergence`, `aam_convergence_bounded`.
* Section 3.4 (`main.tex:471-476`):
  `approxOTAam`, `approxOT_aam_mem_transportPolytope`,
  `isEpsOTOptimal_approxOT_aam`, `isEpsOTOptimal_approxOT_aam_min`.

## Formalization Notes

Algorithm 5 in `main.tex` contains five
typographical discrepancies relative to Guminov–Dvurechensky–Tupitsa–Gasnikov (2021, Algorithm 2)
that are repaired here:
1. Step-size equation (`main.tex:449`): `α_{k+1} = (1 + √(1 + 4 L_{k+1} β_k)) / (2 L_{k+1}) =`
   `1 / (2 L_{k+1}) + √(1 / (4 L_{k+1}^2) + β_k / L_{k+1})` solving `L_{k+1} α_{k+1}^2 - α_{k+1} -`
   `β_k = 0` with `β_k = α_k^2 L_k`, repairing `1 / L_{k+1} + √(1 / (4 L_{k+1}^2) + α_k L_k /`
   `L_{k+1})`.
2. Extrapolated query indices (`main.tex:451,459`): evaluates `∇φ(\tilde λ_k, \tilde μ_k)` and
   `φ(\tilde λ_k, \tilde μ_k)` at the current extrapolated point `(\tilde λ_k, \tilde μ_k)` rather
   than `(\tilde λ_{k+1}, \tilde μ_{k+1})`.
3. Block coordinate anchor (`main.tex:452,454`): sets the complementary block to the extrapolated
   coordinate (`μ_{k+1} = \tilde μ_k` when updating `λ`, and `λ_{k+1} = \tilde λ_k` when updating
   `μ`) rather than the stale iterate `μ_k` or `λ_k`.
4. Mirror/gradient accumulator (`main.tex:460`): updates `λ'_{k+1} = λ'_k + α_{k+1} ∇_λ`
   `φ(\tilde λ_k, \tilde μ_k)` and `μ'_{k+1} = μ'_k + α_{k+1} ∇_μ φ(\tilde λ_k, \tilde μ_k)` from
   `(λ'_k, μ'_k)` rather than `(λ_k, μ_k)`.
5. Primal iterate update (`main.tex:461`): uses `X_{k+1} = X_k + (α_{k+1} / β_{k+1})`
   `(X(\tilde λ_k, \tilde μ_k) - X_k)` with `β_{k+1} = β_k + α_{k+1} = α_{k+1}^2 L_{k+1}`.
-/

public section

noncomputable section

open scoped BigOperators Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2307_00321

/-! ### Repaired Algorithm 5: state, block-maximization step, backtracking, and invariants -/

section AlgorithmDefs

variable {ι κ : Type*}

/-- Iterate state `(L, β, v, z, X)` of repaired Algorithm 5 (PDAAM), where `v` represents
`(λ_k, μ_k)`, `z` represents `(λ'_k, μ'_k)`, and `X` is the averaged primal matrix. -/
@[ext]
structure AamState (ι κ : Type*) where
  /-- Current adaptive smoothness estimate `L_k`. -/
  L : ℝ
  /-- Accumulated step weight `β_k`. -/
  beta : ℝ
  /-- Dual iterate `(λ_k, μ_k)`. -/
  v : EuclideanSpace ℝ (ι ⊕ κ)
  /-- Mirror/gradient-accumulated dual iterate `(λ'_k, μ'_k)`. -/
  z : EuclideanSpace ℝ (ι ⊕ κ)
  /-- Averaged primal matrix iterate `X_k`. -/
  X : Matrix ι κ ℝ

variable [Fintype ι] [Fintype κ]

/-- Exact block maximization of `φ` from the extrapolated point `x = (\tilde λ_k, \tilde μ_k)`:
maximizes over `λ` via `sinkhornUpdateLam` when `‖∇_λ φ(x)‖_2 ≥ ‖∇_μ φ(x)‖_2`, and over `μ`
via `sinkhornUpdateMu` otherwise. -/
def aamBlockMax (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ (ι ⊕ κ) :=
  let g := negDualGrad C γ a b x
  if ∑ j : κ, (vecMu g j) ^ 2 ≤ ∑ i : ι, (vecLam g i) ^ 2 then
    pairToVec (sinkhornUpdateLam C γ a (vecMu x)) (vecMu x)
  else
    pairToVec (vecLam x) (sinkhornUpdateMu C γ b (vecLam x))

theorem aamBlockMax_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    aamBlockMax C γ a b x =
      let g := negDualGrad C γ a b x
      if ∑ j : κ, (vecMu g j) ^ 2 ≤ ∑ i : ι, (vecLam g i) ^ 2 then
        pairToVec (sinkhornUpdateLam C γ a (vecMu x)) (vecMu x)
      else
        pairToVec (vecLam x) (sinkhornUpdateMu C γ b (vecLam x)) := by
  unfold aamBlockMax; rfl

/-- Single candidate PDAAM update at trial smoothness parameter `L`. -/
def aamTrialStep (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : AamState ι κ) (L : ℝ) : AamState ι κ :=
  let α := apdagdAlpha L s.beta
  let β' := apdagdBetaNext L s.beta
  let x := apdagdTrialX s.beta s.v s.z L
  let v' := aamBlockMax C γ a b x
  let z' := s.z - α • negDualGrad C γ a b x
  let X' := s.X + (α / β') • (primalFromDual C γ (vecLam x) (vecMu x) - s.X)
  ⟨L, β', v', z', X'⟩

theorem aamTrialStep_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : AamState ι κ) (L : ℝ) :
    aamTrialStep C γ a b s L =
      ⟨L, apdagdBetaNext L s.beta,
        aamBlockMax C γ a b (apdagdTrialX s.beta s.v s.z L),
        s.z - apdagdAlpha L s.beta •
          negDualGrad C γ a b (apdagdTrialX s.beta s.v s.z L),
        s.X + (apdagdAlpha L s.beta / apdagdBetaNext L s.beta) •
          (primalFromDual C γ (vecLam (apdagdTrialX s.beta s.v s.z L))
            (vecMu (apdagdTrialX s.beta s.v s.z L)) - s.X)⟩ := by rfl

/-- Line-search acceptance condition `\varphi(v_{k+1}) \geq \varphi(x_{k+1}) +`
`\|\nabla \varphi(x_{k+1})\|_2^2 / (2 L_{k+1})` written in terms of `ψ = negDualFun C γ a b`. -/
def aamDescentCond (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : AamState ι κ) (L : ℝ) : Prop :=
  let x := apdagdTrialX s.beta s.v s.z L
  let v' := (aamTrialStep C γ a b s L).v
  negDualFun C γ a b v' ≤
    negDualFun C γ a b x - (1 / (2 * L)) * ‖negDualGrad C γ a b x‖ ^ 2

theorem aamDescentCond_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : AamState ι κ) (L : ℝ) :
    aamDescentCond C γ a b s L =
      (negDualFun C γ a b (aamTrialStep C γ a b s L).v ≤
        negDualFun C γ a b (apdagdTrialX s.beta s.v s.z L) -
          (1 / (2 * L)) * ‖negDualGrad C γ a b (apdagdTrialX s.beta s.v s.z L)‖ ^ 2) := by rfl

/-- Any `L ≥ 2 * ((card ι + card κ) / γ)` satisfies the two-block descent test `aamDescentCond`
when `ι` and `κ` are nonempty and `a, b` are entrywise nonnegative. -/
theorem aamDescentCond_of_le [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (s : AamState ι κ) {L : ℝ}
    (hL : 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ) ≤ L) :
    aamDescentCond C γ a b s L := by
  rw [aamDescentCond_def, aamTrialStep_def, aamBlockMax_def]
  dsimp only
  set x := apdagdTrialX s.beta s.v s.z L
  set g := negDualGrad C γ a b x
  set ψ := negDualFun C γ a b
  set Ltrue : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ
  have hN : 0 < ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) := by positivity
  have hLtrue : 0 < Ltrue := div_pos hN hγ
  have hLpos : 0 < L := by linarith
  have hsmooth := hasLipschitzGrad_negDualFun (C := C) hγ a b
  have hgnorm : ‖g‖ ^ 2 = (∑ i : ι, (vecLam g i) ^ 2) + ∑ j : κ, (vecMu g j) ^ 2 := by
    conv_lhs => rw [← pairToVec_vecLam_vecMu g]
    rw [norm_sq_pairToVec]
  by_cases hbranch : ∑ j : κ, (vecMu g j) ^ 2 ≤ ∑ i : ι, (vecLam g i) ^ 2
  · simp only [hbranch, ↓reduceIte]
    set lam' := sinkhornUpdateLam C γ a (vecMu x)
    set y := pairToVec (vecLam x - (2 / L) • vecLam g) (vecMu x)
    have hmax : dualObj C γ a b (vecLam x - (2 / L) • vecLam g) (vecMu x) ≤
        dualObj C γ a b lam' (vecMu x) :=
      isMaxOn_dualObj_lam_sinkhornUpdateLam C hγ ha b (vecMu x) (vecLam x - (2 / L) • vecLam g)
    have hψ_le_y : ψ (pairToVec lam' (vecMu x)) ≤ ψ y := by
      dsimp only [ψ]
      rw [negDualFun_def, negDualFun_def]
      have hlam1 : vecLam (pairToVec lam' (vecMu x)) = lam' :=
        funext fun i ↦ vecLam_pairToVec _ _ i
      have hmu1 : vecMu (pairToVec lam' (vecMu x)) = vecMu x :=
        funext fun j ↦ vecMu_pairToVec _ _ j
      have hlam2 : vecLam y = vecLam x - (2 / L) • vecLam g :=
        funext fun i ↦ vecLam_pairToVec _ _ i
      have hmu2 : vecMu y = vecMu x :=
        funext fun j ↦ vecMu_pairToVec _ _ j
      rw [hlam1, hmu1, hlam2, hmu2]
      linarith
    have hy_sub_x : y - x = pairToVec (-(2 / L) • vecLam g) 0 := by
      have hx : x = pairToVec (vecLam x) (vecMu x) := (pairToVec_vecLam_vecMu x).symm
      rw [hx, pairToVec_sub]
      congr 1 <;> ext _ <;> simp
    have hinner : ⟪g, y - x⟫ = -(2 / L) * ∑ i : ι, (vecLam g i) ^ 2 := by
      rw [hy_sub_x]
      conv_lhs => rw [← pairToVec_vecLam_vecMu g]
      rw [inner_pairToVec]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply,
        smul_eq_mul]
      calc ∑ i : ι, vecLam g i * (-(2 / L) * vecLam (pairToVec (vecLam g) (vecMu g)) i)
          = ∑ i : ι, (-(2 / L)) * (vecLam g i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [vecLam_pairToVec]; ring
        _ = -(2 / L) * ∑ i : ι, (vecLam g i) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hnorm_yx : ‖y - x‖ ^ 2 = (4 / L ^ 2) * ∑ i : ι, (vecLam g i) ^ 2 := by
      rw [hy_sub_x, norm_sq_pairToVec]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : ι, (-(2 / L) * vecLam g i) ^ 2
          = ∑ i : ι, (4 / L ^ 2) * (vecLam g i) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (4 / L ^ 2) * ∑ i : ι, (vecLam g i) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    have hquad : Ltrue / 2 * ‖y - x‖ ^ 2 ≤ (L / 4) * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hcomb : ⟪g, y - x⟫ + (L / 4) * ‖y - x‖ ^ 2 = -(1 / L) * ∑ i : ι, (vecLam g i) ^ 2 := by
      rw [hinner, hnorm_yx]
      field_simp [hLpos.ne']
      ring
    have hhalf : (1 / (2 * L)) * ‖g‖ ^ 2 ≤ (1 / L) * ∑ i : ι, (vecLam g i) ^ 2 := by
      rw [hgnorm]
      have h1 : (1 / (2 * L)) * ((∑ i : ι, (vecLam g i) ^ 2) + ∑ j : κ, (vecMu g j) ^ 2) ≤
          (1 / (2 * L)) * (2 * ∑ i : ι, (vecLam g i) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (1 / (2 * L)) * (2 * ∑ i : ι, (vecLam g i) ^ 2) =
          (1 / L) * ∑ i : ι, (vecLam g i) ^ 2 := by
        field_simp [hLpos.ne']
      linarith
    linarith
  · simp only [hbranch, ↓reduceIte]
    set mu' := sinkhornUpdateMu C γ b (vecLam x)
    set y := pairToVec (vecLam x) (vecMu x - (2 / L) • vecMu g)
    have hmax : dualObj C γ a b (vecLam x) (vecMu x - (2 / L) • vecMu g) ≤
        dualObj C γ a b (vecLam x) mu' :=
      isMaxOn_dualObj_mu_sinkhornUpdateMu C hγ a hb (vecLam x) (vecMu x - (2 / L) • vecMu g)
    have hψ_le_y : ψ (pairToVec (vecLam x) mu') ≤ ψ y := by
      dsimp only [ψ]
      rw [negDualFun_def, negDualFun_def]
      have hlam1 : vecLam (pairToVec (vecLam x) mu') = vecLam x :=
        funext fun i ↦ vecLam_pairToVec _ _ i
      have hmu1 : vecMu (pairToVec (vecLam x) mu') = mu' :=
        funext fun j ↦ vecMu_pairToVec _ _ j
      have hlam2 : vecLam y = vecLam x :=
        funext fun i ↦ vecLam_pairToVec _ _ i
      have hmu2 : vecMu y = vecMu x - (2 / L) • vecMu g :=
        funext fun j ↦ vecMu_pairToVec _ _ j
      rw [hlam1, hmu1, hlam2, hmu2]
      linarith
    have hy_sub_x : y - x = pairToVec 0 (-(2 / L) • vecMu g) := by
      have hx : x = pairToVec (vecLam x) (vecMu x) := (pairToVec_vecLam_vecMu x).symm
      rw [hx, pairToVec_sub]
      congr 1 <;> ext _ <;> simp
    have hinner : ⟪g, y - x⟫ = -(2 / L) * ∑ j : κ, (vecMu g j) ^ 2 := by
      rw [hy_sub_x]
      conv_lhs => rw [← pairToVec_vecLam_vecMu g]
      rw [inner_pairToVec]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply,
        smul_eq_mul]
      calc ∑ j : κ, vecMu g j * (-(2 / L) * vecMu (pairToVec (vecLam g) (vecMu g)) j)
          = ∑ j : κ, (-(2 / L)) * (vecMu g j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [vecMu_pairToVec]; ring
        _ = -(2 / L) * ∑ j : κ, (vecMu g j) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hnorm_yx : ‖y - x‖ ^ 2 = (4 / L ^ 2) * ∑ j : κ, (vecMu g j) ^ 2 := by
      rw [hy_sub_x, norm_sq_pairToVec]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      calc ∑ j : κ, (-(2 / L) * vecMu g j) ^ 2
          = ∑ j : κ, (4 / L ^ 2) * (vecMu g j) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (4 / L ^ 2) * ∑ j : κ, (vecMu g j) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    have hquad : Ltrue / 2 * ‖y - x‖ ^ 2 ≤ (L / 4) * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hcomb : ⟪g, y - x⟫ + (L / 4) * ‖y - x‖ ^ 2 = -(1 / L) * ∑ j : κ, (vecMu g j) ^ 2 := by
      rw [hinner, hnorm_yx]
      field_simp [hLpos.ne']
      ring
    have hhalf : (1 / (2 * L)) * ‖g‖ ^ 2 ≤ (1 / L) * ∑ j : κ, (vecMu g j) ^ 2 := by
      rw [hgnorm]
      have h1 : (1 / (2 * L)) * ((∑ i : ι, (vecLam g i) ^ 2) + ∑ j : κ, (vecMu g j) ^ 2) ≤
          (1 / (2 * L)) * (2 * ∑ j : κ, (vecMu g j) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (1 / (2 * L)) * (2 * ∑ j : κ, (vecMu g j) ^ 2) =
          (1 / L) * ∑ j : κ, (vecMu g j) ^ 2 := by
        field_simp [hLpos.ne']
      linarith
    linarith

/-- **Line-search termination**: whenever `ι, κ` are nonempty, `0 < γ`, `0 ≤ a`, `0 ≤ b`, and
`0 < s.L`, there exists `i : ℕ` such that `aamDescentCond` holds at `2^i * (s.L / 2)`. -/
theorem exists_aamTrial_descent [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (s : AamState ι κ) (hsL : 0 < s.L) :
    ∃ i : ℕ, aamDescentCond C γ a b s (apdagdTrialL s.L i) := by
  set Lcap : ℝ := 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)
  obtain ⟨i, hi⟩ := exists_nat_gt (Lcap / (s.L / 2))
  refine ⟨i, aamDescentCond_of_le C hγ ha hb s ?_⟩
  have hpow : (i : ℝ) ≤ (2 : ℝ) ^ i := by
    have hnat : i < 2 ^ i := Nat.lt_pow_self (by norm_num : 1 < 2)
    exact_mod_cast hnat.le
  have hs2 : 0 < s.L / 2 := half_pos hsL
  have h1 : Lcap < (i : ℝ) * (s.L / 2) := (div_lt_iff₀ hs2).1 hi
  have h2 : (i : ℝ) * (s.L / 2) ≤ apdagdTrialL s.L i := by
    rw [apdagdTrialL_def]
    exact mul_le_mul_of_nonneg_right hpow hs2.le
  exact (h1.trans_le h2).le

/-- Smallest backtracking index `i : ℕ` where `aamDescentCond` holds (defaults to `0` if
`ι` or `κ` is empty, `γ ≤ 0`, `a` or `b` has a negative entry, or `s.L ≤ 0`). -/
def aamBacktrackIdx (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : AamState ι κ) : ℕ := by
  classical
  exact if h : Nonempty ι ∧ Nonempty κ ∧ 0 < γ ∧ (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ 0 < s.L then
    @Nat.find (fun i ↦ aamDescentCond C γ a b s (apdagdTrialL s.L i))
      (Classical.decPred _)
      (@exists_aamTrial_descent ι κ _ _ h.1 h.2.1 C γ h.2.2.1 a h.2.2.2.1 b h.2.2.2.2.1 s
        h.2.2.2.2.2)
  else 0

theorem aamBacktrackIdx_def [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {s : AamState ι κ} (hsL : 0 < s.L) :
    aamBacktrackIdx C γ a b s =
      @Nat.find (fun i ↦ aamDescentCond C γ a b s (apdagdTrialL s.L i))
        (Classical.decPred _) (exists_aamTrial_descent C hγ ha hb s hsL) := by
  classical
  simp [aamBacktrackIdx, ‹Nonempty ι›, ‹Nonempty κ›, hγ, ha, hb, hsL]

/-- Repaired Algorithm 5 adaptive transition `aamStep`. -/
def aamStep (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : AamState ι κ) : AamState ι κ :=
  aamTrialStep C γ a b s (apdagdTrialL s.L (aamBacktrackIdx C γ a b s))

theorem aamStep_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (s : AamState ι κ) :
    aamStep C γ a b s =
      aamTrialStep C γ a b s (apdagdTrialL s.L (aamBacktrackIdx C γ a b s)) := by rfl

/-- Iterate sequence `k ↦ (L_k, β_k, v_k, z_k, X_k)` of repaired Algorithm 5 starting from
`L_0` and `(β_0, v_0, z_0, X_0) = (0, 0, 0, 0)`. -/
def aamIter (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ : ℝ) : ℕ → AamState ι κ
  | 0 => ⟨L₀, 0, 0, 0, 0⟩
  | k + 1 => aamStep C γ a b (aamIter C γ a b L₀ k)

@[simp, grind =]
theorem aamIter_zero (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (L₀ : ℝ) :
    aamIter C γ a b L₀ 0 = ⟨L₀, 0, 0, 0, 0⟩ :=
  aamIter.eq_1 C γ a b L₀

@[simp, grind =]
theorem aamIter_succ (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (L₀ : ℝ) (k : ℕ) :
    aamIter C γ a b L₀ (k + 1) = aamStep C γ a b (aamIter C γ a b L₀ k) :=
  aamIter.eq_2 C γ a b L₀ k

theorem aamIter_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ : ℝ) (k : ℕ) :
    aamIter C γ a b L₀ k =
      Nat.casesOn k ⟨L₀, 0, 0, 0, 0⟩ fun m ↦ aamStep C γ a b (aamIter C γ a b L₀ m) := by
  cases k
  · exact aamIter_zero C γ a b L₀
  · exact aamIter_succ C γ a b L₀ _

/-- Primal matrix iterate `X_k` produced by repaired Algorithm 5 after `k` steps. -/
def aamPlan (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ : ℝ) (k : ℕ) : Matrix ι κ ℝ :=
  (aamIter C γ a b L₀ k).X

theorem aamPlan_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ : ℝ) (k : ℕ) :
    aamPlan C γ a b L₀ k = (aamIter C γ a b L₀ k).X := by
  unfold aamPlan; rfl

@[simp, grind =]
theorem aamPlan_zero (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (L₀ : ℝ) :
    aamPlan C γ a b L₀ 0 = 0 := by
  rw [aamPlan_def, aamIter_zero]

end AlgorithmDefs

/-! ### Step-size algebra, adaptive smoothness bound, and nonnegativity -/

section StepProperties

variable {ι κ : Type*}

private lemma aamAlpha_pos {L beta : ℝ} (hL : 0 < L) (hbeta : 0 ≤ beta) :
    0 < apdagdAlpha L beta := by
  rw [apdagdAlpha_def]
  have hrad : 0 ≤ 1 + 4 * L * beta := by nlinarith
  have hnum : 0 < 1 + Real.sqrt (1 + 4 * L * beta) := by
    linarith [Real.sqrt_nonneg (1 + 4 * L * beta)]
  exact div_pos hnum (by linarith)

private lemma aamBetaNext_pos {L beta : ℝ} (hL : 0 < L) (hbeta : 0 ≤ beta) :
    0 < apdagdBetaNext L beta := by
  rw [apdagdBetaNext_def]
  linarith [aamAlpha_pos hL hbeta]

private lemma mul_sq_aamAlpha {L beta : ℝ} (hL : 0 < L) (hbeta : 0 ≤ beta) :
    L * (apdagdAlpha L beta) ^ 2 = apdagdBetaNext L beta := by
  rw [apdagdBetaNext_def, apdagdAlpha_def]
  set s := Real.sqrt (1 + 4 * L * beta)
  have hs : s ^ 2 = 1 + 4 * L * beta := Real.sq_sqrt (by nlinarith)
  have hdiff : L * ((1 + s) / (2 * L)) ^ 2 - (beta + (1 + s) / (2 * L)) =
      (s ^ 2 - (1 + 4 * L * beta)) / (4 * L) := by
    field_simp [hL.ne']; ring
  rw [hs, sub_self, zero_div] at hdiff
  linarith

private lemma aamTrialL_pos {L : ℝ} (hL : 0 < L) (i : ℕ) : 0 < apdagdTrialL L i := by
  rw [apdagdTrialL_def]
  positivity

variable [Fintype ι] [Fintype κ]

/-- Accepted step satisfies the two-block exact-minimization descent inequality. -/
theorem aamStep_descent [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {s : AamState ι κ} (hsL : 0 < s.L) :
    let s' := aamStep C γ a b s
    let x := apdagdTrialX s.beta s.v s.z s'.L
    negDualFun C γ a b s'.v ≤
      negDualFun C γ a b x - (1 / (2 * s'.L)) * ‖negDualGrad C γ a b x‖ ^ 2 := by
  classical
  have hspec :=
    @Nat.find_spec (fun i ↦ aamDescentCond C γ a b s (apdagdTrialL s.L i))
      (Classical.decPred _) (exists_aamTrial_descent C hγ ha hb s hsL)
  rw [← aamBacktrackIdx_def C hγ ha hb hsL, aamDescentCond_def] at hspec
  exact hspec

/-- Positivity of `L` is preserved by `aamStep`. -/
theorem aamStep_L_pos (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {s : AamState ι κ} (hsL : 0 < s.L) : 0 < (aamStep C γ a b s).L := by
  rw [aamStep_def, aamTrialStep_def]
  exact aamTrialL_pos hsL _

/-- Adaptive upper bound on `L_{k+1}` after one backtracking step:
`L_{k+1} ≤ max L_k (4 * ((card ι + card κ) / γ))`. -/
theorem aamStep_L_le [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {s : AamState ι κ} (hsL : 0 < s.L) :
    (aamStep C γ a b s).L ≤
      max s.L (4 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)) := by
  classical
  set Lcap : ℝ := 2 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)
  have hL_eq : (aamStep C γ a b s).L = apdagdTrialL s.L (aamBacktrackIdx C γ a b s) := by
    rw [aamStep_def, aamTrialStep_def]
  rw [hL_eq]
  cases hidx : aamBacktrackIdx C γ a b s with
  | zero =>
    rw [apdagdTrialL_zero]
    exact (half_le_self hsL.le).trans (le_max_left _ _)
  | succ j =>
    have hj_lt : j < @Nat.find (fun i ↦ aamDescentCond C γ a b s (apdagdTrialL s.L i))
        (Classical.decPred _) (exists_aamTrial_descent C hγ ha hb s hsL) := by
      rw [← aamBacktrackIdx_def C hγ ha hb hsL, hidx]
      exact Nat.lt_succ_self j
    have hj_fail : ¬ aamDescentCond C γ a b s (apdagdTrialL s.L j) :=
      Nat.find_min (exists_aamTrial_descent C hγ ha hb s hsL) hj_lt
    have hj_lt_cap : apdagdTrialL s.L j < Lcap := by
      by_contra! hge
      exact hj_fail (aamDescentCond_of_le C hγ ha hb s hge)
    rw [apdagdTrialL_succ]
    have h4 : 2 * Lcap = 4 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ) := by
      dsimp [Lcap]; ring
    exact (by linarith : 2 * apdagdTrialL s.L j ≤ 2 * Lcap).trans (h4 ▸ le_max_right _ _)

/-- Positivity of `L_k` along `aamIter`. -/
theorem aamIter_L_pos (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) : 0 < (aamIter C γ a b L₀ k).L := by
  induction k with
  | zero => simpa [aamIter_zero] using hL₀
  | succ k ih => exact aamStep_L_pos C γ a b ih

/-- Global adaptive bound `L_k ≤ max L₀ (4 * ((card ι + card κ) / γ))` for all `k`. -/
theorem aamIter_L_le [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) :
    (aamIter C γ a b L₀ k).L ≤
      max L₀ (4 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)) := by
  induction k with
  | zero =>
    rw [aamIter_zero]
    exact le_max_left _ _
  | succ k ih =>
    rw [aamIter_succ]
    have hk_pos := aamIter_L_pos C γ a b hL₀ k
    exact (aamStep_L_le C hγ ha hb hk_pos).trans (max_le ih (le_max_right _ _))

/-- Nonnegativity of `β_k` along `aamIter`. -/
theorem aamIter_beta_nonneg (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) : 0 ≤ (aamIter C γ a b L₀ k).beta := by
  induction k with
  | zero => simp [aamIter_zero]
  | succ k ih =>
    rw [aamIter_succ, aamStep_def, aamTrialStep_def]
    exact (aamBetaNext_pos (aamTrialL_pos (aamIter_L_pos C γ a b hL₀ k) _) ih).le

/-- Strict positivity of `β_k` for all `k ≥ 1`. -/
theorem aamIter_beta_pos (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {L₀ : ℝ} (hL₀ : 0 < L₀) {k : ℕ} (hk : 1 ≤ k) :
    0 < (aamIter C γ a b L₀ k).beta := by
  cases k with
  | zero => omega
  | succ m =>
    rw [aamIter_succ, aamStep_def, aamTrialStep_def]
    exact aamBetaNext_pos (aamTrialL_pos (aamIter_L_pos C γ a b hL₀ m) _)
      (aamIter_beta_nonneg C γ a b hL₀ m)

private lemma aam_matrix_convex_step_eq {ι κ : Type*} {α β : ℝ} (hβα : β + α ≠ 0)
    (X Y : Matrix ι κ ℝ) :
    X + (α / (β + α)) • (Y - X) = (β / (β + α)) • X + (α / (β + α)) • Y := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have h1 : 1 - α / (β + α) = β / (β + α) := by
    apply sub_eq_zero.1
    field_simp [hβα]
    ring
  calc X i j + (α / (β + α)) * (Y i j - X i j)
      = (1 - α / (β + α)) * X i j + (α / (β + α)) * Y i j := by ring
    _ = (β / (β + α)) * X i j + (α / (β + α)) * Y i j := by rw [h1]

/-- Entrywise nonnegativity of `X_k` along `aamIter` when `0 < γ` and `0 < L₀`. -/
theorem aamIter_X_nonneg (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) (i : ι) (j : κ) :
    0 ≤ (aamIter C γ a b L₀ k).X i j := by
  induction k with
  | zero => simp [aamIter_zero]
  | succ k ih =>
    rw [aamIter_succ, aamStep_def, aamTrialStep_def]
    dsimp only
    set sk := aamIter C γ a b L₀ k
    set Lk' := apdagdTrialL sk.L (aamBacktrackIdx C γ a b sk)
    have hLk' : 0 < Lk' := aamTrialL_pos (aamIter_L_pos C γ a b hL₀ k) _
    have hbk : 0 ≤ sk.beta := aamIter_beta_nonneg C γ a b hL₀ k
    set α := apdagdAlpha Lk' sk.beta
    set β' := apdagdBetaNext Lk' sk.beta
    have hα : 0 < α := aamAlpha_pos hLk' hbk
    have hβ' : 0 < β' := aamBetaNext_pos hLk' hbk
    have hβ'_eq : β' = sk.beta + α := apdagdBetaNext_def Lk' sk.beta
    set Y := primalFromDual C γ (vecLam (apdagdTrialX sk.beta sk.v sk.z Lk'))
      (vecMu (apdagdTrialX sk.beta sk.v sk.z Lk'))
    have hcomb : sk.X + (α / β') • (Y - sk.X) = (sk.beta / β') • sk.X + (α / β') • Y := by
      rw [hβ'_eq]
      exact aam_matrix_convex_step_eq (by linarith) sk.X Y
    rw [hcomb, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg (div_nonneg hbk hβ'.le) ih)
      (mul_nonneg (div_nonneg hα.le hβ'.le) (primalFromDual_nonneg hγ _ _ i j))

/-- Entrywise nonnegativity of `aamPlan C γ a b L₀ k`. -/
theorem aamPlan_nonneg (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) (i : ι) (j : κ) :
    0 ≤ aamPlan C γ a b L₀ k i j :=
  aamIter_X_nonneg C hγ a b hL₀ k i j

end StepProperties

/-! ### Master Lyapunov invariant, weight growth, and direct proof of Theorem 3.5 -/

section LyapunovAndTheorem5

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma aam_negDualGrad_eq_pairToVec_sub_margOp (C : Matrix ι κ ℝ) (γ : ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    negDualGrad C γ a b v =
      pairToVec a b - margOp (primalFromDual C γ (vecLam v) (vecMu v)) := by
  rw [negDualGrad_def, margOp_eq_pairToVec, pairToVec_sub]

private lemma aam_lagrangian_eq_regObj_sub_inner (C : Matrix ι κ ℝ) (γ : ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (X : Matrix ι κ ℝ) (lam : ι → ℝ) (mu : κ → ℝ) :
    lagrangian C γ a b X lam mu =
      regObj C γ X - ⟪pairToVec a b - margOp X, pairToVec lam mu⟫ := by
  rw [lagrangian_def, margOp_eq_pairToVec, pairToVec_sub, inner_pairToVec]
  have h1 : ∑ i, lam i * ((∑ j, X i j) - a i) = -∑ i, (a i - ∑ j, X i j) * lam i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ j, mu j * ((∑ i, X i j) - b j) = -∑ j, (b j - ∑ i, X i j) * mu j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  ring

private lemma aam_negDualFun_sub_inner_negDualGrad_self (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    negDualFun C γ a b x - ⟪negDualGrad C γ a b x, x⟫ =
      -regObj C γ (primalFromDual C γ (vecLam x) (vecMu x)) := by
  rw [negDualFun_def, ← lagrangian_primalFromDual C hγ a b (vecLam x) (vecMu x),
    aam_lagrangian_eq_regObj_sub_inner, pairToVec_vecLam_vecMu,
    aam_negDualGrad_eq_pairToVec_sub_margOp]
  ring

private lemma aam_regObj_convex_comb (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (X Y : Matrix ι κ ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    regObj C γ (u • X + v • Y) ≤ u * regObj C γ X + v * regObj C γ Y := by
  have hsc := (strongConvexOn_regObj C γ).2 (Set.mem_univ X) (Set.mem_univ Y) hu hv huv
  dsimp only [smul_eq_mul] at hsc
  have hnn : 0 ≤ γ / 2 * u * v * ‖X - Y‖ ^ 2 := by positivity
  linarith

private lemma aam_lyapunov_step [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {s : AamState ι κ} (hsL : 0 < s.L) (hsb : 0 ≤ s.beta)
    (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    let s' := aamStep C γ a b s
    s'.beta * (regObj C γ s'.X - dualObj C γ a b (vecLam s'.v) (vecMu s'.v)) +
        (1 / 2 : ℝ) * ‖s'.z - v‖ ^ 2 -
      s'.beta * ⟪pairToVec a b - margOp s'.X, v⟫ ≤
    s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) +
        (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2 -
      s.beta * ⟪pairToVec a b - margOp s.X, v⟫ := by
  set L' := apdagdTrialL s.L (aamBacktrackIdx C γ a b s)
  set α := apdagdAlpha L' s.beta
  set β' := apdagdBetaNext L' s.beta
  set x := apdagdTrialX s.beta s.v s.z L'
  set g := negDualGrad C γ a b
  set ψ := negDualFun C γ a b
  set Y := primalFromDual C γ (vecLam x) (vecMu x)
  set s' := aamStep C γ a b s
  have hL'_eq : s'.L = L' := rfl
  have hL' : 0 < L' := hL'_eq ▸ aamStep_L_pos C γ a b hsL
  have hα : 0 < α := aamAlpha_pos hL' hsb
  have hβ' : 0 < β' := aamBetaNext_pos hL' hsb
  have hβ'_eq : β' = s.beta + α := apdagdBetaNext_def L' s.beta
  have hLα2 : L' * α ^ 2 = β' := mul_sq_aamAlpha hL' hsb
  have hs'_beta : s'.beta = β' := rfl
  have hs'_z : s'.z = s.z - α • g x := rfl
  have hs'_X : s'.X = s.X + (α / β') • (Y - s.X) := rfl
  have hdesc : ψ s'.v ≤ ψ x - (1 / (2 * L')) * ‖g x‖ ^ 2 := by
    have hraw := aamStep_descent C hγ ha hb hsL
    dsimp only at hraw
    rwa [hL'_eq] at hraw
  have hβ'_desc : β' * ψ s'.v ≤ β' * ψ x + α * ⟪g x, s'.z - s.z⟫ + (1 / 2) * ‖s'.z - s.z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdesc hβ'.le
    have hgz : s'.z - s.z = -(α • g x) := by rw [hs'_z]; abel
    have hinner_g : α * ⟪g x, s'.z - s.z⟫ = -α ^ 2 * ‖g x‖ ^ 2 := by
      rw [hgz, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hnorm_g : (1 / 2 : ℝ) * ‖s'.z - s.z‖ ^ 2 = (α ^ 2 / 2) * ‖g x‖ ^ 2 := by
      rw [hgz, norm_neg, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
      ring
    have hβ_term : β' * ((1 / (2 * L')) * ‖g x‖ ^ 2) = (α ^ 2 / 2) * ‖g x‖ ^ 2 := by
      rw [← hLα2]
      field_simp [hL'.ne']
    linarith
  have hconv_v : ψ x + ⟪g x, s.v - x⟫ ≤ ψ s.v :=
    ConvexOn.add_inner_le_of_hasFDerivAt (convexOn_negDualFun hγ a b)
      ((hasLipschitzGrad_negDualFun (C := C) hγ a b).hasFDerivAt x) s.v
  have hself : ψ x - ⟪g x, x⟫ = -regObj C γ Y :=
    aam_negDualFun_sub_inner_negDualGrad_self C hγ a b x
  have hlin_x : β' • x - s.beta • s.v = α • s.z := by
    have hx_eq : x = s.v + (α / β') • (s.z - s.v) := apdagdTrialX_def s.beta s.v s.z L'
    rw [hx_eq]
    have hc : β' * (α / β') = α := mul_div_cancel₀ _ hβ'.ne'
    calc β' • (s.v + (α / β') • (s.z - s.v)) - s.beta • s.v
        = (β' - s.beta) • s.v + (β' * (α / β')) • (s.z - s.v) := by module
      _ = α • s.v + α • (s.z - s.v) := by rw [show β' - s.beta = α by linarith [hβ'_eq], hc]
      _ = α • s.z := by module
  have hβ'_x : β' * ψ x ≤ s.beta * ψ s.v - α * regObj C γ Y + α * ⟪g x, s.z⟫ := by
    have hbv : s.beta * ψ x ≤ s.beta * ψ s.v - s.beta * ⟪g x, s.v - x⟫ := by
      linarith [mul_le_mul_of_nonneg_left hconv_v hsb]
    have hax : α * ψ x = -α * regObj C γ Y + α * ⟪g x, x⟫ := by linear_combination α * hself
    have hin : -s.beta * ⟪g x, s.v - x⟫ + α * ⟪g x, x⟫ = α * ⟪g x, s.z⟫ := by
      have hl : ⟪g x, β' • x - s.beta • s.v⟫ = β' * ⟪g x, x⟫ - s.beta * ⟪g x, s.v⟫ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have hr : ⟪g x, β' • x - s.beta • s.v⟫ = α * ⟪g x, s.z⟫ := by
        rw [hlin_x, real_inner_smul_right]
      have hsub : ⟪g x, s.v - x⟫ = ⟪g x, s.v⟫ - ⟪g x, x⟫ := inner_sub_right _ _ _
      have hcoef : β' * ⟪g x, x⟫ - s.beta * ⟪g x, s.v⟫ =
          -s.beta * (⟪g x, s.v⟫ - ⟪g x, x⟫) + α * ⟪g x, x⟫ := by
        rw [hβ'_eq]; ring
      rw [hsub]
      linarith
    linarith [show β' * ψ x = s.beta * ψ x + α * ψ x by rw [hβ'_eq]; ring]
  have hz_id : α * ⟪g x, s'.z⟫ + (1 / 2 : ℝ) * ‖s'.z - s.z‖ ^ 2 =
      (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2 - (1 / 2 : ℝ) * ‖s'.z - v‖ ^ 2 + α * ⟪g x, v⟫ := by
    have h3 : ‖s.z - v‖ ^ 2 = ‖s.z - s'.z‖ ^ 2 + 2 * ⟪s.z - s'.z, s'.z - v⟫ + ‖s'.z - v‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (s.z - s'.z) (s'.z - v)
    have hgz : s.z - s'.z = α • g x := by rw [hs'_z]; abel
    have hnorm_eq : ‖s'.z - s.z‖ = ‖s.z - s'.z‖ := norm_sub_rev s'.z s.z
    rw [hgz, real_inner_smul_left, inner_sub_right] at h3
    rw [hnorm_eq, hgz]
    linarith
  have hX_conv : β' * regObj C γ s'.X ≤ s.beta * regObj C γ s.X + α * regObj C γ Y := by
    have hX_comb : s'.X = (s.beta / β') • s.X + (α / β') • Y := by
      rw [hs'_X, hβ'_eq]
      exact aam_matrix_convex_step_eq (by linarith) s.X Y
    have hcv := aam_regObj_convex_comb C hγ.le s.X Y
      (div_nonneg hsb hβ'.le) (div_nonneg hα.le hβ'.le)
      (by rw [← add_div, ← hβ'_eq, div_self hβ'.ne'])
    rw [← hX_comb] at hcv
    have hmul := mul_le_mul_of_nonneg_left hcv hβ'.le
    have hb1 : β' * (s.beta / β' * regObj C γ s.X) = s.beta * regObj C γ s.X := by
      field_simp [hβ'.ne']
    have ha1 : β' * (α / β' * regObj C γ Y) = α * regObj C γ Y := by
      field_simp [hβ'.ne']
    linarith
  have hmarg : β' * ⟪pairToVec a b - margOp s'.X, v⟫ =
      s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + α * ⟪g x, v⟫ := by
    have hgx : g x = pairToVec a b - margOp Y := aam_negDualGrad_eq_pairToVec_sub_margOp C γ a b x
    have hc : β' * (α / β') = α := mul_div_cancel₀ _ hβ'.ne'
    have hlin : β' • (pairToVec a b - margOp s'.X) =
        s.beta • (pairToVec a b - margOp s.X) + α • (pairToVec a b - margOp Y) := by
      rw [hs'_X, map_add, map_smul, map_sub]
      calc β' • (pairToVec a b - (margOp s.X + (α / β') • (margOp Y - margOp s.X)))
          = β' • (pairToVec a b - margOp s.X) - (β' * (α / β')) • (margOp Y - margOp s.X) := by
            module
        _ = (s.beta + α) • (pairToVec a b - margOp s.X) - α • (margOp Y - margOp s.X) := by
            rw [hβ'_eq, mul_div_cancel₀ _ (show s.beta + α ≠ 0 by linarith)]
        _ = s.beta • (pairToVec a b - margOp s.X) + α • (pairToVec a b - margOp Y) := by module
    calc β' * ⟪pairToVec a b - margOp s'.X, v⟫
        = ⟪β' • (pairToVec a b - margOp s'.X), v⟫ := (real_inner_smul_left _ _ _).symm
      _ = ⟪s.beta • (pairToVec a b - margOp s.X) + α • (pairToVec a b - margOp Y), v⟫ := by
          rw [hlin]
      _ = s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + α * ⟪g x, v⟫ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hgx]
  have hψs' : ψ s'.v = -dualObj C γ a b (vecLam s'.v) (vecMu s'.v) := negDualFun_def C γ a b s'.v
  have hψs : ψ s.v = -dualObj C γ a b (vecLam s.v) (vecMu s.v) := negDualFun_def C γ a b s.v
  have hcomb : β' * ψ s'.v ≤
      s.beta * ψ s.v - α * regObj C γ Y +
        ((1 / 2 : ℝ) * ‖s.z - v‖ ^ 2 - (1 / 2 : ℝ) * ‖s'.z - v‖ ^ 2 + α * ⟪g x, v⟫) := by
    have hstep1 : α * ⟪g x, s.z⟫ + α * ⟪g x, s'.z - s.z⟫ = α * ⟪g x, s'.z⟫ := by
      rw [inner_sub_right]; ring
    linarith
  dsimp only
  rw [hs'_beta]
  have h1 : β' * (regObj C γ s'.X - dualObj C γ a b (vecLam s'.v) (vecMu s'.v)) =
      β' * regObj C γ s'.X + β' * ψ s'.v := by
    rw [hψs']; ring
  have h2 : s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) =
      s.beta * regObj C γ s.X + s.beta * ψ s.v := by
    rw [hψs]; ring
  linarith

/-- Scaled master Lyapunov invariant holding for every `k : ℕ` (including `k = 0`). -/
theorem aam_lyapunov_scaled [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (v : EuclideanSpace ℝ (ι ⊕ κ)) (k : ℕ) :
    let s := aamIter C γ a b L₀ k
    s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) +
        (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2 ≤
      s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  induction k with
  | zero =>
    simp [aamIter_zero]
  | succ k ih =>
    have hstep := aam_lyapunov_step C hγ ha hb
      (aamIter_L_pos C γ a b hL₀ k) (aamIter_beta_nonneg C γ a b hL₀ k) v
    change (aamIter C γ a b L₀ (k + 1)).beta *
        (regObj C γ (aamIter C γ a b L₀ (k + 1)).X -
          dualObj C γ a b (vecLam (aamIter C γ a b L₀ (k + 1)).v)
            (vecMu (aamIter C γ a b L₀ (k + 1)).v)) +
        (1 / 2 : ℝ) * ‖(aamIter C γ a b L₀ (k + 1)).z - v‖ ^ 2 ≤
      (aamIter C γ a b L₀ (k + 1)).beta *
        ⟪pairToVec a b - margOp (aamIter C γ a b L₀ (k + 1)).X, v⟫ +
        (1 / 2 : ℝ) * ‖v‖ ^ 2
    rw [aamIter_succ]
    linarith

/-- **Master Lyapunov invariant** for repaired Algorithm 5 (for every `k ≥ 1` and every test
vector `v : EuclideanSpace ℝ (ι ⊕ κ)`):
`regObj C γ X_k - dualObj C γ a b (vecLam v_k) (vecMu v_k) + (1 / (2 * β_k)) * ‖z_k - v‖^2 ≤`
`⟪pairToVec a b - margOp X_k, v⟫ + (1 / (2 * β_k)) * ‖v‖^2`. -/
theorem aam_lyapunov_invariant [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {L₀ : ℝ} (hL₀ : 0 < L₀) {k : ℕ} (hk : 1 ≤ k) (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    let s := aamIter C γ a b L₀ k
    regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) +
        (1 / (2 * s.beta)) * ‖s.z - v‖ ^ 2 ≤
      ⟪pairToVec a b - margOp s.X, v⟫ + (1 / (2 * s.beta)) * ‖v‖ ^ 2 := by
  set s := aamIter C γ a b L₀ k
  have hβ : 0 < s.beta := aamIter_beta_pos C γ a b hL₀ hk
  have hsc := aam_lyapunov_scaled C hγ ha hb hL₀ v k
  have hdiv : (s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) +
      (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2) / s.beta ≤
      (s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + (1 / 2 : ℝ) * ‖v‖ ^ 2) / s.beta :=
    div_le_div_of_nonneg_right hsc hβ.le
  have hl : (s.beta * (regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v)) +
      (1 / 2 : ℝ) * ‖s.z - v‖ ^ 2) / s.beta =
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) +
        (1 / (2 * s.beta)) * ‖s.z - v‖ ^ 2 := by
    field_simp [hβ.ne']
  have hr : (s.beta * ⟪pairToVec a b - margOp s.X, v⟫ + (1 / 2 : ℝ) * ‖v‖ ^ 2) / s.beta =
      ⟪pairToVec a b - margOp s.X, v⟫ + (1 / (2 * s.beta)) * ‖v‖ ^ 2 := by
    field_simp [hβ.ne']
  rwa [hl, hr] at hdiv

/-- Quadratic weight growth whenever every iterate `L_m ≤ M` (`M > 0`):
`k^2 / (4 * M) ≤ β_k`. -/
theorem aam_beta_ge_of_L_le (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {L₀ M : ℝ} (hL₀ : 0 < L₀) (hM : 0 < M)
    (hbound : ∀ m : ℕ, (aamIter C γ a b L₀ m).L ≤ M) (k : ℕ) :
    (k : ℝ) ^ 2 / (4 * M) ≤ (aamIter C γ a b L₀ k).beta := by
  induction k with
  | zero => simp [aamIter_zero]
  | succ k ih =>
    set sk := aamIter C γ a b L₀ k
    set L' := (aamIter C γ a b L₀ (k + 1)).L
    have hL'pos : 0 < L' := aamIter_L_pos C γ a b hL₀ (k + 1)
    have hL'le : L' ≤ M := hbound (k + 1)
    have hbk : 0 ≤ sk.beta := aamIter_beta_nonneg C γ a b hL₀ k
    have hβ_eq : (aamIter C γ a b L₀ (k + 1)).beta = sk.beta + apdagdAlpha L' sk.beta := by
      dsimp only [sk, L']
      rw [aamIter_succ, aamStep_def, aamTrialStep_def, apdagdBetaNext_def]
    have hsq : (L' * (k : ℝ) / M) ^ 2 ≤ 1 + 4 * L' * sk.beta := by
      have hratio : L' / M ≤ 1 := (div_le_one hM).2 hL'le
      have hratio_sq : (L' / M) ^ 2 ≤ L' / M := by nlinarith [div_nonneg hL'pos.le hM.le]
      have h4 : (L' / M) * (k : ℝ) ^ 2 ≤ 4 * L' * sk.beta := by
        have hmul := mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL'pos.le)
        have hrew1 : 4 * L' * ((k : ℝ) ^ 2 / (4 * M)) = (L' / M) * (k : ℝ) ^ 2 := by
          field_simp [hM.ne']
        linarith
      calc (L' * (k : ℝ) / M) ^ 2
          = (L' / M) ^ 2 * (k : ℝ) ^ 2 := by ring
        _ ≤ (L' / M) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hratio_sq (sq_nonneg _)
        _ ≤ 4 * L' * sk.beta := h4
        _ ≤ 1 + 4 * L' * sk.beta := by linarith
    have hsqrt : L' * (k : ℝ) / M ≤ Real.sqrt (1 + 4 * L' * sk.beta) :=
      Real.le_sqrt_of_sq_le hsq
    have hα_ge : ((k : ℝ) + 1) / (2 * M) ≤ apdagdAlpha L' sk.beta := by
      rw [apdagdAlpha_def]
      have h1 : 1 / (2 * M) ≤ 1 / (2 * L') :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : (1 + L' * (k : ℝ) / M) / (2 * L') = 1 / (2 * L') + (k : ℝ) / (2 * M) := by
        field_simp [hL'pos.ne', hM.ne']
      have h3 : (1 + L' * (k : ℝ) / M) / (2 * L') ≤
          (1 + Real.sqrt (1 + 4 * L' * sk.beta)) / (2 * L') :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith [show ((k : ℝ) + 1) / (2 * M) = 1 / (2 * M) + (k : ℝ) / (2 * M) by ring]
    rw [hβ_eq, Nat.cast_add, Nat.cast_one]
    have hquad : ((k : ℝ) + 1) ^ 2 / (4 * M) ≤ (k : ℝ) ^ 2 / (4 * M) + ((k : ℝ) + 1) / (2 * M) := by
      have hdiff : ((k : ℝ) ^ 2 / (4 * M) + ((k : ℝ) + 1) / (2 * M)) - ((k : ℝ) + 1) ^ 2 / (4 * M) =
          1 / (4 * M) := by field_simp [hM.ne']; ring
      linarith [show (0 : ℝ) ≤ 1 / (4 * M) by positivity]
    linarith

/-- Quadratic weight growth under `0 < L₀ ≤ 4 * (card ι + card κ) / γ`:
`γ * k^2 / (16 * (card ι + card κ)) ≤ β_k`. -/
theorem aam_beta_ge (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 4 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)) (k : ℕ) :
    γ * (k : ℝ) ^ 2 / (16 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)) ≤
      (aamIter C γ a b L₀ k).beta := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  set M : ℝ := 4 * (N / γ)
  have hM : 0 < M := by positivity
  have hbound : ∀ m, (aamIter C γ a b L₀ m).L ≤ M := fun m ↦
    (aamIter_L_le C hγ ha.nonneg hb.nonneg hL₀ m).trans (max_le hL₀_le le_rfl)
  have hge := aam_beta_ge_of_L_le C γ a b hL₀ hM hbound k
  have heq : (k : ℝ) ^ 2 / (4 * M) = γ * (k : ℝ) ^ 2 / (16 * N) := by
    dsimp [M]; field_simp [hγ.ne', hN.ne']; ring
  rwa [heq] at hge

/-- **Theorem 3.5 (`main.tex:429-434`, Theorem 3 of Guminov et al. 2021 for `b = 2`)**: under
`0 < L₀ ≤ 4 * (n + m) / γ` and an optimal dual pair `(lamStar, muStar)` with
`‖pairToVec lamStar muStar‖ ≤ R_2`, repaired Algorithm 5 satisfies all three `O(1/k^2)` /
`O(1/k)` primal-dual convergence bounds for `k ≥ 1`. -/
theorem aam_convergence (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 4 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ))
    {lamStar : ι → ℝ} {muStar : κ → ℝ} {R_2 : ℝ}
    (hopt : primalFromDual C γ lamStar muStar = regOptPlan C γ a b)
    (hR2 : ‖pairToVec lamStar muStar‖ ≤ R_2) {k : ℕ} (hk : 1 ≤ k) :
    let s := aamIter C γ a b L₀ k
    let N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    regObj C γ s.X - regObj C γ (regOptPlan C γ a b) ≤
        regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ∧
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤ 0 ∧
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤
        32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      |regObj C γ s.X - regObj C γ (regOptPlan C γ a b)| ≤
        32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      ‖margOp s.X - pairToVec a b‖ ≤ 32 * N * R_2 / (γ * (k : ℝ) ^ 2) ∧
      ‖s.X - regOptPlan C γ a b‖ ≤ 12 * Real.sqrt N * R_2 / (γ * (k : ℝ)) := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  set s := aamIter C γ a b L₀ k
  set XStar := regOptPlan C γ a b
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  set r : EuclideanSpace ℝ (ι ⊕ κ) := pairToVec a b - margOp s.X
  set vStar : EuclideanSpace ℝ (ι ⊕ κ) := pairToVec lamStar muStar
  have hN : 0 < N := by positivity
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hR2_nonneg : 0 ≤ R_2 := (norm_nonneg _).trans hR2
  have hX_nn : ∀ i j, 0 ≤ s.X i j := aamIter_X_nonneg C hγ a b hL₀ k
  have hXStar_mem : XStar ∈ Matrix.transportPolytope a b :=
    regOptPlan_mem_transportPolytope C hγ ha hb
  have hβ_pos : 0 < s.beta := aamIter_beta_pos C γ a b hL₀ hk
  have hβ_ge : γ * (k : ℝ) ^ 2 / (16 * N) ≤ s.beta :=
    aam_beta_ge C hγ ha hb hL₀ hL₀_le k
  have hinv_β : 1 / s.beta ≤ 16 * N / (γ * (k : ℝ) ^ 2) := by
    rw [one_div_le hβ_pos (by positivity)]
    have hdiv : 1 / (16 * N / (γ * (k : ℝ) ^ 2)) = γ * (k : ℝ) ^ 2 / (16 * N) := by
      field_simp [hγ.ne', hN.ne', hk0.ne']
    linarith [hβ_ge, hdiv]
  have hdualStar : dualObj C γ a b lamStar muStar = regObj C γ XStar := by
    rw [← lagrangian_primalFromDual C hγ a b lamStar muStar, hopt,
      lagrangian_eq_regObj_of_hasMarginals C γ (Matrix.mem_transportPolytope.1 hXStar_mem).2]
  have hdual_le_Star : dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤ regObj C γ XStar :=
    weak_duality C hγ a b hXStar_mem (vecLam s.v) (vecMu s.v)
  have h1 : regObj C γ s.X - regObj C γ XStar ≤
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) := by
    linarith [hdual_le_Star]
  have hly_eval : ∀ w : EuclideanSpace ℝ (ι ⊕ κ),
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) +
          (1 / (2 * s.beta)) * ‖s.z - w‖ ^ 2 ≤
        ⟪r, w⟫ + (1 / (2 * s.beta)) * ‖w‖ ^ 2 :=
    fun w ↦ aam_lyapunov_invariant C hγ ha.nonneg hb.nonneg hL₀ hk w
  have hlyap0 := hly_eval 0
  simp only [sub_zero, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hlyap0
  have hz0 : 0 ≤ (1 / (2 * s.beta)) * ‖s.z‖ ^ 2 := by positivity
  have h2 : regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤ 0 := by
    linarith [hlyap0, hz0]
  have h3 : regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤
      32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) :=
    h2.trans (by positivity)
  have hgap_norm : (γ / 2) * ‖s.X - XStar‖ ^ 2 ≤
      regObj C γ s.X - ⟪r, vStar⟫ - regObj C γ XStar := by
    have h := half_mul_norm_sq_sub_regOptPlan_le_of_dual C hγ a b hX_nn lamStar muStar hopt
    have hlag : lagrangian C γ a b s.X lamStar muStar = regObj C γ s.X - ⟪r, vStar⟫ :=
      aam_lagrangian_eq_regObj_sub_inner C γ a b s.X lamStar muStar
    linarith [h, hlag, hdualStar]
  have hgap_nonneg : 0 ≤ regObj C γ s.X - ⟪r, vStar⟫ - regObj C γ XStar :=
    le_trans (by positivity) hgap_norm
  have hlyap_star : regObj C γ s.X - regObj C γ XStar ≤
      ⟪r, vStar⟫ + (1 / (2 * s.beta)) * R_2 ^ 2 := by
    have hly := hly_eval vStar
    have hzStar : 0 ≤ (1 / (2 * s.beta)) * ‖s.z - vStar‖ ^ 2 := by positivity
    have hR2sq : (1 / (2 * s.beta)) * ‖vStar‖ ^ 2 ≤ (1 / (2 * s.beta)) * R_2 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR2 2) (by positivity)
    linarith [hly, hzStar, hR2sq, h1]
  have habs_inner : |⟪r, vStar⟫| ≤ R_2 * ‖r‖ :=
    (abs_real_inner_le_norm r vStar).trans
      ((mul_le_mul_of_nonneg_left hR2 (norm_nonneg r)).trans (mul_comm ‖r‖ R_2).le)
  have hr_zero_of_R2_zero : R_2 = 0 → ‖r‖ = 0 := by
    intro hR20
    have hvStar0 : vStar = 0 := norm_le_zero_iff.1 (hR20 ▸ hR2)
    have hinner0 : ⟪r, vStar⟫ = 0 := by rw [hvStar0, inner_zero_right]
    have hlow : 0 ≤ regObj C γ s.X - regObj C γ XStar := by linarith [hgap_nonneg, hinner0]
    have hhigh : regObj C γ s.X - regObj C γ XStar ≤ 0 := by
      have h0 : (1 / (2 * s.beta)) * R_2 ^ 2 = 0 := by rw [hR20]; ring
      linarith [hlyap_star, hinner0, h0]
    have hXeq : s.X = XStar := by
      have hsq_le : (γ / 2) * ‖s.X - XStar‖ ^ 2 ≤ 0 := by
        linarith [hgap_norm, hinner0, hlow, hhigh]
      have hnorm0 : ‖s.X - XStar‖ ^ 2 ≤ 0 := by
        nlinarith [half_pos hγ, sq_nonneg ‖s.X - XStar‖]
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (sq_eq_zero_iff.1
        (le_antisymm hnorm0 (sq_nonneg _))).le)
    have hmargX : margOp XStar = pairToVec a b := by
      have hm := (Matrix.hasMarginals_def XStar a b).1
        (Matrix.mem_transportPolytope.1 hXStar_mem).2
      rw [margOp_eq_pairToVec]
      congr 1 <;> ext _ <;> simp [hm.1, hm.2]
    have hr0 : r = 0 := by
      dsimp [r]
      rw [hXeq, hmargX, sub_self]
    rw [hr0, norm_zero]
  have hRr_le_all : R_2 * ‖r‖ ≤ (1 / s.beta) * (2 * R_2 ^ 2) := by
    by_cases hr0 : ‖r‖ = 0
    · rw [hr0, mul_zero]; positivity
    · have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm hr0)
      set vShift : EuclideanSpace ℝ (ι ⊕ κ) := vStar - (R_2 / ‖r‖) • r
      have hvShift_norm : ‖vShift‖ ≤ 2 * R_2 := by
        calc ‖vStar - (R_2 / ‖r‖) • r‖
            ≤ ‖vStar‖ + ‖(R_2 / ‖r‖) • r‖ := norm_sub_le _ _
          _ = ‖vStar‖ + R_2 := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr0]
          _ ≤ R_2 + R_2 := add_le_add_left hR2 R_2
          _ = 2 * R_2 := by ring
      have hly_sh := hly_eval vShift
      have hz_sh : 0 ≤ (1 / (2 * s.beta)) * ‖s.z - vShift‖ ^ 2 := by positivity
      have hin_sh : ⟪r, vShift⟫ = ⟪r, vStar⟫ - R_2 * ‖r‖ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have : (R_2 / ‖r‖) * ‖r‖ ^ 2 = R_2 * ‖r‖ := by field_simp [hr0]
        linarith
      have hnorm_sh_sq : ‖vShift‖ ^ 2 ≤ 4 * R_2 ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hvShift_norm 2
        linarith [show (2 * R_2) ^ 2 = 4 * R_2 ^ 2 by ring]
      have h4R2 : (1 / (2 * s.beta)) * ‖vShift‖ ^ 2 ≤ (1 / (2 * s.beta)) * (4 * R_2 ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sh_sq (by positivity)
      have hRr_le : R_2 * ‖r‖ ≤ (1 / (2 * s.beta)) * (4 * R_2 ^ 2) := by
        have hstepA : regObj C γ s.X - regObj C γ XStar ≤
            ⟪r, vStar⟫ - R_2 * ‖r‖ + (1 / (2 * s.beta)) * (4 * R_2 ^ 2) := by
          linarith [hly_sh, hz_sh, hin_sh, h4R2, h1]
        linarith [hstepA, hgap_nonneg]
      calc R_2 * ‖r‖
          ≤ (1 / (2 * s.beta)) * (4 * R_2 ^ 2) := hRr_le
        _ = (1 / s.beta) * (2 * R_2 ^ 2) := by ring
  have h4 : |regObj C γ s.X - regObj C γ XStar| ≤ 32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) := by
    have h_lower : -(regObj C γ s.X - regObj C γ XStar) ≤
        32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) := by
      have h1' : -⟪r, vStar⟫ ≤ R_2 * ‖r‖ := by linarith [(abs_le.1 habs_inner).1]
      calc -(regObj C γ s.X - regObj C γ XStar)
          ≤ -⟪r, vStar⟫ := by linarith [hgap_nonneg]
        _ ≤ R_2 * ‖r‖ := h1'
        _ ≤ (1 / s.beta) * (2 * R_2 ^ 2) := hRr_le_all
        _ ≤ (16 * N / (γ * (k : ℝ) ^ 2)) * (2 * R_2 ^ 2) := by gcongr
        _ = 32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) := by ring
    have h_upper : regObj C γ s.X - regObj C γ XStar ≤
        32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) :=
      (by linarith [h1, h2] : regObj C γ s.X - regObj C γ XStar ≤ 0).trans (by positivity)
    exact abs_le.2 ⟨by linarith [h_lower], h_upper⟩
  have hmarg_norm : ‖margOp s.X - pairToVec a b‖ ≤ 32 * N * R_2 / (γ * (k : ℝ) ^ 2) := by
    have hrev : ‖margOp s.X - pairToVec a b‖ = ‖r‖ := norm_sub_rev _ _
    rw [hrev]
    by_cases hr0 : ‖r‖ = 0
    · rw [hr0]; positivity
    · have hR2_pos : 0 < R_2 :=
        lt_of_le_of_ne hR2_nonneg fun h0 ↦ hr0 (hr_zero_of_R2_zero h0.symm)
      have h3' : R_2 * ‖r‖ ≤ R_2 * (32 * N * R_2 / (γ * (k : ℝ) ^ 2)) := by
        calc R_2 * ‖r‖
            ≤ (1 / s.beta) * (2 * R_2 ^ 2) := hRr_le_all
          _ ≤ (16 * N / (γ * (k : ℝ) ^ 2)) * (2 * R_2 ^ 2) := by gcongr
          _ = R_2 * (32 * N * R_2 / (γ * (k : ℝ) ^ 2)) := by ring
      exact le_of_mul_le_mul_left h3' hR2_pos
  have h6 : ‖s.X - regOptPlan C γ a b‖ ≤ 12 * Real.sqrt N * R_2 / (γ * (k : ℝ)) := by
    have hsq_bd : ‖s.X - XStar‖ ^ 2 ≤ (12 * Real.sqrt N * R_2 / (γ * (k : ℝ))) ^ 2 := by
      have hly := hly_eval vStar
      have hzStar : 0 ≤ (1 / (2 * s.beta)) * ‖s.z - vStar‖ ^ 2 := by positivity
      have hR2sq : (1 / (2 * s.beta)) * ‖vStar‖ ^ 2 ≤ (1 / (2 * s.beta)) * R_2 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR2 2) (by positivity)
      have hgap_le : regObj C γ s.X - ⟪r, vStar⟫ - regObj C γ XStar ≤
          (8 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2 := by
        calc regObj C γ s.X - ⟪r, vStar⟫ - regObj C γ XStar
            ≤ (1 / (2 * s.beta)) * R_2 ^ 2 := by linarith [hly, hzStar, hR2sq, h1]
          _ = (1 / 2) * (1 / s.beta) * R_2 ^ 2 := by ring
          _ ≤ (1 / 2) * (16 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2 := by gcongr
          _ = (8 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2 := by ring
      have hmul2 : ‖s.X - XStar‖ ^ 2 ≤ (2 / γ) * ((8 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2) := by
        have h1' : (γ / 2) * ‖s.X - XStar‖ ^ 2 ≤ (8 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2 :=
          hgap_norm.trans hgap_le
        have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 2 / γ)
        have hcancel : (2 / γ) * ((γ / 2) * ‖s.X - XStar‖ ^ 2) = ‖s.X - XStar‖ ^ 2 := by
          field_simp [hγ.ne']
        linarith
      have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
      have hrhs : (12 * Real.sqrt N * R_2 / (γ * (k : ℝ))) ^ 2 =
          144 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) := by
        calc (12 * Real.sqrt N * R_2 / (γ * (k : ℝ))) ^ 2
            = 144 * (Real.sqrt N ^ 2) * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) := by ring
          _ = 144 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) := by rw [hsqN]
      have h2gam : (2 / γ) * ((8 * N / (γ * (k : ℝ) ^ 2)) * R_2 ^ 2) =
          16 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) := by
        field_simp [hγ.ne', hk0.ne']; ring
      rw [hrhs]
      have h16le144 : 16 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) ≤
          144 * N * R_2 ^ 2 / (γ ^ 2 * (k : ℝ) ^ 2) := by
        gcongr; norm_num
      exact hmul2.trans (h2gam ▸ h16le144)
    exact le_of_sq_le_sq hsq_bd (by positivity)
  exact ⟨h1, h2, h3, h4, hmarg_norm, h6⟩

/-- Specialization of Theorem 3.5 (`aam_convergence`) using `exists_optimal_dual_bounded`,
taking `R_2 = √(card ι + card κ) * (infNorm C + γ)` explicitly from `0 ≤ C` and `0 < γ`. -/
theorem aam_convergence_bounded {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 4 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ))
    {k : ℕ} (hk : 1 ≤ k) :
    let s := aamIter C γ a b L₀ k
    let N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    let R_2 : ℝ := Real.sqrt N * (infNorm C + γ)
    regObj C γ s.X - regObj C γ (regOptPlan C γ a b) ≤
        regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ∧
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤ 0 ∧
      regObj C γ s.X - dualObj C γ a b (vecLam s.v) (vecMu s.v) ≤
        32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      |regObj C γ s.X - regObj C γ (regOptPlan C γ a b)| ≤
        32 * N * R_2 ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      ‖margOp s.X - pairToVec a b‖ ≤ 32 * N * R_2 / (γ * (k : ℝ) ^ 2) ∧
      ‖s.X - regOptPlan C γ a b‖ ≤ 12 * Real.sqrt N * R_2 / (γ * (k : ℝ)) := by
  obtain ⟨lamStar, muStar, hopt, _, hlam, hmu, _⟩ :=
    exists_optimal_dual_bounded hC hγ ha hb
  have hM : 0 ≤ infNorm C + γ := add_nonneg (infNorm_nonneg C) hγ.le
  have hR2 : ‖pairToVec lamStar muStar‖ ≤
      Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + γ) :=
    norm_pairToVec_le_of_abs_le hM hlam hmu
  exact aam_convergence C hγ ha hb hL₀ hL₀_le hopt hR2 hk

end LyapunovAndTheorem5

/-! ### Algorithm 4 + Algorithm 5 and Theorem 3.6: `ε`-optimal feasible transport via PDAAM -/

section Algorithm4AndTheorem6

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Algorithm 4 with Algorithm 5**:
runs repaired Algorithm 5 with regularisation parameter `γ = eps / 3` for `K` iterations and
rounds the resulting primal matrix onto `Matrix.transportPolytope a b` via `roundPlan`. -/
def approxOTAam (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ eps : ℝ) (K : ℕ) : Matrix ι κ ℝ :=
  roundPlan (aamPlan C (eps / 3) a b L₀ K) a b

theorem approxOT_aam_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (L₀ eps : ℝ) (K : ℕ) :
    approxOTAam C a b L₀ eps K = roundPlan (aamPlan C (eps / 3) a b L₀ K) a b := by
  unfold approxOTAam; rfl

/-- Feasibility of Algorithm 4 (`approxOTAam C a b L₀ eps K ∈ Matrix.transportPolytope a b`)
whenever `0 < eps`, `0 < L₀`, and `(a, b)` are probability simplex vectors. -/
theorem approxOT_aam_mem_transportPolytope (C : Matrix ι κ ℝ) (L₀ : ℝ) {eps : ℝ}
    (heps : 0 < eps) (hL₀ : 0 < L₀) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) (K : ℕ) :
    approxOTAam C a b L₀ eps K ∈ Matrix.transportPolytope a b := by
  rw [approxOT_aam_def]
  exact roundPlan_mem_transportPolytope (aamPlan_nonneg C (by linarith) a b hL₀ K) ha hb

/-- **Theorem 3.6 (`main.tex:471-476`)**: for `0 ≤ C`, `0 < eps`, simplex marginals `(a, b)`,
initial smoothness `0 < L₀ ≤ 4 * (card ι + card κ) / (eps / 3)`, and
`24 * (card ι + card κ) * (infNorm C + eps) / eps ≤ K`, Algorithm 4 with Algorithm 5 returns an
`eps`-optimal feasible transport plan `IsEpsOTOptimal C a b eps (approxOTAam C a b L₀ eps K)`. -/
theorem isEpsOTOptimal_approxOT_aam {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ eps : ℝ} (heps : 0 < eps) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 4 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / (eps / 3)))
    {K : ℕ}
    (hK : 24 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (infNorm C + eps) / eps ≤ (K : ℝ)) :
    IsEpsOTOptimal C a b eps (approxOTAam C a b L₀ eps K) := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  have hγ : 0 < eps / 3 := by linarith
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card κ := Fintype.card_pos
    have h12 : (2 : ℝ) ≤ ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ Fintype.card ι + Fintype.card κ)
    exact h12
  have hN : 0 < N := by linarith
  have hK1 : 1 ≤ K := by
    have hK_ge : (48 : ℝ) ≤ (K : ℝ) := by
      have hfrac : 1 ≤ (infNorm C + eps) / eps := by
        rw [one_le_div heps]
        linarith [infNorm_nonneg C]
      calc (48 : ℝ) = 24 * 2 * 1 := by norm_num
        _ ≤ 24 * N * ((infNorm C + eps) / eps) := by gcongr
        _ = 24 * N * (infNorm C + eps) / eps := by ring
        _ ≤ (K : ℝ) := hK
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (K : ℝ))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK1
  refine isEpsOTOptimal_iff.2 ⟨approxOT_aam_mem_transportPolytope C L₀ heps hL₀ ha hb K, ?_⟩
  intro XStar hXStar
  set XK := aamPlan C (eps / 3) a b L₀ K
  have hXK_nn : ∀ i j, 0 ≤ XK i j := aamPlan_nonneg C hγ a b hL₀ K
  have hconv := aam_convergence_bounded hC hγ ha hb hL₀ hL₀_le hK1
  have hreg_le_dual : regObj C (eps / 3) XK ≤
      dualObj C (eps / 3) a b
        (vecLam (aamIter C (eps / 3) a b L₀ K).v)
        (vecMu (aamIter C (eps / 3) a b L₀ K).v) := by
    have h21 : regObj C (eps / 3) XK -
        dualObj C (eps / 3) a b
          (vecLam (aamIter C (eps / 3) a b L₀ K).v)
          (vecMu (aamIter C (eps / 3) a b L₀ K).v) ≤ 0 :=
      hconv.2.1
    linarith
  have hdual_le_opt :
      dualObj C (eps / 3) a b
          (vecLam (aamIter C (eps / 3) a b L₀ K).v)
          (vecMu (aamIter C (eps / 3) a b L₀ K).v) ≤
        regObj C (eps / 3) (regOptPlan C (eps / 3) a b) :=
    weak_duality C hγ a b (regOptPlan_mem_transportPolytope C hγ ha hb) _ _
  have hXK_cost_le : otCost C XK ≤ regObj C (eps / 3) XK := by
    rw [regObj_def]
    have hnn : 0 ≤ (eps / 3 / 2) * ∑ i, ∑ j, (XK i j) ^ 2 :=
      mul_nonneg (half_pos hγ).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hopt_reg_gap : regObj C (eps / 3) (regOptPlan C (eps / 3) a b) - otCost C XStar ≤
      eps / 3 := by
    rw [regObj_def]
    have hcost := otCost_regOptPlan_sub_le C hγ ha hb hXStar
    have hsq : ∑ i, ∑ j, (regOptPlan C (eps / 3) a b i j) ^ 2 ≤ 1 :=
      sum_sq_le_one_of_mem_transportPolytope ha (regOptPlan_mem_transportPolytope C hγ ha hb)
    have hterm : (eps / 3 / 2) * ∑ i, ∑ j, (regOptPlan C (eps / 3) a b i j) ^ 2 ≤
        (eps / 3) / 2 :=
      mul_le_of_le_one_right (half_pos hγ).le hsq
    linarith
  have hround_err : otCost C (approxOTAam C a b L₀ eps K) - otCost C XK ≤ eps / 3 := by
    rw [approxOT_aam_def]
    have h1 := otCost_roundPlan_sub_le C hXK_nn ha hb
    have h2 := l1_marginal_err_le_sqrt_mul_norm XK a b
    have h3 : ‖margOp XK - pairToVec a b‖ ≤
        32 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2) :=
      hconv.2.2.2.2.1
    have hC_nn : 0 ≤ infNorm C := infNorm_nonneg C
    have hchain : otCost C (roundPlan XK a b) - otCost C XK ≤
        2 * infNorm C * (Real.sqrt N *
          (32 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2))) := by
      have h23 : (∑ i, |∑ j, XK i j - a i|) + ∑ j, |∑ i, XK i j - b j| ≤
          Real.sqrt N *
            (32 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
      exact h1.trans (mul_le_mul_of_nonneg_left h23 (by linarith))
    have hsimp : 2 * infNorm C * (Real.sqrt N *
        (32 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2))) =
        192 * N ^ 2 * infNorm C * (infNorm C + eps / 3) / (eps * (K : ℝ) ^ 2) := by
      have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
      calc 2 * infNorm C * (Real.sqrt N *
            (32 * N * (Real.sqrt N * (infNorm C + eps / 3)) / ((eps / 3) * (K : ℝ) ^ 2)))
          = 64 * infNorm C * N * (Real.sqrt N * Real.sqrt N) * (infNorm C + eps / 3) /
              ((eps / 3) * (K : ℝ) ^ 2) := by ring
        _ = 64 * infNorm C * N * N * (infNorm C + eps / 3) / ((eps / 3) * (K : ℝ) ^ 2) := by
            rw [hsqN]
        _ = 192 * N ^ 2 * infNorm C * (infNorm C + eps / 3) / (eps * (K : ℝ) ^ 2) := by
            field_simp [heps.ne', hKpos.ne']; ring
    have hnum_le : 192 * N ^ 2 * infNorm C * (infNorm C + eps / 3) ≤
        192 * N ^ 2 * (infNorm C + eps) ^ 2 := by
      have h1_le : infNorm C ≤ infNorm C + eps := by linarith
      have h2_le : infNorm C + eps / 3 ≤ infNorm C + eps := by linarith
      have hprod : infNorm C * (infNorm C + eps / 3) ≤ (infNorm C + eps) ^ 2 := by
        rw [sq]
        exact mul_le_mul h1_le h2_le (by linarith) (by linarith)
      calc 192 * N ^ 2 * infNorm C * (infNorm C + eps / 3)
          = (192 * N ^ 2) * (infNorm C * (infNorm C + eps / 3)) := by ring
        _ ≤ (192 * N ^ 2) * (infNorm C + eps) ^ 2 :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 192 * N ^ 2 * (infNorm C + eps) ^ 2 := by ring
    have hK_sq : 576 * N ^ 2 * (infNorm C + eps) ^ 2 ≤ eps ^ 2 * (K : ℝ) ^ 2 := by
      have hKeps : 24 * N * (infNorm C + eps) ≤ eps * (K : ℝ) := by
        have h := (div_le_iff₀ heps).1 hK
        linarith
      have hsq_K := pow_le_pow_left₀ (by positivity) hKeps 2
      have h576 : 576 * N ^ 2 * (infNorm C + eps) ^ 2 = (24 * N * (infNorm C + eps)) ^ 2 := by
        ring
      linarith
    have hden_pos : 0 < eps * (K : ℝ) ^ 2 := by positivity
    have hfinal : 192 * N ^ 2 * (infNorm C + eps) ^ 2 / (eps * (K : ℝ) ^ 2) ≤ eps / 3 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    exact hchain.trans (hsimp ▸ ((div_le_div_of_nonneg_right hnum_le hden_pos.le).trans hfinal))
  linarith

/-- **Theorem 3.6 (min-complexity form matching `main.tex:471-476`)**: for `0 ≤ C`, `0 < eps`,
simplex marginals `(a, b)`, initial smoothness `0 < L₀ ≤ 4 * (card ι + card κ) / (eps / 3)`, and
`K ≥ min (48 (n + m)^{3/2} ‖C‖_∞^2 / ε^2, 48 (n + m) ‖C‖_∞ / ε)`, Algorithm 4 with Algorithm 5
returns an `eps`-optimal feasible transport plan
`IsEpsOTOptimal C a b eps (approxOTAam C a b L₀ eps K)`. -/
theorem isEpsOTOptimal_approxOT_aam_min {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {L₀ eps : ℝ} (heps : 0 < eps) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ 4 * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / (eps / 3)))
    {K : ℕ}
    (hK : min
      (48 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
        (infNorm C) ^ 2 / eps ^ 2)
      (48 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * infNorm C / eps) ≤ (K : ℝ)) :
    IsEpsOTOptimal C a b eps (approxOTAam C a b L₀ eps K) := by
  by_cases hC_le : infNorm C ≤ eps
  · refine isEpsOTOptimal_iff.2 ⟨approxOT_aam_mem_transportPolytope C L₀ heps hL₀ ha hb K, ?_⟩
    intro XStar hXStar
    have hcost := otCost_sub_le_infNorm hC ha
      (approxOT_aam_mem_transportPolytope C L₀ heps hL₀ ha hb K) hXStar
    linarith
  · push Not at hC_le
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    have hNge2 : 2 ≤ N := by
      simpa [N] using (Nat.cast_le (α := ℝ)).2 (Nat.add_le_add Fintype.card_pos Fintype.card_pos)
    have hNpos : 0 < N := by linarith
    have hN_rpow : N ^ (3 / 2 : ℝ) = N * Real.sqrt N := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsqrt_gt1 : 1 < Real.sqrt N := by rw [Real.lt_sqrt zero_le_one]; linarith
    have hmin_eq : min (48 * N ^ (3 / 2 : ℝ) * (infNorm C) ^ 2 / eps ^ 2)
        (48 * N * infNorm C / eps) = 48 * N * infNorm C / eps := by
      rw [hN_rpow]
      refine min_eq_right ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : eps < Real.sqrt N * infNorm C := by nlinarith
      have hpos1 : 0 ≤ 48 * N * infNorm C * eps :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNpos.le) (infNorm_nonneg C)) heps.le
      calc 48 * N * infNorm C * eps ^ 2 = (48 * N * infNorm C * eps) * eps := by ring
        _ ≤ (48 * N * infNorm C * eps) * (Real.sqrt N * infNorm C) :=
            mul_le_mul_of_nonneg_left hmul.le hpos1
        _ = 48 * (N * Real.sqrt N) * (infNorm C) ^ 2 * eps := by ring
    rw [hmin_eq] at hK
    have hK' : 24 * N * (infNorm C + eps) / eps ≤ (K : ℝ) := by
      have hle : 24 * N * (infNorm C + eps) / eps ≤ 48 * N * infNorm C / eps := by
        refine div_le_div_of_nonneg_right ?_ heps.le
        nlinarith [hNpos]
      exact hle.trans hK
    exact isEpsOTOptimal_approxOT_aam hC ha hb heps hL₀ hL₀_le hK'

end Algorithm4AndTheorem6

end Papers.arxiv_2307_00321

end
