module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Baike She, Matthew Hale, Evan
   Patterson, Matthew Klawonn, James Fairbanks, "Modeling Model Predictive Control: A Category
   Theoretic Framework for Multistage Control Problems", arXiv:2305.03820,
   https://arxiv.org/abs/2305.03820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03820.MpcProblem
public import Papers.arxiv_2305_03820.ParaConv

/-!
# Multistage MPC Optimization Problems as Parameterized Morphisms

This module formalizes Section 5 (up to Theorem 5.3) and the convexity remark of Section 2.1 of
Hanks et al. (`arXiv:2305.03820v1`), showing that every convex multistage model predictive control
(MPC) optimization problem over a finite horizon $N$ is represented by the $N$-fold categorical
endomorphism power $(U, G)^N$ in $\mathrm{Para}(\mathbf{Conv})$ of its single-stage subproblem
bifunction $(U, G) : X \to X$.

Given state space $X = \mathbb{R}^n$, control space $U = \mathbb{R}^m$, discrete-time dynamics
$f_d : X \times U \to X$, stage cost $\ell : X \times U \to \mathbb{R}$, and stage constraint map
$g : X \times U \to \mathbb{R}^p$:

1. Without convexity assumptions, we construct the single-stage extended-real objective
   `oneStepStageTerm` and raw bifunction `oneStepRawBifunction` as the sum of $\ell(x, u)$ with the
   characteristic indicators of the dynamics graph $\{x' \mid x' = f_d(x, u)\}$ and constraint
   sublevel set $\{(x, u) \mid g(x, u) \le 0\}$, proving exact agreement with
   `mpcSubproblemStepCost` and `mpcSubproblemValue`.
2. When $f_d$ is affine and $\ell$ and $g$ are convex on `Set.univ`, we prove joint epigraph
   convexity of `oneStepRawBifunction`, packaging it as a morphism `oneStepConvHom` in
   $\mathbf{Conv}$ and an endomorphism `oneStepParaHom` on `paraConvObj n` in
   $\mathrm{Para}(\mathbf{Conv})$.
3. By induction on the prediction horizon $N$, we prove that the $N$-fold composition
   `mpcParaPow` (`(End.of (oneStepParaHom ...) ^ N).asHom`) evaluates to the infimum over state
   trajectories $(x_0, \dots, x_N)$ with fixed endpoints $(x_0, x_N)$ of the $N$-stage indicator-sum
   objective, equivalently an infimum over interior states $(x_1, \dots, x_{N-1})$ for $N \ge 1$ or
   the deterministic rollout objective along `rolloutState`, and that minimizing over controls and
   terminal states recovers `mpcHorizonValue`, `movingHorizonValue`, and `recedingHorizonValue`.
4. Under the same affine/convexity hypotheses, we establish convexity of the multistage trajectory
   feasible set `mpcTrajectoryFeasible`, joint convexity of `mpcHorizonObjective`, and convexity of
   the optimal-value epigraphs of `mpcHorizonValue`, `movingHorizonValue`, and
   `recedingHorizonValue`.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `oneStepStageTerm`, `oneStepRawBifunction`, `oneStepStageTerm_eq_mpcSubproblemStepCost`,
  `iInf_oneStepRawBifunction_eq_mpcSubproblemValue`: the raw single-stage MPC bifunction and its
  equivalence with the single-stage subproblem.
- `convex_sublevel_of_convexOn_euclidean`, `convex_epigraph_oneStepRawBifunction`,
  `oneStepConvHom`, `oneStepParaHom`, `oneStep_exists_paraConvHom`: convexity of the single-stage
  MPC bifunction and its lifting to $\mathrm{Para}(\mathbf{Conv})$.
- `mpcParaPow`, `mpcParaPowHom`, `mpcParaPowParamEquiv`, `assembleTrajectory`,
  `mpcParaPow_apply_trajectory_iInf`, `mpcParaPow_succ_apply_interior_iInf`,
  `mpcParaPow_apply_rollout`, `mpcParaPow_apply_rollout_ite`,
  `iInf_mpcParaPow_controls_eq_mpcHorizonValue`, `iInf_mpcParaPow_param_eq_mpcHorizonValue`:
  $N$-fold endomorphism composition in $\mathrm{Para}(\mathbf{Conv})$ and exact horizon-value
  recovery.
- `convex_mpcTrajectoryFeasible`, `convexOn_mpcHorizonObjective`,
  `convex_epigraph_mpcHorizonValue`: convexity of the multistage MPC optimization problem and its
  optimal value function.

## Source correspondence

Anchored to `main.tex` (`\label{sec:MPCinConv}` and
`\label{sec:motivation}`):

- `\label{eq:onestepprob}` (`main.tex:976-983`) and `\label{def:onestep}` (`main.tex:987-995`):
  `oneStepStageTerm`, `oneStepStageTerm_eq_upperAdd`, `oneStepStageTerm_eq_ite`,
  `oneStepStageTerm_eq_mpcSubproblemStepCost`, `oneStepRawBifunction`,
  `iInf_oneStepRawBifunction_eq_mpcSubproblemValue`.
- `\label{prop:genconv}` (`main.tex:999-1006`): `convex_sublevel_of_convexOn_euclidean`,
  `convex_epigraph_oneStepRawBifunction`, `oneStepConvHom`, `oneStepParaHom`,
  `oneStep_exists_paraConvHom`.
- `\label{thm:nfoldcomp}` (`main.tex:1011-1031`), `\label{IH}` (`main.tex:1019-1022`), and
  `\label{res}` (`main.tex:1025-1029`): `mpcParaPow`, `mpcParaPowHom`, `mpcParaPowParamEquiv`,
  `paraConvHom_mpcParaPowHom`, `mpcParaPowHom_succ_apply`, `assembleTrajectory`,
  `mpcParaPowHom_apply_trajectory_iInf`, `mpcParaPow_apply_trajectory_iInf`,
  `mpcParaPowHom_succ_apply_interior_iInf`, `mpcParaPow_succ_apply_interior_iInf`,
  `mpcParaPow_apply_rollout`, `mpcParaPow_apply_rollout_ite`,
  `mpcParaPowHom_apply_rollout`, `mpcParaPowHom_apply_rollout_ite`,
  `iInf_mpcParaPow_controls_eq_mpcHorizonValue`,
  `iInf_mpcParaPowHom_controls_eq_mpcHorizonValue`, `iInf_mpcParaPow_param_eq_mpcHorizonValue`,
  `iInf_mpcParaPow_param_eq_movingHorizonValue`, `iInf_mpcParaPow_param_eq_recedingHorizonValue`.
- Convexity of the multistage MPC problem (`main.tex:386`): `convex_mpcTrajectoryFeasible`,
  `convexOn_mpcHorizonObjective`, `convex_epigraph_mpcHorizonValue`,
  `convex_epigraph_movingHorizonValue`, `convex_epigraph_recedingHorizonValue`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03820

open CategoryTheory MonoidalCategory Optimization

/-! ### Private extended-real and categorical helpers -/

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  cases a <;> cases b <;> simp_all [← EReal.coe_add]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ereal_top_add_of_ne_bot {b : EReal} (hb : b ≠ ⊥) : (⊤ : EReal) + b = ⊤ := by
  cases b with
  | bot => exact absurd rfl hb
  | coe r => exact EReal.top_add_coe r
  | top => rfl

private lemma ereal_add_top_of_ne_bot {a : EReal} (ha : a ≠ ⊥) : a + (⊤ : EReal) = ⊤ := by
  rw [add_comm]
  exact ereal_top_add_of_ne_bot ha

private lemma ereal_sum_eq_top_of_mem_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    (∑ i ∈ s, f i) = ⊤ := by
  classical
  rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ s), htop]
  exact ereal_top_add_of_ne_bot
    (ereal_sum_ne_bot (s.erase i₀) fun i hi ↦ hf i (Finset.mem_of_mem_erase hi))

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma convex_epigraph_charIndicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {q : E × ℝ | VariationalAnalysis.charIndicator S q.1 ≤ (q.2 : EReal)} := by
  have heq : {q : E × ℝ | VariationalAnalysis.charIndicator S q.1 ≤ (q.2 : EReal)} =
      S ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨z, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
    by_cases hz : z ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hz]
      simp [hz, ← EReal.coe_zero]
    · rw [VariationalAnalysis.charIndicator_of_notMem hz]
      simp [hz]
  rw [heq]
  exact hS.prod (convex_Ici 0)

private lemma convex_epigraph_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {q : E × ℝ | (f q.1 : EReal) ≤ (q.2 : EReal)} := by
  rintro ⟨z₁, t₁⟩ hz₁ ⟨z₂, t₂⟩ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hz₁ hz₂ ⊢
  calc
    f (a • z₁ + b • z₂) ≤ a * f z₁ + b * f z₂ := by
      simpa [smul_eq_mul] using hf.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
    _ ≤ a * t₁ + b * t₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)

private lemma affineMap_combo {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) {z₁ z₂ : E} {a b : ℝ} (hab : a + b = 1) :
    f (a • z₁ + b • z₂) = a • f z₁ + b • f z₂ := by
  have hlin : ∀ z : E, f z = f.linear z + f 0 := fun z ↦ by
    have hv := f.linear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at hv
    exact eq_add_of_sub_eq hv.symm
  rw [hlin, hlin z₁, hlin z₂, map_add, map_smul, map_smul, smul_add, smul_add]
  calc
    a • f.linear z₁ + b • f.linear z₂ + f 0
      = a • f.linear z₁ + b • f.linear z₂ + (a + b) • f 0 := by rw [hab, one_smul]
    _ = a • f.linear z₁ + b • f.linear z₂ + (a • f 0 + b • f 0) := by rw [add_smul]
    _ = (a • f.linear z₁ + a • f 0) + (b • f.linear z₂ + b • f 0) := by abel

private lemma eqToHom_tensor_comp_apply {n : ℕ} {P Q : ConvObj} (h : P = Q)
    (F : (P ⊗ ConvObj.mk n) ⟶ ConvObj.mk n)
    (q : Q.space) (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (eqToHom (congrArg (· ⊗ ConvObj.mk n) h.symm) ≫ F)
        (euclideanDirectSumEquiv Q.dim n (q, x₀), x_N) =
      F (euclideanDirectSumEquiv P.dim n
        (euclideanCastEquiv (congrArg ConvObj.dim h.symm) q, x₀), x_N) := by
  subst h
  simp

private lemma paraHom_eqToHom_comp_eq_of_eq {X Y : ParaConv} {A B : X ⟶ Y}
    (hAB : A = B) (hp : A.param = B.param) :
    eqToHom (congrArg (· ⊗ X.as) hp.symm) ≫ A.hom = B.hom := by
  subst hAB
  have hpr : hp = rfl := Subsingleton.elim _ _
  subst hpr
  simp

/-! ### Single-stage MPC bifunction without convexity assumptions -/

section RawOneStep

variable {n m p : ℕ}
  (f_d : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))

/-- Single-stage extended-real objective of an MPC subproblem at control `u`, current state `x`,
and successor state `x'`, defined as the stage cost `ℓ (x, u)` plus the characteristic indicators
of the discrete dynamics `x' = f_d (x, u)` and inequality constraint `g (x, u) ≤ 0`. -/
noncomputable def oneStepStageTerm
    (u : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) : EReal :=
  (ℓ (x, u) : EReal) + VariationalAnalysis.charIndicator {x_next | x_next = f_d (x, u)} x' +
    VariationalAnalysis.charIndicator {xu | g xu ≤ 0} (x, u)

/-- Unapplied definitional unfolding of `oneStepStageTerm`. -/
theorem oneStepStageTerm_def :
    oneStepStageTerm f_d ℓ g = fun u x x' ↦
      (ℓ (x, u) : EReal) + VariationalAnalysis.charIndicator {x_next | x_next = f_d (x, u)} x' +
        VariationalAnalysis.charIndicator {xu | g xu ≤ 0} (x, u) := by
  rfl

/-- Pointwise definitional unfolding of `oneStepStageTerm`. -/
theorem oneStepStageTerm_apply
    (u : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) :
    oneStepStageTerm f_d ℓ g u x x' =
      (ℓ (x, u) : EReal) + VariationalAnalysis.charIndicator {x_next | x_next = f_d (x, u)} x' +
        VariationalAnalysis.charIndicator {xu | g xu ≤ 0} (x, u) := by
  rfl

/-- `oneStepStageTerm` never takes the value `⊥`. -/
theorem oneStepStageTerm_ne_bot
    (u : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) :
    oneStepStageTerm f_d ℓ g u x x' ≠ ⊥ := by
  rw [oneStepStageTerm_apply]
  exact ereal_add_ne_bot
    (ereal_add_ne_bot (EReal.coe_ne_bot _) (VariationalAnalysis.charIndicator_ne_bot _ _))
    (VariationalAnalysis.charIndicator_ne_bot _ _)

/-- Because none of its three summands is `⊥`, `oneStepStageTerm` agrees with iterated
`EReal.upperAdd`. -/
theorem oneStepStageTerm_eq_upperAdd
    (u : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) :
    oneStepStageTerm f_d ℓ g u x x' =
      EReal.upperAdd
        (EReal.upperAdd (ℓ (x, u) : EReal)
          (VariationalAnalysis.charIndicator {x_next | x_next = f_d (x, u)} x'))
        (VariationalAnalysis.charIndicator {xu | g xu ≤ 0} (x, u)) := by
  rw [oneStepStageTerm_apply,
    EReal.upperAdd_eq_add_of_ne_bot (EReal.coe_ne_bot _)
      (VariationalAnalysis.charIndicator_ne_bot _ _),
    EReal.upperAdd_eq_add_of_ne_bot
      (ereal_add_ne_bot (EReal.coe_ne_bot _) (VariationalAnalysis.charIndicator_ne_bot _ _))
      (VariationalAnalysis.charIndicator_ne_bot _ _)]

/-- Piecewise evaluation of `oneStepStageTerm`: it equals `(ℓ (x, u) : EReal)` when
`x' = f_d (x, u) ∧ g (x, u) ≤ 0`, and `⊤` otherwise. -/
theorem oneStepStageTerm_eq_ite
    (u : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) :
    oneStepStageTerm f_d ℓ g u x x' =
      (by classical exact if x' = f_d (x, u) ∧ g (x, u) ≤ 0 then (ℓ (x, u) : EReal) else ⊤) := by
  classical
  rw [oneStepStageTerm_apply]
  by_cases hx : x' = f_d (x, u)
  · rw [VariationalAnalysis.charIndicator_of_mem (by simpa using hx), add_zero]
    by_cases hg : g (x, u) ≤ 0
    · rw [VariationalAnalysis.charIndicator_of_mem (by simpa using hg), add_zero]
      simp [hx, hg]
    · rw [VariationalAnalysis.charIndicator_of_notMem (by simpa using hg),
        ereal_add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp [hx, hg]
  · rw [VariationalAnalysis.charIndicator_of_notMem (by simpa using hx),
      ereal_add_top_of_ne_bot (EReal.coe_ne_bot _),
      ereal_top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
    simp [hx]

/-- `oneStepStageTerm` agrees pointwise with `mpcSubproblemStepCost`. -/
theorem oneStepStageTerm_eq_mpcSubproblemStepCost
    (u : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) :
    oneStepStageTerm f_d ℓ g u x x' = mpcSubproblemStepCost f_d ℓ g u x x' := by
  classical
  rw [oneStepStageTerm_eq_ite, mpcSubproblemStepCost_eq_ite]
  simp only [mpcSubproblemFeasible_iff]

/-- Raw single-stage bifunction `(U ⊕ X) × X → EReal` representing the one-step MPC subproblem
on the direct-sum space `(ConvObj.mk m ⊗ ConvObj.mk n).space`. -/
noncomputable def oneStepRawBifunction :
    (ConvObj.mk m ⊗ ConvObj.mk n).space × (ConvObj.mk n).space → EReal :=
  fun q ↦
    let ux := (euclideanDirectSumEquiv m n).symm q.1
    oneStepStageTerm f_d ℓ g ux.1 ux.2 q.2

/-- Unapplied definitional unfolding of `oneStepRawBifunction`. -/
theorem oneStepRawBifunction_def :
    oneStepRawBifunction f_d ℓ g = fun q ↦
      let ux := (euclideanDirectSumEquiv m n).symm q.1
      oneStepStageTerm f_d ℓ g ux.1 ux.2 q.2 := by
  rfl

/-- Pointwise evaluation of `oneStepRawBifunction` on a direct-sum pair `(u, x)` and successor
state `x'`. -/
@[simp]
theorem oneStepRawBifunction_apply
    (u : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) :
    oneStepRawBifunction f_d ℓ g (euclideanDirectSumEquiv m n (u, x), x') =
      oneStepStageTerm f_d ℓ g u x x' := by
  simp [oneStepRawBifunction_def]

/-- Minimizing `oneStepRawBifunction` over control inputs `u` and successor states `x'` recovers
the single-stage MPC subproblem value `mpcSubproblemValue f_d ℓ g x`. -/
theorem iInf_oneStepRawBifunction_eq_mpcSubproblemValue
    (x : EuclideanSpace ℝ (Fin n)) :
    (⨅ (u : EuclideanSpace ℝ (Fin m)) (x' : EuclideanSpace ℝ (Fin n)),
      oneStepRawBifunction f_d ℓ g (euclideanDirectSumEquiv m n (u, x), x')) =
      mpcSubproblemValue f_d ℓ g x := by
  simp_rw [oneStepRawBifunction_apply, oneStepStageTerm_eq_mpcSubproblemStepCost]
  rw [iInf_comm]
  exact (congrFun (mpcSubproblemValue_def f_d ℓ g) x).symm

end RawOneStep

/-! ### Convexity of the single-stage MPC bifunction and lifting to `Para(Conv)` -/

section TrajectoryAssembly

/-- Assemble a state trajectory `Fin (k + 2) → ℝ^n` over horizon `N = k + 1` from an initial state
`x₀`, `k` interior states `x_int : Fin k → ℝ^n`, and a terminal state `x_last`. -/
def assembleTrajectory {n k : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x_int : Fin k → EuclideanSpace ℝ (Fin n))
    (x_last : EuclideanSpace ℝ (Fin n)) :
    Fin (k + 2) → EuclideanSpace ℝ (Fin n) :=
  Fin.snoc (Fin.cons x₀ x_int) x_last

/-- Unapplied definitional unfolding of `assembleTrajectory`. -/
theorem assembleTrajectory_def {n k : ℕ} :
    (assembleTrajectory : EuclideanSpace ℝ (Fin n) →
      (Fin k → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) →
      Fin (k + 2) → EuclideanSpace ℝ (Fin n)) =
      fun (x₀ : EuclideanSpace ℝ (Fin n))
          (x_int : Fin k → EuclideanSpace ℝ (Fin n))
          (x_last : EuclideanSpace ℝ (Fin n)) ↦
        Fin.snoc (Fin.cons x₀ x_int) x_last := by
  rfl

/-- `assembleTrajectory` evaluates to `x₀` at index `0`. -/
@[simp]
theorem assembleTrajectory_zero {n k : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x_int : Fin k → EuclideanSpace ℝ (Fin n))
    (x_last : EuclideanSpace ℝ (Fin n)) :
    assembleTrajectory x₀ x_int x_last 0 = x₀ := by
  have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
  rw [assembleTrajectory, h0, Fin.snoc_castSucc, Fin.cons_zero]

/-- `assembleTrajectory` evaluates to `x_int i` at interior index `i.castSucc.succ`. -/
@[simp]
theorem assembleTrajectory_castSucc_succ {n k : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x_int : Fin k → EuclideanSpace ℝ (Fin n))
    (x_last : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    assembleTrajectory x₀ x_int x_last i.castSucc.succ = x_int i := by
  rw [← Fin.castSucc_succ, assembleTrajectory, Fin.snoc_castSucc, Fin.cons_succ]

/-- `assembleTrajectory` evaluates to `x_int i` at interior index `i.succ.castSucc`. -/
theorem assembleTrajectory_succ_castSucc {n k : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x_int : Fin k → EuclideanSpace ℝ (Fin n))
    (x_last : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    assembleTrajectory x₀ x_int x_last i.succ.castSucc = x_int i := by
  rw [Fin.castSucc_succ, assembleTrajectory_castSucc_succ]

/-- `assembleTrajectory` evaluates to `x_last` at `Fin.last (k + 1)`. -/
@[simp]
theorem assembleTrajectory_last {n k : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n))
    (x_int : Fin k → EuclideanSpace ℝ (Fin n))
    (x_last : EuclideanSpace ℝ (Fin n)) :
    assembleTrajectory x₀ x_int x_last (Fin.last (k + 1)) = x_last := by
  rw [assembleTrajectory, Fin.snoc_last]

end TrajectoryAssembly

section ConvexSublevel

/-- If a vector-valued constraint map `g : ℝ^n × ℝ^m → ℝ^p` is convex with respect to the
coordinatewise order on `EuclideanSpace ℝ (Fin p)`, then its `0`-sublevel set `{xu | g xu ≤ 0}` is
convex. -/
theorem convex_sublevel_of_convexOn_euclidean {n m p : ℕ}
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) | g xu ≤ 0} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hcomb : g (a • z₁ + b • z₂) ≤ a • g z₁ + b • g z₂ :=
    hg.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  intro i
  calc
    (g (a • z₁ + b • z₂)).ofLp i ≤ (a • g z₁ + b • g z₂).ofLp i := hcomb i
    _ = a * (g z₁).ofLp i + b * (g z₂).ofLp i := rfl
    _ ≤ a * 0 + b * 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (hz₁ i) ha) (mul_le_mul_of_nonneg_left (hz₂ i) hb)
    _ = 0 := by ring

private noncomputable def oneStepStateControlProj (n m : ℕ) :
    ((ConvObj.mk m ⊗ ConvObj.mk n).space × (ConvObj.mk n).space) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))).toLinearMap.comp
    ((euclideanDirectSumEquiv m n).symm.toLinearMap.comp
      (LinearMap.fst ℝ (ConvObj.mk m ⊗ ConvObj.mk n).space (ConvObj.mk n).space))

end ConvexSublevel

section ConvexOneStep

variable {n m p : ℕ}
  (f_d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
  (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  (hℓ : ConvexOn ℝ Set.univ ℓ)
  (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (hg : ConvexOn ℝ Set.univ g)
include f_d ℓ hℓ g hg

/-- When `f_d` is affine and `ℓ` and `g` are convex on `Set.univ`, the real epigraph of
`oneStepRawBifunction (⇑f_d) ℓ g` is convex, as the `EReal.upperAdd` sum of a convex finite cost,
an affine dynamics graph indicator from `ConvexBifunction.ofAffine`, and a convex sublevel-set
indicator. -/
theorem convex_epigraph_oneStepRawBifunction :
    Convex ℝ {q : ((ConvObj.mk m ⊗ ConvObj.mk n).space × (ConvObj.mk n).space) × ℝ |
      oneStepRawBifunction (⇑f_d) ℓ g q.1 ≤ (q.2 : EReal)} := by
  let Dom := (ConvObj.mk m ⊗ ConvObj.mk n).space × (ConvObj.mk n).space
  let L := oneStepStateControlProj n m
  let M : Dom →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) :=
    L.prod (LinearMap.snd ℝ (ConvObj.mk m ⊗ ConvObj.mk n).space (ConvObj.mk n).space)
  let F₁ : Dom → EReal := fun z ↦ (ℓ (L z) : EReal)
  let F₂ : Dom → EReal := fun z ↦ ConvexBifunction.ofAffine f_d (M z)
  let F₃ : Dom → EReal :=
    VariationalAnalysis.charIndicator {z : Dom | g (L z) ≤ 0}
  have hf₁ : Convex ℝ {q : Dom × ℝ | F₁ q.1 ≤ (q.2 : EReal)} :=
    convex_epigraph_of_convexOn (hℓ.comp_linearMap L)
  have hf₂ : Convex ℝ {q : Dom × ℝ | F₂ q.1 ≤ (q.2 : EReal)} :=
    (ConvexBifunction.ofAffine f_d).convex_epigraph.linear_preimage
      (M.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have hf₃ : Convex ℝ {q : Dom × ℝ | F₃ q.1 ≤ (q.2 : EReal)} :=
    convex_epigraph_charIndicator
      ((convex_sublevel_of_convexOn_euclidean g hg).linear_preimage L)
  have hsum : Convex ℝ
      {q : Dom × ℝ | EReal.upperAdd (EReal.upperAdd (F₁ q.1) (F₂ q.1)) (F₃ q.1) ≤ (q.2 : EReal)} :=
    EReal.convex_epigraph_upperAdd (f := fun z ↦ EReal.upperAdd (F₁ z) (F₂ z)) (g := F₃)
      (EReal.convex_epigraph_upperAdd (f := F₁) (g := F₂) hf₁ hf₂) hf₃
  have hfun : ∀ w : (ConvObj.mk m ⊗ ConvObj.mk n).space, ∀ x' : (ConvObj.mk n).space,
      oneStepRawBifunction (⇑f_d) ℓ g (w, x') =
        EReal.upperAdd (EReal.upperAdd (F₁ (w, x')) (F₂ (w, x'))) (F₃ (w, x')) := by
    intro w x'
    have hLw : L (w, x') =
        (((euclideanDirectSumEquiv m n).symm w).2, ((euclideanDirectSumEquiv m n).symm w).1) :=
      rfl
    rw [oneStepRawBifunction_def]
    dsimp only
    rw [oneStepStageTerm_eq_upperAdd, ← hLw]
    congr 1
    · congr 1
      change VariationalAnalysis.charIndicator {x_next | x_next = f_d (L (w, x'))} x' =
        ConvexBifunction.ofAffine f_d (L (w, x'), x')
      rw [ConvexBifunction.ofAffine_def]
      dsimp only
      by_cases hx : x' = f_d (L (w, x'))
      · exact (VariationalAnalysis.charIndicator_of_mem hx).trans
          (VariationalAnalysis.charIndicator_of_mem (S := Set.range fun z ↦ (z, f_d z))
            (x := (L (w, x'), x')) ⟨L (w, x'), Prod.ext rfl hx.symm⟩).symm
      · rw [VariationalAnalysis.charIndicator_of_notMem hx,
          VariationalAnalysis.charIndicator_of_notMem]
        rintro ⟨z, hz⟩
        simp only [Prod.mk.injEq] at hz
        exact hx (hz.2.symm.trans (congrArg f_d hz.1))
    · change VariationalAnalysis.charIndicator {xu | g xu ≤ 0} (L (w, x')) =
        VariationalAnalysis.charIndicator {z : Dom | g (L z) ≤ 0} (w, x')
      by_cases hgw : g (L (w, x')) ≤ 0
      · rw [VariationalAnalysis.charIndicator_of_mem hgw,
          VariationalAnalysis.charIndicator_of_mem hgw]
      · rw [VariationalAnalysis.charIndicator_of_notMem hgw,
          VariationalAnalysis.charIndicator_of_notMem hgw]
  convert hsum using 1
  ext ⟨⟨w, x'⟩, t⟩
  simp only [Set.mem_ofPred_eq, hfun w x']
  rfl

/-- Morphism `(ConvObj.mk m ⊗ ConvObj.mk n) ⟶ ConvObj.mk n` in `ConvObj` packaging the convex
single-stage MPC bifunction `oneStepRawBifunction (⇑f_d) ℓ g`. -/
noncomputable def oneStepConvHom :
    (ConvObj.mk m ⊗ ConvObj.mk n) ⟶ ConvObj.mk n :=
  ⟨oneStepRawBifunction (⇑f_d) ℓ g, convex_epigraph_oneStepRawBifunction f_d ℓ hℓ g hg⟩

/-- Unapplied coercion of `oneStepConvHom` to `oneStepRawBifunction`. -/
theorem oneStepConvHom_coe :
    ⇑(oneStepConvHom f_d ℓ hℓ g hg) = oneStepRawBifunction (⇑f_d) ℓ g := by
  rfl

/-- Pointwise evaluation of `oneStepConvHom`. -/
@[simp]
theorem oneStepConvHom_apply
    (q : (ConvObj.mk m ⊗ ConvObj.mk n).space × (ConvObj.mk n).space) :
    oneStepConvHom f_d ℓ hℓ g hg q = oneStepRawBifunction (⇑f_d) ℓ g q := by
  rfl

/-- Endomorphism `(U, G) : X ⟶ X` on `paraConvObj n` in `ParaConv` with control parameter space
`U = ⟨m⟩` representing the convex single-stage MPC subproblem. -/
@[expose] noncomputable def oneStepParaHom : paraConvObj n ⟶ paraConvObj n :=
  paraConvHom ⟨m⟩ (oneStepConvHom f_d ℓ hℓ g hg)

/-- Unapplied definitional unfolding of `oneStepParaHom`. -/
theorem oneStepParaHom_def :
    oneStepParaHom f_d ℓ hℓ g hg = paraConvHom ⟨m⟩ (oneStepConvHom f_d ℓ hℓ g hg) := by
  rfl

/-- Parameter object of `oneStepParaHom` is `⟨m⟩`. -/
@[simp]
theorem oneStepParaHom_param :
    (oneStepParaHom f_d ℓ hℓ g hg).param = ⟨m⟩ := by
  rfl

/-- Underlying `ConvObj` morphism of `oneStepParaHom` is `oneStepConvHom`. -/
@[simp]
theorem oneStepParaHom_hom :
    (oneStepParaHom f_d ℓ hℓ g hg).hom = oneStepConvHom f_d ℓ hℓ g hg := by
  rfl

/-- When `f_d` is affine and `ℓ` and `g` are convex, the pair `(U, G)` formed by the control space
`U = ℝ^m` and the one-step MPC bifunction `G` defines an endomorphism of `X = ℝ^n` in
`Para(Conv)`. -/
theorem oneStep_exists_paraConvHom :
    ∃ (H : paraConvObj n ⟶ paraConvObj n) (hp : H.param = ⟨m⟩),
      ⇑(eqToHom (congrArg (· ⊗ ConvObj.mk n) hp.symm) ≫ H.hom) =
        oneStepRawBifunction (⇑f_d) ℓ g := by
  refine ⟨oneStepParaHom f_d ℓ hℓ g hg, rfl, ?_⟩
  change ⇑(eqToHom rfl ≫ oneStepConvHom f_d ℓ hℓ g hg) = oneStepRawBifunction (⇑f_d) ℓ g
  rw [eqToHom_refl, Category.id_comp, oneStepConvHom_coe]

/-! ### `N`-fold categorical composition in `Para(Conv)` -/

/-- The `N`-fold categorical endomorphism power `(U, G)^N : X ⟶ X` in `ParaConv` generated by
`oneStepParaHom`. -/
noncomputable def mpcParaPow (N : ℕ) : paraConvObj n ⟶ paraConvObj n :=
  (CategoryTheory.End.of (oneStepParaHom f_d ℓ hℓ g hg) ^ N).asHom

/-- Unapplied definitional unfolding of `mpcParaPow`. -/
theorem mpcParaPow_def (N : ℕ) :
    mpcParaPow f_d ℓ hℓ g hg N =
      (CategoryTheory.End.of (oneStepParaHom f_d ℓ hℓ g hg) ^ N).asHom := by
  rfl

/-- At horizon `N = 0`, `mpcParaPow` is the identity morphism `𝟙 (paraConvObj n)` in `ParaConv`. -/
@[simp]
theorem mpcParaPow_zero :
    mpcParaPow f_d ℓ hℓ g hg 0 = 𝟙 (paraConvObj n) := by
  rw [mpcParaPow_def]
  exact Para.pow_zero_eq (oneStepParaHom f_d ℓ hℓ g hg)

/-- At horizon `N = 1`, `mpcParaPow` equals `oneStepParaHom`. -/
theorem mpcParaPow_one :
    mpcParaPow f_d ℓ hℓ g hg 1 = oneStepParaHom f_d ℓ hℓ g hg := by
  rw [mpcParaPow_def]
  exact Para.pow_one_eq (oneStepParaHom f_d ℓ hℓ g hg)

/-- At horizon `N = k + 1`, `mpcParaPow` decomposes as `mpcParaPow k ≫ oneStepParaHom`. -/
theorem mpcParaPow_succ (k : ℕ) :
    mpcParaPow f_d ℓ hℓ g hg (k + 1) =
      mpcParaPow f_d ℓ hℓ g hg k ≫ oneStepParaHom f_d ℓ hℓ g hg := by
  simp only [mpcParaPow_def]
  exact Para.pow_succ_eq (oneStepParaHom f_d ℓ hℓ g hg) k

/-- The parameter object of `mpcParaPow N` is `Para.iterParam ⟨m⟩ N`. -/
@[simp]
theorem mpcParaPow_param (N : ℕ) :
    (mpcParaPow f_d ℓ hℓ g hg N).param = Para.iterParam (ConvObj.mk m) N := by
  rw [mpcParaPow_def]
  exact Para.pow_param (oneStepParaHom f_d ℓ hℓ g hg) N

/-- Linear equivalence encoding a finite-horizon control trajectory `u : Fin N → ℝ^m` directly
into `(mpcParaPow f_d ℓ hℓ g hg N).param.space` via `iterParamEquiv m N` and `mpcParaPow_param`. -/
noncomputable def mpcParaPowParamEquiv (N : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] (mpcParaPow f_d ℓ hℓ g hg N).param.space :=
  (iterParamEquiv m N).trans
    (euclideanCastEquiv (congrArg ConvObj.dim (mpcParaPow_param f_d ℓ hℓ g hg N).symm))

/-- Unapplied definitional unfolding of `mpcParaPowParamEquiv`. -/
theorem mpcParaPowParamEquiv_def (N : ℕ) :
    mpcParaPowParamEquiv f_d ℓ hℓ g hg N =
      (iterParamEquiv m N).trans
        (euclideanCastEquiv (congrArg ConvObj.dim (mpcParaPow_param f_d ℓ hℓ g hg N).symm)) := by
  rfl

/-- Pointwise evaluation of `mpcParaPowParamEquiv`. -/
theorem mpcParaPowParamEquiv_apply (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    mpcParaPowParamEquiv f_d ℓ hℓ g hg N u =
      euclideanCastEquiv (congrArg ConvObj.dim (mpcParaPow_param f_d ℓ hℓ g hg N).symm)
        (iterParamEquiv m N u) := by
  rfl

/-- Underlying `ConvObj` bifunction `(Para.iterParam ⟨m⟩ N ⊗ ⟨n⟩) ⟶ ⟨n⟩` of `mpcParaPow N`
transported along `mpcParaPow_param`. -/
noncomputable def mpcParaPowHom (N : ℕ) :
    (Para.iterParam (ConvObj.mk m) N ⊗ ConvObj.mk n) ⟶ ConvObj.mk n :=
  eqToHom (congrArg (· ⊗ ConvObj.mk n) (mpcParaPow_param f_d ℓ hℓ g hg N).symm) ≫
    (mpcParaPow f_d ℓ hℓ g hg N).hom

/-- Unapplied definitional unfolding of `mpcParaPowHom`. -/
theorem mpcParaPowHom_def (N : ℕ) :
    mpcParaPowHom f_d ℓ hℓ g hg N =
      eqToHom (congrArg (· ⊗ ConvObj.mk n) (mpcParaPow_param f_d ℓ hℓ g hg N).symm) ≫
        (mpcParaPow f_d ℓ hℓ g hg N).hom := by
  rfl

/-- Pairing `Para.iterParam ⟨m⟩ N` with `mpcParaPowHom N` recovers `mpcParaPow N` in `ParaConv`. -/
theorem paraConvHom_mpcParaPowHom (N : ℕ) :
    paraConvHom (Para.iterParam (ConvObj.mk m) N) (mpcParaPowHom f_d ℓ hℓ g hg N) =
      mpcParaPow f_d ℓ hℓ g hg N :=
  Para.Hom.ext_of_eqToHom (mpcParaPow_param f_d ℓ hℓ g hg N).symm
    (mpcParaPowHom_def f_d ℓ hℓ g hg N)

/-- Pointwise agreement between `(mpcParaPow N).hom` on `mpcParaPowParamEquiv N u` and
`mpcParaPowHom N` on `iterParamEquiv m N u`. -/
theorem mpcParaPow_hom_apply_eq_mpcParaPowHom (N : ℕ)
    (u : Fin N → EuclideanSpace ℝ (Fin m))
    (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (mpcParaPow f_d ℓ hℓ g hg N).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg N).param.dim n
          (mpcParaPowParamEquiv f_d ℓ hℓ g hg N u, x₀), x_N) =
      mpcParaPowHom f_d ℓ hℓ g hg N
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) N).dim n
          (iterParamEquiv m N u, x₀), x_N) := by
  rw [mpcParaPowHom_def, mpcParaPowParamEquiv_apply]
  exact (eqToHom_tensor_comp_apply (mpcParaPow_param f_d ℓ hℓ g hg N)
    (mpcParaPow f_d ℓ hℓ g hg N).hom (iterParamEquiv m N u) x₀ x_N).symm

/-- Inductive-step inf-multiplication recurrence for `mpcParaPowHom (k + 1)` along a horizon-`(k+1)`
control sequence `u`. -/
theorem mpcParaPowHom_succ_apply (k : ℕ)
    (u : Fin (k + 1) → EuclideanSpace ℝ (Fin m))
    (x₀ x_last : EuclideanSpace ℝ (Fin n)) :
    mpcParaPowHom f_d ℓ hℓ g hg (k + 1)
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) (k + 1)).dim n
          (iterParamEquiv m (k + 1) u, x₀), x_last) =
      ⨅ x_k : EuclideanSpace ℝ (Fin n),
        EReal.upperAdd
          (mpcParaPowHom f_d ℓ hℓ g hg k
            (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) k).dim n
              (iterParamEquiv m k (Fin.init u), x₀), x_k))
          (oneStepStageTerm (⇑f_d) ℓ g (u (Fin.last k)) x_k x_last) := by
  let B : paraConvObj n ⟶ paraConvObj n :=
    paraConvHom (Para.iterParam (ConvObj.mk m) k) (mpcParaPowHom f_d ℓ hℓ g hg k) ≫
      paraConvHom (ConvObj.mk m) (oneStepConvHom f_d ℓ hℓ g hg)
  have hAB : mpcParaPow f_d ℓ hℓ g hg (k + 1) = B := by
    rw [mpcParaPow_succ, ← paraConvHom_mpcParaPowHom, oneStepParaHom_def]
    rfl
  have hhom : mpcParaPowHom f_d ℓ hℓ g hg (k + 1) = B.hom :=
    (mpcParaPowHom_def f_d ℓ hℓ g hg (k + 1)).trans
      (paraHom_eqToHom_comp_eq_of_eq hAB (mpcParaPow_param f_d ℓ hℓ g hg (k + 1)))
  rw [hhom, iterParamEquiv_succ_apply]
  have hcomp := paraConv_comp_apply
    (paraConvHom (Para.iterParam (ConvObj.mk m) k) (mpcParaPowHom f_d ℓ hℓ g hg k))
    (paraConvHom (ConvObj.mk m) (oneStepConvHom f_d ℓ hℓ g hg))
    (u (Fin.last k)) (iterParamEquiv m k (Fin.init u)) x₀ x_last
  refine hcomp.trans (iInf_congr fun x_k ↦ ?_)
  change EReal.upperAdd
      (mpcParaPowHom f_d ℓ hℓ g hg k
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) k).dim n
          (iterParamEquiv m k (Fin.init u), x₀), x_k))
      (oneStepConvHom f_d ℓ hℓ g hg
        (euclideanDirectSumEquiv m n (u (Fin.last k), x_k), x_last)) = _
  rw [oneStepConvHom_apply, oneStepRawBifunction_apply]

/-- Trajectory stage-sum infimum representation of `mpcParaPowHom N`: evaluating at control
sequence `u` and boundary states `(x₀, x_N)` minimizes the `N`-stage indicator-sum objective over
all state trajectories `x : Fin (N + 1) → ℝ^n` with `x 0 = x₀` and `x (Fin.last N) = x_N`. -/
theorem mpcParaPowHom_apply_trajectory_iInf (N : ℕ)
    (u : Fin N → EuclideanSpace ℝ (Fin m))
    (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    mpcParaPowHom f_d ℓ hℓ g hg N
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) N).dim n
          (iterParamEquiv m N u, x₀), x_N) =
      ⨅ (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
        (_ : x 0 = x₀ ∧ x (Fin.last N) = x_N),
        ∑ i : Fin N, oneStepStageTerm (⇑f_d) ℓ g (u i) (x i.castSucc) (x i.succ) := by
  induction N generalizing x_N with
  | zero =>
    have hzero : mpcParaPowHom f_d ℓ hℓ g hg 0 = Para.Hom.hom (𝟙 (paraConvObj n)) :=
      (mpcParaPowHom_def f_d ℓ hℓ g hg 0).trans
        (paraHom_eqToHom_comp_eq_of_eq (mpcParaPow_zero f_d ℓ hℓ g hg)
          (mpcParaPow_param f_d ℓ hℓ g hg 0))
    have heval : mpcParaPowHom f_d ℓ hℓ g hg 0
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) 0).dim n
          (iterParamEquiv m 0 u, x₀), x_N) =
        ConvexBifunction.id (EuclideanSpace ℝ (Fin n)) (x₀, x_N) := by
      rw [hzero]
      exact paraConv_id_apply (paraConvObj n) (iterParamEquiv m 0 u) x₀ x_N
    rw [heval]
    classical
    rw [ConvexBifunction.id_apply]
    by_cases hxx : x₀ = x_N
    · subst hxx
      simp only [↓reduceIte]
      refine le_antisymm ?_ ?_
      · exact le_iInf fun x ↦ le_iInf fun _ ↦ by simp
      · refine iInf_le_of_le (fun _ ↦ x₀) (iInf_le_of_le ⟨rfl, rfl⟩ ?_)
        simp
    · simp only [hxx, ↓reduceIte]
      symm
      refine iInf_eq_top.mpr fun x ↦ iInf_eq_top.mpr fun hx ↦ ?_
      exact False.elim (hxx (hx.1.symm.trans hx.2))
  | succ k ih =>
    rw [mpcParaPowHom_succ_apply]
    simp_rw [ih (Fin.init u), EReal.iInf_upperAdd]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun x ↦ le_iInf fun ⟨hx0, hxlast⟩ ↦ ?_
      let y : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := Fin.init x
      have hy0 : y 0 = x₀ := by
        simpa [y, Fin.init] using hx0
      have hsum_ne : (∑ i : Fin k,
          oneStepStageTerm (⇑f_d) ℓ g (Fin.init u i) (y i.castSucc) (y i.succ)) ≠ ⊥ :=
        ereal_sum_ne_bot Finset.univ fun i _ ↦ oneStepStageTerm_ne_bot _ _ _ _ _ _
      refine iInf_le_of_le (y (Fin.last k))
        (iInf_le_of_le y (iInf_le_of_le ⟨hy0, rfl⟩ ?_))
      rw [EReal.upperAdd_eq_add_of_ne_bot hsum_ne (oneStepStageTerm_ne_bot _ _ _ _ _ _),
        Fin.sum_univ_castSucc]
      have hterm_init : ∀ i : Fin k,
          oneStepStageTerm (⇑f_d) ℓ g (Fin.init u i) (y i.castSucc) (y i.succ) =
            oneStepStageTerm (⇑f_d) ℓ g (u i.castSucc)
              (x i.castSucc.castSucc) (x i.castSucc.succ) := fun i ↦ by
        simp [y, Fin.init]
      have hterm_last :
          oneStepStageTerm (⇑f_d) ℓ g (u (Fin.last k)) (y (Fin.last k)) x_N =
            oneStepStageTerm (⇑f_d) ℓ g (u (Fin.last k))
              (x (Fin.last k).castSucc) (x (Fin.last k).succ) := by
        rw [Fin.succ_last, hxlast]
        rfl
      rw [Finset.sum_congr rfl fun i _ ↦ hterm_init i, hterm_last]
    · refine le_iInf fun x_k ↦ le_iInf fun y ↦ le_iInf fun ⟨hy0, hyk⟩ ↦ ?_
      let x : Fin (k + 2) → EuclideanSpace ℝ (Fin n) := Fin.snoc y x_N
      have hx0 : x 0 = x₀ := by
        have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [h0]
        simpa [x] using hy0
      have hxlast : x (Fin.last (k + 1)) = x_N := by
        simp [x]
      have hsum_ne : (∑ i : Fin k,
          oneStepStageTerm (⇑f_d) ℓ g (Fin.init u i) (y i.castSucc) (y i.succ)) ≠ ⊥ :=
        ereal_sum_ne_bot Finset.univ fun i _ ↦ oneStepStageTerm_ne_bot _ _ _ _ _ _
      refine iInf_le_of_le x (iInf_le_of_le ⟨hx0, hxlast⟩ ?_)
      rw [EReal.upperAdd_eq_add_of_ne_bot hsum_ne (oneStepStageTerm_ne_bot _ _ _ _ _ _),
        Fin.sum_univ_castSucc]
      have hterm_init : ∀ i : Fin k,
          oneStepStageTerm (⇑f_d) ℓ g (u i.castSucc)
              (x i.castSucc.castSucc) (x i.castSucc.succ) =
            oneStepStageTerm (⇑f_d) ℓ g (Fin.init u i) (y i.castSucc) (y i.succ) := fun i ↦ by
        dsimp only [x, Fin.init]
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hterm_last :
          oneStepStageTerm (⇑f_d) ℓ g (u (Fin.last k))
              (x (Fin.last k).castSucc) (x (Fin.last k).succ) =
            oneStepStageTerm (⇑f_d) ℓ g (u (Fin.last k)) x_k x_N := by
        rw [Fin.succ_last]
        simp [x, hyk]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm_init i, hterm_last]

/-- Trajectory stage-sum infimum representation of `(mpcParaPow N).hom`: evaluating `(U, G)^N` at
encoded control sequence `u` and boundary states `(x₀, x_N)` minimizes the `N`-stage indicator-sum
objective over trajectories `x : Fin (N + 1) → ℝ^n` with fixed endpoints `(x₀, x_N)`. -/
theorem mpcParaPow_apply_trajectory_iInf (N : ℕ)
    (u : Fin N → EuclideanSpace ℝ (Fin m))
    (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (mpcParaPow f_d ℓ hℓ g hg N).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg N).param.dim n
          (mpcParaPowParamEquiv f_d ℓ hℓ g hg N u, x₀), x_N) =
      ⨅ (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
        (_ : x 0 = x₀ ∧ x (Fin.last N) = x_N),
        ∑ i : Fin N, oneStepStageTerm (⇑f_d) ℓ g (u i) (x i.castSucc) (x i.succ) :=
  (mpcParaPow_hom_apply_eq_mpcParaPowHom f_d ℓ hℓ g hg N u x₀ x_N).trans
    (mpcParaPowHom_apply_trajectory_iInf f_d ℓ hℓ g hg N u x₀ x_N)

/-- Interior-state infimum formula for `mpcParaPowHom (k + 1)` over `x_int : Fin k → ℝ^n`. -/
theorem mpcParaPowHom_succ_apply_interior_iInf (k : ℕ)
    (u : Fin (k + 1) → EuclideanSpace ℝ (Fin m))
    (x₀ x_last : EuclideanSpace ℝ (Fin n)) :
    mpcParaPowHom f_d ℓ hℓ g hg (k + 1)
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) (k + 1)).dim n
          (iterParamEquiv m (k + 1) u, x₀), x_last) =
      ⨅ x_int : Fin k → EuclideanSpace ℝ (Fin n),
        ∑ i : Fin (k + 1),
          oneStepStageTerm (⇑f_d) ℓ g (u i)
            (assembleTrajectory x₀ x_int x_last i.castSucc)
            (assembleTrajectory x₀ x_int x_last i.succ) := by
  rw [mpcParaPowHom_apply_trajectory_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x_int ↦ ?_
    exact iInf_le_of_le (assembleTrajectory x₀ x_int x_last)
      (iInf_le _ ⟨assembleTrajectory_zero x₀ x_int x_last,
        assembleTrajectory_last x₀ x_int x_last⟩)
  · refine le_iInf fun x ↦ le_iInf fun ⟨hx0, hxlast⟩ ↦ ?_
    let x_int : Fin k → EuclideanSpace ℝ (Fin n) := Fin.tail (Fin.init x)
    have hxeq : assembleTrajectory x₀ x_int x_last = x := by
      rw [assembleTrajectory]
      have hcons : Fin.cons x₀ x_int = Fin.init x := by
        have hinit0 : Fin.init x 0 = x₀ := by simpa [Fin.init] using hx0
        rw [← hinit0]
        exact Fin.cons_self_tail (Fin.init x)
      rw [hcons, ← hxlast]
      exact Fin.snoc_init_self x
    simpa [hxeq] using iInf_le
      (fun y : Fin k → EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin (k + 1),
          oneStepStageTerm (⇑f_d) ℓ g (u i)
            (assembleTrajectory x₀ y x_last i.castSucc)
            (assembleTrajectory x₀ y x_last i.succ)) x_int

/-- Interior-state infimum formula for `(mpcParaPow (k + 1)).hom` over `x_int : Fin k → ℝ^n`,
expressing `(U, G)^{k+1}` as an infimum over intermediate states `x_1, …, x_k` with fixed boundary
states `x₀` and `x_last`. -/
theorem mpcParaPow_succ_apply_interior_iInf (k : ℕ)
    (u : Fin (k + 1) → EuclideanSpace ℝ (Fin m))
    (x₀ x_last : EuclideanSpace ℝ (Fin n)) :
    (mpcParaPow f_d ℓ hℓ g hg (k + 1)).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg (k + 1)).param.dim n
          (mpcParaPowParamEquiv f_d ℓ hℓ g hg (k + 1) u, x₀), x_last) =
      ⨅ x_int : Fin k → EuclideanSpace ℝ (Fin n),
        ∑ i : Fin (k + 1),
          oneStepStageTerm (⇑f_d) ℓ g (u i)
            (assembleTrajectory x₀ x_int x_last i.castSucc)
            (assembleTrajectory x₀ x_int x_last i.succ) :=
  (mpcParaPow_hom_apply_eq_mpcParaPowHom f_d ℓ hℓ g hg (k + 1) u x₀ x_last).trans
    (mpcParaPowHom_succ_apply_interior_iInf f_d ℓ hℓ g hg k u x₀ x_last)

omit hℓ hg in
private lemma sum_oneStepStageTerm_eq_ite {N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin m))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin N, oneStepStageTerm (⇑f_d) ℓ g (u i) (x i.castSucc) (x i.succ)) =
      (by
        classical
        exact if ∀ i : Fin N, x i.succ = f_d (x i.castSucc, u i) ∧ g (x i.castSucc, u i) ≤ 0 then
          (mpcHorizonObjective ℓ N x u : EReal)
        else ⊤) := by
  classical
  by_cases hall : ∀ i : Fin N, x i.succ = f_d (x i.castSucc, u i) ∧ g (x i.castSucc, u i) ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, mpcHorizonObjective_apply, ereal_coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [oneStepStageTerm_eq_ite]
    simp [hall i]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    refine ereal_sum_eq_top_of_mem_top Finset.univ
      (fun i _ ↦ oneStepStageTerm_ne_bot _ _ _ _ _ _) (Finset.mem_univ i₀) ?_
    rw [oneStepStageTerm_eq_ite]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hi₀ h.1 h.2)

/-- Deterministic trajectory-rollout characterization of `(mpcParaPow N).hom`: at control sequence
`u` and boundary states `(x₀, x_N)`, it equals `(mpcHorizonObjective ℓ N (rolloutState f_d x₀ u) u)`
guarded by terminal matching `rolloutState f_d x₀ u (Fin.last N) = x_N` and stagewise inequality
feasibility along the rollout. -/
theorem mpcParaPow_apply_rollout (N : ℕ)
    (u : Fin N → EuclideanSpace ℝ (Fin m))
    (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (mpcParaPow f_d ℓ hℓ g hg N).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg N).param.dim n
          (mpcParaPowParamEquiv f_d ℓ hℓ g hg N u, x₀), x_N) =
      ⨅ (_ : rolloutState (⇑f_d) x₀ u (Fin.last N) = x_N ∧
          ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0),
        (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal) := by
  rw [mpcParaPow_apply_trajectory_iInf]
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨hlast, hg_all⟩ ↦ ?_
    refine iInf_le_of_le (rolloutState (⇑f_d) x₀ u)
      (iInf_le_of_le ⟨rolloutState_zero (⇑f_d) x₀ u, hlast⟩ ?_)
    rw [sum_oneStepStageTerm_eq_ite f_d ℓ g u (rolloutState (⇑f_d) x₀ u)]
    have hstep : ∀ i : Fin N,
        rolloutState (⇑f_d) x₀ u i.succ = f_d (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ∧
          g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0 :=
      fun i ↦ ⟨rolloutState_succ (⇑f_d) x₀ u i, hg_all i⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hstep h]
  · refine le_iInf fun x ↦ le_iInf fun ⟨hx0, hxlast⟩ ↦ ?_
    rw [sum_oneStepStageTerm_eq_ite f_d ℓ g u x]
    by_cases hstep : ∀ i : Fin N, x i.succ = f_d (x i.castSucc, u i) ∧ g (x i.castSucc, u i) ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hstep h]
      have hxeq : x = rolloutState (⇑f_d) x₀ u :=
        eq_rolloutState_of_dynamics hx0 fun i ↦ (hstep i).1
      subst hxeq
      exact iInf_le
        (fun _ : rolloutState (⇑f_d) x₀ u (Fin.last N) = x_N ∧
            ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0 ↦
          (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal))
        ⟨hxlast, fun i ↦ (hstep i).2⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstep]
      exact le_top

/-- Piecewise `if ... then ... else ⊤` deterministic rollout evaluation of `(mpcParaPow N).hom`. -/
theorem mpcParaPow_apply_rollout_ite (N : ℕ)
    (u : Fin N → EuclideanSpace ℝ (Fin m))
    (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (mpcParaPow f_d ℓ hℓ g hg N).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg N).param.dim n
          (mpcParaPowParamEquiv f_d ℓ hℓ g hg N u, x₀), x_N) =
      (by
        classical
        exact if rolloutState (⇑f_d) x₀ u (Fin.last N) = x_N ∧
            ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0 then
          (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal)
        else ⊤) := by
  classical
  rw [mpcParaPow_apply_rollout]
  by_cases h : rolloutState (⇑f_d) x₀ u (Fin.last N) = x_N ∧
      ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0
  · rw [iInf_pos h, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  · rw [iInf_neg h, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Minimizing `(mpcParaPow N).hom` over control sequences `u : Fin N → ℝ^m` and terminal states
`x_N ∈ ℝ^n` recovers the exact finite-horizon MPC optimal value `mpcHorizonValue`. -/
theorem iInf_mpcParaPow_controls_eq_mpcHorizonValue (N : ℕ)
    (x_init : EuclideanSpace ℝ (Fin n)) :
    (⨅ (u : Fin N → EuclideanSpace ℝ (Fin m)) (x_N : EuclideanSpace ℝ (Fin n)),
      (mpcParaPow f_d ℓ hℓ g hg N).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg N).param.dim n
          (mpcParaPowParamEquiv f_d ℓ hℓ g hg N u, x_init), x_N)) =
      mpcHorizonValue (⇑f_d) ℓ g N x_init := by
  rw [mpcHorizonValue_eq_iInf_controls]
  refine iInf_congr fun u ↦ le_antisymm ?_ ?_
  · refine le_iInf fun hu ↦ ?_
    refine iInf_le_of_le (rolloutState (⇑f_d) x_init u (Fin.last N)) ?_
    rw [mpcParaPow_apply_rollout]
    exact iInf_le _ ⟨rfl, hu⟩
  · refine le_iInf fun x_N ↦ ?_
    rw [mpcParaPow_apply_rollout]
    exact le_iInf fun ⟨_, hu⟩ ↦ iInf_le _ hu

/-- Deterministic trajectory-rollout characterization of `mpcParaPowHom N` directly on
`iterParamEquiv m N u`. -/
theorem mpcParaPowHom_apply_rollout (N : ℕ)
    (u : Fin N → EuclideanSpace ℝ (Fin m))
    (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    mpcParaPowHom f_d ℓ hℓ g hg N
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) N).dim n
          (iterParamEquiv m N u, x₀), x_N) =
      ⨅ (_ : rolloutState (⇑f_d) x₀ u (Fin.last N) = x_N ∧
          ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0),
        (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal) :=
  (mpcParaPow_hom_apply_eq_mpcParaPowHom f_d ℓ hℓ g hg N u x₀ x_N).symm.trans
    (mpcParaPow_apply_rollout f_d ℓ hℓ g hg N u x₀ x_N)

/-- Piecewise `if ... then ... else ⊤` deterministic rollout evaluation of `mpcParaPowHom N` on
`iterParamEquiv m N u`. -/
theorem mpcParaPowHom_apply_rollout_ite (N : ℕ)
    (u : Fin N → EuclideanSpace ℝ (Fin m))
    (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    mpcParaPowHom f_d ℓ hℓ g hg N
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) N).dim n
          (iterParamEquiv m N u, x₀), x_N) =
      (by
        classical
        exact if rolloutState (⇑f_d) x₀ u (Fin.last N) = x_N ∧
            ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0 then
          (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal)
        else ⊤) :=
  (mpcParaPow_hom_apply_eq_mpcParaPowHom f_d ℓ hℓ g hg N u x₀ x_N).symm.trans
    (mpcParaPow_apply_rollout_ite f_d ℓ hℓ g hg N u x₀ x_N)

/-- Minimizing `mpcParaPowHom N` over control sequences `u : Fin N → ℝ^m` (via `iterParamEquiv`)
and terminal states `x_N ∈ ℝ^n` recovers `mpcHorizonValue`. -/
theorem iInf_mpcParaPowHom_controls_eq_mpcHorizonValue (N : ℕ)
    (x_init : EuclideanSpace ℝ (Fin n)) :
    (⨅ (u : Fin N → EuclideanSpace ℝ (Fin m)) (x_N : EuclideanSpace ℝ (Fin n)),
      mpcParaPowHom f_d ℓ hℓ g hg N
        (euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) N).dim n
          (iterParamEquiv m N u, x_init), x_N)) =
      mpcHorizonValue (⇑f_d) ℓ g N x_init := by
  simp_rw [← mpcParaPow_hom_apply_eq_mpcParaPowHom f_d ℓ hℓ g hg N]
  exact iInf_mpcParaPow_controls_eq_mpcHorizonValue f_d ℓ hℓ g hg N x_init

/-- Minimizing `(mpcParaPow N).hom` directly over its iterated parameter space
`(mpcParaPow N).param.space` and terminal state `x_N ∈ ℝ^n` recovers `mpcHorizonValue`. -/
theorem iInf_mpcParaPow_param_eq_mpcHorizonValue (N : ℕ)
    (x_init : EuclideanSpace ℝ (Fin n)) :
    (⨅ (p : (mpcParaPow f_d ℓ hℓ g hg N).param.space) (x_N : EuclideanSpace ℝ (Fin n)),
      (mpcParaPow f_d ℓ hℓ g hg N).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg N).param.dim n (p, x_init),
          x_N)) =
      mpcHorizonValue (⇑f_d) ℓ g N x_init := by
  rw [← (mpcParaPowParamEquiv f_d ℓ hℓ g hg N).toEquiv.iInf_congr fun _ ↦ rfl]
  exact iInf_mpcParaPow_controls_eq_mpcHorizonValue f_d ℓ hℓ g hg N x_init

/-- Minimizing `(mpcParaPow N).hom` over parameters and terminal states recovers the moving-horizon
MPC optimal value `movingHorizonValue` at any current timestep `k`. -/
theorem iInf_mpcParaPow_param_eq_movingHorizonValue (k N : ℕ)
    (x_init : EuclideanSpace ℝ (Fin n)) :
    (⨅ (p : (mpcParaPow f_d ℓ hℓ g hg N).param.space) (x_N : EuclideanSpace ℝ (Fin n)),
      (mpcParaPow f_d ℓ hℓ g hg N).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg N).param.dim n (p, x_init),
          x_N)) =
      movingHorizonValue (⇑f_d) ℓ g k N x_init :=
  (iInf_mpcParaPow_param_eq_mpcHorizonValue f_d ℓ hℓ g hg N x_init).trans
    (movingHorizonValue_eq_mpcHorizonValue (⇑f_d) ℓ g k N x_init).symm

/-- Minimizing `(mpcParaPow N).hom` over parameters and terminal states recovers the
receding-horizon MPC optimal value `recedingHorizonValue` from timestep `k` to `k + N`. -/
theorem iInf_mpcParaPow_param_eq_recedingHorizonValue (k N : ℕ)
    (x_init : EuclideanSpace ℝ (Fin n)) :
    (⨅ (p : (mpcParaPow f_d ℓ hℓ g hg N).param.space) (x_N : EuclideanSpace ℝ (Fin n)),
      (mpcParaPow f_d ℓ hℓ g hg N).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg N).param.dim n (p, x_init),
          x_N)) =
      recedingHorizonValue (⇑f_d) ℓ g k (k + N) x_init :=
  (iInf_mpcParaPow_param_eq_mpcHorizonValue f_d ℓ hℓ g hg N x_init).trans
    (recedingHorizonValue_eq_mpcHorizonValue (⇑f_d) ℓ g k N x_init).symm

/-- When `f_d` is affine and `ℓ` and `g` are convex, the optimal value function
`mpcHorizonValue (⇑f_d) ℓ g N` has convex epigraph as a function of the initial state `x_init`. -/
theorem convex_epigraph_mpcHorizonValue (N : ℕ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      mpcHorizonValue (⇑f_d) ℓ g N q.1 ≤ (q.2 : EReal)} := by
  let P := (mpcParaPow f_d ℓ hℓ g hg N).param
  let B := (mpcParaPow f_d ℓ hℓ g hg N).hom
  let swapInput : EuclideanSpace ℝ (Fin n) × (P.space × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      (P ⊗ ConvObj.mk n).space × EuclideanSpace ℝ (Fin n) :=
    ((euclideanDirectSumEquiv P.dim n).toLinearMap.comp
      ((LinearMap.fst ℝ P.space (EuclideanSpace ℝ (Fin n))).comp
        (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (P.space × EuclideanSpace ℝ (Fin n))) |>.prod
        (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (P.space × EuclideanSpace ℝ (Fin n))))).prod
      ((LinearMap.snd ℝ P.space (EuclideanSpace ℝ (Fin n))).comp
        (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (P.space × EuclideanSpace ℝ (Fin n))))
  let H : EuclideanSpace ℝ (Fin n) × (P.space × EuclideanSpace ℝ (Fin n)) → EReal :=
    fun z ↦ B (swapInput z)
  have hH : Convex ℝ
      {q : (EuclideanSpace ℝ (Fin n) × (P.space × EuclideanSpace ℝ (Fin n))) × ℝ |
        H q.1 ≤ (q.2 : EReal)} :=
    B.convex_epigraph.linear_preimage (swapInput.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have hinf := EReal.convex_epigraph_iInf_snd (H := H) hH
  convert hinf using 1
  ext ⟨x_init, t⟩
  simp only [Set.mem_ofPred_eq, ← iInf_mpcParaPow_param_eq_mpcHorizonValue f_d ℓ hℓ g hg N x_init,
    iInf_prod]
  rfl

/-- Epigraph convexity of `movingHorizonValue` in the initial state `x_init` under affine dynamics
and convex stage costs and constraints. -/
theorem convex_epigraph_movingHorizonValue (k N : ℕ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      movingHorizonValue (⇑f_d) ℓ g k N q.1 ≤ (q.2 : EReal)} := by
  simpa only [movingHorizonValue_eq_mpcHorizonValue] using
    convex_epigraph_mpcHorizonValue f_d ℓ hℓ g hg N

/-- Epigraph convexity of `recedingHorizonValue` from `k` to `k + N` in the initial state `x_init`
under affine dynamics and convex stage costs and constraints. -/
theorem convex_epigraph_recedingHorizonValue (k N : ℕ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      recedingHorizonValue (⇑f_d) ℓ g k (k + N) q.1 ≤ (q.2 : EReal)} := by
  simpa only [recedingHorizonValue_eq_mpcHorizonValue] using
    convex_epigraph_mpcHorizonValue f_d ℓ hℓ g hg N

end ConvexOneStep

/-! ### Convexity of the multistage MPC feasible set and horizon objective -/

section ConvexMultistage

/-- When `f_d` is affine and `g` is convex, the set of feasible state-control trajectory pairs
`(x, u)` satisfying `mpcTrajectoryFeasible (⇑f_d) g N x_init x u` is convex for every horizon `N`
and initial state `x_init`. -/
theorem convex_mpcTrajectoryFeasible {n m p : ℕ}
    (f_d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (hg : ConvexOn ℝ Set.univ g) (N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ {xu : (Fin (N + 1) → EuclideanSpace ℝ (Fin n)) ×
      (Fin N → EuclideanSpace ℝ (Fin m)) |
      mpcTrajectoryFeasible (⇑f_d) g N x_init xu.1 xu.2} := by
  rintro ⟨x₁, u₁⟩ h₁ ⟨x₂, u₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, mpcTrajectoryFeasible_iff] at h₁ h₂ ⊢
  refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
  · calc
      (a • x₁ + b • x₂) 0 = a • x₁ 0 + b • x₂ 0 := rfl
      _ = a • x_init + b • x_init := by rw [h₁.1, h₂.1]
      _ = (a + b) • x_init := (add_smul a b x_init).symm
      _ = x_init := by rw [hab, one_smul]
  · have hcomb := affineMap_combo f_d (z₁ := (x₁ i.castSucc, u₁ i))
      (z₂ := (x₂ i.castSucc, u₂ i)) hab
    calc
      (a • x₁ + b • x₂) i.succ = a • x₁ i.succ + b • x₂ i.succ := rfl
      _ = a • f_d (x₁ i.castSucc, u₁ i) + b • f_d (x₂ i.castSucc, u₂ i) := by
        rw [(h₁.2 i).1, (h₂.2 i).1]
      _ = f_d ((a • x₁ + b • x₂) i.castSucc, (a • u₁ + b • u₂) i) := hcomb.symm
  · exact convex_sublevel_of_convexOn_euclidean g hg (h₁.2 i).2 (h₂.2 i).2 ha hb hab

/-- When the stage cost `ℓ` is convex on `Set.univ`, the multistage horizon objective
`mpcHorizonObjective ℓ N` is jointly convex in `(x, u)`. -/
theorem convexOn_mpcHorizonObjective {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hℓ : ConvexOn ℝ Set.univ ℓ) (N : ℕ) :
    ConvexOn ℝ Set.univ
      (fun xu : (Fin (N + 1) → EuclideanSpace ℝ (Fin n)) ×
          (Fin N → EuclideanSpace ℝ (Fin m)) ↦
        mpcHorizonObjective ℓ N xu.1 xu.2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [mpcHorizonObjective_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using hℓ.2 (Set.mem_univ (z₁.1 i.castSucc, z₁.2 i))
    (Set.mem_univ (z₂.1 i.castSucc, z₂.2 i)) ha hb hab

end ConvexMultistage

end Papers.arxiv_2305_03820
