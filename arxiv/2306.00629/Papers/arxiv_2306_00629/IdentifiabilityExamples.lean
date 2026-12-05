module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_00629.Identifiability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Identifiability Examples and Section 4.2 / Appendix C Errata Disproofs

Formalization of the two worked Section 4.2 identifiability examples (`\label{ex:1}` and the
2-norm versus entropy comparison) together with explicit counterexamples witnessing the sharp
regularity/qualification hypotheses and dimension formula corrections in Section 4.2 and Appendix C
of Schlaginhaufen and Kamgarpour, *"Identifiability and Generalizability in Constrained Inverse
Reinforcement Learning"* (`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.example_constrained_entropy`: Example 4.4, a
  1-state 2-action CMDP with active safety constraint $\mu(a_1) \le 3/4$, showing $\mathbf{r}^E
  \notin \mathsf{IRL}_{\mathcal{M}}(\boldsymbol{\mu}^E) = \{\nabla f(\boldsymbol{\mu}^E)\} +
  \mathcal{U}$ while $\mathbf{r}^E \in \mathsf{IRL}_{\mathcal{F}}(\boldsymbol{\mu}^E) =
  \{\nabla f(\boldsymbol{\mu}^E)\} + \mathcal{U} + \mathcal{C}(\boldsymbol{\mu}^E)$.
- `Papers.arxiv_2306_00629.example_two_norm_vs_entropy`: Section 4.2 comparison on the same
  unconstrained 1-state 2-action MDP between Shannon entropy regularization (interior optimum,
  identifiable up to $\mathcal{U}$) and squared $2$-norm regularization (boundary optimum
  $\mathbf{e}_{a_1}$, active nonnegativity cone $\mathcal{E}(\boldsymbol{\mu}^E_2) =
  \mathrm{cone}(-\mathbf{e}_{a_0})$).
- `Papers.arxiv_2306_00629.exists_identifiability_fails_without_relint_inter`: counterexample
  showing Theorem 4.5 / Appendix C.3 fails when $\mathcal{F} \cap \mathbf{relint}\,\mathcal{X} =
  \emptyset$, even under `HasStrictSlater` and continuous convex $f$ on closed convex $\mathcal{X}
  \supseteq \Delta_{\mathcal{S} \times \mathcal{A}}$.
- `Papers.arxiv_2306_00629.exists_cor_essential_smoothness_fails_when_inter_interior_empty`:
  counterexample showing Corollary 4.10 fails when $\mathcal{F} \cap \mathbf{int}\,\mathcal{X} =
  \emptyset$, even when $f = 0$ vacuously satisfies `EssentialSmoothOn` on $\mathcal{X} =
  \Delta_{\mathcal{S} \times \mathcal{A}}$.
- `Papers.arxiv_2306_00629.exists_finrank_ker_sasRewardOp_ne_paper_formula`: witness on
  $|\mathcal{S}| = |\mathcal{A}| = 2$ showing $\dim(\ker \mathbf{A}) = 4 \ne 2(2 \cdot 2 - 1)$
  against the preprint's Appendix C.4 formula $n(nm - 1)$.

## Source correspondence

- Section 4.2: `example_constrained_entropy`.
- Section 4.2 (2-norm vs. entropy example): `example_two_norm_vs_entropy`.
- Section 4.2 & Appendix C.3–C.5:
  `exists_identifiability_fails_without_relint_inter`,
  `exists_cor_essential_smoothness_fails_when_inter_interior_empty`,
  `exists_finrank_ker_sasRewardOp_ne_paper_formula`.

## Formalization Notes

- Theorem 4.5 / Appendix C.3: the proof assumes $\mathbf{relint}\,\mathcal{F} \cap
  \mathbf{relint}\,\mathcal{X} = \mathbf{relint}\,\mathcal{F} \ne \emptyset$, which fails when
  $\mathcal{M} \subseteq \partial\mathcal{X}$ (`exists_identifiability_fails_without_relint_inter`).
- Corollary 4.10: the statement omits $\mathcal{F} \cap \mathbf{int}\,\mathcal{X} \ne \emptyset$;
  without it, `EssentialSmoothOn` can hold vacuously (`interior X = ∅`) and optimal occupancy
  measures can lie in $\mathbf{relbd}\,\mathcal{M}$
  (`exists_cor_essential_smoothness_fails_when_inter_interior_empty`).
- Appendix C.4: the preprint writes $\dim(\ker \mathbf{A}) =
  n(nm - 1)$ instead of $nm(n - 1)$ (`exists_finrank_ker_sasRewardOp_ne_paper_formula`).
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace Metric Set
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Private Helpers for 1-State 2-Action Examples and 2-Norm Calculus -/

section Helpers

private lemma unit_bellmanFlowSet_eq_probSimplex {γ : ℝ} (hγ₁ : γ < 1) :
    bellmanFlowSet (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) γ =
      probSimplex (Unit × Fin 2) := by
  ext μ
  rw [mem_bellmanFlowSet_iff, mem_probSimplex_iff]
  refine and_congr_right fun _ ↦ ?_
  have hflow : ⟪flowCol (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) γ (), μ⟫_ℝ =
      (1 - γ) * ∑ sa : Unit × Fin 2, μ sa := by
    rw [inner_flowCol_eq, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, PMF.pure_apply,
      ↓reduceIte, ENNReal.toReal_one, mul_one]
    ring
  refine ⟨fun h ↦ mul_left_cancel₀ (sub_ne_zero.2 hγ₁.ne') ?_,
    fun hsum _ ↦ by rw [hflow, hsum, mul_one]; simp⟩
  have h0 := h ()
  rw [hflow] at h0
  simpa only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one] using
    h0.trans (mul_one _).symm

private lemma mem_unit_probSimplex_iff (μ : EuclideanSpace ℝ (Unit × Fin 2)) :
    μ ∈ probSimplex (Unit × Fin 2) ↔
      0 ≤ μ ((), 0) ∧ 0 ≤ μ ((), 1) ∧ μ ((), 0) + μ ((), 1) = 1 := by
  rw [mem_probSimplex_iff, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
    Fin.isValue]
  exact ⟨fun ⟨hnn, hsum⟩ ↦ ⟨hnn ((), 0), hnn ((), 1), hsum⟩,
    fun ⟨h0, h1, hsum⟩ ↦ ⟨fun ⟨⟨⟩, a⟩ ↦ by fin_cases a <;> assumption, hsum⟩⟩

private lemma unit_eq_of_mem_potentialShapingSubspace {γ : ℝ} (hγ₁ : γ < 1)
    {u : EuclideanSpace ℝ (Unit × Fin 2)}
    (hu : u ∈ potentialShapingSubspace (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) γ) :
    u ((), (0 : Fin 2)) = u ((), (1 : Fin 2)) := by
  have hM := unit_bellmanFlowSet_eq_probSimplex hγ₁
  have hb0 : basisVec ((), (0 : Fin 2)) ∈
      bellmanFlowSet (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) γ := by
    rw [hM, mem_unit_probSimplex_iff]
    simp [basisVec_apply]
  have hb1 : basisVec ((), (1 : Fin 2)) ∈
      bellmanFlowSet (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) γ := by
    rw [hM, mem_unit_probSimplex_iff]
    simp [basisVec_apply]
  have hzero := inner_sub_eq_zero_of_mem_potentialShapingSubspace
    (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) γ hb1 hb0 hu
  rw [inner_sub_right, inner_basisVec_right, inner_basisVec_right] at hzero
  linarith

private lemma three_lt_exp_two : (3 : ℝ) < Real.exp 2 := by
  have hexp : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

private lemma strictConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hnorm_sq : ∀ z : E, ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := fun z ↦ (real_inner_self_eq_norm_sq z).symm
  have hdiff_pos : 0 < ⟪x - y, x - y⟫_ℝ := by
    rw [← hnorm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))
  have hid : (a + b) * (a * ⟪x, x⟫_ℝ + b * ⟪y, y⟫_ℝ) - ⟪a • x + b • y, a • x + b • y⟫_ℝ =
      a * b * ⟪x - y, x - y⟫_ℝ := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
    ring
  rw [hab, one_mul] at hid
  have hmul_pos : 0 < a * b * ⟪x - y, x - y⟫_ℝ := mul_pos (mul_pos ha hb) hdiff_pos
  simp only [smul_eq_mul, hnorm_sq]
  linarith

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun y : E ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show (fun y : E ↦ ‖y‖ ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 from
      funext fun y ↦ by ring]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1 / 2 : ℝ)
  convert h using 1
  ext y
  simp only [toDual_apply_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change ⟪x, y⟫_ℝ = (1 / 2 : ℝ) * (2 * ⟪x, y⟫_ℝ)
  ring

private lemma unit_constrained_hasStrictSlater {γ : ℝ} (hγ₁ : γ < 1) :
    HasStrictSlater (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) γ
      (fun (_ : Unit) ↦ basisVec ((), (1 : Fin 2))) (fun (_ : Unit) ↦ 3 / 4) := by
  let μs : EuclideanSpace ℝ (Unit × Fin 2) :=
    (1 / 2 : ℝ) • basisVec ((), (0 : Fin 2)) + (1 / 2 : ℝ) • basisVec ((), (1 : Fin 2))
  have hμs : μs ((), (0 : Fin 2)) = 1 / 2 ∧ μs ((), (1 : Fin 2)) = 1 / 2 := by
    simp [μs, basisVec_apply]
  refine ⟨μs, ⟨(unit_bellmanFlowSet_eq_probSimplex hγ₁) ▸
      (mem_unit_probSimplex_iff μs).2 ⟨by linarith, by linarith, by linarith⟩,
    fun _ ↦ by simp only [inner_basisVec_left, hμs.2]; norm_num⟩,
    fun ⟨⟨⟩, a⟩ ↦ ?_, fun _ ↦ by simp only [inner_basisVec_left, hμs.2]; norm_num⟩
  fin_cases a <;> [change 0 < μs ((), 0); change 0 < μs ((), 1)] <;> linarith

private lemma unit_empty_activeCostCone_eq (μ : EuclideanSpace ℝ (Unit × Fin 2)) :
    activeCostCone (Empty.elim : Empty → EuclideanSpace ℝ (Unit × Fin 2)) Empty.elim μ = {0} :=
  activeCostCone_eq_singleton_zero (Empty.elim : Empty → EuclideanSpace ℝ (Unit × Fin 2))
    Empty.elim (Set.eq_empty_of_forall_notMem fun k _ ↦ k.elim)

private lemma sum_unit_add_smul_basisVec0 (μ : EuclideanSpace ℝ (Unit × Fin 2)) (c : ℝ) :
    ∑ sa : Unit × Fin 2, (μ + c • basisVec ((), (0 : Fin 2))) sa =
      (∑ sa : Unit × Fin 2, μ sa) + c := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Fintype.sum_prod_type]
  simp [basisVec_apply]

end Helpers

/-! ### Section 4.2 Examples -/

section Examples

/-- **Constrained entropy example**: single-state 2-action CMDP with active safety constraint
$\boldsymbol{\mu}(a_1) \le 3/4$, Shannon entropy regularizer $f = \mathrm{entropyReg}\,1$,
true reward $\mathbf{r}^E = (0, 2)$, and expert occupancy measure $\boldsymbol{\mu}^E =
(1/4, 3/4)$. The strict Slater condition holds, $\boldsymbol{\mu}^E \in
\mathsf{RL}_{\mathcal{F}}(\mathbf{r}^E)$, $\mathsf{IRL}_{\mathcal{M}}(\boldsymbol{\mu}^E) =
\{\nabla f(\boldsymbol{\mu}^E)\} + \mathcal{U}$ does not contain $\mathbf{r}^E$, while
$\mathsf{IRL}_{\mathcal{F}}(\boldsymbol{\mu}^E) = \{\nabla f(\boldsymbol{\mu}^E)\} + \mathcal{U}
+ \mathcal{C}(\boldsymbol{\mu}^E)$ contains $\mathbf{r}^E$ with active cost cone
$\mathcal{C}(\boldsymbol{\mu}^E) = \{c\,\mathbf{e}_{a_1} : c \ge 0\}$. -/
theorem example_constrained_entropy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
    let ν₀ : PMF Unit := PMF.pure ()
    let Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2) := fun _ ↦ basisVec ((), (1 : Fin 2))
    let b : Unit → ℝ := fun _ ↦ 3 / 4
    let rE : EuclideanSpace ℝ (Unit × Fin 2) := (2 : ℝ) • basisVec ((), (1 : Fin 2))
    let f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ := entropyReg 1
    let μE : EuclideanSpace ℝ (Unit × Fin 2) :=
      (1 / 4 : ℝ) • basisVec ((), (0 : Fin 2)) + (3 / 4 : ℝ) • basisVec ((), (1 : Fin 2))
    HasStrictSlater P ν₀ γ Ψ b ∧
      μE ∈ rlSet P ν₀ γ Ψ b f rE ∧
      unrestrictedUnconstrainedIRLSet P ν₀ γ f μE =
        {gradient f μE} +
          (potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) ∧
      rE ∉ unrestrictedUnconstrainedIRLSet P ν₀ γ f μE ∧
      unrestrictedIRLSet P ν₀ γ Ψ b f μE =
        {gradient f μE} +
          ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) +
            activeCostCone Ψ b μE) ∧
      rE ∈ unrestrictedIRLSet P ν₀ γ Ψ b f μE ∧
      activeCostCone Ψ b μE = {(c : ℝ) • basisVec ((), (1 : Fin 2)) | c ≥ 0} := by
  intro P ν₀ Ψ b rE f μE
  have hM := unit_bellmanFlowSet_eq_probSimplex hγ₁
  have hslater : HasStrictSlater P ν₀ γ Ψ b := unit_constrained_hasStrictSlater hγ₁
  have hμE : μE ((), (0 : Fin 2)) = 1 / 4 ∧ μE ((), (1 : Fin 2)) = 3 / 4 := by
    simp [μE, basisVec_apply]
  have hμE_M : μE ∈ bellmanFlowSet P ν₀ γ :=
    hM ▸ (mem_unit_probSimplex_iff μE).2 ⟨by linarith, by linarith, by linarith⟩
  have hμE_F : μE ∈ feasibleSet P ν₀ γ Ψ b :=
    ⟨hμE_M, fun _ ↦ by simp only [Ψ, b, inner_basisVec_left, hμE.2]; rfl⟩
  have hμE_pos : ∀ sa : Unit × Fin 2, 0 < μE sa := fun ⟨⟨⟩, a⟩ ↦ by
    fin_cases a <;> [change 0 < μE ((), 0); change 0 < μE ((), 1)] <;> linarith
  have hμE_int : μE ∈ interior (nonnegOrthant (Unit × Fin 2)) :=
    (mem_interior_nonnegOrthant_iff μE).2 hμE_pos
  have hsum_μE : stateSum μE () = 1 := by rw [stateSum_apply, Fin.sum_univ_two]; linarith
  have hgrad_vec : gradient f μE =
      toEuclid fun sa : Unit × Fin 2 ↦ (1 : ℝ) * Real.log (condActionDist μE sa.1 sa.2) :=
    (hasGradientAt_entropyReg 1 hμE_int).gradient
  have hgrad0 : gradient f μE ((), (0 : Fin 2)) = Real.log (1 / 4) := by
    rw [hgrad_vec, toEuclid_apply, one_mul, condActionDist_apply, hsum_μE, div_one, hμE.1]
  have hgrad1 : gradient f μE ((), (1 : Fin 2)) = Real.log (3 / 4) := by
    rw [hgrad_vec, toEuclid_apply, one_mul, condActionDist_apply, hsum_μE, div_one, hμE.2]
  have hcone : activeCostCone Ψ b μE = {(c : ℝ) • basisVec ((), (1 : Fin 2)) | c ≥ 0} := by
    have himg : Ψ '' activeSafetyIdx Ψ b μE = {basisVec ((), (1 : Fin 2))} := by
      ext v; simp [Ψ, b, hμE.2, eq_comm]
    rw [activeCostCone_def, himg]; ext v; rw [SetLike.mem_coe, PointedCone.mem_hull_singleton]; rfl
  have hlog3_lt : Real.log 3 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).2 three_lt_exp_two
  have hlog34 : Real.log (3 / 4) = Real.log 3 + Real.log (1 / 4) := by
    rw [show (3 / 4 : ℝ) = 3 * (1 / 4) by ring, Real.log_mul (by norm_num) (by norm_num)]
  have hrE_decomp : rE = gradient f μE +
      ((-Real.log (1 / 4)) • onesVec (Unit × Fin 2) +
        (2 - Real.log 3) • basisVec ((), (1 : Fin 2))) := by
    ext ⟨⟨⟩, a⟩
    fin_cases a
    · change rE ((), 0) = (gradient f μE + ((-Real.log (1 / 4)) • onesVec (Unit × Fin 2) +
        (2 - Real.log 3) • basisVec ((), (1 : Fin 2)))) ((), 0)
      simp only [rE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply, Prod.mk.injEq,
        Fin.reduceEq, and_false, ↓reduceIte, mul_zero, hgrad0, onesVec_apply, mul_one, add_zero,
        add_neg_cancel]
    · change rE ((), 1) = (gradient f μE + ((-Real.log (1 / 4)) • onesVec (Unit × Fin 2) +
        (2 - Real.log 3) • basisVec ((), (1 : Fin 2)))) ((), 1)
      simp only [rE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply, ↓reduceIte,
        mul_one, hgrad1, onesVec_apply]
      linarith
  have hrE_mem_rhs : rE ∈ {gradient f μE} +
      ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) +
        activeCostCone Ψ b μE) :=
    ⟨gradient f μE, Set.mem_singleton _,
      (-Real.log (1 / 4)) • onesVec (Unit × Fin 2) + (2 - Real.log 3) • basisVec ((), (1 : Fin 2)),
      ⟨(-Real.log (1 / 4)) • onesVec (Unit × Fin 2),
        smul_onesVec_mem_potentialShapingSubspace P hγ₁.ne _,
        (2 - Real.log 3) • basisVec ((), (1 : Fin 2)),
        hcone ▸ ⟨2 - Real.log 3, by linarith, rfl⟩, rfl⟩, hrE_decomp.symm⟩
  have hsub_grad : subdiffOn (nonnegOrthant (Unit × Fin 2)) f μE = {gradient f μE} :=
    subdiffOn_eq_singleton_gradient (convexOn_entropyReg_nonnegOrthant zero_le_one) hμE_int
      (hasGradientAt_entropyReg 1 hμE_int).differentiableAt
  have hE0 : activeNonnegCone μE = {0} := activeNonnegCone_eq_singleton_zero hμE_pos
  have hμE_rl : μE ∈ rlSet P ν₀ γ Ψ b f rE := by
    rw [mem_rlSet_iff_mem_subdiffOn_add_normalCone_of_nonnegOrthant P ν₀ γ Ψ b
      (convexOn_entropyReg_nonnegOrthant zero_le_one) hslater hμE_F, hsub_grad, hE0]
    simpa only [Set.add_singleton, add_zero, Set.image_id'] using hrE_mem_rhs
  have hIRL_constr : unrestrictedIRLSet P ν₀ γ Ψ b f μE = {gradient f μE} +
      ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) +
        activeCostCone Ψ b μE) := by
    rw [unrestrictedIRLSet_entropyReg_eq P ν₀ hγ₀ hγ₁ Ψ b one_pos hslater ⟨rE, hμE_rl⟩,
      ← hgrad_vec]
  have hslater_empty : HasStrictSlater P ν₀ γ
      (Empty.elim : Empty → EuclideanSpace ℝ (Unit × Fin 2)) Empty.elim :=
    ⟨μE, by simp [hμE_M], hμE_pos, fun k ↦ k.elim⟩
  have hμE_rl_empty : μE ∈ rlSet P ν₀ γ
      (Empty.elim : Empty → EuclideanSpace ℝ (Unit × Fin 2)) Empty.elim f (gradient f μE) := by
    rw [mem_rlSet_iff_mem_subdiffOn_add_normalCone_of_nonnegOrthant P ν₀ γ Empty.elim Empty.elim
      (convexOn_entropyReg_nonnegOrthant zero_le_one) hslater_empty (by simp [hμE_M]),
      hsub_grad, unit_empty_activeCostCone_eq, hE0]
    exact ⟨gradient f μE, Set.mem_singleton _, 0,
      ⟨0, ⟨0, Submodule.zero_mem _, 0, Set.mem_singleton _, add_zero _⟩, 0,
        Set.mem_singleton _, add_zero _⟩, add_zero _⟩
  have hIRL_unconstr : unrestrictedUnconstrainedIRLSet P ν₀ γ f μE =
      {gradient f μE} + (potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) := by
    rw [unrestrictedUnconstrainedIRLSet_def,
      unrestrictedIRLSet_entropyReg_eq P ν₀ hγ₀ hγ₁ Empty.elim Empty.elim one_pos hslater_empty
        ⟨gradient f μE, hμE_rl_empty⟩, ← hgrad_vec, unit_empty_activeCostCone_eq]
    simp only [Set.add_singleton, add_zero, Set.image_id']
  have hrE_not_mem : rE ∉ unrestrictedUnconstrainedIRLSet P ν₀ γ f μE := by
    rw [hIRL_unconstr]
    rintro ⟨g, hg, u, hu, hgu⟩
    rw [Set.mem_singleton_iff] at hg; subst hg
    have hu_eq := unit_eq_of_mem_potentialShapingSubspace hγ₁ hu
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Unit × Fin 2) ↦ v ((), (0 : Fin 2))) hgu
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Unit × Fin 2) ↦ v ((), (1 : Fin 2))) hgu
    simp only [rE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply, Prod.mk.injEq,
      Fin.reduceEq, and_false, ↓reduceIte, mul_zero, mul_one, hgrad0, hgrad1] at h0 h1
    linarith
  exact ⟨hslater, hμE_rl, hIRL_unconstr, hrE_not_mem, hIRL_constr,
    hIRL_constr.symm ▸ hrE_mem_rhs, hcone⟩

/-- **2-norm versus entropy regularization comparison**: on the unconstrained 1-state 2-action MDP
with $\gamma = 1/2$ and $\mathbf{r}^E = (0, 2)$, Shannon entropy regularization
$f_1 = \mathrm{entropyReg}\,1$ produces the strictly positive expert $\boldsymbol{\mu}_1^E =
\frac{1}{1 + e^2}\mathbf{e}_0 + \frac{e^2}{1 + e^2}\mathbf{e}_1$ with
$\mathsf{IRL}_{\mathcal{M}}(\boldsymbol{\mu}_1^E) = \{\mathbf{r}^E\} + \mathcal{U}$, whereas
squared $2$-norm regularization $f_2(\boldsymbol{\mu}) = \|\boldsymbol{\mu}\|_2^2 / 2$ produces
the boundary expert $\boldsymbol{\mu}_2^E = \mathbf{e}_1$, yielding the strictly larger IRL set
$\mathsf{IRL}_{\mathcal{M}}(\boldsymbol{\mu}_2^E) = \{\boldsymbol{\mu}_2^E\} + \mathcal{U} +
\mathrm{cone}(-\mathbf{e}_0)$ containing $\mathbf{r}^E \notin \{\boldsymbol{\mu}_2^E\} +
\mathcal{U}$. -/
theorem example_two_norm_vs_entropy :
    let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
    let ν₀ : PMF Unit := PMF.pure ()
    let γ : ℝ := 1 / 2
    let rE : EuclideanSpace ℝ (Unit × Fin 2) := (2 : ℝ) • basisVec ((), (1 : Fin 2))
    let f₁ : EuclideanSpace ℝ (Unit × Fin 2) → ℝ := entropyReg 1
    let μ₁E : EuclideanSpace ℝ (Unit × Fin 2) :=
      (1 / (1 + Real.exp 2)) • basisVec ((), (0 : Fin 2)) +
        (Real.exp 2 / (1 + Real.exp 2)) • basisVec ((), (1 : Fin 2))
    let f₂ : EuclideanSpace ℝ (Unit × Fin 2) → ℝ := fun μ ↦ ‖μ‖ ^ 2 / 2
    let μ₂E : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), (1 : Fin 2))
    (μ₁E ∈ unconstrainedRLSet P ν₀ γ f₁ rE ∧
      unrestrictedUnconstrainedIRLSet P ν₀ γ f₁ μ₁E =
        {rE} + (potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2)))) ∧
    (StrictConvexOn ℝ Set.univ f₂ ∧
      HasGradientAt f₂ μ₂E μ₂E ∧
      μ₂E ∈ unconstrainedRLSet P ν₀ γ f₂ rE ∧
      unrestrictedUnconstrainedIRLSet P ν₀ γ f₂ μ₂E =
        {μ₂E} +
          ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) +
            activeNonnegCone μ₂E) ∧
      activeNonnegCone μ₂E = {(c : ℝ) • negBasisVec ((), (0 : Fin 2)) | c ≥ 0} ∧
      rE ∈ unrestrictedUnconstrainedIRLSet P ν₀ γ f₂ μ₂E ∧
      rE ∉ {μ₂E} + (potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2)))) := by
  intro P ν₀ γ rE f₁ μ₁E f₂ μ₂E
  have hM := unit_bellmanFlowSet_eq_probSimplex (by norm_num : γ < 1)
  have hdenom : 0 < 1 + Real.exp 2 := by positivity
  have hμ₁ : μ₁E ((), (0 : Fin 2)) = 1 / (1 + Real.exp 2) ∧
      μ₁E ((), (1 : Fin 2)) = Real.exp 2 / (1 + Real.exp 2) := by
    simp [μ₁E, basisVec_apply]
  have hμ₁_sum : μ₁E ((), (0 : Fin 2)) + μ₁E ((), (1 : Fin 2)) = 1 := by
    rw [hμ₁.1, hμ₁.2]
    field_simp [hdenom.ne']
  have hμ₁_M : μ₁E ∈ bellmanFlowSet P ν₀ γ :=
    hM ▸ (mem_unit_probSimplex_iff μ₁E).2 ⟨by rw [hμ₁.1]; positivity,
      by rw [hμ₁.2]; positivity, hμ₁_sum⟩
  have hμ₁_pos : ∀ sa : Unit × Fin 2, 0 < μ₁E sa := fun ⟨⟨⟩, a⟩ ↦ by
    fin_cases a
    · change 0 < μ₁E ((), 0)
      rw [hμ₁.1]
      positivity
    · change 0 < μ₁E ((), 1)
      rw [hμ₁.2]
      positivity
  have hμ₁_int : μ₁E ∈ interior (nonnegOrthant (Unit × Fin 2)) :=
    (mem_interior_nonnegOrthant_iff μ₁E).2 hμ₁_pos
  have hgrad₁_vec : gradient f₁ μ₁E =
      toEuclid fun sa : Unit × Fin 2 ↦ (1 : ℝ) * Real.log (condActionDist μ₁E sa.1 sa.2) :=
    (hasGradientAt_entropyReg 1 hμ₁_int).gradient
  have hsum_μ₁ : stateSum μ₁E () = 1 := by
    rw [stateSum_apply, Fin.sum_univ_two]
    exact hμ₁_sum
  have hgrad₁_eq :
      gradient f₁ μ₁E = rE - Real.log (1 + Real.exp 2) • onesVec (Unit × Fin 2) := by
    ext ⟨⟨⟩, a⟩
    fin_cases a
    · change gradient f₁ μ₁E ((), 0) =
        (rE - Real.log (1 + Real.exp 2) • onesVec (Unit × Fin 2)) ((), 0)
      rw [hgrad₁_vec]
      simp only [toEuclid_apply, one_mul, condActionDist_apply, hsum_μ₁, div_one, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, onesVec_apply, hμ₁.1, rE, basisVec_apply, Prod.mk.injEq,
        Fin.reduceEq, and_false, ↓reduceIte, mul_zero, zero_sub, one_div, Real.log_inv]
      ring
    · change gradient f₁ μ₁E ((), 1) =
        (rE - Real.log (1 + Real.exp 2) • onesVec (Unit × Fin 2)) ((), 1)
      rw [hgrad₁_vec]
      simp only [toEuclid_apply, one_mul, condActionDist_apply, hsum_μ₁, div_one, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, onesVec_apply, hμ₁.2, rE, basisVec_apply, ↓reduceIte,
        mul_one]
      rw [Real.log_div (Real.exp_pos 2).ne' hdenom.ne', Real.log_exp]
  have hslater₁ : HasStrictSlater P ν₀ γ
      (Empty.elim : Empty → EuclideanSpace ℝ (Unit × Fin 2)) Empty.elim :=
    ⟨μ₁E, by simp [hμ₁_M], hμ₁_pos, fun k ↦ k.elim⟩
  have hsub₁ : subdiffOn (nonnegOrthant (Unit × Fin 2)) f₁ μ₁E = {gradient f₁ μ₁E} :=
    subdiffOn_eq_singleton_gradient (convexOn_entropyReg_nonnegOrthant zero_le_one) hμ₁_int
      (hasGradientAt_entropyReg 1 hμ₁_int).differentiableAt
  have hE₁ : activeNonnegCone μ₁E = {0} := activeNonnegCone_eq_singleton_zero hμ₁_pos
  have hrE_shift : rE - gradient f₁ μ₁E ∈ potentialShapingSubspace P γ := by
    rw [hgrad₁_eq, sub_sub_cancel]
    exact smul_onesVec_mem_potentialShapingSubspace P (by norm_num : γ ≠ 1) _
  have hμ₁_rl : μ₁E ∈ unconstrainedRLSet P ν₀ γ f₁ rE := by
    rw [unconstrainedRLSet_def, mem_rlSet_iff_mem_subdiffOn_add_normalCone_of_nonnegOrthant P ν₀ γ
      Empty.elim Empty.elim (convexOn_entropyReg_nonnegOrthant zero_le_one) hslater₁
      (by simp [hμ₁_M]), hsub₁, unit_empty_activeCostCone_eq, hE₁]
    refine ⟨gradient f₁ μ₁E, Set.mem_singleton _, rE - gradient f₁ μ₁E, ?_,
      add_sub_cancel _ _⟩
    exact ⟨rE - gradient f₁ μ₁E, ⟨rE - gradient f₁ μ₁E, hrE_shift, 0, Set.mem_singleton _,
      add_zero _⟩, 0, Set.mem_singleton _, add_zero _⟩
  have hIRL₁ : unrestrictedUnconstrainedIRLSet P ν₀ γ f₁ μ₁E =
      {rE} + (potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) := by
    rw [unrestrictedUnconstrainedIRLSet_def,
      unrestrictedIRLSet_entropyReg_eq P ν₀ (by norm_num) (by norm_num) Empty.elim Empty.elim
        one_pos hslater₁ ⟨rE, by simpa [unconstrainedRLSet_def] using hμ₁_rl⟩,
      ← hgrad₁_vec, unit_empty_activeCostCone_eq]
    simp only [Set.add_singleton, add_zero, Set.image_id']
    ext r
    simp only [Set.singleton_add, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u - Real.log (1 + Real.exp 2) • onesVec (Unit × Fin 2),
        Submodule.sub_mem _ hu (smul_onesVec_mem_potentialShapingSubspace P (by norm_num) _), ?_⟩
      rw [hgrad₁_eq]
      abel
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u + Real.log (1 + Real.exp 2) • onesVec (Unit × Fin 2),
        Submodule.add_mem _ hu (smul_onesVec_mem_potentialShapingSubspace P (by norm_num) _), ?_⟩
      rw [hgrad₁_eq]
      abel
  have hf₂_sc : StrictConvexOn ℝ Set.univ f₂ := strictConvexOn_half_norm_sq
  have hf₂_grad : HasGradientAt f₂ μ₂E μ₂E := hasGradientAt_half_norm_sq μ₂E
  have hf₂_cont : ContinuousOn f₂ (feasibleSet P ν₀ γ
      (Empty.elim : Empty → EuclideanSpace ℝ (Unit × Fin 2)) Empty.elim) :=
    ((continuous_norm.pow 2).div_const 2).continuousOn
  have hμ₂_M : μ₂E ∈ bellmanFlowSet P ν₀ γ := by
    rw [hM, mem_unit_probSimplex_iff]
    simp [μ₂E, basisVec_apply]
  have hqual₂ : (feasibleSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (Unit × Fin 2))
      Empty.elim ∩ relint Set.univ).Nonempty :=
    ⟨μ₂E, by simp [hμ₂_M], interior_subset_relint (by simp)⟩
  have hsub₂ : subdiffOn Set.univ f₂ μ₂E = {μ₂E} := by
    rw [subdiffOn_eq_singleton_gradient hf₂_sc.convexOn (by simp) hf₂_grad.differentiableAt,
      hf₂_grad.gradient]
  have hcone₂ : activeNonnegCone μ₂E = {(c : ℝ) • negBasisVec ((), (0 : Fin 2)) | c ≥ 0} := by
    have hidx : activeNonnegIdx μ₂E = {((), (0 : Fin 2))} := by
      ext ⟨⟨⟩, a⟩
      fin_cases a
      · change ((), (0 : Fin 2)) ∈ activeNonnegIdx μ₂E ↔ _
        simp [μ₂E, basisVec_apply, Prod.mk.injEq]
      · change ((), (1 : Fin 2)) ∈ activeNonnegIdx μ₂E ↔ _
        simp [μ₂E, basisVec_apply, Prod.mk.injEq]
    have himg : negBasisVec '' activeNonnegIdx μ₂E = {negBasisVec ((), (0 : Fin 2))} := by
      rw [hidx, Set.image_singleton]
    rw [activeNonnegCone_def, himg]
    ext v
    rw [SetLike.mem_coe, PointedCone.mem_hull_singleton]
    rfl
  have hrE_eq₂ : rE = μ₂E + (onesVec (Unit × Fin 2) + negBasisVec ((), (0 : Fin 2))) := by
    ext ⟨⟨⟩, a⟩
    fin_cases a
    · change rE ((), 0) = (μ₂E + (onesVec (Unit × Fin 2) + negBasisVec ((), (0 : Fin 2)))) ((), 0)
      simp [rE, μ₂E, basisVec_apply, negBasisVec_apply, onesVec_apply, Prod.mk.injEq]
    · change rE ((), 1) = (μ₂E + (onesVec (Unit × Fin 2) + negBasisVec ((), (0 : Fin 2)))) ((), 1)
      simp [rE, μ₂E, basisVec_apply, negBasisVec_apply, onesVec_apply, Prod.mk.injEq]
      norm_num
  have hrE_mem₂ : rE ∈ {μ₂E} +
      ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) +
        activeNonnegCone μ₂E) := by
    refine ⟨μ₂E, Set.mem_singleton _, onesVec (Unit × Fin 2) + negBasisVec ((), (0 : Fin 2)),
      ⟨onesVec (Unit × Fin 2), onesVec_mem_potentialShapingSubspace P (by norm_num : γ ≠ 1),
        negBasisVec ((), (0 : Fin 2)), hcone₂ ▸ ⟨1, zero_le_one, one_smul _ _⟩, rfl⟩,
      hrE_eq₂.symm⟩
  have hμ₂_rl : μ₂E ∈ unconstrainedRLSet P ν₀ γ f₂ rE := by
    rw [unconstrainedRLSet_def, mem_rlSet_iff_mem_subdiffOn_add_normalCone P ν₀ γ Empty.elim
      Empty.elim hf₂_sc.convexOn (fun _ _ ↦ trivial) hqual₂ (by simp [hμ₂_M]),
      hsub₂, unit_empty_activeCostCone_eq]
    simpa only [Set.add_singleton, add_zero, Set.image_id'] using hrE_mem₂
  have hIRL₂ : unrestrictedUnconstrainedIRLSet P ν₀ γ f₂ μ₂E = {μ₂E} +
      ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) +
        activeNonnegCone μ₂E) := by
    rw [unrestrictedUnconstrainedIRLSet_def,
      unrestrictedIRLSet_eq_subdiffOn_add P ν₀ (by norm_num) Empty.elim Empty.elim hf₂_sc.convexOn
        hf₂_cont (fun _ _ ↦ trivial) hqual₂ ⟨rE, by simpa [unconstrainedRLSet_def] using hμ₂_rl⟩,
      hsub₂, unit_empty_activeCostCone_eq]
    simp only [Set.add_singleton, add_zero, Set.image_id']
  have hrE_not_mem₂ :
      rE ∉ {μ₂E} + (potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) := by
    rintro ⟨g, hg, u, hu, hgu⟩
    rw [Set.mem_singleton_iff] at hg
    subst hg
    have hu_eq := unit_eq_of_mem_potentialShapingSubspace (by norm_num : γ < 1) hu
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Unit × Fin 2) ↦ v ((), (0 : Fin 2))) hgu
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Unit × Fin 2) ↦ v ((), (1 : Fin 2))) hgu
    simp only [rE, μ₂E, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
      Prod.mk.injEq, Fin.reduceEq, and_false, ↓reduceIte, mul_zero, zero_add, mul_one] at h0 h1
    linarith
  exact ⟨⟨hμ₁_rl, hIRL₁⟩, ⟨hf₂_sc, hf₂_grad, hμ₂_rl, hIRL₂, hcone₂,
    hIRL₂.symm ▸ hrE_mem₂, hrE_not_mem₂⟩⟩

end Examples

/-! ### Compiled-Source Discrepancy Disproofs for Section 4.2 and Appendix C -/

section ErrataDisproofs

/-- **Counterexample without $\mathcal{F} \cap \mathbf{relint}\,\mathcal{X} \ne \emptyset$**: on
a 1-state 2-action CMDP satisfying `HasStrictSlater` with closed convex $\mathcal{X} =
\{\boldsymbol{\mu} : 1 \le \sum_{s,a} \mu(s,a)\} \supseteq \Delta_{\mathcal{S} \times
\mathcal{A}}$ and continuous convex regularizer $f(\boldsymbol{\mu}) = -\sqrt{\max(0,
\sum_{s,a} \mu(s,a) - 1)}$ on $\mathcal{X}$, $\mathcal{F} \cap \mathbf{relint}\,\mathcal{X} =
\emptyset$, and $\boldsymbol{\mu}^E = (1/2, 1/2) \in \mathsf{RL}_{\mathcal{F}}(\mathbf{0})$
satisfies $\partial_{\mathcal{X}} f(\boldsymbol{\mu}^E) = \emptyset$, so $\mathbf{0} \notin
\partial_{\mathcal{X}} f(\boldsymbol{\mu}^E) + \mathcal{U} + \mathcal{C}(\boldsymbol{\mu}^E) +
\mathcal{E}(\boldsymbol{\mu}^E)$. -/
theorem exists_identifiability_fails_without_relint_inter :
    ∃ (P : Unit → Fin 2 → PMF Unit) (ν₀ : PMF Unit) (γ : ℝ)
      (Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2)) (b : Unit → ℝ)
      (X : Set (EuclideanSpace ℝ (Unit × Fin 2))) (f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ)
      (μE : EuclideanSpace ℝ (Unit × Fin 2)),
      0 < γ ∧ γ < 1 ∧ HasStrictSlater P ν₀ γ Ψ b ∧
        IsClosed X ∧ Convex ℝ X ∧ probSimplex (Unit × Fin 2) ⊆ X ∧
        ContinuousOn f X ∧ ConvexOn ℝ X f ∧
        (feasibleSet P ν₀ γ Ψ b ∩ relint X) = ∅ ∧
        μE ∈ feasibleSet P ν₀ γ Ψ b ∧
        μE ∈ rlSet P ν₀ γ Ψ b f 0 ∧
        subdiffOn X f μE = ∅ ∧
        (0 : EuclideanSpace ℝ (Unit × Fin 2)) ∉
          subdiffOn X f μE +
            ((potentialShapingSubspace P γ : Set (EuclideanSpace ℝ (Unit × Fin 2))) +
              activeCostCone Ψ b μE + activeNonnegCone μE) := by
  let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
  let ν₀ : PMF Unit := PMF.pure ()
  let γ : ℝ := 1 / 2
  let Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2) := fun _ ↦ basisVec ((), (1 : Fin 2))
  let b : Unit → ℝ := fun _ ↦ 3 / 4
  let X : Set (EuclideanSpace ℝ (Unit × Fin 2)) := {μ | 1 ≤ ∑ sa : Unit × Fin 2, μ sa}
  let f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ :=
    fun μ ↦ -Real.sqrt (max 0 (∑ sa : Unit × Fin 2, μ sa - 1))
  let μE : EuclideanSpace ℝ (Unit × Fin 2) :=
    (1 / 2 : ℝ) • basisVec ((), (0 : Fin 2)) + (1 / 2 : ℝ) • basisVec ((), (1 : Fin 2))
  have hM := unit_bellmanFlowSet_eq_probSimplex (by norm_num : γ < 1)
  have hμE : μE ((), (0 : Fin 2)) = 1 / 2 ∧ μE ((), (1 : Fin 2)) = 1 / 2 := by
    simp [μE, basisVec_apply]
  have hμE_F : μE ∈ feasibleSet P ν₀ γ Ψ b :=
    ⟨hM ▸ (mem_unit_probSimplex_iff μE).2 ⟨by linarith, by linarith, by linarith⟩,
      fun _ ↦ by simp only [Ψ, b, inner_basisVec_left, hμE.2]; norm_num⟩
  have hslater : HasStrictSlater P ν₀ γ Ψ b := unit_constrained_hasStrictSlater (by norm_num)
  have hsum_cont :
      Continuous (fun μ : EuclideanSpace ℝ (Unit × Fin 2) ↦ ∑ sa : Unit × Fin 2, μ sa) :=
    continuous_finsetSum _ fun sa _ ↦ PiLp.continuous_apply 2 _ sa
  have hX_conv : Convex ℝ X := fun μ₁ hμ₁ μ₂ hμ₂ a b' ha hb hab ↦ by
    rw [Set.mem_ofPred_eq] at hμ₁ hμ₂ ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith
  have hf_cont : ContinuousOn f X :=
    (Real.continuous_sqrt.comp
      (continuous_const.max (hsum_cont.sub continuous_const))).neg.continuousOn
  have hf_conv : ConvexOn ℝ X f := by
    refine ⟨hX_conv, fun μ₁ hμ₁ μ₂ hμ₂ a b' ha hb hab ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hμ₁ hμ₂
    let y₁ : ℝ := ∑ sa : Unit × Fin 2, μ₁ sa - 1
    let y₂ : ℝ := ∑ sa : Unit × Fin 2, μ₂ sa - 1
    have hy₁ : 0 ≤ y₁ := sub_nonneg.2 hμ₁
    have hy₂ : 0 ≤ y₂ := sub_nonneg.2 hμ₂
    have hsum_comb : ∑ sa : Unit × Fin 2, (a • μ₁ + b' • μ₂) sa - 1 = a * y₁ + b' * y₂ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, y₁, y₂]
      nlinarith [hab]
    have hcomb_nn : 0 ≤ a * y₁ + b' * y₂ := add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)
    have hsqrt_le : a * Real.sqrt y₁ + b' * Real.sqrt y₂ ≤ Real.sqrt (a * y₁ + b' * y₂) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hid : (a * Real.sqrt y₁ + b' * Real.sqrt y₂) ^ 2 =
          (a + b') * (a * Real.sqrt y₁ ^ 2 + b' * Real.sqrt y₂ ^ 2) -
            a * b' * (Real.sqrt y₁ - Real.sqrt y₂) ^ 2 := by ring
      rw [hid, hab, one_mul, Real.sq_sqrt hy₁, Real.sq_sqrt hy₂]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt y₁ - Real.sqrt y₂))]
    change f (a • μ₁ + b' • μ₂) ≤ a * f μ₁ + b' * f μ₂
    dsimp only [f]
    rw [hsum_comb, max_eq_right hcomb_nn, max_eq_right hy₁, max_eq_right hy₂]
    linarith
  have hinter_empty : feasibleSet P ν₀ γ Ψ b ∩ relint X = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro μ ⟨hμF, hμ_rel⟩
    have hμ_sum : ∑ sa : Unit × Fin 2, μ sa = 1 :=
      ((bellmanFlowSet_subset_probSimplex P ν₀ (by norm_num : γ < 1)) hμF.1).2
    obtain ⟨_, r, hr, hball⟩ := (mem_relint_iff_ball X μ).1 hμ_rel
    let y : EuclideanSpace ℝ (Unit × Fin 2) := μ + (1 : ℝ) • basisVec ((), (0 : Fin 2))
    have hyX : y ∈ X := by
      change 1 ≤ ∑ sa : Unit × Fin 2, (μ + (1 : ℝ) • basisVec ((), (0 : Fin 2))) sa
      rw [sum_unit_add_smul_basisVec0, hμ_sum]; norm_num
    let ε : ℝ := r / 2
    have hε : 0 < ε := by positivity
    let z : EuclideanSpace ℝ (Unit × Fin 2) := (1 + ε) • μ - ε • y
    have hz_eq : z = μ + (-ε) • basisVec ((), (0 : Fin 2)) := by dsimp [z, y]; module
    have hz_ball : z ∈ Metric.ball μ r := by
      rw [Metric.mem_ball, dist_eq_norm, hz_eq, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos hε, norm_basisVec, mul_one]
      dsimp only [ε]; linarith
    have hz_aff : z ∈ (affineSpan ℝ X : Set (EuclideanSpace ℝ (Unit × Fin 2))) := by
      have heq : z = AffineMap.lineMap y μ (1 + ε) := by
        rw [AffineMap.lineMap_apply_module]; dsimp [z]; module
      rw [heq]
      exact AffineMap.lineMap_mem (1 + ε) (subset_affineSpan ℝ X hyX)
        (subset_affineSpan ℝ X (relint_subset hμ_rel))
    have hsum_z : ∑ sa : Unit × Fin 2, z sa = 1 - ε := by
      rw [hz_eq, sum_unit_add_smul_basisVec0, hμ_sum]; ring
    have hz_ge : 1 ≤ ∑ sa : Unit × Fin 2, z sa := hball ⟨hz_ball, hz_aff⟩
    linarith
  have hμE_sum : ∑ sa : Unit × Fin 2, μE sa = 1 :=
    ((bellmanFlowSet_subset_probSimplex P ν₀ (by norm_num : γ < 1)) hμE_F.1).2
  have hμE_rl : μE ∈ rlSet P ν₀ γ Ψ b f 0 := by
    refine ⟨hμE_F, fun ν hν ↦ ?_⟩
    have hν_sum : ∑ sa : Unit × Fin 2, ν sa = 1 :=
      ((bellmanFlowSet_subset_probSimplex P ν₀ (by norm_num : γ < 1)) hν.1).2
    dsimp only [Set.mem_ofPred_eq]; simp [cmdpObj_apply, f, hν_sum, hμE_sum]
  have hsub_empty : subdiffOn X f μE = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro g hg
    rw [mem_subdiffOn_iff] at hg
    let M : ℝ := |g ((), (0 : Fin 2))| + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := 1 / M ^ 2
    have ht_pos : 0 < t := by positivity
    let ν : EuclideanSpace ℝ (Unit × Fin 2) := μE + t • basisVec ((), (0 : Fin 2))
    have hν_sum : ∑ sa : Unit × Fin 2, ν sa = 1 + t := by
      rw [sum_unit_add_smul_basisVec0, hμE_sum]
    have hνX : ν ∈ X := by change 1 ≤ ∑ sa : Unit × Fin 2, ν sa; linarith
    have hineq := hg.2 ν hνX
    have hfμE : f μE = 0 := by simp [f, hμE_sum]
    have hfν : f ν = -Real.sqrt t := by simp [f, hν_sum, max_eq_right ht_pos.le]
    have hinner : ⟪g, ν - μE⟫_ℝ = t * g ((), (0 : Fin 2)) := by
      simp [ν, real_inner_smul_right, inner_basisVec_right]
    rw [hfμE, zero_add, hinner, hfν] at hineq
    have hsqrt_t : Real.sqrt t = 1 / M := by
      rw [show t = (1 / M) ^ 2 by dsimp only [t]; rw [one_div_pow], Real.sqrt_sq (by positivity)]
    have hbound1 : -t * |g ((), (0 : Fin 2))| ≤ t * g ((), (0 : Fin 2)) := by
      nlinarith [neg_abs_le (g ((), (0 : Fin 2)))]
    have hbound2 : t * |g ((), (0 : Fin 2))| < 1 / M := by
      have hlt : t * |g ((), (0 : Fin 2))| < t * M := mul_lt_mul_of_pos_left (by linarith) ht_pos
      have heq : t * M = 1 / M := by dsimp only [t]; field_simp [hM_pos.ne']
      linarith
    linarith
  refine ⟨P, ν₀, γ, Ψ, b, X, f, μE, by norm_num, by norm_num, hslater,
    isClosed_le continuous_const hsum_cont, hX_conv, fun _ hμ ↦ hμ.2.ge,
    hf_cont, hf_conv, hinter_empty, hμE_F, hμE_rl, hsub_empty, ?_⟩
  simp [hsub_empty]

/-- **Counterexample without $\mathcal{F} \cap \mathbf{int}\,\mathcal{X} \ne \emptyset$**: on a
1-state 2-action CMDP satisfying `HasStrictSlater` with closed convex $\mathcal{X} =
\Delta_{\mathcal{S} \times \mathcal{A}}$, $\mathbf{int}\,\mathcal{X} = \emptyset$, so
$\mathcal{F} \cap \mathbf{int}\,\mathcal{X} = \emptyset$ and $f = 0$ vacuously satisfies
`EssentialSmoothOn P ν₀ γ X f`. Yet the boundary point $\boldsymbol{\mu}^E = \mathbf{e}_{a_0}$
belongs to $\mathsf{RL}_{\mathcal{F}}(\mathbf{0})$ while $\boldsymbol{\mu}^E \notin
\mathbf{relint}\,\mathcal{M}$. -/
theorem exists_cor_essential_smoothness_fails_when_inter_interior_empty :
    ∃ (P : Unit → Fin 2 → PMF Unit) (ν₀ : PMF Unit) (γ : ℝ)
      (Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2)) (b : Unit → ℝ)
      (X : Set (EuclideanSpace ℝ (Unit × Fin 2))) (f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ)
      (μE : EuclideanSpace ℝ (Unit × Fin 2)),
      0 < γ ∧ γ < 1 ∧ HasStrictSlater P ν₀ γ Ψ b ∧
        IsClosed X ∧ Convex ℝ X ∧ probSimplex (Unit × Fin 2) ⊆ X ∧
        interior X = ∅ ∧
        (feasibleSet P ν₀ γ Ψ b ∩ interior X) = ∅ ∧
        ContinuousOn f X ∧ ConvexOn ℝ X f ∧
        EssentialSmoothOn P ν₀ γ X f ∧
        μE ∈ rlSet P ν₀ γ Ψ b f 0 ∧
        μE ∉ relint (bellmanFlowSet P ν₀ γ) := by
  let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
  let ν₀ : PMF Unit := PMF.pure ()
  let γ : ℝ := 1 / 2
  let Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2) := fun _ ↦ basisVec ((), (1 : Fin 2))
  let b : Unit → ℝ := fun _ ↦ 3 / 4
  let X : Set (EuclideanSpace ℝ (Unit × Fin 2)) := probSimplex (Unit × Fin 2)
  let f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ := fun _ ↦ 0
  let μE : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), (0 : Fin 2))
  have hM := unit_bellmanFlowSet_eq_probSimplex (by norm_num : γ < 1)
  have hslater : HasStrictSlater P ν₀ γ Ψ b := unit_constrained_hasStrictSlater (by norm_num)
  have hint : interior X = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro μ hμ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hμ)
    let ν : EuclideanSpace ℝ (Unit × Fin 2) := μ + (r / 2) • basisVec ((), (0 : Fin 2))
    have hdist : dist ν μ < r := by
      rw [dist_eq_norm, show ν - μ = (r / 2) • basisVec ((), (0 : Fin 2)) by dsimp [ν]; abel,
        norm_smul, Real.norm_of_nonneg (by positivity), norm_basisVec, mul_one]
      linarith
    have hνX : ν ∈ X := hball hdist
    have hμX : μ ∈ X := interior_subset hμ
    have hsum_ν : ∑ sa : Unit × Fin 2, ν sa = 1 + r / 2 := by
      rw [sum_unit_add_smul_basisVec0, hμX.2]
    linarith [hνX.2]
  have hes : EssentialSmoothOn P ν₀ γ X f := by
    rw [essentialSmoothOn_iff, hint]
    exact ⟨fun _ hx ↦ False.elim hx, fun seq _ hseq _ _ ↦ False.elim (hseq 0)⟩
  have hμE_M : μE ∈ bellmanFlowSet P ν₀ γ := by
    rw [hM, mem_unit_probSimplex_iff]
    simp [μE, basisVec_apply]
  have hμE_F : μE ∈ feasibleSet P ν₀ γ Ψ b :=
    ⟨hμE_M, fun _ ↦ by simp [Ψ, b, μE, basisVec_apply]; norm_num⟩
  have hμE_rl : μE ∈ rlSet P ν₀ γ Ψ b f 0 :=
    ⟨hμE_F, fun _ _ ↦ by dsimp only [Set.mem_ofPred_eq]; simp [cmdpObj_apply, f]⟩
  have hμE_not_rel : μE ∉ relint (bellmanFlowSet P ν₀ γ) := by
    intro hrel
    have hpos := ((mem_relint_bellmanFlowSet_iff_pos hslater.exists_pos_bellmanFlowSet μE).1
      hrel).2 ((), (1 : Fin 2))
    simp [μE, basisVec_apply] at hpos
  refine ⟨P, ν₀, γ, Ψ, b, X, f, μE, by norm_num, by norm_num, hslater, isClosed_probSimplex,
    convex_probSimplex, Subset.rfl, hint, ?_, continuousOn_const,
    convexOn_const 0 convex_probSimplex, hes, hμE_rl, hμE_not_rel⟩
  rw [hint, Set.inter_empty]

/-- **Counterexample witness for the kernel dimension of `sasRewardOp`**: on $\mathcal{S} =
\mathcal{A} = \mathrm{Fin}\,2$ ($n = m = 2$), the kernel of `sasRewardOp P` has dimension
$nm(n - 1) = 4 \ne 2(2 \cdot 2 - 1) = 6$. -/
theorem exists_finrank_ker_sasRewardOp_ne_paper_formula :
    ∃ P : Fin 2 → Fin 2 → PMF (Fin 2),
      Module.finrank ℝ (LinearMap.ker (sasRewardOp P)) = 4 ∧
        Module.finrank ℝ (LinearMap.ker (sasRewardOp P)) ≠ 2 * (2 * 2 - 1) := by
  refine ⟨fun _ _ ↦ PMF.pure 0, ?_⟩
  have h := finrank_ker_sasRewardOp (fun (_ _ : Fin 2) ↦ PMF.pure (0 : Fin 2))
  simp only [Fintype.card_fin] at h
  omega

end ErrataDisproofs

end Papers.arxiv_2306_00629
end
