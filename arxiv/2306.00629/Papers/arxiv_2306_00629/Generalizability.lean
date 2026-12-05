module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_00629.Duality
public import Papers.arxiv_2306_00629.PotentialIntersection

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Generalizability and Linear Reward Identifiability in Constrained IRL

Formalization of generalizability (`\label{def:generalizability}`, Definition 4.11), the
intersection theorem (`\label{thm:intersection}`, Theorem 4.12, Appendix C.6), non-generalizability
for unrestricted rewards (`\label{cor:non-gen}`, Corollary 4.13), and linear reward identifiability
(`\label{prop:linear_reward_identifiability}`, Proposition 4.14,
`\eqref{eq:cirl_identifiability_condition}`, Appendix C.7) from Schlaginhaufen and Kamgarpour,
*"Identifiability and Generalizability in Constrained Inverse Reinforcement Learning"*
(`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.IsGeneralizable`,
  `Papers.arxiv_2306_00629.rlSet_add_smul_onesVec`,
  `Papers.arxiv_2306_00629.isGeneralizable_of_subset_add_span_onesVec`: generalizability
  (Definition 4.11) and constant-shift invariance.
- `Papers.arxiv_2306_00629.thm_intersection`,
  `Papers.arxiv_2306_00629.thm_intersection_on_strictConvex`,
  `Papers.arxiv_2306_00629.thm_intersection_entropyReg`,
  `Papers.arxiv_2306_00629.thm_intersection_relEntropyReg`,
  `Papers.arxiv_2306_00629.exists_thm_intersection_fails_without_inter_interior`: intersection
  characterization (Theorem 4.12), entropy specializations, and refutation without interior
  qualification.
- `Papers.arxiv_2306_00629.flowCol_notMem_span_onesVec`,
  `Papers.arxiv_2306_00629.span_onesVec_lt_potentialShapingSubspace`,
  `Papers.arxiv_2306_00629.cor_non_gen`, `Papers.arxiv_2306_00629.cor_non_gen_entropyReg`,
  `Papers.arxiv_2306_00629.cor_non_gen_relEntropyReg`: non-generalizability for unrestricted
  rewards (Corollary 4.13).
- `Papers.arxiv_2306_00629.featureMatrix`, `Papers.arxiv_2306_00629.rank_featureMatrix`,
  `Papers.arxiv_2306_00629.rank_fromCols_eq_add_iff_disjoint_span`,
  `Papers.arxiv_2306_00629.rank_fromCols_eq_add_iff_disjoint`,
  `Papers.arxiv_2306_00629.prop_linear_reward_identifiability_of_disjoint`,
  `Papers.arxiv_2306_00629.prop_linear_reward_identifiability`,
  `Papers.arxiv_2306_00629.isGeneralizable_of_linear_reward_identifiability`: linear reward
  identifiability (Proposition 4.14).

## Source correspondence

- Section 4.2 (`\label{def:generalizability}`, `\eqref{eq:generalizability}`): `IsGeneralizable`,
  `rlSet_add_smul_onesVec`, `isGeneralizable_of_subset_add_span_onesVec`.
- Section 4.2 & Appendix C.6: `thm_intersection`,
  `thm_intersection_on_strictConvex`, `thm_intersection_entropyReg`,
  `thm_intersection_relEntropyReg`.
- Section 4.2: `flowCol_notMem_span_onesVec`,
  `span_onesVec_lt_potentialShapingSubspace`, `cor_non_gen`, `cor_non_gen_entropyReg`,
  `cor_non_gen_relEntropyReg`.
- Section 4.2 & Appendix C.7 (`\label{prop:linear_reward_identifiability}`,
  `\eqref{eq:cirl_identifiability_condition}`): `featureMatrix`, `rank_featureMatrix`,
  `rank_fromCols_eq_add_iff_disjoint`, `prop_linear_reward_identifiability`,
  `isGeneralizable_of_linear_reward_identifiability`.

## Formalization Notes

- Theorem 4.12: beyond replacing literal $\mathbf{relint}\,\mathcal{F}
  \neq \emptyset$ by `HasStrictSlater` (see `FeasibleGeometry.lean`), the qualification
  $(\mathcal{M}^{\mathbf{P}_0} \cap \mathbf{int}\,\mathcal{X}) \neq \emptyset$ is essential;
  without it, `IsGeneralizable` holds for $\mathcal{X} = \Delta_{\mathcal{S} \times \mathcal{A}}$
  and $f(\boldsymbol{\mu}) = \frac{1}{2}\|\boldsymbol{\mu}\|_2^2$ even when
  $\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}(\boldsymbol{\mu}^E) \not\subseteq \mathbf{r}^E +
  \mathrm{span}(\mathbf{1}_{nm})$ (`exists_thm_intersection_fails_without_inter_interior`).
- Proposition 4.14 (`\eqref{eq:cirl_identifiability_condition}`): formalized as
  $\mathrm{rank}[\mathbf{\Phi}, \mathbf{\Xi}] = \mathrm{rank}\,\mathbf{\Phi} +
  \mathrm{rank}\,\mathbf{\Xi}$ in `ℕ` rather than truncated natural-number subtraction.
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace Metric ProbabilityTheory Set
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Generalizability and Constant Reward Shifts -/

section GeneralizabilityDef

variable {S A K : Type*}

/-- **Generalizability**: IRL at `(P₀, b₀)` generalizes to `Pset` and `Bset` if all rewards in
$\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}^{\mathbf{P}_0, \mathbf{b}_0}(\boldsymbol{\mu}^E)$ yield
identical RL solution sets $\mathsf{RL}^{\mathbf{P}, \mathbf{b}}(\mathbf{r}) =
\mathsf{RL}^{\mathbf{P}, \mathbf{b}}(\mathbf{r}')$ for all $\mathbf{P} \in \mathcal{P}$,
$\mathbf{b} \in \mathcal{B}$. -/
def IsGeneralizable [Fintype S] [Fintype A] (P₀ : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b₀ : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (R : Set (EuclideanSpace ℝ (S × A))) (μE : EuclideanSpace ℝ (S × A))
    (Pset : Set (S → A → PMF S)) (Bset : Set (K → ℝ)) : Prop :=
  ∀ r ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE, ∀ r' ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE,
    ∀ P ∈ Pset, ∀ b ∈ Bset, rlSet P ν₀ γ Ψ b f r = rlSet P ν₀ γ Ψ b f r'

/-- Definitional unfolding of `IsGeneralizable`. -/
lemma isGeneralizable_def [Fintype S] [Fintype A] (P₀ : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b₀ : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (R : Set (EuclideanSpace ℝ (S × A))) (μE : EuclideanSpace ℝ (S × A))
    (Pset : Set (S → A → PMF S)) (Bset : Set (K → ℝ)) :
    IsGeneralizable P₀ ν₀ γ Ψ b₀ f R μE Pset Bset =
      (∀ r ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE, ∀ r' ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE,
        ∀ P ∈ Pset, ∀ b ∈ Bset, rlSet P ν₀ γ Ψ b f r = rlSet P ν₀ γ Ψ b f r') := rfl

/-- Membership characterization of `IsGeneralizable`. -/
@[simp, grind =] lemma isGeneralizable_iff [Fintype S] [Fintype A] (P₀ : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b₀ : K → ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (R : Set (EuclideanSpace ℝ (S × A)))
    (μE : EuclideanSpace ℝ (S × A)) (Pset : Set (S → A → PMF S)) (Bset : Set (K → ℝ)) :
    IsGeneralizable P₀ ν₀ γ Ψ b₀ f R μE Pset Bset ↔
      ∀ r ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE, ∀ r' ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE,
        ∀ P ∈ Pset, ∀ b ∈ Bset, rlSet P ν₀ γ Ψ b f r = rlSet P ν₀ γ Ψ b f r' := Iff.rfl

/-- Adding `c • onesVec (S × A)` leaves `rlSet P ν₀ γ Ψ b f` invariant when $\gamma < 1$. -/
lemma rlSet_add_smul_onesVec [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (r : EuclideanSpace ℝ (S × A)) (c : ℝ) :
    rlSet P ν₀ γ Ψ b f (r + c • onesVec (S × A)) = rlSet P ν₀ γ Ψ b f r := by
  have hobj : ∀ μ ∈ feasibleSet P ν₀ γ Ψ b,
      cmdpObj f μ (r + c • onesVec (S × A)) = cmdpObj f μ r + c := fun μ hμ ↦ by
    have hsum : ∑ sa : S × A, μ sa = 1 := (feasibleSet_subset_probSimplex P ν₀ hγ₁ Ψ b hμ).2
    simp only [cmdpObj_apply, inner_add_left, real_inner_smul_left, inner_onesVec_left, hsum,
      mul_one]; ring
  ext μ; simp only [mem_rlSet_iff]
  refine and_congr_right fun hμ ↦ forall₂_congr fun ν hν ↦ ?_
  rw [hobj ν hν, hobj μ hμ]; constructor <;> intro h <;> linarith

/-- Sufficiency direction for reward generalizability: if
$\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}(\mu^E) \subseteq \mathbf{r}^E +
\mathrm{span}(\mathbf{1}_{nm})$ and $\gamma < 1$, then IRL generalizes to arbitrary transition
laws `Pset` and thresholds `Bset`. -/
theorem isGeneralizable_of_subset_add_span_onesVec [Fintype S] [Fintype A]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ} (hγ₁ : γ < 1)
    {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ} {f : EuclideanSpace ℝ (S × A) → ℝ}
    {R : Set (EuclideanSpace ℝ (S × A))} {rE μE : EuclideanSpace ℝ (S × A)}
    (hsub : irlSet P₀ ν₀ γ Ψ b₀ f R μE ⊆
      {rE} + (Submodule.span ℝ {onesVec (S × A)} : Set (EuclideanSpace ℝ (S × A))))
    (Pset : Set (S → A → PMF S)) (Bset : Set (K → ℝ)) :
    IsGeneralizable P₀ ν₀ γ Ψ b₀ f R μE Pset Bset := by
  intro r hr r' hr' P _ b _
  obtain ⟨r₁, hr₁, u, hu, rfl⟩ := Set.mem_add.1 (hsub hr)
  obtain ⟨r₂, hr₂, u', hu', rfl⟩ := Set.mem_add.1 (hsub hr')
  rw [Set.mem_singleton_iff] at hr₁ hr₂; rw [hr₁, hr₂]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hu'
  rw [rlSet_add_smul_onesVec P ν₀ hγ₁ Ψ b f rE c, rlSet_add_smul_onesVec P ν₀ hγ₁ Ψ b f rE c']

end GeneralizabilityDef

/-! ### Intersection Characterization of Generalizability -/

section IntersectionTheorem

variable {S A K : Type*}

private lemma norm_le_one_of_mem_probSimplex {ι : Type*} [Fintype ι]
    {μ : EuclideanSpace ℝ ι} (hμ : μ ∈ probSimplex ι) : ‖μ‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  calc ∑ i : ι, ‖μ i‖ ^ 2
    _ = ∑ i : ι, μ i * μ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_of_nonneg (hμ.1 i), sq]
    _ ≤ ∑ i : ι, 1 * μ i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right
          ((Finset.single_le_sum (fun j _ ↦ hμ.1 j) (Finset.mem_univ i)).trans_eq hμ.2) (hμ.1 i)
    _ = 1 := by simp [hμ.2]

private lemma relaxed_feasibleSet_properties [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) :
    let bbar : K → ℝ := fun k ↦ ‖Ψ k‖ + 1
    (∀ μ ∈ bellmanFlowSet P ν₀ γ, ∀ k : K, ⟪Ψ k, μ⟫_ℝ < bbar k) ∧
      feasibleSet P ν₀ γ Ψ bbar = bellmanFlowSet P ν₀ γ ∧
      (∀ μ ∈ bellmanFlowSet P ν₀ γ, activeSafetyIdx Ψ bbar μ = ∅) ∧
      ((∃ μ ∈ bellmanFlowSet P ν₀ γ, ∀ sa, 0 < μ sa) → HasStrictSlater P ν₀ γ Ψ bbar) := by
  intro bbar
  have hslack : ∀ μ ∈ bellmanFlowSet P ν₀ γ, ∀ k : K, ⟪Ψ k, μ⟫_ℝ < bbar k := fun μ hμ k ↦ by
    have hcs : ⟪Ψ k, μ⟫_ℝ ≤ ‖Ψ k‖ * ‖μ‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hmul : ‖Ψ k‖ * ‖μ‖ ≤ ‖Ψ k‖ := mul_le_of_le_one_right (norm_nonneg _)
      (norm_le_one_of_mem_probSimplex (bellmanFlowSet_subset_probSimplex P ν₀ hγ₁ hμ))
    linarith [show bbar k = ‖Ψ k‖ + 1 from rfl]
  have hFeq : feasibleSet P ν₀ γ Ψ bbar = bellmanFlowSet P ν₀ γ := by
    ext μ; rw [mem_feasibleSet_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k ↦ (hslack μ h k).le⟩⟩
  have hact : ∀ μ ∈ bellmanFlowSet P ν₀ γ, activeSafetyIdx Ψ bbar μ = ∅ := fun μ hμ ↦
    Set.eq_empty_of_forall_notMem fun k hk ↦ (hslack μ hμ k).ne ((mem_activeSafetyIdx_iff).1 hk)
  refine ⟨hslack, hFeq, hact, fun ⟨μ₀, hμ₀, hpos₀⟩ ↦ ⟨μ₀, hFeq ▸ hμ₀, hpos₀, hslack μ₀ hμ₀⟩⟩

private lemma exists_ball_unconstrainedRLSet_subset_inter_interior [Fintype S] [Fintype A]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} (hA : Nonempty A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {X : Set (EuclideanSpace ℝ (S × A))} (hPX : probSimplex (S × A) ⊆ X)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_cont : ContinuousOn f (probSimplex (S × A)))
    (hpos₀ : ∃ μ₀ ∈ bellmanFlowSet P₀ ν₀ γ, ∀ sa, 0 < μ₀ sa)
    (hqual : (bellmanFlowSet P₀ ν₀ γ ∩ interior X).Nonempty)
    (hes : EssentialSmoothOn P₀ ν₀ γ X f) (rE : EuclideanSpace ℝ (S × A)) :
    ∃ ρ > 0, ∀ P : S → A → PMF S, ‖transitionToEuclid P - transitionToEuclid P₀‖ < ρ →
      ∀ μ ∈ unconstrainedRLSet P ν₀ γ f rE,
        μ ∈ interior (nonnegOrthant (S × A)) ∩ interior X := by
  let U₀ : Set (EuclideanSpace ℝ (S × A)) := interior (nonnegOrthant (S × A)) ∩ interior X
  have hU₀_open : IsOpen U₀ := isOpen_interior.inter isOpen_interior
  have hM₀X : bellmanFlowSet P₀ ν₀ γ ⊆ X :=
    (bellmanFlowSet_subset_probSimplex P₀ ν₀ hγ₁).trans hPX
  have hrl₀_U₀ : ∀ μ ∈ unconstrainedRLSet P₀ ν₀ γ f rE, μ ∈ U₀ := fun μ hμ ↦ by
    have hμ_rel : μ ∈ relint (bellmanFlowSet P₀ ν₀ γ) :=
      rlSet_subset_relint_bellmanFlowSet P₀ ν₀ γ Empty.elim Empty.elim hf_conv hM₀X
        ((feasibleSet_empty_eq_bellmanFlowSet P₀ ν₀ γ).symm ▸ hqual) hes rE hμ
    exact ⟨(mem_interior_nonnegOrthant_iff μ).2
      ((mem_relint_bellmanFlowSet_iff_pos hpos₀ μ).1 hμ_rel).2,
      relint_subset_interior_of_inter_interior_nonempty hf_conv.1 hM₀X hqual hμ_rel⟩
  by_contra! h
  choose P hP μ hμ_rl hμ_notU using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
  have hμ_M : ∀ k, μ k ∈ bellmanFlowSet (P k) ν₀ γ :=
    fun k ↦ (feasibleSet_empty_eq_bellmanFlowSet (P k) ν₀ γ) ▸ (hμ_rl k).1
  have hμ_prob : ∀ k, μ k ∈ probSimplex (S × A) :=
    fun k ↦ bellmanFlowSet_subset_probSimplex (P k) ν₀ hγ₁ (hμ_M k)
  obtain ⟨μStar, hμStar_prob, φ, hφ_mono, hφ_tend⟩ := isCompact_probSimplex.tendsto_subseq hμ_prob
  have hP_tend : Tendsto (fun n ↦ transitionToEuclid (P (φ n))) atTop
      (𝓝 (transitionToEuclid P₀)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : (1 / ((φ n : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr; exact_mod_cast hn.trans (hφ_mono.id_le n)
    exact (hP (φ n)).trans (h1.trans_lt hN)
  have hP_coord : ∀ s a s',
      Tendsto (fun n ↦ (P (φ n) s a s').toReal) atTop (𝓝 ((P₀ s a s').toReal)) :=
    fun s a s' ↦ ((PiLp.continuous_apply 2 _ (s, a, s')).continuousAt.tendsto.comp hP_tend)
  have hμ_coord : ∀ sa, Tendsto (fun n ↦ μ (φ n) sa) atTop (𝓝 (μStar sa)) :=
    fun sa ↦ ((PiLp.continuous_apply 2 _ sa).continuousAt.tendsto.comp hφ_tend)
  have hμStar_flow : ∀ s', ⟪flowCol P₀ γ s', μStar⟫_ℝ = (1 - γ) * (ν₀ s').toReal := fun s' ↦ by
    have hLHS : Tendsto (fun n ↦ ⟪flowCol (P (φ n)) γ s', μ (φ n)⟫_ℝ) atTop
        (𝓝 ⟪flowCol P₀ γ s', μStar⟫_ℝ) := by
      simp_rw [inner_flowCol_eq]
      refine (tendsto_finsetSum _ fun a _ ↦ hμ_coord (s', a)).sub ?_
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun s _ ↦
        tendsto_finsetSum _ fun a _ ↦ (hμ_coord (s, a)).mul (hP_coord s a s'))
    have hconst : Tendsto (fun n ↦ ⟪flowCol (P (φ n)) γ s', μ (φ n)⟫_ℝ) atTop
        (𝓝 ((1 - γ) * (ν₀ s').toReal)) :=
      tendsto_const_nhds.congr fun n ↦ ((hμ_M (φ n)).2 s').symm
    exact tendsto_nhds_unique hLHS hconst
  have hμStar_M : μStar ∈ bellmanFlowSet P₀ ν₀ γ := ⟨hμStar_prob.1, hμStar_flow⟩
  have hobj_cont : ContinuousOn (fun x : EuclideanSpace ℝ (S × A) ↦ cmdpObj f x rE)
      (probSimplex (S × A)) := by
    simp_rw [cmdpObj_apply]
    exact (continuous_const.inner continuous_id).continuousOn.sub hf_cont
  have hμStar_rl : μStar ∈ unconstrainedRLSet P₀ ν₀ γ f rE := by
    rw [mem_unconstrainedRLSet_iff]
    refine ⟨hμStar_M, fun ν hν ↦ ?_⟩
    let πν := extractedPolicy ν
    let νn : ℕ → EuclideanSpace ℝ (S × A) :=
      fun n ↦ occupancyMeasure (P (φ n)) ν₀ hγ₀ hγ₁ πν
    have hνn_tend : Tendsto νn atTop (𝓝 ν) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : Tendsto (fun n ↦ (γ * Fintype.card S / (1 - γ)) *
          ‖transitionToEuclid (P (φ n)) - transitionToEuclid P₀‖) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hP_tend)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      simpa only [νn, πν, occupancyMeasure_extractedPolicy P₀ ν₀ hγ₀ hγ₁ hν] using
        norm_occupancyMeasure_sub_le (P (φ n)) P₀ ν₀ hγ₀ hγ₁ πν
    have hobj_ν : Tendsto (fun n ↦ cmdpObj f (νn n) rE) atTop (𝓝 (cmdpObj f ν rE)) :=
      (hobj_cont ν (bellmanFlowSet_subset_probSimplex P₀ ν₀ hγ₁ hν)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hνn_tend
          (Filter.Eventually.of_forall fun n ↦ bellmanFlowSet_subset_probSimplex (P (φ n)) ν₀ hγ₁
            (occupancyMeasure_mem_bellmanFlowSet (P (φ n)) ν₀ hγ₀ hγ₁ πν)))
    have hobj_μ : Tendsto (fun n ↦ cmdpObj f (μ (φ n)) rE) atTop (𝓝 (cmdpObj f μStar rE)) :=
      (hobj_cont μStar hμStar_prob).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
          (Filter.Eventually.of_forall fun n ↦ hμ_prob (φ n)))
    exact le_of_tendsto_of_tendsto hobj_ν hobj_μ (Filter.Eventually.of_forall fun n ↦
      (hμ_rl (φ n)).2 ((feasibleSet_empty_eq_bellmanFlowSet (P (φ n)) ν₀ γ).symm ▸
        occupancyMeasure_mem_bellmanFlowSet (P (φ n)) ν₀ hγ₀ hγ₁ πν))
  obtain ⟨n, hn⟩ := (hφ_tend.eventually (hU₀_open.mem_nhds (hrl₀_U₀ μStar hμStar_rl))).exists
  exact hμ_notU (φ n) hn

/-- **Intersection characterization of generalizability**: under $|\mathcal{A}| \ge 2$,
$\gamma \in (0, 1)$, convex $\mathcal{X} \supseteq \Delta_{\mathcal{S} \times \mathcal{A}}$,
convex $f$ continuous on $\Delta_{\mathcal{S} \times \mathcal{A}}$ and essentially smooth at
`P₀`, strict Slater `HasStrictSlater` and
$(\mathcal{M}^{\mathbf{P}_0} \cap \mathbf{int}\,\mathcal{X}) \neq \emptyset$, and realizability
$\boldsymbol{\mu}^E \in \mathsf{RL}_{\mathcal{F}}^{\mathbf{P}_0, \mathbf{b}_0}(\mathbf{r}^E)$
with $\mathbf{r}^E \in \mathcal{R}$, IRL generalizes to any neighborhood $\mathcal{O}$ of
$\mathbf{P}_0$ and $\mathcal{B} = \mathbb{R}^k$ iff
$\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}^{\mathbf{P}_0, \mathbf{b}_0}(\boldsymbol{\mu}^E)
\subseteq \mathbf{r}^E + \mathrm{span}(\mathbf{1}_{nm})$. -/
theorem thm_intersection [Fintype S] [Fintype A] [Finite K]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} (hA : 2 ≤ Fintype.card A) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {X : Set (EuclideanSpace ℝ (S × A))} (hPX : probSimplex (S × A) ⊆ X)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_cont : ContinuousOn f (probSimplex (S × A)))
    (hes : EssentialSmoothOn P₀ ν₀ γ X f)
    {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ} (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀)
    (hqual : (bellmanFlowSet P₀ ν₀ γ ∩ interior X).Nonempty)
    {R : Set (EuclideanSpace ℝ (S × A))} {rE μE : EuclideanSpace ℝ (S × A)} (hrE : rE ∈ R)
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ f rE) {O : Set (EuclideanSpace ℝ (S × A × S))}
    (hO : O ∈ 𝓝 (transitionToEuclid P₀)) :
    IsGeneralizable P₀ ν₀ γ Ψ b₀ f R μE {P | transitionToEuclid P ∈ O} Set.univ ↔
      irlSet P₀ ν₀ γ Ψ b₀ f R μE ⊆
        {rE} + (Submodule.span ℝ {onesVec (S × A)} : Set (EuclideanSpace ℝ (S × A))) := by
  refine ⟨fun hgen ↦ ?_, fun hsub ↦ isGeneralizable_of_subset_add_span_onesVec hγ₁ hsub _ _⟩
  have hA_ne : Nonempty A := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ρ, hρ, hU⟩ := exists_ball_unconstrainedRLSet_subset_inter_interior hA_ne hγ₀.le hγ₁
    hPX hf_conv hf_cont hs.exists_pos_bellmanFlowSet hqual hes rE
  let O' := O ∩ Metric.ball (transitionToEuclid P₀) ρ
  have hO' : O' ∈ 𝓝 (transitionToEuclid P₀) :=
    Filter.inter_mem hO (Metric.ball_mem_nhds _ hρ)
  obtain ⟨P₁, P₂, hP₁, hP₂, hinf⟩ :=
    exists_inf_potentialShapingSubspace_eq_span_onesVec hA hγ₀ hγ₁ hO'
  have hrE_irl : rE ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE :=
    (mem_irlSet_iff_mem_rlSet P₀ ν₀ hγ₁ Ψ b₀
      (hf_cont.mono (feasibleSet_subset_probSimplex P₀ ν₀ hγ₁ Ψ b₀))
      ⟨rE, hrE, hμE⟩ rE).2 ⟨hrE, hμE⟩
  let bbar : K → ℝ := fun k ↦ ‖Ψ k‖ + 1
  have hmem_U : ∀ P : S → A → PMF S, transitionToEuclid P ∈ O' →
      ∀ r ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE, r - rE ∈ potentialShapingSubspace P γ :=
    fun P hPO' r hr_irl ↦ by
      have hdist : ‖transitionToEuclid P - transitionToEuclid P₀‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hPO'.2
      obtain ⟨_, hFeq, hact, _⟩ := relaxed_feasibleSet_properties P ν₀ hγ₁ Ψ
      have hM_ne : (bellmanFlowSet P ν₀ γ).Nonempty :=
        ⟨_, occupancyMeasure_mem_bellmanFlowSet P ν₀ hγ₀.le hγ₁
          (extractedPolicy (0 : EuclideanSpace ℝ (S × A)))⟩
      have hf_cont_M := hf_cont.mono (bellmanFlowSet_subset_probSimplex P ν₀ hγ₁)
      obtain ⟨μP, hμP_unconstr⟩ := nonempty_rlSet_of_continuousOn P ν₀ hγ₁
        (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim
        ((feasibleSet_empty_eq_bellmanFlowSet P ν₀ γ).symm ▸ hf_cont_M)
        ((feasibleSet_empty_eq_bellmanFlowSet P ν₀ γ).symm ▸ hM_ne) rE
      have hμP_rE : μP ∈ rlSet P ν₀ γ Ψ bbar f rE := by
        rw [mem_rlSet_iff, hFeq]
        rw [mem_rlSet_iff, feasibleSet_empty_eq_bellmanFlowSet] at hμP_unconstr
        exact ⟨hμP_unconstr.1, fun ν hν ↦ hμP_unconstr.2 ν hν⟩
      have hμP_r : μP ∈ rlSet P ν₀ γ Ψ bbar f r :=
        (hgen r hr_irl rE hrE_irl P hPO'.1 bbar (Set.mem_univ _)) ▸ hμP_rE
      obtain ⟨hμP_intNN, hμP_intX⟩ := hU P hdist μP hμP_unconstr
      have hμP_pos : ∀ sa, 0 < μP sa := (mem_interior_nonnegOrthant_iff μP).1 hμP_intNN
      have hf_cont_P := hf_cont.mono (feasibleSet_subset_probSimplex P ν₀ hγ₁ Ψ bbar)
      have hFX : feasibleSet P ν₀ γ Ψ bbar ⊆ X :=
        (feasibleSet_subset_probSimplex P ν₀ hγ₁ Ψ bbar).trans hPX
      have hqual_rel : (feasibleSet P ν₀ γ Ψ bbar ∩ relint X).Nonempty :=
        ⟨μP, hμP_rE.1, interior_subset_relint hμP_intX⟩
      have hdiff : DifferentiableAt ℝ f μP :=
        (hes.1 μP hμP_intX).differentiableAt (isOpen_interior.mem_nhds hμP_intX)
      have hsub_grad : subdiffOn X f μP = {gradient f μP} :=
        subdiffOn_eq_singleton_gradient hf_conv hμP_intX hdiff
      have hE0 : activeNonnegCone μP = {0} := activeNonnegCone_eq_singleton_zero hμP_pos
      have hC0 : activeCostCone Ψ bbar μP = {0} :=
        activeCostCone_eq_singleton_zero Ψ bbar (hact μP (hFeq ▸ hμP_rE.1))
      have hu := unrestrictedIRLSet_eq_subdiffOn_add P ν₀ hγ₁ Ψ bbar hf_conv hf_cont_P hFX
        hqual_rel ⟨rE, hμP_rE⟩
      rw [hsub_grad, hC0, hE0] at hu
      simp only [Set.add_singleton, add_zero, Set.image_id'] at hu
      have hrl_to_u : ∀ q, μP ∈ rlSet P ν₀ γ Ψ bbar f q →
          q ∈ unrestrictedIRLSet P ν₀ γ Ψ bbar f μP := fun q hq ↦ by
        rw [unrestrictedIRLSet_def,
          mem_irlSet_iff_mem_rlSet P ν₀ hγ₁ Ψ bbar hf_cont_P ⟨rE, Set.mem_univ _, hμP_rE⟩]
        exact ⟨Set.mem_univ _, hq⟩
      have hrE_u := hrl_to_u rE hμP_rE; have hr_u := hrl_to_u r hμP_r
      rw [hu, Set.singleton_add] at hrE_u hr_u
      obtain ⟨uE, huE, hEqE⟩ := hrE_u; obtain ⟨u, huU, hEq⟩ := hr_u
      have hdiff_r : r - rE = u - uE := by rw [← hEq, ← hEqE, add_sub_add_left_eq_sub]
      exact hdiff_r ▸ (potentialShapingSubspace P γ).sub_mem huU huE
  intro r hr
  have h12 : r - rE ∈ potentialShapingSubspace P₁ γ ⊓ potentialShapingSubspace P₂ γ :=
    ⟨hmem_U P₁ hP₁ r hr, hmem_U P₂ hP₂ r hr⟩
  rw [hinf] at h12; exact Set.mem_add.2 ⟨rE, rfl, r - rE, h12, add_sub_cancel rE r⟩

/-- Intersection characterization of generalizability stated under strict convexity on `X`. -/
theorem thm_intersection_on_strictConvex [Fintype S] [Fintype A] [Finite K]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} (hA : 2 ≤ Fintype.card A) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {X : Set (EuclideanSpace ℝ (S × A))} (hPX : probSimplex (S × A) ⊆ X)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_sc : StrictConvexOn ℝ X f)
    (hf_cont : ContinuousOn f (probSimplex (S × A)))
    (hes : EssentialSmoothOn P₀ ν₀ γ X f)
    {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ} (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀)
    (hqual : (bellmanFlowSet P₀ ν₀ γ ∩ interior X).Nonempty)
    {R : Set (EuclideanSpace ℝ (S × A))} {rE μE : EuclideanSpace ℝ (S × A)} (hrE : rE ∈ R)
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ f rE) {O : Set (EuclideanSpace ℝ (S × A × S))}
    (hO : O ∈ 𝓝 (transitionToEuclid P₀)) :
    IsGeneralizable P₀ ν₀ γ Ψ b₀ f R μE {P | transitionToEuclid P ∈ O} Set.univ ↔
      irlSet P₀ ν₀ γ Ψ b₀ f R μE ⊆
        {rE} + (Submodule.span ℝ {onesVec (S × A)} : Set (EuclideanSpace ℝ (S × A))) :=
  thm_intersection hA hγ₀ hγ₁ hPX hf_sc.convexOn hf_cont hes hs hqual hrE hμE hO

/-- Specialization of the generalizability intersection characterization to Shannon entropy
regularization `entropyReg β` ($\beta > 0$). -/
theorem thm_intersection_entropyReg [Fintype S] [Fintype A] [Finite K]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} (hA : 2 ≤ Fintype.card A) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ} {β : ℝ} (hβ : 0 < β)
    (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀) {R : Set (EuclideanSpace ℝ (S × A))}
    {rE μE : EuclideanSpace ℝ (S × A)} (hrE : rE ∈ R)
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ (entropyReg β) rE)
    {O : Set (EuclideanSpace ℝ (S × A × S))} (hO : O ∈ 𝓝 (transitionToEuclid P₀)) :
    IsGeneralizable P₀ ν₀ γ Ψ b₀ (entropyReg β) R μE {P | transitionToEuclid P ∈ O} Set.univ ↔
      irlSet P₀ ν₀ γ Ψ b₀ (entropyReg β) R μE ⊆
        {rE} + (Submodule.span ℝ {onesVec (S × A)} : Set (EuclideanSpace ℝ (S × A))) := by
  have ⟨μ₀, hμ₀, hpos₀, _⟩ := hs
  exact thm_intersection hA hγ₀ hγ₁ probSimplex_subset_nonnegOrthant
    (convexOn_entropyReg_nonnegOrthant hβ.le)
    ((continuousOn_entropyReg_nonnegOrthant β).mono probSimplex_subset_nonnegOrthant)
    (essentialSmoothOn_entropyReg P₀ ν₀ hγ₀.le hγ₁ hβ ⟨μ₀, hμ₀.1, hpos₀⟩)
    hs ⟨μ₀, hμ₀.1, (mem_interior_nonnegOrthant_iff μ₀).2 hpos₀⟩ hrE hμE hO

/-- Specialization of the generalizability intersection characterization to relative entropy
regularization `relEntropyReg β π₀`. -/
theorem thm_intersection_relEntropyReg [Fintype S] [Fintype A] [Finite K]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} (hA : 2 ≤ Fintype.card A) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ} {β : ℝ} (hβ : 0 < β)
    {π₀ : S → PMF A} (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal) (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀)
    {R : Set (EuclideanSpace ℝ (S × A))} {rE μE : EuclideanSpace ℝ (S × A)} (hrE : rE ∈ R)
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ (relEntropyReg β π₀) rE)
    {O : Set (EuclideanSpace ℝ (S × A × S))} (hO : O ∈ 𝓝 (transitionToEuclid P₀)) :
    IsGeneralizable P₀ ν₀ γ Ψ b₀ (relEntropyReg β π₀) R μE
        {P | transitionToEuclid P ∈ O} Set.univ ↔
      irlSet P₀ ν₀ γ Ψ b₀ (relEntropyReg β π₀) R μE ⊆
        {rE} + (Submodule.span ℝ {onesVec (S × A)} : Set (EuclideanSpace ℝ (S × A))) := by
  have ⟨μ₀, hμ₀, hpos₀, _⟩ := hs
  exact thm_intersection hA hγ₀ hγ₁ probSimplex_subset_nonnegOrthant
    (convexOn_relEntropyReg_nonnegOrthant hβ.le hπ₀)
    ((continuousOn_relEntropyReg_nonnegOrthant β hπ₀).mono probSimplex_subset_nonnegOrthant)
    (essentialSmoothOn_relEntropyReg P₀ ν₀ hγ₀.le hγ₁ hβ hπ₀ ⟨μ₀, hμ₀.1, hpos₀⟩)
    hs ⟨μ₀, hμ₀.1, (mem_interior_nonnegOrthant_iff μ₀).2 hpos₀⟩ hrE hμE hO

private lemma unit_any_bellmanFlowSet_eq_probSimplex (P : Unit → Fin 2 → PMF Unit) :
    bellmanFlowSet P (PMF.pure ()) (1 / 2) = probSimplex (Unit × Fin 2) := by
  ext μ; rw [mem_bellmanFlowSet_iff, mem_probSimplex_iff]; refine and_congr_right fun _ ↦ ?_
  have hP1 : ∀ a : Fin 2, (P () a ()).toReal = 1 := fun a ↦ by
    simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] using
      PMF.sum_toReal_eq_one (P () a)
  have hflow : ⟪flowCol P (1 / 2) (), μ⟫_ℝ = (1 / 2 : ℝ) * ∑ sa : Unit × Fin 2, μ sa := by
    rw [inner_flowCol_eq, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hP1, mul_one]; ring
  refine ⟨fun h ↦ ?_, fun hsum _ ↦ by
    rw [hflow, hsum, PMF.pure_apply]; simp only [↓reduceIte, ENNReal.toReal_one, mul_one]; norm_num⟩
  have h0 := h (); rw [hflow, PMF.pure_apply] at h0
  simp only [↓reduceIte, ENNReal.toReal_one, mul_one] at h0; linarith

private lemma interior_probSimplex_unit_eq_empty :
    interior (probSimplex (Unit × Fin 2)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hμ)
  let ν := μ + (r / 2) • basisVec ((), (0 : Fin 2))
  have hν_ball : ν ∈ Metric.ball μ r := by
    rw [Metric.mem_ball, dist_eq_norm, show ν - μ = (r / 2) • basisVec ((), (0 : Fin 2)) by
      dsimp [ν]; abel, norm_smul, Real.norm_of_nonneg (by positivity), norm_basisVec, mul_one]
    linarith
  have hν_sum := (interior_subset (hball hν_ball)).2
  simp only [ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_one, (interior_subset hμ).2] at hν_sum
  linarith

private lemma strictConvexOn_half_norm_sq :
    StrictConvexOn ℝ (probSimplex (Unit × Fin 2)) (fun μ ↦ (1 / 2 : ℝ) * ‖μ‖ ^ 2) := by
  refine ⟨convex_probSimplex, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hexp : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]; ring
  have hsub := norm_sub_sq_real x y
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    have h1 : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) -
        (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2) =
        a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by ring
    rw [hab, one_mul, ← hexp, ← hsub] at h1; exact h1
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
  linarith

/-- Refutation of the intersection equivalence without
$(\mathcal{M}^{\mathbf{P}_0} \cap \mathbf{int}\,\mathcal{X}) \neq \emptyset$: with
$\mathcal{X} = \Delta_{\mathcal{S} \times \mathcal{A}}$ and
$f(\boldsymbol{\mu}) = \frac{1}{2}\|\boldsymbol{\mu}\|_2^2$, all remaining hypotheses hold,
IRL generalizes globally, yet $\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}(\boldsymbol{\mu}^E)
\not\subseteq \mathbf{r}^E + \mathrm{span}(\mathbf{1}_{nm})$. -/
theorem exists_thm_intersection_fails_without_inter_interior :
    ∃ (P₀ : Unit → Fin 2 → PMF Unit) (ν₀ : PMF Unit) (γ : ℝ)
      (Ψ : Empty → EuclideanSpace ℝ (Unit × Fin 2)) (b₀ : Empty → ℝ)
      (X : Set (EuclideanSpace ℝ (Unit × Fin 2))) (f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ)
      (R : Set (EuclideanSpace ℝ (Unit × Fin 2))) (rE μE : EuclideanSpace ℝ (Unit × Fin 2))
      (O : Set (EuclideanSpace ℝ (Unit × Fin 2 × Unit))),
      0 < γ ∧ γ < 1 ∧ probSimplex (Unit × Fin 2) ⊆ X ∧ StrictConvexOn ℝ X f ∧
      ContinuousOn f (probSimplex (Unit × Fin 2)) ∧
      EssentialSmoothOn P₀ ν₀ γ X f ∧
      HasStrictSlater P₀ ν₀ γ Ψ b₀ ∧ rE ∈ R ∧ μE ∈ rlSet P₀ ν₀ γ Ψ b₀ f rE ∧
      O ∈ 𝓝 (transitionToEuclid P₀) ∧
      IsGeneralizable P₀ ν₀ γ Ψ b₀ f R μE {P | transitionToEuclid P ∈ O} Set.univ ∧
      ¬ (irlSet P₀ ν₀ γ Ψ b₀ f R μE ⊆
        {rE} + (Submodule.span ℝ {onesVec (Unit × Fin 2)} :
          Set (EuclideanSpace ℝ (Unit × Fin 2)))) := by
  let P₀ : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
  let ν₀ : PMF Unit := PMF.pure ()
  let γ : ℝ := 1 / 2
  let Ψ : Empty → EuclideanSpace ℝ (Unit × Fin 2) := Empty.elim
  let b₀ : Empty → ℝ := Empty.elim
  let X := probSimplex (Unit × Fin 2)
  let f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ := fun μ ↦ (1 / 2 : ℝ) * ‖μ‖ ^ 2
  let rE : EuclideanSpace ℝ (Unit × Fin 2) := (2 : ℝ) • basisVec ((), (1 : Fin 2))
  let μE : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), (1 : Fin 2))
  let R := segment ℝ rE (rE - basisVec ((), (0 : Fin 2)))
  have hcont : ContinuousOn f (probSimplex (Unit × Fin 2)) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hes : EssentialSmoothOn P₀ ν₀ γ X f :=
    ⟨fun _ hx ↦ by simp [X, interior_probSimplex_unit_eq_empty] at hx,
      fun _ _ hseq _ _ ↦ by simp [X, interior_probSimplex_unit_eq_empty] at hseq⟩
  have hμs : (1 / 2 : ℝ) • basisVec ((), (0 : Fin 2)) + (1 / 2 : ℝ) • basisVec ((), (1 : Fin 2)) ∈
      probSimplex (Unit × Fin 2) := by
    rw [mem_probSimplex_iff, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
    exact ⟨fun ⟨⟨⟩, a⟩ ↦ by fin_cases a <;> norm_num, by norm_num⟩
  have hs : HasStrictSlater P₀ ν₀ γ Ψ b₀ :=
    ⟨_, ⟨(unit_any_bellmanFlowSet_eq_probSimplex P₀).symm ▸ hμs, fun k ↦ k.elim⟩,
      fun ⟨⟨⟩, a⟩ ↦ by fin_cases a <;> simp [basisVec_apply], fun k ↦ k.elim⟩
  have hμE_prob : μE ∈ probSimplex (Unit × Fin 2) := by
    rw [mem_probSimplex_iff, Fintype.sum_prod_type]
    exact ⟨fun ⟨⟨⟩, a⟩ ↦ by fin_cases a <;> simp [μE, basisVec_apply], by simp [μE, basisVec_apply]⟩
  have hFeq : ∀ P : Unit → Fin 2 → PMF Unit, ∀ b : Empty → ℝ,
      feasibleSet P ν₀ γ Ψ b = probSimplex (Unit × Fin 2) := fun P b ↦ by
    ext μ; rw [mem_feasibleSet_iff, unit_any_bellmanFlowSet_eq_probSimplex]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k ↦ k.elim⟩⟩
  have hrl_all : ∀ P : Unit → Fin 2 → PMF Unit, ∀ b : Empty → ℝ, ∀ r ∈ R,
      rlSet P ν₀ γ Ψ b f r = {μE} := fun P b r hr ↦ by
    obtain ⟨a, t, _, ht, hab, rfl⟩ := hr
    have hr_eq : a • rE + t • (rE - basisVec ((), (0 : Fin 2))) =
        rE - t • basisVec ((), (0 : Fin 2)) := by
      calc a • rE + t • (rE - basisVec ((), (0 : Fin 2)))
        _ = (a + t) • rE - t • basisVec ((), (0 : Fin 2)) := by module
        _ = rE - t • basisVec ((), (0 : Fin 2)) := by rw [hab, one_smul]
    have hμE_mem : μE ∈ rlSet P ν₀ γ Ψ b f (rE - t • basisVec ((), (0 : Fin 2))) := by
      rw [mem_rlSet_iff, hFeq P b]; refine ⟨hμE_prob, fun ν hν ↦ ?_⟩
      have hν_sum : ν ((), (0 : Fin 2)) + ν ((), (1 : Fin 2)) = 1 := by
        simpa [Fintype.sum_prod_type, Fin.sum_univ_two] using hν.2
      have hν0 : 0 ≤ ν ((), (0 : Fin 2)) := hν.1 _
      have hν1 : ν ((), (1 : Fin 2)) = 1 - ν ((), (0 : Fin 2)) := by linarith
      have hnorm_ν : ‖ν‖ ^ 2 = (ν ((), (0 : Fin 2))) ^ 2 + (ν ((), (1 : Fin 2))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hip_ν : ⟪rE - t • basisVec ((), (0 : Fin 2)), ν⟫_ℝ =
          2 * ν ((), (1 : Fin 2)) - t * ν ((), (0 : Fin 2)) := by
        simp [rE, inner_sub_left, real_inner_smul_left]
      have hip_E : ⟪rE - t • basisVec ((), (0 : Fin 2)), μE⟫_ℝ = 2 := by
        simp [rE, μE, inner_sub_left, real_inner_smul_left, basisVec_apply]
      rw [cmdpObj_apply, cmdpObj_apply, hip_ν, hip_E]
      dsimp only [f]; rw [hnorm_ν, show ‖μE‖ ^ 2 = 1 by simp [μE], hν1]
      nlinarith [sq_nonneg (ν ((), (0 : Fin 2))), mul_nonneg ht hν0]
    rw [hr_eq]
    exact (subsingleton_rlSet_of_strictConvexOn P ν₀ γ Ψ b
      (hFeq P b ▸ strictConvexOn_half_norm_sq) _).eq_singleton_of_mem hμE_mem
  have hμE_rl₀ : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ f rE := by
    rw [hrl_all P₀ b₀ rE (left_mem_segment _ _ _)]; exact rfl
  refine ⟨P₀, ν₀, γ, Ψ, b₀, X, f, R, rE, μE, Set.univ, by norm_num, by norm_num, Subset.rfl,
    strictConvexOn_half_norm_sq, hcont, hes, hs, left_mem_segment _ _ _, hμE_rl₀, Filter.univ_mem,
    fun r hr r' hr' P _ b _ ↦ by rw [hrl_all P b r hr.1, hrl_all P b r' hr'.1], fun hsub ↦ ?_⟩
  let rbad := rE - basisVec ((), (0 : Fin 2))
  have hrbad_irl : rbad ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE := by
    rw [mem_irlSet_iff_mem_rlSet P₀ ν₀ (by norm_num : γ < 1) Ψ b₀ (hFeq P₀ b₀ ▸ hcont)
      ⟨rE, left_mem_segment _ _ _, hμE_rl₀⟩]
    exact ⟨right_mem_segment _ _ _, by rw [hrl_all P₀ b₀ rbad (right_mem_segment _ _ _)]; rfl⟩
  obtain ⟨_, ha, u, hu, heq⟩ := Set.mem_add.1 (hsub hrbad_irl)
  rw [Set.mem_singleton_iff] at ha; subst ha
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
  have hneg : c • onesVec (Unit × Fin 2) = -basisVec ((), (0 : Fin 2)) :=
    add_left_cancel (by simpa only [rbad, sub_eq_add_neg] using heq)
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Unit × Fin 2) ↦ v ((), (0 : Fin 2))) hneg
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Unit × Fin 2) ↦ v ((), (1 : Fin 2))) hneg
  simp [basisVec_apply] at h0 h1; linarith

end IntersectionTheorem

/-! ### Non-Generalizability for Unrestricted Rewards -/

section NonGeneralizability

variable {S A K : Type*}

/-- When $|\mathcal{S}| \ge 2$, $\mathcal{A}$ is nonempty, and $0 \le \gamma < 1$, no column
$(\mathbf{E} - \gamma \mathbf{P})_{\cdot, s_0}$ lies in $\mathrm{span}(\mathbf{1}_{nm})$. -/
theorem flowCol_notMem_span_onesVec [Fintype S] (hS : 2 ≤ Fintype.card S) [Nonempty A]
    (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) :
    flowCol P γ s₀ ∉ Submodule.span ℝ {onesVec (S × A)} := by
  classical
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  obtain ⟨s₁, s₂, hne⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le one_lt_two hS)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hcoord : ∀ s : S, flowCol P γ s₀ (s, a₀) = c := fun s ↦ by
    simpa only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one] using
      congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v (s, a₀)) hc.symm
  have hc_ge : 1 - γ ≤ c := by
    have h0 := hcoord s₀; rw [flowCol_apply, ite_eq_left rfl] at h0
    have hle1 : (P s₀ a₀ s₀).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (P s₀ a₀) s₀)
    nlinarith
  obtain ⟨s', hs'⟩ : ∃ s' : S, s' ≠ s₀ := if h1 : s₁ = s₀ then ⟨s₂, h1 ▸ hne.symm⟩ else ⟨s₁, h1⟩
  have hc_le : c ≤ 0 := by
    have h' := hcoord s'; rw [flowCol_apply, ite_eq_right hs', zero_sub] at h'
    nlinarith [mul_nonneg hγ₀ (ENNReal.toReal_nonneg : 0 ≤ (P s' a₀ s₀).toReal)]
  linarith

/-- Strict inclusion $\mathrm{span}(\mathbf{1}_{nm}) \subsetneq \mathcal{U}^{\mathbf{P}}$
whenever $|\mathcal{S}| \ge 2$, $\mathcal{A}$ is nonempty, and $0 \le \gamma < 1$. -/
theorem span_onesVec_lt_potentialShapingSubspace [Fintype S] (hS : 2 ≤ Fintype.card S)
    [Nonempty A] (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Submodule.span ℝ {onesVec (S × A)} < potentialShapingSubspace P γ := by
  refine lt_of_le_not_ge (Submodule.span_le.2
    (Set.singleton_subset_iff.2 (onesVec_mem_potentialShapingSubspace P hγ₁.ne))) fun hle ↦ ?_
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card S)
  exact flowCol_notMem_span_onesVec hS P hγ₀ hγ₁ s₀
    (hle (potentialShapingSubspace_def P γ ▸ Submodule.subset_span ⟨s₀, rfl⟩))

/-- For unrestricted rewards $\mathcal{R} = \mathbb{R}^{nm}$ with $|\mathcal{S}| \ge 2$ and
$|\mathcal{A}| \ge 2$, IRL does not generalize to any neighborhood $\mathcal{O}_{\mathbf{P}_0}$
of $\mathbf{P}_0$ and $\mathcal{B} = \mathbb{R}^k$. -/
theorem cor_non_gen [Fintype S] [Fintype A] [Finite K]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} (hS : 2 ≤ Fintype.card S) (hA : 2 ≤ Fintype.card A)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_cont : ContinuousOn f (probSimplex (S × A)))
    {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ} (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀)
    {rE μE : EuclideanSpace ℝ (S × A)} (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ f rE)
    {O : Set (EuclideanSpace ℝ (S × A × S))} (hO : O ∈ 𝓝 (transitionToEuclid P₀)) :
    ¬ IsGeneralizable P₀ ν₀ γ Ψ b₀ f Set.univ μE {P | transitionToEuclid P ∈ O} Set.univ := by
  intro hgen
  obtain ⟨ρ₁, hρ₁, hball_slater⟩ := exists_ball_hasStrictSlater hγ₀.le hγ₁ hs
  let O' := O ∩ Metric.ball (transitionToEuclid P₀) ρ₁
  have hO' : O' ∈ 𝓝 (transitionToEuclid P₀) := Filter.inter_mem hO (Metric.ball_mem_nhds _ hρ₁)
  obtain ⟨P₁, P₂, hP₁, hP₂, hinf⟩ :=
    exists_inf_potentialShapingSubspace_eq_span_onesVec hA hγ₀ hγ₁ hO'
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card S)
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card A)
  let u : EuclideanSpace ℝ (S × A) := flowCol P₀ γ s₀
  have hf_cont₀ : ContinuousOn f (feasibleSet P₀ ν₀ γ Ψ b₀) :=
    hf_cont.mono (feasibleSet_subset_probSimplex P₀ ν₀ hγ₁ Ψ b₀)
  have ht_irl : ∀ t : ℝ, rE + t • u ∈ irlSet P₀ ν₀ γ Ψ b₀ f Set.univ μE := fun t ↦ by
    refine (mem_irlSet_iff_mem_rlSet P₀ ν₀ hγ₁ Ψ b₀ hf_cont₀
      ⟨rE, Set.mem_univ _, hμE⟩ (rE + t • u)).2 ⟨Set.mem_univ _, hμE.1, fun ν hν ↦ ?_⟩
    have horth : ⟪u, ν⟫_ℝ = ⟪u, μE⟫_ℝ := sub_eq_zero.1 <| by
      rw [← inner_sub_right]
      exact inner_sub_eq_zero_of_mem_potentialShapingSubspace P₀ ν₀ γ hν.1 hμE.1.1
        (potentialShapingSubspace_def P₀ γ ▸ Submodule.subset_span ⟨s₀, rfl⟩)
    have hopt := ((mem_rlSet_iff P₀ ν₀ γ Ψ b₀ f rE μE).1 hμE).2 ν hν
    dsimp only [Set.mem_ofPred_eq] at hopt ⊢
    rw [cmdpObj_apply, cmdpObj_apply] at hopt ⊢
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth]
    linarith
  have hrE_irl : rE ∈ irlSet P₀ ν₀ γ Ψ b₀ f Set.univ μE := by
    simpa only [zero_smul, add_zero] using ht_irl 0
  have hu_mem : ∀ P : S → A → PMF S, transitionToEuclid P ∈ O' →
      u ∈ potentialShapingSubspace P γ := fun P hPO' ↦ by
    have hdist : ‖transitionToEuclid P - transitionToEuclid P₀‖ < ρ₁ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hPO'.2
    have hsP : HasStrictSlater P ν₀ γ Ψ b₀ := hball_slater P hdist
    obtain ⟨μ₀, hμ₀M, hpos₀⟩ := hsP.exists_pos_bellmanFlowSet
    let bbar : K → ℝ := fun k ↦ ‖Ψ k‖ + 1
    obtain ⟨_, hFeq, _, _⟩ := relaxed_feasibleSet_properties P ν₀ hγ₁ Ψ
    have hf_cont_P := hf_cont.mono (feasibleSet_subset_probSimplex P ν₀ hγ₁ Ψ bbar)
    obtain ⟨μP, hμP_rE⟩ := nonempty_rlSet_of_continuousOn P ν₀ hγ₁ Ψ bbar hf_cont_P
      (hFeq ▸ ⟨μ₀, hμ₀M⟩) rE
    have hμP_r : ∀ t : ℝ, μP ∈ rlSet P ν₀ γ Ψ bbar f (rE + t • u) := fun t ↦
      (hgen (rE + t • u) (ht_irl t) rE hrE_irl P hPO'.1 bbar (Set.mem_univ _)) ▸ hμP_rE
    have horth_diff : ∀ ν ∈ bellmanFlowSet P ν₀ γ, ⟪u, ν - μP⟫_ℝ = 0 := fun ν hν ↦ by
      have hle_t : ∀ t : ℝ, t * ⟪u, ν - μP⟫_ℝ ≤ cmdpObj f μP rE - cmdpObj f ν rE := fun t ↦ by
        have hopt := (hμP_r t).2 (hFeq ▸ hν)
        dsimp only [Set.mem_ofPred_eq] at hopt
        rw [cmdpObj_apply, cmdpObj_apply, inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left] at hopt
        rw [inner_sub_right]
        linarith [show cmdpObj f μP rE = ⟪rE, μP⟫_ℝ - f μP from rfl,
          show cmdpObj f ν rE = ⟪rE, ν⟫_ℝ - f ν from rfl]
      by_contra hne
      have hbad := hle_t ((cmdpObj f μP rE - cmdpObj f ν rE + 1) / ⟪u, ν - μP⟫_ℝ)
      rw [div_mul_cancel₀ _ hne] at hbad
      linarith
    let U := potentialShapingSubspace P γ
    let proj := U.starProjection u
    let w := u - proj
    have hproj_mem : proj ∈ U := U.starProjection_apply_mem u
    have hw_orth : w ∈ Uᗮ := U.sub_starProjection_mem_orthogonal u
    have hproj_w : ⟪proj, w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact U.starProjection_inner_eq_zero u proj hproj_mem
    let ε₀ : ℝ := Finset.univ.inf' ⟨(s₀, a₀), Finset.mem_univ _⟩ μ₀
    have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff _).2 fun sa _ ↦ hpos₀ sa
    let δ : ℝ := ε₀ / (‖w‖ + 1)
    have hδ : 0 < δ := div_pos hε₀ (by positivity)
    have hstep_mem : μ₀ + δ • w ∈ bellmanFlowSet P ν₀ γ := by
      refine ⟨fun sa ↦ ?_, fun s' ↦ ?_⟩
      · have hle_ε : ε₀ ≤ μ₀ sa := Finset.inf'_le _ (Finset.mem_univ sa)
        have hw_sa : |w sa| ≤ ‖w‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w sa
        have hmul_lt : δ * ‖w‖ < ε₀ := by
          rw [show δ * ‖w‖ = ε₀ * (‖w‖ / (‖w‖ + 1)) by dsimp [δ]; ring]
          exact mul_lt_of_lt_one_right hε₀ (div_lt_one (by positivity) |>.2 (lt_add_one ‖w‖))
        have hw_neg : -‖w‖ ≤ w sa := (neg_abs_le (w sa)).trans' (neg_le_neg hw_sa)
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith
      · have hflow_mem : flowCol P γ s' ∈ U := by
          dsimp only [U]
          rw [potentialShapingSubspace_def]
          exact Submodule.subset_span ⟨s', rfl⟩
        have hflow_orth : ⟪flowCol P γ s', w⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal U w).1 hw_orth _ hflow_mem
        rw [inner_add_right, real_inner_smul_right, hflow_orth, mul_zero, add_zero, hμ₀M.2 s']
    have h1 := horth_diff (μ₀ + δ • w) hstep_mem
    have h0 := horth_diff μ₀ hμ₀M
    have hdiff_w : ⟪u, w⟫_ℝ = 0 := by
      have hmul : δ * ⟪u, w⟫_ℝ = 0 := by
        have heq : ⟪u, (μ₀ + δ • w) - μP⟫_ℝ - ⟪u, μ₀ - μP⟫_ℝ = δ * ⟪u, w⟫_ℝ := by
          rw [← inner_sub_right, show (μ₀ + δ • w) - μP - (μ₀ - μP) = δ • w by abel,
            real_inner_smul_right]
        linarith
      exact (mul_eq_zero.1 hmul).resolve_left hδ.ne'
    have hww : ⟪w, w⟫_ℝ = 0 := by
      have hu_eq : u = proj + w := by dsimp [w]; abel
      rw [hu_eq, inner_add_left, hproj_w, zero_add] at hdiff_w
      exact hdiff_w
    have hw0 : w = 0 := inner_self_eq_zero.1 hww
    have hu_proj : u = proj := sub_eq_zero.1 hw0
    exact hu_proj ▸ hproj_mem
  have h12 : u ∈ potentialShapingSubspace P₁ γ ⊓ potentialShapingSubspace P₂ γ :=
    ⟨hu_mem P₁ hP₁, hu_mem P₂ hP₂⟩
  rw [hinf] at h12
  have : Nonempty A := ⟨a₀⟩
  exact flowCol_notMem_span_onesVec hS P₀ hγ₀.le hγ₁ s₀ h12

/-- Specialization of unrestricted-reward non-generalizability to Shannon entropy regularization
`entropyReg β`. -/
theorem cor_non_gen_entropyReg [Fintype S] [Fintype A] [Finite K]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} (hS : 2 ≤ Fintype.card S) (hA : 2 ≤ Fintype.card A)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ}
    {β : ℝ} (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀) {rE μE : EuclideanSpace ℝ (S × A)}
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ (entropyReg β) rE)
    {O : Set (EuclideanSpace ℝ (S × A × S))} (hO : O ∈ 𝓝 (transitionToEuclid P₀)) :
    ¬ IsGeneralizable P₀ ν₀ γ Ψ b₀ (entropyReg β) Set.univ μE
        {P | transitionToEuclid P ∈ O} Set.univ :=
  cor_non_gen hS hA hγ₀ hγ₁
    ((continuousOn_entropyReg_nonnegOrthant β).mono probSimplex_subset_nonnegOrthant) hs hμE hO

/-- Specialization of unrestricted-reward non-generalizability to relative entropy regularization
`relEntropyReg β π₀`. -/
theorem cor_non_gen_relEntropyReg [Fintype S] [Fintype A] [Finite K]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} (hS : 2 ≤ Fintype.card S) (hA : 2 ≤ Fintype.card A)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ}
    {β : ℝ} (hβ : 0 < β) {π₀ : S → PMF A} (hπ₀ : ∀ s a, 0 < (π₀ s a).toReal)
    (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀) {rE μE : EuclideanSpace ℝ (S × A)}
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ (relEntropyReg β π₀) rE)
    {O : Set (EuclideanSpace ℝ (S × A × S))} (hO : O ∈ 𝓝 (transitionToEuclid P₀)) :
    ¬ IsGeneralizable P₀ ν₀ γ Ψ b₀ (relEntropyReg β π₀) Set.univ μE
        {P | transitionToEuclid P ∈ O} Set.univ := by
  intro hgen
  have hsub := (thm_intersection_relEntropyReg hA hγ₀ hγ₁ hβ hπ₀ hs (Set.mem_univ rE) hμE hO).1
    hgen
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card S)
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card A)
  let u : EuclideanSpace ℝ (S × A) := flowCol P₀ γ s₀
  have hf_cont₀ : ContinuousOn (relEntropyReg β π₀) (feasibleSet P₀ ν₀ γ Ψ b₀) :=
    (continuousOn_relEntropyReg_nonnegOrthant β hπ₀).mono fun _ hx ↦ hx.1.1
  have hru_irl : rE + u ∈ irlSet P₀ ν₀ γ Ψ b₀ (relEntropyReg β π₀) Set.univ μE := by
    refine (mem_irlSet_iff_mem_rlSet P₀ ν₀ hγ₁ Ψ b₀ hf_cont₀
      ⟨rE, Set.mem_univ _, hμE⟩ (rE + u)).2 ⟨Set.mem_univ _, hμE.1, fun ν hν ↦ ?_⟩
    have horth : ⟪u, ν⟫_ℝ = ⟪u, μE⟫_ℝ := sub_eq_zero.1 <| by
      rw [← inner_sub_right]
      exact inner_sub_eq_zero_of_mem_potentialShapingSubspace P₀ ν₀ γ hν.1 hμE.1.1
        (potentialShapingSubspace_def P₀ γ ▸ Submodule.subset_span ⟨s₀, rfl⟩)
    have hopt := ((mem_rlSet_iff P₀ ν₀ γ Ψ b₀ (relEntropyReg β π₀) rE μE).1 hμE).2 ν hν
    dsimp only [Set.mem_ofPred_eq] at hopt ⊢
    rw [cmdpObj_apply, cmdpObj_apply] at hopt ⊢
    rw [inner_add_left, inner_add_left, horth]
    linarith
  obtain ⟨r', hr', v, hv, heq⟩ := Set.mem_add.1 (hsub hru_irl)
  rw [Set.mem_singleton_iff] at hr'
  subst hr'
  have huv : flowCol P₀ γ s₀ = v := add_left_cancel heq.symm
  have : Nonempty A := ⟨a₀⟩
  exact flowCol_notMem_span_onesVec hS P₀ hγ₀.le hγ₁ s₀ (huv ▸ hv)

end NonGeneralizability

/-! ### Linear Reward Identifiability and Rank Condition -/

section LinearRewardIdentifiability

variable {S A K D : Type*}

/-- Matrix $\mathbf{\Phi} \in \mathbb{R}^{\iota \times D}$ with columns $\mathbf{\Phi}_d$. -/
def featureMatrix {ι : Type*} (Φ : D → EuclideanSpace ℝ ι) : Matrix ι D ℝ :=
  Matrix.of fun i d ↦ Φ d i

/-- Definitional unfolding of `featureMatrix`. -/
lemma featureMatrix_def {ι : Type*} (Φ : D → EuclideanSpace ℝ ι) :
    featureMatrix Φ = Matrix.of fun i d ↦ Φ d i := rfl

/-- Entry evaluation of `featureMatrix`. -/
@[simp, grind =] lemma featureMatrix_apply {ι : Type*} (Φ : D → EuclideanSpace ℝ ι) (i : ι)
    (d : D) : featureMatrix Φ i d = Φ d i := rfl

/-- The rank of `featureMatrix Φ` equals $\dim \mathrm{span}(\mathbf{\Phi})$. -/
theorem rank_featureMatrix {ι : Type*} [Fintype D] (Φ : D → EuclideanSpace ℝ ι) :
    (featureMatrix Φ).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range Φ)) := by
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  have hmap : Submodule.map e.toLinearMap (Submodule.span ℝ (Set.range Φ)) =
      Submodule.span ℝ (Set.range (featureMatrix Φ).col) := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hcomp : (e.toLinearMap ∘ Φ) = (featureMatrix Φ).col := funext fun d ↦ funext fun i ↦ rfl
    rw [hcomp]
  rw [Matrix.rank_eq_finrank_span_cols, ← hmap, LinearEquiv.finrank_map_eq]

/-- Block-column rank additivity $\mathrm{rank}[\mathbf{\Phi}, \mathbf{\Xi}] =
\mathrm{rank}\,\mathbf{\Phi} + \mathrm{rank}\,\mathbf{\Xi}$ is equivalent to
$\mathrm{span}(\mathbf{\Phi}) \cap \mathrm{span}(\mathbf{\Xi}) = \{\mathbf{0}\}$. -/
theorem rank_fromCols_eq_add_iff_disjoint_span {ι D₁ D₂ : Type*} [Fintype D₁] [Fintype D₂]
    (Φ : D₁ → EuclideanSpace ℝ ι) (Ξ : D₂ → EuclideanSpace ℝ ι) :
    (Matrix.fromCols (featureMatrix Φ) (featureMatrix Ξ)).rank =
        (featureMatrix Φ).rank + (featureMatrix Ξ).rank ↔
      Submodule.span ℝ (Set.range Φ) ⊓ Submodule.span ℝ (Set.range Ξ) = ⊥ := by
  have hUfin : Module.Finite ℝ (Submodule.span ℝ (Set.range Φ)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range Φ)
  have hVfin : Module.Finite ℝ (Submodule.span ℝ (Set.range Ξ)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range Ξ)
  have hinf_fin : Module.Finite ℝ
      (Submodule.span ℝ (Set.range Φ) ⊓ Submodule.span ℝ (Set.range Ξ) :
        Submodule ℝ (EuclideanSpace ℝ ι)) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  have hcol_eq : Matrix.fromCols (featureMatrix Φ) (featureMatrix Ξ) =
      featureMatrix (Sum.elim Φ Ξ) := by ext i (d | d) <;> rfl
  have hspan_eq : Submodule.span ℝ (Set.range (Sum.elim Φ Ξ)) =
      Submodule.span ℝ (Set.range Φ) ⊔ Submodule.span ℝ (Set.range Ξ) := by
    have hrange : Set.range (Sum.elim Φ Ξ) = Set.range Φ ∪ Set.range Ξ := by ext x; simp
    rw [hrange, Submodule.span_union]
  rw [hcol_eq, rank_featureMatrix, rank_featureMatrix, rank_featureMatrix, hspan_eq]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (Set.range Φ)) (Submodule.span ℝ (Set.range Ξ))
  constructor
  · intro heq
    exact Submodule.finrank_eq_zero.1 (by omega : Module.finrank ℝ
      (↥(Submodule.span ℝ (Set.range Φ) ⊓ Submodule.span ℝ (Set.range Ξ))) = 0)
  · intro hbot; rw [hbot, finrank_bot, add_zero] at hdim; exact hdim

/-- Exact equivalence between the block-column rank additivity condition for
$\mathbf{\Xi} = [\mathbf{E} - \gamma\mathbf{P}_0, \mathbf{\Psi}]$ and
$\mathrm{span}(\mathbf{\Phi}) \cap (\mathcal{U}^{\mathbf{P}_0} + \mathrm{span}(\mathbf{\Psi})) =
\{\mathbf{0}\}$. -/
theorem rank_fromCols_eq_add_iff_disjoint [Fintype S] [Fintype K] [Fintype D]
    (P₀ : S → A → PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A))
    (Φ : D → EuclideanSpace ℝ (S × A)) :
    (Matrix.fromCols (featureMatrix Φ)
        (Matrix.fromCols (featureMatrix (flowCol P₀ γ)) (featureMatrix Ψ))).rank =
        (featureMatrix Φ).rank +
          (Matrix.fromCols (featureMatrix (flowCol P₀ γ)) (featureMatrix Ψ)).rank ↔
      Submodule.span ℝ (Set.range Φ) ⊓
        (potentialShapingSubspace P₀ γ ⊔ Submodule.span ℝ (Set.range Ψ)) = ⊥ := by
  have hXi : Matrix.fromCols (featureMatrix (flowCol P₀ γ)) (featureMatrix Ψ) =
      featureMatrix (Sum.elim (flowCol P₀ γ) Ψ) := by ext i (j | j) <;> rfl
  have hspan : Submodule.span ℝ (Set.range (Sum.elim (flowCol P₀ γ) Ψ)) =
      potentialShapingSubspace P₀ γ ⊔ Submodule.span ℝ (Set.range Ψ) := by
    have hrange : Set.range (Sum.elim (flowCol P₀ γ) Ψ) =
        Set.range (flowCol P₀ γ) ∪ Set.range Ψ := by ext x; simp
    rw [hrange, Submodule.span_union, potentialShapingSubspace_def]
  rw [hXi, rank_fromCols_eq_add_iff_disjoint_span, hspan]

/-- **Linear reward identifiability (subspace form)**: under `HasStrictSlater`,
$(\mathcal{F}^{\mathbf{P}_0, \mathbf{b}_0} \cap \mathbf{int}\,\mathcal{X}) \neq \emptyset$,
convexity, continuity, essential smoothness, realizability
$\boldsymbol{\mu}^E \in \mathsf{RL}_{\mathcal{F}}^{\mathbf{P}_0, \mathbf{b}_0}(\mathbf{r}^E)$
for $\mathbf{r}^E \in \mathcal{R} \subseteq \mathrm{span}(\mathbf{\Phi})$, and
$\mathrm{span}(\mathbf{\Phi}) \cap (\mathcal{U}^{\mathbf{P}_0} + \mathrm{span}(\mathbf{\Psi})) =
\{\mathbf{0}\}$, we have
$\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}^{\mathbf{P}_0, \mathbf{b}_0}(\boldsymbol{\mu}^E) =
\{\mathbf{r}^E\}$. -/
theorem prop_linear_reward_identifiability_of_disjoint [Fintype S] [Fintype A] [Finite K]
    (P₀ : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b₀ : K → ℝ) {X : Set (EuclideanSpace ℝ (S × A))}
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_cont : ContinuousOn f (feasibleSet P₀ ν₀ γ Ψ b₀)) (hMX : bellmanFlowSet P₀ ν₀ γ ⊆ X)
    (hqual : (feasibleSet P₀ ν₀ γ Ψ b₀ ∩ interior X).Nonempty)
    (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀) (hes : EssentialSmoothOn P₀ ν₀ γ X f)
    {R : Set (EuclideanSpace ℝ (S × A))} {rE μE : EuclideanSpace ℝ (S × A)} (hrE : rE ∈ R)
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ f rE) (Φ : D → EuclideanSpace ℝ (S × A))
    (hR_sub : R ⊆ (Submodule.span ℝ (Set.range Φ) : Set (EuclideanSpace ℝ (S × A))))
    (hdisj : Submodule.span ℝ (Set.range Φ) ⊓
      (potentialShapingSubspace P₀ γ ⊔ Submodule.span ℝ (Set.range Ψ)) = ⊥) :
    irlSet P₀ ν₀ γ Ψ b₀ f R μE = {rE} := by
  have hrE_irl : rE ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE :=
    (mem_irlSet_iff_mem_rlSet P₀ ν₀ hγ₁ Ψ b₀ hf_cont ⟨rE, hrE, hμE⟩ rE).2 ⟨hrE, hμE⟩
  have hu := unrestrictedIRLSet_eq_singleton_gradient_add P₀ ν₀ hγ₁ Ψ b₀ hf_conv hf_cont hMX
    hqual hs hes ⟨rE, hμE⟩
  have hCone_sub : activeCostCone Ψ b₀ μE ⊆
      (Submodule.span ℝ (Set.range Ψ) : Set (EuclideanSpace ℝ (S × A))) := fun c hc ↦ by
    rw [activeCostCone_def, SetLike.mem_coe] at hc
    exact Submodule.span_mono (Set.image_subset_range _ _) (PointedCone.hull_le_span ℝ _ hc)
  have hmem_UV : ∀ r ∈ irlSet P₀ ν₀ γ Ψ b₀ f R μE,
      r - gradient f μE ∈ potentialShapingSubspace P₀ γ ⊔ Submodule.span ℝ (Set.range Ψ) :=
    fun r hr ↦ by
      have hr_u : r ∈ unrestrictedIRLSet P₀ ν₀ γ Ψ b₀ f μE := by
        rw [irlSet_eq_unrestrictedIRLSet_inter P₀ ν₀ hγ₁ Ψ b₀ hf_cont ⟨rE, hrE, hμE⟩] at hr
        exact hr.1
      rw [hu, Set.singleton_add] at hr_u; obtain ⟨w, hw, heq⟩ := hr_u
      obtain ⟨u, huU, c, hcC, rfl⟩ := Set.mem_add.1 hw; rw [sub_eq_of_eq_add' heq.symm]
      exact Submodule.add_mem _ (Submodule.mem_sup_left huU)
        (Submodule.mem_sup_right (hCone_sub hcC))
  ext r; rw [Set.mem_singleton_iff]; refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ hrE_irl⟩
  have hsub_UV : r - rE ∈ potentialShapingSubspace P₀ γ ⊔ Submodule.span ℝ (Set.range Ψ) := by
    rw [show r - rE = (r - gradient f μE) - (rE - gradient f μE) by abel]
    exact Submodule.sub_mem _ (hmem_UV r hr) (hmem_UV rE hrE_irl)
  have hsub_W : r - rE ∈ Submodule.span ℝ (Set.range Φ) :=
    Submodule.sub_mem _ (hR_sub hr.1) (hR_sub hrE)
  have hmem_bot : r - rE ∈ Submodule.span ℝ (Set.range Φ) ⊓
      (potentialShapingSubspace P₀ γ ⊔ Submodule.span ℝ (Set.range Ψ)) := ⟨hsub_W, hsub_UV⟩
  rw [hdisj, Submodule.mem_bot] at hmem_bot; exact sub_eq_zero.1 hmem_bot

/-- **Linear reward identifiability (matrix-rank form)**: under
$\mathrm{rank}[\mathbf{\Phi}, \mathbf{\Xi}] = \mathrm{rank}\,\mathbf{\Phi} +
\mathrm{rank}\,\mathbf{\Xi}$ with $\mathbf{\Xi} =
[\mathbf{E} - \gamma\mathbf{P}_0, \mathbf{\Psi}]$,
$\mathsf{IRL}_{\mathcal{R}, \mathcal{F}}^{\mathbf{P}_0, \mathbf{b}_0}(\boldsymbol{\mu}^E) =
\{\mathbf{r}^E\}$. -/
theorem prop_linear_reward_identifiability [Fintype S] [Fintype A] [Fintype K] [Fintype D]
    (P₀ : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b₀ : K → ℝ) {X : Set (EuclideanSpace ℝ (S × A))}
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_cont : ContinuousOn f (feasibleSet P₀ ν₀ γ Ψ b₀)) (hMX : bellmanFlowSet P₀ ν₀ γ ⊆ X)
    (hqual : (feasibleSet P₀ ν₀ γ Ψ b₀ ∩ interior X).Nonempty)
    (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀) (hes : EssentialSmoothOn P₀ ν₀ γ X f)
    {R : Set (EuclideanSpace ℝ (S × A))} {rE μE : EuclideanSpace ℝ (S × A)} (hrE : rE ∈ R)
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ f rE) (Φ : D → EuclideanSpace ℝ (S × A))
    (hR_sub : R ⊆ (Submodule.span ℝ (Set.range Φ) : Set (EuclideanSpace ℝ (S × A))))
    (hrank : (Matrix.fromCols (featureMatrix Φ)
        (Matrix.fromCols (featureMatrix (flowCol P₀ γ)) (featureMatrix Ψ))).rank =
      (featureMatrix Φ).rank +
        (Matrix.fromCols (featureMatrix (flowCol P₀ γ)) (featureMatrix Ψ)).rank) :
    irlSet P₀ ν₀ γ Ψ b₀ f R μE = {rE} :=
  prop_linear_reward_identifiability_of_disjoint P₀ ν₀ hγ₁ Ψ b₀ hf_conv hf_cont hMX hqual hs hes
    hrE hμE Φ hR_sub ((rank_fromCols_eq_add_iff_disjoint P₀ γ Ψ Φ).1 hrank)

/-- Under the block-column rank condition for linear reward features, IRL generalizes to
arbitrary transition laws `Pset` and constraint thresholds `Bset`. -/
theorem isGeneralizable_of_linear_reward_identifiability [Fintype S] [Fintype A] [Fintype K]
    [Fintype D] (P₀ : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b₀ : K → ℝ) {X : Set (EuclideanSpace ℝ (S × A))}
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_cont : ContinuousOn f (feasibleSet P₀ ν₀ γ Ψ b₀)) (hMX : bellmanFlowSet P₀ ν₀ γ ⊆ X)
    (hqual : (feasibleSet P₀ ν₀ γ Ψ b₀ ∩ interior X).Nonempty)
    (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀) (hes : EssentialSmoothOn P₀ ν₀ γ X f)
    {R : Set (EuclideanSpace ℝ (S × A))} {rE μE : EuclideanSpace ℝ (S × A)} (hrE : rE ∈ R)
    (hμE : μE ∈ rlSet P₀ ν₀ γ Ψ b₀ f rE) (Φ : D → EuclideanSpace ℝ (S × A))
    (hR_sub : R ⊆ (Submodule.span ℝ (Set.range Φ) : Set (EuclideanSpace ℝ (S × A))))
    (hrank : (Matrix.fromCols (featureMatrix Φ)
        (Matrix.fromCols (featureMatrix (flowCol P₀ γ)) (featureMatrix Ψ))).rank =
      (featureMatrix Φ).rank +
        (Matrix.fromCols (featureMatrix (flowCol P₀ γ)) (featureMatrix Ψ)).rank)
    (Pset : Set (S → A → PMF S)) (Bset : Set (K → ℝ)) :
    IsGeneralizable P₀ ν₀ γ Ψ b₀ f R μE Pset Bset := by
  have heq := prop_linear_reward_identifiability P₀ ν₀ hγ₁ Ψ b₀ hf_conv hf_cont hMX hqual hs hes
    hrE hμE Φ hR_sub hrank
  refine isGeneralizable_of_subset_add_span_onesVec (rE := rE) hγ₁ ?_ Pset Bset
  rw [heq, Set.singleton_subset_iff]
  exact Set.mem_add.2 ⟨rE, rfl, 0, Submodule.zero_mem _, add_zero rE⟩

end LinearRewardIdentifiability

end Papers.arxiv_2306_00629
end
