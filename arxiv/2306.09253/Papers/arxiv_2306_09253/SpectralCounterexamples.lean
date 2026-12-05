module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09253.MinMaxSpectralConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Spectral Counterexamples and Multi-Equilibrium Witnesses for MinMax Networks

This module formalizes concrete counterexamples and non-uniqueness witnesses for Section 3
(`\label{jndis}`, Theorem 2 `\label{th:1Dv2dis}`) of Lohmiller, Gassert, and Slotine,
"MinMax Networks" (`arXiv:2306.09253v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.measurement_space_rate_fails_under_active_constraint`:
  counterexample showing the upper measurement-space convergence bound fails when an edge
  constraint activates ($\lambda < 0$).
- `Papers.arxiv_2306_09253.measurement_space_lower_rate_fails_under_active_constraint`:
  counterexample showing the lower measurement-space rate bound fails under an active edge
  constraint.
- `Papers.arxiv_2306_09253.paramContractionOp_inactive_eigenvalue_one`: any basic neuron index
  never selected by `kStar` yields a unit eigenvector of `paramContractionOp` with eigenvalue `1`.
- `Papers.arxiv_2306_09253.minmax_multiple_equilibria_across_pieces`: explicit smooth global
  minima across distinct strictly active pieces in a 2-piece `min` network (`N = 1`, `M = 4`)
  where both pieces satisfy strict fixed-piece parameter contraction (`‖P‖ ≤ 99 / 100 < 1`).
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section SpectralCounterexamples

variable {N J M : ℕ}

private theorem lp_sum_apply {ι α : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ α) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  change WithLp.ofLp (∑ i ∈ s, f i) a = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma min2_networkEval {N : ℕ}
    {K : Fin 1 → ℕ} [∀ j, NeZero (K j)] (hK : K = ![2])
    {kind : Fin 1 → NeuronKind} (hkind : kind = ![.minNeuron])
    (W : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1)))
    {k₀ k₁ : Fin (K 0)} (hne : k₀ ≠ k₁) {a₀ a₁ : ℝ}
    (h0 : ⟪x, W 0 k₀⟫ = a₀) (h1 : ⟪x, W 0 k₁⟫ = a₁) (ha : a₀ ≤ a₁) :
    networkEval K kind W x = a₀ := by
  subst hkind
  rw [networkEval_apply, Fin.sum_univ_one]
  change neuronEval .minNeuron (W 0) x = a₀
  rw [neuronEval_minNeuron]
  have huniv : (Finset.univ : Finset (Fin (K 0))) = {k₀, k₁} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin, hK]; simp)).symm
  refine le_antisymm
    ((Finset.inf'_le (fun k : Fin (K 0) ↦ ⟪x, W 0 k⟫)
      (Finset.mem_univ k₀)).trans (le_of_eq h0))
    ((Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_)
  rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [h0]
  · rw [h1]; exact ha

private lemma min2_2d_constrainedStep
    {K : Fin 1 → ℕ} [∀ j, NeZero (K j)] (hK : K = ![2])
    {kind : Fin 1 → NeuronKind} (hkind : kind = ![.minNeuron])
    {xMeas : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hx : xMeas = ![!₂[1, 1], !₂[1, -1]])
    {yMeas : Fin 2 → ℝ} (hy : yMeas = ![1, 1])
    {α : Fin 2 → ℝ} {α₀ : ℝ} (hα : α = ![α₀, α₀])
    {kStar : Fin 2 → (j : Fin 1) → Fin (K j)} (hkStar : kStar = fun _ _ ↦ 0)
    (W₀ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2)) {a₀ a₁ : ℝ}
    (hW₀0 : W₀ 0 0 = !₂[a₀, 0])
    (hW₀1 : W₀ 0 ⟨1, by rw [hK]; decide⟩ = !₂[a₁, 0])
    (W₁ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2)) {b : ℝ}
    (hW₁ : ∀ k : Fin (K 0), W₁ 0 k = !₂[b, 0])
    (lam : EdgeConstraintIdx K 2 kStar → ℝ) {μ : ℝ} (hlam : ∀ l, lam l = μ)
    (ha : a₀ ≤ a₁) (hμ : μ ≤ 0)
    (hb₀ : b = a₀ - 2 * α₀ ^ 2 * (a₀ - 1) + 2 * μ) (hb₁ : b = a₁ - 2 * μ) :
    IsConstrainedStep (fun v _ ↦ fixedPieceUnconstrainedStep K xMeas yMeas α kStar v)
      (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0
      (paramPack W₀) (paramPack W₁) Finset.univ lam := by
  let k₁ : Fin (K 0) := ⟨1, by rw [hK]; decide⟩
  have hk₁_ne : k₁ ≠ 0 := by
    intro h; have := congr_arg Fin.val h; simp [k₁] at this
  have hk_univ : (Finset.univ : Finset (Fin (K 0))) = {0, k₁} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair hk₁_ne.symm, Finset.card_univ, Fintype.card_fin, hK]; simp)).symm
  let l₀ : EdgeConstraintIdx K 2 kStar := ⟨(0, ⟨0, k₁⟩), by rw [hkStar]; exact hk₁_ne⟩
  let l₁ : EdgeConstraintIdx K 2 kStar := ⟨(1, ⟨0, k₁⟩), by rw [hkStar]; exact hk₁_ne⟩
  have hl_ne : l₀ ≠ l₁ := by
    intro h; have := congr_arg (fun l ↦ l.1.1) h; simp [l₀, l₁] at this
  have hl_eq : ∀ l : EdgeConstraintIdx K 2 kStar, l = l₀ ∨ l = l₁ := fun ⟨⟨m, j, k⟩, hk⟩ ↦ by
    fin_cases j
    have hkmem : k ∈ ({0, k₁} : Finset (Fin (K 0))) := hk_univ ▸ Finset.mem_univ k
    rcases Finset.mem_insert.mp hkmem with rfl | hk1
    · exact absurd (by rw [hkStar]) hk
    · obtain rfl := Finset.mem_singleton.mp hk1
      fin_cases m
      · left; rfl
      · right; rfl
  have hl_univ : (Finset.univ : Finset (EdgeConstraintIdx K 2 kStar)) = {l₀, l₁} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hl_eq l
  have hx00 : ⟪xMeas 0, W₀ 0 0⟫ = a₀ := by
    rw [hx, hW₀0]; simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hx01 : ⟪xMeas 0, W₀ 0 k₁⟫ = a₁ := by
    rw [hx, hW₀1]; simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hx10 : ⟪xMeas 1, W₀ 0 0⟫ = a₀ := by
    rw [hx, hW₀0]; simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hx11 : ⟪xMeas 1, W₀ 0 k₁⟫ = a₁ := by
    rw [hx, hW₀1]; simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hnet0 : networkEval K kind W₀ (xMeas 0) = a₀ :=
    min2_networkEval hK hkind W₀ (xMeas 0) hk₁_ne.symm hx00 hx01 ha
  have hnet1 : networkEval K kind W₀ (xMeas 1) = a₀ :=
    min2_networkEval hK hkind W₀ (xMeas 1) hk₁_ne.symm hx10 hx11 ha
  have hact₀ : ∀ m : Fin 2, ∀ j : Fin 1,
      IsActiveBasicIndex (kind j) (W₀ j) (xMeas m) (kStar m j) := fun m j ↦ by
    fin_cases j
    rw [isActiveBasicIndex_iff, hkind, hkStar]
    fin_cases m
    · have h0 : neuronEval .minNeuron (W₀ 0) (xMeas 0) = a₀ := by
        simpa [networkEval_apply, hkind] using hnet0
      change ⟪xMeas 0, W₀ 0 0⟫ = neuronEval .minNeuron (W₀ 0) (xMeas 0)
      rw [h0, hx00]
    · have h1 : neuronEval .minNeuron (W₀ 0) (xMeas 1) = a₀ := by
        simpa [networkEval_apply, hkind] using hnet1
      change ⟪xMeas 1, W₀ 0 0⟫ = neuronEval .minNeuron (W₀ 0) (xMeas 1)
      rw [h1, hx10]
  rw [isConstrainedStep_iff]
  refine ⟨?_, ?_, ?_, fun l _ ↦ by rw [hlam l]; exact hμ,
    fun l hl ↦ absurd (Finset.mem_univ l) hl⟩
  · rw [← paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yMeas α kStar W₀ hact₀,
      hl_univ, Finset.sum_pair hl_ne]
    let diff := paramPack W₁ -
      (paramPack (unconstrainedGradStep K kind xMeas yMeas α kStar W₀) +
        (lam l₀ • edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₀ +
          lam l₁ • edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁))
    suffices hinner : ∀ v : EuclideanSpace ℝ (ParamIdx K 1), ⟪v, diff⟫ = 0 from
      sub_eq_zero.mp (inner_self_eq_zero.mp (hinner diff))
    intro v
    have h1 : ⟪v, paramPack W₁⟫ =
        ∑ j : Fin 1, ∑ k : Fin (K j), ⟪paramUnpack v j k, W₁ j k⟫ := by
      conv_lhs => rw [← paramPack_paramUnpack v]
      exact inner_paramPack_eq_sum (paramUnpack v) W₁
    have h2 : ⟪v, paramPack (unconstrainedGradStep K kind xMeas yMeas α kStar W₀)⟫ =
        ∑ j : Fin 1, ∑ k : Fin (K j),
          ⟪paramUnpack v j k, unconstrainedGradStep K kind xMeas yMeas α kStar W₀ j k⟫ := by
      conv_lhs => rw [← paramPack_paramUnpack v]
      exact inner_paramPack_eq_sum (paramUnpack v) _
    have h3₀ := inner_edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₀ v
    have h3₁ := inner_edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁ v
    rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₀) v,
      real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁) v,
      h1, h2, h3₀, h3₁, Fin.sum_univ_one, Fin.sum_univ_one, hk_univ,
      Finset.sum_pair hk₁_ne.symm, Finset.sum_pair hk₁_ne.symm]
    simp_rw [unconstrainedGradStep_apply, Fin.sum_univ_two]
    rw [hnet0, hnet1]
    simp [hkind, hx, hy, hα, hkStar, hW₀0, hW₀1, hW₁ 0, hW₁ k₁, hlam l₀, hlam l₁,
      hk₁_ne, l₀, l₁, k₁, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination
      (v.ofLp ⟨0, (0, 0)⟩) * hb₀ + (v.ofLp ⟨0, (k₁, 0)⟩) * hb₁
  · rw [isFeasibleState_iff]
    intro l
    rcases hl_eq l with rfl | rfl <;>
    · rw [add_zero, inner_edgeConstraintNormal_paramPack]
      simp [hkind, hx, hkStar, hW₁ 0, hW₁ k₁, l₀, l₁, k₁, PiLp.inner_apply, Fin.sum_univ_two]
  · intro l _
    rcases hl_eq l with rfl | rfl <;>
    · rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
        inner_edgeConstraintNormal_paramPack]
      simp [hkind, hx, hkStar, hW₁ 0, hW₁ k₁, l₀, l₁, k₁, PiLp.inner_apply, Fin.sum_univ_two]

private lemma min2_2d_gram_apply
    {K : Fin 1 → ℕ} [∀ j, NeZero (K j)]
    {xMeas : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hx : xMeas = ![!₂[1, 1], !₂[1, -1]])
    {α : Fin 2 → ℝ} {α₀ : ℝ} (hα : α = ![α₀, α₀])
    (kStar : Fin 2 → (j : Fin 1) → Fin (K j))
    (hkStar : kStar = fun _ _ ↦ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanLin
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u =
    (1 - 2 * α₀ ^ 2) • u := by
  subst hx hα
  rw [hkStar]
  ext i
  change (((1 : Matrix (Fin 2) (Fin 2) ℝ) - measurementGramMatrix _ _ (fun _ _ ↦ 0)).mulVec
    u.ofLp) i = (1 - 2 * α₀ ^ 2) * u i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
    measurementGramMatrix_apply, Fin.sum_univ_one]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [activationVec_of_ne hk]),
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [activationVec_of_ne hk])]
    simp only [activationVec_self, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (0 : Fin 2) ≠ 1)]
    ring
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [activationVec_of_ne hk]),
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [activationVec_of_ne hk])]
    simp only [activationVec_self, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (1 : Fin 2) ≠ 0)]
    ring

/-- Counterexample showing that the measurement-space convergence bound
$V(\hat{\bf W}^k) \le \|{\bf I} - {\bf K}\|_{\mathrm{op}}^{2k} V(\hat{\bf W}^0)$ fails when an
edge constraint activates (`lam = -1/4 < 0`): for a 2-piece `min` neuron with `N = 1`, `M = 2`,
augmented inputs `xMeas = ![!₂[1, 1], !₂[1, -1]]`, `yMeas = ![1, 1]`,
`α = ![1 / Real.sqrt 2, 1 / Real.sqrt 2]`, and `kStar = fun _ _ ↦ 0`, we have
$\|{\bf I} - {\bf K}\|_{\mathrm{op}} = 0$, yet the constrained step from $W_0 = 0$ to
$W_1 = !₂[1/2, 0]$ satisfies $0^{2 \cdot 1} V(W_0) = 0 < 1/8 = V(W_1)$. -/
theorem measurement_space_rate_fails_under_active_constraint :
    let K : Fin 1 → ℕ := ![2]
    let _inst : ∀ j, NeZero (K j) := fun j ↦ ⟨by fin_cases j; decide⟩
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[1, -1]]
    let yMeas : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let kStar : Fin 2 → (j : Fin 1) → Fin (K j) := fun _ _ ↦ 0
    let W₀ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let W₁ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ !₂[1 / 2, 0]
    let lam : EdgeConstraintIdx K 2 kStar → ℝ := fun _ ↦ -1 / 4
    IsConstrainedStep (fun v _ ↦ fixedPieceUnconstrainedStep K xMeas yMeas α kStar v)
      (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0
      (paramPack W₀) (paramPack W₁) Finset.univ lam ∧
    ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ = 0 ∧
    (0 : ℝ) ^ (2 * 1) * quadraticCost K kind W₀ xMeas yMeas α <
      quadraticCost K kind W₁ xMeas yMeas α := by
  intro K _inst kind xMeas yMeas α kStar W₀ W₁ lam
  have hα_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by simp
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
    ext i; fin_cases i <;> rfl
  have hstep := min2_2d_constrainedStep rfl rfl rfl rfl rfl rfl W₀ hzero hzero W₁ (fun _ ↦ rfl)
    lam (fun _ ↦ rfl) (a₀ := 0) (a₁ := 0) (b := 1 / 2) (α₀ := 1 / Real.sqrt 2) (μ := -1 / 4)
    le_rfl (by norm_num) (by linarith [hα_sq]) (by norm_num)
  have hQ_zero :
      (Matrix.toEuclideanLin
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          measurementGramMatrix xMeas α kStar)).toContinuousLinearMap = 0 := by
    ext u
    rw [min2_2d_gram_apply rfl rfl kStar rfl u]
    have hval : 1 - 2 * (1 / Real.sqrt 2) ^ 2 = (0 : ℝ) := by linarith [hα_sq]
    rw [hval, zero_smul]; rfl
  have hnet10 : networkEval K kind W₁ (xMeas 0) = 1 / 2 :=
    min2_networkEval rfl rfl W₁ (xMeas 0) (k₀ := 0) (k₁ := ⟨1, by decide⟩) (by decide)
      (a₀ := 1 / 2) (a₁ := 1 / 2)
      (by simp [W₁, xMeas, PiLp.inner_apply, Fin.sum_univ_two])
      (by simp [W₁, xMeas, PiLp.inner_apply, Fin.sum_univ_two]) le_rfl
  have hnet11 : networkEval K kind W₁ (xMeas 1) = 1 / 2 :=
    min2_networkEval rfl rfl W₁ (xMeas 1) (k₀ := 0) (k₁ := ⟨1, by decide⟩) (by decide)
      (a₀ := 1 / 2) (a₁ := 1 / 2)
      (by simp [W₁, xMeas, PiLp.inner_apply, Fin.sum_univ_two])
      (by simp [W₁, xMeas, PiLp.inner_apply, Fin.sum_univ_two]) le_rfl
  refine ⟨hstep, by rw [hQ_zero, norm_zero], ?_⟩
  simp only [quadraticCost_apply, Fin.sum_univ_two, hnet10, hnet11]
  simp only [α, yMeas, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [hα_sq]

/-- Counterexample showing that the measurement-space lower rate bound
$\sigma_{\min}^{2k} V(\hat{\bf W}^0) \le V(\hat{\bf W}^k)$ fails when an edge constraint
activates (`lam = -1/2 < 0`): for a 2-piece `min` neuron with `N = 1`, `M = 2`,
augmented inputs `xMeas = ![!₂[1, 1], !₂[1, -1]]`, `yMeas = ![1, 1]`,
`α = ![Real.sqrt 3 / 2, Real.sqrt 3 / 2]`, and `kStar = fun _ _ ↦ 0`, we have
$\|({\bf I} - {\bf K}) u\| = \frac{1}{2} \|u\|$ for all $u$, yet the constrained step from
$W_0 = (!₂[-1, 0], 0)$ to $W_1 = !₂[1, 0]$ satisfies $0 < V(W_0) = 3$ and
$V(W_1) = 0 < (1 / 2)^2 V(W_0)$. -/
theorem measurement_space_lower_rate_fails_under_active_constraint :
    let K : Fin 1 → ℕ := ![2]
    let _inst : ∀ j, NeZero (K j) := fun j ↦ ⟨by fin_cases j; decide⟩
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[1, -1]]
    let yMeas : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![Real.sqrt 3 / 2, Real.sqrt 3 / 2]
    let kStar : Fin 2 → (j : Fin 1) → Fin (K j) := fun _ _ ↦ 0
    let W₀ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ k ↦ if k.val = 0 then !₂[-1, 0] else 0
    let W₁ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ !₂[1, 0]
    let lam : EdgeConstraintIdx K 2 kStar → ℝ := fun _ ↦ -1 / 2
    IsConstrainedStep (fun v _ ↦ fixedPieceUnconstrainedStep K xMeas yMeas α kStar v)
      (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0
      (paramPack W₀) (paramPack W₁) Finset.univ lam ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * ‖u‖ ≤
        ‖(Matrix.toEuclideanLin
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u‖ ∧
      ‖(Matrix.toEuclideanLin
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u‖ ≤
        (1 / 2 : ℝ) * ‖u‖) ∧
    0 < quadraticCost K kind W₀ xMeas yMeas α ∧
    quadraticCost K kind W₁ xMeas yMeas α <
      (1 / 2 : ℝ) ^ (2 * 1) * quadraticCost K kind W₀ xMeas yMeas α := by
  intro K _inst kind xMeas yMeas α kStar W₀ W₁ lam
  have hα_sq : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by simp [div_pow]; norm_num
  have hW₀0 : W₀ 0 0 = !₂[-1, 0] := rfl
  have hW₀1 : W₀ 0 ⟨1, by decide⟩ = !₂[0, 0] := by
    ext i; fin_cases i <;> rfl
  have hstep := min2_2d_constrainedStep rfl rfl rfl rfl rfl rfl W₀ hW₀0 hW₀1 W₁ (fun _ ↦ rfl)
    lam (fun _ ↦ rfl) (a₀ := -1) (a₁ := 0) (b := 1) (α₀ := Real.sqrt 3 / 2) (μ := -1 / 2)
    (by norm_num) (by norm_num) (by linarith [hα_sq]) (by norm_num)
  have hQ : ∀ u : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * ‖u‖ ≤
        ‖(Matrix.toEuclideanLin
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u‖ ∧
      ‖(Matrix.toEuclideanLin
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u‖ ≤
        (1 / 2 : ℝ) * ‖u‖ := fun u ↦ by
    have hn :
        ‖(Matrix.toEuclideanLin
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            measurementGramMatrix xMeas α kStar)).toContinuousLinearMap u‖ =
        (1 / 2 : ℝ) * ‖u‖ := by
      rw [min2_2d_gram_apply rfl rfl kStar rfl u, norm_smul]
      have hval : (1 - 2 * (Real.sqrt 3 / 2) ^ 2 : ℝ) = -1 / 2 := by linarith [hα_sq]
      rw [hval]; norm_num
    exact ⟨le_of_eq hn.symm, le_of_eq hn⟩
  have hnet00 : networkEval K kind W₀ (xMeas 0) = -1 :=
    min2_networkEval rfl rfl W₀ (xMeas 0) (k₀ := 0) (k₁ := ⟨1, by decide⟩) (by decide)
      (a₀ := -1) (a₁ := 0)
      (by rw [hW₀0]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two])
      (by rw [hW₀1]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]) (by norm_num)
  have hnet01 : networkEval K kind W₀ (xMeas 1) = -1 :=
    min2_networkEval rfl rfl W₀ (xMeas 1) (k₀ := 0) (k₁ := ⟨1, by decide⟩) (by decide)
      (a₀ := -1) (a₁ := 0)
      (by rw [hW₀0]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two])
      (by rw [hW₀1]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]) (by norm_num)
  have hnet10 : networkEval K kind W₁ (xMeas 0) = 1 :=
    min2_networkEval rfl rfl W₁ (xMeas 0) (k₀ := 0) (k₁ := ⟨1, by decide⟩) (by decide)
      (a₀ := 1) (a₁ := 1)
      (by simp [W₁, xMeas, PiLp.inner_apply, Fin.sum_univ_two])
      (by simp [W₁, xMeas, PiLp.inner_apply, Fin.sum_univ_two]) le_rfl
  have hnet11 : networkEval K kind W₁ (xMeas 1) = 1 :=
    min2_networkEval rfl rfl W₁ (xMeas 1) (k₀ := 0) (k₁ := ⟨1, by decide⟩) (by decide)
      (a₀ := 1) (a₁ := 1)
      (by simp [W₁, xMeas, PiLp.inner_apply, Fin.sum_univ_two])
      (by simp [W₁, xMeas, PiLp.inner_apply, Fin.sum_univ_two]) le_rfl
  have hcost0 : quadraticCost K kind W₀ xMeas yMeas α = 3 := by
    rw [quadraticCost_apply, Fin.sum_univ_two, hnet00, hnet01]
    simp only [α, yMeas, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hα_sq]
  have hcost1 : quadraticCost K kind W₁ xMeas yMeas α = 0 := by
    rw [quadraticCost_apply, Fin.sum_univ_two, hnet10, hnet11]; simp [yMeas]
  exact ⟨hstep, hQ, by rw [hcost0]; norm_num, by rw [hcost0, hcost1]; norm_num⟩

/-- Any basic neuron index `k₀` of neuron `j₀` that is never selected by `kStar` across any
measurement yields a unit eigenvector `v` of `paramContractionOp` with eigenvalue `1`, so
`1 ≤ ‖paramContractionOp K xMeas α kStar‖`. -/
theorem paramContractionOp_inactive_eigenvalue_one (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (j₀ : Fin J) (k₀ : Fin (K j₀))
    (hunused : ∀ m : Fin M, kStar m j₀ ≠ k₀) :
    let v : EuclideanSpace ℝ (ParamIdx K N) :=
      EuclideanSpace.single (⟨j₀, k₀, (0 : Fin (N + 1))⟩ : ParamIdx K N) (1 : ℝ)
    paramContractionOp K xMeas α kStar v = v ∧
    ‖v‖ = 1 ∧
    1 ≤ ‖paramContractionOp K xMeas α kStar‖ := by
  intro v
  let p₀ : ParamIdx K N := ⟨j₀, k₀, (0 : Fin (N + 1))⟩
  have hinner_zero : ∀ m : Fin M,
      ⟪activationParamVec K (kStar m) (xMeas m), v⟫ = 0 := by
    intro m
    change ⟪activationParamVec K (kStar m) (xMeas m), EuclideanSpace.single p₀ (1 : ℝ)⟫ = 0
    rw [EuclideanSpace.inner_single_right]
    have hact_zero : (activationParamVec K (kStar m) (xMeas m)).ofLp p₀ = 0 := by
      rw [activationParamVec_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (hunused m).symm
    rw [hact_zero, map_zero, mul_zero]
  have hv_fixed : paramContractionOp K xMeas α kStar v = v := by
    rw [paramContractionOp_apply]
    simp only [hinner_zero, mul_zero, zero_smul, Finset.sum_const_zero, sub_zero]
  have hv_norm : ‖v‖ = 1 := by
    change ‖EuclideanSpace.single p₀ (1 : ℝ)‖ = 1
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hle : 1 ≤ ‖paramContractionOp K xMeas α kStar‖ := by
    have hop := ContinuousLinearMap.le_opNorm (paramContractionOp K xMeas α kStar) v
    rw [hv_fixed, hv_norm, mul_one] at hop
    exact hop
  exact ⟨hv_fixed, hv_norm, hle⟩

private lemma sum_paramIdx_two_two_eq {K : Fin 1 → ℕ} (hK : K = ![2])
    (f : ParamIdx K 1 → ℝ) :
    let k₀ : Fin (K 0) := ⟨0, by rw [hK]; decide⟩
    let k₁ : Fin (K 0) := ⟨1, by rw [hK]; decide⟩
    (∑ p : ParamIdx K 1, f p) =
      (f ⟨0, (k₀, 0)⟩ + f ⟨0, (k₀, 1)⟩) + (f ⟨0, (k₁, 0)⟩ + f ⟨0, (k₁, 1)⟩) := by
  subst hK
  intro k₀ k₁
  have hk₁_ne : k₁ ≠ k₀ := Fin.ne_of_val_ne (by decide)
  have hk_univ : (Finset.univ : Finset (Fin (![2] 0))) = {k₀, k₁} := by
    ext k
    change (k : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) ↔
      (k : Fin 2) ∈ ({k₀, k₁} : Finset (Fin 2))
    fin_cases k <;> simp [k₀, k₁]
  rw [Fintype.sum_sigma, Fin.sum_univ_one]
  simp only [Fintype.sum_prod_type]
  rw [hk_univ, Finset.sum_pair hk₁_ne.symm, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma block2x2_contraction_sq (a b : ℝ) :
    (7 / 9 * a - 1 / 3 * b) ^ 2 + (-1 / 3 * a + 4 / 9 * b) ^ 2 ≤
      (99 / 100) ^ 2 * (a ^ 2 + b ^ 2) := by
  have hid : (99 / 100 : ℝ) ^ 2 * (a ^ 2 + b ^ 2) -
      ((7 / 9 * a - 1 / 3 * b) ^ 2 + (-1 / 3 * a + 4 / 9 * b) ^ 2) =
      ((213881 * a + 330000 * b) ^ 2 + 7425812161 * b ^ 2) / (810000 * 213881) := by ring
  have hnn : 0 ≤ ((213881 * a + 330000 * b) ^ 2 + 7425812161 * b ^ 2) / (810000 * 213881) := by
    positivity
  linarith

private lemma block2x2_contraction_sq_pos (a b : ℝ) :
    (7 / 9 * a + 1 / 3 * b) ^ 2 + (1 / 3 * a + 4 / 9 * b) ^ 2 ≤
      (99 / 100) ^ 2 * (a ^ 2 + b ^ 2) := by
  calc (7 / 9 * a + 1 / 3 * b) ^ 2 + (1 / 3 * a + 4 / 9 * b) ^ 2
      = (7 / 9 * a - 1 / 3 * (-b)) ^ 2 + (-1 / 3 * a + 4 / 9 * (-b)) ^ 2 := by ring
    _ ≤ (99 / 100) ^ 2 * (a ^ 2 + (-b) ^ 2) := block2x2_contraction_sq a (-b)
    _ = (99 / 100) ^ 2 * (a ^ 2 + b ^ 2) := by ring

/-- Multiple smooth equilibria across distinct active pieces: in a 2-piece `min` network with
`N = 1` (`EuclideanSpace ℝ (Fin 2)`), `M = 4` augmented inputs
`xMeas = ![!₂[1, 1], !₂[1, 2], !₂[1, -1], !₂[1, -2]]`, `yMeas = ![-1, -2, -1, -2]`, and
`α = ![1/3, 1/3, 1/3, 1/3]`, both active pieces `kStar₁ = ![0, 0, 1, 1]` and
`kStar₂ = ![1, 1, 0, 0]` satisfy strict fixed-piece contraction (`‖P‖ ≤ 99 / 100 < 1`), yet
`W₁ = (!₂[0, -1], !₂[0, 1])` and `W₂ = (!₂[0, 1], !₂[0, -1])` are distinct global minima
(`W₁ ≠ W₂`, $V(W_1) = V(W_2) = 0$, $\mathrm{D}V(W_1) = \mathrm{D}V(W_2) = 0$) active on
`kStar₁` and `kStar₂` respectively. -/
theorem minmax_multiple_equilibria_across_pieces :
    let K : Fin 1 → ℕ := ![2]
    let _inst : ∀ j, NeZero (K j) := fun j ↦ ⟨by fin_cases j; decide⟩
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[1, 1], !₂[1, 2], !₂[1, -1], !₂[1, -2]]
    let yMeas : Fin 4 → ℝ := ![-1, -2, -1, -2]
    let α : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 1 / 3]
    let kStar₁ : Fin 4 → (j : Fin 1) → Fin (K j) := fun m j ↦
      ⟨(![0, 0, 1, 1] : Fin 4 → ℕ) m, by fin_cases j; fin_cases m <;> decide⟩
    let kStar₂ : Fin 4 → (j : Fin 1) → Fin (K j) := fun m j ↦
      ⟨(![1, 1, 0, 0] : Fin 4 → ℕ) m, by fin_cases j; fin_cases m <;> decide⟩
    ‖paramContractionOp K xMeas α kStar₁‖ ≤ 99 / 100 ∧
    ‖paramContractionOp K xMeas α kStar₂‖ ≤ 99 / 100 ∧
    kStar₁ ≠ kStar₂ ∧
    ∃ W₁ W₂ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2),
      W₁ ≠ W₂ ∧
      (∀ m j, IsActiveBasicIndex (kind j) (W₁ j) (xMeas m) (kStar₁ m j)) ∧
      (∀ m j, IsActiveBasicIndex (kind j) (W₂ j) (xMeas m) (kStar₂ m j)) ∧
      quadraticCost K kind W₁ xMeas yMeas α = 0 ∧
      quadraticCost K kind W₂ xMeas yMeas α = 0 ∧
      fderiv ℝ (fun u ↦ quadraticCost K kind (paramUnpack u) xMeas yMeas α) (paramPack W₁) = 0 ∧
      fderiv ℝ (fun u ↦ quadraticCost K kind (paramUnpack u) xMeas yMeas α) (paramPack W₂) = 0 := by
  intro K _inst kind xMeas yMeas α kStar₁ kStar₂
  let k₀ : Fin (K 0) := ⟨0, by decide⟩
  let k₁ : Fin (K 0) := ⟨1, by decide⟩
  have hk₁_ne : k₁ ≠ k₀ := Fin.ne_of_val_ne (by decide)
  have hk_univ : (Finset.univ : Finset (Fin (K 0))) = {k₀, k₁} := by
    ext k; fin_cases k <;> simp [k₀, k₁]
  have hm_cases : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := fun m ↦ by
    fin_cases m <;> simp
  have hsum_param : ∀ f : ParamIdx K 1 → ℝ, (∑ p : ParamIdx K 1, f p) =
      (f ⟨0, (k₀, 0)⟩ + f ⟨0, (k₀, 1)⟩) + (f ⟨0, (k₁, 0)⟩ + f ⟨0, (k₁, 1)⟩) :=
    sum_paramIdx_two_two_eq rfl
  have hkstar1_0 : kStar₁ 0 0 = k₀ := Fin.ext rfl
  have hkstar1_1 : kStar₁ 1 0 = k₀ := Fin.ext rfl
  have hkstar1_2 : kStar₁ 2 0 = k₁ := Fin.ext rfl
  have hkstar1_3 : kStar₁ 3 0 = k₁ := Fin.ext rfl
  have hkstar2_0 : kStar₂ 0 0 = k₁ := Fin.ext rfl
  have hkstar2_1 : kStar₂ 1 0 = k₁ := Fin.ext rfl
  have hkstar2_2 : kStar₂ 2 0 = k₀ := Fin.ext rfl
  have hkstar2_3 : kStar₂ 3 0 = k₀ := Fin.ext rfl
  have hnorm_P₁ : ‖paramContractionOp K xMeas α kStar₁‖ ≤ 99 / 100 := by
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]
    intro v
    have h00 : (paramContractionOp K xMeas α kStar₁ v) ⟨0, (k₀, 0)⟩ =
        7 / 9 * v ⟨0, (k₀, 0)⟩ - 1 / 3 * v ⟨0, (k₀, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
        activationParamVec_apply]
      simp [α, xMeas, hkstar1_0, hkstar1_1, hkstar1_2, hkstar1_3, hk₁_ne.symm,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have h01 : (paramContractionOp K xMeas α kStar₁ v) ⟨0, (k₀, 1)⟩ =
        -1 / 3 * v ⟨0, (k₀, 0)⟩ + 4 / 9 * v ⟨0, (k₀, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
        activationParamVec_apply]
      simp [α, xMeas, hkstar1_0, hkstar1_1, hkstar1_2, hkstar1_3, hk₁_ne.symm,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have h10 : (paramContractionOp K xMeas α kStar₁ v) ⟨0, (k₁, 0)⟩ =
        7 / 9 * v ⟨0, (k₁, 0)⟩ + 1 / 3 * v ⟨0, (k₁, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
        activationParamVec_apply]
      simp [α, xMeas, hkstar1_0, hkstar1_1, hkstar1_2, hkstar1_3, hk₁_ne,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have h11 : (paramContractionOp K xMeas α kStar₁ v) ⟨0, (k₁, 1)⟩ =
        1 / 3 * v ⟨0, (k₁, 0)⟩ + 4 / 9 * v ⟨0, (k₁, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
        activationParamVec_apply]
      simp [α, xMeas, hkstar1_0, hkstar1_1, hkstar1_2, hkstar1_3, hk₁_ne,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hsum_param, hsum_param]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h00, h01, h10, h11]
    have hsq_sum :
        ((7 / 9 * v ⟨0, (k₀, 0)⟩ - 1 / 3 * v ⟨0, (k₀, 1)⟩) ^ 2 +
          (-1 / 3 * v ⟨0, (k₀, 0)⟩ + 4 / 9 * v ⟨0, (k₀, 1)⟩) ^ 2) +
        ((7 / 9 * v ⟨0, (k₁, 0)⟩ + 1 / 3 * v ⟨0, (k₁, 1)⟩) ^ 2 +
          (1 / 3 * v ⟨0, (k₁, 0)⟩ + 4 / 9 * v ⟨0, (k₁, 1)⟩) ^ 2) ≤
        (99 / 100) ^ 2 * ((v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2) +
          (v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2)) := by
      have hb0 := block2x2_contraction_sq (v ⟨0, (k₀, 0)⟩) (v ⟨0, (k₀, 1)⟩)
      have hb1 := block2x2_contraction_sq_pos (v ⟨0, (k₁, 0)⟩) (v ⟨0, (k₁, 1)⟩)
      linarith
    calc Real.sqrt (((7 / 9 * v ⟨0, (k₀, 0)⟩ - 1 / 3 * v ⟨0, (k₀, 1)⟩) ^ 2 +
            (-1 / 3 * v ⟨0, (k₀, 0)⟩ + 4 / 9 * v ⟨0, (k₀, 1)⟩) ^ 2) +
          ((7 / 9 * v ⟨0, (k₁, 0)⟩ + 1 / 3 * v ⟨0, (k₁, 1)⟩) ^ 2 +
            (1 / 3 * v ⟨0, (k₁, 0)⟩ + 4 / 9 * v ⟨0, (k₁, 1)⟩) ^ 2))
        ≤ Real.sqrt ((99 / 100) ^ 2 * ((v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2) +
            (v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2))) := Real.sqrt_le_sqrt hsq_sum
      _ = 99 / 100 * Real.sqrt ((v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2) +
            (v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hnorm_P₂ : ‖paramContractionOp K xMeas α kStar₂‖ ≤ 99 / 100 := by
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]
    intro v
    have h00 : (paramContractionOp K xMeas α kStar₂ v) ⟨0, (k₀, 0)⟩ =
        7 / 9 * v ⟨0, (k₀, 0)⟩ + 1 / 3 * v ⟨0, (k₀, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
        activationParamVec_apply]
      simp [α, xMeas, hkstar2_0, hkstar2_1, hkstar2_2, hkstar2_3, hk₁_ne.symm,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have h01 : (paramContractionOp K xMeas α kStar₂ v) ⟨0, (k₀, 1)⟩ =
        1 / 3 * v ⟨0, (k₀, 0)⟩ + 4 / 9 * v ⟨0, (k₀, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
        activationParamVec_apply]
      simp [α, xMeas, hkstar2_0, hkstar2_1, hkstar2_2, hkstar2_3, hk₁_ne.symm,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have h10 : (paramContractionOp K xMeas α kStar₂ v) ⟨0, (k₁, 0)⟩ =
        7 / 9 * v ⟨0, (k₁, 0)⟩ - 1 / 3 * v ⟨0, (k₁, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
        activationParamVec_apply]
      simp [α, xMeas, hkstar2_0, hkstar2_1, hkstar2_2, hkstar2_3, hk₁_ne,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have h11 : (paramContractionOp K xMeas α kStar₂ v) ⟨0, (k₁, 1)⟩ =
        -1 / 3 * v ⟨0, (k₁, 0)⟩ + 4 / 9 * v ⟨0, (k₁, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
        activationParamVec_apply]
      simp [α, xMeas, hkstar2_0, hkstar2_1, hkstar2_2, hkstar2_3, hk₁_ne,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hsum_param, hsum_param]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h00, h01, h10, h11]
    have hsq_sum :
        ((7 / 9 * v ⟨0, (k₀, 0)⟩ + 1 / 3 * v ⟨0, (k₀, 1)⟩) ^ 2 +
          (1 / 3 * v ⟨0, (k₀, 0)⟩ + 4 / 9 * v ⟨0, (k₀, 1)⟩) ^ 2) +
        ((7 / 9 * v ⟨0, (k₁, 0)⟩ - 1 / 3 * v ⟨0, (k₁, 1)⟩) ^ 2 +
          (-1 / 3 * v ⟨0, (k₁, 0)⟩ + 4 / 9 * v ⟨0, (k₁, 1)⟩) ^ 2) ≤
        (99 / 100) ^ 2 * ((v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2) +
          (v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2)) := by
      have hb0 := block2x2_contraction_sq_pos (v ⟨0, (k₀, 0)⟩) (v ⟨0, (k₀, 1)⟩)
      have hb1 := block2x2_contraction_sq (v ⟨0, (k₁, 0)⟩) (v ⟨0, (k₁, 1)⟩)
      linarith
    calc Real.sqrt (((7 / 9 * v ⟨0, (k₀, 0)⟩ + 1 / 3 * v ⟨0, (k₀, 1)⟩) ^ 2 +
            (1 / 3 * v ⟨0, (k₀, 0)⟩ + 4 / 9 * v ⟨0, (k₀, 1)⟩) ^ 2) +
          ((7 / 9 * v ⟨0, (k₁, 0)⟩ - 1 / 3 * v ⟨0, (k₁, 1)⟩) ^ 2 +
            (-1 / 3 * v ⟨0, (k₁, 0)⟩ + 4 / 9 * v ⟨0, (k₁, 1)⟩) ^ 2))
        ≤ Real.sqrt ((99 / 100) ^ 2 * ((v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2) +
            (v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2))) := Real.sqrt_le_sqrt hsq_sum
      _ = 99 / 100 * Real.sqrt ((v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2) +
            (v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hkStar_ne : kStar₁ ≠ kStar₂ := by
    intro h
    have h0 := congr_arg (fun f ↦ (f 0 0).val) h
    simp [kStar₁, kStar₂] at h0
  let W₁ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
    fun _ k ↦ if k.val = 0 then !₂[0, -1] else !₂[0, 1]
  let W₂ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
    fun _ k ↦ if k.val = 0 then !₂[0, 1] else !₂[0, -1]
  have hW₁0 : W₁ 0 k₀ = !₂[0, -1] := by simp [W₁, k₀]
  have hW₁1 : W₁ 0 k₁ = !₂[0, 1] := by simp [W₁, k₁]
  have hW₂0 : W₂ 0 k₀ = !₂[0, 1] := by simp [W₂, k₀]
  have hW₂1 : W₂ 0 k₁ = !₂[0, -1] := by simp [W₂, k₁]
  have hne : W₁ ≠ W₂ := by
    intro h
    have h0 := congr_arg (fun W ↦ (W 0 k₀) 1) h
    rw [hW₁0, hW₂0] at h0
    norm_num at h0
  have hstrict₁ : ∀ (m : Fin 4) (j : Fin 1) (k : Fin (K j)), k ≠ kStar₁ m j →
      match kind j with
      | .minNeuron => ⟪xMeas m, W₁ j (kStar₁ m j)⟫ < ⟪xMeas m, W₁ j k⟫
      | .maxNeuron => ⟪xMeas m, W₁ j k⟫ < ⟪xMeas m, W₁ j (kStar₁ m j)⟫ := by
    intro m j k hk
    fin_cases j
    change ⟪xMeas m, W₁ 0 (kStar₁ m 0)⟫ < ⟪xMeas m, W₁ 0 k⟫
    rcases (by simpa [hk_univ] using Finset.mem_univ k) with rfl | rfl <;>
      rcases hm_cases m with rfl | rfl | rfl | rfl
    · exact absurd hkstar1_0.symm hk
    · exact absurd hkstar1_1.symm hk
    · rw [hkstar1_2, hW₁1, hW₁0]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar1_3, hW₁1, hW₁0]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar1_0, hW₁0, hW₁1]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar1_1, hW₁0, hW₁1]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · exact absurd hkstar1_2.symm hk
    · exact absurd hkstar1_3.symm hk
  have hstrict₂ : ∀ (m : Fin 4) (j : Fin 1) (k : Fin (K j)), k ≠ kStar₂ m j →
      match kind j with
      | .minNeuron => ⟪xMeas m, W₂ j (kStar₂ m j)⟫ < ⟪xMeas m, W₂ j k⟫
      | .maxNeuron => ⟪xMeas m, W₂ j k⟫ < ⟪xMeas m, W₂ j (kStar₂ m j)⟫ := by
    intro m j k hk
    fin_cases j
    change ⟪xMeas m, W₂ 0 (kStar₂ m 0)⟫ < ⟪xMeas m, W₂ 0 k⟫
    rcases (by simpa [hk_univ] using Finset.mem_univ k) with rfl | rfl <;>
      rcases hm_cases m with rfl | rfl | rfl | rfl
    · rw [hkstar2_0, hW₂1, hW₂0]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar2_1, hW₂1, hW₂0]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · exact absurd hkstar2_2.symm hk
    · exact absurd hkstar2_3.symm hk
    · exact absurd hkstar2_0.symm hk
    · exact absurd hkstar2_1.symm hk
    · rw [hkstar2_2, hW₂0, hW₂1]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar2_3, hW₂0, hW₂1]; simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
  have hact₁ : ∀ m j, IsActiveBasicIndex (kind j) (W₁ j) (xMeas m) (kStar₁ m j) := by
    intro m j; rw [← edgeStayFeasible_iff_isActiveBasicIndex]
    obtain rfl : j = 0 := Subsingleton.elim j 0
    change EdgeStayFeasible .minNeuron (W₁ 0) (xMeas m) (kStar₁ m 0)
    rw [edgeStayFeasible_min_iff]; intro k
    by_cases hk : k = kStar₁ m 0
    · subst hk; simp
    · exact sub_nonpos.mpr (le_of_lt (hstrict₁ m 0 k hk))
  have hact₂ : ∀ m j, IsActiveBasicIndex (kind j) (W₂ j) (xMeas m) (kStar₂ m j) := by
    intro m j; rw [← edgeStayFeasible_iff_isActiveBasicIndex]
    obtain rfl : j = 0 := Subsingleton.elim j 0
    change EdgeStayFeasible .minNeuron (W₂ 0) (xMeas m) (kStar₂ m 0)
    rw [edgeStayFeasible_min_iff]; intro k
    by_cases hk : k = kStar₂ m 0
    · subst hk; simp
    · exact sub_nonpos.mpr (le_of_lt (hstrict₂ m 0 k hk))
  have hnet₁ : ∀ m : Fin 4, networkEval K kind W₁ (xMeas m) = yMeas m := fun m ↦ by
    have ha := (isActiveBasicIndex_iff (kind 0) (W₁ 0) (xMeas m) (kStar₁ m 0)).mp (hact₁ m 0)
    rw [networkEval_apply, Fin.sum_univ_one, ← ha]
    rcases hm_cases m with rfl | rfl | rfl | rfl
    · rw [hkstar1_0, hW₁0]; simp [xMeas, yMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar1_1, hW₁0]; simp [xMeas, yMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar1_2, hW₁1]; simp [xMeas, yMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar1_3, hW₁1]; simp [xMeas, yMeas, PiLp.inner_apply, Fin.sum_univ_two]
  have hnet₂ : ∀ m : Fin 4, networkEval K kind W₂ (xMeas m) = yMeas m := fun m ↦ by
    have ha := (isActiveBasicIndex_iff (kind 0) (W₂ 0) (xMeas m) (kStar₂ m 0)).mp (hact₂ m 0)
    rw [networkEval_apply, Fin.sum_univ_one, ← ha]
    rcases hm_cases m with rfl | rfl | rfl | rfl
    · rw [hkstar2_0, hW₂1]; simp [xMeas, yMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar2_1, hW₂1]; simp [xMeas, yMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar2_2, hW₂0]; simp [xMeas, yMeas, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [hkstar2_3, hW₂0]; simp [xMeas, yMeas, PiLp.inner_apply, Fin.sum_univ_two]
  have hcost₁ : quadraticCost K kind W₁ xMeas yMeas α = 0 := by
    rw [quadraticCost_apply]; simp_rw [hnet₁]; simp
  have hcost₂ : quadraticCost K kind W₂ xMeas yMeas α = 0 := by
    rw [quadraticCost_apply]; simp_rw [hnet₂]; simp
  have hunc₁ : unconstrainedGradStep K kind xMeas yMeas α kStar₁ W₁ = W₁ := by
    funext j k; ext r; fin_cases j
    rw [unconstrainedGradStep_apply]; simp_rw [hnet₁]; simp
  have hunc₂ : unconstrainedGradStep K kind xMeas yMeas α kStar₂ W₂ = W₂ := by
    funext j k; ext r; fin_cases j
    rw [unconstrainedGradStep_apply]; simp_rw [hnet₂]; simp
  refine ⟨hnorm_P₁, hnorm_P₂, hkStar_ne, W₁, W₂, hne, hact₁, hact₂, hcost₁, hcost₂, ?_, ?_⟩
  · rw [(hasFDerivAt_quadraticCost_of_strictActive K kind xMeas yMeas α kStar₁ W₁
      hstrict₁).fderiv, hunc₁, sub_self, map_zero]
  · rw [(hasFDerivAt_quadraticCost_of_strictActive K kind xMeas yMeas α kStar₂ W₂
      hstrict₂).fderiv, hunc₂, sub_self, map_zero]

end SpectralCounterexamples

end Papers.arxiv_2306_09253
