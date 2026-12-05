module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import Papers.arxiv_2312_15532.ReversibleMeasures
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Semigroup Duality, Ergodicity, and Absorbing Convergence for the Open Stirring Process

Formalizes Markov semigroup duality, unique non-equilibrium steady state (NESS) ergodicity, and
finite-sector absorbing duality limits for Francesco Casini, Rouven Frassek, and Cristian
Giardinà, *Duality for the multispecies stirring process with open boundaries*
(`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.IsDualOperator_exp_smul`,
  `Papers.arxiv_2312_15532.isDualFamily_exp_smul`,
  `Papers.arxiv_2312_15532.isExpectationDual_exp_smul`,
  `Papers.arxiv_2312_15532.isDualOperator_iff_hamiltonian_intertwine`: generator-to-semigroup
  duality lifting and stochastic Hamiltonian intertwining $H^{\mathsf{T}} D = D \widetilde{H}$.
- `Papers.arxiv_2312_15532.ReachablePosRate`,
  `Papers.arxiv_2312_15532.exists_doeblin_contraction_uniformizedChain`,
  `Papers.arxiv_2312_15532.existsUnique_stationary_isProbDist_of_reachablePosRate`,
  `Papers.arxiv_2312_15532.tendsto_exp_smul_of_reachablePosRate`: Doeblin target-state
  contraction, unique stationary distribution, and continuous-time semigroup convergence.
- `Papers.arxiv_2312_15532.existsUnique_stirringNESS`,
  `Papers.arxiv_2312_15532.stirringNESS`,
  `Papers.arxiv_2312_15532.stirringHamiltonian_mulVec_stirringNESS`,
  `Papers.arxiv_2312_15532.tendsto_exp_stirringGeneratorMatrix_stirringNESS`,
  `Papers.arxiv_2312_15532.isIrreducible_offDiagPart_stirringGeneratorMatrix`: unique NESS,
  ergodicity, and irreducibility of the open multispecies stirring process on any finite connected
  graph with positive conductances and an active reservoir.
- `Papers.arxiv_2312_15532.absorbingLimitProb`,
  `Papers.arxiv_2312_15532.tendsto_exp_absorbingLimitProb`,
  `Papers.arxiv_2312_15532.isProbDist_absorbingLimitProb`,
  `Papers.arxiv_2312_15532.mulVec_absorbingLimitProb_eq_zero`,
  `Papers.arxiv_2312_15532.stationary_duality_eq_sum_absorbingLimitProb`: absorbing-sector limit
  probabilities, harmonicity, and asymptotic stationary-to-absorption expectation bridge.

## Source correspondence

- Section 3.1 (`\label{def-duality}`, `main.tex:612-637`): `\eqref{duality-expectation}`,
  `\eqref{dualityRelationGenerator}`, `\eqref{dualityIntertwines}`, `\eqref{DualityRelation}`.
- Section 3.4 (`main.tex:975-990`): `\eqref{CorrelationByABS-prob}`.
- Section 4.1 (`main.tex:1090-1102`): unique stationary state (`main.tex:1097`) and
  `\eqref{definition-SteadyStateH}` ($H |\Psi\rangle = 0$).
- Section 5.1 (`\label{Subsection-ss-nonI}`, `main.tex:1877-1915`): `\eqref{ExptationSS}` and
  `\eqref{Pass}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory Filter
open scoped Topology

/-! ### Continuous-time semigroup duality and Hamiltonian intertwining (Section 3.1) -/

/-- Action formulation of generator duality (`\eqref{dualityRelationGenerator}` vs.
`\eqref{dualityIntertwines}`): $(\mathcal{L} D(\cdot, y))(x) =
(\widetilde{\mathcal{L}} D(x, \cdot))(y)$ holds for all $(x, y)$ iff
$\mathcal{L} D = D \widetilde{\mathcal{L}}^{\mathsf{T}}$. -/
theorem isDualOperator_iff_mulVec_eq {R X Y : Type*} [Fintype X] [Fintype Y] [CommSemiring R]
    (L_X : Matrix X X R) (L_Y : Matrix Y Y R) (D : Matrix X Y R) :
    IsDualOperator L_X L_Y D ↔
      ∀ x y, (L_X *ᵥ fun x' ↦ D x' y) x = (L_Y *ᵥ fun y' ↦ D x y') y := by
  rw [isDualOperator_iff_expectation]
  exact forall₂_congr fun x y ↦ by simp [Matrix.mulVec, dotProduct]

/-- Stochastic Hamiltonian intertwining form of generator duality (`\eqref{DualityRelation}` with
$H = \mathcal{L}^{\mathsf{T}}$ from `\eqref{Hamiltonian-Generator}`). -/
theorem isDualOperator_iff_hamiltonian_intertwine {R X Y : Type*} [Fintype X] [Fintype Y]
    [Mul R] [AddCommMonoid R] (L_X : Matrix X X R) (L_Y : Matrix Y Y R) (D : Matrix X Y R) :
    IsDualOperator L_X L_Y D ↔ (L_Xᵀ)ᵀ * D = D * L_Yᵀ := by
  rw [isDualOperator_iff, transpose_transpose]

/-- Explicit Hamiltonian intertwining $H_X^{\mathsf{T}} D = D H_Y$ when $H_X = L_X^{\mathsf{T}}$
and $H_Y = L_Y^{\mathsf{T}}$ (`\eqref{Hamiltonian-Generator}` and `\eqref{DualityRelation}`). -/
theorem isDualOperator_iff_hamiltonian_intertwine_of_eq {R X Y : Type*} [Fintype X] [Fintype Y]
    [Mul R] [AddCommMonoid R] {L_X H_X : Matrix X X R} {L_Y H_Y : Matrix Y Y R}
    (D : Matrix X Y R) (hHX : H_X = L_Xᵀ) (hHY : H_Y = L_Yᵀ) :
    IsDualOperator L_X L_Y D ↔ H_Xᵀ * D = D * H_Y := by
  rw [hHX, hHY, isDualOperator_iff_hamiltonian_intertwine]

private lemma exp_smul_transpose_eq {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (t : ℝ) : (NormedSpace.exp (t • Mᵀ))ᵀ = NormedSpace.exp (t • M) := by
  rw [← Matrix.exp_neg_smul_generatorHamiltonian Mᵀ t, Matrix.generatorHamiltonian_def,
    transpose_transpose, smul_neg, neg_smul, neg_neg]

/-- Lifting generator duality $\mathcal{L}_X D = D \mathcal{L}_Y^{\mathsf{T}}$ to continuous-time
Markov semigroups $e^{t \mathcal{L}_X}$ and $e^{t \mathcal{L}_Y}$ (Section 3.1). -/
theorem IsDualOperator_exp_smul {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {L_X : Matrix X X ℝ} {L_Y : Matrix Y Y ℝ}
    {D : Matrix X Y ℝ} (hD : IsDualOperator L_X L_Y D) (t : ℝ) :
    IsDualOperator (NormedSpace.exp (t • L_X)) (NormedSpace.exp (t • L_Y)) D := by
  have hRev : IsReverseDualOperator L_Xᵀ L_Yᵀ D := by
    rwa [isReverseDualOperator_iff_isDualOperator_transpose, transpose_transpose,
      transpose_transpose]
  have hExp := hRev.exp_smul t
  rwa [isReverseDualOperator_iff_isDualOperator_transpose, exp_smul_transpose_eq,
    exp_smul_transpose_eq] at hExp

/-- Family-level continuous-time semigroup duality induced by generator duality. -/
theorem isDualFamily_exp_smul {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {L_X : Matrix X X ℝ} {L_Y : Matrix Y Y ℝ}
    {D : Matrix X Y ℝ} (hD : IsDualOperator L_X L_Y D) :
    IsDualFamily (fun t : ℝ ↦ NormedSpace.exp (t • L_X))
      (fun t : ℝ ↦ NormedSpace.exp (t • L_Y)) D :=
  (isDualFamily_iff _ _ _).mpr fun t ↦ IsDualOperator_exp_smul hD t

/-- Expectation duality $\mathbb{E}_x[D(X_t, y)] = \mathbb{E}_y[D(x, Y_t)]$ for all
$t \in \mathbb{R}$ and $(x, y)$, deduced from generator duality (`\eqref{duality-expectation}`). -/
theorem isExpectationDual_exp_smul {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {L_X : Matrix X X ℝ} {L_Y : Matrix Y Y ℝ}
    {D : Matrix X Y ℝ} (hD : IsDualOperator L_X L_Y D) :
    IsExpectationDual (fun t : ℝ ↦ NormedSpace.exp (t • L_X))
      (fun t : ℝ ↦ NormedSpace.exp (t • L_Y)) D :=
  (isDualFamily_iff_isExpectationDual _ _ _).mp (isDualFamily_exp_smul hD)

/-! ### Doeblin target-state ergodicity for finite-state CTMCs -/

/-- Multi-step reachability along strictly positive off-diagonal jump rates of a matrix `Q`. -/
def ReachablePosRate {S : Type*} (Q : Matrix S S ℝ) : S → S → Prop :=
  Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v)

theorem reachablePosRate_def {S : Type*} (Q : Matrix S S ℝ) :
    ReachablePosRate Q = Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) := rfl

private lemma exists_pow_uniformizedChain_pos {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : ∀ s : S, Q.departureRate s < Λ)
    {u v : S} (h : ReachablePosRate Q u v) : ∃ n : ℕ, 0 < (Q.uniformizedChain Λ ^ n) u v := by
  have hΛpos : 0 < Λ := (Matrix.departureRate_nonneg hQ.isMetzler u).trans_lt (hΛ u)
  have hbd : ∀ s : S, Q.departureRate s ≤ Λ := fun s ↦ (hΛ s).le
  induction h with
  | refl => exact ⟨0, by simp [pow_zero]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    have hPn := Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛpos hbd n
    have hP := Matrix.isStochasticMatrix_uniformizedChain hQ hΛpos hbd
    have hbc_pos : 0 < Q.uniformizedChain Λ b c := by
      rw [Matrix.uniformizedChain_of_ne Q Λ hbc.1]; exact mul_pos (inv_pos.mpr hΛpos) hbc.2
    exact lt_of_lt_of_le (mul_pos hn hbc_pos)
      (single_le_sum (fun x _ ↦ mul_nonneg (hPn.nonneg u x) (hP.nonneg x c)) (mem_univ b))

private lemma pow_uniformizedChain_pos_mono {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : ∀ s : S, Q.departureRate s < Λ)
    {u v : S} {m n : ℕ} (hmn : m ≤ n) (hm : 0 < (Q.uniformizedChain Λ ^ m) u v) :
    0 < (Q.uniformizedChain Λ ^ n) u v := by
  have hΛpos : 0 < Λ := (Matrix.departureRate_nonneg hQ.isMetzler u).trans_lt (hΛ u)
  have hbd : ∀ s : S, Q.departureRate s ≤ Λ := fun s ↦ (hΛ s).le
  have hdiag : 0 < Q.uniformizedChain Λ v v := by
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate v]
    have hlt : Λ⁻¹ * Q.departureRate v < 1 := by
      simpa [div_eq_inv_mul] using (div_lt_one hΛpos).mpr (hΛ v)
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    rw [Nat.add_succ, pow_succ, Matrix.mul_apply]
    have hPnd := Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛpos hbd (m + d)
    have hP := Matrix.isStochasticMatrix_uniformizedChain hQ hΛpos hbd
    exact lt_of_lt_of_le (mul_pos ih hdiag)
      (single_le_sum (fun x _ ↦ mul_nonneg (hPnd.nonneg u x) (hP.nonneg x v)) (mem_univ v))

private lemma sum_abs_vecMul_sub_le_of_col_lower_bound {S : Type*} [Fintype S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {s₀ : S} {δ : ℝ}
    (hδ1 : δ < 1) (hcol : ∀ s : S, δ ≤ M s s₀)
    {μ₁ μ₂ : S → ℝ} (hsum : ∑ x : S, μ₁ x = ∑ x : S, μ₂ x) :
    ∑ y : S, |(μ₁ ᵥ* M) y - (μ₂ ᵥ* M) y| ≤ (1 - δ) * ∑ y : S, |μ₁ y - μ₂ y| := by
  classical
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let J : Matrix S S ℝ := Matrix.of fun _ y ↦ if y = s₀ then 1 else 0
  let R : Matrix S S ℝ := (1 - δ)⁻¹ • (M - δ • J)
  have hR : IsStochasticMatrix R := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun x y ↦ mul_nonneg (inv_nonneg.mpr h1δ.le) ?_, fun x ↦ ?_⟩
    · simp only [J, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs with hy
      · subst hy; linarith [hcol x]
      · simp [hM.nonneg x y]
    · simp only [R, J, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
        ← mul_sum, sum_sub_distrib, hM.row_sum x]
      simp [inv_mul_cancel₀ h1δ.ne']
  have hdiff : ∀ y : S, (μ₁ ᵥ* M) y - (μ₂ ᵥ* M) y = (1 - δ) * ((μ₁ ᵥ* R) y - (μ₂ ᵥ* R) y) := by
    intro y
    have hMR : ∀ x : S, M x y = δ * J x y + (1 - δ) * R x y := fun x ↦ by
      simp only [R, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ h1δ.ne', one_mul]
      ring
    have hJ : ∑ x : S, μ₁ x * J x y = ∑ x : S, μ₂ x * J x y := by
      simp only [J, Matrix.of_apply]; split_ifs <;> simp [hsum]
    simp only [Matrix.vecMul, dotProduct, hMR, mul_add, sum_add_distrib]
    have hscale : ∀ ν : S → ℝ, ∑ x : S, ν x * ((1 - δ) * R x y) =
        (1 - δ) * ∑ x : S, ν x * R x y := fun ν ↦ by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
    have hJscale : ∀ ν : S → ℝ, ∑ x : S, ν x * (δ * J x y) = δ * ∑ x : S, ν x * J x y := fun ν ↦ by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
    rw [hscale μ₁, hscale μ₂, hJscale μ₁, hJscale μ₂, hJ]; ring
  calc ∑ y : S, |(μ₁ ᵥ* M) y - (μ₂ ᵥ* M) y|
      = (1 - δ) * ∑ y : S, |(μ₁ ᵥ* R) y - (μ₂ ᵥ* R) y| := by
        rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by rw [hdiff y, abs_mul, abs_of_pos h1δ]
    _ ≤ (1 - δ) * ∑ y : S, |μ₁ y - μ₂ y| :=
        mul_le_mul_of_nonneg_left (Matrix.sum_abs_vecMul_sub_le_of_isStochasticMatrix hR μ₁ μ₂)
          h1δ.le

/-- Doeblin minorization and $\ell^1$ contraction for the uniformized chain at clock rate
$\Lambda = \max_s \text{departureRate}(Q, s) + 1$ whenever `s₀` is reachable from all states. -/
theorem exists_doeblin_contraction_uniformizedChain {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s₀ : S}
    (hReach : ∀ s : S, ReachablePosRate Q s s₀) :
    let Λ := Q.maxDepartureRate + 1
    let P := Q.uniformizedChain Λ
    ∃ (K : ℕ) (δ : ℝ), 0 < K ∧ 0 < δ ∧ δ < 1 ∧ (∀ s : S, δ ≤ (P ^ K) s s₀) ∧
      ∀ μ₁ μ₂ : S → ℝ, IsProbDist μ₁ → IsProbDist μ₂ →
        ∑ y : S, |(μ₁ ᵥ* P ^ K) y - (μ₂ ᵥ* P ^ K) y| ≤
          (1 - δ) * ∑ y : S, |μ₁ y - μ₂ y| := by
  dsimp only
  set Λ : ℝ := Q.maxDepartureRate + 1
  set P : Matrix S S ℝ := Q.uniformizedChain Λ
  have hΛpos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hΛlt : ∀ s : S, Q.departureRate s < Λ := fun s ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q s]
  choose n_of hn_of using fun s ↦ exists_pow_uniformizedChain_pos hQ hΛlt (hReach s)
  let K : ℕ := univ.sup n_of + 1
  have hPK_pos : ∀ s : S, 0 < (P ^ K) s s₀ := fun s ↦
    pow_uniformizedChain_pos_mono hQ hΛlt
      (Nat.le_succ_of_le (Finset.le_sup (f := n_of) (mem_univ s))) (hn_of s)
  set m0 : ℝ := univ.inf' univ_nonempty (fun s : S ↦ (P ^ K) s s₀)
  have hm0_pos : 0 < m0 := (Finset.lt_inf'_iff univ_nonempty).mpr fun s _ ↦ hPK_pos s
  have hPK_sto := Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛpos (fun s ↦ (hΛlt s).le) K
  have hm0_le : m0 ≤ 1 := (Finset.inf'_le (fun s : S ↦ (P ^ K) s s₀) (mem_univ s₀)).trans
    ((single_le_sum (fun y _ ↦ hPK_sto.nonneg s₀ y) (mem_univ s₀)).trans_eq (hPK_sto.row_sum s₀))
  have hcol : ∀ s : S, m0 / 2 ≤ (P ^ K) s s₀ := fun s ↦ by
    linarith [Finset.inf'_le (fun x : S ↦ (P ^ K) x s₀) (mem_univ s)]
  refine ⟨K, m0 / 2, Nat.succ_pos _, by linarith, by linarith, hcol, fun μ₁ μ₂ hμ₁ hμ₂ ↦ ?_⟩
  exact sum_abs_vecMul_sub_le_of_col_lower_bound hPK_sto (by linarith) hcol
    (hμ₁.sum_eq_one.trans hμ₂.sum_eq_one.symm)

private lemma tvDistVec_vecMul_pow_le_geom {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {K : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hcontr : ∀ μ₁ μ₂ : S → ℝ, IsProbDist μ₁ → IsProbDist μ₂ →
      ∑ y : S, |(μ₁ ᵥ* P ^ K) y - (μ₂ ᵥ* P ^ K) y| ≤ (1 - δ) * ∑ y : S, |μ₁ y - μ₂ y|) :
    ∀ (n : ℕ) {μ₁ μ₂ : S → ℝ}, IsProbDist μ₁ → IsProbDist μ₂ →
      tvDistVec (μ₁ ᵥ* P ^ n) (μ₂ ᵥ* P ^ n) ≤ (1 - δ) ^ (n / K) := by
  have hPpow : ∀ m : ℕ, IsStochasticMatrix (P ^ m) := fun m ↦ by
    induction m with
    | zero => simpa using isStochasticMatrix_one
    | succ m ih => rw [pow_succ]; exact ih.mul hP
  have hmul : ∀ (q : ℕ) {μ₁ μ₂ : S → ℝ}, IsProbDist μ₁ → IsProbDist μ₂ →
      tvDistVec (μ₁ ᵥ* P ^ (q * K)) (μ₂ ᵥ* P ^ (q * K)) ≤ (1 - δ) ^ q * tvDistVec μ₁ μ₂ := by
    intro q; induction q with
    | zero => intro _ _ _ _; simp
    | succ q ih =>
      intro μ₁ μ₂ hμ₁ hμ₂
      rw [Nat.succ_mul, pow_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
      have hstep : tvDistVec ((μ₁ ᵥ* P ^ (q * K)) ᵥ* P ^ K) ((μ₂ ᵥ* P ^ (q * K)) ᵥ* P ^ K) ≤
          (1 - δ) * tvDistVec (μ₁ ᵥ* P ^ (q * K)) (μ₂ ᵥ* P ^ (q * K)) := by
        rw [tvDistVec_apply, tvDistVec_apply]
        linarith [hcontr _ _ ((hPpow (q * K)).vecMul_isProbDist hμ₁)
          ((hPpow (q * K)).vecMul_isProbDist hμ₂)]
      exact hstep.trans ((mul_le_mul_of_nonneg_left (ih hμ₁ hμ₂) (by linarith)).trans_eq
        (by rw [pow_succ']; ring))
  intro n μ₁ μ₂ hμ₁ hμ₂
  have hdiv : (n / K) * K + n % K = n := by simpa [Nat.mul_comm] using Nat.div_add_mod n K
  conv_lhs => rw [← hdiv, pow_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  have hrem : tvDistVec ((μ₁ ᵥ* P ^ ((n / K) * K)) ᵥ* P ^ (n % K))
      ((μ₂ ᵥ* P ^ ((n / K) * K)) ᵥ* P ^ (n % K)) ≤
      tvDistVec (μ₁ ᵥ* P ^ ((n / K) * K)) (μ₂ ᵥ* P ^ ((n / K) * K)) := by
    rw [tvDistVec_apply, tvDistVec_apply]
    exact mul_le_mul_of_nonneg_left
      (Matrix.sum_abs_vecMul_sub_le_of_isStochasticMatrix (hPpow (n % K)) _ _) (by norm_num)
  exact (hrem.trans (hmul (n / K) hμ₁ hμ₂)).trans
    ((mul_le_mul_of_nonneg_left (tvDistVec_le_one hμ₁ hμ₂) (pow_nonneg (by linarith) _)).trans_eq
      (mul_one _))

private lemma tendsto_pow_div_atTop {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {K : ℕ} (hK : 0 < K) :
    Tendsto (fun n : ℕ ↦ r ^ (n / K)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b * K, fun _ hn ↦ (Nat.le_div_iff_mul_le hK).mpr hn⟩)

private lemma tendsto_poisson_tsum_zero {Λ : ℝ} (hΛ : 0 < Λ) {a : ℕ → ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      ∑' n : ℕ, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) * a n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp halim) (ε / 2) (half_pos hε)
  have hterm : ∀ n : ℕ, Tendsto (fun t : ℝ ↦
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := fun n ↦ by
    have hdiv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (Tendsto.const_mul_atTop hΛ tendsto_id)).div_const (n.factorial : ℝ)
    rw [zero_div] at hdiv
    exact hdiv.congr fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp
    (by simpa using tendsto_finsetSum (range N) fun n _ ↦ hterm n)) (ε / 2) (half_pos hε)
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  set w : ℕ → ℝ := fun n ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))
  have hw0 : ∀ n : ℕ, 0 ≤ w n := fun n ↦ mul_nonneg (Real.exp_pos _).le
    (div_nonneg (pow_nonneg (mul_nonneg hΛ.le ht0) n) (Nat.cast_nonneg _))
  have hw_sum : HasSum w 1 := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Λ * t)).mul_left (Real.exp (-(Λ * t)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact h.congr_fun fun n ↦ by simp only [w, smul_eq_mul]; ring
  have hs : Summable (fun n : ℕ ↦ w n * a n) := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (hw0 n) (ha0 n))
    (fun n ↦ by simpa using mul_le_mul_of_nonneg_left (ha1 n) (hw0 n)) hw_sum.summable
  have hhead : ∑ n ∈ range N, w n * a n < ε / 2 :=
    (sum_le_sum fun n _ ↦ by simpa using mul_le_mul_of_nonneg_left (ha1 n) (hw0 n)).trans_lt
      (by simpa [w, Real.dist_eq, abs_of_nonneg (sum_nonneg fun n _ ↦ hw0 n)] using
        hT₀ t ((le_max_left T₀ 0).trans ht))
  have ha_le : ∀ k : ℕ, a (k + N) ≤ ε / 2 := fun k ↦ by
    have hk := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 _)] at hk; exact hk.le
  have htail : ∑' k : ℕ, w (k + N) * a (k + N) ≤ ε / 2 := by
    have hle := (((summable_nat_add_iff N).mpr hs).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (ha_le k) (hw0 _))
      (((summable_nat_add_iff N).mpr hw_sum.summable).mul_right (ε / 2)))
    rw [tsum_mul_right] at hle
    have hw_tail : ∑' k : ℕ, w (k + N) ≤ 1 := by
      linarith [hw_sum.summable.sum_add_tsum_nat_add N, hw_sum.tsum_eq,
        sum_nonneg (s := range N) fun n _ ↦ hw0 n]
    exact hle.trans (by linarith [mul_le_mul_of_nonneg_right hw_tail (half_pos hε).le])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hw0 n) (ha0 n)),
    ← hs.sum_add_tsum_nat_add N]
  linarith

/-- Existence and uniqueness of a stationary probability distribution for any finite-state Markov
generator admitting a target state `s₀` reachable from all states along positive jump rates. -/
theorem existsUnique_stationary_isProbDist_of_reachablePosRate {S : Type*} [Fintype S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s₀ : S}
    (hReach : ∀ s : S, ReachablePosRate Q s s₀) :
    ∃! π : S → ℝ, IsProbDist π ∧ π ᵥ* Q = 0 := by
  classical
  have : Nonempty S := ⟨s₀⟩
  set Λ : ℝ := Q.maxDepartureRate + 1
  set P : Matrix S S ℝ := Q.uniformizedChain Λ
  have hΛpos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hbound : ∀ s : S, Q.departureRate s ≤ Λ := fun s ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q s]
  have hP := Matrix.isStochasticMatrix_uniformizedChain hQ hΛpos hbound
  have hPpow := Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛpos hbound
  obtain ⟨K, δ, hK, hδ0, hδ1, -, hcontr⟩ := exists_doeblin_contraction_uniformizedChain hQ hReach
  have hgeom := tvDistVec_vecMul_pow_le_geom hP hδ1 hcontr
  let u : ℕ → S → ℝ := fun n ↦ Pi.single s₀ 1 ᵥ* P ^ n
  have hu_prob : ∀ n : ℕ, IsProbDist (u n) := fun n ↦
    (hPpow n).vecMul_isProbDist (isProbDist_pi_single s₀)
  have hcauchy : ∀ y : S, CauchySeq (fun n : ℕ ↦ u n y) := fun y ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_div_atTop (by linarith : 0 ≤ 1 - δ) (by linarith : 1 - δ < 1) hK))
      (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hum : u m = u (m - N) ᵥ* P ^ N := by
      simp only [u, Matrix.vecMul_vecMul, ← pow_add, Nat.sub_add_cancel hm]
    have hun : u n = u (n - N) ᵥ* P ^ N := by
      simp only [u, Matrix.vecMul_vecMul, ← pow_add, Nat.sub_add_cancel hn]
    have hpt : |u m y - u n y| ≤ 2 * tvDistVec (u m) (u n) := by
      rw [tvDistVec_apply]
      linarith [single_le_sum (f := fun z : S ↦ |u m z - u n z|)
        (fun _ _ ↦ abs_nonneg _) (mem_univ y)]
    have htv : tvDistVec (u m) (u n) ≤ (1 - δ) ^ (N / K) := by
      rw [hum, hun]; exact hgeom N (hu_prob (m - N)) (hu_prob (n - N))
    have hNlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - δ) _)] at hNlt
    rw [Real.dist_eq]; linarith
  choose π hπ_lim using fun y ↦ cauchySeq_tendsto_of_complete (hcauchy y)
  have hπ_prob : IsProbDist π := by
    rw [isProbDist_iff]
    refine ⟨fun y ↦ ge_of_tendsto' (hπ_lim y) fun n ↦ (hu_prob n).nonneg y, ?_⟩
    refine tendsto_nhds_unique (tendsto_finsetSum univ fun y _ ↦ hπ_lim y) ?_
    simp_rw [(hu_prob _).sum_eq_one]; exact tendsto_const_nhds
  have hπ_statP : IsStationaryMeasure P π := by
    rw [isStationaryMeasure_iff]; ext y
    have h1 : Tendsto (fun n : ℕ ↦ (u n ᵥ* P) y) atTop (𝓝 ((π ᵥ* P) y)) := by
      simpa [Matrix.vecMul, dotProduct] using
        tendsto_finsetSum univ fun x _ ↦ (hπ_lim x).mul_const (P x y)
    have h2 : Tendsto (fun n : ℕ ↦ (u n ᵥ* P) y) atTop (𝓝 (π y)) := by
      have heq : (fun n : ℕ ↦ (u n ᵥ* P) y) = fun n : ℕ ↦ u (n + 1) y :=
        funext fun n ↦ by rw [show u (n + 1) = Pi.single s₀ 1 ᵥ* P ^ (n + 1) from rfl,
          pow_succ, ← Matrix.vecMul_vecMul]
      rw [heq]; exact (tendsto_add_atTop_iff_nat 1).mpr (hπ_lim y)
    exact tendsto_nhds_unique h1 h2
  have hπ_statQ : π ᵥ* Q = 0 :=
    (Matrix.isStationaryMeasure_uniformizedChain_iff Q hΛpos.ne' π).mp hπ_statP
  refine ⟨π, ⟨hπ_prob, hπ_statQ⟩, fun π' ⟨hπ'_prob, hπ'_statQ⟩ ↦ ?_⟩
  have hfix : ∀ {ν : S → ℝ}, ν ᵥ* Q = 0 → ∀ n : ℕ, ν ᵥ* P ^ n = ν := by
    intro ν hν n
    have hνP : ν ᵥ* P = ν := (isStationaryMeasure_iff P ν).mp
      ((Matrix.isStationaryMeasure_uniformizedChain_iff Q hΛpos.ne' ν).mpr hν)
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hνP]
  have htv_le : ∀ n : ℕ, tvDistVec π' π ≤ (1 - δ) ^ (n / K) := fun n ↦ by
    have hg := hgeom n hπ'_prob hπ_prob
    rwa [hfix hπ'_statQ n, hfix hπ_statQ n] at hg
  exact tvDistVec_eq_zero_iff.mp (le_antisymm
    (ge_of_tendsto' (tendsto_pow_div_atTop (by linarith : 0 ≤ 1 - δ) (by linarith : 1 - δ < 1) hK)
      htv_le)
    (tvDistVec_nonneg π' π))

/-- Worst-case continuous-time total-variation convergence `Q.ctmcMaxTvDist π t → 0` under
target-state positive-rate reachability. -/
theorem tendsto_ctmcMaxTvDist_of_reachablePosRate {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s₀ : S}
    (hReach : ∀ s : S, ReachablePosRate Q s s₀) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0) :
    Tendsto (Q.ctmcMaxTvDist π) atTop (𝓝 0) := by
  have : Nonempty S := ⟨s₀⟩
  set Λ : ℝ := Q.maxDepartureRate + 1
  set P : Matrix S S ℝ := Q.uniformizedChain Λ
  have hΛpos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hbound : ∀ s : S, Q.departureRate s ≤ Λ := fun s ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q s]
  have hP := Matrix.isStochasticMatrix_uniformizedChain hQ hΛpos hbound
  have hPpow := Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛpos hbound
  obtain ⟨K, δ, hK, hδ0, hδ1, -, hcontr⟩ := exists_doeblin_contraction_uniformizedChain hQ hReach
  have hgeom := tvDistVec_vecMul_pow_le_geom hP hδ1 hcontr
  have hπ_pow : ∀ n : ℕ, π ᵥ* P ^ n = π := by
    have hπP : π ᵥ* P = π := (isStationaryMeasure_iff P π).mp
      ((Matrix.isStationaryMeasure_uniformizedChain_iff Q hΛpos.ne' π).mpr hπ_stat)
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπP]
  have hdisc : Tendsto (P.maxTvDist π) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_div_atTop (by linarith : 0 ≤ 1 - δ) (by linarith : 1 - δ < 1) hK)
      (Matrix.maxTvDist_nonneg P π)
      fun n ↦ Matrix.maxTvDist_le_of_forall (pow_nonneg (by linarith : 0 ≤ 1 - δ) _) fun ν hν ↦ by
        have hg := hgeom n hν hπ_prob; rwa [hπ_pow n] at hg
  have hle1 : ∀ n : ℕ, P.maxTvDist π n ≤ 1 := fun n ↦
    Matrix.maxTvDist_le_of_forall zero_le_one fun ν hν ↦
      tvDistVec_le_one ((hPpow n).vecMul_isProbDist hν) hπ_prob
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_poisson_tsum_zero hΛpos (Matrix.maxTvDist_nonneg P π) hle1 hdisc)
    (Eventually.of_forall (Matrix.ctmcMaxTvDist_nonneg Q π)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact Matrix.ctmcMaxTvDist_le_poisson_sum hQ hΛpos hbound ht π

/-- Continuous-time law convergence `(μ₀ ᵥ* exp (t • Q)) s' → π s'` for any initial probability
distribution `μ₀` under target-state positive-rate reachability. -/
theorem tendsto_vecMul_exp_smul_of_reachablePosRate {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s₀ : S}
    (hReach : ∀ s : S, ReachablePosRate Q s s₀) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0) {μ₀ : S → ℝ} (hμ₀ : IsProbDist μ₀) (s' : S) :
    Tendsto (fun t : ℝ ↦ (μ₀ ᵥ* NormedSpace.exp (t • Q)) s') atTop (𝓝 (π s')) := by
  have htv := (tendsto_ctmcMaxTvDist_of_reachablePosRate hQ hReach hπ_prob hπ_stat).const_mul 2
  rw [mul_zero] at htv
  have h0 : Tendsto (fun t : ℝ ↦ |(μ₀ ᵥ* NormedSpace.exp (t • Q)) s' - π s'|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv (fun _ ↦ abs_nonneg _)
      fun t ↦ by
        have h1 : |(μ₀ ᵥ* NormedSpace.exp (t • Q)) s' - π s'| ≤
            2 * tvDistVec (μ₀ ᵥ* NormedSpace.exp (t • Q)) π := by
          rw [tvDistVec_apply]
          linarith [single_le_sum
            (f := fun y : S ↦ |(μ₀ ᵥ* NormedSpace.exp (t • Q)) y - π y|)
            (fun _ _ ↦ abs_nonneg _) (mem_univ s')]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t hμ₀) (by norm_num))
  simpa [tendsto_zero_iff_norm_tendsto_zero, Real.norm_eq_abs, sub_eq_zero] using
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr h0)

/-- Entrywise continuous-time semigroup convergence `exp (t • Q) s s' → π s'` for all states
`s, s'` under target-state positive-rate reachability. -/
theorem tendsto_exp_smul_of_reachablePosRate {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s₀ : S}
    (hReach : ∀ s : S, ReachablePosRate Q s s₀) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0) (s s' : S) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Q) s s') atTop (𝓝 (π s')) :=
  (tendsto_vecMul_exp_smul_of_reachablePosRate hQ hReach hπ_prob hπ_stat
    (isProbDist_pi_single s) s').congr fun _ ↦ by
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-! ### Unique NESS and ergodicity of the open multispecies stirring process -/

/-- Homogeneous configuration $n^*$ placing all $\nu$ slots into species/hole label $A_0$ at every
vertex of $V$. -/
def uniformSpeciesConfig (V : Type*) {N : ℕ} (ν : ℕ) (A₀ : Fin N) : StirringConfig V N ν :=
  fun _ ↦ { count := fun A ↦ if A = A₀ then ν else 0, sum_count := by simp }

@[simp, grind =]
theorem uniformSpeciesConfig_apply {V : Type*} {N : ℕ} (ν : ℕ) (A₀ : Fin N) (x : V) (A : Fin N) :
    uniformSpeciesConfig V ν A₀ x A = if A = A₀ then ν else 0 := rfl

private lemma exists_other_pos_of_lt {N ν : ℕ} (m : SiteOccupation N ν) {A₀ : Fin N}
    (hlt : m A₀ < ν) : ∃ B : Fin N, B ≠ A₀ ∧ 0 < m B := by
  by_contra! h
  have hsum : ∑ B : Fin N, m B = m A₀ :=
    sum_eq_single A₀ (fun B _ hBA ↦ Nat.eq_zero_of_le_zero (h B hBA))
      (fun hA ↦ absurd (mem_univ A₀) hA)
  have htot := m.sum_count; omega

private lemma eq_uniformSpeciesConfig_of_sum_sub_eq_zero {V : Type*} [Fintype V] {N ν : ℕ}
    {n : StirringConfig V N ν} {A₀ : Fin N} (h0 : ∑ x : V, (ν - n x A₀) = 0) :
    n = uniformSpeciesConfig V ν A₀ := by
  ext x B
  have hx0 : ν - n x A₀ = 0 :=
    Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ x)).trans h0.le)
  have hxA₀ : n x A₀ = ν := le_antisymm (siteOccupation_le (n x) A₀) (Nat.sub_eq_zero_iff_le.mp hx0)
  have hle : ∀ C : Fin N, uniformSpeciesConfig V ν A₀ x C ≤ n x C := fun C ↦ by
    by_cases hC : C = A₀ <;> simp [hC, hxA₀]
  have hsum_eq : ∑ C : Fin N, uniformSpeciesConfig V ν A₀ x C = ∑ C : Fin N, n x C := by
    rw [(uniformSpeciesConfig V ν A₀ x).sum_count, (n x).sum_count]
  exact ((Finset.sum_eq_sum_iff_of_le fun C _ ↦ hle C).mp hsum_eq B (mem_univ B)).symm

private lemma reachablePosRate_replaceSite {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hω : ∀ e ∈ G.edgeFinset, 0 ≤ ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A) {n : StirringConfig V N ν} {x : V} {A B : Fin N}
    (hΓx : 0 < Γ x) (hαA : 0 < α x A) (hnB : 0 < n x B) (hAB : A ≠ B) :
    ReachablePosRate (stirringGeneratorMatrix G ω Γ α) n (replaceSite n x A B) := by
  set m := replaceSite n x A B
  have hnm : n ≠ m := fun hEq ↦
    siteTransfer_ne_self_of_ne hnB hAB (by simpa [m] using (congrFun hEq x).symm)
  refine Relation.ReflTransGen.single ⟨hnm, ?_⟩
  rw [stirringGeneratorMatrix_def, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  have hedge_nn : 0 ≤ ∑ e ∈ G.edgeFinset, (ω e • sym2EdgeGeneratorMatrix e) n m :=
    sum_nonneg fun e he ↦ mul_nonneg (hω e he)
      ((isMarkovGenerator_sym2EdgeGeneratorMatrix e).offDiag hnm)
  have hsite_nn : ∀ z : V, 0 ≤ (Γ z • siteGeneratorMatrix α z) n m := fun z ↦
    mul_nonneg (hΓ z) ((isMarkovGenerator_siteGeneratorMatrix (hα z)).offDiag hnm)
  have hterm_nn : ∀ A' B' : Fin N,
      0 ≤ (if m = replaceSite n x A' B' then α x A' * (n x B' : ℝ) else 0) := fun A' B' ↦ by
    split_ifs
    · exact mul_nonneg (hα x A') (Nat.cast_nonneg _)
    · exact le_rfl
  have hsite_x : 0 < (Γ x • siteGeneratorMatrix α x) n m := by
    rw [Matrix.smul_apply, smul_eq_mul, siteGeneratorMatrix_def, jumpRateMatrix_of_ne _ hnm,
      siteRateKernel_apply]
    have h1 : α x A * (n x B : ℝ) ≤
        ∑ B' : Fin N, if m = replaceSite n x A B' then α x A * (n x B' : ℝ) else 0 := by
      simpa [m] using single_le_sum
        (f := fun B' : Fin N ↦ if m = replaceSite n x A B' then α x A * (n x B' : ℝ) else 0)
        (fun B' _ ↦ hterm_nn A B') (mem_univ B)
    have h2 := single_le_sum
      (f := fun A' : Fin N ↦ ∑ B' : Fin N,
        if m = replaceSite n x A' B' then α x A' * (n x B' : ℝ) else 0)
      (fun A' _ ↦ sum_nonneg fun B' _ ↦ hterm_nn A' B') (mem_univ A)
    exact mul_pos hΓx (lt_of_lt_of_le (mul_pos hαA (Nat.cast_pos.mpr hnB)) (h1.trans h2))
  exact add_pos_of_nonneg_of_pos hedge_nn
    (lt_of_lt_of_le hsite_x (single_le_sum (fun z _ ↦ hsite_nn z) (mem_univ x)))

private lemma reachablePosRate_swapSites {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A) {n : StirringConfig V N ν} {x y : V} {A B : Fin N}
    (hadj : G.Adj x y) (hnA : 0 < n x A) (hnB : 0 < n y B) (hAB : A ≠ B) :
    ReachablePosRate (stirringGeneratorMatrix G ω Γ α) n (swapSites n x y A B) := by
  set m := swapSites n x y A B
  have hnm : n ≠ m := fun hEq ↦ siteTransfer_ne_self_of_ne hnB hAB
    (by simpa [m, swapSites_right n hadj.ne A B] using (congrFun hEq y).symm)
  refine Relation.ReflTransGen.single ⟨hnm, ?_⟩
  rw [stirringGeneratorMatrix_def, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  have hsite_nn : 0 ≤ ∑ z : V, (Γ z • siteGeneratorMatrix α z) n m :=
    sum_nonneg fun z _ ↦ mul_nonneg (hΓ z)
      ((isMarkovGenerator_siteGeneratorMatrix (hα z)).offDiag hnm)
  have hedge_nn : ∀ e ∈ G.edgeFinset, 0 ≤ (ω e • sym2EdgeGeneratorMatrix e) n m := fun e he ↦
    mul_nonneg (hω e he).le ((isMarkovGenerator_sym2EdgeGeneratorMatrix e).offDiag hnm)
  have hterm_nn : ∀ A' B' : Fin N,
      0 ≤ (if m = swapSites n x y A' B' then (n x A' : ℝ) * (n y B' : ℝ) else 0) := fun _ _ ↦ by
    split_ifs <;> positivity
  have hmem : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  have hedge_xy : 0 < (ω s(x, y) • sym2EdgeGeneratorMatrix s(x, y)) n m := by
    rw [Matrix.smul_apply, smul_eq_mul, sym2EdgeGeneratorMatrix_mk, edgeGeneratorMatrix_def,
      jumpRateMatrix_of_ne _ hnm, edgeRateKernel_apply]
    have h1 : (n x A : ℝ) * (n y B : ℝ) ≤
        ∑ B' : Fin N, if m = swapSites n x y A B' then (n x A : ℝ) * (n y B' : ℝ) else 0 := by
      simpa [m] using single_le_sum
        (f := fun B' : Fin N ↦ if m = swapSites n x y A B' then (n x A : ℝ) * (n y B' : ℝ) else 0)
        (fun B' _ ↦ hterm_nn A B') (mem_univ B)
    have h2 := single_le_sum
      (f := fun A' : Fin N ↦ ∑ B' : Fin N,
        if m = swapSites n x y A' B' then (n x A' : ℝ) * (n y B' : ℝ) else 0)
      (fun A' _ ↦ sum_nonneg fun B' _ ↦ hterm_nn A' B') (mem_univ A)
    exact mul_pos (hω s(x, y) hmem) (lt_of_lt_of_le
      (mul_pos (Nat.cast_pos.mpr hnA) (Nat.cast_pos.mpr hnB)) (h1.trans h2))
  exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le hedge_xy (single_le_sum hedge_nn hmem)) hsite_nn

private lemma sum_defect_swapSites_eq {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (n : StirringConfig V N ν) {u v : V} (huv : u ≠ v) {A B : Fin N}
    (huA : 0 < n u A) (hvB : 0 < n v B) (L : Fin N) :
    ∑ x : V, (ν - swapSites n u v A B x L) = ∑ x : V, (ν - n x L) := by
  set m := swapSites n u v A B
  set rest : Finset V := (univ.erase u).erase v
  have hsplit : ∀ cfg : StirringConfig V N ν, ∑ x : V, (ν - cfg x L) =
      (ν - cfg u L) + (ν - cfg v L) + ∑ x ∈ rest, (ν - cfg x L) := fun cfg ↦ by
    rw [← Finset.add_sum_erase univ _ (mem_univ u),
      ← Finset.add_sum_erase (univ.erase u) _ (mem_erase.mpr ⟨Ne.symm huv, mem_univ v⟩), add_assoc]
  rw [hsplit m, hsplit n]
  have hrest : ∑ x ∈ rest, (ν - m x L) = ∑ x ∈ rest, (ν - n x L) := sum_congr rfl fun x hx ↦ by
    have hmx : m x = n x :=
      swapSites_other n (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1 A B
    rw [hmx]
  have hmu : m u L = (if L = A then n u L - 1 else n u L) + (if L = B then 1 else 0) := by
    rw [show m u = siteTransfer (n u) B A from swapSites_left n huv A B,
      siteTransfer_apply_of_pos huA]
  have hmv : m v L = (if L = B then n v L - 1 else n v L) + (if L = A then 1 else 0) := by
    rw [show m v = siteTransfer (n v) A B from swapSites_right n huv A B,
      siteTransfer_apply_of_pos hvB]
  have := siteOccupation_le (n u) L; have := siteOccupation_le (n v) L
  have := siteOccupation_le (m u) L; have := siteOccupation_le (m v) L
  have hsum_uv : m u L + m v L = n u L + n v L := by
    rw [hmu, hmv]; by_cases hLA : L = A <;> by_cases hLB : L = B <;> simp_all <;> omega
  rw [hrest]; omega

private lemma exists_reachablePosRate_defect_lt_along_walk {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ}
    {α : V → Fin N → ℝ} (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A) {x₀ : V} {A₀ : Fin N}
    (hΓ₀ : 0 < Γ x₀) (hα₀ : 0 < α x₀ A₀) :
    ∀ {y : V}, G.Walk y x₀ → ∀ (n : StirringConfig V N ν), n y A₀ < ν →
      ∃ m : StirringConfig V N ν,
        ReachablePosRate (stirringGeneratorMatrix G ω Γ α) n m ∧
          ∑ x : V, (ν - m x A₀) < ∑ x : V, (ν - n x A₀)
  | _, SimpleGraph.Walk.nil, n, hy => by
    obtain ⟨B, hBA₀, hnB⟩ := exists_other_pos_of_lt (n x₀) hy
    refine ⟨replaceSite n x₀ A₀ B,
      reachablePosRate_replaceSite (fun e he ↦ (hω e he).le) hΓ hα hΓ₀ hα₀ hnB hBA₀.symm, ?_⟩
    rw [← Finset.add_sum_erase univ (fun x ↦ ν - replaceSite n x₀ A₀ B x A₀) (mem_univ x₀),
      ← Finset.add_sum_erase univ (fun x ↦ ν - n x A₀) (mem_univ x₀)]
    have hrest : ∑ x ∈ univ.erase x₀, (ν - replaceSite n x₀ A₀ B x A₀) =
        ∑ x ∈ univ.erase x₀, (ν - n x A₀) := sum_congr rfl fun x hx ↦ by
      have hmx : replaceSite n x₀ A₀ B x = n x := replaceSite_of_ne n (ne_of_mem_erase hx) A₀ B
      rw [hmx]
    have hx₀ : replaceSite n x₀ A₀ B x₀ A₀ = n x₀ A₀ + 1 := by
      rw [replaceSite_same, siteTransfer_apply_of_pos hnB]; simp [hBA₀.symm]
    rw [hrest, hx₀]; omega
  | _, SimpleGraph.Walk.cons (u := u) (v := v) hadj q, n, hu => by
    by_cases hv : n v A₀ < ν
    · exact exists_reachablePosRate_defect_lt_along_walk hω hΓ hα hΓ₀ hα₀ q n hv
    · have hv_eq : n v A₀ = ν := le_antisymm (siteOccupation_le (n v) A₀) (Nat.not_lt.mp hv)
      have hv_pos : 0 < n v A₀ := by omega
      obtain ⟨B, hBA₀, huB⟩ := exists_other_pos_of_lt (n u) hu
      set n' := swapSites n u v B A₀
      have hstep := reachablePosRate_swapSites hω hΓ hα hadj huB hv_pos hBA₀
      have hn'v : n' v A₀ < ν := by
        rw [show n' v = siteTransfer (n v) B A₀ from swapSites_right n hadj.ne B A₀,
          siteTransfer_apply_of_pos hv_pos]
        simp [Ne.symm hBA₀, hv_eq]; omega
      obtain ⟨m, hreach, hlt⟩ :=
        exists_reachablePosRate_defect_lt_along_walk hω hΓ hα hΓ₀ hα₀ q n' hn'v
      exact ⟨m, hstep.trans hreach, hlt.trans_eq (sum_defect_swapSites_eq n hadj.ne huB hv_pos A₀)⟩

/-- Every configuration reaches `uniformSpeciesConfig V ν A₀` along strictly positive jump rates
on any finite connected graph with an $A_0$-active reservoir `x₀`. -/
theorem reachablePosRate_stirringGeneratorMatrix_uniformSpeciesConfig {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A) {x₀ : V} {A₀ : Fin N}
    (hΓ₀ : 0 < Γ x₀) (hα₀ : 0 < α x₀ A₀) (n : StirringConfig V N ν) :
    ReachablePosRate (stirringGeneratorMatrix G ω Γ α) n (uniformSpeciesConfig V ν A₀) := by
  suffices ∀ D : ℕ, ∀ n : StirringConfig V N ν, ∑ x : V, (ν - n x A₀) ≤ D →
      ReachablePosRate (stirringGeneratorMatrix G ω Γ α) n (uniformSpeciesConfig V ν A₀) from
    this (∑ x : V, (ν - n x A₀)) n le_rfl
  intro D; induction D with
  | zero =>
    intro n hD
    rw [eq_uniformSpeciesConfig_of_sum_sub_eq_zero (Nat.eq_zero_of_le_zero hD)]
    exact Relation.ReflTransGen.refl
  | succ D ih =>
    intro n hD
    by_cases hex : ∃ y : V, n y A₀ < ν
    · obtain ⟨y, hy⟩ := hex
      obtain ⟨p⟩ := hG y x₀
      obtain ⟨m, hnm, hm_lt⟩ :=
        exists_reachablePosRate_defect_lt_along_walk hω hΓ hα hΓ₀ hα₀ p n hy
      exact hnm.trans (ih m (Nat.le_of_lt_succ (hm_lt.trans_le hD)))
    · have hz : ∑ x : V, (ν - n x A₀) = 0 := sum_eq_zero fun x _ ↦
        Nat.sub_eq_zero_of_le (not_lt.mp fun hlt ↦ hex ⟨x, hlt⟩)
      rw [eq_uniformSpeciesConfig_of_sum_sub_eq_zero hz]; exact Relation.ReflTransGen.refl

private lemma exists_pos_reservoir_species {N : ℕ} {αx : Fin N → ℝ}
    (hα : ∀ A : Fin N, 0 ≤ αx A) (htot : 0 < totalReservoirRate αx) : ∃ A₀ : Fin N, 0 < αx A₀ := by
  by_contra! hall
  have hz : ∀ A : Fin N, αx A = 0 := fun A ↦ le_antisymm (hall A) (hα A)
  rw [totalReservoirRate_apply] at htot; simp [hz] at htot

/-- Existence and uniqueness of the non-equilibrium steady state (NESS) of the open multispecies
stirring process on any finite connected graph with positive conductances and at least one active
reservoir (`main.tex:1097`, Section 5.1). -/
theorem existsUnique_stirringNESS {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀)) :
    ∃! π : StirringConfig V N ν → ℝ,
      IsProbDist π ∧ π ᵥ* stirringGeneratorMatrix G ω Γ α = 0 := by
  obtain ⟨x₀, hΓ₀, htot₀⟩ := hex
  obtain ⟨A₀, hα₀⟩ := exists_pos_reservoir_species (hα x₀) htot₀
  exact existsUnique_stationary_isProbDist_of_reachablePosRate
    (isMarkovGenerator_stirringGeneratorMatrix G (fun e he ↦ (hω e he).le) hΓ hα)
    (reachablePosRate_stirringGeneratorMatrix_uniformSpeciesConfig hG hω hΓ hα hΓ₀ hα₀)

/-- Canonical non-equilibrium steady state $\mu_{\mathrm{NESS}}$ of the open multispecies stirring
process on a finite graph $G$, selected via `Classical.epsilon` from stationary probability
distributions of `stirringGeneratorMatrix G ω Γ α`. -/
noncomputable def stirringNESS {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) : StirringConfig V N ν → ℝ :=
  Classical.epsilon fun π : StirringConfig V N ν → ℝ ↦
    IsProbDist π ∧ π ᵥ* stirringGeneratorMatrix G ω Γ α = 0

theorem stirringNESS_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ)
    (α : V → Fin N → ℝ) :
    stirringNESS (ν := ν) G ω Γ α = Classical.epsilon fun π : StirringConfig V N ν → ℝ ↦
      IsProbDist π ∧ π ᵥ* stirringGeneratorMatrix G ω Γ α = 0 := rfl

/-- `stirringNESS` is a genuine probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_stirringNESS {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀)) :
    IsProbDist (stirringNESS (ν := ν) G ω Γ α) :=
  (Classical.epsilon_spec (existsUnique_stirringNESS (ν := ν) hG hω hΓ hα hex).exists).1

/-- Generator stationarity $\mu_{\mathrm{NESS}} \mathcal{L} = 0$ of `stirringNESS`. -/
theorem stirringNESS_vecMul_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀)) :
    stirringNESS (ν := ν) G ω Γ α ᵥ* stirringGeneratorMatrix G ω Γ α = 0 :=
  (Classical.epsilon_spec (existsUnique_stirringNESS (ν := ν) hG hω hΓ hα hex).exists).2

/-- Master-equation / stochastic-Hamiltonian stationarity $H |\Psi\rangle = 0$
(`\eqref{definition-SteadyStateH}` with $H = \mathcal{L}^{\mathsf{T}}$ from
`\eqref{Hamiltonian-Generator}`). -/
theorem stirringHamiltonian_mulVec_stirringNESS {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀)) :
    (stirringGeneratorMatrix (ν := ν) G ω Γ α)ᵀ *ᵥ stirringNESS G ω Γ α = 0 := by
  rw [Matrix.mulVec_transpose]
  exact stirringNESS_vecMul_eq_zero hG hω hΓ hα hex

/-- Uniqueness characterization: every stationary probability distribution of the open stirring
generator coincides with `stirringNESS`. -/
theorem eq_stirringNESS_of_stationary {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀))
    {π : StirringConfig V N ν → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : π ᵥ* stirringGeneratorMatrix G ω Γ α = 0) :
    π = stirringNESS G ω Γ α :=
  (existsUnique_stirringNESS (ν := ν) hG hω hΓ hα hex).unique ⟨hπ_prob, hπ_stat⟩
    (Classical.epsilon_spec (existsUnique_stirringNESS (ν := ν) hG hω hΓ hα hex).exists)

/-- Continuous-time convergence of `exp (t • stirringGeneratorMatrix G ω Γ α) n n'` to
`stirringNESS G ω Γ α n'` as $t \to \infty$ from any initial configuration `n`. -/
theorem tendsto_exp_stirringGeneratorMatrix_stirringNESS {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ}
    {α : V → Fin N → ℝ} (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e)
    (hΓ : ∀ x : V, 0 ≤ Γ x) (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀))
    (n n' : StirringConfig V N ν) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • stirringGeneratorMatrix G ω Γ α) n n')
      atTop (𝓝 (stirringNESS G ω Γ α n')) := by
  obtain ⟨x₀, hΓ₀, htot₀⟩ := hex
  obtain ⟨A₀, hα₀⟩ := exists_pos_reservoir_species (hα x₀) htot₀
  exact tendsto_exp_smul_of_reachablePosRate
    (isMarkovGenerator_stirringGeneratorMatrix G (fun e he ↦ (hω e he).le) hΓ hα)
    (reachablePosRate_stirringGeneratorMatrix_uniformSpeciesConfig hG hω hΓ hα hΓ₀ hα₀)
    (isProbDist_stirringNESS hG hω hΓ hα ⟨x₀, hΓ₀, htot₀⟩)
    (stirringNESS_vecMul_eq_zero hG hω hΓ hα ⟨x₀, hΓ₀, htot₀⟩) n n'

/-- Continuous-time convergence `(μ₀ ᵥ* exp (t • stirringGeneratorMatrix G ω Γ α)) n' →
stirringNESS G ω Γ α n'` for any initial probability distribution `μ₀`. -/
theorem tendsto_vecMul_exp_stirringGeneratorMatrix_stirringNESS {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ}
    {Γ : V → ℝ} {α : V → Fin N → ℝ} (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e)
    (hΓ : ∀ x : V, 0 ≤ Γ x) (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀))
    {μ₀ : StirringConfig V N ν → ℝ} (hμ₀ : IsProbDist μ₀) (n' : StirringConfig V N ν) :
    Tendsto (fun t : ℝ ↦ (μ₀ ᵥ* NormedSpace.exp (t • stirringGeneratorMatrix G ω Γ α)) n')
      atTop (𝓝 (stirringNESS G ω Γ α n')) := by
  obtain ⟨x₀, hΓ₀, htot₀⟩ := hex
  obtain ⟨A₀, hα₀⟩ := exists_pos_reservoir_species (hα x₀) htot₀
  exact tendsto_vecMul_exp_smul_of_reachablePosRate
    (isMarkovGenerator_stirringGeneratorMatrix G (fun e he ↦ (hω e he).le) hΓ hα)
    (reachablePosRate_stirringGeneratorMatrix_uniformSpeciesConfig hG hω hΓ hα hΓ₀ hα₀)
    (isProbDist_stirringNESS hG hω hΓ hα ⟨x₀, hΓ₀, htot₀⟩)
    (stirringNESS_vecMul_eq_zero hG hω hΓ hα ⟨x₀, hΓ₀, htot₀⟩) hμ₀ n'

/-- In the equilibrium regime of Section 2.3 (`\eqref{reversibilityCondition}`), `stirringNESS`
coincides with the homogeneous product multinomial measure $\mu_{\mathrm{rev}}$. -/
theorem reversibleMeasurePMF_eq_stirringNESS_of_const {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ}
    {α : V → Fin N → ℝ} {α₀ : Fin N → ℝ} (hG : G.Connected)
    (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα₀_nn : ∀ A : Fin N, 0 ≤ α₀ A) (hα_eq : ∀ x : V, α x = α₀)
    (hexΓ : ∃ x₀ : V, 0 < Γ x₀) (hpos : 0 < totalReservoirRate α₀) :
    reversibleMeasurePMF (V := V) ν (reservoirDensity α₀) = stirringNESS G ω Γ α := by
  obtain ⟨x₀, hΓ₀⟩ := hexΓ
  have hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A := fun x A ↦ (hα_eq x).symm ▸ hα₀_nn A
  have hrev := isReversibleMeasure_stirringGeneratorMatrix_of_const (ν := ν) G ω Γ hα_eq hpos.ne'
  exact eq_stirringNESS_of_stationary hG hω hΓ hα ⟨x₀, hΓ₀, by simpa [hα_eq x₀] using hpos⟩
    (isProbDist_reversibleMeasurePMF (V := V) ν (reservoirDensity_nonneg hα₀_nn)
      (sum_reservoirDensity hpos.ne'))
    (hrev.vecMul_eq_zero
      (isMarkovGenerator_stirringGeneratorMatrix G (fun e he ↦ (hω e he).le) hΓ hα))

private lemma exists_reachablePosRate_from_defect_lt_along_walk {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ}
    {Γ : V → ℝ} {α : V → Fin N → ℝ} (hω : ∀ e ∈ G.edgeFinset, 0 < ω e)
    (hΓ : ∀ x : V, 0 ≤ Γ x) (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    {A₀ A : Fin N} (hAA₀ : A ≠ A₀) {x_A : V} (hΓA : 0 < Γ x_A) (hαA : 0 < α x_A A) :
    ∀ {y : V}, G.Walk y x_A → ∀ (m : StirringConfig V N ν), 0 < m y A →
      ∃ m' : StirringConfig V N ν,
        ReachablePosRate (stirringGeneratorMatrix G ω Γ α) m' m ∧
          ∑ x : V, (ν - m' x A₀) < ∑ x : V, (ν - m x A₀)
  | _, SimpleGraph.Walk.nil, m, hy => by
    set m' := replaceSite m x_A A₀ A
    have hm'A₀ : 0 < m' x_A A₀ := by
      rw [show m' x_A = siteTransfer (m x_A) A₀ A from replaceSite_same m x_A A₀ A]
      exact siteTransfer_pos hy
    have hback : replaceSite m' x_A A A₀ = m := by
      ext z C; by_cases hzx : z = x_A
      · subst hzx; simp [m', siteTransfer_involutive hy]
      · simp [m', hzx]
    have hstep : ReachablePosRate (stirringGeneratorMatrix G ω Γ α) m' m := by
      rw [← hback]
      exact reachablePosRate_replaceSite (fun e he ↦ (hω e he).le) hΓ hα hΓA hαA hm'A₀ hAA₀
    refine ⟨m', hstep, ?_⟩
    rw [← Finset.add_sum_erase univ (fun x ↦ ν - m' x A₀) (mem_univ x_A),
      ← Finset.add_sum_erase univ (fun x ↦ ν - m x A₀) (mem_univ x_A)]
    have hrest : ∑ x ∈ univ.erase x_A, (ν - m' x A₀) = ∑ x ∈ univ.erase x_A, (ν - m x A₀) :=
      sum_congr rfl fun x hx ↦ by
        have hmx : m' x = m x := replaceSite_of_ne m (ne_of_mem_erase hx) A₀ A
        rw [hmx]
    have hx_lt : m x_A A₀ < ν := by
      have hpair : m x_A A₀ + m x_A A ≤ ∑ C : Fin N, m x_A C := by
        have hsub := sum_le_sum_of_subset_of_nonneg (f := fun C : Fin N ↦ m x_A C)
          (subset_univ ({A₀, A} : Finset (Fin N))) (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair (Ne.symm hAA₀)] at hsub
      have htot := (m x_A).sum_count; omega
    have hm'x : m' x_A A₀ = m x_A A₀ + 1 := by
      rw [show m' x_A = siteTransfer (m x_A) A₀ A from replaceSite_same m x_A A₀ A,
        siteTransfer_apply_of_pos hy]; simp [Ne.symm hAA₀]
    rw [hrest, hm'x]; omega
  | _, SimpleGraph.Walk.cons (u := u) (v := v) hadj q, m, hu => by
    by_cases hv : 0 < m v A
    · exact exists_reachablePosRate_from_defect_lt_along_walk hω hΓ hα hAA₀ hΓA hαA q m hv
    · have hvA0 : m v A = 0 := Nat.eq_zero_of_not_pos hv
      have hν_pos : 0 < ν := lt_of_lt_of_le hu (siteOccupation_le (m u) A)
      have hv_sum : 0 < ∑ C : Fin N, m v C := by rw [(m v).sum_count]; exact hν_pos
      obtain ⟨C, -, hvC⟩ := Finset.sum_pos_iff.mp hv_sum
      have hCA : C ≠ A := fun hEq ↦ by rw [hEq, hvA0] at hvC; exact Nat.lt_irrefl 0 hvC
      set m₁ := swapSites m u v A C
      have hm₁uC : 0 < m₁ u C := by
        rw [show m₁ u = siteTransfer (m u) C A from swapSites_left m hadj.ne A C]
        exact siteTransfer_pos hu
      have hm₁vA : 0 < m₁ v A := by
        rw [show m₁ v = siteTransfer (m v) A C from swapSites_right m hadj.ne A C]
        exact siteTransfer_pos hvC
      have hstep : ReachablePosRate (stirringGeneratorMatrix G ω Γ α) m₁ m := by
        rw [← swapSites_involutive hu hvC]
        exact reachablePosRate_swapSites hω hΓ hα hadj hm₁uC hm₁vA hCA
      obtain ⟨m', hreach, hlt⟩ :=
        exists_reachablePosRate_from_defect_lt_along_walk hω hΓ hα hAA₀ hΓA hαA q m₁ hm₁vA
      exact ⟨m', hreach.trans hstep, hlt.trans_eq (sum_defect_swapSites_eq m hadj.ne hu hvC A₀)⟩

private lemma isIrreducible_offDiagPart_of_forall_reachablePosRate {S : Type*} [Fintype S]
    [DecidableEq S] [Nontrivial S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hreach : ∀ u v : S, ReachablePosRate Q u v) : Q.offDiagPart.IsIrreducible := by
  have hnn : ∀ i j : S, 0 ≤ Q.offDiagPart i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [Matrix.offDiagPart_apply_diag]
    · rw [Matrix.offDiagPart_apply_of_ne Q hij]; exact hQ.offDiag hij
  let : Quiver S := Matrix.toQuiver Q.offDiagPart
  have hpath : ∀ {u v : S}, ReachablePosRate Q u v →
      ∃ p : Quiver.Path u v, u ≠ v → 0 < p.length := by
    intro u v h; induction h with
    | refl => exact ⟨Quiver.Path.nil, fun hne ↦ (hne rfl).elim⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, -⟩ := ih
      have hedge : 0 < Q.offDiagPart b c := by
        rw [Matrix.offDiagPart_apply_of_ne Q hbc.1]; exact hbc.2
      exact ⟨p.cons (PLift.up hedge), fun _ ↦ by simp⟩
  refine ⟨hnn, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hik⟩ := exists_ne i
    obtain ⟨p₁, hp₁⟩ := hpath (hreach i k)
    obtain ⟨p₂, -⟩ := hpath (hreach k i)
    exact ⟨p₁.comp p₂, by rw [Quiver.Path.length_comp]; exact Nat.add_pos_left (hp₁ hik.symm) _⟩
  · obtain ⟨p, hp⟩ := hpath (hreach i j); exact ⟨p, hp hij⟩

/-- Full matrix irreducibility of the off-diagonal jump part of `stirringGeneratorMatrix` whenever
every species/hole label $A \in \{1, \dots, N\}$ is actively injected at some reservoir site of the
connected graph $G$ (`main.tex:1097`). -/
theorem isIrreducible_offDiagPart_stirringGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} [NeZero N] [Nontrivial (StirringConfig V N ν)]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hact : ∀ A : Fin N, ∃ x : V, 0 < Γ x ∧ 0 < α x A) :
    (stirringGeneratorMatrix (ν := ν) G ω Γ α).offDiagPart.IsIrreducible := by
  let A₀ : Fin N := holeIdx N
  obtain ⟨x₀, hΓ₀, hα₀⟩ := hact A₀
  have hto := reachablePosRate_stirringGeneratorMatrix_uniformSpeciesConfig (ν := ν)
    hG hω hΓ hα hΓ₀ hα₀
  have hfrom : ∀ m : StirringConfig V N ν,
      ReachablePosRate (stirringGeneratorMatrix G ω Γ α) (uniformSpeciesConfig V ν A₀) m := by
    suffices ∀ D : ℕ, ∀ m : StirringConfig V N ν, ∑ x : V, (ν - m x A₀) ≤ D →
        ReachablePosRate (stirringGeneratorMatrix G ω Γ α) (uniformSpeciesConfig V ν A₀) m from
      fun m ↦ this (∑ x : V, (ν - m x A₀)) m le_rfl
    intro D; induction D with
    | zero =>
      intro m hD
      rw [eq_uniformSpeciesConfig_of_sum_sub_eq_zero (Nat.eq_zero_of_le_zero hD)]
      exact Relation.ReflTransGen.refl
    | succ D ih =>
      intro m hD
      by_cases hex : ∃ y : V, m y A₀ < ν
      · obtain ⟨y, hy⟩ := hex
        obtain ⟨A, hAA₀, hmA⟩ := exists_other_pos_of_lt (m y) hy
        obtain ⟨x_A, hΓA, hαA⟩ := hact A
        obtain ⟨p⟩ := hG y x_A
        obtain ⟨m', hm'_step, hm'_lt⟩ :=
          exists_reachablePosRate_from_defect_lt_along_walk hω hΓ hα hAA₀ hΓA hαA p m hmA
        exact (ih m' (Nat.le_of_lt_succ (hm'_lt.trans_le hD))).trans hm'_step
      · have hz : ∑ x : V, (ν - m x A₀) = 0 := sum_eq_zero fun x _ ↦
          Nat.sub_eq_zero_of_le (not_lt.mp fun hlt ↦ hex ⟨x, hlt⟩)
        rw [eq_uniformSpeciesConfig_of_sum_sub_eq_zero hz]; exact Relation.ReflTransGen.refl
  exact isIrreducible_offDiagPart_of_forall_reachablePosRate
    (isMarkovGenerator_stirringGeneratorMatrix G (fun e he ↦ (hω e he).le) hΓ hα)
    fun u v ↦ (hto u).trans (hfrom v)

/-! ### Finite-sector absorbing CTMC convergence and asymptotic duality -/

private lemma exp_smul_absorbing_row {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} {Abs : Finset Y} (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    {a : Y} (ha : a ∈ Abs) (y : Y) (t : ℝ) :
    NormedSpace.exp (t • Q) a y = if y = a then 1 else 0 := by
  have hstat : Pi.single a (1 : ℝ) ᵥ* Q = 0 := by
    ext z; simp [Matrix.vecMul, dotProduct, Pi.single_apply, hAbs a ha z]
  have hexp := congrFun (Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstat t) y
  have hlhs : (Pi.single a (1 : ℝ) ᵥ* NormedSpace.exp (t • Q)) y = NormedSpace.exp (t • Q) a y := by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [← hlhs, hexp, Pi.single_apply]

/-- Every entry of the Markov transition semigroup $e^{t Q}$ lies in $[0, 1]$ for $t \ge 0$. -/
theorem exp_smul_mem_Icc_of_isMarkovGenerator {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) (y₀ y : Y) :
    NormedSpace.exp (t • Q) y₀ y ∈ Set.Icc 0 1 := by
  have hsto := Matrix.isStochasticMatrix_exp_smul hQ ht
  exact ⟨hsto.nonneg y₀ y,
    (single_le_sum (fun z _ ↦ hsto.nonneg y₀ z) (mem_univ y)).trans_eq (hsto.row_sum y₀)⟩

/-- For any absorbing state $a \in \mathrm{Abs}$, the hitting probability
$t \mapsto (e^{t Q})(y_0, a)$ is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_exp_smul_of_absorbing {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} (hQ : Q.IsMarkovGenerator) {Abs : Finset Y}
    (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0) (y₀ : Y) {a : Y} (ha : a ∈ Abs) :
    MonotoneOn (fun t : ℝ ↦ NormedSpace.exp (t • Q) y₀ a) (Set.Ici 0) := by
  intro s hs t _ hst
  dsimp only
  have hsplit : NormedSpace.exp (t • Q) =
      NormedSpace.exp (s • Q) * NormedSpace.exp ((t - s) • Q) := by
    rw [← Matrix.exp_add_smul, add_sub_cancel]
  have hs_sto := Matrix.isStochasticMatrix_exp_smul hQ hs
  have hts_sto := Matrix.isStochasticMatrix_exp_smul hQ (sub_nonneg.mpr hst)
  rw [hsplit, Matrix.mul_apply]
  calc NormedSpace.exp (s • Q) y₀ a
      = NormedSpace.exp (s • Q) y₀ a * NormedSpace.exp ((t - s) • Q) a a := by
        rw [exp_smul_absorbing_row hAbs ha a (t - s)]
        simp
    _ ≤ ∑ z : Y, NormedSpace.exp (s • Q) y₀ z * NormedSpace.exp ((t - s) • Q) z a :=
        single_le_sum (fun z _ ↦ mul_nonneg (hs_sto.nonneg y₀ z) (hts_sto.nonneg z a)) (mem_univ a)

private lemma uniformizedChain_pow_absorbing_row {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} {Abs : Finset Y} (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (Λ : ℝ) {a : Y} (ha : a ∈ Abs) (n : ℕ) (y : Y) :
    (Q.uniformizedChain Λ ^ n) a y = if y = a then 1 else 0 := by
  have hfix : Pi.single a (1 : ℝ) ᵥ* Q.uniformizedChain Λ = Pi.single a 1 := by
    ext z; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.uniformizedChain_apply,
      Matrix.one_apply, hAbs a ha z, eq_comm]
  have hpow : Pi.single a (1 : ℝ) ᵥ* (Q.uniformizedChain Λ ^ n) = Pi.single a 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hfix]
  have hlhs : (Pi.single a (1 : ℝ) ᵥ* (Q.uniformizedChain Λ ^ n)) y =
      (Q.uniformizedChain Λ ^ n) a y := by simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [← hlhs, hpow, Pi.single_apply]

/-- Total mass on transient states `univ \ Abs` decays to `0` as $t \to \infty$ whenever every
state can reach `Abs` along positive jump rates. -/
theorem tendsto_sum_transient_exp_smul_eq_zero {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} (hQ : Q.IsMarkovGenerator) {Abs : Finset Y}
    (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (hReach : ∀ y : Y, ∃ a ∈ Abs, ReachablePosRate Q y a) (y₀ : Y) :
    Tendsto (fun t : ℝ ↦ ∑ y ∈ univ \ Abs, NormedSpace.exp (t • Q) y₀ y) atTop (𝓝 0) := by
  have : Nonempty Y := ⟨y₀⟩
  set Λ : ℝ := Q.maxDepartureRate + 1
  set P : Matrix Y Y ℝ := Q.uniformizedChain Λ
  let Tset : Finset Y := univ \ Abs
  have hΛpos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := Y)]
  have hΛlt : ∀ y : Y, Q.departureRate y < Λ := fun y ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q y]
  have hPpow := Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛpos fun y ↦ (hΛlt y).le
  have hex : ∀ y : Y, ∃ a ∈ Abs, ∃ n : ℕ, 0 < (P ^ n) y a := fun y ↦ by
    obtain ⟨a, ha, hrya⟩ := hReach y
    obtain ⟨n, hn⟩ := exists_pow_uniformizedChain_pos hQ hΛlt hrya
    exact ⟨a, ha, n, hn⟩
  choose a_of ha_of n_of hn_of using hex
  let K : ℕ := univ.sup n_of + 1
  have hK : 0 < K := Nat.succ_pos _
  have hT_lt : ∀ y : Y, ∑ z ∈ Tset, (P ^ K) y z < 1 := fun y ↦ by
    have hPK := pow_uniformizedChain_pos_mono hQ hΛlt
      (Nat.le_succ_of_le (Finset.le_sup (f := n_of) (mem_univ y))) (hn_of y)
    have hpart := Finset.sum_sdiff (subset_univ Abs) (f := fun z ↦ (P ^ K) y z)
    rw [(hPpow K).row_sum y] at hpart
    linarith [single_le_sum (fun a _ ↦ (hPpow K).nonneg y a) (ha_of y)]
  set r : ℝ := univ.sup' univ_nonempty (fun y : Y ↦ ∑ z ∈ Tset, (P ^ K) y z)
  have hr0 : 0 ≤ r := (sum_nonneg fun z _ ↦ (hPpow K).nonneg y₀ z).trans
    (Finset.le_sup' (fun y : Y ↦ ∑ z ∈ Tset, (P ^ K) y z) (mem_univ y₀))
  have hr1 : r < 1 := (Finset.sup'_lt_iff univ_nonempty).mpr fun y _ ↦ hT_lt y
  have hstep : ∀ (m n : ℕ) (y : Y), ∑ z ∈ Tset, (P ^ (m + n)) y z ≤
      ∑ w ∈ Tset, (P ^ m) y w * ∑ z ∈ Tset, (P ^ n) w z := fun m n y ↦ by
    rw [pow_add]
    have h1 : ∑ z ∈ Tset, (P ^ m * P ^ n) y z = ∑ w : Y, (P ^ m) y w * ∑ z ∈ Tset, (P ^ n) w z := by
      simp_rw [Matrix.mul_apply, mul_sum]; exact sum_comm
    rw [h1, ← sum_subset (subset_univ Tset) fun w _ hw ↦ ?_]
    have hwAbs : w ∈ Abs := by simpa [Tset] using hw
    have hz0 : ∑ z ∈ Tset, (P ^ n) w z = 0 := sum_eq_zero fun z hz ↦ by
      have hzw : z ≠ w := fun hEq ↦ (mem_sdiff.mp hz).2 (hEq ▸ hwAbs)
      simp [P, uniformizedChain_pow_absorbing_row hAbs Λ hwAbs n z, hzw]
    rw [hz0, mul_zero]
  have hmulK : ∀ (q : ℕ) (y : Y), ∑ z ∈ Tset, (P ^ (q * K)) y z ≤ r ^ q := by
    intro q; induction q with
    | zero =>
      intro y; rw [Nat.zero_mul, pow_zero]
      exact (sum_le_univ_sum_of_nonneg fun z ↦ (hPpow 0).nonneg y z).trans_eq ((hPpow 0).row_sum y)
    | succ q ih =>
      intro y; rw [Nat.succ_mul]
      refine (hstep (q * K) K y).trans ?_
      calc ∑ w ∈ Tset, (P ^ (q * K)) y w * ∑ z ∈ Tset, (P ^ K) w z
          ≤ ∑ w ∈ Tset, (P ^ (q * K)) y w * r := sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun x : Y ↦ ∑ z ∈ Tset, (P ^ K) x z) (mem_univ w))
              ((hPpow (q * K)).nonneg y w)
        _ ≤ r ^ (q + 1) := by
          rw [← sum_mul, pow_succ]; exact mul_le_mul_of_nonneg_right (ih y) hr0
  have ha_lim : Tendsto (fun n : ℕ ↦ ∑ z ∈ Tset, (P ^ n) y₀ z) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_div_atTop hr0 hr1 hK)
      (fun n ↦ sum_nonneg fun z _ ↦ (hPpow n).nonneg y₀ z) fun n ↦ by
        have hdiv : (n / K) * K + n % K = n := by simpa [Nat.mul_comm] using Nat.div_add_mod n K
        conv_lhs => rw [← hdiv]
        refine (hstep ((n / K) * K) (n % K) y₀).trans ?_
        calc ∑ w ∈ Tset, (P ^ ((n / K) * K)) y₀ w * ∑ z ∈ Tset, (P ^ (n % K)) w z
            ≤ ∑ w ∈ Tset, (P ^ ((n / K) * K)) y₀ w * 1 := sum_le_sum fun w _ ↦
              mul_le_mul_of_nonneg_left
                ((sum_le_univ_sum_of_nonneg fun z ↦ (hPpow (n % K)).nonneg w z).trans_eq
                  ((hPpow (n % K)).row_sum w)) ((hPpow ((n / K) * K)).nonneg y₀ w)
          _ ≤ r ^ (n / K) := by simpa using hmulK (n / K) y₀
  have htsum := tendsto_poisson_tsum_zero hΛpos
    (fun n ↦ sum_nonneg fun z _ ↦ (hPpow n).nonneg y₀ z)
    (fun n ↦ (sum_le_univ_sum_of_nonneg fun z ↦ (hPpow n).nonneg y₀ z).trans_eq
      ((hPpow n).row_sum y₀)) ha_lim
  refine htsum.congr fun t ↦ ?_
  have hs : HasSum (fun n : ℕ ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
      ∑ z ∈ Tset, (P ^ n) y₀ z) (∑ z ∈ Tset, NormedSpace.exp (t • Q) y₀ z) := by
    simpa only [mul_sum] using hasSum_sum fun z _ ↦
      Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛpos.ne' t y₀ z
  exact hs.tsum_eq

/-- Asymptotic absorption / limit probability $\lim_{t \to \infty} (e^{t Q})(y_0, y)$ of a
continuous-time Markov generator `Q` (`\eqref{Pass}`). -/
noncomputable def absorbingLimitProb {Y : Type*} [Fintype Y] [DecidableEq Y]
    (Q : Matrix Y Y ℝ) (y₀ y : Y) : ℝ :=
  limUnder atTop (fun t : ℝ ↦ NormedSpace.exp (t • Q) y₀ y)

theorem absorbingLimitProb_def {Y : Type*} [Fintype Y] [DecidableEq Y]
    (Q : Matrix Y Y ℝ) (y₀ y : Y) :
    absorbingLimitProb Q y₀ y = limUnder atTop (fun t : ℝ ↦ NormedSpace.exp (t • Q) y₀ y) := rfl

private lemma tendsto_exp_zero_of_notMem {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} (hQ : Q.IsMarkovGenerator) {Abs : Finset Y}
    (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (hReach : ∀ y : Y, ∃ a ∈ Abs, ReachablePosRate Q y a) (y₀ : Y) {y : Y} (hy : y ∉ Abs) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Q) y₀ y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sum_transient_exp_smul_eq_zero hQ hAbs hReach y₀) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg y₀ y
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact single_le_sum (fun z _ ↦ (Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg y₀ z)
      (mem_sdiff.mpr ⟨mem_univ y, hy⟩)

/-- Entrywise convergence $(e^{t Q})(y_0, y) \to \text{absorbingLimitProb}(Q, y_0, y)$ as
$t \to \infty$ for every initial state `y₀` and target state `y`. -/
theorem tendsto_exp_absorbingLimitProb {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} (hQ : Q.IsMarkovGenerator) {Abs : Finset Y}
    (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (hReach : ∀ y : Y, ∃ a ∈ Abs, ReachablePosRate Q y a) (y₀ y : Y) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Q) y₀ y) atTop (𝓝 (absorbingLimitProb Q y₀ y)) := by
  suffices ∃ c : ℝ, Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Q) y₀ y) atTop (𝓝 c) by
    obtain ⟨c, hc⟩ := this; rwa [absorbingLimitProb_def, hc.limUnder_eq]
  by_cases hy : y ∈ Abs
  · let g : ℝ → ℝ := fun t ↦ NormedSpace.exp (max t 0 • Q) y₀ y
    have hg_mono : Monotone g := fun s t hst ↦
      monotoneOn_exp_smul_of_absorbing hQ hAbs y₀ hy (le_max_right s 0) (le_max_right t 0)
        (max_le_max_right 0 hst)
    have hg_bdd : BddAbove (Set.range g) := ⟨1, by
      rintro _ ⟨t, rfl⟩; exact (exp_smul_mem_Icc_of_isMarkovGenerator hQ (le_max_right t 0) y₀ y).2⟩
    refine ⟨⨆ t : ℝ, g t, (tendsto_atTop_ciSup hg_mono hg_bdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp [g, max_eq_left ht]
  · exact ⟨0, tendsto_exp_zero_of_notMem hQ hAbs hReach y₀ hy⟩

/-- Transient states outside `Abs` have zero asymptotic probability. -/
theorem absorbingLimitProb_eq_zero_of_notMem {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} (hQ : Q.IsMarkovGenerator) {Abs : Finset Y}
    (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (hReach : ∀ y : Y, ∃ a ∈ Abs, ReachablePosRate Q y a) (y₀ : Y) {y : Y} (hy : y ∉ Abs) :
    absorbingLimitProb Q y₀ y = 0 :=
  (tendsto_exp_zero_of_notMem hQ hAbs hReach y₀ hy).limUnder_eq

/-- Starting at an absorbing state $a \in \mathrm{Abs}$ yields unit limit mass at $a$ and zero
elsewhere. -/
theorem absorbingLimitProb_of_mem {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} {Abs : Finset Y} (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    {a : Y} (ha : a ∈ Abs) (y : Y) :
    absorbingLimitProb Q a y = if y = a then 1 else 0 := by
  rw [absorbingLimitProb_def, funext fun t ↦ exp_smul_absorbing_row hAbs ha y t]
  exact tendsto_const_nhds.limUnder_eq

/-- For every initial state `y₀`, `absorbingLimitProb Q y₀` is a probability distribution on `Y`
supported on `Abs`. -/
theorem isProbDist_absorbingLimitProb {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} (hQ : Q.IsMarkovGenerator) {Abs : Finset Y}
    (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (hReach : ∀ y : Y, ∃ a ∈ Abs, ReachablePosRate Q y a) (y₀ : Y) :
    IsProbDist (absorbingLimitProb Q y₀) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · refine ge_of_tendsto (tendsto_exp_absorbingLimitProb hQ hAbs hReach y₀ y) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg y₀ y
  · refine tendsto_nhds_unique (tendsto_finsetSum univ fun y _ ↦
      tendsto_exp_absorbingLimitProb hQ hAbs hReach y₀ y) ?_
    simp_rw [Matrix.sum_exp_smul_row_eq_one hQ.row_sum _ y₀]; exact tendsto_const_nhds

/-- Harmonicity of absorption probabilities: $Q h_a = 0$ where
$h_a(y_0) = \text{absorbingLimitProb}(Q, y_0, a)$ (boundary-value / Gambler's-ruin equation). -/
theorem mulVec_absorbingLimitProb_eq_zero {Y : Type*} [Fintype Y] [DecidableEq Y]
    {Q : Matrix Y Y ℝ} (hQ : Q.IsMarkovGenerator) {Abs : Finset Y}
    (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (hReach : ∀ y : Y, ∃ a ∈ Abs, ReachablePosRate Q y a) (a : Y) :
    Q *ᵥ (fun y₀ ↦ absorbingLimitProb Q y₀ a) = 0 := by
  set h : Y → ℝ := fun z ↦ absorbingLimitProb Q z a
  ext y₀
  have hinv : ∀ u : ℝ, ∑ z : Y, NormedSpace.exp (u • Q) y₀ z * h z = h y₀ := fun u ↦ by
    have hshift : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((u + t) • Q) y₀ a) atTop (𝓝 (h y₀)) :=
      (tendsto_exp_absorbingLimitProb hQ hAbs hReach y₀ a).comp
        (tendsto_atTop_add_const_left atTop u tendsto_id)
    have hmul : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((u + t) • Q) y₀ a) atTop
        (𝓝 (∑ z : Y, NormedSpace.exp (u • Q) y₀ z * h z)) := by
      have heq : (fun t : ℝ ↦ NormedSpace.exp ((u + t) • Q) y₀ a) =
          fun t : ℝ ↦ ∑ z : Y, NormedSpace.exp (u • Q) y₀ z * NormedSpace.exp (t • Q) z a :=
        funext fun t ↦ by rw [Matrix.exp_add_smul, Matrix.mul_apply]
      rw [heq]
      exact tendsto_finsetSum univ fun z _ ↦
        (tendsto_exp_absorbingLimitProb hQ hAbs hReach z a).const_mul _
    exact tendsto_nhds_unique hmul hshift
  have hderiv1 : HasDerivAt (fun u : ℝ ↦ ∑ z : Y, NormedSpace.exp (u • Q) y₀ z * h z)
      (∑ z : Y, Q y₀ z * h z) 0 :=
    HasDerivAt.fun_sum fun z (_ : z ∈ univ) ↦
      (Matrix.hasDerivAt_exp_smul_apply_zero Q y₀ z).mul_const (h z)
  have hderiv2 : HasDerivAt (fun u : ℝ ↦ ∑ z : Y, NormedSpace.exp (u • Q) y₀ z * h z) 0 0 := by
    rw [funext hinv]; exact hasDerivAt_const 0 (h y₀)
  simpa [Matrix.mulVec, dotProduct] using hderiv1.unique hderiv2

/-- Asymptotic generator-duality bridge (`\eqref{CorrelationByABS-prob}`, `\eqref{ExptationSS}`):
when $L_X$ is dual to an absorbing sector generator $Q$ via $D$ and $(e^{t L_X})(x_0, \cdot) \to
\pi_X$, stationary expectations of $D(\cdot, y_0)$ under $\pi_X$ equal expectations over the
absorption distribution `absorbingLimitProb Q y₀` supported on `Abs`. -/
theorem stationary_duality_eq_sum_absorbingLimitProb {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {L_X : Matrix X X ℝ} {Q : Matrix Y Y ℝ} {D : Matrix X Y ℝ}
    {π_X : X → ℝ} {Abs : Finset Y} (hDual : IsDualOperator L_X Q D) (x₀ : X) (y₀ : Y)
    (hLimX : ∀ x' : X, Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • L_X) x₀ x') atTop (𝓝 (π_X x')))
    (hQ : Q.IsMarkovGenerator) (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (hReach : ∀ y : Y, ∃ a ∈ Abs, ReachablePosRate Q y a) :
    ∑ x : X, π_X x * D x y₀ = ∑ a ∈ Abs, absorbingLimitProb Q y₀ a * D x₀ a := by
  have hEq := ProbabilityTheory.stationary_expectation_eq_of_tendsto (l := (atTop : Filter ℝ))
    x₀ y₀ (Eventually.of_forall fun t ↦ IsDualOperator_exp_smul hDual t)
    hLimX (fun y' ↦ tendsto_exp_absorbingLimitProb hQ hAbs hReach y₀ y')
  have hlhs : (π_X ᵥ* D) y₀ = ∑ x : X, π_X x * D x y₀ := by simp [Matrix.vecMul, dotProduct]
  have hrhs : (D *ᵥ absorbingLimitProb Q y₀) x₀ =
      ∑ a ∈ Abs, absorbingLimitProb Q y₀ a * D x₀ a := by
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ y : Y, D x₀ y * absorbingLimitProb Q y₀ y
        = ∑ y : Y, absorbingLimitProb Q y₀ y * D x₀ y := sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ a ∈ Abs, absorbingLimitProb Q y₀ a * D x₀ a :=
          (sum_subset (subset_univ Abs) fun y _ hy ↦ by
            rw [absorbingLimitProb_eq_zero_of_notMem hQ hAbs hReach y₀ hy, zero_mul]).symm
  rw [← hlhs, hEq, hrhs]

/-- Specialization of `stationary_duality_eq_sum_absorbingLimitProb` to the unique NESS
`stirringNESS` of the open multispecies stirring process (`\eqref{CorrelationByABS-prob}` and
`\eqref{ExptationSS}`). -/
theorem stirringNESS_duality_eq_sum_absorbingLimitProb {V Y : Type*} [Fintype V] [DecidableEq V]
    [Fintype Y] [DecidableEq Y] {N ν : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    {Q : Matrix Y Y ℝ} {D : Matrix (StirringConfig V N ν) Y ℝ} {Abs : Finset Y}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e)
    (hΓ : ∀ x : V, 0 ≤ Γ x) (hα : ∀ x : V, ∀ A : Fin N, 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀))
    (hDual : IsDualOperator (stirringGeneratorMatrix G ω Γ α) Q D)
    (n₀ : StirringConfig V N ν) (y₀ : Y)
    (hQ : Q.IsMarkovGenerator) (hAbs : ∀ a ∈ Abs, ∀ y : Y, Q a y = 0)
    (hReach : ∀ y : Y, ∃ a ∈ Abs, ReachablePosRate Q y a) :
    ∑ n : StirringConfig V N ν, stirringNESS G ω Γ α n * D n y₀ =
      ∑ a ∈ Abs, absorbingLimitProb Q y₀ a * D n₀ a :=
  stationary_duality_eq_sum_absorbingLimitProb hDual n₀ y₀
    (tendsto_exp_stirringGeneratorMatrix_stirringNESS hG hω hΓ hα hex n₀) hQ hAbs hReach

end Papers.arxiv_2312_15532
