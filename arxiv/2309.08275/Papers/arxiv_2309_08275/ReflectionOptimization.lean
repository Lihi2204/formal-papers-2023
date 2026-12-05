module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Sun, Weidong Mei, Lipeng Zhu, Rui Zhang,
   "User Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network",
   arXiv:2309.08275 (v1), https://arxiv.org/abs/2309.08275v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2309_08275.SystemModel

import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# IRS Reflection Optimization via Semidefinite Relaxation and Successive Refinement

Formalizes Section III-C (Problem (P2), Semidefinite Relaxation (P2-SDR), Phase Quantization,
and Successive Refinement) of Sun, Mei, Zhu, and Zhang (`arXiv:2309.08275v1`), under standard
Lean axioms.

## Main declarations

- **Rank-one Hermitian lifting and factorization**: `reflectionCov`, `isHermitian_reflectionCov`,
  `posSemidef_reflectionCov`, `diag_reflectionCov`, `rank_reflectionCov`, `trace_mul_reflectionCov`,
  `trace_channelCov_mul_reflectionCov`, `exists_unitVec_of_posSemidef_rank_one_diag_one`.
- **Rank-constrained matrix problem (P2)**: `IsP2Feasible`, `isP2Feasible_iff_exists_theta`,
  `IsP2Optimal`, `exists_isP2Optimal`, `p2OptVal`, `p1OptVal_eq_p2OptVal`.
- **Semidefinite relaxation (P2-SDR) and conic SDP embedding**: `sdrFeasibleSet`,
  `convex_sdrFeasibleSet`, `norm_entry_le_one_of_mem_sdrFeasibleSet`, `isCompact_sdrFeasibleSet`,
  `IsSDRFeasible`, `sdrMinPower`, `IsSDROptimal`, `exists_isSDROptimal`, `sdrOptVal`,
  `p2OptVal_le_sdrOptVal`, `isP2Optimal_of_sdrOptimal_rank_one`, `unitDiagSDP`,
  `isPrimalFeasible_unitDiagSDP_iff`, `sdrSliceSDP`,
  `isSDRFeasible_iff_exists_isPrimalFeasible_sdrSliceSDP`.
- **Phase quantization and successive refinement**: `quantizePhase`, `quantizePhase_spec`,
  `quantizePhase_eq_self_of_mem`, `quantizeVector`, `isP1Feasible_quantizeVector`, `refineCoord`,
  `isP1Feasible_refineCoord`, `le_refineCoord`, `refineSweep`, `isP1Feasible_refineSweep`,
  `le_refineSweep`, `refineSweep_eq_self_iff_coordOptimal`,
  `exists_stationary_iterate_refineSweep`, `exists_fixedPoint_iterate_refineSweep`.
- **Benchmark verification**: `benchmarkNetwork_sdrOptVal`.

## Source correspondence

- Section III-C (`IRS Reflection Optimization`, , `arXiv:2309.08275v1`):
  - Rank-one lifting $\boldsymbol{V} = \boldsymbol{v}\boldsymbol{v}^H$: `reflectionCov`,
    `rank_reflectionCov`, `trace_mul_reflectionCov`,
    `exists_unitVec_of_posSemidef_rank_one_diag_one`.
  - Problem (P2): `IsP2Feasible`, `isP2Feasible_iff_exists_theta`,
    `IsP2Optimal`, `exists_isP2Optimal`, `p2OptVal`, `p1OptVal_eq_p2OptVal`.
  - Semidefinite relaxation (P2-SDR): `sdrFeasibleSet`, `convex_sdrFeasibleSet`,
    `isCompact_sdrFeasibleSet`, `IsSDRFeasible`, `sdrMinPower`, `IsSDROptimal`,
    `exists_isSDROptimal`, `sdrOptVal`, `p2OptVal_le_sdrOptVal`,
    `isP2Optimal_of_sdrOptimal_rank_one`, `unitDiagSDP`, `sdrSliceSDP`.
  - Phase quantization and successive refinement: `quantizePhase`, `quantizeVector`,
    `refineCoord`, `refineSweep`, `refineSweep_eq_self_iff_coordOptimal`,
    `exists_stationary_iterate_refineSweep`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_08275

section RankOneCovariance

/-- Lifted rank-one Hermitian reflection covariance matrix
$\boldsymbol{V} = \boldsymbol{v}\boldsymbol{v}^H \in \mathbb{C}^{(N+1) \times (N+1)}$. -/
noncomputable def reflectionCov {N : ℕ} (θ : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec (extReflectionVec θ).ofLp (star (extReflectionVec θ).ofLp)

/-- Definitional unfolding of `reflectionCov`. -/
lemma reflectionCov_def {N : ℕ} (θ : Fin N → ℝ) : reflectionCov θ =
    Matrix.vecMulVec (extReflectionVec θ).ofLp (star (extReflectionVec θ).ofLp) := rfl

/-- Entrywise evaluation of `reflectionCov θ`: $V_{i,j} = v_i v_j^*$. -/
@[simp, grind =]
lemma reflectionCov_apply {N : ℕ} (θ : Fin N → ℝ) (i j : Fin (N + 1)) :
    reflectionCov θ i j = extReflectionVec θ i * star (extReflectionVec θ j) := rfl

/-- The lifted reflection covariance matrix $\boldsymbol{V} = \boldsymbol{v}\boldsymbol{v}^H$
is Hermitian. -/
theorem isHermitian_reflectionCov {N : ℕ} (θ : Fin N → ℝ) : (reflectionCov θ).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

/-- The lifted reflection covariance matrix $\boldsymbol{V} = \boldsymbol{v}\boldsymbol{v}^H$
is positive semidefinite. -/
theorem posSemidef_reflectionCov {N : ℕ} (θ : Fin N → ℝ) : (reflectionCov θ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (extReflectionVec θ).ofLp

/-- Every diagonal entry of `reflectionCov θ` equals $1$. -/
lemma diag_reflectionCov {N : ℕ} (θ : Fin N → ℝ) (i : Fin (N + 1)) :
    reflectionCov θ i i = 1 := by
  rw [reflectionCov_apply, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_extReflectionVec_apply]; norm_num

/-- The lifted reflection covariance matrix $\boldsymbol{V} = \boldsymbol{v}\boldsymbol{v}^H$
has matrix rank equal to $1$. -/
theorem rank_reflectionCov {N : ℕ} (θ : Fin N → ℝ) : (reflectionCov θ).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_
  by_contra! hlt
  have hlin : (reflectionCov θ).mulVecLin = 0 := by
    rw [← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero]; exact Nat.lt_one_iff.mp hlt
  have h00 : (reflectionCov θ).mulVec (Pi.single 0 1) 0 = 0 :=
    congrFun (LinearMap.congr_fun hlin (Pi.single 0 1)) 0
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0] at h00
  · simp at h00
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact False.elim (h (Finset.mem_univ 0))

/-- Trace inner-product identity
$\mathrm{Re}(\mathrm{Tr}(\hat{\boldsymbol{G}} \boldsymbol{V})) =
\mathrm{Re}(\boldsymbol{v}^H \hat{\boldsymbol{G}} \boldsymbol{v})$. -/
theorem trace_mul_reflectionCov {N : ℕ}
    (G_hat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (θ : Fin N → ℝ) :
    ((G_hat * reflectionCov θ).trace).re =
      (star (extReflectionVec θ).ofLp ⬝ᵥ G_hat.mulVec (extReflectionVec θ).ofLp).re := by
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reflectionCov_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Trace-power identity
$\mathrm{Re}(\mathrm{Tr}(\hat{\boldsymbol{h}}\hat{\boldsymbol{h}}^H \boldsymbol{V})) =
p(\boldsymbol{v})$. -/
theorem trace_channelCov_mul_reflectionCov {N : ℕ} (h_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (θ : Fin N → ℝ) :
    ((channelCov h_hat * reflectionCov θ).trace).re = signalPower h_hat (extReflectionVec θ) := by
  rw [trace_mul_reflectionCov, ← signalPower_eq_re_quadForm]

/-- Hermitian Frobenius trace-inner form of `trace_channelCov_mul_reflectionCov`. -/
lemma hermTraceInner_channelCov_reflectionCov {N : ℕ} (h_hat : EuclideanSpace ℂ (Fin (N + 1)))
    (θ : Fin N → ℝ) : Matrix.hermTraceInner (channelCov h_hat) (reflectionCov θ) =
      signalPower h_hat (extReflectionVec θ) := trace_channelCov_mul_reflectionCov h_hat θ

/-- **Rank-One Hermitian PSD Factorization**: every positive semidefinite complex matrix
$\boldsymbol{V} \in \mathbb{C}^{(N+1) \times (N+1)}$ of rank $1$ with unit diagonal entries
factors as $\boldsymbol{V} = \boldsymbol{v}\boldsymbol{v}^H$ with $v_0 = 1$ and $|v_i| = 1$. -/
theorem exists_unitVec_of_posSemidef_rank_one_diag_one {N : ℕ}
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hV : V.PosSemidef) (hrank : V.rank = 1) (hdiag : ∀ i : Fin (N + 1), V i i = 1) :
    ∃ v : EuclideanSpace ℂ (Fin (N + 1)), v 0 = 1 ∧ (∀ i : Fin (N + 1), ‖v i‖ = 1) ∧
      V = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
  obtain ⟨A, hA⟩ := hV.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin 1) (by simp [hrank])
  rw [hA] at hdiag ⊢
  let w : Fin (N + 1) → ℂ := fun i ↦ star (A 0 i)
  have hw0 : star (w 0) * w 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, w, mul_comm] using hdiag 0
  let v : EuclideanSpace ℂ (Fin (N + 1)) := WithLp.toLp 2 fun i ↦ star (w 0) * w i
  have hv_eq : Aᴴ * A = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, v, w, star_mul, star_star]
    have hA0 : A 0 0 * star (A 0 0) = 1 := by simpa [w] using hw0
    calc star (A 0 i) * A 0 j = (A 0 0 * star (A 0 0)) * (star (A 0 i) * A 0 j) := by
          rw [hA0, one_mul]
      _ = (A 0 0 * star (A 0 i)) * (A 0 j * star (A 0 0)) := by ring
  refine ⟨v, hw0, fun i ↦ ?_, hv_eq⟩
  have hii : v i * star (v i) = 1 := by
    have hi := hdiag i; rwa [hv_eq, Matrix.vecMulVec_apply, Pi.star_apply] at hi
  have hnormSq : ‖v i‖ ^ 2 = 1 := by
    have hre : (v i * star (v i)).re = (1 : ℂ).re := by rw [hii]
    rwa [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnormSq)

end RankOneCovariance

section ProblemP2

/-- Feasibility predicate for the rank-constrained matrix reformulation (P2). -/
def IsP2Feasible {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ) : Prop :=
  V.PosSemidef ∧ V.rank = 1 ∧ (∃ θ : Fin N → ℝ, IsP1Feasible α θ ∧ V = reflectionCov θ) ∧
    ∀ k : Fin K, ξ ≤ ((channelCov (h_hat k) * V).trace).re

/-- Exact equivalence between (P2) feasibility of $(\boldsymbol{V}, \xi)$ and discrete phase
feasibility of $\boldsymbol{\theta} \in \Phi_\alpha^N$. -/
theorem isP2Feasible_iff_exists_theta {K N : ℕ}
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ) : IsP2Feasible h_hat α V ξ ↔
      ∃ θ : Fin N → ℝ, IsP1Feasible α θ ∧ V = reflectionCov θ ∧
        ∀ k : Fin K, ξ ≤ signalPower (h_hat k) (extReflectionVec θ) := by
  constructor
  · rintro ⟨_, _, ⟨θ, hθ, rfl⟩, htr⟩
    exact ⟨θ, hθ, rfl, fun k ↦ by simpa [trace_channelCov_mul_reflectionCov] using htr k⟩
  · rintro ⟨θ, hθ, rfl, hpow⟩
    exact ⟨posSemidef_reflectionCov θ, rank_reflectionCov θ, ⟨θ, hθ, rfl⟩,
      fun k ↦ by simpa [trace_channelCov_mul_reflectionCov] using hpow k⟩

/-- Global optimality predicate for the rank-constrained matrix problem (P2). -/
def IsP2Optimal {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ) : Prop :=
  IsP2Feasible h_hat α V ξ ∧ ∀ (V' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ' : ℝ),
    IsP2Feasible h_hat α V' ξ' → ξ' ≤ ξ

/-- Existence of a globally optimal solution $(\boldsymbol{V}_0, \xi_0)$ to problem (P2)
for any $K \ge 1$. -/
theorem exists_isP2Optimal {K N : ℕ} [NeZero K]
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ) :
    ∃ (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ), IsP2Optimal h_hat α V ξ := by
  let minPow : IRSReflection N α → ℝ := fun r ↦
    Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
      signalPower (h_hat k) (extReflectionVec r.phase)
  obtain ⟨r₀, _, hr₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (IRSReflection N α)) minPow Finset.univ_nonempty
  refine ⟨reflectionCov r₀.phase, minPow r₀, ?_, ?_⟩
  · rw [isP2Feasible_iff_exists_theta]
    exact ⟨r₀.phase, r₀.mem_alphabet, rfl, fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)⟩
  · intro V' ξ' hfeas; rw [isP2Feasible_iff_exists_theta] at hfeas
    obtain ⟨θ', hθ', _, hpow⟩ := hfeas
    exact ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ hpow k).trans (hr₀ ⟨θ', hθ'⟩ (Finset.mem_univ _))

/-- Optimal objective value of problem (P2). -/
noncomputable def p2OptVal {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ) : ℝ :=
  sSup {ξ : ℝ | ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, IsP2Feasible h_hat α V ξ}

/-- Definitional unfolding of `p2OptVal`. -/
lemma p2OptVal_def {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ) :
    p2OptVal h_hat α =
      sSup {ξ : ℝ | ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, IsP2Feasible h_hat α V ξ} := rfl

private lemma bddAbove_p2ObjectiveSet {K N : ℕ} [NeZero K]
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ) :
    BddAbove {ξ : ℝ | ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, IsP2Feasible h_hat α V ξ} := by
  obtain ⟨_, ξ₀, _, hmax⟩ := exists_isP2Optimal h_hat α
  exact ⟨ξ₀, by rintro ξ ⟨V, hfeas⟩; exact hmax V ξ hfeas⟩

/-- Every (P2)-feasible pair $(\boldsymbol{V}, \xi)$ satisfies $\xi \le \mathrm{p2OptVal}$
when $K \ge 1$. -/
theorem le_p2OptVal_of_isP2Feasible {K N : ℕ} [NeZero K]
    {h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))} {α : ℕ}
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {ξ : ℝ} (hfeas : IsP2Feasible h_hat α V ξ) :
    ξ ≤ p2OptVal h_hat α := le_csSup (bddAbove_p2ObjectiveSet h_hat α) ⟨V, hfeas⟩

/-- **Exact equivalence of optimal values of (P1) and (P2)**: for exact stacked channels
$\boldsymbol{h}_k$, $\mathrm{p2OptVal}(\boldsymbol{h}, \alpha) =
\mathrm{p1OptVal}(\mathrm{net}, \alpha)$. -/
theorem p1OptVal_eq_p2OptVal {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (α : ℕ) :
    p2OptVal (stackedChannel net) α = p1OptVal net α := by
  obtain ⟨θ₀, hθ₀_feas, hθ₀_max⟩ := exists_isP1Optimal net α
  have hp1_eq : minSignalPower net θ₀ = p1OptVal net α :=
    ((isP1Optimal_iff_minSignalPower_eq_p1OptVal net α θ₀).mp ⟨hθ₀_feas, hθ₀_max⟩).2
  have hfeas₀ : IsP2Feasible (stackedChannel net) α (reflectionCov θ₀) (p1OptVal net α) := by
    rw [isP2Feasible_iff_exists_theta]
    exact ⟨θ₀, hθ₀_feas, rfl, fun k ↦ hp1_eq ▸ minSignalPower_le net θ₀ k⟩
  refine le_antisymm ?_ (le_p2OptVal_of_isP2Feasible hfeas₀)
  refine csSup_le ⟨p1OptVal net α, reflectionCov θ₀, hfeas₀⟩ ?_
  rintro ξ ⟨V, hfeas⟩; rw [isP2Feasible_iff_exists_theta] at hfeas
  obtain ⟨θ, hθ, _, hpow⟩ := hfeas
  exact ((le_minSignalPower_iff net θ).mpr hpow).trans (le_p1OptVal_of_isP1Feasible net hθ)

end ProblemP2

section SemidefiniteRelaxation

/-- Spectrahedron feasible set for the semidefinite relaxation (P2-SDR):
$\mathcal{S}_N = \{\boldsymbol{V} \in \mathbb{C}^{(N+1) \times (N+1)} :
\boldsymbol{V} \succeq \mathbf{0}, \ V_{i,i} = 1 \ \forall i\}$. -/
def sdrFeasibleSet (N : ℕ) : Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :=
  {V | V.PosSemidef ∧ ∀ i : Fin (N + 1), V i i = 1}

/-- Membership characterization for `sdrFeasibleSet N`. -/
@[simp, grind =]
lemma mem_sdrFeasibleSet_iff {N : ℕ} {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} :
    V ∈ sdrFeasibleSet N ↔ V.PosSemidef ∧ ∀ i : Fin (N + 1), V i i = 1 := Iff.rfl

/-- The identity matrix $\boldsymbol{I}_{N+1}$ belongs to `sdrFeasibleSet N`. -/
lemma one_mem_sdrFeasibleSet (N : ℕ) :
    (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) ∈ sdrFeasibleSet N :=
  ⟨Matrix.PosDef.one.posSemidef, fun i ↦ Matrix.one_apply_eq i⟩

/-- The SDR feasible spectrahedron `sdrFeasibleSet N` is convex over $\mathbb{R}$. -/
theorem convex_sdrFeasibleSet (N : ℕ) : Convex ℝ (sdrFeasibleSet N) := by
  intro V₁ hV₁ V₂ hV₂ a b ha hb hab
  refine ⟨(hV₁.1.smul ha).add (hV₂.1.smul hb), fun i ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hV₁.2 i, hV₂.2 i, mul_one]
  exact_mod_cast hab

/-- Every lifted rank-one covariance matrix `reflectionCov θ` belongs to `sdrFeasibleSet N`. -/
lemma reflectionCov_mem_sdrFeasibleSet {N : ℕ} (θ : Fin N → ℝ) :
    reflectionCov θ ∈ sdrFeasibleSet N := ⟨posSemidef_reflectionCov θ, diag_reflectionCov θ⟩

/-- Entrywise modulus bound $|V_{i,j}| \le 1$ for every $\boldsymbol{V} \in \mathcal{S}_N$. -/
theorem norm_entry_le_one_of_mem_sdrFeasibleSet {N : ℕ} {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hV : V ∈ sdrFeasibleSet N) (i j : Fin (N + 1)) : ‖V i j‖ ≤ 1 :=
  hV.1.norm_le_one_of_apply_self_eq_one (hV.2 i) (hV.2 j)

/-- Compactness of the SDR feasible spectrahedron `sdrFeasibleSet N`. -/
theorem isCompact_sdrFeasibleSet (N : ℕ) : IsCompact (sdrFeasibleSet N) := by
  let box : Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :=
    Set.univ.pi fun _ : Fin (N + 1) ↦ Set.univ.pi fun _ : Fin (N + 1) ↦ Metric.closedBall 0 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed (sdrFeasibleSet N) := by
    have heq : sdrFeasibleSet N = {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ | V.PosSemidef} ∩
        ⋂ i : Fin (N + 1), {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ | V i i = 1} := by
      ext V; simp
    rw [heq]; refine isClosed_setOfPred_posSemidef.inter (isClosed_iInter fun i ↦ ?_)
    exact isClosed_singleton.preimage ((continuous_apply i).comp (continuous_apply i))
  refine IsCompact.of_isClosed_subset hbox hclosed fun V hV i _ j _ ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using
    norm_entry_le_one_of_mem_sdrFeasibleSet hV i j

/-- Feasibility predicate for the semidefinite relaxation (P2-SDR). -/
def IsSDRFeasible {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ) : Prop :=
  V ∈ sdrFeasibleSet N ∧ ∀ k : Fin K, ξ ≤ Matrix.hermTraceInner (channelCov (h_hat k)) V

/-- Characterization of `IsSDRFeasible`. -/
@[simp, grind =]
lemma isSDRFeasible_iff {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ) : IsSDRFeasible h_hat V ξ ↔
      V ∈ sdrFeasibleSet N ∧ ∀ k : Fin K, ξ ≤ Matrix.hermTraceInner (channelCov (h_hat k)) V :=
  Iff.rfl

/-- Every (P2)-feasible pair $(\boldsymbol{V}, \xi)$ is (P2-SDR)-feasible. -/
lemma isSDRFeasible_of_isP2Feasible {K N : ℕ} {h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))}
    {α : ℕ} {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {ξ : ℝ}
    (hfeas : IsP2Feasible h_hat α V ξ) : IsSDRFeasible h_hat V ξ := by
  rcases hfeas with ⟨hpsd, _, ⟨θ, _, rfl⟩, htr⟩; exact ⟨⟨hpsd, diag_reflectionCov θ⟩, htr⟩

/-- Minimum user trace-power $\min_{k \in \mathcal{K}} \mathrm{Re}(\mathrm{Tr}(
\hat{\boldsymbol{G}}_k \boldsymbol{V}))$ evaluated at $\boldsymbol{V}$. -/
noncomputable def sdrMinPower {K N : ℕ} [NeZero K]
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
    Matrix.hermTraceInner (channelCov (h_hat k)) V

/-- Definitional unfolding of `sdrMinPower`. -/
lemma sdrMinPower_def {K N : ℕ} [NeZero K] (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : sdrMinPower h_hat V =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
        Matrix.hermTraceInner (channelCov (h_hat k)) V := rfl

/-- Upper bound on `sdrMinPower h_hat V` by each user's trace power. -/
lemma sdrMinPower_le {K N : ℕ} [NeZero K] (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (k : Fin K) :
    sdrMinPower h_hat V ≤ Matrix.hermTraceInner (channelCov (h_hat k)) V :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Lower-bound characterization of `sdrMinPower h_hat V`. -/
lemma le_sdrMinPower_iff {K N : ℕ} [NeZero K] (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {ξ : ℝ} : ξ ≤ sdrMinPower h_hat V ↔
      ∀ k : Fin K, ξ ≤ Matrix.hermTraceInner (channelCov (h_hat k)) V := by
  rw [sdrMinPower_def, Finset.le_inf'_iff]; simp

private lemma isSDRFeasible_iff_le_sdrMinPower {K N : ℕ} [NeZero K]
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ) :
    IsSDRFeasible h_hat V ξ ↔ V ∈ sdrFeasibleSet N ∧ ξ ≤ sdrMinPower h_hat V := by
  rw [isSDRFeasible_iff, le_sdrMinPower_iff]

/-- Nonnegativity of `sdrMinPower h_hat V` whenever $\boldsymbol{V} \succeq \mathbf{0}$. -/
lemma sdrMinPower_nonneg {K N : ℕ} [NeZero K] (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hV : V.PosSemidef) : 0 ≤ sdrMinPower h_hat V :=
  (le_sdrMinPower_iff h_hat V).mpr fun k ↦
    (posSemidef_channelCov (h_hat k)).hermTraceInner_nonneg hV

/-- Evaluation of `sdrMinPower` at a rank-one covariance matrix `reflectionCov θ`. -/
lemma sdrMinPower_reflectionCov {K N : ℕ} [NeZero K]
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (θ : Fin N → ℝ) :
    sdrMinPower h_hat (reflectionCov θ) = Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
      signalPower (h_hat k) (extReflectionVec θ) := by
  simp only [sdrMinPower_def, hermTraceInner_channelCov_reflectionCov]

/-- Continuity of `sdrMinPower h_hat` on the matrix space. -/
theorem continuous_sdrMinPower {K N : ℕ} [NeZero K]
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) : Continuous (sdrMinPower h_hat) := by
  have hterm : ∀ k : Fin K, Continuous fun V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
      Matrix.hermTraceInner (channelCov (h_hat k)) V := fun k ↦ by
    have hexpr : (fun V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
        Matrix.hermTraceInner (channelCov (h_hat k)) V) = fun V ↦
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), channelCov (h_hat k) i j * V j i).re := by
      ext V; simp [Matrix.hermTraceInner_def, Matrix.trace, Matrix.mul_apply]
    rw [hexpr]; fun_prop
  have hfin : ∀ (s : Finset (Fin K)) (hs : s.Nonempty),
      Continuous fun V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
        s.inf' hs fun k ↦ Matrix.hermTraceInner (channelCov (h_hat k)) V := by
    intro s hs; induction s using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | @insert a t _ ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hterm a
      · have hcongr : (fun V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
            (insert a t).inf' hs fun k ↦ Matrix.hermTraceInner (channelCov (h_hat k)) V) =
            fun V ↦ min (Matrix.hermTraceInner (channelCov (h_hat a)) V)
              (t.inf' ht fun k ↦ Matrix.hermTraceInner (channelCov (h_hat k)) V) := by
          ext V; exact Finset.inf'_insert ht _
        rw [hcongr]; exact (hterm a).min (ih ht)
  exact hfin Finset.univ Finset.univ_nonempty

/-- Global optimality predicate for the semidefinite relaxation (P2-SDR). -/
def IsSDROptimal {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ) : Prop :=
  IsSDRFeasible h_hat V ξ ∧ ∀ (V' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ' : ℝ),
    IsSDRFeasible h_hat V' ξ' → ξ' ≤ ξ

/-- **Attainment of the SDR optimum**: for any $K \ge 1$ and $N \ge 0$, there exists an optimal
pair $(\boldsymbol{V}_0, \xi_0)$ for (P2-SDR) on $\mathcal{S}_N$. -/
theorem exists_isSDROptimal {K N : ℕ} [NeZero K]
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) :
    ∃ (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ), IsSDROptimal h_hat V ξ := by
  obtain ⟨V₀, hV₀_mem, hV₀_max⟩ := (isCompact_sdrFeasibleSet N).exists_isMaxOn
    ⟨1, one_mem_sdrFeasibleSet N⟩ (continuous_sdrMinPower h_hat).continuousOn
  refine ⟨V₀, sdrMinPower h_hat V₀,
    (isSDRFeasible_iff_le_sdrMinPower h_hat V₀ _).mpr ⟨hV₀_mem, le_rfl⟩, fun V' ξ' hfeas ↦ ?_⟩
  rw [isSDRFeasible_iff_le_sdrMinPower] at hfeas; exact hfeas.2.trans (hV₀_max hfeas.1)

/-- Optimal objective value of the semidefinite relaxation (P2-SDR). -/
noncomputable def sdrOptVal {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) : ℝ :=
  sSup {ξ : ℝ | ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, IsSDRFeasible h_hat V ξ}

/-- Definitional unfolding of `sdrOptVal`. -/
lemma sdrOptVal_def {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) : sdrOptVal h_hat =
    sSup {ξ : ℝ | ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, IsSDRFeasible h_hat V ξ} := rfl

private lemma bddAbove_sdrObjectiveSet {K N : ℕ} [NeZero K]
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) :
    BddAbove {ξ : ℝ | ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, IsSDRFeasible h_hat V ξ} := by
  obtain ⟨_, ξ₀, _, hmax⟩ := exists_isSDROptimal h_hat
  exact ⟨ξ₀, by rintro ξ ⟨V, hfeas⟩; exact hmax V ξ hfeas⟩

/-- Every SDR-feasible pair $(\boldsymbol{V}, \xi)$ satisfies $\xi \le \mathrm{sdrOptVal}$
when $K \ge 1$. -/
theorem le_sdrOptVal_of_isSDRFeasible {K N : ℕ} [NeZero K]
    {h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))} {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    {ξ : ℝ} (hfeas : IsSDRFeasible h_hat V ξ) : ξ ≤ sdrOptVal h_hat :=
  le_csSup (bddAbove_sdrObjectiveSet h_hat) ⟨V, hfeas⟩

/-- Any SDR-optimal pair $(\boldsymbol{V}_0, \xi_0)$ attains $\xi_0 = \mathrm{sdrOptVal}$. -/
theorem eq_sdrOptVal_of_isSDROptimal {K N : ℕ} {h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))}
    {V₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {ξ₀ : ℝ}
    (hopt : IsSDROptimal h_hat V₀ ξ₀) : ξ₀ = sdrOptVal h_hat := by
  have hbdd :
      BddAbove {ξ : ℝ | ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ, IsSDRFeasible h_hat V ξ} :=
    ⟨ξ₀, by rintro ξ ⟨V, hfeas⟩; exact hopt.2 V ξ hfeas⟩
  exact le_antisymm (le_csSup hbdd ⟨V₀, hopt.1⟩)
    (csSup_le ⟨ξ₀, V₀, hopt.1⟩ (by rintro ξ ⟨V, hfeas⟩; exact hopt.2 V ξ hfeas))

/-- **SDR Upper Bound Theorem**: $\mathrm{p2OptVal}(\hat{\boldsymbol{h}}, \alpha) \le
\mathrm{sdrOptVal}(\hat{\boldsymbol{h}})$. -/
theorem p2OptVal_le_sdrOptVal {K N : ℕ}
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ) :
    p2OptVal h_hat α ≤ sdrOptVal h_hat := by
  let θ₀ : Fin N → ℝ := fun _ ↦ 2 * Real.pi
  by_cases hK : K = 0
  · subst hK
    have hp2 : {ξ : ℝ | ∃ V, IsP2Feasible h_hat α V ξ} = Set.univ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨reflectionCov θ₀, (isP2Feasible_iff_exists_theta h_hat α _ _).mpr
        ⟨θ₀, isP1Feasible_const_two_pi N α, rfl, fun k ↦ Fin.elim0 k⟩⟩
    have hsdr : {ξ : ℝ | ∃ V, IsSDRFeasible h_hat V ξ} = Set.univ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨1, one_mem_sdrFeasibleSet N, fun k ↦ Fin.elim0 k⟩
    rw [p2OptVal_def, sdrOptVal_def, hp2, hsdr]
  · have : NeZero K := ⟨hK⟩
    let ξ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
      signalPower (h_hat k) (extReflectionVec θ₀)
    have hne : {ξ : ℝ | ∃ V, IsP2Feasible h_hat α V ξ}.Nonempty :=
      ⟨ξ₀, reflectionCov θ₀, (isP2Feasible_iff_exists_theta h_hat α _ _).mpr
        ⟨θ₀, isP1Feasible_const_two_pi N α, rfl, fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)⟩⟩
    refine csSup_le_csSup (bddAbove_sdrObjectiveSet h_hat) hne ?_
    rintro ξ ⟨V, hfeas⟩; exact ⟨V, isSDRFeasible_of_isP2Feasible hfeas⟩

/-- **Rank-One SDR Optimality Certificate**: if an SDR-optimal matrix $\boldsymbol{V}_0$ has
rank $1$ and its unit-modulus rank-one factor $\boldsymbol{v}$ ($v_0 = 1$) has discrete phases
in $\Phi_\alpha$, then $(\boldsymbol{V}_0, \mathrm{sdrOptVal})$ is optimal for (P2). -/
theorem isP2Optimal_of_sdrOptimal_rank_one {K N : ℕ}
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ)
    (V₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hopt : IsSDROptimal h_hat V₀ (sdrOptVal h_hat)) (hrank : V₀.rank = 1)
    (hphase : ∀ v : EuclideanSpace ℂ (Fin (N + 1)), v 0 = 1 →
      V₀ = Matrix.vecMulVec v.ofLp (star v.ofLp) →
      ∀ i : Fin N, ∃ θ ∈ phaseAlphabet α, v i.succ = Complex.exp (-(θ : ℂ) * Complex.I)) :
    IsP2Optimal h_hat α V₀ (sdrOptVal h_hat) := by
  obtain ⟨v, hv0, _, hVeq⟩ :=
    exists_unitVec_of_posSemidef_rank_one_diag_one hopt.1.1.1 hrank hopt.1.1.2
  choose θ hθ_mem hθ_eq using hphase v hv0 hVeq
  have hv_ext : v = extReflectionVec θ := by
    ext i; exact Fin.cases (by simpa using hv0) (fun j ↦ by simpa using hθ_eq j) i
  have hV_cov : V₀ = reflectionCov θ := by rw [hVeq, hv_ext, reflectionCov_def]
  exact ⟨⟨hopt.1.1.1, hrank, ⟨θ, hθ_mem, hV_cov⟩, hopt.1.2⟩,
    fun V' ξ' hfeas' ↦ hopt.2 V' ξ' (isSDRFeasible_of_isP2Feasible hfeas')⟩

private lemma isHermitian_single_diag {n : Type*} [DecidableEq n] (i : n) {c : ℂ}
    (hc : star c = c) : (Matrix.single i i c).IsHermitian := by
  ext r c'; simp only [Matrix.conjTranspose_apply, Matrix.single_apply, ← starRingEnd_apply]
  split_ifs with h1 h2 h2
  · exact hc
  · exact False.elim (h2 ⟨h1.2, h1.1⟩)
  · exact False.elim (h1 ⟨h2.2, h2.1⟩)
  · exact star_zero _

private lemma isHermitian_fromBlocks_diag {m n : Type*} (A : Matrix m m ℂ) (D : Matrix n n ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
  ext (i | k) (j | l)
  · exact congrFun (congrFun hA i) j
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · exact congrFun (congrFun hD k) l

/-- Canonical `HermitianSDP` encoding of the unit-diagonal spectrahedron `sdrFeasibleSet N`
with linear cost matrix $C \in \mathbb{C}^{(N+1) \times (N+1)}$. -/
def unitDiagSDP (N : ℕ) (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    HermitianSDP (Fin (N + 1)) (Fin (N + 1)) where
  cost := C; constraint := fun i ↦ Matrix.single i i (1 : ℂ); rhs := fun _ ↦ 1

/-- Hermiticity of `unitDiagSDP N C` whenever the cost matrix $C$ is Hermitian. -/
lemma isHermitian_unitDiagSDP {N : ℕ} {C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hC : C.IsHermitian) : (unitDiagSDP N C).IsHermitian :=
  ⟨hC, fun i ↦ isHermitian_single_diag i (by simp)⟩

private lemma hermTraceInner_single_one {n : Type*} [Fintype n] [DecidableEq n] (i : n)
    (V : Matrix n n ℂ) : Matrix.hermTraceInner (Matrix.single i i (1 : ℂ)) V = (V i i).re := by
  rw [Matrix.hermTraceInner_def, Matrix.trace]; simp only [Matrix.diag_apply]
  rw [Finset.sum_eq_single i (fun r _ hri ↦ Matrix.single_mul_apply_of_ne (1 : ℂ) i i r r hri V)
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Matrix.single_mul_apply_same, one_mul]

/-- Exact equivalence between `HermitianSDP.IsPrimalFeasible` for `unitDiagSDP N C` and
membership in `sdrFeasibleSet N`. -/
theorem isPrimalFeasible_unitDiagSDP_iff {N : ℕ}
    (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (unitDiagSDP N C).IsPrimalFeasible V ↔ V ∈ sdrFeasibleSet N := by
  rw [HermitianSDP.isPrimalFeasible_iff, mem_sdrFeasibleSet_iff]
  refine and_congr_right fun hpsd ↦ forall_congr' fun i ↦ ?_
  simp only [unitDiagSDP, hermTraceInner_single_one]
  have him : (V i i).im = 0 := Complex.conj_eq_iff_im.mp (by
    rw [starRingEnd_apply]; exact congrFun (congrFun hpsd.isHermitian i) i)
  exact ⟨fun hre ↦ Complex.ext hre him, fun hii ↦ by rw [hii, Complex.one_re]⟩

/-- Epigraph slack-variable `HermitianSDP` representation of the SDR feasibility system at
target threshold $\xi \in \mathbb{R}$. -/
def sdrSliceSDP {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (ξ : ℝ) :
    HermitianSDP (Fin (N + 1) ⊕ Fin K) (Fin (N + 1) ⊕ Fin K) where
  cost := 0
  constraint := Sum.elim
    (fun i : Fin (N + 1) ↦ Matrix.fromBlocks (Matrix.single i i (1 : ℂ)) 0 0 0)
    (fun k : Fin K ↦ Matrix.fromBlocks (channelCov (h_hat k)) 0 0 (Matrix.single k k (-1 : ℂ)))
  rhs := Sum.elim (fun _ ↦ 1) (fun _ ↦ ξ)

/-- Hermiticity of `sdrSliceSDP h_hat ξ`. -/
lemma isHermitian_sdrSliceSDP {K N : ℕ} (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (ξ : ℝ) : (sdrSliceSDP h_hat ξ).IsHermitian := by
  refine ⟨Matrix.isHermitian_zero, ?_⟩
  rintro (i | k)
  · exact isHermitian_fromBlocks_diag _ _ (isHermitian_single_diag i (by simp))
      Matrix.isHermitian_zero
  · exact isHermitian_fromBlocks_diag _ _ (isHermitian_channelCov (h_hat k))
      (isHermitian_single_diag k (by simp))

private lemma hermTraceInner_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) (X : Matrix (m ⊕ n) (m ⊕ n) ℂ) :
    Matrix.hermTraceInner (Matrix.fromBlocks P 0 0 Q) X =
      Matrix.hermTraceInner P (X.submatrix Sum.inl Sum.inl) +
        Matrix.hermTraceInner Q (X.submatrix Sum.inr Sum.inr) := by
  have hX : X = Matrix.fromBlocks (X.submatrix Sum.inl Sum.inl) (X.submatrix Sum.inl Sum.inr)
      (X.submatrix Sum.inr Sum.inl) (X.submatrix Sum.inr Sum.inr) := by
    ext (i | k) (j | l) <;> rfl
  conv_lhs => rw [hX]
  rw [Matrix.hermTraceInner_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.zero_mul,
    add_zero, zero_add, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Complex.add_re, Matrix.hermTraceInner_def]

private lemma hermTraceInner_single_neg_one {n : Type*} [Fintype n] [DecidableEq n] (k : n)
    (W : Matrix n n ℂ) : Matrix.hermTraceInner (Matrix.single k k (-1 : ℂ)) W = -(W k k).re := by
  rw [show Matrix.single k k (-1 : ℂ) = (-1 : ℝ) • Matrix.single k k (1 : ℂ) from by
    rw [Matrix.smul_single, Complex.real_smul]; simp, Matrix.hermTraceInner_smul_left,
    hermTraceInner_single_one]; ring

private lemma posSemidef_fromBlocks_diagonal {m n : Type*} [Finite m] [Finite n] [DecidableEq n]
    {V : Matrix m m ℂ} (hV : V.PosSemidef) {s : n → ℝ} (hs : ∀ k, 0 ≤ s k) :
    (Matrix.fromBlocks V 0 0 (Matrix.diagonal fun k ↦ (s k : ℂ))).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  let D : Matrix n n ℂ := Matrix.diagonal fun k ↦ (s k : ℂ)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_fromBlocks_diag V D hV.isHermitian
      (Matrix.isHermitian_diagonal_of_self_adjoint _
        (funext fun k ↦ by simp [Complex.conj_ofReal]))) fun z ↦ ?_
  have hquad : star z ⬝ᵥ (Matrix.fromBlocks V 0 0 D) *ᵥ z =
      star (fun i ↦ z (Sum.inl i)) ⬝ᵥ V *ᵥ (fun i ↦ z (Sum.inl i)) +
        ∑ k : n, (s k : ℂ) * (star (z (Sum.inr k)) * z (Sum.inr k)) := by
    simp only [D, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp only [Matrix.diagonal_apply_eq]; ring
    · intro l _ hlk; simp [hlk.symm]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hquad]; refine add_nonneg (hV.dotProduct_mulVec_nonneg _) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (Complex.zero_le_real.mpr (hs k)) (by
    rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj]
    exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _))

/-- Equivalence between `IsSDRFeasible h_hat V ξ` and `HermitianSDP.IsPrimalFeasible` for
`sdrSliceSDP h_hat ξ`. -/
theorem isSDRFeasible_iff_exists_isPrimalFeasible_sdrSliceSDP {K N : ℕ}
    (h_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1)))
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (ξ : ℝ) : IsSDRFeasible h_hat V ξ ↔
      ∃ X : Matrix (Fin (N + 1) ⊕ Fin K) (Fin (N + 1) ⊕ Fin K) ℂ,
        (sdrSliceSDP h_hat ξ).IsPrimalFeasible X ∧ X.submatrix Sum.inl Sum.inl = V := by
  constructor
  · rintro ⟨hV, htr⟩
    let s : Fin K → ℝ := fun k ↦ Matrix.hermTraceInner (channelCov (h_hat k)) V - ξ
    let X := Matrix.fromBlocks V 0 0 (Matrix.diagonal fun k ↦ (s k : ℂ))
    have hsub1 : X.submatrix Sum.inl Sum.inl = V := rfl
    have hsub2 : X.submatrix Sum.inr Sum.inr = Matrix.diagonal fun k ↦ (s k : ℂ) := rfl
    refine ⟨X, ⟨posSemidef_fromBlocks_diagonal hV.1 fun k ↦ sub_nonneg.mpr (htr k), ?_⟩, hsub1⟩
    rintro (i | k)
    · simp only [sdrSliceSDP, Sum.elim_inl]
      rw [hermTraceInner_fromBlocks_diag, hermTraceInner_single_one,
        Matrix.hermTraceInner_zero_left, add_zero, hsub1, hV.2 i, Complex.one_re]
    · simp only [sdrSliceSDP, Sum.elim_inr]
      rw [hermTraceInner_fromBlocks_diag, hsub1, hsub2, hermTraceInner_single_neg_one,
        Matrix.diagonal_apply_eq, Complex.ofReal_re]
      simp only [s]; ring
  · rintro ⟨X, ⟨hXpsd, hXcon⟩, rfl⟩
    refine ⟨⟨hXpsd.submatrix Sum.inl, fun i ↦ ?_⟩, fun k ↦ ?_⟩
    · have hi := hXcon (Sum.inl i); simp only [sdrSliceSDP, Sum.elim_inl] at hi
      rw [hermTraceInner_fromBlocks_diag, hermTraceInner_single_one,
        Matrix.hermTraceInner_zero_left, add_zero] at hi
      have him : ((X.submatrix Sum.inl Sum.inl) i i).im = 0 := Complex.conj_eq_iff_im.mp (by
        rw [starRingEnd_apply]; exact congrFun (congrFun hXpsd.isHermitian (Sum.inl i)) (Sum.inl i))
      exact Complex.ext hi him
    · have hk := hXcon (Sum.inr k); simp only [sdrSliceSDP, Sum.elim_inr] at hk
      rw [hermTraceInner_fromBlocks_diag, hermTraceInner_single_neg_one] at hk
      have hnonneg : 0 ≤ (X (Sum.inr k) (Sum.inr k)).re :=
        (RCLike.nonneg_iff.mp (hXpsd.diag_nonneg (i := Sum.inr k))).1
      simp only [Matrix.submatrix_apply] at hk; linarith

end SemidefiniteRelaxation

section PhaseQuantizationAndSuccessiveRefinement

/-- Nearest-point $\alpha$-bit discrete phase quantization of $z \in \mathbb{C}$ onto
$\Phi_\alpha$, minimizing $|z - e^{j\psi}|^2$ over $\psi \in \Phi_\alpha$. -/
noncomputable def quantizePhase (α : ℕ) (z : ℂ) : ℝ :=
  Classical.choose ((phaseAlphabet α).exists_min_image
    (fun ψ : ℝ ↦ ‖z - Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ 2) (phaseAlphabet_nonempty α))

/-- The quantized phase `quantizePhase α z` always belongs to $\Phi_\alpha$. -/
lemma quantizePhase_mem_phaseAlphabet (α : ℕ) (z : ℂ) : quantizePhase α z ∈ phaseAlphabet α :=
  (Classical.choose_spec ((phaseAlphabet α).exists_min_image
    (fun ψ : ℝ ↦ ‖z - Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ 2) (phaseAlphabet_nonempty α))).1

/-- Nearest-point optimality of `quantizePhase α z` over $\Phi_\alpha$. -/
theorem quantizePhase_spec (α : ℕ) (z : ℂ) {ψ : ℝ} (hψ : ψ ∈ phaseAlphabet α) :
    ‖z - Complex.exp ((quantizePhase α z : ℂ) * Complex.I)‖ ^ 2 ≤
      ‖z - Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ 2 :=
  (Classical.choose_spec ((phaseAlphabet α).exists_min_image
    (fun ψ' : ℝ ↦ ‖z - Complex.exp ((ψ' : ℂ) * Complex.I)‖ ^ 2)
    (phaseAlphabet_nonempty α))).2 ψ hψ

/-- Idempotence of `quantizePhase` on unit-modulus exponentials of discrete phases
$\theta \in \Phi_\alpha$. -/
theorem quantizePhase_eq_self_of_mem {α : ℕ} {θ : ℝ} (hθ : θ ∈ phaseAlphabet α) :
    quantizePhase α (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hle : ‖z - Complex.exp ((quantizePhase α z : ℂ) * Complex.I)‖ ^ 2 ≤ 0 := by
    have hs := quantizePhase_spec α z hθ; simpa [z] using hs
  have hexp : Complex.exp ((quantizePhase α z : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))).symm
  have hvec : extReflectionVec (fun _ : Fin 1 ↦ quantizePhase α z) =
      extReflectionVec (fun _ : Fin 1 ↦ θ) := by
    ext i; refine Fin.cases rfl (fun j ↦ ?_) i
    simp only [extReflectionVec_succ]; simpa [← Complex.exp_conj] using congrArg star hexp
  exact congrFun (extReflectionVec_injective_on_phaseAlphabet
    (fun _ : Fin 1 ↦ quantizePhase_mem_phaseAlphabet α z) (fun _ : Fin 1 ↦ hθ) hvec) 0

/-- Elementwise $\alpha$-bit discrete phase quantization of $\boldsymbol{v} \in \mathbb{C}^N$. -/
noncomputable def quantizeVector {N : ℕ} (α : ℕ) (v : Fin N → ℂ) : Fin N → ℝ :=
  fun i ↦ quantizePhase α (v i)

/-- Coordinate evaluation of `quantizeVector`. -/
@[simp, grind =]
lemma quantizeVector_apply {N : ℕ} (α : ℕ) (v : Fin N → ℂ) (i : Fin N) :
    quantizeVector α v i = quantizePhase α (v i) := rfl

/-- Every quantized phase vector `quantizeVector α v` is (P1)-feasible. -/
lemma isP1Feasible_quantizeVector {N : ℕ} (α : ℕ) (v : Fin N → ℂ) :
    IsP1Feasible α (quantizeVector α v) := fun i ↦ quantizePhase_mem_phaseAlphabet α (v i)

/-- Single-coordinate successive refinement step for objective $f : \mathbb{R}^N \to \mathbb{R}$
at element $i \in \mathrm{Fin}\,N$, keeping $\theta_i$ unchanged when already coordinate-optimal
in $\Phi_\alpha$ and otherwise updating $\theta_i$ to a maximizer in $\Phi_\alpha$. -/
noncomputable def refineCoord {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ)
    (i : Fin N) : Fin N → ℝ :=
  if θ i ∈ phaseAlphabet α ∧ ∀ ψ ∈ phaseAlphabet α, f (Function.update θ i ψ) ≤ f θ then θ
  else Function.update θ i (Classical.choose ((phaseAlphabet α).exists_max_image
    (fun ψ : ℝ ↦ f (Function.update θ i ψ)) (phaseAlphabet_nonempty α)))

/-- Definitional unfolding of `refineCoord`. -/
lemma refineCoord_def {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ) (i : Fin N) :
    refineCoord f α θ i =
      if θ i ∈ phaseAlphabet α ∧ ∀ ψ ∈ phaseAlphabet α, f (Function.update θ i ψ) ≤ f θ then θ
      else Function.update θ i (Classical.choose ((phaseAlphabet α).exists_max_image
        (fun ψ : ℝ ↦ f (Function.update θ i ψ)) (phaseAlphabet_nonempty α))) := rfl

private lemma refineCoord_apply_mem_phaseAlphabet {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ)
    (θ : Fin N → ℝ) (i : Fin N) : refineCoord f α θ i i ∈ phaseAlphabet α := by
  rw [refineCoord_def]; split_ifs with h
  · exact h.1
  · simp only [Function.update_self]
    exact (Classical.choose_spec ((phaseAlphabet α).exists_max_image
      (fun ψ : ℝ ↦ f (Function.update θ i ψ)) (phaseAlphabet_nonempty α))).1

private lemma refineCoord_apply_of_ne {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ)
    {i j : Fin N} (hij : j ≠ i) : refineCoord f α θ i j = θ j := by
  rw [refineCoord_def]; split_ifs
  · rfl
  · exact Function.update_of_ne hij _ θ

/-- Coordinate refinement preserves discrete feasibility `IsP1Feasible α`. -/
lemma isP1Feasible_refineCoord {N : ℕ} (f : (Fin N → ℝ) → ℝ) {α : ℕ} {θ : Fin N → ℝ}
    (hθ : IsP1Feasible α θ) (i : Fin N) : IsP1Feasible α (refineCoord f α θ i) := by
  intro j; by_cases hji : j = i
  · subst hji; exact refineCoord_apply_mem_phaseAlphabet f α θ j
  · rw [refineCoord_apply_of_ne f α θ hji]; exact hθ j

/-- Monotonicity of a single coordinate refinement step whenever $\theta_i \in \Phi_\alpha$. -/
theorem le_refineCoord {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) {θ : Fin N → ℝ} {i : Fin N}
    (hθi : θ i ∈ phaseAlphabet α) : f θ ≤ f (refineCoord f α θ i) := by
  rw [refineCoord_def]; split_ifs
  · exact le_rfl
  · have hmax := (Classical.choose_spec ((phaseAlphabet α).exists_max_image
      (fun ψ : ℝ ↦ f (Function.update θ i ψ)) (phaseAlphabet_nonempty α))).2 (θ i) hθi
    simpa [Function.update_eq_self] using hmax

private lemma refineCoord_eq_self_of_eq {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ)
    {θ : Fin N → ℝ} {i : Fin N} (hθi : θ i ∈ phaseAlphabet α)
    (heq : f (refineCoord f α θ i) = f θ) : refineCoord f α θ i = θ := by
  by_contra hne
  have hnot : ¬(θ i ∈ phaseAlphabet α ∧
      ∀ ψ ∈ phaseAlphabet α, f (Function.update θ i ψ) ≤ f θ) :=
    fun h ↦ hne (by rw [refineCoord_def, ite_eq_left h])
  obtain ⟨ψ₀, hψ₀, hlt⟩ : ∃ ψ ∈ phaseAlphabet α, f θ < f (Function.update θ i ψ) := by
    by_contra! hall; exact hnot ⟨hθi, hall⟩
  have hmax : f (Function.update θ i ψ₀) ≤ f (refineCoord f α θ i) := by
    rw [refineCoord_def, ite_eq_right hnot]
    exact (Classical.choose_spec ((phaseAlphabet α).exists_max_image
      (fun ψ : ℝ ↦ f (Function.update θ i ψ)) (phaseAlphabet_nonempty α))).2 ψ₀ hψ₀
  linarith

/-- One full successive refinement sweep updating coordinates $0, 1, \dots, N - 1$ sequentially
over $\Phi_\alpha$. -/
noncomputable def refineSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ) :
    Fin N → ℝ := Fin.foldl N (fun acc i ↦ refineCoord f α acc i) θ

/-- Definitional unfolding of `refineSweep`. -/
lemma refineSweep_def {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ) :
    refineSweep f α θ = Fin.foldl N (fun acc i ↦ refineCoord f α acc i) θ := rfl

private noncomputable def partialSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ)
    (θ : Fin N → ℝ) : (m : ℕ) → m ≤ N → (Fin N → ℝ)
  | 0, _ => θ
  | m + 1, hm => refineCoord f α (partialSweep f α θ m (Nat.le_of_succ_le hm)) ⟨m, hm⟩

private lemma partialSweep_eq_foldl {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N), partialSweep f α θ m hm =
      Fin.foldl m (fun acc (i : Fin m) ↦ refineCoord f α acc ⟨i.1, lt_of_lt_of_le i.2 hm⟩) θ
  | 0, _ => rfl
  | m + 1, hm => by
    rw [partialSweep, Fin.foldl_succ_last, partialSweep_eq_foldl f α θ m (Nat.le_of_succ_le hm)]
    rfl

private lemma partialSweep_eq_refineSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ) :
    partialSweep f α θ N le_rfl = refineSweep f α θ := by
  rw [partialSweep_eq_foldl, refineSweep_def]

private lemma partialSweep_mem_of_lt {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N) (j : Fin N), j.1 < m → partialSweep f α θ m hm j ∈ phaseAlphabet α
  | 0, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | m + 1, hm, j, hj => by
    rw [partialSweep]; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · rw [refineCoord_apply_of_ne f α _ (fun h ↦ Nat.ne_of_lt hjlt (congrArg Fin.val h))]
      exact partialSweep_mem_of_lt f α θ m (Nat.le_of_succ_le hm) j hjlt
    · obtain rfl : j = ⟨m, hm⟩ := Fin.ext hjeq
      exact refineCoord_apply_mem_phaseAlphabet f α _ ⟨m, hm⟩

private lemma isP1Feasible_partialSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) {α : ℕ} {θ : Fin N → ℝ}
    (hθ : IsP1Feasible α θ) : ∀ (m : ℕ) (hm : m ≤ N), IsP1Feasible α (partialSweep f α θ m hm)
  | 0, _ => hθ
  | m + 1, hm =>
    isP1Feasible_refineCoord f (isP1Feasible_partialSweep f hθ m (Nat.le_of_succ_le hm)) ⟨m, hm⟩

private lemma partialSweep_mono {N : ℕ} (f : (Fin N → ℝ) → ℝ) {α : ℕ} {θ : Fin N → ℝ}
    (hθ : IsP1Feasible α θ) : ∀ {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N), a ≤ b →
      f (partialSweep f α θ a ha) ≤ f (partialSweep f α θ b hb)
  | a, 0, ha, hb, hab => by obtain rfl : a = 0 := Nat.le_zero.mp hab; exact le_rfl
  | a, b + 1, ha, hb, hab => by
    rcases Nat.le_succ_iff.mp hab with hle | rfl
    · have hle1 := partialSweep_mono f hθ ha (Nat.le_of_succ_le hb) hle
      have hfeas_b := isP1Feasible_partialSweep f hθ b (Nat.le_of_succ_le hb)
      rw [partialSweep]; exact hle1.trans (le_refineCoord f α (hfeas_b ⟨b, hb⟩))
    · exact le_rfl

/-- Every full successive refinement sweep produces a (P1)-feasible phase vector. -/
theorem isP1Feasible_refineSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ) :
    IsP1Feasible α (refineSweep f α θ) := by
  intro j; rw [← partialSweep_eq_refineSweep]
  exact partialSweep_mem_of_lt f α θ N le_rfl j j.isLt

/-- Monotonicity of a full successive refinement sweep on any (P1)-feasible configuration. -/
theorem le_refineSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) {α : ℕ} {θ : Fin N → ℝ}
    (hθ : IsP1Feasible α θ) : f θ ≤ f (refineSweep f α θ) := by
  rw [← partialSweep_eq_refineSweep]
  exact partialSweep_mono f hθ (Nat.zero_le N) le_rfl (Nat.zero_le N)

private lemma partialSweep_apply_of_lt {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ) (θ : Fin N → ℝ)
    {i : Fin N} : ∀ (k : ℕ) (hk : k ≤ N), i.1 < k →
      partialSweep f α θ k hk i = partialSweep f α θ (i.1 + 1) i.isLt i
  | 0, _, hik => False.elim (Nat.not_lt_zero _ hik)
  | k + 1, hk, hik => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
    · rw [partialSweep, refineCoord_apply_of_ne f α _ (fun h ↦ by
        have : i.1 = k := congrArg Fin.val h; omega)]
      exact partialSweep_apply_of_lt f α θ k (Nat.le_of_succ_le hk) hlt
    · have hval : k + 1 = i.1 + 1 := by omega
      have hsub : (⟨k + 1, hk⟩ : {m // m ≤ N}) = ⟨i.1 + 1, i.isLt⟩ := Subtype.ext hval
      cases hsub; rfl

/-- **Fixed-point characterization of successive refinement**: on any (P1)-feasible configuration
$\boldsymbol{\theta}$, $\boldsymbol{\theta}$ is a fixed point of `refineSweep f α` if and only
if $\boldsymbol{\theta}$ is coordinate-wise optimal over $\Phi_\alpha$. -/
theorem refineSweep_eq_self_iff_coordOptimal {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ)
    (θ : Fin N → ℝ) (hθ : IsP1Feasible α θ) : refineSweep f α θ = θ ↔
      ∀ (i : Fin N) (ψ : ℝ), ψ ∈ phaseAlphabet α → f (Function.update θ i ψ) ≤ f θ := by
  constructor
  · intro hfix
    have hstep : ∀ (m : ℕ) (hm : m ≤ N), partialSweep f α θ m hm = θ := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm; have hprev := ih (Nat.le_of_succ_le hm); let i : Fin N := ⟨m, hm⟩
        have hi_after : partialSweep f α θ (m + 1) hm i = θ i := by
          have h1 := partialSweep_apply_of_lt (i := i) f α θ N le_rfl i.isLt
          rw [partialSweep_eq_refineSweep, hfix] at h1; exact h1.symm
        ext j; by_cases hji : j = i
        · subst hji; exact hi_after
        · simpa [partialSweep, hprev] using refineCoord_apply_of_ne f α θ hji
    intro i ψ hψ
    have hci : refineCoord f α θ i = θ := by
      have hs := hstep (i.1 + 1) i.isLt
      rw [partialSweep, hstep i.1 (Nat.le_of_succ_le i.isLt)] at hs; exact hs
    by_cases hcond : θ i ∈ phaseAlphabet α ∧
        ∀ ψ' ∈ phaseAlphabet α, f (Function.update θ i ψ') ≤ f θ
    · exact hcond.2 ψ hψ
    · have hmax := (Classical.choose_spec ((phaseAlphabet α).exists_max_image
        (fun ψ' : ℝ ↦ f (Function.update θ i ψ')) (phaseAlphabet_nonempty α))).2 ψ hψ
      rw [refineCoord_def, ite_eq_right hcond] at hci; rwa [hci] at hmax
  · intro hopt
    have hind : ∀ (m : ℕ) (hm : m ≤ N), partialSweep f α θ m hm = θ := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm; rw [partialSweep, ih (Nat.le_of_succ_le hm), refineCoord_def]
        exact ite_eq_left ⟨hθ ⟨m, hm⟩, hopt ⟨m, hm⟩⟩
    rw [← partialSweep_eq_refineSweep]; exact hind N le_rfl

/-- **Finite-Step Convergence of Successive Refinement**: for any objective $f : \mathbb{R}^N
\to \mathbb{R}$, bit resolution $\alpha \in \mathbb{N}$, and initial (P1)-feasible vector
$\boldsymbol{\theta}_0$, iterating `refineSweep f α` reaches a stationary objective value
$f(\mathrm{refineSweep}^{t+1}(\boldsymbol{\theta}_0)) =
f(\mathrm{refineSweep}^t(\boldsymbol{\theta}_0))$ within at most $2^{\alpha N}$ sweeps. -/
theorem exists_stationary_iterate_refineSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ)
    (θ₀ : Fin N → ℝ) (hθ₀ : IsP1Feasible α θ₀) :
    ∃ t : ℕ, t ≤ 2 ^ (α * N) ∧
      f ((refineSweep f α)^[t + 1] θ₀) = f ((refineSweep f α)^[t] θ₀) := by
  have hfeas : ∀ t : ℕ, IsP1Feasible α ((refineSweep f α)^[t] θ₀) := by
    intro t; induction t with
    | zero => exact hθ₀
    | succ t _ => rw [Function.iterate_succ_apply']; exact isP1Feasible_refineSweep f α _
  let seq : Fin (2 ^ (α * N) + 1) → IRSReflection N α :=
    fun t ↦ ⟨(refineSweep f α)^[t.1] θ₀, hfeas t.1⟩
  have hcard : Fintype.card (IRSReflection N α) < Fintype.card (Fin (2 ^ (α * N) + 1)) := by
    rw [card_irsReflection, Fintype.card_fin, ← pow_mul]; exact Nat.lt_succ_self _
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ t₁ hne.symm heq.symm ((lt_or_gt_of_ne hne).resolve_left hlt)
  have hmono : Monotone fun t : ℕ ↦ f ((refineSweep f α)^[t] θ₀) :=
    monotone_nat_of_le_succ fun t ↦ by
      rw [Function.iterate_succ_apply']; exact le_refineSweep f (hfeas t)
  have hvec : (refineSweep f α)^[t₁.1] θ₀ = (refineSweep f α)^[t₂.1] θ₀ :=
    congrArg IRSReflection.phase heq
  have hle1 := hmono (Nat.le_succ t₁.1); have hle2 := hmono (Fin.lt_def.mp hlt)
  refine ⟨t₁.1, Nat.le_of_lt_succ t₁.isLt, le_antisymm ?_ hle1⟩; rwa [hvec]

/-- Vector fixed-point corollary: iterating `refineSweep f α` from a (P1)-feasible vector
$\boldsymbol{\theta}_0$ reaches an exact fixed point within at most $2^{\alpha N}$ sweeps. -/
theorem exists_fixedPoint_iterate_refineSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ)
    (θ₀ : Fin N → ℝ) (hθ₀ : IsP1Feasible α θ₀) :
    ∃ t : ℕ, t ≤ 2 ^ (α * N) ∧
      refineSweep f α ((refineSweep f α)^[t] θ₀) = (refineSweep f α)^[t] θ₀ := by
  obtain ⟨t, ht, hstat⟩ := exists_stationary_iterate_refineSweep f α θ₀ hθ₀
  have hfeas : IsP1Feasible α ((refineSweep f α)^[t] θ₀) := by
    induction t with
    | zero => exact hθ₀
    | succ k _ => rw [Function.iterate_succ_apply']; exact isP1Feasible_refineSweep f α _
  have hfold : ∀ (m : ℕ) (hm : m ≤ N),
      partialSweep f α ((refineSweep f α)^[t] θ₀) m hm = (refineSweep f α)^[t] θ₀ := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; have hprev := ih (Nat.le_of_succ_le hm)
      have hle1 := partialSweep_mono f hfeas (Nat.le_of_succ_le hm) hm (Nat.le_succ m)
      have hle2 := partialSweep_mono f hfeas hm le_rfl hm
      have hf_end : f (partialSweep f α ((refineSweep f α)^[t] θ₀) N le_rfl) =
          f ((refineSweep f α)^[t] θ₀) := by
        rw [partialSweep_eq_refineSweep, ← Function.iterate_succ_apply' (refineSweep f α) t θ₀]
        exact hstat
      have hf_eq : f (partialSweep f α ((refineSweep f α)^[t] θ₀) (m + 1) hm) =
          f ((refineSweep f α)^[t] θ₀) :=
        le_antisymm (hle2.trans hf_end.le) (by simpa [hprev] using hle1)
      rw [partialSweep, hprev] at hf_eq ⊢
      exact refineCoord_eq_self_of_eq f α (hfeas ⟨m, hm⟩) hf_eq
  refine ⟨t, ht, ?_⟩; rw [← partialSweep_eq_refineSweep]; exact hfold N le_rfl

end PhaseQuantizationAndSuccessiveRefinement

section BenchmarkWitness

/-- On `benchmarkNetwork` with exact stacked channels, the semidefinite relaxation attains exact
tightness: `sdrOptVal (stackedChannel benchmarkNetwork) = 4`, matching `p1OptVal` and `p2OptVal`. -/
theorem benchmarkNetwork_sdrOptVal :
    let θ₀ : Fin 2 → ℝ := ![2 * Real.pi, Real.pi]
    IsSDROptimal (stackedChannel benchmarkNetwork) (reflectionCov θ₀) 4 ∧
      sdrOptVal (stackedChannel benchmarkNetwork) = 4 ∧
      IsP2Optimal (stackedChannel benchmarkNetwork) 1 (reflectionCov θ₀) 4 := by
  intro θ₀
  have hnet : benchmarkNetwork = ⟨WithLp.toLp 2 ![1, Complex.I],
      ![⟨1, WithLp.toLp 2 ![1, 0]⟩, ⟨-1, WithLp.toLp 2 ![0, Complex.I]⟩],
      1, zero_le_one, 1, zero_lt_one⟩ := rfl
  have hθ₀_feas : IsP1Feasible 1 θ₀ := by
    intro i; fin_cases i <;> simp [θ₀, phaseAlphabet_one_eq]
  have hpow0 : signalPower (stackedChannel benchmarkNetwork 0) (extReflectionVec θ₀) = 4 := by
    rw [signalPower_apply, ← effectiveChannel_eq_inner, effectiveChannel_def, hnet]
    simp [θ₀, reflectionMatrix_def, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Complex.exp_two_pi_mul_I]; norm_num
  have hpow1 : signalPower (stackedChannel benchmarkNetwork 1) (extReflectionVec θ₀) = 4 := by
    rw [signalPower_apply, ← effectiveChannel_eq_inner, effectiveChannel_def, hnet]
    simp only [reflectionMatrix_def, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.sqrt_one,
      Complex.ofReal_one, one_mul, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Pi.star_apply, Complex.star_def, map_zero, zero_mul,
      zero_add, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_ofNat, θ₀,
      Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
    have hval : (-1 : ℂ) + -Complex.I * (-1 * Complex.I) = -2 := by
      rw [show -Complex.I * (-1 * Complex.I) = Complex.I * Complex.I from by ring, Complex.I_mul_I]
      norm_num
    rw [hval, norm_neg]; norm_num
  have hsdr_feas : IsSDRFeasible (stackedChannel benchmarkNetwork) (reflectionCov θ₀) 4 := by
    refine ⟨reflectionCov_mem_sdrFeasibleSet θ₀, fun k ↦ ?_⟩
    rw [hermTraceInner_channelCov_reflectionCov]; fin_cases k <;> [exact hpow0.ge; exact hpow1.ge]
  have hsdr_opt : IsSDROptimal (stackedChannel benchmarkNetwork) (reflectionCov θ₀) 4 := by
    refine ⟨hsdr_feas, fun V' ξ' hfeas' ↦ ?_⟩
    have hk0 := hfeas'.2 0
    have h0 : (stackedChannel benchmarkNetwork 0).ofLp 0 = 1 := by rw [hnet]; simp
    have h1 : (stackedChannel benchmarkNetwork 0).ofLp 1 = 1 := by
      rw [hnet, ← Fin.succ_zero_eq_one, stackedChannel_succ]; simp
    have h2 : (stackedChannel benchmarkNetwork 0).ofLp 2 = 0 := by
      rw [hnet, ← Fin.succ_one_eq_two, stackedChannel_succ]; simp
    have h01 : V' 0 1 = star (V' 1 0) := (congrFun (congrFun hfeas'.1.1.isHermitian 0) 1).symm
    have hsum : Matrix.hermTraceInner (channelCov (stackedChannel benchmarkNetwork 0)) V' =
        (∑ i : Fin 3, ∑ j : Fin 3, (stackedChannel benchmarkNetwork 0).ofLp i *
          star ((stackedChannel benchmarkNetwork 0).ofLp j) * V' j i).re := rfl
    have htr0 : Matrix.hermTraceInner (channelCov (stackedChannel benchmarkNetwork 0)) V' =
        2 + 2 * (V' 1 0).re := by
      rw [hsum, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, Fin.isValue, h0, h1, h2, hfeas'.1.2 0, hfeas'.1.2 1, h01]
      simp only [star_one, star_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero]
      simp only [Complex.add_re, Complex.one_re, ← starRingEnd_apply, Complex.conj_re]; ring
    have hre1 : (V' 1 0).re ≤ 1 :=
      (Complex.re_le_norm (V' 1 0)).trans (norm_entry_le_one_of_mem_sdrFeasibleSet hfeas'.1 1 0)
    linarith
  have hsdr_val : sdrOptVal (stackedChannel benchmarkNetwork) = 4 :=
    (eq_sdrOptVal_of_isSDROptimal hsdr_opt).symm
  exact ⟨hsdr_opt, hsdr_val, ⟨⟨posSemidef_reflectionCov θ₀, rank_reflectionCov θ₀,
    ⟨θ₀, hθ₀_feas, rfl⟩, hsdr_feas.2⟩,
    fun V' ξ' hfeas' ↦ hsdr_opt.2 V' ξ' (isSDRFeasible_of_isP2Feasible hfeas')⟩⟩

end BenchmarkWitness

end Papers.arxiv_2309_08275
