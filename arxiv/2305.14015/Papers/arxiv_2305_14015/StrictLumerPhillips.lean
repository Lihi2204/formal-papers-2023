module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedict Bauer, Stefan Gerhold, "The
   Fan-Taussky-Todd inequalities and the Lumer-Phillips theorem", arXiv:2305.14015,
   https://arxiv.org/abs/2305.14015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Strict Lumer–Phillips Operator Theory and the Isometric Subspace

This module formalizes under standard Lean axioms the operator-theoretic foundations of strict
matrix semigroup contractions for real $n \times n$ matrices $Q$, establishing the real-analytic
constancy of norm-attaining trajectories, the structure and invariance of the isometric subspace
$W_Q$, and the characterization of strict exponential contractions $\|\exp(x Q)\|_{\mathrm{op}} < 1$
for all $x > 0$.

## Main declarations

- `Papers.arxiv_2305_14015.norm_exp_smul_toEuclideanLin_eq_of_exists_pos`: if a real matrix $Q$
  generates a contractive trajectory on $a \in \mathbb{R}^n$ for $x \ge 0$ and preserves $\|a\|$ at
  some $x_0 > 0$, then $\|\exp(x Q) a\| = \|a\|$ for all $x \in \mathbb{R}$.
- `Papers.arxiv_2305_14015.norm_exp_smul_eq_one_of_exists_pos`: if $\|\exp(x Q)\| \le 1$ for all
  $x \ge 0$ and $\|\exp(x_0 Q)\| = 1$ at some $x_0 > 0$, then $\|\exp(x Q)\| = 1$ for all $x \ge 0$.
- `Papers.arxiv_2305_14015.isometrySubspace`: the isometric submodule $W_Q \subseteq \mathbb{R}^n$
  consisting of vectors $a$ with $\|\exp(x Q) a\| = \|a\|$ for all $x \ge 0$, together with its
  kernel representation, $\exp(x Q)$-invariance of $W_Q$ and $W_Q^\perp$, $Q$-invariance, and
  Krylov-orbit characterization `mem_isometrySubspace_iff_forall_pow_inner_eq_zero`.
- `Papers.arxiv_2305_14015.norm_exp_smul_lt_one_of_inner_lt_zero`,
  `Papers.arxiv_2305_14015.norm_toEuclideanCLM_exp_smul_lt_one_of_inner_lt_zero`: strict
  dissipativity $\langle Q a, a \rangle < 0$ for all $a \ne 0$ implies $\|\exp(x Q)\| < 1$ for all
  $x > 0$.
- `Papers.arxiv_2305_14015.forall_pos_norm_exp_smul_lt_one_iff_isometrySubspace_eq_bot`,
  `Papers.arxiv_2305_14015.forall_pos_norm_exp_smul_lt_one_iff`,
  `Papers.arxiv_2305_14015.forall_pos_norm_exp_smul_lt_one_iff_lt_dim`: exact equivalences for
  strict semigroup contraction of arbitrary real $n \times n$ matrices via $W_Q = \{0\}$ and via
  dissipativity plus absence of nonzero vectors annihilated along their Krylov orbits.
- `Papers.arxiv_2305_14015.forall_pos_norm_exp_smul_lt_one_iff_of_commute_transpose`: for normal
  matrices (`Commute Q Qᵀ`), strict contraction $\|\exp(x Q)\| < 1$ for all $x > 0$ is equivalent
  to $\langle Q a, a \rangle < 0$ for all $a \ne 0$.
- `Papers.arxiv_2305_14015.exists_forall_pos_norm_exp_smul_lt_one_and_inner_eq_zero_fin_two`:
  explicit $2 \times 2$ dissipative damped-oscillator counterexample showing that strict
  contraction does not imply strict negativity of the quadratic form on every nonzero vector.

## Source correspondence

- `arXiv:2305.14015v1`, Section 4 (`ftt_ineq_04.tex`, lines 447–522):
  - `\label{constNorm}`: `norm_exp_smul_toEuclideanLin_eq_of_exists_pos`,
    `norm_exp_smul_eq_one_of_exists_pos`, `norm_toEuclideanCLM_exp_smul_eq_one_of_exists_pos`.
  - `\label{leNorm}`: `isometrySubspace`, `isometrySubspace_def`, `mem_isometrySubspace_iff`,
    `mem_isometrySubspace_iff_forall_real`, `isometrySubspace_eq_ker_of_pos`,
    `exp_smul_mem_isometrySubspace`, `exp_smul_mem_orthogonal_isometrySubspace`,
    `toEuclideanLin_mem_isometrySubspace`, `mem_isometrySubspace_iff_forall_pow_inner_eq_zero`,
    `mem_isometrySubspace_iff_forall_lt_dim_pow_inner_eq_zero`.
  - `\label{thm:lp strict}`: `norm_exp_smul_lt_one_of_inner_lt_zero`,
    `norm_toEuclideanCLM_exp_smul_lt_one_of_inner_lt_zero`,
    `forall_pos_norm_exp_smul_lt_one_iff_isometrySubspace_eq_bot`,
    `forall_pos_norm_exp_smul_lt_one_iff`, `forall_pos_norm_exp_smul_lt_one_iff_lt_dim`,
    `forall_pos_norm_exp_smul_lt_one_iff_of_commute_transpose`.

## Formalization Notes

In `arXiv:2305.14015v1`, the implication `(ii) ⇒ (i)` — that
$\langle Q a, a \rangle < 0$ for all $a \in \mathbb{R}^n \setminus \{0\}$ implies
$\|\exp(x Q)\|_{\mathrm{op}} < 1$ for all $x > 0$ — holds unconditionally for all real $n \times n$
matrices $Q$ (`norm_exp_smul_lt_one_of_inner_lt_zero`). In the proof of `(i) ⇒ (ii)` (lines
515–520), $(Q + Q^\mathsf{T}) a = 0$ yields $Q^\mathsf{T} a = -Q a$, which does not in general imply
$\exp(x Q^\mathsf{T}) a = \exp(-x Q) a$ unless $\ker(Q + Q^\mathsf{T})$ contains a nonzero
$Q$-invariant obstruction (`exists_forall_pos_norm_exp_smul_lt_one_and_inner_eq_zero_fin_two`).
The printed equivalence holds verbatim for normal matrices `Commute Q Qᵀ`
(`forall_pos_norm_exp_smul_lt_one_iff_of_commute_transpose`), and for arbitrary real $n \times n$
matrices $Q$ strict contraction is characterized by `Q.IsDissipative` together with triviality of
the isometric subspace $W_Q$, equivalently $\forall a \ne 0,\, \exists k < n,\,
\langle Q(Q^k a), Q^k a \rangle < 0$ (`forall_pos_norm_exp_smul_lt_one_iff_lt_dim`).
-/

public section

noncomputable section

open Filter NormedSpace Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2305_14015

/-! ### Real-Analytic Trajectory Constancy and Semigroup Norm Rigidity -/

section ConstNorm

private lemma analyticOnNhd_inner_exp_smul_sub_norm_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    AnalyticOnNhd ℝ
      (fun x : ℝ ↦ ⟪(exp (x • Q)).toEuclideanLin a, (exp (x • Q)).toEuclideanLin a⟫_ℝ - ‖a‖ ^ 2)
      Set.univ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  let smulL : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight L
  let evalA : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) a
  have hexp : ∀ x : ℝ, (exp (x • Q)).toEuclideanLin a = evalA (exp (smulL x)) := fun x ↦ by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (x • Q)) a = exp (x • L) a
    rw [Matrix.toEuclideanCLM_exp_smul]
  have htraj : AnalyticOnNhd ℝ (fun x : ℝ ↦ (exp (x • Q)).toEuclideanLin a) Set.univ := by
    rw [show (fun x : ℝ ↦ (exp (x • Q)).toEuclideanLin a) =
        evalA ∘ exp ∘ smulL from funext hexp]
    intro x _
    exact (evalA.analyticAt _).comp
      ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (smulL.analyticAt x))
  intro x hx
  have hinner : AnalyticAt ℝ
      (fun y : ℝ ↦ ⟪(exp (y • Q)).toEuclideanLin a, (exp (y • Q)).toEuclideanLin a⟫_ℝ) x :=
    ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).analyticAt_bilinear _).comp₂
      (htraj x hx) (htraj x hx)
  exact hinner.sub analyticAt_const

private lemma exp_add_smul_toEuclideanLin {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (exp ((s + t) • Q)).toEuclideanLin v =
      (exp (s • Q)).toEuclideanLin ((exp (t • Q)).toEuclideanLin v) := by
  have hcomm : Commute (s • Q) (t • Q) := ((Commute.refl Q).smul_left s).smul_right t
  rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

open scoped Matrix.Norms.L2Operator in
private lemma exists_unit_vec_norm_toEuclideanLin_eq_one {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : ‖M‖ = 1) :
    ∃ a : EuclideanSpace ℝ (Fin n), ‖a‖ = 1 ∧ ‖M.toEuclideanLin a‖ = 1 := by
  have hn : Nonempty (Fin n) := by
    by_contra hemp
    have : IsEmpty (Fin n) := not_nonempty_iff.mp hemp
    have hzero : Matrix.toEuclideanCLM (𝕜 := ℝ) M = 0 := Subsingleton.elim _ _
    rw [← Matrix.l2_opNorm_toEuclideanCLM, hzero, norm_zero] at hM
    norm_num at hM
  let i₀ : Fin n := hn.some
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ 1, by simp [S]⟩
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  obtain ⟨a, haS, ha_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
    hS_ne (continuous_norm.comp T.continuous).continuousOn
  have ha_norm : ‖a‖ = 1 := by simpa [S] using haS
  have hTa_le : ‖T a‖ ≤ 1 := by
    have hle := T.le_opNorm a
    rwa [Matrix.l2_opNorm_toEuclideanCLM, hM, ha_norm, mul_one] at hle
  have h1_le_Ta : 1 ≤ ‖T a‖ := by
    rw [← hM, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine T.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have huS : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hmax : ‖T u‖ ≤ ‖T a‖ := ha_max huS
      have hTu : ‖T u‖ = ‖v‖⁻¹ * ‖T v‖ := by
        simp [u, map_smul, norm_smul]
      rw [hTu] at hmax
      rw [mul_comm]
      exact (inv_mul_le_iff₀ hv_pos).mp hmax
  exact ⟨a, ha_norm, le_antisymm hTa_le h1_le_Ta⟩

/-- If a real $n \times n$ matrix $Q$ satisfies $\|\exp(x Q) v\| \le \|v\|$ for all $x \ge 0$
and $v \in \mathbb{R}^n$, and preserves the norm of a vector $a$ at some positive time $x_0 > 0$,
then $\|\exp(x Q) a\| = \|a\|$ for all $x \in \mathbb{R}$. -/
theorem norm_exp_smul_toEuclideanLin_eq_of_exists_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ x : ℝ, 0 ≤ x → ∀ v : EuclideanSpace ℝ (Fin n), ‖(exp (x • Q)).toEuclideanLin v‖ ≤ ‖v‖)
    {a : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∃ x₀ : ℝ, 0 < x₀ ∧ ‖(exp (x₀ • Q)).toEuclideanLin a‖ = ‖a‖) :
    ∀ x : ℝ, ‖(exp (x • Q)).toEuclideanLin a‖ = ‖a‖ := by
  rcases hx₀ with ⟨x₀, hx₀_pos, hx₀_eq⟩
  have hIcc : ∀ x ∈ Set.Icc 0 x₀, ‖(exp (x • Q)).toEuclideanLin a‖ = ‖a‖ := by
    rintro x ⟨hx0, hxx₀⟩
    refine le_antisymm (hQ x hx0 a) ?_
    by_contra hlt
    push Not at hlt
    have hsplit : (exp (x₀ • Q)).toEuclideanLin a =
        (exp ((x₀ - x) • Q)).toEuclideanLin ((exp (x • Q)).toEuclideanLin a) := by
      rw [← exp_add_smul_toEuclideanLin, sub_add_cancel]
    have hstep := hQ (x₀ - x) (sub_nonneg.mpr hxx₀) ((exp (x • Q)).toEuclideanLin a)
    linarith [hx₀_eq, hsplit ▸ hstep]
  let f : ℝ → ℝ :=
    fun x ↦ ⟪(exp (x • Q)).toEuclideanLin a, (exp (x • Q)).toEuclideanLin a⟫_ℝ - ‖a‖ ^ 2
  have hf_an : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_inner_exp_smul_sub_norm_sq Q a
  have hf_ev : f =ᶠ[𝓝 (x₀ / 2)] 0 := by
    have hnhds : Set.Icc 0 x₀ ∈ 𝓝 (x₀ / 2) := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnhds] with y hy
    change ⟪(exp (y • Q)).toEuclideanLin a, (exp (y • Q)).toEuclideanLin a⟫_ℝ - ‖a‖ ^ 2 = 0
    rw [real_inner_self_eq_norm_sq, hIcc y hy, sub_self]
  have hf_zero : EqOn f 0 Set.univ :=
    hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ (x₀ / 2))
      hf_ev
  intro x
  have hx : f x = 0 := hf_zero (mem_univ x)
  change ⟪(exp (x • Q)).toEuclideanLin a, (exp (x • Q)).toEuclideanLin a⟫_ℝ - ‖a‖ ^ 2 = 0 at hx
  rw [real_inner_self_eq_norm_sq, sub_eq_zero] at hx
  nlinarith [norm_nonneg ((exp (x • Q)).toEuclideanLin a), norm_nonneg a]

open scoped Matrix.Norms.L2Operator in
private lemma norm_exp_smul_toEuclideanLin_le_of_opNorm_le_one {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(exp (x • Q)).toEuclideanLin v‖ ≤ ‖v‖ := by
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (x • Q))).le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
  exact hle.trans (mul_le_of_le_one_left (norm_nonneg v) (hQ x hx))

open scoped Matrix.Norms.L2Operator in
/-- If $\|\exp(x Q)\| \le 1$ for all $x \ge 0$ and $\|\exp(x_0 Q)\| = 1$ at some $x_0 > 0$, then
$\|\exp(x Q)\| = 1$ for all $x \ge 0$. -/
theorem norm_exp_smul_eq_one_of_exists_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1)
    (hx₀ : ∃ x₀ : ℝ, 0 < x₀ ∧ ‖NormedSpace.exp (x₀ • Q)‖ = 1) :
    ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ = 1 := by
  rcases hx₀ with ⟨x₀, hx₀_pos, hx₀_eq⟩
  obtain ⟨a, ha_norm, hTa⟩ := exists_unit_vec_norm_toEuclideanLin_eq_one hx₀_eq
  have ha_all := norm_exp_smul_toEuclideanLin_eq_of_exists_pos Q
    (fun _ ht ↦ norm_exp_smul_toEuclideanLin_le_of_opNorm_le_one hQ ht)
    ⟨x₀, hx₀_pos, hTa.trans ha_norm.symm⟩
  intro x hx
  refine le_antisymm (hQ x hx) ?_
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (x • Q))).le_opNorm a
  rw [Matrix.l2_opNorm_toEuclideanCLM, ha_norm, mul_one] at hle
  change ‖(exp (x • Q)).toEuclideanLin a‖ ≤ _ at hle
  rwa [ha_all x, ha_norm] at hle

/-- Continuous-linear-map form of `norm_exp_smul_eq_one_of_exists_pos`. -/
theorem norm_toEuclideanCLM_exp_smul_eq_one_of_exists_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ x : ℝ, 0 ≤ x → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (x • Q))‖ ≤ 1)
    (hx₀ : ∃ x₀ : ℝ, 0 < x₀ ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (x₀ • Q))‖ = 1) :
    ∀ x : ℝ, 0 ≤ x → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (x • Q))‖ = 1 := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
    norm_exp_smul_eq_one_of_exists_pos Q
      (by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hQ)
      (by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hx₀)

end ConstNorm

/-! ### Isometric Subspace $W_Q$, Positive Semidefinite Kernel, and Invariance -/

section IsometrySubspace

open scoped Matrix.Norms.L2Operator

private lemma dotProduct_one_sub_transpose_mul_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    star x.ofLp ⬝ᵥ (1 - Mᵀ * M) *ᵥ x.ofLp = ‖x‖ ^ 2 - ‖M.toEuclideanLin x‖ ^ 2 := by
  have hinner := Matrix.inner_toEuclideanCLM (1 - Mᵀ * M) x x
  rw [Matrix.toEuclideanCLM_apply, map_sub, LinearMap.sub_apply, inner_sub_right] at hinner
  have h1 : ⟪x, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have h2 : ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ = ‖M.toEuclideanLin x‖ ^ 2 := by
    have hmul : (Mᵀ * M).toEuclideanLin x = Mᵀ.toEuclideanLin (M.toEuclideanLin x) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  rw [star_trivial, ← hinner, h1, h2]

private lemma posSemidef_one_sub_transpose_mul_self_of_norm_le_one {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : ‖M‖ ≤ 1) :
    (1 - Mᵀ * M).PosSemidef := by
  have hsymm : (1 - Mᵀ * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hMx : ‖M.toEuclideanLin x‖ ≤ ‖x‖ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x).trans
      (by rw [Matrix.l2_opNorm_toEuclideanCLM]; exact mul_le_of_le_one_left (norm_nonneg x) hM)
  change star x.ofLp ⬝ᵥ (1 - Mᵀ * M) *ᵥ x.ofLp ≥ 0
  rw [dotProduct_one_sub_transpose_mul_self M x, ge_iff_le, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) hMx 2

private lemma norm_toEuclideanLin_eq_iff_mem_ker_of_norm_le_one {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : ‖M‖ ≤ 1) (a : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin a‖ = ‖a‖ ↔ a ∈ LinearMap.ker ((1 - Mᵀ * M).toEuclideanLin) := by
  have hpsd := posSemidef_one_sub_transpose_mul_self_of_norm_le_one hM
  have hsq : ‖M.toEuclideanLin a‖ = ‖a‖ ↔ ‖a‖ ^ 2 - ‖M.toEuclideanLin a‖ ^ 2 = 0 := by
    rw [sub_eq_zero, eq_comm]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      nlinarith [norm_nonneg (M.toEuclideanLin a), norm_nonneg a]⟩
  rw [hsq, ← dotProduct_one_sub_transpose_mul_self M a, hpsd.dotProduct_mulVec_zero_iff,
    LinearMap.mem_ker]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- The isometric subspace $W_Q \subseteq \mathbb{R}^n$ of a contractive matrix semigroup
$\exp(x Q)$, consisting of all vectors $a \in \mathbb{R}^n$ satisfying $\|\exp(x Q) a\| = \|a\|$
for all $x \ge 0$. -/
def isometrySubspace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (⨅ x : {x : ℝ // 0 ≤ x},
    LinearMap.ker ((1 - (exp (x.1 • Q))ᵀ * exp (x.1 • Q)).toEuclideanLin)).copy
    {a | ∀ x : ℝ, 0 ≤ x → ‖(NormedSpace.exp (x • Q)).toEuclideanLin a‖ = ‖a‖}
    (by
      ext a
      change (∀ x : ℝ, 0 ≤ x → ‖(exp (x • Q)).toEuclideanLin a‖ = ‖a‖) ↔
        a ∈ (⨅ x : {x : ℝ // 0 ≤ x},
          LinearMap.ker ((1 - (exp (x.1 • Q))ᵀ * exp (x.1 • Q)).toEuclideanLin) :
            Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      rw [Submodule.mem_iInf, Subtype.forall]
      exact forall₂_congr fun x hx ↦
        norm_toEuclideanLin_eq_iff_mem_ker_of_norm_le_one (hQ x hx) a)

/-- Carrier characterization of `isometrySubspace`. -/
theorem isometrySubspace_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1) :
    (isometrySubspace Q hQ : Set (EuclideanSpace ℝ (Fin n))) =
      {a | ∀ x : ℝ, 0 ≤ x → ‖(NormedSpace.exp (x • Q)).toEuclideanLin a‖ = ‖a‖} := by
  simp [isometrySubspace]

@[simp, grind =]
theorem mem_isometrySubspace_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1}
    {a : EuclideanSpace ℝ (Fin n)} :
    a ∈ isometrySubspace Q hQ ↔
      ∀ x : ℝ, 0 ≤ x → ‖(NormedSpace.exp (x • Q)).toEuclideanLin a‖ = ‖a‖ := by
  rw [← SetLike.mem_coe, isometrySubspace_def]; rfl

/-- A vector belongs to `isometrySubspace Q hQ` if and only if $\exp(x Q)$ preserves its norm for
every real time $x \in \mathbb{R}$ (including negative times). -/
theorem mem_isometrySubspace_iff_forall_real {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1}
    {a : EuclideanSpace ℝ (Fin n)} :
    a ∈ isometrySubspace Q hQ ↔
      ∀ x : ℝ, ‖(NormedSpace.exp (x • Q)).toEuclideanLin a‖ = ‖a‖ := by
  rw [mem_isometrySubspace_iff]
  exact ⟨fun ha ↦ norm_exp_smul_toEuclideanLin_eq_of_exists_pos Q
    (fun _ ht ↦ norm_exp_smul_toEuclideanLin_le_of_opNorm_le_one hQ ht)
    ⟨1, zero_lt_one, ha 1 zero_le_one⟩, fun ha x _ ↦ ha x⟩

/-- For every strictly positive time $x > 0$, the isometric subspace $W_Q$ coincides with the
kernel of $I - \exp(x Q)^\mathsf{T} \exp(x Q)$. -/
theorem isometrySubspace_eq_ker_of_pos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1) {x : ℝ} (hx : 0 < x) :
    isometrySubspace Q hQ =
      LinearMap.ker
        ((1 - (NormedSpace.exp (x • Q))ᵀ * NormedSpace.exp (x • Q)).toEuclideanLin) := by
  ext a
  rw [← norm_toEuclideanLin_eq_iff_mem_ker_of_norm_le_one (hQ x hx.le) a,
    mem_isometrySubspace_iff_forall_real]
  exact ⟨fun ha ↦ ha x, fun ha ↦ norm_exp_smul_toEuclideanLin_eq_of_exists_pos Q
    (fun _ ht ↦ norm_exp_smul_toEuclideanLin_le_of_opNorm_le_one hQ ht) ⟨x, hx, ha⟩⟩

/-- For any $x > 0$, membership in $W_Q$ is equivalent to preserving the norm at the single time
$x$. -/
theorem mem_isometrySubspace_iff_of_pos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Q)‖ ≤ 1} {x : ℝ} (hx : 0 < x)
    {a : EuclideanSpace ℝ (Fin n)} :
    a ∈ isometrySubspace Q hQ ↔ ‖(NormedSpace.exp (x • Q)).toEuclideanLin a‖ = ‖a‖ := by
  rw [isometrySubspace_eq_ker_of_pos Q hQ hx,
    norm_toEuclideanLin_eq_iff_mem_ker_of_norm_le_one (hQ x hx.le)]

/-- The isometric subspace $W_Q$ is invariant under $\exp(x Q)$ for all $x \in \mathbb{R}$. -/
theorem exp_smul_mem_isometrySubspace {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Q)‖ ≤ 1} (x : ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ isometrySubspace Q hQ) :
    (NormedSpace.exp (x • Q)).toEuclideanLin w ∈ isometrySubspace Q hQ := by
  rw [mem_isometrySubspace_iff_forall_real] at hw ⊢
  intro t
  rw [← exp_add_smul_toEuclideanLin, hw (t + x), hw x]

private lemma mem_ker_one_sub_iff_apply_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ LinearMap.ker ((1 - A).toEuclideanLin) ↔ A.toEuclideanLin v = v := by
  rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [h1, sub_eq_zero, eq_comm]

/-- For every $w \in W_Q$ and $x \in \mathbb{R}$, $\exp(x Q)^\mathsf{T} w = \exp(-x Q) w$. -/
theorem exp_smul_transpose_apply_eq_exp_neg_smul_of_mem_isometrySubspace {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Q)‖ ≤ 1} (x : ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ isometrySubspace Q hQ) :
    ((NormedSpace.exp (x • Q))ᵀ).toEuclideanLin w =
      (NormedSpace.exp ((-x) • Q)).toEuclideanLin w := by
  have hpos : ∀ {y : ℝ}, 0 < y → ∀ {v : EuclideanSpace ℝ (Fin n)},
      v ∈ isometrySubspace Q hQ →
        ((exp (y • Q))ᵀ).toEuclideanLin v = (exp ((-y) • Q)).toEuclideanLin v := by
    intro y hy v hv
    let u := (exp ((-y) • Q)).toEuclideanLin v
    have hu : u ∈ isometrySubspace Q hQ := exp_smul_mem_isometrySubspace (-y) hv
    have hu_ker : u ∈ LinearMap.ker ((1 - (exp (y • Q))ᵀ * exp (y • Q)).toEuclideanLin) := by
      rwa [← isometrySubspace_eq_ker_of_pos Q hQ hy]
    rw [mem_ker_one_sub_iff_apply_eq] at hu_ker
    have hexp_u : (exp (y • Q)).toEuclideanLin u = v := by
      dsimp only [u]
      rw [← exp_add_smul_toEuclideanLin, add_neg_cancel, zero_smul, exp_zero]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hmul : ((exp (y • Q))ᵀ * exp (y • Q)).toEuclideanLin u =
        ((exp (y • Q))ᵀ).toEuclideanLin v := by
      calc ((exp (y • Q))ᵀ * exp (y • Q)).toEuclideanLin u
          = ((exp (y • Q))ᵀ).toEuclideanLin ((exp (y • Q)).toEuclideanLin u) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = ((exp (y • Q))ᵀ).toEuclideanLin v := by rw [hexp_u]
    exact hmul.symm.trans hu_ker
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · let y : ℝ := -x
    have hy : 0 < y := neg_pos.mpr hx
    let w' := (exp (y • Q)).toEuclideanLin w
    have hw' : w' ∈ isometrySubspace Q hQ := exp_smul_mem_isometrySubspace y hw
    have hstep : ((exp (y • Q))ᵀ).toEuclideanLin w' = w := by
      rw [hpos hy hw']
      dsimp only [w']
      rw [← exp_add_smul_toEuclideanLin, neg_add_cancel, zero_smul, exp_zero]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hcomm : Commute (((-y) • Q)ᵀ) ((y • Q)ᵀ) := by
      rw [Matrix.transpose_smul, Matrix.transpose_smul]
      exact ((Commute.refl Qᵀ).smul_left (-y)).smul_right y
    have hprod : ((exp ((-y) • Q))ᵀ * (exp (y • Q))ᵀ).toEuclideanLin w' = w' := by
      rw [← Matrix.exp_transpose, ← Matrix.exp_transpose,
        ← Matrix.exp_add_of_commute _ _ hcomm, ← Matrix.transpose_add, ← add_smul,
        neg_add_cancel, zero_smul, Matrix.transpose_zero, exp_zero]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hxy : x = -y := (neg_neg x).symm
    have hgoal : ((exp ((-y) • Q))ᵀ).toEuclideanLin w = w' := by
      rw [← hstep]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hprod
    simpa [hxy, w'] using hgoal
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  · exact hpos hx hw

/-- The orthogonal complement $W_Q^\perp$ of the isometric subspace is invariant under $\exp(x Q)$
for all $x \in \mathbb{R}$. -/
theorem exp_smul_mem_orthogonal_isometrySubspace {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Q)‖ ≤ 1} (x : ℝ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (isometrySubspace Q hQ)ᗮ) :
    (NormedSpace.exp (x • Q)).toEuclideanLin u ∈ (isometrySubspace Q hQ)ᗮ := by
  rw [Submodule.mem_orthogonal] at hu ⊢
  intro w hw
  have h1 : ⟪w, (exp (x • Q)).toEuclideanLin u⟫_ℝ =
      ⟪((exp (x • Q))ᵀ).toEuclideanLin w, u⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [h1, exp_smul_transpose_apply_eq_exp_neg_smul_of_mem_isometrySubspace x hw]
  exact hu _ (exp_smul_mem_isometrySubspace (-x) hw)

/-- Every vector in the isometric subspace $W_Q$ has vanishing quadratic form
$\langle Q w, w \rangle = 0$. -/
theorem inner_toEuclideanLin_eq_zero_of_mem_isometrySubspace {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Q)‖ ≤ 1}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ isometrySubspace Q hQ) :
    ⟪Q.toEuclideanLin w, w⟫_ℝ = 0 := by
  have hd := Matrix.hasDerivAt_norm_sq_exp_smul Q w 0
  have h0 : (exp ((0 : ℝ) • Q)).toEuclideanLin w = w := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [h0] at hd
  have hconst : (fun s : ℝ ↦ ‖(exp (s • Q)).toEuclideanLin w‖ ^ 2) = fun _ ↦ ‖w‖ ^ 2 := by
    ext s
    rw [mem_isometrySubspace_iff_forall_real.mp hw s]
  rw [hconst] at hd
  have hzero : 2 * ⟪w, Q.toEuclideanLin w⟫_ℝ = 0 := hd.unique (hasDerivAt_const 0 (‖w‖ ^ 2))
  rw [real_inner_comm]
  linarith

/-- The isometric subspace $W_Q$ is invariant under the generator $Q$ itself. -/
theorem toEuclideanLin_mem_isometrySubspace {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Q)‖ ≤ 1}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ isometrySubspace Q hQ) :
    Q.toEuclideanLin w ∈ isometrySubspace Q hQ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have hd : HasDerivAt (fun s : ℝ ↦ exp (s • L) w) (L w) 0 := by
    have h1 := (hasDerivAt_exp_smul_const' L 0).clm_apply (hasDerivAt_const 0 w)
    rw [ContinuousLinearMap.mul_def, zero_smul, exp_zero] at h1
    simpa [ContinuousLinearMap.comp_apply] using h1
  have hslope := hd.tendsto_slope_zero
  have hclosed : IsClosed (isometrySubspace Q hQ : Set (EuclideanSpace ℝ (Fin n))) :=
    (isometrySubspace Q hQ).isClosed_of_finiteDimensional
  have hLw : L w ∈ isometrySubspace Q hQ := by
    refine hclosed.mem_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [zero_add, zero_smul, exp_zero, one_apply_eq_self, SetLike.mem_coe]
    have hexp : exp (t • L) w = (exp (t • Q)).toEuclideanLin w := by
      change _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (t • Q)) w
      rw [Matrix.toEuclideanCLM_exp_smul]
    rw [hexp]
    exact (isometrySubspace Q hQ).smul_mem t⁻¹
      ((isometrySubspace Q hQ).sub_mem (exp_smul_mem_isometrySubspace t hw) hw)
  simpa [L] using hLw

private lemma add_transpose_toEuclideanLin_eq_zero_iff_inner_eq_zero_of_isDissipative {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQdiss : Q.IsDissipative)
    (v : EuclideanSpace ℝ (Fin n)) :
    (Q + Qᵀ).toEuclideanLin v = 0 ↔ ⟪Q.toEuclideanLin v, v⟫_ℝ = 0 := by
  have hpsd : (-(Q + Qᵀ)).PosSemidef := by
    have heq : -(Q + Qᵀ) = (2 : ℝ) • (-Q.infinitesimalStrain) := by
      rw [Matrix.infinitesimalStrain_def, smul_neg, smul_smul]; norm_num
    rw [heq]
    exact (Matrix.isDissipative_iff_neg_infinitesimalStrain_posSemidef.mp hQdiss).smul zero_le_two
  have hdot : star v.ofLp ⬝ᵥ (-(Q + Qᵀ)) *ᵥ v.ofLp = -2 * ⟪Q.toEuclideanLin v, v⟫_ℝ := by
    have hinner := Matrix.inner_toEuclideanCLM (-(Q + Qᵀ)) v v
    rw [Matrix.toEuclideanCLM_apply, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply,
      inner_neg_right, inner_add_right] at hinner
    have h1 : ⟪v, Q.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin v, v⟫_ℝ := real_inner_comm _ _
    have h2 : ⟪v, Qᵀ.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin v, v⟫_ℝ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [star_trivial, ← hinner, h1, h2]; ring
  have h0 : -2 * ⟪Q.toEuclideanLin v, v⟫_ℝ = 0 ↔ ⟪Q.toEuclideanLin v, v⟫_ℝ = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← h0, ← hdot, hpsd.dotProduct_mulVec_zero_iff, Matrix.neg_mulVec, neg_eq_zero]
  have heq_ofLp : ((Q + Qᵀ).toEuclideanLin v).ofLp = (Q + Qᵀ) *ᵥ v.ofLp := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM]
  exact ⟨fun h ↦ by rw [← heq_ofLp]; exact congrArg WithLp.ofLp h,
    fun h ↦ WithLp.ofLp_injective 2 (heq_ofLp.trans h)⟩

/-- Algebraic Krylov-orbit characterization of the isometric subspace $W_Q$: a vector $a$ lies in
$W_Q$ if and only if $\langle Q(Q^k a), Q^k a \rangle = 0$ for every $k \in \mathbb{N}$. -/
theorem mem_isometrySubspace_iff_forall_pow_inner_eq_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Q)‖ ≤ 1}
    {a : EuclideanSpace ℝ (Fin n)} :
    a ∈ isometrySubspace Q hQ ↔
      ∀ k : ℕ, ⟪Q.toEuclideanLin ((Q ^ k).toEuclideanLin a), (Q ^ k).toEuclideanLin a⟫_ℝ = 0 := by
  have hQdiss : Q.IsDissipative :=
    Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mpr hQ
  refine ⟨fun ha k ↦ ?_, fun ha ↦ ?_⟩
  · have hpow_mem : ∀ m : ℕ, (Q ^ m).toEuclideanLin a ∈ isometrySubspace Q hQ := fun m ↦ by
      induction m with
      | zero => simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using ha
      | succ m ih =>
        have hstep : (Q ^ (m + 1)).toEuclideanLin a =
            Q.toEuclideanLin ((Q ^ m).toEuclideanLin a) := by
          rw [pow_succ']; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        exact hstep ▸ toEuclideanLin_mem_isometrySubspace ih
    exact inner_toEuclideanLin_eq_zero_of_mem_isometrySubspace (hpow_mem k)
  · let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker ((Q + Qᵀ).toEuclideanLin)
    have hclosed : IsClosed (K : Set (EuclideanSpace ℝ (Fin n))) := K.isClosed_of_finiteDimensional
    have hpow_K : ∀ k : ℕ, (Q ^ k).toEuclideanLin a ∈ K := fun k ↦ by
      rw [LinearMap.mem_ker,
        add_transpose_toEuclideanLin_eq_zero_iff_inner_eq_zero_of_isDissipative hQdiss]
      exact ha k
    have hexp_K : ∀ t : ℝ, (exp (t • Q)).toEuclideanLin a ∈ K := fun t ↦ by
      let L := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
      let evalA : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
          EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) a
      have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ((t • L) ^ k) a)
          ((exp (t • Q)).toEuclideanLin a) := by
        have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • L)).map
          evalA.toLinearMap.toAddMonoidHom evalA.continuous
        have htarget : evalA (exp (t • L)) = (exp (t • Q)).toEuclideanLin a := by
          change exp (t • L) a = Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (t • Q)) a
          rw [Matrix.toEuclideanCLM_exp_smul]
        exact htarget ▸ h2.congr_fun fun k ↦ by simp [evalA]
      refine hclosed.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun _ ↦
        K.sum_mem fun k _ ↦ ?_)
      have hterm : ((t • L) ^ k) a = (t ^ k) • (Q ^ k).toEuclideanLin a := by
        rw [smul_pow, smul_apply]; congr 1
        change (Matrix.toEuclideanCLM (𝕜 := ℝ) Q ^ k) a =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Q ^ k) a
        rw [map_pow]
      rw [hterm, smul_smul]; exact K.smul_mem _ (hpow_K k)
    rw [mem_isometrySubspace_iff]
    intro x _
    have hderiv_zero : ∀ s : ℝ,
        HasDerivAt (fun u : ℝ ↦ ‖(exp (u • Q)).toEuclideanLin a‖ ^ 2) 0 s := fun s ↦ by
      have hd := Matrix.hasDerivAt_norm_sq_exp_smul Q a s
      have hmem := hexp_K s
      rw [LinearMap.mem_ker,
        add_transpose_toEuclideanLin_eq_zero_iff_inner_eq_zero_of_isDissipative hQdiss,
        real_inner_comm] at hmem
      rwa [hmem, mul_zero] at hd
    have hconst : ‖(exp (x • Q)).toEuclideanLin a‖ ^ 2 =
        ‖(exp ((0 : ℝ) • Q)).toEuclideanLin a‖ ^ 2 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hderiv_zero s).differentiableAt)
        (fun s ↦ (hderiv_zero s).deriv) x 0
    have h0 : (exp ((0 : ℝ) • Q)).toEuclideanLin a = a := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [h0] at hconst
    nlinarith [norm_nonneg ((exp (x • Q)).toEuclideanLin a), norm_nonneg a]

private lemma pow_toEuclideanLin_mem_span_range_lt_dim {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (Q ^ k).toEuclideanLin a ∈
      Submodule.span ℝ ((fun j : Fin n ↦ (Q ^ (j : ℕ)).toEuclideanLin a) '' Set.univ) := by
  let S := Submodule.span ℝ ((fun j : Fin n ↦ (Q ^ (j : ℕ)).toEuclideanLin a) '' Set.univ)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < n
    · exact Submodule.subset_span ⟨⟨k, hk⟩, Set.mem_univ _, rfl⟩
    · push Not at hk
      rcases eq_or_ne n 0 with rfl | hn_ne
      · have : IsEmpty (Fin 0) := inferInstance
        exact Subsingleton.elim ((Q ^ k).toEuclideanLin a) 0 ▸ S.zero_mem
      let p : Polynomial ℝ := Q.charpoly
      have hp_deg : p.natDegree = n := by simp [p]
      let q : Polynomial ℝ := p - Polynomial.X ^ n
      have hdeg_q : q = 0 ∨ q.natDegree < n := by
        rcases eq_or_ne q 0 with hq0 | hq0
        · exact Or.inl hq0
        · right
          by_contra hge; push Not at hge
          have heq_deg : q.natDegree = n := le_antisymm
            ((Polynomial.natDegree_sub_le _ _).trans (by simp [hp_deg])) hge
          have hcoeff : q.coeff n = 0 := by
            dsimp only [q]
            rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, ← hp_deg,
              ← Polynomial.leadingCoeff, Q.charpoly_monic.leadingCoeff, sub_self]
          exact Polynomial.leadingCoeff_ne_zero.mpr hq0
            (by rw [Polynomial.leadingCoeff, heq_deg, hcoeff])
      have hQn : Q ^ n = -(Polynomial.aeval Q q) := by
        have h1 := congrArg (Polynomial.aeval Q) (show Polynomial.X ^ n = -q + p by simp [q])
        simpa [p, Q.aeval_self_charpoly] using h1
      rw [show Q ^ k = Q ^ (k - n) * Q ^ n by rw [← pow_add, Nat.sub_add_cancel hk],
        hQn, mul_neg, map_neg, LinearMap.neg_apply]
      refine S.neg_mem ?_
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum, LinearMap.sum_apply]
      refine S.sum_mem fun i hi ↦ ?_
      rw [mul_smul_comm, map_smul, LinearMap.smul_apply, ← pow_add]
      rcases hdeg_q with hq0 | hqn
      · simp [hq0]
      · rw [Finset.mem_range] at hi
        exact S.smul_mem _ (ih (k - n + i) (by omega))

/-- Finite-bound Krylov characterization of $W_Q$ via Cayley–Hamilton: $a \in W_Q$ if and only if
$\langle Q(Q^k a), Q^k a \rangle = 0$ for all $k < n$. -/
theorem mem_isometrySubspace_iff_forall_lt_dim_pow_inner_eq_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    {hQ : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Q)‖ ≤ 1}
    {a : EuclideanSpace ℝ (Fin n)} :
    a ∈ isometrySubspace Q hQ ↔
      ∀ k < n, ⟪Q.toEuclideanLin ((Q ^ k).toEuclideanLin a), (Q ^ k).toEuclideanLin a⟫_ℝ = 0 := by
  have hQdiss : Q.IsDissipative :=
    Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mpr hQ
  rw [mem_isometrySubspace_iff_forall_pow_inner_eq_zero]
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rw [← add_transpose_toEuclideanLin_eq_zero_iff_inner_eq_zero_of_isDissipative hQdiss,
    ← LinearMap.mem_ker]
  have hspan : Submodule.span ℝ ((fun j : Fin n ↦ (Q ^ (j : ℕ)).toEuclideanLin a) '' Set.univ) ≤
      LinearMap.ker ((Q + Qᵀ).toEuclideanLin) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, _, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker,
      add_transpose_toEuclideanLin_eq_zero_iff_inner_eq_zero_of_isDissipative hQdiss]
    exact h j.1 j.2
  exact hspan (pow_toEuclideanLin_mem_span_range_lt_dim Q a k)

end IsometrySubspace

/-! ### Strict Lumer–Phillips Contraction Characterizations and Normal-Matrix Case -/

section StrictLumerPhillips

open scoped Matrix.Norms.L2Operator

/-- For an arbitrary real $n \times n$ matrix $Q$, strict contraction $\|\exp(x Q)\| < 1$ for all
$x > 0$ holds if and only if $Q$ generates a contractive semigroup ($\|\exp(x Q)\| \le 1$ for all
$x \ge 0$) whose isometric subspace $W_Q$ is trivial. -/
theorem forall_pos_norm_exp_smul_lt_one_iff_isometrySubspace_eq_bot {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1) ↔
      ∃ hQ : (∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1),
        isometrySubspace Q hQ = ⊥ := by
  refine ⟨fun hstrict ↦ ?_, fun ⟨hQ, hbot⟩ x hx ↦ ?_⟩
  · have hQ : ∀ x : ℝ, 0 ≤ x → ‖exp (x • Q)‖ ≤ 1 := fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · rw [zero_smul, exp_zero]; exact Matrix.l2_opNorm_one_le
      · exact (hstrict x hpos).le
    refine ⟨hQ, (Submodule.eq_bot_iff _).mpr fun a ha ↦ ?_⟩
    by_contra ha_ne
    have heq : ‖(exp ((1 : ℝ) • Q)).toEuclideanLin a‖ = ‖a‖ :=
      mem_isometrySubspace_iff.mp ha 1 zero_le_one
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp ((1 : ℝ) • Q))).le_opNorm a
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
    change ‖(exp ((1 : ℝ) • Q)).toEuclideanLin a‖ ≤ ‖exp ((1 : ℝ) • Q)‖ * ‖a‖ at hle
    linarith [heq ▸ hle, mul_lt_mul_of_pos_right (hstrict 1 zero_lt_one) (norm_pos_iff.mpr ha_ne)]
  · refine lt_of_le_of_ne (hQ x hx.le) fun heq ↦ ?_
    obtain ⟨a, ha_norm, hTa⟩ := exists_unit_vec_norm_toEuclideanLin_eq_one heq
    have ha_mem : a ∈ isometrySubspace Q hQ :=
      (mem_isometrySubspace_iff_of_pos hx).mpr (hTa.trans ha_norm.symm)
    rw [hbot, Submodule.mem_bot] at ha_mem
    simp [ha_mem] at ha_norm

/-- Finite-horizon Krylov characterization of strict contraction via Cayley–Hamilton: for any real
$n \times n$ matrix $Q$, $\|\exp(x Q)\| < 1$ for all $x > 0$ holds if and only if $Q$ is
dissipative and for every $a \ne 0$ there exists $k < n$ with
$\langle Q(Q^k a), Q^k a \rangle < 0$. -/
theorem forall_pos_norm_exp_smul_lt_one_iff_lt_dim {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1) ↔
      Q.IsDissipative ∧
        ∀ a : EuclideanSpace ℝ (Fin n), a ≠ 0 →
          ∃ k < n, ⟪Q.toEuclideanLin ((Q ^ k).toEuclideanLin a),
            (Q ^ k).toEuclideanLin a⟫_ℝ < 0 := by
  rw [forall_pos_norm_exp_smul_lt_one_iff_isometrySubspace_eq_bot]
  refine ⟨fun ⟨hQ, hbot⟩ ↦ ?_, fun ⟨hQdiss, horbit⟩ ↦ ?_⟩
  · have hQdiss : Q.IsDissipative :=
      Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mpr hQ
    refine ⟨hQdiss, fun a ha_ne ↦ ?_⟩
    have ha_not : a ∉ isometrySubspace Q hQ := by rw [hbot, Submodule.mem_bot]; exact ha_ne
    rw [mem_isometrySubspace_iff_forall_lt_dim_pow_inner_eq_zero] at ha_not
    push Not at ha_not
    rcases ha_not with ⟨k, hk_lt_n, hk_ne⟩
    refine ⟨k, hk_lt_n, lt_of_le_of_ne ?_ hk_ne⟩
    rw [real_inner_comm]; exact Matrix.isDissipative_iff.mp hQdiss _
  · have hQ : ∀ x : ℝ, 0 ≤ x → ‖exp (x • Q)‖ ≤ 1 :=
      Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp hQdiss
    refine ⟨hQ, (Submodule.eq_bot_iff _).mpr fun a ha ↦ ?_⟩
    by_contra ha_ne
    obtain ⟨k, hk_lt_n, hk_lt⟩ := horbit a ha_ne
    exact hk_lt.ne ((mem_isometrySubspace_iff_forall_lt_dim_pow_inner_eq_zero.mp ha) k hk_lt_n)

/-- Exact generator-level characterization of strict contraction for an arbitrary real $n \times n$
matrix $Q$: $\|\exp(x Q)\| < 1$ for all $x > 0$ if and only if $Q$ is dissipative and no nonzero
vector has vanishing quadratic form along its entire Krylov orbit $\{Q^k a : k \in \mathbb{N}\}$. -/
theorem forall_pos_norm_exp_smul_lt_one_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1) ↔
      Q.IsDissipative ∧
        ∀ a : EuclideanSpace ℝ (Fin n), a ≠ 0 →
          ∃ k : ℕ, ⟪Q.toEuclideanLin ((Q ^ k).toEuclideanLin a),
            (Q ^ k).toEuclideanLin a⟫_ℝ < 0 := by
  rw [forall_pos_norm_exp_smul_lt_one_iff_lt_dim]
  refine ⟨fun ⟨hQdiss, h⟩ ↦ ⟨hQdiss, fun a ha ↦ let ⟨k, _, hk⟩ := h a ha; ⟨k, hk⟩⟩,
    fun ⟨hQdiss, h⟩ ↦ ⟨hQdiss, fun a ha ↦ ?_⟩⟩
  by_contra hall
  push Not at hall
  have hQ : ∀ x : ℝ, 0 ≤ x → ‖exp (x • Q)‖ ≤ 1 :=
    Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp hQdiss
  have ha_mem : a ∈ isometrySubspace Q hQ := by
    rw [mem_isometrySubspace_iff_forall_lt_dim_pow_inner_eq_zero]
    intro k hk
    refine le_antisymm ?_ (hall k hk)
    rw [real_inner_comm]; exact Matrix.isDissipative_iff.mp hQdiss _
  obtain ⟨k, hk_lt⟩ := h a ha
  exact hk_lt.ne ((mem_isometrySubspace_iff_forall_pow_inner_eq_zero.mp ha_mem) k)

/-- If a real $n \times n$ matrix $Q$ satisfies $\langle Q a, a \rangle < 0$ for every nonzero
vector $a \in \mathbb{R}^n$, then $\|\exp(x Q)\| < 1$ for every $x > 0$. -/
theorem norm_exp_smul_lt_one_of_inner_lt_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ a : EuclideanSpace ℝ (Fin n), a ≠ 0 → ⟪Q.toEuclideanLin a, a⟫_ℝ < 0) :
    ∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1 := by
  refine (forall_pos_norm_exp_smul_lt_one_iff Q).mpr ⟨?_, fun a ha ↦ ⟨0, ?_⟩⟩
  · rw [Matrix.isDissipative_iff]
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [real_inner_comm]; exact (hQ a ha).le
  · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using hQ a ha

/-- Continuous-linear-map form of `norm_exp_smul_lt_one_of_inner_lt_zero`. -/
theorem norm_toEuclideanCLM_exp_smul_lt_one_of_inner_lt_zero {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ a : EuclideanSpace ℝ (Fin n), a ≠ 0 → ⟪Q.toEuclideanLin a, a⟫_ℝ < 0) :
    ∀ x : ℝ, 0 < x → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (exp (x • Q))‖ < 1 := by
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using norm_exp_smul_lt_one_of_inner_lt_zero Q hQ

/-- For a normal real $n \times n$ matrix $Q$ (`Commute Q Qᵀ`), $\|\exp(x Q)\| < 1$ for all $x > 0$
is equivalent to $\langle Q a, a \rangle < 0$ for all nonzero $a \in \mathbb{R}^n$. -/
theorem forall_pos_norm_exp_smul_lt_one_iff_of_commute_transpose {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hcomm : Commute Q Qᵀ) :
    (∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1) ↔
      ∀ a : EuclideanSpace ℝ (Fin n), a ≠ 0 → ⟪Q.toEuclideanLin a, a⟫_ℝ < 0 := by
  refine ⟨fun hstrict a ha_ne ↦ ?_, norm_exp_smul_lt_one_of_inner_lt_zero Q⟩
  rcases (forall_pos_norm_exp_smul_lt_one_iff Q).mp hstrict with ⟨hQdiss, horbit⟩
  have hle : ⟪Q.toEuclideanLin a, a⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]; exact Matrix.isDissipative_iff.mp hQdiss a
  refine lt_of_le_of_ne hle ?_
  intro hzero
  have hker0 : (Q + Qᵀ).toEuclideanLin a = 0 :=
    (add_transpose_toEuclideanLin_eq_zero_iff_inner_eq_zero_of_isDissipative hQdiss a).mpr hzero
  have hcomm_sum : Commute (Q + Qᵀ) Q := (Commute.refl Q).add_left hcomm.symm
  have hall : ∀ k : ℕ, ⟪Q.toEuclideanLin ((Q ^ k).toEuclideanLin a),
      (Q ^ k).toEuclideanLin a⟫_ℝ = 0 := fun k ↦ by
    rw [← add_transpose_toEuclideanLin_eq_zero_iff_inner_eq_zero_of_isDissipative hQdiss]
    calc (Q + Qᵀ).toEuclideanLin ((Q ^ k).toEuclideanLin a)
        = ((Q + Qᵀ) * Q ^ k).toEuclideanLin a := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = (Q ^ k * (Q + Qᵀ)).toEuclideanLin a := by rw [(hcomm_sum.pow_right k).eq]
      _ = (Q ^ k).toEuclideanLin ((Q + Qᵀ).toEuclideanLin a) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = 0 := by rw [hker0, map_zero]
  obtain ⟨k, hk_lt⟩ := horbit a ha_ne
  exact hk_lt.ne (hall k)

/-! ### Non-Normal $2 \times 2$ Counterexample to the Unqualified Converse -/

/-- The damped-oscillator matrix $Q = \begin{pmatrix} 0 & 1 \\ -1 & -1 \end{pmatrix}$ is a real
$2 \times 2$ dissipative matrix satisfying $\|\exp(x Q)\| < 1$ for every $x > 0$ while
$\langle Q e_0, e_0 \rangle = 0$ on the nonzero basis vector $e_0 = (1, 0)^\mathsf{T}$, showing
that strict semigroup contraction does not in general force $\langle Q a, a \rangle < 0$ on every
nonzero vector when $Q$ is non-normal. -/
theorem exists_forall_pos_norm_exp_smul_lt_one_and_inner_eq_zero_fin_two :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Q.IsDissipative ∧
      (∀ x : ℝ, 0 < x → ‖NormedSpace.exp (x • Q)‖ < 1) ∧
      ∃ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 ∧ ⟪Q.toEuclideanLin a, a⟫_ℝ = 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else -1)
  have hquad : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪Q.toEuclideanLin v, v⟫_ℝ = -(v 1) ^ 2 := by
    intro v
    rw [real_inner_comm, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q, Matrix.of_apply,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    ring
  have hQdiss : Q.IsDissipative := by
    rw [Matrix.isDissipative_iff]
    intro v
    rw [real_inner_comm, hquad v]
    nlinarith [sq_nonneg (v 1)]
  have horbit : ∀ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 →
      ∃ k : ℕ, ⟪Q.toEuclideanLin ((Q ^ k).toEuclideanLin a), (Q ^ k).toEuclideanLin a⟫_ℝ < 0 := by
    intro a ha_ne
    by_cases ha1 : a 1 ≠ 0
    · refine ⟨0, ?_⟩
      have h0 : (Q ^ 0).toEuclideanLin a = a := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      rw [h0, hquad a]
      nlinarith [sq_pos_of_ne_zero ha1]
    · push Not at ha1
      have ha0 : a 0 ≠ 0 := fun ha0 ↦ ha_ne <| by ext i; fin_cases i <;> assumption
      refine ⟨1, ?_⟩
      have hQa1 : (Q.toEuclideanLin a) 1 = -a 0 := by
        simp [Q, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha1]
      rw [pow_one, hquad (Q.toEuclideanLin a), hQa1]
      nlinarith [sq_pos_of_ne_zero ha0]
  have hstrict : ∀ x : ℝ, 0 < x → ‖exp (x • Q)‖ < 1 :=
    (forall_pos_norm_exp_smul_lt_one_iff Q).mpr ⟨hQdiss, horbit⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖e₀‖ = 1 := by simp [e₀]
    simp [h0] at hn
  have he₀_inner : ⟪Q.toEuclideanLin e₀, e₀⟫_ℝ = 0 := by
    rw [hquad e₀]
    have he₀1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
    rw [he₀1]; norm_num
  exact ⟨Q, hQdiss, hstrict, e₀, he₀_ne, he₀_inner⟩

end StrictLumerPhillips

end Papers.arxiv_2305_14015
