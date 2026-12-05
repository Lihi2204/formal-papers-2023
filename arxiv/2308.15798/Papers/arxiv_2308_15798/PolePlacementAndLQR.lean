module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Midhun T. Augustine, "A Note on Linear
   Quadratic Regulator and Kalman Filter", arXiv:2308.15798, https://arxiv.org/abs/2308.15798.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import PaperLib.Analysis.Matrix.LinearPerturbation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Pole Placement and Finite-Horizon Linear Quadratic Regulator

Formalization of Section 2 (equations (1)–(4)) and Section 2.1 (equations (5)–(12), Algorithms 1
and 2) of Midhun T. Augustine, *A Note on Linear Quadratic Regulator and Kalman Filter*
(`arXiv:2308.15798`), built on canonical `Matrix` and `ProbabilityTheory.lqrCostToGoTV` carriers
under standard Lean axioms:

- Discrete-time linear time-varying (LTV) and linear time-invariant (LTI) state-space dynamics
  `tvControlTrajectory`, closed-loop state feedback `ltiClosedLoop_eq_pow_mulVec`, and affine
  reference-regulation coordinate shift `ltiReferenceRegulation_shift`.
- The Mayne–Murdoch diagonal pole-placement gain formula `mayneMurdochGain` and characteristic
  polynomial assignment `charpoly_diagonal_sub_vecMulVec_mayneMurdoch`.
- Finite-horizon LTV quadratic cost `tvLqrFiniteCost`, cost-to-go `tvLqrCostToGo`, backward
  Riccati recursion `lqrBackwardRecursion` (Algorithm 1), control Hessian positive definiteness
  `posDef_tvLqrControlHessian`, forward optimal closed-loop simulation `lqrForwardSimulation`
  (Algorithm 2), finite-horizon completion of squares, global optimality, uniqueness, and
  time-invariant specialization to `Matrix.lqrOptimalControl`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2308_15798

/-! ### Private algebraic and quadratic-form helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma nat_backward_ind {P : ℕ → Prop} (N : ℕ) (hbase : ∀ s, N ≤ s → P s)
    (hstep : ∀ s < N, P (s + 1) → P s) (t : ℕ) : P t := by
  obtain ⟨d, hd⟩ : ∃ d, N - t = d := ⟨N - t, rfl⟩
  induction d generalizing t with
  | zero => exact hbase t (Nat.sub_eq_zero_iff_le.mp hd)
  | succ d ih =>
    have ht : t < N := by omega
    exact hstep t ht (ih (t + 1) (by omega))

end PrivateHelpers

/-! ### Discrete-time LTV and LTI state-feedback kinematics (equations (1)–(3)) -/

section StateFeedbackKinematics

/-- Discrete-time linear time-varying (LTV) state trajectory
$x_{k+1} = A_k x_k + B_k u_k$ initialized at $x_0$. -/
def tvControlTrajectory {n m R : Type*} [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring R]
    (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) :
    ℕ → n → R
  | 0 => x₀
  | k + 1 =>
      let xk := tvControlTrajectory A B x₀ u k
      A k *ᵥ xk + B k *ᵥ u k

/-- Structural recursion characterization of `tvControlTrajectory`. -/
theorem tvControlTrajectory_def {n m R : Type*} [Fintype n] [Fintype m]
    [NonUnitalNonAssocSemiring R] (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R)
    (x₀ : n → R) (u : ℕ → m → R) :
    tvControlTrajectory A B x₀ u = Nat.rec x₀ (fun k xk ↦ A k *ᵥ xk + B k *ᵥ u k) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    change A k *ᵥ tvControlTrajectory A B x₀ u k + B k *ᵥ u k = _
    rw [ih]

/-- At initial time $k = 0$, `tvControlTrajectory` equals $x_0$. -/
@[simp]
lemma tvControlTrajectory_zero {n m R : Type*} [Fintype n] [Fintype m]
    [NonUnitalNonAssocSemiring R] (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R)
    (x₀ : n → R) (u : ℕ → m → R) :
    tvControlTrajectory A B x₀ u 0 = x₀ := by
  rw [tvControlTrajectory_def]; rfl

/-- One-step LTV state update $x_{k+1} = A_k x_k + B_k u_k$. -/
@[simp]
lemma tvControlTrajectory_succ {n m R : Type*} [Fintype n] [Fintype m]
    [NonUnitalNonAssocSemiring R] (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R)
    (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    tvControlTrajectory A B x₀ u (k + 1) =
      A k *ᵥ tvControlTrajectory A B x₀ u k + B k *ᵥ u k := by
  rw [tvControlTrajectory_def]

/-- Trajectory congruence: if two control sequences agree strictly before step $N$, they produce
the same LTV state at step $N$. -/
theorem tvControlTrajectory_congr {n m R : Type*} [Fintype n] [Fintype m]
    [NonUnitalNonAssocSemiring R] {A : ℕ → Matrix n n R} {B : ℕ → Matrix n m R}
    {x₀ : n → R} {u v : ℕ → m → R} {N : ℕ} (huv : ∀ k < N, u k = v k) :
    tvControlTrajectory A B x₀ u N = tvControlTrajectory A B x₀ v N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [tvControlTrajectory_succ, tvControlTrajectory_succ,
      ih (fun k hk ↦ huv k (Nat.lt_succ_of_lt hk)), huv N (Nat.lt_succ_self N)]

/-- Specialization of `tvControlTrajectory` to constant system matrices $(A, B)$ recovers
`Matrix.controlTrajectory`. -/
theorem tvControlTrajectory_const {n m R : Type*} [Fintype n] [Fintype m] [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    tvControlTrajectory (fun _ ↦ A) (fun _ ↦ B) x₀ u k =
      Matrix.controlTrajectory A B x₀ u k := by
  induction k with
  | zero => simp
  | succ k ih => rw [tvControlTrajectory_succ, Matrix.controlTrajectory_succ, ih]

/-- Closed-loop LTI state evolution under linear state feedback $u_k = -K x_k$:
$x_k = (A - B K)^k x_0$ (equations (2)–(3)). -/
theorem ltiClosedLoop_eq_pow_mulVec {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (K : Matrix m n R) (x₀ : n → R) (k : ℕ) :
    Matrix.controlTrajectory A B x₀ (fun j ↦ -(K *ᵥ (((A - B * K) ^ j) *ᵥ x₀))) k =
      ((A - B * K) ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ih, pow_succ', ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg, Matrix.mulVec_neg,
      ← sub_eq_add_neg, Matrix.mulVec_mulVec]

/-- Closed-loop LTI state evolution stated for any control sequence satisfying $u_k = -K x_k$. -/
theorem ltiClosedLoop_of_feedback_eq {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (K : Matrix m n R) (x₀ : n → R)
    {u : ℕ → m → R} (hu : ∀ k, u k = -(K *ᵥ Matrix.controlTrajectory A B x₀ u k)) (k : ℕ) :
    Matrix.controlTrajectory A B x₀ u k = ((A - B * K) ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, hu k, ih, pow_succ', ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg, Matrix.mulVec_neg,
      ← sub_eq_add_neg, Matrix.mulVec_mulVec]

/-- Coordinate shift for nonzero reference regulation: if $(x_r, u_r)$ satisfies the equilibrium
relation $x_r = A x_r + B u_r$, then $\bar{x}_k = x_k - x_r$ evolves as an unshifted LTI
trajectory driven by $\bar{u}_k = u_k - u_r$. -/
theorem ltiReferenceRegulation_shift {n m R : Type*} [Fintype n] [Fintype m] [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R) {xᵣ : n → R} {uᵣ : m → R}
    (heq : xᵣ = A *ᵥ xᵣ + B *ᵥ uᵣ) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    Matrix.controlTrajectory A B x₀ u k - xᵣ =
      Matrix.controlTrajectory A B (x₀ - xᵣ) (fun j ↦ u j - uᵣ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, ← ih]
    conv_lhs => rw [heq]
    simp only [Matrix.mulVec_sub]
    abel

end StateFeedbackKinematics

/-! ### Mayne–Murdoch diagonal pole-placement formula (equation (4)) -/

section MayneMurdoch

/-- The Mayne–Murdoch diagonal state-feedback gain vector $K \in \mathbb{F}^n$ assigning
closed-loop eigenvalues $\mu_1, \dots, \mu_n$ to a diagonal single-input system
$(\mathrm{diag}(\lambda), B)$ with distinct open-loop eigenvalues $\lambda_1, \dots, \lambda_n$
(equation (4)):
$$K_i = \frac{1}{B_i}
  \frac{\prod_{j} (\lambda_i - \mu_j)}{\prod_{j \neq i} (\lambda_i - \lambda_j)}.$$ -/
def mayneMurdochGain {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜]
    (lam mu B : n → 𝕜) (i : n) : 𝕜 :=
  (B i)⁻¹ * ((∏ j : n, (lam i - mu j)) / (∏ j ∈ Finset.univ.erase i, (lam i - lam j)))

/-- Definitional formula for `mayneMurdochGain`. -/
theorem mayneMurdochGain_def {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜]
    (lam mu B : n → 𝕜) :
    mayneMurdochGain lam mu B = fun i ↦
      (B i)⁻¹ * ((∏ j : n, (lam i - mu j)) /
        (∏ j ∈ Finset.univ.erase i, (lam i - lam j))) := by
  funext i; rw [mayneMurdochGain]

/-- Entrywise evaluation of `mayneMurdochGain`. -/
@[simp]
lemma mayneMurdochGain_apply {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜]
    (lam mu B : n → 𝕜) (i : n) :
    mayneMurdochGain lam mu B i =
      (B i)⁻¹ * ((∏ j : n, (lam i - mu j)) /
        (∏ j ∈ Finset.univ.erase i, (lam i - lam j))) := by
  rw [mayneMurdochGain]

private lemma det_diagonal_sub_add_vecMulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [Field 𝕜] (lam B K : n → 𝕜) (i : n) (hBi : B i ≠ 0) :
    (Matrix.diagonal (fun j ↦ lam i - lam j) + Matrix.vecMulVec B K).det =
      (B i * K i) * ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
  let M : Matrix n n 𝕜 := Matrix.diagonal (fun j ↦ lam i - lam j) + Matrix.vecMulVec B K
  let M' : Matrix n n 𝕜 := fun r c ↦ if r = i then B i * K c else if r = c then lam i - lam r else 0
  have hM'_det : M'.det = (B i * K i) * ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
    rw [Matrix.det_apply]
    have hsingle : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        σ ≠ 1 → Equiv.Perm.sign σ • ∏ c : n, M' (σ c) c = 0 := by
      intro σ _ hσ
      have hex : ∃ c : n, σ c ≠ i ∧ σ c ≠ c := by
        by_contra hall
        push Not at hall
        have hfix_i : σ i = i := by
          by_contra hσi
          exact hσi (hall i hσi)
        apply hσ; ext c
        by_cases hci : c = i
        · exact hci ▸ hfix_i
        · have hσc_ne_i : σ c ≠ i := fun h ↦ hci (σ.injective (h.trans hfix_i.symm))
          exact hall c hσc_ne_i
      rcases hex with ⟨c, hσci, hσcc⟩
      have hzero : M' (σ c) c = 0 := by simp [M', hσci, hσcc]
      have hprod0 : ∏ c : n, M' (σ c) c = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c) hzero
      rw [hprod0, smul_zero]
    rw [Finset.sum_eq_single 1 hsingle (fun h ↦ absurd (Finset.mem_univ 1) h),
      Equiv.Perm.sign_one, one_smul]
    have hprod : ∏ c : n, M' c c = (B i * K i) * ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [M']
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [M', hji]
    simpa only [Equiv.Perm.coe_one, id_eq] using hprod
  let blend : Finset n → Matrix n n 𝕜 := fun S r c ↦ if r ∈ S then M r c else M' r c
  have hrow_reduce : ∀ S : Finset n, i ∉ S → (blend S).det = M'.det := by
    intro S hiS
    induction S using Finset.induction_on with
    | empty =>
      have hemp : blend ∅ = M' := by ext r c; simp [blend]
      rw [hemp]
    | @insert a S haS ih =>
      have hai : a ≠ i := fun h ↦ hiS (h ▸ Finset.mem_insert_self a S)
      have hiS' : i ∉ S := fun h ↦ hiS (Finset.mem_insert_of_mem h)
      have hupd : blend (insert a S) =
          (blend S).updateRow a ((blend S) a + (B a * (B i)⁻¹) • (blend S) i) := by
        ext r c
        rw [Matrix.updateRow_apply]
        by_cases hra : r = a
        · subst hra
          simp only [blend, Finset.mem_insert_self, ↓reduceIte, haS, hiS', Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          simp only [M, M', Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
            ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hai]
          calc (if r = c then lam i - lam r else 0) + B r * K c
              = (if r = c then lam i - lam r else 0) + B r * ((B i)⁻¹ * B i) * K c := by
                  rw [inv_mul_cancel₀ hBi]; ring
            _ = (if r = c then lam i - lam r else 0) + B r * (B i)⁻¹ * (B i * K c) := by ring
        · simp [blend, hra]
      rw [hupd, Matrix.det_updateRow_add_smul_self (blend S) hai, ih hiS']
  have hM_eq : M = blend (Finset.univ.erase i) := by
    ext r c
    by_cases hri : r = i
    · subst hri; simp [blend, M, M', Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    · simp [blend, hri]
  change M.det = _
  rw [hM_eq, hrow_reduce (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ), hM'_det]

/-- **Characteristic polynomial assignment for the Mayne–Murdoch formula**: for a diagonal
single-input system $(\mathrm{diag}(\lambda), B)$ with pairwise distinct open-loop eigenvalues
$\lambda_i$ and nonzero input entries $B_i \neq 0$, the closed-loop matrix
$\mathrm{diag}(\lambda) - B K^T$ with $K = \mathrm{mayneMurdochGain}\ \lambda\ \mu\ B$ has
characteristic polynomial $\prod_j (X - \mu_j)$ (equation (4)). -/
theorem charpoly_diagonal_sub_vecMulVec_mayneMurdoch {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [Field 𝕜] {lam mu B : n → 𝕜}
    (hlam : Pairwise (fun i j ↦ lam i ≠ lam j)) (hB : ∀ i : n, B i ≠ 0) :
    (Matrix.diagonal lam - Matrix.vecMulVec B (mayneMurdochGain lam mu B)).charpoly =
      ∏ j : n, (Polynomial.X - Polynomial.C (mu j)) := by
  classical
  let K := mayneMurdochGain lam mu B
  let p : Polynomial 𝕜 := (Matrix.diagonal lam - Matrix.vecMulVec B K).charpoly
  let q : Polynomial 𝕜 := ∏ j : n, (Polynomial.X - Polynomial.C (mu j))
  by_cases hn : IsEmpty n
  · have hp : p = 1 := Matrix.charpoly_isEmpty
    have hq : q = 1 := Finset.prod_eq_one fun j _ ↦ False.elim (hn.false j)
    exact hp.trans hq.symm
  · rw [not_isEmpty_iff] at hn
    have hp_monic : p.Monic := Matrix.charpoly_monic _
    have hq_monic : q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (mu j)
    have hp_deg : p.natDegree = Fintype.card n := Matrix.charpoly_natDegree_eq_dim _
    have hq_deg : q.natDegree = Fintype.card n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (mu j)]
      simp
    have heval : ∀ i : n, p.eval (lam i) = q.eval (lam i) := by
      intro i
      have hpe : p.eval (lam i) =
          (Matrix.scalar n (lam i) - (Matrix.diagonal lam - Matrix.vecMulVec B K)).det :=
        Matrix.eval_charpoly _ (lam i)
      have hmat : Matrix.scalar n (lam i) - (Matrix.diagonal lam - Matrix.vecMulVec B K) =
          Matrix.diagonal (fun j ↦ lam i - lam j) + Matrix.vecMulVec B K := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
            Matrix.vecMulVec_apply, Matrix.add_apply]
          ring
        · simp [Matrix.scalar_apply, hrc, Matrix.vecMulVec_apply]
      rw [hpe, hmat, det_diagonal_sub_add_vecMulVec_eq lam B K i (hB i)]
      have hden_ne : (∏ j ∈ Finset.univ.erase i, (lam i - lam j)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        exact sub_ne_zero.mpr (hlam hji.symm)
      dsimp only [K]
      rw [mayneMurdochGain_apply, ← mul_assoc, mul_inv_cancel₀ (hB i), one_mul,
        div_mul_cancel₀ _ hden_ne]
      simp [q, Polynomial.eval_prod]
    have hsub_zero : p - q = 0 := by
      by_contra hpq
      have hdeg_eq : p.degree = q.degree := by
        rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero,
          Polynomial.degree_eq_natDegree hq_monic.ne_zero, hp_deg, hq_deg]
      have hsub_deg_lt : (p - q).degree < p.degree :=
        Polynomial.degree_sub_lt_left hdeg_eq hp_monic.ne_zero
          (hp_monic.leadingCoeff.trans hq_monic.leadingCoeff.symm)
      have hsub_natDeg : (p - q).natDegree < Fintype.card n := by
        rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero, hp_deg] at hsub_deg_lt
        exact (Polynomial.natDegree_lt_iff_degree_lt hpq).mpr hsub_deg_lt
      have hsub_eval : ∀ i : n, (p - q).eval (lam i) = 0 := fun i ↦ by simp [heval i]
      have hsub_roots : ∀ i : n, lam i ∈ (p - q).roots := fun i ↦
        (Polynomial.mem_roots hpq).mpr (hsub_eval i)
      have hcard_le : Fintype.card n ≤ (p - q).roots.card := by
        have hnodup : (Finset.univ.val.map lam).Nodup :=
          Multiset.Nodup.map (fun _ _ hab ↦ hlam.eq (not_not.mpr hab)) Finset.univ.nodup
        have hmap : (Finset.univ.val.map lam) ≤ (p - q).roots := by
          rw [Multiset.le_iff_count]
          intro a
          by_cases ha : ∃ i : n, lam i = a
          · rcases ha with ⟨i, rfl⟩
            have hmem : lam i ∈ Finset.univ.val.map lam :=
              Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
            rw [Multiset.nodup_iff_count_eq_one.mp hnodup (lam i) hmem]
            exact Multiset.one_le_count_iff_mem.mpr (hsub_roots i)
          · push Not at ha
            have hnotmem : a ∉ Finset.univ.val.map lam := by
              rw [Multiset.mem_map]; rintro ⟨i, _, hia⟩; exact ha i hia
            rw [Multiset.count_eq_zero_of_notMem hnotmem]
            exact Nat.zero_le _
        simpa using Multiset.card_le_card hmap
      exact not_lt_of_ge hcard_le (lt_of_le_of_lt (Polynomial.card_roots' (p - q)) hsub_natDeg)
    exact sub_eq_zero.mp hsub_zero

end MayneMurdoch

/-! ### Finite-horizon LTV LQR dynamic programming (equations (5)–(12), Algorithms 1 & 2) -/

section FiniteHorizonLTVLQR

/-- Finite-horizon discrete-time LTV LQR quadratic cost functional (equation (5)):
$$J(x_0, u) = x_N^T Q_N x_N + \sum_{k=0}^{N-1} \left(x_k^T Q_k x_k + u_k^T R_k u_k\right).$$ -/
def tvLqrFiniteCost {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N,
      (tvControlTrajectory A B x₀ u k ⬝ᵥ (Q k *ᵥ tvControlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R k *ᵥ u k))) +
    tvControlTrajectory A B x₀ u N ⬝ᵥ (QN *ᵥ tvControlTrajectory A B x₀ u N)

/-- Definitional sum formula for `tvLqrFiniteCost`. -/
theorem tvLqrFiniteCost_def {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Q R QN N x₀ u =
      (∑ k ∈ Finset.range N,
          (tvControlTrajectory A B x₀ u k ⬝ᵥ (Q k *ᵥ tvControlTrajectory A B x₀ u k) +
            u k ⬝ᵥ (R k *ᵥ u k))) +
        tvControlTrajectory A B x₀ u N ⬝ᵥ (QN *ᵥ tvControlTrajectory A B x₀ u N) := by
  rw [tvLqrFiniteCost]

/-- At horizon $N = 0$, `tvLqrFiniteCost` reduces to the terminal quadratic cost $x_0^T Q_N x_0$. -/
@[simp]
lemma tvLqrFiniteCost_zero {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Q R QN 0 x₀ u = x₀ ⬝ᵥ (QN *ᵥ x₀) := by
  simp [tvLqrFiniteCost_def]

/-- One-step horizon extension for `tvLqrFiniteCost` at `N + 1`. -/
theorem tvLqrFiniteCost_succ {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Q R QN (N + 1) x₀ u =
      (∑ k ∈ Finset.range N,
          (tvControlTrajectory A B x₀ u k ⬝ᵥ (Q k *ᵥ tvControlTrajectory A B x₀ u k) +
            u k ⬝ᵥ (R k *ᵥ u k))) +
        (tvControlTrajectory A B x₀ u N ⬝ᵥ (Q N *ᵥ tvControlTrajectory A B x₀ u N) +
          u N ⬝ᵥ (R N *ᵥ u N) +
          tvControlTrajectory A B x₀ u (N + 1) ⬝ᵥ
            (QN *ᵥ tvControlTrajectory A B x₀ u (N + 1))) := by
  rw [tvLqrFiniteCost_def, Finset.sum_range_succ, add_assoc]

/-- Cost-to-go functional $V_k$ accumulated from step $k$ to horizon $N$ (equation (6)). -/
def tvLqrCostToGo {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico k N,
      (tvControlTrajectory A B x₀ u j ⬝ᵥ (Q j *ᵥ tvControlTrajectory A B x₀ u j) +
        u j ⬝ᵥ (R j *ᵥ u j))) +
    tvControlTrajectory A B x₀ u N ⬝ᵥ (QN *ᵥ tvControlTrajectory A B x₀ u N)

/-- Definitional formula for `tvLqrCostToGo`. -/
theorem tvLqrCostToGo_def {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    tvLqrCostToGo A B Q R QN N x₀ u k =
      (∑ j ∈ Finset.Ico k N,
          (tvControlTrajectory A B x₀ u j ⬝ᵥ (Q j *ᵥ tvControlTrajectory A B x₀ u j) +
            u j ⬝ᵥ (R j *ᵥ u j))) +
        tvControlTrajectory A B x₀ u N ⬝ᵥ (QN *ᵥ tvControlTrajectory A B x₀ u N) := by
  rw [tvLqrCostToGo]

/-- Terminal boundary condition $V_N = x_N^T Q_N x_N$ (equation (6)). -/
@[simp]
lemma tvLqrCostToGo_self {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrCostToGo A B Q R QN N x₀ u N =
      tvControlTrajectory A B x₀ u N ⬝ᵥ (QN *ᵥ tvControlTrajectory A B x₀ u N) := by
  simp [tvLqrCostToGo_def]

/-- Initial cost-to-go equals total finite-horizon cost: $V_0 = J$ (line 104). -/
theorem tvLqrCostToGo_zero_eq_tvLqrFiniteCost {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrCostToGo A B Q R QN N x₀ u 0 = tvLqrFiniteCost A B Q R QN N x₀ u := by
  simp [tvLqrCostToGo_def, tvLqrFiniteCost_def, Nat.Ico_zero_eq_range]

/-- Backward Bellman identity for cost-to-go $V_k = x_k^T Q_k x_k + u_k^T R_k u_k + V_{k+1}$
for $k < N$ (equation (6)). -/
theorem tvLqrCostToGo_succ {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    {N k : ℕ} (hk : k < N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrCostToGo A B Q R QN N x₀ u k =
      tvControlTrajectory A B x₀ u k ⬝ᵥ (Q k *ᵥ tvControlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R k *ᵥ u k) +
        tvLqrCostToGo A B Q R QN N x₀ u (k + 1) := by
  rw [tvLqrCostToGo_def, Finset.sum_eq_sum_Ico_succ_bot hk, tvLqrCostToGo_def, add_assoc]

/-- **Algorithm 1 (LQR: Backward recursion)**: computes the optimal time-varying feedback gain
$K_k = (R_k + B_k^T P_{k+1} B_k)^{-1} B_k^T P_{k+1} A_k$ (equation (10)) from the backward Riccati
matrices $P_k = \mathrm{ProbabilityTheory.lqrCostToGoTV}\ A\ B\ Q\ R\ Q_N\ N\ k$. -/
noncomputable def lqrBackwardRecursion {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N k : ℕ) : Matrix m n ℝ :=
  Matrix.lqrGain (A k) (B k) (R k) (ProbabilityTheory.lqrCostToGoTV A B Q R QN N (k + 1))

/-- Definitional formula for `lqrBackwardRecursion`. -/
theorem lqrBackwardRecursion_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N k : ℕ) :
    lqrBackwardRecursion A B Q R QN N k =
      Matrix.lqrGain (A k) (B k) (R k)
        (ProbabilityTheory.lqrCostToGoTV A B Q R QN N (k + 1)) := by
  rw [lqrBackwardRecursion]

/-- Entrywise evaluation of `lqrBackwardRecursion`. -/
@[simp]
lemma lqrBackwardRecursion_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N k : ℕ) (i : m) (j : n) :
    lqrBackwardRecursion A B Q R QN N k i j =
      Matrix.lqrGain (A k) (B k) (R k)
        (ProbabilityTheory.lqrCostToGoTV A B Q R QN N (k + 1)) i j := by
  rw [lqrBackwardRecursion_def]

/-- Positive definiteness (hence invertibility) of the control Hessian $R_k + B_k^T P_{k+1} B_k$
for all $k < N$ whenever $Q_j \succeq 0$, $R_j \succ 0$, and $Q_N \succeq 0$ (line 127). -/
theorem posDef_tvLqrControlHessian {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ j < N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hQN : QN.PosSemidef) {k : ℕ} (hk : k < N) :
    (Matrix.lqrControlHessian (B k) (R k)
      (ProbabilityTheory.lqrCostToGoTV A B Q R QN N (k + 1))).PosDef :=
  Matrix.posDef_lqrControlHessian (B k) (hR k hk)
    (ProbabilityTheory.posSemidef_lqrCostToGoTV A B hQ hR hQN (k + 1))

/-- Stabilized Joseph form of the Difference Riccati Equation (equation (12), Algorithm 1 line 6):
$P_k = Q_k + K_k^T R_k K_k + (A_k - B_k K_k)^T P_{k+1} (A_k - B_k K_k)$ for $k < N$. -/
theorem tvLqrBackwardRiccati_eq_joseph {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ j < N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hQN : QN.PosSemidef) {k : ℕ} (hk : k < N) :
    ProbabilityTheory.lqrCostToGoTV A B Q R QN N k =
      Q k + (lqrBackwardRecursion A B Q R QN N k)ᵀ * R k * lqrBackwardRecursion A B Q R QN N k +
        (A k - B k * lqrBackwardRecursion A B Q R QN N k)ᵀ *
          ProbabilityTheory.lqrCostToGoTV A B Q R QN N (k + 1) *
          (A k - B k * lqrBackwardRecursion A B Q R QN N k) := by
  rw [ProbabilityTheory.lqrCostToGoTV_of_lt A B Q R QN hk, lqrBackwardRecursion_def]
  exact Matrix.riccatiStep_eq_joseph (A k) (B k) (hQ k hk) (hR k hk)
    (ProbabilityTheory.posSemidef_lqrCostToGoTV A B hQ hR hQN (k + 1))

/-- **Algorithm 2 (Forward simulation) state trajectory**: evolves from $x_0$ via
$x_{k+1}^* = A_k x_k^* + B_k (-K_k x_k^*)$ for $k < N$ and free dynamics $A_k x_k^*$ for
$k \ge N$. -/
noncomputable def lqrForwardTrajectory {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
      let xk := lqrForwardTrajectory A B Q R QN N x₀ k
      if k < N then
        A k *ᵥ xk + B k *ᵥ (-(lqrBackwardRecursion A B Q R QN N k *ᵥ xk))
      else A k *ᵥ xk

/-- Structural recursion characterization of `lqrForwardTrajectory`. -/
theorem lqrForwardTrajectory_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) :
    lqrForwardTrajectory A B Q R QN N x₀ =
      Nat.rec x₀ (fun k xk ↦
        if k < N then
          A k *ᵥ xk + B k *ᵥ (-(lqrBackwardRecursion A B Q R QN N k *ᵥ xk))
        else A k *ᵥ xk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    change (if k < N then
        A k *ᵥ lqrForwardTrajectory A B Q R QN N x₀ k +
          B k *ᵥ (-(lqrBackwardRecursion A B Q R QN N k *ᵥ
            lqrForwardTrajectory A B Q R QN N x₀ k))
      else A k *ᵥ lqrForwardTrajectory A B Q R QN N x₀ k) = _
    rw [ih]

/-- Initial state $x_0^* = x_0$ of `lqrForwardTrajectory`. -/
@[simp]
lemma lqrForwardTrajectory_zero {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) :
    lqrForwardTrajectory A B Q R QN N x₀ 0 = x₀ := by
  rw [lqrForwardTrajectory_def]; rfl

/-- One-step recursion for `lqrForwardTrajectory` at step $k + 1$. -/
@[simp]
lemma lqrForwardTrajectory_succ {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    lqrForwardTrajectory A B Q R QN N x₀ (k + 1) =
      if k < N then
        A k *ᵥ lqrForwardTrajectory A B Q R QN N x₀ k +
          B k *ᵥ (-(lqrBackwardRecursion A B Q R QN N k *ᵥ
            lqrForwardTrajectory A B Q R QN N x₀ k))
      else A k *ᵥ lqrForwardTrajectory A B Q R QN N x₀ k := by
  rw [lqrForwardTrajectory_def]

/-- **Algorithm 2 (Forward simulation) optimal feedback control**:
$u_k^* = -K_k x_k^*$ for $k < N$ and $0$ for $k \ge N$. -/
noncomputable def lqrForwardSimulation {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (k : ℕ) : m → ℝ :=
  if k < N then
    -(lqrBackwardRecursion A B Q R QN N k *ᵥ lqrForwardTrajectory A B Q R QN N x₀ k)
  else 0

/-- Definitional piecewise formula for `lqrForwardSimulation`. -/
theorem lqrForwardSimulation_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    lqrForwardSimulation A B Q R QN N x₀ k =
      if k < N then
        -(lqrBackwardRecursion A B Q R QN N k *ᵥ lqrForwardTrajectory A B Q R QN N x₀ k)
      else 0 := by
  rw [lqrForwardSimulation]

/-- Evaluation of `lqrForwardSimulation` at $k < N$: $u_k^* = -K_k x_k^*$. -/
@[simp]
lemma lqrForwardSimulation_of_lt {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) {k : ℕ} (hk : k < N) :
    lqrForwardSimulation A B Q R QN N x₀ k =
      -(lqrBackwardRecursion A B Q R QN N k *ᵥ lqrForwardTrajectory A B Q R QN N x₀ k) := by
  rw [lqrForwardSimulation_def]; simp [hk]

/-- Evaluation of `lqrForwardSimulation` for $k \ge N$: $u_k^* = 0$. -/
@[simp]
lemma lqrForwardSimulation_of_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) {k : ℕ} (hk : N ≤ k) :
    lqrForwardSimulation A B Q R QN N x₀ k = 0 := by
  rw [lqrForwardSimulation_def]; simp [not_lt_of_ge hk]

/-- Consistency of Algorithm 2: running `tvControlTrajectory` with `lqrForwardSimulation` yields
`lqrForwardTrajectory` at every time step $k \in \mathbb{N}$. -/
theorem tvControlTrajectory_lqrForwardSimulation {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    tvControlTrajectory A B x₀ (lqrForwardSimulation A B Q R QN N x₀) k =
      lqrForwardTrajectory A B Q R QN N x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tvControlTrajectory_succ, ih, lqrForwardTrajectory_succ]
    by_cases hk : k < N <;> simp [hk, not_lt.mp]

/-- **Finite-horizon LTV LQR completion-of-squares identity** (equations (7)–(11)):
$$J(x_0, u) = x_0^T P_0 x_0 +
  \sum_{k=0}^{N-1} (u_k + K_k x_k)^T (R_k + B_k^T P_{k+1} B_k) (u_k + K_k x_k).$$ -/
theorem tvLqrFiniteCost_eq_completion_of_squares {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ j < N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hQN : QN.PosSemidef) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Q R QN N x₀ u =
      x₀ ⬝ᵥ (ProbabilityTheory.lqrCostToGoTV A B Q R QN N 0 *ᵥ x₀) +
        ∑ k ∈ Finset.range N,
          (u k + lqrBackwardRecursion A B Q R QN N k *ᵥ tvControlTrajectory A B x₀ u k) ⬝ᵥ
            (Matrix.lqrControlHessian (B k) (R k)
                (ProbabilityTheory.lqrCostToGoTV A B Q R QN N (k + 1)) *ᵥ
              (u k + lqrBackwardRecursion A B Q R QN N k *ᵥ tvControlTrajectory A B x₀ u k)) := by
  let x := tvControlTrajectory A B x₀ u
  let P := ProbabilityTheory.lqrCostToGoTV A B Q R QN N
  have hstep : ∀ k < N,
      (x k ⬝ᵥ (Q k *ᵥ x k) + u k ⬝ᵥ (R k *ᵥ u k)) =
        (x k ⬝ᵥ (P k *ᵥ x k) - x (k + 1) ⬝ᵥ (P (k + 1) *ᵥ x (k + 1))) +
          (u k + lqrBackwardRecursion A B Q R QN N k *ᵥ x k) ⬝ᵥ
            (Matrix.lqrControlHessian (B k) (R k) (P (k + 1)) *ᵥ
              (u k + lqrBackwardRecursion A B Q R QN N k *ᵥ x k)) := fun k hk ↦ by
    have hcomp := Matrix.lqr_step_completion_of_squares (A k) (B k) (Q k) (hR k hk)
      (ProbabilityTheory.posSemidef_lqrCostToGoTV A B hQ hR hQN (k + 1)) (x k) (u k)
    have hxsucc : x (k + 1) = A k *ᵥ x k + B k *ᵥ u k := tvControlTrajectory_succ A B x₀ u k
    have hPsucc : P k = Matrix.riccatiStep (A k) (B k) (Q k) (R k) (P (k + 1)) :=
      ProbabilityTheory.lqrCostToGoTV_of_lt A B Q R QN hk
    rw [hxsucc, hPsucc, lqrBackwardRecursion_def]; linarith
  have htele : ∀ M ≤ N,
      (∑ k ∈ Finset.range M, (x k ⬝ᵥ (P k *ᵥ x k) - x (k + 1) ⬝ᵥ (P (k + 1) *ᵥ x (k + 1)))) =
        x 0 ⬝ᵥ (P 0 *ᵥ x 0) - x M ⬝ᵥ (P M *ᵥ x M) := by
    intro M _
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le ‹_›)]; ring
  have hsum_eq :
      (∑ k ∈ Finset.range N, (x k ⬝ᵥ (Q k *ᵥ x k) + u k ⬝ᵥ (R k *ᵥ u k))) =
        (∑ k ∈ Finset.range N, (x k ⬝ᵥ (P k *ᵥ x k) - x (k + 1) ⬝ᵥ (P (k + 1) *ᵥ x (k + 1)))) +
          ∑ k ∈ Finset.range N,
            (u k + lqrBackwardRecursion A B Q R QN N k *ᵥ x k) ⬝ᵥ
              (Matrix.lqrControlHessian (B k) (R k) (P (k + 1)) *ᵥ
                (u k + lqrBackwardRecursion A B Q R QN N k *ᵥ x k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  rw [tvLqrFiniteCost_def]
  change (∑ k ∈ Finset.range N, (x k ⬝ᵥ (Q k *ᵥ x k) + u k ⬝ᵥ (R k *ᵥ u k))) +
      x N ⬝ᵥ (QN *ᵥ x N) = _
  rw [hsum_eq, htele N le_rfl]
  have hx0 : x 0 = x₀ := tvControlTrajectory_zero A B x₀ u
  have hPN : P N = QN := ProbabilityTheory.lqrCostToGoTV_self A B Q R QN N
  rw [hx0, hPN]; ring

/-- Optimal value function identity $V_k^* = (x_k^*)^T P_k x_k^*$ for all $k \le N$
(equation (7)). -/
theorem tvLqrCostToGo_lqrForwardSimulation {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ j < N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hQN : QN.PosSemidef) (x₀ : n → ℝ) {k : ℕ} (hk : k ≤ N) :
    tvLqrCostToGo A B Q R QN N x₀ (lqrForwardSimulation A B Q R QN N x₀) k =
      lqrForwardTrajectory A B Q R QN N x₀ k ⬝ᵥ
        (ProbabilityTheory.lqrCostToGoTV A B Q R QN N k *ᵥ
          lqrForwardTrajectory A B Q R QN N x₀ k) := by
  have hall : ∀ t : ℕ, t ≤ N →
      tvLqrCostToGo A B Q R QN N x₀ (lqrForwardSimulation A B Q R QN N x₀) t =
        lqrForwardTrajectory A B Q R QN N x₀ t ⬝ᵥ
          (ProbabilityTheory.lqrCostToGoTV A B Q R QN N t *ᵥ
            lqrForwardTrajectory A B Q R QN N x₀ t) := by
    refine nat_backward_ind N (fun s hs hle ↦ ?_) (fun s hs ih _ ↦ ?_)
    · obtain rfl : s = N := Nat.le_antisymm hle hs
      simp [tvLqrCostToGo_self, tvControlTrajectory_lqrForwardSimulation]
    · rw [tvLqrCostToGo_succ A B Q R QN hs, ih (Nat.succ_le_of_lt hs),
        tvControlTrajectory_lqrForwardSimulation, lqrForwardSimulation_of_lt A B Q R QN N x₀ hs,
        ProbabilityTheory.lqrCostToGoTV_of_lt A B Q R QN hs]
      have hcomp := Matrix.lqr_step_completion_of_squares (A s) (B s) (Q s) (hR s hs)
        (ProbabilityTheory.posSemidef_lqrCostToGoTV A B hQ hR hQN (s + 1))
        (lqrForwardTrajectory A B Q R QN N x₀ s)
        (-(lqrBackwardRecursion A B Q R QN N s *ᵥ lqrForwardTrajectory A B Q R QN N x₀ s))
      rw [lqrBackwardRecursion_def, neg_add_cancel, zero_dotProduct, add_zero] at hcomp
      have hstep_traj :
          A s *ᵥ lqrForwardTrajectory A B Q R QN N x₀ s +
            B s *ᵥ (-(Matrix.lqrGain (A s) (B s) (R s)
                (ProbabilityTheory.lqrCostToGoTV A B Q R QN N (s + 1)) *ᵥ
              lqrForwardTrajectory A B Q R QN N x₀ s)) =
          lqrForwardTrajectory A B Q R QN N x₀ (s + 1) := by
        rw [lqrForwardTrajectory_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
          lqrBackwardRecursion_def]
      rw [hstep_traj] at hcomp
      exact hcomp
  exact hall k hk

/-- Optimal finite-horizon LQR cost $J^* = V_0^* = x_0^T P_0 x_0$ (Algorithm 1 line 8). -/
theorem tvLqrFiniteCost_lqrForwardSimulation {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ j < N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hQN : QN.PosSemidef) (x₀ : n → ℝ) :
    tvLqrFiniteCost A B Q R QN N x₀ (lqrForwardSimulation A B Q R QN N x₀) =
      x₀ ⬝ᵥ (ProbabilityTheory.lqrCostToGoTV A B Q R QN N 0 *ᵥ x₀) := by
  rw [← tvLqrCostToGo_zero_eq_tvLqrFiniteCost,
    tvLqrCostToGo_lqrForwardSimulation A B hQ hR hQN x₀ (Nat.zero_le N),
    lqrForwardTrajectory_zero]

/-- **Global optimality of finite-horizon LTV LQR feedback**:
$J(x_0, u^*) \le J(x_0, u)$ for every control sequence $u$. -/
theorem tvLqrFiniteCost_lqrForwardSimulation_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ j < N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hQN : QN.PosSemidef) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Q R QN N x₀ (lqrForwardSimulation A B Q R QN N x₀) ≤
      tvLqrFiniteCost A B Q R QN N x₀ u := by
  rw [tvLqrFiniteCost_lqrForwardSimulation A B hQ hR hQN x₀,
    tvLqrFiniteCost_eq_completion_of_squares A B hQ hR hQN x₀ u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ posSemidef_quad_nonneg
    (posDef_tvLqrControlHessian A B hQ hR hQN (Finset.mem_range.mp hk)).posSemidef _)

/-- **Uniqueness of the finite-horizon LTV LQR optimal control**:
$J(x_0, u) = J(x_0, u^*) \iff \forall k < N,\ u_k = u_k^*$. -/
theorem tvLqrFiniteCost_eq_optimal_iff {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {QN : Matrix n n ℝ} {N : ℕ}
    (hQ : ∀ j < N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hQN : QN.PosSemidef) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost A B Q R QN N x₀ u =
        tvLqrFiniteCost A B Q R QN N x₀ (lqrForwardSimulation A B Q R QN N x₀) ↔
      ∀ k < N, u k = lqrForwardSimulation A B Q R QN N x₀ k := by
  rw [tvLqrFiniteCost_lqrForwardSimulation A B hQ hR hQN x₀,
    tvLqrFiniteCost_eq_completion_of_squares A B hQ hR hQN x₀ u, add_eq_left]
  let v : ℕ → m → ℝ := fun k ↦
    u k + lqrBackwardRecursion A B Q R QN N k *ᵥ tvControlTrajectory A B x₀ u k
  let S : ℕ → Matrix m m ℝ := fun k ↦
    Matrix.lqrControlHessian (B k) (R k) (ProbabilityTheory.lqrCostToGoTV A B Q R QN N (k + 1))
  have hS_pos : ∀ k < N, (S k).PosDef := fun k hk ↦ posDef_tvLqrControlHessian A B hQ hR hQN hk
  have hnn : ∀ k ∈ Finset.range N, 0 ≤ v k ⬝ᵥ (S k *ᵥ v k) := fun k hk ↦
    posSemidef_quad_nonneg (hS_pos k (Finset.mem_range.mp hk)).posSemidef (v k)
  change (∑ k ∈ Finset.range N, v k ⬝ᵥ (S k *ᵥ v k)) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · have hv0 : ∀ k < N, v k = 0 := fun k hk ↦
      (posDef_quad_eq_zero_iff (hS_pos k hk) (v k)).mp (h k (Finset.mem_range.mpr hk))
    have htraj : ∀ k ≤ N,
        tvControlTrajectory A B x₀ u k = lqrForwardTrajectory A B Q R QN N x₀ k := by
      intro k hkN; induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < N := Nat.lt_of_succ_le hkN
        have ihk := ih (Nat.le_of_lt hk_lt)
        have hvk : u k =
            -(lqrBackwardRecursion A B Q R QN N k *ᵥ lqrForwardTrajectory A B Q R QN N x₀ k) := by
          have := add_eq_zero_iff_eq_neg.mp (hv0 k hk_lt); rwa [ihk] at this
        rw [tvControlTrajectory_succ, ihk, hvk, lqrForwardTrajectory_succ]; simp [hk_lt]
    intro k hk
    have hvk := add_eq_zero_iff_eq_neg.mp (hv0 k hk)
    rw [htraj k (Nat.le_of_lt hk)] at hvk
    rwa [lqrForwardSimulation_of_lt A B Q R QN N x₀ hk]
  · have hk' : k < N := Finset.mem_range.mp hk
    have htraj : tvControlTrajectory A B x₀ u k =
        tvControlTrajectory A B x₀ (lqrForwardSimulation A B Q R QN N x₀) k :=
      tvControlTrajectory_congr fun j hj ↦ h j (lt_trans hj hk')
    rw [posDef_quad_eq_zero_iff (hS_pos k hk')]; dsimp only [v]
    rw [h k hk', htraj, tvControlTrajectory_lqrForwardSimulation,
      lqrForwardSimulation_of_lt A B Q R QN N x₀ hk', neg_add_cancel]

/-! ### Time-invariant specialization bridges -/

/-- For constant $(A, B, Q, R, Q_N)$, `tvLqrFiniteCost` coincides with `Matrix.lqrFiniteCost`. -/
theorem tvLqrFiniteCost_const {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    tvLqrFiniteCost (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) QN N x₀ u =
      Matrix.lqrFiniteCost A B Q R QN N x₀ u := by
  simp [tvLqrFiniteCost_def, Matrix.lqrFiniteCost_def, tvControlTrajectory_const]

/-- For constant $(A, B, Q, R, Q_N)$, `lqrBackwardRecursion` at step $k$ equals
`Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - (k + 1)))`. -/
theorem lqrBackwardRecursion_const {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N k : ℕ) :
    lqrBackwardRecursion (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) QN N k =
      Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - (k + 1))) := by
  rw [lqrBackwardRecursion_def,
    ProbabilityTheory.lqrCostToGoTV_const_eq_riccatiIter A B Q R QN N (k + 1)]

/-- For constant $(A, B, Q, R, Q_N)$, `lqrForwardTrajectory` coincides with
`Matrix.lqrOptimalTrajectory`. -/
theorem lqrForwardTrajectory_const {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    lqrForwardTrajectory (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) QN N x₀ k =
      Matrix.lqrOptimalTrajectory A B Q R QN N x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lqrForwardTrajectory_succ, Matrix.lqrOptimalTrajectory_succ, ih,
      lqrBackwardRecursion_const, Nat.sub_sub, Nat.add_comm 1 k]

/-- For constant $(A, B, Q, R, Q_N)$, `lqrForwardSimulation` coincides with
`Matrix.lqrOptimalControl`. -/
theorem lqrForwardSimulation_const {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    lqrForwardSimulation (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) QN N x₀ k =
      Matrix.lqrOptimalControl A B Q R QN N x₀ k := by
  rw [lqrForwardSimulation_def, Matrix.lqrOptimalControl_def, lqrBackwardRecursion_const,
    lqrForwardTrajectory_const, Nat.sub_sub, Nat.add_comm 1 k]

/-! ### Non-vacuity witnesses on `Fin 2` -/

/-- Non-vacuity witness for `charpoly_diagonal_sub_vecMulVec_mayneMurdoch` on `Fin 2`:
open-loop eigenvalues $(1, 2)$ and input vector $(1, 1)$ admit a Mayne–Murdoch feedback gain
assigning closed-loop eigenvalues $(1/2, -1/2)$. -/
theorem exists_mayneMurdoch_fin_two :
    ∃ (lam mu B : Fin 2 → ℝ),
      Pairwise (fun i j ↦ lam i ≠ lam j) ∧
      (∀ i : Fin 2, B i ≠ 0) ∧
      (Matrix.diagonal lam - Matrix.vecMulVec B (mayneMurdochGain lam mu B)).charpoly =
        ∏ j : Fin 2, (Polynomial.X - Polynomial.C (mu j)) := by
  refine ⟨![1, 2], ![(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![1, 1], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp
  · exact charpoly_diagonal_sub_vecMulVec_mayneMurdoch
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> simp)

/-- Non-vacuity witness for `tvLqrFiniteCost_lqrForwardSimulation_le` on `Fin 2`:
the 2-step identity-weighted LQR problem satisfies all positivity hypotheses and attains its
global minimum at `lqrForwardSimulation`. -/
theorem exists_tvLqrFiniteCost_optimality_fin_two :
    ∃ (A B Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (QN : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ),
      (∀ j < 2, (Q j).PosSemidef) ∧
      (∀ j < 2, (R j).PosDef) ∧
      QN.PosSemidef ∧
      ∀ u : ℕ → Fin 2 → ℝ,
        tvLqrFiniteCost A B Q R QN 2 x₀ (lqrForwardSimulation A B Q R QN 2 x₀) ≤
          tvLqrFiniteCost A B Q R QN 2 x₀ u := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 1, ![1, 2],
    fun _ _ ↦ Matrix.PosSemidef.one, fun _ _ ↦ Matrix.PosDef.one, Matrix.PosSemidef.one, ?_⟩
  exact tvLqrFiniteCost_lqrForwardSimulation_le (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ Matrix.PosSemidef.one) (fun _ _ ↦ Matrix.PosDef.one) Matrix.PosSemidef.one ![1, 2]

end FiniteHorizonLTVLQR

end Papers.arxiv_2308_15798
