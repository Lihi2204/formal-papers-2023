module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v2, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03875.ContStabilityAndEquilibria
public import Papers.arxiv_2305_03875.DiscreteDynamics

/-!
# Kronecker Tensor and Hypergraph Dynamics, Stability Reversal, and Planar Cubic Benchmark

Formalization of Section 3.3 (`main.tex`, lines 770–807,
Properties 3.8–3.10) and Section 4.3 (`main.tex`, lines 833–865 and Footnote 3) from Pickard, Chen,
Stansbury, Surana, Bloch, and Rajapakse, *Kronecker Product of Tensors and Hypergraphs: Structure
and Dynamics* (`arXiv:2305.03875v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Discrete-time Kronecker trajectories (Property 3.8, `main.tex:773–776`)**:
  `discDynStep_kronecker`, `discDynIter_kronecker`, `discDynIter_finTensorKronecker`,
  `discDynIter_kroneckerProd_eq`, `discDynIter_kroneckerProd`,
  `discDynIter_kroneckerProd_of_le_two`,
  `not_hypergraphDiscIter_kroneckerProd_eq_singleEdgeCube_three`.
- **Continuous-time Kronecker stability reversal (Property 3.9, `main.tex:781–798`)**:
  `blowUp_kronecker_odecoTensor_of_tendsto_zero`,
  `tendsto_norm_atTop_kronecker_odecoTensor_two_of_tendsto_zero`,
  `not_isLyapunovStable_kronecker_odecoTensor_even`,
  `not_isLocallyAsymptoticallyStable_hypergraphContRHS_two_of_isOdeco`,
  `not_isLyapunovStable_hypergraphContRHS_kroneckerProd_two`,
  `erratum3b_kronecker_zero_init_counterexample`.
- **Discrete-time Kronecker stability & `k = 3` shift (Property 3.10, `main.tex:800–805`)**:
  `tendsto_zero_discDynIter_kronecker`, `kronecker_odeco_disc_eigen_lt_one`,
  `tendsto_zero_hypergraphDiscIter_kroneckerProd_of_le_two`,
  `not_tendsto_zero_hypergraphDiscIter_kroneckerProd_singleEdgeCube_three`.
- **Planar cubic `odeco` benchmark (Section 4.3, `main.tex:833–865` & Footnote 3)**:
  `example43Basis`, `example43Lam`, `example43Tensor`, `example43Kron2`, `example43Kron3`,
  `isOrthonormalVecBasis_example43Basis`, `example43Tensor_entries`,
  `contDynRHS_example43Tensor`, `example43_stability_and_kron_powers`.

## Source correspondence

- `main.tex`, Section 3.3 (`\label{thm: kron HG traj}`,
  `\label{prop: C kronHG stability}`, `\label{prop: discrete-time dynamic stability}`,
  `main.tex:770–807`): Kronecker discrete-time trajectory factorization, continuous-time stability
  reversal, and discrete-time stability preservation.
- `main.tex`, Section 4.3 (`\label{subsec: stability example}`,
  `\label{ex: sys: stable tensor system}`, `main.tex:833–865`, and Footnote 3): planar cubic
  `odeco` system `B`, instability of `B ⊗ B`, and global asymptotic stability of `B ⊗ B ⊗ B`.
  See `README.md` (`## Formalization Notes`) for statement precision notes and counterexamples.
-/

public section

open Filter Metric Set Topology Hypermatrix Hypergraph
open scoped Finset

namespace Papers.arxiv_2305_03875

/-! ### Discrete-Time Kronecker Trajectory Factorization (`main.tex:773–776`, Property 3.8) -/

section KroneckerDiscreteTrajectories
variable {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]

/-- One-step discrete-time factorization `discDynStep (kronecker A B) (kroneckerVec x y) =
kroneckerVec (discDynStep A x) (discDynStep B y)`. -/
theorem discDynStep_kronecker (A : Hypermatrix k V ℝ) (B : Hypermatrix k W ℝ)
    (x : V → ℝ) (y : W → ℝ) :
    discDynStep (kronecker A B) (kroneckerVec x y) =
      kroneckerVec (discDynStep A x) (discDynStep B y) := by
  simp_rw [discDynStep_def]; exact contract_kronecker A B x y

/-- Discrete-time trajectory factorization on `Hypermatrix.kronecker` from `kroneckerVec x₀ y₀`. -/
theorem discDynIter_kronecker (A : Hypermatrix k V ℝ) (B : Hypermatrix k W ℝ)
    (x₀ : V → ℝ) (y₀ : W → ℝ) (t : ℕ) :
    discDynIter (kronecker A B) (kroneckerVec x₀ y₀) t =
      kroneckerVec (discDynIter A x₀ t) (discDynIter B y₀ t) := by
  induction t with
  | zero => simp
  | succ _ ih =>
    rw [discDynIter_succ, ih, discDynStep_kronecker, discDynIter_succ, discDynIter_succ]

private lemma contract_finTensorKronecker {n m : ℕ}
    (A : Hypermatrix k (Fin n) ℝ) (B : Hypermatrix k (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Hypermatrix.contract (finTensorKronecker A B) (Matrix.vecKronecker x y) =
      Matrix.vecKronecker (Hypermatrix.contract A x) (Hypermatrix.contract B y) := by
  cases k with
  | zero => funext p; simp [Matrix.vecKronecker_apply]
  | succ r =>
    funext p
    let e : (Fin r → Fin n × Fin m) ≃ (Fin r → Fin (n * m)) :=
      Equiv.arrowCongr (Equiv.refl (Fin r)) finProdFinEquiv
    have hsum : Hypermatrix.contract (finTensorKronecker A B) (Matrix.vecKronecker x y) p =
        Hypermatrix.contract (kronecker A B) (kroneckerVec x y) (finProdFinEquiv.symm p) := by
      rw [Hypermatrix.contract_apply_succ, Hypermatrix.contract_apply_succ, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hcons : (fun q : Fin (r + 1) ↦
          finProdFinEquiv.symm ((Fin.cons p (e idx) : Fin (r + 1) → Fin (n * m)) q)) =
          Fin.cons (finProdFinEquiv.symm p) idx := by
        funext q; cases q using Fin.cases <;> simp [e]
      simp only [finTensorKronecker_apply, Hypermatrix.kronecker_apply, Function.comp_def,
        congrArg (fun f q ↦ (f q).1) hcons, congrArg (fun f q ↦ (f q).2) hcons]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ by
        simp [e, Matrix.vecKronecker_apply, Hypermatrix.kroneckerVec_apply])
    rw [hsum, Hypermatrix.contract_kronecker, Hypermatrix.kroneckerVec_apply,
      Matrix.vecKronecker_apply]

/-- Row-major `Fin`-indexed discrete-time trajectory factorization under `finTensorKronecker A B`
and `Matrix.vecKronecker x₀ y₀`. -/
theorem discDynIter_finTensorKronecker {n m : ℕ}
    (A : Hypermatrix k (Fin n) ℝ) (B : Hypermatrix k (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (y₀ : Fin m → ℝ) (t : ℕ) :
    discDynIter (finTensorKronecker A B) (Matrix.vecKronecker x₀ y₀) t =
      Matrix.vecKronecker (discDynIter A x₀ t) (discDynIter B y₀ t) := by
  induction t with
  | zero => simp
  | succ _ ih =>
    rw [discDynIter_succ, ih, discDynStep_def, contract_finTensorKronecker, ← discDynStep_def,
      ← discDynIter_succ, ← discDynStep_def, ← discDynIter_succ]

/-- Exact discrete-time trajectory formula for `G.kroneckerProd H` of `k`-uniform hypergraphs
(`1 ≤ k`), carrying scalar `((k - 1)! : ℝ) ^ (∑ r ∈ Finset.range t, (k - 1) ^ r)`. -/
theorem discDynIter_kroneckerProd_eq (hk : 1 ≤ k) {G : Hypergraph V} {H : Hypergraph W}
    (hG : G.IsUniform k) (hH : H.IsUniform k) (x₀ : V → ℝ) (y₀ : W → ℝ) (t : ℕ) :
    hypergraphDiscIter k (G.kroneckerProd H) (kroneckerVec x₀ y₀) t =
      (((k - 1).factorial : ℝ) ^ (∑ r ∈ Finset.range t, (k - 1) ^ r)) •
        kroneckerVec (hypergraphDiscIter k G x₀ t) (hypergraphDiscIter k H y₀ t) := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hexp : (∑ r ∈ Finset.range n, (k - 1) ^ r) * (k - 1) + 1 =
        ∑ r ∈ Finset.range (n + 1), (k - 1) ^ r := by
      rw [Finset.sum_range_succ', Finset.sum_mul, pow_zero]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun r _ ↦ (pow_succ (k - 1) r).symm)
    rw [hypergraphDiscIter_succ, discDynStep_def, hG.adjTensor_kroneckerProd hH,
      contract_smul_left, ih, contract_smul_right hk, contract_kronecker, ← discDynStep_def,
      ← hypergraphDiscIter_succ, ← discDynStep_def, ← hypergraphDiscIter_succ, smul_smul,
      ← pow_mul, ← pow_succ', hexp]

/-- Projective discrete-time trajectory factorization (`∃ c > 0`) for `k`-uniform
`G.kroneckerProd H` (`1 ≤ k`). -/
theorem discDynIter_kroneckerProd (hk : 1 ≤ k) {G : Hypergraph V} {H : Hypergraph W}
    (hG : G.IsUniform k) (hH : H.IsUniform k) (x₀ : V → ℝ) (y₀ : W → ℝ) (t : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      hypergraphDiscIter k (G.kroneckerProd H) (kroneckerVec x₀ y₀) t =
        c • kroneckerVec (hypergraphDiscIter k G x₀ t) (hypergraphDiscIter k H y₀ t) :=
  ⟨_, pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _,
    discDynIter_kroneckerProd_eq hk hG hH x₀ y₀ t⟩

/-- For uniformity `k ≤ 2`, `hypergraphDiscIter k (G.kroneckerProd H)` factors with unit scalar. -/
theorem discDynIter_kroneckerProd_of_le_two (hk2 : k ≤ 2)
    {G : Hypergraph V} {H : Hypergraph W} (hG : G.IsUniform k) (hH : H.IsUniform k)
    (x₀ : V → ℝ) (y₀ : W → ℝ) (t : ℕ) :
    hypergraphDiscIter k (G.kroneckerProd H) (kroneckerVec x₀ y₀) t =
      kroneckerVec (hypergraphDiscIter k G x₀ t) (hypergraphDiscIter k H y₀ t) := by
  simp_rw [hypergraphDiscIter_def]
  rw [hG.adjTensor_kroneckerProd_of_le_two hk2 hH, discDynIter_kronecker]

private lemma hypergraphDiscStep_three_smul_one {U : Type*} [Fintype U] {d : ℕ}
    {H : Hypergraph U} (hV : V(H) = Set.univ) (hU : H.IsUniform 3)
    (hd : H.IsRegularOfDegree d) (c : ℝ) :
    discDynStep (H.adjTensor 3) (c • (1 : U → ℝ)) = ((d : ℝ) * c ^ 2) • (1 : U → ℝ) := by
  funext v
  rw [discDynStep_apply, contract_smul_right (by decide), Pi.smul_apply, smul_eq_mul,
    H.contract_adjTensor_one (by decide) hU v, hd v (by simp [hV])]
  simp [mul_comm]

/- Counterexample for unscaled Property 3.8 (`main.tex:773–776`, Erratum 2) on
`singleEdgeCube 3`. -/
/-- On `G = singleEdgeCube 3` with `x₀ = y₀ = 1`, one discrete-time step on `G.kroneckerProd G`
yields `2 • 1`, differing from `kroneckerVec (hypergraphDiscIter 3 G 1 1)
(hypergraphDiscIter 3 G 1 1) = 1`. -/
theorem not_hypergraphDiscIter_kroneckerProd_eq_singleEdgeCube_three :
    hypergraphDiscIter 3 ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3))
        (kroneckerVec (1 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)) 1 ≠
      kroneckerVec (hypergraphDiscIter 3 (singleEdgeCube 3) (1 : Fin 3 → ℝ) 1)
        (hypergraphDiscIter 3 (singleEdgeCube 3) (1 : Fin 3 → ℝ) 1) := by
  intro heq
  have h1 : hypergraphDiscIter 3 (singleEdgeCube 3) (1 : Fin 3 → ℝ) 1 = (1 : Fin 3 → ℝ) := by
    simpa [hypergraphDiscIter_succ, hypergraphDiscIter_zero] using
      hypergraphDiscStep_three_smul_one (singleEdgeCube_vertexSet 3) (isUniform_singleEdgeCube 3)
        (isRegularOfDegree_singleEdgeCube (k := 3) (by decide)) 1
  have h2 := discDynIter_kroneckerProd_eq (by decide) (isUniform_singleEdgeCube 3)
    (isUniform_singleEdgeCube 3) (1 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) 1
  rw [heq, h1] at h2
  have h00 := congrFun h2 (0, 0)
  norm_num [Nat.factorial, kroneckerVec_apply] at h00
end KroneckerDiscreteTrajectories

/-! ### Continuous-Time Kronecker Stability Reversal (`main.tex:781–798`, Property 3.9) -/

section KroneckerContinuousStability
variable {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]

private lemma modal_kroneckerVec (u : V → ℝ) (w : W → ℝ) (x : V → ℝ) (y : W → ℝ) :
    (∑ q : V × W, kroneckerVec u w q * kroneckerVec x y q) =
      (∑ v : V, u v * x v) * (∑ z : W, w z * y z) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [kroneckerVec_apply]; ring

/-- Nonlinear (`3 ≤ k`) continuous-time Kronecker trajectory stability reversal: if global forward
trajectories from nonzero initial states `x₀ ≠ 0` and `y₀ ≠ 0` converge to `0` under
`odecoTensor lam u` and `odecoTensor mu w`, then `kronecker (odecoTensor lam u) (odecoTensor mu w)`
from `kroneckerVec x₀ y₀` admits no global forward solution and blows up in norm at finite time
`t_star > 0`. -/
theorem blowUp_kronecker_odecoTensor_of_tendsto_zero (hk : 3 ≤ k)
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) {lam : V → ℝ}
    {w : W → W → ℝ} (hw : IsOrthonormalVecBasis w) {mu : W → ℝ}
    {x₀ : V → ℝ} {y₀ : W → ℝ} (hx₀_ne : x₀ ≠ 0) (hy₀_ne : y₀ ≠ 0)
    (hx : ∃ x : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) lam u)) Set.univ x₀ x ∧
        Tendsto x atTop (𝓝 0))
    (hy : ∃ y : ℝ → W → ℝ,
      ODE.IsGlobalForwardODESol (contDynRHS (odecoTensor (k := k) mu w)) Set.univ y₀ y ∧
        Tendsto y atTop (𝓝 0)) :
    (¬ ∃ z : ℝ → V × W → ℝ,
      ODE.IsGlobalForwardODESol
        (contDynRHS (kronecker (odecoTensor (k := k) lam u) (odecoTensor (k := k) mu w)))
        Set.univ (kroneckerVec x₀ y₀) z) ∧
    ∃ t_star > (0 : ℝ),
      ODE.IsForwardODESolIco
        (contDynRHS (kronecker (odecoTensor (k := k) lam u) (odecoTensor (k := k) mu w)))
        Set.univ (kroneckerVec x₀ y₀) t_star
        (odecoContSol k (fun p : V × W ↦ lam p.1 * mu p.2)
          (fun p : V × W ↦ kroneckerVec (u p.1) (w p.2)) (kroneckerVec x₀ y₀)) ∧
      Tendsto (fun t ↦ ‖odecoContSol k (fun p : V × W ↦ lam p.1 * mu p.2)
        (fun p : V × W ↦ kroneckerVec (u p.1) (w p.2)) (kroneckerVec x₀ y₀) t‖)
        (𝓝[<] t_star) atTop := by
  have hx_cond := (exists_tendsto_zero_odecoTensor_iff (by omega) hu lam x₀).mp hx
  have hy_cond := (exists_tendsto_zero_odecoTensor_iff (by omega) hw mu y₀).mp hy
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, ∑ v : V, u i₀ v * x₀ v ≠ 0 := by
    by_contra hno; push Not at hno; exact hx₀_ne (hu.eq_zero_iff.mpr hno)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : W, ∑ z : W, w j₀ z * y₀ z ≠ 0 := by
    by_contra hno; push Not at hno; exact hy₀_ne (hw.eq_zero_iff.mpr hno)
  have hxi : lam i₀ * (∑ v : V, u i₀ v * x₀ v) ^ (k - 2) < 0 := (hx_cond i₀).resolve_left hi₀
  have hyj : mu j₀ * (∑ z : W, w j₀ z * y₀ z) ^ (k - 2) < 0 := (hy_cond j₀).resolve_left hj₀
  have hpos : 0 < ((fun p : V × W ↦ lam p.1 * mu p.2) (i₀, j₀)) *
      (∑ q : V × W, (fun p : V × W ↦ kroneckerVec (u p.1) (w p.2)) (i₀, j₀) q *
        kroneckerVec x₀ y₀ q) ^ (k - 2) := by
    dsimp only; rw [modal_kroneckerVec, mul_pow]
    calc 0 < (lam i₀ * (∑ v : V, u i₀ v * x₀ v) ^ (k - 2)) *
              (mu j₀ * (∑ z : W, w j₀ z * y₀ z) ^ (k - 2)) := mul_pos_of_neg_of_neg hxi hyj
      _ = (lam i₀ * mu j₀) * ((∑ v : V, u i₀ v * x₀ v) ^ (k - 2) *
              (∑ z : W, w j₀ z * y₀ z) ^ (k - 2)) := by ring
  rw [kronecker_odecoTensor]
  obtain ⟨hno, t_star, ht_pos, -, hsol, hblow⟩ :=
    exists_blowUp_odecoTensor_of_pos hk (hu.kronecker hw)
      (lam := fun p : V × W ↦ lam p.1 * mu p.2) (x₀ := kroneckerVec x₀ y₀) ⟨(i₀, j₀), hpos⟩
  exact ⟨hno, t_star, ht_pos, hsol, hblow⟩

/-- Linear (`k = 2`) continuous-time Kronecker trajectory stability reversal: if the continuous-time
trajectories `odecoContSol 2 lam u x₀` and `odecoContSol 2 mu w y₀` from nonzero initial states
`x₀ ≠ 0` and `y₀ ≠ 0` both converge to `0`, then the Kronecker product trajectory from
`kroneckerVec x₀ y₀` diverges in norm to `+∞` as `t → +∞`. -/
theorem tendsto_norm_atTop_kronecker_odecoTensor_two_of_tendsto_zero
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) {lam : V → ℝ}
    {w : W → W → ℝ} (hw : IsOrthonormalVecBasis w) {mu : W → ℝ}
    {x₀ : V → ℝ} {y₀ : W → ℝ} (hx₀_ne : x₀ ≠ 0) (hy₀_ne : y₀ ≠ 0)
    (hx : Tendsto (odecoContSol 2 lam u x₀) atTop (𝓝 0))
    (hy : Tendsto (odecoContSol 2 mu w y₀) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖odecoContSol 2 (fun p : V × W ↦ lam p.1 * mu p.2)
      (fun p : V × W ↦ kroneckerVec (u p.1) (w p.2)) (kroneckerVec x₀ y₀) t‖) atTop atTop := by
  have hx_cond := (exists_tendsto_zero_odecoTensor_iff (by decide) hu lam x₀).mp
    ⟨_, (isBounded_odecoContSol_two_iff hu lam x₀).1, hx⟩
  have hy_cond := (exists_tendsto_zero_odecoTensor_iff (by decide) hw mu y₀).mp
    ⟨_, (isBounded_odecoContSol_two_iff hw mu y₀).1, hy⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, ∑ v : V, u i₀ v * x₀ v ≠ 0 := by
    by_contra hno; push Not at hno; exact hx₀_ne (hu.eq_zero_iff.mpr hno)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : W, ∑ z : W, w j₀ z * y₀ z ≠ 0 := by
    by_contra hno; push Not at hno; exact hy₀_ne (hw.eq_zero_iff.mpr hno)
  have hlam : lam i₀ < 0 := by simpa using (hx_cond i₀).resolve_left hi₀
  have hmu : mu j₀ < 0 := by simpa using (hy_cond j₀).resolve_left hj₀
  refine (tendsto_norm_atTop_odecoContSol_two_iff (hu.kronecker hw)
    (fun p : V × W ↦ lam p.1 * mu p.2) (kroneckerVec x₀ y₀)).mpr
    ⟨(i₀, j₀), ?_, mul_pos_of_neg_of_neg hlam hmu⟩
  rw [modal_kroneckerVec]; exact mul_ne_zero hi₀ hj₀

/-- Even-order (`k = 2 * m + 2`) continuous-time Kronecker Lyapunov stability reversal on nonempty
index types: if the origin `0` is locally asymptotically stable for both `odecoTensor` factors, then
`0` is not Lyapunov stable for their Kronecker product. -/
theorem not_isLyapunovStable_kronecker_odecoTensor_even (m : ℕ) [Nonempty V] [Nonempty W]
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) {lam : V → ℝ}
    {w : W → W → ℝ} (hw : IsOrthonormalVecBasis w) {mu : W → ℝ}
    (hA : ODE.IsLocallyAsymptoticallyStable (contDynRHS (odecoTensor (k := 2 * m + 2) lam u)) 0)
    (hB : ODE.IsLocallyAsymptoticallyStable (contDynRHS (odecoTensor (k := 2 * m + 2) mu w)) 0) :
    ¬ ODE.IsLyapunovStable
      (contDynRHS (kronecker (odecoTensor (k := 2 * m + 2) lam u)
        (odecoTensor (k := 2 * m + 2) mu w))) 0 := by
  have hlam := (isLocallyAsymptoticallyStable_contDynRHS_odecoTensor_even_iff m hu lam).mp hA
  have hmu := (isLocallyAsymptoticallyStable_contDynRHS_odecoTensor_even_iff m hw mu).mp hB
  obtain ⟨i₀⟩ := ‹Nonempty V›; obtain ⟨j₀⟩ := ‹Nonempty W›
  rw [kronecker_odecoTensor]
  exact not_isLyapunovStable_contDynRHS_odecoTensor_even_of_pos m (hu.kronecker hw)
    ⟨(i₀, j₀), mul_pos_of_neg_of_neg (hlam i₀) (hmu j₀)⟩

/-- On a nonempty finite vertex set `V`, an unweighted hypergraph `H` with orthogonally decomposable
order-`2` adjacency tensor cannot have `0` as a locally asymptotically stable equilibrium of
`hypergraphContRHS 2 H`, because `H.adjTensor 2` is entrywise nonnegative. -/
theorem not_isLocallyAsymptoticallyStable_hypergraphContRHS_two_of_isOdeco [Nonempty V]
    {H : Hypergraph V} {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) {lam : V → ℝ}
    (hH : H.adjTensor 2 = odecoTensor (k := 2) lam u) :
    ¬ ODE.IsLocallyAsymptoticallyStable (hypergraphContRHS 2 H) 0 := by
  intro hlas
  have hneg := (isLocallyAsymptoticallyStable_hypergraphContRHS_two_iff hu hH).mp hlas
  have hone_ne : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›; exact fun h0 ↦ one_ne_zero (congrFun h0 v₀)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : V, ∑ v : V, u j₀ v * (1 : V → ℝ) v ≠ 0 := by
    by_contra hno; push Not at hno; exact hone_ne (hu.eq_zero_iff.mpr hno)
  have heval_nonneg : 0 ≤ Hypermatrix.eval (H.adjTensor 2) (1 : V → ℝ) := by
    rw [Hypermatrix.eval_def]
    exact Finset.sum_nonneg fun m _ ↦ by simpa using H.isNonneg_adjTensor 2 m
  have heval_neg : Hypermatrix.eval (H.adjTensor 2) (1 : V → ℝ) < 0 := by
    rw [hH, eval_odecoTensor]
    calc (∑ j : V, lam j * (∑ v : V, u j v * (1 : V → ℝ) v) ^ 2)
        < ∑ _j : V, (0 : ℝ) := Finset.sum_lt_sum
          (fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hneg j).le (sq_nonneg _))
          ⟨j₀, Finset.mem_univ j₀, mul_neg_of_neg_of_pos (hneg j₀) (sq_pos_of_ne_zero hj₀)⟩
      _ = 0 := Finset.sum_const_zero
  linarith

/-- Continuous-time stability reversal for `2`-uniform hypergraphs `G, H` whose adjacency matrices
are orthogonally decomposable: if global forward trajectories from nonzero initial states `x₀ ≠ 0`
and `y₀ ≠ 0` converge to `0` under `hypergraphContRHS 2 G` and `hypergraphContRHS 2 H`, then the
origin is Lyapunov unstable on `G.kroneckerProd H` and the trajectory from `kroneckerVec x₀ y₀`
diverges in norm to `+∞`. -/
theorem not_isLyapunovStable_hypergraphContRHS_kroneckerProd_two
    {G : Hypergraph V} {H : Hypergraph W} (hG : G.IsUniform 2) (hH : H.IsUniform 2)
    {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u) {lam : V → ℝ}
    {w : W → W → ℝ} (hw : IsOrthonormalVecBasis w) {mu : W → ℝ}
    (hGA : G.adjTensor 2 = odecoTensor (k := 2) lam u)
    (hHA : H.adjTensor 2 = odecoTensor (k := 2) mu w)
    {x₀ : V → ℝ} {y₀ : W → ℝ} (hx₀_ne : x₀ ≠ 0) (hy₀_ne : y₀ ≠ 0)
    (hx : ∃ x : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol (hypergraphContRHS 2 G) Set.univ x₀ x ∧ Tendsto x atTop (𝓝 0))
    (hy : ∃ y : ℝ → W → ℝ,
      ODE.IsGlobalForwardODESol (hypergraphContRHS 2 H) Set.univ y₀ y ∧ Tendsto y atTop (𝓝 0)) :
    ¬ ODE.IsLyapunovStable (hypergraphContRHS 2 (G.kroneckerProd H)) 0 ∧
      ∃ z : ℝ → V × W → ℝ,
        ODE.IsGlobalForwardODESol (hypergraphContRHS 2 (G.kroneckerProd H)) Set.univ
          (kroneckerVec x₀ y₀) z ∧
        Tendsto (fun t ↦ ‖z t‖) atTop atTop := by
  have hG_rhs : hypergraphContRHS 2 G = contDynRHS (odecoTensor (k := 2) lam u) :=
    funext fun x ↦ by rw [hypergraphContRHS_def, hGA]
  have hH_rhs : hypergraphContRHS 2 H = contDynRHS (odecoTensor (k := 2) mu w) :=
    funext fun y ↦ by rw [hypergraphContRHS_def, hHA]
  rw [hG_rhs] at hx; rw [hH_rhs] at hy
  have hx_cond := (exists_tendsto_zero_odecoTensor_iff (by decide) hu lam x₀).mp hx
  have hy_cond := (exists_tendsto_zero_odecoTensor_iff (by decide) hw mu y₀).mp hy
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, ∑ v : V, u i₀ v * x₀ v ≠ 0 := by
    by_contra hno; push Not at hno; exact hx₀_ne (hu.eq_zero_iff.mpr hno)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : W, ∑ z : W, w j₀ z * y₀ z ≠ 0 := by
    by_contra hno; push Not at hno; exact hy₀_ne (hw.eq_zero_iff.mpr hno)
  have hlam : lam i₀ < 0 := by simpa using (hx_cond i₀).resolve_left hi₀
  have hmu : mu j₀ < 0 := by simpa using (hy_cond j₀).resolve_left hj₀
  have hGH_adj : (G.kroneckerProd H).adjTensor 2 =
      odecoTensor (k := 2) (fun p : V × W ↦ lam p.1 * mu p.2)
        (fun p : V × W ↦ kroneckerVec (u p.1) (w p.2)) := by
    rw [hG.adjTensor_kroneckerProd_of_le_two le_rfl hH, hGA, hHA, kronecker_odecoTensor]
  have hGH_rhs : hypergraphContRHS 2 (G.kroneckerProd H) =
      contDynRHS (odecoTensor (k := 2) (fun p : V × W ↦ lam p.1 * mu p.2)
        (fun p : V × W ↦ kroneckerVec (u p.1) (w p.2))) :=
    funext fun z ↦ by rw [hypergraphContRHS_def, hGH_adj]
  refine ⟨?_, ?_⟩
  · rw [isLyapunovStable_hypergraphContRHS_two_iff (hu.kronecker hw) hGH_adj]
    exact fun hall ↦ not_lt_of_ge (hall (i₀, j₀)) (mul_pos_of_neg_of_neg hlam hmu)
  · rw [hGH_rhs]
    refine ⟨odecoContSol 2 (fun p : V × W ↦ lam p.1 * mu p.2)
      (fun p : V × W ↦ kroneckerVec (u p.1) (w p.2)) (kroneckerVec x₀ y₀),
      (isBounded_odecoContSol_two_iff (hu.kronecker hw) _ _).1, ?_⟩
    refine (tendsto_norm_atTop_odecoContSol_two_iff (hu.kronecker hw) _ _).mpr
      ⟨(i₀, j₀), ?_, mul_pos_of_neg_of_neg hlam hmu⟩
    rw [modal_kroneckerVec]; exact mul_ne_zero hi₀ hj₀

/- Counterexample for zero initial states in `main.tex:781–798` (Erratum 3b). -/
/-- On `Fin 2` at order `k = 4` with eigenvalues `-1`, the origin `0` is globally asymptotically
stable for `B = odecoTensor lam u`, yet starting at `x₀ = 0` gives `kroneckerVec x₀ y₀ = 0`, whose
forward trajectory under `kronecker B B` remains identically `0` rather than blowing up. -/
theorem erratum3b_kronecker_zero_init_counterexample :
    let lam : Fin 2 → ℝ := fun _ ↦ -1
    let u : Fin 2 → Fin 2 → ℝ := stdVecBasis (Fin 2)
    let B : Hypermatrix 4 (Fin 2) ℝ := odecoTensor lam u
    ODE.IsGloballyAsymptoticallyStableIn (contDynRHS B) Set.univ 0 ∧
      ODE.IsGlobalForwardODESol (contDynRHS (kronecker B B)) Set.univ 0 (fun _ ↦ 0) ∧
      Tendsto (fun _ : ℝ ↦ (0 : Fin 2 × Fin 2 → ℝ)) atTop (𝓝 0) := by
  intro lam u B
  refine ⟨isGloballyAsymptoticallyStableIn_contDynRHS_odecoTensor_even_of_neg 1
      isOrthonormalVecBasis_stdVecBasis (lam := lam) fun _ ↦ by norm_num,
    ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ by
      rw [contDynRHS_zero_right (by decide)]
      exact hasDerivWithinAt_const t (Ici 0) (0 : Fin 2 × Fin 2 → ℝ)⟩,
    tendsto_const_nhds⟩
end KroneckerContinuousStability

/-! ### Discrete-Time Kronecker Stability Preservation and `k = 3` Threshold Shift
(`main.tex:800–805`, Property 3.10) -/

section KroneckerDiscreteStability
variable {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]

/-- Discrete-time trajectory convergence to `0` and orbit boundedness are unconditionally preserved
under the tensor Kronecker product `Hypermatrix.kronecker A B` from `kroneckerVec x₀ y₀`. -/
theorem tendsto_zero_discDynIter_kronecker (A : Hypermatrix k V ℝ)
    (B : Hypermatrix k W ℝ) (x₀ : V → ℝ) (y₀ : W → ℝ) :
    (Tendsto (discDynIter A x₀) atTop (𝓝 0) →
      Tendsto (discDynIter B y₀) atTop (𝓝 0) →
      Tendsto (discDynIter (kronecker A B) (kroneckerVec x₀ y₀)) atTop (𝓝 0)) ∧
    (Bornology.IsBounded (Set.range (discDynIter A x₀)) →
      Bornology.IsBounded (Set.range (discDynIter B y₀)) →
      Bornology.IsBounded (Set.range (discDynIter (kronecker A B) (kroneckerVec x₀ y₀)))) := by
  refine ⟨fun hx hy ↦ tendsto_pi_nhds.mpr fun ⟨i, j⟩ ↦ ?_, fun hx hy ↦ ?_⟩
  · simp_rw [discDynIter_kronecker, kroneckerVec_apply]
    simpa only [Pi.zero_apply, mul_zero] using
      ((tendsto_pi_nhds.mp hx i).mul (tendsto_pi_nhds.mp hy j))
  · obtain ⟨Rx, hRx⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hx
    obtain ⟨Ry, hRy⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hy
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max Rx 0 * max Ry 0, ?_⟩
    rintro _ ⟨t, rfl⟩; rw [mem_closedBall_zero_iff, discDynIter_kronecker]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))).mpr
      fun ⟨i, j⟩ ↦ ?_
    have hxi : ‖discDynIter A x₀ t i‖ ≤ max Rx 0 := (norm_le_pi_norm _ i).trans
      ((mem_closedBall_zero_iff.mp (hRx ⟨t, rfl⟩)).trans (le_max_left _ _))
    have hyj : ‖discDynIter B y₀ t j‖ ≤ max Ry 0 := (norm_le_pi_norm _ j).trans
      ((mem_closedBall_zero_iff.mp (hRy ⟨t, rfl⟩)).trans (le_max_left _ _))
    simpa only [kroneckerVec_apply, norm_mul] using
      mul_le_mul hxi hyj (norm_nonneg _) (le_max_right Rx 0)

/-- Multiplicative preservation of the discrete-time `odeco` modal contraction condition
`lam i = 0 ∨ |α i| * |lam i| ^ (1 / (k - 2)) < 1` under Kronecker product. -/
theorem kronecker_odeco_disc_eigen_lt_one {U T : Type*}
    {lam : U → ℝ} {mu : T → ℝ} {α : U → ℝ} {β : T → ℝ}
    (hA : ∀ i : U, lam i = 0 ∨ |α i| * |lam i| ^ (1 / ((k : ℝ) - 2)) < 1)
    (hB : ∀ j : T, mu j = 0 ∨ |β j| * |mu j| ^ (1 / ((k : ℝ) - 2)) < 1) :
    ∀ p : U × T, lam p.1 * mu p.2 = 0 ∨
      |α p.1 * β p.2| * |lam p.1 * mu p.2| ^ (1 / ((k : ℝ) - 2)) < 1 := by
  rintro ⟨i, j⟩
  rcases hA i with hi0 | hAi
  · exact Or.inl (by simp [hi0])
  · rcases hB j with hj0 | hBj
    · exact Or.inl (by simp [hj0])
    · right
      rw [abs_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      have hnonneg : 0 ≤ |α i| * |lam i| ^ (1 / ((k : ℝ) - 2)) :=
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
      calc (|α i| * |β j|) * (|lam i| ^ (1 / ((k : ℝ) - 2)) * |mu j| ^ (1 / ((k : ℝ) - 2)))
          = (|α i| * |lam i| ^ (1 / ((k : ℝ) - 2))) *
              (|β j| * |mu j| ^ (1 / ((k : ℝ) - 2))) := by ring
        _ < 1 * 1 := mul_lt_mul'' hAi hBj hnonneg
            (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
        _ = 1 := one_mul 1

/-- For uniformity `k ≤ 2`, discrete-time trajectory convergence to `0` and orbit boundedness are
preserved under the combinatorial Kronecker hypergraph `G.kroneckerProd H`. -/
theorem tendsto_zero_hypergraphDiscIter_kroneckerProd_of_le_two (hk2 : k ≤ 2)
    {G : Hypergraph V} {H : Hypergraph W} (hG : G.IsUniform k) (hH : H.IsUniform k)
    (x₀ : V → ℝ) (y₀ : W → ℝ) :
    (Tendsto (hypergraphDiscIter k G x₀) atTop (𝓝 0) →
      Tendsto (hypergraphDiscIter k H y₀) atTop (𝓝 0) →
      Tendsto (hypergraphDiscIter k (G.kroneckerProd H) (kroneckerVec x₀ y₀)) atTop (𝓝 0)) ∧
    (Bornology.IsBounded (Set.range (hypergraphDiscIter k G x₀)) →
      Bornology.IsBounded (Set.range (hypergraphDiscIter k H y₀)) →
      Bornology.IsBounded
        (Set.range (hypergraphDiscIter k (G.kroneckerProd H) (kroneckerVec x₀ y₀)))) := by
  have heq (z₀ : V × W → ℝ) :
      hypergraphDiscIter k (G.kroneckerProd H) z₀ =
        discDynIter (kronecker (G.adjTensor k) (H.adjTensor k)) z₀ := by
    funext t; rw [hypergraphDiscIter_def, hG.adjTensor_kroneckerProd_of_le_two hk2 hH]
  have hG_eq : hypergraphDiscIter k G x₀ = discDynIter (G.adjTensor k) x₀ :=
    funext fun t ↦ hypergraphDiscIter_def k G x₀ t
  have hH_eq : hypergraphDiscIter k H y₀ = discDynIter (H.adjTensor k) y₀ :=
    funext fun t ↦ hypergraphDiscIter_def k H y₀ t
  rw [heq, hG_eq, hH_eq]
  exact tendsto_zero_discDynIter_kronecker (G.adjTensor k) (H.adjTensor k) x₀ y₀

/- Counterexample for unscaled combinatorial hypergraph discrete stability (`main.tex:800–805`,
Erratum 2) at `k = 3`: the `(3 - 1)! = 2` degree-scaling factor shifts the attraction threshold. -/
/-- For `G = singleEdgeCube 3` and `x₀ = (4 / 5) • 1` on `Fin 3`, `G` is `3`-uniform and its
discrete-time trajectory from `x₀` converges to `0`, whereas on the combinatorial Kronecker product
`G.kroneckerProd G` the trajectory from `kroneckerVec x₀ x₀` diverges in norm to `+∞` (and hence
does not converge to `0`). -/
theorem not_tendsto_zero_hypergraphDiscIter_kroneckerProd_singleEdgeCube_three :
    let G : Hypergraph (Fin 3) := singleEdgeCube 3
    let x₀ : Fin 3 → ℝ := (4 / 5 : ℝ) • 1
    G.IsUniform 3 ∧
      Tendsto (hypergraphDiscIter 3 G x₀) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖hypergraphDiscIter 3 (G.kroneckerProd G) (kroneckerVec x₀ x₀) t‖)
        atTop atTop ∧
      ¬ Tendsto (hypergraphDiscIter 3 (G.kroneckerProd G) (kroneckerVec x₀ x₀))
        atTop (𝓝 0) := by
  intro G x₀
  have hUG : G.IsUniform 3 := isUniform_singleEdgeCube 3
  have hVG : V(G) = Set.univ := singleEdgeCube_vertexSet 3
  have hRegG : G.IsRegularOfDegree 1 := isRegularOfDegree_singleEdgeCube (k := 3) (by decide)
  have hiterG (t : ℕ) :
      hypergraphDiscIter 3 G x₀ t = ((4 / 5 : ℝ) ^ (2 ^ t)) • (1 : Fin 3 → ℝ) := by
    induction t with
    | zero => simp [x₀]
    | succ n ih =>
      rw [hypergraphDiscIter_succ, ih, hypergraphDiscStep_three_smul_one hVG hUG hRegG]
      simp [← pow_mul, ← pow_succ]
  have hiterK (t : ℕ) :
      hypergraphDiscIter 3 (G.kroneckerProd G) (kroneckerVec x₀ x₀) t =
        (((32 / 25 : ℝ) ^ (2 ^ t)) / 2) • (1 : Fin 3 × Fin 3 → ℝ) := by
    have hVKK : V(G.kroneckerProd G) = Set.univ := by simp [hVG]
    induction t with
    | zero =>
      funext ⟨_, _⟩
      simp only [hypergraphDiscIter_zero, kroneckerVec_apply, x₀, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, pow_zero, pow_one]
      norm_num
    | succ n ih =>
      rw [hypergraphDiscIter_succ, ih, hypergraphDiscStep_three_smul_one hVKK hUG.kroneckerProd
        singleEdgeCube_three_kroneckerProd_isRegularOfDegree_two]
      congr 1
      calc (2 : ℝ) * ((32 / 25 : ℝ) ^ (2 ^ n) / 2) ^ 2
          = ((32 / 25 : ℝ) ^ (2 ^ n)) ^ 2 / 2 := by ring
        _ = (32 / 25 : ℝ) ^ (2 ^ (n + 1)) / 2 := by rw [← pow_mul, ← pow_succ]
  have ht_le (t : ℕ) : t ≤ 2 ^ t := t.lt_two_pow_self.le
  have hlimG : Tendsto (hypergraphDiscIter 3 G x₀) atTop (𝓝 0) := by
    rw [show hypergraphDiscIter 3 G x₀ = fun t ↦ ((4 / 5 : ℝ) ^ (2 ^ t)) • (1 : Fin 3 → ℝ)
      from funext hiterG]
    have hpow : Tendsto (fun t : ℕ ↦ (4 / 5 : ℝ) ^ (2 ^ t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (fun _ ↦ by positivity)
        (fun t ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (ht_le t))
    simpa using hpow.smul_const (1 : Fin 3 → ℝ)
  have hlimK :
      Tendsto (fun t ↦ ‖hypergraphDiscIter 3 (G.kroneckerProd G) (kroneckerVec x₀ x₀) t‖)
        atTop atTop := by
    have hdiv : Tendsto (fun t : ℕ ↦ ((32 / 25 : ℝ) ^ (2 ^ t)) / 2) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 32 / 25)).comp
        (tendsto_atTop_mono ht_le tendsto_id)).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono (fun t ↦ ?_) hdiv
    calc ((32 / 25 : ℝ) ^ (2 ^ t)) / 2
        = ‖hypergraphDiscIter 3 (G.kroneckerProd G) (kroneckerVec x₀ x₀) t (0, 0)‖ := by
          rw [hiterK t, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
      _ ≤ ‖hypergraphDiscIter 3 (G.kroneckerProd G) (kroneckerVec x₀ x₀) t‖ :=
          norm_le_pi_norm _ (0, 0)
  exact ⟨hUG, hlimG, hlimK, fun h0 ↦ not_tendsto_atTop_of_tendsto_nhds h0.norm hlimK⟩
end KroneckerDiscreteStability

/-! ### Planar Cubic `odeco` System, `B ⊗ B` Instability, and `B ⊗ B ⊗ B` Stability Restoration
(`main.tex:833–865`, Section 4.3 & Footnote 3) -/

section PlanarCubicBenchmark

/-- Orthonormal basis on `Fin 2` with `u₀ = (√7 / 3, -√2 / 3)` and `u₁ = (√2 / 3, √7 / 3)`. -/
noncomputable def example43Basis (i v : Fin 2) : ℝ :=
  if i = 0 then (if v = 0 then Real.sqrt 7 / 3 else -Real.sqrt 2 / 3)
  else (if v = 0 then Real.sqrt 2 / 3 else Real.sqrt 7 / 3)
/-- Unapplied definitional equality for `example43Basis`. -/
theorem example43Basis_def : example43Basis = fun i v ↦
    if i = 0 then (if v = 0 then Real.sqrt 7 / 3 else -Real.sqrt 2 / 3)
    else (if v = 0 then Real.sqrt 2 / 3 else Real.sqrt 7 / 3) := by rfl
/-- Coordinate evaluation of `example43Basis`. -/
@[simp, grind =] theorem example43Basis_apply (i v : Fin 2) : example43Basis i v =
    if i = 0 then (if v = 0 then Real.sqrt 7 / 3 else -Real.sqrt 2 / 3)
    else (if v = 0 then Real.sqrt 2 / 3 else Real.sqrt 7 / 3) := by rfl

/-- Negative Z-eigenvalue vector `(-2, -1)` on `Fin 2` for `example43Tensor`. -/
def example43Lam (i : Fin 2) : ℝ := if i = 0 then -2 else -1
/-- Unapplied definitional equality for `example43Lam`. -/
theorem example43Lam_def : example43Lam = fun i ↦ if i = 0 then -2 else -1 := by rfl
/-- Coordinate evaluation of `example43Lam`. -/
@[simp, grind =] theorem example43Lam_apply (i : Fin 2) :
    example43Lam i = if i = 0 then -2 else -1 := by rfl

/-- Planar order-`4` symmetric orthogonally decomposable tensor `(-2) u₀^{⊗4} + (-1) u₁^{⊗4}`. -/
noncomputable def example43Tensor : Hypermatrix 4 (Fin 2) ℝ :=
  odecoTensor example43Lam example43Basis
/-- Unapplied definitional equality for `example43Tensor`. -/
theorem example43Tensor_def : example43Tensor = odecoTensor example43Lam example43Basis := by rfl
/-- Entrywise evaluation of `example43Tensor`. -/
@[simp, grind =] theorem example43Tensor_apply (idx : Fin 4 → Fin 2) :
    example43Tensor idx = odecoTensor example43Lam example43Basis idx := by rfl

/-- Order-`4` Kronecker square `kronecker example43Tensor example43Tensor` on `Fin 2 × Fin 2`. -/
noncomputable def example43Kron2 : Hypermatrix 4 (Fin 2 × Fin 2) ℝ :=
  kronecker example43Tensor example43Tensor
/-- Unapplied definitional equality for `example43Kron2`. -/
theorem example43Kron2_def : example43Kron2 = kronecker example43Tensor example43Tensor := by rfl
/-- Entrywise evaluation of `example43Kron2`. -/
@[simp, grind =] theorem example43Kron2_apply (idx : Fin 4 → Fin 2 × Fin 2) :
    example43Kron2 idx = example43Tensor (fun r ↦ (idx r).1) *
      example43Tensor (fun r ↦ (idx r).2) := by rfl

/-- Order-`4` Kronecker cube `kronecker example43Tensor example43Kron2` on
`Fin 2 × (Fin 2 × Fin 2)`. -/
noncomputable def example43Kron3 : Hypermatrix 4 (Fin 2 × (Fin 2 × Fin 2)) ℝ :=
  kronecker example43Tensor example43Kron2
/-- Unapplied definitional equality for `example43Kron3`. -/
theorem example43Kron3_def : example43Kron3 = kronecker example43Tensor example43Kron2 := by rfl
/-- Entrywise evaluation of `example43Kron3`. -/
@[simp, grind =] theorem example43Kron3_apply (idx : Fin 4 → Fin 2 × (Fin 2 × Fin 2)) :
    example43Kron3 idx = example43Tensor (fun r ↦ (idx r).1) *
      example43Kron2 (fun r ↦ (idx r).2) := by rfl

/-- `example43Basis` forms an orthonormal vector basis on `Fin 2`. -/
theorem isOrthonormalVecBasis_example43Basis : IsOrthonormalVecBasis example43Basis := by
  rw [isOrthonormalVecBasis_iff_ite]; intro i j
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> nlinarith [h7, h2]

/- Exact entries and four-decimal bounds for `main.tex:843–860` (`0.5543` vs typo `0.5534`). -/
/-- Mode symmetry, exact algebraic entries, and `< 10⁻⁴` four-decimal approximations for all
distinct symmetric entries of `example43Tensor` (`-34 / 27`, `4 √14 / 27`, `-14 / 27`,
`-√14 / 27`, and `-19 / 27`). -/
theorem example43Tensor_entries :
    example43Tensor.IsSymmetric ∧
    example43Tensor ![0, 0, 0, 0] = -34 / 27 ∧
    example43Tensor ![0, 0, 0, 1] = 4 * Real.sqrt 14 / 27 ∧
    example43Tensor ![0, 0, 1, 1] = -14 / 27 ∧
    example43Tensor ![0, 1, 1, 1] = -Real.sqrt 14 / 27 ∧
    example43Tensor ![1, 1, 1, 1] = -19 / 27 ∧
    (|example43Tensor ![0, 0, 0, 0] - (-1.2593 : ℝ)| < 0.0001 ∧
     |example43Tensor ![0, 0, 0, 1] - (0.5543 : ℝ)| < 0.0001 ∧
     |example43Tensor ![0, 0, 1, 1] - (-0.5185 : ℝ)| < 0.0001 ∧
     |example43Tensor ![0, 1, 1, 1] - (-0.1386 : ℝ)| < 0.0001 ∧
     |example43Tensor ![1, 1, 1, 1] - (-0.7037 : ℝ)| < 0.0001) := by
  have h7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h7_3 : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by linear_combination Real.sqrt 7 * h7sq
  have h7_4 : Real.sqrt 7 ^ 4 = 49 := by linear_combination (Real.sqrt 7 ^ 2 + 7) * h7sq
  have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h2sq
  have h2_4 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * h2sq
  have h14 : Real.sqrt 14 = Real.sqrt 7 * Real.sqrt 2 := by
    rw [show (14 : ℝ) = 7 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  have h0 : example43Tensor ![0, 0, 0, 0] = -34 / 27 := by
    simp only [example43Tensor_apply, odecoTensor_apply, Fin.sum_univ_two, Fin.prod_univ_four,
      Matrix.cons_val_zero, example43Lam_apply, example43Basis_apply]
    norm_num; ring_nf; rw [h7_4, h2_4]; norm_num
  have h1 : example43Tensor ![0, 0, 0, 1] = 4 * Real.sqrt 14 / 27 := by
    simp only [example43Tensor_apply, odecoTensor_apply, Fin.sum_univ_two, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      example43Lam_apply, example43Basis_apply, h14]
    norm_num; ring_nf; rw [h7_3, h2_3]; ring
  have h2e : example43Tensor ![0, 0, 1, 1] = -14 / 27 := by
    simp only [example43Tensor_apply, odecoTensor_apply, Fin.sum_univ_two, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      example43Lam_apply, example43Basis_apply]
    norm_num; ring_nf; rw [h7sq, h2sq]; norm_num
  have h3 : example43Tensor ![0, 1, 1, 1] = -Real.sqrt 14 / 27 := by
    simp only [example43Tensor_apply, odecoTensor_apply, Fin.sum_univ_two, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      example43Lam_apply, example43Basis_apply, h14]
    norm_num; ring_nf; rw [h7_3, h2_3]; ring
  have h4 : example43Tensor ![1, 1, 1, 1] = -19 / 27 := by
    simp only [example43Tensor_apply, odecoTensor_apply, Fin.sum_univ_two, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      example43Lam_apply, example43Basis_apply]
    norm_num; ring_nf; rw [h7_4, h2_4]; norm_num
  have h14_lo : (3.741 : ℝ) < Real.sqrt 14 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.741)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h14_hi : Real.sqrt 14 < (3.742 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.742)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨example43Tensor_def ▸ isSymmetric_odecoTensor example43Lam example43Basis,
    h0, h1, h2e, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; norm_num
  · rw [h1, abs_lt]; constructor <;> linarith
  · rw [h2e]; norm_num
  · rw [h3, abs_lt]; constructor <;> linarith
  · rw [h4]; norm_num

/- Exact cubic polynomial ODE vector field corresponding to `main.tex:835–840`. -/
/-- Coordinatewise cubic polynomial expansion of `contDynRHS example43Tensor x` on `Fin 2 → ℝ`. -/
theorem contDynRHS_example43Tensor (x : Fin 2 → ℝ) :
    contDynRHS example43Tensor x 0 =
      (-34 / 27) * x 0 ^ 3 + (4 * Real.sqrt 14 / 9) * x 0 ^ 2 * x 1 -
        (14 / 9) * x 0 * x 1 ^ 2 - (Real.sqrt 14 / 27) * x 1 ^ 3 ∧
    contDynRHS example43Tensor x 1 =
      (4 * Real.sqrt 14 / 27) * x 0 ^ 3 - (14 / 9) * x 0 ^ 2 * x 1 -
        (Real.sqrt 14 / 9) * x 0 * x 1 ^ 2 - (19 / 27) * x 1 ^ 3 := by
  have h7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h7_3 : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by linear_combination Real.sqrt 7 * h7sq
  have h7_4 : Real.sqrt 7 ^ 4 = 49 := by linear_combination (Real.sqrt 7 ^ 2 + 7) * h7sq
  have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h2sq
  have h2_4 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * h2sq
  have h14 : Real.sqrt 14 = Real.sqrt 7 * Real.sqrt 2 := by
    rw [show (14 : ℝ) = 7 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  constructor <;> {
    rw [contDynRHS_apply, example43Tensor_def, contract_odecoTensor (by decide)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, example43Lam_apply,
      example43Basis_apply, h14]
    norm_num; ring_nf; rw [h7_4, h7_3, h7sq, h2_4, h2_3, h2sq]; ring
  }

/- Stability of `B`, instability of `B ⊗ B`, and stability restoration of `B ⊗ B ⊗ B`
(`main.tex:863–865` & Footnote 3). -/
/-- Global and local asymptotic stability of `0` for `example43Tensor`, orthogonal decomposability
and Lyapunov/asymptotic instability of `0` for `example43Kron2`, and orthogonal decomposability
together with global and local asymptotic stability restoration of `0` for `example43Kron3`. -/
theorem example43_stability_and_kron_powers :
    ODE.IsGloballyAsymptoticallyStableIn (contDynRHS example43Tensor) Set.univ 0 ∧
    ODE.IsLocallyAsymptoticallyStable (contDynRHS example43Tensor) 0 ∧
    IsOdeco example43Kron2 ∧
    ¬ ODE.IsLyapunovStable (contDynRHS example43Kron2) 0 ∧
    ¬ ODE.IsLocallyAsymptoticallyStable (contDynRHS example43Kron2) 0 ∧
    IsOdeco example43Kron3 ∧
    ODE.IsGloballyAsymptoticallyStableIn (contDynRHS example43Kron3) Set.univ 0 ∧
    ODE.IsLocallyAsymptoticallyStable (contDynRHS example43Kron3) 0 := by
  have hu := isOrthonormalVecBasis_example43Basis
  have hlam_neg : ∀ j : Fin 2, example43Lam j < 0 := fun j ↦ by fin_cases j <;> simp
  have hgas1 : ODE.IsGloballyAsymptoticallyStableIn (contDynRHS example43Tensor) Set.univ 0 := by
    rw [example43Tensor_def]
    exact isGloballyAsymptoticallyStableIn_contDynRHS_odecoTensor_even_of_neg 1 hu hlam_neg
  have hlas1 := hgas1.isLocallyAsymptoticallyStable univ_mem
  have hodeco1 : IsOdeco example43Tensor :=
    (isOdeco_iff example43Tensor).mpr ⟨example43Lam, example43Basis, hu, example43Tensor_def⟩
  have hk2_odeco : IsOdeco example43Kron2 := example43Kron2_def ▸ hodeco1.kronecker hodeco1
  have hnot_lyap2 : ¬ ODE.IsLyapunovStable (contDynRHS example43Kron2) 0 := by
    rw [example43Kron2_def, example43Tensor_def]
    exact not_isLyapunovStable_kronecker_odecoTensor_even 1 hu hu
      (example43Tensor_def ▸ hlas1) (example43Tensor_def ▸ hlas1)
  have hnot_las2 : ¬ ODE.IsLocallyAsymptoticallyStable (contDynRHS example43Kron2) 0 := fun h ↦
    hnot_lyap2 h.1
  have hk3_odeco : IsOdeco example43Kron3 := example43Kron3_def ▸ hodeco1.kronecker hk2_odeco
  have hk3_eq : example43Kron3 =
      odecoTensor (fun p : Fin 2 × (Fin 2 × Fin 2) ↦
        example43Lam p.1 * (example43Lam p.2.1 * example43Lam p.2.2))
      (fun p : Fin 2 × (Fin 2 × Fin 2) ↦
        kroneckerVec (example43Basis p.1)
          (kroneckerVec (example43Basis p.2.1) (example43Basis p.2.2))) := by
    simp only [example43Kron3_def, example43Kron2_def, example43Tensor_def, kronecker_odecoTensor]
  have hu3 := hu.kronecker (hu.kronecker hu)
  have hlam3_neg : ∀ p : Fin 2 × (Fin 2 × Fin 2),
      example43Lam p.1 * (example43Lam p.2.1 * example43Lam p.2.2) < 0 := by
    rintro ⟨i, j, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [example43Lam_apply]
  have hgas3 : ODE.IsGloballyAsymptoticallyStableIn (contDynRHS example43Kron3) Set.univ 0 := by
    rw [hk3_eq]
    exact isGloballyAsymptoticallyStableIn_contDynRHS_odecoTensor_even_of_neg 1 hu3 hlam3_neg
  exact ⟨hgas1, hlas1, hk2_odeco, hnot_lyap2, hnot_las2, hk3_odeco, hgas3,
    hgas3.isLocallyAsymptoticallyStable univ_mem⟩
end PlanarCubicBenchmark

end Papers.arxiv_2305_03875
