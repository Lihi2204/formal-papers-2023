module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2306_15175.SEIndefIntegration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SE-Sinc-Nyström Method Convergence

Formalization of the SE-Sinc-Nyström linear system equivalence (`\label{renritsuMMS}`),
limit at infinity (`seSincCollocationLimit`), ODE-to-Volterra bridge (`\eqref{eq:ODE}` to
`\eqref{eq:y(t)}`), the SE-Sinc-Nyström convergence theorem (`\label{thm:SE-Sinc-Nystroem}`,
Hara and Okayama 2019, Theorem 3), and a coupled non-vacuity witness under standard Lean axioms.

## Main declarations

* `seNystromVec`, `seNystromRhs`: vectorization of node values and linear system right-hand side.
* `seNystrom_system_iff_collocation`, `seNystrom_exists_unique_of_isUnit`, `seNystromSol`,
  `seNystrom_sol_spec`, `seNystrom_sol_collocation`: equivalence between `\eqref{renritsuMMS}` and
  collocation at SE nodes, unique solvability for invertible system matrices, and packaged solver.
* `tendsto_seSincNystromApprox_atTop`: asymptotic limit `seSincCollocationLimit` as `t → ∞`.
* `volterra_eq_of_ode_se`: ODE-to-Volterra equivalence on `(0, ∞)` for singular SE integrands.
* `thm_seSinc_Nystrom`, `thm_seSinc_Nystrom_of_ode`, `thm_seSinc_Nystrom_max_sSup`: error bounds
  `O((C + CHat * ‖A⁻¹‖) * √n * exp(-√(π d min(α, β) n)))` (`\label{thm:SE-Sinc-Nystroem}`).
* `seSincNystrom_witness`: coupled `m = 1` non-vacuity witness proving invertibility for all
  `n ≥ 1` and the convergence bound.

## Source correspondence

* `sinc-coll-initval.tex`:
  - Section 3.1 (`\label{sec:SE-SNM}`): `\label{renritsuMMS}`, `\label{eq:ynMMS}`,
    `\label{thm:SE-Sinc-Nystroem}` (Hara and Okayama 2019, Theorem 3).
  - Section 4.1 (`\label{sec:SE-SCM}`): limit $\lim_{t \to \infty} \mathbf{y}^{(l)}(t) =
    \mathbf{p}^{(\psi)}$ (`tendsto_seSincNystromApprox_atTop`).

-/

public section

open Complex Real Set Filter Topology MeasureTheory Finset Matrix
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2306_15175

private lemma sincIndefInt_eq (j : ℤ) (h x : ℝ) : sincIndefInt j h x =
    h * (1 / 2 + Real.sineIntegral (Real.pi * (x - (j : ℝ) * h) / h) / Real.pi) := rfl
private lemma nystromIndefMatrix_eq (M N : ℕ) (i j : Fin (M + N + 1)) :
    nystromIndefMatrix M N i j = ((1 / 2 +
      Real.sineIntegral (Real.pi * ((i.val : ℝ) - (j.val : ℝ))) / Real.pi : ℝ) : ℂ) := rfl
private lemma seSincNystromSystemMatrix_eq {m : ℕ} (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M N : ℕ) (h : ℝ) :
    seSincNystromSystemMatrix K M N h = 1 - Matrix.of fun p q ↦
      (h : ℂ) * nystromIndefMatrix M N p.2 q.2 *
        (seTransformDeriv (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
        K (seTransform (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 q.1 := rfl
private lemma seSincNystromApprox_eq {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ) (yNodes : ℤ → Fin m → ℂ)
    (M N : ℕ) (h t : ℝ) (i : Fin m) :
    seSincNystromApprox r K g yNodes M N h t i =
      r i + ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        ((∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * yNodes j k) +
          g (seTransform ((j : ℝ) * h)) i) *
        ((seTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (seInv t) : ℂ)) := rfl
private lemma seTransformDeriv_eq (x : ℝ) :
    seTransformDeriv x = Real.exp x / (1 + Real.exp x) := rfl
private lemma seTruncM_eq (α β : ℝ) (n : ℕ) :
    seTruncM α β n = if min α β = α then n else Nat.ceil ((β / α) * (n : ℝ)) := rfl
private lemma seTruncN_eq (α β : ℝ) (n : ℕ) :
    seTruncN α β n = if min α β = α then Nat.ceil ((α / β) * (n : ℝ)) else n := rfl
private lemma seStep_pos' {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < seStep d μ n := by
  rw [seStep_def]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  exact Real.sqrt_pos.mpr (by positivity)

/-! ### 1. Nyström Vector, Right-Hand Side, and System-Collocation Equivalence -/

/-- Stacked node-value vector $\mathbf{Y}^{(\psi)}$ in `\label{renritsuMMS}`, indexed by
`Fin m × Fin (M + N + 1)`. -/
noncomputable def seNystromVec (M : ℕ) {m N : ℕ} (yNodes : ℤ → Fin m → ℂ) :
    Fin m × Fin (M + N + 1) → ℂ :=
  fun p ↦ yNodes ((p.2.val : ℤ) - (M : ℤ)) p.1

/-- Definitional expansion of `seNystromVec`. -/
theorem seNystromVec_def (M : ℕ) {m N : ℕ} (yNodes : ℤ → Fin m → ℂ) :
    seNystromVec (m := m) (N := N) M yNodes =
      fun p : Fin m × Fin (M + N + 1) ↦ yNodes ((p.2.val : ℤ) - (M : ℤ)) p.1 := by rfl

/-- Pointwise evaluation of `seNystromVec`. -/
@[simp]
theorem seNystromVec_apply (M : ℕ) {m N : ℕ} (yNodes : ℤ → Fin m → ℂ)
    (p : Fin m × Fin (M + N + 1)) :
    seNystromVec M yNodes p = yNodes ((p.2.val : ℤ) - (M : ℤ)) p.1 := by rfl

/-- Right-hand side vector $\mathbf{R} + \{I_m \otimes (h I_l^{(-1)} D_l^{(\psi)})\}
\mathbf{G}^{(\psi)}$ of the SE-Sinc-Nyström linear system (`\label{renritsuMMS}`). -/
noncomputable def seNystromRhs {m : ℕ} (r : Fin m → ℂ) (g : ℂ → Fin m → ℂ)
    (M N : ℕ) (h : ℝ) : Fin m × Fin (M + N + 1) → ℂ :=
  fun p ↦ r p.1 + ∑ q2 : Fin (M + N + 1),
    (h : ℂ) * nystromIndefMatrix M N p.2 q2 *
      (seTransformDeriv (((q2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      g (seTransform (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1

/-- Definitional expansion of `seNystromRhs`. -/
theorem seNystromRhs_def {m : ℕ} (r : Fin m → ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) :
    seNystromRhs r g M N h = fun p ↦ r p.1 + ∑ q2 : Fin (M + N + 1),
      (h : ℂ) * nystromIndefMatrix M N p.2 q2 *
        (seTransformDeriv (((q2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
        g (seTransform (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 := by rfl

/-- Pointwise evaluation of `seNystromRhs`. -/
@[simp]
theorem seNystromRhs_apply {m : ℕ} (r : Fin m → ℂ) (g : ℂ → Fin m → ℂ)
    (M N : ℕ) (h : ℝ) (p : Fin m × Fin (M + N + 1)) :
    seNystromRhs r g M N h p = r p.1 + ∑ q2 : Fin (M + N + 1),
      (h : ℂ) * nystromIndefMatrix M N p.2 q2 *
        (seTransformDeriv (((q2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
        g (seTransform (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 := by rfl

private lemma sum_fin_eq_sum_Icc {α : Type*} [AddCommMonoid α] (M N : ℕ) (F : ℤ → α) :
    ∑ q2 : Fin (M + N + 1), F ((q2.val : ℤ) - (M : ℤ)) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), F j := by
  refine Finset.sum_bij (fun q2 _ ↦ (q2.val : ℤ) - (M : ℤ))
    (fun q2 _ ↦ Finset.mem_Icc.mpr (by omega)) (fun a _ b _ hab ↦ Fin.ext (by omega))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_Icc] at hj
  exact ⟨⟨(j + (M : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

private lemma ofReal_sincIndefInt_node {M N : ℕ} {h : ℝ} (hh : 0 < h)
    (p2 q2 : Fin (M + N + 1)) :
    (sincIndefInt ((q2.val : ℤ) - (M : ℤ)) h
        (seInv (seTransform (((p2.val : ℤ) - (M : ℤ) : ℝ) * h))) : ℂ) =
      (h : ℂ) * nystromIndefMatrix M N p2 q2 := by
  rw [seInv_seTransform, sincIndefInt_eq, nystromIndefMatrix_eq, ← Complex.ofReal_mul]
  congr 2
  rw [show Real.pi * (((p2.val : ℤ) - (M : ℤ) : ℝ) * h -
      (((q2.val : ℤ) - (M : ℤ) : ℤ) : ℝ) * h) / h =
    Real.pi * ((p2.val : ℝ) - (q2.val : ℝ)) by push_cast; field_simp [hh.ne']; ring]

private lemma seNystrom_residual_eq {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h)
    (p : Fin m × Fin (M + N + 1)) :
    (seSincNystromSystemMatrix K M N h *ᵥ seNystromVec M yNodes) p -
        seNystromRhs r g M N h p =
      yNodes ((p.2.val : ℤ) - (M : ℤ)) p.1 -
        seSincNystromApprox r K g yNodes M N h
          (seTransform (((p.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 := by
  rw [seSincNystromSystemMatrix_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    seNystromVec_apply, seNystromRhs_apply, seSincNystromApprox_eq]
  have hB :
      ((Matrix.of fun a b ↦ (h : ℂ) * nystromIndefMatrix M N a.2 b.2 *
          (seTransformDeriv (((b.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
          K (seTransform (((b.2.val : ℤ) - (M : ℤ) : ℝ) * h)) a.1 b.1) *ᵥ
          seNystromVec M yNodes) p =
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (∑ k : Fin m, K (seTransform ((j : ℝ) * h)) p.1 k * yNodes j k) *
            ((seTransformDeriv ((j : ℝ) * h) : ℂ) *
              (sincIndefInt j h
                (seInv (seTransform (((p.2.val : ℤ) - (M : ℤ) : ℝ) * h))) : ℂ)) := by
    change ∑ q : Fin m × Fin (M + N + 1), _ = _
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← sum_fin_eq_sum_Icc M N]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    simp only [Matrix.of_apply, seNystromVec_apply, Finset.sum_mul]
    rw [ofReal_sincIndefInt_node hh p.2 q2]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hG :
      ∑ q2 : Fin (M + N + 1), (h : ℂ) * nystromIndefMatrix M N p.2 q2 *
          (seTransformDeriv (((q2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
          g (seTransform (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 =
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), g (seTransform ((j : ℝ) * h)) p.1 *
          ((seTransformDeriv ((j : ℝ) * h) : ℂ) *
            (sincIndefInt j h
              (seInv (seTransform (((p.2.val : ℤ) - (M : ℤ) : ℝ) * h))) : ℂ)) := by
    rw [← sum_fin_eq_sum_Icc M N]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    rw [ofReal_sincIndefInt_node hh p.2 q2]; push_cast; ring
  rw [hB, hG]; simp only [add_mul, Finset.sum_add_distrib]; ring

/-- Equivalence between the SE-Sinc-Nyström linear system `\eqref{renritsuMMS}` and the
collocation equations $\mathbf{y}^{(l)}(\psi(j h)) = \mathrm{seSincNystromApprox}(\psi(j h))$
at every node $j \in \{-M, \dots, N\}$. -/
theorem seNystrom_system_iff_collocation {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h) :
    seSincNystromSystemMatrix K M N h *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h ↔
      ∀ i : Fin m, ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        yNodes j i =
          seSincNystromApprox r K g yNodes M N h (seTransform ((j : ℝ) * h)) i := by
  constructor
  · intro hsys i j hj
    rw [Finset.mem_Icc] at hj
    let p2 : Fin (M + N + 1) := ⟨(j + (M : ℤ)).toNat, by omega⟩
    have hp2 : (p2.val : ℤ) - (M : ℤ) = j := by dsimp [p2]; omega
    have hq : ((p2.val : ℤ) - (M : ℤ) : ℝ) = (j : ℝ) := by rw [← hp2]; push_cast; rfl
    have hres := seNystrom_residual_eq r K g yNodes M N hh (i, p2)
    rw [hsys, sub_self, hp2, hq] at hres
    exact sub_eq_zero.mp hres.symm
  · intro hcol; ext p
    have hres := seNystrom_residual_eq r K g yNodes M N hh p
    have hcol' := hcol p.1 ((p.2.val : ℤ) - (M : ℤ)) (Finset.mem_Icc.mpr (by omega))
    push_cast at hres hcol'
    rw [hcol', sub_self] at hres
    exact sub_eq_zero.mp hres

/-- Existence and uniqueness of the solution to the SE-Sinc-Nyström linear system
`\eqref{renritsuMMS}` whenever `seSincNystromSystemMatrix K M N h` has unit determinant. -/
theorem seNystrom_exists_unique_of_isUnit {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ)
    (hA : IsUnit (seSincNystromSystemMatrix K M N h).det) :
    ∃! v : Fin m × Fin (M + N + 1) → ℂ,
      seSincNystromSystemMatrix K M N h *ᵥ v = seNystromRhs r g M N h := by
  set A := seSincNystromSystemMatrix K M N h
  refine ⟨A⁻¹ *ᵥ seNystromRhs r g M N h, ?_, fun v hv ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  · rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]

/-- Packaged node-value function obtained by solving `\eqref{renritsuMMS}` via the matrix
inverse `A⁻¹ *ᵥ seNystromRhs`. -/
noncomputable def seNystromSol {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (M N : ℕ) (h : ℝ) : ℤ → Fin m → ℂ :=
  let v := (seSincNystromSystemMatrix K M N h)⁻¹ *ᵥ seNystromRhs r g M N h
  fun j i ↦ if hj : -(M : ℤ) ≤ j ∧ j ≤ (N : ℤ) then
    v (i, ⟨(j + (M : ℤ)).toNat, by omega⟩) else 0

/-- Definitional expansion of `seNystromSol`. -/
theorem seNystromSol_def {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) :
    seNystromSol r K g M N h =
      let v := (seSincNystromSystemMatrix K M N h)⁻¹ *ᵥ seNystromRhs r g M N h
      fun j i ↦ if hj : -(M : ℤ) ≤ j ∧ j ≤ (N : ℤ) then
        v (i, ⟨(j + (M : ℤ)).toNat, by omega⟩) else 0 := by rfl

/-- Stacking `seNystromSol` reproduces `A⁻¹ *ᵥ seNystromRhs`. -/
@[simp]
theorem seNystromVec_seNystromSol {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) :
    seNystromVec M (seNystromSol r K g M N h) =
      (seSincNystromSystemMatrix K M N h)⁻¹ *ᵥ seNystromRhs r g M N h := by
  ext p; rw [seNystromVec_apply, seNystromSol_def]; dsimp only
  have hp : -(M : ℤ) ≤ (p.2.val : ℤ) - (M : ℤ) ∧ (p.2.val : ℤ) - (M : ℤ) ≤ (N : ℤ) := by omega
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  congr 1; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

/-- `seNystromSol` solves the SE-Sinc-Nyström linear system `\eqref{renritsuMMS}` whenever
`seSincNystromSystemMatrix K M N h` has unit determinant. -/
theorem seNystrom_sol_spec {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (M N : ℕ) (h : ℝ) (hA : IsUnit (seSincNystromSystemMatrix K M N h).det) :
    seSincNystromSystemMatrix K M N h *ᵥ seNystromVec M (seNystromSol r K g M N h) =
      seNystromRhs r g M N h := by
  rw [seNystromVec_seNystromSol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA,
    Matrix.one_mulVec]

/-- `seNystromSol` satisfies the collocation equations at all SE nodes $j \in \{-M, \dots, N\}$. -/
theorem seNystrom_sol_collocation {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (M N : ℕ) {h : ℝ} (hh : 0 < h)
    (hA : IsUnit (seSincNystromSystemMatrix K M N h).det) :
    ∀ i : Fin m, ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      seNystromSol r K g M N h j i =
        seSincNystromApprox r K g (seNystromSol r K g M N h) M N h
          (seTransform ((j : ℝ) * h)) i :=
  (seNystrom_system_iff_collocation r K g (seNystromSol r K g M N h) M N hh).mp
    (seNystrom_sol_spec r K g M N h hA)

/-! ### 2. Terminal Limit at Infinity (`\label{sec:SE-SCM}`) -/

private lemma tendsto_sincIndefInt_seInv_atTop (j : ℤ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun t : ℝ ↦ sincIndefInt j h (seInv t)) atTop (𝓝 h) := by
  have hseInv : Tendsto seInv atTop atTop := by
    rw [show seInv = fun t : ℝ ↦ Real.log (Real.exp t + (-1 : ℝ)) by
      ext t; rw [seInv_def, sub_eq_add_neg]]
    exact Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ) Real.tendsto_exp_atTop)
  have harg : Tendsto (fun t : ℝ ↦ Real.pi * (seInv t - (j : ℝ) * h) / h) atTop atTop := by
    rw [show (fun t : ℝ ↦ Real.pi * (seInv t - (j : ℝ) * h) / h) =
        fun t ↦ (Real.pi / h) * (seInv t + (-((j : ℝ) * h))) by ext t; ring]
    exact (Filter.tendsto_atTop_add_const_right atTop _ hseInv).const_mul_atTop
      (div_pos Real.pi_pos hh)
  have hlim : Tendsto (fun t : ℝ ↦
      h * (1 / 2 + Real.sineIntegral (Real.pi * (seInv t - (j : ℝ) * h) / h) / Real.pi))
      atTop (𝓝 (h * (1 / 2 + (Real.pi / 2) / Real.pi))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.add ((Real.tendsto_sineIntegral_atTop.comp harg).div_const Real.pi))
  rw [show h * (1 / 2 + (Real.pi / 2) / Real.pi) = h by field_simp [Real.pi_ne_zero]; ring] at hlim
  exact hlim.congr fun t ↦ (sincIndefInt_eq j h (seInv t)).symm

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ) (L : ι → ℂ)
    (hF : ∀ j ∈ s, Tendsto (F j) atTop (𝓝 (L j))) :
    Tendsto (fun t ↦ ∑ j ∈ s, F j t) atTop (𝓝 (∑ j ∈ s, L j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Asymptotic limit $\lim_{t \to \infty} \mathbf{y}^{(l)}(t) = \mathbf{p}^{(\psi)}$ for the
SE-Sinc-Nyström approximate solution (`\label{sec:SE-SCM}`). -/
theorem tendsto_seSincNystromApprox_atTop {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h) (i : Fin m) :
    Tendsto (fun t : ℝ ↦ seSincNystromApprox r K g yNodes M N h t i) atTop
      (𝓝 (seSincCollocationLimit r K g yNodes M N h i)) := by
  have hsum := tendsto_finset_sum_atTop (Finset.Icc (-(M : ℤ)) (N : ℤ))
    (fun j t ↦ ((∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * yNodes j k) +
      g (seTransform ((j : ℝ) * h)) i) *
      ((seTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (seInv t) : ℂ)))
    (fun j ↦ ((∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * yNodes j k) +
      g (seTransform ((j : ℝ) * h)) i) * ((seTransformDeriv ((j : ℝ) * h) : ℂ) * (h : ℂ)))
    fun j _ ↦ tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_sincIndefInt_seInv_atTop j hh)))
  have heq :
      r i + ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          ((∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * yNodes j k) +
            g (seTransform ((j : ℝ) * h)) i) *
          ((seTransformDeriv ((j : ℝ) * h) : ℂ) * (h : ℂ)) =
        seSincCollocationLimit r K g yNodes M N h i := by
    rw [seSincCollocationLimit_def, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← heq]
  simpa only [seSincNystromApprox_eq] using tendsto_const_nhds.add hsum

/-! ### 3. ODE-to-Volterra Integral Equation Bridge -/

private lemma rhs_se_differentiableOn_and_bound {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hMK : 0 ≤ M_K)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    let f : Fin m → ℂ → ℂ := fun i z ↦ (∑ k : Fin m, K z i k * y k z) + g z i
    (∀ i : Fin m, DifferentiableOn ℂ (f i) (seDomain d)) ∧
      (∀ i : Fin m, ∀ z ∈ seDomain d,
        ‖f i z‖ ≤ ((m : ℝ) * M_K * c_y + c_g) *
          ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) := by
  intro f
  refine ⟨fun i ↦ (DifferentiableOn.fun_sum fun k _ ↦ (hK_diff i k).mul (hy_diff k)).add
    (hg_diff i), fun i z hz ↦ ?_⟩
  have hsum_bd : ‖∑ k : Fin m, K z i k * y k z‖ ≤
      (m : ℝ) * M_K * c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin m, ‖K z i k * y k z‖
        ≤ ∑ _k : Fin m, M_K * (c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (hK_bound z hz i k) (hy_bound z hz k) (norm_nonneg _) hMK
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  exact (norm_add_le _ _).trans ((add_le_add hsum_bd (hg_bound z hz i)).trans_eq (by ring))

private lemma ofReal_mem_seDomain' {d t : ℝ} (hd0 : 0 < d) (ht : 0 < t) :
    (t : ℂ) ∈ seDomain d :=
  ⟨(seInv t : ℂ), by rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]; exact hd0,
    by rw [seTransformC_ofReal, seTransform_seInv ht]⟩

private lemma intervalIntegrable_se_f {f : ℂ → ℂ} {d cDagger α β t : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (ht : 0 < t) : IntervalIntegrable (fun s : ℝ ↦ f (s : ℂ)) volume 0 t := by
  have hcont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioi 0) :=
    hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hs ↦
      ofReal_mem_seDomain' hd0 hs
  have hrpow := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := α - 1) (by linarith))
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    ((hrpow.const_mul (cDagger * (1 + t) ^ (1 - α))).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ⟨hs0, hst⟩
  have hexp : ‖Complex.exp (-(s : ℂ))‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg _)
    (by rw [Complex.norm_exp]; simp [hs0.le]) hβ0.le
  have hdiv : ‖(s : ℂ) / (1 + (s : ℂ))‖ = s / (1 + s) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hs0.le (by linarith))]
  have hrpow_le : (s / (1 + s)) ^ (α - 1) ≤ (1 + t) ^ (1 - α) * s ^ (α - 1) := by
    refine (Real.rpow_le_rpow_of_nonpos (div_pos hs0 (by linarith : 0 < 1 + t))
      (div_le_div_of_nonneg_left hs0.le (by linarith) (by linarith))
      (sub_nonpos.mpr hα1)).trans_eq ?_
    rw [Real.div_rpow hs0.le (by linarith), show α - 1 = -(1 - α) by ring,
      Real.rpow_neg (by linarith : 0 ≤ 1 + t), div_inv_eq_mul, mul_comm]
  exact (hf_bound (s : ℂ) (ofReal_mem_seDomain' hd0 hs0)).trans (by
    rw [hdiv]; exact (mul_le_of_le_one_right (by positivity) hexp).trans
      ((mul_le_mul_of_nonneg_left hrpow_le hc.le).trans_eq (by ring)))

/-- ODE-to-Volterra bridge (`\eqref{eq:ODE}` to `\eqref{eq:y(t)}`): any `seDomain d`-analytic
solution `y` to the initial value problem `y'(t) = K(t) y(t) + g(t)` (`t > 0`), continuous on
`[0, ∞)` with `y(0) = r`, satisfies the Volterra integral equation for all `t > 0`. -/
theorem volterra_eq_of_ode_se {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0))
    (hy_init : ∀ i : Fin m, y i 0 = r i)
    (hy_deriv : ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
        ((∑ k : Fin m, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t) :
    ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      y i (t : ℂ) = r i +
        ∫ s in (0 : ℝ)..t, ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i) := by
  let f : Fin m → ℂ → ℂ := fun i z ↦ (∑ k : Fin m, K z i k * y k z) + g z i
  obtain ⟨hf_diff, hf_bound⟩ := rhs_se_differentiableOn_and_bound hMK.le
    hK_diff hK_bound hy_diff hy_bound hg_diff hg_bound
  have hcDagger : 0 < (m : ℝ) * M_K * c_y + c_g := by positivity
  intro i t ht
  have hint := intervalIntegrable_se_f hd0 hcDagger hα0 hα1 hβ0 (hf_diff i) (hf_bound i) ht
  have hcont_sub : ContinuousOn (fun s : ℝ ↦ y i (s : ℂ)) (Set.Icc 0 t) :=
    (hy_cont i).mono Set.Icc_subset_Ici_self
  have h0 : Tendsto (fun s : ℝ ↦ y i (s : ℂ)) (𝓝[>] 0) (𝓝 (r i)) := by
    simpa [hy_init i] using (hcont_sub 0 (Set.left_mem_Icc.mpr ht.le)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT ht) Set.Ioo_subset_Icc_self))
  have ht_lim : Tendsto (fun s : ℝ ↦ y i (s : ℂ)) (𝓝[<] t) (𝓝 (y i (t : ℂ))) :=
    (hcont_sub t (Set.right_mem_Icc.mpr ht.le)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht) Set.Ioo_subset_Icc_self))
  linear_combination -(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs ↦ hy_deriv i s hs.1) hint h0 ht_lim)

/-! ### 4. SE-Sinc-Nyström Convergence Theorem (`\label{thm:SE-Sinc-Nystroem}`) -/

private lemma seSincNystromApprox_exact_eq {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (y : Fin m → ℂ → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) :
    seSincNystromApprox r K g (fun j k ↦ y k (seTransform ((j : ℝ) * h))) M N h t i =
      r i + seSincIndefApprox (fun z ↦ (∑ k : Fin m, K z i k * y k z) + g z i) M N h t := by
  rw [seSincNystromApprox_eq, seSincIndefApprox_def]

/-- **SE-Sinc-Nyström convergence theorem** (`\label{thm:SE-Sinc-Nystroem}`, Hara and Okayama
2019, Theorem 3): for a system of initial value problems whose kernel `K`, solution `y`, and
source `g` are analytic on `seDomain d` ($0 < d < \pi$) with `‖K z i j‖ ≤ M_K` and algebraic-
exponential boundary decay `α ∈ (0, 1]`, `β > 0`, the SE-Sinc-Nyström approximate solution
converges at rate `O((C + CHat * ‖A⁻¹‖) * √n * exp(-√(π d min(α, β) n)))`. -/
theorem thm_seSinc_Nystrom {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      y i (t : ℂ) = r i +
        ∫ s in (0 : ℝ)..t, ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i)) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := seTruncM α β n; let N := seTruncN α β n
      let h := seStep d (min α β) n; let A := seSincNystromSystemMatrix K M N h
      IsUnit A.det → ∀ yNodes : ℤ → Fin m → ℂ,
        A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h →
          ∀ i : Fin m, ∀ t : ℝ, 0 < t →
            ‖y i (t : ℂ) - seSincNystromApprox r K g yNodes M N h t i‖ ≤
              (C + CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) *
                Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  let f : Fin m → ℂ → ℂ := fun i z ↦ (∑ k : Fin m, K z i k * y k z) + g z i
  obtain ⟨hf_diff, hf_bound⟩ := rhs_se_differentiableOn_and_bound hMK.le
    hK_diff hK_bound hy_diff hy_bound hg_diff hg_bound
  have hcDagger : 0 < (m : ℝ) * M_K * c_y + c_g := by positivity
  choose C_i hC_i_pos hC_i_bd using fun i : Fin m ↦
    thm_seSinc_indef hd0 hd hcDagger hα0 hα1 hβ0 (hf_diff i) (hf_bound i)
  let C_indef : ℝ := 1 + ∑ i : Fin m, C_i i
  have hC_indef_pos : 0 < C_indef := by
    have hnn : 0 ≤ ∑ i : Fin m, C_i i := Finset.sum_nonneg fun i _ ↦ (hC_i_pos i).le
    dsimp [C_indef]; linarith
  have hC_le : ∀ i : Fin m, C_i i ≤ C_indef := fun i ↦ by
    have h1 := Finset.single_le_sum (f := C_i) (fun k _ ↦ (hC_i_pos k).le) (Finset.mem_univ i)
    dsimp [C_indef]; linarith
  let μ : ℝ := min α β
  have hμ_pos : 0 < μ := lt_min hα0 hβ0
  let CHat : ℝ :=
    1 + (m : ℝ) * M_K * C_indef * 3 * (1 + 2 / Real.pi) * Real.sqrt (Real.pi * d / μ)
  refine ⟨C_indef, hC_indef_pos, CHat, by dsimp [CHat]; positivity, ?_⟩
  intro n hn M N h A hA yNodes hsys i t ht
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  have hh_pos : 0 < h := seStep_pos' hd0 hμ_pos hn
  let E : ℝ := Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ)))
  have hE_pos : 0 < E := Real.exp_pos _
  let yExact : ℤ → Fin m → ℂ := fun j k ↦ y k (seTransform ((j : ℝ) * h))
  let w : Fin m × Fin (M + N + 1) → ℂ := seNystromVec M yExact - seNystromVec M yNodes
  have hres_bd : ∀ p : Fin m × Fin (M + N + 1), ‖(A *ᵥ w) p‖ ≤ C_indef * E := fun p ↦ by
    let j : ℤ := (p.2.val : ℤ) - (M : ℤ)
    let tj : ℝ := seTransform ((j : ℝ) * h)
    have htj_pos : 0 < tj := seTransform_pos _
    have hAw : (A *ᵥ w) p =
        (∫ s in (0 : ℝ)..tj, f p.1 (s : ℂ)) - seSincIndefApprox (f p.1) M N h tj := by
      have hres1 := seNystrom_residual_eq r K g yExact M N hh_pos p
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      calc (A *ᵥ seNystromVec M yExact) p - (A *ᵥ seNystromVec M yNodes) p
          = ((A *ᵥ seNystromVec M yExact) p - seNystromRhs r g M N h p) -
              ((A *ᵥ seNystromVec M yNodes) p - seNystromRhs r g M N h p) := by ring
        _ = yExact j p.1 - seSincNystromApprox r K g yExact M N h tj p.1 := by
            rw [hsys, sub_self, sub_zero]
            simpa [A, yExact, tj, j] using hres1
        _ = (r p.1 + ∫ s in (0 : ℝ)..tj, f p.1 (s : ℂ)) -
              (r p.1 + seSincIndefApprox (f p.1) M N h tj) := by
            dsimp only [yExact, tj]; rw [hy_eq p.1 tj htj_pos, seSincNystromApprox_exact_eq]
        _ = (∫ s in (0 : ℝ)..tj, f p.1 (s : ℂ)) - seSincIndefApprox (f p.1) M N h tj := by ring
    rw [hAw]
    exact (hC_i_bd p.1 n hn tj htj_pos).trans (mul_le_mul_of_nonneg_right (hC_le p.1) hE_pos.le)
  have hw_vec : ‖w‖ ≤ ‖A⁻¹‖ * (C_indef * E) := by
    have hAw_norm : ‖A *ᵥ w‖ ≤ C_indef * E := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hres_bd
    calc ‖w‖ = ‖A⁻¹ *ᵥ (A *ᵥ w)‖ := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
      _ ≤ ‖A⁻¹‖ * ‖A *ᵥ w‖ := Matrix.linfty_opNorm_mulVec A⁻¹ (A *ᵥ w)
      _ ≤ ‖A⁻¹‖ * (C_indef * E) := mul_le_mul_of_nonneg_left hAw_norm (norm_nonneg _)
  have hnode_bd : ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), ∀ k : Fin m,
      ‖yExact j k - yNodes j k‖ ≤ ‖A⁻¹‖ * (C_indef * E) := fun j hj k ↦ by
    rw [Finset.mem_Icc] at hj
    let q2 : Fin (M + N + 1) := ⟨(j + (M : ℤ)).toNat, by omega⟩
    have hw_pt : w (k, q2) = yExact j k - yNodes j k := by
      simp [w, seNystromVec_apply, show (q2.val : ℤ) - (M : ℤ) = j by dsimp [q2]; omega]
    exact hw_pt ▸ (norm_le_pi_norm w (k, q2)).trans hw_vec
  have hsub :
      seSincNystromApprox r K g yExact M N h t i - seSincNystromApprox r K g yNodes M N h t i =
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)) *
            ((seTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (seInv t) : ℂ)) := by
    simp only [seSincNystromApprox_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_mul]; congr 1
    simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit : y i (t : ℂ) - seSincNystromApprox r K g yNodes M N h t i =
      ((∫ s in (0 : ℝ)..t, f i (s : ℂ)) - seSincIndefApprox (f i) M N h t) +
        ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)) *
            ((seTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (seInv t) : ℂ)) := by
    have hexact := seSincNystromApprox_exact_eq r K g y M N h t i
    rw [hy_eq i t ht]; linear_combination hsub - hexact
  have hfirst_step : C_indef * E ≤ C_indef * Real.sqrt (n : ℝ) * E := by
    rw [mul_assoc C_indef]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE_pos.le hsqrt_ge1) hC_indef_pos.le
  have hfirst : ‖(∫ s in (0 : ℝ)..t, f i (s : ℂ)) - seSincIndefApprox (f i) M N h t‖ ≤
      C_indef * Real.sqrt (n : ℝ) * E :=
    (hC_i_bd i n hn t ht).trans ((mul_le_mul_of_nonneg_right (hC_le i) hE_pos.le).trans hfirst_step)
  have hterm_bd : ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ‖(∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)) *
          ((seTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (seInv t) : ℂ))‖ ≤
        ((m : ℝ) * M_K * C_indef * (1 + 2 / Real.pi) * ‖A⁻¹‖ * E) * h := fun j hj ↦ by
    have hK_sum : ‖∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)‖ ≤
        (m : ℝ) * M_K * (‖A⁻¹‖ * (C_indef * E)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k : Fin m, ‖K (seTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)‖
          ≤ ∑ _k : Fin m, M_K * (‖A⁻¹‖ * (C_indef * E)) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul]
              exact mul_le_mul (hK_bound _ (ofReal_mem_seDomain' hd0 (seTransform_pos _)) i k)
                (hnode_bd j hj k) (norm_nonneg _) hMK.le
        _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hderiv_le : |seTransformDeriv ((j : ℝ) * h)| ≤ 1 := by
      rw [seTransformDeriv_eq, abs_of_pos (div_pos (Real.exp_pos _) (by positivity))]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hweight : ‖(seTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (seInv t) : ℂ)‖ ≤
        h * (1 + 2 / Real.pi) := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul hderiv_le ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [sincIndefInt_eq, abs_mul, abs_of_pos hh_pos]
      exact mul_le_mul_of_nonneg_left (Approximation.abs_one_half_add_sineIntegral_div_pi_le _)
        hh_pos.le
    rw [norm_mul]
    exact (mul_le_mul hK_sum hweight (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hmax : max M N = n := max_seTruncM_seTruncN hα0 hβ0 n
  have hcard : ((Finset.Icc (-(M : ℤ)) (N : ℤ)).card : ℝ) ≤ 3 * (n : ℝ) := by
    rw [Int.card_Icc, show (N + 1 - -(M : ℤ)).toNat = M + N + 1 by omega]
    have hM' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmax ▸ le_max_left M N
    have hN' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmax ▸ le_max_right M N
    push_cast; linarith
  have hnh : (n : ℝ) * h = Real.sqrt (Real.pi * d / μ) * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) * h)]
    congr 1; dsimp [h, μ]; rw [seStep_def, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hsecond :
      ‖∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (∑ k : Fin m, K (seTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)) *
            ((seTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (seInv t) : ℂ))‖ ≤
        (CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) * E := by
    have hsum1 :
        ‖∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), _‖ ≤
          (3 * (n : ℝ)) * (((m : ℝ) * M_K * C_indef * (1 + 2 / Real.pi) * ‖A⁻¹‖ * E) * h) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bd).trans
        ((by rw [Finset.sum_const, nsmul_eq_mul] :
          ∑ _j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), _ = _).le.trans
          (mul_le_mul_of_nonneg_right hcard (by positivity))))
    have hsum2 :
        (3 * (n : ℝ)) * (((m : ℝ) * M_K * C_indef * (1 + 2 / Real.pi) * ‖A⁻¹‖ * E) * h) =
          (((m : ℝ) * M_K * C_indef * 3 * (1 + 2 / Real.pi) *
            Real.sqrt (Real.pi * d / μ)) * ‖A⁻¹‖) * Real.sqrt (n : ℝ) * E := by
      calc _ = ((m : ℝ) * M_K * C_indef * 3 * (1 + 2 / Real.pi) * ‖A⁻¹‖ * E) * ((n : ℝ) * h) :=
            by ring
        _ = _ := by rw [hnh]; ring
    have h0 : 0 ≤ ‖A⁻¹‖ * Real.sqrt (n : ℝ) * E := by positivity
    exact hsum1.trans (hsum2 ▸ by dsimp [CHat]; nlinarith)
  exact (hsplit ▸ norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

/-- ODE-hypothesis form of `thm_seSinc_Nystrom` (`\label{thm:SE-Sinc-Nystroem}`). -/
theorem thm_seSinc_Nystrom_of_ode {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0))
    (hy_init : ∀ i : Fin m, y i 0 = r i)
    (hy_deriv : ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
        ((∑ k : Fin m, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := seTruncM α β n; let N := seTruncN α β n
      let h := seStep d (min α β) n; let A := seSincNystromSystemMatrix K M N h
      IsUnit A.det → ∀ yNodes : ℤ → Fin m → ℂ,
        A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h →
          ∀ i : Fin m, ∀ t : ℝ, 0 < t →
            ‖y i (t : ℂ) - seSincNystromApprox r K g yNodes M N h t i‖ ≤
              (C + CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) *
                Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) :=
  thm_seSinc_Nystrom hd0 hd hα0 hα1 hβ0 hMK hcy hcg hK_diff hK_bound hy_diff hy_bound
    hg_diff hg_bound (volterra_eq_of_ode_se hd0 hα0 hα1 hβ0 hMK hcy hcg hK_diff hK_bound
      hy_diff hy_bound hg_diff hg_bound hy_cont hy_init hy_deriv)

/-- Uniform supremum form of `thm_seSinc_Nystrom` (`\label{thm:SE-Sinc-Nystroem}`) taking the
maximum over `i : Fin m` of the supremum over `t ∈ (0, ∞)`. -/
theorem thm_seSinc_Nystrom_max_sSup {m : ℕ} (hm : 0 < m) {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      y i (t : ℂ) = r i +
        ∫ s in (0 : ℝ)..t, ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i)) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := seTruncM α β n; let N := seTruncN α β n
      let h := seStep d (min α β) n; let A := seSincNystromSystemMatrix K M N h
      IsUnit A.det → ∀ yNodes : ℤ → Fin m → ℂ,
        A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h →
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun i ↦ sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
              ‖y i (t.1 : ℂ) - seSincNystromApprox r K g yNodes M N h t.1 i‖)) ≤
            (C + CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) *
              Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hpt⟩ := thm_seSinc_Nystrom hd0 hd hα0 hα1 hβ0 hMK hcy hcg
    hK_diff hK_bound hy_diff hy_bound hg_diff hg_bound hy_eq
  refine ⟨C, hC_pos, CHat, hCHat_pos, ?_⟩
  intro n hn M N h A hA yNodes hsys
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  exact Finset.sup'_le _ _ fun i _ ↦ csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun t ↦ hpt n hn hA yNodes hsys i t.1 t.2)

/-! ### 5. Coupled Non-Vacuity Witness -/

private lemma seTransformDeriv_mul_exp_neg_seTransform_le (x : ℝ) :
    seTransformDeriv x * Real.exp (-seTransform x) ≤ Real.exp (-|x|) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1_pos : 0 < 1 + Real.exp x := by linarith
  rw [seTransformDeriv_eq, seTransform_def, Real.exp_neg, Real.exp_log h1_pos,
    show Real.exp x / (1 + Real.exp x) * (1 + Real.exp x)⁻¹ =
      Real.exp x / (1 + Real.exp x) ^ 2 by field_simp]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, Real.exp_neg]
    exact (div_le_div_of_nonneg_left hexp_pos.le (sq_pos_of_pos hexp_pos)
      (by nlinarith)).trans_eq (by field_simp [hexp_pos.ne'])
  · rw [abs_of_nonpos hx, neg_neg]; exact div_le_self hexp_pos.le (by nlinarith)

private lemma sum_Icc_pow_natAbs_le (r : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), r ^ j.natAbs ≤
      1 + 2 * ∑ k ∈ Finset.range n, r ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsub : Finset.Icc (-(↑(n + 1) : ℤ)) (↑(n + 1) : ℤ) =
          insert (↑(n + 1) : ℤ) (insert (-(↑(n + 1) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Finset.sum_range_succ,
        show (↑(n + 1) : ℤ).natAbs = n + 1 by omega,
        show (-(↑(n + 1) : ℤ)).natAbs = n + 1 by omega]
      linarith

private lemma witness_isUnit_det {n : ℕ} (hn : 1 ≤ n) :
    let K : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun z _ _ ↦ -(1 / 20 : ℂ) * Complex.exp (-z)
    IsUnit (seSincNystromSystemMatrix K n n (seStep 1 1 n)).det := by
  intro K
  set h : ℝ := seStep 1 1 n
  have hh_pos : 0 < h := seStep_pos' zero_lt_one zero_lt_one hn
  have hh_le2 : h ≤ 2 := by
    dsimp [h]; rw [seStep_def, mul_one, one_mul]
    have hdiv : Real.pi / (n : ℝ) ≤ 4 :=
      (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_one
        (by exact_mod_cast hn)).trans (by rw [div_one]; exact Real.pi_lt_four.le)
    exact (Real.sqrt_le_sqrt hdiv).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  let B : Matrix (Fin 1 × Fin (n + n + 1)) (Fin 1 × Fin (n + n + 1)) ℂ :=
    Matrix.of fun p q ↦ (h : ℂ) * nystromIndefMatrix n n p.2 q.2 *
      (seTransformDeriv (((q.2.val : ℤ) - (n : ℤ) : ℝ) * h) : ℂ) *
      K (seTransform (((q.2.val : ℤ) - (n : ℤ) : ℝ) * h)) p.1 q.1
  have hpi_bd : 1 + 2 / Real.pi ≤ 5 / 3 := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
      Real.pi_gt_three.le]
  have hsup : (Finset.univ.sup fun p : Fin 1 × Fin (n + n + 1) ↦ ∑ q, ‖B p q‖₊) ≤
      ⟨1 / 3, by norm_num⟩ := by
    refine Finset.sup_le fun p _ ↦ NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_sum, Fintype.sum_prod_type, Fin.sum_univ_one]
    simp only [coe_nnNorm]
    have hterm : ∀ q2 : Fin (n + n + 1),
        ‖B p (0, q2)‖ ≤
          (1 / 12 : ℝ) * h * (Real.exp (-h)) ^ (((q2.val : ℤ) - (n : ℤ)).natAbs) := fun q2 ↦ by
      dsimp only [B, K]; rw [Matrix.of_apply]; dsimp only
      let j : ℤ := (q2.val : ℤ) - (n : ℤ)
      let x : ℝ := ((q2.val : ℤ) - (n : ℤ) : ℝ) * h
      have hnys : ‖nystromIndefMatrix n n p.2 q2‖ ≤ 5 / 3 := by
        rw [nystromIndefMatrix_eq, Complex.norm_real, Real.norm_eq_abs]
        exact (Approximation.abs_one_half_add_sineIntegral_div_pi_le _).trans hpi_bd
      have hprod : seTransformDeriv x * Real.exp (-seTransform x) ≤
          (Real.exp (-h)) ^ j.natAbs := by
        have hx : x = (j : ℝ) * h := by dsimp [x, j]; push_cast; rfl
        rw [hx]
        exact (seTransformDeriv_mul_exp_neg_seTransform_le _).trans_eq (by
          rw [abs_mul, abs_of_pos hh_pos, show |(j : ℝ)| = (j.natAbs : ℝ) by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
            show -((j.natAbs : ℝ) * h) = (j.natAbs : ℝ) * (-h) by ring, Real.exp_nat_mul])
      have hnorm_eq :
          ‖(h : ℂ) * nystromIndefMatrix n n p.2 q2 * (seTransformDeriv x : ℂ) *
              (-(1 / 20 : ℂ) * Complex.exp (-(seTransform x : ℂ)))‖ =
            (1 / 20 : ℝ) * h * ‖nystromIndefMatrix n n p.2 q2‖ *
              (seTransformDeriv x * Real.exp (-seTransform x)) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hh_pos.le, Complex.norm_real,
          Real.norm_of_nonneg (seTransformDeriv_pos _).le,
          show (1 / 20 : ℂ) = ((1 / 20 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num), Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re]; ring
      change ‖(h : ℂ) * nystromIndefMatrix n n p.2 q2 * (seTransformDeriv x : ℂ) *
          (-(1 / 20 : ℂ) * Complex.exp (-(seTransform x : ℂ)))‖ ≤ _
      rw [hnorm_eq]
      have hst_nn : 0 ≤ seTransformDeriv x * Real.exp (-seTransform x) :=
        mul_nonneg (seTransformDeriv_pos _).le (Real.exp_pos _).le
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hnys (by positivity)) hprod hst_nn
        (by positivity)).trans_eq (by ring)
    have hgeom : h * ∑ k ∈ Finset.range n, (Real.exp (-h)) ^ (k + 1) ≤ 1 := by
      set r : ℝ := Real.exp (-h)
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh_pos)
      have hgeom_le : ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ r / (1 - r) := by
        have h1 : ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hsum_le : ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
          rw [le_div_iff₀ (sub_pos.mpr hr_lt1)]
          linarith [geom_sum_mul r n, pow_nonneg hr_pos.le n]
        exact (h1 ▸ mul_le_mul_of_nonneg_left hsum_le hr_pos.le).trans_eq (by ring)
      have hhr : h * r ≤ 1 - r := by
        have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) hr_pos.le
        have hexp_inv : Real.exp h * r = 1 := by
          dsimp [r]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith
      exact (mul_le_mul_of_nonneg_left hgeom_le hh_pos.le).trans
        ((by ring : h * (r / (1 - r)) = (h * r) / (1 - r)) ▸
          (div_le_div_of_nonneg_right hhr (sub_pos.mpr hr_lt1).le).trans_eq
            (div_self (sub_pos.mpr hr_lt1).ne'))
    calc ∑ q2 : Fin (n + n + 1), ‖B p (0, q2)‖
        ≤ ∑ q2 : Fin (n + n + 1),
            (1 / 12 : ℝ) * h * (Real.exp (-h)) ^ (((q2.val : ℤ) - (n : ℤ)).natAbs) :=
          Finset.sum_le_sum fun q2 _ ↦ hterm q2
      _ = (1 / 12 : ℝ) * h * ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (Real.exp (-h)) ^ j.natAbs := by
          rw [Finset.mul_sum, ← sum_fin_eq_sum_Icc n n
            (fun j : ℤ ↦ (1 / 12 : ℝ) * h * (Real.exp (-h)) ^ j.natAbs)]
      _ ≤ (1 / 12 : ℝ) * h * (1 + 2 * ∑ k ∈ Finset.range n, (Real.exp (-h)) ^ (k + 1)) := by
          gcongr; exact sum_Icc_pow_natAbs_le (Real.exp (-h)) n
      _ = (1 / 12 : ℝ) * (h + 2 * (h * ∑ k ∈ Finset.range n, (Real.exp (-h)) ^ (k + 1))) := by ring
      _ ≤ (1 / 12 : ℝ) * (2 + 2 * 1) := by gcongr
      _ = 1 / 3 := by norm_num
  have hB_norm : ‖B‖ < 1 := by
    rw [Matrix.linfty_opNorm_def]
    exact (NNReal.coe_le_coe.mpr hsup).trans_lt
      (by norm_num : ((⟨1 / 3, by norm_num⟩ : NNReal) : ℝ) < 1)
  rw [← Matrix.isUnit_iff_isUnit_det, seSincNystromSystemMatrix_eq]
  exact isUnit_one_sub_of_norm_lt_one hB_norm

/-- Coupled `m = 1` non-vacuity witness for `thm_seSinc_Nystrom_of_ode`: `y(t) = e^{-t}` solves
`y'(t) = -(1/20) e^{-t} y(t) + ((1/20) e^{-2t} - e^{-t})`, `y(0) = 1` on `[0, ∞)` with all
`seDomain 1` analyticity and bound assumptions (`α = 1`, `β = 1`, `d = 1`), the system matrix
`A` satisfies `IsUnit A.det` for all `n ≥ 1`, and the convergence bound holds. -/
theorem seSincNystrom_witness :
    let K : ℂ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun z _ _ ↦ -(1 / 20 : ℂ) * Complex.exp (-z)
    let g : ℂ → Fin 1 → ℂ :=
      fun z _ ↦ (1 / 20 : ℂ) * Complex.exp (-2 * z) - Complex.exp (-z)
    let r : Fin 1 → ℂ := fun _ ↦ 1
    (∀ n : ℕ, 1 ≤ n → IsUnit (seSincNystromSystemMatrix K n n (seStep 1 1 n)).det) ∧
      ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
        let A := seSincNystromSystemMatrix K n n (seStep 1 1 n)
        ∀ yNodes : ℤ → Fin 1 → ℂ,
          A *ᵥ seNystromVec n yNodes = seNystromRhs r g n n (seStep 1 1 n) →
            ∀ t : ℝ, 0 < t →
              ‖Complex.exp (-(t : ℂ)) -
                  seSincNystromApprox r K g yNodes n n (seStep 1 1 n) t 0‖ ≤
                (C + CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) *
                  Real.exp (-Real.sqrt (Real.pi * (n : ℝ))) := by
  intro K g r
  refine ⟨fun n hn ↦ witness_isUnit_det hn, ?_⟩
  let y : Fin 1 → ℂ → ℂ := fun _ z ↦ Complex.exp (-z)
  have hd_lt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hcos_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  let M_K : ℝ := (1 / 20 : ℝ) * (1 / Real.cos (1 / 2))
  let c_g : ℝ := (1 / 20 : ℝ) * (1 / Real.cos (1 / 2)) + 1
  have hK_diff : ∀ i j : Fin 1, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain 1) := fun _ _ ↦
    ((Complex.differentiable_exp.comp differentiable_id.neg).const_mul _).differentiableOn
  have hK_bound : ∀ z ∈ seDomain 1, ∀ i j : Fin 1, ‖K z i j‖ ≤ M_K := fun z hz _ _ ↦ by
    dsimp [K, M_K]
    rw [norm_mul, norm_neg, show (1 / 20 : ℂ) = ((1 / 20 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_exp_neg_le_of_mem_seDomain zero_lt_one hd_lt hz)
      (by norm_num)
  have hy_diff : ∀ i : Fin 1, DifferentiableOn ℂ (y i) (seDomain 1) := fun _ ↦
    (Complex.differentiable_exp.comp differentiable_id.neg).differentiableOn
  have hy_bound : ∀ z ∈ seDomain 1, ∀ i : Fin 1,
      ‖y i z‖ ≤ 1 * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) :=
    fun _ _ _ ↦ by dsimp [y]; simp
  have hg_diff : ∀ i : Fin 1, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain 1) := fun _ ↦
    (((Complex.differentiable_exp.comp (differentiable_id.const_mul (-2))).const_mul _).sub
      (Complex.differentiable_exp.comp differentiable_id.neg)).differentiableOn
  have hg_bound : ∀ z ∈ seDomain 1, ∀ i : Fin 1,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) :=
    fun z hz _ ↦ by
      have hexp2 : Complex.exp (-2 * z) = Complex.exp (-z) * Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hsub : g z 0 = ((1 / 20 : ℂ) * Complex.exp (-z) - 1) * Complex.exp (-z) := by
        dsimp [g]; rw [hexp2]; ring
      have h1 : ‖(1 / 20 : ℂ) * Complex.exp (-z) - 1‖ ≤ c_g := (norm_sub_le _ _).trans (by
        rw [norm_mul, show (1 / 20 : ℂ) = ((1 / 20 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_one]
        dsimp [c_g]; linarith [norm_exp_neg_le_of_mem_seDomain zero_lt_one hd_lt hz])
      rw [hsub, norm_mul, sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hy_cont : ∀ i : Fin 1, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0) := fun _ ↦
    (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn
  have hy_init : ∀ i : Fin 1, y i 0 = r i := fun _ ↦ by dsimp [y, r]; simp
  have hy_deriv : ∀ i : Fin 1, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
        ((∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t := fun i t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
      simpa [Function.comp_def] using
        ((Complex.hasDerivAt_exp (-(t : ℂ))).comp t
          (hasDerivAt_neg (t : ℂ)).comp_ofReal).congr_deriv (by ring)
    have hrhs :
        (∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i = -Complex.exp (-(t : ℂ)) := by
      rw [Fin.sum_univ_one]; dsimp [K, y, g]
      rw [show -(2 : ℂ) * (t : ℂ) = -(t : ℂ) + -(t : ℂ) by ring, Complex.exp_add]; ring
    exact hrhs ▸ hd1
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hmain⟩ :=
    thm_seSinc_Nystrom_of_ode zero_lt_one hd_lt zero_lt_one le_rfl zero_lt_one
      (by dsimp [M_K]; positivity) zero_lt_one (by dsimp [c_g]; positivity)
      hK_diff hK_bound hy_diff hy_bound hg_diff hg_bound hy_cont hy_init hy_deriv
  refine ⟨C, hC_pos, CHat, hCHat_pos, ?_⟩
  intro n hn A yNodes hsys t ht
  have hM1 : seTruncM (1 : ℝ) 1 n = n := by
    rw [seTruncM_eq]; exact ite_eq_left_iff.mpr fun hne ↦ absurd (min_self (1 : ℝ)) hne
  have hN1 : seTruncN (1 : ℝ) 1 n = n := by
    rw [seTruncN_eq]; exact ite_eq_right_iff.mpr fun _ ↦ by rw [div_one, one_mul, Nat.ceil_natCast]
  have hpt := hmain n hn
  dsimp only at hpt
  rw [hM1, hN1, min_self] at hpt
  have hres := hpt (witness_isUnit_det hn) yNodes hsys 0 t ht
  dsimp only [y] at hres
  rw [mul_one, mul_one] at hres
  exact hres

end Papers.arxiv_2306_15175
