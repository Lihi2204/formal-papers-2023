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
public import Papers.arxiv_2306_15175.DEIndefIntegration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Exponential Sinc-Nyström Method Convergence

Formalization of the Double-Exponential (DE) Sinc-Nyström linear system equivalence
(`\label{renritsuMMD}`), limit at infinity (`\label{sec:DE-SCM}`), ODE-to-Volterra bridge,
exponential convergence (`\label{thm:DE-Sinc-Nystroem}`, Hara and Okayama 2019, Theorem 4),
and a coupled non-vacuity witness from `arXiv:2306.15175` under standard Lean axioms.

Regarding Erratum #5: `\label{thm:DE-Sinc-Nystroem}` assumes `y_i, g_i` satisfy the hypothesis
of `\label{thm:DE-Sinc-indef}`, whose misprint (`seDomain d` on line 634 of
`sinc-coll-initval.tex`) is repaired here to `deDomainHol d` ($\phi(\mathscr{D}_d)$) matching
`DEIndefIntegration.lean`.

Main declarations: `deNystromVec`, `deNystromRhs`, `deNystrom_system_iff_collocation`,
`deNystrom_exists_unique_of_isUnit`, `deNystromSol`, `deNystrom_sol_spec`,
`deNystrom_sol_collocation`, `tendsto_deSincNystromApprox_atTop`, `volterra_eq_of_ode_de`,
`thm_deSinc_Nystrom`, `thm_deSinc_Nystrom_of_ode`, `thm_deSinc_Nystrom_max_sSup`, and
`deSincNystrom_witness`.
-/

public section

open Complex Real Set Filter Topology MeasureTheory Finset Matrix
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2306_15175

private lemma sincIndefInt_eq (j : ℤ) (h x : ℝ) : sincIndefInt j h x =
    h * (1 / 2 + Real.sineIntegral (Real.pi * (x - (j : ℝ) * h) / h) / Real.pi) := rfl
private lemma nystromIndefMatrix_eq (M N : ℕ) (i j : Fin (M + N + 1)) :
    nystromIndefMatrix M N i j =
      ((1 / 2 + Real.sineIntegral (Real.pi * ((i.val : ℝ) - (j.val : ℝ))) / Real.pi : ℝ) : ℂ) :=
  rfl
private lemma deTransformDeriv_eq (x : ℝ) : deTransformDeriv x = Real.pi * Real.cosh x *
    Real.exp (Real.pi * Real.sinh x) / (1 + Real.exp (Real.pi * Real.sinh x)) := rfl
private lemma deSincNystromApprox_eq {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) :
    deSincNystromApprox r K g yNodes M N h t i = r i + ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ((∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * yNodes j k) +
        g (deTransform ((j : ℝ) * h)) i) *
      ((deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ)) := rfl
private lemma deSincCollocationLimit_eq {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h : ℝ) (i : Fin m) :
    deSincCollocationLimit r K g yNodes M N h i = r i + (h : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ))
      (N : ℤ), ((∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * yNodes j k) +
      g (deTransform ((j : ℝ) * h)) i) * (deTransformDeriv ((j : ℝ) * h) : ℂ) := rfl
private lemma deSincNystromSystemMatrix_eq {m : ℕ} (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M N : ℕ) (h : ℝ) : deSincNystromSystemMatrix K M N h = 1 - Matrix.of fun p q ↦ (h : ℂ) *
      nystromIndefMatrix M N p.2 q.2 *
      (deTransformDeriv (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      K (deTransform (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 q.1 := rfl

/-! ### 1. Nyström Vector, RHS, and System-Collocation Equivalence (`\label{renritsuMMD}`) -/

/-- Node vector $\mathbf{Y}^{(\phi)}$ assembling $y_i(\phi(jh))$ for $-M \le j \le N$. -/
noncomputable def deNystromVec (M : ℕ) {m N : ℕ} (yNodes : ℤ → Fin m → ℂ) :
    Fin m × Fin (M + N + 1) → ℂ := fun p ↦ yNodes ((p.2.val : ℤ) - (M : ℤ)) p.1

/-- Definitional expansion of `deNystromVec`. -/
theorem deNystromVec_def (M : ℕ) {m N : ℕ} (yNodes : ℤ → Fin m → ℂ) :
    deNystromVec (N := N) M yNodes =
      fun p : Fin m × Fin (M + N + 1) ↦ yNodes ((p.2.val : ℤ) - (M : ℤ)) p.1 := by rfl

/-- Pointwise evaluation of `deNystromVec`. -/
@[simp, grind =]
theorem deNystromVec_apply (M : ℕ) {m N : ℕ} (yNodes : ℤ → Fin m → ℂ)
    (p : Fin m × Fin (M + N + 1)) :
    deNystromVec (N := N) M yNodes p = yNodes ((p.2.val : ℤ) - (M : ℤ)) p.1 := by rfl

/-- Right-hand side of the DE-Sinc-Nyström linear system (`\label{renritsuMMD}`). -/
noncomputable def deNystromRhs {m : ℕ} (r : Fin m → ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) :
    Fin m × Fin (M + N + 1) → ℂ := fun p ↦ r p.1 + ∑ q2 : Fin (M + N + 1), (h : ℂ) *
  nystromIndefMatrix M N p.2 q2 * (deTransformDeriv (((q2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
  g (deTransform (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1

/-- Definitional expansion of `deNystromRhs`. -/
theorem deNystromRhs_def {m : ℕ} (r : Fin m → ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) :
    deNystromRhs r g M N h = fun p ↦ r p.1 + ∑ q2 : Fin (M + N + 1), (h : ℂ) *
      nystromIndefMatrix M N p.2 q2 * (deTransformDeriv (((q2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      g (deTransform (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 := by rfl

/-- Pointwise evaluation of `deNystromRhs`. -/
@[simp, grind =]
theorem deNystromRhs_apply {m : ℕ} (r : Fin m → ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ)
    (p : Fin m × Fin (M + N + 1)) : deNystromRhs r g M N h p = r p.1 +
      ∑ q2 : Fin (M + N + 1), (h : ℂ) * nystromIndefMatrix M N p.2 q2 *
      (deTransformDeriv (((q2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      g (deTransform (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 := by rfl

private lemma sum_fin_eq_sum_Icc {α : Type*} [AddCommMonoid α] (M N : ℕ) (F : ℤ → α) :
    ∑ q2 : Fin (M + N + 1), F ((q2.val : ℤ) - (M : ℤ)) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), F j :=
  Finset.sum_bij (fun q2 _ ↦ (q2.val : ℤ) - (M : ℤ)) (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega,
    by omega⟩) (fun _ _ _ _ _ ↦ Fin.ext (by omega)) (fun j hj ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hj
    ⟨⟨(j + (M : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩) (fun _ _ ↦ rfl)

private lemma sincIndefInt_deTransform_node {M N : ℕ} {h : ℝ} (hh : 0 < h)
    (p2 q2 : Fin (M + N + 1)) :
    (sincIndefInt ((q2.val : ℤ) - (M : ℤ)) h
        (deInv (deTransform (((p2.val : ℤ) - (M : ℤ) : ℝ) * h))) : ℂ) =
      (h : ℂ) * nystromIndefMatrix M N p2 q2 := by
  rw [deInv_deTransform, sincIndefInt_eq, nystromIndefMatrix_eq, ← Complex.ofReal_mul]
  congr 2; rw [show Real.pi * (((p2.val : ℤ) - (M : ℤ) : ℝ) * h - (((q2.val : ℤ) -
    (M : ℤ) : ℤ) : ℝ) * h) / h = Real.pi * ((p2.val : ℝ) - (q2.val : ℝ)) by
    push_cast; field_simp [hh.ne']; ring]

private lemma deSincNystrom_residual_eq {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h) (p : Fin m × Fin (M + N + 1)) :
    (deSincNystromSystemMatrix K M N h *ᵥ deNystromVec M yNodes - deNystromRhs r g M N h) p =
      yNodes ((p.2.val : ℤ) - (M : ℤ)) p.1 - deSincNystromApprox r K g yNodes M N h
        (deTransform (((p.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 := by
  rw [Pi.sub_apply, deSincNystromSystemMatrix_eq, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, deNystromVec_apply, deNystromRhs_apply, deSincNystromApprox_eq]
  let w := fun j : ℤ ↦ (deTransformDeriv ((j : ℝ) * h) : ℂ) *
    (sincIndefInt j h (deInv (deTransform (((p.2.val : ℤ) - (M : ℤ) : ℝ) * h))) : ℂ)
  have hK : ((Matrix.of fun a b ↦ (h : ℂ) * nystromIndefMatrix M N a.2 b.2 *
      (deTransformDeriv (((b.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      K (deTransform (((b.2.val : ℤ) - (M : ℤ) : ℝ) * h)) a.1 b.1) *ᵥ
      deNystromVec M yNodes) p = ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      (∑ k : Fin m, K (deTransform ((j : ℝ) * h)) p.1 k * yNodes j k) * w j := by
    change ∑ q : Fin m × Fin (M + N + 1), _ = _
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← sum_fin_eq_sum_Icc M N]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    simp only [Matrix.of_apply, deNystromVec_apply, Finset.sum_mul, w,
      sincIndefInt_deTransform_node hh p.2 q2]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hG : ∑ q2 : Fin (M + N + 1), (h : ℂ) * nystromIndefMatrix M N p.2 q2 *
      (deTransformDeriv (((q2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      g (deTransform (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), g (deTransform ((j : ℝ) * h)) p.1 * w j := by
    rw [← sum_fin_eq_sum_Icc M N]
    exact Finset.sum_congr rfl fun q2 _ ↦ by
      dsimp [w]; rw [sincIndefInt_deTransform_node hh p.2 q2]; push_cast; ring
  rw [hK, hG]; simp only [w, add_mul, Finset.sum_add_distrib]; ring

/-- Equivalence between the DE-Sinc-Nyström system `\eqref{renritsuMMD}` and collocation. -/
theorem deNystrom_system_iff_collocation {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h) :
    deSincNystromSystemMatrix K M N h *ᵥ deNystromVec M yNodes = deNystromRhs r g M N h ↔
      ∀ i : Fin m, ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        yNodes j i = deSincNystromApprox r K g yNodes M N h (deTransform ((j : ℝ) * h)) i := by
  rw [← sub_eq_zero]; refine ⟨fun hz i j hj ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    let p2 : Fin (M + N + 1) := ⟨(j + (M : ℤ)).toNat, by omega⟩
    have hp2 : (p2.val : ℤ) - (M : ℤ) = j := by dsimp [p2]; omega
    have hres := congrFun hz (i, p2)
    rw [Pi.zero_apply, deSincNystrom_residual_eq r K g yNodes M N hh (i, p2)] at hres
    dsimp only at hres; rw [show (((p2.val : ℤ) - (M : ℤ) : ℝ) * h) = (j : ℝ) * h by
      rw [← hp2]; push_cast; rfl, hp2] at hres; exact sub_eq_zero.mp hres
  · ext p; rw [Pi.zero_apply, deSincNystrom_residual_eq r K g yNodes M N hh p]
    simpa [Int.cast_sub, Int.cast_natCast] using
      sub_eq_zero.mpr (hc p.1 ((p.2.val : ℤ) - (M : ℤ)) (Finset.mem_Icc.mpr (by omega)))

/-- Unique solvability of the DE-Sinc-Nyström linear system whenever `IsUnit B.det`. -/
theorem deNystrom_exists_unique_of_isUnit {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (M N : ℕ) (h : ℝ) (hB : IsUnit (deSincNystromSystemMatrix K M N h).det) :
    ∃! v : Fin m × Fin (M + N + 1) → ℂ,
      deSincNystromSystemMatrix K M N h *ᵥ v = deNystromRhs r g M N h :=
  ⟨(deSincNystromSystemMatrix K M N h)⁻¹ *ᵥ deNystromRhs r g M N h,
    by dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec],
    fun v hv ↦ by rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]⟩

/-- Node solution `deNystromSol` from `B⁻¹ *ᵥ deNystromRhs` on $-M \le j \le N$ (`0` outside). -/
noncomputable def deNystromSol {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) : ℤ → Fin m → ℂ := fun j i ↦
  if hj : -(M : ℤ) ≤ j ∧ j ≤ (N : ℤ) then ((deSincNystromSystemMatrix K M N h)⁻¹ *ᵥ
    deNystromRhs r g M N h) (i, ⟨(j + (M : ℤ)).toNat, by omega⟩) else 0

/-- Definitional expansion of `deNystromSol`. -/
theorem deNystromSol_def {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) : deNystromSol r K g M N h = fun j i ↦
      if hj : -(M : ℤ) ≤ j ∧ j ≤ (N : ℤ) then ((deSincNystromSystemMatrix K M N h)⁻¹ *ᵥ
        deNystromRhs r g M N h) (i, ⟨(j + (M : ℤ)).toNat, by omega⟩) else 0 := by rfl

/-- Pointwise evaluation of `deNystromSol`. -/
@[simp, grind =]
theorem deNystromSol_apply {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) (j : ℤ) (i : Fin m) :
    deNystromSol r K g M N h j i = if hj : -(M : ℤ) ≤ j ∧ j ≤ (N : ℤ) then
      ((deSincNystromSystemMatrix K M N h)⁻¹ *ᵥ deNystromRhs r g M N h)
        (i, ⟨(j + (M : ℤ)).toNat, by omega⟩) else 0 := by rfl

private lemma deNystromVec_deNystromSol_eq {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) :
    deNystromVec (N := N) M (deNystromSol r K g M N h) =
      (deSincNystromSystemMatrix K M N h)⁻¹ *ᵥ deNystromRhs r g M N h := by
  ext p; have hp : -(M : ℤ) ≤ (p.2.val : ℤ) - M ∧ (p.2.val : ℤ) - M ≤ N := by omega
  rw [deNystromVec_apply, deNystromSol_apply, dite_eq_left_of_eq_true (eq_true hp)]
  congr 1; ext <;> simp

/-- `deNystromSol` solves the DE-Sinc-Nyström linear system whenever `IsUnit B.det`. -/
theorem deNystrom_sol_spec {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (M N : ℕ) (h : ℝ) (hB : IsUnit (deSincNystromSystemMatrix K M N h).det) :
    deSincNystromSystemMatrix K M N h *ᵥ deNystromVec M (deNystromSol r K g M N h) =
      deNystromRhs r g M N h := by
  rw [deNystromVec_deNystromSol_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB,
    Matrix.one_mulVec]

/-- Collocation property of `deNystromSol` at every node $\phi(jh)$ for $-M \le j \le N$. -/
theorem deNystrom_sol_collocation {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h)
    (hB : IsUnit (deSincNystromSystemMatrix K M N h).det) :
    ∀ i : Fin m, ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      deNystromSol r K g M N h j i =
        deSincNystromApprox r K g (deNystromSol r K g M N h) M N h (deTransform ((j : ℝ) * h)) i :=
  (deNystrom_system_iff_collocation r K g (deNystromSol r K g M N h) M N hh).mp
    (deNystrom_sol_spec r K g M N h hB)

/-! ### 2. Limit at Infinity (`\label{sec:DE-SCM}`) -/

private lemma tendsto_deInv_atTop : Tendsto deInv atTop atTop := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp t - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      Real.tendsto_exp_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hars : Tendsto Real.arsinh atTop atTop := tendsto_atTop.mpr fun b ↦
    (eventually_ge_atTop (Real.sinh b)).mono fun _ hy ↦
      (Real.arsinh_sinh b).symm.trans_le (Real.arsinh_strictMono.monotone hy)
  exact (hars.comp ((Real.tendsto_log_atTop.comp hexp).atTop_div_const Real.pi_pos)).congr
    fun t ↦ (deInv_def t).symm

/-- Terminal limit $\lim_{t \to \infty} y_i^{(l)}(t) = p_i^{(\phi)}$ (`\label{sec:DE-SCM}`). -/
theorem tendsto_deSincNystromApprox_atTop {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h) (i : Fin m) :
    Tendsto (fun t : ℝ ↦ deSincNystromApprox r K g yNodes M N h t i) atTop
      (𝓝 (deSincCollocationLimit r K g yNodes M N h i)) := by
  have hlim : ∀ j : ℤ, Tendsto (fun t : ℝ ↦ sincIndefInt j h (deInv t)) atTop (𝓝 h) := fun j ↦ by
    have harg : Tendsto (fun t : ℝ ↦ Real.pi * (deInv t - (j : ℝ) * h) / h) atTop atTop :=
      ((tendsto_deInv_atTop.atTop_add (tendsto_const_nhds (x := -((j : ℝ) * h)))).const_mul_atTop
        Real.pi_pos).atTop_div_const hh |>.congr fun t ↦ by ring
    have hval : h * (1 / 2 + (Real.pi / 2) / Real.pi) = h := by field_simp [Real.pi_ne_zero]; ring
    exact ((tendsto_const_nhds.mul (tendsto_const_nhds.add ((Real.tendsto_sineIntegral_atTop.comp
      harg).div_const Real.pi))).mono_right (le_of_eq (congrArg 𝓝 hval))).congr fun t ↦
      (sincIndefInt_eq j h (deInv t)).symm
  let c : ℤ → ℂ := fun j ↦ ((∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * yNodes j k) +
    g (deTransform ((j : ℝ) * h)) i) * (deTransformDeriv ((j : ℝ) * h) : ℂ)
  have hsum : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      c j * (sincIndefInt j h (deInv t) : ℂ)) atTop
      (𝓝 (∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), c j * (h : ℂ))) := tendsto_finsetSum _ fun j _ ↦
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim j))
  rw [deSincCollocationLimit_eq, Finset.mul_sum]
  exact (((tendsto_const_nhds (x := r i)).add hsum).congr fun t ↦ by
    simp only [deSincNystromApprox_eq, c, mul_assoc]).mono_right (le_of_eq (congrArg 𝓝 (by
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)))

/-! ### 3. ODE-to-Volterra Bridge -/

private lemma rhs_de_diff_and_bound {m : ℕ} {d α β M_K c_y c_g : ℝ} (hMK : 0 ≤ M_K)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    (∀ i : Fin m, DifferentiableOn ℂ
      (fun z ↦ (∑ k : Fin m, K z i k * y k z) + g z i) (deDomainHol d)) ∧
    (∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖(∑ k : Fin m, K z i k * y k z) + g z i‖ ≤
      ((m : ℝ) * M_K * c_y + c_g) * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) := by
  refine ⟨fun i ↦ (DifferentiableOn.fun_sum fun k _ ↦ (hK_diff i k).mul (hy_diff k)).add
    (hg_diff i), fun i z hz ↦ ?_⟩
  have hsum : ‖∑ k : Fin m, K z i k * y k z‖ ≤ (m : ℝ) * M_K * c_y *
      ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ M_K * (c_y *
      ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)) fun k _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
    rw [norm_mul]; exact mul_le_mul (hK_bd i k z hz) (hy_bd k z hz) (norm_nonneg _) hMK
  exact (norm_add_le _ _).trans ((add_le_add hsum (hg_bd i z hz)).trans_eq (by ring))

private lemma intervalIntegrable_rhs_on_deDomainHol {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hc : 0 ≤ cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bd : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    {t : ℝ} (ht : 0 < t) : IntervalIntegrable (fun s : ℝ ↦ f (s : ℂ)) volume 0 t := by
  have hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioi 0) :=
    hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ hs ↦ ofReal_mem_deDomainHol hd0 hs
  have hpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Set.Ioc 0 t) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by linarith)).1
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    ((hpow_int.const_mul (cDagger * (1 + t) ^ (1 - α))).mono'
      ((hf_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ⟨hs0, hst⟩
  have hexp_le : ‖Complex.exp (-(s : ℂ))‖ ^ β ≤ 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hβ0.le
  have hrat : ‖(s : ℂ) / (1 + (s : ℂ))‖ ^ (α - 1) = (1 + s) ^ (1 - α) * s ^ (α - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.div_rpow hs0.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity : 0 ≤ 1 + s), neg_sub, mul_comm]
  exact ((hf_bd (s : ℂ) (ofReal_mem_deDomainHol hd0 hs0)).trans (mul_le_mul (by rw [hrat])
    hexp_le (by positivity) (by positivity))).trans (by
      rw [mul_one, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.mpr hα1)) (by positivity)) hc)

/-- ODE-to-Volterra bridge on `deDomainHol d` (`\eqref{eq:ODE}` $\implies$ `\eqref{eq:y(t)}`). -/
theorem volterra_eq_of_ode_de {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (_hcy : 0 < c_y) (_hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0))
    (hy_init : ∀ i : Fin m, y i 0 = r i)
    (hy_ode : ∀ i : Fin m, ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
      ((∑ k : Fin m, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t) :
    ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i) := by
  obtain ⟨hf_diff, hf_bd⟩ := rhs_de_diff_and_bound hMK.le hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd
  intro i t ht
  have hfa : Tendsto (fun x : ℝ ↦ y i (x : ℂ)) (𝓝[>] 0) (𝓝 (r i)) := by
    simpa [hy_init i] using (hy_cont i 0 (Set.mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  linear_combination -(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs ↦ hy_ode i s hs.1) (intervalIntegrable_rhs_on_deDomainHol hd0 (by positivity) hα0 hα1
      hβ0 (hf_diff i) (hf_bd i) ht) hfa ((hy_ode i t ht).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds))

/-! ### 4. DE Quadrature Weight Bound and Convergence Theorems (`\label{thm:DE-Sinc-Nystroem}`) -/

private lemma deStep_le_arsinh' {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    deStep d μ n ≤ Real.arsinh (d / μ) := by
  have hq := monotoneOn_tildeQ (div_pos hd hμ) (by positivity : 0 < d * (n : ℝ) / μ)
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hd.le (by exact_mod_cast hn)) hμ.le)
  rw [tildeQ_def, tildeQ_def, div_le_div_iff₀ (Real.arsinh_pos_iff.mpr (div_pos hd hμ))
    (Real.arsinh_pos_iff.mpr (by positivity)), show (d * (n : ℝ) / μ) * Real.arsinh (d / μ) =
    (d / μ) * (Real.arsinh (d / μ) * (n : ℝ)) by ring] at hq
  rw [deStep_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]; exact le_of_mul_le_mul_left hq (div_pos hd hμ)

private lemma sum_Icc_even_eq (f : ℤ → ℝ) (hf : ∀ j, f (-j) = f j) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f j =
      f 0 + 2 * ∑ k ∈ Finset.range n, f ((k + 1 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) = insert ((n + 1 : ℕ) : ℤ)
        (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ, hf]
    ring

private lemma sum_deStep_mul_deTransformDeriv_le {d α β : ℝ}
    (hd0 : 0 < d) (hα0 : 0 < α) (hβ0 : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc (-(deTruncM α β d n : ℤ)) (deTruncN α β d n : ℤ),
        deStep d (min α β) n * deTransformDeriv ((j : ℝ) * deStep d (min α β) n) ≤
      (2 * Real.pi * (1 + Real.arsinh (d / min α β)) * (1 + 2 * d / min α β)) * (n : ℝ) := by
  set μ := min α β; set h := deStep d μ n
  have hμ0 : 0 < μ := lt_min hα0 hβ0; have hh0 : 0 < h := deStep_pos hd0 hμ0 hn
  have hars_nn : 0 ≤ Real.arsinh (d / μ) := (Real.arsinh_pos_iff.mpr (div_pos hd0 hμ0)).le
  have hderiv_le : ∀ x : ℝ, deTransformDeriv x ≤ Real.pi * Real.cosh x := fun x ↦ by
    rw [deTransformDeriv_eq, mul_div_assoc]; exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (Real.pi * Real.sinh x)]))
  have hsum1 : ∑ j ∈ Finset.Icc (-(deTruncM α β d n : ℤ)) (deTruncN α β d n : ℤ),
      h * deTransformDeriv ((j : ℝ) * h) ≤
      Real.pi * h * ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.cosh ((j : ℝ) * h) := by
    refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (neg_le_neg
      (Int.ofNat_le.mpr (deTruncM_le hα0 hβ0 hd0 hn))) (Int.ofNat_le.mpr
      (deTruncN_le hα0 hβ0 hd0 hn))) fun _ _ _ ↦ mul_nonneg hh0.le
      (deTransformDeriv_pos _).le).trans (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hderiv_le _) hh0.le)).trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcosh_sum : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.cosh ((j : ℝ) * h) ≤
      2 * ∑ k ∈ Finset.range (n + 1), Real.exp ((k : ℝ) * h) := by
    rw [sum_Icc_even_eq (fun j : ℤ ↦ Real.cosh ((j : ℝ) * h))
      (fun j ↦ by simp [neg_mul, Real.cosh_neg]) n, Finset.sum_range_succ' _ n]
    have h0 : Real.cosh ((0 : ℤ) * h) ≤ 2 * Real.exp ((0 : ℕ) * h) := by simp
    have hrest : ∑ k ∈ Finset.range n, Real.cosh ((((k + 1 : ℕ) : ℤ) : ℝ) * h) ≤
        ∑ k ∈ Finset.range n, Real.exp (((k + 1 : ℕ) : ℝ) * h) := Finset.sum_le_sum fun k _ ↦ by
      have hk : -(((k + 1 : ℕ) : ℝ) * h) ≤ ((k + 1 : ℕ) : ℝ) * h := by
        linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hh0.le]
      simp only [Int.cast_natCast, Real.cosh_eq]; linarith [Real.exp_le_exp.mpr hk]
    linarith
  have hexp_nh : Real.exp ((n : ℝ) * h) ≤ (1 + 2 * d / μ) * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [nat_mul_deStep d μ hn]; set u := d * (n : ℝ) / μ
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hcosh_arsinh : Real.cosh (Real.arsinh u) ≤ 1 + u := by
      have hid := Real.cosh_sq_sub_sinh_sq (Real.arsinh u); rw [Real.sinh_arsinh] at hid
      nlinarith [Real.cosh_pos (Real.arsinh u), (by nlinarith : Real.cosh (Real.arsinh u) ^ 2 ≤
        (1 + u) ^ 2)]
    rw [show Real.exp (Real.arsinh u) = Real.sinh (Real.arsinh u) + Real.cosh (Real.arsinh u) by
      rw [Real.sinh_eq, Real.cosh_eq]; ring, Real.sinh_arsinh]
    rw [show (1 + 2 * d / μ) * (n : ℝ) = (n : ℝ) + 2 * ((d / μ) * (n : ℝ)) by ring,
      show (d / μ) * (n : ℝ) = u by dsimp [u]; ring]
    linarith
  have hgeom : h * ∑ k ∈ Finset.range (n + 1), Real.exp ((k : ℝ) * h) ≤
      (1 + Real.arsinh (d / μ)) * Real.exp ((n : ℝ) * h) := by
    have h1 : h * ∑ k ∈ Finset.range n, Real.exp ((k : ℝ) * h) ≤ Real.exp ((n : ℝ) * h) := by
      have hh1 : h ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
      refine (mul_le_mul_of_nonneg_right hh1 (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans ?_
      simp_rw [Real.exp_nat_mul]; rw [mul_comm, geom_sum_mul, ← Real.exp_nat_mul]; linarith
    rw [Finset.sum_range_succ, mul_add]
    linarith [mul_le_mul_of_nonneg_right (deStep_le_arsinh' hd0 hμ0 hn)
      (Real.exp_pos ((n : ℝ) * h)).le]
  calc ∑ j ∈ Finset.Icc (-(deTruncM α β d n : ℤ)) (deTruncN α β d n : ℤ),
          h * deTransformDeriv ((j : ℝ) * h)
      ≤ (2 * Real.pi) * (h * ∑ k ∈ Finset.range (n + 1), Real.exp ((k : ℝ) * h)) :=
        (hsum1.trans (mul_le_mul_of_nonneg_left hcosh_sum (by positivity))).trans_eq (by ring)
    _ ≤ (2 * Real.pi * (1 + Real.arsinh (d / μ)) * (1 + 2 * d / μ)) * (n : ℝ) :=
        (mul_le_mul_of_nonneg_left (hgeom.trans (mul_le_mul_of_nonneg_left hexp_nh
          (by linarith))) (by positivity)).trans_eq (by ring)

/-- **DE-Sinc-Nyström convergence theorem** (`\label{thm:DE-Sinc-Nystroem}`, Hara and Okayama
2019, Theorem 4, on the Erratum #5-repaired domain `deDomainHol d`). -/
theorem thm_deSinc_Nystrom {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (_hcy : 0 < c_y) (_hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i)) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let M := deTruncM α β d n; let N := deTruncN α β d n
      let h := deStep d μ n; let B := deSincNystromSystemMatrix K M N h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec M yNodes = deNystromRhs r g M N h → ∀ i : Fin m, ∀ t : ℝ, 0 < t →
          ‖y i (t : ℂ) - deSincNystromApprox r K g yNodes M N h t i‖ ≤
            (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  let f : Fin m → ℂ → ℂ := fun i z ↦ (∑ k : Fin m, K z i k * y k z) + g z i
  obtain ⟨hf_diff, hf_bd⟩ := rhs_de_diff_and_bound hMK.le hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd
  have h_indef := fun i : Fin m ↦ thm_deSinc_indef hd0 hd
    (by positivity : 0 < (m : ℝ) * M_K * c_y + c_g) hα0 hα1 hβ0 (hf_diff i) (hf_bd i)
  let C_indef : ℝ := 1 + ∑ i : Fin m, (h_indef i).choose
  have hC_pos : 0 < C_indef := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦
    (h_indef i).choose_spec.1.le)
  set μ := min α β; have hμ0 : 0 < μ := lt_min hα0 hβ0
  let C_phi : ℝ := 2 * Real.pi * (1 + Real.arsinh (d / μ)) * (1 + 2 * d / μ)
  have hC_phi_pos : 0 < C_phi := by
    have := (Real.arsinh_pos_iff.mpr (div_pos hd0 hμ0)).le; dsimp [C_phi]; positivity
  let CHat : ℝ := ((m : ℝ) * M_K * (1 + 2 / Real.pi) + 1) * C_indef * C_phi
  refine ⟨C_indef, hC_pos, CHat, by dsimp [CHat]; positivity, fun n hn hB yNodes hy_sol i t ht ↦ ?_⟩
  set M := deTruncM α β d n; set N := deTruncN α β d n; set h := deStep d μ n
  set B := deSincNystromSystemMatrix K M N h; have hh : 0 < h := deStep_pos hd0 hμ0 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hars_pos : 0 < Real.arsinh (d * (n : ℝ) / μ) :=
    Real.arsinh_pos_iff.mpr (div_pos (mul_pos hd0 hn_pos) hμ0)
  set rate := Real.arsinh (d * (n : ℝ) / μ) *
    Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))
  set E_indef := C_indef * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
    Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))
  let yExact : ℤ → Fin m → ℂ := fun j k ↦ y k (deTransform ((j : ℝ) * h))
  have hexact_err : ∀ k : Fin m, ∀ u : ℝ, 0 < u →
      ‖y k (u : ℂ) - deSincNystromApprox r K g yExact M N h u k‖ ≤ E_indef := fun k u hu ↦ by
    rw [show deSincNystromApprox r K g yExact M N h u k = r k + deSincIndefApprox (f k) M N h u by
      rw [deSincNystromApprox_eq, deSincIndefApprox_def], hy_eq k u hu, add_sub_add_left_eq_sub]
    have hi_le : (h_indef k).choose ≤ C_indef := (Finset.single_le_sum (fun j _ ↦
      (h_indef j).choose_spec.1.le) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
    exact ((h_indef k).choose_spec.2 n hn u hu).trans (by dsimp [E_indef]; gcongr)
  have hdiff_norm :
      ‖deNystromVec (N := N) M yExact - deNystromVec (N := N) M yNodes‖ ≤ ‖B⁻¹‖ * E_indef := by
    have hres : ‖B *ᵥ (deNystromVec M yExact - deNystromVec M yNodes)‖ ≤ E_indef := by
      refine (pi_norm_le_iff_of_nonneg (by dsimp [E_indef]; positivity)).mpr fun p ↦ ?_
      rw [Matrix.mulVec_sub, Pi.sub_apply, hy_sol, ← Pi.sub_apply (B *ᵥ deNystromVec M yExact),
        deSincNystrom_residual_eq r K g yExact M N hh p]
      dsimp [yExact]; push_cast; exact hexact_err p.1 _ (deTransform_pos _)
    rw [show deNystromVec (N := N) M yExact - deNystromVec (N := N) M yNodes = B⁻¹ *ᵥ (B *ᵥ
      (deNystromVec (N := N) M yExact - deNystromVec (N := N) M yNodes)) by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]]
    exact (Matrix.linfty_opNorm_mulVec B⁻¹ _).trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
  have hnode_err : ∀ k : Fin m, ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ‖yExact j k - yNodes j k‖ ≤ ‖B⁻¹‖ * E_indef := fun k j hj ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    let p2 : Fin (M + N + 1) := ⟨(j + (M : ℤ)).toNat, by omega⟩
    have hpt := (norm_le_pi_norm (deNystromVec (N := N) M yExact -
      deNystromVec (N := N) M yNodes) (k, p2)).trans hdiff_norm
    simpa only [Pi.sub_apply, deNystromVec_apply, show (p2.val : ℤ) - (M : ℤ) = j by
      dsimp [p2]; omega] using hpt
  have hpert_err : ‖deSincNystromApprox r K g yExact M N h t i -
      deSincNystromApprox r K g yNodes M N h t i‖ ≤ CHat * ‖B⁻¹‖ * rate := by
    have hsub_eq : deSincNystromApprox r K g yExact M N h t i -
        deSincNystromApprox r K g yNodes M N h t i = ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          (∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)) *
          ((deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ)) := by
      simp only [deSincNystromApprox_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_mul, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      congr 1; simp_rw [← mul_sub]
    have hterm_bd : ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        ‖(∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)) *
          ((deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ))‖ ≤
          ((m : ℝ) * M_K * (1 + 2 / Real.pi) * (‖B⁻¹‖ * E_indef)) *
            (h * deTransformDeriv ((j : ℝ) * h)) := fun j hj ↦ by
      have hKsum : ‖∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)‖ ≤
          (m : ℝ) * M_K * (‖B⁻¹‖ * E_indef) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ M_K * (‖B⁻¹‖ * E_indef))
          fun k _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
        rw [norm_mul]; exact mul_le_mul (hK_bd i k _ (ofReal_mem_deDomainHol hd0
          (deTransform_pos _))) (hnode_err k j hj) (norm_nonneg _) hMK.le
      have hwt : ‖(deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ)‖ ≤
          (1 + 2 / Real.pi) * (h * deTransformDeriv ((j : ℝ) * h)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (deTransformDeriv_pos _).le,
          Complex.norm_real, Real.norm_eq_abs, sincIndefInt_eq, abs_mul, abs_of_pos hh]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Approximation.abs_one_half_add_sineIntegral_div_pi_le _) hh.le)
          (deTransformDeriv_pos _).le).trans_eq (by ring)
      rw [norm_mul]; exact (mul_le_mul hKsum hwt (norm_nonneg _)
        (by dsimp [E_indef]; positivity)).trans_eq (by ring)
    calc ‖deSincNystromApprox r K g yExact M N h t i - deSincNystromApprox r K g yNodes M N h t i‖
        ≤ ((m : ℝ) * M_K * (1 + 2 / Real.pi) * (‖B⁻¹‖ * E_indef)) *
            ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), h * deTransformDeriv ((j : ℝ) * h) := by
          rw [hsub_eq, Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
      _ ≤ ((m : ℝ) * M_K * (1 + 2 / Real.pi) * (‖B⁻¹‖ * E_indef)) * (C_phi * (n : ℝ)) := by
          have := sum_deStep_mul_deTransformDeriv_le hd0 hα0 hβ0 hn; dsimp [E_indef] at *; gcongr
      _ = ((m : ℝ) * M_K * (1 + 2 / Real.pi)) * C_indef * C_phi * ‖B⁻¹‖ * rate := by
          dsimp [E_indef, rate]; field_simp [hn_pos.ne']
      _ ≤ CHat * ‖B⁻¹‖ * rate := by
          dsimp [CHat, rate]; gcongr; exact le_add_of_nonneg_right zero_le_one
  have hE_le_rate : E_indef ≤ C_indef * rate := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_self hars_pos.le (by exact_mod_cast hn)) hC_pos.le)
    (Real.exp_pos _).le).trans_eq (by dsimp [rate]; ring)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ((hexact_err i t ht).trans
    hE_le_rate) hpert_err)).trans_eq (by dsimp [rate]; ring)

/-- **DE-Sinc-Nyström convergence theorem from ODE hypotheses** (`\label{thm:DE-Sinc-Nystroem}`). -/
theorem thm_deSinc_Nystrom_of_ode {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0))
    (hy_init : ∀ i : Fin m, y i 0 = r i)
    (hy_ode : ∀ i : Fin m, ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
      ((∑ k : Fin m, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let M := deTruncM α β d n; let N := deTruncN α β d n
      let h := deStep d μ n; let B := deSincNystromSystemMatrix K M N h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec M yNodes = deNystromRhs r g M N h → ∀ i : Fin m, ∀ t : ℝ, 0 < t →
          ‖y i (t : ℂ) - deSincNystromApprox r K g yNodes M N h t i‖ ≤
            (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  thm_deSinc_Nystrom hd0 hd hα0 hα1 hβ0 hMK hcy hcg hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd
    (volterra_eq_of_ode_de hd0 hα0 hα1 hβ0 hMK hcy hcg
      hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd hy_cont hy_init hy_ode)

/-- Uniform $\max_{1 \le i \le m} \sup_{t \in (0, \infty)}$ form of `thm_deSinc_Nystrom`
(`\label{thm:DE-Sinc-Nystroem}`). -/
theorem thm_deSinc_Nystrom_max_sSup {m : ℕ} (hm : 0 < m) {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i)) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let M := deTruncM α β d n; let N := deTruncN α β d n
      let h := deStep d μ n; let B := deSincNystromSystemMatrix K M N h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec M yNodes = deNystromRhs r g M N h →
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
          (fun i ↦ sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
            ‖y i (t : ℂ) - deSincNystromApprox r K g yNodes M N h t.1 i‖)) ≤
          (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) *
            Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hpt⟩ := thm_deSinc_Nystrom hd0 hd hα0 hα1 hβ0 hMK hcy hcg
    hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd hy_eq
  exact ⟨C, hC_pos, CHat, hCHat_pos, fun n hn hB yNodes hy_sol ↦ Finset.sup'_le _ _ fun i _ ↦
    csSup_le ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ (Set.forall_mem_range.mpr fun t ↦
      hpt n hn hB yNodes hy_sol i t.1 t.2)⟩

/-! ### 5. Non-Vacuity Witness -/

private lemma deTransformDeriv_mul_inv_le {x : ℝ} :
    deTransformDeriv x * (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ ≤
      Real.pi * Real.exp (-2 * |x|) := by
  set u := Real.pi * Real.sinh x
  have hexp_sq : Real.exp u / (1 + Real.exp u) ^ 2 ≤ Real.exp (-|u|) := by
    have he := Real.exp_pos u; rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, Real.exp_neg]
      exact (div_le_div_of_nonneg_left he.le (sq_pos_of_pos he) (by nlinarith)).trans_eq
        (by rw [sq, div_mul_cancel_left₀ he.ne'])
    · rw [abs_of_nonpos hu, neg_neg]; exact div_le_self he.le (by nlinarith)
  have hax : |x| ≤ |Real.sinh x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
      exact Real.self_le_sinh_iff.mpr hx
    · rw [abs_of_nonpos hx, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx), ← Real.sinh_neg]
      exact Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hx)
  have hcosh : Real.cosh x ≤ Real.exp |x| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg x] : -|x| ≤ |x|)]
  have hexp_le : Real.exp (-|u|) ≤ Real.exp (-3 * |x|) := Real.exp_le_exp.mpr (by
    rw [show |u| = Real.pi * |Real.sinh x| by dsimp [u]; rw [abs_mul, abs_of_pos Real.pi_pos]]
    nlinarith [Real.pi_gt_three, hax, abs_nonneg x])
  calc deTransformDeriv x * (1 + Real.exp u)⁻¹
      = Real.pi * Real.cosh x * (Real.exp u / (1 + Real.exp u) ^ 2) := by
        rw [deTransformDeriv_eq]; dsimp [u]; field_simp
    _ ≤ Real.pi * Real.exp |x| * Real.exp (-3 * |x|) := by have := hexp_sq.trans hexp_le; gcongr
    _ = Real.pi * Real.exp (-2 * |x|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma sum_range_exp_neg_two_mul_le {h : ℝ} (hh : 0 < h) (K : ℕ) :
    h * ∑ k ∈ Finset.range K, Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * h) ≤ 1 / 2 := by
  set r := Real.exp (-2 * h); have hr0 : 0 < r := Real.exp_pos _
  have h1mr : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hpow : ∀ k : ℕ, Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * h) = r * r ^ k := fun k ↦ by
    dsimp [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1mr]; linarith [geom_sum_mul r K, pow_nonneg hr0.le K]
  have hden : 2 * h * r ≤ 1 - r := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * h)) hr0.le
    have hmul : Real.exp (2 * h) * r = 1 := by
      dsimp [r]; rw [← Real.exp_add, show 2 * h + -2 * h = 0 by ring, Real.exp_zero]
    nlinarith
  exact ((show h * ∑ k ∈ Finset.range K, Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * h) =
    (h * r) * ∑ k ∈ Finset.range K, r ^ k by simp_rw [hpow, ← Finset.mul_sum]; ring).trans_le
    (mul_le_mul_of_nonneg_left (hgeom.trans (inv_anti₀ (by positivity) hden))
      (by positivity))).trans_eq (by field_simp [hh.ne', hr0.ne'])

private lemma witness_isUnit_det (n : ℕ) (hn : 1 ≤ n) :
    let K : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun z _ _ ↦ -(1 / 20 : ℂ) * Complex.exp (-z)
    IsUnit (deSincNystromSystemMatrix K (deTruncM 1 1 (1 / 2) n)
      (deTruncN 1 1 (1 / 2) n) (deStep (1 / 2) 1 n)).det := by
  intro K
  set M := deTruncM 1 1 (1 / 2) n; set N := deTruncN 1 1 (1 / 2) n; set h := deStep (1 / 2) 1 n
  have hd0w : (0 : ℝ) < 1 / 2 := by norm_num
  have hh0 : 0 < h := deStep_pos hd0w zero_lt_one hn
  have h1 : h ≤ Real.arsinh (1 / 2) := by
    simpa [h, div_one] using deStep_le_arsinh' (d := 1 / 2) (μ := 1) hd0w zero_lt_one hn
  have hh_le : h ≤ 1 / 2 := h1.trans ((Real.arsinh_strictMono.monotone
    (Real.self_le_sinh_iff.mpr (by norm_num))).trans_eq (Real.arsinh_sinh _))
  have hsum_exp : ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), h * Real.exp (-2 * |(j : ℝ) * h|) ≤
      3 / 2 := by
    let F : ℤ → ℝ := fun j ↦ h * Real.exp (-2 * |(j : ℝ) * h|)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := F) (Finset.Icc_subset_Icc
      (neg_le_neg (Int.ofNat_le.mpr (deTruncM_le zero_lt_one zero_lt_one hd0w hn)))
      (Int.ofNat_le.mpr (deTruncN_le zero_lt_one zero_lt_one hd0w hn)))
      fun _ _ _ ↦ by dsimp [F]; positivity
    rw [sum_Icc_even_eq F (fun j ↦ by simp only [F, Int.cast_neg, abs_mul, abs_neg]) n] at hle
    have hF0 : F 0 = h := by dsimp [F]; simp
    have hF_sum : ∑ k ∈ Finset.range n, F ((k + 1 : ℕ) : ℤ) = h * ∑ k ∈ Finset.range n,
        Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * h) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp [F]; push_cast; rw [abs_of_nonneg (by positivity)]; ring_nf
    linarith [sum_range_exp_neg_two_mul_le hh0 n]
  let A : Matrix (Fin 1 × Fin (M + N + 1)) (Fin 1 × Fin (M + N + 1)) ℂ := Matrix.of fun p q ↦
    (h : ℂ) * nystromIndefMatrix M N p.2 q.2 * (deTransformDeriv (((q.2.val : ℤ) -
      (M : ℤ) : ℝ) * h) : ℂ) * K (deTransform (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 q.1
  have h120 : ‖(1 / 20 : ℂ)‖ = 1 / 20 := by rw [norm_div, norm_one]; norm_num
  have hsup : (Finset.univ.sup fun p : Fin 1 × Fin (M + N + 1) ↦ ∑ q, ‖A p q‖₊) ≤
      ⟨9 / 20, by norm_num⟩ := by
    refine Finset.sup_le fun p _ ↦ NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_sum, Fintype.sum_prod_type, Fin.sum_univ_one]; simp only [coe_nnNorm]
    have hnorm_term : ∀ q2 : Fin (M + N + 1), ‖A p (0, q2)‖ ≤ ((1 / 20 : ℝ) * (Real.pi + 2)) *
        (h * Real.exp (-2 * |(((q2.val : ℤ) - (M : ℤ) : ℝ) * h)|)) := fun q2 ↦ by
      set x := (((q2.val : ℤ) - (M : ℤ) : ℝ) * h)
      have hxderiv : 0 ≤ deTransformDeriv x := (deTransformDeriv_pos _).le
      dsimp only [A]; rw [Matrix.of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hh0.le, Complex.norm_real, Real.norm_of_nonneg hxderiv]
      have hnys : ‖nystromIndefMatrix M N p.2 q2‖ ≤ 1 + 2 / Real.pi := by
        rw [nystromIndefMatrix_eq, Complex.norm_real, Real.norm_eq_abs]
        exact Approximation.abs_one_half_add_sineIntegral_div_pi_le _
      have hK_eq : ‖K (deTransform x) p.1 0‖ =
          (1 / 20 : ℝ) * (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ := by
        dsimp [K]; rw [norm_mul, norm_neg, h120, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, deTransform_def, Real.exp_neg,
          Real.exp_log (by positivity)]
      have hpi_id : (1 + 2 / Real.pi) * Real.pi = Real.pi + 2 := by field_simp [Real.pi_ne_zero]
      calc h * ‖nystromIndefMatrix M N p.2 q2‖ * deTransformDeriv x * ‖K (deTransform x) p.1 0‖
          = h * ‖nystromIndefMatrix M N p.2 q2‖ * ((1 / 20 : ℝ) *
              (deTransformDeriv x * (1 + Real.exp (Real.pi * Real.sinh x))⁻¹)) := by
            rw [hK_eq]; ring
        _ ≤ h * (1 + 2 / Real.pi) * ((1 / 20 : ℝ) * (Real.pi * Real.exp (-2 * |x|))) := by
            have := deTransformDeriv_mul_inv_le (x := x); gcongr
        _ = ((1 / 20 : ℝ) * (Real.pi + 2)) * (h * Real.exp (-2 * |x|)) := by rw [← hpi_id]; ring
    calc ∑ q2 : Fin (M + N + 1), ‖A p (0, q2)‖
        ≤ ((1 / 20 : ℝ) * (Real.pi + 2)) * ∑ q2 : Fin (M + N + 1),
            h * Real.exp (-2 * |(((q2.val : ℤ) - (M : ℤ) : ℝ) * h)|) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q2 _ ↦ hnorm_term q2
      _ = ((1 / 20 : ℝ) * (Real.pi + 2)) *
            ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), h * Real.exp (-2 * |(j : ℝ) * h|) := by
          congr 1; simpa [Int.cast_sub, Int.cast_natCast] using
            sum_fin_eq_sum_Icc M N fun j ↦ h * Real.exp (-2 * |(j : ℝ) * h|)
      _ ≤ 9 / 20 := (mul_le_mul (b := 3 / 10) (by linarith [Real.pi_lt_four]) hsum_exp
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)).trans_eq (by norm_num)
  have hA_norm : ‖A‖ < 1 := by
    rw [Matrix.linfty_opNorm_def]
    exact (NNReal.coe_le_coe.mpr hsup).trans_lt (by change (9 / 20 : ℝ) < 1; norm_num)
  rw [← Matrix.isUnit_iff_isUnit_det, deSincNystromSystemMatrix_eq]
  exact isUnit_one_sub_of_norm_lt_one hA_norm

/-- Positive non-vacuity witness for `thm_deSinc_Nystrom_of_ode`: $y'(t) = -\frac{1}{20}e^{-t}y(t)
+ (-e^{-t} + \frac{1}{20}e^{-2t})$, $y(0) = 1$, solved by $y(t) = e^{-t}$ on `deDomainHol (1 / 2)`,
with `IsUnit B.det` for all $n \ge 1$. -/
theorem deSincNystrom_witness :
    let K : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun z _ _ ↦ -(1 / 20 : ℂ) * Complex.exp (-z)
    let y : Fin 1 → ℂ → ℂ := fun _ z ↦ Complex.exp (-z)
    let g : ℂ → Fin 1 → ℂ := fun z _ ↦ -Complex.exp (-z) + (1 / 20 : ℂ) * Complex.exp (-(2 * z))
    let r : Fin 1 → ℂ := fun _ ↦ 1
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := deTruncM 1 1 (1 / 2) n; let N := deTruncN 1 1 (1 / 2) n; let h := deStep (1 / 2) 1 n
      let B := deSincNystromSystemMatrix K M N h
      IsUnit B.det ∧ ∀ t : ℝ, 0 < t →
        ‖y 0 (t : ℂ) - deSincNystromApprox r K g (deNystromSol r K g M N h) M N h t 0‖ ≤
          (C + CHat * ‖B⁻¹‖) * Real.arsinh ((1 / 2 : ℝ) * (n : ℝ)) *
            Real.exp (-Real.pi * (1 / 2 : ℝ) * (n : ℝ) / Real.arsinh ((1 / 2 : ℝ) * (n : ℝ))) := by
  intro K y g r
  have hd0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hd : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_ge : (1 / 2 : ℝ) < Real.cos ((Real.pi / 2) * Real.sin (1 / 2)) := by
    have hsin_nn : 0 ≤ Real.sin (1 / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    simpa [Real.cos_pi_div_three] using Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, Real.sin_le (by norm_num : (0 : ℝ) ≤
        1 / 2)] : (Real.pi / 2) * Real.sin (1 / 2) < Real.pi / 3)
  have hexp_dom : ∀ z ∈ deDomainHol (1 / 2), ‖Complex.exp (-z)‖ ≤ 2 := fun z hz ↦
    (norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz).trans
      (by rw [div_le_iff₀ (by linarith)]; linarith)
  have h120 : ‖(1 / 20 : ℂ)‖ = 1 / 20 := by rw [norm_div, norm_one]; norm_num
  have hK_bd : ∀ i j : Fin 1, ∀ z ∈ deDomainHol (1 / 2), ‖K z i j‖ ≤ 1 / 10 := fun _ _ z hz ↦ by
    dsimp [K]; rw [norm_mul, norm_neg, h120]; linarith [hexp_dom z hz]
  have hg_bd : ∀ i : Fin 1, ∀ z ∈ deDomainHol (1 / 2),
      ‖g z i‖ ≤ (11 / 10 : ℝ) * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) :=
    fun _ z hz ↦ by
      simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
      have h2 : Complex.exp (-(2 * z)) = Complex.exp (-z) * Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hle := hexp_dom z hz; dsimp [g]
      calc ‖-Complex.exp (-z) + (1 / 20 : ℂ) * Complex.exp (-(2 * z))‖
          ≤ ‖Complex.exp (-z)‖ + (1 / 20 : ℝ) * (‖Complex.exp (-z)‖ * ‖Complex.exp (-z)‖) := by
            refine (norm_add_le _ _).trans_eq ?_; rw [norm_neg, norm_mul, h2, norm_mul, h120]
        _ ≤ ‖Complex.exp (-z)‖ + (1 / 20 : ℝ) * (2 * ‖Complex.exp (-z)‖) := by gcongr
        _ = (11 / 10 : ℝ) * ‖Complex.exp (-z)‖ := by ring
  have hy_init : ∀ i : Fin 1, y i 0 = r i := fun _ ↦ by simp [y, r]
  have hy_ode : ∀ i : Fin 1, ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
      ((∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t := fun _ t _ ↦ by
    refine (((Complex.hasDerivAt_exp (-(t : ℂ))).comp (t : ℂ)
      (hasDerivAt_id (t : ℂ)).neg).comp_ofReal).congr_deriv ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, K, y, g]
    rw [show -(2 * (t : ℂ)) = -(t : ℂ) + -(t : ℂ) by ring, Complex.exp_add]; ring
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hmain⟩ := thm_deSinc_Nystrom_of_ode (r := r) hd0 hd
    zero_lt_one le_rfl zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one
    (by norm_num : (0 : ℝ) < 11 / 10) (fun _ _ ↦ by dsimp [K]; fun_prop) hK_bd
    (fun _ ↦ by dsimp [y]; fun_prop) (fun _ z _ ↦ by simp [y]) (fun _ ↦ by dsimp [g]; fun_prop)
    hg_bd (fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ))).continuousOn)
    hy_init hy_ode
  refine ⟨C, hC_pos, CHat, hCHat_pos, fun n hn ↦ ⟨witness_isUnit_det n hn, fun t ht ↦ ?_⟩⟩
  set M := deTruncM 1 1 (1 / 2) n; set N := deTruncN 1 1 (1 / 2) n
  have hmin : min (1 : ℝ) 1 = 1 := min_self 1
  have hB' : IsUnit (deSincNystromSystemMatrix K M N (deStep (1 / 2) (min (1 : ℝ) 1) n)).det := by
    rw [hmin]; exact witness_isUnit_det n hn
  have hpt := hmain n hn hB' _ (deNystrom_sol_spec r K g M N _ hB') 0 t ht
  rw [hmin, div_one] at hpt; exact hpt

end Papers.arxiv_2306_15175
