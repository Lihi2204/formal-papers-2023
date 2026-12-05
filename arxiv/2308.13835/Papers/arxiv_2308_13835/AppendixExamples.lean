module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Goyal, Süleyman Yıldız, Peter Benner,
   "Deep Learning for Structure-Preserving Universal Stable Koopman-Inspired Embeddings for
   Nonlinear Canonical Hamiltonian Dynamics", arXiv:2308.13835 (v1),
   https://arxiv.org/abs/2308.13835. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13835.SemidefiniteStability

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Demonstrating Examples in Appendix A

Formalizes Appendix A (Example 1 and Example 2) of `arXiv:2308.13835v1`:

1. **Example 1 (lines 433–442)**: The cubic oscillator Hamiltonian
   $\mathcal{H}(q, p) = \frac{p^2}{2} + \frac{q^2}{2} + \frac{q^3}{3}$, its canonical vector field
   $\dot{q} = p, \dot{p} = -q - q^2$ (`paperHamiltonianVectorField_cubicOscillator`), unboundedness
   from below and above (`cubicOscillator_not_bddBelow`, `cubicOscillator_not_bddAbove`), energy
   conservation (`cubicOscillator_conserves_energy`), and a time-shifted family of separatrix
   solutions blowing up to $(-\infty, -\infty)$ in finite time from arbitrarily large negative
   initial values (`cubicOscillator_finite_time_blowup_witness`).
2. **Example 2 (lines 444–457)**: The quartic oscillator Hamiltonian
   $\mathcal{H}(p, q) = p^2 + q^4$, verifying the matrix discrepancies in Eqs. `(A.2)`–`(A.3)`
   and lines 453–456 (`paperExample2_discrepancy_counterexample`), constructing the repaired
   factorization $\mathbf{Q}_{\mathrm{rep}} = \mathbf{V}_{\mathrm{rep}}^\top \mathbf{I}_2
   \mathbf{V}_{\mathrm{rep}}$, and deducing coercivity and Lagrange trajectory boundedness
   (`repairedExample2_stable`) directly from `lemma_1_semidefinite_quartic_stable`.

## Main declarations

* `Papers.arxiv_2308_13835.paperHamiltonianVectorField_cubicOscillator`,
  `Papers.arxiv_2308_13835.cubicOscillator_not_bddBelow`,
  `Papers.arxiv_2308_13835.cubicOscillator_not_bddAbove`,
  `Papers.arxiv_2308_13835.cubicOscillator_conserves_energy`,
  `Papers.arxiv_2308_13835.cubicOscillator_finite_time_blowup_witness`: Example 1 canonical ODE,
  two-sided unboundedness, energy conservation, and finite-time blow-up from arbitrarily negative
  initial conditions.
* `Papers.arxiv_2308_13835.paperExample2_discrepancy_counterexample`,
  `Papers.arxiv_2308_13835.repairedExample2_exact`,
  `Papers.arxiv_2308_13835.repairedExample2_factorization`,
  `Papers.arxiv_2308_13835.repairedExample2_posSemidef`,
  `Papers.arxiv_2308_13835.repairedExample2_stable`: Example 2 matrix counterexample, repaired
  factorization, and Lemma 1 stability instantiation.

## Source correspondence

* `Canconical_Hamiltonian_Lifting_Stable.tex`, Appendix A (`lines 433–457`, Example 1, Eq. `(A.1)`,
  and Example 2).
* See `README.md#formalization-notes` for formalization notes on Example 1 (`line 441`) and
  Example 2 (`Eqs. (A.2)–(A.3)` and `lines 453–456`).
-/

@[expose] public section

open Filter Matrix PaperLib Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_13835

noncomputable section

private def coordCLM (i : Fin 1 ⊕ Fin 1) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma coordCLM_apply (i : Fin 1 ⊕ Fin 1) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    coordCLM i z = z.ofLp i := rfl

private lemma fderiv_coord_inl_one {x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z.ofLp (Sum.inl 0))
      (coordCLM (Sum.inl 0)) x :=
  (coordCLM (Sum.inl 0)).hasFDerivAt

private lemma fderiv_coord_inr_one {x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z.ofLp (Sum.inr 0))
      (coordCLM (Sum.inr 0)) x :=
  (coordCLM (Sum.inr 0)).hasFDerivAt

private lemma paperHamiltonianVectorField_one_dim
    {H : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} {dq dp : ℝ}
    (hH : HasFDerivAt H
      (dq • coordCLM (Sum.inl 0) + dp • coordCLM (Sum.inr 0)) x) :
    (paperHamiltonianVectorField H x).ofLp (Sum.inl 0) = dp ∧
      (paperHamiltonianVectorField H x).ofLp (Sum.inr 0) = -dq := by
  let gradX : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ dq) (fun _ ↦ dp))
  have hdual : dq • coordCLM (Sum.inl 0) + dp • coordCLM (Sum.inr 0) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) gradX := by
    ext v
    have hv_dual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) gradX v =
        ⟪gradX, v⟫_ℝ := by
      simp
    rw [hv_dual, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul, gradX,
      Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
    ring
  have hg : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).symm (fderiv ℝ H x) =
      gradX := by
    rw [hH.fderiv, hdual, LinearIsometryEquiv.symm_apply_apply]
  rw [paperHamiltonianVectorField_def, hg]
  change (paperSymplecticMatrix 1 *ᵥ gradX.ofLp) (Sum.inl 0) = dp ∧
    (paperSymplecticMatrix 1 *ᵥ gradX.ofLp) (Sum.inr 0) = -dq
  simp [paperSymplecticMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gradX]

/-! ### 1. Example 1: Cubic Oscillator Instability and Finite-Time Blow-Up -/

section Example1Cubic

/-- Cubic oscillator Hamiltonian $\mathcal{H}(q, p) = \frac{p^2}{2} + \frac{q^2}{2} +
\frac{q^3}{3}$ from Example 1 (`\label{exm:cubicHamiltonian}`, line 434). -/
def cubicOscillatorHamiltonian (q p : ℝ) : ℝ :=
  p ^ 2 / 2 + q ^ 2 / 2 + q ^ 3 / 3

/-- Definitional expansion of `cubicOscillatorHamiltonian`. -/
theorem cubicOscillatorHamiltonian_def (q p : ℝ) :
    cubicOscillatorHamiltonian q p = p ^ 2 / 2 + q ^ 2 / 2 + q ^ 3 / 3 :=
  rfl

/-- Canonical Hamiltonian vector field of `cubicOscillatorHamiltonian` on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` reproduces Eq. `(A.1)` ($\dot{q} = p$, $\dot{p} = -q - q^2$).
-/
theorem paperHamiltonianVectorField_cubicOscillator
    (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    let H := fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      cubicOscillatorHamiltonian (z.ofLp (Sum.inl 0)) (z.ofLp (Sum.inr 0))
    (paperHamiltonianVectorField H x).ofLp (Sum.inl 0) = x.ofLp (Sum.inr 0) ∧
      (paperHamiltonianVectorField H x).ofLp (Sum.inr 0) =
        -(x.ofLp (Sum.inl 0)) - (x.ofLp (Sum.inl 0)) ^ 2 := by
  intro H
  set q : ℝ := x.ofLp (Sum.inl 0)
  set p : ℝ := x.ofLp (Sum.inr 0)
  have hq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z.ofLp (Sum.inl 0))
      (coordCLM (Sum.inl 0)) x :=
    fderiv_coord_inl_one
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z.ofLp (Sum.inr 0))
      (coordCLM (Sum.inr 0)) x :=
    fderiv_coord_inr_one
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      (z.ofLp (Sum.inr 0)) ^ 2 / 2)
      (p • coordCLM (Sum.inr 0)) x := by
    have h1 := ((hasDerivAt_pow 2 p).div_const 2).comp_hasFDerivAt x hp
    have hcoeff : ((2 : ℕ) : ℝ) * p ^ (2 - 1) / 2 = p := by norm_num
    rw [hcoeff] at h1
    exact h1
  have hq2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      (z.ofLp (Sum.inl 0)) ^ 2 / 2)
      (q • coordCLM (Sum.inl 0)) x := by
    have h1 := ((hasDerivAt_pow 2 q).div_const 2).comp_hasFDerivAt x hq
    have hcoeff : ((2 : ℕ) : ℝ) * q ^ (2 - 1) / 2 = q := by norm_num
    rw [hcoeff] at h1
    exact h1
  have hq3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      (z.ofLp (Sum.inl 0)) ^ 3 / 3)
      ((q ^ 2) • coordCLM (Sum.inl 0)) x := by
    have h1 := ((hasDerivAt_pow 3 q).div_const 3).comp_hasFDerivAt x hq
    have hcoeff : ((3 : ℕ) : ℝ) * q ^ (3 - 1) / 3 = q ^ 2 := by norm_num
    rw [hcoeff] at h1
    exact h1
  have hsum : HasFDerivAt H
      ((q + q ^ 2) • coordCLM (Sum.inl 0) + p • coordCLM (Sum.inr 0)) x := by
    have h1 : HasFDerivAt H
        (p • coordCLM (Sum.inr 0) + q • coordCLM (Sum.inl 0) +
          (q ^ 2) • coordCLM (Sum.inl 0)) x :=
      (hp2.add hq2).add hq3
    have hlin : p • coordCLM (Sum.inr 0) + q • coordCLM (Sum.inl 0) +
        (q ^ 2) • coordCLM (Sum.inl 0) =
        (q + q ^ 2) • coordCLM (Sum.inl 0) + p • coordCLM (Sum.inr 0) := by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rwa [hlin] at h1
  obtain ⟨h1, h2⟩ := paperHamiltonianVectorField_one_dim hsum
  refine ⟨h1, ?_⟩
  rw [h2]
  ring

/-- `cubicOscillatorHamiltonian` is not bounded from below. -/
theorem cubicOscillator_not_bddBelow :
    ¬ BddBelow (Set.range (Function.uncurry cubicOscillatorHamiltonian)) := by
  rintro ⟨γ, hγ⟩
  let q : ℝ := -(|γ| + 3)
  have hval : cubicOscillatorHamiltonian q 0 < γ := by
    rw [cubicOscillatorHamiltonian_def]
    have hq2 : q ^ 2 = (|γ| + 3) ^ 2 := by dsimp [q]; ring
    have hq3 : q ^ 3 = -((|γ| + 3) ^ 3) := by dsimp [q]; ring
    have hpos : 0 ≤ |γ| := abs_nonneg γ
    have hfac : 3 ≤ |γ| + 3 := by linarith
    have hcube : 3 * (|γ| + 3) ^ 2 ≤ (|γ| + 3) ^ 3 := by
      calc 3 * (|γ| + 3) ^ 2 = (|γ| + 3) ^ 2 * 3 := by ring
        _ ≤ (|γ| + 3) ^ 2 * (|γ| + 3) := mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
        _ = (|γ| + 3) ^ 3 := by ring
    have hsq : 9 ≤ (|γ| + 3) ^ 2 := by nlinarith
    have hgamma : -|γ| ≤ γ := neg_abs_le γ
    nlinarith
  exact not_lt_of_ge (hγ ⟨(q, 0), rfl⟩) hval

/-- `cubicOscillatorHamiltonian` is not bounded from above. -/
theorem cubicOscillator_not_bddAbove :
    ¬ BddAbove (Set.range (Function.uncurry cubicOscillatorHamiltonian)) := by
  rintro ⟨M, hM⟩
  have hval : M < cubicOscillatorHamiltonian (|M| + 2) 0 := by
    rw [cubicOscillatorHamiltonian_def]
    have hq : 2 ≤ |M| + 2 := by linarith [abs_nonneg M]
    have hq2 : 4 ≤ (|M| + 2) ^ 2 := by nlinarith
    have hq3 : 8 ≤ (|M| + 2) ^ 3 := by nlinarith
    have hM_le : M ≤ |M| := le_abs_self M
    have h0 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
    nlinarith
  exact not_lt_of_ge (hM ⟨(|M| + 2, 0), rfl⟩) hval

/-- Any differentiable solution $(q(t), p(t))$ of Eq. `(A.1)` ($\dot{q} = p$,
$\dot{p} = -q - q^2$) on $[0, T)$ conserves $\mathcal{H}(q(t), p(t)) = \mathcal{H}(q(0), p(0))$. -/
theorem cubicOscillator_conserves_energy {T : ℝ} {q p : ℝ → ℝ}
    (hq : ∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivAt q (p t) t)
    (hp : ∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivAt p (-q t - (q t) ^ 2) t)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) :
    cubicOscillatorHamiltonian (q t) (p t) = cubicOscillatorHamiltonian (q 0) (p 0) := by
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun u ↦ cubicOscillatorHamiltonian (q u) (p u)) 0 (Set.Icc 0 t) s := by
    intro s hs
    have hsT : s ∈ Set.Ico (0 : ℝ) T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hqs := hq s hsT
    have hps := hp s hsT
    have h1 : HasDerivAt (fun u ↦ (p u) ^ 2 / 2) (p s * (-q s - (q s) ^ 2)) s := by
      convert ((hps.pow 2).div_const 2) using 1
      ring
    have h2 : HasDerivAt (fun u ↦ (q u) ^ 2 / 2) (q s * p s) s := by
      convert ((hqs.pow 2).div_const 2) using 1
      ring
    have h3 : HasDerivAt (fun u ↦ (q u) ^ 3 / 3) ((q s) ^ 2 * p s) s := by
      convert ((hqs.pow 3).div_const 3) using 1
      ring
    have hsum := (h1.fun_add h2).fun_add h3
    have hzero : p s * (-q s - (q s) ^ 2) + q s * p s + (q s) ^ 2 * p s = 0 := by ring
    rw [hzero] at hsum
    exact hsum.hasDerivWithinAt
  have h0T : 0 ≤ t := ht.1
  have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ cubicOscillatorHamiltonian (q u) (p u)) (f' := fun _ ↦ (0 : ℝ)) (C := 0)
    hd (fun _ _ ↦ by simp) (convex_Icc 0 t) ⟨le_rfl, h0T⟩ ⟨h0T, le_rfl⟩
  exact sub_eq_zero.mp (by simpa [Real.norm_eq_abs] using hconst)

private def cubicSeparatrixW (t : ℝ) : ℝ :=
  Real.sqrt 3 * (1 + Real.exp (t - 1)) / (1 - Real.exp (t - 1))

private def cubicSeparatrixQ (t : ℝ) : ℝ :=
  (1 - (cubicSeparatrixW t) ^ 2) / 2

private def cubicSeparatrixP (t : ℝ) : ℝ :=
  -(cubicSeparatrixW t * ((cubicSeparatrixW t) ^ 2 - 3) / (2 * Real.sqrt 3))

private lemma one_sub_exp_sub_one_pos {t : ℝ} (ht : t < 1) : 0 < 1 - Real.exp (t - 1) := by
  have hexp : Real.exp (t - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma hasDerivAt_cubicSeparatrixW {t : ℝ} (ht : t < 1) :
    HasDerivAt cubicSeparatrixW (((cubicSeparatrixW t) ^ 2 - 3) / (2 * Real.sqrt 3)) t := by
  have hne : 1 - Real.exp (t - 1) ≠ 0 := (one_sub_exp_sub_one_pos ht).ne'
  have hexp : HasDerivAt (fun s ↦ Real.exp (s - 1)) (Real.exp (t - 1)) t := by
    convert (Real.hasDerivAt_exp (t - 1)).scomp t ((hasDerivAt_id t).sub_const 1)
    · rfl
    · rw [one_smul]
  have hnum : HasDerivAt (fun s ↦ Real.sqrt 3 * (1 + Real.exp (s - 1)))
      (Real.sqrt 3 * Real.exp (t - 1)) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add hexp).const_mul (Real.sqrt 3)
  have hden : HasDerivAt (fun s ↦ 1 - Real.exp (s - 1)) (-Real.exp (t - 1)) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hexp
  have hquot := hnum.div hden hne
  convert hquot using 1
  · rfl
  · unfold cubicSeparatrixW
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne, hsq3_ne]
    nlinarith [hsq3]

private lemma tendsto_cubicSeparatrixW :
    Tendsto cubicSeparatrixW (𝓝[<] (1 : ℝ)) atTop := by
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (t - 1)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ Real.exp (t - 1)) :=
      Real.continuous_exp.comp (continuous_id.sub continuous_const)
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun t : ℝ ↦ Real.sqrt 3 * (1 + Real.exp (t - 1)))
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * Real.sqrt 3)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hexp1).const_mul (Real.sqrt 3)
    convert h1 using 2
    ring
  have hden0 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (t - 1)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp1
  have hden_pos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < 1 - Real.exp (t - 1) :=
    eventually_nhdsWithin_of_forall fun t ht ↦ one_sub_exp_sub_one_pos ht
  have hden_nhds : Tendsto (fun t : ℝ ↦ 1 - Real.exp (t - 1)) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hden0, hden_pos⟩
  have h2sq : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  exact Tendsto.pos_mul_atTop h2sq hnum (tendsto_inv_nhdsGT_zero.comp hden_nhds)

private lemma tendsto_cubicSeparatrixQ :
    Tendsto cubicSeparatrixQ (𝓝[<] (1 : ℝ)) atBot := by
  have hsq_top : Tendsto (fun t ↦ (cubicSeparatrixW t) ^ 2) (𝓝[<] (1 : ℝ)) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_cubicSeparatrixW
  have hsub_bot : Tendsto (fun t ↦ 1 - (cubicSeparatrixW t) ^ 2) (𝓝[<] (1 : ℝ)) atBot := by
    simpa [sub_eq_add_neg] using
      Filter.Tendsto.add_atBot tendsto_const_nhds (tendsto_neg_atTop_atBot.comp hsq_top)
  exact Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2) hsub_bot

private lemma tendsto_cubicSeparatrixP :
    Tendsto cubicSeparatrixP (𝓝[<] (1 : ℝ)) atBot := by
  have hw_top := tendsto_cubicSeparatrixW
  have hpoly_top : Tendsto (fun t ↦ cubicSeparatrixW t * ((cubicSeparatrixW t) ^ 2 - 3))
      (𝓝[<] (1 : ℝ)) atTop := by
    have h2 : Tendsto (fun t ↦ (cubicSeparatrixW t) ^ 2 - 3) (𝓝[<] (1 : ℝ)) atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hw_top).atTop_add tendsto_const_nhds
    exact hw_top.atTop_mul_atTop₀ h2
  have hdiv_top : Tendsto
      (fun t ↦ cubicSeparatrixW t * ((cubicSeparatrixW t) ^ 2 - 3) / (2 * Real.sqrt 3))
      (𝓝[<] (1 : ℝ)) atTop :=
    hpoly_top.atTop_div_const (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)
  exact tendsto_neg_atTop_atBot.comp hdiv_top

/-- **Explicit finite-time blow-up witness for Example 1**:
For every negative threshold $M \in \mathbb{R}$, time-shifting the explicit separatrix
$$q_0(s) = \frac{1 - w(s)^2}{2}, \quad
  p_0(s) = -\frac{w(s)(w(s)^2 - 3)}{2\sqrt{3}}, \quad
  w(s) = \sqrt{3}\frac{1 + e^{s - 1}}{1 - e^{s - 1}}$$
produces a finite horizon $T > 0$ and a trajectory $(q(t), p(t))$ on $(-\infty, T)$ with
arbitrarily large negative initial values $q(0) < M$ and $p(0) < M$, solving Eq. `(A.1)`
($\dot{q} = p, \dot{p} = -q - q^2$) with constant energy $\mathcal{H}(q(t), p(t)) = 1/6$, yet
diverging to $(-\infty, -\infty)$ in finite time as $t \to T^-$ rather than persisting for
all $t \to \infty$. -/
theorem cubicOscillator_finite_time_blowup_witness (M : ℝ) :
    ∃ (T : ℝ) (q p : ℝ → ℝ),
      0 < T ∧ q 0 < M ∧ p 0 < M ∧
      (∀ t < T, HasDerivAt q (p t) t) ∧
      (∀ t < T, HasDerivAt p (-q t - (q t) ^ 2) t) ∧
      (∀ t < T, cubicOscillatorHamiltonian (q t) (p t) = 1 / 6) ∧
      Tendsto q (𝓝[<] T) atBot ∧
      Tendsto p (𝓝[<] T) atBot := by
  have hevQ : ∀ᶠ s in 𝓝[<] (1 : ℝ), cubicSeparatrixQ s < M :=
    tendsto_cubicSeparatrixQ.eventually (eventually_lt_atBot M)
  have hevP : ∀ᶠ s in 𝓝[<] (1 : ℝ), cubicSeparatrixP s < M :=
    tendsto_cubicSeparatrixP.eventually (eventually_lt_atBot M)
  have hevPos : ∀ᶠ s in 𝓝[<] (1 : ℝ), (0 : ℝ) < s :=
    eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).mono
      fun s hs _ ↦ hs)
  have hevLt : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 :=
    eventually_nhdsWithin_of_forall fun s hs ↦ hs
  have hevAll := ((hevQ.and hevP).and hevPos).and hevLt
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨s₀, ⟨⟨⟨hs₀Q, hs₀P⟩, hs₀Pos⟩, hs₀Lt⟩⟩ := hevAll.exists
  refine ⟨1 - s₀, fun t ↦ cubicSeparatrixQ (t + s₀), fun t ↦ cubicSeparatrixP (t + s₀),
    by linarith, by simpa using hs₀Q, by simpa using hs₀P, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hw := hasDerivAt_cubicSeparatrixW (by linarith : t + s₀ < 1)
    have hshift_deriv : HasDerivAt (fun u : ℝ ↦ u + s₀) 1 t :=
      (hasDerivAt_id t).add_const s₀
    have hw_shift : HasDerivAt (fun u ↦ cubicSeparatrixW (u + s₀))
        (((cubicSeparatrixW (t + s₀)) ^ 2 - 3) / (2 * Real.sqrt 3)) t := by
      have hsc := hw.scomp t hshift_deriv
      rw [one_smul] at hsc
      exact hsc
    have hq_shift := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hw_shift.pow 2)).div_const 2
    have hq_eq : (fun u ↦ cubicSeparatrixQ (u + s₀)) =
        fun u ↦ (1 - ((fun x ↦ cubicSeparatrixW (x + s₀)) ^ 2) u) / 2 := rfl
    rw [hq_eq]
    convert hq_shift using 1
    dsimp [cubicSeparatrixP]
    ring
  · intro t ht
    have hw := hasDerivAt_cubicSeparatrixW (by linarith : t + s₀ < 1)
    have hshift_deriv : HasDerivAt (fun u : ℝ ↦ u + s₀) 1 t :=
      (hasDerivAt_id t).add_const s₀
    have hw_shift : HasDerivAt (fun u ↦ cubicSeparatrixW (u + s₀))
        (((cubicSeparatrixW (t + s₀)) ^ 2 - 3) / (2 * Real.sqrt 3)) t := by
      have hsc := hw.scomp t hshift_deriv
      rw [one_smul] at hsc
      exact hsc
    have hcub_shift :=
      (((hw_shift.pow 3).fun_sub (hw_shift.const_mul 3)).fun_neg).div_const (2 * Real.sqrt 3)
    have hp_eq : (fun u ↦ cubicSeparatrixP (u + s₀)) =
        fun u ↦ -(((fun x ↦ cubicSeparatrixW (x + s₀)) ^ 3) u -
          3 * cubicSeparatrixW (u + s₀)) / (2 * Real.sqrt 3) := by
      funext u
      dsimp [cubicSeparatrixP]
      ring
    rw [hp_eq]
    convert hcub_shift using 1
    dsimp [cubicSeparatrixQ]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hsq3_ne]
    rw [hsq3]
    ring
  · intro t _
    rw [cubicOscillatorHamiltonian_def]
    dsimp [cubicSeparatrixQ, cubicSeparatrixP]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hsq3_ne]
    rw [hsq3]
    ring
  · have hshift : Tendsto (fun t : ℝ ↦ t + s₀) (𝓝[<] (1 - s₀)) (𝓝[<] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun t : ℝ ↦ t + s₀) (𝓝[<] (1 - s₀)) (𝓝 ((1 - s₀) + s₀)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add tendsto_const_nhds
        simpa using h1
      · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        have ht' : t < 1 - s₀ := ht
        change t + s₀ < 1
        linarith
    exact tendsto_cubicSeparatrixQ.comp hshift
  · have hshift : Tendsto (fun t : ℝ ↦ t + s₀) (𝓝[<] (1 - s₀)) (𝓝[<] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun t : ℝ ↦ t + s₀) (𝓝[<] (1 - s₀)) (𝓝 ((1 - s₀) + s₀)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add tendsto_const_nhds
        simpa using h1
      · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        have ht' : t < 1 - s₀ := ht
        change t + s₀ < 1
        linarith
    exact tendsto_cubicSeparatrixP.comp hshift

end Example1Cubic

/-! ### 2. Example 2: Quartic Oscillator and Matrix Factorization -/

section Example2Quartic

/-- Quartic Duffing-type Hamiltonian $\mathcal{H}(p, q) = p^2 + q^4$ from Example 2
(`Canconical_Hamiltonian_Lifting_Stable.tex:445`). -/
def quarticDuffingHamiltonian (q p : ℝ) : ℝ :=
  p ^ 2 + q ^ 4

/-- Definitional expansion of `quarticDuffingHamiltonian`. -/
theorem quarticDuffingHamiltonian_def (q p : ℝ) :
    quarticDuffingHamiltonian q p = p ^ 2 + q ^ 4 :=
  rfl

/-- Augmented feature vector $[q, p, q^2, qp, pq, p^2]^\top \in \mathbb{R}^6$ from Example 2
(`Canconical_Hamiltonian_Lifting_Stable.tex:447`). -/
def example2FeatureVector (q p : ℝ) : Fin 6 → ℝ :=
  ![q, p, q ^ 2, q * p, p * q, p ^ 2]

/-- Definitional expansion of `example2FeatureVector`. -/
theorem example2FeatureVector_def (q p : ℝ) :
    example2FeatureVector q p = ![q, p, q ^ 2, q * p, p * q, p ^ 2] :=
  rfl

/-- The $6 \times 6$ matrix $\mathbf{Q}$ written in Eq. `(A.2)` of Example 2
(`Canconical_Hamiltonian_Lifting_Stable.tex:447`). -/
def paperExample2MatrixQ : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![0, 0, 1, 0, 0, 1]

/-- Definitional expansion of `paperExample2MatrixQ`. -/
theorem paperExample2MatrixQ_def :
    paperExample2MatrixQ = Matrix.diagonal ![0, 0, 1, 0, 0, 1] :=
  rfl

/-- The $6 \times 6$ permutation matrix $\mathbf{V}$ written in Eq. `(A.3)` of Example 2
(`Canconical_Hamiltonian_Lifting_Stable.tex:451`). -/
def paperExample2MatrixV : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 0) ∨
       (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 4) then 1 else 0

/-- Definitional expansion of `paperExample2MatrixV`. -/
theorem paperExample2MatrixV_def :
    paperExample2MatrixV =
      Matrix.of fun i j : Fin 6 ↦
        if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 0) ∨
           (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 4) then 1 else 0 :=
  rfl

/-- **Counterexample verifying the matrix discrepancies in Example 2**:
1. With $\mathbf{z}_{\mathrm{ext}} = [q, p, q^2, qp, pq, p^2]^\top$, the printed matrix
   $\mathbf{Q} = \mathrm{diag}(0, 0, 1, 0, 0, 1)$ in Eq. `(A.2)` evaluates to $q^4 + p^4$ rather
   than $p^2 + q^4$ (which fails at $(q, p) = (1, 2)$, giving $17 \neq 5$).
2. The printed permutation matrix $\mathbf{V}$ in Eq. `(A.3)` yields
   $\|\mathbf{V}\mathbf{z}_{\mathrm{ext}}\|_2^2 = q^4 + p^4 + q^2 + p^2 + 2 q^2 p^2 \neq q^4 + p^2$
   (line 456).
3. $\mathbf{V} \mathbf{Q} \mathbf{V}^\top = \mathrm{diag}(1, 1, 0, 0, 0, 0)$, whereas
   $\mathbf{V}^\top \mathbf{Q} \mathbf{V} \neq \mathrm{diag}(1, 1, 0, 0, 0, 0)$ (line 453). -/
theorem paperExample2_discrepancy_counterexample :
    (∀ q p : ℝ,
      example2FeatureVector q p ⬝ᵥ (paperExample2MatrixQ *ᵥ example2FeatureVector q p) =
        q ^ 4 + p ^ 4) ∧
    (example2FeatureVector 1 2 ⬝ᵥ (paperExample2MatrixQ *ᵥ example2FeatureVector 1 2) ≠
      quarticDuffingHamiltonian 1 2) ∧
    (∀ q p : ℝ,
      ∑ i : Fin 6, ((paperExample2MatrixV *ᵥ example2FeatureVector q p) i) ^ 2 =
        q ^ 4 + p ^ 4 + q ^ 2 + p ^ 2 + 2 * (q * p) ^ 2) ∧
    (paperExample2MatrixV * paperExample2MatrixQ * paperExample2MatrixVᵀ =
      Matrix.diagonal ![1, 1, 0, 0, 0, 0]) ∧
    (paperExample2MatrixVᵀ * paperExample2MatrixQ * paperExample2MatrixV ≠
      Matrix.diagonal ![1, 1, 0, 0, 0, 0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q p
    simp [example2FeatureVector, paperExample2MatrixQ, dotProduct, mulVec,
      Fin.sum_univ_six, Matrix.diagonal_apply]
    ring
  · simp only [example2FeatureVector, paperExample2MatrixQ, quarticDuffingHamiltonian, dotProduct,
      mulVec, Fin.sum_univ_six, Matrix.diagonal_apply]
    norm_num
  · intro q p
    simp [example2FeatureVector, paperExample2MatrixV, mulVec, dotProduct, Fin.sum_univ_six]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [paperExample2MatrixV, paperExample2MatrixQ, Matrix.mul_apply]
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [paperExample2MatrixV, paperExample2MatrixQ, Matrix.mul_apply] at h11

/-- Repaired $6 \times 6$ positive-semidefinite matrix $\mathbf{Q}_{\mathrm{rep}} =
\mathrm{diag}(0, 1, 1, 0, 0, 0)$ representing $\mathcal{H}(p, q) = p^2 + q^4$ on
$\mathbf{z}_{\mathrm{ext}} = [q, p, q^2, qp, pq, p^2]^\top$. -/
def repairedExample2MatrixQ : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![0, 1, 1, 0, 0, 0]

/-- Definitional expansion of `repairedExample2MatrixQ`. -/
theorem repairedExample2MatrixQ_def :
    repairedExample2MatrixQ = Matrix.diagonal ![0, 1, 1, 0, 0, 0] :=
  rfl

/-- Repaired $2 \times 6$ projection matrix $\mathbf{V}_{\mathrm{rep}}$ selecting $[p, q^2]^\top$
from $\mathbf{z}_{\mathrm{ext}} = [q, p, q^2, qp, pq, p^2]^\top$. -/
def repairedExample2MatrixV : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 6) ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

/-- Repaired $7 \times 7$ augmented matrix embedding `repairedExample2MatrixQ` with a zero row
and column for the constant coordinate $w = 0$ in `sosQuarticHamiltonian`. -/
def repairedExample2AugmentedQ : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.diagonal ![0, 1, 1, 0, 0, 0, 0]

/-- Repaired $2 \times 7$ projection matrix embedding `repairedExample2MatrixV` on
`[q, p, q^2, qp, pq, p^2, w]^\top`. -/
def repairedExample2AugmentedV : Matrix (Fin 2) (Fin 7) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 7) ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

/-- Exact representation $\mathbf{z}_{\mathrm{ext}}^\top \mathbf{Q}_{\mathrm{rep}}
\mathbf{z}_{\mathrm{ext}} = p^2 + q^4 = \mathcal{H}(p, q)$. -/
theorem repairedExample2_exact (q p : ℝ) :
    example2FeatureVector q p ⬝ᵥ (repairedExample2MatrixQ *ᵥ example2FeatureVector q p) =
      quarticDuffingHamiltonian q p := by
  simp [example2FeatureVector, repairedExample2MatrixQ, quarticDuffingHamiltonian,
    dotProduct, mulVec, Fin.sum_univ_six, Matrix.diagonal_apply]
  ring

/-- Repaired factorization $\mathbf{Q}_{\mathrm{rep}} = \mathbf{V}_{\mathrm{rep}}^\top
\mathbf{I}_2 \mathbf{V}_{\mathrm{rep}}$ with $\mathbf{I}_2 > 0$. -/
theorem repairedExample2_factorization :
    repairedExample2MatrixQ =
      repairedExample2MatrixVᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * repairedExample2MatrixV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [repairedExample2MatrixQ, repairedExample2MatrixV, Matrix.mul_apply]

/-- Augmented $7 \times 7$ factorization
$\mathbf{Q}_{\mathrm{aug}} = \mathbf{V}_{\mathrm{aug}}^\top \mathbf{I}_2 \mathbf{V}_{\mathrm{aug}}$.
-/
theorem repairedExample2Augmented_factorization :
    repairedExample2AugmentedQ =
      repairedExample2AugmentedVᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        repairedExample2AugmentedV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [repairedExample2AugmentedQ, repairedExample2AugmentedV, Matrix.mul_apply]

/-- `repairedExample2MatrixQ` is positive semidefinite. -/
theorem repairedExample2_posSemidef : repairedExample2MatrixQ.PosSemidef := by
  rw [repairedExample2_factorization]
  exact posSemidef_transpose_mul_posDef_mul repairedExample2MatrixV Matrix.PosDef.one

/-- `sosQuarticHamiltonian repairedExample2AugmentedQ 0` equals `quarticDuffingHamiltonian`
on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
theorem repairedExample2_eq_sosQuarticHamiltonian
    (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    sosQuarticHamiltonian repairedExample2AugmentedQ 0 x =
      quarticDuffingHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0)) := by
  rw [sosQuarticHamiltonian_def, quarticDuffingHamiltonian_def]
  change ∑ i : Fin 7,
      (quarticAugmentedVector x 0).ofLp i *
        (repairedExample2AugmentedQ *ᵥ (quarticAugmentedVector x 0).ofLp) i =
    x.ofLp (Sum.inr 0) ^ 2 + x.ofLp (Sum.inl 0) ^ 4
  rw [Fin.sum_univ_seven]
  have h1_idx : (1 : Fin 7) = (1 : Fin 6).castSucc := rfl
  have h2_idx : (2 : Fin 7) = (2 : Fin 6).castSucc := rfl
  have h1_eq : quarticFeatureEquiv 1 1 = Sum.inl (Sum.inr 0) := by decide
  have h2_eq : quarticFeatureEquiv 1 2 = Sum.inr (Sum.inl 0, Sum.inl 0) := by decide
  simp only [repairedExample2AugmentedQ, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h1_idx, h2_idx, quarticAugmentedVector_castSucc, quarticAugmentedVector_castSucc,
    h1_eq, h2_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, kroneckerSelf_apply]
  ring

/-- Coercivity and Lagrange trajectory boundedness of $\mathcal{H}(p, q) = p^2 + q^4$ deduced
directly from Lemma 1 (`lemma_1_semidefinite_quartic_stable`) with $m = 1, \hat{m} = 2, w = 0$:
`sosQuarticHamiltonian repairedExample2AugmentedQ 0` is coercive and every canonical trajectory
remains uniformly bounded in norm for all $t \ge 0$
(`Canconical_Hamiltonian_Lifting_Stable.tex:456`). -/
theorem repairedExample2_stable :
    IsCoerciveHamiltonian
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        quarticDuffingHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0))) ∧
    IsLagrangeStableHamiltonian
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        quarticDuffingHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0))) := by
  have heq :
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        quarticDuffingHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0))) =
      sosQuarticHamiltonian repairedExample2AugmentedQ 0 := by
    funext x
    exact (repairedExample2_eq_sosQuarticHamiltonian x).symm
  rw [heq]
  have hg_rad : ODE.IsRadiallyUnbounded
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        quarticDuffingHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0))) := by
    rw [ODE.isRadiallyUnbounded_iff]
    intro R
    set M : ℝ := max R 0
    have hM_nonneg : 0 ≤ M := le_max_right R 0
    have hR_le_M : R ≤ M := le_max_left R 0
    have hsqrtM_nonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
    have hq4M_nonneg : 0 ≤ Real.sqrt (Real.sqrt M) := Real.sqrt_nonneg _
    refine ⟨Real.sqrt M + Real.sqrt (Real.sqrt M) + 1, by positivity, fun x hx ↦ ?_⟩
    dsimp only
    set q : ℝ := x.ofLp (Sum.inl 0)
    set p : ℝ := x.ofLp (Sum.inr 0)
    have hnorm_sq : ‖x‖ ^ 2 = q ^ 2 + p ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [q, p, Real.norm_eq_abs, sq_abs]
    have hnorm_ge : Real.sqrt M + Real.sqrt (Real.sqrt M) ≤ ‖x‖ := by linarith
    have hnorm_sq_ge : (Real.sqrt M + Real.sqrt (Real.sqrt M)) ^ 2 ≤ q ^ 2 + p ^ 2 := by
      rw [← hnorm_sq]
      exact pow_le_pow_left₀ (by positivity) hnorm_ge 2
    by_cases hp : M ≤ p ^ 2
    · rw [quarticDuffingHamiltonian_def]
      linarith [pow_nonneg (sq_nonneg q) 2]
    · push Not at hp
      have hsqrt_le_q : Real.sqrt (Real.sqrt M) ≤ |q| := by
        by_contra hlt
        push Not at hlt
        have h1 : |q| ^ 2 ≤ Real.sqrt (Real.sqrt M) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg q) hlt.le 2
        have h2 : Real.sqrt (Real.sqrt M) ^ 2 = Real.sqrt M := Real.sq_sqrt hsqrtM_nonneg
        have hsqrt_sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nonneg
        have hq_sq : q ^ 2 ≤ Real.sqrt M := by
          rw [sq_abs] at h1
          linarith
        have hcross : 0 ≤ 2 * Real.sqrt M * Real.sqrt (Real.sqrt M) +
            Real.sqrt (Real.sqrt M) ^ 2 := by positivity
        nlinarith
      have hM_le_q4 : M ≤ q ^ 4 := by
        have h1 : Real.sqrt (Real.sqrt M) ^ 4 ≤ |q| ^ 4 :=
          pow_le_pow_left₀ hq4M_nonneg hsqrt_le_q 4
        have h2 : Real.sqrt (Real.sqrt M) ^ 4 = M := by
          calc Real.sqrt (Real.sqrt M) ^ 4
            _ = (Real.sqrt (Real.sqrt M) ^ 2) ^ 2 := by ring
            _ = Real.sqrt M ^ 2 := by rw [Real.sq_sqrt hsqrtM_nonneg]
            _ = M := Real.sq_sqrt hM_nonneg
        have hq4 : |q| ^ 4 = q ^ 4 := by
          calc |q| ^ 4 = (|q| ^ 2) ^ 2 := by ring
            _ = (q ^ 2) ^ 2 := by rw [sq_abs]
            _ = q ^ 4 := by ring
        linarith
      rw [quarticDuffingHamiltonian_def]
      linarith [sq_nonneg p]
  have hg_le : ∀ x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      quarticDuffingHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0)) ≤
        ‖repairedExample2AugmentedV.toEuclideanLin (quarticAugmentedVector x 0)‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, quarticDuffingHamiltonian_def]
    have hv0 : (repairedExample2AugmentedV.toEuclideanLin (quarticAugmentedVector x 0)).ofLp 0 =
        x.ofLp (Sum.inr 0) := by
      change (repairedExample2AugmentedV *ᵥ (quarticAugmentedVector x 0).ofLp) 0 =
        x.ofLp (Sum.inr 0)
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
      have h1_idx : (1 : Fin 7) = (1 : Fin 6).castSucc := rfl
      have h1_eq : quarticFeatureEquiv 1 1 = Sum.inl (Sum.inr 0) := by decide
      simp only [repairedExample2AugmentedV, Matrix.of_apply]
      norm_num
      rw [h1_idx, quarticAugmentedVector_castSucc, h1_eq, Sum.elim_inl]
    have hv1 : (repairedExample2AugmentedV.toEuclideanLin (quarticAugmentedVector x 0)).ofLp 1 =
        (x.ofLp (Sum.inl 0)) ^ 2 := by
      change (repairedExample2AugmentedV *ᵥ (quarticAugmentedVector x 0).ofLp) 1 =
        (x.ofLp (Sum.inl 0)) ^ 2
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
      have h2_idx : (2 : Fin 7) = (2 : Fin 6).castSucc := rfl
      have h2_eq : quarticFeatureEquiv 1 2 = Sum.inr (Sum.inl 0, Sum.inl 0) := by decide
      simp only [repairedExample2AugmentedV, Matrix.of_apply]
      norm_num
      rw [h2_idx, quarticAugmentedVector_castSucc, h2_eq, Sum.elim_inr, kroneckerSelf_apply, sq]
    simp only [Real.norm_eq_abs, sq_abs]
    change (x.ofLp (Sum.inr 0)) ^ 2 + (x.ofLp (Sum.inl 0)) ^ 4 ≤
      ((repairedExample2AugmentedV.toEuclideanLin (quarticAugmentedVector x 0)).ofLp 0) ^ 2 +
        ((repairedExample2AugmentedV.toEuclideanLin (quarticAugmentedVector x 0)).ofLp 1) ^ 2
    rw [hv0, hv1]
    linarith [le_of_eq (by ring : ((x.ofLp (Sum.inl 0)) ^ 2) ^ 2 = (x.ofLp (Sum.inl 0)) ^ 4)]
  exact lemma_1_semidefinite_quartic_stable (m := 1) (mhat := 2)
    Matrix.PosDef.one repairedExample2Augmented_factorization 0 hg_rad hg_le

end Example2Quartic

end

end Papers.arxiv_2308_13835
