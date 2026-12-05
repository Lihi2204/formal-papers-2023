module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalDependence
public import Papers.arxiv_2303_02383.Equations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local and Global Well-Posedness for DGL, DNLS, and AL Lattices

Local and global well-posedness, `C^1` regularity, continuous dependence on initial data, and
conserved-quantity bounds on `ℓ²(ℤ, ℂ)` for the discrete Ginzburg–Landau (DGL), discrete nonlinear
Schrödinger (DNLS), and Ablowitz–Ladik (AL) lattices of `arXiv:2303.02383v1`:

1. **Banach-space bounded-ball blow-up alternative**
   (`exists_globalForwardODESol_or_norm_blowup`): for an autonomous vector field `v` on a real
   Banach space `E` that is Lipschitz and bounded on every closed ball `closedBall 0 R`, every
   initial state `x₀` admits either a unique global forward solution on `[0, ∞)` or a finite
   maximal existence interval `[0, T_max)` on which `‖x t‖ → +∞` as `t → T_max⁻`.
2. **DGL local well-posedness, `C^1` regularity, and continuous dependence**
   (`dgl_local_wellPosedness`, `dgl_contDiffOn_Icc`, `dgl_continuous_dependence`): maximal
   existence and uniqueness in `ℓ²(ℤ, ℂ)` with finite-time `ℓ²` blow-up alternative, `C^1([0, T_f])`
   smoothness on compact subintervals, and quantitative exponential / `C([0, T_f], ℓ²(ℤ, ℂ))`
   continuous dependence on the initial condition `u₀`.
3. **DNLS conservation laws and global well-posedness**
   (`dnls_norm_sq_const`, `dnls_hamiltonian_const`, `dnls_global_wellPosedness`): exact
   conservation of the `ℓ²` power `‖φ t‖ ^ 2 = ‖φ₀‖ ^ 2` and Hamiltonian `dnlsHamiltonian κ (φ t)`
   for all `κ ∈ ℝ`, yielding unique global `C^1` solutions for arbitrary initial data `φ₀ ∈ ℓ²`.
4. **AL conservation laws and global well-posedness**
   (`alModPower_const_of_sol`, `alHamiltonian_const_of_sol`, `al_global_wellPosedness_nonpos`,
   `al_global_wellPosedness_pos`, `al_global_wellPosedness_pos_of_l2_lt`): conservation of the
   modified power `alModPower κ` and Hamiltonian `alHamiltonian`, global `C^1` well-posedness and
   sharp `ℓ²` a priori bounds in both the focusing (`κ ≤ 0`) and subcritical defocusing (`κ > 0`,
   `sup_n κ |ψ₀ n|^2 < 1`, in particular `‖ψ₀‖ ^ 2 < 1 / κ`) regimes.

## Main declarations

* `Papers.arxiv_2303_02383.exists_globalForwardODESol_or_norm_blowup`
* `Papers.arxiv_2303_02383.dgl_local_wellPosedness`,
  `Papers.arxiv_2303_02383.dgl_contDiffOn_Icc`,
  `Papers.arxiv_2303_02383.dgl_contDiffOn_Icc_of_ico`,
  `Papers.arxiv_2303_02383.dgl_continuous_dependence`
* `Papers.arxiv_2303_02383.dnls_norm_sq_const`,
  `Papers.arxiv_2303_02383.dnls_hamiltonian_const`,
  `Papers.arxiv_2303_02383.dnls_global_wellPosedness`
* `Papers.arxiv_2303_02383.alModPower_const_of_sol`,
  `Papers.arxiv_2303_02383.alHamiltonian_const_of_sol`,
  `Papers.arxiv_2303_02383.al_norm_sq_le_of_nonpos`,
  `Papers.arxiv_2303_02383.al_global_wellPosedness_nonpos`,
  `Papers.arxiv_2303_02383.al_norm_sq_le_of_pos`,
  `Papers.arxiv_2303_02383.al_global_wellPosedness_pos`,
  `Papers.arxiv_2303_02383.al_global_wellPosedness_pos_of_l2_lt`,
  `Papers.arxiv_2303_02383.al_global_wellPosedness_pos_of_pointwise`

## Source correspondence

- `DGL_Solitons_V27_ARXIV.tex` Proposition `\ref{thloc}` (L143–146) for the scaled DGL system
  `\eqref{eq:scaledGLEN}`: `dgl_local_wellPosedness`, `dgl_contDiffOn_Icc`,
  `dgl_continuous_dependence`.
- `DGL_Solitons_V27_ARXIV.tex` Proposition `\ref{thlocDNLSAL}` (1) and `\eqref{DNbound1}`
  (L168–178) for the scaled DNLS system `\eqref{eq:scaleddiscrete}`: `dnls_norm_sq_const`,
  `dnls_hamiltonian_const`, `dnls_global_wellPosedness`.
- `DGL_Solitons_V27_ARXIV.tex` Proposition `\ref{thlocDNLSAL}` (1)–(2), `\eqref{ALbound2}`,
  `\eqref{ged}`, and `\eqref{ALbound3}` (L168–191) for the AL system `\eqref{eq:AL}`:
  `alModPower_const_of_sol`, `alHamiltonian_const_of_sol`, `al_global_wellPosedness_nonpos`,
  `al_global_wellPosedness_pos`.

## Formalization Notes

In Proposition `\ref{thlocDNLSAL}` (1) `\eqref{ALbound2}`, the paper states
`‖ψ(t)‖_{l^2}^2 ≤ C_κ ‖ψ^0‖_{l^2}^2` for a constant `C_κ > 0` depending only on `κ < 0`; on
`ℓ²(ℤ, ℂ)` the sharp conserved-quantity bound is
`‖ψ(t)‖_{l^2}^2 ≤ (exp(|κ| ‖ψ^0‖_{l^2}^2) - 1) / |κ|`, whose ratio to `‖ψ^0‖_{l^2}^2` grows
with `‖ψ^0‖_{l^2}` (see `README.md#formalization-notes`). In Proposition `\ref{thlocDNLSAL}` (2)
`\eqref{ged}`,
`‖ψ^0‖_∞ < 1/κ` is a typo for `‖ψ^0‖_∞^2 < 1/κ` (i.e., `sup_n κ |ψ^0_n|^2 < 1`) so that
`1 - κ |ψ^0_n|^2` is uniformly positive.
-/

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal Topology

namespace Papers.arxiv_2303_02383

public section

/-! ## 1. Banach-Space Bounded-Ball Blow-Up Alternative and `C^1` Regularity -/

section BanachODE

private lemma locallyLipschitz_of_closedBall_bound {E : Type*} [NormedAddCommGroup E] {v : E → E}
    (hv_lip : ∀ R : ℝ≥0, ∃ L M : ℝ≥0,
      LipschitzOnWith L v (closedBall 0 R) ∧ ∀ x ∈ closedBall 0 R, ‖v x‖ ≤ M) :
    LocallyLipschitzOn Set.univ v := by
  intro x _
  let R : ℝ≥0 := ⟨‖x‖ + 1, by positivity⟩
  have hR : (R : ℝ) = ‖x‖ + 1 := rfl
  obtain ⟨L, _, hL, _⟩ := hv_lip R
  refine ⟨L, closedBall x 1, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x zero_lt_one),
    hL.mono fun y hy ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_closedBall_iff_norm] at hy
  exact (norm_le_norm_sub_add y x).trans (by rw [hR]; linarith)

private lemma exists_uniform_step_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E}
    (hv_lip : ∀ R : ℝ≥0, ∃ L M : ℝ≥0,
      LipschitzOnWith L v (closedBall 0 R) ∧ ∀ x ∈ closedBall 0 R, ‖v x‖ ≤ M)
    (R : ℝ≥0) :
    ∃ δ > (0 : ℝ), ∀ y ∈ closedBall (0 : E) R,
      ∃ z : ℝ → E, ODE.IsLocalForwardODESol v Set.univ y δ z := by
  obtain ⟨L, M, hlip, hbdd⟩ := hv_lip (R + 1)
  let M' : ℝ≥0 := M + 1
  have hM'_pos : (0 : ℝ) < M' := by positivity
  let δ : ℝ := 1 / (M' : ℝ)
  have hδ_pos : 0 < δ := div_pos zero_lt_one hM'_pos
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  have hsub : closedBall y (1 : ℝ≥0) ⊆ closedBall (0 : E) (R + 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall_iff_norm] at hw
    rw [mem_closedBall_zero_iff] at hy
    push_cast at hw ⊢
    exact (norm_le_norm_sub_add w y).trans (by linarith)
  have hlip_y : LipschitzOnWith L v (closedBall y (1 : ℝ≥0)) := hlip.mono hsub
  have hbdd_y : ∀ w ∈ closedBall y (1 : ℝ≥0), ‖v w‖ ≤ (M' : ℝ) := fun w hw ↦
    (hbdd w (hsub hw)).trans (by simp [M'])
  have hmul : (M' : ℝ) * max (δ - 0) (0 - 0) ≤ ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by
    rw [sub_zero, sub_self, max_eq_left hδ_pos.le]
    dsimp [δ]
    rw [mul_one_div_cancel hM'_pos.ne']
    norm_num
  let t₀ : Icc (0 : ℝ) δ := ⟨0, le_rfl, hδ_pos.le⟩
  have hpl := IsPicardLindelof.of_time_independent (t₀ := t₀) hbdd_y hlip_y hmul
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self (by positivity))
  refine ⟨α.compProj, hδ_pos.le, ?_, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  · change α.compProj t₀.1 = y
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · refine (ODE.hasDerivWithinAt_picard_Icc t₀.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le)
      y ht).congr_of_mem (fun t' ht' ↦ ?_) ht
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- **Banach-space bounded-ball blow-up alternative**: on a real Banach space `E`, if an
autonomous vector field `v : E → E` is Lipschitz and bounded on every closed ball `closedBall 0 R`,
then for every initial value `x₀ : E`, either `v` admits a unique global forward solution on
`[0, ∞)`, or there exists `T_max > 0` carrying a unique maximal forward solution `x` on `[0, T_max)`
such that `‖x t‖ → +∞` as `t → T_max⁻`. -/
theorem exists_globalForwardODESol_or_norm_blowup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E}
    (hv_lip : ∀ R : ℝ≥0, ∃ L M : ℝ≥0,
      LipschitzOnWith L v (closedBall 0 R) ∧ ∀ x ∈ closedBall 0 R, ‖v x‖ ≤ M)
    (x₀ : E) :
    (∃ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x ∧
      ∀ y : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ y → EqOn y x (Ici 0)) ∨
    (∃ T_max > (0 : ℝ), ∃ x : ℝ → E,
      ODE.forwardExistenceSet v Set.univ x₀ = Ico 0 T_max ∧
      ODE.IsForwardODESolIco v Set.univ x₀ T_max x ∧
      (∀ y : ℝ → E, ODE.IsForwardODESolIco v Set.univ x₀ T_max y → EqOn y x (Ico 0 T_max)) ∧
      Tendsto (fun t ↦ ‖x t‖) (𝓝[<] T_max) atTop) := by
  have hv_loc := locallyLipschitz_of_closedBall_bound hv_lip
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_loc (mem_univ x₀) with
    ⟨x, hx, huniq⟩ | ⟨T_max, hT_pos, x, hS_eq, hx_sol, huniq, _⟩
  · exact Or.inl ⟨x, hx, huniq⟩
  · right
    refine ⟨T_max, hT_pos, x, hS_eq, hx_sol, huniq, ?_⟩
    rw [Filter.tendsto_atTop]
    intro B
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    let R : ℝ≥0 := ⟨max B 1, by positivity⟩
    have hBR : B ≤ (R : ℝ) := le_max_left B 1
    obtain ⟨δ, hδ_pos, hstep⟩ := exists_uniform_step_on_closedBall hv_lip R
    let a : ℝ := max 0 (T_max - δ / 2)
    have ha_lt : a < T_max := max_lt hT_pos (by linarith)
    obtain ⟨t₀, ht₀_lt, ht₀_Ioo⟩ := (hnot.and_eventually (Ioo_mem_nhdsLT ha_lt)).exists
    have ht₀_mem : t₀ ∈ Ico 0 T_max := ⟨(le_max_left 0 _).trans ht₀_Ioo.1.le, ht₀_Ioo.2⟩
    have hxt₀_ball : x t₀ ∈ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff]
      exact (not_le.mp ht₀_lt).le.trans hBR
    obtain ⟨z, hz⟩ := hstep (x t₀) hxt₀_ball
    have hmem : t₀ + δ ∈ ODE.forwardExistenceSet v Set.univ x₀ :=
      ⟨ODE.glueForward t₀ x z, (hx_sol.restrict_Icc ht₀_mem.1 ht₀_mem.2).glue hz⟩
    rw [hS_eq] at hmem
    have : T_max - δ / 2 ≤ t₀ := (le_max_right 0 _).trans ht₀_Ioo.1.le
    linarith [hmem.2]

private theorem existsUnique_globalForwardODESol_of_norm_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E}
    (hv_lip : ∀ R : ℝ≥0, ∃ L M : ℝ≥0,
      LipschitzOnWith L v (closedBall 0 R) ∧ ∀ x ∈ closedBall 0 R, ‖v x‖ ≤ M)
    {x₀ : E} {R : ℝ}
    (hbound : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E, ODE.IsLocalForwardODESol v Set.univ x₀ T x →
      ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) :
    ∃ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x ∧
      ∀ y : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ y → EqOn y x (Ici 0) := by
  rcases exists_globalForwardODESol_or_norm_blowup hv_lip x₀ with
    ⟨x, hx, huniq⟩ | ⟨T_max, hT_pos, x, _, hx_sol, _, hblow⟩
  · exact ⟨x, hx, huniq⟩
  · exfalso
    have hev_le : ∀ᶠ t in 𝓝[<] T_max, ‖x t‖ ≤ R :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun t ht ↦
        hbound t ht.1.le x (hx_sol.restrict_Icc ht.1.le ht.2) t ⟨ht.1.le, le_rfl⟩
    have hev_gt : ∀ᶠ t in 𝓝[<] T_max, R < ‖x t‖ :=
      (Filter.tendsto_atTop.mp hblow (R + 1)).mono fun t ht ↦ by linarith
    obtain ⟨t, hle, hgt⟩ := (hev_le.and hev_gt).exists
    linarith

private theorem contDiffOn_one_Icc_of_isLocalForwardODESol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} (hv_cont : Continuous v)
    {x₀ : E} {T : ℝ} (hT : 0 < T) {x : ℝ → E}
    (hx : ODE.IsLocalForwardODESol v Set.univ x₀ T x) :
    ContDiffOn ℝ 1 x (Icc 0 T) := by
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  rw [h1, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)]
  refine ⟨fun t ht ↦ (hx.hasDerivWithinAt ht).differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  refine (hv_cont.comp_continuousOn hx.continuousOn).congr fun t ht ↦ ?_
  exact (hx.hasDerivWithinAt ht).derivWithin ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht)

end BanachODE

/-! ## 2. Local Well-Posedness, `C^1` Regularity, and Continuous Dependence for DGL -/

section DGLWellPosedness

private lemma dglField_closedBall_lip_bound (ε₁ ε₂ ε₃ κ : ℝ) (R : ℝ≥0) :
    ∃ L M : ℝ≥0, LipschitzOnWith L (dglField ε₁ ε₂ ε₃ κ) (closedBall 0 R) ∧
      ∀ u ∈ closedBall (0 : ℓ²(ℤ, ℂ)) R, ‖dglField ε₁ ε₂ ε₃ κ u‖ ≤ M := by
  refine ⟨_, ⟨(|ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 2) * (R : ℝ),
    by positivity⟩, lipschitzOnWith_dglField ε₁ ε₂ ε₃ κ R, fun u hu ↦ ?_⟩
  exact norm_dglField_le_on_closedBall ε₁ ε₂ ε₃ κ R hu

/-- **Local well-posedness and finite-time blow-up alternative for DGL**: for any parameters
`ε₁, ε₂, ε₃, κ : ℝ` and initial state `u₀ ∈ ℓ²(ℤ, ℂ)`, either there exists a unique global forward
solution `u` on `[0, ∞)`, or there exist a finite maximal time `T_max > 0` and a unique maximal
forward solution `u` on `[0, T_max)` (unique on `[0, T_f]` for every `0 ≤ T_f < T_max`) such that
`‖u t‖ → +∞` as `t → T_max⁻`. -/
theorem dgl_local_wellPosedness (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : ℓ²(ℤ, ℂ)) :
    (∃ u : ℝ → ℓ²(ℤ, ℂ), IsGlobalDGLSol ε₁ ε₂ ε₃ κ u₀ u ∧
      ∀ w : ℝ → ℓ²(ℤ, ℂ), IsGlobalDGLSol ε₁ ε₂ ε₃ κ u₀ w → EqOn w u (Ici 0)) ∨
    (∃ T_max > (0 : ℝ), ∃ u : ℝ → ℓ²(ℤ, ℂ),
      ODE.forwardExistenceSet (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ = Ico 0 T_max ∧
      IsDGLSolIco ε₁ ε₂ ε₃ κ u₀ T_max u ∧
      (∀ w : ℝ → ℓ²(ℤ, ℂ), IsDGLSolIco ε₁ ε₂ ε₃ κ u₀ T_max w → EqOn w u (Ico 0 T_max)) ∧
      (∀ T_f : ℝ, 0 ≤ T_f → T_f < T_max → ∀ w : ℝ → ℓ²(ℤ, ℂ),
        IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f w → EqOn w u (Icc 0 T_f)) ∧
      Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_max) atTop) := by
  rcases exists_globalForwardODESol_or_norm_blowup
      (dglField_closedBall_lip_bound ε₁ ε₂ ε₃ κ) u₀ with
    ⟨u, hu, huniq⟩ | ⟨T_max, hT_pos, u, hS_eq, hu_sol, huniq_ico, hblow⟩
  · exact Or.inl ⟨u, isGlobalDGLSol_iff.mpr hu, fun w hw ↦ huniq w (isGlobalDGLSol_iff.mp hw)⟩
  · right
    refine ⟨T_max, hT_pos, u, hS_eq, isDGLSolIco_iff.mpr hu_sol,
      fun w hw ↦ huniq_ico w (isDGLSolIco_iff.mp hw),
      fun T_f hTf0 hTf w hw ↦ ODE.eqOn_Icc_of_locallyLipschitzOn
        (locallyLipschitz_dglField ε₁ ε₂ ε₃ κ) (isDGLSolOn_iff.mp hw)
        (hu_sol.restrict_Icc hTf0 hTf),
      hblow⟩

/-- **`C^1([0, T_f], ℓ²(ℤ, ℂ))` regularity of local DGL solutions**: every local DGL solution on
`[0, T_f]` (`0 < T_f`) is continuously differentiable of class `C^1` on `[0, T_f]`. -/
theorem dgl_contDiffOn_Icc (ε₁ ε₂ ε₃ κ : ℝ) {u₀ : ℓ²(ℤ, ℂ)} {T_f : ℝ} (hTf : 0 < T_f)
    {u : ℝ → ℓ²(ℤ, ℂ)} (hu : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u) :
    ContDiffOn ℝ 1 u (Icc 0 T_f) :=
  contDiffOn_one_Icc_of_isLocalForwardODESol (continuous_dglField ε₁ ε₂ ε₃ κ) hTf
    (isDGLSolOn_iff.mp hu)

/-- **`C^1([0, T_f], ℓ²(ℤ, ℂ))` regularity on compact subintervals of `[0, T_max)`**: any DGL
solution on `[0, T_max)` restricts to a `C^1` curve on `[0, T_f]` for every `0 < T_f < T_max`. -/
theorem dgl_contDiffOn_Icc_of_ico (ε₁ ε₂ ε₃ κ : ℝ) {u₀ : ℓ²(ℤ, ℂ)} {T_max T_f : ℝ}
    (hTf0 : 0 < T_f) (hTf : T_f < T_max) {u : ℝ → ℓ²(ℤ, ℂ)}
    (hu : IsDGLSolIco ε₁ ε₂ ε₃ κ u₀ T_max u) :
    ContDiffOn ℝ 1 u (Icc 0 T_f) :=
  dgl_contDiffOn_Icc ε₁ ε₂ ε₃ κ hTf0
    (isDGLSolOn_iff.mpr ((isDGLSolIco_iff.mp hu).restrict_Icc hTf0.le hTf))

/-- **Continuous dependence on initial data for DGL**: given a DGL solution `u` on `[0, T_f]`
starting at `u₀` and `ε > 0`, there exist `δ > 0` and `L : ℝ≥0` such that every `w₀ ∈ ℓ²(ℤ, ℂ)`
with `dist w₀ u₀ < δ` admits a local DGL solution `w` on `[0, T_f]` satisfying both the pointwise
exponential Grönwall estimate `dist (w t) (u t) ≤ dist w₀ u₀ * exp (L * t)` and uniform closeness
`dist W U < ε` in `C([0, T_f], ℓ²(ℤ, ℂ))`. -/
theorem dgl_continuous_dependence (ε₁ ε₂ ε₃ κ : ℝ) {u₀ : ℓ²(ℤ, ℂ)} {T_f : ℝ}
    {u : ℝ → ℓ²(ℤ, ℂ)} (hu : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ L : ℝ≥0, ∀ w₀ : ℓ²(ℤ, ℂ), dist w₀ u₀ < δ →
      ∃ w : ℝ → ℓ²(ℤ, ℂ), IsDGLSolOn ε₁ ε₂ ε₃ κ w₀ T_f w ∧
        (∀ t ∈ Icc 0 T_f, dist (w t) (u t) ≤ dist w₀ u₀ * Real.exp ((L : ℝ) * t) ∧
          dist (w t) (u t) < ε) ∧
        ∀ (U W : C(Icc 0 T_f, ℓ²(ℤ, ℂ))),
          (∀ t : Icc 0 T_f, U t = u t.1) → (∀ t : Icc 0 T_f, W t = w t.1) → dist W U < ε := by
  have hu' := isDGLSolOn_iff.mp hu
  obtain ⟨δ, hδ, L, hdep⟩ := ODE.exists_isLocalForwardODESol_dist_le_exp isOpen_univ
    (locallyLipschitz_dglField ε₁ ε₂ ε₃ κ) hu' hε
  refine ⟨δ, hδ, L, fun w₀ hw₀ ↦ ?_⟩
  obtain ⟨w, hw, hbound⟩ := hdep w₀ hw₀
  refine ⟨w, isDGLSolOn_iff.mpr hw, hbound, fun U W hU hW ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro t
  rw [hW t, hU t]
  exact (hbound t.1 t.2).2

end DGLWellPosedness

/-! ## 3. Shared Infinite-Sum FTC Helper and DNLS Conservation / Global Well-Posedness -/

section DNLSWellPosedness

private def coordCLM (n : ℤ) : ℓ²(ℤ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u n
      map_add' := fun u v ↦ by rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c u ↦ by rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
    1 (fun u ↦ by rw [one_mul]; exact norm_apply_le_l2 u n)

private lemma coordCLM_apply (n : ℤ) (u : ℓ²(ℤ, ℂ)) : coordCLM n u = u n := rfl

private lemma hasDerivWithinAt_apply_of_l2 {φ : ℝ → ℓ²(ℤ, ℂ)} {φ' : ℓ²(ℤ, ℂ)} {s : Set ℝ}
    {t : ℝ} (hφ : HasDerivWithinAt φ φ' s t) (n : ℤ) :
    HasDerivWithinAt (fun τ ↦ φ τ n) (φ' n) s t :=
  ((coordCLM n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hφ

private lemma hasDerivWithinAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2) (2 * (conj (z t) * z').re) s t := by
  have h1 : HasDerivWithinAt (fun τ ↦ conj (z τ) * z τ) (conj (z t) * z' + conj z' * z t) s t := by
    simpa only [RCLike.inner_apply'] using HasDerivWithinAt.inner ℂ hz hz
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h1
  have hfn : (Complex.reCLM ∘ fun τ ↦ conj (z τ) * z τ) = fun τ ↦ ‖z τ‖ ^ 2 := by
    ext τ
    change (conj (z τ) * z τ).re = ‖z τ‖ ^ 2
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hfn] at h2
  refine h2.congr_deriv ?_
  change (conj (z t) * z' + conj z' * z t).re = 2 * (conj (z t) * z').re
  have hconj : (conj z' * z t).re = (conj (z t) * z').re := by
    rw [← Complex.conj_re (conj z' * z t), map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  rw [Complex.add_re, hconj, two_mul]

private lemma hasDerivWithinAt_norm_sq_l2 {φ : ℝ → ℓ²(ℤ, ℂ)} {φ' : ℓ²(ℤ, ℂ)} {s : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ φ' s t) :
    HasDerivWithinAt (fun τ ↦ ‖φ τ‖ ^ 2) (2 * (⟪φ', φ t⟫_ℂ).re) s t := by
  have h1 := HasDerivWithinAt.inner ℂ hφ hφ
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h1
  have hfn : (Complex.reCLM ∘ fun τ ↦ ⟪φ τ, φ τ⟫_ℂ) = fun τ ↦ ‖φ τ‖ ^ 2 := by
    ext τ
    change (⟪φ τ, φ τ⟫_ℂ).re = ‖φ τ‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hfn] at h2
  refine h2.congr_deriv ?_
  change (⟪φ t, φ'⟫_ℂ + ⟪φ', φ t⟫_ℂ).re = 2 * (⟪φ', φ t⟫_ℂ).re
  have hconj : (⟪φ t, φ'⟫_ℂ).re = (⟪φ', φ t⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [Complex.add_re, hconj, two_mul]

private lemma tendsto_Icc_int_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro S
  refine Filter.eventually_atTop.mpr ⟨S.sup Int.natAbs, fun N hN k hk ↦ Finset.mem_Icc.mpr ?_⟩
  have hk_le : k.natAbs ≤ N := (Finset.le_sup hk).trans hN
  omega

private lemma tendsto_sum_Icc_int {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n) atTop (𝓝 (∑' n : ℤ, f n)) :=
  hf.hasSum.comp tendsto_Icc_int_atTop

private lemma sum_Icc_int_sub_prev {G : Type*} [AddCommGroup G] (a : ℤ → G) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (a n - a (n - 1)) = a N - a (-(N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ)
          (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((N + 1 : ℕ) : ℤ) ∉
        insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    have h1 : (((N + 1 : ℕ) : ℤ) - 1) = (N : ℤ) := by omega
    have h2 : (-((N + 1 : ℕ) : ℤ)) = -(N : ℤ) - 1 := by omega
    rw [h1, h2]
    abel

private lemma continuousOn_sum_Icc {f : ℤ → ℝ → ℝ} {s : Set ℝ} (S : Finset ℤ)
    (hf : ∀ n ∈ S, ContinuousOn (f n) s) :
    ContinuousOn (fun t ↦ ∑ n ∈ S, f n t) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert k S hk ih =>
    have hfn : (fun t ↦ ∑ n ∈ insert k S, f n t) = fun t ↦ f k t + ∑ n ∈ S, f n t := by
      ext t; exact Finset.sum_insert hk
    rw [hfn]
    exact (hf k (Finset.mem_insert_self k S)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma intervalIntegral_finset_sum_Icc {f : ℤ → ℝ → ℝ} {a b : ℝ}
    (S : Finset ℤ) (hint : ∀ n ∈ S, IntervalIntegrable (f n) volume a b) :
    ∑ n ∈ S, ∫ s in a..b, f n s = ∫ s in a..b, ∑ n ∈ S, f n s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    have hint_S : ∀ T : Finset ℤ, (∀ n ∈ T, IntervalIntegrable (f n) volume a b) →
        IntervalIntegrable (fun s ↦ ∑ n ∈ T, f n s) volume a b := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp [intervalIntegrable_const]
      | insert j T hj ihT =>
        intro hT
        have h1 := (hT j (Finset.mem_insert_self j T)).add
          (ihT fun m hm ↦ hT m (Finset.mem_insert_of_mem hm))
        exact ⟨h1.1.congr_fun
            (fun s _ ↦ (Finset.sum_insert (f := fun n ↦ f n s) hj).symm) measurableSet_Ioc,
          h1.2.congr_fun
            (fun s _ ↦ (Finset.sum_insert (f := fun n ↦ f n s) hj).symm) measurableSet_Ioc⟩
    have hadd := (intervalIntegral.integral_add (hint k (Finset.mem_insert_self k S))
      (hint_S S fun m hm ↦ hint m (Finset.mem_insert_of_mem hm))).symm
    rw [Finset.sum_insert hk, ih (fun m hm ↦ hint m (Finset.mem_insert_of_mem hm))]
    refine hadd.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    rw [Finset.sum_insert hk]

/-- Finite-sum FTC + Dominated Convergence helper on `[0, t]` (`0 ≤ t`). -/
private lemma tsum_sub_eq_intervalIntegral_of_hasDerivWithinAt
    (f f' : ℤ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hf_deriv : ∀ (n : ℤ) (s : ℝ), s ∈ Icc 0 t → HasDerivWithinAt (f n) (f' n s) (Icc 0 t) s)
    (hf'_cont : ∀ n : ℤ, ContinuousOn (f' n) (Icc 0 t))
    (hsum_t : Summable (fun n : ℤ ↦ f n t)) (hsum_0 : Summable (fun n : ℤ ↦ f n 0))
    {g : ℝ → ℝ} (hg_sum : ∀ s ∈ Icc 0 t, HasSum (fun n : ℤ ↦ f' n s) (g s))
    {B : ℝ} (hB : ∀ (N : ℕ) (s : ℝ), s ∈ Icc 0 t →
      ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f' n s‖ ≤ B) :
    (∑' n : ℤ, f n t) - (∑' n : ℤ, f n 0) = ∫ s in (0 : ℝ)..t, g s := by
  have hftc_fin : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n t) -
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n 0) =
      ∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f' n s := fun N ↦ by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        f n t - f n 0 = ∫ s in (0 : ℝ)..t, f' n s := fun n _ ↦ by
      refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by rw [uIcc_of_le ht]; exact fun s hs ↦ (hf_deriv n s hs).continuousWithinAt)
        (fun s hs ↦ ?_)
        (((hf'_cont n).mono (by rw [uIcc_of_le ht])).intervalIntegrable)).symm
      rw [min_eq_left ht, max_eq_right ht] at hs
      exact ((hf_deriv n s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
    rw [Finset.sum_congr rfl hterm, intervalIntegral_finset_sum_Icc]
    intro n _
    exact ((hf'_cont n).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n t) -
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n 0))
      atTop (𝓝 ((∑' n : ℤ, f n t) - ∑' n : ℤ, f n 0)) :=
    (tendsto_sum_Icc_int hsum_t).sub (tendsto_sum_Icc_int hsum_0)
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦ ∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f' n s)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, g s)) := by
    simp_rw [intervalIntegral.integral_of_le ht]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun N ↦ ((continuousOn_sum_Icc _ fun n _ ↦ hf'_cont n).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun N ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hB N s ⟨hs.1.le, hs.2⟩)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        (hg_sum s ⟨hs.1.le, hs.2⟩).comp tendsto_Icc_int_atTop)
  exact tendsto_nhds_unique (by simpa only [hftc_fin] using hlim_lhs) hlim_rhs

private lemma re_inner_dnlsField_self (κ : ℝ) (u : ℓ²(ℤ, ℂ)) :
    (⟪dnlsField κ u, u⟫_ℂ).re = 0 := by
  rw [dnlsField_def, inner_sub_left, inner_smul_left, inner_smul_left]
  have h1 : conj I * ⟪discreteLaplacian u, u⟫_ℂ =
      I * ((‖shiftLeftCLM u - u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_discreteLaplacian_self_eq, Complex.conj_I]
    ring
  have hcubic : ⟪cubicNonlin u, u⟫_ℂ = ((∑' n : ℤ, ‖u n‖ ^ 4 : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [cubicNonlin_apply, RCLike.inner_apply', map_mul, Complex.conj_ofReal, mul_assoc,
      mul_comm (conj (u n)), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    congr 1
    ring
  have h2 : conj (I * (κ : ℂ)) * ⟪cubicNonlin u, u⟫_ℂ =
      -(I * ((κ * ∑' n : ℤ, ‖u n‖ ^ 4 : ℝ) : ℂ)) := by
    rw [hcubic, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [h1, h2, Complex.sub_re, Complex.neg_re, Complex.I_mul_re, Complex.I_mul_re,
    Complex.ofReal_im, Complex.ofReal_im]
  ring

/-- **Conservation of DNLS power on `[0, T]`**: along any local DNLS solution `φ` on `[0, T]`
starting at `φ₀`, `‖φ t‖ ^ 2 = ‖φ₀‖ ^ 2` for all `t ∈ [0, T]`. -/
theorem dnls_norm_sq_const (κ : ℝ) {φ₀ : ℓ²(ℤ, ℂ)} {T : ℝ} {φ : ℝ → ℓ²(ℤ, ℂ)}
    (hφ : ODE.IsLocalForwardODESol (dnlsField κ) Set.univ φ₀ T φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖φ t‖ ^ 2 = ‖φ₀‖ ^ 2 := by
  rcases hφ.nonneg.eq_or_lt with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [hφ.apply_zero]
  · have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ ‖φ τ‖ ^ 2) 0 (Icc 0 T) s := fun s hs ↦ by
      simpa only [re_inner_dnlsField_self, mul_zero] using
        hasDerivWithinAt_norm_sq_l2 (hφ.hasDerivWithinAt hs)
    have hc := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hd s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd s hs).hasFDerivWithinAt.fderivWithin
          ((uniqueDiffOn_Icc hT_pos).uniqueDiffWithinAt hs)]
        simp)
      ht ⟨le_rfl, hT_pos.le⟩
    rwa [hφ.apply_zero] at hc

private lemma discreteLaplacian_symm (u v : ℓ²(ℤ, ℂ)) :
    ⟪discreteLaplacian u, v⟫_ℂ = ⟪u, discreteLaplacian v⟫_ℂ := by
  have hswap : ⟪shiftRightCLM u, v⟫_ℂ = ⟪u, shiftLeftCLM v⟫_ℂ := by
    have h := congrArg conj (inner_shiftLeftCLM_eq_shiftRightCLM v u)
    simpa only [inner_conj_symm] using h.symm
  rw [discreteLaplacian_def]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
    inner_add_left, inner_sub_left, inner_smul_left, inner_add_right, inner_sub_right,
    inner_smul_right, Complex.conj_ofNat, inner_shiftLeftCLM_eq_shiftRightCLM, hswap]
  ring

private lemma dnlsHamiltonian_eq_split (κ : ℝ) (u : ℓ²(ℤ, ℂ)) :
    dnlsHamiltonian κ u =
      ‖shiftLeftCLM u - u‖ ^ 2 + (κ / 2) * ∑' n : ℤ, ‖u n‖ ^ 4 := by
  rw [dnlsHamiltonian_def]
  have hkin : Summable (fun n : ℤ ↦ ‖u (n + 1) - u n‖ ^ 2) := by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa using (lp.memℓp (shiftLeftCLM u - u)).summable h2
  have hpot : Summable (fun n : ℤ ↦ (κ / 2) * ‖u n‖ ^ 4) :=
    (tsum_norm_pow_four_le u).1.mul_left (κ / 2)
  rw [hkin.tsum_add hpot, tsum_mul_left]
  congr 1
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 (shiftLeftCLM u - u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, lp.coeFn_sub, Pi.sub_apply,
    shiftLeftCLM_apply] using h.symm

/-- **Conservation of the DNLS Hamiltonian on `[0, T]`**: along any local DNLS solution `φ` on
`[0, T]` starting at `φ₀`, `dnlsHamiltonian κ (φ t) = dnlsHamiltonian κ φ₀` for all `t ∈ [0, T]`. -/
theorem dnls_hamiltonian_const (κ : ℝ) {φ₀ : ℓ²(ℤ, ℂ)} {T : ℝ} {φ : ℝ → ℓ²(ℤ, ℂ)}
    (hφ : ODE.IsLocalForwardODESol (dnlsField κ) Set.univ φ₀ T φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dnlsHamiltonian κ (φ t) = dnlsHamiltonian κ φ₀ := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [hφ.apply_zero]
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hkin_eq : ∀ s : ℝ, ‖shiftLeftCLM (φ s) - φ s‖ ^ 2 = -(⟪discreteLaplacian (φ s), φ s⟫_ℂ).re :=
    fun s ↦ by rw [re_inner_discreteLaplacian_self]; ring
  have hkin_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun τ ↦ ‖shiftLeftCLM (φ τ) - φ τ‖ ^ 2)
        (-2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re) (Icc 0 t) s := fun s hs ↦ by
    have hdφ := (hφ.hasDerivWithinAt (hsub_t hs)).mono hsub_t
    have hLφ : HasDerivWithinAt (fun τ ↦ discreteLaplacian (φ τ))
        (discreteLaplacian (dnlsField κ (φ s))) (Icc 0 t) s :=
      (discreteLaplacian.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s hdφ
    have hneg := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
      (HasDerivWithinAt.inner ℂ hLφ hdφ)).neg
    have hfn : (-⇑Complex.reCLM ∘ fun τ ↦ ⟪discreteLaplacian (φ τ), φ τ⟫_ℂ) =
        fun τ ↦ ‖shiftLeftCLM (φ τ) - φ τ‖ ^ 2 := by
      ext τ; change -(⟪discreteLaplacian (φ τ), φ τ⟫_ℂ).re = _; rw [hkin_eq]
    rw [hfn] at hneg
    refine hneg.congr_deriv ?_
    change -((⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ +
      ⟪discreteLaplacian (dnlsField κ (φ s)), φ s⟫_ℂ).re) =
      -2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re
    rw [discreteLaplacian_symm (dnlsField κ (φ s)) (φ s), ← inner_conj_symm,
      Complex.add_re, Complex.conj_re]
    ring
  have hkin_cont : ContinuousOn (fun s ↦ -2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re)
      (Icc 0 t) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((discreteLaplacian.continuous.comp_continuousOn (hφ.continuousOn.mono hsub_t)).inner
        ((continuous_dnlsField κ).comp_continuousOn (hφ.continuousOn.mono hsub_t))))
  have hkin_ftc : ‖shiftLeftCLM (φ t) - φ t‖ ^ 2 - ‖shiftLeftCLM (φ 0) - φ 0‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, (-2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by rw [uIcc_of_le ht.1]; exact fun s hs ↦ (hkin_deriv s hs).continuousWithinAt)
      (fun s hs ↦ ?_)
      ((hkin_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable)).symm
    rw [min_eq_left ht.1, max_eq_right ht.1] at hs
    exact ((hkin_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  let R : ℝ := ‖φ₀‖
  have hR0 : 0 ≤ R := norm_nonneg _
  have hR_norm : ∀ s ∈ Icc 0 t, ‖φ s‖ ≤ R := fun s hs ↦ by
    have hsq : ‖φ s‖ ^ 2 = R ^ 2 := dnls_norm_sq_const κ hφ (hsub_t hs)
    exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2
  let M : ℝ := (4 + 3 * |κ| * R ^ 2) * R
  have hM_norm : ∀ s ∈ Icc 0 t, ‖dnlsField κ (φ s)‖ ≤ M := fun s hs ↦ by
    have hd0 : dnlsField κ 0 = 0 := by ext n; simp
    have hlip := (lipschitzOnWith_dnlsField κ ⟨R, hR0⟩).dist_le_mul
      (φ s) (mem_closedBall_zero_iff.mpr (hR_norm s hs))
      0 (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hR0))
    rw [dist_eq_norm, dist_eq_norm, hd0, sub_zero, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (hR_norm s hs) (NNReal.coe_nonneg _))
  let g : ℤ → ℝ → ℝ := fun n s ↦ ‖φ s n‖ ^ 4
  let g' : ℤ → ℝ → ℝ := fun n s ↦ 4 * (conj (cubicNonlin (φ s) n) * dnlsField κ (φ s) n).re
  have hpot_ftc : (∑' n : ℤ, ‖φ t n‖ ^ 4) - (∑' n : ℤ, ‖φ 0 n‖ ^ 4) =
      ∫ s in (0 : ℝ)..t, 4 * (⟪cubicNonlin (φ s), dnlsField κ (φ s)⟫_ℂ).re := by
    refine tsum_sub_eq_intervalIntegral_of_hasDerivWithinAt g g' ht.1
      (fun n s hs ↦ ?_) (fun n ↦ ?_)
      (tsum_norm_pow_four_le (φ t)).1 (tsum_norm_pow_four_le (φ 0)).1
      (fun s _ ↦ ?_) (B := 4 * R ^ 3 * M) (fun N s hs ↦ ?_)
    · have hnsq := hasDerivWithinAt_norm_sq_complex
        (hasDerivWithinAt_apply_of_l2 ((hφ.hasDerivWithinAt (hsub_t hs)).mono hsub_t) n)
      refine ((hnsq.pow 2).congr (fun τ _ ↦ by rw [Pi.pow_apply]; dsimp only [g]; ring)
        (by rw [Pi.pow_apply]; dsimp only [g]; ring)).congr_deriv ?_
      dsimp only [g']
      rw [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, cubicNonlin_apply, map_mul,
        Complex.conj_ofReal, mul_assoc (↑(‖φ s n‖ ^ 2) : ℂ), Complex.re_ofReal_mul]
      ring
    · have hφc := hφ.continuousOn.mono hsub_t
      have hv_n := ((coordCLM n).continuous.comp (continuous_dnlsField κ)).comp_continuousOn hφc
      have hφ_n := (coordCLM n).continuous.comp_continuousOn hφc
      have hc_n : ContinuousOn (fun s ↦ conj (cubicNonlin (φ s) n)) (Icc 0 t) := by
        have hfn : (fun s ↦ conj (cubicNonlin (φ s) n)) =
            fun s ↦ ((‖φ s n‖ ^ 2 : ℝ) : ℂ) * conj (φ s n) := by
          ext s; rw [cubicNonlin_apply, map_mul, Complex.conj_ofReal]
        rw [hfn]
        exact (Complex.continuous_ofReal.comp_continuousOn (hφ_n.norm.pow 2)).mul
          (Complex.conjCLE.continuous.comp_continuousOn hφ_n)
      exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hc_n.mul hv_n))
    · refine ((Complex.reCLM.hasSum (lp.hasSum_inner (cubicNonlin (φ s))
        (dnlsField κ (φ s)))).mul_left 4).congr_fun fun n ↦ ?_
      dsimp only [g', Complex.reCLM_apply]
      rw [RCLike.inner_apply']
    · rw [Real.norm_eq_abs]
      calc |∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g' n s|
        _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), |g' n s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              4 * R ^ 2 * (‖φ s n‖ * ‖dnlsField κ (φ s) n‖) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            change |4 * (conj (cubicNonlin (φ s) n) * dnlsField κ (φ s) n).re| ≤ _
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            have hre := Complex.abs_re_le_norm (conj (cubicNonlin (φ s) n) * dnlsField κ (φ s) n)
            rw [norm_mul, Complex.norm_conj, cubicNonlin_apply, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sq_nonneg _), mul_assoc] at hre
            have hφn : ‖φ s n‖ ^ 2 ≤ R ^ 2 := by
              gcongr; exact (norm_apply_le_l2 (φ s) n).trans (hR_norm s hs)
            have hmul : ‖φ s n‖ ^ 2 * (‖φ s n‖ * ‖dnlsField κ (φ s) n‖) ≤
                R ^ 2 * (‖φ s n‖ * ‖dnlsField κ (φ s) n‖) :=
              mul_le_mul_of_nonneg_right hφn (by positivity)
            rw [cubicNonlin_apply]
            linarith
        _ ≤ 4 * R ^ 2 * ∑' n : ℤ, ‖φ s n‖ * ‖dnlsField κ (φ s) n‖ := by
            rw [← Finset.mul_sum]
            gcongr
            refine Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) ?_
            simpa using lp.summable_mul (p := 2) (q := 2)
              (by rw [Real.holderConjugate_iff]; norm_num) (φ s) (dnlsField κ (φ s))
        _ ≤ 4 * R ^ 2 * (‖φ s‖ * ‖dnlsField κ (φ s)‖) := by
            gcongr
            have hhol := (lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
              (by rw [Real.holderConjugate_iff]; norm_num) (φ s) (dnlsField κ (φ s))).2
            simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.sqrt_sq (norm_nonneg _),
              lp.norm_toNorm] using hhol
        _ ≤ 4 * R ^ 2 * (R * M) := by
            gcongr
            · exact hR_norm s hs
            · exact hM_norm s hs
        _ = 4 * R ^ 3 * M := by ring
  have hint_zero : ∫ s in (0 : ℝ)..t,
      ((-2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re) +
        (κ / 2) * (4 * (⟪cubicNonlin (φ s), dnlsField κ (φ s)⟫_ℂ).re)) = 0 := by
    have hpt : EqOn (fun s ↦
        (-2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re) +
          (κ / 2) * (4 * (⟪cubicNonlin (φ s), dnlsField κ (φ s)⟫_ℂ).re))
        (fun _ ↦ 0) (uIcc 0 t) := fun s _ ↦ by
      set w : ℓ²(ℤ, ℂ) := discreteLaplacian (φ s) - (κ : ℂ) • cubicNonlin (φ s)
      have hdnls : dnlsField κ (φ s) = I • w := by
        rw [dnlsField_def]; dsimp only [w]; rw [smul_sub, smul_smul]
      have hw_inner : (⟪w, dnlsField κ (φ s)⟫_ℂ).re = 0 := by
        rw [hdnls, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.I_mul_re, sq,
          Complex.mul_im]
        simp only [Complex.coe_algebraMap, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
          neg_zero]
      have hlin : (⟪w, dnlsField κ (φ s)⟫_ℂ).re =
          (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re -
            κ * (⟪cubicNonlin (φ s), dnlsField κ (φ s)⟫_ℂ).re := by
        dsimp only [w]
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
          Complex.re_ofReal_mul]
      linarith
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_zero]
  have hint1 : IntervalIntegrable
      (fun s ↦ -2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re) volume 0 t :=
    (hkin_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun s ↦ (κ / 2) * (4 * (⟪cubicNonlin (φ s), dnlsField κ (φ s)⟫_ℂ).re)) volume 0 t := by
    have hφc := hφ.continuousOn.mono hsub_t
    have hcub : ContinuousOn (fun s ↦ cubicNonlin (φ s)) (Icc 0 t) :=
      (lipschitzOnWith_cubicNonlin ⟨R, hR0⟩).continuousOn.comp hφc
        fun s hs ↦ mem_closedBall_zero_iff.mpr (hR_norm s hs)
    have hcont2 : ContinuousOn
        (fun s ↦ (κ / 2) * (4 * (⟪cubicNonlin (φ s), dnlsField κ (φ s)⟫_ℂ).re)) (Icc 0 t) :=
      continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (hcub.inner ((continuous_dnlsField κ).comp_continuousOn hφc))))
    exact (hcont2.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hdiff : dnlsHamiltonian κ (φ t) - dnlsHamiltonian κ (φ 0) = 0 := by
    rw [dnlsHamiltonian_eq_split, dnlsHamiltonian_eq_split]
    calc (‖shiftLeftCLM (φ t) - φ t‖ ^ 2 + (κ / 2) * ∑' n : ℤ, ‖φ t n‖ ^ 4) -
          (‖shiftLeftCLM (φ 0) - φ 0‖ ^ 2 + (κ / 2) * ∑' n : ℤ, ‖φ 0 n‖ ^ 4)
      _ = (‖shiftLeftCLM (φ t) - φ t‖ ^ 2 - ‖shiftLeftCLM (φ 0) - φ 0‖ ^ 2) +
            (κ / 2) * ((∑' n : ℤ, ‖φ t n‖ ^ 4) - ∑' n : ℤ, ‖φ 0 n‖ ^ 4) := by ring
      _ = (∫ s in (0 : ℝ)..t, (-2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re)) +
            ∫ s in (0 : ℝ)..t, (κ / 2) * (4 * (⟪cubicNonlin (φ s), dnlsField κ (φ s)⟫_ℂ).re) := by
          rw [hkin_ftc, hpot_ftc, ← intervalIntegral.integral_const_mul]
      _ = ∫ s in (0 : ℝ)..t,
            ((-2 * (⟪discreteLaplacian (φ s), dnlsField κ (φ s)⟫_ℂ).re) +
              (κ / 2) * (4 * (⟪cubicNonlin (φ s), dnlsField κ (φ s)⟫_ℂ).re)) :=
          (intervalIntegral.integral_add hint1 hint2).symm
      _ = 0 := hint_zero
  rw [← hφ.apply_zero]
  linarith

/-- **Global well-posedness and conservation laws for DNLS**: for every `κ ∈ ℝ` and arbitrary
initial condition `φ₀ ∈ ℓ²(ℤ, ℂ)`, there exists a unique global forward solution `φ` on `[0, ∞)` of
the scaled DNLS system. Moreover, `φ ∈ C^1([0, T], ℓ²(ℤ, ℂ))` for every `T > 0`, and both the
`ℓ²` power `‖φ t‖ ^ 2 = ‖φ₀‖ ^ 2` and the Hamiltonian
`dnlsHamiltonian κ (φ t) = dnlsHamiltonian κ φ₀` are conserved for all `t ≥ 0`. -/
theorem dnls_global_wellPosedness (κ : ℝ) (φ₀ : ℓ²(ℤ, ℂ)) :
    ∃ φ : ℝ → ℓ²(ℤ, ℂ),
      IsGlobalDNLSSol κ φ₀ φ ∧
      (∀ w : ℝ → ℓ²(ℤ, ℂ), IsGlobalDNLSSol κ φ₀ w → EqOn w φ (Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), ‖φ t‖ ^ 2 = ‖φ₀‖ ^ 2) ∧
      (∀ t ≥ (0 : ℝ), dnlsHamiltonian κ (φ t) = dnlsHamiltonian κ φ₀) ∧
      (∀ T > (0 : ℝ), ContDiffOn ℝ 1 φ (Icc 0 T)) := by
  have hv_lip : ∀ R : ℝ≥0, ∃ L M : ℝ≥0,
      LipschitzOnWith L (dnlsField κ) (closedBall 0 R) ∧
        ∀ u ∈ closedBall (0 : ℓ²(ℤ, ℂ)) R, ‖dnlsField κ u‖ ≤ M := fun R ↦ by
    obtain ⟨L, M, hL, hM⟩ := dglField_closedBall_lip_bound 0 0 0 κ R
    rw [dglField_zero_eq_dnlsField] at hL hM
    exact ⟨L, M, hL, hM⟩
  have hbound : ∀ T ≥ (0 : ℝ), ∀ φ : ℝ → ℓ²(ℤ, ℂ),
      ODE.IsLocalForwardODESol (dnlsField κ) Set.univ φ₀ T φ →
        ∀ t ∈ Icc 0 T, ‖φ t‖ ≤ ‖φ₀‖ := fun T _ φ hφ t ht ↦ by
    have hsq := dnls_norm_sq_const κ hφ ht
    exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_globalForwardODESol_of_norm_bound hv_lip hbound
  refine ⟨φ, isGlobalDNLSSol_iff.mpr hφ, fun w hw ↦ huniq w (isGlobalDNLSSol_iff.mp hw),
    fun t ht ↦ dnls_norm_sq_const κ (hφ.restrict_Icc ht) ⟨ht, le_rfl⟩,
    fun t ht ↦ dnls_hamiltonian_const κ (hφ.restrict_Icc ht) ⟨ht, le_rfl⟩,
    fun T hT ↦ contDiffOn_one_Icc_of_isLocalForwardODESol (continuous_dnlsField κ) hT
      (hφ.restrict_Icc hT.le)⟩

end DNLSWellPosedness

/-! ## 4. Ablowitz–Ladik Conservation Laws and Global Well-Posedness -/

section ALWellPosedness

private lemma alField_closedBall_lip_bound (κ : ℝ) (R : ℝ≥0) :
    ∃ L M : ℝ≥0, LipschitzOnWith L (alField κ) (closedBall 0 R) ∧
      ∀ ψ ∈ closedBall (0 : ℓ²(ℤ, ℂ)) R, ‖alField κ ψ‖ ≤ M :=
  ⟨_, ⟨(4 + 2 * |κ| * (R : ℝ) ^ 2) * (R : ℝ), by positivity⟩,
    lipschitzOnWith_alField κ R, fun ψ hψ ↦ norm_alField_le_on_closedBall κ R hψ⟩

private lemma summable_log_one_sub_mul_norm_sq (κ : ℝ) (u : ℓ²(ℤ, ℂ))
    (hpos : ∀ n : ℤ, 0 < 1 - κ * ‖u n‖ ^ 2) :
    Summable (fun n : ℤ ↦ Real.log (1 - κ * ‖u n‖ ^ 2)) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_sq : Summable (fun n : ℤ ↦ ‖u n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (lp.memℓp u).summable h2
  refine Summable.of_norm_bounded_eventually (hsum_sq.mul_left (2 * |κ|)) ?_
  have hev : ∀ᶠ n : ℤ in cofinite, |κ| * ‖u n‖ ^ 2 < 1 / 2 :=
    (hsum_sq.const_smul |κ|).tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num))
  refine hev.mono fun n hn ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have habs_le : |κ * ‖u n‖ ^ 2| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u n‖)]; exact hn.le
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs_le
  have h1pos : 0 < 1 - κ * ‖u n‖ ^ 2 := hpos n
  have hupper : Real.log (1 - κ * ‖u n‖ ^ 2) ≤ 2 * |κ| * ‖u n‖ ^ 2 := by
    calc Real.log (1 - κ * ‖u n‖ ^ 2)
      _ ≤ (1 - κ * ‖u n‖ ^ 2) - 1 := Real.log_le_sub_one_of_pos h1pos
      _ = -(κ * ‖u n‖ ^ 2) := by ring
      _ ≤ |κ * ‖u n‖ ^ 2| := neg_le_abs _
      _ = |κ| * ‖u n‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u n‖)]
      _ ≤ 2 * |κ| * ‖u n‖ ^ 2 := by nlinarith [abs_nonneg κ, sq_nonneg ‖u n‖]
  have hlower : -(2 * |κ| * ‖u n‖ ^ 2) ≤ Real.log (1 - κ * ‖u n‖ ^ 2) := by
    have hinv_le : (1 - κ * ‖u n‖ ^ 2)⁻¹ - 1 ≤ 2 * |κ| * ‖u n‖ ^ 2 := by
      have heq : (1 - κ * ‖u n‖ ^ 2)⁻¹ - 1 = (κ * ‖u n‖ ^ 2) / (1 - κ * ‖u n‖ ^ 2) := by
        field_simp [h1pos.ne']; ring
      rw [heq]
      calc (κ * ‖u n‖ ^ 2) / (1 - κ * ‖u n‖ ^ 2)
        _ ≤ |κ * ‖u n‖ ^ 2| / (1 - κ * ‖u n‖ ^ 2) :=
            div_le_div_of_nonneg_right (le_abs_self _) h1pos.le
        _ ≤ |κ * ‖u n‖ ^ 2| / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
        _ = 2 * |κ| * ‖u n‖ ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u n‖)]; ring
    have hlog_inv : -Real.log (1 - κ * ‖u n‖ ^ 2) ≤ 2 * |κ| * ‖u n‖ ^ 2 := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h1pos)).trans hinv_le
    linarith
  exact ⟨hlower, hupper⟩

private lemma re_conj_mul_alField_eq (κ : ℝ) (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    (conj (u n) * alField κ u n).re =
      -(1 - κ * ‖u n‖ ^ 2) * (conj (u n) * (u (n + 1) + u (n - 1))).im := by
  rw [alField_apply]
  have hnorm : conj (u n) * u n = ((‖u n‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have halg : conj (u n) *
      (I * (u (n + 1) - 2 * u n + u (n - 1)) -
        I * (κ : ℂ) * ((u (n + 1) + u (n - 1)) * ((‖u n‖ ^ 2 : ℝ) : ℂ))) =
      I * (((1 - κ * ‖u n‖ ^ 2 : ℝ) : ℂ) * (conj (u n) * (u (n + 1) + u (n - 1)))) -
        I * ((2 * ‖u n‖ ^ 2 : ℝ) : ℂ) := by
    calc conj (u n) *
          (I * (u (n + 1) - 2 * u n + u (n - 1)) -
            I * (κ : ℂ) * ((u (n + 1) + u (n - 1)) * ((‖u n‖ ^ 2 : ℝ) : ℂ)))
      _ = I * ((1 - (κ : ℂ) * ((‖u n‖ ^ 2 : ℝ) : ℂ)) * (conj (u n) * (u (n + 1) + u (n - 1)))) -
            2 * I * (conj (u n) * u n) := by ring
      _ = I * (((1 - κ * ‖u n‖ ^ 2 : ℝ) : ℂ) * (conj (u n) * (u (n + 1) + u (n - 1)))) -
            I * ((2 * ‖u n‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm]; push_cast; ring
  rw [halg, Complex.sub_re, Complex.I_mul_re, Complex.I_mul_re, Complex.ofReal_im,
    Complex.im_ofReal_mul]
  ring

private lemma im_conj_mul_adj_eq_sub (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    (conj (u n) * (u (n + 1) + u (n - 1))).im =
      (conj (u n) * u (n + 1)).im - (conj (u (n - 1)) * u ((n - 1) + 1)).im := by
  rw [mul_add, Complex.add_im, sub_add_cancel]
  congr 1
  have hconj := Complex.conj_im (conj (u n) * u (n - 1))
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (u n)] at hconj
  linarith

private lemma tendsto_atTop_cofinite_of_injective {idx : ℕ → ℤ} (hinj : Function.Injective idx) :
    Tendsto idx atTop cofinite := by
  rw [Filter.tendsto_def]
  intro s hs
  have hfin : (idx ⁻¹' sᶜ).Finite := (Filter.mem_cofinite.mp hs).preimage hinj.injOn
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine Filter.eventually_atTop.mpr ⟨B + 1, fun N hN ↦ ?_⟩
  by_contra hnot
  have hle : N ≤ B := hB hnot
  omega

/-- **Conservation of the modified AL power on `[0, T]`**: along any local AL solution `ψ` on
`[0, T]` starting at `ψ₀` for which `1 - κ * ‖ψ s n‖ ^ 2 > 0` for all `s ∈ [0, T]` and `n : ℤ`,
`alModPower κ (ψ t) = alModPower κ ψ₀` for all `t ∈ [0, T]`. -/
theorem alModPower_const_of_sol (κ : ℝ) {ψ₀ : ℓ²(ℤ, ℂ)} {T : ℝ} {ψ : ℝ → ℓ²(ℤ, ℂ)}
    (hψ : ODE.IsLocalForwardODESol (alField κ) Set.univ ψ₀ T ψ)
    (hpos : ∀ s ∈ Icc 0 T, ∀ n : ℤ, 0 < 1 - κ * ‖ψ s n‖ ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    alModPower κ (ψ t) = alModPower κ ψ₀ := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [hψ.apply_zero]
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let a : ℝ → ℤ → ℝ := fun s n ↦ (conj (ψ s n) * ψ s (n + 1)).im
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    (hψ.continuousOn.mono hsub_t)).isBounded.subset_closedBall 0
  let R : ℝ := max C 0
  have hR_norm : ∀ s ∈ Icc 0 t, ‖ψ s‖ ≤ R := fun s hs ↦ by
    have hm := hC ⟨s, hs, rfl⟩
    rw [mem_closedBall_zero_iff] at hm
    exact hm.trans (le_max_left C 0)
  have ha_bound : ∀ (s : ℝ) (k : ℤ), s ∈ Icc 0 t → |a s k| ≤ R ^ 2 := fun s k hs ↦ by
    dsimp only [a]
    calc |(conj (ψ s k) * ψ s (k + 1)).im|
      _ ≤ ‖conj (ψ s k) * ψ s (k + 1)‖ := Complex.abs_im_le_norm _
      _ = ‖ψ s k‖ * ‖ψ s (k + 1)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ R * R := by
          gcongr
          · exact (norm_apply_le_l2 (ψ s) k).trans (hR_norm s hs)
          · exact (norm_apply_le_l2 (ψ s) (k + 1)).trans (hR_norm s hs)
      _ = R ^ 2 := by ring
  have ha_tendsto : ∀ s ∈ Icc 0 t,
      Tendsto (fun N : ℕ ↦ 2 * κ * (a s N - a s (-(N : ℤ) - 1))) atTop (𝓝 0) := fun s hs ↦ by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum_sq : Summable (fun k : ℤ ↦ ‖ψ s k‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (lp.memℓp (ψ s)).summable h2
    have hzero_cof : Tendsto (fun k : ℤ ↦ ‖ψ s k‖) cofinite (𝓝 0) := by
      have hsq0 := hsum_sq.tendsto_cofinite_zero
      rw [Metric.tendsto_nhds] at hsq0 ⊢
      intro ε hε
      filter_upwards [hsq0 (ε ^ 2) (sq_pos_of_pos hε)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      nlinarith [norm_nonneg (ψ s k)]
    have hpos_cof : Tendsto (fun N : ℕ ↦ (N : ℤ)) atTop cofinite :=
      tendsto_atTop_cofinite_of_injective Nat.cast_injective
    have hneg_cof : Tendsto (fun N : ℕ ↦ -(N : ℤ) - 1) atTop cofinite :=
      tendsto_atTop_cofinite_of_injective fun m n h ↦ by omega
    have ha_lim : ∀ (idx : ℕ → ℤ), Tendsto idx atTop cofinite →
        Tendsto (fun N : ℕ ↦ a s (idx N)) atTop (𝓝 0) := fun idx hidx ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (by simpa only [zero_mul] using (hzero_cof.comp hidx).mul_const R)
      dsimp only [a]
      rw [Real.norm_eq_abs]
      calc |(conj (ψ s (idx N)) * ψ s (idx N + 1)).im|
        _ ≤ ‖conj (ψ s (idx N)) * ψ s (idx N + 1)‖ := Complex.abs_im_le_norm _
        _ = ‖ψ s (idx N)‖ * ‖ψ s (idx N + 1)‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ ‖ψ s (idx N)‖ * R := mul_le_mul_of_nonneg_left
            ((norm_apply_le_l2 (ψ s) (idx N + 1)).trans (hR_norm s hs)) (norm_nonneg _)
    simpa only [sub_self, mul_zero] using
      ((ha_lim _ hpos_cof).sub (ha_lim _ hneg_cof)).const_mul (2 * κ)
  have hlog_ftc :
      (∑' n : ℤ, Real.log (1 - κ * ‖ψ t n‖ ^ 2)) -
        (∑' n : ℤ, Real.log (1 - κ * ‖ψ 0 n‖ ^ 2)) =
      ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
    refine tsum_sub_eq_intervalIntegral_of_hasDerivWithinAt
      (fun n s ↦ Real.log (1 - κ * ‖ψ s n‖ ^ 2))
      (fun n s ↦ 2 * κ * (a s n - a s (n - 1))) ht.1
      (fun n s hs ↦ ?_) (fun n ↦ ?_)
      (summable_log_one_sub_mul_norm_sq κ (ψ t) (hpos t ht))
      (summable_log_one_sub_mul_norm_sq κ (ψ 0) (hpos 0 ⟨le_rfl, hψ.nonneg⟩))
      (g := fun _ ↦ 0) (fun s hs ↦ ?_) (B := 4 * |κ| * R ^ 2) (fun N s hs ↦ ?_)
    · have hnsq := hasDerivWithinAt_norm_sq_complex
        (hasDerivWithinAt_apply_of_l2 ((hψ.hasDerivWithinAt (hsub_t hs)).mono hsub_t) n)
      have hne : 1 - κ * ‖ψ s n‖ ^ 2 ≠ 0 := (hpos s (hsub_t hs) n).ne'
      refine ((hnsq.const_mul κ).const_sub 1 |>.log hne).congr_deriv ?_
      have hre := re_conj_mul_alField_eq κ (ψ s) n
      have him := im_conj_mul_adj_eq_sub (ψ s) n
      change -(κ * (2 * (conj (ψ s n) * alField κ (ψ s) n).re)) / (1 - κ * ‖ψ s n‖ ^ 2) =
        2 * κ * ((conj (ψ s n) * ψ s (n + 1)).im - (conj (ψ s (n - 1)) * ψ s ((n - 1) + 1)).im)
      rw [hre, him]
      field_simp [hne]
    · have hψc := hψ.continuousOn.mono hsub_t
      have hterm : ∀ k : ℤ, ContinuousOn (fun s ↦ (conj (ψ s k) * ψ s (k + 1)).im) (Icc 0 t) :=
        fun k ↦ Complex.continuous_im.comp_continuousOn
          ((Complex.conjCLE.continuous.comp_continuousOn
            ((coordCLM k).continuous.comp_continuousOn hψc)).mul
            ((coordCLM (k + 1)).continuous.comp_continuousOn hψc))
      exact continuousOn_const.mul ((hterm n).sub (hterm (n - 1)))
    · have hsum_a : Summable (fun k : ℤ ↦ a s k) := by
        refine Summable.of_norm_bounded
          (lp.summable_mul (p := 2) (q := 2) (by rw [Real.holderConjugate_iff]; norm_num)
            (ψ s) (shiftLeftCLM (ψ s))) fun k ↦ ?_
        dsimp only [a]
        rw [Real.norm_eq_abs, shiftLeftCLM_apply]
        calc |(conj (ψ s k) * ψ s (k + 1)).im|
          _ ≤ ‖conj (ψ s k) * ψ s (k + 1)‖ := Complex.abs_im_le_norm _
          _ = ‖ψ s k‖ * ‖ψ s (k + 1)‖ := by rw [norm_mul, Complex.norm_conj]
      have hsum_f' : Summable (fun n : ℤ ↦ 2 * κ * (a s n - a s (n - 1))) :=
        (hsum_a.sub ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hsum_a)).mul_left (2 * κ)
      have hlim_f' : Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 2 * κ * (a s n - a s (n - 1)))
          atTop (𝓝 0) := by
        refine (ha_tendsto s hs).congr fun N ↦ ?_
        rw [← Finset.mul_sum, sum_Icc_int_sub_prev]
      rw [← tendsto_nhds_unique (tendsto_sum_Icc_int hsum_f') hlim_f']
      exact hsum_f'.hasSum
    · rw [← Finset.mul_sum, sum_Icc_int_sub_prev, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsub : |a s N - a s (-(N : ℤ) - 1)| ≤ 2 * R ^ 2 := by
        calc |a s N - a s (-(N : ℤ) - 1)|
          _ ≤ |a s N| + |a s (-(N : ℤ) - 1)| := abs_sub _ _
          _ ≤ R ^ 2 + R ^ 2 := add_le_add (ha_bound s N hs) (ha_bound s (-(N : ℤ) - 1) hs)
          _ = 2 * R ^ 2 := by ring
      calc 2 * |κ| * |a s N - a s (-(N : ℤ) - 1)|
        _ ≤ 2 * |κ| * (2 * R ^ 2) := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = 4 * |κ| * R ^ 2 := by ring
  have hdiff : alModPower κ (ψ t) - alModPower κ (ψ 0) = 0 := by
    rw [alModPower_def, alModPower_def]
    exact hlog_ftc.trans intervalIntegral.integral_zero
  rw [← hψ.apply_zero]
  linarith

/-- **Conservation of the Ablowitz–Ladik Hamiltonian on `[0, T]`**: for every `κ ∈ ℝ`, along any
local AL solution `ψ` on `[0, T]` starting at `ψ₀`, `alHamiltonian (ψ t) = alHamiltonian ψ₀` for
all `t ∈ [0, T]`. -/
theorem alHamiltonian_const_of_sol (κ : ℝ) {ψ₀ : ℓ²(ℤ, ℂ)} {T : ℝ} {ψ : ℝ → ℓ²(ℤ, ℂ)}
    (hψ : ODE.IsLocalForwardODESol (alField κ) Set.univ ψ₀ T ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    alHamiltonian (ψ t) = alHamiltonian ψ₀ := by
  let A : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := shiftLeftCLM + shiftRightCLM
  have hA_symm : ∀ u v : ℓ²(ℤ, ℂ), ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := fun u v ↦ by
    have hswap : ⟪shiftRightCLM u, v⟫_ℂ = ⟪u, shiftLeftCLM v⟫_ℂ := by
      have h := congrArg conj (inner_shiftLeftCLM_eq_shiftRightCLM v u)
      simpa only [inner_conj_symm] using h.symm
    dsimp only [A]
    simp only [add_apply, inner_add_left, inner_add_right,
      inner_shiftLeftCLM_eq_shiftRightCLM, hswap, add_comm]
  have hA_conj : ∀ u : ℓ²(ℤ, ℂ), conj (⟪A u, u⟫_ℂ) = alHamiltonian u := fun u ↦ by
    rw [alHamiltonian_def, lp.inner_eq_tsum, Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [A]
    rw [add_apply, lp.coeFn_add, Pi.add_apply, shiftLeftCLM_apply,
      shiftRightCLM_apply, RCLike.inner_apply', map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  rcases hψ.nonneg.eq_or_lt with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [hψ.apply_zero]
  have hd : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ ⟪A (ψ τ), ψ τ⟫_ℂ) 0 (Icc 0 T) s := fun s hs ↦ by
    have hdψ := hψ.hasDerivWithinAt hs
    have hdA : HasDerivWithinAt (fun τ ↦ A (ψ τ)) (A (alField κ (ψ s))) (Icc 0 T) s :=
      ((A.restrictScalars ℝ).hasFDerivAt (x := ψ s)).comp_hasDerivWithinAt s hdψ
    refine (HasDerivWithinAt.inner ℂ hdA hdψ).congr_deriv ?_
    have hal :
        alField κ (ψ s) = I • (A (ψ s) - (2 : ℂ) • ψ s) - (I * (κ : ℂ)) • alNonlin (ψ s) := by
      rw [alField_def, discreteLaplacian_def]
      dsimp only [A]
      congr 1
      ext n
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
        lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply]
      abel_nf
    have h1_im : (⟪A (ψ s), alField κ (ψ s)⟫_ℂ).re = 0 := by
      rw [hal, inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right,
        inner_smul_right]
      have hAA : (⟪A (ψ s), A (ψ s)⟫_ℂ).im = 0 := by
        rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_im]
        simp only [Complex.coe_algebraMap, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
      have hAu : (⟪A (ψ s), ψ s⟫_ℂ).im = 0 := by
        have hc := congrArg Complex.im (hA_symm (ψ s) (ψ s))
        rw [← inner_conj_symm (ψ s) (A (ψ s)), Complex.conj_im] at hc
        linarith
      have hAn : (⟪A (ψ s), alNonlin (ψ s)⟫_ℂ).im = 0 := by
        rw [lp.inner_eq_tsum]
        have hts : ∑' n : ℤ, ⟪A (ψ s) n, alNonlin (ψ s) n⟫_ℂ =
            ((∑' n : ℤ, ‖ψ s (n + 1) + ψ s (n - 1)‖ ^ 2 * ‖ψ s n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]
          refine tsum_congr fun n ↦ ?_
          dsimp only [A]
          rw [add_apply, lp.coeFn_add, Pi.add_apply, shiftLeftCLM_apply,
            shiftRightCLM_apply, alNonlin_apply, RCLike.inner_apply', ← mul_assoc,
            mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          ring
        rw [hts, Complex.ofReal_im]
      rw [Complex.sub_re, Complex.I_mul_re, Complex.sub_im, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, mul_assoc I (κ : ℂ), Complex.I_mul_re, Complex.im_ofReal_mul,
        hAA, hAu, hAn]
      ring
    have h2_im : (⟪A (alField κ (ψ s)), ψ s⟫_ℂ).re = 0 := by
      rw [hA_symm, ← inner_conj_symm, Complex.conj_re, h1_im]
    apply Complex.ext
    · rw [Complex.add_re, h1_im, h2_im, add_zero, Complex.zero_re]
    · rw [hA_symm (alField κ (ψ s)) (ψ s), ← inner_conj_symm, Complex.add_im, Complex.conj_im]
      simp
  have hconst := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hd s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hd s hs).hasFDerivWithinAt.fderivWithin
        ((uniqueDiffOn_Icc hT_pos).uniqueDiffWithinAt hs)]
      simp)
    ht ⟨le_rfl, hT_pos.le⟩
  rw [← hA_conj (ψ t), hconst, hA_conj (ψ 0), hψ.apply_zero]

private lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have hsum : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have ih' := ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    nlinarith

/-- **Focusing (`κ ≤ 0`) AL `ℓ²` a priori bound**: along any local AL solution `ψ` on `[0, T]`
starting at `ψ₀` with `κ ≤ 0`, `‖ψ t‖ ^ 2 ≤ if κ = 0 then ‖ψ₀‖ ^ 2 else
(Real.exp (|κ| * ‖ψ₀‖ ^ 2) - 1) / |κ|` for all `t ∈ [0, T]`. -/
theorem al_norm_sq_le_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) {ψ₀ : ℓ²(ℤ, ℂ)} {T : ℝ}
    {ψ : ℝ → ℓ²(ℤ, ℂ)} (hψ : ODE.IsLocalForwardODESol (alField κ) Set.univ ψ₀ T ψ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖ψ t‖ ^ 2 ≤ if κ = 0 then ‖ψ₀‖ ^ 2 else (Real.exp (|κ| * ‖ψ₀‖ ^ 2) - 1) / |κ| := by
  rcases hκ.eq_or_lt with rfl | hκ_neg
  · rw [ite_eq_left rfl]
    have hfield : alField 0 = dnlsField 0 := by ext u n; simp
    have hψ_dnls : ODE.IsLocalForwardODESol (dnlsField 0) Set.univ ψ₀ T ψ := by
      simpa only [hfield] using hψ
    exact (dnls_norm_sq_const 0 hψ_dnls ht).le
  · rw [ite_eq_right hκ_neg.ne]
    have habs : |κ| = -κ := abs_of_neg hκ_neg
    have hpos : ∀ (s : ℝ) (_ : s ∈ Icc 0 T) (n : ℤ), 0 < 1 - κ * ‖ψ s n‖ ^ 2 := fun s _ n ↦ by
      have : 0 ≤ (-κ) * ‖ψ s n‖ ^ 2 := mul_nonneg (neg_nonneg.mpr hκ) (sq_nonneg _)
      linarith
    have hpos₀ : ∀ n : ℤ, 0 < 1 - κ * ‖ψ₀ n‖ ^ 2 := fun n ↦ by
      simpa only [hψ.apply_zero] using hpos 0 ⟨le_rfl, hψ.nonneg⟩ n
    have hcons : alModPower κ (ψ t) = alModPower κ ψ₀ := alModPower_const_of_sol κ hψ hpos ht
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum_sq₀ : Summable (fun n : ℤ ↦ ‖ψ₀ n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (lp.memℓp ψ₀).summable h2
    have hsum_sqt : Summable (fun n : ℤ ↦ ‖ψ t n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (lp.memℓp (ψ t)).summable h2
    have hP₀_le : alModPower κ ψ₀ ≤ |κ| * ‖ψ₀‖ ^ 2 := by
      rw [alModPower_def, ← dnlsPower_eq_norm_sq, dnlsPower_def, ← tsum_mul_left]
      refine (summable_log_one_sub_mul_norm_sq κ ψ₀ hpos₀).tsum_le_tsum
        (fun n ↦ ?_) (hsum_sq₀.mul_left |κ|)
      calc Real.log (1 - κ * ‖ψ₀ n‖ ^ 2)
        _ ≤ (1 - κ * ‖ψ₀ n‖ ^ 2) - 1 := Real.log_le_sub_one_of_pos (hpos₀ n)
        _ = |κ| * ‖ψ₀ n‖ ^ 2 := by rw [habs]; ring
    have hfin_le : ∀ S : Finset ℤ,
        ∑ n ∈ S, ‖ψ t n‖ ^ 2 ≤ (Real.exp (|κ| * ‖ψ₀‖ ^ 2) - 1) / |κ| := fun S ↦ by
      have hlog_sum : ∑ n ∈ S, Real.log (1 - κ * ‖ψ t n‖ ^ 2) ≤ |κ| * ‖ψ₀‖ ^ 2 := by
        refine (Summable.sum_le_tsum S (fun n _ ↦ Real.log_nonneg ?_)
          (summable_log_one_sub_mul_norm_sq κ (ψ t) (hpos t ht))).trans ?_
        · have : 0 ≤ (-κ) * ‖ψ t n‖ ^ 2 := mul_nonneg (neg_nonneg.mpr hκ) (sq_nonneg _)
          linarith
        · rw [← alModPower_def, hcons]
          exact hP₀_le
      have hexp_prod : Real.exp (∑ n ∈ S, Real.log (1 - κ * ‖ψ t n‖ ^ 2)) =
          ∏ n ∈ S, (1 + |κ| * ‖ψ t n‖ ^ 2) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun n _ ↦ ?_
        rw [Real.exp_log (hpos t ht n), habs]
        ring
      have hprod_ge : 1 + |κ| * ∑ n ∈ S, ‖ψ t n‖ ^ 2 ≤ ∏ n ∈ S, (1 + |κ| * ‖ψ t n‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact one_add_sum_le_prod S fun _ _ ↦ by positivity
      have hexp_le : 1 + |κ| * ∑ n ∈ S, ‖ψ t n‖ ^ 2 ≤ Real.exp (|κ| * ‖ψ₀‖ ^ 2) := by
        linarith [hexp_prod, Real.exp_le_exp.mpr hlog_sum]
      rw [le_div_iff₀ (abs_pos.mpr hκ_neg.ne), mul_comm]
      linarith
    rw [← dnlsPower_eq_norm_sq, dnlsPower_def]
    exact hsum_sqt.tsum_le_of_sum_le hfin_le

/-- **Global well-posedness for focusing AL (`κ ≤ 0`)**: for every `κ ≤ 0` and arbitrary initial
condition `ψ₀ ∈ ℓ²(ℤ, ℂ)`, there exists a unique global forward solution `ψ` on `[0, ∞)` of the
Ablowitz–Ladik lattice. Moreover, `ψ ∈ C^1([0, T], ℓ²(ℤ, ℂ))` for every `T > 0`, `alModPower` and
`alHamiltonian` are conserved for all `t ≥ 0`, and `‖ψ t‖ ^ 2` satisfies the sharp exponential
bound in terms of `|κ|` and `‖ψ₀‖ ^ 2`. -/
theorem al_global_wellPosedness_nonpos {κ : ℝ} (hκ : κ ≤ 0) (ψ₀ : ℓ²(ℤ, ℂ)) :
    ∃ ψ : ℝ → ℓ²(ℤ, ℂ),
      IsGlobalALSol κ ψ₀ ψ ∧
      (∀ w : ℝ → ℓ²(ℤ, ℂ), IsGlobalALSol κ ψ₀ w → EqOn w ψ (Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), alModPower κ (ψ t) = alModPower κ ψ₀) ∧
      (∀ t ≥ (0 : ℝ), alHamiltonian (ψ t) = alHamiltonian ψ₀) ∧
      (∀ t ≥ (0 : ℝ),
        ‖ψ t‖ ^ 2 ≤ if κ = 0 then ‖ψ₀‖ ^ 2 else (Real.exp (|κ| * ‖ψ₀‖ ^ 2) - 1) / |κ|) ∧
      (∀ T > (0 : ℝ), ContDiffOn ℝ 1 ψ (Icc 0 T)) := by
  let B : ℝ := if κ = 0 then ‖ψ₀‖ ^ 2 else (Real.exp (|κ| * ‖ψ₀‖ ^ 2) - 1) / |κ|
  have hbound : ∀ T ≥ (0 : ℝ), ∀ ψ : ℝ → ℓ²(ℤ, ℂ),
      ODE.IsLocalForwardODESol (alField κ) Set.univ ψ₀ T ψ →
        ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ Real.sqrt B := fun T _ ψ hψ t ht ↦ by
    have hsq : ‖ψ t‖ ^ 2 ≤ B := al_norm_sq_le_of_nonpos hκ hψ ht
    calc ‖ψ t‖ = Real.sqrt (‖ψ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hsq
  obtain ⟨ψ, hψ, huniq⟩ :=
    existsUnique_globalForwardODESol_of_norm_bound (alField_closedBall_lip_bound κ) hbound
  have hpos : ∀ t ≥ (0 : ℝ), ∀ n : ℤ, 0 < 1 - κ * ‖ψ t n‖ ^ 2 := fun t _ n ↦ by
    have : 0 ≤ (-κ) * ‖ψ t n‖ ^ 2 := mul_nonneg (neg_nonneg.mpr hκ) (sq_nonneg _)
    linarith
  refine ⟨ψ, isGlobalALSol_iff.mpr hψ, fun w hw ↦ huniq w (isGlobalALSol_iff.mp hw),
    fun t ht ↦ alModPower_const_of_sol κ (hψ.restrict_Icc ht)
      (fun s hs ↦ hpos s hs.1) ⟨ht, le_rfl⟩,
    fun t ht ↦ alHamiltonian_const_of_sol κ (hψ.restrict_Icc ht) ⟨ht, le_rfl⟩,
    fun t ht ↦ al_norm_sq_le_of_nonpos hκ (hψ.restrict_Icc ht) ⟨ht, le_rfl⟩,
    fun T hT ↦ contDiffOn_one_Icc_of_isLocalForwardODESol (continuous_alField κ) hT
      (hψ.restrict_Icc hT.le)⟩

private lemma exp_alModPower_le_one_sub {κ : ℝ} (hκ : 0 < κ) (u : ℓ²(ℤ, ℂ))
    (hpos : ∀ n : ℤ, 0 < 1 - κ * ‖u n‖ ^ 2) (n : ℤ) :
    Real.exp (alModPower κ u) ≤ 1 - κ * ‖u n‖ ^ 2 := by
  have hsum := summable_log_one_sub_mul_norm_sq κ u hpos
  have hnonneg : ∀ m : ℤ, 0 ≤ -Real.log (1 - κ * ‖u m‖ ^ 2) := fun m ↦
    neg_nonneg.mpr (Real.log_nonpos (hpos m).le (by nlinarith [sq_nonneg ‖u m‖]))
  have hle : -Real.log (1 - κ * ‖u n‖ ^ 2) ≤ -alModPower κ u := by
    rw [alModPower_def, ← tsum_neg]
    exact hsum.neg.le_tsum n fun m _ ↦ hnonneg m
  exact (Real.le_log_iff_exp_le (hpos n)).mp (by linarith)

/-- **Defocusing (`κ > 0`) AL positivity preservation and `ℓ²` a priori bound**: under the
subcritical initial-data hypothesis `∃ c < 1, ∀ n, κ * ‖ψ₀ n‖ ^ 2 ≤ c`, every local AL solution `ψ`
on `[0, T]` starting at `ψ₀` satisfies `Real.exp (alModPower κ ψ₀) ≤ 1 - κ * ‖ψ t n‖ ^ 2` (in
particular `0 < 1 - κ * ‖ψ t n‖ ^ 2`) and
`‖ψ t‖ ^ 2 ≤ (-alModPower κ ψ₀) / κ ≤ (1 - c)⁻¹ * ‖ψ₀‖ ^ 2` for all `t ∈ [0, T]` and `n : ℤ`. -/
theorem al_norm_sq_le_of_pos {κ : ℝ} (hκ : 0 < κ) {ψ₀ : ℓ²(ℤ, ℂ)}
    (hc : ∃ c < (1 : ℝ), ∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c) {T : ℝ}
    {ψ : ℝ → ℓ²(ℤ, ℂ)} (hψ : ODE.IsLocalForwardODESol (alField κ) Set.univ ψ₀ T ψ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ n : ℤ, Real.exp (alModPower κ ψ₀) ≤ 1 - κ * ‖ψ t n‖ ^ 2) ∧
    ‖ψ t‖ ^ 2 ≤ (-alModPower κ ψ₀) / κ ∧
    ∀ c < (1 : ℝ), (∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c) → ‖ψ t‖ ^ 2 ≤ (1 - c)⁻¹ * ‖ψ₀‖ ^ 2 := by
  obtain ⟨c₀, hc₀_lt, hc₀_n⟩ := hc
  have hpos₀ : ∀ n : ℤ, 0 < 1 - κ * ‖ψ₀ n‖ ^ 2 := fun n ↦ by linarith [hc₀_n n]
  let P₀ : ℝ := alModPower κ ψ₀
  let η : ℝ := Real.exp P₀ / 2
  have hη_pos : 0 < η := half_pos (Real.exp_pos P₀)
  have hη_lt : η < Real.exp P₀ := half_lt_self (Real.exp_pos P₀)
  have hpos_all : ∀ s ∈ Icc 0 T, ∀ n : ℤ, η < 1 - κ * ‖ψ s n‖ ^ 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀, n₀, hn₀⟩ := hnot
    let S : Set ℝ := {s ∈ Icc 0 T | ∃ n : ℤ, 1 - κ * ‖ψ s n‖ ^ 2 ≤ η}
    have hS_ne : S.Nonempty := ⟨s₀, hs₀, n₀, hn₀⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    let tstar : ℝ := sInf S
    have htstar0 : 0 ≤ tstar := le_csInf hS_ne fun _ h ↦ h.1.1
    have htstarT : tstar ≤ T := (csInf_le hS_bdd ⟨hs₀, n₀, hn₀⟩).trans hs₀.2
    have hge_Ico : ∀ s ∈ Ico 0 tstar, ∀ n : ℤ, η < 1 - κ * ‖ψ s n‖ ^ 2 := by
      intro s hs n
      by_contra hle
      have hmem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans htstarT⟩, n, not_lt.mp hle⟩
      exact (not_le_of_gt hs.2) (csInf_le hS_bdd hmem)
    have hge_Icc : ∀ s ∈ Icc 0 tstar, ∀ n : ℤ, η ≤ 1 - κ * ‖ψ s n‖ ^ 2 := by
      intro s hs n
      rcases hs.2.eq_or_lt with rfl | hlt
      · rcases htstar0.eq_or_lt with h0 | hpos_t
        · rw [← h0, hψ.apply_zero]
          exact hη_lt.le.trans (exp_alModPower_le_one_sub hκ ψ₀ hpos₀ n)
        · have hcont_n : ContinuousOn (fun u ↦ 1 - κ * ‖ψ u n‖ ^ 2) (Icc 0 T) :=
            continuousOn_const.sub (continuousOn_const.mul
              (((coordCLM n).continuous.comp_continuousOn hψ.continuousOn).norm.pow 2))
          have hlim : Tendsto (fun u ↦ 1 - κ * ‖ψ u n‖ ^ 2)
              (𝓝[Ioo 0 tstar] tstar) (𝓝 (1 - κ * ‖ψ tstar n‖ ^ 2)) :=
            (hcont_n tstar ⟨htstar0, htstarT⟩).tendsto.mono_left
              (nhdsWithin_mono tstar fun u hu ↦ ⟨hu.1.le, hu.2.le.trans htstarT⟩)
          have : (𝓝[Ioo (0 : ℝ) tstar] tstar).NeBot := by
            rw [nhdsWithin_Ioo_eq_nhdsLT hpos_t]; infer_instance
          refine ge_of_tendsto hlim ?_
          rw [eventually_nhdsWithin_iff]
          exact Filter.Eventually.of_forall fun u hu ↦ (hge_Ico u ⟨hu.1.le, hu.2⟩ n).le
      · exact (hge_Ico s ⟨hs.1, hlt⟩ n).le
    have hcons_star : alModPower κ (ψ tstar) = P₀ :=
      alModPower_const_of_sol κ (hψ.restrict_Icc htstar0 htstarT)
        (fun s hs n ↦ hη_pos.trans_le (hge_Icc s hs n)) ⟨htstar0, le_rfl⟩
    have hstar_gap : ∀ n : ℤ, 2 * η ≤ 1 - κ * ‖ψ tstar n‖ ^ 2 := fun n ↦ by
      have h1 := exp_alModPower_le_one_sub hκ (ψ tstar)
        (fun m ↦ hη_pos.trans_le (hge_Icc tstar ⟨htstar0, le_rfl⟩ m)) n
      rw [hcons_star] at h1
      dsimp only [η, P₀] at h1 ⊢
      linarith
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc.image_of_continuousOn hψ.continuousOn).isBounded.subset_closedBall 0
    let R : ℝ := max C 0
    have hR_norm : ∀ s ∈ Icc 0 T, ‖ψ s‖ ≤ R := fun s hs ↦ by
      have hm := hC ⟨s, hs, rfl⟩
      rw [mem_closedBall_zero_iff] at hm
      exact hm.trans (le_max_left C 0)
    let ε : ℝ := η / (2 * κ * (R + 1))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hψ.continuousOn tstar ⟨htstar0, htstarT⟩) ε hε_pos
    have hno_near : ∀ s ∈ S, tstar + δ ≤ s := by
      intro s hs
      have hts_le : tstar ≤ s := csInf_le hS_bdd hs
      by_contra hlt
      have hdist_s : dist s tstar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts_le)]
        linarith
      have hdist_ψ : dist (ψ s) (ψ tstar) < ε := hδ hs.1 hdist_s
      rw [dist_eq_norm] at hdist_ψ
      obtain ⟨n, hn⟩ := hs.2
      have hsq_diff : ‖ψ s n‖ ^ 2 - ‖ψ tstar n‖ ^ 2 < η / κ := by
        have hfac : |‖ψ s n‖ ^ 2 - ‖ψ tstar n‖ ^ 2| =
            (‖ψ s n‖ + ‖ψ tstar n‖) * |‖ψ s n‖ - ‖ψ tstar n‖| := by
          rw [show ‖ψ s n‖ ^ 2 - ‖ψ tstar n‖ ^ 2 =
              (‖ψ s n‖ + ‖ψ tstar n‖) * (‖ψ s n‖ - ‖ψ tstar n‖) by ring, abs_mul,
            abs_of_nonneg (by positivity)]
        have hsum_le : ‖ψ s n‖ + ‖ψ tstar n‖ ≤ 2 * (R + 1) := by
          have h1 := (norm_apply_le_l2 (ψ s) n).trans (hR_norm s hs.1)
          have h2 := (norm_apply_le_l2 (ψ tstar) n).trans (hR_norm tstar ⟨htstar0, htstarT⟩)
          linarith
        have hdiff_le : |‖ψ s n‖ - ‖ψ tstar n‖| ≤ ‖ψ s - ψ tstar‖ :=
          (abs_norm_sub_norm_le _ _).trans (by
            simpa only [lp.coeFn_sub, Pi.sub_apply] using norm_apply_le_l2 (ψ s - ψ tstar) n)
        have hR1 : (R + 1) ≠ 0 := by positivity
        calc ‖ψ s n‖ ^ 2 - ‖ψ tstar n‖ ^ 2
          _ ≤ |‖ψ s n‖ ^ 2 - ‖ψ tstar n‖ ^ 2| := le_abs_self _
          _ = (‖ψ s n‖ + ‖ψ tstar n‖) * |‖ψ s n‖ - ‖ψ tstar n‖| := hfac
          _ ≤ (2 * (R + 1)) * ‖ψ s - ψ tstar‖ :=
              mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by positivity)
          _ < (2 * (R + 1)) * ε := mul_lt_mul_of_pos_left hdist_ψ (by positivity)
          _ = η / κ := by dsimp only [ε]; field_simp [hκ.ne', hR1]
      have hmul_diff : κ * ‖ψ s n‖ ^ 2 - κ * ‖ψ tstar n‖ ^ 2 < η := by
        have h1 := mul_lt_mul_of_pos_left hsq_diff hκ
        rw [mul_div_cancel₀ _ hκ.ne'] at h1
        linarith
      linarith [hstar_gap n, hn]
    have hle_inf : tstar + δ ≤ tstar := le_csInf hS_ne hno_near
    linarith
  have hpos_T : ∀ s ∈ Icc 0 T, ∀ n : ℤ, 0 < 1 - κ * ‖ψ s n‖ ^ 2 := fun s hs n ↦
    hη_pos.trans_le (hpos_all s hs n).le
  have hcons : alModPower κ (ψ t) = P₀ := alModPower_const_of_sol κ hψ hpos_T ht
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_sqt : Summable (fun n : ℤ ↦ ‖ψ t n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (lp.memℓp (ψ t)).summable h2
  have hsum_sq₀ : Summable (fun n : ℤ ↦ ‖ψ₀ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (lp.memℓp ψ₀).summable h2
  have hnorm_bound : ‖ψ t‖ ^ 2 ≤ (-P₀) / κ := by
    have hle_sum : κ * ‖ψ t‖ ^ 2 ≤ -P₀ := by
      rw [← hcons, alModPower_def, ← dnlsPower_eq_norm_sq, dnlsPower_def, ← tsum_mul_left,
        ← tsum_neg]
      refine (hsum_sqt.mul_left κ).tsum_le_tsum (fun n ↦ ?_)
        (summable_log_one_sub_mul_norm_sq κ (ψ t) (hpos_T t ht)).neg
      have hlog := Real.log_le_sub_one_of_pos (hpos_T t ht n)
      linarith
    exact (le_div_iff₀' hκ).mpr hle_sum
  refine ⟨fun n ↦ ?_, hnorm_bound, fun c hc_lt hc_n ↦ ?_⟩
  · have h1 := exp_alModPower_le_one_sub hκ (ψ t) (hpos_T t ht) n
    rwa [hcons] at h1
  · refine hnorm_bound.trans ?_
    have hc_pos : 0 < 1 - c := sub_pos.mpr hc_lt
    have hP₀_bound : -P₀ ≤ (1 - c)⁻¹ * (κ * ‖ψ₀‖ ^ 2) := by
      dsimp only [P₀]
      rw [alModPower_def, ← tsum_neg, ← dnlsPower_eq_norm_sq, dnlsPower_def, ← tsum_mul_left,
        ← tsum_mul_left]
      refine (summable_log_one_sub_mul_norm_sq κ ψ₀ hpos₀).neg.tsum_le_tsum (fun n ↦ ?_)
        ((hsum_sq₀.mul_left κ).mul_left (1 - c)⁻¹)
      have h1pos := hpos₀ n
      have hlog_inv : -Real.log (1 - κ * ‖ψ₀ n‖ ^ 2) ≤ (1 - κ * ‖ψ₀ n‖ ^ 2)⁻¹ - 1 := by
        rw [← Real.log_inv]
        exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1pos)
      have hinv_eq : (1 - κ * ‖ψ₀ n‖ ^ 2)⁻¹ - 1 =
          (κ * ‖ψ₀ n‖ ^ 2) * (1 - κ * ‖ψ₀ n‖ ^ 2)⁻¹ := by
        field_simp [h1pos.ne']; ring
      have hinv_le : (1 - κ * ‖ψ₀ n‖ ^ 2)⁻¹ ≤ (1 - c)⁻¹ :=
        inv_anti₀ hc_pos (by linarith [hc_n n])
      calc -Real.log (1 - κ * ‖ψ₀ n‖ ^ 2)
        _ ≤ (κ * ‖ψ₀ n‖ ^ 2) * (1 - κ * ‖ψ₀ n‖ ^ 2)⁻¹ := by linarith [hlog_inv, hinv_eq]
        _ ≤ (κ * ‖ψ₀ n‖ ^ 2) * (1 - c)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (1 - c)⁻¹ * (κ * ‖ψ₀ n‖ ^ 2) := mul_comm _ _
    calc (-P₀) / κ
      _ ≤ ((1 - c)⁻¹ * (κ * ‖ψ₀‖ ^ 2)) / κ := div_le_div_of_nonneg_right hP₀_bound hκ.le
      _ = (1 - c)⁻¹ * ‖ψ₀‖ ^ 2 := by field_simp [hκ.ne']

/-- **Global well-posedness for defocusing AL (`κ > 0`)**: under `∃ c < 1, ∀ n, κ * ‖ψ₀ n‖ ^ 2 ≤ c`,
there exists a unique global forward solution `ψ` on `[0, ∞)` of the Ablowitz–Ladik lattice.
Moreover, `ψ ∈ C^1([0, T], ℓ²(ℤ, ℂ))` for every `T > 0`, `alModPower` and `alHamiltonian` are
conserved, `1 - κ * ‖ψ t n‖ ^ 2 ≥ Real.exp (alModPower κ ψ₀) > 0`, and
`‖ψ t‖ ^ 2 ≤ (-alModPower κ ψ₀) / κ ≤ (1 - c)⁻¹ * ‖ψ₀‖ ^ 2` for all `t ≥ 0`. -/
theorem al_global_wellPosedness_pos {κ : ℝ} (hκ : 0 < κ) {ψ₀ : ℓ²(ℤ, ℂ)}
    (hc : ∃ c < (1 : ℝ), ∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c) :
    ∃ ψ : ℝ → ℓ²(ℤ, ℂ),
      IsGlobalALSol κ ψ₀ ψ ∧
      (∀ w : ℝ → ℓ²(ℤ, ℂ), IsGlobalALSol κ ψ₀ w → EqOn w ψ (Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), alModPower κ (ψ t) = alModPower κ ψ₀) ∧
      (∀ t ≥ (0 : ℝ), alHamiltonian (ψ t) = alHamiltonian ψ₀) ∧
      (∀ t ≥ (0 : ℝ), ∀ n : ℤ, Real.exp (alModPower κ ψ₀) ≤ 1 - κ * ‖ψ t n‖ ^ 2) ∧
      (∀ t ≥ (0 : ℝ), ‖ψ t‖ ^ 2 ≤ (-alModPower κ ψ₀) / κ) ∧
      (∀ T > (0 : ℝ), ContDiffOn ℝ 1 ψ (Icc 0 T)) := by
  let B : ℝ := max ((-alModPower κ ψ₀) / κ) 0
  have hbound : ∀ T ≥ (0 : ℝ), ∀ ψ : ℝ → ℓ²(ℤ, ℂ),
      ODE.IsLocalForwardODESol (alField κ) Set.univ ψ₀ T ψ →
        ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ Real.sqrt B := fun T _ ψ hψ t ht ↦ by
    have hsq : ‖ψ t‖ ^ 2 ≤ B := (al_norm_sq_le_of_pos hκ hc hψ ht).2.1.trans (le_max_left _ _)
    calc ‖ψ t‖ = Real.sqrt (‖ψ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hsq
  obtain ⟨ψ, hψ, huniq⟩ :=
    existsUnique_globalForwardODESol_of_norm_bound (alField_closedBall_lip_bound κ) hbound
  have hpos : ∀ t ≥ (0 : ℝ), ∀ n : ℤ, 0 < 1 - κ * ‖ψ t n‖ ^ 2 := fun t ht n ↦
    (Real.exp_pos _).trans_le ((al_norm_sq_le_of_pos hκ hc (hψ.restrict_Icc ht) ⟨ht, le_rfl⟩).1 n)
  refine ⟨ψ, isGlobalALSol_iff.mpr hψ, fun w hw ↦ huniq w (isGlobalALSol_iff.mp hw),
    fun t ht ↦ alModPower_const_of_sol κ (hψ.restrict_Icc ht)
      (fun s hs ↦ hpos s hs.1) ⟨ht, le_rfl⟩,
    fun t ht ↦ alHamiltonian_const_of_sol κ (hψ.restrict_Icc ht) ⟨ht, le_rfl⟩,
    fun t ht ↦ (al_norm_sq_le_of_pos hκ hc (hψ.restrict_Icc ht) ⟨ht, le_rfl⟩).1,
    fun t ht ↦ (al_norm_sq_le_of_pos hκ hc (hψ.restrict_Icc ht) ⟨ht, le_rfl⟩).2.1,
    fun T hT ↦ contDiffOn_one_Icc_of_isLocalForwardODESol (continuous_alField κ) hT
      (hψ.restrict_Icc hT.le)⟩

/-- **Global well-posedness for defocusing AL under `‖ψ₀‖ ^ 2 < 1 / κ`**: immediate corollary of
`al_global_wellPosedness_pos` since `κ * ‖ψ₀ n‖ ^ 2 ≤ κ * ‖ψ₀‖ ^ 2 < 1` for all `n : ℤ`. -/
theorem al_global_wellPosedness_pos_of_l2_lt {κ : ℝ} (hκ : 0 < κ) {ψ₀ : ℓ²(ℤ, ℂ)}
    (hnorm : ‖ψ₀‖ ^ 2 < 1 / κ) :
    ∃ ψ : ℝ → ℓ²(ℤ, ℂ),
      IsGlobalALSol κ ψ₀ ψ ∧
      (∀ w : ℝ → ℓ²(ℤ, ℂ), IsGlobalALSol κ ψ₀ w → EqOn w ψ (Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), alModPower κ (ψ t) = alModPower κ ψ₀) ∧
      (∀ t ≥ (0 : ℝ), alHamiltonian (ψ t) = alHamiltonian ψ₀) ∧
      (∀ t ≥ (0 : ℝ), ∀ n : ℤ, Real.exp (alModPower κ ψ₀) ≤ 1 - κ * ‖ψ t n‖ ^ 2) ∧
      (∀ t ≥ (0 : ℝ), ‖ψ t‖ ^ 2 ≤ (-alModPower κ ψ₀) / κ) ∧
      (∀ T > (0 : ℝ), ContDiffOn ℝ 1 ψ (Icc 0 T)) := by
  refine al_global_wellPosedness_pos hκ ⟨κ * ‖ψ₀‖ ^ 2, (lt_div_iff₀' hκ).mp hnorm, fun n ↦ ?_⟩
  gcongr
  exact norm_apply_le_l2 ψ₀ n

/-- **Global well-posedness for defocusing AL under pointwise `‖ψ₀ n‖ ^ 2 < 1 / κ`**:
since `ψ₀ ∈ ℓ²(ℤ, ℂ)` decays at infinity (`cofinite`), the pointwise strict bound
`‖ψ₀ n‖ ^ 2 < 1 / κ` automatically enforces the uniform margin `∃ c < 1, ∀ n, κ * ‖ψ₀ n‖ ^ 2 ≤ c`.
This gives the sharp `ℓ²` correction to `\eqref{ged}` (`‖ψ₀‖_∞^2 < 1 / κ`). -/
theorem al_global_wellPosedness_pos_of_pointwise {κ : ℝ} (hκ : 0 < κ) {ψ₀ : ℓ²(ℤ, ℂ)}
    (hpt : ∀ n : ℤ, ‖ψ₀ n‖ ^ 2 < 1 / κ) :
    ∃ ψ : ℝ → ℓ²(ℤ, ℂ),
      IsGlobalALSol κ ψ₀ ψ ∧
      (∀ w : ℝ → ℓ²(ℤ, ℂ), IsGlobalALSol κ ψ₀ w → EqOn w ψ (Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), alModPower κ (ψ t) = alModPower κ ψ₀) ∧
      (∀ t ≥ (0 : ℝ), alHamiltonian (ψ t) = alHamiltonian ψ₀) ∧
      (∀ t ≥ (0 : ℝ), ∀ n : ℤ, Real.exp (alModPower κ ψ₀) ≤ 1 - κ * ‖ψ t n‖ ^ 2) ∧
      (∀ t ≥ (0 : ℝ), ‖ψ t‖ ^ 2 ≤ (-alModPower κ ψ₀) / κ) ∧
      (∀ T > (0 : ℝ), ContDiffOn ℝ 1 ψ (Icc 0 T)) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_sq : Summable (fun n : ℤ ↦ ‖ψ₀ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (lp.memℓp ψ₀).summable h2
  have hev : ∀ᶠ n : ℤ in cofinite, ‖ψ₀ n‖ ^ 2 < 1 / (2 * κ) :=
    hsum_sq.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
  let F : Finset ℤ := (Filter.mem_cofinite.mp hev).toFinset
  by_cases hF : F.Nonempty
  · refine al_global_wellPosedness_pos hκ
      ⟨max (1 / 2) (F.sup' hF fun n ↦ κ * ‖ψ₀ n‖ ^ 2), ?_, fun n ↦ ?_⟩
    · refine max_lt (by norm_num) ?_
      rw [Finset.sup'_lt_iff]
      intro n _
      exact (lt_div_iff₀' hκ).mp (hpt n)
    · by_cases hn : n ∈ F
      · exact (Finset.le_sup' (fun m ↦ κ * ‖ψ₀ m‖ ^ 2) hn).trans (le_max_right _ _)
      · have hnot : ¬ (¬ ‖ψ₀ n‖ ^ 2 < 1 / (2 * κ)) := by
          simpa [F] using hn
        have hlt : ‖ψ₀ n‖ ^ 2 < 1 / (2 * κ) := not_not.mp hnot
        have hmul : κ * ‖ψ₀ n‖ ^ 2 < 1 / 2 := by
          have := mul_lt_mul_of_pos_left hlt hκ
          rwa [show κ * (1 / (2 * κ)) = 1 / 2 by field_simp [hκ.ne']] at this
        exact hmul.le.trans (le_max_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    refine al_global_wellPosedness_pos hκ ⟨1 / 2, by norm_num, fun n ↦ ?_⟩
    have hn : n ∉ F := by simp [hF]
    have hnot : ¬ (¬ ‖ψ₀ n‖ ^ 2 < 1 / (2 * κ)) := by
      simpa [F] using hn
    have hlt : ‖ψ₀ n‖ ^ 2 < 1 / (2 * κ) := not_not.mp hnot
    have hmul : κ * ‖ψ₀ n‖ ^ 2 < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hlt hκ
      rwa [show κ * (1 / (2 * κ)) = 1 / 2 by field_simp [hκ.ne']] at this
    exact hmul.le

end ALWellPosedness

end

end Papers.arxiv_2303_02383
