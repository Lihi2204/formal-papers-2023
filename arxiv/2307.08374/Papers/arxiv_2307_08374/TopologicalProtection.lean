module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Wong, Terry A. Loring, Alexander
   Cerjan, "Probing topology in nonlinear topological materials using numerical $K$-theory",
   arXiv:2307.08374 (v1), https://arxiv.org/abs/2307.08374v1, DOI:
   https://doi.org/10.1103/PhysRevB.108.195142. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08374.Perturbation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Localizer Gap, Topological Mode Robustness, and Boundary Counterexample

This module formalizes the nonlinear localizer gap $\mu^C_{\mathrm{NL}}$ over compact spatial
domains and finite probe grids, proves topological robustness of nonlinear modes when the
Hamiltonian perturbation norm is strictly smaller than $\mu^C_{\mathrm{NL}}$, and constructs a
concrete $2 \times 2$ counterexample showing that the non-strict inequality
$\|\Delta H\| \le \mu^C_{\lambda}$ cannot preserve the local Chern marker at the equality boundary.

## Main declarations

* `Papers.arxiv_2307_08374.nonlinearLocalizerGapOnDomain`,
  `Papers.arxiv_2307_08374.nonlinearLocalizerGapOnDomain_def`: nonlinear localizer gap
  $\mu^C_{\mathrm{NL}} = \sup_{\mathbf{x} \in \Omega} \mu^C_{(\mathbf{x}, E_{\mathrm{NL}})}$ over a
  spatial domain $\Omega \subseteq \mathbb{R}^d$.
* `Papers.arxiv_2307_08374.nonlinear_mode_chern_protection_on_compact`: attainment of the
  $2$-dimensional nonlinear localizer gap on any nonempty compact spatial domain $\Omega$ and
  preservation of `localChernNumber` under perturbations with
  $\|H_{\mathrm{pert}} - H_{\mathrm{NL}}(\boldsymbol{\psi}_{\mathrm{NL}})\| < \mu^C_{\mathrm{NL}}$.
* `Papers.arxiv_2307_08374.nonlinearLocalizerGap`,
  `Papers.arxiv_2307_08374.nonlinearLocalizerGap_def`,
  `Papers.arxiv_2307_08374.nonlinear_mode_chern_protection`: finite-grid nonlinear localizer gap
  and preservation of `localChernNumber`.
* `Papers.arxiv_2307_08374.eq12_nonstrict_counterexample`: explicit $2 \times 2$ Hermitian
  counterexample showing that $\|\Delta H\| = \mu^C_{(0,0,0)}$ permits an eigenvalue to hit zero
  and changes $C^L_{(0,0,0)}$ from $-1$ to $-1/2$.

## Source correspondence

* `manuscript_v0.tex`, Eq. (12) (lines 426–429),
  `eq:nl_topo_robustness` and Eq. (14) (lines 450–460), `arXiv:2307.08374v1`.

## Formalization Notes

* Replaces the non-strict inequality $\le$ in Eqs. (12)–(13) with strict inequality $<$; see
  `eq12_nonstrict_counterexample` and `README.md#formalization-notes`.
-/

public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2307_08374

/-- The nonlinear localizer gap `μ^C_NL = sup_{x ∈ Ω} μ^C_{(x, E_NL)}(X, H_NL(ψ_NL))` over a
spatial topological domain `Ω : Set (Fin d → ℝ)`. -/
noncomputable def nonlinearLocalizerGapOnDomain {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype m] [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ)
    {X : Fin d → Matrix ι ι ℂ} {Γ : Fin (d + 1) → Matrix m m ℂ} (hX : ∀ j, (X j).IsHermitian)
    {H_NL : (ι → ℂ) → Matrix ι ι ℂ} {ψ_NL : ι → ℂ} (hH : (H_NL ψ_NL).IsHermitian)
    (hΓ : IsCliffordMatrices Γ) (Ω : Set (Fin d → ℝ)) (E_NL : ℝ) : ℝ :=
  sSup ((fun x ↦ localizerGap κ hX hH hΓ x E_NL) '' Ω)

/-- Unfolding lemma for `nonlinearLocalizerGapOnDomain`. -/
theorem nonlinearLocalizerGapOnDomain_def {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype m] [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ)
    {X : Fin d → Matrix ι ι ℂ} {Γ : Fin (d + 1) → Matrix m m ℂ} (hX : ∀ j, (X j).IsHermitian)
    {H_NL : (ι → ℂ) → Matrix ι ι ℂ} {ψ_NL : ι → ℂ} (hH : (H_NL ψ_NL).IsHermitian)
    (hΓ : IsCliffordMatrices Γ) (Ω : Set (Fin d → ℝ)) (E_NL : ℝ) :
    nonlinearLocalizerGapOnDomain κ hX hH hΓ Ω E_NL =
      sSup ((fun x ↦ localizerGap κ hX hH hΓ x E_NL) '' Ω) := by
  rfl

/-- On any nonempty compact spatial domain `Ω ⊆ ℝ^2`, the `2`-dimensional nonlinear localizer gap
is attained at a spatial point `x ∈ Ω`, and any Hamiltonian perturbation with
`‖H_pert - H_NL(ψ_NL)‖ < μ^C_NL` preserves `localChernNumber` at that point. -/
theorem nonlinear_mode_chern_protection_on_compact {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (κ : ℝ) {X Y H_pert : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {H_NL : (ι → ℂ) → Matrix ι ι ℂ} {ψ_NL : ι → ℂ} (hH : (H_NL ψ_NL).IsHermitian)
    (hH_pert : H_pert.IsHermitian) {Ω : Set (Fin 2 → ℝ)} (hΩ_comp : IsCompact Ω)
    (hΩ_ne : Ω.Nonempty) (E_NL : ℝ)
    (hpert : ‖H_pert - H_NL ψ_NL‖ <
      sSup ((fun x : Fin 2 → ℝ ↦ chernLocalizerGap2D κ hX hY hH (x 0) (x 1) E_NL) '' Ω)) :
    ∃ x ∈ Ω,
      sSup ((fun y : Fin 2 → ℝ ↦ chernLocalizerGap2D κ hX hY hH (y 0) (y 1) E_NL) '' Ω) =
        chernLocalizerGap2D κ hX hY hH (x 0) (x 1) E_NL ∧
      localChernNumber κ hX hY hH_pert (x 0) (x 1) E_NL =
        localChernNumber κ hX hY hH (x 0) (x 1) E_NL := by
  have hcont : ContinuousOn
      (fun x : Fin 2 → ℝ ↦ chernLocalizerGap2D κ hX hY hH (x 0) (x 1) E_NL) Ω :=
    (continuous_chernLocalizerGap2D_spatial κ hX hY hH E_NL).continuousOn
  obtain ⟨x, hxΩ, hx_sup, _⟩ := hΩ_comp.exists_sSup_image_eq_and_ge hΩ_ne hcont
  refine ⟨x, hxΩ, hx_sup, ?_⟩
  refine localChernNumber_eq_of_norm_sub_lt κ hX hY hH hH_pert (x 0) (x 1) E_NL ?_
  rw [← chernLocalizerGap2D_def κ hX hY hH (x 0) (x 1) E_NL, ← hx_sup]
  exact hpert

/-- The nonlinear localizer gap `μ^C_NL = max_{x ∈ S} μ^C_{(x, E_NL)}(X, Y, H_NL(ψ_NL))` over a
nonempty finite spatial probe grid `S`. -/
noncomputable def nonlinearLocalizerGap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {H_NL : (ι → ℂ) → Matrix ι ι ℂ} {ψ_NL : ι → ℂ} (hH : (H_NL ψ_NL).IsHermitian)
    (S : Finset (Fin 2 → ℝ)) (hS : S.Nonempty) (E_NL : ℝ) : ℝ :=
  S.sup' hS fun x ↦ chernLocalizerGap2D κ hX hY hH (x 0) (x 1) E_NL

/-- Unfolding lemma for `nonlinearLocalizerGap`. -/
theorem nonlinearLocalizerGap_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {H_NL : (ι → ℂ) → Matrix ι ι ℂ} {ψ_NL : ι → ℂ} (hH : (H_NL ψ_NL).IsHermitian)
    (S : Finset (Fin 2 → ℝ)) (hS : S.Nonempty) (E_NL : ℝ) :
    nonlinearLocalizerGap κ hX hY hH S hS E_NL =
      S.sup' hS fun x ↦ chernLocalizerGap2D κ hX hY hH (x 0) (x 1) E_NL := by
  rfl

/-- Nonlinear mode topological robustness: whenever `‖H_pert - H_NL(ψ_NL)‖ < μ^C_NL`, there exists
a probe location `x ∈ S` at which the local Chern marker `C^L_{(x, E_NL)}` is preserved. -/
theorem nonlinear_mode_chern_protection {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y H_pert : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {H_NL : (ι → ℂ) → Matrix ι ι ℂ} {ψ_NL : ι → ℂ} (hH : (H_NL ψ_NL).IsHermitian)
    (hH_pert : H_pert.IsHermitian) (S : Finset (Fin 2 → ℝ)) (hS : S.Nonempty) (E_NL : ℝ)
    (hpert : ‖H_pert - H_NL ψ_NL‖ < nonlinearLocalizerGap κ hX hY hH S hS E_NL) :
    ∃ x ∈ S,
      localChernNumber κ hX hY hH_pert (x 0) (x 1) E_NL =
        localChernNumber κ hX hY hH (x 0) (x 1) E_NL := by
  rw [nonlinearLocalizerGap_def] at hpert
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_mem_eq_sup' hS
    (fun x : Fin 2 → ℝ ↦ chernLocalizerGap2D κ hX hY hH (x 0) (x 1) E_NL)
  refine ⟨x, hxS, localChernNumber_eq_of_norm_sub_lt κ hX hY hH hH_pert (x 0) (x 1) E_NL ?_⟩
  rw [← chernLocalizerGap2D_def κ hX hY hH (x 0) (x 1) E_NL, ← hxmax]
  exact hpert

private lemma norm_sq_euclideanSpace₂ {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma norm_sq_ofLp_eq₂ {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖(EuclideanSpace.equiv ι ℂ).symm v‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [norm_sq_euclideanSpace₂]
  rfl

private def congrMat4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.of fun u v ↦
    match u, v with
    | Sum.inl 0, Sum.inl 0 => 1
    | Sum.inl 1, Sum.inl 1 => 1
    | Sum.inl 1, Sum.inr 0 => 1
    | Sum.inr 0, Sum.inl 1 => 1
    | Sum.inr 0, Sum.inr 0 => -1
    | Sum.inr 1, Sum.inr 1 => 1
    | _, _ => 0

private lemma congrMat4_mul_conjTranspose (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    congrMat4 * M * congrMat4ᴴ =
      Matrix.of fun u v ↦
        match u, v with
        | Sum.inl 0, _ =>
            match v with
            | Sum.inl 0 => M (Sum.inl 0) (Sum.inl 0)
            | Sum.inl 1 => M (Sum.inl 0) (Sum.inl 1) + M (Sum.inl 0) (Sum.inr 0)
            | Sum.inr 0 => M (Sum.inl 0) (Sum.inl 1) - M (Sum.inl 0) (Sum.inr 0)
            | Sum.inr 1 => M (Sum.inl 0) (Sum.inr 1)
        | Sum.inl 1, _ =>
            let r := fun w ↦ M (Sum.inl 1) w + M (Sum.inr 0) w
            match v with
            | Sum.inl 0 => r (Sum.inl 0)
            | Sum.inl 1 => r (Sum.inl 1) + r (Sum.inr 0)
            | Sum.inr 0 => r (Sum.inl 1) - r (Sum.inr 0)
            | Sum.inr 1 => r (Sum.inr 1)
        | Sum.inr 0, _ =>
            let r := fun w ↦ M (Sum.inl 1) w - M (Sum.inr 0) w
            match v with
            | Sum.inl 0 => r (Sum.inl 0)
            | Sum.inl 1 => r (Sum.inl 1) + r (Sum.inr 0)
            | Sum.inr 0 => r (Sum.inl 1) - r (Sum.inr 0)
            | Sum.inr 1 => r (Sum.inr 1)
        | Sum.inr 1, _ =>
            match v with
            | Sum.inl 0 => M (Sum.inr 1) (Sum.inl 0)
            | Sum.inl 1 => M (Sum.inr 1) (Sum.inl 1) + M (Sum.inr 1) (Sum.inr 0)
            | Sum.inr 0 => M (Sum.inr 1) (Sum.inl 1) - M (Sum.inr 1) (Sum.inr 0)
            | Sum.inr 1 => M (Sum.inr 1) (Sum.inr 1) := by
  ext u v
  rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, conjTranspose_apply, congrMat4,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

/-- Concrete `2 × 2` boundary counterexample showing that non-strict inequality
`‖ΔH‖ ≤ μ^C_{(0,0,0)}(X, Y, H₀)` does not preserve the local Chern marker `C^L_{(0,0,0)}`:
with `H₀ = diag(-3/2, 3/2)` and `ΔH = diag(-1/2, 1/2)`, `‖ΔH‖ = 1/2 = μ^C_{(0,0,0)}`, yet
`C^L_{(0,0,0)}` jumps from `-1` to `-1/2`. -/
theorem eq12_nonstrict_counterexample :
    ∃ (X Y H₀ H_pert : Matrix (Fin 2) (Fin 2) ℂ)
      (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH₀ : H₀.IsHermitian)
      (hH_pert : H_pert.IsHermitian),
      ‖H_pert - H₀‖ ≤ chernLocalizerGap2D 1 hX hY hH₀ 0 0 0 ∧
      localChernNumber 1 hX hY hH_pert 0 0 0 ≠ localChernNumber 1 hX hY hH₀ 0 0 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-3 / 2, (3 / 2 : ℂ)]
  let H_pert : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-2, (2 : ℂ)]
  have hX : X.IsHermitian := TauCeti.isHermitian_pauli _
  have hY : Y.IsHermitian := TauCeti.isHermitian_pauli _
  have hH₀ : H₀.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H₀]
  have hH_pert : H_pert.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H_pert]
  refine ⟨X, Y, H₀, H_pert, hX, hY, hH₀, hH_pert, ?_, ?_⟩
  · rw [chernLocalizerGap2D_def]
    have hnorm : ‖H_pert - H₀‖ ≤ (1 / 2 : ℝ) := by
      rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      change ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm ((H_pert - H₀) *ᵥ v.ofLp)‖ ≤
        (1 / 2 : ℝ) * ‖v‖
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)),
        norm_sq_ofLp_eq₂, mul_pow, norm_sq_euclideanSpace₂, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : ((H_pert - H₀) *ᵥ v.ofLp) 0 = (-1 / 2 : ℂ) * v.ofLp 0 := by
        have h' : (-2 : ℂ) - -3 / 2 = -1 / 2 ∨ v.ofLp 0 = 0 := Or.inl (by norm_num)
        simpa [H_pert, H₀, mulVec, dotProduct, Fin.sum_univ_two] using h'
      have h1 : ((H_pert - H₀) *ᵥ v.ofLp) 1 = (1 / 2 : ℂ) * v.ofLp 1 := by
        have h' : (2 : ℂ) - 3 / 2 = 1 / 2 ∨ v.ofLp 1 = 0 := Or.inl (by norm_num)
        simpa [H_pert, H₀, mulVec, dotProduct, Fin.sum_univ_two] using h'
      rw [h0, h1, norm_mul, norm_mul]
      have hn0 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
        rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
        norm_num
      have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
        norm_num
      rw [hn0, hn1]
      nlinarith [sq_nonneg ‖v.ofLp 0‖, sq_nonneg ‖v.ofLp 1‖]
    have hgap :
        (1 / 2 : ℝ) ≤ minAbsEigenvalue (isHermitian_chernLocalizer2D 1 hX hY hH₀ 0 0 0) := by
      rw [minAbsEigenvalue_def, Finset.le_inf'_iff]
      intro k _
      set L₀ := chernLocalizer2D 1 X Y H₀ 0 0 0
      set hL₀ := isHermitian_chernLocalizer2D 1 hX hY hH₀ 0 0 0
      set lam := hL₀.eigenvalues k
      set v := ⇑(hL₀.eigenvectorBasis k)
      have hv_ne : v ≠ 0 := by
        intro hv0
        have h1 : ‖hL₀.eigenvectorBasis k‖ = 1 := hL₀.eigenvectorBasis.orthonormal.1 k
        have h0 : ‖hL₀.eigenvectorBasis k‖ = 0 := by
          rw [EuclideanSpace.norm_eq]
          simp [v, hv0]
        linarith
      have heig : L₀ *ᵥ v = (lam : ℂ) • v := hL₀.mulVec_eigenvectorBasis k
      have hr0 : (-3 / 2 : ℂ) * v (Sum.inl 0) = (lam : ℂ) * v (Sum.inl 0) := by
        have h := congrFun heig (Sum.inl 0)
        have h' : (-3 / 2 : ℂ) = lam ∨ v (Sum.inl 0) = 0 := by
          simpa [L₀, chernLocalizer2D_def, X, Y, H₀, TauCeti.pauli_apply, mulVec, dotProduct,
            Fintype.sum_sum_type, Fin.sum_univ_two] using h
        rcases h' with hlam | hv0
        · rw [← hlam]
        · rw [hv0]; ring
      have hr1 : (3 / 2 : ℂ) * v (Sum.inl 1) + 2 * v (Sum.inr 0) = (lam : ℂ) * v (Sum.inl 1) := by
        have h := congrFun heig (Sum.inl 1)
        simp [L₀, chernLocalizer2D_def, X, Y, H₀, TauCeti.pauli_apply, mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two] at h
        linear_combination h
      have hr2 : 2 * v (Sum.inl 1) + (3 / 2 : ℂ) * v (Sum.inr 0) = (lam : ℂ) * v (Sum.inr 0) := by
        have h := congrFun heig (Sum.inr 0)
        simp [L₀, chernLocalizer2D_def, X, Y, H₀, TauCeti.pauli_apply, mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two] at h
        linear_combination h
      have hr3 : (-3 / 2 : ℂ) * v (Sum.inr 1) = (lam : ℂ) * v (Sum.inr 1) := by
        have h := congrFun heig (Sum.inr 1)
        simp [L₀, chernLocalizer2D_def, X, Y, H₀, TauCeti.pauli_apply, mulVec, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_two] at h
        linear_combination h
      have hplus : ((7 / 2 : ℝ) - lam : ℂ) * (v (Sum.inl 1) + v (Sum.inr 0)) = 0 := by
        push_cast; linear_combination hr1 + hr2
      have hminus : ((-1 / 2 : ℝ) - lam : ℂ) * (v (Sum.inl 1) - v (Sum.inr 0)) = 0 := by
        push_cast; linear_combination hr1 - hr2
      have h_cases : lam = -3 / 2 ∨ lam = 7 / 2 ∨ lam = -1 / 2 := by
        by_cases h0 : v (Sum.inl 0) = 0
        · by_cases h3 : v (Sum.inr 1) = 0
          · by_cases hp : v (Sum.inl 1) + v (Sum.inr 0) = 0
            · by_cases hm : v (Sum.inl 1) - v (Sum.inr 0) = 0
              · exfalso
                apply hv_ne
                ext u
                rcases u with i | i <;> fin_cases i
                · exact h0
                · have h2 : (2 : ℂ) * v (Sum.inl 1) = 0 := by linear_combination hp + hm
                  exact mul_eq_zero.mp h2 |>.resolve_left (by norm_num)
                · have h2 : (2 : ℂ) * v (Sum.inr 0) = 0 := by linear_combination hp - hm
                  exact mul_eq_zero.mp h2 |>.resolve_left (by norm_num)
                · exact h3
              · right; right
                have hzero := mul_eq_zero.mp hminus |>.resolve_right hm
                have hre : (-1 / 2 : ℝ) - lam = 0 := by exact_mod_cast hzero
                linarith
            · right; left
              have hzero := mul_eq_zero.mp hplus |>.resolve_right hp
              have hre : (7 / 2 : ℝ) - lam = 0 := by exact_mod_cast hzero
              linarith
          · left
            have hzero : ((-3 / 2 : ℝ) - lam : ℂ) * v (Sum.inr 1) = 0 := by
              push_cast; linear_combination hr3
            have hre : (-3 / 2 : ℝ) - lam = 0 := by
              exact_mod_cast (mul_eq_zero.mp hzero |>.resolve_right h3)
            linarith
        · left
          have hzero : ((-3 / 2 : ℝ) - lam : ℂ) * v (Sum.inl 0) = 0 := by
            push_cast; linear_combination hr0
          have hre : (-3 / 2 : ℝ) - lam = 0 := by
            exact_mod_cast (mul_eq_zero.mp hzero |>.resolve_right h0)
          linarith
      rcases h_cases with h | h | h <;> rw [h] <;> norm_num
    exact le_trans hnorm hgap
  · have hP2 : congrMat4 * congrMat4 = diagonal fun u ↦
        match u with
        | Sum.inl 0 => (1 : ℂ)
        | Sum.inl 1 => 2
        | Sum.inr 0 => 2
        | Sum.inr 1 => 1 := by
      ext u v
      rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
        simp only [congrMat4, Matrix.mul_apply, of_apply, diagonal_apply,
          Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
    have hP_det : IsUnit congrMat4.det := by
      have hsq : congrMat4.det * congrMat4.det = 4 := by
        rw [← det_mul, hP2, det_diagonal, Fintype.prod_sum_type, Fin.prod_univ_two,
          Fin.prod_univ_two]
        norm_num
      have hne : congrMat4.det ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hsq
        norm_num at hsq
      exact Ne.isUnit hne
    let d₀ : Fin 2 ⊕ Fin 2 → ℝ
      | Sum.inl 0 => -3 / 2
      | Sum.inl 1 => 7
      | Sum.inr 0 => -1
      | Sum.inr 1 => -3 / 2
    let d_pert : Fin 2 ⊕ Fin 2 → ℝ
      | Sum.inl 0 => -2
      | Sum.inl 1 => 8
      | Sum.inr 0 => 0
      | Sum.inr 1 => -2
    have hcongr₀ : congrMat4 * chernLocalizer2D 1 X Y H₀ 0 0 0 * congrMat4ᴴ =
        (diagonal d₀).map ((↑) : ℝ → ℂ) := by
      rw [congrMat4_mul_conjTranspose]
      ext u v
      rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [d₀, chernLocalizer2D_def, X, Y, H₀, TauCeti.pauli_apply] <;> norm_num
    have hcongr_pert : congrMat4 * chernLocalizer2D 1 X Y H_pert 0 0 0 * congrMat4ᴴ =
        (diagonal d_pert).map ((↑) : ℝ → ℂ) := by
      rw [congrMat4_mul_conjTranspose]
      ext u v
      rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [d_pert, chernLocalizer2D_def, X, Y, H_pert, TauCeti.pauli_apply] <;> norm_num
    have hsig₀ : (isHermitian_chernLocalizer2D 1 hX hY hH₀ 0 0 0).signature = -2 := by
      rw [(isHermitian_chernLocalizer2D 1 hX hY hH₀ 0 0 0).signature_eq_of_congr_diagonal hP_det
        hcongr₀, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [d₀]
      norm_num
    have hsig_pert : (isHermitian_chernLocalizer2D 1 hX hY hH_pert 0 0 0).signature = -1 := by
      rw [(isHermitian_chernLocalizer2D 1 hX hY hH_pert 0 0 0).signature_eq_of_congr_diagonal
        hP_det hcongr_pert, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [d_pert]
      norm_num
    rw [localChernNumber_def, localChernNumber_def, hsig₀, hsig_pert]
    norm_num

end Papers.arxiv_2307_08374
